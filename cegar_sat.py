"""
CEGAR-SAT search for a counterexample to WOWII #199:
  Connected graph G on n vertices with:
    - kappa(G) >= k
    - tree(G) <= k + 2
    - NO Hamiltonian path!

By Chvatal-Erdos, ANY counterexample MUST have alpha(G) >= k + 2!
So without loss of generality, we fix vertices {0, 1, ..., k+1} to be an
INDEPENDENT SET!

We also encode upfront:
  - {0..k+1} is an independent set
  - Every vertex v has degree >= k (via CardEnc)
  - No vertex u >= k+2 is adjacent to all k+2 vertices of {0..k+1} (forbids K_{1, k+2}!)
  - Symmetry breaking on degrees / neighborhoods of {0..k+1} (optional, keep sound!)

Then in the CEGAR loop:
  1. Check if G has an induced tree T of size k+3 -> block that induced subgraph!
  2. Check if kappa(G) < k -> find a min cut S (|S| < k) separating A and B ->
     add clause requiring at least one edge between A and B!
  3. Check if G has a Hamiltonian path P -> block P (at least one edge of P absent)!
  4. If none of 1, 2, 3 trigger -> COUNTEREXAMPLE FOUND!!
"""

import time
from itertools import combinations
from pysat.solvers import Glucose4, Cadical153
from pysat.card import CardEnc, EncType
from probe_wowii199 import (
    is_connected_mask,
    vertex_connectivity,
    adj_from_edges,
)


def find_induced_tree_of_size(n, adj, target):
    """Return a bitmask of an induced tree of size == target, or 0 if none exists."""
    full = (1 << n) - 1

    def dfs(tree_mask, size, one_mask, avail_mask):
        if size == target:
            return tree_mask
        if one_mask == 0 or size + avail_mask.bit_count() < target:
            return 0
        lsb = one_mask & -one_mask
        v = lsb.bit_length() - 1
        v_adj = adj[v]
        new_avail = avail_mask ^ lsb
        conflict = (one_mask ^ lsb) & v_adj
        new_avail &= ~conflict
        zero_mask = new_avail & ~(one_mask ^ lsb)
        new_one = ((one_mask ^ lsb) & ~conflict) | (zero_mask & v_adj)
        res = dfs(tree_mask | lsb, size + 1, new_one, new_avail)
        if res:
            return res
        return dfs(tree_mask, size, one_mask ^ lsb, avail_mask ^ lsb)

    for r in range(n):
        higher = full & ~((1 << (r + 1)) - 1)
        if 1 + higher.bit_count() < target:
            break
        res = dfs(1 << r, 1, adj[r] & higher, higher)
        if res:
            return res
    return 0


def find_hamiltonian_path(n, adj):
    """Return a Hamiltonian path as a list of vertices, or None if non-traceable."""
    # Held-Karp DP with parent reconstruction (fast for n <= 16)
    dp = [0] * (1 << n)
    for v in range(n):
        dp[1 << v] = 1 << v
    full = (1 << n) - 1
    for mask in range(1, full):
        ends = dp[mask]
        if not ends:
            continue
        rem = full ^ mask
        e = ends
        while e:
            lsb = e & -e
            u = lsb.bit_length() - 1
            nxt = adj[u] & rem
            while nxt:
                nlsb = nxt & -nxt
                dp[mask | nlsb] |= nlsb
                nxt ^= nlsb
            e ^= lsb
    if dp[full] == 0:
        return None
    # Reconstruct one path
    cur_end = (dp[full] & -dp[full]).bit_length() - 1
    path = [cur_end]
    mask = full ^ (1 << cur_end)
    while mask:
        # Find u in dp[mask] adjacent to cur_end
        cands = dp[mask] & adj[cur_end]
        u = (cands & -cands).bit_length() - 1
        path.append(u)
        mask ^= 1 << u
        cur_end = u
    path.reverse()
    return path


def find_small_cut(n, adj, k):
    """
    If kappa(G) < k, return (A_list, B_list) where A and B are non-empty disjoint
    vertex subsets with NO edges between A and B and |V \ (A u B)| < k.
    Otherwise return None.
    """
    full = (1 << n) - 1
    # Check disconnected first
    if not is_connected_mask(adj, full):
        # BFS from 0
        vis = 1
        q = [0]
        while q:
            u = q.pop()
            nxt = adj[u] & ~vis
            while nxt:
                lsb = nxt & -nxt
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nxt ^= lsb
        A = [v for v in range(n) if (vis >> v) & 1]
        B = [v for v in range(n) if not ((vis >> v) & 1)]
        return A, B

    # Check cuts of size 1 .. k-1
    for sz in range(1, k):
        for comb in combinations(range(n), sz):
            rem = full
            for v in comb:
                rem ^= 1 << v
            if not is_connected_mask(adj, rem):
                start = (rem & -rem).bit_length() - 1
                vis = 1 << start
                q = [start]
                while q:
                    u = q.pop()
                    nxt = adj[u] & rem & ~vis
                    while nxt:
                        lsb = nxt & -nxt
                        vis |= lsb
                        q.append(lsb.bit_length() - 1)
                        nxt ^= lsb
                A = [v for v in range(n) if (vis >> v) & 1]
                B = [v for v in range(n) if ((rem ^ vis) >> v) & 1]
                return A, B
    return None


def solve_cegar(n, k, max_iters=50000, time_limit=20.0):
    """Search for a counterexample on n vertices with kappa >= k, tree <= k+2."""
    # Map (u, v) with u < v to SAT var 1..m
    var_of = {}
    nxt_var = 1
    for u in range(n):
        for v in range(u + 1, n):
            var_of[(u, v)] = nxt_var
            nxt_var += 1

    def e(u, v):
        return var_of[(u, v)] if u < v else var_of[(v, u)]

    solver = Cadical153()
    top_id = nxt_var - 1

    # 1. Fix I = {0, 1, ..., k+1} as an independent set (sound by Chvatal-Erdos!)
    I_size = k + 2
    for i in range(I_size):
        for j in range(i + 1, I_size):
            solver.add_clause([-e(i, j)])

    # 2. Every vertex has degree >= k
    for v in range(n):
        lits = [e(v, u) for u in range(n) if u != v]
        cnf = CardEnc.atleast(lits=lits, bound=k, top_id=top_id, encoding=EncType.seqcounter)
        top_id = max(top_id, cnf.nv)
        for cl in cnf.clauses:
            solver.add_clause(cl)

    # 3. Forbid K_{1, k+2} centered at any u >= I_size on I
    for u in range(I_size, n):
        solver.add_clause([-e(u, i) for i in range(I_size)])

    # 4. Symmetry breaking on I: order degrees? No, even simpler:
    #    For vertex 0 in I, fix its first k neighbors? Wait: not fully general unless
    #    we just fix 0 adjacent to {I_size, ..., I_size + k - 1} (since all vertices in
    #    V \ I are symmetric at the start!). That's 100% SOUND!
    if I_size + k <= n:
        for j in range(k):
            solver.add_clause([e(0, I_size + j)])

    t0 = time.time()
    n_tree = 0
    n_cut = 0
    n_ham = 0

    for it in range(1, max_iters + 1):
        if time.time() - t0 > time_limit:
            print(f"n={n:2d}, k={k} | TIMEOUT ({time.time()-t0:.1f}s) | iters={it} (tree={n_tree}, cut={n_cut}, ham={n_ham})")
            solver.delete()
            return "TIMEOUT"

        if not solver.solve():
            print(f"n={n:2d}, k={k} | UNSAT (EXHAUSTIVELY NO COUNTEREXAMPLE!) in {time.time()-t0:.2f}s | iters={it} (tree={n_tree}, cut={n_cut}, ham={n_ham})")
            solver.delete()
            return "UNSAT"

        model = solver.get_model()
        pos = set(x for x in model if x > 0)
        adj = [0] * n
        for (u, v), vid in var_of.items():
            if vid in pos:
                adj[u] |= 1 << v
                adj[v] |= 1 << u

        # Check 1: induced tree of size k+3
        tmask = find_induced_tree_of_size(n, adj, k + 3)
        if tmask:
            n_tree += 1
            verts = [v for v in range(n) if (tmask >> v) & 1]
            cl = []
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    u, v = verts[i], verts[j]
                    if (adj[u] >> v) & 1:
                        cl.append(-e(u, v))
                    else:
                        cl.append(e(u, v))
            solver.add_clause(cl)
            continue

        # Check 2: kappa(G) >= k
        cut = find_small_cut(n, adj, k)
        if cut is not None:
            n_cut += 1
            A, B = cut
            solver.add_clause([e(a, b) for a in A for b in B])
            continue

        # Check 3: Hamiltonian path
        path = find_hamiltonian_path(n, adj)
        if path is not None:
            n_ham += 1
            solver.add_clause([-e(path[i], path[i + 1]) for i in range(len(path) - 1)])
            continue

        # ALL CHECKS PASSED -> COUNTEREXAMPLE!!
        print(f"!!! COUNTEREXAMPLE FOUND at n={n}, k={k} in {time.time()-t0:.2f}s !!!")
        edges = [(u, v) for (u, v), vid in var_of.items() if vid in pos]
        print("Edges:", edges)
        solver.delete()
        return edges

    solver.delete()
    return "MAX_ITERS"


if __name__ == "__main__":
    print("=== CEGAR-SAT for k=2 (tree <= 4) ===")
    for n in range(6, 12):
        res = solve_cegar(n, k=2, time_limit=15.0)
        if isinstance(res, list):
            break

    print("\n=== CEGAR-SAT for k=3 (tree <= 5) ===")
    for n in range(8, 12):
        res = solve_cegar(n, k=3, time_limit=15.0)
        if isinstance(res, list):
            break
