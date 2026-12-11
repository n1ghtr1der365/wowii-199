"""Probe minimal UNSAT structure for k=3 (and k=4) on |P|=n-1, |C|=1."""
import time
from itertools import combinations
from pysat.solvers import Cadical153


def is_induced_tree(adj, verts):
    k = len(verts)
    if k <= 1:
        return True
    edges = 0
    for i in range(k):
        u = verts[i]
        for j in range(i + 1, k):
            if (adj[u] >> verts[j]) & 1:
                edges += 1
    if edges != k - 1:
        return False
    # BFS connectivity
    visited = 1 << verts[0]
    queue = [verts[0]]
    vset = 0
    for v in verts:
        vset |= 1 << v
    while queue:
        u = queue.pop()
        nbrs = adj[u] & vset & ~visited
        while nbrs:
            lsb = nbrs & -nbrs
            v = lsb.bit_length() - 1
            visited |= lsb
            queue.append(v)
            nbrs ^= lsb
    return visited == vset


def find_forbidden_tree(adj, n, target):
    """Find an induced tree of size `target` via recursive growth, or None."""
    # Grow induced trees of size target
    def dfs(verts, vmask, deg_in_t):
        if len(verts) == target:
            return verts
        # Try adding a vertex > verts[0] (canonical by min vertex) with exactly 1 neighbor in verts
        start = verts[0] + 1
        for v in range(start, n):
            if (vmask >> v) & 1:
                continue
            nbrs = adj[v] & vmask
            if nbrs and (nbrs & (nbrs - 1)) == 0:
                res = dfs(verts + [v], vmask | (1 << v), deg_in_t)
                if res is not None:
                    return res
        return None

    for v0 in range(n - target + 1):
        res = dfs([v0], 1 << v0, None)
        if res is not None:
            return res
    return None


def find_small_cut(adj, n, k):
    """Return a vertex cut S of size < k disconnecting G, or None if k-connected."""
    full = (1 << n) - 1
    for sz in range(k):
        for cut in combinations(range(n), sz):
            cmask = 0
            for v in cut:
                cmask |= 1 << v
            rem = full ^ cmask
            if rem == 0:
                continue
            start = (rem & -rem).bit_length() - 1
            vis = 1 << start
            q = [start]
            while q:
                u = q.pop()
                nb = adj[u] & rem & ~vis
                while nb:
                    lsb = nb & -nb
                    vis |= lsb
                    q.append(lsb.bit_length() - 1)
                    nb ^= lsb
            if vis != rem:
                return cut, vis, rem ^ vis
    return None


def solve_k_ablation(n, k, U, use_lemma_b=True, use_cross=True, use_conn=True,
                     force_v1_uj=False, max_iters=5000):
    """
    Vertices 0..n-2 form P = v_0 - v_1 - ... - v_{n-2}; vertex w = n-1.
    U = sorted tuple of neighbors of w on P (0 < u_1 < ... < u_t < n-2).
    """
    w = n - 1
    ell = n - 1  # |P|
    var = {}
    nv = 0
    for i in range(n):
        for j in range(i + 1, n):
            nv += 1
            var[(i, j)] = nv
            var[(j, i)] = nv

    solver = Cadical153()

    # Path edges
    for i in range(ell - 1):
        solver.add_clause([var[(i, i + 1)]])

    # Neighborhood of w is exactly U
    Uset = set(U)
    for i in range(ell):
        if i in Uset:
            solver.add_clause([var[(w, i)]])
        else:
            solver.add_clause([-var[(w, i)]])

    # Chvatal-Erdos: I+ = {0} U {u+1 : u in U} U {w}, I- = {ell-1} U {u-1 : u in U} U {w}
    Iplus = [0] + [u + 1 for u in U] + [w]
    Iminus = [ell - 1] + [u - 1 for u in U] + [w]
    for a, b in combinations(Iplus, 2):
        solver.add_clause([-var[(a, b)]])
    for a, b in combinations(Iminus, 2):
        solver.add_clause([-var[(a, b)]])
    solver.add_clause([-var[(0, ell - 1)]])

    # Skip-and-splice (Lemma A) + Lemma B
    if use_lemma_b:
        for x in range(1, ell - 1):
            e_skip = var[(x - 1, x + 1)]
            for Iset in (Iplus, Iminus):
                cand = [a for a in Iset if a != x and a != x - 1 and a != x + 1]
                # Wait: if x in U, w is in Iset and w~x is fixed true; Lemma A says if x-1~x+1 then x not adj to other Iset
                for a, b in combinations(cand, 2):
                    solver.add_clause([-e_skip, -var[(x, a)], -var[(x, b)]])

    # Crossover (Lemma C)
    if use_cross:
        # For I+: if a < b in I+ \ {w}, and x on P with x >= b or x < a...
        # Specifically: for any u_i < u_j in U, u_i+ ~ x and u_j+ ~ x+ is forbidden if x is outside (u_i+, u_j+)?
        # Let's use the exact lengthening orientations:
        # 1) 0 ~ x+ and u_i+ ~ x for x >= u_i+1 (gives path 0 - x+ ... ell-1, wait: 0..u_i - w - ... no, use standard):
        # For any u_i in U and x with u_i+1 < x < ell-1:
        #   if 0 ~ x and u_i+ ~ x+ -> cycle? Wait: 0..u_i - w (no, needs 2 attachments).
        # Standard C_cross for any two a < b in I+ \ {w}:
        #   If a = 0, b = u_i+1: for x in (b, ell-1): NOT(0~x+ and b~x)? Check:
        #     v_ell..x+ - 0..u_i - w? No, that misses u_i+..x!
        #     Wait: 0 - x+ .. v_ell (missing u_i+..x), whereas 0..u_i - w ... doesn't use x.
        #   Exact C_cross for u_i < u_j in U:
        #     - For x in [u_i+1, u_j-1]: u_i+ ~ x+ and u_j+ ~ x -> path: 0..u_i - w - u_j..x+ - u_i+..x - u_j+..ell-1 (length ell+1!)
        #     - For x in [0, u_i-1]: u_i+ ~ x and u_j+ ~ x+ -> path: 0..x - u_i+..u_j - w - u_i..x+ - u_j+..ell-1 (length ell+1!)
        #     - For x in [u_j+1, ell-2]: u_i+ ~ x and u_j+ ~ x+ -> path: 0..u_i - w - u_j..u_i+ - x..u_j+ - x+..ell-1 (length ell+1!)
        for idx1 in range(len(U)):
            for idx2 in range(idx1 + 1, len(U)):
                ui, uj = U[idx1], U[idx2]
                a, b = ui + 1, uj + 1
                for x in range(ell - 1):
                    if ui + 1 <= x <= uj - 1:
                        if a != x + 1 and b != x:
                            solver.add_clause([-var[(a, x + 1)], -var[(b, x)]])
                    elif x <= ui - 1:
                        if a != x and b != x + 1:
                            solver.add_clause([-var[(a, x)], -var[(b, x + 1)]])
                    elif x >= uj + 1:
                        if a != x and b != x + 1:
                            solver.add_clause([-var[(a, x)], -var[(b, x + 1)]])
                # Symmetrically for I-: u_i-, u_j-
                am, bm = ui - 1, uj - 1
                for x in range(ell - 1):
                    if ui <= x <= uj - 2:
                        if am != x + 1 and bm != x:
                            solver.add_clause([-var[(am, x + 1)], -var[(bm, x)]])
                    elif x <= ui - 2:
                        if am != x and bm != x + 1:
                            solver.add_clause([-var[(am, x)], -var[(bm, x + 1)]])
                    elif x >= uj:
                        if am != x and bm != x + 1:
                            solver.add_clause([-var[(am, x)], -var[(bm, x + 1)]])
        # Also 0 ~ u_j- for j >= 1 (length ell+1 via u_0 - w - u_j)
        for j in range(1, len(U)):
            solver.add_clause([-var[(0, U[j] - 1)]])
        for i in range(len(U) - 1):
            solver.add_clause([-var[(ell - 1, U[i] + 1)]])
        # Also 0 ~ x+ and u_i+ ~ x for x in [u_i+1, ell-2]: wait: 0..u_i - w? No, 0 - x+..ell-1 misses nothing?
        # Check: 0 - x+ .. ell-1, wait: u_i+..x is reversed: x..u_i+ -? No, 0~x+ and (ell-1)~x gives cycle!
        for x in range(1, ell - 2):
            # 0 ~ x+ and ell-1 ~ x gives Hamiltonian cycle of P -> +w gives length ell+1
            solver.add_clause([-var[(0, x + 1)], -var[(ell - 1, x)]])

    if force_v1_uj:
        # Force v_0 ~ u_j for some j >= 1
        solver.add_clause([var[(0, U[j])] for j in range(1, len(U))])

    target = k + 3
    tree_cuts = 0
    conn_cuts = 0
    for it in range(max_iters):
        if not solver.solve():
            return "UNSAT", tree_cuts, conn_cuts, None
        model = set(l for l in solver.get_model() if l > 0)
        adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if var[(i, j)] in model:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i

        if use_conn:
            cut_res = find_small_cut(adj, n, k)
            if cut_res is not None:
                cut, comp1, comp2 = cut_res
                clause = []
                for u in range(n):
                    if (comp1 >> u) & 1:
                        for v in range(n):
                            if (comp2 >> v) & 1:
                                clause.append(var[(u, v)])
                solver.add_clause(clause)
                conn_cuts += 1
                continue

        tverts = find_forbidden_tree(adj, n, target)
        if tverts is not None:
            clause = []
            for a, b in combinations(tverts, 2):
                if (adj[a] >> b) & 1:
                    clause.append(-var[(a, b)])
                else:
                    clause.append(var[(a, b)])
            solver.add_clause(clause)
            tree_cuts += 1
            continue

        return "SAT", tree_cuts, conn_cuts, adj
    return "TIMEOUT", tree_cuts, conn_cuts, None


if __name__ == "__main__":
    t0 = time.time()
    # Test k=3 on n=10 (|P|=9, U=(1,4,7) or (2,4,6)) and n=11 (|P|=10, U=(2,5,8))
    configs = [
        (10, 3, (1, 4, 7)),
        (10, 3, (2, 4, 6)),
        (11, 3, (2, 5, 8)),
        (11, 3, (1, 4, 7)),
    ]
    for n, k, U in configs:
        print(f"=== n={n}, k={k}, U={U} ===")
        for name, lb, cr, cn, fv in [
            ("CE+conn only", False, False, True, False),
            ("CE+conn+LemB", True, False, True, False),
            ("CE+conn+Cross", False, True, True, False),
            ("CE+conn+LemB+Cross", True, True, True, False),
            ("CE+conn+v1~uj", False, False, True, True),
        ]:
            res, tc, cc, _ = solve_k_ablation(n, k, U, use_lemma_b=lb, use_cross=cr, use_conn=cn, force_v1_uj=fv)
            print(f"  {name:20s}: {res:7s} (tree={tc}, conn={cc})")
    print(f"Done in {time.time() - t0:.2f}s")
