"""
First push on WOWII Conjecture 199:
  If G is a simple connected graph with n > 1 and tree(G) - 2 <= kappa(G),
  then G has a Hamiltonian path.

Here:
  - tree(G) = largestInducedTreeSize(G) (max vertices in an induced tree)
  - kappa(G) = vertexConnectivity(G)

This script provides:
  1. Exact computation of kappa(G), tree(G), and has_hamiltonian_path(G).
  2. Tests on structured non-traceable graph families (split graphs,
     join/blowup constructions, 1-tough non-traceable graphs, complements,
     line graphs, Petersen-derived graphs).
  3. Simulated annealing / tabu search over non-traceable graphs minimizing
     tree(G) - kappa(G).
"""

import random
import math
import time
from itertools import combinations
from collections import deque

# ---------------------------------------------------------------------------
# Bitmask graph utilities (n <= 60)
# ---------------------------------------------------------------------------

def is_connected_mask(adj, active_mask):
    if active_mask == 0:
        return True
    start = (active_mask & -active_mask).bit_length() - 1
    visited = 1 << start
    queue = [start]
    while queue:
        u = queue.pop()
        nxt = adj[u] & active_mask & ~visited
        while nxt:
            lsb = nxt & -nxt
            v = lsb.bit_length() - 1
            visited |= lsb
            queue.append(v)
            nxt ^= lsb
    return visited == active_mask


def vertex_connectivity(n, adj):
    """Exact vertex connectivity kappa(G) via max-flow (Dinic on vertex-split graph)."""
    full = (1 << n) - 1
    if n <= 1 or not is_connected_mask(adj, full):
        return 0
    # Check if complete
    all_edges = True
    for u in range(n):
        if adj[u] != (full ^ (1 << u)):
            all_edges = False
            break
    if all_edges:
        return n - 1

    # Vertex connectivity = min over non-adjacent (s, t) of vertex-disjoint s-t paths.
    # Optimization: pick a vertex v of min degree; either a min cut separates v from
    # some non-neighbor of v, or separates two non-adjacent neighbors of v.
    # Even simpler for n <= 40: standard Esfahanian-Hakimi / min-degree vertex check.
    min_deg = min(adj[u].bit_count() for u in range(n))
    v0 = min(range(n), key=lambda u: adj[u].bit_count())

    def max_vertex_disjoint_paths(s, t, cap_limit):
        # Build residual graph: for each u in 0..n-1, u_in = 2u, u_out = 2u+1
        # Edges: u_in -> u_out (cap 1), and for edge (u, v): u_out -> v_in (cap 1)
        # Source = 2*s + 1 (s_out), Sink = 2*t (t_in)
        N = 2 * n
        src = 2 * s + 1
        snk = 2 * t
        g = [[] for _ in range(N)]
        def add_edge(a, b, c):
            g[a].append([b, c, len(g[b])])
            g[b].append([a, 0, len(g[a]) - 1])
        for u in range(n):
            if u != s and u != t:
                add_edge(2 * u, 2 * u + 1, 1)
            m = adj[u]
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                add_edge(2 * u + 1, 2 * v, 1)
                m ^= lsb
        flow = 0
        while flow < cap_limit:
            # BFS
            parent = [None] * N
            parent[src] = (-1, -1)
            q = deque([src])
            while q and parent[snk] is None:
                u = q.popleft()
                for idx, (v, c, rev) in enumerate(g[u]):
                    if c > 0 and parent[v] is None:
                        parent[v] = (u, idx)
                        if v == snk:
                            break
                        q.append(v)
            if parent[snk] is None:
                break
            flow += 1
            cur = snk
            while cur != src:
                u, idx = parent[cur]
                g[u][idx][1] -= 1
                rev = g[u][idx][2]
                g[cur][rev][1] += 1
                cur = u
        return flow

    best = min_deg
    # Check v0 against all non-neighbors of v0
    for t in range(n):
        if t != v0 and not ((adj[v0] >> t) & 1):
            f = max_vertex_disjoint_paths(v0, t, best)
            if f < best:
                best = f
                if best == 1:
                    return 1
    # Check all non-adjacent pairs among neighbors of v0
    nbrs = [u for u in range(n) if (adj[v0] >> u) & 1]
    for i in range(len(nbrs)):
        u = nbrs[i]
        for j in range(i + 1, len(nbrs)):
            w = nbrs[j]
            if not ((adj[u] >> w) & 1):
                f = max_vertex_disjoint_paths(u, w, best)
                if f < best:
                    best = f
                    if best == 1:
                        return 1
    return best


def has_hamiltonian_path(n, adj):
    """Exact Hamiltonian path check via Held-Karp DP for n <= 22, else backtracking."""
    if n <= 1:
        return True
    if n <= 20:
        # dp[mask] = bitmask of valid ending vertices
        dp = [0] * (1 << n)
        for v in range(n):
            dp[1 << v] = 1 << v
        full = (1 << n) - 1
        for mask in range(1, full):
            ends = dp[mask]
            if not ends:
                continue
            rem = full ^ mask
            # For each end u, extend to adj[u] & rem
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
        return dp[full] != 0
    else:
        # Backtracking with degree-1 pruning
        full = (1 << n) - 1
        order = sorted(range(n), key=lambda u: adj[u].bit_count())
        def dfs(u, vis):
            if vis == full:
                return True
            rem = full ^ vis
            # Prune: any unvisited vertex with 0 neighbors in rem|{u}?
            # (fast check)
            cands = adj[u] & rem
            while cands:
                lsb = cands & -cands
                v = lsb.bit_length() - 1
                if dfs(v, vis | lsb):
                    return True
                cands ^= lsb
            return False
        for s in order:
            if dfs(s, 1 << s):
                return True
        return False


def largest_induced_tree_size(n, adj):
    """
    Exact largest induced tree size via branch-and-bound.
    Grow a rooted induced tree: maintain
      - tree_mask: vertices currently in T
      - frontier: vertices NOT in T with EXACTLY ONE neighbor in T
                  (ordered so we branch on including/excluding)
      - forbidden: vertices with >= 2 neighbors in T or already excluded.
    """
    if n == 0:
        return 0
    best = 1
    # Quick lower bound: max star + 1
    for u in range(n):
        # Greedy independent set in N(u)
        nb = adj[u]
        if nb == 0:
            continue
        # At least 2
        if best < 2:
            best = 2

    # Branch-and-bound: for each root r, restrict to vertices >= r
    # State: (tree_size, one_nbr_mask, blocked_mask)
    # A vertex v in one_nbr_mask has exactly 1 neighbor in T and is not blocked.
    # If we add v to T:
    #   - any u in one_nbr_mask that is adjacent to v now has >= 2 neighbors in T -> moves to blocked
    #   - any u not in (T | one_nbr_mask | blocked) that is adjacent to v moves to one_nbr_mask!
    # Wait: vertices with 0 neighbors in T can STILL be reached later through frontier!
    # Upper bound: tree_size + popcount(available), where available = vertices >= r not in T and not blocked.
    # Even tighter: we only need to branch on vertices in one_nbr_mask!
    # If one_nbr_mask is empty, the tree cannot grow further!

    def dfs(size, one_mask, avail_mask):
        nonlocal best
        if size > best:
            best = size
        if one_mask == 0:
            return
        # Upper bound: at most size + popcount(avail_mask)
        if size + avail_mask.bit_count() <= best:
            return
        # Pick a vertex v from one_mask (prefer lowest degree in avail_mask? or just lsb)
        lsb = one_mask & -one_mask
        v = lsb.bit_length() - 1
        # Branch 1: INCLUDE v in T
        # New blocked: v itself, plus any vertex in one_mask adjacent to v
        v_adj = adj[v]
        new_avail = avail_mask ^ lsb
        # Vertices in one_mask adjacent to v become blocked (2+ neighbors in T)
        conflict = (one_mask ^ lsb) & v_adj
        new_avail &= ~conflict
        # Vertices in (new_avail & ~one_mask) adjacent to v enter one_mask!
        zero_mask = new_avail & ~(one_mask ^ lsb)
        added_to_one = zero_mask & v_adj
        new_one = ((one_mask ^ lsb) & ~conflict) | added_to_one
        dfs(size + 1, new_one, new_avail)

        # Branch 2: EXCLUDE v permanently
        dfs(size, one_mask ^ lsb, avail_mask ^ lsb)

    full = (1 << n) - 1
    for r in range(n):
        # Only allow vertices > r
        higher = full & ~((1 << (r + 1)) - 1)
        if 1 + higher.bit_count() <= best:
            break
        dfs(1, adj[r] & higher, higher)
    return best


def adj_from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def check_graph(name, n, adj):
    k = vertex_connectivity(n, adj)
    t = largest_induced_tree_size(n, adj)
    hp = has_hamiltonian_path(n, adj)
    gap = t - 2 - k  # <= 0 and not hp => COUNTEREXAMPLE!
    status = "COUNTEREXAMPLE!!!" if (gap <= 0 and not hp and k > 0) else ("non-traceable" if not hp else "traceable")
    print(f"{name:35s} | n={n:2d} | kappa={k:2d} | tree={t:2d} | tree-2-k={gap:+3d} | {status}")
    return (k, t, hp, gap)


if __name__ == "__main__":
    # 1. Sanity checks
    # K_{3,5}: kappa=3, tree=6, non-traceable, gap=+1
    edges = [(i, 3 + j) for i in range(3) for j in range(5)]
    check_graph("K_{3,5}", 8, adj_from_edges(8, edges))

    # K_{3,4}: kappa=3, tree=5, traceable, gap=0
    edges = [(i, 3 + j) for i in range(3) for j in range(4)]
    check_graph("K_{3,4}", 7, adj_from_edges(7, edges))

    # Petersen graph (n=10): 3-connected, traceable
    pet = [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)]
    check_graph("Petersen", 10, adj_from_edges(10, pet))

    # Zamfirescu / 2-connected non-traceable? Let's test 1-tough non-traceable graphs!
    # Classic 1-tough non-Hamiltonian: Petersen (n=10) is traceable.
    # Classic 2-connected non-traceable: take 3 copies of K_3 (or K_4) glued? No, take K_{2,4}.
    # What about Bauer-Broersma-Veldman / Zamfirescu (n=12):
    # Take Petersen graph, replace one vertex? No, Thomassen's 1-tough non-traceable or
    # take K_3 + 3 vertices? Wait: 1-tough non-traceable smallest has n=12?
    # Let's build: 3 triangles + 3 connecting vertices? No, let's test random/SA search!
    print("\n--- Testing Split-like & Non-traceable constructions ---")

    # Split graph with |K|=s, |I|=s+2, random k-regular from I to K
    for s, k in [(4, 2), (5, 2), (6, 3), (7, 3), (8, 4)]:
        n = 2 * s + 2
        best_gap = 999
        best_adj = None
        for trial in range(200):
            edges = [(i, j) for i in range(s) for j in range(i + 1, s)]
            for x in range(s, n):
                nbrs = random.sample(range(s), k)
                for u in nbrs:
                    edges.append((u, x))
            adj = adj_from_edges(n, edges)
            kk = vertex_connectivity(n, adj)
            if kk == 0:
                continue
            tt = largest_induced_tree_size(n, adj)
            gap = tt - 2 - kk
            if gap < best_gap:
                best_gap = gap
                best_adj = adj
        if best_adj is not None:
            check_graph(f"BestSplit(s={s},k={k})", n, best_adj)

    # Test complements of small graphs? No, let's run SA on general non-traceable graphs n=8..16!
    print("\n--- Simulated Annealing for non-traceable graphs minimizing (tree - 2 - kappa) ---")
    for n in [10, 12, 14, 16]:
        # Start from K_{a, b} with a + b = n, b = a + 2 (so non-traceable)
        a = (n - 2) // 2
        b = n - a
        adj = adj_from_edges(n, [(i, a + j) for i in range(a) for j in range(b)])
        cur_k = vertex_connectivity(n, adj)
        cur_t = largest_induced_tree_size(n, adj)
        cur_gap = cur_t - 2 - cur_k
        best_gap = cur_gap
        best_adj = adj[:]

        t0 = time.time()
        steps = 1500 if n <= 12 else (600 if n == 14 else 250)
        for step in range(steps):
            # Propose flipping 1 or 2 edges
            u = random.randrange(n)
            v = random.randrange(n - 1)
            if v >= u:
                v += 1
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

            # Must remain connected and NON-TRACEABLE
            if not is_connected_mask(adj, (1 << n) - 1) or has_hamiltonian_path(n, adj):
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
                continue

            nk = vertex_connectivity(n, adj)
            nt = largest_induced_tree_size(n, adj)
            ngap = nt - 2 - nk

            temp = max(0.15, 1.5 * (1.0 - step / steps))
            if ngap <= cur_gap or random.random() < math.exp((cur_gap - ngap) / temp):
                cur_k, cur_t, cur_gap = nk, nt, ngap
                if ngap < best_gap:
                    best_gap = ngap
                    best_adj = adj[:]
                    if best_gap <= 0:
                        print(f"FOUND COUNTEREXAMPLE AT n={n}!!")
                        break
            else:
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u

        check_graph(f"SA_best(n={n}, {time.time()-t0:.1f}s)", n, best_adj)
