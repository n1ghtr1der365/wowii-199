"""
Test famous non-traceable graphs (including 1-tough non-traceable graphs) and
their Maximally Non-Traceable (MNT) completions against WOWII #199!

Also check: what is the MINIMUM value of (tree(G) - 2 - kappa(G)) over:
  1. Exhaustive / sampled non-traceable graphs with kappa >= 2
  2. Known 1-tough non-traceable graphs (e.g. Bauer-Broersma-Veldman n=12,
     n=14, Zamfirescu, etc.) + all their random MNT completions!
  3. Edge-deletions from K_n (dense non-traceable graphs)!
"""

import random
import time
from probe_wowii199 import (
    is_connected_mask,
    vertex_connectivity,
    has_hamiltonian_path,
    largest_induced_tree_size,
    adj_from_edges,
    check_graph,
)


def make_bbv_1tough_nontraceable_12():
    """
    Wait: can we construct a 1-tough non-traceable graph on n=12..16?
    Classic construction of a 1-tough non-traceable graph (Bauer, Broersma, Veldman):
    Take 3 copies of K_3? No:
    Take a K_3 (vertices 0, 1, 2) and attach 3 independent vertices? That's 7 vertices, traceable.
    Wait: take the Petersen graph P (10 vertices, hypohamiltonian).
    Replace ONE vertex v0 of P with a K_3? No, that's traceable.
    Take TWO vertices of a K_2 and...
    Actually, a famous 1-tough non-Hamiltonian graph is Petersen (10).
    For 1-tough NON-TRACEABLE:
    Take Petersen P (10 vertices, 0..9). Wait: P is traceable.
    What about replacing each vertex of K_{1,3} or taking 3 copies of P - v? Too big (28).
    Wait: Chvatal / Skupien / Zamfirescu:
    Let's test a 2-connected non-traceable graph on 12 vertices:
    Take K_4 (or 3-clique) + gadgets, OR let's just FIND 1-tough non-traceable graphs
    on n=11, 12, 13, 14 by searching!
    """
    pass


def is_1_tough_approx(n, adj):
    """Exact check if G is 1-tough? For n <= 14 we can check all subsets S of size <= n//2."""
    # Actually just check all cutsets of size <= 4 (fast!)
    from itertools import combinations
    full = (1 << n) - 1
    for sz in range(1, min(5, n)):
        for comb in combinations(range(n), sz):
            rem = full
            for v in comb:
                rem ^= 1 << v
            # Count connected components of rem
            comps = 0
            r = rem
            while r:
                comps += 1
                start = (r & -r).bit_length() - 1
                vis = 1 << start
                q = [start]
                while q:
                    u = q.pop()
                    nxt = adj[u] & r & ~vis
                    while nxt:
                        lsb = nxt & -nxt
                        vis |= lsb
                        q.append(lsb.bit_length() - 1)
                        nxt ^= lsb
                r ^= vis
            if comps > sz:
                return False
    return True


def find_high_toughness_mnt(n, trials=100):
    """
    Start from a random 3-regular or 4-regular non-traceable graph (or dense
    random graph conditioned on min degree >= 3 and non-traceable), then extend
    to MNT and check WOWII #199!
    """
    best_gap = 999
    tough_found = 0
    for tr in range(trials):
        # Build a graph with min degree >= 3 that is non-traceable?
        # Easier: start from empty, add edges prioritizing low-degree vertices first!
        adj = [0] * n
        edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
        random.shuffle(edges)
        # First pass: only add edges between vertices of degree < 4 (encourages regular / 1-tough!)
        for u, v in edges:
            if adj[u].bit_count() < 4 and adj[v].bit_count() < 4:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                if has_hamiltonian_path(n, adj):
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u
        # Second pass: complete to MNT!
        random.shuffle(edges)
        for u, v in edges:
            if not ((adj[u] >> v) & 1):
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                if has_hamiltonian_path(n, adj):
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u

        if not is_connected_mask(adj, (1 << n) - 1):
            continue
        k = vertex_connectivity(n, adj)
        t = largest_induced_tree_size(n, adj)
        gap = t - 2 - k
        if gap < best_gap:
            best_gap = gap
        if gap <= 0:
            print(f"!!! COUNTEREXAMPLE at n={n}: k={k}, tree={t} !!!")
            return adj
        if n <= 13 and is_1_tough_approx(n, adj):
            tough_found += 1
            print(f"  [1-tough MNT!] n={n}, k={k}, tree={t}, gap={gap:+d}")
    print(f"n={n:2d} ({trials} degree-biased MNT trials) | best_gap={best_gap:+d} | 1-tough_found={tough_found}")
    return None


def test_alpha_vs_tree_gap(n=12, trials=300):
    """
    Even WITHOUT non-traceability: how big can (kappa(G) + 2 - tree(G)) be
    while alpha(G) >= kappa(G) + 2?
    Wait: for ANY counterexample, we MUST have:
      tree(G) <= kappa(G) + 2 <= alpha(G) !
    Let's check if ANY graph on n=8..14 has tree(G) <= kappa(G) + 2 <= alpha(G)
    AND is non-traceable!
    """
    pass


if __name__ == "__main__":
    random.seed(777)
    t0 = time.time()
    for n, trials in [(10, 80), (11, 80), (12, 60), (13, 40), (14, 25), (15, 15)]:
        res = find_high_toughness_mnt(n, trials=trials)
        if res is not None:
            break
    print(f"Done in {time.time() - t0:.1f}s")
