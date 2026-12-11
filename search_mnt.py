"""
Search for counterexamples to WOWII #199 among Maximally Non-Traceable (MNT) graphs!

Key idea:
  Adding edges to a non-traceable graph can only increase kappa(G) and tends to
  decrease tree(G). Any counterexample G can be extended to an edge-maximal
  non-traceable (MNT) graph (Wait: adding an edge can sometimes increase tree(G),
  e.g. connecting two components of an induced forest, so we should check ALL
  intermediate steps too!).

  To escape the trivial K_s v (K_{c1} + ... + K_{c_{s+2}}) basin, we:
  1. Generate diverse NON-TRACEABLE graphs (e.g. from famous 1-tough / 2-connected /
     3-connected non-traceable templates, or random sparse graphs, or generalized
     Petersen / flower snark / Thomassen / Chvatal / Kneser-like graphs).
  2. Greedily add edges (in random order) while preserving non-traceability,
     checking tree(G) - 2 - kappa(G) at EVERY step!
  3. Also test all non-traceable graphs with a 2-cut / 3-cut / 4-cut that is NOT
     a clique-join, AND test generalized split graphs where K is NOT a clique!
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


def random_mnt_from_graph(n, adj):
    """Add edges in random order while keeping G non-traceable; track best gap."""
    adj = adj[:]
    non_edges = []
    for u in range(n):
        for v in range(u + 1, n):
            if not ((adj[u] >> v) & 1):
                non_edges.append((u, v))
    random.shuffle(non_edges)

    best_gap = 999
    best_info = None
    best_adj = None

    for u, v in non_edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        if has_hamiltonian_path(n, adj):
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
        else:
            # Check intermediate graph only if connected
            if is_connected_mask(adj, (1 << n) - 1):
                k = vertex_connectivity(n, adj)
                t = largest_induced_tree_size(n, adj)
                gap = t - 2 - k
                if gap < best_gap:
                    best_gap = gap
                    best_info = (k, t, gap)
                    best_adj = adj[:]
                    if gap <= 0:
                        return best_gap, best_info, best_adj

    if is_connected_mask(adj, (1 << n) - 1):
        k = vertex_connectivity(n, adj)
        t = largest_induced_tree_size(n, adj)
        gap = t - 2 - k
        if gap < best_gap:
            best_gap = gap
            best_info = (k, t, gap)
            best_adj = adj[:]
    return best_gap, best_info, best_adj


def build_petersen_minus_1_join():
    """
    Known 1-tough non-traceable constructions!
    1. Take Petersen graph P (10 vertices, hypohamiltonian).
       Wait: Petersen has a Hamiltonian path.
       How do you build a non-traceable graph from Petersen?
       Take TWO copies of P - v (each 9 vertices, traceable, NO Hamiltonian cycle?
       Wait: P - v IS Hamiltonian! Because P is hypohamiltonian!).
       Wait: how do you build a 1-tough non-traceable graph on 11 or 12 or 14 vertices?
       Let's test known constructions:
       (a) Take K_3 (3 vertices: 0,1,2) and 3 copies of K_3? No, that's traceable.
       (b) Take 3 copies of a graph G_i where each G_i is a triangle?
       (c) Take a 3-connected non-traceable graph on 14 vertices:
           e.g. take 2 copies of K_4 minus an edge? No.
       (d) Actually, for n=12..18, we can find 1-tough non-traceable graphs by
           starting from a random 3-regular / 4-regular graph or from an empty graph
           with forbidden toughness < 1!
    """
    pass


def test_random_mnt(n, trials=50):
    best_overall = 999
    best_graph = None
    best_non_trivial = 999
    best_nt_graph = None
    # Track distinct (kappa, tree, m) profiles of MNT graphs
    profiles = {}

    for tr in range(trials):
        # Start from empty graph on n vertices and greedily add random edges
        # without creating a Hamiltonian path!
        adj = [0] * n
        edges_all = [(u, v) for u in range(n) for v in range(u + 1, n)]
        random.shuffle(edges_all)
        for u, v in edges_all:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            if has_hamiltonian_path(n, adj):
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u

        if not is_connected_mask(adj, (1 << n) - 1):
            continue
        k = vertex_connectivity(n, adj)
        t = largest_induced_tree_size(n, adj)
        m = sum(x.bit_count() for x in adj) // 2
        gap = t - 2 - k
        profiles[(k, t, m)] = profiles.get((k, t, m), 0) + 1
        if gap < best_overall:
            best_overall = gap
            best_graph = (k, t, m, adj[:])
        if gap <= 0:
            print(f"!!! COUNTEREXAMPLE FOUND at n={n}: kappa={k}, tree={t}, m={m} !!!")
            return adj

    print(f"n={n:2d} ({trials} random MNT trials) | best gap={best_overall:+d} | distinct (k,t,m)={len(profiles)}")
    # Print top 5 smallest gap profiles
    for (k, t, m), cnt in sorted(profiles.items(), key=lambda kv: (kv[0][1] - 2 - kv[0][0], -kv[0][0]))[:6]:
        print(f"    k={k:2d}, tree={t:2d}, m={m:2d}, gap={t-2-k:+2d}  (seen {cnt}x)")
    return None


if __name__ == "__main__":
    random.seed(42)
    t0 = time.time()
    for n, trials in [(8, 80), (9, 80), (10, 60), (11, 50), (12, 40), (13, 25), (14, 15)]:
        res = test_random_mnt(n, trials=trials)
        if res is not None:
            break
    print(f"Done in {time.time() - t0:.1f}s")
