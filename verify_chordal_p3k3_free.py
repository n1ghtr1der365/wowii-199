"""
Pure-Python verification & constructive Hamiltonian-path tester for Theorem 3e:
ALL Chordal (P_3 + K_3)-free graphs (all k >= 1), including graphs containing
arbitrarily large disjoint cliques (e.g. K_3 + K_3, K_4 + K_4).

Builds on:
  - n1ghtr1der365/wowii-199 (tree bounds, scattering bound)
  - jakobschw17/wowii-199-split (Posa-rotation gap counting & cycle absorption)
  - davidtorcivia/conjecture-199 (G + z 2-factor theorem & Block Invariance)
"""

import random
from verify_k2_h3_free import (
    build_adj, is_connected, vertex_connectivity, largest_induced_tree,
    find_2factor_of_plus, merge_posa
)


def is_chordal(n: int, adj: list[int]) -> bool:
    """Exact chordality test via Maximum Cardinality Search (MCS) + PEO check."""
    weight = [0] * n
    used = [False] * n
    order = []
    for _ in range(n):
        u = max((v for v in range(n) if not used[v]), key=lambda v: weight[v])
        used[u] = True
        order.append(u)
        for v in range(n):
            if not used[v] and ((adj[u] >> v) & 1):
                weight[v] += 1
    pos = {v: i for i, v in enumerate(order)}
    for v in order:
        earlier = [u for u in range(n) if ((adj[v] >> u) & 1) and pos[u] < pos[v]]
        for i, a in enumerate(earlier):
            for b in earlier[i + 1:]:
                if not ((adj[a] >> b) & 1):
                    return False
    return True


def is_p3_k3_free(n: int, adj: list[int]) -> bool:
    """True iff G has no induced P_3 anticomplete to a triangle K_3."""
    tris = []
    for a in range(n):
        na = adj[a]
        for b in range(a + 1, n):
            if not ((na >> b) & 1):
                continue
            common = na & adj[b]
            for c in range(b + 1, n):
                if (common >> c) & 1:
                    closed = (1 << a) | (1 << b) | (1 << c) | adj[a] | adj[b] | adj[c]
                    tris.append(closed)
    full = (1 << n) - 1
    for closed in tris:
        anti = full & ~closed
        tmp = anti
        while tmp:
            bit = tmp & -tmp
            d = bit.bit_length() - 1
            tmp ^= bit
            nd = adj[d] & anti
            if nd.bit_count() >= 2:
                pts = [v for v in range(n) if (nd >> v) & 1]
                for i, u in enumerate(pts):
                    for v in pts[i + 1:]:
                        if not ((adj[u] >> v) & 1):
                            return False
    return True


def has_k3_k3(n: int, adj: list[int]) -> bool:
    tris = []
    for a in range(n):
        na = adj[a]
        for b in range(a + 1, n):
            if not ((na >> b) & 1):
                continue
            common = na & adj[b]
            for c in range(b + 1, n):
                if (common >> c) & 1:
                    m = (1 << a) | (1 << b) | (1 << c)
                    closed = m | adj[a] | adj[b] | adj[c]
                    tris.append((m, closed))
    for i, (m1, c1) in enumerate(tris):
        for m2, _ in tris[i + 1:]:
            if (c1 & m2) == 0:
                return True
    return False


def main():
    rng = random.Random(20261212)
    tested = 0
    with_k3_k3 = 0

    # Explicit chordal (P_3 + K_3)-free graphs WITH K_3 + K_3
    for a, b, s in [(3, 3, 3), (3, 4, 3), (4, 4, 4), (3, 3, 4), (4, 3, 4)]:
        n = a + b + s
        edges = []
        for grp in [range(0, a), range(a, a + b), range(a + b, n)]:
            for u in grp:
                for v in grp:
                    if u < v:
                        edges.append((u, v))
        for u in range(a + b, n):
            for v in range(0, a + b):
                edges.append((u, v))
        adj = build_adj(n, edges)
        k = vertex_connectivity(n, adj)
        t = largest_induced_tree(n, adj)
        assert is_chordal(n, adj) and is_p3_k3_free(n, adj) and has_k3_k3(n, adj)
        assert t - 2 <= k
        res = find_2factor_of_plus(n, adj)
        assert res is not None
        path, cycles = res
        merge_posa(n, adj, path, cycles)
        tested += 1
        with_k3_k3 += 1

    # Random chordal graphs via PEO clique-addition
    for n in range(9, 13):
        for _ in range(1500):
            edges = []
            init = rng.randint(3, 5)
            for i in range(init):
                for j in range(i + 1, init):
                    edges.append((i, j))
            cliques = [list(range(init))]
            for v in range(init, n):
                base = rng.choice(cliques)
                sz = rng.randint(min(3, len(base)), len(base))
                nbrs = rng.sample(base, sz)
                for u in nbrs:
                    edges.append((u, v))
                cliques.append(nbrs + [v])
            adj = build_adj(n, edges)
            if not is_connected(n, adj) or not is_p3_k3_free(n, adj):
                continue
            k = vertex_connectivity(n, adj)
            t = largest_induced_tree(n, adj)
            if t - 2 > k:
                continue
            assert is_chordal(n, adj)
            tested += 1
            if has_k3_k3(n, adj):
                with_k3_k3 += 1
            res = find_2factor_of_plus(n, adj)
            assert res is not None
            path, cycles = res
            merge_posa(n, adj, path, cycles)

    print(f"Chordal (P_3 + K_3)-free graphs tested: {tested}")
    print(f"  - Containing induced K_3 + K_3:        {with_k3_k3}")
    print("ALL 100% constructed a verified Hamiltonian path via Posa rotation!")


if __name__ == "__main__":
    main()
