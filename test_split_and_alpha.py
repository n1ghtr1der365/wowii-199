"""
Targeted push on WOWII #199:
  1. Test split graphs G = K_s +_B I with |K|=s, |I|=s+1 where B=(K,I) is
     NON-TRACEABLE (hence G is non-traceable!) and:
       - kappa(G) >= k  (in particular deg_K(x) >= k for all x in I)
       - deg_I(u) <= k + 1 for all u in K
       - |N_I(u) symdiff N_I(v)| <= k for all u, v in K.
     Wait: if ALL three hold AND B is non-traceable, we have an INSTANT
     COUNTEREXAMPLE to WOWII #199!!
  2. Also test: for general graphs, what is the maximum possible value of
     kappa(G) - (tree(G) - 2) among non-traceable graphs with alpha(G) >= kappa(G) + 2?
     Specifically, try to build graphs with LARGE alpha(G) and SMALL tree(G)
     via simulated annealing WITHOUT requiring non-traceability first, then check
     non-traceability!
"""

import random
import time
from probe_wowii199 import (
    is_connected_mask,
    vertex_connectivity,
    has_hamiltonian_path,
    largest_induced_tree_size,
    adj_from_edges,
)


def split_tree_size(s, m, k_masks):
    """
    Exact tree(G) for a split graph G = K_s + I_m where k_masks[u] is the bitmask
    of neighbors of u in I (for u in 0..s-1).
    Any induced tree T has |T cap K| in {0, 1, 2}:
      - 0: size <= 1
      - 1: size = 1 + popcount(k_masks[u])
      - 2: size = 2 + popcount(k_masks[u] ^ k_masks[v])
    (Assuming K is a clique and I is an independent set!)
    """
    best = 1
    for u in range(s):
        c = 1 + k_masks[u].bit_count()
        if c > best:
            best = c
    for u in range(s):
        mu = k_masks[u]
        for v in range(u + 1, s):
            c = 2 + (mu ^ k_masks[v]).bit_count()
            if c > best:
                best = c
    return best


def bipartite_has_ham_path(s, m, k_masks):
    """
    Exact check whether bipartite graph (K_s, I_m) with m = s + 1 has a Hamiltonian path
    (which must start in I, end in I, and alternate I - K - I - ... - I).
    Uses DP over K-subsets: dp[k_mask] = bitmask of I-vertices reachable?
    Wait: easier to do DP over K-subsets + current I-vertex:
    Actually for s <= 10, let's do standard Held-Karp on the bipartite graph:
    Since we visit I_0 -> K_1 -> I_1 -> ... -> K_s -> I_s, we track (used_K, used_I) — too big.
    Better: backtracking with Hall/degree pruning! For s <= 12 it's super fast if we
    check for existence (stops on first path found!).
    """
    assert m == s + 1
    # Build I -> K adjacency
    i_adj = [0] * m
    for u in range(s):
        mask = k_masks[u]
        while mask:
            lsb = mask & -mask
            x = lsb.bit_length() - 1
            i_adj[x] |= 1 << u
            mask ^= lsb

    full_k = (1 << s) - 1
    full_i = (1 << m) - 1

    # Quick necessary condition: every vertex of K must have degree >= 2 in I!
    for u in range(s):
        if k_masks[u].bit_count() < 2:
            return False
    # Every vertex of I must have degree >= 1 in K!
    for x in range(m):
        if i_adj[x] == 0:
            return False

    # Backtracking: state is (cur_i, rem_k, rem_i)
    # Try starting from lowest-degree I vertices first
    i_order = sorted(range(m), key=lambda x: i_adj[x].bit_count())

    def dfs_from_i(x, rem_k, rem_i):
        if rem_k == 0:
            return rem_i == 0
        # Choose next u in K adjacent to x
        cand_k = i_adj[x] & rem_k
        while cand_k:
            lsb_k = cand_k & -cand_k
            u = lsb_k.bit_length() - 1
            nxt_rem_k = rem_k ^ lsb_k
            # From u, choose next y in I adjacent to u
            cand_i = k_masks[u] & rem_i
            while cand_i:
                lsb_i = cand_i & -cand_i
                y = lsb_i.bit_length() - 1
                if dfs_from_i(y, nxt_rem_k, rem_i ^ lsb_i):
                    return True
                cand_i ^= lsb_i
            cand_k ^= lsb_k
        return False

    for x in i_order:
        if dfs_from_i(x, full_k, full_i ^ (1 << x)):
            return True
    return False


def test_split_s_plus_1():
    print("=== Searching split graphs |K|=s, |I|=s+1 with tree(G) <= k+2 and NON-TRACEABLE ===")
    # For each (k, s), generate bipartite graphs where:
    #   each x in I has degree >= k in K
    #   each u in K has degree <= k+1 in I
    #   |N(u) ^ N(v)| <= k for all u, v in K
    # AND test if ANY of them is non-traceable!
    for k in range(2, 7):
        for s in range(k + 1, 2 * k + 1):
            m = s + 1
            valid_tree_count = 0
            nontraceable_count = 0
            # Try structured & random constructions
            for trial in range(2000):
                # Start with each x in I picking k neighbors in K (or biased to create bottlenecks!)
                k_masks = [0] * s
                if trial < 1000:
                    # Biased: try to make a subset of K have low degree or clustered edges
                    # Pick a random permutation/weight on K
                    weights = [random.uniform(0.1, 1.0) for _ in range(s)]
                    for x in range(m):
                        # Sample k distinct vertices of K weighted
                        pool = list(range(s))
                        chosen = []
                        w = weights[:]
                        for _ in range(k):
                            tot = sum(w)
                            r = random.random() * tot
                            acc = 0.0
                            for idx, val in enumerate(w):
                                acc += val
                                if acc >= r:
                                    chosen.append(pool.pop(idx))
                                    w.pop(idx)
                                    break
                        for u in chosen:
                            k_masks[u] |= 1 << x
                else:
                    # Uniform random k-subset of K for each x in I
                    for x in range(m):
                        for u in random.sample(range(s), k):
                            k_masks[u] |= 1 << x

                t = split_tree_size(s, m, k_masks)
                if t <= k + 2:
                    valid_tree_count += 1
                    if not bipartite_has_ham_path(s, m, k_masks):
                        # Check exact connectivity of the split graph!
                        n = s + m
                        adj = [0] * n
                        full_k = (1 << s) - 1
                        for u in range(s):
                            adj[u] = (full_k ^ (1 << u)) | (k_masks[u] << s)
                            mk = k_masks[u]
                            while mk:
                                lsb = mk & -mk
                                x = lsb.bit_length() - 1
                                adj[s + x] |= 1 << u
                                mk ^= lsb
                        kk = vertex_connectivity(n, adj)
                        if t - 2 <= kk:
                            nontraceable_count += 1
                            print(f"!!! COUNTEREXAMPLE FOUND: k={k}, s={s}, m={m}, kappa={kk}, tree={t} !!!")
                            print("k_masks:", [bin(x) for x in k_masks])
                            return
            if valid_tree_count > 0:
                print(f"  k={k}, s={s:2d}, m={m:2d}: {valid_tree_count:4d} graphs with tree<={k+2}, {nontraceable_count} non-traceable")


if __name__ == "__main__":
    random.seed(123)
    t0 = time.time()
    test_split_s_plus_1()
    print(f"Done in {time.time() - t0:.1f}s")
