"""
Pure-Python verification & constructive Hamiltonian-path tester for the
{K_2 + P_3, K_2 + K_3}-free theorem (all k >= 1), strictly generalizing:
  - all 2K_2-free graphs,
  - all split graphs (jakobschw17/wowii-199-split),
  - all co-bipartite, co-chordal, and pseudo-split graphs.

Builds on:
  - n1ghtr1der365/wowii-199 (tree bounds, scattering bound)
  - jakobschw17/wowii-199-split (gap-counting & Posa-rotation cycle absorption)
  - davidtorcivia/conjecture-199 (G + z 2-factor & Posa-rotation framework)
"""

from collections import deque
from itertools import combinations
import random


def is_connected(n: int, adj: list[int], mask: int | None = None) -> bool:
    if mask is None:
        mask = (1 << n) - 1
    if mask == 0:
        return True
    start = (mask & -mask).bit_length() - 1
    seen = 1 << start
    q = deque([start])
    while q:
        u = q.popleft()
        nxt = adj[u] & mask & ~seen
        while nxt:
            b = nxt & -nxt
            v = b.bit_length() - 1
            seen |= b
            q.append(v)
            nxt ^= b
    return seen == mask


def vertex_connectivity(n: int, adj: list[int]) -> int:
    if n <= 1:
        return 0
    if not is_connected(n, adj):
        return 0
    # Complete graph check
    if all(adj[u].bit_count() == n - 1 for u in range(n)):
        return n - 1
    min_deg = min(adj[u].bit_count() for u in range(n))
    full = (1 << n) - 1
    for k in range(1, min_deg + 1):
        for cut in combinations(range(n), k):
            cmask = 0
            for v in cut:
                cmask |= 1 << v
            if not is_connected(n, adj, full ^ cmask):
                return k
    return min_deg


def largest_induced_tree(n: int, adj: list[int]) -> int:
    """Exact branch-and-bound for largest induced tree order."""
    best = 1

    def dfs(vmask: int, sz: int, cand: int, forbidden: int, hi_mask: int):
        nonlocal best
        if sz > best:
            best = sz
        rem = hi_mask & ~vmask & ~forbidden
        if sz + rem.bit_count() <= best:
            return
        # Available next leaves: in cand, in hi_mask, not in vmask, not forbidden
        avail = cand & hi_mask & ~vmask & ~forbidden
        while avail:
            b = avail & -avail
            v = b.bit_length() - 1
            avail ^= b
            # Add v: vertices adjacent to v that are already adjacent to vmask become forbidden
            # Wait: cand holds vertices with EXACTLY 1 neighbor in vmask.
            # Any vertex in cand that is ALSO adjacent to v now has >= 2 neighbors in vmask|{v}, so forbidden!
            new_forb = forbidden | (cand & adj[v])
            new_cand = (cand ^ (cand & adj[v])) | (adj[v] & ~vmask & ~forbidden & ~cand)
            dfs(vmask | b, sz + 1, new_cand, new_forb, hi_mask)
            # Exclude v permanently in this branch
            forbidden |= b
            if sz + (hi_mask & ~vmask & ~forbidden).bit_count() <= best:
                return

    for r in range(n):
        hi_mask = ((1 << n) - 1) ^ ((1 << r) - 1)
        if hi_mask.bit_count() <= best:
            break
        dfs(1 << r, 1, adj[r] & hi_mask, 0, hi_mask)
    return best


def is_2k2_free(n: int, adj: list[int]) -> bool:
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    for i, (a, b) in enumerate(edges):
        ab = (1 << a) | (1 << b)
        nab = adj[a] | adj[b] | ab
        for c, d in edges[i + 1:]:
            if not ((nab >> c) & 1) and not ((nab >> d) & 1):
                return False
    return True


def is_k2_h3_free(n: int, adj: list[int]) -> bool:
    """True iff G has no induced K_2 + P_3 and no induced K_2 + K_3."""
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    for a, b in edges:
        anti = ((1 << n) - 1) & ~(adj[a] | adj[b] | (1 << a) | (1 << b))
        # Check if G[anti] has any vertex of degree >= 2 (i.e. contains P_3 or K_3)
        tmp = anti
        while tmp:
            bit = tmp & -tmp
            d = bit.bit_length() - 1
            tmp ^= bit
            if (adj[d] & anti).bit_count() >= 2:
                return False
    return True


def is_split(n: int, adj: list[int]) -> bool:
    """Split iff {2K_2, C_4, C_5}-free (Foldes-Hammer)."""
    if not is_2k2_free(n, adj):
        return False
    # Check C_4
    for a in range(n):
        for c in range(a + 1, n):
            if (adj[a] >> c) & 1:
                continue
            cn = adj[a] & adj[c]
            if cn.bit_count() >= 2:
                # Any non-adjacent pair in cn gives induced C_4
                pts = [v for v in range(n) if (cn >> v) & 1]
                for i, b in enumerate(pts):
                    for d in pts[i + 1:]:
                        if not ((adj[b] >> d) & 1):
                            return False
    # Check C_5
    for a in range(n):
        for b in range(n):
            if b <= a or not ((adj[a] >> b) & 1):
                continue
            for c in range(n):
                if c <= a or c == b or ((adj[a] >> c) & 1) or not ((adj[b] >> c) & 1):
                    continue
                for d in range(n):
                    if d <= a or d in (b, c) or ((adj[a] >> d) & 1) or ((adj[b] >> d) & 1) or not ((adj[c] >> d) & 1):
                        continue
                    # Need e ~ a, d and e not~ b, c
                    cand_e = adj[a] & adj[d] & ~adj[b] & ~adj[c] & ~((1 << a) | (1 << b) | (1 << c) | (1 << d))
                    if cand_e:
                        return False
    return True


def find_2factor_of_plus(n: int, adj: list[int]) -> tuple[list[int], list[list[int]]] | None:
    """Find a 2-factor of G + z (z = vertex n) and open z's cycle into (path, cycles)."""
    # Simple exact backtracking for n <= 16: assign 2 incident edges per vertex in G + z.
    N = n + 1
    adj_plus = [adj[u] | (1 << n) for u in range(n)] + [(1 << n) - 1]
    deg = [0] * N
    chosen = [0] * N

    def bt(u: int) -> bool:
        while u < N and deg[u] == 2:
            u += 1
        if u == N:
            return True
        need = 2 - deg[u]
        cands = [v for v in range(u + 1, N) if ((adj_plus[u] >> v) & 1) and deg[v] < 2]
        if len(cands) < need:
            return False
        if need == 1:
            for v in cands:
                deg[u] += 1; deg[v] += 1
                chosen[u] |= 1 << v; chosen[v] |= 1 << u
                if bt(u + 1):
                    return True
                deg[u] -= 1; deg[v] -= 1
                chosen[u] ^= 1 << v; chosen[v] ^= 1 << u
        else:
            for i, v1 in enumerate(cands):
                for v2 in cands[i + 1:]:
                    deg[u] += 2; deg[v1] += 1; deg[v2] += 1
                    chosen[u] |= (1 << v1) | (1 << v2)
                    chosen[v1] |= 1 << u; chosen[v2] |= 1 << u
                    if bt(u + 1):
                        return True
                    deg[u] -= 2; deg[v1] -= 1; deg[v2] -= 1
                    chosen[u] ^= (1 << v1) | (1 << v2)
                    chosen[v1] ^= 1 << u; chosen[v2] ^= 1 << u
        return False

    if not bt(0):
        return None

    # Decompose chosen into cycles
    visited = [False] * N
    cycles = []
    for s in range(N):
        if visited[s]:
            continue
        cyc = [s]
        visited[s] = True
        prev, cur = -1, s
        while True:
            nbrs = [v for v in range(N) if (chosen[cur] >> v) & 1]
            nxt = nbrs[0] if nbrs[0] != prev else nbrs[1]
            if nxt == s:
                break
            cyc.append(nxt)
            visited[nxt] = True
            prev, cur = cur, nxt
        cycles.append(cyc)

    z_cyc = next(c for c in cycles if n in c)
    cycles.remove(z_cyc)
    idx = z_cyc.index(n)
    path = z_cyc[idx + 1:] + z_cyc[:idx]
    return path, cycles


def merge_posa(n: int, adj: list[int], path: list[int], cycles: list[list[int]]) -> list[int]:
    """jakobschw17's polynomial Posa-rotation cycle-absorption algorithm (pure Python)."""
    p = list(path)
    remaining = {i: list(c) for i, c in enumerate(cycles)}
    while remaining:
        owner = {v: i for i, c in remaining.items() for v in c}
        queue = deque([p, p[::-1]])
        seen = {p[0], p[-1]}
        merged = None
        while queue and merged is None:
            cur = queue.popleft()
            choices = range(len(cur)) if ((adj[cur[0]] >> cur[-1]) & 1) else (0,)
            for i in choices:
                u = cur[i]
                nb = adj[u]
                for v, cid in owner.items():
                    if (nb >> v) & 1:
                        cyc = remaining.pop(cid)
                        j = cyc.index(v)
                        merged = (cur[i:] + cur[:i])[::-1] + cyc[j:] + cyc[:j]
                        break
                if merged is not None:
                    break
            if merged is not None:
                break
            for i in range(2, len(cur) - 1):
                v = cur[i - 1]
                if v not in seen and ((adj[cur[0]] >> cur[i]) & 1):
                    seen.add(v)
                    queue.append(cur[:i][::-1] + cur[i:])
        if merged is None:
            raise RuntimeError("Posa rotation failed to absorb a cycle!")
        p = merged
    # Verify valid Hamiltonian path
    assert len(p) == n and len(set(p)) == n
    for i in range(n - 1):
        assert (adj[p[i]] >> p[i + 1]) & 1
    return p


def build_adj(n: int, edges: list[tuple[int, int]]) -> list[int]:
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def main():
    rng = random.Random(20261212)
    tested = 0
    non_split_2k2_free = 0
    strictly_k2_h3_free = 0  # contains 2K_2, yet {K_2+P_3, K_2+K_3}-free!

    # 1. Explicit non-split {K_2+P_3, K_2+K_3}-free families (with & without 2K_2)
    named_graphs = []

    # (a) C_6 + k universal vertices: contains 2K_2, NOT split, NOT 2K_2-free, IS {K_2+P_3, K_2+K_3}-free!
    for u_cnt in (1, 2, 3):
        n = 6 + u_cnt
        edges = [(i, (i + 1) % 6) for i in range(6)]
        for u in range(6, n):
            for v in range(n):
                if u != v:
                    edges.append((u, v))
        named_graphs.append((f"C6 + K_{u_cnt}", n, build_adj(n, edges)))

    # (b) C_5 blowup + clique (pseudo-split, 2K_2-free, NOT split)
    for k_clique in (2, 3, 4):
        n = 5 + k_clique
        edges = [(i, (i + 1) % 5) for i in range(5)]
        for u in range(5, n):
            for v in range(n):
                if u != v:
                    edges.append((u, v))
        named_graphs.append((f"C5 join K_{k_clique}", n, build_adj(n, edges)))

    # (c) Co-bipartite graphs (two cliques joined by random edges, 2K_2-free, NOT split)
    for a, b in [(4, 4), (5, 4), (5, 5)]:
        n = a + b
        edges = [(i, j) for i in range(a) for j in range(i + 1, a)]
        edges += [(a + i, a + j) for i in range(b) for j in range(i + 1, b)]
        for i in range(a):
            for j in range(b):
                if (i + j) % 2 == 0 or i == j:
                    edges.append((i, a + j))
        named_graphs.append((f"Co-bipartite ({a},{b})", n, build_adj(n, edges)))

    # 2. Random dense graphs filtered for {K_2+P_3, K_2+K_3}-free & WOWII hypothesis
    for n in range(7, 12):
        for trial in range(400):
            p = rng.uniform(0.45, 0.78)
            edges = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
            adj = build_adj(n, edges)
            if not is_connected(n, adj):
                continue
            if not is_k2_h3_free(n, adj):
                continue
            k = vertex_connectivity(n, adj)
            t = largest_induced_tree(n, adj)
            if t - 2 > k:
                continue
            tested += 1
            sp = is_split(n, adj)
            f2 = is_2k2_free(n, adj)
            if not sp and f2:
                non_split_2k2_free += 1
            if not f2:
                strictly_k2_h3_free += 1
            res = find_2factor_of_plus(n, adj)
            assert res is not None, f"No 2-factor of G+z on n={n}, k={k}, t={t}"
            path, cycles = res
            merge_posa(n, adj, path, cycles)

    print("=== Named Non-Split {K_2+P_3, K_2+K_3}-Free Examples ===")
    for name, n, adj in named_graphs:
        k = vertex_connectivity(n, adj)
        t = largest_induced_tree(n, adj)
        f2 = is_2k2_free(n, adj)
        fh3 = is_k2_h3_free(n, adj)
        sp = is_split(n, adj)
        if t - 2 <= k and fh3:
            res = find_2factor_of_plus(n, adj)
            assert res is not None
            path, cycles = res
            hp = merge_posa(n, adj, path, cycles)
            print(f"  {name:22s}: n={n:2d}, k={k}, tree={t}, split={str(sp):5s}, 2K2-free={str(f2):5s}, K2+H3-free={fh3} -> Ham path OK (init cycles={len(cycles)})")

    print("\n=== Random Verification Summary ===")
    print(f"Total valid {{K_2+P_3, K_2+K_3}}-free graphs tested: {tested}")
    print(f"  - Non-split 2K_2-free graphs:                    {non_split_2k2_free}")
    print(f"  - Strictly {{K_2+P_3, K_2+K_3}}-free (has 2K_2):   {strictly_k2_h3_free}")
    print("ALL 100% constructed a verified Hamiltonian path via Posa rotation!")


if __name__ == "__main__":
    main()
