"""Pure-Python SA to inspect the tightest k=3 longest-path graphs (tree=6)
satisfying Chvatal-Erdos + Lemma B + C_cross + 3-connectivity.
Shows exactly which 6-vertex induced trees are forced and how they sit on P.
"""
import random
import time
from itertools import combinations


def is_k_connected(adj, n, k):
    for v in range(n):
        if adj[v].bit_count() < k:
            return False
    full = (1 << n) - 1
    for cut in combinations(range(n), k - 1):
        cmask = 0
        for v in cut:
            cmask |= 1 << v
        rem = full ^ cmask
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
            return False
    return True


def classify_tree6(adj, verts):
    """Classify a 6-vertex induced tree by its sorted degree sequence."""
    degs = sorted((adj[v] & sum(1 << u for u in verts)).bit_count() for v in verts)
    if degs == [1, 1, 1, 1, 1, 5]:
        return "K_{1,5}"
    if degs == [1, 1, 2, 2, 2, 2]:
        return "P_6"
    if degs == [1, 1, 1, 1, 2, 4]:
        return "S_{3,1}"
    if degs == [1, 1, 1, 1, 3, 3]:
        return "S_{2,2}"
    if degs == [1, 1, 1, 2, 2, 3]:
        # Distinguish broom B_{3,2} (deg-3 has two leaves) vs E-tree T_{1,2,2} (deg-3 has one leaf)
        vmask = sum(1 << u for u in verts)
        v3 = [v for v in verts if (adj[v] & vmask).bit_count() == 3][0]
        leaves_at_v3 = sum(
            1 for u in verts if ((adj[v3] >> u) & 1) and (adj[u] & vmask).bit_count() == 1
        )
        return "Broom" if leaves_at_v3 == 2 else "E-tree"
    return str(degs)


def find_trees_of_size(adj, n, target=6, limit=50):
    """Find up to `limit` induced trees of size `target`."""
    found = []
    full = (1 << n) - 1

    def dfs(verts, vmask, forbidden, cand, hi_mask):
        if len(found) >= limit:
            return
        if len(verts) == target:
            found.append(list(verts))
            return
        rem = hi_mask & ~vmask & ~forbidden
        if len(verts) + rem.bit_count() < target:
            return
        c = cand
        while c:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            nb = adj[v] & ~vmask & ~forbidden
            new_forb = forbidden | (nb & cand)
            new_cand = ((cand ^ lsb) & ~nb) | (nb & ~cand)
            new_cand &= hi_mask
            dfs(verts + [v], vmask | lsb, new_forb, new_cand, hi_mask)
            if len(found) >= limit:
                return
            forbidden |= lsb
            cand ^= lsb

    for v0 in range(n - target + 1):
        mask0 = 1 << v0
        hi_mask = full & ~((1 << (v0 + 1)) - 1)
        cand0 = adj[v0] & hi_mask
        dfs([v0], mask0, mask0, cand0, hi_mask)
        if len(found) >= limit:
            break
    return found


def build_constraints(n, U):
    """Return (fixed_edges, forbidden_edges, cross_pairs, lem_b_triples) for P=0..n-2, w=n-1."""
    w = n - 1
    ell = n - 1
    fixed = set()
    forb = set()
    for i in range(ell - 1):
        fixed.add((i, i + 1))
    Uset = set(U)
    for i in range(ell):
        if i in Uset:
            fixed.add((i, w))
        else:
            forb.add((i, w))

    Iplus = [0] + [u + 1 for u in U] + [w]
    Iminus = [ell - 1] + [u - 1 for u in U] + [w]
    for Iset in (Iplus, Iminus):
        for a, b in combinations(Iset, 2):
            forb.add((min(a, b), max(a, b)))
    forb.add((0, ell - 1))
    for j in range(1, len(U)):
        forb.add((0, U[j] - 1))
    for i in range(len(U) - 1):
        forb.add((U[i] + 1, ell - 1))

    # Crossover forbidden edge pairs
    cross = []
    def add_pair(e1, e2):
        e1 = (min(e1), max(e1))
        e2 = (min(e2), max(e2))
        if e1[0] == e1[1] or e2[0] == e2[1] or e1 == e2:
            return
        if e1 in forb or e2 in forb:
            return
        cross.append((e1, e2))

    for i1 in range(len(U)):
        for i2 in range(i1 + 1, len(U)):
            ui, uj = U[i1], U[i2]
            a, b = ui + 1, uj + 1
            for x in range(ell - 1):
                if ui + 1 <= x <= uj - 1:
                    add_pair((a, x + 1), (b, x))
                elif x <= ui - 1 or x >= uj + 1:
                    add_pair((a, x), (b, x + 1))
            am, bm = ui - 1, uj - 1
            for x in range(ell - 1):
                if ui <= x <= uj - 2:
                    add_pair((am, x + 1), (bm, x))
                elif x <= ui - 2 or x >= uj:
                    add_pair((am, x), (bm, x + 1))
    for x in range(1, ell - 2):
        add_pair((0, x + 1), (ell - 1, x))

    return fixed, forb, cross, Iplus, Iminus


def penalty(adj, n, cross, Iplus, Iminus):
    ell = n - 1
    p = 0
    for (u1, v1), (u2, v2) in cross:
        if ((adj[u1] >> v1) & 1) and ((adj[u2] >> v2) & 1):
            p += 1
    # Lemma B
    for x in range(1, ell - 1):
        if (adj[x - 1] >> (x + 1)) & 1:
            for Iset in (Iplus, Iminus):
                cnt = sum(1 for a in Iset if a != x and ((adj[x] >> a) & 1))
                if cnt >= 2:
                    p += (cnt - 1)
    return p


def search_tight_k3(n, U, steps=4000, seed=0):
    rng = random.Random(seed)
    fixed, forb, cross, Iplus, Iminus = build_constraints(n, U)
    free_edges = []
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in fixed and (i, j) not in forb:
                free_edges.append((i, j))

    adj = [0] * n
    for u, v in fixed:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for u, v in free_edges:
        if rng.random() < 0.45:
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    def score(a):
        pen = penalty(a, n, cross, Iplus, Iminus)
        conn_ok = 0 if is_k_connected(a, n, 3) else 1
        if pen > 0 or conn_ok > 0:
            return 1000 * conn_ok + 200 * pen + 50
        trees = find_trees_of_size(a, n, 6, limit=40)
        return len(trees)

    cur = score(adj)
    best = cur
    best_adj = list(adj)

    for step in range(steps):
        u, v = rng.choice(free_edges)
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u
        ns = score(adj)
        temp = max(0.2, 5.0 * (1.0 - step / steps))
        if ns <= cur or rng.random() < pow(2.71828, -(ns - cur) / temp):
            cur = ns
            if cur < best:
                best = cur
                best_adj = list(adj)
                if best == 0:
                    break
        else:
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    return best, best_adj, Iplus, Iminus


if __name__ == "__main__":
    t0 = time.time()
    for n, U in [(10, (1, 4, 7)), (10, (2, 4, 6)), (11, (2, 5, 8)), (12, (2, 5, 8))]:
        best_s = 999999
        best_a = None
        for s in range(6):
            sc, ba, Ip, Im = search_tight_k3(n, U, steps=3000, seed=10 * n + s)
            if sc < best_s:
                best_s = sc
                best_a = ba
        print(f"=== n={n}, U={U}: min # of 6-trees = {best_s} ===")
        if best_s < 50:
            trees = find_trees_of_size(best_a, n, 6, limit=50)
            counts = {}
            for tr in trees:
                nm = classify_tree6(best_a, tr)
                counts[nm] = counts.get(nm, 0) + 1
            print(f"  Tree types: {counts}")
            for tr in trees[:5]:
                nm = classify_tree6(best_a, tr)
                print(f"    {nm:8s}: {tr}")
            # Print key degrees
            w = n - 1
            print(f"  N(v0)={[v for v in range(n) if (best_a[0]>>v)&1]}, N(v_l)={[v for v in range(n) if (best_a[n-2]>>v)&1]}")
    print(f"Done in {time.time() - t0:.2f}s")
