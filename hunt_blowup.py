"""Pure-Python hunt for a counterexample to WOWII #199 via clique-blowups H[K_m].

Theorem: For any non-complete graph H with tree(H) >= 2 and any m >= 1:
  - tree(H[K_m]) = tree(H)
  - kappa(H[K_m]) = m * kappa(H)
  - H[K_m] is traceable  <=>  H has a spanning m-walk (visiting each vertex 1..m times).
So ANY k0-connected H with NO spanning m-walk and tree(H) <= m*k0 + 2
immediately DISPROVES WOWII #199 (via G = H[K_m] with kappa = m*k0).
"""
import random
import time
from itertools import combinations


def is_k_connected(adj, n, k):
    """Exact check whether G is k-connected."""
    if n <= k:
        return False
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


def largest_induced_tree(adj, n, stop_at=None):
    """Exact size of largest induced tree via canonical branching."""
    best = 1
    full = (1 << n) - 1

    def dfs(vmask, sz, forbidden, cand, min_v, hi_mask):
        nonlocal best
        if sz > best:
            best = sz
            if stop_at is not None and best >= stop_at:
                return
        # Valid upper bound: sz + number of non-forbidden vertices > min_v
        rem = hi_mask & ~vmask & ~forbidden
        if sz + rem.bit_count() <= best:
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
            dfs(vmask | lsb, sz + 1, new_forb, new_cand, min_v, hi_mask)
            if stop_at is not None and best >= stop_at:
                return
            forbidden |= lsb
            cand ^= lsb

    for v0 in range(n):
        if n - v0 <= best:
            break
        mask0 = 1 << v0
        hi_mask = full & ~((1 << (v0 + 1)) - 1)
        cand0 = adj[v0] & hi_mask
        dfs(mask0, 1, mask0, cand0, v0, hi_mask)
        if stop_at is not None and best >= stop_at:
            return best
    return best


def has_spanning_2walk(adj, n):
    """Exact check whether H has a spanning 2-walk (each vertex visited 1 or 2 times).
    Uses DFS with memoization over (u, mask1, mask2) where:
      mask1 = vertices visited >= 1 time
      mask2 = vertices visited == 2 times
    """
    full = (1 << n) - 1
    # Quick necessary condition: no cutset S with c(H-S) >= 2|S| + 2
    # Quick sufficient check: Hamiltonian path
    # Exact DFS with visited state cache
    seen = set()

    def dfs(u, m1, m2):
        if m1 == full:
            return True
        state = (u, m1, m2)
        if state in seen:
            return False
        seen.add(state)
        # Prefer unvisited neighbors first for fast positive exit
        nb_unvis = adj[u] & ~m1
        while nb_unvis:
            lsb = nb_unvis & -nb_unvis
            v = lsb.bit_length() - 1
            nb_unvis ^= lsb
            if dfs(v, m1 | lsb, m2):
                return True
        # Then neighbors visited once (not yet twice)
        nb_once = adj[u] & m1 & ~m2
        while nb_once:
            lsb = nb_once & -nb_once
            v = lsb.bit_length() - 1
            nb_once ^= lsb
            if dfs(v, m1, m2 | lsb):
                return True
        return False

    # Order start vertices by lowest degree first
    order = sorted(range(n), key=lambda v: adj[v].bit_count())
    for s in order:
        if dfs(s, 1 << s, 0):
            return True
    return False


def make_non_2walk_seed(n):
    """Build a 2-connected graph on n vertices with NO spanning 2-walk:
    K_{2, 6} + extra vertices, or 2-vertex cut separating >= 6 components."""
    # Start with K_{2, n-2} (for n >= 8: 2 cut vertices, n-2 >= 6 isolated vertices -> no 2-walk!)
    adj = [0] * n
    for u in (0, 1):
        for v in range(2, n):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def sa_hunt_2walk(n, steps=4000, seed=42):
    """Simulated annealing on 2-connected non-2-walk graphs minimizing tree(H)."""
    rng = random.Random(seed)
    adj = make_non_2walk_seed(n)
    assert is_k_connected(adj, n, 2)
    assert not has_spanning_2walk(adj, n)
    cur_tree = largest_induced_tree(adj, n)
    best_tree = cur_tree
    best_adj = list(adj)

    # Also track edge count to encourage denser graphs (smaller tree)
    edges = sum(x.bit_count() for x in adj) // 2

    for step in range(steps):
        u = rng.randrange(n)
        v = rng.randrange(n)
        if u == v:
            continue
        had = (adj[u] >> v) & 1
        # Toggle edge
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u

        # Must remain 2-connected and have NO spanning 2-walk
        if had:
            # Removing an edge can only break 2-connectivity, never create a 2-walk
            ok = is_k_connected(adj, n, 2)
        else:
            # Adding an edge preserves 2-connectivity, might create a 2-walk
            ok = not has_spanning_2walk(adj, n)

        if not ok:
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
            continue

        new_tree = largest_induced_tree(adj, n)
        new_edges = edges + (-1 if had else 1)
        # Accept if tree decreases, or equal tree with more edges (or small SA temp)
        temp = max(0.05, 1.0 * (1.0 - step / steps))
        delta = (new_tree - cur_tree) - 0.02 * (new_edges - edges)
        if delta <= 0 or rng.random() < pow(2.71828, -delta / temp):
            cur_tree = new_tree
            edges = new_edges
            if cur_tree < best_tree:
                best_tree = cur_tree
                best_adj = list(adj)
                if best_tree <= 6:
                    return best_tree, best_adj
        else:
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    return best_tree, best_adj


def brute_largest_induced_tree(adj, n):
    best = 1
    for mask in range(1, 1 << n):
        k = mask.bit_count()
        if k <= best:
            continue
        # Check edges == k - 1 and connected
        edges = 0
        m = mask
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            edges += (adj[u] & mask).bit_count()
        if edges != 2 * (k - 1):
            continue
        start = (mask & -mask).bit_length() - 1
        vis = 1 << start
        q = [start]
        while q:
            u = q.pop()
            nb = adj[u] & mask & ~vis
            while nb:
                lsb = nb & -nb
                vis |= lsb
                q.append(lsb.bit_length() - 1)
                nb ^= lsb
        if vis == mask:
            best = k
    return best


if __name__ == "__main__":
    # Self-test largest_induced_tree against brute force on 20 random graphs
    rng = random.Random(0)
    for t in range(20):
        tn = 9
        tadj = [0] * tn
        for i in range(tn):
            for j in range(i + 1, tn):
                if rng.random() < 0.4:
                    tadj[i] |= 1 << j
                    tadj[j] |= 1 << i
        assert largest_induced_tree(tadj, tn) == brute_largest_induced_tree(tadj, tn), "BUG in largest_induced_tree!"
    print("Self-test PASSED (20/20 exact match with brute-force).")

    t0 = time.time()
    print("Hunting for 2-connected H with NO spanning 2-walk and tree(H) <= 6")
    for n in (8, 9, 10, 11):
        best_overall = 999
        for s in range(3):
            bt, badj = sa_hunt_2walk(n, steps=1200, seed=100 * n + s)
            if bt < best_overall:
                best_overall = bt
            if bt <= 6:
                bt_exact = brute_largest_induced_tree(badj, n)
                print(f"!!! VERIFIED COUNTEREXAMPLE at n={n}, tree(H)={bt_exact} !!!")
                print(badj)
                break
        print(f"  n={n:2d}: best tree(H) = {best_overall} (target <= 6)")
    print(f"Done in {time.time() - t0:.2f}s")
