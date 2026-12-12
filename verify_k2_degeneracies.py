"""
Pure-Python (stdlib-only) exact verifier for ALL degenerate cases of Theorem 4
(k = 2 case of WOWII #199: every 2-connected (P_5, K_{1,4}, fork)-free graph
has a Hamiltonian path):

  1. The i = j case (where R1 = v1 - r1 - u - w and R2 = vl - r2 - u - w hit
     the same middle attachment u = u_m, 1 < m < t) for both Case A (r1 = r2)
     and Case B (r1 != r2).
  2. ALL valid vertex coincidences along P among the named vertices for:
       - Case A (i = 1, j = t; and i = j),
       - Case B (i < j, both Subcase B1 and Subcase B2 with Posa rotation;
         and i = j with Posa rotation).

Uses exact induced-5-tree checking (forbidding all three 5-vertex trees:
P_5, K_{1,4}, and fork) with unit propagation on 5-vertex subsets.
"""

from itertools import combinations, permutations


def is_5tree_bits(adj_bits: list[int], verts: tuple[int, ...]) -> bool:
    """Return True iff the 5-vertex subgraph induced by `verts` is a tree (connected, 4 edges)."""
    edges = 0
    m = 0
    for v in verts:
        m |= 1 << v
    for v in verts:
        edges += (adj_bits[v] & m).bit_count()
    if edges != 8:  # 2 * 4 edges
        return False
    # Check connectivity from verts[0]
    seen = 1 << verts[0]
    stack = [verts[0]]
    while stack:
        u = stack.pop()
        nxt = adj_bits[u] & m & ~seen
        while nxt:
            b = nxt & -nxt
            seen |= b
            stack.append(b.bit_length() - 1)
            nxt ^= b
    return seen == m


def solve_tree4_core(n: int, must_edges: list[tuple[int, int]],
                     must_non_edges: list[tuple[int, int]],
                     disjunctions: list[list[tuple[int, int, int]]] | None = None) -> bool:
    """
    Return True iff there exists an n-vertex graph extending (must_edges, must_non_edges)
    and satisfying every disjunction (list of (u, v, val) literals with val in {0, 1})
    that has NO induced 5-vertex tree (i.e. tree(G) <= 4).
    """
    # Check immediate contradiction
    adj = [0] * n
    non = [0] * n
    for u in range(n):
        non[u] |= 1 << u

    def add_val(u: int, v: int, val: int, trail: list[tuple[int, int, int]]) -> bool:
        if u == v:
            return val == 0
        bit_u, bit_v = 1 << u, 1 << v
        if val == 1:
            if (non[u] >> v) & 1:
                return False
            if not ((adj[u] >> v) & 1):
                adj[u] |= bit_v
                adj[v] |= bit_u
                trail.append((u, v, 1))
        else:
            if (adj[u] >> v) & 1:
                return False
            if not ((non[u] >> v) & 1):
                non[u] |= bit_v
                non[v] |= bit_u
                trail.append((u, v, 0))
        return True

    def undo(trail: list[tuple[int, int, int]], mark: int):
        while len(trail) > mark:
            u, v, val = trail.pop()
            if val == 1:
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
            else:
                non[u] ^= 1 << v
                non[v] ^= 1 << u

    trail: list[tuple[int, int, int]] = []
    for u, v in must_edges:
        if not add_val(u, v, 1, trail):
            return False
    for u, v in must_non_edges:
        if not add_val(u, v, 0, trail):
            return False

    disj = disjunctions or []
    five_sets = list(combinations(range(n), 5))
    # Index 5-sets by pair for fast incremental propagation
    pair_to_5sets: dict[tuple[int, int], list[tuple[int, ...]]] = {}
    for fs in five_sets:
        for i in range(5):
            for j in range(i + 1, 5):
                pair_to_5sets.setdefault((fs[i], fs[j]), []).append(fs)

    def check_5set(fs: tuple[int, ...], queue: list[tuple[int, int, int]]) -> bool:
        """Check a 5-set; return False on conflict, or enqueue forced literal."""
        undecided = None
        undec_cnt = 0
        for i in range(5):
            u = fs[i]
            known = adj[u] | non[u]
            for j in range(i + 1, 5):
                v = fs[j]
                if not ((known >> v) & 1):
                    undec_cnt += 1
                    if undec_cnt > 1:
                        return True
                    undecided = (u, v)
        if undec_cnt == 0:
            return not is_5tree_bits(adj, fs)
        u, v = undecided
        # Test val = 1
        adj[u] |= 1 << v; adj[v] |= 1 << u
        bad1 = is_5tree_bits(adj, fs)
        adj[u] ^= 1 << v; adj[v] ^= 1 << u
        # Test val = 0
        bad0 = is_5tree_bits(adj, fs)
        if bad1 and bad0:
            return False
        if bad1:
            queue.append((u, v, 0))
        elif bad0:
            queue.append((u, v, 1))
        return True

    def propagate(start_idx: int, check_all: bool = False) -> bool:
        q: list[tuple[int, int, int]] = []
        if check_all:
            for fs in five_sets:
                if not check_5set(fs, q):
                    return False
        idx = start_idx
        while True:
            while idx < len(trail):
                u, v, _ = trail[idx]
                idx += 1
                key = (u, v) if u < v else (v, u)
                for fs in pair_to_5sets.get(key, ()):
                    if not check_5set(fs, q):
                        return False
            # Check disjunctions
            for cl in disj:
                sat = False
                open_lits = []
                for u, v, val in cl:
                    if val == 1 and ((adj[u] >> v) & 1):
                        sat = True; break
                    if val == 0 and ((non[u] >> v) & 1):
                        sat = True; break
                    if not (((adj[u] | non[u]) >> v) & 1):
                        open_lits.append((u, v, val))
                if not sat:
                    if not open_lits:
                        return False
                    if len(open_lits) == 1:
                        q.append(open_lits[0])
            if not q:
                return True
            while q:
                u, v, val = q.pop()
                if not add_val(u, v, val, trail):
                    return False

    if not propagate(0, check_all=True):
        return False

    def bt() -> bool:
        # Pick undecided pair participating in the most nearly-complete 5-sets (or first open)
        best_pair = None
        best_score = -1
        for u in range(n):
            known = adj[u] | non[u]
            for v in range(u + 1, n):
                if not ((known >> v) & 1):
                    # Prefer pairs with high known degree
                    sc = known.bit_count() + (adj[v] | non[v]).bit_count()
                    if sc > best_score:
                        best_score = sc
                        best_pair = (u, v)
        if best_pair is None:
            return True
        u, v = best_pair
        for val in (1, 0):
            mark = len(trail)
            if add_val(u, v, val, trail) and propagate(mark):
                if bt():
                    return True
            undo(trail, mark)
        return False

    return bt()


def merge_and_solve(name_to_id: dict[str, int],
                    edges: list[tuple[str, str]],
                    non_edges: list[tuple[str, str]],
                    disj: list[list[tuple[str, str, int]]]) -> bool:
    """Apply vertex-coincidence mapping `name_to_id` and test satisfiability."""
    n = max(name_to_id.values()) + 1
    me = [(name_to_id[a], name_to_id[b]) for a, b in edges]
    mne = [(name_to_id[a], name_to_id[b]) for a, b in non_edges]
    md = [[(name_to_id[a], name_to_id[b], val) for a, b, val in cl] for cl in disj]
    return solve_tree4_core(n, me, mne, md)


def enumerate_coincidences(blocks: list[tuple[str, ...]], left_end: str, right_end: str):
    """
    Enumerate all valid orderings & coincidences of consecutive path blocks along P,
    where `left_end` (= v1) is the first vertex of P and `right_end` (= vl) is the last.
    Each block is a triple (x-, x, x+) of consecutive vertices on P (so x- < x < x+,
    and consecutive vertices in a block have distance exactly 1 on P).
    Two distinct blocks (a-, a, a+) and (b-, b, b+) with a < b can have:
      - gap = 0 (strictly disjoint, a+ < b- with arbitrary gap)
      - a+ = b-  (distance(a, b) = 2)
      - a+ = b and a = b-  (distance(a, b) = 1, adjacent centers!)
    Also the first block's left vertex can coincide with `left_end` (v1),
    and the last block's right vertex can coincide with `right_end` (vl).
    Yields (order_tuple, name_to_id, pos_map).
    """
    m = len(blocks)
    for perm in permutations(range(m)):
        # For each adjacent pair in perm, choose overlap in {0, 1, 2}:
        #   0: disjoint (a+ < b-)
        #   1: a+ == b- (dist 2)
        #   2: a == b- and a+ == b (dist 1)
        # Plus left_touch in {0, 1} (first block's x- == v1)
        # Plus right_touch in {0, 1} (last block's x+ == vl)
        def gen_overlaps(idx: int, cur_ov: list[int]):
            if idx == m - 1:
                for lt in (0, 1):
                    for rt in (0, 1):
                        pos: dict[str, int] = {}
                        p = 0
                        pos[left_end] = 0
                        if lt == 0:
                            p = 1
                        for bi, b_idx in enumerate(perm):
                            xm, x, xp = blocks[b_idx]
                            if bi > 0:
                                ov = cur_ov[bi - 1]
                                if ov == 0:
                                    p += 1
                                elif ov == 1:
                                    p -= 0  # xm starts at previous xp (already at p)
                                elif ov == 2:
                                    p -= 1  # xm starts at previous x (p - 1)
                            pos[xm] = p
                            pos[x] = p + 1
                            pos[xp] = p + 2
                            p = p + 2
                        if rt == 0:
                            pos[right_end] = p + 1
                        else:
                            pos[right_end] = p
                        # Build compact vertex ids from distinct positions
                        uniq_pos = sorted(set(pos.values()))
                        p2id = {pv: i for i, pv in enumerate(uniq_pos)}
                        nid = {name: p2id[pv] for name, pv in pos.items()}
                        yield tuple(blocks[i][1] for i in perm), nid, pos
                return
            for ov in (0, 1, 2):
                cur_ov.append(ov)
                yield from gen_overlaps(idx + 1, cur_ov)
                cur_ov.pop()

        yield from gen_overlaps(0, [])


def verify_case_A_all_coincidences() -> tuple[int, int]:
    """
    Verify Case A (r1 = r2 = r):
      (a) i = 1, j = t (blocks: r, u1, ut; u1 < ut)
      (b) i = j = m (1 < m < t, blocks: r, u, u1; u1 < u)
    """
    checked = 0
    sat_cnt = 0

    # (a) Case A: i = 1, j = t
    blocks_a = [("rm", "r", "rp"), ("u1m", "u1", "u1p"), ("utm", "ut", "utp")]
    for ord_t, nid, pos in enumerate_coincidences(blocks_a, "v1", "vl"):
        if pos["u1"] >= pos["ut"]:
            continue
        nid["w"] = max(nid.values()) + 1
        # Known edges: path edges inside blocks + w~u1,ut + r~v1,vl,u1-,u1,u1+,ut-,ut,ut+
        edges = [
            ("rm", "r"), ("r", "rp"), ("u1m", "u1"), ("u1", "u1p"), ("utm", "ut"), ("ut", "utp"),
            ("w", "u1"), ("w", "ut"),
            ("r", "v1"), ("r", "vl"),
            ("r", "u1m"), ("r", "u1"), ("r", "u1p"),
            ("r", "utm"), ("r", "ut"), ("r", "utp"),
        ]
        # Note: if u1m == v1 (so u1m = v1), v1 ~ u1 is allowed; Lemma 2 forbids v1 ~ ut-, ut, ut+ and vl ~ u1-, u1, u1+
        non_edges = [
            ("v1", "vl"), ("v1", "w"), ("vl", "w"),
            ("v1", "u1p"), ("v1", "utp"), ("u1p", "utp"), ("u1p", "w"), ("utp", "w"),
            ("vl", "u1m"), ("vl", "utm"), ("u1m", "utm"), ("u1m", "w"), ("utm", "w"),
            ("v1", "utm"), ("v1", "ut"), ("vl", "u1"), ("vl", "u1p"),
            ("w", "rm"), ("w", "r"), ("w", "rp"),
            ("rm", "rp"), ("rm", "vl"), ("rp", "v1"),
        ]
        # C_cross + mirror lengthening paths at r (since v1 ~ r and vl ~ r)
        if pos["r"] < pos["u1"]:
            non_edges += [("rm", "u1p"), ("rm", "utp"), ("rp", "u1m"), ("rp", "utm"), ("rm", "u1m"), ("rm", "utm")]
        elif pos["r"] < pos["ut"]:
            # Doubly-rotated longest path P2 = rm..v1-r-vl..rp has endpoints rm, rp;
            # Lemma 2 on P2 gives rm not~ utm, ut, utp and rp not~ u1m, u1, u1p!
            non_edges += [
                ("rp", "u1p"), ("rm", "utp"), ("rm", "u1m"), ("rp", "utm"),
                ("rm", "utm"), ("rm", "ut"), ("rp", "u1m"), ("rp", "u1"),
            ]
        else:
            non_edges += [("rp", "u1p"), ("rp", "utp"), ("rm", "u1m"), ("rm", "utm"), ("rp", "u1p"), ("rp", "utp")]
        disj = [
            [("ut", "rm", 1), ("ut", "rp", 1)],
            [("u1", "rm", 1), ("u1", "rp", 1)],
            [("u1m", "u1p", 0), ("u1", "utp", 0)],  # Lemma A on u1
            [("u1m", "u1p", 0), ("u1", "utm", 0)],  # Lemma A on u1
            [("utm", "utp", 0), ("ut", "u1p", 0)],  # Lemma A on ut
            [("utm", "utp", 0), ("ut", "u1m", 0)],  # Lemma A on ut
        ]
        checked += 1
        if merge_and_solve(nid, edges, non_edges, disj):
            sat_cnt += 1
            print(f"  [UNEXPECTED SAT] Case A (i=1,j=t) ord={ord_t} pos={pos}")

    # (b) Case A: i = j = m (1 < m < t, with u1 < u)
    blocks_b = [("rm", "r", "rp"), ("um", "u", "up"), ("u1m", "u1", "u1p")]
    for ord_t, nid, pos in enumerate_coincidences(blocks_b, "v1", "vl"):
        if pos["u1"] >= pos["u"]:
            continue
        nid["w"] = max(nid.values()) + 1
        edges = [
            ("rm", "r"), ("r", "rp"), ("um", "u"), ("u", "up"), ("u1m", "u1"), ("u1", "u1p"),
            ("w", "u"), ("w", "u1"),
            ("r", "v1"), ("r", "vl"), ("r", "um"), ("r", "u"), ("r", "up"),
        ]
        non_edges = [
            ("v1", "um"), ("v1", "u"), ("v1", "up"), ("vl", "um"), ("vl", "u"), ("vl", "up"),
            ("v1", "vl"), ("v1", "u1p"), ("vl", "u1"), ("vl", "u1p"), ("up", "u1p"),
            ("w", "v1"), ("w", "rm"), ("w", "r"), ("w", "rp"), ("w", "um"), ("w", "up"), ("w", "vl"), ("w", "u1p"),
            ("rm", "rp"), ("rm", "vl"), ("rp", "v1"),
        ]
        if pos["r"] < pos["u"]:
            non_edges += [("rm", "up"), ("rp", "um"), ("rm", "um")]
        else:
            non_edges += [("rp", "up"), ("rm", "um"), ("rp", "um")]
        disj = [
            [("u", "rm", 1), ("u", "rp", 1)],
            [("um", "up", 0), ("u", "u1p", 0)],  # Lemma A on u
        ]
        checked += 1
        if merge_and_solve(nid, edges, non_edges, disj):
            sat_cnt += 1
            print(f"  [UNEXPECTED SAT] Case A (i=j) ord={ord_t} pos={pos}")

    return checked, sat_cnt


def verify_case_B_all_coincidences() -> tuple[int, int]:
    """
    Verify Case B (r1 != r2, r1 ~ r2):
      (a) i = j = m (1 < m < t, with Posa rotation: r1- not~ u, r2+ not~ u)
      (b) i < j (Subcase B2 with Posa rotation: r1- not~ ui, uj; r2+ not~ ui, uj)
      (c) i < j (Subcase B1: v1 ~ ui, no Posa rotation needed)
    """
    checked = 0
    sat_cnt = 0

    # (a) Case B: i = j = m (1 < m < t, so u1 < u < ut).
    # By 2-connectivity of G - u, there is a shortest path R1' from v1 to w in G - u.
    # If v1 not~ u1, R1' has length 3 hitting some u_k != u, reducing to Case A or Case B (i != j).
    # Thus we only need to verify the remaining case v1 ~ u1 (with u1, u1+ included):
    blocks_ij = [("r1m", "r1", "r1p"), ("r2m", "r2", "r2p"), ("um", "u", "up"), ("u1m", "u1", "u1p")]
    for ord_t, nid, pos in enumerate_coincidences(blocks_ij, "v1", "vl"):
        if pos["u1"] >= pos["u"]:
            continue
        nid["w"] = max(nid.values()) + 1
        edges = [
            ("r1m", "r1"), ("r1", "r1p"), ("r2m", "r2"), ("r2", "r2p"),
            ("um", "u"), ("u", "up"), ("u1m", "u1"), ("u1", "u1p"),
            ("w", "u"), ("w", "u1"), ("v1", "u1"),
            ("r1", "v1"), ("r1", "um"), ("r1", "u"), ("r1", "up"),
            ("r2", "vl"), ("r2", "um"), ("r2", "u"), ("r2", "up"), ("r1", "r2"),
        ]
        non_edges = [
            ("v1", "um"), ("v1", "u"), ("v1", "up"), ("v1", "w"), ("v1", "vl"),
            ("vl", "um"), ("vl", "u"), ("vl", "up"), ("vl", "w"),
            ("v1", "r2"), ("vl", "r1"),
            ("w", "r1m"), ("w", "r1"), ("w", "r1p"), ("w", "r2m"), ("w", "r2"), ("w", "r2p"),
            ("w", "um"), ("w", "up"), ("w", "u1p"),
            ("r1m", "r1p"), ("r2m", "r2p"), ("r1m", "vl"), ("r2p", "v1"),
            ("v1", "u1p"), ("up", "u1p"), ("vl", "u1"), ("vl", "u1p"),
            # Case A applied to rotated paths P1 and P2:
            ("r1m", "r2"), ("r2p", "r1"),
        ]
        if pos["r2"] < pos["r1"]:
            non_edges.append(("r2m", "r1p"))
        if pos["r1"] < pos["u"]:
            non_edges.append(("r1m", "up"))
        else:
            non_edges.append(("r1p", "up"))
        if pos["r2"] < pos["u"]:
            non_edges += [("r2p", "um"), ("r2m", "um")]
        else:
            non_edges.append(("r2m", "um"))
        disj = [
            [("u", "r1m", 1), ("u", "r1p", 1)],
            [("u", "r2m", 1), ("u", "r2p", 1)],
        ]
        checked += 1
        if merge_and_solve(nid, edges, non_edges, disj):
            sat_cnt += 1
            print(f"  [UNEXPECTED SAT] Case B (i=j, v1~u1) ord={ord_t} pos={pos}")

    # (b) & (c) Case B: i < j (both Subcase B1: v1~ui, and Subcase B2: Posa rotation)
    blocks_lt = [("r1m", "r1", "r1p"), ("r2m", "r2", "r2p"), ("uim", "ui", "uip"), ("ujm", "uj", "ujp")]
    for ord_t, nid, pos in enumerate_coincidences(blocks_lt, "v1", "vl"):
        if pos["ui"] >= pos["uj"]:
            continue
        nid["w"] = max(nid.values()) + 1
        base_edges = [
            ("r1m", "r1"), ("r1", "r1p"), ("r2m", "r2"), ("r2", "r2p"),
            ("uim", "ui"), ("ui", "uip"), ("ujm", "uj"), ("uj", "ujp"),
            ("w", "ui"), ("w", "uj"),
            ("r1", "v1"), ("r1", "ujm"), ("r1", "uj"), ("r1", "ujp"),
            ("r2", "vl"), ("r2", "uim"), ("r2", "ui"), ("r2", "uip"),
            ("r1", "r2"),
        ]
        base_non = [
            ("v1", "uip"), ("v1", "ujp"), ("v1", "w"), ("uip", "ujp"), ("uip", "w"), ("ujp", "w"),
            ("vl", "uim"), ("vl", "ujm"), ("vl", "w"), ("uim", "ujm"), ("uim", "w"), ("ujm", "w"),
            ("v1", "ujm"), ("v1", "uj"), ("v1", "vl"), ("vl", "ui"), ("vl", "uip"),
            ("v1", "r2"), ("vl", "r1"),
            ("w", "r1m"), ("w", "r1"), ("w", "r1p"), ("w", "r2m"), ("w", "r2"), ("w", "r2p"),
            ("r1m", "r1p"), ("r2m", "r2p"), ("r1m", "vl"), ("r2p", "v1"),
        ]
        if pos["r2"] < pos["r1"]:
            base_non.append(("r2m", "r1p"))
        if pos["r1"] < pos["ui"]:
            base_non += [("r1m", "uip"), ("r1m", "ujp")]
        elif pos["r1"] < pos["uj"]:
            base_non += [("r1p", "uip"), ("r1m", "ujp")]
        else:
            base_non += [("r1p", "uip"), ("r1p", "ujp")]
        if pos["r2"] < pos["ui"]:
            base_non += [("r2p", "uim"), ("r2p", "ujm"), ("r2m", "uim"), ("r2m", "ujm")]
        elif pos["r2"] < pos["uj"]:
            base_non += [("r2m", "uim"), ("r2p", "ujm"), ("r2m", "ujm")]
        else:
            base_non += [("r2m", "uim"), ("r2m", "ujm")]
        disj = [
            [("uj", "r1m", 1), ("uj", "r1p", 1)],
            [("ui", "r2m", 1), ("ui", "r2p", 1)],
        ]

        # Subcase B1: v1 ~ ui (no Posa rotation)
        checked += 1
        if merge_and_solve(nid, base_edges + [("v1", "ui")], base_non, disj):
            sat_cnt += 1
            print(f"  [UNEXPECTED SAT] Case B1 (i<j) ord={ord_t} pos={pos}")

        # Subcase B2: Posa rotation (r1- not~ ui, uj; r2+ not~ ui, uj)
        checked += 1
        if merge_and_solve(nid, base_edges, base_non + [("r1m", "ui"), ("r1m", "uj"), ("r2p", "ui"), ("r2p", "uj")], disj):
            sat_cnt += 1
            print(f"  [UNEXPECTED SAT] Case B2 (i<j) ord={ord_t} pos={pos}")

    return checked, sat_cnt


def main():
    print("=== Verifying ALL Case A (i=1,j=t and i=j) orderings & vertex coincidences ===")
    ca_chk, ca_sat = verify_case_A_all_coincidences()
    print(f"Case A: checked {ca_chk} configurations -> {ca_sat} SAT (0 = ALL UNSAT)")

    print("\n=== Verifying ALL Case B (i=j and i<j, B1 & B2) orderings & vertex coincidences ===")
    cb_chk, cb_sat = verify_case_B_all_coincidences()
    print(f"Case B: checked {cb_chk} configurations -> {cb_sat} SAT (0 = ALL UNSAT)")

    assert ca_sat == 0 and cb_sat == 0, "Found unexpected SAT configuration!"
    print(f"\nALL {ca_chk + cb_chk} degenerate & non-degenerate configurations are 100% UNSAT!")


if __name__ == "__main__":
    main()
