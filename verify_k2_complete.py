"""
Systematic verification of Case B (r1 != r2, r1 ~ r2) for the k = 2 case of WOWII #199:
  Every 2-connected (P_5, K_{1,4}, fork)-free graph has a Hamiltonian path.

Already proved (Lemmas 1-5):
  - Longest path P = v_1 - ... - v_l, w in C subseteq G - V(P), N_P(w) = {u_1 < ... < u_t} (t >= 2).
  - Lemma 2: v_1 not~ u_j, u_j-, u_j+ (j >= 2); v_l not~ u_i, u_i-, u_i+ (i <= t-1); v_1 not~ v_l.
  - Lemma 3: R_1 = v_1 - r_1 - u_j - w (j >= 2) in G - u_1, R_2 = v_l - r_2 - u_i - w (i <= t-1) in G - u_t,
             with r_1, r_2 in V(P) \ {v_1, v_l}, r_1 ~ {v_1, u_j-, u_j, u_j+}, r_2 ~ {v_l, u_i-, u_i, u_i+},
             r_1- not~ r_1+, r_2- not~ r_2+, w not~ {r_1-, r_1, r_1+, r_2-, r_2, r_2+}.
  - Lemma 4 (Case A, r_1 = r_2): CLOSED (UNSAT in all cases).
  - Lemma 5 (Case B, r_1 != r_2, v_1 not~ r_2, v_l not~ r_1): r_1 ~ r_2 is FORCED!

Here we check Case B on the local 15-vertex core:
  0=v1, 1=r1-, 2=r1, 3=r1+, 4=r2-, 5=r2, 6=r2+,
  7=ui-, 8=ui, 9=ui+, 10=uj-, 11=uj, 12=uj+, 13=w, 14=vl
(and also the i = j subcase where ui = uj, 12 vertices!)
using ONLY:
  - Chvatal-Erdos (I+ and I-)
  - Lemma 2 + Lemma 3 + Lemma 5 (r1 ~ r2)
  - 1-line Hamiltonian-cycle-of-P non-edges (r1- not~ vl, r2+ not~ v1, and if r2 < r1: r2- not~ r1+)
  - C_cross applied to (v1, uj+) at r1, (vl, ui-) at r2, and (v1, ui+) at r1, (vl, uj-) at r2!
"""

import sys
sys.path.insert(0, 'wowii_199')
from pysat.solvers import Cadical153
from cegar_sat import find_induced_tree_of_size


def test_case_B_15(r1_pos, r2_pos, order_r1_r2, i_eq_1=True, j_eq_t=True):
    """
    r1_pos in {'L', 'M', 'R'} relative to (ui, uj): L: r1 < ui, M: ui < r1 < uj, R: r1 > uj.
    r2_pos in {'L', 'M', 'R'} relative to (ui, uj).
    order_r1_r2 in {'r1<r2', 'r2<r1'}.
    """
    n = 15
    var_of = {}
    nxt = 1
    for u in range(n):
        for v in range(u + 1, n):
            var_of[(u, v)] = nxt
            nxt += 1
    def e(u, v): return var_of[(u, v)] if u < v else var_of[(v, u)]
    s = Cadical153()

    # Known edges:
    # r1- - r1 - r1+ (1-2, 2-3), r2- - r2 - r2+ (4-5, 5-6)
    # ui- - ui - ui+ (7-8, 8-9), uj- - uj - uj+ (10-11, 11-12)
    # w - ui (13-8), w - uj (13-11)
    # r1 ~ v1, uj-, uj, uj+ (2-0, 2-10, 2-11, 2-12)
    # r2 ~ vl, ui-, ui, ui+ (5-14, 5-7, 5-8, 5-9)
    # r1 ~ r2 (2-5)
    edges = [
        (1,2),(2,3),(4,5),(5,6),(7,8),(8,9),(10,11),(11,12),
        (13,8),(13,11),(2,0),(2,10),(2,11),(2,12),(5,14),(5,7),(5,8),(5,9),(2,5)
    ]
    for u, v in edges:
        s.add_clause([e(u, v)])

    # Known non-edges:
    non_edges = [
        # I+ = {0, 9, 12, 13}, I- = {14, 7, 10, 13}
        (0,9),(0,12),(0,13),(9,12),(9,13),(12,13),
        (14,7),(14,10),(14,13),(7,10),(7,13),(10,13),
        # Lemma 2 + v1 not~ vl
        (0,10),(0,11),(0,14),(14,8),(14,9),
        # Case B: v1 not~ r2, vl not~ r1
        (0,5),(14,2),
        # w not~ r1-, r1, r1+, r2-, r2, r2+
        (13,1),(13,2),(13,3),(13,4),(13,5),(13,6),
        # Lemma B: r1- not~ r1+, r2- not~ r2+
        (1,3),(4,6),
        # 1-line Hamiltonian cycle of P non-edges:
        # r1 ~ v1 => r1- not~ vl (else v1 - r1 - ... - vl - r1- - ... - v1)
        # r2 ~ vl => r2+ not~ v1 (else v1 - r2+ - ... - vl - r2 - ... - v1)
        (1, 14), (6, 0),
    ]
    if not i_eq_1:
        non_edges += [(0, 7), (0, 8)]
    if not j_eq_t:
        non_edges += [(14, 11), (14, 12)]
    if order_r1_r2 == 'r2<r1':
        # r2- not~ r1+ (else v1..r2- - r1+..vl - r2..r1 - v1 is a Ham cycle of P!)
        non_edges.append((4, 3))

    # C_cross at r1 (since v1 ~ r1):
    # If r1 < ui: r1- not~ ui+ (9), r1- not~ uj+ (12)
    # If ui < r1 < uj: r1+ not~ ui+ (9), r1- not~ uj+ (12)
    # If r1 > uj: r1+ not~ ui+ (9), r1+ not~ uj+ (12)
    if r1_pos == 'L':
        non_edges += [(1, 9), (1, 12)]
    elif r1_pos == 'M':
        non_edges += [(3, 9), (1, 12)]
    else:
        non_edges += [(3, 9), (3, 12)]

    # C_cross at r2 (since vl ~ r2):
    # If r2 < ui: r2+ not~ ui- (7), r2+ not~ uj- (10), AND r2- not~ ui- (7), r2- not~ uj- (10)!
    #   (Recall: w-ui-ui+..-vl-r2-r2+..-ui--r2--..-v1 has length l+1 whenever r2 < ui-!!)
    # If ui < r2 < uj: r2- not~ ui- (7), r2+ not~ uj- (10), AND r2- not~ uj- (10)!
    # If r2 > uj: r2- not~ ui- (7), r2- not~ uj- (10)
    if r2_pos == 'L':
        non_edges += [(6, 7), (6, 10), (4, 7), (4, 10)]
    elif r2_pos == 'M':
        non_edges += [(4, 7), (6, 10), (4, 10)]
    else:
        non_edges += [(4, 7), (4, 10)]

    # Symmetric path w-uj-uj-..-v1-r1-r1-..-uj+-r1+-..-vl whenever r1 > uj+!
    # Wait: check! If r1 > uj+: w - uj - uj- - ... - v1 - r1 - r1- - ... - uj+ - r1+ - ... - vl!
    # YES! That visits ALL of P + w => if r1 > uj+, r1+ not~ uj+ (already in R above!),
    # AND if r1 > ui+, r1+ not~ ui+ (already in M, R above!)!

    for u, v in set(non_edges):
        s.add_clause([-e(u, v)])

    # Fork-forced clauses from Lemma 3:
    s.add_clause([e(11, 1), e(11, 3)])  # uj ~ r1- or r1+
    s.add_clause([e(8, 4), e(8, 6)])    # ui ~ r2- or r2+

    # Lemma A (Skip-and-Splice on ui and uj):
    # If ui- ~ ui+ (7-9), then ui (8) NOT adj to uj- (10), uj+ (12), v1 (0), vl (14)
    for t_v in [10, 12, 0, 14]:
        s.add_clause([-e(7, 9), -e(8, t_v)])
    # If uj- ~ uj+ (10-12), then uj (11) NOT adj to ui- (7), ui+ (9), v1 (0), vl (14)
    for t_v in [7, 9, 0, 14]:
        s.add_clause([-e(10, 12), -e(11, t_v)])

    # C_cross for (ui+, uj+) = (9, 12) at edges (r1-, r1), (r1, r1+), (r2-, r2), (r2, r2+):
    # For x < ui: ui+ (9) ~ x and uj+ (12) ~ x+ forbidden!
    # For ui+ < x < uj: ui+ (9) ~ x+ and uj+ (12) ~ x forbidden!
    # For x > uj+: ui+ (9) ~ x and uj+ (12) ~ x+ forbidden!
    for pos_x, xm, x, xp in [(r1_pos, 1, 2, 3), (r2_pos, 4, 5, 6)]:
        if pos_x in ('L', 'R'):
            s.add_clause([-e(9, xm), -e(12, x)])
            s.add_clause([-e(9, x), -e(12, xp)])
        else:  # M: ui < x < uj
            s.add_clause([-e(9, x), -e(12, xm)])
            s.add_clause([-e(9, xp), -e(12, x)])
    # Symmetrically C_cross for (ui-, uj-) = (7, 10):
    # For x < ui-: ui- (7) ~ x+ and uj- (10) ~ x forbidden!
    # For ui < x < uj-: ui- (7) ~ x and uj- (10) ~ x+ forbidden!
    # For x > uj: ui- (7) ~ x+ and uj- (10) ~ x forbidden!
    for pos_x, xm, x, xp in [(r1_pos, 1, 2, 3), (r2_pos, 4, 5, 6)]:
        if pos_x in ('L', 'R'):
            s.add_clause([-e(7, x), -e(10, xm)])
            s.add_clause([-e(7, xp), -e(10, x)])
        else:  # M
            s.add_clause([-e(7, xm), -e(10, x)])
            s.add_clause([-e(7, x), -e(10, xp)])

    nt = 0
    while s.solve():
        pos = set(x for x in s.get_model() if x > 0)
        adj = [0] * n
        for (u, v), vid in var_of.items():
            if vid in pos:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        tm = find_induced_tree_of_size(n, adj, 5)
        if tm:
            nt += 1
            verts = [v for v in range(n) if (tm >> v) & 1]
            s.add_clause([(-e(verts[a], verts[b]) if (adj[verts[a]] >> verts[b]) & 1 else e(verts[a], verts[b]))
                          for a in range(5) for b in range(a + 1, 5)])
            continue
        s.delete()
        return ('SAT', nt, adj)
    s.delete()
    return ('UNSAT', nt, None)


if __name__ == '__main__':
    print("=== Testing Case B (r1 != r2, i < j, i=1, j=t) across ALL valid (r1_pos, r2_pos, order) ===")
    pos_idx = {'L': 0, 'M': 1, 'R': 2}
    sat_cases = []
    for r1p in ['L', 'M', 'R']:
        for r2p in ['L', 'M', 'R']:
            for ord_r in ['r1<r2', 'r2<r1']:
                if ord_r == 'r1<r2' and pos_idx[r1p] > pos_idx[r2p]:
                    continue
                if ord_r == 'r2<r1' and pos_idx[r2p] > pos_idx[r1p]:
                    continue
                status, nt, adj = test_case_B_15(r1p, r2p, ord_r, i_eq_1=True, j_eq_t=True)
                print(f"  r1={r1p}, r2={r2p}, {ord_r:5s} -> {status:5s} (tree={nt})")
                if status == 'SAT':
                    sat_cases.append((r1p, r2p, ord_r, adj))
    print(f"\nTotal SAT cases: {len(sat_cases)}")
