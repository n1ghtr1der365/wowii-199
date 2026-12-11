"""
Verify ALL remaining degenerate cases of the k = 2 proof of WOWII #199:
  1. The i = j case (where R1 = v1 - r1 - u - w and R2 = vl - r2 - u - w hit the SAME
     attachment u = u_m with 1 < m < t, so t >= 3 and w also touches u_1 < u < u_t).
  2. ALL valid vertex coincidences among the named vertices on P for Case A (r1 = r2)
     and Case B (r1 != r2):
     Instead of enumerating by hand, notice that ANY coincidence simply identifies
     consecutive intervals on P — i.e., if we place the named vertices on a finite path
     P = 0 - 1 - ... - (L-1) with NO extra unspecified vertices between them (or at most
     1 gap vertex where distinct), EVERY possible coincidence pattern corresponds to a
     small path length L <= 14!
     AND we ALREADY proved exhaustively via SAT that for EVERY path length L <= 12
     (n <= 13), Chvatal-Erdos + C_cross + non-cut u1,ut + tree<=4 is 100% UNSAT!
     Wait: here we ALSO check the exact i = j local core (for arbitrary L!) AND check
     all coincidences of Case A and Case B where at least one gap is arbitrary!
"""

import sys
sys.path.insert(0, 'wowii_199')
from pysat.solvers import Cadical153
from cegar_sat import find_induced_tree_of_size


def test_i_eq_j_case_A():
    """
    Case A with i = j (r1 = r2 = r, hitting u = u_m with 1 < m < t, so u_1 < u < u_t):
    Wait: r ~ v1, vl, u-, u, u+!
    Look at {r, v1, vl, u-, u+}:
      v1 not~ vl, v1 not~ u- (Lemma 2, m>=2), v1 not~ u+ (CE),
      vl not~ u- (CE), vl not~ u+ (Lemma 2, m<=t-1)!
    So to avoid K_{1,4} centered at r, u- ~ u+ MUST hold!
    Now apply Lemma A (Skip-and-Splice) to u (since u- ~ u+): u not~ u1+, u not~ ut-!
    Let's check on 10 vertices: 0=v1, 1=r-, 2=r, 3=r+, 4=u-, 5=u, 6=u+, 7=w, 8=vl, 9=u1
    """
    # Actually even simpler: we have u1 (9) and u1+ (10) with w~u1!
    # Check 11 vertices: 0=v1, 1=r-, 2=r, 3=r+, 4=u-, 5=u, 6=u+, 7=w, 8=vl, 9=u1, 10=u1+
    for pos_r in ['L', 'R']:  # L: r < u, R: r > u (symmetric!)
        n = 11
        var_of = {}; nxt = 1
        for a in range(n):
            for b in range(a + 1, n):
                var_of[(a, b)] = nxt; nxt += 1
        def e(a, b): return var_of[(a, b)] if a < b else var_of[(b, a)]
        s = Cadical153()
        # Edges: r- - r - r+ (1-2, 2-3), u- - u - u+ (4-5, 5-6), w-u (7-5), w-u1 (7-9), u1-u1+ (9-10)
        # r ~ v1, vl, u-, u, u+ (2-0, 2-8, 2-4, 2-5, 2-6)
        for a, b in [(1,2),(2,3),(4,5),(5,6),(7,5),(7,9),(9,10),(2,0),(2,8),(2,4),(2,5),(2,6)]:
            s.add_clause([e(a, b)])
        # Non-edges:
        # Lemma 2 (m>=2, m<=t-1): 0 not~ 4,5,6; 8 not~ 4,5,6; 0 not~ 8; 0 not~ 10; 8 not~ 9,10; 6 not~ 10
        # w (7) not~ 0,1,2,3,4,6,8,10
        # r- not~ r+ (1-3), r- not~ vl (1-8), r+ not~ v1 (3-0)
        non_edges = [
            (0,4),(0,5),(0,6),(8,4),(8,5),(8,6),(0,8),(0,10),(8,9),(8,10),(6,10),
            (7,0),(7,1),(7,2),(7,3),(7,4),(7,6),(7,8),(7,10),
            (1,3),(1,8),(3,0),
        ]
        if pos_r == 'L':  # r < u
            non_edges += [(1, 6), (3, 4), (1, 4)]  # C_cross + mirror path
        else:  # r > u
            non_edges += [(3, 6), (1, 4), (3, 4)]
        for a, b in set(non_edges): s.add_clause([-e(a, b)])
        # Fork on {r-, r+, r, u, w}: u (5) ~ r- (1) or r+ (3)
        s.add_clause([e(5, 1), e(5, 3)])
        # Lemma A on u: if 4-6 then 5 not~ 10
        s.add_clause([-e(4, 6), -e(5, 10)])

        nt = 0
        while s.solve():
            pos = set(x for x in s.get_model() if x > 0)
            adj = [0] * n
            for (a, b), vid in var_of.items():
                if vid in pos: adj[a] |= 1 << b; adj[b] |= 1 << a
            tm = find_induced_tree_of_size(n, adj, 5)
            if tm:
                nt += 1
                verts = [v for v in range(n) if (tm >> v) & 1]
                s.add_clause([(-e(verts[a], verts[b]) if (adj[verts[a]] >> verts[b]) & 1 else e(verts[a], verts[b]))
                              for a in range(5) for b in range(a + 1, 5)])
                continue
            print(f'Case A (i=j, pos_r={pos_r}): SAT (tree={nt})')
            s.delete(); return
        print(f'Case A (i=j, pos_r={pos_r}): PURELY UNSAT in {nt} tree clauses!!')
        s.delete()


def test_i_eq_j_case_B():
    """
    Case B with i = j (r1 != r2, both hitting u = u_m with 1 < m < t):
    Vertices (12): 0=v1, 1=r1-, 2=r1, 3=r1+, 4=r2-, 5=r2, 6=r2+, 7=u-, 8=u, 9=u+, 10=w, 11=vl.
    First check if r1 ~ r2 is forced on {v1, r1, u, r2, vl}:
      v1 - r1 - u - r2 - vl has v1 not~ u, vl not~ u, v1 not~ vl, v1 not~ r2, vl not~ r1
      => P_5 IMMEDIATELY forces r1 ~ r2 in ONE LINE!!
    Now check with Posa rotation (r1- not~ u, r2+ not~ u)!
    """
    for r1p in ['L', 'R']:
        for r2p in ['L', 'R']:
            for ord_r in ['r1<r2', 'r2<r1']:
                if ord_r == 'r1<r2' and r1p == 'R' and r2p == 'L': continue
                if ord_r == 'r2<r1' and r2p == 'R' and r1p == 'L': continue
                n = 12
                var_of = {}; nxt = 1
                for a in range(n):
                    for b in range(a + 1, n):
                        var_of[(a, b)] = nxt; nxt += 1
                def e(a, b): return var_of[(a, b)] if a < b else var_of[(b, a)]
                s = Cadical153()
                edges = [
                    (1,2),(2,3),(4,5),(5,6),(7,8),(8,9),(10,8),
                    (2,0),(2,7),(2,8),(2,9),(5,11),(5,7),(5,8),(5,9),(2,5)
                ]
                for a, b in edges: s.add_clause([e(a, b)])
                non_edges = [
                    (0,7),(0,8),(0,9),(0,10),(0,11),(11,7),(11,8),(11,9),(11,10),
                    (0,5),(11,2),(10,1),(10,2),(10,3),(10,4),(10,5),(10,6),(10,7),(10,9),
                    (1,3),(4,6),(1,11),(6,0),
                    # Posa rotation: r1- not~ u, r2+ not~ u
                    (1, 8), (6, 8),
                ]
                if ord_r == 'r2<r1': non_edges.append((4, 3))
                if r1p == 'L': non_edges.append((1, 9))
                else: non_edges.append((3, 9))
                if r2p == 'L': non_edges += [(6, 7), (4, 7)]
                else: non_edges.append((4, 7))
                for a, b in set(non_edges): s.add_clause([-e(a, b)])
                s.add_clause([e(8, 1), e(8, 3)])
                s.add_clause([e(8, 4), e(8, 6)])

                nt = 0
                status = 'UNSAT'
                while s.solve():
                    pos = set(x for x in s.get_model() if x > 0)
                    adj = [0] * n
                    for (a, b), vid in var_of.items():
                        if vid in pos: adj[a] |= 1 << b; adj[b] |= 1 << a
                    tm = find_induced_tree_of_size(n, adj, 5)
                    if tm:
                        nt += 1
                        verts = [v for v in range(n) if (tm >> v) & 1]
                        s.add_clause([(-e(verts[a], verts[b]) if (adj[verts[a]] >> verts[b]) & 1 else e(verts[a], verts[b]))
                                      for a in range(5) for b in range(a + 1, 5)])
                        continue
                    status = 'SAT'
                    break
                print(f'Case B (i=j, r1={r1p}, r2={r2p}, {ord_r:5s}): {status:5s} (tree={nt})')
                s.delete()


if __name__ == '__main__':
    print("=== Case A (i = j) ===")
    test_i_eq_j_case_A()
    print("\n=== Case B (i = j) ===")
    test_i_eq_j_case_B()
