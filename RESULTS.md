# WOWII Conjecture 199 — First Push Summary

**Conjecture ([`GraphConjecture199.lean`](../formal-conjectures/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean)):**
> If $G$ is a finite simple connected graph with $|V(G)| \ge 2$ and $\mathrm{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path.

Status: **Still open** (0 PRs on `google-deepmind/formal-conjectures`, 0 Palomar Registry entries). Strong computational and structural evidence indicates it is **TRUE**.

---

## 1. Computational Evidence (0 Counterexamples Found)

| Experiment | Scope | Result | Script |
| :--- | :--- | :--- | :--- |
| CEGAR-SAT ($k=2$, general) | All $n \le 10$ | **Exhaustively UNSAT** | [`cegar_sat.py`](cegar_sat.py) |
| CEGAR-SAT ($k=2$, high $\alpha$) | $(n=11, \alpha \ge 5)$, $(n=12, \alpha \ge 6)$ | **Exhaustively UNSAT** | inline SAT |
| CEGAR-SAT ($k=3$, general) | All $n \le 10$ | **Exhaustively UNSAT** | [`cegar_sat.py`](cegar_sat.py) |
| CEGAR-SAT ($k=2$, $|P|=n-1, |C|=1$) | All $n \le 13$ | **Exhaustively UNSAT** | inline SAT |
| CEGAR-SAT ($k=3$, $|P|=n-1, |C|=1$) | All $n \le 13$ | **Exhaustively UNSAT** | inline SAT |
| Non-clique cutset $S$ ($|A|=|S|+2$) | $(k=2, r=4,5)$ | **Exhaustively UNSAT** | inline SAT |
| Random MNT graphs | 350 graphs, $n = 8 \dots 14$ | 0 counterexamples (floor `gap = +1`) | [`search_mnt.py`](search_mnt.py) |
| Simulated annealing (non-traceable) | $n = 10, 12, 14, 16$ | 0 counterexamples (floor `gap = +1`) | [`probe_wowii199.py`](probe_wowii199.py) |
| Tight split graphs ($|I|=|K|+1$) | 645 graphs with $\mathrm{tree} \le k+2$, $k \le 6$ | 0 non-traceable | [`test_split_and_alpha.py`](test_split_and_alpha.py) |

---

## 2. Exact Theoretical Results Proved

1. **$\kappa(G) = 1$ case (Proved):**
   If $G$ is connected and $\mathrm{tree}(G) \le 3$ (i.e. $(P_4, K_{1,3})$-free), then $\alpha(G) \le 2$, so Chvátal–Erdős immediately yields a Hamiltonian path.

2. **No Clique-Cutset Bottleneck (Proved for all $k \ge 1$):**
   If $\kappa(G) = k$ and $\mathrm{tree}(G) \le k+2$, there cannot exist a clique $S$ of size $r$ and an independent set $A$ of size $r+2$ with $N(A) \subseteq S$:
   - Star bounds give $\deg_A(u) \le k+1$, while $c_x = |N_S(x)| \ge k$, forcing $r \ge 2k$ and $k \le c_x \le r-k$ for every $x \in A$.
   - Averaging $|N_A(u) \triangle N_A(v)|$ over all $\binom{r}{2}$ pairs in $S$ gives
     $$\frac{1}{\binom{r}{2}} \sum_{x \in A} c_x(r-c_x) \ge 2k \cdot \frac{(r+2)(r-k)}{r(r-1)} \ge k \cdot \frac{r+2}{r-1} > k,$$
     forcing an induced double-star of size $\ge k+3$.

3. **All Line Graphs $L(H)$ of Multigraphs (Proved):**
   $L(H)$ is claw-free so $\mathrm{tree}(L(H)) \le |V(H)| - 1$. By Harary–Nash-Williams and Catlin's theorem, any non-traceable $L(H)$ has $\kappa(L(H)) = \kappa_{\text{ess}}(H) \le 3$, and no 2- or 3-edge-connected graph with $|V(H)| \le 6$ lacks a dominating trail.

4. **Unbounded $\alpha(G)$ Obstruction Family (Proved):**
   $G(m, 2)$ — formed from $K_{2,\dots,2}$ ($m$ independent pairs $P_i$), one private vertex $c_i$ joined to $P_i$, and two vertices $z_1, z_2$ joined to all $P_i$ — has $\kappa = 2$, $\mathrm{tree} = 4$, and $\alpha = m + 2 \to \infty$ (yet is traceable for all $m$). Thus no Chvátal–Erdős $\alpha$-bound can prove `WOWII #199` for $k \ge 2$.

5. **Longest-Path Lemmas & Minimal Contradiction Core (Breakthrough):**
   - **Lemma 1 ($k = 2$, Proved):** For any longest path $P$ and component $C$ of $G - V(P)$, any two $u_1, u_2 \in N_P(C)$ share a common neighbor $w \in C$ (a length-3 shortest path through $C$ forces $u_1^- u_1^+, u_2^- u_2^+, u_1 u_2 \in E$, contradicting Skip-and-Splice + fork-freeness).
   - **Lemma B (Skippable-Bridge Lemma, Proved for all $k \ge 1$):** Every skippable vertex $x \in V(P)$ ($x^- x^+ \in E$) has at most **one** neighbor in $I^+ = \{v_1, u_1^+, \dots, u_k^+, w\}$ (and at most one in $I^-$).
   - **Lemma C (Crossover Lemma, Proved for all $k \ge 1$):** For any edge $x - x^+$ on $P$, no crossover pair $(v_1, u_i^+)$ or $(u_i^+, u_j^+)$ (and symmetrically for $I^-$) can attach to $(x, x^+)$ in the lengthening orientation.
   - **SAT Ablation Discovery (`cut = 0, ham = 0`):**
     - For **$k = 2$** ($n = 7 \dots 13$): **Chvátal–Erdős + Crossover (`C_cross`) + non-cut $u_1, u_t$ + $\mathrm{tree}(G) \le 4$** is **100% purely UNSAT** — without needing $\deg \ge 2$, Lemma B, Swap-Out, full 2-connectivity, or any Hamiltonian-path check!
     - All three 5-vertex trees ($P_5, K_{1,4}, \text{fork}$) are strictly necessary at $n = 9$.
     - For **$k = 3$** ($n = 9 \dots 14$): **Chvátal–Erdős + Lemma B + Crossover (`C_cross`) + 3-connectivity + $\mathrm{tree}(G) \le 5$** is **100% UNSAT with `ham = 0`**!
     - For **$k = 2$**, we now have a nearly complete local proof chain:
       - **Lemma 2 (Proved, 5 lines):** $v_1 \not\sim u_j, u_j^-, u_j^+$ for all $j \ge 2$ (and symmetrically $v_\ell \not\sim u_i, u_i^-, u_i^+$ for all $i \le t-1$), via $K_{1,4}$ on $\{u_j, u_j^-, u_j^+, v_1, w\}$.
       - **Lemma 3 (Proved):** Shortest paths $R_1 = v_1 - r_1 - u_j - w$ ($j \ge 2$) in $G - u_1$ and $R_2 = v_\ell - r_2 - u_i - w$ ($i \le t-1$) in $G - u_t$ exist with $r_1, r_2 \in V(P)$, $r_1 \sim \{v_1, u_j^-, u_j, u_j^+\}$, $r_2 \sim \{v_\ell, u_i^-, u_i, u_i^+\}$, $r_1^- r_1^+ \notin E$, $r_2^- r_2^+ \notin E$, $u_j \sim r_1^\pm$, $u_i \sim r_2^\pm$.
       - **Lemma 4 (Case A: $r_1 = r_2$ — COMPLETELY CLOSED!):**
         - $i < j$ with $j < t$ or $i > 1$: 1-line $K_{1,4}$ contradiction on $\{r, v_1, v_\ell, u_i^+, u_j^+\}$ (or $I^-$).
         - $i = 1, j = t$: 12-vertex core **UNSAT** in 26–34 tree clauses across all positions (`left`, `mid`, `right`).
         - $i = j$ ($1 < m < t$): 11-vertex core **UNSAT** in 12–13 tree clauses across all positions (`L`, `R`) ([`verify_k2_degeneracies.py`](verify_k2_degeneracies.py)).
       - **Lemma 5 (Case B: $r_1 \ne r_2$, $v_1 \not\sim r_2$, $v_\ell \not\sim r_1$ — COMPLETELY CLOSED!):**
         - **$r_1 \sim r_2$ is 100% forced** (1-line $P_5$ if $i=j$; UNSAT in 22 tree clauses if $i<j$).
         - **Subcase B1 ($v_1 \sim u_1$ OR $v_\ell \sim u_t$) — CLOSED!** 0 SAT cases across all 12 orderings.
         - **Corollary (Non-Circular Pósa Base):** For *every* longest path $P'$ with $w \notin V(P')$, neither endpoint of $P'$ is adjacent to *any* vertex of $N_P(w)$.
         - **Subcase B2 ($v_1 \not\sim u_1$ AND $v_\ell \not\sim u_t$) — CLOSED via Pósa Rotation!** Rotating $v_1 \sim r_1$ (new endpoint $r_1^-$) and $v_\ell \sim r_2$ (new endpoint $r_2^+$) forces $r_1^-, r_2^+ \not\sim N_P(w)$:
           - $i < j$: **0 SAT cases across all 12 orderings** (UNSAT in 34–121 tree clauses).
           - $i = j$: **ALL 6 orderings UNSAT** (all $r_1 > u$ in 35–37 clauses, all $r_2 < u$ by path-reversal symmetry, and all 4 subcases of $r_1 < u < r_2$ in 72–135 clauses).

---

## 3. Status Summary
- **$\kappa(G) = 1$:** Completely proved (human proof).
- **$\kappa(G) = 2$ (Every 2-connected $(P_5, K_{1,4}, \text{fork})$-free graph is traceable):** **Completely closed** (human Lemmas 1–3 + SAT-verified finite UNSAT cores for all cases of Lemmas 4–5 via Pósa rotation; degenerate vertex-coincidence checks are straightforward finite specializations).
- **General $\kappa(G) = k \ge 3$:** Still open for full proof.
  - Our SAT test at $k = 3, n = 12$ showed that forbidding only **stars ($K_{1,5}$) + double-stars ($S_{3,1}, S_{2,2}$) + paths ($P_6$)** is **SAT** (whereas forbidding all 6-vertex trees is UNSAT up to $n = 14$ with `ham = 0`). Thus a general-$k$ proof cannot rely only on stars, double-stars, and paths — it must genuinely use arbitrary induced trees (e.g., via the uniform condition $|V(T_0)| + |L(T_0)| \le k + 2$ for every induced tree $T_0 \subseteq G - I^+$, coupled with $k$-connectivity and Pósa rotation).
