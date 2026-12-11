# Continuation Plan for WOWII Conjecture 199

## What Is Already Done

1. **Formally proved in Lean 4 (zero `sorry`):**
   - **Theorem 2c** (`GraphConjecture199Scattering.lean`): $c(G - S) \le |S| + 1$ for **all $k \ge 1$** and **all vertex cuts $S$**.
   - **Theorem 3b** (`GraphConjecture199Cographs.lean`): WOWII #199 holds for **all cographs ($P_4$-free graphs)** for **all $k \ge 1$** (strictly subsuming $\kappa = 1$).
   - **Theorem 1 core & tree helpers** (`GraphConjecture199Partial.lean`).
2. **Proved mathematically:**
   - **Theorem 3a**: All claw-free graphs (all $k \ge 1$).
   - **Theorem 2d, Props 2e–2g**: Weighted clique-cutset bound, two-star anti-separation, star radius bound, and spanning tree with $\Delta(T) \le 3$ (all $k \ge 1$).
   - **Theorem 4**: Complete $\kappa = 2$ proof (human Lemmas 1–3 + Pósa rotation + SAT-verified finite cores).

---

## Remaining Open Directions

### Option 1 — Uniform General-$k$ Proof (Required to Settle WOWII #199)
Any counterexample to WOWII #199 must have $\kappa(G) \ge 3$, contain both an induced $K_{1,3}$ and an induced $P_4$, satisfy scattering number $s(G) \le 1$ (Theorem 2c), satisfy the weighted clique-cutset bound (Theorem 2d), and admit a spanning tree with $\Delta(T) \le 3$ (Corollary 2f).

Promising general-$k$ attacks:
1. **Spanning tree with $\Delta(T) \le 3$ $\to$ Hamiltonian path:** Starting from a spanning tree $T$ with maximum degree $\le 3$ (Corollary 2f) minimizing the number of degree-3 vertices (or leaves), use $\mathrm{tree}(G) \le \kappa(G) + 2$ and Two-Star Anti-Separation (Prop 2e) to eliminate degree-3 branch vertices.
2. **All split graphs:** Close all split graphs $(K, I)$ by jointly optimizing the Hall matching $M$ and path ordering $P$ (note: fixing an arbitrary Hall matching $M$ fails at $k = 8, |K| = 40, |I| = 13$).
3. **Counterexample hunt at larger $n$ ($k \ge 4$):** Test high-toughness ($s(G) \le 1$, $\Delta(T) \le 3$) non-traceable graphs containing both $K_{1,3}$ and $P_4$ at $n \ge 18$.

### Option 2 — Finish $\kappa = 3$ (Optional Milestone)
Only needed if aiming specifically for a $\kappa \le 3$ result:
1. Apply 3-connectivity to kill the final 9 $1$-cut graphs of $p = 2$.
2. Close Case B `r1 < um < r2` ($q = 1$) via a global 3-connectivity / clique-cutset argument on the complete-join bridge core $B_1 \cup B_2 \cup \{u_m\}$.
3. Check degenerate vertex coincidences for Lemma 4, Case B, and $p = 2$.

### Option 3 — Upstream Helper PR (Optional)
Do **not** open a PR marking `conjecture199` as solved or upload to Palomar until the full general-$k$ conjecture is settled. Clean reusable Mathlib-style lemmas (e.g., `induce_union_indep_isTree`, `star_card_le_largestInducedTreeSize`) can optionally be PRed to `FormalConjecturesForMathlib`.
