# WOWII Conjecture 199 — Partial Proofs, Lean 4 Formalizations & Obstructions

[![Status](https://img.shields.io/badge/Conjecture%20Status-Open%20(Partial%20Progress)-orange)](#conjecture-landscape)
[![Lean 4](https://img.shields.io/badge/Lean%204-4%2C069%20lines%20%7C%200%20sorry-brightgreen)](#1-formally-verified-in-lean-4-zero-sorry-zero-axiom)
[![Pure Human](https://img.shields.io/badge/k%20%E2%88%88%20%7B3%2C4%2C5%7D-No%20Indep--X%20(Thm%205j)-blueviolet)](#2-additional-mathematical-results-pure-human--computer-assisted)
[![License: CC BY-NC-SA 4.0](https://img.shields.io/badge/License-CC%20BY--NC--SA%204.0-blue.svg)](LICENSE)

> **Conjecture (Written on the Wall II, #199 — `GraphConjecture199.lean`, status: Open):**
> If $G$ is a finite simple connected graph with $|V(G)| \ge 2$ and
> $$\mathrm{tree}(G) - 2 \le \kappa(G),$$
> then $G$ has a Hamiltonian path.

Here $\mathrm{tree}(G)$ is the maximum number of vertices in an induced subtree of $G$, and $\kappa(G)$ is the vertex connectivity of $G$. The inequality is sharp for every $k \ge 1$ on $K_{k, k+1}$ (traceable, $\mathrm{tree} - 2 = \kappa$) and fails by $1$ on $K_{k, k+2}$ (non-traceable, $\mathrm{tree} - 2 = \kappa + 1$).

**This repository documents our verified partial results on WOWII #199** — including **4,069 lines of zero-`sorry` Lean 4 proofs** for all $k \ge 1$, new all-$k$ graph-class theorems, and a **pure-human elimination of Independent-$X$ counterexamples for $\kappa \in \{3, 4, 5\}$** (plus a break into non-independent $X$ for chordal graphs) — together with an honest map of **what did not work and where we hit a wall**, so future researchers can build directly on what is proved without repeating dead ends.

---

## Conjecture Landscape

![WOWII Conjecture 199 Landscape](assets/conjecture_landscape.svg)

Any counterexample to WOWII #199 must simultaneously have:
- **1-toughness**, **$\kappa(G) \ge 4$**, and **$|V(G)| \ge 11$** (exhaustive SAT-verified up to $n = 10$; $\kappa \le 3$ closed by Torcivia in Lean 4),
- **non-planar** and **non-projective-planar**, **non-cocomparability**, and **non-bipartite**,
- induced copies of **$K_{1,3}$** (claw), **$P_4$**, and **$K_2 + H_3$** ($H_3 \in \{P_3, K_3\}$) — and if chordal, an induced **$P_3 + K_3$**,
- scattering number $s(G) \le 1$, i.e., $c(G - S) \le |S| + 1$ for every vertex cut $S$ (Lean 4-verified), and a spanning tree $T$ with $\Delta(T) \le 3$,
- for **$\kappa \in \{4, 5\}$**: a **non-independent** Pósa-reachable endpoint set $X$ (Theorem 5j) — and if chordal, an **induced $P_3$ inside $G[X]$** (Corollary 5k).

---

## What We Found & What Is New

### 1. Formally Verified in Lean 4 (Zero `sorry`, Zero `axiom`)

All Lean 4 files match the exact definitions (`largestInducedTreeSize`, `vertexConnectivity`) of [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

| Result | Scope | Lean 4 File | Lines | Main Theorem |
| :--- | :--- | :--- | :---: | :--- |
| **Theorem 2c — Full Scattering Bound** $c(G - S) \le \|S\| + 1$ | **All $k \ge 1$, all vertex cuts $S$** | [`GraphConjecture199Scattering.lean`](GraphConjecture199Scattering.lean) | 2,589 | `scattering_bound` |
| **Theorem 3b — All Cographs ($P_4$-Free Graphs)** | **All $k \ge 1$** (subsumes $\kappa = 1$) | [`GraphConjecture199Cographs.lean`](GraphConjecture199Cographs.lean) | 1,074 | `conjecture199_of_p4_free` |
| **Theorem 1 (Core) & Tree Helpers** ($\mathrm{tree} \le 3 \implies \alpha \le 2$) | All connected $\mathrm{tree}(G) \le 3$ | [`GraphConjecture199Partial.lean`](GraphConjecture199Partial.lean) | 406 | `no_indep_three_of_largestInducedTreeSize_le_three` |

#### Highlight: Why Theorem 2c Works Uniformly for All $k \ge 1$

A necessary condition for traceability is $c(G - S) \le |S| + 1$ for every vertex cut $S$. Proving this for *non-clique* cuts at arbitrary $k$ was a major bottleneck until we found a 3-step **complementary double-tree cancellation**:

1. Extract $m \ge 2$ components $C_i$ of $G - Z$ with pairwise-disjoint boundaries $Z_i = N_Z(C_i)$.
2. Take a shortest bridge $Q^* = z_1 - w_1 - \dots - w_s - z_2$ between distinct boundaries $Z_1, Z_2$.
3. Build **two complementary induced trees** $T^*$ (using $Q^*$ + neighbors of $z_1, z_2$) and $T$ (using $P_1 \cup Q^* \cup P_2$ + private leaves of $u_1, u_2$ avoiding $z_1, z_2$). Adding their vertex bounds cancels $|N_{\mathcal{D}_1}(z_1)| + |N_{\mathcal{D}_2}(z_2)|$ identically and forces $6 + 2s \le 4$ — a contradiction for every $k \ge 1$.

![Theorem 2c Complementary Double-Tree Cancellation](assets/scattering_cancellation.svg)

Combined with Win's Theorem (1989), Theorem 2c immediately yields **Corollary 2f**: every WOWII #199 graph has a **spanning tree with $\Delta(T) \le 3$**. Combined with Seinsche's theorem, it yields **Theorem 3b** (all cographs are traceable — formalized end-to-end in [`GraphConjecture199Cographs.lean`](GraphConjecture199Cographs.lean)).

### 2. Additional Mathematical Results (Pure Human & Computer-Assisted)

| Result | Scope | Method | Reference |
| :--- | :--- | :--- | :--- |
| **Theorem 1 ($\kappa = 1$)** | All connected $(P_4, K_{1,3})$-free graphs | 10-line human proof (subsumed in Lean by Thm 3b) | [`PROOFS.md` §1](PROOFS.md#1-the-kappag--1-case) |
| **Theorem 2d — Weighted Clique-Cutset Bound** | All $k \ge 2$, every clique $S$ & independent $A$ | Pure human: $2\|S\| + e(A, V \setminus S) \ge 2\|A\| - 2$ | [`PROOFS.md` §2d](PROOFS.md#2d-weighted-clique-cutset-bound-all-k-ge-2) |
| **Prop 2e — Two-Star Anti-Separation** | All $k \ge 1$ | Pure human: disjoint induced stars at dist $d \ge 2$ obey $\|A_1\| + \|A_2\| \le 2k + 4 - 2d$ | [`PROOFS.md` §2e](PROOFS.md#2e-two-star-anti-separation-all-k-ge-1) |
| **Prop 2g — Star Radius Bound** | All $k \ge 1$ | Pure human: saturated $K_{1, k+1}$ dominates $G$ within radius $\lfloor (k+2)/2 \rfloor$ | [`PROOFS.md` §2g](PROOFS.md#2g-general-k-star-radius-bound-all-k-ge-1) |
| **Theorem 3a — All Claw-Free Graphs** | **All $k \ge 1$** (incl. all line graphs $L(H)$) | Pure human (Broersma–Veldman 1990, Łuczak–Pfender 2004, Kaiser–Vrána 2012) | [`PROOFS.md` §3](PROOFS.md#3-all-claw-free-graphs--all-cographs-all-k-ge-1) |
| **Theorem 3c — All $\{K_2 + P_3,\, K_2 + K_3\}$-Free Graphs** *(incl. all $2K_2$-free, split, pseudo-split, co-chordal)* | **All $k \ge 1$** | Pure human + poly-time Pósa construction; builds on [`jakobschw17/wowii-199-split`](https://github.com/jakobschw17/wowii-199-split) & [`davidtorcivia/conjecture-199`](https://github.com/davidtorcivia/conjecture-199) | [`PROOFS.md` §3](PROOFS.md#3-all-claw-free-graphs--all-cographs-all-k-ge-1) / [`verify_k2_h3_free.py`](verify_k2_h3_free.py) |
| **Theorem 3e — All Chordal $(P_3 + K_3)$-Free Graphs** *(+ universal chordal $r_j = 0$ Lemma 3e-0)* | **All $k \ge 1$** | Pure human (Block Invariance + chordal hole elimination + gap counting; allows $K_a + K_b$; tested on 1,644 graphs) | [`PROOFS.md` §3](PROOFS.md#3-all-claw-free-graphs--all-cographs-all-k-ge-1) / [`verify_chordal_p3k3_free.py`](verify_chordal_p3k3_free.py) |
| **Theorem 3f — All Cocomparability Graphs** *(incl. all interval, permutation, trapezoid, co-bipartite)* | **All $k \ge 1$** | Pure human (4-line $G + z$ 1-toughness via Thm 2c + Deogun–Kratsch–Steiner 1997) | [`PROOFS.md` §3](PROOFS.md#3-all-claw-free-graphs--all-cographs-all-k-ge-1) |
| **Theorem 3g — All Planar & Projective-Planar Graphs** | **All $k \ge 1$** | Pure human (Thms 1, 4 + Torcivia $\kappa = 3$ + Tutte 1956 / Thomas–Yu 1994) | [`PROOFS.md` §3](PROOFS.md#3-all-claw-free-graphs--all-cographs-all-k-ge-1) |
| **Theorem 4 ($\kappa = 2$)** | All 2-connected $(P_5, K_{1,4}, \text{fork})$-free graphs | Human Lemmas 1–3 + Pósa rotation + SAT-verified finite cores | [`PROOFS.md` §4](PROOFS.md#4-the-kappag--2-case) |
| **Props 5a–5h, Theorems 5g, 5i, 5j & Cor. 5k** (General-$k$ gap/row/Type-HIT bounds + **no Independent-$X$ counterexample for $\kappa \in \{3, 4, 5\}$** + **no $P_3$-free $G[X]$ in chordal graphs for $\kappa \in \{3, 4, 5\}$**) | All $k \ge 1$ (5d–5f, 5h–5i: $k \ge 3$; **5j–5k: $k \in \{3, 4, 5\}$**) | Pure human longest-path, Pósa-rotation & vertex-cut barrier proof | [`PROOFS.md` §5](PROOFS.md#5a-path-edge-common-neighbor-cap-all-k-ge-1) |
| **$\kappa = 3$ Partial Reductions** *(incomplete)* | 3-connected $\mathrm{tree} \le 5$ graphs | Full Lemma 2 (all 16 degeneracies), Strong Lemma 4, Case B ($r_1 < r_2$ universal; $u_i \ne u_j, q=2$ closed 0/24), $p=2$ reduced to 9 1-cut graphs | [`PROOFS.md` §6](PROOFS.md#6-partial-progress-on-the-kappag--3-case-incomplete--open) |

---

## What Didn't Work & Where We Hit a Wall

Knowing which seemingly promising proof strategies **provably fail** is half the battle on an open conjecture. Here are the five walls we hit:

### Wall 1: Chvátal–Erdős ($\alpha(G) \le \kappa(G) + 1$) Fails Completely for $k \ge 2$
At $\kappa = 1$, $\mathrm{tree}(G) \le 3$ forces $\alpha(G) \le 2$, immediately giving a Hamiltonian path. It is tempting to hope $\mathrm{tree}(G) \le k + 2$ bounds $\alpha(G)$ by some function of $k$. **It does not.** For every $k \ge 2$ and $m \ge 2$, our explicit family $G(m, k)$ on $(k + 1)m + k$ vertices satisfies $\kappa = k$, $\mathrm{tree} = k + 2$, and **$\alpha(G(m, k)) = m + k \to \infty$** (while remaining traceable).

![G(3, 2) Obstruction to Chvátal–Erdős](assets/gmk_obstruction.svg)

### Wall 2: Static Longest-Path Constraints Are Insufficient for Large $n$
Fixing a single longest path $P$ and enforcing only static non-lengthening rules (Chvátal–Erdős independent set $I^+$, Lemma B, and Crossover) + $\mathrm{tree}(G) \le k + 2$ is UNSAT for small $n \le 14$, **but becomes satisfiable at $n \approx 18$** via a decreasing-order clique $K_9$ on segment $S_0$. **Lesson:** Any general-$k$ proof *must* use dynamic path reordering (Pósa rotations or spanning-tree surgery), not static longest-path inequalities.

### Wall 3: Fixing an Arbitrary Hall Matching Fails on Split Graphs *(Solved via Pósa Rotations!)*
Even on split graphs $G = (K, I)$, Theorem 2c guarantees a Hall matching $M$ saturating $I$ (except possibly 1 vertex), which initially looked like a 1-page proof for all split graphs. **Counterexample to the fixed-matching strategy:** We found an explicit valid split graph at $k = 8, |K| = 40, |I| = 13$ where fixing an arbitrary Hall matching $M$ violates the $A_0$-capacity condition (even though the graph itself is traceable).

- **Breakthrough (`jakobschw17/wowii-199-split`):** Bypassed fixed Hall matchings completely by using a spanning path-and-cycles cover (via Torcivia's `G + z` 2-factor theorem) + Pósa-rotation gap counting ($k|X| \le k(|X| - 1)$), proving and Lean 4-verifying **all split graphs for all $k \ge 1$**.
- **Further extension here (Theorem 3c):** Pushing `jakobschw17`'s gap-counting method further, we prove WOWII #199 uniformly for **all $\{K_2 + P_3,\, K_2 + K_3\}$-free graphs** (all $k \ge 1$), strictly generalizing all $2K_2$-free, split, pseudo-split, and co-chordal graphs (tested on 785 valid graphs in [`verify_k2_h3_free.py`](verify_k2_h3_free.py)).

### Wall 4: Local Finite Cores Hit a Clique-Twin Wall in $\kappa = 3$ Case B
In our $\kappa = 3$ case analysis, local finite-core backtracking closed $u_i \ne u_j, q = 2$ (0/24 orderings) and killed 5/6 orderings of $u_i = u_j$, leaving `r1 < um < r2` ($q = 1$). Adding the other mandatory attachments $u_1 < u_m < u_t$ of $C$ without their path neighbors failed because `u1, ut` can enter as **true clique twins** of `um` inside the bridge clique $B_1 \cup B_2 \cup \{u_m\}$ — and adding true twins to a vertex of degree $\ge 2$ *never* increases $\mathrm{tree}(G)$. Closing this case requires a global 3-connectivity / clique-cutset argument rather than local finite cores.

### Wall 5: Small-$k$ Casework Does Not Generalize to Arbitrary $k$
Even if $\kappa = 3$ were completely closed (by finishing the last 9 $1$-cut graphs of $p = 2$, the `r1 < um < r2` bridge core, and degenerate coincidences), the proof is heavily computer-assisted and leaves $\kappa \ge 4$ completely open. Settling WOWII #199 requires **one genuinely uniform general-$k$ theorem** — most promisingly turning Corollary 2f (a spanning tree $T$ with $\Delta(T) \le 3$) into a Hamiltonian path by minimizing the number of degree-3 branch vertices.

---

## Reproducing the Lean 4 Builds & Verification Scripts

### Lean 4 (requires [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures))
```bash
cp GraphConjecture199Partial.lean GraphConjecture199Scattering.lean GraphConjecture199Cographs.lean \
   formal-conjectures/FormalConjectures/WrittenOnTheWallII/
cd formal-conjectures
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture199Partial
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture199Scattering
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture199Cographs
```

### Python Verification Scripts (Python 3.10+)
- [`verify_k2_degeneracies.py`](verify_k2_degeneracies.py) — Zero-dependency pure-Python exhaustive verifier of **all 4,104** Case A (216) & Case B (3,888) degenerate and non-degenerate configurations for Theorem 4 ($\kappa = 2$): **4,104 / 4,104 UNSAT**.
- [`verify_k2_h3_free.py`](verify_k2_h3_free.py) & [`verify_chordal_p3k3_free.py`](verify_chordal_p3k3_free.py) — Zero-dependency verifiers for Theorem 3c (**785 / 785** valid graphs) and Theorem 3e (**1,644 / 1,644** valid chordal graphs).
- [`verify_k2_complete.py`](verify_k2_complete.py) & [`cegar_sat.py`](cegar_sat.py) — Finite-core SAT verification for $\kappa = 2$ and CEGAR-SAT exhaustive search ($n \le 10$ general; $n \le 13$ single-vertex $C$; requires `python-sat`).
- [`probe_wowii199.py`](probe_wowii199.py), [`search_mnt.py`](search_mnt.py), [`test_split_and_alpha.py`](test_split_and_alpha.py), [`hunt_blowup.py`](hunt_blowup.py), [`analyze_k3_trees.py`](analyze_k3_trees.py), [`probe_k3_structure.py`](probe_k3_structure.py) — Exact induced-tree / traceability solvers, counterexample hunters, and structural probes.

---

## Repository Structure

```text
.
├── assets/
│   ├── conjecture_landscape.svg       # Proved territory vs. open core map
│   ├── scattering_cancellation.svg    # Theorem 2c double-tree proof diagram
│   └── gmk_obstruction.svg            # G(3, 2) unbounded-alpha obstruction
├── GraphConjecture199Scattering.lean  # Lean 4 proof of Theorem 2c (2,589 lines, 0 sorry)
├── GraphConjecture199Cographs.lean    # Lean 4 proof of Theorem 3b (1,074 lines, 0 sorry)
├── GraphConjecture199Partial.lean     # Lean 4 tree helpers & Theorem 1 core (406 lines, 0 sorry)
├── PROOFS.md                          # Complete mathematical proofs & k = 3 partial reductions
├── RESULTS.md                         # Experimental & SAT verification logs
├── PLAN.md                            # Open directions for general k
├── LICENSE                            # CC BY-NC-SA 4.0
└── *.py                               # Exact solvers, SAT verifiers & counterexample hunters
```

---

## Acknowledgements & Related Work

**Theorems 3c & 3e** (all $\{K_2 + P_3,\, K_2 + K_3\}$-free / $2K_2$-free graphs and all chordal $(P_3 + K_3)$-free graphs, all $k \ge 1$) and **Propositions 5d–5h, Theorems 5g, 5i, 5j & Corollary 5k** (general-$k$ gap/row/Type-HIT bounds, the pure-human elimination of Independent-$X$ counterexamples for $\kappa \in \{3, 4, 5\}$, and the chordal non-$P_3$-free $G[X]$ theorem) build directly on two key works:

- **[@jakobschw17](https://github.com/jakobschw17) — [`jakobschw17/wowii-199-split`](https://github.com/jakobschw17/wowii-199-split)** *(CC BY-NC-SA 4.0)*:
  Proved and Lean 4-verified WOWII Conjecture 199 for **all split graphs of every connectivity $k \ge 1$**, breaking through Wall 3 via the uniform Pósa-rotation gap-counting inequality ($k|X| \le k(|X|-1) + h$) and a polynomial-time cycle-absorption algorithm (`split_path.py`). Our Theorem 3c and Proposition 5d directly extend `@jakobschw17`'s gap-counting argument and reuse the same cycle-absorption mechanism in [`verify_k2_h3_free.py`](verify_k2_h3_free.py).
- **David Torcivia — [`davidtorcivia/conjecture-199`](https://github.com/davidtorcivia/conjecture-199)** *(Zenodo [doi:10.5281/zenodo.24703991](https://doi.org/10.5281/zenodo.24703991), paper CC BY 4.0 / programs MIT)*:
  Proved the `G + z` 2-factor / spanning path-and-cycles cover theorem ($k \ge 3$), the reduction to 1-tough graphs, bipartite & interval graphs, and a Lean 4-verified proof of the $\kappa = 3$ case without computer search.

---

## License

This work is licensed under the **[Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International License (CC BY-NC-SA 4.0)](LICENSE)**.

You are free to share and build upon these proofs, Lean 4 formalizations, diagrams, and scripts for **non-commercial research and educational purposes**, provided you give appropriate attribution and distribute derivatives under the same license. **Commercial use or resale is not permitted** without prior written permission.
