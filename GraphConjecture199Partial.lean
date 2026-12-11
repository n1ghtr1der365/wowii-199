/-
Partial Lean 4 Formalization for WOWII Conjecture 199
(WrittenOnTheWallII/GraphConjecture199.lean)

Contents:
1. `induce_union_indep_isTree`: General leaf-attachment lemma
   (attaching any independent set of leaves with unique neighbors in an induced tree
   produces an induced tree).
2. `star_card_le_largestInducedTreeSize` & `double_star_symmDiff_le`: Induced star and
   double-star bounds in terms of `largestInducedTreeSize`.
3. `dist_le_two_of_largestInducedTreeSize_le_three` &
   `no_indep_three_of_largestInducedTreeSize_le_three`: Theorem 1 (core),
   showing every connected graph with `largestInducedTreeSize G ≤ 3` has `α(G) ≤ 2`
   (whence Chvátal–Erdős yields a Hamiltonian path; see also `GraphConjecture199Cographs.lean`
   which proves traceability for all `P₄`-free graphs, strictly subsuming `tree(G) ≤ 3`).

See also:
- `GraphConjecture199Scattering.lean` (Theorem 2c: full scattering bound `c(G - S) ≤ |S| + 1` for all `k ≥ 1`)
- `GraphConjecture199Cographs.lean` (Theorem 3b: full traceability for all cographs / `P₄`-free graphs)

To compile in WSL inside `formal-conjectures/`:
  cp ../wowii_199/GraphConjecture199*.lean FormalConjectures/WrittenOnTheWallII/
  lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture199Partial
  lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture199Scattering
  lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture199Cographs
-/

import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity

open SimpleGraph Finset

namespace WrittenOnTheWallII.GraphConjecture199Partial

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. General Induced-Tree Leaf-Attachment Lemma -/

omit [Fintype α] in
/-- Attaching an independent set `L` disjoint from an induced tree `T`, where every vertex
of `L` has a unique neighbor in `T`, yields an induced tree `T ∪ L`. -/
lemma induce_union_indep_isTree {G : SimpleGraph α} {T L : Finset α}
    (hT : (G.induce (T : Set α)).IsTree)
    (hdisj : Disjoint T L)
    (hindep : ∀ ⦃x y : α⦄, x ∈ L → y ∈ L → ¬ G.Adj x y)
    (huniq : ∀ ⦃x : α⦄, x ∈ L → ∃! a : α, a ∈ T ∧ G.Adj x a) :
    (G.induce ((T ∪ L : Finset α) : Set α)).IsTree := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty]
    exact hT
  | @insert z L' hz ih =>
    have hdisj' : Disjoint T L' := hdisj.mono_right (Finset.subset_insert z L')
    have hindep' : ∀ ⦃x y : α⦄, x ∈ L' → y ∈ L' → ¬ G.Adj x y := fun x y hx hy =>
      hindep (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)
    have huniq' : ∀ ⦃x : α⦄, x ∈ L' → ∃! a : α, a ∈ T ∧ G.Adj x a := fun x hx =>
      huniq (Finset.mem_insert_of_mem hx)
    have hTL' : (G.induce ((T ∪ L' : Finset α) : Set α)).IsTree := ih hdisj' hindep' huniq'
    obtain ⟨a, ⟨haT, hza⟩, ha_uniq⟩ := huniq (Finset.mem_insert_self z L')
    have hz_not_T : z ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self z L')
    have hz_not_TL' : z ∉ T ∪ L' := by
      simp [hz_not_T, hz]
    have ha_TL' : a ∈ T ∪ L' := Finset.mem_union_left L' haT
    have huniq_TL' : ∀ ⦃b : α⦄, b ∈ T ∪ L' → G.Adj z b → b = a := by
      intro b hb hzb
      rcases Finset.mem_union.mp hb with hbT | hbL'
      · exact ha_uniq b ⟨hbT, hzb⟩
      · exact (hindep (Finset.mem_insert_self z L') (Finset.mem_insert_of_mem hbL') hzb).elim
    have hEq : T ∪ insert z L' = insert z (T ∪ L') := by
      ext v
      simp
    rw [hEq]
    exact hTL'.induce_insert_of_unique_adj hz_not_TL' ha_TL' hza huniq_TL'

omit [Fintype α] [DecidableEq α] in
/-- A singleton induces a tree. -/
lemma induce_singleton_isTree (G : SimpleGraph α) (u : α) :
    (G.induce (({u} : Finset α) : Set α)).IsTree := by
  have hset : (({u} : Finset α) : Set α) = {u} := by simp
  rw [hset]
  let : Nonempty ↥({u} : Set α) := ⟨⟨u, by simp⟩⟩
  let : Subsingleton ↥({u} : Set α) := ⟨fun a b => by
    apply Subtype.ext
    have ha : (a : α) = u := Set.mem_singleton_iff.mp a.property
    have hb : (b : α) = u := Set.mem_singleton_iff.mp b.property
    exact ha.trans hb.symm⟩
  exact IsTree.of_subsingleton

omit [Fintype α] in
/-- An edge `{u, v}` induces a tree. -/
lemma induce_pair_isTree {G : SimpleGraph α} {u v : α} (huv : G.Adj u v) :
    (G.induce (({u, v} : Finset α) : Set α)).IsTree := by
  have hT := induce_singleton_isTree G v
  have hne : u ∉ ({v} : Finset α) := by simp [huv.ne]
  have hv : v ∈ ({v} : Finset α) := by simp
  have huniq : ∀ ⦃b : α⦄, b ∈ ({v} : Finset α) → G.Adj u b → b = v := by
    intro b hb _
    exact Finset.mem_singleton.mp hb
  simpa using hT.induce_insert_of_unique_adj hne hv huv huniq

/-- Induced star bound: if `L` is an independent set of neighbors of `u`, then `|L| + 1 ≤ tree(G)`. -/
lemma star_card_le_largestInducedTreeSize {G : SimpleGraph α} {u : α} {L : Finset α}
    (hadj : ∀ x ∈ L, G.Adj u x)
    (hindep : ∀ ⦃x y : α⦄, x ∈ L → y ∈ L → ¬ G.Adj x y) :
    L.card + 1 ≤ largestInducedTreeSize G := by
  have huL : u ∉ L := fun hu => G.loopless.irrefl u (hadj u hu)
  have hdisj : Disjoint ({u} : Finset α) L := by simp [huL]
  have huniq : ∀ ⦃x : α⦄, x ∈ L → ∃! a : α, a ∈ ({u} : Finset α) ∧ G.Adj x a := by
    intro x hx
    refine ⟨u, ⟨by simp, (hadj x hx).symm⟩, ?_⟩
    rintro b ⟨hb, _⟩
    exact Finset.mem_singleton.mp hb
  have hT := induce_union_indep_isTree (induce_singleton_isTree G u) hdisj hindep huniq
  have hle := card_le_largestInducedTreeSize hT
  have hcard : ({u} ∪ L).card = L.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Nat.add_comm]
  omega

/-- Induced double-star bound: for an edge `u ~ v` and an independent set `A` disjoint from
`{u, v}`, the symmetric difference of `N_A(u)` and `N_A(v)` has size at most `tree(G) - 2`. -/
lemma double_star_symmDiff_le {G : SimpleGraph α} [DecidableRel G.Adj]
    {u v : α} {A : Finset α} (huv : G.Adj u v)
    (huA : u ∉ A) (hvA : v ∉ A)
    (hindep : ∀ ⦃x y : α⦄, x ∈ A → y ∈ A → ¬ G.Adj x y) :
    (symmDiff (A.filter (G.Adj u)) (A.filter (G.Adj v))).card + 2 ≤ largestInducedTreeSize G := by
  let L := symmDiff (A.filter (G.Adj u)) (A.filter (G.Adj v))
  have hLA : L ⊆ A := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hx', _⟩ | ⟨hx', _⟩ <;> exact (Finset.mem_filter.mp hx').1
  have hdisj : Disjoint ({u, v} : Finset α) L := by
    rw [Finset.disjoint_left]
    intro x hx hxL
    have hxA := hLA hxL
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact huA hxA
    · rw [Finset.mem_singleton.mp hx'] at hxA; exact hvA hxA
  have hindepL : ∀ ⦃x y : α⦄, x ∈ L → y ∈ L → ¬ G.Adj x y := fun x y hx hy =>
    hindep (hLA hx) (hLA hy)
  have huniq : ∀ ⦃x : α⦄, x ∈ L → ∃! a : α, a ∈ ({u, v} : Finset α) ∧ G.Adj x a := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hxu, hxv⟩ | ⟨hxv, hxu⟩
    · have hadju : G.Adj u x := (Finset.mem_filter.mp hxu).2
      have hnotv : ¬ G.Adj v x := fun h => hxv (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxu).1, h⟩)
      refine ⟨u, ⟨by simp, hadju.symm⟩, ?_⟩
      rintro b ⟨hb, hxb⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hxb; exact (hnotv hxb.symm).elim
    · have hadjv : G.Adj v x := (Finset.mem_filter.mp hxv).2
      have hnotu : ¬ G.Adj u x := fun h => hxu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxv).1, h⟩)
      refine ⟨v, ⟨by simp, hadjv.symm⟩, ?_⟩
      rintro b ⟨hb, hxb⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hnotu hxb.symm).elim
      · exact Finset.mem_singleton.mp hb'
  have hT := induce_union_indep_isTree (induce_pair_isTree huv) hdisj hindepL huniq
  have hle := card_le_largestInducedTreeSize hT
  have hcard : ({u, v} ∪ L).card = L.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huv.ne, Nat.add_comm]
  change L.card + 2 ≤ largestInducedTreeSize G
  omega

/-! ### 2. Theorem 1 (Core): Connected `tree(G) ≤ 3` Implies `α(G) ≤ 2` -/

/-- In a connected graph with `largestInducedTreeSize G ≤ 3`, every pair of vertices has
distance at most `2`. -/
lemma dist_le_two_of_largestInducedTreeSize_le_three {G : SimpleGraph α}
    (hconn : G.Connected) (htree : largestInducedTreeSize G ≤ 3) (x y : α) :
    G.dist x y ≤ 2 := by
  obtain ⟨p, hpath, hlen⟩ := hconn.exists_path_of_dist x y
  have hT := Walk.induce_support_isTree_of_length_eq_dist p hlen
  have hle := card_le_largestInducedTreeSize hT
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, p.length_support]
  omega

/-- **Theorem 1 (Core):** Every connected graph `G` with `largestInducedTreeSize G ≤ 3`
has independence number at most `2` (no independent set of size `3`). -/
theorem no_indep_three_of_largestInducedTreeSize_le_three {G : SimpleGraph α}
    (hconn : G.Connected) (htree : largestInducedTreeSize G ≤ 3)
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hnxy, hnxz, hnyz⟩ := h
  -- Since dist(x, y) ≤ 2 and x ≁ y, x and y share a common neighbor u.
  have hdxy : G.dist x y ≤ 2 := dist_le_two_of_largestInducedTreeSize_le_three hconn htree x y
  obtain ⟨p, _, hplen⟩ := hconn.exists_path_of_dist x y
  -- Extract the middle vertex u of the length-2 path p from x to y.
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ u _ hxu p' =>
    cases p' with
    | nil => exact (hnxy hxu).elim
    | cons huy p'' =>
      cases p'' with
      | cons _ _ => simp at hplen; omega
      | nil =>
        -- u is adjacent to x and y; by K_{1,3}-freeness, u ≁ z.
        have hnuz : ¬ G.Adj u z := by
          intro huz
          have hindep3 : ∀ ⦃a b : α⦄, a ∈ ({x, y, z} : Finset α) → b ∈ ({x, y, z} : Finset α) → ¬ G.Adj a b := by
            intro a b ha hb hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact G.loopless.irrefl _ hab
            · exact hnxy hab
            · exact hnxz hab
            · exact hnxy hab.symm
            · exact G.loopless.irrefl _ hab
            · exact hnyz hab
            · exact hnxz hab.symm
            · exact hnyz hab.symm
            · exact G.loopless.irrefl _ hab
          have hadj3 : ∀ a ∈ ({x, y, z} : Finset α), G.Adj u a := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl
            · exact hxu.symm
            · exact huy
            · exact huz
          have hcard3 : ({x, y, z} : Finset α).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
                Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
          have hstar := star_card_le_largestInducedTreeSize hadj3 hindep3
          omega
        -- Similarly, dist(z, u) ≤ 2 and z ≁ u gives a common neighbor w of z and u.
        have hdzu : G.dist z u ≤ 2 := dist_le_two_of_largestInducedTreeSize_le_three hconn htree z u
        obtain ⟨q, _, hqlen⟩ := hconn.exists_path_of_dist z u
        have hzu_ne' : z ≠ u := fun h => hnxz (h ▸ hxu)
        cases q with
        | nil => exact (hzu_ne' rfl).elim
        | @cons _ w _ hzw q' =>
          cases q' with
          | nil => exact (hnuz hzw.symm).elim
          | cons hwu q'' =>
            cases q'' with
            | cons _ _ => simp at hqlen; omega
            | nil =>
              -- Case split on whether w is adjacent to x and/or y.
              by_cases hwx : G.Adj w x <;> by_cases hwy : G.Adj w y
              · -- w ~ x, y, z gives an induced K_{1,3}
                have hindep3 : ∀ ⦃a b : α⦄, a ∈ ({x, y, z} : Finset α) → b ∈ ({x, y, z} : Finset α) → ¬ G.Adj a b := by
                  intro a b ha hb hab
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
                  · exact G.loopless.irrefl _ hab
                  · exact hnxy hab
                  · exact hnxz hab
                  · exact hnxy hab.symm
                  · exact G.loopless.irrefl _ hab
                  · exact hnyz hab
                  · exact hnxz hab.symm
                  · exact hnyz hab.symm
                  · exact G.loopless.irrefl _ hab
                have hadj3 : ∀ a ∈ ({x, y, z} : Finset α), G.Adj w a := by
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl
                  · exact hwx
                  · exact hwy
                  · exact hzw.symm
                have hcard3 : ({x, y, z} : Finset α).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
                      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
                have hstar := star_card_le_largestInducedTreeSize hadj3 hindep3
                omega
              · -- w ≁ y: z - w - u - y is an induced P_4!
                have hT1 := induce_pair_isTree hwu
                have hz_not : z ∉ ({w, u} : Finset α) := by
                  simp [hzw.ne, hzu_ne']
                have hy_not : y ∉ ({w, u} : Finset α) := by
                  intro hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl
                  · exact hnyz hzw.symm
                  · exact G.loopless.irrefl y huy
                have hdisj : Disjoint ({w, u} : Finset α) {z, y} := by
                  rw [Finset.disjoint_right]
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl <;> assumption
                have hindep2 : ∀ ⦃a b : α⦄, a ∈ ({z, y} : Finset α) → b ∈ ({z, y} : Finset α) → ¬ G.Adj a b := by
                  intro a b ha hb hab
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact G.loopless.irrefl _ hab
                  · exact hnyz hab.symm
                  · exact hnyz hab
                  · exact G.loopless.irrefl _ hab
                have huniq : ∀ ⦃a : α⦄, a ∈ ({z, y} : Finset α) → ∃! b : α, b ∈ ({w, u} : Finset α) ∧ G.Adj a b := by
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl
                  · refine ⟨w, ⟨by simp, hzw⟩, ?_⟩
                    rintro b ⟨hb, hzb⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rcases hb with rfl | rfl
                    · rfl
                    · exact (hnuz hzb.symm).elim
                  · refine ⟨u, ⟨by simp, huy.symm⟩, ?_⟩
                    rintro b ⟨hb, hyb⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rcases hb with rfl | rfl
                    · exact (hwy hyb.symm).elim
                    · rfl
                have hP4 := induce_union_indep_isTree hT1 hdisj hindep2 huniq
                have hle := card_le_largestInducedTreeSize hP4
                have hcard : ({w, u} ∪ {z, y} : Finset α).card = 4 := by
                  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hwu.ne,
                      Finset.card_pair hyz.symm]
                omega
              · -- w ≁ x: z - w - u - x is an induced P_4!
                have hT1 := induce_pair_isTree hwu
                have hz_not : z ∉ ({w, u} : Finset α) := by
                  simp [hzw.ne, hzu_ne']
                have hx_not : x ∉ ({w, u} : Finset α) := by
                  intro hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hnxz hzw.symm
                  · exact G.loopless.irrefl x hxu
                have hdisj : Disjoint ({w, u} : Finset α) {z, x} := by
                  rw [Finset.disjoint_right]
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl <;> assumption
                have hindep2 : ∀ ⦃a b : α⦄, a ∈ ({z, x} : Finset α) → b ∈ ({z, x} : Finset α) → ¬ G.Adj a b := by
                  intro a b ha hb hab
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact G.loopless.irrefl _ hab
                  · exact hnxz hab.symm
                  · exact hnxz hab
                  · exact G.loopless.irrefl _ hab
                have huniq : ∀ ⦃a : α⦄, a ∈ ({z, x} : Finset α) → ∃! b : α, b ∈ ({w, u} : Finset α) ∧ G.Adj a b := by
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl
                  · refine ⟨w, ⟨by simp, hzw⟩, ?_⟩
                    rintro b ⟨hb, hzb⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rcases hb with rfl | rfl
                    · rfl
                    · exact (hnuz hzb.symm).elim
                  · refine ⟨u, ⟨by simp, hxu⟩, ?_⟩
                    rintro b ⟨hb, hxb⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rcases hb with rfl | rfl
                    · exact (hwx hxb.symm).elim
                    · rfl
                have hP4 := induce_union_indep_isTree hT1 hdisj hindep2 huniq
                have hle := card_le_largestInducedTreeSize hP4
                have hcard : ({w, u} ∪ {z, x} : Finset α).card = 4 := by
                  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hwu.ne,
                      Finset.card_pair hxz.symm]
                omega
              · -- w ≁ x and w ≁ y: z - w - u - x is still an induced P_4!
                have hT1 := induce_pair_isTree hwu
                have hz_not : z ∉ ({w, u} : Finset α) := by
                  simp [hzw.ne, hzu_ne']
                have hx_not : x ∉ ({w, u} : Finset α) := by
                  intro hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact hnxz hzw.symm
                  · exact G.loopless.irrefl x hxu
                have hdisj : Disjoint ({w, u} : Finset α) {z, x} := by
                  rw [Finset.disjoint_right]
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl <;> assumption
                have hindep2 : ∀ ⦃a b : α⦄, a ∈ ({z, x} : Finset α) → b ∈ ({z, x} : Finset α) → ¬ G.Adj a b := by
                  intro a b ha hb hab
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                  · exact G.loopless.irrefl _ hab
                  · exact hnxz hab.symm
                  · exact hnxz hab
                  · exact G.loopless.irrefl _ hab
                have huniq : ∀ ⦃a : α⦄, a ∈ ({z, x} : Finset α) → ∃! b : α, b ∈ ({w, u} : Finset α) ∧ G.Adj a b := by
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl
                  · refine ⟨w, ⟨by simp, hzw⟩, ?_⟩
                    rintro b ⟨hb, hzb⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rcases hb with rfl | rfl
                    · rfl
                    · exact (hnuz hzb.symm).elim
                  · refine ⟨u, ⟨by simp, hxu⟩, ?_⟩
                    rintro b ⟨hb, hxb⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rcases hb with rfl | rfl
                    · exact (hwx hxb.symm).elim
                    · rfl
                have hP4 := induce_union_indep_isTree hT1 hdisj hindep2 huniq
                have hle := card_le_largestInducedTreeSize hP4
                have hcard : ({w, u} ∪ {z, x} : Finset α).card = 4 := by
                  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hwu.ne,
                      Finset.card_pair hxz.symm]
                omega

end WrittenOnTheWallII.GraphConjecture199Partial
