/-
Lean 4 Formalization of Theorem 2c (Full General-k Scattering Bound)
for WOWII Conjecture 199:
  Let G be a k-connected finite simple graph (k ≥ 1) with largestInducedTreeSize G ≤ k + 2.
  Then for every vertex set S : Finset α,
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1.

In particular, if G is connected on a nontrivial finite vertex type and
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, then `c(G - S) ≤ |S| + 1` for all `S`.
-/

import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

open SimpleGraph Finset

namespace WrittenOnTheWallII.GraphConjecture199Scattering

/-! ### 1. Induced-Tree & Chordless-Walk Gluing Helpers -/

section TreeHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
lemma walk_getVert_one {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    p.getVert 1 = p.snd := by
  cases p <;> rfl

omit [Fintype α] [DecidableEq α] in
lemma walk_getVert_inj {G : SimpleGraph α} {u v : α} {p : G.Walk u v} (hp : p.IsPath)
    (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  have hi' : i < p.support.length := by rw [p.length_support]; omega
  have hj' : j < p.support.length := by rw [p.length_support]; omega
  have h1 : p.support[i]'hi' = p.support[j]'hj' := by
    rw [p.support_getElem_eq_getVert hi', p.support_getElem_eq_getVert hj']
    exact heq
  have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
  have hfin : (⟨i, hi'⟩ : Fin p.support.length) = ⟨j, hj'⟩ := hinj h1
  exact congrArg Fin.val hfin

omit [Fintype α] [DecidableEq α] in
lemma walk_start_not_mem_tail {G : SimpleGraph α} {u v : α} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have hnd := hp.support_nodup
  rw [← p.cons_tail_support] at hnd
  exact (List.nodup_cons.mp hnd).1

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
    have hz_not_TL' : z ∉ T ∪ L' := by simp [hz_not_T, hz]
    have ha_TL' : a ∈ T ∪ L' := Finset.mem_union_left L' haT
    have huniq_TL' : ∀ ⦃b : α⦄, b ∈ T ∪ L' → G.Adj z b → b = a := by
      intro b hb hzb
      rcases Finset.mem_union.mp hb with hbT | hbL'
      · exact ha_uniq b ⟨hbT, hzb⟩
      · exact (hindep (Finset.mem_insert_self z L') (Finset.mem_insert_of_mem hbL') hzb).elim
    have hEq : T ∪ insert z L' = insert z (T ∪ L') := by ext v; simp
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

omit [Fintype α] [DecidableEq α] in
/-- A walk `p` in `G` is chordless if it is a path and no two non-consecutive vertices are adjacent. -/
def IsChordless {G : SimpleGraph α} {u v : α} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
    G.Adj (p.getVert i) (p.getVert j) → i + 1 = j ∨ j + 1 = i

omit [Fintype α] [DecidableEq α] in
/-- Every shortest walk in `G` is chordless. -/
lemma isChordless_of_length_eq_dist {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hp : p.length = G.dist u v) : IsChordless p := by
  refine ⟨p.isPath_of_length_eq_dist hp, ?_⟩
  intro i j hi hj hadj
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi hadj.symm (by omega)).symm
  have hne : i ≠ j := fun h => G.loopless.irrefl _ (h ▸ hadj)
  let q : G.Walk u v := (p.take i).append ((p.drop j).cons hadj)
  have hdist : G.dist u v ≤ q.length := G.dist_le q
  have hqlen : q.length = i + (p.length - j + 1) := by
    simp [q, Walk.length_append, Walk.take_length, Walk.drop_length, Nat.min_eq_left hi]
  omega

omit [Fintype α] [DecidableEq α] in
/-- A chordless walk in an induced subgraph `G.induce U` maps to a chordless walk in `G`. -/
lemma isChordless_map_induce {G : SimpleGraph α} {U : Set α} {u v : U}
    (p : (G.induce U).Walk u v) (hp : IsChordless p) :
    IsChordless (p.map (SimpleGraph.Embedding.induce U).toHom) := by
  let e := SimpleGraph.Embedding.induce (G := G) U
  refine ⟨(Walk.isPath_map_iff_of_injective e.injective).2 hp.1, ?_⟩
  intro i j hi hj hadj
  rw [Walk.length_map] at hi hj
  rw [Walk.getVert_map, Walk.getVert_map] at hadj
  exact hp.2 i j hi hj hadj

omit [Fintype α] [DecidableEq α] in
/-- Every subwalk of a chordless walk is chordless. -/
lemma isChordless_take_drop {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hp : IsChordless p) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    IsChordless ((p.take b).drop a) := by
  have hsub : ((p.take b).drop a).IsSubwalk p :=
    (Walk.isSubwalk_drop (p.take b) a).trans (Walk.isSubwalk_take p b)
  refine ⟨Walk.isPath_of_isSubwalk hsub hp.1, ?_⟩
  intro i j hi hj hadj
  have hlen : ((p.take b).drop a).length = b - a := by
    rw [Walk.drop_length, Walk.take_length, Nat.min_eq_left hb]
  rw [hlen] at hi hj
  have hgv : ∀ t ≤ b - a, ((p.take b).drop a).getVert t = p.getVert (a + t) := by
    intro t ht
    rw [Walk.drop_getVert, Walk.take_getVert, Nat.min_eq_right (by omega)]
  rw [hgv i hi, hgv j hj] at hadj
  have := hp.2 (a + i) (a + j) (by omega) (by omega) hadj
  omega

omit [Fintype α] [DecidableEq α] in
/-- Tail of a chordless walk is chordless. -/
lemma isChordless_tail {G : SimpleGraph α} {u v w : α} {huv : G.Adj u v} {p : G.Walk v w}
    (hp : IsChordless (Walk.cons huv p)) : IsChordless p := by
  refine ⟨Walk.isPath_of_isSubwalk (Walk.isSubwalk_cons p huv) hp.1, ?_⟩
  intro i j hi hj hadj
  have h := hp.2 (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using hadj)
  omega

omit [Fintype α] in
/-- Attaching a chordless walk `p` starting at `u ∈ T` to an induced tree `T`, where
all vertices of `p.support.tail` lie outside `T` and have no edges to `T` except `p.snd ~ u`,
yields an induced tree `T ∪ p.support.toFinset`. -/
lemma induce_attach_chordless_walk {G : SimpleGraph α} {T : Finset α}
    (hT : (G.induce (T : Set α)).IsTree)
    {u v : α} (hu : u ∈ T) (p : G.Walk u v) (hp : IsChordless p)
    (hdisj : ∀ w ∈ p.support.tail, w ∉ T)
    (hno_adj : ∀ w ∈ p.support.tail, ∀ t ∈ T, G.Adj w t → t = u ∧ w = p.snd) :
    (G.induce ((T ∪ p.support.toFinset : Finset α) : Set α)).IsTree := by
  classical
  induction p generalizing T with
  | @nil u =>
    have hEq : T ∪ (Walk.nil : G.Walk u u).support.toFinset = T := by
      ext x
      simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, or_iff_left_iff_imp]
      rintro rfl; exact hu
    rw [hEq]; exact hT
  | @cons u w z huw p' ih =>
    have hw_not_T : w ∉ T := hdisj w (by simp)
    have huniq_w : ∀ ⦃b : α⦄, b ∈ T → G.Adj w b → b = u := by
      intro b hb hwb
      exact (hno_adj w (by simp) b hb hwb).1
    have hT' : (G.induce ((insert w T : Finset α) : Set α)).IsTree :=
      hT.induce_insert_of_unique_adj hw_not_T hu huw.symm huniq_w
    have hp'_chord : IsChordless p' := isChordless_tail hp
    have hw_mem_T' : w ∈ insert w T := Finset.mem_insert_self w T
    have hdisj' : ∀ x ∈ p'.support.tail, x ∉ insert w T := by
      intro x hx
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, hdisj x (by simp [List.mem_of_mem_tail hx])⟩
      exact fun h => walk_start_not_mem_tail hp'_chord.1 (h ▸ hx)
    have hno_adj' : ∀ x ∈ p'.support.tail, ∀ t ∈ insert w T, G.Adj x t → t = w ∧ x = p'.snd := by
      intro x hx t ht hxt
      have hx_mem : x ∈ p'.support := List.mem_of_mem_tail hx
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx_mem
      have hj_le : j ≤ p'.length := by have := p'.length_support; omega
      have hgv_x : p'.getVert j = x := by rw [← p'.support_getElem_eq_getVert hj, hxj]
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Walk.getVert_zero] at hgv_x
        exact (hdisj' x hx) (hgv_x ▸ hw_mem_T')
      rcases Finset.mem_insert.mp ht with rfl | htT
      · have hadj0 : G.Adj (p'.getVert j) (p'.getVert 0) := by simpa [hgv_x] using hxt
        have h1 := hp'_chord.2 j 0 hj_le (Nat.zero_le _) hadj0
        have hj1 : j = 1 := by omega
        subst hj1
        exact ⟨rfl, by simpa [walk_getVert_one] using hgv_x.symm⟩
      · have hmem_tail : x ∈ (Walk.cons huw p').support.tail := by simp [hx_mem]
        have ⟨_, hxw⟩ := hno_adj x hmem_tail t htT hxt
        simp only [Walk.snd_cons] at hxw
        exact ((hdisj' x hx) (hxw ▸ hw_mem_T')).elim
    have hres := ih hT' hw_mem_T' hp'_chord hdisj' hno_adj'
    have hEq : insert w T ∪ p'.support.toFinset = T ∪ (Walk.cons huw p').support.toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Walk.support_cons, List.toFinset_cons]
      constructor
      · rintro ((rfl | hxT) | hxp)
        · exact Or.inr (Or.inr (by simp))
        · exact Or.inl hxT
        · exact Or.inr (Or.inr hxp)
      · rintro (hxT | (rfl | hxp))
        · exact Or.inl (Or.inr hxT)
        · exact Or.inl (Or.inr hu)
        · exact Or.inr hxp
    rw [hEq] at hres
    exact hres

omit [Fintype α] in
/-- A chordless walk induces a tree on its support. -/
lemma IsChordless.induce_support_isTree {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (hp : IsChordless p) :
    (G.induce (p.support.toFinset : Set α)).IsTree := by
  have hT := induce_attach_chordless_walk (induce_singleton_isTree G u) (by simp) p hp
    (fun w hw => by
      simp only [Finset.mem_singleton]
      exact fun h => walk_start_not_mem_tail hp.1 (h ▸ hw))
    (fun w hw t ht hwt => by
      have ht_eq : t = u := Finset.mem_singleton.mp ht
      subst ht_eq
      refine ⟨rfl, ?_⟩
      have hw_mem : w ∈ p.support := List.mem_of_mem_tail hw
      obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
      have hj_le : j ≤ p.length := by have := p.length_support; omega
      have hgv : p.getVert j = w := by rw [← p.support_getElem_eq_getVert hj, hwj]
      have hadj0 : G.Adj (p.getVert j) (p.getVert 0) := by simpa [hgv] using hwt
      have h1 := hp.2 j 0 hj_le (Nat.zero_le _) hadj0
      have hj1 : j = 1 := by omega
      subst hj1
      simpa [walk_getVert_one] using hgv.symm)
  have hEq : ({u} : Finset α) ∪ p.support.toFinset = p.support.toFinset := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, or_iff_right_iff_imp]
    rintro rfl; simp
  rwa [hEq] at hT

omit [Fintype α] [DecidableEq α] in
/-- Shortest walk existence between two nonempty vertex subsets `A` and `B` inside an
induced subgraph `G.induce U`, whenever at least one walk exists. -/
lemma exists_shortest_walk_between {G : SimpleGraph α} {U : Set α}
    (A B : Set U)
    (hex : ∃ a ∈ A, ∃ b ∈ B, (G.induce U).Reachable a b) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : (G.induce U).Walk a b,
      IsChordless p ∧
      (∀ a' ∈ A, ∀ b' ∈ B, ∀ q : (G.induce U).Walk a' b', p.length ≤ q.length) := by
  classical
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B, ∃ p : (G.induce U).Walk a b, p.length = n
  have hP : ∃ n, P n := by
    obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := hex
    exact ⟨p.length, a, ha, b, hb, p, rfl⟩
  obtain ⟨a, ha, b, hb, p, hplen⟩ := Nat.find_spec hP
  have hmin : ∀ a' ∈ A, ∀ b' ∈ B, ∀ q : (G.induce U).Walk a' b', p.length ≤ q.length := by
    intro a' ha' b' hb' q
    rw [hplen]
    exact Nat.find_min' hP ⟨a', ha', b', hb', q, rfl⟩
  have hdist : p.length = (G.induce U).dist a b := by
    apply le_antisymm
    · obtain ⟨q, _, hq⟩ := (show (G.induce U).Reachable a b from ⟨p⟩).exists_path_of_dist
      rw [← hq]; exact hmin a ha b hb q
    · exact (G.induce U).dist_le p
  exact ⟨a, ha, b, hb, p, isChordless_of_length_eq_dist p hdist, hmin⟩

end TreeHelpers

/-! ### 2. Component-Leaf Attachment & Scattering Setup -/

section ScatteringProof

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Vertex `x` belongs to connected component `D` of `G - S`. -/
def InComp (G : SimpleGraph α) (S : Finset α) (x : α)
    (D : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Prop :=
  ∃ hx : x ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨x, hx⟩ = D

/-- Vertex `u` has a neighbor in connected component `D` of `G - S`. -/
def AdjComp (G : SimpleGraph α) (S : Finset α) (u : α)
    (D : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Prop :=
  ∃ x : α, InComp G S x D ∧ G.Adj u x

omit [Fintype α] [DecidableEq α] in
lemma not_adj_of_inComp_ne {G : SimpleGraph α} {S : Finset α}
    {x y : α} {D₁ D₂ : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hx : InComp G S x D₁) (hy : InComp G S y D₂) (hne : D₁ ≠ D₂) :
    ¬ G.Adj x y := by
  intro hadj
  obtain ⟨hxS, rfl⟩ := hx
  obtain ⟨hyS, rfl⟩ := hy
  apply hne
  exact ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hadj))

omit [Fintype α] [DecidableEq α] in
lemma ne_of_inComp_ne {G : SimpleGraph α} {S : Finset α}
    {x y : α} {D₁ D₂ : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hx : InComp G S x D₁) (hy : InComp G S y D₂) (hne : D₁ ≠ D₂) :
    x ≠ y := by
  rintro rfl
  obtain ⟨hxS, rfl⟩ := hx
  obtain ⟨hyS, rfl⟩ := hy
  exact hne rfl

/-- **Component-Leaf Attachment Bound:** Given an induced tree `T` and a finite family `F`
of components of `G - S` together with target attachment vertices `tgt : Comp → α` in `T`,
if each `D ∈ F` is adjacent to `tgt D`, disjoint from `T`, and has no edges to `T \ {tgt D}`,
then `|T| + |F| ≤ tree(G)`. -/
lemma card_add_comp_leaves_le {G : SimpleGraph α} {S : Finset α}
    {T : Finset α} (hT : (G.induce (T : Set α)).IsTree)
    {F : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (tgt : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α)
    (htgt : ∀ D ∈ F, tgt D ∈ T)
    (hadj : ∀ D ∈ F, AdjComp G S (tgt D) D)
    (hdisj : ∀ D ∈ F, ∀ x, InComp G S x D → x ∉ T)
    (huniq : ∀ D ∈ F, ∀ x, InComp G S x D → ∀ b ∈ T, G.Adj x b → b = tgt D) :
    T.card + F.card ≤ largestInducedTreeSize G := by
  classical
  have hTne : T.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    subst he
    exact hT.connected.nonempty.elim fun x => Set.notMem_empty x.1 (by simpa using x.2)
  let f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α := fun D =>
    if h : D ∈ F then Classical.choose (hadj D h) else hTne.choose
  have hf_spec : ∀ D ∈ F, InComp G S (f D) D ∧ G.Adj (tgt D) (f D) := by
    intro D hD
    simp only [f, dif_pos hD]
    exact Classical.choose_spec (hadj D hD)
  let L : Finset α := F.image f
  have hfinj : Set.InjOn f F := by
    intro D₁ hD₁ D₂ hD₂ heq
    by_contra hne
    exact ne_of_inComp_ne (hf_spec D₁ hD₁).1 (hf_spec D₂ hD₂).1 hne heq
  have hLcard : L.card = F.card := Finset.card_image_of_injOn hfinj
  have hdisjTL : Disjoint T L := by
    rw [Finset.disjoint_right]
    intro x hxL
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hxL
    exact hdisj D hD (f D) (hf_spec D hD).1
  have hindepL : ∀ ⦃x y : α⦄, x ∈ L → y ∈ L → ¬ G.Adj x y := by
    intro x y hx hy
    obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hy
    by_cases hD : D₁ = D₂
    · subst hD; exact G.loopless.irrefl _
    · exact not_adj_of_inComp_ne (hf_spec D₁ hD₁).1 (hf_spec D₂ hD₂).1 hD
  have huniqL : ∀ ⦃x : α⦄, x ∈ L → ∃! a : α, a ∈ T ∧ G.Adj x a := by
    intro x hx
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨tgt D, ⟨htgt D hD, (hf_spec D hD).2.symm⟩, ?_⟩
    rintro b ⟨hbT, hxb⟩
    exact huniq D hD (f D) (hf_spec D hD).1 b hbT hxb
  have htree := induce_union_indep_isTree hT hdisjTL hindepL huniqL
  have hle := card_le_largestInducedTreeSize htree
  rw [Finset.card_union_of_disjoint hdisjTL, hLcard] at hle
  exact hle

open Classical in
/-- Component-star bound: `|N_𝒟(u)| + 1 ≤ tree(G)` for any `u ∈ S`. -/
lemma comp_star_le {G : SimpleGraph α} {S : Finset α}
    (𝒟 : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {u : α} (huS : u ∈ S) :
    (𝒟.filter (AdjComp G S u)).card + 1 ≤ largestInducedTreeSize G := by
  have h := card_add_comp_leaves_le (G := G) (S := S)
    (T := {u}) (induce_singleton_isTree G u)
    (F := 𝒟.filter (AdjComp G S u)) (fun _ => u)
    (fun _ _ => by simp)
    (fun _ hD => (Finset.mem_filter.mp hD).2)
    (fun _ _ x ⟨hxS, _⟩ hx => hxS (Finset.mem_singleton.mp hx ▸ huS))
    (fun _ _ _ _ b hb _ => Finset.mem_singleton.mp hb)
  simpa [Nat.add_comm] using h

open Classical in
/-- Component-double-star bound (Type 1): for `u, v ∈ S` with `G.Adj u v`,
`|N_𝒟(u) △ N_𝒟(v)| + 2 ≤ tree(G)`. -/
lemma comp_double_star_le {G : SimpleGraph α} {S : Finset α}
    (𝒟 : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {u v : α} (huS : u ∈ S) (hvS : v ∈ S) (huv : G.Adj u v) :
    (symmDiff (𝒟.filter (AdjComp G S u)) (𝒟.filter (AdjComp G S v))).card + 2 ≤
      largestInducedTreeSize G := by
  let F := symmDiff (𝒟.filter (AdjComp G S u)) (𝒟.filter (AdjComp G S v))
  let tgt : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α := fun D =>
    if AdjComp G S u D then u else v
  have h := card_add_comp_leaves_le (G := G) (S := S)
    (T := {u, v}) (induce_pair_isTree huv) (F := F) tgt
    (fun D _ => by dsimp [tgt]; split_ifs <;> simp)
    (fun D hD => by
      dsimp [tgt]
      rcases Finset.mem_symmDiff.mp hD with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hu := (Finset.mem_filter.mp h1).2
        simp [hu]
      · have hv := (Finset.mem_filter.mp h1).2
        have hnu : ¬ AdjComp G S u D := fun h => h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h⟩)
        simp [hnu, hv])
    (fun D _ x ⟨hxS, _⟩ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hxS huS
      · exact hxS hvS)
    (fun D hD x hx b hb hxb => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      dsimp [tgt]
      rcases Finset.mem_symmDiff.mp hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu := (Finset.mem_filter.mp h1).2
        have hnv : ¬ AdjComp G S v D := fun h => h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h⟩)
        simp only [hu, ↓reduceIte]
        rcases hb with rfl | rfl
        · rfl
        · exact (hnv ⟨x, hx, hxb.symm⟩).elim
      · have hv := (Finset.mem_filter.mp h1).2
        have hnu : ¬ AdjComp G S u D := fun h => h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h⟩)
        simp only [hnu, ↓reduceIte]
        rcases hb with rfl | rfl
        · exact (hnu ⟨x, hx, hxb.symm⟩).elim
        · rfl)
  rw [Finset.card_pair huv.ne, Nat.add_comm] at h
  exact h

omit [Fintype α] [DecidableEq α] in
/-- Helper: given `u, v ∈ S` (`u ≠ v`) and a component `D₀` of `G - S` adjacent to both `u` and `v`,
there is a chordless walk `p` from `u` to `v` of length `≥ 1`
whose internal vertices all lie in `D₀`. -/
lemma exists_chordless_walk_via_comp {G : SimpleGraph α} {S : Finset α}
    {u v : α} (_huS : u ∈ S) (_hvS : v ∈ S) (huv : u ≠ v)
    (D₀ : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (huD : AdjComp G S u D₀) (hvD : AdjComp G S v D₀) :
    ∃ p : G.Walk u v, IsChordless p ∧ 1 ≤ p.length ∧
      (∀ w ∈ p.support.tail, w ≠ v → InComp G S w D₀) := by
  classical
  by_cases hadj : G.Adj u v
  · refine ⟨Walk.cons hadj Walk.nil, ?_, by simp, ?_⟩
    · refine ⟨by simp [huv], ?_⟩
      intro i j hi hj h
      simp only [Walk.length_cons, Walk.length_nil] at hi hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · exact (G.loopless.irrefl _ h).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (G.loopless.irrefl _ h).elim
    · intro w hw hne
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hw
      exact (hne hw).elim
  · let U : Set α := {w : α | w = u ∨ w = v ∨ InComp G S w D₀}
    have huU : u ∈ U := Or.inl rfl
    have hvU : v ∈ U := Or.inr (Or.inl rfl)
    obtain ⟨x, hxD, hux⟩ := huD
    obtain ⟨y, hyD, hvy⟩ := hvD
    have hreach : (G.induce U).Reachable ⟨u, huU⟩ ⟨v, hvU⟩ := by
      have hxU : x ∈ U := Or.inr (Or.inr hxD)
      have hyU : y ∈ U := Or.inr (Or.inr hyD)
      have h1 : (G.induce U).Reachable ⟨u, huU⟩ ⟨x, hxU⟩ :=
        SimpleGraph.Adj.reachable (show (G.induce U).Adj ⟨u, huU⟩ ⟨x, hxU⟩ from hux)
      have h3 : (G.induce U).Reachable ⟨y, hyU⟩ ⟨v, hvU⟩ :=
        SimpleGraph.Adj.reachable (show (G.induce U).Adj ⟨y, hyU⟩ ⟨v, hvU⟩ from hvy.symm)
      obtain ⟨hxS, hxEq⟩ := hxD
      obtain ⟨hyS, hyEq⟩ := hyD
      have hxyR : (G.induce ((S : Set α)ᶜ)).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ :=
        ConnectedComponent.eq.mp (hxEq.trans hyEq.symm)
      obtain ⟨q⟩ := hxyR
      have h2 : (G.induce U).Reachable ⟨x, hxU⟩ ⟨y, hyU⟩ := by
        have hlift : ∀ {a b : ((S : Set α)ᶜ : Set α)} (w : (G.induce ((S : Set α)ᶜ)).Walk a b)
            (haD : InComp G S a.1 D₀),
            (G.induce U).Reachable ⟨a.1, Or.inr (Or.inr haD)⟩
              ⟨b.1, Or.inr (Or.inr ⟨b.2, (ConnectedComponent.eq.mpr w.reachable.symm).trans haD.2⟩)⟩ := by
          intro a b w haD
          induction w with
          | nil => exact Reachable.refl _
          | @cons a₁ a₂ a₃ ha12 w' ih =>
            have ha2D : InComp G S a₂.1 D₀ :=
              ⟨a₂.2, (ConnectedComponent.eq.mpr ha12.reachable.symm).trans haD.2⟩
            have hadjU : (G.induce U).Adj ⟨a₁.1, Or.inr (Or.inr haD)⟩ ⟨a₂.1, Or.inr (Or.inr ha2D)⟩ := ha12
            exact hadjU.reachable.trans (ih ha2D)
        exact hlift q ⟨hxS, hxEq⟩
      exact h1.trans (h2.trans h3)
    obtain ⟨q, _, hqdist⟩ := hreach.exists_path_of_dist
    have hqchord := isChordless_of_length_eq_dist q hqdist
    let p : G.Walk u v := q.map (SimpleGraph.Embedding.induce U).toHom
    have hpchord : IsChordless p := isChordless_map_induce q hqchord
    have hplen : 1 ≤ p.length := by
      cases hp : p with
      | nil => exact (huv rfl).elim
      | cons _ _ => simp
    refine ⟨p, hpchord, hplen, ?_⟩
    intro w hw hne
    have hw_mem : w ∈ p.support := List.mem_of_mem_tail hw
    have hsupp : p.support = q.support.map (SimpleGraph.Embedding.induce U).toHom := Walk.support_map _ q
    rw [hsupp] at hw_mem
    obtain ⟨w', _, hweq⟩ := List.mem_map.mp hw_mem
    have hweq' : w'.1 = w := hweq
    rcases w'.2 with hwu | hwv | hwD
    · exact (walk_start_not_mem_tail hpchord.1 ((hweq'.symm.trans hwu) ▸ hw)).elim
    · exact (hne (hweq'.symm.trans hwv)).elim
    · exact hweq' ▸ hwD

open Classical in
/-- Type 2 bound: for non-adjacent `u, v ∈ S` sharing a component `D₀` of `G - S`,
`|N_𝒟(u) △ N_𝒟(v)| + 3 ≤ tree(G)`. -/
lemma comp_type2_le {G : SimpleGraph α} {S : Finset α}
    (𝒟 : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {u v : α} (huS : u ∈ S) (hvS : v ∈ S) (huv_ne : u ≠ v) (hnuv : ¬ G.Adj u v)
    (D₀ : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (huD : AdjComp G S u D₀) (hvD : AdjComp G S v D₀) :
    (symmDiff (𝒟.filter (AdjComp G S u)) (𝒟.filter (AdjComp G S v))).card + 3 ≤
      largestInducedTreeSize G := by
  obtain ⟨p, hpchord, _, hpin⟩ := exists_chordless_walk_via_comp huS hvS huv_ne D₀ huD hvD
  have hplen2 : 2 ≤ p.length := by
    cases p with
    | nil => exact (huv_ne rfl).elim
    | @cons _ w _ huw p' =>
      cases p' with
      | nil => exact (hnuv huw).elim
      | cons _ _ => simp
  have hT := hpchord.induce_support_isTree
  have hTcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hpchord.1.support_nodup, p.length_support]
  let F := symmDiff (𝒟.filter (AdjComp G S u)) (𝒟.filter (AdjComp G S v))
  let tgt : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α := fun D =>
    if AdjComp G S u D then u else v
  have hD_ne_D0 : ∀ D ∈ F, D ≠ D₀ := by
    intro D hD heq; subst heq
    rcases Finset.mem_symmDiff.mp hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hvD⟩)
    · exact h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, huD⟩)
  have hbound := card_add_comp_leaves_le (G := G) (S := S) hT (F := F) tgt
    (fun D _ => by dsimp [tgt]; split_ifs <;> simp)
    (fun D hD => by
      dsimp [tgt]
      rcases Finset.mem_symmDiff.mp hD with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [(Finset.mem_filter.mp h1).2]
      · have hnu : ¬ AdjComp G S u D := fun h => h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h⟩)
        simp [hnu, (Finset.mem_filter.mp h1).2])
    (fun D hD x hx hxT => by
      have hx_mem : x ∈ p.support := by simpa using hxT
      rw [← p.cons_tail_support] at hx_mem
      rcases List.mem_cons.mp hx_mem with rfl | hxtail
      · exact hx.1 huS
      · by_cases hxv : x = v
        · exact hx.1 (hxv ▸ hvS)
        · exact ne_of_inComp_ne hx (hpin x hxtail hxv) (hD_ne_D0 D hD) rfl)
    (fun D hD x hx b hb hxb => by
      have hb_mem : b ∈ p.support := by simpa using hb
      rw [← p.cons_tail_support] at hb_mem
      dsimp [tgt]
      rcases Finset.mem_symmDiff.mp hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu := (Finset.mem_filter.mp h1).2
        have hnv : ¬ AdjComp G S v D := fun h => h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h⟩)
        simp only [hu, ↓reduceIte]
        rcases List.mem_cons.mp hb_mem with rfl | hbtail
        · rfl
        · by_cases hbv : b = v
          · exact (hnv ⟨x, hx, hbv ▸ hxb.symm⟩).elim
          · exact (not_adj_of_inComp_ne hx (hpin b hbtail hbv) (hD_ne_D0 D hD) hxb).elim
      · have hv := (Finset.mem_filter.mp h1).2
        have hnu : ¬ AdjComp G S u D := fun h => h2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h⟩)
        simp only [hnu, ↓reduceIte]
        rcases List.mem_cons.mp hb_mem with rfl | hbtail
        · exact (hnu ⟨x, hx, hxb.symm⟩).elim
        · by_cases hbv : b = v
          · exact hbv
          · exact (not_adj_of_inComp_ne hx (hpin b hbtail hbv) (hD_ne_D0 D hD) hxb).elim)
  dsimp only [F] at hbound
  omega

open Classical in
omit [Fintype α] in
/-- Each component `D` of `G - S` (when `G - S` has at least 2 components) has at least `k`
neighbors in `S` under `k`-connectivity. -/
lemma k_le_card_neighbors_of_comp {G : SimpleGraph α} {S : Finset α} {k : ℕ}
    (hkconn : ∀ T : Finset α, T.card < k → (G.induce ((T : Set α)ᶜ)).Connected)
    {D D' : (G.induce ((S : Set α)ᶜ)).ConnectedComponent} (hne : D ≠ D') :
    k ≤ (S.filter (fun u => AdjComp G S u D)).card := by
  let T := S.filter (fun u => AdjComp G S u D)
  by_contra hlt
  push Not at hlt
  have hTconn := hkconn T hlt
  obtain ⟨⟨x, hxS⟩, hxEq⟩ := D.exists_rep
  obtain ⟨⟨y, hyS⟩, hyEq⟩ := D'.exists_rep
  have hxT : x ∉ T := fun h => hxS (Finset.mem_filter.mp h).1
  have hyT : y ∉ T := fun h => hyS (Finset.mem_filter.mp h).1
  obtain ⟨p⟩ := hTconn ⟨x, hxT⟩ ⟨y, hyT⟩
  let C : Set ((T : Set α)ᶜ : Set α) := {w | InComp G S w.1 D}
  have hxC : (⟨x, hxT⟩ : ((T : Set α)ᶜ : Set α)) ∈ C := ⟨hxS, hxEq⟩
  have hyC : (⟨y, hyT⟩ : ((T : Set α)ᶜ : Set α)) ∉ C := fun ⟨_, heq⟩ => hne (heq.symm.trans hyEq)
  obtain ⟨d, _, hd_in, hd_out⟩ := p.exists_boundary_dart C hxC hyC
  by_cases h2S : d.snd.1 ∈ S
  · exact d.snd.2 (Finset.mem_filter.mpr ⟨h2S, d.fst.1, hd_in, d.adj.symm⟩)
  · apply hd_out
    obtain ⟨h1S, h1Eq⟩ := hd_in
    refine ⟨h2S, ?_⟩
    exact (ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨d.fst.1, h1S⟩ ⟨d.snd.1, h2S⟩ from d.adj)).symm).trans h1Eq

/-! ### 3. Counting Contradiction Helper (Pure Finset Algebra) -/

omit [Fintype α] in
/-- Double-counting symmetric difference identity:
`∑ u ∈ S, ∑ v ∈ S, |N_𝒟(u) △ N_𝒟(v)| = 2 * ∑ D ∈ 𝒟, c_D * (|S| - c_D)`. -/
lemma sum_symmDiff_eq {β : Type*} [DecidableEq β]
    (S : Finset α) (𝒟 : Finset β) (R : α → β → Prop) [DecidableRel R] :
    ∑ u ∈ S, ∑ v ∈ S, (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card =
      2 * ∑ D ∈ 𝒟, (S.filter (fun u => R u D)).card * (S.card - (S.filter (fun u => R u D)).card) := by
  have h1 : ∀ u v : α,
      (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card =
        ∑ D ∈ 𝒟, (if (R u D ∧ ¬ R v D) ∨ (R v D ∧ ¬ R u D) then 1 else 0) := by
    intro u v
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext D
    simp only [Finset.mem_symmDiff, Finset.mem_filter]
    tauto
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S) (t := 𝒟)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  let A := S.filter (fun u => R u D)
  let B := S.filter (fun u => ¬ R u D)
  have hBcard : B.card = S.card - A.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : A ∪ B = S := by
      ext u; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    have hsum : A.card + B.card = S.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hinner : ∀ u ∈ S,
      ∑ v ∈ S, (if (R v D ∧ ¬ R u D) ∨ (R u D ∧ ¬ R v D) then 1 else 0) =
        if R u D then B.card else A.card := by
    intro u _
    by_cases hu : R u D
    · simp only [hu, true_and, not_true_eq_false, and_false, false_or, ↓reduceIte]
      rw [← Finset.card_filter]
    · simp only [hu, false_and, not_false_eq_true, and_true, or_false, ↓reduceIte]
      rw [← Finset.card_filter]
  have hsum_eq' : ∑ u ∈ S, ∑ v ∈ S, (if (R v D ∧ ¬ R u D) ∨ (R u D ∧ ¬ R v D) then 1 else 0) =
      ∑ u ∈ S, (if R u D then B.card else A.card) := Finset.sum_congr rfl hinner
  rw [hsum_eq', Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  change A.card * B.card + B.card * A.card = 2 * (A.card * (S.card - A.card))
  rw [hBcard]
  ring

omit [Fintype α] in
/-- **Counting Contradiction:** If `|S| = r`, `|𝒟| = r + 2`, every `u ∈ S` has `d_u ≤ k + 1`,
every `D ∈ 𝒟` has `c_D ≥ k`, and every pair `(u, v) ∈ S' × S'` (where `S' = {u ∈ S | d_u ≥ k}`)
satisfies either `|N_𝒟(u) △ N_𝒟(v)| ≤ k` or `d_u + d_v ≤ 2k`, then `False`. -/
lemma counting_contradiction {β : Type*} [DecidableEq β]
    {S : Finset α} {𝒟 : Finset β} {R : α → β → Prop} [DecidableRel R]
    {k : ℕ} (hk : 1 ≤ k)
    (h𝒟 : 𝒟.card = S.card + 2)
    (hd_le : ∀ u ∈ S, (𝒟.filter (R u)).card ≤ k + 1)
    (hc_ge : ∀ D ∈ 𝒟, k ≤ (S.filter (fun u => R u D)).card)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, k ≤ (𝒟.filter (R u)).card → k ≤ (𝒟.filter (R v)).card →
      (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card ≤ k ∨
        (𝒟.filter (R u)).card + (𝒟.filter (R v)).card ≤ 2 * k) :
    False := by
  set r := S.card
  let d : α → ℕ := fun u => (𝒟.filter (R u)).card
  let c : β → ℕ := fun D => (S.filter (fun u => R u D)).card
  have hd_le' : ∀ u ∈ S, d u ≤ k + 1 := hd_le
  have hc_ge' : ∀ D ∈ 𝒟, k ≤ c D := hc_ge
  have hsum_eq : ∑ D ∈ 𝒟, c D = ∑ u ∈ S, d u := by
    simp only [c, d, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hsum_lo : (r + 2) * k ≤ ∑ D ∈ 𝒟, c D := by
    calc (r + 2) * k = ∑ _D ∈ 𝒟, k := by rw [Finset.sum_const, smul_eq_mul, h𝒟]
      _ ≤ ∑ D ∈ 𝒟, c D := Finset.sum_le_sum fun D hD => hc_ge' D hD
  have hsum_hi : ∑ u ∈ S, d u ≤ r * (k + 1) := by
    calc ∑ u ∈ S, d u ≤ ∑ _u ∈ S, (k + 1) := Finset.sum_le_sum fun u hu => hd_le' u hu
      _ = r * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hr_ge : 2 * k ≤ r := by nlinarith
  have hc_le : ∀ D ∈ 𝒟, c D ≤ r - k := by
    intro D hD
    have hrest : (r + 1) * k ≤ ∑ D' ∈ 𝒟.erase D, c D' := by
      calc (r + 1) * k = (𝒟.erase D).card * k := by rw [Finset.card_erase_of_mem hD, h𝒟]; simp
        _ = ∑ _D' ∈ 𝒟.erase D, k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ D' ∈ 𝒟.erase D, c D' := Finset.sum_le_sum fun D' hD' =>
            hc_ge' D' (Finset.mem_of_mem_erase hD')
    have hsplit := Finset.add_sum_erase 𝒟 c hD
    have hcd : c D + (r + 1) * k ≤ r * (k + 1) := by linarith
    have hk_le_r : k ≤ r := by omega
    have hcd' : c D + (r + 1) * k ≤ (r - k) + (r + 1) * k := by
      have : r * (k + 1) = (r - k) + (r + 1) * k := by zify [hk_le_r]; ring
      omega
    omega
  have hquad : ∀ D ∈ 𝒟, k * (r - k) ≤ c D * (r - c D) := by
    intro D hD
    have h1 := hc_ge' D hD
    have h2 := hc_le D hD
    have hkr : k ≤ r := by omega
    have hcr : c D ≤ r := by omega
    zify [hkr, hcr] at h1 h2 ⊢
    nlinarith
  have hLHS : 2 * ((r + 2) * (k * (r - k))) ≤
      ∑ u ∈ S, ∑ v ∈ S, (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card := by
    rw [sum_symmDiff_eq]
    apply Nat.mul_le_mul_left 2
    calc (r + 2) * (k * (r - k)) = ∑ _D ∈ 𝒟, (k * (r - k)) := by
          rw [Finset.sum_const, smul_eq_mul, h𝒟]
      _ ≤ ∑ D ∈ 𝒟, c D * (r - c D) := Finset.sum_le_sum hquad
  let S1 := S.filter (fun u => d u = k)
  let Z := S.filter (fun u => d u ≤ k - 1)
  have hdef : S1.card + 2 * Z.card ≤ r - 2 * k := by
    have hsum_def : ∑ u ∈ S, (k + 1 - d u) = r * (k + 1) - ∑ u ∈ S, d u := by
      have := Finset.sum_add_distrib (s := S) (f := fun u => k + 1 - d u) (g := d)
      have hconst : ∑ u ∈ S, (k + 1 - d u + d u) = r * (k + 1) := by
        calc ∑ u ∈ S, (k + 1 - d u + d u) = ∑ _u ∈ S, (k + 1) :=
              Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hd_le' u hu)
          _ = r * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hdisj : Disjoint S1 Z := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsub : S1 ∪ Z ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle_sum : S1.card + 2 * Z.card ≤ ∑ u ∈ S, (k + 1 - d u) := by
      calc S1.card + 2 * Z.card
          = ∑ _u ∈ S1, 1 + ∑ _u ∈ Z, 2 := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ u ∈ S1, (k + 1 - d u) + ∑ u ∈ Z, (k + 1 - d u) := by
            apply Nat.add_le_add
            · exact Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
            · exact Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
        _ = ∑ u ∈ S1 ∪ Z, (k + 1 - d u) := (Finset.sum_union hdisj).symm
        _ ≤ ∑ u ∈ S, (k + 1 - d u) := Finset.sum_le_sum_of_subset hsub
    have hsub_le : r * (k + 1) - ∑ u ∈ S, d u ≤ r - 2 * k := by
      have h1 : (r + 2) * k ≤ ∑ u ∈ S, d u := hsum_eq ▸ hsum_lo
      zify [hsum_hi, hr_ge] at h1 ⊢
      nlinarith
    omega
  have hpair_ub : ∀ u ∈ S, ∀ v ∈ S,
      (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card ≤
        (if u ≠ v then k else 0) +
        (if u ∈ S1 ∧ v ≠ u then k else 0) +
        (if u ∈ Z ∧ v ≠ u then k else 0) +
        (if v ∈ Z ∧ u ≠ v then k else 0) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u ≠ v := huv
      have hne' : v ≠ u := Ne.symm huv
      have hcard_le : (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card ≤ d u + d v := by
        have hsub : symmDiff (𝒟.filter (R u)) (𝒟.filter (R v)) ⊆
            𝒟.filter (R u) ∪ 𝒟.filter (R v) := by
          intro x hx
          rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      by_cases huZ : u ∈ Z
      · have hdu : d u ≤ k - 1 := (Finset.mem_filter.mp huZ).2
        have hdv : d v ≤ k + 1 := hd_le' v hv
        have hi1 : (if u ≠ v then k else 0) = k := if_pos hne
        have hi2 : (if u ∈ Z ∧ v ≠ u then k else 0) = k := if_pos ⟨huZ, hne'⟩
        omega
      · by_cases hvZ : v ∈ Z
        · have hdv : d v ≤ k - 1 := (Finset.mem_filter.mp hvZ).2
          have hdu : d u ≤ k + 1 := hd_le' u hu
          have hi1 : (if u ≠ v then k else 0) = k := if_pos hne
          have hi2 : (if v ∈ Z ∧ u ≠ v then k else 0) = k := if_pos ⟨hvZ, hne⟩
          omega
        · have hdu_ge : k ≤ d u := by
            by_contra hlt; exact huZ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
          have hdv_ge : k ≤ d v := by
            by_contra hlt; exact hvZ (Finset.mem_filter.mpr ⟨hv, by omega⟩)
          rcases hpair u hu v hv hdu_ge hdv_ge with hle_k | hsum2k
          · rw [if_pos hne]; omega
          · have hsum2k' : d u + d v ≤ 2 * k := hsum2k
            have huS1 : u ∈ S1 := Finset.mem_filter.mpr ⟨hu, by omega⟩
            rw [if_pos hne, if_pos ⟨huS1, hne'⟩]
            omega
  have hRHS : ∑ u ∈ S, ∑ v ∈ S, (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card ≤
      k * (r * (r - 1) + S1.card * (r - 1) + 2 * Z.card * (r - 1)) := by
    have hsum1 : ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then k else 0) = k * (r * (r - 1)) := by
      have hin : ∀ u ∈ S, ∑ v ∈ S, (if u ≠ v then k else 0) = (r - 1) * k := by
        intro u hu
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
        congr 1
        have : S.filter (fun v => u ≠ v) = S.erase u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
        rw [this, Finset.card_erase_of_mem hu]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul]; ring
    have hsum2 : ∑ u ∈ S, ∑ v ∈ S, (if u ∈ S1 ∧ v ≠ u then k else 0) = k * (S1.card * (r - 1)) := by
      have hin : ∀ u ∈ S, ∑ v ∈ S, (if u ∈ S1 ∧ v ≠ u then k else 0) =
          if u ∈ S1 then (r - 1) * k else 0 := by
        intro u hu
        by_cases hu1 : u ∈ S1
        · simp only [hu1, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
          congr 1
          have : S.filter (fun v => v ≠ u) = S.erase u := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [this, Finset.card_erase_of_mem hu]
        · simp [hu1]
      rw [Finset.sum_congr rfl hin, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, smul_eq_mul]
      have : S.filter (fun u => u ∈ S1) = S1 := by
        ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro h; exact (Finset.mem_filter.mp h).1
      rw [this]; ring
    have hsum3 : ∑ u ∈ S, ∑ v ∈ S, (if u ∈ Z ∧ v ≠ u then k else 0) = k * (Z.card * (r - 1)) := by
      have hin : ∀ u ∈ S, ∑ v ∈ S, (if u ∈ Z ∧ v ≠ u then k else 0) =
          if u ∈ Z then (r - 1) * k else 0 := by
        intro u hu
        by_cases huZ : u ∈ Z
        · simp only [huZ, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
          congr 1
          have : S.filter (fun v => v ≠ u) = S.erase u := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [this, Finset.card_erase_of_mem hu]
        · simp [huZ]
      rw [Finset.sum_congr rfl hin, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, smul_eq_mul]
      have : S.filter (fun u => u ∈ Z) = Z := by
        ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro h; exact (Finset.mem_filter.mp h).1
      rw [this]; ring
    have hsum4 : ∑ u ∈ S, ∑ v ∈ S, (if v ∈ Z ∧ u ≠ v then k else 0) = k * (Z.card * (r - 1)) := by
      rw [Finset.sum_comm]
      simpa [ne_comm] using hsum3
    calc ∑ u ∈ S, ∑ v ∈ S, (symmDiff (𝒟.filter (R u)) (𝒟.filter (R v))).card
        ≤ ∑ u ∈ S, ∑ v ∈ S,
            ((if u ≠ v then k else 0) + (if u ∈ S1 ∧ v ≠ u then k else 0) +
             (if u ∈ Z ∧ v ≠ u then k else 0) + (if v ∈ Z ∧ u ≠ v then k else 0)) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair_ub u hu v hv
      _ = (∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then k else 0)) +
          (∑ u ∈ S, ∑ v ∈ S, (if u ∈ S1 ∧ v ≠ u then k else 0)) +
          (∑ u ∈ S, ∑ v ∈ S, (if u ∈ Z ∧ v ≠ u then k else 0)) +
          (∑ u ∈ S, ∑ v ∈ S, (if v ∈ Z ∧ u ≠ v then k else 0)) := by
          simp only [Finset.sum_add_distrib]
      _ = k * (r * (r - 1) + S1.card * (r - 1) + 2 * Z.card * (r - 1)) := by
          rw [hsum1, hsum2, hsum3, hsum4]; ring
  have hcomb : 2 * ((r + 2) * (k * (r - k))) ≤
      k * (r * (r - 1) + S1.card * (r - 1) + 2 * Z.card * (r - 1)) := hLHS.trans hRHS
  have hlin : r * (r - 1) + S1.card * (r - 1) + 2 * Z.card * (r - 1) ≤
      (2 * r - 2 * k) * (r - 1) := by
    have : r + S1.card + 2 * Z.card ≤ 2 * r - 2 * k := by omega
    calc r * (r - 1) + S1.card * (r - 1) + 2 * Z.card * (r - 1)
        = (r + S1.card + 2 * Z.card) * (r - 1) := by ring
      _ ≤ (2 * r - 2 * k) * (r - 1) := Nat.mul_le_mul_right _ this
  have hfinal : 2 * ((r + 2) * (k * (r - k))) ≤ k * ((2 * r - 2 * k) * (r - 1)) :=
    hcomb.trans (Nat.mul_le_mul_left k hlin)
  have h2kr : 2 * k ≤ 2 * r := by omega
  zify [hr_ge, h2kr, (show 1 ≤ r by omega), (show k ≤ r by omega)] at hfinal
  nlinarith

/-! ### 4. Step 1 (Type-3 Bound in `G - Z`) -/

open Classical in
/-- If two consecutive `S`-vertices `x, y ∈ S` along a chordless walk `Q` in `G` have all
strictly intermediate vertices outside `S`, then `|N_𝒟(x) △ N_𝒟(y)| ≤ k`. -/
lemma symmDiff_le_k_of_consecutive_on_chordless {G : SimpleGraph α} {S : Finset α}
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    (𝒟 : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {u v : α} (Q : G.Walk u v) (hQ : IsChordless Q)
    {i j : ℕ} (hij : i < j) (hj : j ≤ Q.length)
    (hiS : Q.getVert i ∈ S) (hjS : Q.getVert j ∈ S)
    (hmid : ∀ t, i < t → t < j → Q.getVert t ∉ S) :
    (symmDiff (𝒟.filter (AdjComp G S (Q.getVert i)))
              (𝒟.filter (AdjComp G S (Q.getVert j)))).card ≤ k := by
  let x := Q.getVert i
  let y := Q.getVert j
  by_cases hxy : G.Adj x y
  · have := comp_double_star_le 𝒟 hiS hjS hxy; omega
  · have hij2 : i + 2 ≤ j := by
      by_contra hlt
      have heq : j = i + 1 := by omega
      have hadj : G.Adj (Q.getVert i) (Q.getVert (i + 1)) := Q.adj_getVert_succ (by omega)
      exact hxy (show G.Adj (Q.getVert i) (Q.getVert j) from heq ▸ hadj)
    let w₀ := Q.getVert (i + 1)
    have hw₀S : w₀ ∉ S := hmid (i + 1) (by omega) (by omega)
    let D₀ : (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨w₀, hw₀S⟩
    have hmid_in : ∀ t, i < t → t < j → InComp G S (Q.getVert t) D₀ := by
      intro t ht1 ht2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ t by omega)
      subst hd
      induction d with
      | zero => exact ⟨hw₀S, rfl⟩
      | succ d ih =>
        have hprev := ih (by omega) (by omega)
        have htS : Q.getVert (i + 1 + d + 1) ∉ S := hmid _ (by omega) (by omega)
        have hadj : G.Adj (Q.getVert (i + 1 + d)) (Q.getVert (i + 1 + d + 1)) :=
          Q.adj_getVert_succ (by omega)
        obtain ⟨hpS, hpEq⟩ := hprev
        refine ⟨htS, ?_⟩
        exact (ConnectedComponent.eq.mpr
          (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨_, hpS⟩ ⟨_, htS⟩ from hadj)).symm).trans hpEq
    have hxD : AdjComp G S x D₀ :=
      ⟨w₀, ⟨hw₀S, rfl⟩, Q.adj_getVert_succ (by omega)⟩
    have hyD : AdjComp G S y D₀ :=
      ⟨Q.getVert (j - 1), hmid_in (j - 1) (by omega) (by omega),
       (by convert (Q.adj_getVert_succ (i := j - 1) (by omega)).symm using 2; omega)⟩
    have hne : x ≠ y := fun h => by
      have := walk_getVert_inj hQ.1 i j (by omega) hj h; omega
    have := comp_type2_le 𝒟 hiS hjS hne hxy D₀ hxD hyD
    omega

open Classical in
/-- **Type-3 Bound in `G - Z`:** If `u, v ∈ S'` (`d_u, d_v ≥ k`, `d_w ∈ {k, k+1}` for all `w ∈ S'`),
`¬ G.Adj u v`, `N_𝒟(u) ∩ N_𝒟(v) = ∅`, and `u, v` are reachable in `G - Z`, then `d_u + d_v ≤ 2k`. -/
lemma type3_deg_sum_le {G : SimpleGraph α} {S Z : Finset α}
    {k : ℕ} (hk : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (𝒟 : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hd_le : ∀ w ∈ S, (𝒟.filter (AdjComp G S w)).card ≤ k + 1)
    (hd_ge : ∀ w ∈ S, w ∉ Z → k ≤ (𝒟.filter (AdjComp G S w)).card)
    {u v : α} (huS : u ∈ S) (hvS : v ∈ S) (huZ : u ∉ Z) (hvZ : v ∉ Z)
    (hnuv : ¬ G.Adj u v)
    (hdisj_uv : Disjoint (𝒟.filter (AdjComp G S u)) (𝒟.filter (AdjComp G S v)))
    (hreach : (G.induce ((Z : Set α)ᶜ)).Reachable ⟨u, huZ⟩ ⟨v, hvZ⟩) :
    (𝒟.filter (AdjComp G S u)).card + (𝒟.filter (AdjComp G S v)).card ≤ 2 * k := by
  let N : α → Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    fun w => 𝒟.filter (AdjComp G S w)
  have hd_le' : ∀ w ∈ S, (N w).card ≤ k + 1 := hd_le
  have hd_ge' : ∀ w ∈ S, w ∉ Z → k ≤ (N w).card := hd_ge
  have huv_ne : u ≠ v := by
    rintro rfl
    have hpos : 0 < (N u).card := by have := hd_ge' u huS huZ; omega
    obtain ⟨D, hD⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp hdisj_uv hD hD
  obtain ⟨q, _, hqdist⟩ := hreach.exists_path_of_dist
  let Q : G.Walk u v := q.map (SimpleGraph.Embedding.induce ((Z : Set α)ᶜ)).toHom
  have hQ : IsChordless Q := isChordless_map_induce q (isChordless_of_length_eq_dist q hqdist)
  have hQ_notZ : ∀ t ≤ Q.length, Q.getVert t ∉ Z := by
    intro t _
    rw [show Q.getVert t = (q.getVert t).1 from Walk.getVert_map _ _ _]
    exact (q.getVert t).2
  let idxS : Finset ℕ := (Finset.range (Q.length + 1)).filter (fun t => Q.getVert t ∈ S)
  have h0_mem : 0 ∈ idxS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using huS⟩
  have hlen_mem : Q.length ∈ idxS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hvS⟩
  have hconsec_symm : ∀ i ∈ idxS, ∀ j ∈ idxS, i < j →
      (∀ t, i < t → t < j → Q.getVert t ∉ S) →
      (symmDiff (N (Q.getVert i)) (N (Q.getVert j))).card ≤ k := by
    intro i hi j hj hij hmid
    exact symmDiff_le_k_of_consecutive_on_chordless htree 𝒟 Q hQ hij
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hmid
  have hsymm_inter : ∀ x y : α,
      (N x).card + (N y).card = (symmDiff (N x) (N y)).card + 2 * (N x ∩ N y).card := by
    intro x y
    have h1 := Finset.card_union_add_card_inter (N x) (N y)
    have h2 : (symmDiff (N x) (N y)).card + (N x ∩ N y).card = (N x ∪ N y).card := by
      have hdisj : Disjoint (symmDiff (N x) (N y)) (N x ∩ N y) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        rw [Finset.mem_inter] at h2
        rcases Finset.mem_symmDiff.mp h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by tauto)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext D; simp [Finset.mem_symmDiff]; tauto
    omega
  let idxA := idxS.filter (fun t => (N (Q.getVert t) ∩ N u).Nonempty)
  have h0_idxA : 0 ∈ idxA := by
    refine Finset.mem_filter.mpr ⟨h0_mem, ?_⟩
    have : 0 < (N u).card := by have := hd_ge' u huS huZ; omega
    simpa [Finset.inter_self] using Finset.card_pos.mp this
  let a := idxA.max' ⟨0, h0_idxA⟩
  have ha_mem : a ∈ idxA := Finset.max'_mem idxA ⟨0, h0_idxA⟩
  have ha_S : a ∈ idxS := (Finset.mem_filter.mp ha_mem).1
  have ha_le : a ≤ Q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha_S).1)
  have ha_inter_u : (N (Q.getVert a) ∩ N u).Nonempty := (Finset.mem_filter.mp ha_mem).2
  have ha_max : ∀ t ∈ idxS, a < t → Disjoint (N (Q.getVert t)) (N u) := by
    intro t ht hgt
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    intro hne
    have := Finset.le_max' idxA t (Finset.mem_filter.mpr ⟨ht, hne⟩)
    omega
  have ha_lt_len : a < Q.length := by
    by_contra hge
    have heq : a = Q.length := by omega
    rw [heq, Walk.getVert_length] at ha_inter_u
    obtain ⟨D, hD⟩ := ha_inter_u
    rw [Finset.mem_inter] at hD
    exact Finset.disjoint_left.mp hdisj_uv hD.2 hD.1
  have hnext_ex : ∀ t ∈ idxS, t < Q.length →
      ∃ t' ∈ idxS, t < t' ∧ ∀ s, t < s → s < t' → Q.getVert s ∉ S := by
    intro t _ ht
    let above := idxS.filter (fun s => t < s)
    have hne : above.Nonempty := ⟨Q.length, Finset.mem_filter.mpr ⟨hlen_mem, ht⟩⟩
    let t' := above.min' hne
    have ht'_mem := Finset.min'_mem above hne
    refine ⟨t', (Finset.mem_filter.mp ht'_mem).1, (Finset.mem_filter.mp ht'_mem).2, ?_⟩
    intro s hs1 hs2 hsS
    have hs_len : s < Q.length + 1 := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht'_mem).1).1
      omega
    have := Finset.min'_le above s (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_len, hsS⟩, hs1⟩)
    omega
  have ha_pos : 0 < a := by
    obtain ⟨t₁, ht₁S, ht₁pos, hmid0⟩ := hnext_ex 0 h0_mem (by omega)
    have hsym := hconsec_symm 0 h0_mem t₁ ht₁S ht₁pos hmid0
    have hdu := hd_ge' u huS huZ
    have hdt₁ := hd_ge' (Q.getVert t₁) (Finset.mem_filter.mp ht₁S).2
      (hQ_notZ t₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht₁S).1)))
    have hsi := hsymm_inter (Q.getVert t₁) u
    have hne : (N (Q.getVert t₁) ∩ N u).Nonempty := by
      apply Finset.card_pos.mp
      simp only [Walk.getVert_zero] at hsym
      rw [symmDiff_comm] at hsym
      omega
    have := Finset.le_max' idxA t₁ (Finset.mem_filter.mpr ⟨ht₁S, hne⟩)
    omega
  by_cases hav : (N (Q.getVert a) ∩ N v).Nonempty
  · -- Case 1: N(x_a) intersects both N(u) and N(v)
    let xa := Q.getVert a
    have hxaS : xa ∈ S := (Finset.mem_filter.mp ha_S).2
    have hxau : xa ≠ u := fun h => by
      have := walk_getVert_inj hQ.1 a 0 ha_le (Nat.zero_le _) (by simpa [xa] using h); omega
    have hxav : xa ≠ v := fun h => by
      have := walk_getVert_inj hQ.1 a Q.length ha_le le_rfl (by simpa [xa] using h); omega
    obtain ⟨D₁, hD₁⟩ := ha_inter_u
    obtain ⟨D₂, hD₂⟩ := hav
    have hD₁_ne_D₂ : D₁ ≠ D₂ := fun h =>
      Finset.disjoint_left.mp hdisj_uv (Finset.mem_inter.mp hD₁).2 (h ▸ (Finset.mem_inter.mp hD₂).2)
    obtain ⟨P₁, hP₁chord, _, hP₁in⟩ := exists_chordless_walk_via_comp hxaS huS hxau D₁
      (Finset.mem_filter.mp (Finset.mem_inter.mp hD₁).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hD₁).2).2
    obtain ⟨P₂, hP₂chord, _, hP₂in⟩ := exists_chordless_walk_via_comp hxaS hvS hxav D₂
      (Finset.mem_filter.mp (Finset.mem_inter.mp hD₂).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hD₂).2).2
    have hT1 := hP₁chord.induce_support_isTree
    have hT12 : (G.induce ((P₁.support.toFinset ∪ P₂.support.toFinset : Finset α) : Set α)).IsTree := by
      apply induce_attach_chordless_walk hT1 (by simp) P₂ hP₂chord
      · intro w hw hw1
        have hw_mem : w ∈ P₁.support := by simpa using hw1
        rw [← P₁.cons_tail_support] at hw_mem
        rcases List.mem_cons.mp hw_mem with rfl | hw1t
        · exact walk_start_not_mem_tail hP₂chord.1 hw
        · by_cases hwv : w = v
          · rw [hwv] at hw1t
            by_cases hvu : v = u
            · exact huv_ne hvu.symm
            · exact (hP₁in v hw1t hvu).1 hvS
          · by_cases hwu : w = u
            · exact (hP₂in w hw hwv).1 (hwu ▸ huS)
            · exact ne_of_inComp_ne (hP₁in w hw1t hwu) (hP₂in w hw hwv) hD₁_ne_D₂ rfl
      · intro w hw t ht hwt
        have ht_mem : t ∈ P₁.support := by simpa using ht
        rw [← P₁.cons_tail_support] at ht_mem
        rcases List.mem_cons.mp ht_mem with rfl | ht1t
        · refine ⟨rfl, ?_⟩
          have hw_mem : w ∈ P₂.support := List.mem_of_mem_tail hw
          obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
          have hj_le : j ≤ P₂.length := by have := P₂.length_support; omega
          have hgv : P₂.getVert j = w := by rw [← P₂.support_getElem_eq_getVert hj, hwj]
          have h1 := hP₂chord.2 j 0 hj_le (Nat.zero_le _) (by simpa [hgv] using hwt)
          have hj1 : j = 1 := by omega
          subst hj1; simpa [walk_getVert_one] using hgv.symm
        · exfalso
          by_cases hwv : w = v
          · subst hwv
            by_cases htu : t = u
            · exact hnuv (htu ▸ hwt.symm)
            · exact Finset.disjoint_left.mp hdisj_uv (Finset.mem_inter.mp hD₁).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hD₁).1).1,
                  t, hP₁in t ht1t htu, hwt⟩)
          · by_cases htu : t = u
            · exact Finset.disjoint_left.mp hdisj_uv
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hD₂).1).1,
                  w, hP₂in w hw hwv, htu ▸ hwt.symm⟩)
                (Finset.mem_inter.mp hD₂).2
            · exact not_adj_of_inComp_ne (hP₂in w hw hwv) (hP₁in t ht1t htu) hD₁_ne_D₂.symm hwt
    let F₁ := N u \ N xa
    let F₂ := N v \ N xa
    let F := F₁ ∪ F₂
    have hdisjF : Disjoint F₁ F₂ :=
      hdisj_uv.mono Finset.sdiff_subset Finset.sdiff_subset
    let tgt : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α := fun D =>
      if D ∈ F₁ then u else v
    have hT_card : 3 ≤ (P₁.support.toFinset ∪ P₂.support.toFinset).card := by
      have hsub : ({xa, u, v} : Finset α) ⊆ P₁.support.toFinset ∪ P₂.support.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have h3 : ({xa, u, v} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxau, hxav]),
            Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
      exact h3 ▸ Finset.card_le_card hsub
    have hD_ne : ∀ D ∈ F, D ≠ D₁ ∧ D ≠ D₂ := by
      intro D hD
      constructor
      · rintro rfl
        rcases Finset.mem_union.mp hD with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hD₁).1
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hD₁).1
      · rintro rfl
        rcases Finset.mem_union.mp hD with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hD₂).1
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hD₂).1
    have hbound := card_add_comp_leaves_le (G := G) (S := S) hT12 (F := F) tgt
      (fun D _ => by dsimp [tgt]; split_ifs <;> simp)
      (fun D hD => by
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp [h1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2]
        · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
          simp [hn1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2])
      (fun D hD x hx hxT => by
        rcases Finset.mem_union.mp hxT with hx1 | hx2
        · have hx_mem : x ∈ P₁.support := by simpa using hx1
          rw [← P₁.cons_tail_support] at hx_mem
          rcases List.mem_cons.mp hx_mem with rfl | hxt
          · exact hx.1 hxaS
          · by_cases hxu : x = u
            · exact hx.1 (hxu ▸ huS)
            · exact ne_of_inComp_ne hx (hP₁in x hxt hxu) (hD_ne D hD).1 rfl
        · have hx_mem : x ∈ P₂.support := by simpa using hx2
          rw [← P₂.cons_tail_support] at hx_mem
          rcases List.mem_cons.mp hx_mem with rfl | hxt
          · exact hx.1 hxaS
          · by_cases hxv : x = v
            · exact hx.1 (hxv ▸ hvS)
            · exact ne_of_inComp_ne hx (hP₂in x hxt hxv) (hD_ne D hD).2 rfl)
      (fun D hD x hx b hb hxb => by
        have hD_𝒟 : D ∈ 𝒟 := by
          rcases Finset.mem_union.mp hD with h1 | h2
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
        have hnot_xa : D ∉ N xa := by
          rcases Finset.mem_union.mp hD with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2
          · exact (Finset.mem_sdiff.mp h2).2
        have hb_uv : b = u ∨ b = v := by
          rcases Finset.mem_union.mp hb with hb1 | hb2
          · have hb_mem : b ∈ P₁.support := by simpa using hb1
            rw [← P₁.cons_tail_support] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hbt
            · exact (hnot_xa (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
            · by_cases hbu : b = u
              · exact Or.inl hbu
              · exact (not_adj_of_inComp_ne hx (hP₁in b hbt hbu) (hD_ne D hD).1 hxb).elim
          · have hb_mem : b ∈ P₂.support := by simpa using hb2
            rw [← P₂.cons_tail_support] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hbt
            · exact (hnot_xa (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
            · by_cases hbv : b = v
              · exact Or.inr hbv
              · exact (not_adj_of_inComp_ne hx (hP₂in b hbt hbv) (hD_ne D hD).2 hxb).elim
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp only [h1, ↓reduceIte]
          rcases hb_uv with rfl | rfl
          · rfl
          · exact (Finset.disjoint_left.mp hdisj_uv (Finset.mem_sdiff.mp h1).1
              (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
        · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
          simp only [hn1, ↓reduceIte]
          rcases hb_uv with rfl | rfl
          · exact (Finset.disjoint_left.mp hdisj_uv
              (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩) (Finset.mem_sdiff.mp h2).1).elim
          · rfl)
    have hFcard : F.card = F₁.card + F₂.card := Finset.card_union_of_disjoint hdisjF
    have hF1 : F₁.card = (N u).card - (N u ∩ N xa).card := by rw [Finset.card_sdiff, Finset.inter_comm]
    have hF2 : F₂.card = (N v).card - (N v ∩ N xa).card := by rw [Finset.card_sdiff, Finset.inter_comm]
    have hinter_sum : (N u ∩ N xa).card + (N v ∩ N xa).card ≤ (N xa).card := by
      rw [← Finset.card_union_of_disjoint (hdisj_uv.mono Finset.inter_subset_left Finset.inter_subset_left)]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hdxa : (N xa).card ≤ k + 1 := hd_le' xa hxaS
    have hle1 : (N u ∩ N xa).card ≤ (N u).card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (N v ∩ N xa).card ≤ (N v).card := Finset.card_le_card Finset.inter_subset_left
    change (N u).card + (N v).card ≤ 2 * k
    omega
  · -- Case 2: N(x_a) ∩ N(v) = ∅. Let b > a be the smallest index in idxS with (N(x_b) ∩ N(v)).Nonempty.
    let idxB := idxS.filter (fun t => a < t ∧ (N (Q.getVert t) ∩ N v).Nonempty)
    have hlen_idxB : Q.length ∈ idxB := by
      refine Finset.mem_filter.mpr ⟨hlen_mem, ha_lt_len, ?_⟩
      have : 0 < (N v).card := by have := hd_ge' v hvS hvZ; omega
      simpa [Finset.inter_self] using Finset.card_pos.mp this
    let b := idxB.min' ⟨Q.length, hlen_idxB⟩
    have hb_mem : b ∈ idxB := Finset.min'_mem idxB ⟨Q.length, hlen_idxB⟩
    have hb_S : b ∈ idxS := (Finset.mem_filter.mp hb_mem).1
    have hab : a < b := (Finset.mem_filter.mp hb_mem).2.1
    have hb_le : b ≤ Q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb_S).1)
    have hb_inter_v : (N (Q.getVert b) ∩ N v).Nonempty := (Finset.mem_filter.mp hb_mem).2.2
    have hb_min' : ∀ t ∈ idxS, a ≤ t → t < b → Disjoint (N (Q.getVert t)) (N v) := by
      intro t ht hta htb
      rcases eq_or_lt_of_le hta with rfl | hgt
      · rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        exact hav
      · rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hne
        have := Finset.min'_le idxB t (Finset.mem_filter.mpr ⟨ht, hgt, hne⟩)
        omega
    have hb_lt_len : b < Q.length := by
      let below := idxS.filter (fun s => s < Q.length)
      have hne_below : below.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha_S, ha_lt_len⟩⟩
      let t_prev := below.max' hne_below
      have htp_mem := Finset.max'_mem below hne_below
      have htp_S : t_prev ∈ idxS := (Finset.mem_filter.mp htp_mem).1
      have htp_lt : t_prev < Q.length := (Finset.mem_filter.mp htp_mem).2
      have hmid_last : ∀ s, t_prev < s → s < Q.length → Q.getVert s ∉ S := by
        intro s hs1 hs2 hsS
        have := Finset.le_max' below s (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, hs2⟩)
        omega
      have hsym := hconsec_symm t_prev htp_S Q.length hlen_mem htp_lt hmid_last
      have hdv := hd_ge' v hvS hvZ
      have hdtp := hd_ge' (Q.getVert t_prev) (Finset.mem_filter.mp htp_S).2 (hQ_notZ t_prev (by omega))
      have hsi := hsymm_inter (Q.getVert t_prev) v
      have hne_inter : (N (Q.getVert t_prev) ∩ N v).Nonempty := by
        apply Finset.card_pos.mp
        simp only [Walk.getVert_length] at hsym
        omega
      have ha_le_tp : a ≤ t_prev := Finset.le_max' below a (Finset.mem_filter.mpr ⟨ha_S, ha_lt_len⟩)
      have ha_lt_tp : a < t_prev := by
        rcases eq_or_lt_of_le ha_le_tp with heq | hgt
        · exfalso; exact hav (heq ▸ hne_inter)
        · exact hgt
      have hle_b : b ≤ t_prev := Finset.min'_le idxB t_prev (Finset.mem_filter.mpr ⟨htp_S, ha_lt_tp, hne_inter⟩)
      omega
    let Qab := (Q.take b).drop a
    have hQab_chord : IsChordless Qab := isChordless_take_drop Q hQ (by omega) hb_le
    have hQab_gv : ∀ t ≤ b - a, Qab.getVert t = Q.getVert (a + t) := by
      intro t ht
      rw [Walk.drop_getVert, Walk.take_getVert, Nat.min_eq_right (by omega)]
    have hQab_len : Qab.length = b - a := by
      simp [Qab, Walk.drop_length, Walk.take_length, Nat.min_eq_left hb_le]
    have hQab_mem : ∀ w ∈ Qab.support, ∃ t, a ≤ t ∧ t ≤ b ∧ Q.getVert t = w := by
      intro w hw
      obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw
      have hj_le : j ≤ b - a := by have := Qab.length_support; omega
      refine ⟨a + j, by omega, by omega, ?_⟩
      rw [← hQab_gv j hj_le, ← Qab.support_getElem_eq_getVert hj, hwj]
    let xa := Q.getVert a
    let xb := Q.getVert b
    have hxaS : xa ∈ S := (Finset.mem_filter.mp ha_S).2
    have hxbS : xb ∈ S := (Finset.mem_filter.mp hb_S).2
    have hxau : xa ≠ u := fun h => by
      have := walk_getVert_inj hQ.1 a 0 ha_le (Nat.zero_le _) (by simpa [xa] using h); omega
    have hxbv : xb ≠ v := fun h => by
      have := walk_getVert_inj hQ.1 b Q.length hb_le le_rfl (by simpa [xb] using h); omega
    have hno_u_Qab : ∀ t, a < t → t ≤ b → ¬ G.Adj u (Q.getVert t) := by
      intro t ht1 ht2 hadj
      have := hQ.2 0 t (Nat.zero_le _) (by omega) (by simpa using hadj)
      omega
    have hno_v_Qab : ∀ t, a ≤ t → t < b → ¬ G.Adj v (Q.getVert t) := by
      intro t ht1 ht2 hadj
      have := hQ.2 Q.length t le_rfl (by omega) (by simpa using hadj)
      omega
    have hQab_comp_adj : ∀ t, a < t → t < b → ∀ htS : Q.getVert t ∉ S,
        let Dstar := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨Q.getVert t, htS⟩
        (∃ s₁ ∈ idxS, a < s₁ ∧ AdjComp G S (Q.getVert s₁) Dstar) ∧
        (∃ s₂ ∈ idxS, a ≤ s₂ ∧ s₂ < b ∧ AdjComp G S (Q.getVert s₂) Dstar) := by
      intro t ht1 ht2 htS
      dsimp only
      let Dstar := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨Q.getVert t, htS⟩
      let rightS := idxS.filter (fun s => t < s)
      have hrne : rightS.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb_S, ht2⟩⟩
      let s₁ := rightS.min' hrne
      have hs₁_mem := Finset.min'_mem rightS hrne
      have hs₁_S : s₁ ∈ idxS := (Finset.mem_filter.mp hs₁_mem).1
      have hs₁_gt : t < s₁ := (Finset.mem_filter.mp hs₁_mem).2
      have hs₁_le : s₁ ≤ b := Finset.min'_le rightS b (Finset.mem_filter.mpr ⟨hb_S, ht2⟩)
      let leftS := idxS.filter (fun s => s < t)
      have hlne : leftS.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha_S, ht1⟩⟩
      let s₂ := leftS.max' hlne
      have hs₂_mem := Finset.max'_mem leftS hlne
      have hs₂_S : s₂ ∈ idxS := (Finset.mem_filter.mp hs₂_mem).1
      have hs₂_lt : s₂ < t := (Finset.mem_filter.mp hs₂_mem).2
      have hs₂_ge : a ≤ s₂ := Finset.le_max' leftS a (Finset.mem_filter.mpr ⟨ha_S, ht1⟩)
      have hmid : ∀ s, s₂ < s → s < s₁ → Q.getVert s ∉ S := by
        intro s hs1 hs2 hsS
        by_cases hst : s < t
        · have := Finset.le_max' leftS s (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, hst⟩)
          omega
        · by_cases hts : t < s
          · have := Finset.min'_le rightS s (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, hts⟩)
            omega
          · exact htS (by rwa [show t = s by omega])
      have hsame : ∀ s, s₂ < s → s < s₁ → InComp G S (Q.getVert s) Dstar := by
        intro s hs1 hs2
        have hstep : ∀ p₁ d (hp1 : s₂ < p₁) (hp2 : p₁ + d < s₁),
            (G.induce ((S : Set α)ᶜ)).Reachable
              ⟨Q.getVert p₁, hmid p₁ hp1 (by omega)⟩
              ⟨Q.getVert (p₁ + d), hmid (p₁ + d) (by omega) hp2⟩ := by
          intro p₁ d
          induction d with
          | zero => intro hp1 hp2; exact Reachable.refl _
          | succ d ih =>
            intro hp1 hp2
            have hprev := ih hp1 (by omega)
            have hadj : G.Adj (Q.getVert (p₁ + d)) (Q.getVert (p₁ + d + 1)) :=
              Q.adj_getVert_succ (by omega)
            exact hprev.trans (SimpleGraph.Adj.reachable
              (show (G.induce ((S : Set α)ᶜ)).Adj ⟨_, hmid _ (by omega) (by omega)⟩
                ⟨_, hmid _ (by omega) (by omega)⟩ from hadj))
        refine ⟨hmid s hs1 hs2, ?_⟩
        by_cases hst : s ≤ t
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hst
          have hr := hstep s d hs1 (by omega)
          have heq : (⟨Q.getVert (s + d), hmid (s + d) (by omega) (by omega)⟩ : ((S : Set α)ᶜ : Set α)) =
              ⟨Q.getVert t, htS⟩ := Subtype.ext (congrArg Q.getVert hd.symm)
          exact ConnectedComponent.eq.mpr (heq ▸ hr)
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
          have hr := hstep t d hs₂_lt (by omega)
          have heq : (⟨Q.getVert (t + d), hmid (t + d) (by omega) (by omega)⟩ : ((S : Set α)ᶜ : Set α)) =
              ⟨Q.getVert s, hmid s hs1 hs2⟩ := Subtype.ext (congrArg Q.getVert hd.symm)
          exact ConnectedComponent.eq.mpr (heq ▸ hr).symm
      refine ⟨⟨s₁, hs₁_S, by omega, Q.getVert (s₁ - 1), hsame (s₁ - 1) (by omega) (by omega),
        by convert (Q.adj_getVert_succ (i := s₁ - 1) (by omega)).symm using 2; omega⟩,
        ⟨s₂, hs₂_S, hs₂_ge, by omega, Q.getVert (s₂ + 1), hsame (s₂ + 1) (by omega) (by omega),
        Q.adj_getVert_succ (by omega)⟩⟩
    obtain ⟨Du, hDu⟩ := ha_inter_u
    obtain ⟨Dv, hDv⟩ := hb_inter_v
    have hDu_ne_Dv : Du ≠ Dv := fun h =>
      Finset.disjoint_left.mp hdisj_uv (Finset.mem_inter.mp hDu).2 (h ▸ (Finset.mem_inter.mp hDv).2)
    obtain ⟨Pu, hPu_chord, _, hPu_in⟩ := exists_chordless_walk_via_comp hxaS huS hxau Du
      (Finset.mem_filter.mp (Finset.mem_inter.mp hDu).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hDu).2).2
    obtain ⟨Pv, hPv_chord, _, hPv_in⟩ := exists_chordless_walk_via_comp hxbS hvS hxbv Dv
      (Finset.mem_filter.mp (Finset.mem_inter.mp hDv).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hDv).2).2
    have hT0 := hQab_chord.induce_support_isTree
    have hxa_T0 : xa ∈ Qab.support.toFinset := by
      have h0 : Qab.getVert 0 = xa := hQab_gv 0 (Nat.zero_le _)
      rw [← h0]
      exact List.mem_toFinset.mpr (Qab.getVert_mem_support 0)
    have hxb_T0 : xb ∈ Qab.support.toFinset := by
      have hl : Qab.getVert (b - a) = xb := by
        simpa [Nat.add_sub_cancel' (le_of_lt hab)] using hQab_gv (b - a) le_rfl
      rw [← hl]
      exact List.mem_toFinset.mpr (Qab.getVert_mem_support (b - a))
    have hDu_not_Qab : ∀ t, a < t → t ≤ b → ∀ w, InComp G S w Du →
        w ≠ Q.getVert t ∧ ¬ G.Adj w (Q.getVert t) := by
      intro t ht1 ht2 w hwDu
      by_cases htS : Q.getVert t ∈ S
      · refine ⟨fun h => hwDu.1 (h ▸ htS), fun hadj => ?_⟩
        have ht_idx : t ∈ idxS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htS⟩
        exact Finset.disjoint_left.mp (ha_max t ht_idx ht1)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hDu).2).1, w, hwDu, hadj.symm⟩)
          (Finset.mem_inter.mp hDu).2
      · have htb : t < b := lt_of_le_of_ne ht2 (fun h => htS (h ▸ hxbS))
        obtain ⟨⟨s₁, hs₁S, hs₁gt, hs₁adj⟩, _⟩ := hQab_comp_adj t ht1 htb htS
        let Dstar := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨Q.getVert t, htS⟩
        have hne : Du ≠ Dstar := by
          rintro rfl
          exact Finset.disjoint_left.mp (ha_max s₁ hs₁S hs₁gt)
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hDu).2).1, hs₁adj⟩)
            (Finset.mem_inter.mp hDu).2
        exact ⟨ne_of_inComp_ne hwDu ⟨htS, rfl⟩ hne, not_adj_of_inComp_ne hwDu ⟨htS, rfl⟩ hne⟩
    have hDv_not_Qab : ∀ t, a ≤ t → t < b → ∀ w, InComp G S w Dv →
        w ≠ Q.getVert t ∧ ¬ G.Adj w (Q.getVert t) := by
      intro t ht1 ht2 w hwDv
      by_cases htS : Q.getVert t ∈ S
      · refine ⟨fun h => hwDv.1 (h ▸ htS), fun hadj => ?_⟩
        have ht_idx : t ∈ idxS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htS⟩
        exact Finset.disjoint_left.mp (hb_min' t ht_idx ht1 ht2)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hDv).2).1, w, hwDv, hadj.symm⟩)
          (Finset.mem_inter.mp hDv).2
      · have hta : a < t := lt_of_le_of_ne ht1 (fun h => htS (h ▸ hxaS))
        obtain ⟨_, ⟨s₂, hs₂S, hs₂ge, hs₂lt, hs₂adj⟩⟩ := hQab_comp_adj t hta ht2 htS
        let Dstar := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨Q.getVert t, htS⟩
        have hne : Dv ≠ Dstar := by
          rintro rfl
          exact Finset.disjoint_left.mp (hb_min' s₂ hs₂S hs₂ge hs₂lt)
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hDv).2).1, hs₂adj⟩)
            (Finset.mem_inter.mp hDv).2
        exact ⟨ne_of_inComp_ne hwDv ⟨htS, rfl⟩ hne, not_adj_of_inComp_ne hwDv ⟨htS, rfl⟩ hne⟩
    have hT1 : (G.induce ((Qab.support.toFinset ∪ Pu.support.toFinset : Finset α) : Set α)).IsTree := by
      apply induce_attach_chordless_walk hT0 hxa_T0 Pu hPu_chord
      · intro w hw hwT0
        obtain ⟨t, ht1, ht2, rfl⟩ := hQab_mem w (by simpa using hwT0)
        rcases eq_or_lt_of_le ht1 with rfl | htgt
        · exact walk_start_not_mem_tail hPu_chord.1 hw
        · by_cases hwu : Q.getVert t = u
          · have := walk_getVert_inj hQ.1 t 0 (by omega) (Nat.zero_le _) (by simpa using hwu); omega
          · exact (hDu_not_Qab t htgt ht2 _ (hPu_in _ hw hwu)).1 rfl
      · intro w hw z hz hwz
        obtain ⟨t, ht1, ht2, rfl⟩ := hQab_mem z (by simpa using hz)
        rcases eq_or_lt_of_le ht1 with rfl | htgt
        · refine ⟨rfl, ?_⟩
          have hw_mem : w ∈ Pu.support := List.mem_of_mem_tail hw
          obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
          have hj_le : j ≤ Pu.length := by have := Pu.length_support; omega
          have hgv : Pu.getVert j = w := by rw [← Pu.support_getElem_eq_getVert hj, hwj]
          have h1 := hPu_chord.2 j 0 hj_le (Nat.zero_le _) (by simpa [hgv] using hwz)
          have hj1 : j = 1 := by omega
          subst hj1; simpa [walk_getVert_one] using hgv.symm
        · exfalso
          by_cases hwu : w = u
          · exact hno_u_Qab t htgt ht2 (hwu ▸ hwz)
          · exact (hDu_not_Qab t htgt ht2 w (hPu_in w hw hwu)).2 hwz
    let T1 := Qab.support.toFinset ∪ Pu.support.toFinset
    have hT2 : (G.induce ((T1 ∪ Pv.support.toFinset : Finset α) : Set α)).IsTree := by
      apply induce_attach_chordless_walk hT1 (Finset.mem_union_left _ hxb_T0) Pv hPv_chord
      · intro w hw hwT1
        rcases Finset.mem_union.mp hwT1 with hwQ | hwPu
        · obtain ⟨t, ht1, ht2, rfl⟩ := hQab_mem w (by simpa using hwQ)
          rcases eq_or_lt_of_le ht2 with rfl | htlt
          · exact walk_start_not_mem_tail hPv_chord.1 hw
          · by_cases hwv : Q.getVert t = v
            · have := walk_getVert_inj hQ.1 t Q.length (by omega) le_rfl (by simpa using hwv); omega
            · exact (hDv_not_Qab t ht1 htlt _ (hPv_in _ hw hwv)).1 rfl
        · have hw_mem : w ∈ Pu.support := by simpa using hwPu
          rw [← Pu.cons_tail_support] at hw_mem
          rcases List.mem_cons.mp hw_mem with rfl | hwPut
          · by_cases hwv : xa = v
            · have := walk_getVert_inj hQ.1 a Q.length ha_le le_rfl (by simpa [xa] using hwv); omega
            · exact (hPv_in xa hw hwv).1 hxaS
          · by_cases hwv : w = v
            · by_cases hvu : v = u
              · exact huv_ne hvu.symm
              · exact (hPu_in v (hwv ▸ hwPut) hvu).1 hvS
            · by_cases hwu : w = u
              · exact (hPv_in w hw hwv).1 (hwu ▸ huS)
              · exact ne_of_inComp_ne (hPu_in w hwPut hwu) (hPv_in w hw hwv) hDu_ne_Dv rfl
      · intro w hw z hz hwz
        rcases Finset.mem_union.mp hz with hzQ | hzPu
        · obtain ⟨t, ht1, ht2, rfl⟩ := hQab_mem z (by simpa using hzQ)
          rcases eq_or_lt_of_le ht2 with rfl | htlt
          · refine ⟨rfl, ?_⟩
            have hw_mem : w ∈ Pv.support := List.mem_of_mem_tail hw
            obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
            have hj_le : j ≤ Pv.length := by have := Pv.length_support; omega
            have hgv : Pv.getVert j = w := by rw [← Pv.support_getElem_eq_getVert hj, hwj]
            have h1 := hPv_chord.2 j 0 hj_le (Nat.zero_le _) (by simpa [hgv] using hwz)
            have hj1 : j = 1 := by omega
            subst hj1; simpa [walk_getVert_one] using hgv.symm
          · exfalso
            by_cases hwv : w = v
            · exact hno_v_Qab t ht1 htlt (hwv ▸ hwz)
            · exact (hDv_not_Qab t ht1 htlt w (hPv_in w hw hwv)).2 hwz
        · exfalso
          have hz_mem : z ∈ Pu.support := by simpa using hzPu
          rw [← Pu.cons_tail_support] at hz_mem
          rcases List.mem_cons.mp hz_mem with hzx | hzPut
          · rw [hzx] at hwz
            have hwz' : G.Adj w (Q.getVert a) := hwz
            by_cases hwv : w = v
            · exact hno_v_Qab a le_rfl hab (hwv ▸ hwz')
            · exact (hDv_not_Qab a le_rfl hab w (hPv_in w hw hwv)).2 hwz'
          · by_cases hwv : w = v
            · subst hwv
              by_cases hzu : z = u
              · exact hnuv (hzu ▸ hwz.symm)
              · exact Finset.disjoint_left.mp hdisj_uv (Finset.mem_inter.mp hDu).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hDu).1).1,
                    z, hPu_in z hzPut hzu, hwz⟩)
            · by_cases hzu : z = u
              · exact Finset.disjoint_left.mp hdisj_uv
                  (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hDv).1).1,
                    w, hPv_in w hw hwv, hzu ▸ hwz.symm⟩)
                  (Finset.mem_inter.mp hDv).2
              · exact not_adj_of_inComp_ne (hPv_in w hw hwv) (hPu_in z hzPut hzu) hDu_ne_Dv.symm hwz
    let T2 := T1 ∪ Pv.support.toFinset
    let F₁ := N u \ N xa
    let F₂ := N v \ N xb
    let F := F₁ ∪ F₂
    have hdisjF : Disjoint F₁ F₂ :=
      hdisj_uv.mono Finset.sdiff_subset Finset.sdiff_subset
    let tgt : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α := fun D =>
      if D ∈ F₁ then u else v
    have hD_ne_DuDv : ∀ D ∈ F, D ≠ Du ∧ D ≠ Dv := by
      intro D hD
      constructor
      · rintro rfl
        rcases Finset.mem_union.mp hD with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hDu).1
        · exact Finset.disjoint_left.mp hdisj_uv (Finset.mem_inter.mp hDu).2 (Finset.mem_sdiff.mp h2).1
      · rintro rfl
        rcases Finset.mem_union.mp hD with h1 | h2
        · exact Finset.disjoint_left.mp hdisj_uv (Finset.mem_sdiff.mp h1).1 (Finset.mem_inter.mp hDv).2
        · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hDv).1
    have hF1_not_Qab : ∀ D ∈ F₁, ∀ t, a ≤ t → t ≤ b → ∀ x, InComp G S x D →
        x ≠ Q.getVert t ∧ ¬ G.Adj x (Q.getVert t) := by
      intro D hD t ht1 ht2 x hxD
      have hDu_mem := (Finset.mem_sdiff.mp hD).1
      have hD_not_xa := (Finset.mem_sdiff.mp hD).2
      have hD_𝒟 := (Finset.mem_filter.mp hDu_mem).1
      by_cases htS : Q.getVert t ∈ S
      · refine ⟨fun h => hxD.1 (h ▸ htS), fun hadj => ?_⟩
        rcases eq_or_lt_of_le ht1 with rfl | htgt
        · exact hD_not_xa (Finset.mem_filter.mpr ⟨hD_𝒟, x, hxD, hadj.symm⟩)
        · exact Finset.disjoint_left.mp (ha_max t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htS⟩) htgt)
            (Finset.mem_filter.mpr ⟨hD_𝒟, x, hxD, hadj.symm⟩) hDu_mem
      · have hta : a < t := lt_of_le_of_ne ht1 (fun h => htS (h ▸ hxaS))
        have htb : t < b := lt_of_le_of_ne ht2 (fun h => htS (h ▸ hxbS))
        obtain ⟨⟨s₁, hs₁S, hs₁gt, hs₁adj⟩, _⟩ := hQab_comp_adj t hta htb htS
        let Dstar := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨Q.getVert t, htS⟩
        have hne : D ≠ Dstar := by
          rintro rfl
          exact Finset.disjoint_left.mp (ha_max s₁ hs₁S hs₁gt)
            (Finset.mem_filter.mpr ⟨hD_𝒟, hs₁adj⟩) hDu_mem
        exact ⟨ne_of_inComp_ne hxD ⟨htS, rfl⟩ hne, not_adj_of_inComp_ne hxD ⟨htS, rfl⟩ hne⟩
    have hF2_not_Qab : ∀ D ∈ F₂, ∀ t, a ≤ t → t ≤ b → ∀ x, InComp G S x D →
        x ≠ Q.getVert t ∧ ¬ G.Adj x (Q.getVert t) := by
      intro D hD t ht1 ht2 x hxD
      have hDv_mem := (Finset.mem_sdiff.mp hD).1
      have hD_not_xb := (Finset.mem_sdiff.mp hD).2
      have hD_𝒟 := (Finset.mem_filter.mp hDv_mem).1
      by_cases htS : Q.getVert t ∈ S
      · refine ⟨fun h => hxD.1 (h ▸ htS), fun hadj => ?_⟩
        rcases eq_or_lt_of_le ht2 with rfl | htlt
        · exact hD_not_xb (Finset.mem_filter.mpr ⟨hD_𝒟, x, hxD, hadj.symm⟩)
        · exact Finset.disjoint_left.mp (hb_min' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htS⟩) ht1 htlt)
            (Finset.mem_filter.mpr ⟨hD_𝒟, x, hxD, hadj.symm⟩) hDv_mem
      · have hta : a < t := lt_of_le_of_ne ht1 (fun h => htS (h ▸ hxaS))
        have htb : t < b := lt_of_le_of_ne ht2 (fun h => htS (h ▸ hxbS))
        obtain ⟨_, ⟨s₂, hs₂S, hs₂ge, hs₂lt, hs₂adj⟩⟩ := hQab_comp_adj t hta htb htS
        let Dstar := (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨Q.getVert t, htS⟩
        have hne : D ≠ Dstar := by
          rintro rfl
          exact Finset.disjoint_left.mp (hb_min' s₂ hs₂S hs₂ge hs₂lt)
            (Finset.mem_filter.mpr ⟨hD_𝒟, hs₂adj⟩) hDv_mem
        exact ⟨ne_of_inComp_ne hxD ⟨htS, rfl⟩ hne, not_adj_of_inComp_ne hxD ⟨htS, rfl⟩ hne⟩
    have hbound := card_add_comp_leaves_le (G := G) (S := S) hT2 (F := F) tgt
      (fun D _ => by
        dsimp [tgt]
        split_ifs
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        · exact Finset.mem_union_right _ (by simp))
      (fun D hD => by
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp [h1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2]
        · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
          simp [hn1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2])
      (fun D hD x hx hxT2 => by
        rcases Finset.mem_union.mp hxT2 with hxT1 | hxPv
        · rcases Finset.mem_union.mp hxT1 with hxQ | hxPu
          · obtain ⟨t, ht1, ht2, rfl⟩ := hQab_mem x (by simpa using hxQ)
            rcases Finset.mem_union.mp hD with h1 | h2
            · exact (hF1_not_Qab D h1 t ht1 ht2 _ hx).1 rfl
            · exact (hF2_not_Qab D h2 t ht1 ht2 _ hx).1 rfl
          · have hx_mem : x ∈ Pu.support := by simpa using hxPu
            rw [← Pu.cons_tail_support] at hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hxt
            · exact hx.1 hxaS
            · by_cases hxu : x = u
              · exact hx.1 (hxu ▸ huS)
              · exact ne_of_inComp_ne hx (hPu_in x hxt hxu) (hD_ne_DuDv D hD).1 rfl
        · have hx_mem : x ∈ Pv.support := by simpa using hxPv
          rw [← Pv.cons_tail_support] at hx_mem
          rcases List.mem_cons.mp hx_mem with rfl | hxt
          · exact hx.1 hxbS
          · by_cases hxv : x = v
            · exact hx.1 (hxv ▸ hvS)
            · exact ne_of_inComp_ne hx (hPv_in x hxt hxv) (hD_ne_DuDv D hD).2 rfl)
      (fun D hD x hx z hz hxz => by
        have hD_𝒟 : D ∈ 𝒟 := by
          rcases Finset.mem_union.mp hD with h1 | h2
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
        have hz_uv : z = u ∨ z = v := by
          rcases Finset.mem_union.mp hz with hzT1 | hzPv
          · rcases Finset.mem_union.mp hzT1 with hzQ | hzPu
            · obtain ⟨t, ht1, ht2, rfl⟩ := hQab_mem z (by simpa using hzQ)
              rcases Finset.mem_union.mp hD with h1 | h2
              · exact ((hF1_not_Qab D h1 t ht1 ht2 x hx).2 hxz).elim
              · exact ((hF2_not_Qab D h2 t ht1 ht2 x hx).2 hxz).elim
            · have hz_mem : z ∈ Pu.support := by simpa using hzPu
              rw [← Pu.cons_tail_support] at hz_mem
              rcases List.mem_cons.mp hz_mem with rfl | hzt
              · rcases Finset.mem_union.mp hD with h1 | h2
                · exact ((hF1_not_Qab D h1 a le_rfl (le_of_lt hab) x hx).2 hxz).elim
                · exact ((hF2_not_Qab D h2 a le_rfl (le_of_lt hab) x hx).2 hxz).elim
              · by_cases hzu : z = u
                · exact Or.inl hzu
                · exact (not_adj_of_inComp_ne hx (hPu_in z hzt hzu) (hD_ne_DuDv D hD).1 hxz).elim
          · have hz_mem : z ∈ Pv.support := by simpa using hzPv
            rw [← Pv.cons_tail_support] at hz_mem
            rcases List.mem_cons.mp hz_mem with rfl | hzt
            · rcases Finset.mem_union.mp hD with h1 | h2
              · exact ((hF1_not_Qab D h1 b (le_of_lt hab) le_rfl x hx).2 hxz).elim
              · exact ((hF2_not_Qab D h2 b (le_of_lt hab) le_rfl x hx).2 hxz).elim
            · by_cases hzv : z = v
              · exact Or.inr hzv
              · exact (not_adj_of_inComp_ne hx (hPv_in z hzt hzv) (hD_ne_DuDv D hD).2 hxz).elim
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp only [h1, ↓reduceIte]
          rcases hz_uv with rfl | rfl
          · rfl
          · exact (Finset.disjoint_left.mp hdisj_uv (Finset.mem_sdiff.mp h1).1
              (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxz.symm⟩)).elim
        · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
          simp only [hn1, ↓reduceIte]
          rcases hz_uv with rfl | rfl
          · exact (Finset.disjoint_left.mp hdisj_uv
              (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxz.symm⟩) (Finset.mem_sdiff.mp h2).1).elim
          · rfl)
    have hFcard : F.card = F₁.card + F₂.card := Finset.card_union_of_disjoint hdisjF
    have hF1 : F₁.card = (N u).card - (N u ∩ N xa).card := by rw [Finset.card_sdiff, Finset.inter_comm]
    have hF2 : F₂.card = (N v).card - (N v ∩ N xb).card := by rw [Finset.card_sdiff, Finset.inter_comm]
    have hle1 : (N u ∩ N xa).card ≤ (N u).card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (N v ∩ N xb).card ≤ (N v).card := Finset.card_le_card Finset.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁gt, hmid_a⟩ := hnext_ex a ha_S ha_lt_len
    have ht₁_le_b : t₁ ≤ b := by
      by_contra hgt
      exact hmid_a b hab (by omega) hxbS
    rcases eq_or_lt_of_le ht₁_le_b with rfl | ht₁_lt_b
    · have hT2_card : 4 ≤ T2.card := by
        have hsub : ({u, xa, xb, v} : Finset α) ⊆ T2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxa_T0)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxb_T0)
          · exact Finset.mem_union_right _ (by simp)
        have hxab : xa ≠ xb := fun h => by have := walk_getVert_inj hQ.1 a b ha_le hb_le h; omega
        have hub : u ≠ xb := fun h => by
          have := walk_getVert_inj hQ.1 0 b (Nat.zero_le _) hb_le (by simpa [xb] using h); omega
        have hxav : xa ≠ v := fun h => by
          have := walk_getVert_inj hQ.1 a Q.length ha_le le_rfl (by simpa [xa] using h); omega
        have h4 : ({u, xa, xb, v} : Finset α).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hxau.symm, hub, huv_ne]),
              Finset.card_insert_of_notMem (by simp [hxab, hxav]),
              Finset.card_insert_of_notMem (by simp [hxbv]), Finset.card_singleton]
        exact h4 ▸ Finset.card_le_card hsub
      have hsym : (symmDiff (N xa) (N xb)).card ≤ k := hconsec_symm a ha_S b hb_S hab hmid_a
      have hsi := hsymm_inter xa xb
      have hdisj_au : Disjoint (N u ∩ N xa) (N xa ∩ N xb) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        exact Finset.disjoint_left.mp (ha_max b hb_S hab)
          (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).1
      have hdisj_bv : Disjoint (N v ∩ N xb) (N xa ∩ N xb) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        exact Finset.disjoint_left.mp (hb_min' a ha_S le_rfl hab)
          (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h1).1
      have hca : (N u ∩ N xa).card + (N xa ∩ N xb).card ≤ (N xa).card := by
        rw [← Finset.card_union_of_disjoint hdisj_au]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
      have hcb : (N v ∩ N xb).card + (N xa ∩ N xb).card ≤ (N xb).card := by
        rw [← Finset.card_union_of_disjoint hdisj_bv]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hbound' : T2.card + F.card ≤ largestInducedTreeSize G := hbound
      change (N u).card + (N v).card ≤ 2 * k
      omega
    · have hT2_card : 5 ≤ T2.card := by
        let xt₁ := Q.getVert t₁
        have hxt₁_T0 : xt₁ ∈ Qab.support.toFinset := by
          have : Qab.getVert (t₁ - a) = xt₁ := by
            simpa [Nat.add_sub_cancel' (le_of_lt ht₁gt)] using hQab_gv (t₁ - a) (by omega)
          rw [← this]
          exact List.mem_toFinset.mpr (Qab.getVert_mem_support _)
        have hsub : ({u, xa, xt₁, xb, v} : Finset α) ⊆ T2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxa_T0)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxt₁_T0)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxb_T0)
          · exact Finset.mem_union_right _ (by simp)
        have hne_all : u ≠ xa ∧ u ≠ xt₁ ∧ u ≠ xb ∧ u ≠ v ∧
            xa ≠ xt₁ ∧ xa ≠ xb ∧ xa ≠ v ∧ xt₁ ≠ xb ∧ xt₁ ≠ v ∧ xb ≠ v := by
          refine ⟨hxau.symm, ?_, ?_, huv_ne, ?_, ?_, ?_, ?_, ?_, hxbv⟩
          · intro h; have := walk_getVert_inj hQ.1 0 t₁ (Nat.zero_le _) (by omega) (by simpa [xt₁] using h); omega
          · intro h; have := walk_getVert_inj hQ.1 0 b (Nat.zero_le _) hb_le (by simpa [xb] using h); omega
          · intro h; have := walk_getVert_inj hQ.1 a t₁ ha_le (by omega) h; omega
          · intro h; have := walk_getVert_inj hQ.1 a b ha_le hb_le h; omega
          · intro h; have := walk_getVert_inj hQ.1 a Q.length ha_le le_rfl (by simpa [xa] using h); omega
          · intro h; have := walk_getVert_inj hQ.1 t₁ b (by omega) hb_le h; omega
          · intro h; have := walk_getVert_inj hQ.1 t₁ Q.length (by omega) le_rfl (by simpa [xt₁] using h); omega
        have h5 : ({u, xa, xt₁, xb, v} : Finset α).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hne_all.1, hne_all.2.1, hne_all.2.2.1, hne_all.2.2.2.1]),
              Finset.card_insert_of_notMem (by simp [hne_all.2.2.2.2.1, hne_all.2.2.2.2.2.1, hne_all.2.2.2.2.2.2.1]),
              Finset.card_insert_of_notMem (by simp [hne_all.2.2.2.2.2.2.2.1, hne_all.2.2.2.2.2.2.2.2.1]),
              Finset.card_insert_of_notMem (by simp [hne_all.2.2.2.2.2.2.2.2.2]), Finset.card_singleton]
        exact h5 ▸ Finset.card_le_card hsub
      let belowB := idxS.filter (fun s => s < b)
      have hbne : belowB.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁S, ht₁_lt_b⟩⟩
      let t₂ := belowB.max' hbne
      have ht₂_mem := Finset.max'_mem belowB hbne
      have ht₂S : t₂ ∈ idxS := (Finset.mem_filter.mp ht₂_mem).1
      have ht₂_lt : t₂ < b := (Finset.mem_filter.mp ht₂_mem).2
      have ht₂_ge : a < t₂ := lt_of_lt_of_le ht₁gt (Finset.le_max' belowB t₁ (Finset.mem_filter.mpr ⟨ht₁S, ht₁_lt_b⟩))
      have hmid_b : ∀ s, t₂ < s → s < b → Q.getVert s ∉ S := by
        intro s hs1 hs2 hsS
        have := Finset.le_max' belowB s (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsS⟩, hs2⟩)
        omega
      have hsym1 : (symmDiff (N xa) (N (Q.getVert t₁))).card ≤ k := hconsec_symm a ha_S t₁ ht₁S ht₁gt hmid_a
      have hsym2 : (symmDiff (N (Q.getVert t₂)) (N xb)).card ≤ k := hconsec_symm t₂ ht₂S b hb_S ht₂_lt hmid_b
      have hsi1 := hsymm_inter xa (Q.getVert t₁)
      have hsi2 := hsymm_inter (Q.getVert t₂) xb
      have hdisj1 : Disjoint (N u ∩ N xa) (N xa ∩ N (Q.getVert t₁)) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        exact Finset.disjoint_left.mp (ha_max t₁ ht₁S ht₁gt)
          (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).1
      have hdisj2 : Disjoint (N v ∩ N xb) (N (Q.getVert t₂) ∩ N xb) := by
        rw [Finset.disjoint_left]
        intro D h1 h2
        exact Finset.disjoint_left.mp (hb_min' t₂ ht₂S (le_of_lt ht₂_ge) ht₂_lt)
          (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h1).1
      have hca : (N u ∩ N xa).card + (N xa ∩ N (Q.getVert t₁)).card ≤ (N xa).card := by
        rw [← Finset.card_union_of_disjoint hdisj1]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
      have hcb : (N v ∩ N xb).card + (N (Q.getVert t₂) ∩ N xb).card ≤ (N xb).card := by
        rw [← Finset.card_union_of_disjoint hdisj2]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hdxa := hd_le' xa hxaS
      have hdxb := hd_le' xb hxbS
      have hdt1 := hd_ge' (Q.getVert t₁) (Finset.mem_filter.mp ht₁S).2 (hQ_notZ t₁ (by omega))
      have hdt2 := hd_ge' (Q.getVert t₂) (Finset.mem_filter.mp ht₂S).2 (hQ_notZ t₂ (by omega))
      have hbound' : T2.card + F.card ≤ largestInducedTreeSize G := hbound
      change (N u).card + (N v).card ≤ 2 * k
      omega

/-! ### 5. Steps 2 & 3 and Main Theorem 2c -/

omit [Fintype α] in
/-- Shortest path from `S' ∩ C` to `z ∈ Z` inside `C ∪ {z}` (where `C` is a component of `G - Z`
meeting `S'` and adjacent to `z`). All internal vertices lie in a single component of `G - S`
adjacent to `z`. -/
private lemma exists_shortest_path_in_compZ_to_z {G : SimpleGraph α} {S Z : Finset α}
    (C : (G.induce ((Z : Set α)ᶜ)).ConnectedComponent)
    {u₀ : α} (hu₀S : u₀ ∈ S) (hu₀Z : u₀ ∉ Z)
    (hu₀C : (G.induce ((Z : Set α)ᶜ)).connectedComponentMk ⟨u₀, hu₀Z⟩ = C)
    {z : α} (hzZ : z ∈ Z) (hz_adj : ∃ y, InComp G Z y C ∧ G.Adj z y) :
    ∃ u ∈ S, ∃ huZ : u ∉ Z,
      (G.induce ((Z : Set α)ᶜ)).connectedComponentMk ⟨u, huZ⟩ = C ∧
      ∃ p : G.Walk z u, IsChordless p ∧ 1 ≤ p.length ∧
        (∀ w ∈ p.support.tail, InComp G Z w C) ∧
        (∀ w ∈ p.support.tail, w ≠ u → w ∉ S ∧
          ∀ D : (G.induce ((S : Set α)ᶜ)).ConnectedComponent, InComp G S w D → AdjComp G S z D) := by
  classical
  let U : Set α := {w : α | w = z ∨ InComp G Z w C}
  have hzU : z ∈ U := Or.inl rfl
  let A : Set U := {w : U | w.1 = z}
  let B : Set U := {w : U | w.1 ∈ S ∧ InComp G Z w.1 C}
  have hex : ∃ a ∈ A, ∃ b ∈ B, (G.induce U).Reachable a b := by
    obtain ⟨y, hyC, hzy⟩ := hz_adj
    have hyU : y ∈ U := Or.inr hyC
    have hu₀U : u₀ ∈ U := Or.inr ⟨hu₀Z, hu₀C⟩
    have h1 : (G.induce U).Reachable ⟨z, hzU⟩ ⟨y, hyU⟩ :=
      SimpleGraph.Adj.reachable (show (G.induce U).Adj ⟨z, hzU⟩ ⟨y, hyU⟩ from hzy)
    obtain ⟨hyZ, hyEq⟩ := hyC
    have hyuR : (G.induce ((Z : Set α)ᶜ)).Reachable ⟨y, hyZ⟩ ⟨u₀, hu₀Z⟩ :=
      ConnectedComponent.eq.mp (hyEq.trans hu₀C.symm)
    obtain ⟨q⟩ := hyuR
    have h2 : (G.induce U).Reachable ⟨y, hyU⟩ ⟨u₀, hu₀U⟩ := by
      have hlift : ∀ {a b : ((Z : Set α)ᶜ : Set α)} (w : (G.induce ((Z : Set α)ᶜ)).Walk a b)
          (haC : InComp G Z a.1 C),
          (G.induce U).Reachable ⟨a.1, Or.inr haC⟩
            ⟨b.1, Or.inr ⟨b.2, (ConnectedComponent.eq.mpr w.reachable.symm).trans haC.2⟩⟩ := by
        intro a b w haC
        induction w with
        | nil => exact Reachable.refl _
        | @cons a₁ a₂ a₃ ha12 w' ih =>
          have ha2C : InComp G Z a₂.1 C :=
            ⟨a₂.2, (ConnectedComponent.eq.mpr ha12.reachable.symm).trans haC.2⟩
          have hadjU : (G.induce U).Adj ⟨a₁.1, Or.inr haC⟩ ⟨a₂.1, Or.inr ha2C⟩ := ha12
          exact hadjU.reachable.trans (ih ha2C)
      exact hlift q ⟨hyZ, hyEq⟩
    exact ⟨⟨z, hzU⟩, rfl, ⟨u₀, hu₀U⟩, ⟨hu₀S, hu₀Z, hu₀C⟩, h1.trans h2⟩
  obtain ⟨⟨a, haU⟩, haA, ⟨b, hbU⟩, hbB, q, hqchord, hqmin⟩ :=
    exists_shortest_walk_between (G := G) (U := U) A B hex
  change a = z at haA
  subst haA
  obtain ⟨hbS, hbZ, hbC⟩ := hbB
  let p : G.Walk a b := q.map (SimpleGraph.Embedding.induce U).toHom
  have hpchord : IsChordless p := isChordless_map_induce q hqchord
  have hzu : a ≠ b := fun h => hbZ (h ▸ hzZ)
  have hplen : 1 ≤ p.length := by
    cases hp : p with
    | nil => exact (hzu rfl).elim
    | cons _ _ => simp
  have htail_C : ∀ w ∈ p.support.tail, InComp G Z w C := by
    intro w hw
    have hw_mem : w ∈ p.support := List.mem_of_mem_tail hw
    have hsupp : p.support = q.support.map (SimpleGraph.Embedding.induce U).toHom := Walk.support_map _ q
    rw [hsupp] at hw_mem
    obtain ⟨w', _, hweq⟩ := List.mem_map.mp hw_mem
    have hweq' : w'.1 = w := hweq
    rcases w'.2 with hwa | hwC
    · exact (walk_start_not_mem_tail hpchord.1 ((hweq'.symm.trans hwa) ▸ hw)).elim
    · exact hweq' ▸ hwC
  have hint_notS : ∀ i, 0 < i → i < p.length → p.getVert i ∉ S := by
    intro i hi1 hi2 hiS
    have hmem_tail : p.getVert i ∈ p.support.tail := by
      have hgv_mem : p.getVert i ∈ p.support := p.getVert_mem_support i
      rw [← p.cons_tail_support] at hgv_mem
      rcases List.mem_cons.mp hgv_mem with heq | htail
      · have := walk_getVert_inj hpchord.1 i 0 (by omega) (Nat.zero_le _) (by simpa using heq); omega
      · exact htail
    have hiC := htail_C _ hmem_tail
    have hplen_eq : p.length = q.length := Walk.length_map _ q
    have hi_q : i < q.length := by omega
    have hqi_eq : (q.getVert i).1 = p.getVert i := (Walk.getVert_map (SimpleGraph.Embedding.induce U).toHom q i).symm
    have hqiB : q.getVert i ∈ B := ⟨hqi_eq ▸ hiS, hqi_eq ▸ hiC⟩
    have hle := hqmin ⟨a, haU⟩ rfl (q.getVert i) hqiB (q.take i)
    rw [Walk.take_length, Nat.min_eq_left (le_of_lt hi_q)] at hle
    omega
  refine ⟨b, hbS, hbZ, hbC, p, hpchord, hplen, htail_C, ?_⟩
  intro w hw hwb
  have hw_mem : w ∈ p.support := List.mem_of_mem_tail hw
  obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw_mem
  have hi_le : i ≤ p.length := by have := p.length_support; omega
  have hgv : p.getVert i = w := by rw [← p.support_getElem_eq_getVert hi, hwi]
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Walk.getVert_zero] at hgv
    exact (htail_C w hw).1 (hgv ▸ hzZ)
  have hi_lt : i < p.length := by
    by_contra hge
    have hilen : i = p.length := by omega
    subst hilen
    simp only [Walk.getVert_length] at hgv
    exact hwb hgv.symm
  refine ⟨hgv ▸ hint_notS i hi_pos hi_lt, ?_⟩
  intro D hwD
  have hreach1 : ∀ j, 1 ≤ j → j < p.length → InComp G S (p.getVert j) D → InComp G S (p.getVert 1) D := by
    intro j hj1 hj2 hjD
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    clear hj1
    induction d with
    | zero => exact hjD
    | succ d ih =>
      have hadj : G.Adj (p.getVert (1 + d)) (p.getVert (1 + d + 1)) := p.adj_getVert_succ (by omega)
      have hnotS : p.getVert (1 + d) ∉ S := hint_notS (1 + d) (by omega) (by omega)
      obtain ⟨h2S, h2Eq⟩ := hjD
      have hprevD : InComp G S (p.getVert (1 + d)) D :=
        ⟨hnotS, (ConnectedComponent.eq.mpr
          (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨_, hnotS⟩ ⟨_, h2S⟩ from hadj))).trans h2Eq⟩
      exact ih (by omega) hprevD
  exact ⟨p.getVert 1, hreach1 i hi_pos hi_lt (hgv.symm ▸ hwD), by simpa using p.adj_getVert_succ (i := 0) (by omega)⟩

/-- **Theorem 2c (Full General-k Scattering Bound):** Let `G` be a finite simple connected graph
that remains connected after removing any fewer than `k` vertices (`k ≥ 1`), with
`largestInducedTreeSize G ≤ k + 2`. Then for every vertex set `S : Finset α`,
`c(G - S) ≤ |S| + 1`. -/
theorem scattering_bound_of_k_connected {G : SimpleGraph α} {k : ℕ} (hk : 1 ≤ k)
    (hGconn : G.Connected)
    (hkconn : ∀ T : Finset α, T.card < k → (G.induce ((T : Set α)ᶜ)).Connected)
    (htree : largestInducedTreeSize G ≤ k + 2)
    (S : Finset α) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 := by
  classical
  by_contra hgt
  push Not at hgt
  let Comp := (G.induce ((S : Set α)ᶜ)).ConnectedComponent
  have : Finite Comp := Finite.of_surjective _ Quot.exists_rep
  let _ : Fintype Comp := Fintype.ofFinite Comp
  have hcard_ge : S.card + 2 ≤ Fintype.card Comp := by
    have hEq : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = Fintype.card Comp :=
      Nat.card_eq_fintype_card
    omega
  obtain ⟨𝒟, _, h𝒟card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Comp))
    (by simpa using hcard_ge)
  let N : α → Finset Comp := fun u => 𝒟.filter (AdjComp G S u)
  have hd_le : ∀ u ∈ S, (N u).card ≤ k + 1 := fun u hu => by
    have h1 : (N u).card + 1 ≤ largestInducedTreeSize G := comp_star_le 𝒟 hu
    omega
  have hc_ge : ∀ D ∈ 𝒟, k ≤ (S.filter (fun u => AdjComp G S u D)).card := by
    intro D _
    obtain ⟨D', _, hne⟩ := Finset.exists_mem_ne (by omega : 1 < 𝒟.card) D
    exact k_le_card_neighbors_of_comp hkconn hne.symm
  let Z := S.filter (fun u => (N u).card ≤ k - 1)
  have hZS : Z ⊆ S := Finset.filter_subset _ _
  have hd_ge : ∀ u ∈ S, u ∉ Z → k ≤ (N u).card := by
    intro u hu huZ
    by_contra hlt; exact huZ (Finset.mem_filter.mpr ⟨hu, by omega⟩)
  -- Step 1: There exist u₀, v₀ ∈ S \ Z in DIFFERENT components of G - Z!
  have htwo_comp : ∃ u₀ ∈ S, ∃ hu₀Z : u₀ ∉ Z, ∃ v₀ ∈ S, ∃ hv₀Z : v₀ ∉ Z,
      ¬ (G.induce ((Z : Set α)ᶜ)).Reachable ⟨u₀, hu₀Z⟩ ⟨v₀, hv₀Z⟩ := by
    by_contra hall
    push Not at hall
    apply counting_contradiction hk h𝒟card hd_le hc_ge
    intro u hu v hv hdu hdv
    have hdu' : k ≤ (N u).card := hdu
    have hdv' : k ≤ (N v).card := hdv
    have huZ : u ∉ Z := fun h => by
      have h1 : (N u).card ≤ k - 1 := (Finset.mem_filter.mp h).2; omega
    have hvZ : v ∉ Z := fun h => by
      have h1 : (N v).card ≤ k - 1 := (Finset.mem_filter.mp h).2; omega
    by_cases huv : G.Adj u v
    · left; have := comp_double_star_le 𝒟 hu hv huv; omega
    · by_cases hinter : (N u ∩ N v).Nonempty
      · left
        obtain ⟨D₀, hD₀⟩ := hinter
        by_cases heq : u = v
        · subst heq; simp
        · have := comp_type2_le 𝒟 hu hv heq huv D₀
            (Finset.mem_filter.mp (Finset.mem_inter.mp hD₀).1).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp hD₀).2).2
          omega
      · right
        have hdisj : Disjoint (N u) (N v) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
        exact type3_deg_sum_le hk htree 𝒟 hd_le hd_ge hu hv huZ hvZ huv hdisj
          (hall u hu huZ v hv hvZ)
  let CompZ := (G.induce ((Z : Set α)ᶜ)).ConnectedComponent
  let SComp : CompZ → Prop := fun C =>
    ∃ u ∈ S, ∃ huZ : u ∉ Z, (G.induce ((Z : Set α)ᶜ)).connectedComponentMk ⟨u, huZ⟩ = C
  let ZAdj : α → CompZ → Prop := fun z C => z ∈ Z ∧ ∃ y, InComp G Z y C ∧ G.Adj z y
  have hcomp_in_C : ∀ {C : CompZ} {u : α} (_ : u ∈ S) (huZ : u ∉ Z)
      (_ : (G.induce ((Z : Set α)ᶜ)).connectedComponentMk ⟨u, huZ⟩ = C)
      {D : Comp}, AdjComp G S u D → ∀ x, InComp G S x D → InComp G Z x C := by
    intro C u _ huZ huC D ⟨y, ⟨hyS, hyEq⟩, huy⟩ x ⟨hxS, hxEq⟩
    have hxZ : x ∉ Z := fun h => hxS (hZS h)
    have hyZ : y ∉ Z := fun h => hyS (hZS h)
    refine ⟨hxZ, ?_⟩
    have hxyR : (G.induce ((S : Set α)ᶜ)).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ :=
      ConnectedComponent.eq.mp (hxEq.trans hyEq.symm)
    obtain ⟨q⟩ := hxyR
    have hlift : ∀ {a b : ((S : Set α)ᶜ : Set α)}, (G.induce ((S : Set α)ᶜ)).Walk a b →
        (G.induce ((Z : Set α)ᶜ)).Reachable ⟨a.1, fun h => a.2 (hZS h)⟩ ⟨b.1, fun h => b.2 (hZS h)⟩ := by
      intro a b w
      induction w with
      | nil => exact Reachable.refl _
      | @cons a₁ a₂ a₃ ha12 _ ih =>
        have hadjZ : (G.induce ((Z : Set α)ᶜ)).Adj
            ⟨a₁.1, fun h => a₁.2 (hZS h)⟩ ⟨a₂.1, fun h => a₂.2 (hZS h)⟩ := ha12
        exact hadjZ.reachable.trans ih
    have hr1 := hlift q
    have hr2 : (G.induce ((Z : Set α)ᶜ)).Reachable ⟨y, hyZ⟩ ⟨u, huZ⟩ :=
      SimpleGraph.Adj.reachable (show (G.induce ((Z : Set α)ᶜ)).Adj ⟨y, hyZ⟩ ⟨u, huZ⟩ from huy.symm)
    exact (ConnectedComponent.eq.mpr (hr1.trans hr2)).trans huC
  -- Step 2: ZAdj z C₁ and ZAdj z C₂ with SComp C₁, SComp C₂ imply C₁ = C₂!
  have hZ_disj : ∀ {C₁ C₂ : CompZ} {z : α}, SComp C₁ → SComp C₂ →
      ZAdj z C₁ → ZAdj z C₂ → C₁ = C₂ := by
    intro C₁ C₂ z ⟨u₁₀, hu₁₀S, hu₁₀Z, hu₁₀C⟩ ⟨u₂₀, hu₂₀S, hu₂₀Z, hu₂₀C⟩ ⟨hzZ, hz1⟩ ⟨_, hz2⟩
    by_contra hCne
    obtain ⟨u₁, hu₁S, hu₁Z, hu₁C, P₁, hP₁chord, _, hP₁C, hP₁int⟩ :=
      exists_shortest_path_in_compZ_to_z C₁ hu₁₀S hu₁₀Z hu₁₀C hzZ hz1
    obtain ⟨u₂, hu₂S, hu₂Z, hu₂C, P₂, hP₂chord, _, hP₂C, hP₂int⟩ :=
      exists_shortest_path_in_compZ_to_z C₂ hu₂₀S hu₂₀Z hu₂₀C hzZ hz2
    have hT1 := hP₁chord.induce_support_isTree
    have hT12 : (G.induce ((P₁.support.toFinset ∪ P₂.support.toFinset : Finset α) : Set α)).IsTree := by
      apply induce_attach_chordless_walk hT1 (by simp) P₂ hP₂chord
      · intro w hw hw1
        have hw_mem : w ∈ P₁.support := by simpa using hw1
        rw [← P₁.cons_tail_support] at hw_mem
        rcases List.mem_cons.mp hw_mem with rfl | hw1t
        · exact walk_start_not_mem_tail hP₂chord.1 hw
        · exact ne_of_inComp_ne (hP₁C w hw1t) (hP₂C w hw) hCne rfl
      · intro w hw t ht hwt
        have ht_mem : t ∈ P₁.support := by simpa using ht
        rw [← P₁.cons_tail_support] at ht_mem
        rcases List.mem_cons.mp ht_mem with rfl | ht1t
        · refine ⟨rfl, ?_⟩
          have hw_mem : w ∈ P₂.support := List.mem_of_mem_tail hw
          obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
          have hj_le : j ≤ P₂.length := by have := P₂.length_support; omega
          have hgv : P₂.getVert j = w := by rw [← P₂.support_getElem_eq_getVert hj, hwj]
          have h1 := hP₂chord.2 j 0 hj_le (Nat.zero_le _) (by simpa [hgv] using hwt)
          have hj1 : j = 1 := by omega
          subst hj1; simpa [walk_getVert_one] using hgv.symm
        · exact (not_adj_of_inComp_ne (hP₂C w hw) (hP₁C t ht1t) (Ne.symm hCne) hwt).elim
    have hdisj_u12 : Disjoint (N u₁) (N u₂) := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      obtain ⟨⟨x, hxS⟩, hxEq⟩ := D.exists_rep
      exact ne_of_inComp_ne (hcomp_in_C hu₁S hu₁Z hu₁C (Finset.mem_filter.mp h1).2 x ⟨hxS, hxEq⟩)
        (hcomp_in_C hu₂S hu₂Z hu₂C (Finset.mem_filter.mp h2).2 x ⟨hxS, hxEq⟩) hCne rfl
    let F₁ := N u₁ \ N z
    let F₂ := N u₂ \ N z
    let F := F₁ ∪ F₂
    have hdisjF : Disjoint F₁ F₂ := hdisj_u12.mono Finset.sdiff_subset Finset.sdiff_subset
    let tgt : Comp → α := fun D => if D ∈ F₁ then u₁ else u₂
    have hT12_card : 3 ≤ (P₁.support.toFinset ∪ P₂.support.toFinset).card := by
      have hsub : ({z, u₁, u₂} : Finset α) ⊆ P₁.support.toFinset ∪ P₂.support.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have hzu1 : z ≠ u₁ := fun h => hu₁Z (h ▸ hzZ)
      have hzu2 : z ≠ u₂ := fun h => hu₂Z (h ▸ hzZ)
      have hu12 : u₁ ≠ u₂ := ne_of_inComp_ne ⟨hu₁Z, hu₁C⟩ ⟨hu₂Z, hu₂C⟩ hCne
      have h3 : ({z, u₁, u₂} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hzu1, hzu2]),
            Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_singleton]
      exact h3 ▸ Finset.card_le_card hsub
    have hbound := card_add_comp_leaves_le (G := G) (S := S) hT12 (F := F) tgt
      (fun D _ => by dsimp [tgt]; split_ifs <;> simp)
      (fun D hD => by
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp [h1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2]
        · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
          simp [hn1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2])
      (fun D hD x hx hxT => by
        rcases Finset.mem_union.mp hD with h1 | h2
        · have hxC1 := hcomp_in_C hu₁S hu₁Z hu₁C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 x hx
          rcases Finset.mem_union.mp hxT with hx1 | hx2
          · have hx_mem : x ∈ P₁.support := by simpa using hx1
            rw [← P₁.cons_tail_support] at hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hxt
            · exact hx.1 (hZS hzZ)
            · by_cases hxu : x = u₁
              · exact hx.1 (hxu ▸ hu₁S)
              · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1, (hP₁int x hxt hxu).2 D hx⟩)
          · have hx_mem : x ∈ P₂.support := by simpa using hx2
            rw [← P₂.cons_tail_support] at hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hxt
            · exact hx.1 (hZS hzZ)
            · exact ne_of_inComp_ne hxC1 (hP₂C x hxt) hCne rfl
        · have hxC2 := hcomp_in_C hu₂S hu₂Z hu₂C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 x hx
          rcases Finset.mem_union.mp hxT with hx1 | hx2
          · have hx_mem : x ∈ P₁.support := by simpa using hx1
            rw [← P₁.cons_tail_support] at hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hxt
            · exact hx.1 (hZS hzZ)
            · exact ne_of_inComp_ne (hP₁C x hxt) hxC2 hCne rfl
          · have hx_mem : x ∈ P₂.support := by simpa using hx2
            rw [← P₂.cons_tail_support] at hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hxt
            · exact hx.1 (hZS hzZ)
            · by_cases hxu : x = u₂
              · exact hx.1 (hxu ▸ hu₂S)
              · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1, (hP₂int x hxt hxu).2 D hx⟩))
      (fun D hD x hx b hb hxb => by
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp only [h1, ↓reduceIte]
          have hD_𝒟 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
          have hxC1 := hcomp_in_C hu₁S hu₁Z hu₁C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 x hx
          rcases Finset.mem_union.mp hb with hb1 | hb2
          · have hb_mem : b ∈ P₁.support := by simpa using hb1
            rw [← P₁.cons_tail_support] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hbt
            · exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
            · by_cases hbu : b = u₁
              · exact hbu
              · have hbS := (hP₁int b hbt hbu).1
                have hbD : InComp G S b D :=
                  ⟨hbS, (ConnectedComponent.eq.mpr
                    (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨x, hx.1⟩ ⟨b, hbS⟩ from hxb)).symm).trans hx.2⟩
                exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨hD_𝒟, (hP₁int b hbt hbu).2 D hbD⟩)).elim
          · have hb_mem : b ∈ P₂.support := by simpa using hb2
            rw [← P₂.cons_tail_support] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hbt
            · exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
            · exact (not_adj_of_inComp_ne hxC1 (hP₂C b hbt) hCne hxb).elim
        · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
          simp only [hn1, ↓reduceIte]
          have hD_𝒟 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
          have hxC2 := hcomp_in_C hu₂S hu₂Z hu₂C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 x hx
          rcases Finset.mem_union.mp hb with hb1 | hb2
          · have hb_mem : b ∈ P₁.support := by simpa using hb1
            rw [← P₁.cons_tail_support] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hbt
            · exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
            · exact (not_adj_of_inComp_ne hxC2 (hP₁C b hbt) (Ne.symm hCne) hxb).elim
          · have hb_mem : b ∈ P₂.support := by simpa using hb2
            rw [← P₂.cons_tail_support] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hbt
            · exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩)).elim
            · by_cases hbu : b = u₂
              · exact hbu
              · have hbS := (hP₂int b hbt hbu).1
                have hbD : InComp G S b D :=
                  ⟨hbS, (ConnectedComponent.eq.mpr
                    (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨x, hx.1⟩ ⟨b, hbS⟩ from hxb)).symm).trans hx.2⟩
                exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨hD_𝒟, (hP₂int b hbt hbu).2 D hbD⟩)).elim)
    have hFcard : F.card = F₁.card + F₂.card := Finset.card_union_of_disjoint hdisjF
    have hF1 : F₁.card = (N u₁).card - (N u₁ ∩ N z).card := by rw [Finset.card_sdiff, Finset.inter_comm]
    have hF2 : F₂.card = (N u₂).card - (N u₂ ∩ N z).card := by rw [Finset.card_sdiff, Finset.inter_comm]
    have hinter_sum : (N u₁ ∩ N z).card + (N u₂ ∩ N z).card ≤ (N z).card := by
      rw [← Finset.card_union_of_disjoint (hdisj_u12.mono Finset.inter_subset_left Finset.inter_subset_left)]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hdz : (N z).card ≤ k - 1 := (Finset.mem_filter.mp hzZ).2
    have hdu1 := hd_ge u₁ hu₁S hu₁Z
    have hdu2 := hd_ge u₂ hu₂S hu₂Z
    have hle1 : (N u₁ ∩ N z).card ≤ (N u₁).card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (N u₂ ∩ N z).card ≤ (N u₂).card := Finset.card_le_card Finset.inter_subset_left
    omega
  -- Step 3: Shortest bridge Q* between ZAdj · C₁ and ZAdj · C₂ over all SComp C₁ ≠ C₂!
  obtain ⟨u₀, hu₀S, hu₀Z, v₀, hv₀S, hv₀Z, huv₀_nr⟩ := htwo_comp
  let C₀₁ : CompZ := (G.induce ((Z : Set α)ᶜ)).connectedComponentMk ⟨u₀, hu₀Z⟩
  let C₀₂ : CompZ := (G.induce ((Z : Set α)ᶜ)).connectedComponentMk ⟨v₀, hv₀Z⟩
  have hC₀_ne : C₀₁ ≠ C₀₂ := fun h => huv₀_nr (ConnectedComponent.eq.mp h)
  have hZAdj_ex : ∀ C : CompZ, SComp C → ∃ z : α, ZAdj z C := by
    intro C ⟨u, _, huZ, huC⟩
    have hex_other : ∃ w : α, ¬ InComp G Z w C := by
      by_cases hC : C = C₀₁
      · exact ⟨v₀, fun ⟨_, heq⟩ => hC₀_ne (hC.symm.trans heq.symm)⟩
      · exact ⟨u₀, fun ⟨_, heq⟩ => hC heq.symm⟩
    obtain ⟨w, hw⟩ := hex_other
    obtain ⟨p⟩ := hGconn u w
    obtain ⟨d, _, hd_in, hd_out⟩ := p.exists_boundary_dart {y | InComp G Z y C} ⟨huZ, huC⟩ hw
    by_cases h2Z : d.snd ∈ Z
    · exact ⟨d.snd, h2Z, d.fst, hd_in, d.adj.symm⟩
    · exfalso
      apply hd_out
      obtain ⟨h1Z, h1Eq⟩ := hd_in
      exact ⟨h2Z, (ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable (show (G.induce ((Z : Set α)ᶜ)).Adj ⟨d.fst, h1Z⟩ ⟨d.snd, h2Z⟩ from d.adj)).symm).trans h1Eq⟩
  let Bridge : ℕ → Prop := fun n =>
    ∃ C₁ C₂ : CompZ, SComp C₁ ∧ SComp C₂ ∧ C₁ ≠ C₂ ∧
      ∃ z₁ z₂ : α, ZAdj z₁ C₁ ∧ ZAdj z₂ C₂ ∧ ∃ Q : G.Walk z₁ z₂, Q.length = n
  have hBridge_ex : ∃ n, Bridge n := by
    obtain ⟨z₁, hz₁⟩ := hZAdj_ex C₀₁ ⟨u₀, hu₀S, hu₀Z, rfl⟩
    obtain ⟨z₂, hz₂⟩ := hZAdj_ex C₀₂ ⟨v₀, hv₀S, hv₀Z, rfl⟩
    obtain ⟨Q⟩ := hGconn z₁ z₂
    exact ⟨Q.length, C₀₁, C₀₂, ⟨u₀, hu₀S, hu₀Z, rfl⟩, ⟨v₀, hv₀S, hv₀Z, rfl⟩, hC₀_ne, z₁, z₂, hz₁, hz₂, Q, rfl⟩
  obtain ⟨C₁, C₂, hSC₁, hSC₂, hCne, z₁, z₂, hz₁, hz₂, Qs, hQslen⟩ := Nat.find_spec hBridge_ex
  have hQs_min : ∀ C₁' C₂' : CompZ, SComp C₁' → SComp C₂' → C₁' ≠ C₂' →
      ∀ z₁' z₂' : α, ZAdj z₁' C₁' → ZAdj z₂' C₂' → ∀ Q : G.Walk z₁' z₂', Qs.length ≤ Q.length := by
    intro C₁' C₂' h1 h2 hne z₁' z₂' hz1' hz2' Q
    rw [hQslen]
    exact Nat.find_min' hBridge_ex ⟨C₁', C₂', h1, h2, hne, z₁', z₂', hz1', hz2', Q, rfl⟩
  have hQs_dist : Qs.length = G.dist z₁ z₂ := by
    apply le_antisymm
    · obtain ⟨q, _, hq⟩ := hGconn.exists_path_of_dist z₁ z₂
      rw [← hq]; exact hQs_min C₁ C₂ hSC₁ hSC₂ hCne z₁ z₂ hz₁ hz₂ q
    · exact G.dist_le Qs
  have hQs_chord : IsChordless Qs := isChordless_of_length_eq_dist Qs hQs_dist
  have hz12_ne : z₁ ≠ z₂ := fun h => hCne (hZ_disj hSC₁ hSC₂ hz₁ (h ▸ hz₂))
  have hQs_len_pos : 1 ≤ Qs.length := by
    cases hQs : Qs with
    | nil => exact (hz12_ne rfl).elim
    | cons _ _ => simp
  have hint_not_ZAdj : ∀ i, 0 < i → i < Qs.length → ∀ C : CompZ, SComp C → ¬ ZAdj (Qs.getVert i) C := by
    intro i hi1 hi2 C hSC hZC
    by_cases hC1 : C = C₁
    · have hZC1 : ZAdj (Qs.getVert i) C₁ := hC1 ▸ hZC
      have hle := hQs_min C₁ C₂ hSC₁ hSC₂ hCne (Qs.getVert i) z₂ hZC1 hz₂ (Qs.drop i)
      rw [Walk.drop_length] at hle; omega
    · have hle := hQs_min C₁ C hSC₁ hSC (Ne.symm hC1) z₁ (Qs.getVert i) hz₁ hZC (Qs.take i)
      rw [Walk.take_length, Nat.min_eq_left (le_of_lt hi2)] at hle; omega
  have hQs_not_in_C : ∀ C : CompZ, SComp C → ∀ i ≤ Qs.length, ¬ InComp G Z (Qs.getVert i) C := by
    intro C hSC i hi hiC
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hiC.1 (by simpa using hz₁.1)
    have hi_lt : i < Qs.length := by
      by_contra hge
      have hilen : i = Qs.length := by omega
      subst hilen
      exact hiC.1 (by simpa using hz₂.1)
    let leftOut := (Finset.range i).filter (fun t => ¬ InComp G Z (Qs.getVert t) C)
    have hlne : leftOut.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_pos,
      fun h => h.1 (by simpa using hz₁.1)⟩⟩
    let l := leftOut.max' hlne
    have hl_mem := Finset.max'_mem leftOut hlne
    have hl_lt : l < i := Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1
    have hl_out : ¬ InComp G Z (Qs.getVert l) C := (Finset.mem_filter.mp hl_mem).2
    have hl1_in : InComp G Z (Qs.getVert (l + 1)) C := by
      by_cases heq : l + 1 = i
      · exact heq ▸ hiC
      · by_contra hout
        have := Finset.le_max' leftOut (l + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hout⟩)
        omega
    have hl_ZAdj : ZAdj (Qs.getVert l) C := by
      by_cases hlZ : Qs.getVert l ∈ Z
      · exact ⟨hlZ, Qs.getVert (l + 1), hl1_in, Qs.adj_getVert_succ (by omega)⟩
      · exfalso; apply hl_out
        refine ⟨hlZ, ?_⟩
        exact (ConnectedComponent.eq.mpr
          (SimpleGraph.Adj.reachable (show (G.induce ((Z : Set α)ᶜ)).Adj ⟨_, hlZ⟩ ⟨_, hl1_in.1⟩
            from Qs.adj_getVert_succ (by omega)))).trans hl1_in.2
    have hl0 : l = 0 := by
      by_contra hpos
      exact hint_not_ZAdj l (by omega) (by omega) C hSC hl_ZAdj
    let rightOut := (Finset.range (Qs.length + 1)).filter (fun t => i < t ∧ ¬ InComp G Z (Qs.getVert t) C)
    have hrne : rightOut.Nonempty := ⟨Qs.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hi_lt, fun h => h.1 (by simpa using hz₂.1)⟩⟩
    let r := rightOut.min' hrne
    have hr_mem := Finset.min'_mem rightOut hrne
    have hr_le : r ≤ Qs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
    have hr_gt : i < r := (Finset.mem_filter.mp hr_mem).2.1
    have hr_out : ¬ InComp G Z (Qs.getVert r) C := (Finset.mem_filter.mp hr_mem).2.2
    have hr1_in : InComp G Z (Qs.getVert (r - 1)) C := by
      by_cases heq : r - 1 = i
      · exact heq ▸ hiC
      · by_contra hout
        have := Finset.min'_le rightOut (r - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hout⟩)
        omega
    have hr_ZAdj : ZAdj (Qs.getVert r) C := by
      have hadj : G.Adj (Qs.getVert r) (Qs.getVert (r - 1)) := by
        convert (Qs.adj_getVert_succ (i := r - 1) (by omega)).symm using 2; omega
      by_cases hrZ : Qs.getVert r ∈ Z
      · exact ⟨hrZ, Qs.getVert (r - 1), hr1_in, hadj⟩
      · exfalso; apply hr_out
        refine ⟨hrZ, ?_⟩
        exact (ConnectedComponent.eq.mpr
          (SimpleGraph.Adj.reachable (show (G.induce ((Z : Set α)ᶜ)).Adj ⟨_, hrZ⟩ ⟨_, hr1_in.1⟩ from hadj))).trans hr1_in.2
    have hrlen : r = Qs.length := by
      by_contra hlt
      exact hint_not_ZAdj r (by omega) (by omega) C hSC hr_ZAdj
    have h1 : C = C₁ := hZ_disj hSC hSC₁ (by simpa [hl0] using hl_ZAdj) hz₁
    have h2 : C = C₂ := hZ_disj hSC hSC₂ (by simpa [hrlen] using hr_ZAdj) hz₂
    exact hCne (h1.symm.trans h2)
  have hQs_no_adj_C1 : ∀ w ∈ Qs.support, w ≠ z₁ → ∀ y, InComp G Z y C₁ → ¬ G.Adj w y := by
    intro w hw hwne y hyC hadj
    obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
    have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
    have hgv : Qs.getVert i = w := by rw [← Qs.support_getElem_eq_getVert hi, hwi]
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hwne (by simpa using hgv.symm)
    by_cases hwZ : w ∈ Z
    · by_cases hi_lt : i < Qs.length
      · exact hint_not_ZAdj i hi_pos hi_lt C₁ hSC₁ (hgv.symm ▸ ⟨hwZ, y, hyC, hadj⟩)
      · have hilen : i = Qs.length := by omega
        subst hilen; simp only [Walk.getVert_length] at hgv
        exact hCne (hZ_disj hSC₁ hSC₂ (hgv.symm ▸ ⟨hwZ, y, hyC, hadj⟩) hz₂)
    · apply hQs_not_in_C C₁ hSC₁ i hi_le
      rw [hgv]
      exact ⟨hwZ, (ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable (show (G.induce ((Z : Set α)ᶜ)).Adj ⟨w, hwZ⟩ ⟨y, hyC.1⟩ from hadj))).trans hyC.2⟩
  have hQs_no_adj_C2 : ∀ w ∈ Qs.support, w ≠ z₂ → ∀ y, InComp G Z y C₂ → ¬ G.Adj w y := by
    intro w hw hwne y hyC hadj
    obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
    have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
    have hgv : Qs.getVert i = w := by rw [← Qs.support_getElem_eq_getVert hi, hwi]
    have hi_lt : i < Qs.length := by
      by_contra hge
      have hilen : i = Qs.length := by omega
      subst hilen
      exact hwne (by simpa using hgv.symm)
    by_cases hwZ : w ∈ Z
    · by_cases hi_pos : 0 < i
      · exact hint_not_ZAdj i hi_pos hi_lt C₂ hSC₂ (hgv.symm ▸ ⟨hwZ, y, hyC, hadj⟩)
      · have hi0 : i = 0 := by omega
        subst hi0; simp only [Walk.getVert_zero] at hgv
        exact hCne (hZ_disj hSC₁ hSC₂ hz₁ (hgv.symm ▸ ⟨hwZ, y, hyC, hadj⟩))
    · apply hQs_not_in_C C₂ hSC₂ i hi_le
      rw [hgv]
      exact ⟨hwZ, (ConnectedComponent.eq.mpr
        (SimpleGraph.Adj.reachable (show (G.induce ((Z : Set α)ᶜ)).Adj ⟨w, hwZ⟩ ⟨y, hyC.1⟩ from hadj))).trans hyC.2⟩
  have ⟨u₁₀, hu₁₀S, hu₁₀Z, hu₁₀C⟩ := hSC₁
  have ⟨u₂₀, hu₂₀S, hu₂₀Z, hu₂₀C⟩ := hSC₂
  obtain ⟨u₁, hu₁S, hu₁Z, hu₁C, P₁, hP₁chord, _, hP₁C, hP₁int⟩ :=
    exists_shortest_path_in_compZ_to_z C₁ hu₁₀S hu₁₀Z hu₁₀C hz₁.1 hz₁.2
  obtain ⟨u₂, hu₂S, hu₂Z, hu₂C, P₂, hP₂chord, _, hP₂C, hP₂int⟩ :=
    exists_shortest_path_in_compZ_to_z C₂ hu₂₀S hu₂₀Z hu₂₀C hz₂.1 hz₂.2
  let inCompCZ : Comp → CompZ → Prop := fun D C => ∀ x, InComp G S x D → InComp G Z x C
  let N1z := (N z₁).filter (fun D => inCompCZ D C₁)
  let N2z := (N z₂).filter (fun D => inCompCZ D C₂)
  have hdisj_Nz : Disjoint N1z N2z := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    obtain ⟨⟨x, hxS⟩, hxEq⟩ := D.exists_rep
    exact ne_of_inComp_ne ((Finset.mem_filter.mp h1).2 x ⟨hxS, hxEq⟩)
      ((Finset.mem_filter.mp h2).2 x ⟨hxS, hxEq⟩) hCne rfl
  -- TREE T*: Qs + leaves N1z at z₁ + leaves N2z at z₂!
  have hTstar_bound : Qs.support.toFinset.card + N1z.card + N2z.card ≤ k + 2 := by
    let F := N1z ∪ N2z
    let tgt : Comp → α := fun D => if D ∈ N1z then z₁ else z₂
    have hT0 := hQs_chord.induce_support_isTree
    have hb := card_add_comp_leaves_le (G := G) (S := S) hT0 (F := F) tgt
      (fun D _ => by dsimp [tgt]; split_ifs <;> simp)
      (fun D hD => by
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp [h1, (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2]
        · have hn1 : D ∉ N1z := fun h => Finset.disjoint_left.mp hdisj_Nz h h2
          simp [hn1, (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2])
      (fun D hD x hx hxQ => by
        have hx_mem : x ∈ Qs.support := by simpa using hxQ
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx_mem
        have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
        have hgv : Qs.getVert i = x := by rw [← Qs.support_getElem_eq_getVert hi, hxi]
        rcases Finset.mem_union.mp hD with h1 | h2
        · exact hQs_not_in_C C₁ hSC₁ i hi_le (hgv ▸ (Finset.mem_filter.mp h1).2 x hx)
        · exact hQs_not_in_C C₂ hSC₂ i hi_le (hgv ▸ (Finset.mem_filter.mp h2).2 x hx))
      (fun D hD x hx b hb hxb => by
        have hb_mem : b ∈ Qs.support := by simpa using hb
        dsimp [tgt]
        rcases Finset.mem_union.mp hD with h1 | h2
        · simp only [h1, ↓reduceIte]
          by_contra hne
          exact hQs_no_adj_C1 b hb_mem hne x ((Finset.mem_filter.mp h1).2 x hx) hxb.symm
        · have hn1 : D ∉ N1z := fun h => Finset.disjoint_left.mp hdisj_Nz h h2
          simp only [hn1, ↓reduceIte]
          by_contra hne
          exact hQs_no_adj_C2 b hb_mem hne x ((Finset.mem_filter.mp h2).2 x hx) hxb.symm)
    rw [Finset.card_union_of_disjoint hdisj_Nz] at hb
    omega
  -- TREE T: Qs ∪ P₁ ∪ P₂ + leaves (N u₁ \ N1z) at u₁ + leaves (N u₂ \ N2z) at u₂!
  have hT_QsP1 : (G.induce ((Qs.support.toFinset ∪ P₁.support.toFinset : Finset α) : Set α)).IsTree := by
    apply induce_attach_chordless_walk hQs_chord.induce_support_isTree (by simp) P₁ hP₁chord
    · intro w hw hwQ
      have hw_mem : w ∈ Qs.support := by simpa using hwQ
      obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw_mem
      have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
      have hgv : Qs.getVert i = w := by rw [← Qs.support_getElem_eq_getVert hi, hwi]
      exact hQs_not_in_C C₁ hSC₁ i hi_le (hgv ▸ hP₁C w hw)
    · intro w hw b hb hwb
      have hb_mem : b ∈ Qs.support := by simpa using hb
      by_cases hbz : b = z₁
      · subst hbz
        refine ⟨rfl, ?_⟩
        have hw_mem : w ∈ P₁.support := List.mem_of_mem_tail hw
        obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
        have hj_le : j ≤ P₁.length := by have := P₁.length_support; omega
        have hgv : P₁.getVert j = w := by rw [← P₁.support_getElem_eq_getVert hj, hwj]
        have h1 := hP₁chord.2 j 0 hj_le (Nat.zero_le _) (by simpa [hgv] using hwb)
        have hj1 : j = 1 := by omega
        subst hj1; simpa [walk_getVert_one] using hgv.symm
      · exact (hQs_no_adj_C1 b hb_mem hbz w (hP₁C w hw) hwb.symm).elim
  let T1 := Qs.support.toFinset ∪ P₁.support.toFinset
  have hT_full : (G.induce ((T1 ∪ P₂.support.toFinset : Finset α) : Set α)).IsTree := by
    apply induce_attach_chordless_walk hT_QsP1 (Finset.mem_union_left _ (by simp)) P₂ hP₂chord
    · intro w hw hwT1
      rcases Finset.mem_union.mp hwT1 with hwQ | hwP1
      · have hw_mem : w ∈ Qs.support := by simpa using hwQ
        obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw_mem
        have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
        have hgv : Qs.getVert i = w := by rw [← Qs.support_getElem_eq_getVert hi, hwi]
        exact hQs_not_in_C C₂ hSC₂ i hi_le (hgv ▸ hP₂C w hw)
      · have hw_mem : w ∈ P₁.support := by simpa using hwP1
        rw [← P₁.cons_tail_support] at hw_mem
        rcases List.mem_cons.mp hw_mem with hwz1 | hwt
        · exact (hP₂C w hw).1 (hwz1 ▸ hz₁.1)
        · exact ne_of_inComp_ne (hP₁C w hwt) (hP₂C w hw) hCne rfl
    · intro w hw b hb hwb
      rcases Finset.mem_union.mp hb with hbQ | hbP1
      · have hb_mem : b ∈ Qs.support := by simpa using hbQ
        by_cases hbz : b = z₂
        · subst hbz
          refine ⟨rfl, ?_⟩
          have hw_mem : w ∈ P₂.support := List.mem_of_mem_tail hw
          obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw_mem
          have hj_le : j ≤ P₂.length := by have := P₂.length_support; omega
          have hgv : P₂.getVert j = w := by rw [← P₂.support_getElem_eq_getVert hj, hwj]
          have h1 := hP₂chord.2 j 0 hj_le (Nat.zero_le _) (by simpa [hgv] using hwb)
          have hj1 : j = 1 := by omega
          subst hj1; simpa [walk_getVert_one] using hgv.symm
        · exact (hQs_no_adj_C2 b hb_mem hbz w (hP₂C w hw) hwb.symm).elim
      · have hb_mem : b ∈ P₁.support := by simpa using hbP1
        rw [← P₁.cons_tail_support] at hb_mem
        rcases List.mem_cons.mp hb_mem with hbz1 | hbt
        · exact (hQs_no_adj_C2 z₁ (by simp) hz12_ne w (hP₂C w hw) (hbz1 ▸ hwb.symm)).elim
        · exact (not_adj_of_inComp_ne (hP₂C w hw) (hP₁C b hbt) (Ne.symm hCne) hwb).elim
  let Tfull := T1 ∪ P₂.support.toFinset
  have hTfull_card : Qs.support.toFinset.card + 2 ≤ Tfull.card := by
    have hu1_notQ : u₁ ∉ Qs.support.toFinset := by
      intro h; have hm : u₁ ∈ Qs.support := by simpa using h
      obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hm
      have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
      have hgv : Qs.getVert i = u₁ := by rw [← Qs.support_getElem_eq_getVert hi, hwi]
      exact hQs_not_in_C C₁ hSC₁ i hi_le (hgv ▸ ⟨hu₁Z, hu₁C⟩)
    have hu2_notQ : u₂ ∉ Qs.support.toFinset := by
      intro h; have hm : u₂ ∈ Qs.support := by simpa using h
      obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hm
      have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
      have hgv : Qs.getVert i = u₂ := by rw [← Qs.support_getElem_eq_getVert hi, hwi]
      exact hQs_not_in_C C₂ hSC₂ i hi_le (hgv ▸ ⟨hu₂Z, hu₂C⟩)
    have hu12_ne : u₁ ≠ u₂ := ne_of_inComp_ne ⟨hu₁Z, hu₁C⟩ ⟨hu₂Z, hu₂C⟩ hCne
    have hsub : Qs.support.toFinset ∪ {u₁, u₂} ⊆ Tfull := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxQ | hx12
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxQ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx12
        rcases hx12 with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
        · exact Finset.mem_union_right _ (by simp)
    have hdisjQ : Disjoint Qs.support.toFinset {u₁, u₂} := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisjQ, Finset.card_pair hu12_ne] at hcard_le
    exact hcard_le
  let F₁ := N u₁ \ N1z
  let F₂ := N u₂ \ N2z
  let F := F₁ ∪ F₂
  have hdisj_u12 : Disjoint (N u₁) (N u₂) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    obtain ⟨⟨x, hxS⟩, hxEq⟩ := D.exists_rep
    exact ne_of_inComp_ne (hcomp_in_C hu₁S hu₁Z hu₁C (Finset.mem_filter.mp h1).2 x ⟨hxS, hxEq⟩)
      (hcomp_in_C hu₂S hu₂Z hu₂C (Finset.mem_filter.mp h2).2 x ⟨hxS, hxEq⟩) hCne rfl
  have hdisjF : Disjoint F₁ F₂ := hdisj_u12.mono Finset.sdiff_subset Finset.sdiff_subset
  let tgt : Comp → α := fun D => if D ∈ F₁ then u₁ else u₂
  have hT_bound := card_add_comp_leaves_le (G := G) (S := S) hT_full (F := F) tgt
    (fun D _ => by
      dsimp [tgt]
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
      · exact Finset.mem_union_right _ (by simp))
    (fun D hD => by
      dsimp [tgt]
      rcases Finset.mem_union.mp hD with h1 | h2
      · simp [h1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2]
      · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
        simp [hn1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2])
    (fun D hD x hx hxT => by
      rcases Finset.mem_union.mp hD with h1 | h2
      · have hD_in_C1 : inCompCZ D C₁ := fun y hy =>
          hcomp_in_C hu₁S hu₁Z hu₁C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 y hy
        rcases Finset.mem_union.mp hxT with hxT1 | hxP2
        · rcases Finset.mem_union.mp hxT1 with hxQ | hxP1
          · have hm : x ∈ Qs.support := by simpa using hxQ
            obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hm
            have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
            have hgv : Qs.getVert i = x := by rw [← Qs.support_getElem_eq_getVert hi, hxi]
            exact hQs_not_in_C C₁ hSC₁ i hi_le (hgv ▸ hD_in_C1 x hx)
          · have hm : x ∈ P₁.support := by simpa using hxP1
            rw [← P₁.cons_tail_support] at hm
            rcases List.mem_cons.mp hm with rfl | hxt
            · exact hx.1 (hZS hz₁.1)
            · by_cases hxu : x = u₁
              · exact hx.1 (hxu ▸ hu₁S)
              · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1,
                    (hP₁int x hxt hxu).2 D hx⟩, hD_in_C1⟩)
        · have hm : x ∈ P₂.support := by simpa using hxP2
          rw [← P₂.cons_tail_support] at hm
          rcases List.mem_cons.mp hm with rfl | hxt
          · exact hx.1 (hZS hz₂.1)
          · exact ne_of_inComp_ne (hD_in_C1 x hx) (hP₂C x hxt) hCne rfl
      · have hD_in_C2 : inCompCZ D C₂ := fun y hy =>
          hcomp_in_C hu₂S hu₂Z hu₂C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 y hy
        rcases Finset.mem_union.mp hxT with hxT1 | hxP2
        · rcases Finset.mem_union.mp hxT1 with hxQ | hxP1
          · have hm : x ∈ Qs.support := by simpa using hxQ
            obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hm
            have hi_le : i ≤ Qs.length := by have := Qs.length_support; omega
            have hgv : Qs.getVert i = x := by rw [← Qs.support_getElem_eq_getVert hi, hxi]
            exact hQs_not_in_C C₂ hSC₂ i hi_le (hgv ▸ hD_in_C2 x hx)
          · have hm : x ∈ P₁.support := by simpa using hxP1
            rw [← P₁.cons_tail_support] at hm
            rcases List.mem_cons.mp hm with rfl | hxt
            · exact hx.1 (hZS hz₁.1)
            · exact ne_of_inComp_ne (hP₁C x hxt) (hD_in_C2 x hx) hCne rfl
        · have hm : x ∈ P₂.support := by simpa using hxP2
          rw [← P₂.cons_tail_support] at hm
          rcases List.mem_cons.mp hm with rfl | hxt
          · exact hx.1 (hZS hz₂.1)
          · by_cases hxu : x = u₂
            · exact hx.1 (hxu ▸ hu₂S)
            · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1,
                  (hP₂int x hxt hxu).2 D hx⟩, hD_in_C2⟩))
    (fun D hD x hx b hb hxb => by
      dsimp [tgt]
      rcases Finset.mem_union.mp hD with h1 | h2
      · simp only [h1, ↓reduceIte]
        have hD_𝒟 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        have hD_in_C1 : inCompCZ D C₁ := fun y hy =>
          hcomp_in_C hu₁S hu₁Z hu₁C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2 y hy
        rcases Finset.mem_union.mp hb with hbT1 | hbP2
        · rcases Finset.mem_union.mp hbT1 with hbQ | hbP1
          · have hm : b ∈ Qs.support := by simpa using hbQ
            by_cases hbz : b = z₁
            · subst hbz
              exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩, hD_in_C1⟩)).elim
            · exact (hQs_no_adj_C1 b hm hbz x (hD_in_C1 x hx) hxb.symm).elim
          · have hm : b ∈ P₁.support := by simpa using hbP1
            rw [← P₁.cons_tail_support] at hm
            rcases List.mem_cons.mp hm with rfl | hbt
            · exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩, hD_in_C1⟩)).elim
            · by_cases hbu : b = u₁
              · exact hbu
              · have hbS := (hP₁int b hbt hbu).1
                have hbD : InComp G S b D :=
                  ⟨hbS, (ConnectedComponent.eq.mpr
                    (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨x, hx.1⟩ ⟨b, hbS⟩ from hxb)).symm).trans hx.2⟩
                exact ((Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨hD_𝒟, (hP₁int b hbt hbu).2 D hbD⟩, hD_in_C1⟩)).elim
        · have hm : b ∈ P₂.support := by simpa using hbP2
          rw [← P₂.cons_tail_support] at hm
          rcases List.mem_cons.mp hm with hbz2 | hbt
          · exact (hQs_no_adj_C1 z₂ (by simp) hz12_ne.symm x (hD_in_C1 x hx) (hbz2 ▸ hxb.symm)).elim
          · exact (not_adj_of_inComp_ne (hD_in_C1 x hx) (hP₂C b hbt) hCne hxb).elim
      · have hn1 : D ∉ F₁ := fun h => Finset.disjoint_left.mp hdisjF h h2
        simp only [hn1, ↓reduceIte]
        have hD_𝒟 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
        have hD_in_C2 : inCompCZ D C₂ := fun y hy =>
          hcomp_in_C hu₂S hu₂Z hu₂C (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2 y hy
        rcases Finset.mem_union.mp hb with hbT1 | hbP2
        · rcases Finset.mem_union.mp hbT1 with hbQ | hbP1
          · have hm : b ∈ Qs.support := by simpa using hbQ
            by_cases hbz : b = z₂
            · subst hbz
              exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩, hD_in_C2⟩)).elim
            · exact (hQs_no_adj_C2 b hm hbz x (hD_in_C2 x hx) hxb.symm).elim
          · have hm : b ∈ P₁.support := by simpa using hbP1
            rw [← P₁.cons_tail_support] at hm
            rcases List.mem_cons.mp hm with hbz1 | hbt
            · exact (hQs_no_adj_C2 z₁ (by simp) hz12_ne x (hD_in_C2 x hx) (hbz1 ▸ hxb.symm)).elim
            · exact (not_adj_of_inComp_ne (hD_in_C2 x hx) (hP₁C b hbt) (Ne.symm hCne) hxb).elim
        · have hm : b ∈ P₂.support := by simpa using hbP2
          rw [← P₂.cons_tail_support] at hm
          rcases List.mem_cons.mp hm with rfl | hbt
          · exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hD_𝒟, x, hx, hxb.symm⟩, hD_in_C2⟩)).elim
          · by_cases hbu : b = u₂
            · exact hbu
            · have hbS := (hP₂int b hbt hbu).1
              have hbD : InComp G S b D :=
                ⟨hbS, (ConnectedComponent.eq.mpr
                  (SimpleGraph.Adj.reachable (show (G.induce ((S : Set α)ᶜ)).Adj ⟨x, hx.1⟩ ⟨b, hbS⟩ from hxb)).symm).trans hx.2⟩
              exact ((Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hD_𝒟, (hP₂int b hbt hbu).2 D hbD⟩, hD_in_C2⟩)).elim)
  have hT_bound' : Tfull.card + F.card ≤ largestInducedTreeSize G := hT_bound
  have hFcard : F.card = F₁.card + F₂.card := Finset.card_union_of_disjoint hdisjF
  have hF1 : (N u₁).card - N1z.card ≤ F₁.card := by
    have h1 : F₁.card + (N u₁ ∩ N1z).card = (N u₁).card := Finset.card_sdiff_add_card_inter (N u₁) N1z
    have h2 : (N u₁ ∩ N1z).card ≤ N1z.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hF2 : (N u₂).card - N2z.card ≤ F₂.card := by
    have h1 : F₂.card + (N u₂ ∩ N2z).card = (N u₂).card := Finset.card_sdiff_add_card_inter (N u₂) N2z
    have h2 : (N u₂ ∩ N2z).card ≤ N2z.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hQs_card : 2 ≤ Qs.support.toFinset.card := by
    rw [List.toFinset_card_of_nodup hQs_chord.1.support_nodup, Qs.length_support]; omega
  have hdu1 := hd_ge u₁ hu₁S hu₁Z
  have hdu2 := hd_ge u₂ hu₂S hu₂Z
  omega

/-- **Theorem 2c (Full Scattering Bound in `vertexConnectivity` form):**
For every connected finite simple graph `G` on a nontrivial vertex type satisfying the
WOWII #199 hypothesis `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`,
every vertex set `S` satisfies `c(G - S) ≤ |S| + 1`. -/
theorem scattering_bound [Nontrivial α] {G : SimpleGraph α} (hconn : G.Connected)
    (htree : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 := by
  classical
  have hcard2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hnotle1 : ¬ Fintype.card α ≤ 1 := by omega
  let P : Set ℕ := {m | ∃ T : Finset α, T.card = m ∧
    (¬ (G.induce ((T : Set α)ᶜ)).Connected ∨ T.card = Fintype.card α - 1)}
  have hPne : P.Nonempty := by
    obtain ⟨a⟩ := (inferInstance : Nonempty α)
    refine ⟨(Finset.univ.erase a).card, Finset.univ.erase a, rfl, Or.inr ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  have hk_def : vertexConnectivity G = sInf P := by
    unfold vertexConnectivity; simp [hnotle1, P]
  have hk_pos : 1 ≤ vertexConnectivity G := by
    by_contra hlt
    have hk0 : vertexConnectivity G = 0 := by omega
    rw [hk_def] at hk0
    have h0P : 0 ∈ P := hk0 ▸ Nat.sInf_mem hPne
    obtain ⟨T, hTcard, hTdisj | hTmax⟩ := h0P
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hTcard
      subst hTe
      apply hTdisj
      rw [Finset.coe_empty, Set.compl_empty]
      exact G.induceUnivIso.connected_iff.mpr hconn
    · omega
  have hkconn : ∀ T : Finset α, T.card < vertexConnectivity G → (G.induce ((T : Set α)ᶜ)).Connected := by
    intro T hTlt
    by_contra hdisc
    have hmem : T.card ∈ P := ⟨T, rfl, Or.inl hdisc⟩
    have hle : sInf P ≤ T.card := Nat.sInf_le hmem
    rw [← hk_def] at hle
    omega
  exact scattering_bound_of_k_connected hk_pos hconn hkconn (by omega) S

end ScatteringProof

end WrittenOnTheWallII.GraphConjecture199Scattering
