/-
Lean 4 Formalization of Theorem 3b (All Cographs / P₄-Free Graphs)
for WOWII Conjecture 199:
  Every finite P₄-free graph G with scattering bound
    ∀ S : Finset V, Nat.card (G.induce (Sᶜ)).ConnectedComponent ≤ S.card + 1
  has a Hamiltonian path.

Combined with Theorem 2c (Full Scattering Bound), this proves WOWII #199
for all finite simple connected P₄-free graphs (cographs) for all k ≥ 1.
-/

import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Connectivity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.LargestInducedTree
import FormalConjectures.WrittenOnTheWallII.GraphConjecture199Scattering
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

open SimpleGraph Finset

namespace WrittenOnTheWallII.GraphConjecture199Cographs

/-! ### 1. P₄-Free Graphs (Cographs) and Seinsche's Theorem -/

/-- A simple graph is `P₄`-free (a cograph) if it has no induced 4-vertex path. -/
def IsP4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → b ≠ c → c ≠ d → a ≠ c → a ≠ d → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj a c ∨ G.Adj a d ∨ G.Adj b d

lemma IsP4Free.compl {V : Type*} {G : SimpleGraph V} (h : IsP4Free G) : IsP4Free Gᶜ := by
  intro a b c d hab hbc hcd hac had hbd h1 h2 h3
  by_contra hnone
  push Not at hnone
  obtain ⟨hnac, hnad, hnbd⟩ := hnone
  have gac : G.Adj a c := by
    by_contra hg; exact hnac ⟨hac, hg⟩
  have gad : G.Adj a d := by
    by_contra hg; exact hnad ⟨had, hg⟩
  have gbd : G.Adj b d := by
    by_contra hg; exact hnbd ⟨hbd, hg⟩
  rcases h c a d b hac.symm had hbd.symm hcd hbc.symm hab gac.symm gad gbd.symm with
    hcd' | hcb' | hab'
  · exact h3.2 hcd'
  · exact h2.2 hcb'.symm
  · exact h1.2 hab'

lemma IsP4Free.induce {V : Type*} {G : SimpleGraph V} (h : IsP4Free G) (s : Set V) :
    IsP4Free (G.induce s) := by
  intro a b c d hab hbc hcd hac had hbd h1 h2 h3
  exact h a.1 b.1 c.1 d.1 (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hbc)
    (Subtype.coe_ne_coe.mpr hcd) (Subtype.coe_ne_coe.mpr hac) (Subtype.coe_ne_coe.mpr had)
    (Subtype.coe_ne_coe.mpr hbd) h1 h2 h3

/-- Walk boundary lemma: along a walk from a vertex not adjacent to `x` to one adjacent to `x`,
there is an edge whose endpoints have opposite adjacency to `x`. -/
private lemma exists_adj_flip_on_walk {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : s} (p : (G.induce s).Walk u v) (x : V)
    (hu : ¬ G.Adj x u.1) (hv : G.Adj x v.1) :
    ∃ a b : s, (G.induce s).Reachable u a ∧ (G.induce s).Reachable u b ∧
      (G.induce s).Adj a b ∧ ¬ G.Adj x a.1 ∧ G.Adj x b.1 := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons a b c hab p' ih =>
    by_cases hxb : G.Adj x b.1
    · exact ⟨a, b, Reachable.refl a, hab.reachable, hab, hu, hxb⟩
    · obtain ⟨a', b', ha', hb', hab', hxa', hxb'⟩ := ih hxb hv
      exact ⟨a', b', hab.reachable.trans ha', hab.reachable.trans hb', hab', hxa', hxb'⟩

/-- Inductive step of Seinsche's theorem: if `G - x` is disconnected and `G` is `P₄`-free,
then either `G` or `Gᶜ` is disconnected. -/
private lemma seinsche_step {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hP4 : IsP4Free G) (x : V) (hcard : 2 ≤ Fintype.card V)
    (hH : ¬ (G.induce ({x}ᶜ : Set V)).Connected) :
    ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨hG, hGc⟩ := hboth
  let S : Set V := {x}ᶜ
  let H := G.induce S
  have hSne : Nonempty S := by
    have : ∃ y : V, y ≠ x := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b; rw [hall a, hall b]
      omega
    obtain ⟨y, hy⟩ := this
    exact ⟨⟨y, hy⟩⟩
  have hb_ex : ∃ b : S, ¬ G.Adj x b.1 := by
    obtain ⟨y⟩ := hSne
    obtain ⟨p⟩ := hGc x y.1
    have hxy : x ≠ y.1 := Ne.symm y.2
    generalize hy : y.1 = w at p hxy
    cases p with
    | nil => exact (hxy rfl).elim
    | @cons _ z _ hxz _ =>
      exact ⟨⟨z, hxz.1.symm⟩, hxz.2⟩
  obtain ⟨b, hxb⟩ := hb_ex
  have hu_ex : ∃ u : S, ¬ H.Reachable b u := by
    by_contra hall
    push Not at hall
    apply hH
    exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
  obtain ⟨u, hbu⟩ := hu_ex
  have hcomp_adj_x : ∀ w z : S, ¬ H.Reachable w z → ∃ a : S, H.Reachable w a ∧ G.Adj x a.1 := by
    intro w z hwz
    obtain ⟨p⟩ := hG w.1 z.1
    let C : Set V := {y : V | ∃ hy : y ∈ S, H.Reachable w ⟨y, hy⟩}
    have hwC : w.1 ∈ C := ⟨w.2, Reachable.refl w⟩
    have hzC : z.1 ∉ C := fun ⟨_, h⟩ => hwz h
    obtain ⟨d, _, hd_in, hd_out⟩ := p.exists_boundary_dart C hwC hzC
    obtain ⟨h1S, h1R⟩ := hd_in
    by_cases h2x : d.snd = x
    · exact ⟨⟨d.fst, h1S⟩, h1R, h2x ▸ d.adj.symm⟩
    · exfalso
      apply hd_out
      refine ⟨h2x, h1R.trans ?_⟩
      exact SimpleGraph.Adj.reachable (show H.Adj ⟨d.fst, h1S⟩ ⟨d.snd, h2x⟩ from d.adj)
  obtain ⟨a0, hba0, hxa0⟩ := hcomp_adj_x b u hbu
  obtain ⟨c, huc, hxc⟩ := hcomp_adj_x u b (fun h => hbu h.symm)
  have hbc_not : ¬ H.Reachable b c := fun h => hbu (h.trans huc.symm)
  obtain ⟨pba⟩ := hba0
  obtain ⟨b', a', hbb', hba', hb'a', hxb', hxa'⟩ := exists_adj_flip_on_walk pba x hxb hxa0
  have hb'c_not : ¬ G.Adj b'.1 c.1 := fun hadj =>
    hbc_not (hbb'.trans (SimpleGraph.Adj.reachable (show H.Adj b' c from hadj)))
  have ha'c_not : ¬ G.Adj a'.1 c.1 := fun hadj =>
    hbc_not (hba'.trans (SimpleGraph.Adj.reachable (show H.Adj a' c from hadj)))
  have hb'a'_ne : b'.1 ≠ a'.1 := (show G.Adj b'.1 a'.1 from hb'a').ne
  have ha'x_ne : a'.1 ≠ x := a'.2
  have hxc_ne : x ≠ c.1 := Ne.symm c.2
  have hb'x_ne : b'.1 ≠ x := b'.2
  have hb'c_ne : b'.1 ≠ c.1 := fun h => hbc_not (Subtype.ext h ▸ hbb')
  have ha'c_ne : a'.1 ≠ c.1 := fun h => hbc_not (Subtype.ext h ▸ hba')
  rcases hP4 b'.1 a'.1 x c.1 hb'a'_ne ha'x_ne hxc_ne hb'x_ne hb'c_ne ha'c_ne
    hb'a' hxa'.symm hxc with h1 | h2 | h3
  · exact hxb' h1.symm
  · exact hb'c_not h2
  · exact ha'c_not h3

/-- **Seinsche's Theorem (1974):** Every finite `P₄`-free graph on at least 2 vertices is either
disconnected or has a disconnected complement. -/
theorem seinsche {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hP4 : IsP4Free G) (hcard : 2 ≤ Fintype.card V) :
    ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst hn
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x⟩ := hVne
    by_cases h2 : Fintype.card V = 2
    · have hy_ex : ∃ y : V, y ≠ x := by
        by_contra hall; push Not at hall
        have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
        omega
      obtain ⟨y, hyx⟩ := hy_ex
      have huniv : ∀ z : V, z = x ∨ z = y := by
        intro z
        by_contra hne; push Not at hne
        have h3 : ({x, y, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hne.1.symm]),
            Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton] at h3
        omega
      by_cases hxy : G.Adj x y
      · right
        intro hGc
        obtain ⟨p⟩ := hGc x y
        cases p with
        | nil => exact hyx rfl
        | @cons _ z _ hxz _ =>
          rcases huniv z with rfl | rfl
          · exact hxz.1 rfl
          · exact hxz.2 hxy
      · left
        intro hG
        obtain ⟨p⟩ := hG x y
        cases p with
        | nil => exact hyx rfl
        | @cons _ z _ hxz _ =>
          rcases huniv z with rfl | rfl
          · exact G.loopless.irrefl _ hxz
          · exact hxy hxz
    · let S : Set V := {x}ᶜ
      have hScard : Fintype.card S = Fintype.card V - 1 := by
        have h1 : Fintype.card S = Fintype.card {y : V // y ≠ x} := rfl
        rw [h1, Fintype.card_subtype_compl]
        simp
      have hSlt : Fintype.card S < Fintype.card V := by omega
      have hSge2 : 2 ≤ Fintype.card S := by omega
      rcases ih (Fintype.card S) hSlt (hP4.induce S) hSge2 rfl with hH | hHc
      · exact seinsche_step hP4 x hcard hH
      · have hGc_ind : ¬ (Gᶜ.induce S).Connected := by
          intro hcon
          apply hHc
          have heq : (G.induce S)ᶜ = Gᶜ.induce S := by
            ext a b
            simp [SimpleGraph.compl_adj, Subtype.ext_iff]
          rwa [heq]
        rcases seinsche_step hP4.compl x hcard hGc_ind with h1 | h2'
        · exact Or.inr h1
        · rw [compl_compl] at h2'; exact Or.inl h2'

/-! ### 2. Path Covers via Walk Lists -/

/-- A non-empty list of vertices forming a walk in `G`. -/
def IsWalkList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => False
  | [_] => True
  | a :: b :: l => G.Adj a b ∧ IsWalkList G (b :: l)

lemma IsWalkList.ne_nil {V : Type*} {G : SimpleGraph V} {l : List V} (h : IsWalkList G l) :
    l ≠ [] := by
  cases l with
  | nil => exact h.elim
  | cons _ _ => simp

lemma IsWalkList.map_induce {V : Type*} {G : SimpleGraph V} {s : Set V} {l : List s}
    (h : IsWalkList (G.induce s) l) : IsWalkList G (l.map Subtype.val) := by
  induction l with
  | nil => exact h.elim
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' => exact ⟨h.1, ih h.2⟩

lemma IsWalkList.append_of_adj_last_head {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : IsWalkList G l₁) (h₂ : IsWalkList G l₂)
    (hadj : G.Adj (l₁.getLast h₁.ne_nil) (l₂.head h₂.ne_nil)) :
    IsWalkList G (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₁.elim
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact h₂.elim
      | cons b t₂ => exact ⟨hadj, h₂⟩
    | cons b t' =>
      exact ⟨h₁.1, ih h₁.2 hadj⟩

/-- Convert a walk list into a `SimpleGraph.Walk` with the exact same support. -/
lemma IsWalkList.toWalk {V : Type*} {G : SimpleGraph V} {l : List V} (h : IsWalkList G l) :
    ∃ a b : V, ∃ p : G.Walk a b, p.support = l := by
  induction l with
  | nil => exact h.elim
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, a, Walk.nil, rfl⟩
    | cons b t' =>
      obtain ⟨b', c, p, hp⟩ := ih h.2
      have hbb' : b' = b := by
        have hhead : p.support.head? = some b' := by cases p <;> simp
        rw [hp] at hhead
        exact (Option.some.inj hhead).symm
      subst hbb'
      exact ⟨a, c, Walk.cons h.1 p, by simp [hp]⟩

/-- A path cover of `G` is a list of vertex-disjoint walk lists covering all of `V`. -/
structure PathCover {V : Type*} (G : SimpleGraph V) where
  paths : List (List V)
  valid : ∀ l ∈ paths, IsWalkList G l
  nodup : paths.flatten.Nodup
  cover : ∀ v : V, v ∈ paths.flatten

lemma PathCover.flatten_length {V : Type*} [Fintype V] {G : SimpleGraph V} (C : PathCover G) :
    C.paths.flatten.length = Fintype.card V := by
  classical
  have hset : C.paths.flatten.toFinset = Finset.univ := by
    ext v; simp [C.cover v]
  rw [← List.toFinset_card_of_nodup C.nodup, hset, Finset.card_univ]

lemma PathCover.length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (C : PathCover G) :
    C.paths.length ≤ Fintype.card V := by
  rw [← C.flatten_length]
  have : ∀ L : List (List V), (∀ l ∈ L, l ≠ []) → L.length ≤ L.flatten.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons l t ih =>
      have hl : 1 ≤ l.length := List.length_pos_of_ne_nil (hL l (by simp))
      have ht := ih fun x hx => hL x (by simp [hx])
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  exact this C.paths fun l hl => (C.valid l hl).ne_nil

/-- If a path cover has strictly fewer than `|V|` paths, we can split one path of length ≥ 2
into two walk lists, increasing the path count by 1. -/
lemma PathCover.split_one {V : Type*} [Fintype V] {G : SimpleGraph V} (C : PathCover G)
    (hlt : C.paths.length < Fintype.card V) :
    ∃ C' : PathCover G, C'.paths.length = C.paths.length + 1 := by
  have hfl : C.paths.length < C.paths.flatten.length := by rwa [C.flatten_length]
  have hex : ∃ l ∈ C.paths, 2 ≤ l.length := by
    by_contra hall
    push Not at hall
    have hle : C.paths.flatten.length ≤ C.paths.length := by
      have : ∀ L : List (List V), (∀ l ∈ L, l.length < 2) → L.flatten.length ≤ L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons l t ih =>
          have hl := hL l (by simp)
          have ht := ih fun x hx => hL x (by simp [hx])
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          omega
      exact this C.paths hall
    omega
  obtain ⟨l, hl, hlen⟩ := hex
  obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hl
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    have hvalid : IsWalkList G (a :: b :: t) := C.valid _ hl
    let paths' := L₁ ++ [[a], b :: t] ++ L₂
    have hflat : paths'.flatten = C.paths.flatten := by
      simp [paths', hsplit]
    refine ⟨⟨paths', ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [paths', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (hx | rfl | rfl) | hx
      · exact C.valid x (by rw [hsplit]; simp [hx])
      · trivial
      · exact hvalid.2
      · exact C.valid x (by rw [hsplit]; simp [hx])
    · rw [hflat]; exact C.nodup
    · intro v; rw [hflat]; exact C.cover v
    · simp [paths', hsplit]; omega

/-- Any path cover can be refined to any target size between its current size and `|V|`. -/
lemma PathCover.refine_to {V : Type*} [Fintype V] {G : SimpleGraph V} (C : PathCover G)
    {target : ℕ} (hlo : C.paths.length ≤ target) (hhi : target ≤ Fintype.card V) :
    ∃ C' : PathCover G, C'.paths.length = target := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  clear hlo
  induction d generalizing C with
  | zero => exact ⟨C, by simp⟩
  | succ d ih =>
    have hlt : C.paths.length < Fintype.card V := by omega
    obtain ⟨C₁, hC₁⟩ := C.split_one hlt
    have hhi' : C₁.paths.length + d ≤ Fintype.card V := by omega
    obtain ⟨C', hC'⟩ := ih C₁ hhi'
    exact ⟨C', by omega⟩

/-- A path cover of size 1 yields a Hamiltonian walk in `G`. -/
lemma PathCover.toHamiltonian {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (C : PathCover G) (h1 : C.paths.length ≤ 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  cases hps : C.paths with
  | nil =>
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := C.cover v
    simp [hps] at hv
  | cons l t =>
    have ht : t = [] := by
      rw [hps] at h1
      cases t with
      | nil => rfl
      | cons _ _ => simp at h1
    subst ht
    have hwl : IsWalkList G l := C.valid l (by simp [hps])
    obtain ⟨a, b, p, hp⟩ := hwl.toWalk
    refine ⟨a, b, p, ?_⟩
    intro v
    rw [hp]
    have hnd : l.Nodup := by
      have := C.nodup; simpa [hps] using this
    have hv : v ∈ l := by
      have := C.cover v; simpa [hps] using this
    exact List.count_eq_one_of_mem hnd hv

/-! ### 3. Interleaving Across a Complete Join -/

/-- Interleave two lists of lists of equal length into one list:
`[a₁, ..., aₘ]` and `[b₁, ..., bₘ]` become `a₁ ++ b₁ ++ ... ++ aₘ ++ bₘ`. -/
private def interleaveEq {V : Type*} : List (List V) → List (List V) → List V
  | a :: as, b :: bs => a ++ b ++ interleaveEq as bs
  | _, _ => []

private lemma interleaveEq_valid {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    ∀ {L₁ L₂ : List (List V)}, L₁.length = L₂.length → L₁ ≠ [] →
      (∀ l ∈ L₁, IsWalkList G l ∧ ∀ x ∈ l, x ∈ A) →
      (∀ l ∈ L₂, IsWalkList G l ∧ ∀ y ∈ l, y ∈ B) →
      IsWalkList G (interleaveEq L₁ L₂) ∧
      ∀ hne : interleaveEq L₁ L₂ ≠ [], (interleaveEq L₁ L₂).head hne ∈ A := by
  intro L₁
  induction L₁ with
  | nil => intro _ _ hne; exact (hne rfl).elim
  | cons a as ih =>
    intro L₂ hlen _ h1 h2
    cases L₂ with
    | nil => simp at hlen
    | cons b bs =>
      have ha := h1 a (by simp)
      have hb := h2 b (by simp)
      have hab : IsWalkList G (a ++ b) :=
        ha.1.append_of_adj_last_head hb.1
          (hjoin _ (ha.2 _ (List.getLast_mem ha.1.ne_nil)) _ (hb.2 _ (List.head_mem hb.1.ne_nil)))
      cases as with
      | nil =>
        cases bs with
        | nil =>
          simp only [interleaveEq, List.append_nil]
          refine ⟨hab, fun hne => ?_⟩
          have hha : (a ++ b).head hne = a.head ha.1.ne_nil :=
            List.head_append_of_ne_nil ha.1.ne_nil
          rw [hha]
          exact ha.2 _ (List.head_mem ha.1.ne_nil)
        | cons _ _ => simp at hlen
      | cons a' as' =>
        have hlen' : (a' :: as').length = bs.length := by simpa using hlen
        obtain ⟨hrest, hhead_rest⟩ := ih hlen' (by simp)
          (fun l hl => h1 l (by simp [hl])) (fun l hl => h2 l (by simp [hl]))
        have hlast_ab : (a ++ b).getLast hab.ne_nil ∈ B := by
          have : (a ++ b).getLast hab.ne_nil = b.getLast hb.1.ne_nil := by
            simp [List.getLast_append_of_ne_nil, hb.1.ne_nil]
          rw [this]
          exact hb.2 _ (List.getLast_mem hb.1.ne_nil)
        have hfull : IsWalkList G ((a ++ b) ++ interleaveEq (a' :: as') bs) :=
          hab.append_of_adj_last_head hrest
            (hjoin _ (hhead_rest hrest.ne_nil) _ hlast_ab).symm
        refine ⟨hfull, fun hne => ?_⟩
        simp only [interleaveEq]
        have hh1 : ((a ++ b) ++ interleaveEq (a' :: as') bs).head hne =
            (a ++ b).head hab.ne_nil := List.head_append_of_ne_nil hab.ne_nil
        have hh2 : (a ++ b).head hab.ne_nil = a.head ha.1.ne_nil :=
          List.head_append_of_ne_nil ha.1.ne_nil
        rw [hh1, hh2]
        exact ha.2 _ (List.head_mem ha.1.ne_nil)

private lemma interleaveEq_perm {V : Type*} :
    ∀ {L₁ L₂ : List (List V)}, L₁.length = L₂.length →
      (interleaveEq L₁ L₂).Perm (L₁.flatten ++ L₂.flatten) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ hlen
    cases L₂ with
    | nil => simp [interleaveEq]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro L₂ hlen
    cases L₂ with
    | nil => simp at hlen
    | cons b bs =>
      have h := ih (by simpa using hlen)
      simp only [interleaveEq, List.flatten_cons]
      have h1 : (a ++ b ++ interleaveEq as bs).Perm (a ++ b ++ (as.flatten ++ bs.flatten)) :=
        List.Perm.append_left (a ++ b) h
      have h2 : (a ++ b ++ (as.flatten ++ bs.flatten)).Perm ((a ++ as.flatten) ++ (b ++ bs.flatten)) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left a
        rw [← List.append_assoc b, ← List.append_assoc as.flatten]
        exact List.Perm.append_right bs.flatten List.perm_append_comm
      exact h1.trans h2

/-- Interleave `L₁` (length `m + 1`, in `A`) with `L₂` (length `m`, in `B`) into a single walk list:
`a₀ ++ b₁ ++ a₁ ++ ... ++ bₘ ++ aₘ`. -/
private def interleavePlusOne {V : Type*} : List (List V) → List (List V) → List V
  | a :: as, bs => a ++ interleaveEq bs as
  | [], _ => []

private lemma interleavePlusOne_valid {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hjoin : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {L₁ L₂ : List (List V)} (hlen : L₁.length = L₂.length + 1)
    (h1 : ∀ l ∈ L₁, IsWalkList G l ∧ ∀ x ∈ l, x ∈ A)
    (h2 : ∀ l ∈ L₂, IsWalkList G l ∧ ∀ y ∈ l, y ∈ B) :
    IsWalkList G (interleavePlusOne L₁ L₂) := by
  cases L₁ with
  | nil => simp at hlen
  | cons a as =>
    have ha := h1 a (by simp)
    cases L₂ with
    | nil =>
      cases as with
      | nil => simpa [interleavePlusOne, interleaveEq] using ha.1
      | cons _ _ => simp at hlen
    | cons b bs =>
      have hlen' : (b :: bs).length = as.length := by simpa using hlen.symm
      obtain ⟨hrest, hhead⟩ := interleaveEq_valid (fun y hy x hx => (hjoin x hx y hy).symm)
        hlen' (by simp) h2 (fun l hl => h1 l (by simp [hl]))
      exact ha.1.append_of_adj_last_head hrest
        (hjoin _ (ha.2 _ (List.getLast_mem ha.1.ne_nil)) _ (hhead hrest.ne_nil))

private lemma interleavePlusOne_perm {V : Type*} {L₁ L₂ : List (List V)}
    (hlen : L₁.length = L₂.length + 1) :
    (interleavePlusOne L₁ L₂).Perm (L₁.flatten ++ L₂.flatten) := by
  cases L₁ with
  | nil => simp at hlen
  | cons a as =>
    have h := interleaveEq_perm (L₁ := L₂) (L₂ := as) (by simpa using hlen.symm)
    simp only [interleavePlusOne, List.flatten_cons]
    have h1 : (a ++ interleaveEq L₂ as).Perm (a ++ (L₂.flatten ++ as.flatten)) :=
      List.Perm.append_left a h
    have h2 : (a ++ (L₂.flatten ++ as.flatten)).Perm ((a ++ as.flatten) ++ L₂.flatten) := by
      rw [List.append_assoc]
      exact List.Perm.append_left a List.perm_append_comm
    exact h1.trans h2

/-! ### 4. Component Counting Helpers for Disjoint Union and Join -/

/-- Number of connected components of `G - S`. -/
noncomputable def numComponentsCompl {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent

/-- If `A` and `B = Aᶜ` have no edges between them in `G`, then for any `S₁ ⊆ A` and `S₂ ⊆ B`,
`c(G - (S₁ ∪ S₂)) = c(G[A] - S₁) + c(G[B] - S₂)`. -/
private lemma numComponentsCompl_disjoint_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V} [DecidablePred (· ∈ A)]
    (hsep : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b)
    (S₁ : Finset A) (S₂ : Finset (Aᶜ : Set V)) :
    numComponentsCompl G (S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        S₂.map ⟨Subtype.val, Subtype.val_injective⟩) =
      numComponentsCompl (G.induce A) S₁ + numComponentsCompl (G.induce Aᶜ) S₂ := by
  classical
  let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
    S₂.map ⟨Subtype.val, Subtype.val_injective⟩
  let V0 := ((S : Set V)ᶜ : Set V)
  let V1 := ((S₁ : Set A)ᶜ : Set A)
  let V2 := ((S₂ : Set (Aᶜ : Set V))ᶜ : Set (Aᶜ : Set V))
  let G0 := G.induce V0
  let G1 := (G.induce A).induce V1
  let G2 := (G.induce Aᶜ).induce V2
  have hmemS : ∀ v : V, v ∈ S ↔
      (∃ h : v ∈ A, (⟨v, h⟩ : A) ∈ S₁) ∨ (∃ h : v ∉ A, (⟨v, h⟩ : (Aᶜ : Set V)) ∈ S₂) := by
    intro v
    simp only [S, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨⟨a, ha⟩, h1, rfl⟩ | ⟨⟨b, hb⟩, h2, rfl⟩)
      · exact Or.inl ⟨ha, h1⟩
      · exact Or.inr ⟨hb, h2⟩
    · rintro (⟨ha, h1⟩ | ⟨hb, h2⟩)
      · exact Or.inl ⟨⟨v, ha⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨v, hb⟩, h2, rfl⟩
  let emb1 : G1 →g G0 :=
    { toFun := fun x => ⟨x.1.1, by
        intro hx
        rcases (hmemS x.1.1).mp hx with ⟨_, h1⟩ | ⟨hnot, _⟩
        · exact x.2 h1
        · exact hnot x.1.2⟩
      map_rel' := fun h => h }
  let emb2 : G2 →g G0 :=
    { toFun := fun x => ⟨x.1.1, by
        intro hx
        rcases (hmemS x.1.1).mp hx with ⟨ha, _⟩ | ⟨_, h2⟩
        · exact x.1.2 ha
        · exact x.2 h2⟩
      map_rel' := fun h => h }
  have hwalk_A : ∀ {u v : V0} (p : G0.Walk u v), u.1 ∈ A → v.1 ∈ A := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons x y z hxy _ ih =>
      apply ih
      by_contra hy
      exact hsep x.1 hu y.1 hy hxy
  have hwalk_Ac : ∀ {u v : V0} (p : G0.Walk u v), u.1 ∉ A → v.1 ∉ A := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons x y z hxy _ ih =>
      apply ih
      intro hy
      exact hsep y.1 hy x.1 hu hxy.symm
  have hreach1 : ∀ {x y : V1}, G0.Reachable (emb1 x) (emb1 y) → G1.Reachable x y := by
    intro x y ⟨p⟩
    have hlift : ∀ {u v : V0} (q : G0.Walk u v) (hu : u.1 ∈ A) (hv : v.1 ∈ A),
        G1.Reachable ⟨⟨u.1, hu⟩, fun h => u.2 ((hmemS u.1).mpr (Or.inl ⟨hu, h⟩))⟩
                     ⟨⟨v.1, hv⟩, fun h => v.2 ((hmemS v.1).mpr (Or.inl ⟨hv, h⟩))⟩ := by
      intro u v q hu hv
      induction q with
      | nil => exact Reachable.refl _
      | @cons a b c hab q' ih =>
        have hb : b.1 ∈ A := by
          by_contra hnb; exact hsep a.1 hu b.1 hnb hab
        have hadj1 : G1.Adj ⟨⟨a.1, hu⟩, fun h => a.2 ((hmemS a.1).mpr (Or.inl ⟨hu, h⟩))⟩
            ⟨⟨b.1, hb⟩, fun h => b.2 ((hmemS b.1).mpr (Or.inl ⟨hb, h⟩))⟩ := hab
        exact hadj1.reachable.trans (ih hb hv)
    exact hlift p x.1.2 y.1.2
  have hreach2 : ∀ {x y : V2}, G0.Reachable (emb2 x) (emb2 y) → G2.Reachable x y := by
    intro x y ⟨p⟩
    have hlift : ∀ {u v : V0} (q : G0.Walk u v) (hu : u.1 ∉ A) (hv : v.1 ∉ A),
        G2.Reachable ⟨⟨u.1, hu⟩, fun h => u.2 ((hmemS u.1).mpr (Or.inr ⟨hu, h⟩))⟩
                     ⟨⟨v.1, hv⟩, fun h => v.2 ((hmemS v.1).mpr (Or.inr ⟨hv, h⟩))⟩ := by
      intro u v q hu hv
      induction q with
      | nil => exact Reachable.refl _
      | @cons a b c hab q' ih =>
        have hb : b.1 ∉ A := fun hba => hsep b.1 hba a.1 hu hab.symm
        have hadj2 : G2.Adj ⟨⟨a.1, hu⟩, fun h => a.2 ((hmemS a.1).mpr (Or.inr ⟨hu, h⟩))⟩
            ⟨⟨b.1, hb⟩, fun h => b.2 ((hmemS b.1).mpr (Or.inr ⟨hb, h⟩))⟩ := hab
        exact hadj2.reachable.trans (ih hb hv)
    exact hlift p x.1.2 y.1.2
  let toFun : G1.ConnectedComponent ⊕ G2.ConnectedComponent → G0.ConnectedComponent :=
    Sum.elim (ConnectedComponent.map emb1) (ConnectedComponent.map emb2)
  have hinj : Function.Injective toFun := by
    rintro (c1 | c2) (d1 | d2) h
    · obtain ⟨x, rfl⟩ := c1.exists_rep
      obtain ⟨y, rfl⟩ := d1.exists_rep
      have hr : G0.Reachable (emb1 x) (emb1 y) := ConnectedComponent.eq.mp h
      exact congrArg Sum.inl (ConnectedComponent.eq.mpr (hreach1 hr))
    · obtain ⟨x, rfl⟩ := c1.exists_rep
      obtain ⟨y, rfl⟩ := d2.exists_rep
      have hr : G0.Reachable (emb1 x) (emb2 y) := ConnectedComponent.eq.mp h
      obtain ⟨p⟩ := hr
      exact (y.1.2 (hwalk_A p x.1.2)).elim
    · obtain ⟨x, rfl⟩ := c2.exists_rep
      obtain ⟨y, rfl⟩ := d1.exists_rep
      have hr : G0.Reachable (emb2 x) (emb1 y) := ConnectedComponent.eq.mp h
      obtain ⟨p⟩ := hr
      exact (hwalk_Ac p x.1.2 y.1.2).elim
    · obtain ⟨x, rfl⟩ := c2.exists_rep
      obtain ⟨y, rfl⟩ := d2.exists_rep
      have hr : G0.Reachable (emb2 x) (emb2 y) := ConnectedComponent.eq.mp h
      exact congrArg Sum.inr (ConnectedComponent.eq.mpr (hreach2 hr))
  have hsurj : Function.Surjective toFun := by
    intro c
    obtain ⟨x, rfl⟩ := c.exists_rep
    by_cases hx : x.1 ∈ A
    · refine ⟨Sum.inl (G1.connectedComponentMk
        ⟨⟨x.1, hx⟩, fun h => x.2 ((hmemS x.1).mpr (Or.inl ⟨hx, h⟩))⟩), ?_⟩
      change G0.connectedComponentMk ⟨x.1, _⟩ = G0.connectedComponentMk x
      rfl
    · refine ⟨Sum.inr (G2.connectedComponentMk
        ⟨⟨x.1, hx⟩, fun h => x.2 ((hmemS x.1).mpr (Or.inr ⟨hx, h⟩))⟩), ?_⟩
      change G0.connectedComponentMk ⟨x.1, _⟩ = G0.connectedComponentMk x
      rfl
  have e : G1.ConnectedComponent ⊕ G2.ConnectedComponent ≃ G0.ConnectedComponent :=
    Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  have : Finite G1.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  have : Finite G2.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  unfold numComponentsCompl
  change Nat.card G0.ConnectedComponent = Nat.card G1.ConnectedComponent + Nat.card G2.ConnectedComponent
  rw [← Nat.card_congr e, Nat.card_sum]

/-- Removing `S₁ ∪ Aᶜ` from `G` leaves the same components as removing `S₁` from `G[A]`. -/
private lemma numComponentsCompl_union_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Set V} [DecidablePred (· ∈ A)] (S₁ : Finset A) :
    numComponentsCompl G (S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        Finset.univ.filter (fun v : V => v ∉ A)) =
      numComponentsCompl (G.induce A) S₁ := by
  classical
  let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
    Finset.univ.filter (fun v : V => v ∉ A)
  let G0 := G.induce ((S : Set V)ᶜ)
  let G1 := (G.induce A).induce ((S₁ : Set A)ᶜ)
  have hiff : ∀ v : V, v ∉ S ↔ ∃ h : v ∈ A, (⟨v, h⟩ : A) ∉ S₁ := by
    intro v
    simp only [S, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hvA : v ∈ A := by by_contra h; exact h2 h
      exact ⟨hvA, fun h => h1 ⟨v, hvA⟩ h rfl⟩
    · rintro ⟨hvA, h1⟩
      exact ⟨fun a ha heq => h1 (Subtype.ext (show a.1 = (⟨v, hvA⟩ : A).1 from heq) ▸ ha),
        fun h => h hvA⟩
  let iso : G1 ≃g G0 :=
    { toFun := fun x => ⟨x.1.1, (hiff x.1.1).mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y =>
        let h := (hiff y.1).mp y.2
        ⟨⟨y.1, h.1⟩, h.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl
      map_rel_iff' := by intro a b; rfl }
  unfold numComponentsCompl
  exact (Nat.card_congr iso.connectedComponentEquiv).symm

/-! ### 5. Cograph Path-Cover Theorem & Theorem 3b -/

/-- For any nonempty finite `P₄`-free graph `G` and `p ≥ 1`, if every vertex set `S` satisfies
`c(G - S) ≤ |S| + p`, then `G` admits a path cover of size at most `p`. -/
theorem p4_free_exists_pathCover {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hP4 : IsP4Free G) {p : ℕ} (hp : 1 ≤ p)
    (hscat : ∀ S : Finset V, numComponentsCompl G S ≤ S.card + p) :
    ∃ C : PathCover G, C.paths.length ≤ p := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V p with
  | h n ih =>
    subst hn
    by_cases h1 : Fintype.card V = 1
    · obtain ⟨v⟩ := ‹Nonempty V›
      have hall : ∀ x : V, x = v := fun x => Fintype.card_le_one_iff.mp (by omega) x v
      refine ⟨⟨[[v]], ?_, ?_, ?_⟩, by simpa using hp⟩
      · intro l hl; simp at hl; subst hl; trivial
      · simp
      · intro x; simp [hall x]
    · have hcard2 : 2 ≤ Fintype.card V := by
        have := Fintype.card_pos (α := V); omega
      rcases seinsche hP4 hcard2 with hdisc | hcompl_disc
      · -- Case 1: G is disconnected → split into A and Aᶜ with no edges between them.
        obtain ⟨u⟩ := ‹Nonempty V›
        have hv_ex : ∃ v : V, ¬ G.Reachable u v := by
          by_contra hall; push Not at hall
          exact hdisc ⟨fun a b => (hall a).symm.trans (hall b)⟩
        obtain ⟨v, huv⟩ := hv_ex
        let A : Set V := {w : V | G.Reachable u w}
        have hAne : Nonempty A := ⟨⟨u, Reachable.refl u⟩⟩
        have hAcne : Nonempty (Aᶜ : Set V) := ⟨⟨v, huv⟩⟩
        have hsep : ∀ a ∈ A, ∀ b ∉ A, ¬ G.Adj a b := fun a ha b hb hab =>
          hb (ha.trans hab.reachable)
        have hsum_card : Fintype.card A + Fintype.card (Aᶜ : Set V) = Fintype.card V := by
          have := Fintype.card_subtype_compl (p := fun w : V => w ∈ A)
          have hle : Fintype.card {w : V // w ∈ A} ≤ Fintype.card V := Fintype.card_subtype_le _
          change Fintype.card {w : V // w ∈ A} + Fintype.card {w : V // w ∉ A} = Fintype.card V
          omega
        have hcardA_lt : Fintype.card A < Fintype.card V := by
          have hpos : 0 < Fintype.card (Aᶜ : Set V) := Fintype.card_pos
          omega
        have hcardAc_lt : Fintype.card (Aᶜ : Set V) < Fintype.card V := by
          have hpos : 0 < Fintype.card A := Fintype.card_pos
          omega
        let f1 : Finset A → ℕ := fun S₁ => numComponentsCompl (G.induce A) S₁ - S₁.card
        let f2 : Finset (Aᶜ : Set V) → ℕ := fun S₂ => numComponentsCompl (G.induce Aᶜ) S₂ - S₂.card
        obtain ⟨S₁, _, hS₁max⟩ := Finset.exists_max_image Finset.univ f1 ⟨∅, Finset.mem_univ _⟩
        obtain ⟨S₂, _, hS₂max⟩ := Finset.exists_max_image Finset.univ f2 ⟨∅, Finset.mem_univ _⟩
        let p₁ := f1 S₁
        let p₂ := f2 S₂
        have hp₁_pos : 1 ≤ p₁ := by
          have h0 := hS₁max ∅ (Finset.mem_univ ∅)
          have hne0 : 1 ≤ numComponentsCompl (G.induce A) ∅ := by
            unfold numComponentsCompl
            have : Nonempty ((G.induce A).induce ((∅ : Finset A) : Set A)ᶜ).ConnectedComponent :=
              ⟨((G.induce A).induce _).connectedComponentMk ⟨⟨u, Reachable.refl u⟩, by simp⟩⟩
            have : Finite ((G.induce A).induce ((∅ : Finset A) : Set A)ᶜ).ConnectedComponent :=
              Finite.of_surjective _ Quot.exists_rep
            exact Nat.card_pos
          have : 1 ≤ f1 ∅ := by simpa [f1] using hne0
          omega
        have hp₂_pos : 1 ≤ p₂ := by
          have h0 := hS₂max ∅ (Finset.mem_univ ∅)
          have hne0 : 1 ≤ numComponentsCompl (G.induce Aᶜ) ∅ := by
            unfold numComponentsCompl
            have : Nonempty ((G.induce Aᶜ).induce ((∅ : Finset (Aᶜ : Set V)) : Set (Aᶜ : Set V))ᶜ).ConnectedComponent :=
              ⟨((G.induce Aᶜ).induce _).connectedComponentMk ⟨⟨v, huv⟩, by simp⟩⟩
            have : Finite ((G.induce Aᶜ).induce ((∅ : Finset (Aᶜ : Set V)) : Set (Aᶜ : Set V))ᶜ).ConnectedComponent :=
              Finite.of_surjective _ Quot.exists_rep
            exact Nat.card_pos
          have : 1 ≤ f2 ∅ := by simpa [f2] using hne0
          omega
        have hp_sum : p₁ + p₂ ≤ p := by
          let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            S₂.map ⟨Subtype.val, Subtype.val_injective⟩
          have hdisj : Disjoint (S₁.map ⟨Subtype.val, Subtype.val_injective⟩)
              (S₂.map ⟨Subtype.val, Subtype.val_injective⟩) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_map] at hx1 hx2
            obtain ⟨a, _, rfl⟩ := hx1
            obtain ⟨b, _, hab⟩ := hx2
            have heq : b.1 = a.1 := hab
            exact b.2 (heq ▸ a.2)
          have hScard : S.card = S₁.card + S₂.card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
          have hcomp := numComponentsCompl_disjoint_union hsep S₁ S₂
          have hle := hscat S
          change numComponentsCompl G S ≤ S.card + p at hle
          rw [hcomp, hScard] at hle
          dsimp only [p₁, p₂, f1, f2] at hp₁_pos hp₂_pos ⊢
          omega
        obtain ⟨C₁, hC₁⟩ := ih (Fintype.card A) hcardA_lt (hP4.induce A) hp₁_pos
          (fun T => by have := hS₁max T (Finset.mem_univ T); dsimp only [p₁, f1] at this ⊢; omega) rfl
        obtain ⟨C₂, hC₂⟩ := ih (Fintype.card (Aᶜ : Set V)) hcardAc_lt (hP4.induce Aᶜ) hp₂_pos
          (fun T => by have := hS₂max T (Finset.mem_univ T); dsimp only [p₂, f2] at this ⊢; omega) rfl
        let L₁ : List (List V) := C₁.paths.map (List.map Subtype.val)
        let L₂ : List (List V) := C₂.paths.map (List.map Subtype.val)
        have hfl1 : L₁.flatten = C₁.paths.flatten.map Subtype.val := by
          simp [L₁, List.map_flatten]
        have hfl2 : L₂.flatten = C₂.paths.flatten.map Subtype.val := by
          simp [L₂, List.map_flatten]
        refine ⟨⟨L₁ ++ L₂, ?_, ?_, ?_⟩, ?_⟩
        · intro l hl
          rcases List.mem_append.mp hl with hl1 | hl2
          · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl1
            exact (C₁.valid l' hl').map_induce
          · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl2
            exact (C₂.valid l' hl').map_induce
        · rw [List.flatten_append, hfl1, hfl2, List.nodup_append]
          refine ⟨C₁.nodup.map Subtype.val_injective, C₂.nodup.map Subtype.val_injective, ?_⟩
          intro x hx1 y hy2 hxy
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy2
          exact b.2 (hxy ▸ a.2)
        · intro x
          rw [List.flatten_append, List.mem_append, hfl1, hfl2]
          by_cases hx : x ∈ A
          · exact Or.inl (List.mem_map.mpr ⟨⟨x, hx⟩, C₁.cover ⟨x, hx⟩, rfl⟩)
          · exact Or.inr (List.mem_map.mpr ⟨⟨x, hx⟩, C₂.cover ⟨x, hx⟩, rfl⟩)
        · simp only [List.length_append, L₁, L₂, List.length_map]
          omega
      · -- Case 2: Gᶜ is disconnected → G is the complete join of A and Aᶜ!
        obtain ⟨u⟩ := ‹Nonempty V›
        have hv_ex : ∃ v : V, ¬ Gᶜ.Reachable u v := by
          by_contra hall; push Not at hall
          exact hcompl_disc ⟨fun a b => (hall a).symm.trans (hall b)⟩
        obtain ⟨v, huv⟩ := hv_ex
        let A : Set V := {w : V | Gᶜ.Reachable u w}
        have hAne : Nonempty A := ⟨⟨u, Reachable.refl u⟩⟩
        have hAcne : Nonempty (Aᶜ : Set V) := ⟨⟨v, huv⟩⟩
        have hjoin : ∀ a ∈ A, ∀ b ∉ A, G.Adj a b := by
          intro a ha b hb
          have hne : a ≠ b := fun h => hb (h ▸ ha)
          by_contra hna
          exact hb (ha.trans (SimpleGraph.Adj.reachable (show Gᶜ.Adj a b from ⟨hne, hna⟩)))
        have hsum_card : Fintype.card A + Fintype.card (Aᶜ : Set V) = Fintype.card V := by
          have := Fintype.card_subtype_compl (p := fun w : V => w ∈ A)
          have hle : Fintype.card {w : V // w ∈ A} ≤ Fintype.card V := Fintype.card_subtype_le _
          change Fintype.card {w : V // w ∈ A} + Fintype.card {w : V // w ∉ A} = Fintype.card V
          omega
        have hcardA_lt : Fintype.card A < Fintype.card V := by
          have hpos : 0 < Fintype.card (Aᶜ : Set V) := Fintype.card_pos
          omega
        have hcardAc_lt : Fintype.card (Aᶜ : Set V) < Fintype.card V := by
          have hpos : 0 < Fintype.card A := Fintype.card_pos
          omega
        let f1 : Finset A → ℕ := fun S₁ => numComponentsCompl (G.induce A) S₁ - S₁.card
        let f2 : Finset (Aᶜ : Set V) → ℕ := fun S₂ => numComponentsCompl (G.induce Aᶜ) S₂ - S₂.card
        obtain ⟨S₁, _, hS₁max⟩ := Finset.exists_max_image Finset.univ f1 ⟨∅, Finset.mem_univ _⟩
        obtain ⟨S₂, _, hS₂max⟩ := Finset.exists_max_image Finset.univ f2 ⟨∅, Finset.mem_univ _⟩
        let p₁ := f1 S₁
        let p₂ := f2 S₂
        have hp₁_pos : 1 ≤ p₁ := by
          have h0 := hS₁max ∅ (Finset.mem_univ ∅)
          have hne0 : 1 ≤ numComponentsCompl (G.induce A) ∅ := by
            unfold numComponentsCompl
            have : Nonempty ((G.induce A).induce ((∅ : Finset A) : Set A)ᶜ).ConnectedComponent :=
              ⟨((G.induce A).induce _).connectedComponentMk ⟨⟨u, Reachable.refl u⟩, by simp⟩⟩
            have : Finite ((G.induce A).induce ((∅ : Finset A) : Set A)ᶜ).ConnectedComponent :=
              Finite.of_surjective _ Quot.exists_rep
            exact Nat.card_pos
          have : 1 ≤ f1 ∅ := by simpa [f1] using hne0
          omega
        have hp₂_pos : 1 ≤ p₂ := by
          have h0 := hS₂max ∅ (Finset.mem_univ ∅)
          have hne0 : 1 ≤ numComponentsCompl (G.induce Aᶜ) ∅ := by
            unfold numComponentsCompl
            have : Nonempty ((G.induce Aᶜ).induce ((∅ : Finset (Aᶜ : Set V)) : Set (Aᶜ : Set V))ᶜ).ConnectedComponent :=
              ⟨((G.induce Aᶜ).induce _).connectedComponentMk ⟨⟨v, huv⟩, by simp⟩⟩
            have : Finite ((G.induce Aᶜ).induce ((∅ : Finset (Aᶜ : Set V)) : Set (Aᶜ : Set V))ᶜ).ConnectedComponent :=
              Finite.of_surjective _ Quot.exists_rep
            exact Nat.card_pos
          have : 1 ≤ f2 ∅ := by simpa [f2] using hne0
          omega
        have hp₁_le : p₁ ≤ Fintype.card (Aᶜ : Set V) + p := by
          let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            Finset.univ.filter (fun w : V => w ∉ A)
          have hdisj : Disjoint (S₁.map ⟨Subtype.val, Subtype.val_injective⟩)
              (Finset.univ.filter (fun w : V => w ∉ A)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1
            exact (Finset.mem_filter.mp hx2).2 a.2
          have hScard : S.card = S₁.card + Fintype.card (Aᶜ : Set V) := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
            congr 1
            rw [Fintype.card_subtype]
            rfl
          have hcomp := numComponentsCompl_union_compl (G := G) (A := A) S₁
          have hle := hscat S
          change numComponentsCompl G S ≤ S.card + p at hle
          rw [hcomp, hScard] at hle
          dsimp only [p₁, f1] at hp₁_pos ⊢
          omega
        have hp₂_le : p₂ ≤ Fintype.card A + p := by
          let S : Finset V := S₂.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            Finset.univ.filter (fun w : V => w ∈ A)
          have hdisj : Disjoint (S₂.map ⟨Subtype.val, Subtype.val_injective⟩)
              (Finset.univ.filter (fun w : V => w ∈ A)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx1
            exact b.2 (Finset.mem_filter.mp hx2).2
          have hScard : S.card = S₂.card + Fintype.card A := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
            congr 1
            rw [Fintype.card_subtype]
          have hcomp : numComponentsCompl G S = numComponentsCompl (G.induce Aᶜ) S₂ := by
            have := numComponentsCompl_union_compl (G := G) (A := Aᶜ) S₂
            convert this using 2
            ext w; simp [S]
          have hle := hscat S
          rw [hcomp, hScard] at hle
          dsimp only [p₂, f2] at hp₂_pos ⊢
          omega
        obtain ⟨C₁, hC₁⟩ := ih (Fintype.card A) hcardA_lt (hP4.induce A) hp₁_pos
          (fun T => by have := hS₁max T (Finset.mem_univ T); dsimp only [p₁, f1] at this ⊢; omega) rfl
        obtain ⟨C₂, hC₂⟩ := ih (Fintype.card (Aᶜ : Set V)) hcardAc_lt (hP4.induce Aᶜ) hp₂_pos
          (fun T => by have := hS₂max T (Finset.mem_univ T); dsimp only [p₂, f2] at this ⊢; omega) rfl
        have mkCover : ∀ (C₁' : PathCover (G.induce A)) (C₂' : PathCover (G.induce Aᶜ))
            (P : List (List V)),
            (∀ l ∈ P, IsWalkList G l) →
            P.flatten.Perm (C₁'.paths.flatten.map Subtype.val ++ C₂'.paths.flatten.map Subtype.val) →
            P.length ≤ p → ∃ C : PathCover G, C.paths.length ≤ p := by
          intro C₁' C₂' P hval hperm hlen
          have hnd : (C₁'.paths.flatten.map Subtype.val ++ C₂'.paths.flatten.map Subtype.val).Nodup := by
            rw [List.nodup_append]
            refine ⟨C₁'.nodup.map Subtype.val_injective, C₂'.nodup.map Subtype.val_injective, ?_⟩
            intro x hx1 y hy2 hxy
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx1
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy2
            exact b.2 (hxy ▸ a.2)
          refine ⟨⟨P, hval, hperm.nodup_iff.mpr hnd, fun x => ?_⟩, hlen⟩
          rw [hperm.mem_iff, List.mem_append]
          by_cases hx : x ∈ A
          · exact Or.inl (List.mem_map.mpr ⟨⟨x, hx⟩, C₁'.cover ⟨x, hx⟩, rfl⟩)
          · exact Or.inr (List.mem_map.mpr ⟨⟨x, hx⟩, C₂'.cover ⟨x, hx⟩, rfl⟩)
        have mapPropsA : ∀ (C' : PathCover (G.induce A)),
            ∀ l ∈ C'.paths.map (List.map Subtype.val), IsWalkList G l ∧ ∀ x ∈ l, x ∈ A := by
          intro C' l hl
          obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
          exact ⟨(C'.valid l' hl').map_induce, fun x hx => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact a.2⟩
        have mapPropsAc : ∀ (C' : PathCover (G.induce Aᶜ)),
            ∀ l ∈ C'.paths.map (List.map Subtype.val), IsWalkList G l ∧ ∀ x ∈ l, x ∉ A := by
          intro C' l hl
          obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
          exact ⟨(C'.valid l' hl').map_induce, fun x hx => by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.2⟩
        have hC₁_pos : 1 ≤ C₁.paths.length := by
          cases hps : C₁.paths with
          | nil =>
            obtain ⟨a⟩ := hAne
            have := C₁.cover a; simp [hps] at this
          | cons _ _ => simp
        have hC₂_pos : 1 ≤ C₂.paths.length := by
          cases hps : C₂.paths with
          | nil =>
            obtain ⟨b⟩ := hAcne
            have := C₂.cover b; simp [hps] at this
          | cons _ _ => simp
        by_cases hbig1 : C₁.paths.length > Fintype.card (Aᶜ : Set V) + 1
        · obtain ⟨C₂', hC₂'⟩ := C₂.refine_to C₂.length_le_card le_rfl
          let L₁ := C₁.paths.map (List.map Subtype.val)
          let L₂ := C₂'.paths.map (List.map Subtype.val)
          let k := Fintype.card (Aᶜ : Set V)
          let head1 := L₁.take (k + 1)
          let tail1 := L₁.drop (k + 1)
          have hhead_len : head1.length = L₂.length + 1 := by
            simp only [head1, L₁, L₂, List.length_take, List.length_map, hC₂', k]
            omega
          let merged := interleavePlusOne head1 L₂
          have hmerged_val : IsWalkList G merged :=
            interleavePlusOne_valid hjoin hhead_len
              (fun l hl => mapPropsA C₁ l (List.mem_of_mem_take hl))
              (fun l hl => mapPropsAc C₂' l hl)
          have hperm : (merged :: tail1).flatten.Perm
              (C₁.paths.flatten.map Subtype.val ++ C₂'.paths.flatten.map Subtype.val) := by
            have hL1_eq : L₁.flatten = head1.flatten ++ tail1.flatten := by
              rw [← List.flatten_append, List.take_append_drop]
            have hL1_map : L₁.flatten = C₁.paths.flatten.map Subtype.val := by
              simp [L₁, List.map_flatten]
            have hL2_map : L₂.flatten = C₂'.paths.flatten.map Subtype.val := by
              simp [L₂, List.map_flatten]
            rw [List.flatten_cons, ← hL1_map, ← hL2_map, hL1_eq]
            have ha := List.Perm.append_right tail1.flatten (interleavePlusOne_perm hhead_len)
            have hb : ((head1.flatten ++ L₂.flatten) ++ tail1.flatten).Perm
                ((head1.flatten ++ tail1.flatten) ++ L₂.flatten) := by
              rw [List.append_assoc, List.append_assoc]
              exact List.Perm.append_left head1.flatten List.perm_append_comm
            exact ha.trans hb
          apply mkCover C₁ C₂' (merged :: tail1)
          · intro l hl
            rcases List.mem_cons.mp hl with rfl | htl
            · exact hmerged_val
            · exact (mapPropsA C₁ l (List.mem_of_mem_drop htl)).1
          · exact hperm
          · simp only [List.length_cons, tail1, L₁, List.length_drop, List.length_map, k]
            omega
        · by_cases hbig2 : C₂.paths.length > Fintype.card A + 1
          · obtain ⟨C₁', hC₁'⟩ := C₁.refine_to C₁.length_le_card le_rfl
            let L₁ := C₁'.paths.map (List.map Subtype.val)
            let L₂ := C₂.paths.map (List.map Subtype.val)
            let k := Fintype.card A
            let head2 := L₂.take (k + 1)
            let tail2 := L₂.drop (k + 1)
            have hhead_len : head2.length = L₁.length + 1 := by
              simp only [head2, L₁, L₂, List.length_take, List.length_map, hC₁', k]
              omega
            let merged := interleavePlusOne head2 L₁
            have hmerged_val : IsWalkList G merged :=
              interleavePlusOne_valid (fun y hy x hx => (hjoin x hx y hy).symm) hhead_len
                (fun l hl => mapPropsAc C₂ l (List.mem_of_mem_take hl))
                (fun l hl => mapPropsA C₁' l hl)
            have hperm : (merged :: tail2).flatten.Perm
                (C₁'.paths.flatten.map Subtype.val ++ C₂.paths.flatten.map Subtype.val) := by
              have hL2_eq : L₂.flatten = head2.flatten ++ tail2.flatten := by
                rw [← List.flatten_append, List.take_append_drop]
              have hL1_map : L₁.flatten = C₁'.paths.flatten.map Subtype.val := by
                simp [L₁, List.map_flatten]
              have hL2_map : L₂.flatten = C₂.paths.flatten.map Subtype.val := by
                simp [L₂, List.map_flatten]
              rw [List.flatten_cons, ← hL1_map, ← hL2_map, hL2_eq]
              have ha := List.Perm.append_right tail2.flatten (interleavePlusOne_perm hhead_len)
              have hb : ((head2.flatten ++ L₁.flatten) ++ tail2.flatten).Perm
                  (L₁.flatten ++ (head2.flatten ++ tail2.flatten)) := by
                rw [← List.append_assoc]
                exact List.Perm.append_right tail2.flatten List.perm_append_comm
              exact ha.trans hb
            apply mkCover C₁' C₂ (merged :: tail2)
            · intro l hl
              rcases List.mem_cons.mp hl with rfl | htl
              · exact hmerged_val
              · exact (mapPropsAc C₂ l (List.mem_of_mem_drop htl)).1
            · exact hperm
            · simp only [List.length_cons, tail2, L₂, List.length_drop, List.length_map, k]
              omega
          · push Not at hbig1 hbig2
            by_cases hle : C₁.paths.length ≤ C₂.paths.length
            · by_cases heq : C₁.paths.length = C₂.paths.length
              · let L₁ := C₁.paths.map (List.map Subtype.val)
                let L₂ := C₂.paths.map (List.map Subtype.val)
                have hlen : L₁.length = L₂.length := by simp [L₁, L₂, heq]
                have hne : L₁ ≠ [] := by
                  intro h
                  have h0 : C₁.paths.length = 0 := by
                    have := congrArg List.length h
                    simpa [L₁] using this
                  omega
                have hval := (interleaveEq_valid hjoin hlen hne (mapPropsA C₁) (mapPropsAc C₂)).1
                have hperm : [interleaveEq L₁ L₂].flatten.Perm
                    (C₁.paths.flatten.map Subtype.val ++ C₂.paths.flatten.map Subtype.val) := by
                  simpa [L₁, L₂, List.map_flatten] using interleaveEq_perm hlen
                apply mkCover C₁ C₂ [interleaveEq L₁ L₂]
                · intro l hl; simp at hl; subst hl; exact hval
                · exact hperm
                · simpa using hp
              · obtain ⟨C₁', hC₁'⟩ := C₁.refine_to (target := C₂.paths.length - 1) (by omega) (by omega)
                let L₁ := C₁'.paths.map (List.map Subtype.val)
                let L₂ := C₂.paths.map (List.map Subtype.val)
                have hlen : L₂.length = L₁.length + 1 := by simp [L₁, L₂, hC₁']; omega
                have hval := interleavePlusOne_valid (fun y hy x hx => (hjoin x hx y hy).symm)
                  hlen (mapPropsAc C₂) (mapPropsA C₁')
                have hperm : [interleavePlusOne L₂ L₁].flatten.Perm
                    (C₁'.paths.flatten.map Subtype.val ++ C₂.paths.flatten.map Subtype.val) := by
                  have h := interleavePlusOne_perm hlen
                  simpa [L₁, L₂, List.map_flatten] using h.trans List.perm_append_comm
                apply mkCover C₁' C₂ [interleavePlusOne L₂ L₁]
                · intro l hl; simp at hl; subst hl; exact hval
                · exact hperm
                · simpa using hp
            · obtain ⟨C₂', hC₂'⟩ := C₂.refine_to (target := C₁.paths.length - 1) (by omega) (by omega)
              let L₁ := C₁.paths.map (List.map Subtype.val)
              let L₂ := C₂'.paths.map (List.map Subtype.val)
              have hlen : L₁.length = L₂.length + 1 := by simp [L₁, L₂, hC₂']; omega
              have hval := interleavePlusOne_valid hjoin hlen (mapPropsA C₁) (mapPropsAc C₂')
              have hperm : [interleavePlusOne L₁ L₂].flatten.Perm
                  (C₁.paths.flatten.map Subtype.val ++ C₂'.paths.flatten.map Subtype.val) := by
                simpa [L₁, L₂, List.map_flatten] using interleavePlusOne_perm hlen
              apply mkCover C₁ C₂' [interleavePlusOne L₁ L₂]
              · intro l hl; simp at hl; subst hl; exact hval
              · exact hperm
              · simpa using hp

/-- **Theorem 3b (Cograph Traceability from Scattering Bound):** Every nonempty finite `P₄`-free
graph satisfying the scattering bound `c(G - S) ≤ |S| + 1` for all `S` has a Hamiltonian path. -/
theorem hamiltonianPath_of_p4_free_of_scattering {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hP4 : IsP4Free G)
    (hscat : ∀ S : Finset V, numComponentsCompl G S ≤ S.card + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨C, hC⟩ := p4_free_exists_pathCover hP4 le_rfl hscat
  exact C.toHamiltonian hC

/-- **Theorem 3b (WOWII Conjecture 199 for All Cographs / `P₄`-Free Graphs, All `k ≥ 1`):**
Every finite simple connected `P₄`-free graph `G` on at least 2 vertices satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path. -/
theorem conjecture199_of_p4_free {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hP4 : IsP4Free G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamiltonianPath_of_p4_free_of_scattering hP4
    (GraphConjecture199Scattering.scattering_bound h hκ)

end WrittenOnTheWallII.GraphConjecture199Cographs
