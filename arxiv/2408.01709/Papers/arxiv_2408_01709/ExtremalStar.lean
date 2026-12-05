/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01709.Defs
public import Papers.arxiv_2408_01709.ExtremalGraphs
public import Papers.arxiv_2408_01709.TriangleBounds
public import Papers.arxiv_2408_01709.SpectralCounting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Extremal Star Structure for `arxiv-2408.01709`

Formalizes Section 5 (Lemma 5.3) and isomorphism bridges for the spectral extremal
characterization of `arxiv-2408.01709`:
- Structural predicates `IsStarOn`, `IsC4On`, and `IsMaxSpectralWithTriangles`;
- Graph isomorphism bridges `iso_starTuranGraph_of_isStarOn` and `iso_c4TuranGraph_of_isC4On`;
- Lemma 5.3 (`extremal_part_isStar_or_isC4`): in a spectrally extremal graph with `t(G) ≤ q⌊n/2⌋`
  and balanced complete-between bipartition `(A, B)`, the induced subgraph `G[A]` is either a star
  (plus isolated vertices) or a `C_4` (plus isolated vertices).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Structural Predicates -/

section Predicates

variable {V : Type*}

/-- Every edge of `G` with both endpoints in `A` is incident to a single center `c ∈ A`. -/
def IsStarOn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ c ∈ A, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → u = c ∨ v = c

/-- Definitional unfolding of `IsStarOn`. -/
theorem isStarOn_def (G : SimpleGraph V) (A : Finset V) :
    IsStarOn G A ↔ ∃ c ∈ A, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → u = c ∨ v = c := by
  rfl

/-- The induced subgraph `G[A]` consists of a single 4-cycle on four distinct vertices of `A`
together with isolated vertices. -/
def IsC4On (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ a b c d : V,
    a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    ∀ u ∈ A, ∀ v ∈ A,
      G.Adj u v ↔
        ((u = a ∨ u = c) ∧ (v = b ∨ v = d)) ∨ ((v = a ∨ v = c) ∧ (u = b ∨ u = d))

/-- Definitional unfolding of `IsC4On`. -/
theorem isC4On_def (G : SimpleGraph V) (A : Finset V) :
    IsC4On G A ↔
      ∃ a b c d : V,
        a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        ∀ u ∈ A, ∀ v ∈ A,
          G.Adj u v ↔
            ((u = a ∨ u = c) ∧ (v = b ∨ v = d)) ∨ ((v = a ∨ v = c) ∧ (u = b ∨ u = d)) := by
  rfl

/-- If `IsC4On G A`, then the induced subgraph `G[A]` has exactly `4` edges. -/
theorem IsC4On.card_edgeFinset_induce {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    (h : IsC4On G A) :
    (G.induce (A : Set V)).edgeFinset.card = 4 := by
  classical
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hadj⟩ := h
  let a' : {x // x ∈ (A : Set V)} := ⟨a, ha⟩
  let b' : {x // x ∈ (A : Set V)} := ⟨b, hb⟩
  let c' : {x // x ∈ (A : Set V)} := ⟨c, hc⟩
  let d' : {x // x ∈ (A : Set V)} := ⟨d, hd⟩
  have heq : (G.induce (A : Set V)).edgeFinset =
      {s(a', b'), s(a', d'), s(c', b'), s(c', d')} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk, Subtype.ext_iff, a', b', c', d']
      rw [hadj u.1 u.2 v.1 v.2]; tauto
  have hne : ∀ x y z w : {t // t ∈ (A : Set V)},
      (x.1 ≠ z.1 ∨ y.1 ≠ w.1) → (x.1 ≠ w.1 ∨ y.1 ≠ z.1) → s(x, y) ≠ s(z, w) := by
    intro x y z w h1 h2 h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.ext_iff] at h
    rcases h with ⟨hxz, hyw⟩ | ⟨hxw, hyz⟩
    · rcases h1 with h1 | h1 <;> [exact h1 hxz; exact h1 hyw]
    · rcases h2 with h2 | h2 <;> [exact h2 hxw; exact h2 hyz]
  have h1 : s(a', b') ∉ ({s(a', d'), s(c', b'), s(c', d')} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne a' b' a' d' (Or.inr hbd) (Or.inl had),
      hne a' b' c' b' (Or.inl hac) (Or.inl hab),
      hne a' b' c' d' (Or.inl hac) (Or.inl had)⟩
  have h2 : s(a', d') ∉ ({s(c', b'), s(c', d')} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne a' d' c' b' (Or.inl hac) (Or.inl hab),
      hne a' d' c' d' (Or.inl hac) (Or.inl had)⟩
  have h3 : s(c', b') ∉ ({s(c', d')} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact hne c' b' c' d' (Or.inr hbd) (Or.inl hcd)
  rw [heq, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- `G` maximizes the adjacency spectral radius among all simple graphs on `V` with at most
`q * ⌊|V| / 2⌋` triangles. -/
def IsMaxSpectralWithTriangles [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) : Prop :=
  G.triangleCount ≤ q * (Fintype.card V / 2) ∧
    ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.triangleCount ≤ q * (Fintype.card V / 2) →
        G'.adjSpectralRadius ≤ G.adjSpectralRadius

/-- Definitional unfolding of `IsMaxSpectralWithTriangles`. -/
theorem isMaxSpectralWithTriangles_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) :
    IsMaxSpectralWithTriangles G q ↔
      G.triangleCount ≤ q * (Fintype.card V / 2) ∧
        ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
          G'.triangleCount ≤ q * (Fintype.card V / 2) →
            G'.adjSpectralRadius ≤ G.adjSpectralRadius := by
  rfl

end Predicates

/-! ### 2. Private Utilities and Isomorphism Bridges -/

section IsomorphismBridges

variable {V : Type*}

private lemma all_adj_of_cutEdgeCount_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hcomp : G.cutEdgeCount A B = A.card * B.card) :
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  classical
  have hsum : ∑ u ∈ A, G.degreeIn B u = ∑ _u ∈ A, B.card := by
    rw [← G.cutEdgeCount_eq_sum_degreeIn_left, hcomp, Finset.sum_const, smul_eq_mul]
  have hdeg : ∀ u ∈ A, G.degreeIn B u = B.card := fun u hu ↦ by
    by_contra hne
    have hlt : G.degreeIn B u < B.card := lt_of_le_of_ne (G.degreeIn_le_card B u) hne
    have hsum_lt := Finset.sum_lt_sum (fun a _ ↦ G.degreeIn_le_card B a) ⟨u, hu, hlt⟩
    omega
  intro a ha b hb
  have hsub : G.neighborFinsetIn B a ⊆ B := fun w hw ↦ (G.mem_neighborFinsetIn.mp hw).1
  have heq : G.neighborFinsetIn B a = B :=
    Finset.eq_of_subset_of_card_le hsub (by rw [← SimpleGraph.degreeIn_def, hdeg a ha])
  exact (G.mem_neighborFinsetIn.mp (heq ▸ hb)).2

private lemma not_adj_of_card_edgeFinset_induce_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} (h0 : (G.induce (A : Set V)).edgeFinset.card = 0) :
    ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv huv ↦ by
  classical
  have hpos : 0 < (G.induce (A : Set V)).edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (G.induce (A : Set V)).mem_edgeFinset.mpr huv⟩
  omega

private def equivUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (e₁ : {x // x ∈ A₁} ≃ {y // y ∈ B₁}) (e₂ : {x // x ∈ A₂} ≃ {y // y ∈ B₂}) :
    {x // x ∈ A₁ ∪ A₂} ≃ {y // y ∈ B₁ ∪ B₂} where
  toFun x :=
    if hx : x.1 ∈ A₁ then ⟨(e₁ ⟨x.1, hx⟩).1, Finset.mem_union_left B₂ (e₁ ⟨x.1, hx⟩).2⟩
    else
      let hx2 : x.1 ∈ A₂ := (Finset.mem_union.mp x.2).resolve_left hx
      ⟨(e₂ ⟨x.1, hx2⟩).1, Finset.mem_union_right B₁ (e₂ ⟨x.1, hx2⟩).2⟩
  invFun y :=
    if hy : y.1 ∈ B₁ then ⟨(e₁.symm ⟨y.1, hy⟩).1, Finset.mem_union_left A₂ (e₁.symm ⟨y.1, hy⟩).2⟩
    else
      let hy2 : y.1 ∈ B₂ := (Finset.mem_union.mp y.2).resolve_left hy
      ⟨(e₂.symm ⟨y.1, hy2⟩).1, Finset.mem_union_right A₁ (e₂.symm ⟨y.1, hy2⟩).2⟩
  left_inv x := by
    by_cases hx : x.1 ∈ A₁
    · simp only [hx, ↓reduceDIte, (e₁ ⟨x.1, hx⟩).2]
      exact Subtype.ext (by change (e₁.symm (e₁ ⟨x.1, hx⟩)).1 = x.1; rw [e₁.symm_apply_apply])
    · have hx2 : x.1 ∈ A₂ := (Finset.mem_union.mp x.2).resolve_left hx
      have hnot : (e₂ ⟨x.1, hx2⟩).1 ∉ B₁ := Finset.disjoint_right.mp hB (e₂ ⟨x.1, hx2⟩).2
      simp only [hx, hnot, ↓reduceDIte]
      exact Subtype.ext (by change (e₂.symm (e₂ ⟨x.1, hx2⟩)).1 = x.1; rw [e₂.symm_apply_apply])
  right_inv y := by
    by_cases hy : y.1 ∈ B₁
    · simp only [hy, ↓reduceDIte, (e₁.symm ⟨y.1, hy⟩).2]
      exact Subtype.ext (by change (e₁ (e₁.symm ⟨y.1, hy⟩)).1 = y.1; rw [e₁.apply_symm_apply])
    · have hy2 : y.1 ∈ B₂ := (Finset.mem_union.mp y.2).resolve_left hy
      have hnot : (e₂.symm ⟨y.1, hy2⟩).1 ∉ A₁ := Finset.disjoint_right.mp hA (e₂.symm ⟨y.1, hy2⟩).2
      simp only [hy, hnot, ↓reduceDIte]
      exact Subtype.ext (by change (e₂ (e₂.symm ⟨y.1, hy2⟩)).1 = y.1; rw [e₂.apply_symm_apply])

private lemma equivUnion_apply_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (e₁ : {x // x ∈ A₁} ≃ {y // y ∈ B₁}) (e₂ : {x // x ∈ A₂} ≃ {y // y ∈ B₂})
    (x : {x // x ∈ A₁ ∪ A₂}) (hx : x.1 ∈ A₁) :
    (equivUnion hA hB e₁ e₂ x).1 = (e₁ ⟨x.1, hx⟩).1 := by
  simp [equivUnion, hx]

private lemma equivUnion_apply_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    (e₁ : {x // x ∈ A₁} ≃ {y // y ∈ B₁}) (e₂ : {x // x ∈ A₂} ≃ {y // y ∈ B₂})
    (x : {x // x ∈ A₁ ∪ A₂}) (hx : x.1 ∈ A₂) :
    (equivUnion hA hB e₁ e₂ x).1 = (e₂ ⟨x.1, hx⟩).1 := by
  have hnot : x.1 ∉ A₁ := Finset.disjoint_right.mp hA hx
  simp [equivUnion, hnot]

private def equivOfBipartition [Fintype V] [DecidableEq V] {S T : Finset V}
    (hST : IsBipartition S T) {n : ℕ}
    (eS : {x // x ∈ S} ≃ {y // y ∈ oddPart n})
    (eT : {x // x ∈ T} ≃ {y // y ∈ evenPart n}) :
    V ≃ Fin n :=
  let hFin := isBipartition_evenPart_oddPart n
  let eUnivV : V ≃ {x // x ∈ S ∪ T} :=
    ⟨fun v ↦ ⟨v, by rw [hST.2]; exact Finset.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eUnivFin : {y // y ∈ oddPart n ∪ evenPart n} ≃ Fin n :=
    ⟨Subtype.val, fun v ↦ ⟨v, by rw [Finset.union_comm, hFin.2]; exact Finset.mem_univ v⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  eUnivV.trans ((equivUnion hST.1 hFin.1.symm eS eT).trans eUnivFin)

private lemma equivOfBipartition_apply_left [Fintype V] [DecidableEq V] {S T : Finset V}
    (hST : IsBipartition S T) {n : ℕ}
    (eS : {x // x ∈ S} ≃ {y // y ∈ oddPart n})
    (eT : {x // x ∈ T} ≃ {y // y ∈ evenPart n})
    {v : V} (hv : v ∈ S) :
    equivOfBipartition hST eS eT v = (eS ⟨v, hv⟩).1 := by
  change (equivUnion hST.1 (isBipartition_evenPart_oddPart n).1.symm eS eT ⟨v, _⟩).1 = _
  exact equivUnion_apply_left _ _ _ _ _ hv

private lemma equivOfBipartition_apply_right [Fintype V] [DecidableEq V] {S T : Finset V}
    (hST : IsBipartition S T) {n : ℕ}
    (eS : {x // x ∈ S} ≃ {y // y ∈ oddPart n})
    (eT : {x // x ∈ T} ≃ {y // y ∈ evenPart n})
    {v : V} (hv : v ∈ T) :
    equivOfBipartition hST eS eT v = (eT ⟨v, hv⟩).1 := by
  change (equivUnion hST.1 (isBipartition_evenPart_oddPart n).1.symm eS eT ⟨v, _⟩).1 = _
  exact equivUnion_apply_right _ _ _ _ _ hv

private lemma card_neighborFinsetIn_eq_card_edgeFinset_induce_of_isStarOn
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {c : V} (hc : c ∈ T)
    (hstar : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → u = c ∨ v = c) :
    (G.neighborFinsetIn T c).card = (G.induce (T : Set V)).edgeFinset.card := by
  classical
  refine Finset.card_bij (fun w hw ↦ s(⟨c, hc⟩, ⟨w, (G.mem_neighborFinsetIn.mp hw).1⟩)) ?_ ?_ ?_
  · intro w hw
    exact (G.induce (T : Set V)).mem_edgeFinset.mpr (G.mem_neighborFinsetIn.mp hw).2
  · intro w₁ hw₁ w₂ hw₂ heq
    have h2 : c ≠ w₂ := G.ne_of_adj (G.mem_neighborFinsetIn.mp hw₂).2
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.ext_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨h, _⟩
    · rfl
    · exact absurd h h2
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u.1 v.1 := (G.induce (T : Set V)).mem_edgeFinset.mp he
      rcases hstar u.1 u.2 v.1 v.2 huv with rfl | rfl
      · exact ⟨v.1, G.mem_neighborFinsetIn.mpr ⟨v.2, huv⟩, rfl⟩
      · exact ⟨u.1, G.mem_neighborFinsetIn.mpr ⟨u.2, huv.symm⟩, Sym2.eq_swap⟩

/-- Isomorphism bridge for the star case: a graph complete between `S` (size `⌊n/2⌋`, empty) and
`T` (size `⌈n/2⌉`, `q` edges forming a star plus isolated vertices) is isomorphic to `T_{n,2,q}`. -/
theorem iso_starTuranGraph_of_isStarOn [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V} {q : ℕ}
    (hST : IsBipartition S T)
    (hScard : S.card = Fintype.card V / 2)
    (hTcard : T.card = (Fintype.card V + 1) / 2)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hS0 : (G.induce (S : Set V)).edgeFinset.card = 0)
    (hTq : (G.induce (T : Set V)).edgeFinset.card = q)
    (hstar : IsStarOn G T) :
    Nonempty (G ≃g starTuranGraph (Fintype.card V) q) := by
  set n : ℕ := Fintype.card V
  have hall := all_adj_of_cutEdgeCount_eq hcomp
  have hnoS := not_adj_of_card_edgeFinset_induce_zero hS0
  obtain ⟨c, hcT, hstar_c⟩ := hstar
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨c, hcT⟩
  have hn_pos : 0 < n := by omega
  let L : Finset V := G.neighborFinsetIn T c
  have hLcard : L.card = q := by
    rw [card_neighborFinsetIn_eq_card_edgeFinset_induce_of_isStarOn hcT hstar_c, hTq]
  have hcL : c ∉ L := fun h ↦ G.loopless.irrefl c (G.mem_neighborFinsetIn.mp h).2
  have hLT : L ⊆ T := fun w hw ↦ (G.mem_neighborFinsetIn.mp hw).1
  have hq_le : q + 1 ≤ (n + 1) / 2 := by
    have hcard_le := Finset.card_le_card (Finset.insert_subset hcT hLT)
    rw [Finset.card_insert_of_notMem hcL, hLcard, hTcard] at hcard_le; exact hcard_le
  let z0 : Fin n := ⟨0, hn_pos⟩
  let EL : Finset (Fin n) := (evenPart n).filter fun w ↦ 0 < w.1 ∧ w.1 ≤ 2 * q
  have hELcard : EL.card = q := by
    have hbij : EL.card = (Finset.range q).card := by
      refine Finset.card_bij (fun w _ ↦ w.1 / 2 - 1) ?_ ?_ ?_
      · intro w hw; simp only [EL, Finset.mem_filter, mem_evenPart] at hw
        simp only [Finset.mem_range]; omega
      · intro w₁ hw₁ w₂ hw₂ heq; simp only [EL, Finset.mem_filter, mem_evenPart] at hw₁ hw₂
        exact Fin.ext (by omega)
      · intro i hi; simp only [Finset.mem_range] at hi
        refine ⟨⟨2 * (i + 1), by omega⟩, ?_, by dsimp; omega⟩
        simp only [EL, Finset.mem_filter, mem_evenPart]; omega
    simpa using hbij
  have hz0_even : z0 ∈ evenPart n := by simp [z0]
  have hz0_EL : z0 ∉ EL := by simp [z0, EL]
  let RT : Finset V := T \ insert c L
  let RE : Finset (Fin n) := evenPart n \ insert z0 EL
  have hRT_card : RT.card = RE.card := by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset hcT hLT),
      Finset.card_sdiff_of_subset (Finset.insert_subset hz0_even (Finset.filter_subset _ _)),
      Finset.card_insert_of_notMem hcL, Finset.card_insert_of_notMem hz0_EL,
      hLcard, hELcard, hTcard, card_evenPart]
  have hdisj_cL : Disjoint ({c} : Finset V) L := Finset.disjoint_singleton_left.mpr hcL
  have hdisj_zEL : Disjoint ({z0} : Finset (Fin n)) EL := Finset.disjoint_singleton_left.mpr hz0_EL
  have hdisj_T : Disjoint ({c} ∪ L) RT := by
    rw [Finset.singleton_union]; exact Finset.disjoint_sdiff
  have hdisj_E : Disjoint ({z0} ∪ EL) RE := by
    rw [Finset.singleton_union]; exact Finset.disjoint_sdiff
  have hunion_T : ({c} ∪ L) ∪ RT = T := by
    rw [Finset.singleton_union]; exact Finset.union_sdiff_of_subset (Finset.insert_subset hcT hLT)
  have hunion_E : ({z0} ∪ EL) ∪ RE = evenPart n := by
    rw [Finset.singleton_union]
    exact Finset.union_sdiff_of_subset (Finset.insert_subset hz0_even (Finset.filter_subset _ _))
  let eC : {x // x ∈ ({c} : Finset V)} ≃ {y // y ∈ ({z0} : Finset (Fin n))} :=
    ⟨fun _ ↦ ⟨z0, Finset.mem_singleton_self z0⟩, fun _ ↦ ⟨c, Finset.mem_singleton_self c⟩,
      fun ⟨_, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm,
      fun ⟨_, hy⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hy).symm⟩
  let eL : {x // x ∈ L} ≃ {y // y ∈ EL} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hLcard, hELcard])
  let eR : {x // x ∈ RT} ≃ {y // y ∈ RE} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hRT_card])
  let eT0 := equivUnion hdisj_T hdisj_E (equivUnion hdisj_cL hdisj_zEL eC eL) eR
  let eT : {x // x ∈ T} ≃ {y // y ∈ evenPart n} :=
    (Equiv.subtypeEquivRight (fun _ ↦ by rw [hunion_T])).trans
      (eT0.trans (Equiv.subtypeEquivRight (fun _ ↦ by rw [hunion_E])))
  let eS : {x // x ∈ S} ≃ {y // y ∈ oddPart n} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hScard, card_oddPart])
  let e : V ≃ Fin n := equivOfBipartition hST eS eT
  have he_S : ∀ v ∈ S, (e v).1 % 2 = 1 := fun v hv ↦ by
    rw [equivOfBipartition_apply_left hST eS eT hv]; exact mem_oddPart.mp (eS ⟨v, hv⟩).2
  have he_T : ∀ v ∈ T, (e v).1 % 2 = 0 := fun v hv ↦ by
    rw [equivOfBipartition_apply_right hST eS eT hv]; exact mem_evenPart.mp (eT ⟨v, hv⟩).2
  have he_c : (e c).1 = 0 := by
    rw [equivOfBipartition_apply_right hST eS eT hcT]
    change (eT0 ⟨c, by rw [hunion_T]; exact hcT⟩).1.1 = 0
    have h1 : c ∈ ({c} ∪ L : Finset V) := Finset.mem_union_left _ (Finset.mem_singleton_self c)
    rw [equivUnion_apply_left hdisj_T hdisj_E _ _ _ h1,
      equivUnion_apply_left hdisj_cL hdisj_zEL _ _ _ (Finset.mem_singleton_self c)]; rfl
  have he_L : ∀ v ∈ L, ∃ i < q, (e v).1 = 2 * (i + 1) := fun v hv ↦ by
    rw [equivOfBipartition_apply_right hST eS eT (hLT hv)]
    change ∃ i < q, (eT0 ⟨v, by rw [hunion_T]; exact hLT hv⟩).1.1 = 2 * (i + 1)
    rw [equivUnion_apply_left hdisj_T hdisj_E _ _ _ (Finset.mem_union_right _ hv),
      equivUnion_apply_right hdisj_cL hdisj_zEL _ _ _ hv]
    dsimp only
    have hmem : (eL ⟨v, hv⟩).1 ∈ EL := (eL ⟨v, hv⟩).2
    simp only [EL, Finset.mem_filter, mem_evenPart] at hmem
    exact ⟨(eL ⟨v, hv⟩).1.1 / 2 - 1, by omega, by omega⟩
  have he_R : ∀ v ∈ RT, (e v).1 ≠ 0 ∧ ∀ i < q, (e v).1 ≠ 2 * (i + 1) := fun v hv ↦ by
    rw [equivOfBipartition_apply_right hST eS eT (Finset.mem_sdiff.mp hv).1]
    change (eT0 ⟨v, by rw [hunion_T]; exact (Finset.mem_sdiff.mp hv).1⟩).1.1 ≠ 0 ∧
      ∀ i < q, (eT0 ⟨v, by rw [hunion_T]; exact (Finset.mem_sdiff.mp hv).1⟩).1.1 ≠ 2 * (i + 1)
    rw [equivUnion_apply_right hdisj_T hdisj_E _ _ _ hv]
    dsimp only
    have hmem : (eR ⟨v, hv⟩).1 ∈ RE := (eR ⟨v, hv⟩).2
    simp only [RE, Finset.mem_sdiff, Finset.mem_insert, Fin.ext_iff, z0,
      EL, Finset.mem_filter, mem_evenPart] at hmem
    refine ⟨fun h0 ↦ hmem.2 (Or.inl h0), fun i hi h2 ↦ hmem.2 (Or.inr ⟨hmem.1, by omega, by omega⟩)⟩
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [starTuranGraph_adj]
  rcases hST.mem_or_mem u with huS | huT <;> rcases hST.mem_or_mem v with hvS | hvT
  · have hu1 := he_S u huS; have hv1 := he_S v hvS
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h (hnoS u huS v hvS)⟩
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · have hu1 := he_S u huS; have hv0 := he_T v hvT
    exact ⟨fun _ ↦ hall u huS v hvT, fun _ ↦ Or.inl (by omega)⟩
  · have hu0 := he_T u huT; have hv1 := he_S v hvS
    exact ⟨fun _ ↦ (hall v hvS u huT).symm, fun _ ↦ Or.inl (by omega)⟩
  · have hu0 := he_T u huT; have hv0 := he_T v hvT
    constructor
    · rintro (hpar | ⟨hu_z, i, hi, hv_i⟩ | ⟨hv_z, i, hi, hu_i⟩)
      · omega
      · have huc : u = c := e.injective (Fin.ext (by rw [hu_z, he_c]))
        have hvL : v ∈ L := by
          by_contra hv_notL
          have hvc : v ≠ c := fun h ↦ by rw [h, he_c] at hv_i; omega
          exact (he_R v (Finset.mem_sdiff.mpr ⟨hvT, by simp [hvc, hv_notL]⟩)).2 i hi hv_i
        rw [huc]; exact (G.mem_neighborFinsetIn.mp hvL).2
      · have hvc : v = c := e.injective (Fin.ext (by rw [hv_z, he_c]))
        have huL : u ∈ L := by
          by_contra hu_notL
          have huc : u ≠ c := fun h ↦ by rw [h, he_c] at hu_i; omega
          exact (he_R u (Finset.mem_sdiff.mpr ⟨huT, by simp [huc, hu_notL]⟩)).2 i hi hu_i
        rw [hvc]; exact (G.mem_neighborFinsetIn.mp huL).2.symm
    · intro huv
      rcases hstar_c u huT v hvT huv with rfl | rfl
      · exact Or.inr (Or.inl ⟨he_c, he_L v (G.mem_neighborFinsetIn.mpr ⟨hvT, huv⟩)⟩)
      · exact Or.inr (Or.inr ⟨he_c, he_L u (G.mem_neighborFinsetIn.mpr ⟨huT, huv.symm⟩)⟩)

/-- Isomorphism bridge for the `C_4` case: a graph complete between `S` (size `⌊n/2⌋`, empty) and
`T` (size `⌈n/2⌉`, induced `C_4` plus isolated vertices) is isomorphic to `c4TuranGraph n`. -/
theorem iso_c4TuranGraph_of_isC4On [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (hST : IsBipartition S T)
    (hScard : S.card = Fintype.card V / 2)
    (hTcard : T.card = (Fintype.card V + 1) / 2)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hS0 : (G.induce (S : Set V)).edgeFinset.card = 0)
    (hc4 : IsC4On G T) :
    Nonempty (G ≃g c4TuranGraph (Fintype.card V)) := by
  set n : ℕ := Fintype.card V
  have hall := all_adj_of_cutEdgeCount_eq hcomp
  have hnoS := not_adj_of_card_edgeFinset_induce_zero hS0
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hadj⟩ := hc4
  let Q : Finset V := {a, b, c, d}
  have hQT : Q ⊆ T := by
    intro x hx; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : Q.card = 4 := by simp [Q, hab, hac, had, hbc, hbd, hcd]
  have hn7 : 7 ≤ n := by
    have h4 : 4 ≤ (n + 1) / 2 := by rw [← hTcard, ← hQcard]; exact Finset.card_le_card hQT
    omega
  let z0 : Fin n := ⟨0, by omega⟩; let z2 : Fin n := ⟨2, by omega⟩
  let z4 : Fin n := ⟨4, by omega⟩; let z6 : Fin n := ⟨6, by omega⟩
  let Z : Finset (Fin n) := {z0, z2, z4, z6}
  have hZE : Z ⊆ evenPart n := by
    intro y hy; simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [z0, z2, z4, z6]
  have hZcard : Z.card = 4 := by simp [Z, z0, z2, z4, z6, Fin.ext_iff]
  let RT : Finset V := T \ Q
  let RE : Finset (Fin n) := evenPart n \ Z
  have hRT_card : RT.card = RE.card := by
    rw [Finset.card_sdiff_of_subset hQT, Finset.card_sdiff_of_subset hZE,
      hQcard, hZcard, hTcard, card_evenPart]
  let eQ : {x // x ∈ Q} ≃ {y // y ∈ Z} :=
    { toFun := fun x ↦
        if x.1 = a then ⟨z0, by simp [Z]⟩ else if x.1 = b then ⟨z2, by simp [Z]⟩
        else if x.1 = c then ⟨z4, by simp [Z]⟩ else ⟨z6, by simp [Z]⟩
      invFun := fun y ↦
        if y.1 = z0 then ⟨a, by simp [Q]⟩ else if y.1 = z2 then ⟨b, by simp [Q]⟩
        else if y.1 = z4 then ⟨c, by simp [Q]⟩ else ⟨d, by simp [Q]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
            z0, z2, z4, z6, Fin.ext_iff]
      right_inv := fun ⟨y, hy⟩ ↦ by
        simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;>
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
            z0, z2, z4, z6, Fin.ext_iff] }
  let eR : {x // x ∈ RT} ≃ {y // y ∈ RE} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hRT_card])
  have hunion_T : Q ∪ RT = T := Finset.union_sdiff_of_subset hQT
  have hunion_E : Z ∪ RE = evenPart n := Finset.union_sdiff_of_subset hZE
  let eT0 := equivUnion Finset.disjoint_sdiff Finset.disjoint_sdiff eQ eR
  let eT : {x // x ∈ T} ≃ {y // y ∈ evenPart n} :=
    (Equiv.subtypeEquivRight (fun _ ↦ by rw [hunion_T])).trans
      (eT0.trans (Equiv.subtypeEquivRight (fun _ ↦ by rw [hunion_E])))
  let eS : {x // x ∈ S} ≃ {y // y ∈ oddPart n} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hScard, card_oddPart])
  let e : V ≃ Fin n := equivOfBipartition hST eS eT
  have he_S : ∀ v ∈ S, (e v).1 % 2 = 1 := fun v hv ↦ by
    rw [equivOfBipartition_apply_left hST eS eT hv]; exact mem_oddPart.mp (eS ⟨v, hv⟩).2
  have he_T : ∀ v ∈ T, (e v).1 % 2 = 0 := fun v hv ↦ by
    rw [equivOfBipartition_apply_right hST eS eT hv]; exact mem_evenPart.mp (eT ⟨v, hv⟩).2
  have he_a : (e a).1 = 0 := by
    rw [equivOfBipartition_apply_right hST eS eT ha]
    change (eT0 ⟨a, by rw [hunion_T]; exact ha⟩).1.1 = 0
    rw [equivUnion_apply_left _ _ _ _ _ (by simp [Q])]; simp [eQ, z0]
  have he_b : (e b).1 = 2 := by
    rw [equivOfBipartition_apply_right hST eS eT hb]
    change (eT0 ⟨b, by rw [hunion_T]; exact hb⟩).1.1 = 2
    rw [equivUnion_apply_left _ _ _ _ _ (by simp [Q])]; simp [eQ, z2, hab.symm]
  have he_c : (e c).1 = 4 := by
    rw [equivOfBipartition_apply_right hST eS eT hc]
    change (eT0 ⟨c, by rw [hunion_T]; exact hc⟩).1.1 = 4
    rw [equivUnion_apply_left _ _ _ _ _ (by simp [Q])]; simp [eQ, z4, hac.symm, hbc.symm]
  have he_d : (e d).1 = 6 := by
    rw [equivOfBipartition_apply_right hST eS eT hd]
    change (eT0 ⟨d, by rw [hunion_T]; exact hd⟩).1.1 = 6
    rw [equivUnion_apply_left _ _ _ _ _ (by simp [Q])]; simp [eQ, z6, had.symm, hbd.symm, hcd.symm]
  have he_eq_iff : ∀ u : V,
      ((e u).1 = 0 ↔ u = a) ∧ ((e u).1 = 2 ↔ u = b) ∧
      ((e u).1 = 4 ↔ u = c) ∧ ((e u).1 = 6 ↔ u = d) := fun u ↦
    ⟨⟨fun h ↦ e.injective (Fin.ext (by rw [h, he_a])), fun h ↦ by rw [h, he_a]⟩,
     ⟨fun h ↦ e.injective (Fin.ext (by rw [h, he_b])), fun h ↦ by rw [h, he_b]⟩,
     ⟨fun h ↦ e.injective (Fin.ext (by rw [h, he_c])), fun h ↦ by rw [h, he_c]⟩,
     ⟨fun h ↦ e.injective (Fin.ext (by rw [h, he_d])), fun h ↦ by rw [h, he_d]⟩⟩
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [c4TuranGraph_adj]
  rcases hST.mem_or_mem u with huS | huT <;> rcases hST.mem_or_mem v with hvS | hvT
  · have hu1 := he_S u huS; have hv1 := he_S v hvS
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h (hnoS u huS v hvS)⟩
    rcases h with h | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · have hu1 := he_S u huS; have hv0 := he_T v hvT
    exact ⟨fun _ ↦ hall u huS v hvT, fun _ ↦ Or.inl (by omega)⟩
  · have hu0 := he_T u huT; have hv1 := he_S v hvS
    exact ⟨fun _ ↦ (hall v hvS u huT).symm, fun _ ↦ Or.inl (by omega)⟩
  · have hu0 := he_T u huT; have hv0 := he_T v hvT
    obtain ⟨hua, hub, huc, hud⟩ := he_eq_iff u
    obtain ⟨hva, hvb, hvc, hvd⟩ := he_eq_iff v
    rw [hadj u huT v hvT, hua, hub, huc, hud, hva, hvb, hvc, hvd]
    have hpar : ¬ ((e u).1 % 2 ≠ (e v).1 % 2) := by omega
    simp [hpar]

end IsomorphismBridges

/-! ### 3. Lemma 5.3: Star or `C_4` Structure of Each Part -/

section LemmaStar

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sq_bound_of_le_sqrt_div_eleven' {n q : ℕ}
    (hqn : (q : ℝ) ≤ Real.sqrt (n : ℝ) / 11) :
    121 * q ^ 2 ≤ n := by
  have h1 : 11 * (q : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
  have h2 : (11 * (q : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
  have h3 : ((121 * q ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact_mod_cast h3

private lemma connected_of_completeBetween {G : SimpleGraph V} {A B : Finset V}
    (hAB : IsBipartition A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : G.Connected := by
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨b₀, hb₀⟩ := hBne
  have : Nonempty V := ⟨a₀⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases hAB.mem_or_mem u with huA | huB <;> rcases hAB.mem_or_mem v with hvA | hvB
  · exact (hall u huA b₀ hb₀).reachable.trans (hall v hvA b₀ hb₀).symm.reachable
  · exact (hall u huA v hvB).reachable
  · exact (hall v hvA u huB).symm.reachable
  · exact (hall a₀ ha₀ u huB).symm.reachable.trans (hall a₀ ha₀ v hvB).reachable

omit [Fintype V] [DecidableEq V] in
private lemma not_triangle_in_induce {G : SimpleGraph V} {A : Finset V}
    (htf : (G.induce (A : Set V)).CliqueFree 3)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  refine htf {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} ⟨?_, ?_⟩
  · intro p hp r hr hpr
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hr
    rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      first | exact absurd rfl hpr | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm
  · rw [Finset.card_insert_of_notMem
        (by simp [Subtype.ext_iff, G.ne_of_adj hab, G.ne_of_adj hac]),
      Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, G.ne_of_adj hbc]),
      Finset.card_singleton]

omit [Fintype V] in
private lemma induce_counts_eq_of_adj_iff {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {B : Finset V}
    (hiff : ∀ u ∈ B, ∀ v ∈ B, G'.Adj u v ↔ G.Adj u v) :
    (G'.induce (B : Set V)).edgeFinset.card = (G.induce (B : Set V)).edgeFinset.card ∧
      (G'.induce (B : Set V)).triangleCount = (G.induce (B : Set V)).triangleCount := by
  let iso : G'.induce (B : Set V) ≃g G.induce (B : Set V) :=
    ⟨Equiv.refl _, fun {u v} ↦ (hiff u.1 u.2 v.1 v.2).symm⟩
  refine ⟨?_, SimpleGraph.triangleCount_congr iso⟩
  refine Finset.card_bij (fun e _ ↦ e) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro e he; induction e using Sym2.ind with
    | _ u v =>
      exact (G.induce (B : Set V)).mem_edgeFinset.mpr
        ((hiff u.1 u.2 v.1 v.2).mp ((G'.induce (B : Set V)).mem_edgeFinset.mp he))
  · intro e he; induction e using Sym2.ind with
    | _ u v =>
      exact ⟨s(u, v), (G'.induce (B : Set V)).mem_edgeFinset.mpr
        ((hiff u.1 u.2 v.1 v.2).mpr ((G.induce (B : Set V)).mem_edgeFinset.mp he)), rfl⟩

private lemma adjSpectralRadius_pullback_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hmax : IsMaxSpectralWithTriangles G q)
    (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj]
    (htri : H.triangleCount ≤ q * (Fintype.card V / 2)) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let M : SimpleGraph V :=
    { Adj := fun u v ↦ H.Adj (e u) (e v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ H.loopless.irrefl (e u) h⟩ }
  let iso : M ≃g H := ⟨e, Iff.rfl⟩
  rw [← SimpleGraph.Iso.adjSpectralRadius_eq iso]
  exact hmax.2 M (by rw [SimpleGraph.triangleCount_congr iso]; exact htri)

private lemma edgeRotate_single_contradiction {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hmax : IsMaxSpectralWithTriangles G q)
    {A B : Finset V} (hAB : IsBipartition A B)
    (hcomp : G.cutEdgeCount A B = A.card * B.card)
    (htfA : (G.induce (A : Set V)).CliqueFree 3)
    (htri : G.triangleCount = q * (Fintype.card V / 2))
    (hconn : G.Connected)
    {x : V → ℝ} (hx_nn : ∀ z, 0 ≤ x z) (hx_ne : x ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {vstar w u : V} (hvA : vstar ∈ A) (hwA : w ∈ A) (huA : u ∈ A)
    (hwu : G.Adj w u) (hnot : ¬ G.Adj vstar u) (huv : u ≠ vstar)
    (hxw : x w ≤ x vstar)
    (hnoTri : ∀ t ∈ A, G.Adj vstar t → t ≠ w → ¬ G.Adj u t) : False := by
  classical
  set G' : SimpleGraph V := edgeRotate G vstar w {u}
  have hlt : G.adjSpectralRadius < G'.adjSpectralRadius :=
    adjSpectralRadius_lt_of_edgeRotation G hconn (Finset.singleton_nonempty u)
      (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact ⟨hwu, hnot, huv⟩)
      hx_nn hx_ne heig hxw
  have hvB : vstar ∉ B := Finset.disjoint_left.mp hAB.1 hvA
  have hwB : w ∉ B := Finset.disjoint_left.mp hAB.1 hwA
  have huB : u ∉ B := Finset.disjoint_left.mp hAB.1 huA
  have hagree_out : ∀ p r : V, (p ∈ B ∨ r ∈ B) → (G'.Adj p r ↔ G.Adj p r) := by
    intro p r hpr
    simp only [G', edgeRotate_adj, Finset.mem_singleton]
    rcases hpr with hpB | hrB
    · simp [show p ≠ vstar from fun h ↦ hvB (h ▸ hpB),
        show p ≠ w from fun h ↦ hwB (h ▸ hpB), show p ≠ u from fun h ↦ huB (h ▸ hpB)]
    · simp [show r ≠ vstar from fun h ↦ hvB (h ▸ hrB),
        show r ≠ w from fun h ↦ hwB (h ▸ hrB), show r ≠ u from fun h ↦ huB (h ▸ hrB)]
  have hcomp' : G'.cutEdgeCount A B = A.card * B.card := by
    rw [← hcomp, G'.cutEdgeCount_eq_sum_degreeIn_left, G.cutEdgeCount_eq_sum_degreeIn_left]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [SimpleGraph.degreeIn_def]; congr 1; ext b
    simp only [SimpleGraph.mem_neighborFinsetIn]
    exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, (hagree_out a b (Or.inr hb)).mp h⟩,
      fun ⟨hb, h⟩ ↦ ⟨hb, (hagree_out a b (Or.inr hb)).mpr h⟩⟩
  have ⟨heB_eq, htB_eq⟩ :=
    induce_counts_eq_of_adj_iff (G := G) (G' := G') (B := B) fun p hp r _ ↦
      hagree_out p r (Or.inl hp)
  have heA_eq : (G'.induce (A : Set V)).edgeFinset.card =
      (G.induce (A : Set V)).edgeFinset.card := by
    let eDel : Sym2 (A : Set V) := s(⟨w, hwA⟩, ⟨u, huA⟩)
    let eAdd : Sym2 (A : Set V) := s(⟨vstar, hvA⟩, ⟨u, huA⟩)
    have hdel_mem : eDel ∈ (G.induce (A : Set V)).edgeFinset :=
      (G.induce (A : Set V)).mem_edgeFinset.mpr hwu
    have hadd_not : eAdd ∉ (G.induce (A : Set V)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]; exact hnot
    have hset : (G'.induce (A : Set V)).edgeFinset =
        insert eAdd ((G.induce (A : Set V)).edgeFinset.erase eDel) := by
      ext e; induction e using Sym2.ind with
      | _ p r =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
          G', edgeRotate_adj, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
          eAdd, eDel, ne_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Subtype.ext_iff]
        constructor
        · rintro (⟨hpr, hnot_del⟩ | (⟨hp, hr, _⟩ | ⟨hr, hp, _⟩))
          · exact Or.inr ⟨fun h ↦ hnot_del (h.imp id And.symm), hpr⟩
          · exact Or.inl (Or.inl ⟨hp, hr⟩)
          · exact Or.inl (Or.inr ⟨hp, hr⟩)
        · rintro ((⟨hp, hr⟩ | ⟨hp, hr⟩) | ⟨hne_del, hpr⟩)
          · exact Or.inr (Or.inl ⟨hp, hr, hr ▸ huv⟩)
          · exact Or.inr (Or.inr ⟨hr, hp, hp ▸ huv⟩)
          · exact Or.inl ⟨hpr, fun h ↦ hne_del (h.imp id And.symm)⟩
    rw [hset, Finset.card_insert_of_notMem (fun h ↦ hadd_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hdel_mem]
    have hpos : 1 ≤ (G.induce (A : Set V)).edgeFinset.card := Finset.card_pos.mpr ⟨eDel, hdel_mem⟩
    omega
  have htfA' : (G'.induce (A : Set V)).CliqueFree 3 := by
    intro s ⟨hcl, hcard⟩
    rw [Finset.card_eq_three] at hcard
    obtain ⟨p, r, t, hpr, hpt, hrt, rfl⟩ := hcard
    have h1 : G'.Adj p.1 r.1 := hcl (by simp) (by simp) hpr
    have h2 : G'.Adj p.1 t.1 := hcl (by simp) (by simp) hpt
    have h3 : G'.Adj r.1 t.1 := hcl (by simp) (by simp) hrt
    have hsub : ∀ x y : {z // z ∈ (A : Set V)}, G'.Adj x.1 y.1 →
        ¬ ((x.1 = vstar ∧ y.1 = u) ∨ (y.1 = vstar ∧ x.1 = u)) →
        G.Adj x.1 y.1 ∧ ¬ ((x.1 = w ∧ y.1 = u) ∨ (y.1 = w ∧ x.1 = u)) := by
      intro x y hxy hnot_n
      simp only [G', edgeRotate_adj, Finset.mem_singleton] at hxy
      rcases hxy with h | (⟨h1', h2', _⟩ | ⟨h1', h2', _⟩)
      · exact h
      · exact absurd (Or.inl ⟨h1', h2'⟩) hnot_n
      · exact absurd (Or.inr ⟨h1', h2'⟩) hnot_n
    have hcheck : ∀ a b c : {z // z ∈ (A : Set V)}, a ≠ b → a ≠ c → b ≠ c →
        G'.Adj a.1 c.1 → G'.Adj b.1 c.1 → a.1 = vstar → b.1 = u → False := by
      intro a b c _ hac hbc hac' hbc' ha_v hb_u
      have hc_ne_u : c.1 ≠ u := fun h ↦ hbc (Subtype.ext (hb_u.trans h.symm))
      have hc_ne_v : c.1 ≠ vstar := fun h ↦ hac (Subtype.ext (ha_v.trans h.symm))
      have hvc : G.Adj vstar c.1 := by
        have h := (hsub a c hac'
          (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact hc_ne_u h; exact hc_ne_v h])).1
        rwa [ha_v] at h
      have huc := hsub b c hbc' (by
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact huv (hb_u.symm.trans h)
        · exact hc_ne_v h)
      rw [hb_u] at huc
      exact hnoTri c.1 c.2 hvc (fun h ↦ huc.2 (Or.inr ⟨h, rfl⟩)) huc.1
    by_cases h1n : (p.1 = vstar ∧ r.1 = u) ∨ (r.1 = vstar ∧ p.1 = u)
    · rcases h1n with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · exact hcheck p r t hpr hpt hrt h2 h3 h1a h1b
      · exact hcheck r p t hpr.symm hrt hpt h3 h2 h1a h1b
    · by_cases h2n : (p.1 = vstar ∧ t.1 = u) ∨ (t.1 = vstar ∧ p.1 = u)
      · rcases h2n with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact hcheck p t r hpt hpr hrt.symm h1 h3.symm h2a h2b
        · exact hcheck t p r hpt.symm hrt.symm hpr h3.symm h1 h2a h2b
      · by_cases h3n : (r.1 = vstar ∧ t.1 = u) ∨ (t.1 = vstar ∧ r.1 = u)
        · rcases h3n with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩
          · exact hcheck r t p hrt hpr.symm hpt.symm h1.symm h2.symm h3a h3b
          · exact hcheck t r p hrt.symm hpt.symm hpr.symm h2.symm h1.symm h3a h3b
        · exact not_triangle_in_induce htfA p.2 r.2 t.2 (hsub p r h1 h1n).1
            (hsub p t h2 h2n).1 (hsub r t h3 h3n).1
  have htri_eq : G'.triangleCount = G.triangleCount := by
    rw [bipartition_triangleCount_eq_of_completeBetween G' hAB hcomp',
      bipartition_triangleCount_eq_of_completeBetween G hAB hcomp,
      heA_eq, heB_eq, htB_eq,
      (SimpleGraph.triangleCount_eq_zero_iff _).mpr htfA',
      (SimpleGraph.triangleCount_eq_zero_iff _).mpr htfA]
  have hle : G'.adjSpectralRadius ≤ G.adjSpectralRadius := hmax.2 G' (by rw [htri_eq, htri])
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma degreeIn_eq_card_edgeFinset_imp_isStarOn {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {vstar : V} (hvA : vstar ∈ A)
    (heq : G.degreeIn A vstar = (G.induce (A : Set V)).edgeFinset.card) :
    IsStarOn G A := by
  classical
  refine ⟨vstar, hvA, fun u hu v hv huv ↦ ?_⟩
  let H := G.induce (A : Set V)
  have hinc_eq : H.incidenceFinset ⟨vstar, hvA⟩ = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le (H.incidenceFinset_subset _)
      (by
        rw [SimpleGraph.card_incidenceFinset_eq_degree, ← G.degreeIn_eq_degree_induce hvA]
        exact heq.ge)
  have hmem : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ H.incidenceFinset ⟨vstar, hvA⟩ := by
    rw [hinc_eq]; exact H.mem_edgeFinset.mpr huv
  have hv_mem : (⟨vstar, hvA⟩ : {x // x ∈ (A : Set V)}) ∈ s(⟨u, hu⟩, ⟨v, hv⟩) :=
    (H.mem_incidenceFinset.mp hmem).2
  rw [Sym2.mem_iff] at hv_mem
  exact hv_mem.imp (fun h ↦ (congrArg Subtype.val h).symm) (fun h ↦ (congrArg Subtype.val h).symm)

private lemma case_deg_ge_three_arith {a b q : ℕ} {lam lam' xB xw0 xv yL xydot sumDegX : ℝ}
    (ha3 : 3 ≤ a) (hb1 : 1 ≤ b) (hab_q : a + b ≤ q) (hlam_ge60 : 60 * (q : ℝ) ^ 2 < lam)
    (hlam_pos : 0 < lam) (hlam'_le : lam' ≤ lam) (hxw0_pos : 0 < xw0) (hyL_pos : 0 < yL)
    (hxy_pos : 0 < xydot) (hlam_xw0 : lam * xw0 = xB)
    (hxv_ub : (lam - (a : ℝ)) * xv ≤ lam * xw0)
    (hstep1 : xB + (a : ℝ) * xw0 ≤ lam * xv)
    (hstep3 : sumDegX ≤ 2 * (b : ℝ) * xB + ((b : ℝ) ^ 2 + 3 * (b : ℝ)) * xv)
    (hmain : (b : ℝ) * yL * (lam * xv) +
        (b : ℝ) * yL * (((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * (lam * xw0)) -
        yL * sumDegX ≤ xydot * (lam' - lam) * lam) : False := by
  have ha3r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
  have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hab_qr : (a : ℝ) + (b : ℝ) ≤ (q : ℝ) := by exact_mod_cast hab_q
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hstep2 : xB + ((a : ℝ) + (b : ℝ) - 3 / 2) * xw0 ≤
      ((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * (lam * xw0) := by
    have hfrac : lam + ((a : ℝ) + (b : ℝ) - 3 / 2) ≤
        ((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * lam := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < lam + 1)]
      nlinarith only [hlam_ge60, hab_qr, hq_ge1]
    have hmul := mul_le_mul_of_nonneg_right hfrac hxw0_pos.le
    rw [← hlam_xw0]; linarith only [hmul]
  have hcomb : (b : ℝ) * yL * ((2 * (a : ℝ) + (b : ℝ) - 3 / 2) * xw0 - ((b : ℝ) + 3) * xv) ≤
      xydot * (lam' - lam) * lam := by
    have hbyL : 0 ≤ (b : ℝ) * yL := mul_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) hyL_pos.le
    have h1 := mul_le_mul_of_nonneg_left hstep1 hbyL
    have h2 := mul_le_mul_of_nonneg_left hstep2 hbyL
    have h3 := mul_le_mul_of_nonneg_left hstep3 hyL_pos.le
    linarith only [hmain, h1, h2, h3]
  have hstrict_inner : 0 < (2 * (a : ℝ) + (b : ℝ) - 3 / 2) * xw0 - ((b : ℝ) + 3) * xv := by
    have hlam_a_pos : 0 < lam - (a : ℝ) := by nlinarith only [hlam_ge60, hab_qr, hb1r, hq_ge1]
    have hcoeff : ((b : ℝ) + 3) * lam < (2 * (a : ℝ) + (b : ℝ) - 3 / 2) * (lam - (a : ℝ)) := by
      nlinarith only [ha3r, hb1r, hab_qr, hlam_ge60, hq_ge1]
    have hmul1 := mul_le_mul_of_nonneg_left hxv_ub (by linarith : (0 : ℝ) ≤ (b : ℝ) + 3)
    have hmul2 := mul_lt_mul_of_pos_right hcoeff hxw0_pos
    have hfac : 0 < (lam - (a : ℝ)) *
        ((2 * (a : ℝ) + (b : ℝ) - 3 / 2) * xw0 - ((b : ℝ) + 3) * xv) := by
      linarith only [hmul1, hmul2]
    exact pos_of_mul_pos_right hfac hlam_a_pos.le
  have hpos_rhs : 0 < xydot * (lam' - lam) * lam :=
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hyL_pos) hstrict_inner) hcomb
  have hle_rhs : xydot * (lam' - lam) * lam ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxy_pos.le (by linarith))
      hlam_pos.le
  linarith only [hpos_rhs, hle_rhs]

private lemma case_deg_ge_three_contradiction {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q)
    {A B : Finset V} (hAB : IsBipartition A B)
    (hAcard : Fintype.card V / 2 ≤ A.card) (hBcard : Fintype.card V / 2 ≤ B.card)
    (hcomp : G.cutEdgeCount A B = A.card * B.card)
    (hind : (G.induce (A : Set V)).edgeFinset.card +
      (G.induce (B : Set V)).edgeFinset.card = q)
    (htfA : (G.induce (A : Set V)).CliqueFree 3)
    (htri : G.triangleCount = q * (Fintype.card V / 2))
    (hlam_gt : (Fintype.card V : ℝ) / 2 < G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {vstar : V} (hvA : vstar ∈ A) (hvmax : ∀ u ∈ A, x u ≤ x vstar)
    (ha3 : 3 ≤ G.degreeIn A vstar)
    (hb1 : 1 ≤ (G.induce (A : Set V)).edgeFinset.card - G.degreeIn A vstar) : False := by
  classical
  set n : ℕ := Fintype.card V
  set eA : ℕ := (G.induce (A : Set V)).edgeFinset.card
  set a : ℕ := G.degreeIn A vstar
  set b : ℕ := eA - a
  set lam : ℝ := G.adjSpectralRadius
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven' hqn
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hall := all_adj_of_cutEdgeCount_eq hcomp
  have ha_le_eA : a ≤ eA := by
    dsimp only [a, eA]
    rw [G.degreeIn_eq_degree_induce hvA, ← SimpleGraph.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (SimpleGraph.incidenceFinset_subset _ _)
  have hab_eq : a + b = eA := by omega
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hAne : A.Nonempty := ⟨vstar, hvA⟩
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam_gt
  have hlam_ge60 : (60 : ℝ) * (q : ℝ) ^ 2 < lam := by
    have h1 : (121 : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn121
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    nlinarith only [h1, hq1r, hlam_gt]
  let A' : Finset V := A.erase vstar
  let H1' : SimpleGraph {z // z ∈ (A' : Set V)} := G.induce (A' : Set V)
  have hH1'_edges : H1'.edgeFinset.card = b := by
    have hsumA := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A
    have hsumA' := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A'
    have hdeg_rel : ∀ u ∈ A', G.degreeIn A u =
        G.degreeIn A' u + if G.Adj vstar u then 1 else 0 := fun u _ ↦ by
      simp only [SimpleGraph.degreeIn_def]
      by_cases hadj : G.Adj vstar u
      · have heq : G.neighborFinsetIn A u = insert vstar (G.neighborFinsetIn A' u) := by
          ext z
          simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_insert, A', Finset.mem_erase]
          exact ⟨fun ⟨hzA, huz⟩ ↦ if h : z = vstar then Or.inl h else Or.inr ⟨⟨h, hzA⟩, huz⟩,
            fun h ↦ h.elim (fun h ↦ h ▸ ⟨hvA, hadj.symm⟩) fun ⟨⟨_, hzA⟩, huz⟩ ↦ ⟨hzA, huz⟩⟩
        rw [heq, Finset.card_insert_of_notMem (fun hm ↦ (Finset.mem_erase.mp
          (G.mem_neighborFinsetIn.mp hm).1).1 rfl), ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
      · have heq : G.neighborFinsetIn A u = G.neighborFinsetIn A' u := by
          ext z; simp only [SimpleGraph.mem_neighborFinsetIn, A', Finset.mem_erase]
          exact ⟨fun ⟨hzA, huz⟩ ↦ ⟨⟨fun h ↦ hadj (h ▸ huz.symm), hzA⟩, huz⟩,
            fun ⟨⟨_, hzA⟩, huz⟩ ↦ ⟨hzA, huz⟩⟩
        rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hadj, add_zero]
    have hsum_ind : ∑ u ∈ A', (if G.Adj vstar u then 1 else 0) = a := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hf : A'.filter (fun u ↦ G.Adj vstar u) = G.neighborFinsetIn A vstar := by
        ext u; simp only [Finset.mem_filter, A', Finset.mem_erase, SimpleGraph.mem_neighborFinsetIn]
        exact ⟨fun ⟨⟨_, huA⟩, h⟩ ↦ ⟨huA, h⟩, fun ⟨huA, h⟩ ↦ ⟨⟨(G.ne_of_adj h).symm, huA⟩, h⟩⟩
      rw [hf, ← SimpleGraph.degreeIn_def]
    have htot : 2 * eA = 2 * a + 2 * H1'.edgeFinset.card := by
      calc 2 * eA = ∑ u ∈ A, G.degreeIn A u := hsumA.symm
        _ = a + ∑ u ∈ A', G.degreeIn A u :=
              (Finset.add_sum_erase A (fun u ↦ G.degreeIn A u) hvA).symm
        _ = a + ∑ u ∈ A', (G.degreeIn A' u + if G.Adj vstar u then 1 else 0) := by
              rw [Finset.sum_congr rfl hdeg_rel]
        _ = a + (∑ u ∈ A', G.degreeIn A' u + a) := by rw [Finset.sum_add_distrib, hsum_ind]
        _ = 2 * a + 2 * H1'.edgeFinset.card := by rw [hsumA']; ring
    omega
  -- Choose `W ⊆ A` of size `b` isolated in `G[A]`
  let U : Finset V := A.filter fun u ↦ 0 < G.degreeIn A u
  have hU_card : U.card ≤ 2 * eA := by
    calc U.card = ∑ _u ∈ U, 1 := by simp
      _ ≤ ∑ u ∈ U, G.degreeIn A u := Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u ∈ A, G.degreeIn A u := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * eA := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A
  have hdiff_card : (A \ U).card = A.card - U.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq (s := A \ U) (n := b) (by omega)
  have hWA : W ⊆ A := hW_sub.trans Finset.sdiff_subset
  have hW_deg0 : ∀ w ∈ W, G.degreeIn A w = 0 := fun w hw ↦ by
    have h := (Finset.mem_sdiff.mp (hW_sub hw)).2
    simp only [U, Finset.mem_filter, hWA hw, true_and, not_lt, Nat.le_zero] at h; exact h
  have hvstar_notW : vstar ∉ W := fun h ↦ by have := hW_deg0 vstar h; omega
  have hW_disj_Nv : Disjoint W (G.neighborFinsetIn A vstar) :=
    Finset.disjoint_left.mpr fun w hwW hwN ↦ by
      have hdeg := hW_deg0 w hwW
      have hpos : 0 < G.degreeIn A w := by
        rw [SimpleGraph.degreeIn_def]
        exact Finset.card_pos.mpr
          ⟨vstar, G.mem_neighborFinsetIn.mpr ⟨hvA, (G.mem_neighborFinsetIn.mp hwN).2.symm⟩⟩
      omega
  let L : Finset V := G.neighborFinsetIn A vstar ∪ W
  have hL_card : L.card = a + b := by
    rw [Finset.card_union_of_disjoint hW_disj_Nv.symm, ← SimpleGraph.degreeIn_def, hW_card]
  have hvstar_notL : vstar ∉ L := by
    simp only [L, Finset.mem_union, SimpleGraph.mem_neighborFinsetIn, not_or]
    exact ⟨fun h ↦ G.loopless.irrefl vstar h.2, hvstar_notW⟩
  have hLA : L ⊆ A := Finset.union_subset (fun w hw ↦ (G.mem_neighborFinsetIn.mp hw).1) hWA
  -- Construct star replacement `G'`
  let G' : SimpleGraph V :=
    { Adj := fun p r ↦
        ((p ∈ A ∧ r ∈ A) ∧ ((p = vstar ∧ r ∈ L) ∨ (r = vstar ∧ p ∈ L))) ∨
          (¬ (p ∈ A ∧ r ∈ A) ∧ G.Adj p r)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨⟨hp, hr⟩, h'⟩ ↦ Or.inl ⟨⟨hr, hp⟩, h'.symm⟩)
        fun ⟨hnot, hadj⟩ ↦ Or.inr ⟨fun ⟨hr, hp⟩ ↦ hnot ⟨hp, hr⟩, hadj.symm⟩⟩
      loopless := ⟨fun p h ↦ h.elim
        (fun ⟨_, h'⟩ ↦ h'.elim (fun ⟨hp, hL⟩ ↦ hvstar_notL (hp ▸ hL))
          fun ⟨hp, hL⟩ ↦ hvstar_notL (hp ▸ hL))
        fun ⟨_, hadj⟩ ↦ G.loopless.irrefl p hadj⟩ }
  have hG'_agree_out : ∀ p r : V, (p ∈ B ∨ r ∈ B) → (G'.Adj p r ↔ G.Adj p r) := fun p r hpr ↦ by
    have hnotA : ¬ (p ∈ A ∧ r ∈ A) := fun ⟨hpA, hrA⟩ ↦
      hpr.elim (Finset.disjoint_left.mp hAB.1 hpA) (Finset.disjoint_left.mp hAB.1 hrA)
    change (((p ∈ A ∧ r ∈ A) ∧ _) ∨ (¬ (p ∈ A ∧ r ∈ A) ∧ G.Adj p r)) ↔ G.Adj p r
    simp [hnotA]
  have hcomp' : G'.cutEdgeCount A B = A.card * B.card := by
    rw [← hcomp, G'.cutEdgeCount_eq_sum_degreeIn_left, G.cutEdgeCount_eq_sum_degreeIn_left]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [SimpleGraph.degreeIn_def]; congr 1; ext r
    simp only [SimpleGraph.mem_neighborFinsetIn]
    exact and_congr_right fun hr ↦ hG'_agree_out p r (Or.inr hr)
  obtain ⟨heB_eq, htB_eq⟩ :=
    induce_counts_eq_of_adj_iff (G := G) (G' := G') (B := B) fun p hp r _ ↦
      hG'_agree_out p r (Or.inl hp)
  have hG'_A_adj : ∀ p ∈ A, ∀ r ∈ A,
      G'.Adj p r ↔ (p = vstar ∧ r ∈ L) ∨ (r = vstar ∧ p ∈ L) := fun p hp r hr ↦ by
    change (((p ∈ A ∧ r ∈ A) ∧ _) ∨ (¬ (p ∈ A ∧ r ∈ A) ∧ G.Adj p r)) ↔ _
    simp [hp, hr]
  have hG'_nbIn_vstar : G'.neighborFinsetIn A vstar = L := by
    ext r; simp only [SimpleGraph.mem_neighborFinsetIn]
    exact ⟨fun ⟨hrA, hadj⟩ ↦ ((hG'_A_adj vstar hvA r hrA).mp hadj).elim And.right
        (fun ⟨h, hL⟩ ↦ absurd (h ▸ hL) hvstar_notL),
      fun hrL ↦ ⟨hLA hrL, (hG'_A_adj vstar hvA r (hLA hrL)).mpr (Or.inl ⟨rfl, hrL⟩)⟩⟩
  have hG'_eA : (G'.induce (A : Set V)).edgeFinset.card = eA := by
    have hstar' : ∀ p ∈ A, ∀ r ∈ A, G'.Adj p r → p = vstar ∨ r = vstar := fun p hp r hr h ↦
      ((hG'_A_adj p hp r hr).mp h).imp And.left And.left
    rw [← card_neighborFinsetIn_eq_card_edgeFinset_induce_of_isStarOn hvA hstar',
      hG'_nbIn_vstar, hL_card, hab_eq]
  have hG'_tfA : (G'.induce (A : Set V)).CliqueFree 3 := by
    intro s ⟨hcl, hcard⟩; rw [Finset.card_eq_three] at hcard
    obtain ⟨p, r, t, hpr, hpt, hrt, rfl⟩ := hcard
    have h1 := (hG'_A_adj p.1 p.2 r.1 r.2).mp (hcl (by simp) (by simp) hpr)
    have h2 := (hG'_A_adj p.1 p.2 t.1 t.2).mp (hcl (by simp) (by simp) hpt)
    have h3 := (hG'_A_adj r.1 r.2 t.1 t.2).mp (hcl (by simp) (by simp) hrt)
    rcases h1 with ⟨hpv, _⟩ | ⟨hrv, _⟩
    · exact h3.elim (fun ⟨hrv, _⟩ ↦ hpr (Subtype.ext (hpv.trans hrv.symm)))
        fun ⟨htv, _⟩ ↦ hpt (Subtype.ext (hpv.trans htv.symm))
    · exact h2.elim (fun ⟨hpv, _⟩ ↦ hpr (Subtype.ext (hpv.trans hrv.symm)))
        fun ⟨htv, _⟩ ↦ hrt (Subtype.ext (hrv.trans htv.symm))
  have htri' : G'.triangleCount = q * (n / 2) := by
    rw [← htri, bipartition_triangleCount_eq_of_completeBetween G' hAB hcomp',
      bipartition_triangleCount_eq_of_completeBetween G hAB hcomp,
      hG'_eA, heB_eq, htB_eq,
      (SimpleGraph.triangleCount_eq_zero_iff _).mpr hG'_tfA,
      (SimpleGraph.triangleCount_eq_zero_iff _).mpr htfA]
  set lam' : ℝ := G'.adjSpectralRadius
  have hlam'_le : lam' ≤ lam := hmax.2 G' htri'.le
  have hconn' : G'.Connected :=
    connected_of_completeBetween hAB hAne hBne (all_adj_of_cutEdgeCount_eq hcomp')
  have : Nonempty V := hconn'.nonempty
  obtain ⟨y, hy_nn, hy1, heig'⟩ := G'.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
  have hy_pos : ∀ z : V, 0 < y z := hconn'.pos_of_adjMatrix_mulVec_eq_smul hy_nn hy_ne heig'
  have hrow_x : ∀ z : V, lam * x z = ∑ w ∈ G.neighborFinset z, x w := fun z ↦ by
    have h := congrFun heig z
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; exact h.symm
  have hrow_y : ∀ z : V, lam' * y z = ∑ w ∈ G'.neighborFinset z, y w := fun z ↦ by
    have h := congrFun heig' z
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; exact h.symm
  have hG'_nbA : ∀ z ∈ A, G'.neighborFinset z = G'.neighborFinsetIn A z ∪ B := fun z hzA ↦ by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.mem_neighborFinsetIn]
    exact ⟨fun h ↦ (hAB.mem_or_mem w).imp (fun hwA ↦ ⟨hwA, h⟩) id,
      fun h ↦ h.elim And.right fun hwB ↦ (hG'_agree_out z w (Or.inr hwB)).mpr (hall z hzA w hwB)⟩
  have hG_nbA : ∀ z ∈ A, G.neighborFinset z = G.neighborFinsetIn A z ∪ B := fun z hzA ↦ by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, SimpleGraph.mem_neighborFinsetIn]
    exact ⟨fun h ↦ (hAB.mem_or_mem w).imp (fun hwA ↦ ⟨hwA, h⟩) id,
      fun h ↦ h.elim And.right fun hwB ↦ hall z hzA w hwB⟩
  set xB : ℝ := ∑ u ∈ B, x u
  set yB : ℝ := ∑ u ∈ B, y u
  have hxB_pos : 0 < xB := Finset.sum_pos (fun u _ ↦ hx_pos u) hBne
  have hyB_pos : 0 < yB := Finset.sum_pos (fun u _ ↦ hy_pos u) hBne
  set xw0 : ℝ := xB / lam
  have hxw0_pos : 0 < xw0 := div_pos hxB_pos hlam_pos
  have hlam_xw0 : lam * xw0 = xB := mul_div_cancel₀ xB hlam_pos.ne'
  have hx_W : ∀ w ∈ W, x w = xw0 := fun w hw ↦ by
    have hdeg0 : G.neighborFinsetIn A w = ∅ :=
      Finset.card_eq_zero.mp (by rw [← SimpleGraph.degreeIn_def]; exact hW_deg0 w hw)
    have h := hrow_x w
    rw [hG_nbA w (hWA hw), hdeg0, Finset.empty_union] at h
    exact mul_left_cancel₀ hlam_pos.ne' (by rw [h, hlam_xw0])
  have hlam'_pos : 0 < lam' := by
    have h := hrow_y vstar
    have hd : Disjoint (G'.neighborFinsetIn A vstar) B :=
      hAB.1.mono (fun w hw ↦ (G'.mem_neighborFinsetIn.mp hw).1) Subset.rfl
    rw [hG'_nbA vstar hvA, Finset.sum_union hd] at h
    have hnn : 0 ≤ ∑ w ∈ G'.neighborFinsetIn A vstar, y w :=
      Finset.sum_nonneg fun w _ ↦ (hy_pos w).le
    exact pos_of_mul_pos_left (by linarith only [h, hyB_pos, hnn]) (hy_pos vstar).le
  set yL : ℝ := (yB + y vstar) / lam'
  have hyL_pos : 0 < yL := div_pos (add_pos hyB_pos (hy_pos vstar)) hlam'_pos
  have hlam'_yL : lam' * yL = yB + y vstar := mul_div_cancel₀ _ hlam'_pos.ne'
  have hG'_nbIn_L : ∀ w ∈ L, G'.neighborFinsetIn A w = {vstar} := fun w hw ↦ by
    ext z; simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_singleton]
    exact ⟨fun ⟨hzA, hadj⟩ ↦ ((hG'_A_adj w (hLA hw) z hzA).mp hadj).elim
        (fun ⟨h, _⟩ ↦ absurd (h ▸ hw) hvstar_notL) And.left,
      fun h ↦ h ▸ ⟨hvA, (hG'_A_adj w (hLA hw) vstar hvA).mpr (Or.inr ⟨rfl, hw⟩)⟩⟩
  have hG'_nbIn_other : ∀ z ∈ A', z ∉ L → G'.neighborFinsetIn A z = ∅ := fun z hz hzL ↦ by
    ext w; simp only [SimpleGraph.mem_neighborFinsetIn, Finset.notMem_empty, iff_false, not_and]
    intro hwA hadj
    exact ((hG'_A_adj z (Finset.mem_of_mem_erase hz) w hwA).mp hadj).elim
      (fun ⟨h, _⟩ ↦ (Finset.mem_erase.mp hz).1 h) (fun ⟨_, h⟩ ↦ hzL h)
  have hy_L : ∀ w ∈ L, y w = yL := fun w hw ↦ by
    have hd : Disjoint (G'.neighborFinsetIn A w) B :=
      hAB.1.mono (fun z hz ↦ (G'.mem_neighborFinsetIn.mp hz).1) Subset.rfl
    have h := hrow_y w
    rw [hG'_nbA w (hLA hw), Finset.sum_union hd, hG'_nbIn_L w hw, Finset.sum_singleton] at h
    exact mul_left_cancel₀ hlam'_pos.ne' (by linarith only [h, hlam'_yL])
  have hy_le_yL : ∀ z ∈ A', y z ≤ yL := fun z hz ↦ by
    by_cases hzL : z ∈ L
    · exact (hy_L z hzL).le
    · have h := hrow_y z
      rw [hG'_nbA z (Finset.mem_of_mem_erase hz), hG'_nbIn_other z hz hzL, Finset.empty_union] at h
      exact (lt_of_mul_lt_mul_left (by linarith only [h, hlam'_yL, hy_pos vstar]) hlam'_pos.le).le
  have hy_vstar_ge : ((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * yL ≤ y vstar := by
    have hd : Disjoint (G'.neighborFinsetIn A vstar) B :=
      hAB.1.mono (fun w hw ↦ (G'.mem_neighborFinsetIn.mp hw).1) Subset.rfl
    have h := hrow_y vstar
    rw [hG'_nbA vstar hvA, Finset.sum_union hd, hG'_nbIn_vstar] at h
    have hsumL : ∑ w ∈ L, y w = ((a : ℝ) + (b : ℝ)) * yL := by
      rw [Finset.sum_congr rfl hy_L, Finset.sum_const, nsmul_eq_mul, hL_card]; push_cast; rfl
    have heq_y : (lam' + 1) * y vstar = (lam' + ((a : ℝ) + (b : ℝ))) * yL := by
      linarith only [h, hsumL, hlam'_yL]
    have hab1 : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
      have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      linarith only [this, Nat.cast_nonneg (α := ℝ) b]
    have hfrac : (lam + ((a : ℝ) + (b : ℝ))) / (lam + 1) ≤
        (lam' + ((a : ℝ) + (b : ℝ))) / (lam' + 1) := by
      rw [div_le_div_iff₀ (by linarith only [hlam_pos]) (by linarith only [hlam'_pos])]
      nlinarith only [hlam'_le, hab1]
    have hmul := mul_le_mul_of_nonneg_right hfrac hyL_pos.le
    have hy_eq : y vstar = ((lam' + ((a : ℝ) + (b : ℝ))) / (lam' + 1)) * yL := by
      have hpos : (0 : ℝ) < lam' + 1 := by linarith only [hlam'_pos]
      field_simp [hpos.ne']; linarith only [heq_y]
    linarith only [hmul, hy_eq]
  -- Double-eigenvector identity
  have hdouble : (x ⬝ᵥ y) * (lam' - lam) =
      (b : ℝ) * yL * x vstar + (b : ℝ) * xw0 * y vstar -
        ∑ u ∈ A', x u * ∑ w ∈ G.neighborFinsetIn A' u, y w := by
    have h1 : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) = lam' * (x ⬝ᵥ y) := by
      rw [heig', dotProduct_smul, smul_eq_mul]
    have h2 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = lam * (x ⬝ᵥ y) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (G.isSymm_adjMatrix (α := ℝ)).eq, heig, smul_dotProduct, smul_eq_mul]
    have hdiff : (x ⬝ᵥ y) * (lam' - lam) =
        ∑ u : V, x u * (∑ w ∈ G'.neighborFinset u, y w - ∑ w ∈ G.neighborFinset u, y w) := by
      have hsub : lam' * (x ⬝ᵥ y) - lam * (x ⬝ᵥ y) =
          x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by linarith only [h1, h2]
      rw [mul_sub, mul_comm (x ⬝ᵥ y) lam', mul_comm (x ⬝ᵥ y) lam, hsub]
      simp only [dotProduct, adjMatrix_mulVec_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hsplit : ∑ u : V,
        x u * (∑ w ∈ G'.neighborFinset u, y w - ∑ w ∈ G.neighborFinset u, y w) =
        ∑ u ∈ A, x u *
          (∑ w ∈ G'.neighborFinsetIn A u, y w - ∑ w ∈ G.neighborFinsetIn A u, y w) := by
      rw [← hAB.2, Finset.sum_union hAB.1]
      have hB0 : ∑ u ∈ B,
          x u * (∑ w ∈ G'.neighborFinset u, y w - ∑ w ∈ G.neighborFinset u, y w) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hN : G'.neighborFinset u = G.neighborFinset u := by
            ext w; simp only [SimpleGraph.mem_neighborFinset]; exact hG'_agree_out u w (Or.inl hu)
          rw [hN, sub_self, mul_zero]
      rw [hB0, add_zero]
      refine Finset.sum_congr rfl fun u huA ↦ ?_
      have hd1 : Disjoint (G'.neighborFinsetIn A u) B :=
        hAB.1.mono (fun w hw ↦ (G'.mem_neighborFinsetIn.mp hw).1) Subset.rfl
      have hd2 : Disjoint (G.neighborFinsetIn A u) B :=
        hAB.1.mono (fun w hw ↦ (G.mem_neighborFinsetIn.mp hw).1) Subset.rfl
      rw [hG'_nbA u huA, hG_nbA u huA, Finset.sum_union hd1, Finset.sum_union hd2]; ring
    rw [hdiff, hsplit, ← Finset.add_sum_erase A _ hvA]
    have hv_term : x vstar *
        (∑ w ∈ G'.neighborFinsetIn A vstar, y w - ∑ w ∈ G.neighborFinsetIn A vstar, y w) =
        (b : ℝ) * yL * x vstar := by
      rw [hG'_nbIn_vstar]
      change x vstar * (∑ w ∈ G.neighborFinsetIn A vstar ∪ W, y w -
        ∑ w ∈ G.neighborFinsetIn A vstar, y w) = _
      rw [Finset.sum_union hW_disj_Nv.symm, add_sub_cancel_left]
      have hsumW : ∑ w ∈ W, y w = (b : ℝ) * yL := by
        rw [Finset.sum_congr rfl fun w hw ↦ hy_L w (Finset.mem_union_right _ hw),
          Finset.sum_const, nsmul_eq_mul, hW_card]
      rw [hsumW]; ring
    have hA'_term : ∀ u ∈ A',
        x u * (∑ w ∈ G'.neighborFinsetIn A u, y w - ∑ w ∈ G.neighborFinsetIn A u, y w) =
        (if u ∈ W then x u * y vstar else 0) - x u * ∑ w ∈ G.neighborFinsetIn A' u, y w := by
      intro u hu
      have huA : u ∈ A := Finset.mem_of_mem_erase hu
      by_cases huW : u ∈ W
      · have hG0 : G.neighborFinsetIn A u = ∅ :=
          Finset.card_eq_zero.mp (by rw [← SimpleGraph.degreeIn_def]; exact hW_deg0 u huW)
        have hG0' : G.neighborFinsetIn A' u = ∅ :=
          Finset.subset_empty.mp fun w hw ↦ by
            rw [← hG0]; exact G.mem_neighborFinsetIn.mpr
              ⟨Finset.mem_of_mem_erase (G.mem_neighborFinsetIn.mp hw).1,
                (G.mem_neighborFinsetIn.mp hw).2⟩
        rw [hG'_nbIn_L u (Finset.mem_union_right _ huW), hG0, hG0', Finset.sum_singleton,
          Finset.sum_empty, ite_eq_left_iff.mpr fun h ↦ absurd huW h]; ring
      · by_cases huN : u ∈ G.neighborFinsetIn A vstar
        · have hadj : G.Adj vstar u := (G.mem_neighborFinsetIn.mp huN).2
          have hG_ins : G.neighborFinsetIn A u = insert vstar (G.neighborFinsetIn A' u) := by
            ext w
            simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_insert, A', Finset.mem_erase]
            exact ⟨fun ⟨hwA, huw⟩ ↦ if h : w = vstar then Or.inl h else Or.inr ⟨⟨h, hwA⟩, huw⟩,
              fun h ↦ h.elim (fun h ↦ h ▸ ⟨hvA, hadj.symm⟩) fun ⟨⟨_, hwA⟩, huw⟩ ↦ ⟨hwA, huw⟩⟩
          have hv_not : vstar ∉ G.neighborFinsetIn A' u := fun h ↦
            (Finset.mem_erase.mp (G.mem_neighborFinsetIn.mp h).1).1 rfl
          rw [hG'_nbIn_L u (Finset.mem_union_left _ huN), hG_ins, Finset.sum_singleton,
            Finset.sum_insert hv_not, ite_eq_right_iff.mpr fun h ↦ absurd h huW]; ring
        · have huL : u ∉ L := by simp [L, huN, huW]
          have hG_eq : G.neighborFinsetIn A u = G.neighborFinsetIn A' u := by
            ext w; simp only [SimpleGraph.mem_neighborFinsetIn, A', Finset.mem_erase]
            refine ⟨fun ⟨hwA, huw⟩ ↦
                ⟨⟨fun h ↦ huN (G.mem_neighborFinsetIn.mpr ⟨huA, h ▸ huw.symm⟩), hwA⟩, huw⟩,
              fun ⟨⟨_, hwA⟩, huw⟩ ↦ ⟨hwA, huw⟩⟩
          rw [hG'_nbIn_other u hu huL, hG_eq, Finset.sum_empty,
            ite_eq_right_iff.mpr fun h ↦ absurd h huW]; ring
    have hsum_W : ∑ u ∈ A', (if u ∈ W then x u * y vstar else 0) = (b : ℝ) * xw0 * y vstar := by
      rw [← Finset.sum_filter]
      have hf : A'.filter (fun u ↦ u ∈ W) = W := by
        ext u; simp only [Finset.mem_filter, A', Finset.mem_erase]
        exact ⟨And.right, fun huW ↦ ⟨⟨fun h ↦ hvstar_notW (h ▸ huW), hWA huW⟩, huW⟩⟩
      rw [hf, Finset.sum_congr rfl fun w hw ↦ by rw [hx_W w hw],
        Finset.sum_const, nsmul_eq_mul, hW_card]; ring
    rw [hv_term, Finset.sum_congr rfl hA'_term, Finset.sum_sub_distrib, hsum_W]; ring
  -- Steps 1, 3, and `hxv_ub`
  have hstep1 : xB + (a : ℝ) * xw0 ≤ lam * x vstar := by
    have hd : Disjoint (G.neighborFinsetIn A vstar) B :=
      hAB.1.mono (fun w hw ↦ (G.mem_neighborFinsetIn.mp hw).1) Subset.rfl
    have h := hrow_x vstar; rw [hG_nbA vstar hvA, Finset.sum_union hd] at h
    have hge : ∀ w ∈ G.neighborFinsetIn A vstar, xw0 ≤ x w := fun w hw ↦ by
      have hd' : Disjoint (G.neighborFinsetIn A w) B :=
        hAB.1.mono (fun z hz ↦ (G.mem_neighborFinsetIn.mp hz).1) Subset.rfl
      have hw_eq := hrow_x w
      rw [hG_nbA w (G.mem_neighborFinsetIn.mp hw).1, Finset.sum_union hd'] at hw_eq
      have hnn : 0 ≤ ∑ z ∈ G.neighborFinsetIn A w, x z := Finset.sum_nonneg fun z _ ↦ (hx_pos z).le
      exact le_of_mul_le_mul_left (by linarith only [hw_eq, hnn, hlam_xw0]) hlam_pos
    have hsum_ge : (a : ℝ) * xw0 ≤ ∑ w ∈ G.neighborFinsetIn A vstar, x w := by
      calc (a : ℝ) * xw0 = ∑ _w ∈ G.neighborFinsetIn A vstar, xw0 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degreeIn_def]
        _ ≤ ∑ w ∈ G.neighborFinsetIn A vstar, x w := Finset.sum_le_sum hge
    linarith only [h, hsum_ge]
  have hxv_ub : (lam - (a : ℝ)) * x vstar ≤ lam * xw0 := by
    have hd : Disjoint (G.neighborFinsetIn A vstar) B :=
      hAB.1.mono (fun w hw ↦ (G.mem_neighborFinsetIn.mp hw).1) Subset.rfl
    have h := hrow_x vstar; rw [hG_nbA vstar hvA, Finset.sum_union hd] at h
    have hsum_le : ∑ w ∈ G.neighborFinsetIn A vstar, x w ≤ (a : ℝ) * x vstar := by
      calc ∑ w ∈ G.neighborFinsetIn A vstar, x w
          ≤ ∑ _w ∈ G.neighborFinsetIn A vstar, x vstar :=
            Finset.sum_le_sum fun w hw ↦ hvmax w (G.mem_neighborFinsetIn.mp hw).1
        _ = (a : ℝ) * x vstar := by rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degreeIn_def]
    linarith only [h, hsum_le, hlam_xw0]
  have hstep3 : ∑ u ∈ A', (G.degreeIn A' u : ℝ) * (lam * x u) ≤
      2 * (b : ℝ) * xB + ((b : ℝ) ^ 2 + 3 * (b : ℝ)) * x vstar := by
    have hterm : ∀ u ∈ A', (G.degreeIn A' u : ℝ) * (lam * x u) ≤
        (G.degreeIn A' u : ℝ) * xB +
          ((G.degreeIn A' u : ℝ) ^ 2 + (G.degreeIn A' u : ℝ)) * x vstar := fun u hu ↦ by
      have hd : Disjoint (G.neighborFinsetIn A u) B :=
        hAB.1.mono (fun z hz ↦ (G.mem_neighborFinsetIn.mp hz).1) Subset.rfl
      have h := hrow_x u; rw [hG_nbA u (Finset.mem_of_mem_erase hu), Finset.sum_union hd] at h
      have hsub : G.neighborFinsetIn A u ⊆ insert vstar (G.neighborFinsetIn A' u) := fun w hw ↦ by
        simp only [SimpleGraph.mem_neighborFinsetIn, Finset.mem_insert, A',
          Finset.mem_erase] at hw ⊢
        exact if hwv : w = vstar then Or.inl hwv else Or.inr ⟨⟨hwv, hw.1⟩, hw.2⟩
      have hdeg_nat : G.degreeIn A u ≤ G.degreeIn A' u + 1 := by
        rw [SimpleGraph.degreeIn_def, SimpleGraph.degreeIn_def]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hdeg_le : (G.degreeIn A u : ℝ) ≤ (G.degreeIn A' u : ℝ) + 1 := by exact_mod_cast hdeg_nat
      have hsum_le : ∑ w ∈ G.neighborFinsetIn A u, x w ≤ ((G.degreeIn A' u : ℝ) + 1) * x vstar := by
        calc ∑ w ∈ G.neighborFinsetIn A u, x w
            ≤ ∑ _w ∈ G.neighborFinsetIn A u, x vstar :=
                Finset.sum_le_sum fun w hw ↦ hvmax w (G.mem_neighborFinsetIn.mp hw).1
          _ = (G.degreeIn A u : ℝ) * x vstar := by
                rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degreeIn_def]
          _ ≤ ((G.degreeIn A' u : ℝ) + 1) * x vstar :=
                mul_le_mul_of_nonneg_right hdeg_le (hx_pos vstar).le
      have hbound : lam * x u ≤ xB + ((G.degreeIn A' u : ℝ) + 1) * x vstar := by
        linarith only [h, hsum_le]
      have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) (G.degreeIn A' u))
      linarith only [hmul]
    have hsum_deg : ∑ u ∈ A', (G.degreeIn A' u : ℝ) = 2 * (b : ℝ) := by
      exact_mod_cast (by rw [G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce A', hH1'_edges] :
        ∑ u ∈ A', G.degreeIn A' u = 2 * b)
    have hsum_sq : ∑ u ∈ A', (G.degreeIn A' u : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 + (b : ℝ) := by
      have hnat_eq : ∑ u ∈ A', G.degreeIn A' u ^ 2 =
          ∑ u : {z // z ∈ (A' : Set V)}, H1'.degree u ^ 2 := by
        rw [← Finset.sum_coe_sort A' (fun u ↦ G.degreeIn A' u ^ 2)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [G.degreeIn_eq_degree_induce u.2]; rfl
      exact_mod_cast (by rw [hnat_eq, ← hH1'_edges]; exact sum_degree_sq_le H1' :
        ∑ u ∈ A', G.degreeIn A' u ^ 2 ≤ b ^ 2 + b)
    calc ∑ u ∈ A', (G.degreeIn A' u : ℝ) * (lam * x u)
        ≤ ∑ u ∈ A', ((G.degreeIn A' u : ℝ) * xB +
            ((G.degreeIn A' u : ℝ) ^ 2 + (G.degreeIn A' u : ℝ)) * x vstar) :=
          Finset.sum_le_sum hterm
      _ = (∑ u ∈ A', (G.degreeIn A' u : ℝ)) * xB +
            ((∑ u ∈ A', (G.degreeIn A' u : ℝ) ^ 2) +
              (∑ u ∈ A', (G.degreeIn A' u : ℝ))) * x vstar := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ 2 * (b : ℝ) * xB + ((b : ℝ) ^ 2 + 3 * (b : ℝ)) * x vstar := by
          rw [hsum_deg]
          have h1 := mul_le_mul_of_nonneg_right
            (show (∑ u ∈ A', (G.degreeIn A' u : ℝ) ^ 2) + 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 + 3 * (b : ℝ) by
              linarith only [hsum_sq]) (hx_pos vstar).le
          linarith only [h1]
  have hneg_term : ∑ u ∈ A', x u * ∑ w ∈ G.neighborFinsetIn A' u, y w ≤
      yL * ∑ u ∈ A', (G.degreeIn A' u : ℝ) * x u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hinner : ∑ w ∈ G.neighborFinsetIn A' u, y w ≤ (G.degreeIn A' u : ℝ) * yL := by
      calc ∑ w ∈ G.neighborFinsetIn A' u, y w
          ≤ ∑ _w ∈ G.neighborFinsetIn A' u, yL :=
            Finset.sum_le_sum fun w hw ↦ hy_le_yL w (G.mem_neighborFinsetIn.mp hw).1
        _ = (G.degreeIn A' u : ℝ) * yL := by
            rw [Finset.sum_const, nsmul_eq_mul, ← SimpleGraph.degreeIn_def]
    have hmul := mul_le_mul_of_nonneg_left hinner (hx_pos u).le
    linarith only [hmul]
  have hmain : (b : ℝ) * yL * (lam * x vstar) +
      (b : ℝ) * yL * (((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * (lam * xw0)) -
      yL * ∑ u ∈ A', (G.degreeIn A' u : ℝ) * (lam * x u) ≤ (x ⬝ᵥ y) * (lam' - lam) * lam := by
    have hlam_sum : lam * ∑ u ∈ A', (G.degreeIn A' u : ℝ) * x u =
        ∑ u ∈ A', (G.degreeIn A' u : ℝ) * (lam * x u) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    have hmul_y := mul_le_mul_of_nonneg_left hy_vstar_ge
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hxw0_pos.le)
    have hbase : (b : ℝ) * yL * x vstar +
        (b : ℝ) * xw0 * (((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * yL) -
        yL * ∑ u ∈ A', (G.degreeIn A' u : ℝ) * x u ≤ (x ⬝ᵥ y) * (lam' - lam) := by
      linarith only [hdouble, hneg_term, hmul_y]
    have hmul_lam := mul_le_mul_of_nonneg_right hbase hlam_pos.le
    have hrew : ((b : ℝ) * yL * x vstar +
        (b : ℝ) * xw0 * (((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * yL) -
        yL * ∑ u ∈ A', (G.degreeIn A' u : ℝ) * x u) * lam =
        (b : ℝ) * yL * (lam * x vstar) +
        (b : ℝ) * yL * (((lam + ((a : ℝ) + (b : ℝ))) / (lam + 1)) * (lam * xw0)) -
        yL * ∑ u ∈ A', (G.degreeIn A' u : ℝ) * (lam * x u) := by
      rw [← hlam_sum]; ring
    linarith only [hmul_lam, hrew]
  have hxy_pos : 0 < x ⬝ᵥ y :=
    Finset.sum_pos (fun z _ ↦ mul_pos (hx_pos z) (hy_pos z)) Finset.univ_nonempty
  exact case_deg_ge_three_arith ha3 hb1 (by omega) hlam_ge60 hlam_pos hlam'_le
    hxw0_pos hyL_pos hxy_pos hlam_xw0 hxv_ub hstep1 hstep3 hmain

/-- Lemma 5.3: in a spectrally extremal graph `G` with `t(G) = q⌊n/2⌋` and a balanced
complete-between bipartition `(A, B)` whose internal subgraphs are triangle-free with `q` total
edges, the induced subgraph `G[A]` is either a star (plus isolated vertices) or a `C_4` (plus
isolated vertices). -/
theorem extremal_part_isStar_or_isC4 (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q)
    {A B : Finset V} (hAB : IsBipartition A B)
    (hAcard : Fintype.card V / 2 ≤ A.card) (hBcard : Fintype.card V / 2 ≤ B.card)
    (hcomp : G.cutEdgeCount A B = A.card * B.card)
    (hind : (G.induce (A : Set V)).edgeFinset.card +
      (G.induce (B : Set V)).edgeFinset.card = q)
    (htfA : (G.induce (A : Set V)).CliqueFree 3)
    (_htfB : (G.induce (B : Set V)).CliqueFree 3)
    (htri : G.triangleCount = q * (Fintype.card V / 2)) :
    IsStarOn G A ∨ IsC4On G A := by
  classical
  set n : ℕ := Fintype.card V
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven' hqn
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have h4q : 4 * q ≤ n := by omega
  have h2q : 2 * q ≤ (n + 1) / 2 := by omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hall := all_adj_of_cutEdgeCount_eq hcomp
  have hconn : G.Connected := connected_of_completeBetween hAB hAne hBne hall
  have : Nonempty V := hconn.nonempty
  have hlam_ge_match := adjSpectralRadius_pullback_le hmax (matchingTuranGraph n q)
    (triangleCount_matchingTuranGraph h2q).le
  have hlam_gt : (n : ℝ) / 2 < G.adjSpectralRadius := by
    have hsqrt := (sqrt_lt_adjSpectralRadius_matchingTuranGraph hq1 h4q).trans_le hlam_ge_match
    have hsq : ((n ^ 2 / 4 : ℕ) : ℝ) + 2 * (q : ℝ) < G.adjSpectralRadius ^ 2 := by
      have h1 := mul_self_lt_mul_self (Real.sqrt_nonneg _) hsqrt
      rw [Real.mul_self_sqrt (by positivity)] at h1; nlinarith
    have hn2 : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3)
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hhalf_sq : ((n : ℝ) / 2) ^ 2 < G.adjSpectralRadius ^ 2 := by linarith
    nlinarith [G.adjSpectralRadius_nonneg]
  have hlam_pos : 0 < G.adjSpectralRadius := lt_of_le_of_lt (by positivity) hlam_gt
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hx_pos : ∀ z : V, 0 < x z := hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne heig
  obtain ⟨vstar, hvA, hvmax⟩ := Finset.exists_max_image A x hAne
  have hrot : ∀ {w u : V}, w ∈ A → u ∈ A → G.Adj w u → ¬ G.Adj vstar u → u ≠ vstar →
      (∀ t ∈ A, G.Adj vstar t → t ≠ w → ¬ G.Adj u t) → False :=
    fun {w u} hwA huA hwu hnot huv hnoTri ↦
      edgeRotate_single_contradiction hmax hAB hcomp htfA htri hconn hx_nn hx_ne heig
        hvA hwA huA hwu hnot huv (hvmax w hwA) hnoTri
  set a : ℕ := G.degreeIn A vstar
  by_cases ha0 : a = 0
  · left
    refine ⟨vstar, hvA, fun w hwA u huA hwu ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hno_v : ∀ t ∈ A, ¬ G.Adj vstar t := fun t ht hvt ↦ by
      have hpos : 0 < G.degreeIn A vstar := by
        rw [SimpleGraph.degreeIn_def]
        exact Finset.card_pos.mpr ⟨t, G.mem_neighborFinsetIn.mpr ⟨ht, hvt⟩⟩
      omega
    exact hrot hwA huA hwu (hno_v u huA) hnot.2 (fun t ht hvt _ _ ↦ hno_v t ht hvt)
  · by_cases ha1 : a = 1
    · left
      have ha1' : (G.neighborFinsetIn A vstar).card = 1 := by rwa [← G.degreeIn_def]
      obtain ⟨w₀, hNw0⟩ := Finset.card_eq_one.mp ha1'
      have hNv_iff : ∀ t : V, t ∈ A ∧ G.Adj vstar t ↔ t = w₀ := fun t ↦ by
        rw [← SimpleGraph.mem_neighborFinsetIn, hNw0, Finset.mem_singleton]
      have hw0A : w₀ ∈ A := ((hNv_iff w₀).mpr rfl).1
      refine ⟨vstar, hvA, fun w hwA u huA hwu ↦ ?_⟩
      by_contra hnot; push Not at hnot
      by_cases hww0 : w = w₀
      · subst hww0
        exact hrot hwA huA hwu (fun h ↦ (G.ne_of_adj hwu).symm ((hNv_iff u).mp ⟨huA, h⟩)) hnot.2
          (fun t ht hvt htw _ ↦ htw ((hNv_iff t).mp ⟨ht, hvt⟩))
      · by_cases huw0 : u = w₀
        · subst huw0
          exact hrot huA hwA hwu.symm (fun h ↦ G.ne_of_adj hwu ((hNv_iff w).mp ⟨hwA, h⟩)) hnot.1
            (fun t ht hvt htw _ ↦ htw ((hNv_iff t).mp ⟨ht, hvt⟩))
        · by_cases hw0u : G.Adj w₀ u
          · have hnot_w0w : ¬ G.Adj w₀ w := fun hw0w ↦
              not_triangle_in_induce htfA hw0A hwA huA hw0w hw0u hwu
            exact hrot huA hwA hwu.symm (fun h ↦ hww0 ((hNv_iff w).mp ⟨hwA, h⟩)) hnot.1
              fun t ht hvt _ hwt ↦ hnot_w0w (((hNv_iff t).mp ⟨ht, hvt⟩) ▸ hwt.symm)
          · exact hrot hwA huA hwu (fun h ↦ huw0 ((hNv_iff u).mp ⟨huA, h⟩)) hnot.2
              fun t ht hvt _ hut ↦ hw0u (((hNv_iff t).mp ⟨ht, hvt⟩) ▸ hut.symm)
    · by_cases ha2 : a = 2
      · have ha2' : (G.neighborFinsetIn A vstar).card = 2 := by rwa [← G.degreeIn_def]
        obtain ⟨w₁, w₂, hw12, hNw12⟩ := Finset.card_eq_two.mp ha2'
        have hNv_iff : ∀ t : V, t ∈ A ∧ G.Adj vstar t ↔ t = w₁ ∨ t = w₂ := fun t ↦ by
          rw [← SimpleGraph.mem_neighborFinsetIn, hNw12, Finset.mem_insert, Finset.mem_singleton]
        have hw1A : w₁ ∈ A := ((hNv_iff w₁).mpr (Or.inl rfl)).1
        have hw2A : w₂ ∈ A := ((hNv_iff w₂).mpr (Or.inr rfl)).1
        have hvw1 : G.Adj vstar w₁ := ((hNv_iff w₁).mpr (Or.inl rfl)).2
        have hvw2 : G.Adj vstar w₂ := ((hNv_iff w₂).mpr (Or.inr rfl)).2
        have hnot_w1w2 : ¬ G.Adj w₁ w₂ := fun h12 ↦
          not_triangle_in_induce htfA hvA hw1A hw2A hvw1 hvw2 h12
        have hcommon12 : ∀ y ∈ A, y ≠ vstar → G.Adj w₁ y → G.Adj w₂ y := fun y hyA hyv h1y ↦ by
          by_contra h2y
          have hnot_vy : ¬ G.Adj vstar y := fun h ↦
            ((hNv_iff y).mp ⟨hyA, h⟩).elim (fun e ↦ (G.ne_of_adj h1y).symm e)
              (fun e ↦ hnot_w1w2 (e ▸ h1y))
          exact hrot hw1A hyA h1y hnot_vy hyv fun t ht hvt htw1 hyt ↦
            ((hNv_iff t).mp ⟨ht, hvt⟩).elim htw1 (fun e ↦ h2y (e ▸ hyt.symm))
        have hcommon21 : ∀ y ∈ A, y ≠ vstar → G.Adj w₂ y → G.Adj w₁ y := fun y hyA hyv h2y ↦ by
          by_contra h1y
          have hnot_vy : ¬ G.Adj vstar y := fun h ↦
            ((hNv_iff y).mp ⟨hyA, h⟩).elim (fun e ↦ hnot_w1w2 (e ▸ h2y).symm)
              (fun e ↦ (G.ne_of_adj h2y).symm e)
          exact hrot hw2A hyA h2y hnot_vy hyv fun t ht hvt htw2 hyt ↦
            ((hNv_iff t).mp ⟨ht, hvt⟩).elim (fun e ↦ h1y (e ▸ hyt.symm)) htw2
        let D : Finset V := (G.neighborFinsetIn A w₁).erase vstar
        have hD_iff : ∀ y : V, y ∈ D ↔ y ∈ A ∧ y ≠ vstar ∧ G.Adj w₁ y := fun y ↦ by
          simp only [D, Finset.mem_erase, SimpleGraph.mem_neighborFinsetIn]; tauto
        have hD_adj2 : ∀ y ∈ D, G.Adj w₂ y := fun y hy ↦ by
          obtain ⟨hyA, hyv, h1y⟩ := (hD_iff y).mp hy; exact hcommon12 y hyA hyv h1y
        have hedge_hit : ∀ u ∈ A, ∀ z ∈ A, G.Adj u z →
            u = w₁ ∨ u = w₂ ∨ z = w₁ ∨ z = w₂ := fun u huA z hzA huz ↦ by
          by_contra hnot; push Not at hnot; obtain ⟨hu1, hu2, hz1, hz2⟩ := hnot
          have huv : u ≠ vstar := fun h ↦
            ((hNv_iff z).mp ⟨hzA, h ▸ huz⟩).elim hz1 hz2
          have hzv : z ≠ vstar := fun h ↦
            ((hNv_iff u).mp ⟨huA, h ▸ huz.symm⟩).elim hu1 hu2
          have hnot_vu : ¬ G.Adj vstar u := fun h ↦ ((hNv_iff u).mp ⟨huA, h⟩).elim hu1 hu2
          have hnot_vz : ¬ G.Adj vstar z := fun h ↦ ((hNv_iff z).mp ⟨hzA, h⟩).elim hz1 hz2
          by_cases huD : u ∈ D
          · have hzD : z ∉ D := fun hzD ↦
              not_triangle_in_induce htfA hw1A huA hzA
                ((hD_iff u).mp huD).2.2 ((hD_iff z).mp hzD).2.2 huz
            have hnot1z : ¬ G.Adj w₁ z := fun h ↦ hzD ((hD_iff z).mpr ⟨hzA, hzv, h⟩)
            have hnot2z : ¬ G.Adj w₂ z := fun h ↦ hnot1z (hcommon21 z hzA hzv h)
            exact hrot huA hzA huz hnot_vz hzv fun t ht hvt _ hzt ↦
              ((hNv_iff t).mp ⟨ht, hvt⟩).elim (fun e ↦ hnot1z (e ▸ hzt.symm))
                (fun e ↦ hnot2z (e ▸ hzt.symm))
          · have hnot1u : ¬ G.Adj w₁ u := fun h ↦ huD ((hD_iff u).mpr ⟨huA, huv, h⟩)
            have hnot2u : ¬ G.Adj w₂ u := fun h ↦ hnot1u (hcommon21 u huA huv h)
            exact hrot hzA huA huz.symm hnot_vu huv fun t ht hvt _ hut ↦
              ((hNv_iff t).mp ⟨ht, hvt⟩).elim (fun e ↦ hnot1u (e ▸ hut.symm))
                (fun e ↦ hnot2u (e ▸ hut.symm))
        have hD_le1 : D.card ≤ 1 := by
          by_contra hD2; push Not at hD2
          have hrow_x : ∀ z : V, G.adjSpectralRadius * x z = ∑ w ∈ G.neighborFinset z, x w :=
            fun z ↦ by
              have h := congrFun heig z
              rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h; exact h.symm
          have hx_D : ∀ y ∈ D, x y = x vstar := fun y hy ↦ by
            obtain ⟨hyA, _, h1y⟩ := (hD_iff y).mp hy; have h2y := hD_adj2 y hy
            have hsub : G.neighborFinset vstar ⊆ G.neighborFinset y := fun w hw ↦ by
              rw [SimpleGraph.mem_neighborFinset] at hw ⊢
              rcases hAB.mem_or_mem w with hwA | hwB
              · exact ((hNv_iff w).mp ⟨hwA, hw⟩).elim (fun e ↦ e ▸ h1y.symm) (fun e ↦ e ▸ h2y.symm)
              · exact hall y hyA w hwB
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ (hx_pos w).le
            exact le_antisymm (hvmax y hyA)
              (le_of_mul_le_mul_left (by rw [hrow_x vstar, hrow_x y]; exact hsum_le) hlam_pos)
          have hsub_w1 : B ∪ insert vstar D ⊆ G.neighborFinset w₁ := fun w hw ↦ by
            rw [SimpleGraph.mem_neighborFinset]
            rcases Finset.mem_union.mp hw with hwB | hwAD
            · exact hall w₁ hw1A w hwB
            · exact (Finset.mem_insert.mp hwAD).elim (fun e ↦ e ▸ hvw1.symm)
                fun hwD ↦ ((hD_iff w).mp hwD).2.2
          have hdisj_BD : Disjoint B (insert vstar D) := Finset.disjoint_right.mpr fun w hw hwB ↦
            (Finset.mem_insert.mp hw).elim (fun e ↦ Finset.disjoint_left.mp hAB.1 (e ▸ hvA) hwB)
              fun hwD ↦ Finset.disjoint_left.mp hAB.1 ((hD_iff w).mp hwD).1 hwB
          have hv_notD : vstar ∉ D := fun h ↦ ((hD_iff vstar).mp h).2.1 rfl
          have hw1_ge : (∑ u ∈ B, x u) + 3 * x vstar ≤ G.adjSpectralRadius * x w₁ := by
            rw [hrow_x w₁]
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_w1 fun w _ _ ↦ (hx_pos w).le
            rw [Finset.sum_union hdisj_BD, Finset.sum_insert hv_notD,
              Finset.sum_congr rfl hx_D, Finset.sum_const, nsmul_eq_mul] at h1
            have hD2r : (2 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD2
            nlinarith [hx_pos vstar]
          have hv_eq : G.adjSpectralRadius * x vstar ≤ (∑ u ∈ B, x u) + 2 * x vstar := by
            rw [hrow_x vstar]
            have hNv_eq : G.neighborFinset vstar = B ∪ {w₁, w₂} := by
              ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union,
                Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hvw ↦
                  (hAB.mem_or_mem w).elim (fun hwA ↦ Or.inr ((hNv_iff w).mp ⟨hwA, hvw⟩)) Or.inl,
                fun h ↦ h.elim (hall vstar hvA w) fun h' ↦ h'.elim (· ▸ hvw1) (· ▸ hvw2)⟩
            have hdisj_Bw : Disjoint B ({w₁, w₂} : Finset V) :=
              Finset.disjoint_right.mpr fun w hw hwB ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                exact hw.elim (fun e ↦ Finset.disjoint_left.mp hAB.1 (e ▸ hw1A) hwB)
                  fun e ↦ Finset.disjoint_left.mp hAB.1 (e ▸ hw2A) hwB
            rw [hNv_eq, Finset.sum_union hdisj_Bw, Finset.sum_pair hw12]
            linarith [hvmax w₁ hw1A, hvmax w₂ hw2A]
          have hle_x := mul_le_mul_of_nonneg_left (hvmax w₁ hw1A) hlam_pos.le
          linarith [hx_pos vstar]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD_le1 with hD0 | hD1
        · left
          refine ⟨vstar, hvA, fun u huA z hzA huz ↦ ?_⟩
          have hDe : ∀ y, y ∉ D := fun y hy ↦ by have := Finset.card_pos.mpr ⟨y, hy⟩; omega
          by_contra hnot; push Not at hnot
          rcases hedge_hit u huA z hzA huz with rfl | rfl | rfl | rfl
          · exact hDe z ((hD_iff z).mpr ⟨hzA, hnot.2, huz⟩)
          · exact hDe z ((hD_iff z).mpr ⟨hzA, hnot.2, hcommon21 z hzA hnot.2 huz⟩)
          · exact hDe u ((hD_iff u).mpr ⟨huA, hnot.1, huz.symm⟩)
          · exact hDe u ((hD_iff u).mpr ⟨huA, hnot.1, hcommon21 u huA hnot.1 huz.symm⟩)
        · right
          obtain ⟨y, hDy⟩ := Finset.card_eq_one.mp hD1
          have hyD : y ∈ D := by rw [hDy]; exact Finset.mem_singleton_self y
          obtain ⟨hyA, hyv, h1y⟩ := (hD_iff y).mp hyD; have h2y := hD_adj2 y hyD
          refine ⟨vstar, w₁, y, w₂, hvA, hw1A, hyA, hw2A, G.ne_of_adj hvw1, hyv.symm,
            G.ne_of_adj hvw2, G.ne_of_adj h1y, hw12, (G.ne_of_adj h2y).symm, fun u huA z hzA ↦ ?_⟩
          have hnbr1 : ∀ t ∈ A, G.Adj w₁ t → t = vstar ∨ t = y := fun t ht h1t ↦ by
            by_cases htv : t = vstar; · exact Or.inl htv
            · right; have htD : t ∈ D := (hD_iff t).mpr ⟨ht, htv, h1t⟩
              rw [hDy, Finset.mem_singleton] at htD; exact htD
          have hnbr2 : ∀ t ∈ A, G.Adj w₂ t → t = vstar ∨ t = y := fun t ht h2t ↦ by
            by_cases htv : t = vstar; · exact Or.inl htv
            · exact hnbr1 t ht (hcommon21 t ht htv h2t)
          constructor
          · intro huz
            rcases hedge_hit u huA z hzA huz with rfl | rfl | rfl | rfl
            · exact Or.inr ⟨hnbr1 z hzA huz, Or.inl rfl⟩
            · exact Or.inr ⟨hnbr2 z hzA huz, Or.inr rfl⟩
            · exact Or.inl ⟨hnbr1 u huA huz.symm, Or.inl rfl⟩
            · exact Or.inl ⟨hnbr2 u huA huz.symm, Or.inr rfl⟩
          · rintro (⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩) <;>
              first | exact hvw1 | exact hvw2 | exact h1y.symm | exact h2y.symm |
                exact hvw1.symm | exact hvw2.symm | exact h1y | exact h2y
      · have ha3 : 3 ≤ a := by omega
        by_cases hb0 : (G.induce (A : Set V)).edgeFinset.card - a = 0
        · left
          have ha_le : a ≤ (G.induce (A : Set V)).edgeFinset.card := by
            dsimp only [a]
            rw [G.degreeIn_eq_degree_induce hvA, ← SimpleGraph.card_incidenceFinset_eq_degree]
            exact Finset.card_le_card (SimpleGraph.incidenceFinset_subset _ _)
          exact degreeIn_eq_card_edgeFinset_imp_isStarOn hvA (by omega)
        · exact False.elim (case_deg_ge_three_contradiction hq1 hqn hmax hAB hAcard hBcard hcomp
            hind htfA htri hlam_gt hx_pos heig hvA hvmax ha3 (by omega))

end LemmaStar

end Papers.arxiv_2408_01709
