/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Xiangyu Ren, Suijie Wang,
   "Counting Flows of $b$-compatible Graphs", arXiv:2409.09634,
   https://arxiv.org/abs/2409.09634, DOI: https://doi.org/10.1016/j.aam.2025.102901. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09634.Defs

import PaperLib.Combinatorics.NowhereZeroFlow.Jaeger
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Small.Basic

/-!
# Counting Formula and Assigning Polynomials (Section 2)

Formalization of Section 2 and Theorems 1.1--1.3 of Fu, Ren, and Wang,
*Counting Flows of $b$-compatible Graphs* (`arXiv:2409.09634`):

* `subset_mobius_inversion`: finite subset Möbius inversion on `Finset ι`.
* `nowhereZeroFlowCountAt_eq_sum_isBCompatible` (**Theorem 1.1**, `Flow-Polnomial`):
  `F*(G, b; A) = ∑_{S ⊆ E(G), G - S b-compatible} (-1)^{|S|} |A|^{m(G - S)}`.
* `isBCompatibleSub_iff_of_inducedAssigning_eq`: invariance of `b`-compatibility of `G - S` under
  equality of induced `{0,1}`-assignings `\alpha_{G, b} = \alpha_{G, b'}`.
* `compatiblePoly`, `exists_assigning_polynomial` (**Theorem 1.2**, `Polynomial-Theorem`,
  Kochol 2022 Thm 1): existence and uniqueness of the assigning polynomial `F(G, \alpha; k)`, and
  exact degree `m(G)` when `F*(G, b; A) ≠ 0`.
* `isAssigningPoly_eq_sum_isBCompatible` and `assigningPoly_eq_sum_isBCompatible`
  (**Theorem 1.3**, `Assigningpolynomial-Express`): explicit `b`-compatible spanning-subgraph
  expansion of `F(G, \alpha; k)`.
-/

public section

namespace Papers.arxiv_2409_09634

open Finset Graph Set
open scoped Graph

universe u v w w'

/-! ### Subset Möbius Inversion and Edge-Deletion Compatibility Inheritance -/

section MobiusAndInheritance

/-- **Subset Möbius Inversion** (Section 2, Equation (2.1)): if
`g S = ∑_{S ⊆ X ⊆ u} f X` for all `S ⊆ u`, then
`f S = ∑_{S ⊆ X ⊆ u} (-1)^{|X| - |S|} g X` for all `S ⊆ u`. -/
theorem subset_mobius_inversion {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (f g : Finset ι → ℤ)
    (hg : ∀ S ⊆ u, g S = ∑ X ∈ u.powerset with S ⊆ X, f X) :
    ∀ S ⊆ u, f S =
      ∑ X ∈ u.powerset with S ⊆ X, (-1 : ℤ) ^ (X.card - S.card) * g X := by
  intro S hSu
  classical
  have h1 : (∑ X ∈ u.powerset with S ⊆ X, (-1 : ℤ) ^ (X.card - S.card) * g X) =
      ∑ X ∈ u.powerset, ∑ Y ∈ u.powerset,
        if S ⊆ X ∧ X ⊆ Y then (-1 : ℤ) ^ (X.card - S.card) * f Y else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    by_cases hSX : S ⊆ X
    · have hgX := hg X (Finset.mem_powerset.mp hX)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hSX h), hgX, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hXY : X ⊆ Y
      · simp [hSX, hXY]
      · simp [hXY]
    · have h0 : ∀ Y ∈ u.powerset,
          (if S ⊆ X ∧ X ⊆ Y then (-1 : ℤ) ^ (X.card - S.card) * f Y else 0) = 0 :=
        fun Y _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hSX
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSX), Finset.sum_congr rfl h0,
        Finset.sum_const_zero]
  rw [h1, Finset.sum_comm]
  have hinner : ∀ Y ∈ u.powerset,
      (∑ X ∈ u.powerset,
        if S ⊆ X ∧ X ⊆ Y then (-1 : ℤ) ^ (X.card - S.card) * f Y else 0) =
        if Y = S then f S else 0 := by
    intro Y hYu
    have hYu' : Y ⊆ u := Finset.mem_powerset.mp hYu
    by_cases hSY : S ⊆ Y
    · have hbij : (∑ X ∈ u.powerset,
          if S ⊆ X ∧ X ⊆ Y then (-1 : ℤ) ^ (X.card - S.card) * f Y else 0) =
          ∑ T ∈ (Y \ S).powerset, (-1 : ℤ) ^ T.card * f Y := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun T _ ↦ S ∪ T)
          (fun T hT ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset hSu
              ((Finset.mem_powerset.mp hT).trans (Finset.sdiff_subset.trans hYu'))),
             Finset.subset_union_left,
             Finset.union_subset hSY ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)⟩)
          (fun T₁ hT₁ T₂ hT₂ hEq ↦ by
            have hd₁ : Disjoint S T₁ :=
              disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT₁)
            have hd₂ : Disjoint S T₂ :=
              disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT₂)
            have := congrArg (· \ S) hEq
            simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂]
              using this)
          (fun X hX ↦ by
            obtain ⟨_, hSX, hXY⟩ := Finset.mem_filter.mp hX
            exact ⟨X \ S, Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff hXY (Finset.Subset.refl S)),
              Finset.union_sdiff_of_subset hSX⟩)
          fun T hT ↦ by
            have hd : Disjoint S T :=
              disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT)
            rw [Finset.card_union_of_disjoint hd, Nat.add_sub_cancel_left]).symm
      rw [hbij, ← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card]
      by_cases hYS : Y = S
      · subst hYS; simp
      · have hne : Y \ S ≠ ∅ :=
          fun h ↦ hYS (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hSY)
        simp [hne, hYS]
    · have hne : Y ≠ S := fun h ↦ hSY (h ▸ Finset.Subset.refl S)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact Finset.sum_eq_zero fun X _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hSY
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Finset.mem_powerset.mpr hSu]

private lemma isBCompatibleSub_anti_of_subset {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] {A : Type w} [AddCommMonoid A] {b : V(G) → A}
    {S₁ S₂ : Finset E(G)} (h₁₂ : S₁ ⊆ S₂) (h₂ : IsBCompatibleSub G b S₂) :
    IsBCompatibleSub G b S₁ := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite V(deleteEdgeFinset G S₁)
  let _ := Fintype.ofFinite V(deleteEdgeFinset G S₂); classical
  rw [isBCompatibleSub_def] at h₂ ⊢
  have hspan : deleteEdgeFinset G S₂ ≤s deleteEdgeFinset G S₁ :=
    ⟨deleteEdgeFinset_anti_right G h₁₂, by simp⟩
  exact h₂.of_isSpanningSubgraph hspan

end MobiusAndInheritance

/-! ### Theorem 1.1: Counting Formula (`Flow-Polnomial`) -/

section CountingFormula

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem boundary_restrictDeleteEdges_finset [Finite E(G)] {A : Type w} [AddCommGroup A]
    (o : G.Orientation) (S : Finset E(G)) (f' : E(G.deleteEdges (toEdgeSet G S)) → A)
    (v : V(G)) :
    let f : E(G) → A := fun e ↦ by
      classical exact if h : e.1 ∈ toEdgeSet G S then 0 else f' ⟨e.1, e.2, h⟩
    o.boundary f v = (o.restrictDeleteEdges (toEdgeSet G S)).boundary f' ⟨v.1, v.2⟩ := by
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(G.deleteEdges (toEdgeSet G S)); classical
  intro f
  have hsum_q (q : E(G) → V(G))
      (q' : E(G.deleteEdges (toEdgeSet G S)) → V(G.deleteEdges (toEdgeSet G S)))
      (hq : ∀ e : E(G.deleteEdges (toEdgeSet G S)), (q' e).1 = (q ⟨e.1, e.2.1⟩).1) :
      (∑ e : E(G) with q e = v, f e) =
        ∑ e : E(G.deleteEdges (toEdgeSet G S)) with q' e = ⟨v.1, v.2⟩, f' e := by
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit : (∑ e : E(G), if q e = v then f e else 0) =
        ∑ e : E(G) with e.1 ∉ toEdgeSet G S, if q e = v then f e else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e.1 ∈ toEdgeSet G S
      · have hfe : f e = 0 := by
          dsimp only [f]
          exact dite_eq_left_iff.mpr fun h ↦ absurd he h
        simp [hfe]
      · simp [he]
    rw [hsplit]
    refine Finset.sum_bij (fun (e : E(G)) he ↦ ⟨e.1, e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e _ ↦ ⟨⟨e.1, e.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩,
        Subtype.ext rfl⟩)
      fun e he ↦ ?_
    have heF : e.1 ∉ toEdgeSet G S := (Finset.mem_filter.mp he).2
    have hfe : f e = f' ⟨e.1, e.2, heF⟩ := by
      dsimp only [f]
      split_ifs
      rfl
    have hqe : q' ⟨e.1, e.2, heF⟩ = ⟨v.1, v.2⟩ ↔ q e = v := by
      rw [Subtype.ext_iff, Subtype.ext_iff, hq ⟨e.1, e.2, heF⟩]
    simp only [hfe, hqe]
  rw [o.boundary_eq_sum, (o.restrictDeleteEdges (toEdgeSet G S)).boundary_eq_sum,
    hsum_q o.head (o.restrictDeleteEdges (toEdgeSet G S)).head
      (fun e ↦ o.restrictDeleteEdges_head (toEdgeSet G S) e),
    hsum_q o.tail (o.restrictDeleteEdges (toEdgeSet G S)).tail
      (fun e ↦ o.restrictDeleteEdges_tail (toEdgeSet G S) e)]

private theorem flowCountAt_deleteEdgeFinset_eq_zeroOn [Finite E(G)] {A : Type w}
    [AddCommGroup A] (o : G.Orientation) (b : V(G) → A) (S : Finset E(G)) :
    Nat.card {f : E(G) → A // o.boundary f = b ∧ ∀ e ∈ S, f e = 0} =
      flowCountAt (deleteEdgeFinset G S) A
        (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) := by
  let G' := G.deleteEdges (toEdgeSet G S)
  let b' : V(G') → A := fun v ↦ b ⟨v.1, v.2⟩
  let o' := o.restrictDeleteEdges (toEdgeSet G S)
  have heq : flowCountAt (deleteEdgeFinset G S) A
      (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) =
      flowCountAtWith o' A b' := by
    have hcast : ∀ (H₁ H₂ : Graph α β) (hH : H₁ = H₂) [Finite E(H₁)] [Finite E(H₂)]
        (o₁ : H₁.Orientation) (o₂ : H₂.Orientation)
        (b₁ : V(H₁) → A) (b₂ : V(H₂) → A),
        (∀ v : V(H₁), b₁ v = b₂ ⟨v.1, hH ▸ v.2⟩) →
        flowCountAtWith o₁ A b₁ = flowCountAtWith o₂ A b₂ := by
      rintro H₁ _ rfl inst1 inst2 o₁ o₂ b₁ b₂ hb
      obtain rfl : inst1 = inst2 := Subsingleton.elim _ _
      have hb_eq : b₁ = b₂ := funext hb
      subst hb_eq
      exact flowCountAtWith_eq_of_orientation o₁ o₂ A b₁
    rw [← flowCountAtWith_eq (Orientation.ofEdgeEnds (deleteEdgeFinset G S)) A]
    exact hcast (deleteEdgeFinset G S) G' (deleteEdgeFinset_def G S)
      (Orientation.ofEdgeEnds (deleteEdgeFinset G S)) o' _ b' fun _ ↦ rfl
  rw [heq, flowCountAtWith_def]
  classical
  refine Nat.card_congr
    { toFun := fun f ↦
        ⟨fun e' ↦ f.1 ⟨e'.1, e'.2.1⟩, funext fun v ↦ by
          have hf_eq : f.1 = fun e ↦ if h : e.1 ∈ toEdgeSet G S then 0 else
              f.1 ⟨e.1, (⟨e.1, e.2, h⟩ : E(G')).2.1⟩ := funext fun e ↦ by
            split_ifs with h
            · exact f.2.2 e ((coe_mem_toEdgeSet_iff e).mp h)
            · rfl
          have hbound := boundary_restrictDeleteEdges_finset o S
            (fun e' : E(G') ↦ f.1 ⟨e'.1, e'.2.1⟩) ⟨v.1, v.2⟩
          dsimp only at hbound
          rw [← hf_eq, f.2.1] at hbound
          exact hbound.symm⟩
      invFun := fun g ↦
        ⟨fun e ↦ if h : e.1 ∈ toEdgeSet G S then 0 else g.1 ⟨e.1, e.2, h⟩,
          ⟨funext fun v ↦ by
            have hbound := boundary_restrictDeleteEdges_finset o S g.1 v
            dsimp only at hbound
            rw [hbound, g.2],
           fun e he ↦ dite_eq_left_iff.mpr fun h ↦ absurd ((coe_mem_toEdgeSet_iff e).mpr he) h⟩⟩
      left_inv := fun f ↦ Subtype.ext (funext fun e ↦ by
        dsimp only
        split_ifs with h
        · exact (f.2.2 e ((coe_mem_toEdgeSet_iff e).mp h)).symm
        · rfl)
      right_inv := fun g ↦ Subtype.ext (funext fun e ↦ by
        change (if h : e.1 ∈ toEdgeSet G S then 0 else g.1 ⟨e.1, e.2.1, h⟩) = g.1 e
        split_ifs with h
        · exact absurd h e.2.2
        · rfl) }

/-- **Theorem 1.1 (`Flow-Polnomial`)**: for any finite multigraph `G`, finite additive abelian
group `A`, and locally zero-sum function `b ∈ Z(G, A)`,
`F*(G, b; A) = ∑_{S ⊆ E(G), G - S b-compatible} (-1)^{|S|} |A|^{m(G - S)}`. -/
theorem nowhereZeroFlowCountAt_eq_sum_isBCompatible [Finite V(G)] [Finite E(G)]
    {A : Type w} [AddCommGroup A] [Fintype A] {b : V(G) → A}
    (hb : IsBCompatible G b) :
    (nowhereZeroFlowCountAt G A b : ℤ) =
      let _ := Fintype.ofFinite E(G)
      let _ := Classical.decPred (IsBCompatibleSub G b)
      ∑ S ∈ (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b),
        (-1 : ℤ) ^ S.card * (Fintype.card A : ℤ) ^ (deleteEdgeFinset G S).cyclomaticNumber := by
  let _ := Fintype.ofFinite E(G); classical
  let o := Orientation.ofEdgeEnds G
  let fExact (S : Finset E(G)) : ℤ :=
    (Nat.card {f : E(G) → A // o.boundary f = b ∧ ∀ e : E(G), f e = 0 ↔ e ∈ S} : ℤ)
  let gZero (S : Finset E(G)) : ℤ :=
    (Nat.card {f : E(G) → A // o.boundary f = b ∧ ∀ e ∈ S, f e = 0} : ℤ)
  have hg : ∀ S ⊆ (Finset.univ : Finset E(G)),
      gZero S = ∑ X ∈ (Finset.univ : Finset E(G)).powerset with S ⊆ X, fExact X := by
    intro S _
    let Φ : {f : E(G) → A // o.boundary f = b ∧ ∀ e ∈ S, f e = 0} →
        Σ X : {X : Finset E(G) // X ∈ (Finset.univ : Finset E(G)).powerset ∧ S ⊆ X},
          {f : E(G) → A // o.boundary f = b ∧ ∀ e : E(G), f e = 0 ↔ e ∈ X.1} := fun f ↦
      ⟨⟨Finset.univ.filter (fun e ↦ f.1 e = 0),
          Finset.mem_powerset.mpr (Finset.subset_univ _),
          fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2.2 e he⟩⟩,
        ⟨f.1, f.2.1, fun e ↦ by simp⟩⟩
    have hΦ_bij : Function.Bijective Φ := by
      constructor
      · intro f₁ f₂ h
        exact Subtype.ext (congrArg (fun p ↦ p.2.1) h)
      · rintro ⟨⟨X, _, hSX⟩, ⟨f, hfb, hfX⟩⟩
        refine ⟨⟨f, hfb, fun e he ↦ (hfX e).mpr (hSX he)⟩, ?_⟩
        have hXeq : Finset.univ.filter (fun e ↦ f e = 0) = X := by
          ext e; simp [hfX]
        ext <;> simp [Φ, hXeq]
    have hcard_eq := Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)
    rw [Nat.card_sigma] at hcard_eq
    simp only [gZero, fExact]
    rw [hcard_eq, Nat.cast_sum]
    exact Finset.sum_bij
      (fun X _ ↦ X.1)
      (fun X _ ↦ Finset.mem_filter.mpr ⟨X.2.1, X.2.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun X hX ↦ ⟨⟨X, (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩,
        Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  have hinv := subset_mobius_inversion Finset.univ fExact gZero hg ∅ (Finset.empty_subset _)
  have hf_empty : fExact ∅ = (nowhereZeroFlowCountAt G A b : ℤ) := by
    rw [← nowhereZeroFlowCountAtWith_eq o A b, nowhereZeroFlowCountAtWith_def]
    dsimp only [fExact]
    congr 1
    refine Nat.card_congr
      { toFun := fun f ↦ ⟨f.1, f.2.1, fun e ↦ (f.2.2 e).not.mpr (Finset.notMem_empty e)⟩
        invFun := fun f ↦ ⟨f.1, f.2.1,
          fun e ↦ ⟨fun h ↦ absurd h (f.2.2 e), fun h ↦ absurd h (Finset.notMem_empty e)⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← hf_empty, hinv]
  simp only [Finset.empty_subset, Finset.card_empty, Nat.sub_zero, Finset.powerset_univ,
    Finset.filter_true]
  have hterm : ∀ S : Finset E(G),
      (-1 : ℤ) ^ S.card * gZero S =
        if IsBCompatibleSub G b S then
          (-1 : ℤ) ^ S.card * (Fintype.card A : ℤ) ^ (deleteEdgeFinset G S).cyclomaticNumber
        else 0 := fun S ↦ by
    dsimp only [gZero]
    rw [flowCountAt_deleteEdgeFinset_eq_zeroOn o b S]
    by_cases hS0 : S = ∅
    · subst hS0
      have hS_empty : IsBCompatibleSub G b ∅ := (isBCompatibleSub_empty b).mpr hb
      have hcast_eq : flowCountAt (deleteEdgeFinset G ∅) A
          (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G ∅).vertexSet_mono v.2⟩) =
          flowCountAt G A b := by
        have haux : ∀ (H : Graph α β) (hH : H = G) [Finite E(H)],
            flowCountAt H A (fun v ↦ b ⟨v.1, hH ▸ v.2⟩) = flowCountAt G A b := by
          rintro H rfl _; rfl
        exact haux (deleteEdgeFinset G ∅) (deleteEdgeFinset_empty G)
      rw [hcast_eq, flowCountAt_eq_of_isBCompatible hb,
        ite_eq_left_iff.mpr fun hn ↦ absurd hS_empty hn]
      simp [deleteEdgeFinset_empty]
    · split_ifs with hS
      · have hS' : IsBCompatible (deleteEdgeFinset G S)
            (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) :=
          (isBCompatible_def _ _).mpr ((isBCompatibleSub_def b S).mp hS)
        rw [flowCountAt_eq_of_isBCompatible hS']; push_cast; rfl
      · have hS' : ¬ IsBCompatible (deleteEdgeFinset G S)
            (fun v ↦ b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) :=
          fun h ↦ hS ((isBCompatibleSub_def b S).mpr ((isBCompatible_def _ _).mp h))
        rw [flowCountAt_eq_zero_of_not_isBCompatible hS']; simp
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.sum_filter]

end CountingFormula

/-! ### Compatibility Invariance on `G - S` Under Equal Assignings -/

section CompatibilityInvariance

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma deleteVerts_mono_left {H K : Graph α β} (h : H ≤ K) (X : Set α) :
    H.deleteVerts X ≤ K.deleteVerts X := by
  refine ⟨fun x hx ↦ ?_, fun e x y he ↦ ?_⟩
  · rw [vertexSet_deleteVerts] at hx ⊢
    exact ⟨h.vertexSet_mono hx.1, hx.2⟩
  · rw [deleteVerts_isLink] at he ⊢
    exact ⟨he.1.mono h, he.2⟩

private theorem deleteVerts_componentCount_eq_of_connected {C : G.ConnectedComponent}
    {X : Set α} (hXC : X ⊆ V(C.1)) (hconn : (C.1.deleteVerts X).Connected) :
    (G.deleteVerts X).componentCount = G.componentCount := by
  let f : (G.deleteVerts X).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.mapOfLE deleteVerts_le
  have hf_bij : Function.Bijective f := by
    constructor
    · intro E₁ E₂ hE
      obtain ⟨x₁, hx₁E⟩ := E₁.property.nonempty
      obtain ⟨x₂, hx₂E⟩ := E₂.property.nonempty
      have hx₁V : x₁ ∈ V(G.deleteVerts X) := E₁.property.le.vertexSet_mono hx₁E
      have hx₂V : x₂ ∈ V(G.deleteVerts X) := E₂.property.le.vertexSet_mono hx₂E
      have hx₁X : x₁ ∉ X := (vertexSet_deleteVerts G X ▸ hx₁V).2
      have hx₂X : x₂ ∉ X := (vertexSet_deleteVerts G X ▸ hx₂V).2
      have hx₁C : x₁ ∈ V((f E₁).1) := E₁.mem_vertexSet_mapOfLE deleteVerts_le hx₁E
      have hx₂C : x₂ ∈ V((f E₁).1) := hE ▸ E₂.mem_vertexSet_mapOfLE deleteVerts_le hx₂E
      have hreach : (G.deleteVerts X).Reachable x₁ x₂ := by
        by_cases hC : f E₁ = C
        · rw [hC] at hx₁C hx₂C
          have h1 : x₁ ∈ V(C.1.deleteVerts X) := by rw [vertexSet_deleteVerts]; exact ⟨hx₁C, hx₁X⟩
          have h2 : x₂ ∈ V(C.1.deleteVerts X) := by rw [vertexSet_deleteVerts]; exact ⟨hx₂C, hx₂X⟩
          exact (hconn.reachable h1 h2).mono (deleteVerts_mono_left C.property.le X)
        · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp ((f E₁).property.connected.reachable hx₁C hx₂C)
          have hwalk_reach : ∀ {a b : α}, a ∈ V((f E₁).1) → (f E₁).1.Walk a b →
              (G.deleteVerts X).Reachable a b := by
            intro a b ha q
            induction q with
            | nil =>
              exact Reachable.refl (by
                rw [vertexSet_deleteVerts]
                exact ⟨(f E₁).property.le.vertexSet_mono ha,
                  fun h ↦ hC (ConnectedComponent.eq_of_mem_of_mem ha (hXC h))⟩)
            | @cons u v w e he q ih =>
              have huX : u ∉ X := fun h ↦
                hC (ConnectedComponent.eq_of_mem_of_mem he.left_mem (hXC h))
              have hvX : v ∉ X := fun h ↦
                hC (ConnectedComponent.eq_of_mem_of_mem he.right_mem (hXC h))
              have he' : (G.deleteVerts X).IsLink e u v := by
                rw [deleteVerts_isLink]
                exact ⟨he.mono (f E₁).property.le, huX, hvX⟩
              exact he'.reachable.trans (ih he.right_mem)
          exact hwalk_reach hx₁C p
      have hE₁ : E₁ = (G.deleteVerts X).connectedComponentOf x₁ hx₁V :=
        E₁.eq_connectedComponentOf hx₁E
      have hE₂ : E₂ = (G.deleteVerts X).connectedComponentOf x₂ hx₂V :=
        E₂.eq_connectedComponentOf hx₂E
      rw [hE₁, hE₂, (G.deleteVerts X).connectedComponentOf_eq_connectedComponentOf_iff hx₁V hx₂V]
      exact hreach
    · intro C'
      by_cases hC : C' = C
      · rw [hC]
        obtain ⟨y, hy⟩ := hconn.nonempty
        have hyC : y ∈ V(C.1) := (vertexSet_deleteVerts C.1 X ▸ hy).1
        have hyX : y ∉ X := (vertexSet_deleteVerts C.1 X ▸ hy).2
        have hyG : y ∈ V(G.deleteVerts X) := by
          rw [vertexSet_deleteVerts]; exact ⟨C.property.le.vertexSet_mono hyC, hyX⟩
        refine ⟨(G.deleteVerts X).connectedComponentOf y hyG, ?_⟩
        dsimp only [f]
        rw [ConnectedComponent.mapOfLE_connectedComponentOf]
        exact (C.eq_connectedComponentOf hyC).symm
      · obtain ⟨y, hy⟩ := C'.property.nonempty
        have hyX : y ∉ X := fun hyX ↦ hC (ConnectedComponent.eq_of_mem_of_mem hy (hXC hyX))
        have hyG : y ∈ V(G.deleteVerts X) := by
          rw [vertexSet_deleteVerts]; exact ⟨C'.property.le.vertexSet_mono hy, hyX⟩
        refine ⟨(G.deleteVerts X).connectedComponentOf y hyG, ?_⟩
        dsimp only [f]
        rw [ConnectedComponent.mapOfLE_connectedComponentOf]
        exact (C'.eq_connectedComponentOf hy).symm
  rw [componentCount_def, componentCount_def]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

private theorem isBCompatibleSub_of_inducedAssigning_eq [Finite V(G)]
    {A : Type w} {A' : Type w'} [AddCommMonoid A] [AddCommMonoid A']
    {b : V(G) → A} {b' : V(G) → A'}
    (hb' : IsBCompatible G b')
    (hα : inducedAssigning G b = inducedAssigning G b') {S : Finset E(G)}
    (hS : IsBCompatibleSub G b S) : IsBCompatibleSub G b' S := by
  let _ := Fintype.ofFinite V(G); classical
  let H := deleteEdgeFinset G S
  have : Finite V(H) := by rw [vertexSet_deleteEdgeFinset]; infer_instance
  let _ := Fintype.ofFinite V(H)
  rw [isBCompatibleSub_def, H.isLocallyZeroSum_def]
  intro D
  let C : G.ConnectedComponent := ConnectedComponent.mapOfLE (deleteEdgeFinset_le G S) D
  have hDC : V(D.1) ⊆ V(C.1) := fun _ hx ↦ D.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S) hx
  let Kgraph := C.1.deleteVerts V(D.1)
  have hC_fin : V(C.1).Finite := (Set.toFinite V(G)).subset C.property.le.vertexSet_mono
  have : Finite V(Kgraph) := by
    rw [vertexSet_deleteVerts]
    exact (hC_fin.subset Set.sdiff_subset).to_subtype
  let _ := Fintype.ofFinite V(Kgraph)
  let _ := Fintype.ofFinite Kgraph.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  have hsum_cast : ∀ (P : α → Prop) [DecidablePred P] (g : V(G) → A'),
      (∑ v : V(H) with P v.1, g ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) =
        ∑ v : V(G) with P v.1, g v := by
    intro P _ g
    let eV : V(H) ≃ V(G) :=
      ⟨fun v ↦ ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩,
       fun v ↦ ⟨v.1, by rw [vertexSet_deleteEdgeFinset]; exact v.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Finset.sum_equiv eV (fun v ↦ by simp [eV]) (fun _ _ ↦ rfl)
  rw [hsum_cast (fun x ↦ x ∈ V(D.1)) b']
  have hC_sum : sumOnSub G b' V(C.1) = 0 := by
    rw [sumOnSub_def]
    exact (G.isLocallyZeroSum_def b').mp ((isBCompatible_def G b').mp hb') C
  have hK_lambda : ∀ K : Kgraph.ConnectedComponent, InLambda G V(K.1) := by
    intro K
    have hK_sub_Kgraph : V(K.1) ⊆ V(Kgraph) := K.property.le.vertexSet_mono
    have hK_sub_C : V(K.1) ⊆ V(C.1) := fun x hx ↦
      (vertexSet_deleteVerts C.1 V(D.1) ▸ hK_sub_Kgraph hx).1
    have hK_disj_D : ∀ x ∈ V(K.1), x ∉ V(D.1) := fun x hx ↦
      (vertexSet_deleteVerts C.1 V(D.1) ▸ hK_sub_Kgraph hx).2
    have hK_sub_G : V(K.1) ⊆ V(G) := hK_sub_C.trans C.property.le.vertexSet_mono
    have hK_induce_conn : (G.induce V(K.1)).Connected := by
      obtain ⟨k₀, hk₀⟩ := K.property.nonempty
      refine connected_iff_forall_reachable.mpr ⟨⟨k₀, by simp [hk₀]⟩, fun x y hx hy ↦ ?_⟩
      simp only [vertexSet_induce] at hx hy
      have hle : K.1 ≤ G.induce V(K.1) := by
        refine ⟨by simp, fun e a b hab ↦ ?_⟩
        rw [induce_isLink]
        exact ⟨hab.mono (K.property.le.trans (deleteVerts_le.trans C.property.le)),
          hab.left_mem, hab.right_mem⟩
      exact (K.property.connected.reachable hx hy).mono hle
    have hCD_conn : (C.1.deleteVerts V(K.1)).Connected := by
      obtain ⟨u₀, hu₀D⟩ := D.property.nonempty
      have hu₀C : u₀ ∈ V(C.1) := hDC hu₀D
      have hu₀K : u₀ ∉ V(K.1) := fun h ↦ hK_disj_D u₀ h hu₀D
      have hu₀V : u₀ ∈ V(C.1.deleteVerts V(K.1)) := by
        rw [vertexSet_deleteVerts]; exact ⟨hu₀C, hu₀K⟩
      have hD_le : D.1 ≤ C.1.deleteVerts V(K.1) := by
        refine ⟨fun x hx ↦ by rw [vertexSet_deleteVerts]; exact ⟨hDC hx, fun h ↦ hK_disj_D x h hx⟩,
          fun e a b hab ↦ ?_⟩
        rw [deleteVerts_isLink]
        have heG : G.IsLink e a b := hab.mono (D.property.le.trans (deleteEdgeFinset_le G S))
        have heC : C.1.IsLink e a b :=
          (C.property.isClosedSubgraph.isLink_congr (hDC hab.left_mem)).mpr heG
        exact ⟨heC, fun h ↦ hK_disj_D a h hab.left_mem, fun h ↦ hK_disj_D b h hab.right_mem⟩
      have hwalk_D : ∀ {a b : α}, a ∈ V(C.1) → C.1.Walk a b → a ∉ V(K.1) → b ∈ V(D.1) →
          ∃ z ∈ V(D.1), (C.1.deleteVerts V(K.1)).Reachable a z := by
        intro a b haC p haK hbD
        induction p with
        | nil =>
          exact ⟨_, hbD, Reachable.refl (by
            rw [vertexSet_deleteVerts]
            exact ⟨haC, haK⟩)⟩
        | @cons u v w e he p ih =>
          by_cases huD : u ∈ V(D.1)
          · exact ⟨u, huD, Reachable.refl (by rw [vertexSet_deleteVerts]; exact ⟨he.left_mem, haK⟩)⟩
          · by_cases hvD : v ∈ V(D.1)
            · have hvK : v ∉ V(K.1) := fun h ↦ hK_disj_D v h hvD
              refine ⟨v, hvD, IsLink.reachable (e := e) ?_⟩
              rw [deleteVerts_isLink]; exact ⟨he, haK, hvK⟩
            · have heK : Kgraph.IsLink e u v := by
                rw [deleteVerts_isLink]; exact ⟨he, huD, hvD⟩
              have hvK : v ∉ V(K.1) := fun hvK ↦
                haK ((K.property.isClosedSubgraph.mem_iff_of_isLink heK).mpr hvK)
              obtain ⟨z, hzD, hz⟩ := ih he.right_mem hvK hbD
              have heDel : (C.1.deleteVerts V(K.1)).IsLink e u v := by
                rw [deleteVerts_isLink]; exact ⟨he, haK, hvK⟩
              exact ⟨z, hzD, heDel.reachable.trans hz⟩
      refine connected_iff_forall_reachable.mpr ⟨⟨u₀, hu₀V⟩, fun x y hx hy ↦ ?_⟩
      have hreach_u₀ : ∀ z ∈ V(C.1.deleteVerts V(K.1)),
          (C.1.deleteVerts V(K.1)).Reachable z u₀ := fun z hz ↦ by
        have hzC : z ∈ V(C.1) := (vertexSet_deleteVerts C.1 V(K.1) ▸ hz).1
        have hzK : z ∉ V(K.1) := (vertexSet_deleteVerts C.1 V(K.1) ▸ hz).2
        obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (C.property.connected.reachable hzC hu₀C)
        obtain ⟨w, hwD, hzw⟩ := hwalk_D hzC p hzK hu₀D
        exact hzw.trans ((D.property.connected.reachable hwD hu₀D).mono hD_le)
      exact (hreach_u₀ x hx).trans (hreach_u₀ y hy).symm
    exact (inLambda_def G _).mpr ⟨hK_sub_G, K.property.nonempty, hK_induce_conn,
      deleteVerts_componentCount_eq_of_connected hK_sub_C hCD_conn⟩
  have hK_sum : ∀ K : Kgraph.ConnectedComponent, sumOnSub G b' V(K.1) = 0 := by
    intro K
    have hK_sub_Kgraph : V(K.1) ⊆ V(Kgraph) := K.property.le.vertexSet_mono
    have hK_sub_C : V(K.1) ⊆ V(C.1) := fun x hx ↦
      (vertexSet_deleteVerts C.1 V(D.1) ▸ hK_sub_Kgraph hx).1
    have hK_disj_D : ∀ x ∈ V(K.1), x ∉ V(D.1) := fun x hx ↦
      (vertexSet_deleteVerts C.1 V(D.1) ▸ hK_sub_Kgraph hx).2
    have hK_sub_G : V(K.1) ⊆ V(G) := hK_sub_C.trans C.property.le.vertexSet_mono
    have hK_b : sumOnSub G b V(K.1) = 0 := by
      let compFilter := Finset.univ.filter fun D' : H.ConnectedComponent ↦ V(D'.1) ⊆ V(K.1)
      have hpart : (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(K.1)) =
          compFilter.biUnion fun D' ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(D'.1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, compFilter]
        constructor
        · intro hvK
          have hvH : v.1 ∈ V(H) := by rw [vertexSet_deleteEdgeFinset]; exact v.2
          let D' := H.connectedComponentOf v.1 hvH
          refine ⟨D', fun w hwD' ↦ ?_, H.mem_vertexSet_connectedComponentOf_self hvH⟩
          have hw_reach : H.Reachable v.1 w :=
            (H.mem_vertexSet_connectedComponentOf_iff hvH).mp hwD'
          have hC' : ConnectedComponent.mapOfLE (deleteEdgeFinset_le G S) D' = C := by
            have hvC : v.1 ∈ V(C.1) := hK_sub_C hvK
            exact ConnectedComponent.eq_of_mem_of_mem
              (D'.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S)
                (H.mem_vertexSet_connectedComponentOf_self hvH)) hvC
          have hD'_sub_C : V(D'.1) ⊆ V(C.1) := fun z hz ↦
            hC' ▸ D'.mem_vertexSet_mapOfLE (deleteEdgeFinset_le G S) hz
          have hD'_ne : D' ≠ D := fun heq ↦
            hK_disj_D v.1 hvK (heq ▸ H.mem_vertexSet_connectedComponentOf_self hvH)
          have hD'_disj_D : ∀ z ∈ V(D'.1), z ∉ V(D.1) := fun z hz hzD ↦
            hD'_ne (ConnectedComponent.eq_of_mem_of_mem hz hzD)
          have hD'_le_Kgraph : D'.1 ≤ Kgraph := by
            refine ⟨fun z hz ↦ by
              rw [vertexSet_deleteVerts]; exact ⟨hD'_sub_C hz, hD'_disj_D z hz⟩,
              fun e a b hab ↦ ?_⟩
            rw [deleteVerts_isLink]
            have heG : G.IsLink e a b := hab.mono (D'.property.le.trans (deleteEdgeFinset_le G S))
            have heC : C.1.IsLink e a b :=
              (C.property.isClosedSubgraph.isLink_congr (hD'_sub_C hab.left_mem)).mpr heG
            exact ⟨heC, hD'_disj_D a hab.left_mem, hD'_disj_D b hab.right_mem⟩
          have hreach_Kgraph : Kgraph.Reachable v.1 w :=
            (D'.property.connected.reachable
              (H.mem_vertexSet_connectedComponentOf_self hvH) hwD').mono hD'_le_Kgraph
          rw [K.eq_connectedComponentOf hvK, Kgraph.mem_vertexSet_connectedComponentOf_iff]
          exact hreach_Kgraph
        · rintro ⟨D', hsub, hvD'⟩
          exact hsub hvD'
      have hdisj : (compFilter : Set H.ConnectedComponent).PairwiseDisjoint
          fun D' ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(D'.1) := by
        intro D₁ _ D₂ _ hne
        exact Finset.disjoint_filter.mpr fun v _ h₁ h₂ ↦
          hne (ConnectedComponent.eq_of_mem_of_mem h₁ h₂)
      rw [sumOnSub_def, hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_eq_zero fun D' _ ↦ ?_
      have hsumD' : (∑ v : V(H) with v.1 ∈ V(D'.1),
          b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩) = 0 :=
        (H.isLocallyZeroSum_def _).mp ((isBCompatibleSub_def b S).mp hS) D'
      let eV : V(H) ≃ V(G) :=
        ⟨fun v ↦ ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩,
         fun v ↦ ⟨v.1, by rw [vertexSet_deleteEdgeFinset]; exact v.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsumD'_G : (∑ v : V(G) with v.1 ∈ V(D'.1), b v) =
          ∑ v : V(H) with v.1 ∈ V(D'.1),
            b ⟨v.1, (deleteEdgeFinset_le G S).vertexSet_mono v.2⟩ :=
        (Finset.sum_equiv eV (fun v ↦ by simp [eV]) (fun _ _ ↦ rfl)).symm
      rw [hsumD'_G]
      exact hsumD'
    let Xsub : {X : Set α // InLambda G X} := ⟨V(K.1), hK_lambda K⟩
    have h0 : inducedAssigning G b Xsub = 0 := (inducedAssigning_apply_eq_zero_iff b Xsub).mpr hK_b
    rw [hα] at h0
    exact (inducedAssigning_apply_eq_zero_iff b' Xsub).mp h0
  have hpart_C : (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(C.1)) =
      (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(D.1)) ∪
        (Finset.univ : Finset Kgraph.ConnectedComponent).biUnion
          fun K ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(K.1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion]
    constructor
    · intro hvC
      by_cases hvD : v.1 ∈ V(D.1)
      · exact Or.inl hvD
      · have hvKg : v.1 ∈ V(Kgraph) := by rw [vertexSet_deleteVerts]; exact ⟨hvC, hvD⟩
        exact Or.inr ⟨Kgraph.connectedComponentOf v.1 hvKg,
          Kgraph.mem_vertexSet_connectedComponentOf_self hvKg⟩
    · rintro (hvD | ⟨K, hvK⟩)
      · exact hDC hvD
      · exact (vertexSet_deleteVerts C.1 V(D.1) ▸ K.property.le.vertexSet_mono hvK).1
  have hdisj_DK : Disjoint (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(D.1))
      ((Finset.univ : Finset Kgraph.ConnectedComponent).biUnion
        fun K ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(K.1)) := by
    rw [Finset.disjoint_biUnion_right]
    intro K _
    exact Finset.disjoint_filter.mpr fun v _ hvD hvK ↦
      (vertexSet_deleteVerts C.1 V(D.1) ▸ K.property.le.vertexSet_mono hvK).2 hvD
  let univK : Finset Kgraph.ConnectedComponent := Finset.univ
  have hdisj_K : (univK : Set Kgraph.ConnectedComponent).PairwiseDisjoint
      fun K ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(K.1) := by
    intro K₁ _ K₂ _ hne
    exact Finset.disjoint_filter.mpr fun v _ h₁ h₂ ↦
      hne (ConnectedComponent.eq_of_mem_of_mem h₁ h₂)
  rw [sumOnSub_def] at hC_sum
  rw [hpart_C, Finset.sum_union hdisj_DK, Finset.sum_biUnion hdisj_K] at hC_sum
  have hsum_Ks : (∑ K : Kgraph.ConnectedComponent,
      ∑ v : V(G) with v.1 ∈ V(K.1), b' v) = 0 :=
    Finset.sum_eq_zero fun K _ ↦ by simpa only [sumOnSub_def] using hK_sum K
  rw [hsum_Ks, add_zero] at hC_sum
  exact hC_sum

theorem isBCompatibleSub_iff_of_inducedAssigning_eq [Finite V(G)]
    {A : Type w} {A' : Type w'} [AddCommMonoid A] [AddCommMonoid A']
    {b : V(G) → A} {b' : V(G) → A'}
    (hb : IsBCompatible G b) (hb' : IsBCompatible G b')
    (hα : inducedAssigning G b = inducedAssigning G b') (S : Finset E(G)) :
    IsBCompatibleSub G b S ↔ IsBCompatibleSub G b' S :=
  ⟨isBCompatibleSub_of_inducedAssigning_eq hb' hα,
   isBCompatibleSub_of_inducedAssigning_eq hb hα.symm⟩

end CompatibilityInvariance

/-! ### Theorems 1.2 and 1.3 (`Polynomial-Theorem` and `Assigningpolynomial-Express`) -/

section AssigningPolynomials

variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.eval_add, ih]

/-- Explicit `b`-compatible spanning-subgraph polynomial
`∑_{S ⊆ E(G), G - S b-compatible} (-1)^{|S|} X^{m(G - S)}`. -/
noncomputable def compatiblePoly (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {A : Type w} [AddCommMonoid A] (b : V(G) → A) : Polynomial ℤ := by
  let _ := Fintype.ofFinite E(G); classical
  exact ∑ S ∈ (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b),
    (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber

theorem compatiblePoly_eq_sum (G : Graph α β) [Finite V(G)] [Fintype E(G)]
    {A : Type w} [AddCommMonoid A] (b : V(G) → A)
    [DecidablePred (IsBCompatibleSub G b)] :
    compatiblePoly G b =
      ∑ S ∈ (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b),
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber := by
  classical
  unfold compatiblePoly
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp

theorem eval_compatiblePoly [Finite V(G)] [Finite E(G)] {A : Type w} [AddCommGroup A]
    [Fintype A] {b : V(G) → A} (hb : IsBCompatible G b) :
    (compatiblePoly G b).eval (Fintype.card A : ℤ) = (nowhereZeroFlowCountAt G A b : ℤ) := by
  let _ := Fintype.ofFinite E(G); classical
  rw [compatiblePoly_eq_sum, eval_finset_sum, nowhereZeroFlowCountAt_eq_sum_isBCompatible hb]
  refine Finset.sum_congr (by ext S; simp) fun S _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_X]

theorem cyclomaticNumber_deleteEdgeFinset_le (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (S : Finset E(G)) : (deleteEdgeFinset G S).cyclomaticNumber ≤ G.cyclomaticNumber := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    rw [deleteEdgeFinset_insert]
    have he_mem : e.1 ∈ E(deleteEdgeFinset G S) := by
      rw [edgeSet_deleteEdgeFinset, Set.mem_sdiff, coe_mem_toEdgeSet_iff]
      exact ⟨e.2, he⟩
    by_cases hbr : (deleteEdgeFinset G S).IsBridge e.1
    · rw [hbr.cyclomaticNumber_deleteEdges]; exact ih
    · have hlt := (deleteEdgeFinset G S).cyclomaticNumber_deleteEdges_add_one_of_not_isBridge
        he_mem hbr
      omega

private theorem cyclomaticNumber_deleteEdgeFinset_lt_of_not_isBridge [Finite V(G)] [Finite E(G)]
    {S : Finset E(G)} {e : E(G)} (he : e ∈ S) (hnbr : ¬ G.IsBridge e.1) :
    (deleteEdgeFinset G S).cyclomaticNumber < G.cyclomaticNumber := by
  classical
  let H := G.deleteEdges {e.1}
  have : Finite V(H) := by rw [vertexSet_deleteEdges]; infer_instance
  have : Finite E(H) := inferInstance
  let S' : Finset E(H) := toEdgeFinset H (toEdgeSet G (S.erase e))
  have hS'_sub : toEdgeSet G (S.erase e) ⊆ E(H) := by
    rw [edgeSet_deleteEdges]
    rintro x hx
    obtain ⟨hxE, hmem⟩ := mem_toEdgeSet_iff.mp hx
    refine ⟨hxE, fun hxeq ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hxeq
    have hmem' : (⟨x, hxE⟩ : E(G)) = e := Subtype.ext hxeq
    rw [hmem'] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hG_eq : deleteEdgeFinset G S = deleteEdgeFinset H S' := by
    rw [deleteEdgeFinset_def, deleteEdgeFinset_def, toEdgeSet_toEdgeFinset hS'_sub]
    dsimp only [H]
    rw [deleteEdges_deleteEdges, Set.singleton_union, ← toEdgeSet_insert, Finset.insert_erase he]
  rw [hG_eq]
  have hle : (deleteEdgeFinset H S').cyclomaticNumber ≤ (G.deleteEdges {e.1}).cyclomaticNumber :=
    cyclomaticNumber_deleteEdgeFinset_le H S'
  have hstep := G.cyclomaticNumber_deleteEdges_add_one_of_not_isBridge e.2 hnbr
  omega

private theorem not_isBCompatibleSub_singleton_of_isBridge [Finite V(G)] [Finite E(G)]
    {A : Type w} [AddCommGroup A] {o : G.Orientation} {b : V(G) → A} {f : E(G) → A}
    (hf : o.boundary f = b) (hnz : ∀ e : E(G), f e ≠ 0) {e : E(G)} (hb : G.IsBridge e.1) :
    ¬ IsBCompatibleSub G b {e} := by
  intro hcomp
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); classical
  obtain ⟨T, hT⟩ := isEdgeCut_iff.mp hb.isEdgeCut_singleton
  let H := deleteEdgeFinset G {e}
  have : Finite V(H) := by rw [vertexSet_deleteEdgeFinset]; infer_instance
  let _ := Fintype.ofFinite V(H); let _ := Fintype.ofFinite H.ConnectedComponent
  have hHcut : H.edgeCut T = ∅ := by
    dsimp only [H]
    rw [deleteEdgeFinset_def, edgeCut_deleteEdges, hT]
    ext x; simp
  have hsum_zero : (∑ v : V(G) with v.1 ∈ T, b v) = 0 := by
    let comps := Finset.univ.filter fun C : H.ConnectedComponent ↦ ∃ v ∈ V(C.1), v ∈ T
    have hsub : ∀ C ∈ comps, V(C.1) ⊆ T := fun C hC x hx ↦ by
      obtain ⟨_, y, hyC, hyT⟩ := Finset.mem_filter.mp hC
      exact ((C.property.connected.reachable hyC hx).mono C.property.le).mem_of_edgeCut_eq_empty
        hHcut hyT
    have hpart : (Finset.univ.filter fun v : V(G) ↦ v.1 ∈ T) =
        comps.biUnion fun C ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(C.1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, comps]
      constructor
      · intro hvT
        have hvH : v.1 ∈ V(H) := by rw [vertexSet_deleteEdgeFinset]; exact v.2
        exact ⟨H.connectedComponentOf v.1 hvH,
          ⟨v.1, H.mem_vertexSet_connectedComponentOf_self hvH, hvT⟩,
          H.mem_vertexSet_connectedComponentOf_self hvH⟩
      · rintro ⟨C, hC, hvC⟩
        exact hsub C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩) hvC
    have hdisj : (comps : Set H.ConnectedComponent).PairwiseDisjoint
        fun C ↦ Finset.univ.filter fun v : V(G) ↦ v.1 ∈ V(C.1) := by
      intro C₁ _ C₂ _ hne
      exact Finset.disjoint_filter.mpr fun v _ h₁ h₂ ↦
        hne (ConnectedComponent.eq_of_mem_of_mem h₁ h₂)
    rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    let eV : V(H) ≃ V(G) :=
      ⟨fun v ↦ ⟨v.1, (deleteEdgeFinset_le G {e}).vertexSet_mono v.2⟩,
       fun v ↦ ⟨v.1, by rw [vertexSet_deleteEdgeFinset]; exact v.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsumC : (∑ v : V(G) with v.1 ∈ V(C.1), b v) =
        ∑ v : V(H) with v.1 ∈ V(C.1),
          b ⟨v.1, (deleteEdgeFinset_le G {e}).vertexSet_mono v.2⟩ :=
      (Finset.sum_equiv eV (fun v ↦ by simp [eV]) (fun _ _ ↦ rfl)).symm
    rw [hsumC]
    exact (H.isLocallyZeroSum_def _).mp ((isBCompatibleSub_def b {e}).mp hcomp) C
  have hsum_f := o.sum_boundary_filter_mem (S := T) f
  rw [hf, hsum_zero] at hsum_f
  have he_cut : e.1 ∈ G.edgeCut T := hT ▸ Set.mem_singleton e.1
  have hnot : ∀ d : E(G), d ≠ e → d.1 ∉ G.edgeCut T := fun d hd hm ↦
    hd (Subtype.ext (Set.mem_singleton_iff.mp (hT ▸ hm)))
  rcases (o.isLink e).mem_edgeCut_iff.mp he_cut with ⟨htT, hhT⟩ | ⟨hhT, htT⟩
  · have h1 : (∑ d : E(G) with (o.head d).1 ∈ T ∧ (o.tail d).1 ∉ T, f d) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
        exact (if h : d = e then hhT (h ▸ hd.1)
          else hnot d h ((o.isLink d).mem_edgeCut_iff.mpr (.inr hd))).elim
    have h2 : (∑ d : E(G) with (o.tail d).1 ∈ T ∧ (o.head d).1 ∉ T, f d) = f e :=
      Finset.sum_eq_single e
        (fun d hd hde ↦ (hnot d hde ((o.isLink d).mem_edgeCut_iff.mpr
          (.inl (Finset.mem_filter.mp hd).2))).elim)
        fun hn ↦ (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e, htT, hhT⟩)).elim
    rw [h1, h2, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at hsum_f
    exact hnz e hsum_f
  · have h1 : (∑ d : E(G) with (o.head d).1 ∈ T ∧ (o.tail d).1 ∉ T, f d) = f e :=
      Finset.sum_eq_single e
        (fun d hd hde ↦ (hnot d hde ((o.isLink d).mem_edgeCut_iff.mpr
          (.inr (Finset.mem_filter.mp hd).2))).elim)
        fun hn ↦ (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hhT, htT⟩)).elim
    have h2 : (∑ d : E(G) with (o.tail d).1 ∈ T ∧ (o.head d).1 ∉ T, f d) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
        exact (if h : d = e then htT (h ▸ hd.1)
          else hnot d h ((o.isLink d).mem_edgeCut_iff.mpr (.inl hd))).elim
    rw [h1, h2, sub_zero] at hsum_f
    exact hnz e hsum_f.symm

theorem natDegree_compatiblePoly_le [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommMonoid A] (b : V(G) → A) :
    (compatiblePoly G b).natDegree ≤ G.cyclomaticNumber := by
  let _ := Fintype.ofFinite E(G); classical
  rw [compatiblePoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
  have hdeg : ((-1 : Polynomial ℤ) ^ S.card *
      Polynomial.X ^ (deleteEdgeFinset G S).cyclomaticNumber).natDegree ≤
      (deleteEdgeFinset G S).cyclomaticNumber := by
    have hneg : (-1 : Polynomial ℤ) ^ S.card = Polynomial.C ((-1 : ℤ) ^ S.card) := by simp
    rw [hneg]
    exact Polynomial.natDegree_C_mul_X_pow_le _ _
  exact hdeg.trans (cyclomaticNumber_deleteEdgeFinset_le G S)

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coeff_add, ih]

theorem natDegree_compatiblePoly_eq_of_pos [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] [Finite A] {b : V(G) → A} (hb : IsBCompatible G b)
    (hpos : 0 < nowhereZeroFlowCountAt G A b) :
    (compatiblePoly G b).natDegree = G.cyclomaticNumber := by
  let _ := Fintype.ofFinite E(G); classical
  obtain ⟨f, hf, hnz⟩ := (nowhereZeroFlowCountAt_pos_iff (Orientation.ofEdgeEnds G) A b).mp hpos
  have hcoeff : (compatiblePoly G b).coeff G.cyclomaticNumber = 1 := by
    rw [compatiblePoly_eq_sum, coeff_finset_sum]
    have hempty_mem : ∅ ∈ (Finset.univ : Finset (Finset E(G))).filter (IsBCompatibleSub G b) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (isBCompatibleSub_empty b).mpr hb⟩
    rw [Finset.sum_eq_single ∅]
    · simp only [Finset.card_empty, pow_zero, one_mul, deleteEdgeFinset_empty,
        Polynomial.coeff_X_pow_self]
    · intro S hS hSne
      have hScompat := (Finset.mem_filter.mp hS).2
      obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hlt : (deleteEdgeFinset G S).cyclomaticNumber < G.cyclomaticNumber := by
        by_cases hbr : G.IsBridge e.1
        · exact absurd (isBCompatibleSub_anti_of_subset (Finset.singleton_subset_iff.mpr heS)
            hScompat) (not_isBCompatibleSub_singleton_of_isBridge hf hnz hbr)
        · exact cyclomaticNumber_deleteEdgeFinset_lt_of_not_isBridge heS hbr
      have hneg : (-1 : Polynomial ℤ) ^ S.card = Polynomial.C ((-1 : ℤ) ^ S.card) := by simp
      rw [hneg, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hlt)]
    · intro h; exact absurd hempty_mem h
  have hge : G.cyclomaticNumber ≤ (compatiblePoly G b).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  exact le_antisymm (natDegree_compatiblePoly_le b) hge

private theorem eval_compatiblePoly_of_inducedAssigning_eq [Finite V(G)] [Finite E(G)]
    {A : Type w} [AddCommGroup A] {b : V(G) → A} (hb : IsBCompatible G b)
    (A' : Type w') [AddCommGroup A'] [Fintype A'] (b' : V(G) → A') (hb' : IsBCompatible G b')
    (hα' : inducedAssigning G b' = inducedAssigning G b) :
    (compatiblePoly G b).eval (Fintype.card A' : ℤ) = (nowhereZeroFlowCountAt G A' b' : ℤ) := by
  let _ := Fintype.ofFinite E(G); classical
  have hcompat : compatiblePoly G b = compatiblePoly G b' := by
    rw [compatiblePoly_eq_sum, compatiblePoly_eq_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isBCompatibleSub_iff_of_inducedAssigning_eq hb hb' hα'.symm S
  rw [hcompat, eval_compatiblePoly hb']

/-- **Theorem 1.2 (`Polynomial-Theorem`, Kochol 2022 Theorem 1)**: for every locally zero-sum
`b ∈ Z(G, A)`, there exists a unique polynomial `F(G, \alpha; k)` (`\alpha = \alpha_{G, b}`)
evaluating to `F*(G, b'; A')` at `|A'|` for any finite abelian group `A'` and `b' ∈ Z(G, A')`
with `\alpha_{G, b'} = \alpha`. Moreover, `F(G, \alpha; k)` has degree `m(G)` whenever
`F*(G, b; A) ≠ 0`. -/
theorem exists_assigning_polynomial [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] [Finite A] {b : V(G) → A} (hb : IsBCompatible G b) :
    ∃ P : Polynomial ℤ, IsAssigningPoly G (inducedAssigning G b) P ∧
      (∀ (A' : Type w') [AddCommGroup A'] [Fintype A'] (b' : V(G) → A'),
        IsBCompatible G b' → inducedAssigning G b' = inducedAssigning G b →
        P.eval (Fintype.card A' : ℤ) = (nowhereZeroFlowCountAt G A' b' : ℤ)) ∧
      (nowhereZeroFlowCountAt G A b ≠ 0 → P.natDegree = G.cyclomaticNumber) :=
  ⟨compatiblePoly G b,
    (isAssigningPoly_def G (inducedAssigning G b) (compatiblePoly G b)).mpr
      ⟨natDegree_compatiblePoly_le b,
        fun A' _ _ b' hb' hα' ↦ eval_compatiblePoly_of_inducedAssigning_eq hb A' b' hb' hα'⟩,
    fun A' _ _ b' hb' hα' ↦ eval_compatiblePoly_of_inducedAssigning_eq hb A' b' hb' hα',
    fun hne ↦ natDegree_compatiblePoly_eq_of_pos hb (Nat.pos_of_ne_zero hne)⟩

/-- **Theorem 1.3 (`Assigningpolynomial-Express`)**: for any `{0, 1}`-assigning `\alpha` realized
by `b ∈ Z(G, A)` and any polynomial `P` satisfying Kochol's assigning-polynomial specification
for `(G, \alpha)`,
`P = ∑_{S ⊆ E(G), G - S b-compatible} (-1)^{|S|} X^{m(G - S)}`. -/
theorem isAssigningPoly_eq_sum_isBCompatible [Finite V(G)] [Finite E(G)]
    {α₀ : Assigning G} {P : Polynomial ℤ} (hP : IsAssigningPoly G α₀ P)
    {A : Type w} [AddCommGroup A] [Finite A] {b : V(G) → A}
    (hb : IsBCompatible G b) (hα : inducedAssigning G b = α₀) :
    P = compatiblePoly G b := by
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite A
  classical
  have hP' := (isAssigningPoly_def G α₀ P).mp hP
  have hbase : ∃ (A₀ : Type) (_ : AddCommGroup A₀) (_ : Fintype A₀) (b₀ : V(G) → A₀),
      2 ≤ Fintype.card A₀ ∧ IsBCompatible G b₀ ∧ inducedAssigning G b₀ = α₀ := by
    by_cases hcard : 2 ≤ Fintype.card A
    · have : Small.{0} A := Small.mk' (Fintype.equivFin A)
      let e : Shrink.{0} A ≃+ A := Shrink.addEquiv
      let _ : Fintype (Shrink.{0} A) := Fintype.ofEquiv A e.symm.toEquiv
      refine ⟨Shrink.{0} A, inferInstance, inferInstance, e.symm ∘ b, ?_, ?_, ?_⟩
      · rwa [Fintype.card_congr e.toEquiv]
      · rw [isBCompatible_def] at hb ⊢; exact hb.map e.symm.toAddMonoidHom
      · rw [← hα]; exact inducedAssigning_map_of_injective e.symm.toAddMonoidHom e.symm.injective b
    · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hb0 : b = 0 := funext fun v ↦ Subsingleton.elim _ _
      have hα0 : α₀ = 0 := by rw [← hα, hb0, inducedAssigning_zero]
      refine ⟨ZMod 2, inferInstance, inferInstance, 0, by rw [ZMod.card],
        isBCompatible_zero G, by rw [hα0, inducedAssigning_zero]⟩
  obtain ⟨A₀, _, _, b₀, hA₀_card, hb₀, hα₀⟩ := hbase
  have hcompat_eq : compatiblePoly G b = compatiblePoly G b₀ := by
    rw [compatiblePoly_eq_sum, compatiblePoly_eq_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isBCompatibleSub_iff_of_inducedAssigning_eq hb hb₀ (hα.trans hα₀.symm) S
  rw [hcompat_eq]
  let m := G.cyclomaticNumber
  let Ai : ℕ → Type := fun i ↦ (Fin (i + 1) → A₀)
  let bi : ∀ i : ℕ, V(G) → Ai i := fun i v j ↦ if j.1 = 0 then b₀ v else 0
  have hbi_compat : ∀ i : ℕ, IsBCompatible G (bi i) := fun i ↦ by
    rw [isBCompatible_def, G.isLocallyZeroSum_def]
    intro C
    dsimp only [Ai]
    ext j
    rw [Finset.sum_apply, Pi.zero_apply]
    dsimp only [bi]
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      exact (G.isLocallyZeroSum_def b₀).mp ((isBCompatible_def G b₀).mp hb₀) C
    · simp [hj]
  have hbi_alpha : ∀ i : ℕ, inducedAssigning G (bi i) = α₀ := fun i ↦ by
    rw [← hα₀]
    ext X
    by_cases h0 : sumOnSub G b₀ X.1 = 0
    · have h0i : sumOnSub G (bi i) X.1 = 0 := by
        dsimp only [Ai]
        ext j
        rw [sumOnSub_def, Finset.sum_apply, Pi.zero_apply]
        dsimp only [bi]
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte]
          rw [sumOnSub_def] at h0
          exact h0
        · simp [hj]
      rw [(inducedAssigning_apply_eq_zero_iff (bi i) X).mpr h0i,
        (inducedAssigning_apply_eq_zero_iff b₀ X).mpr h0]
    · have h0i : sumOnSub G (bi i) X.1 ≠ 0 := fun h ↦ h0 <| by
        have := congrFun h ⟨0, Nat.zero_lt_succ i⟩
        rw [sumOnSub_def, Finset.sum_apply, Pi.zero_apply] at this
        rw [sumOnSub_def]
        simpa [bi] using this
      rw [(inducedAssigning_apply_eq_one_iff (bi i) X).mpr h0i,
        (inducedAssigning_apply_eq_one_iff b₀ X).mpr h0]
  let pts : Fin (m + 1) → ℤ := fun i ↦ (Fintype.card (Ai i.1) : ℤ)
  have hpts_inj : Function.Injective pts := by
    have hpow : ∀ i : ℕ, Fintype.card (Ai i) = Fintype.card A₀ ^ (i + 1) := fun i ↦ by
      simp [Ai, Fintype.card_fin]
    have hlt_pow : StrictMono fun i : ℕ ↦ Fintype.card A₀ ^ (i + 1) :=
      strictMono_nat_of_lt_succ fun i ↦ Nat.pow_lt_pow_right hA₀_card (Nat.lt_succ_self (i + 1))
    intro i j h
    dsimp only [pts] at h
    have hnat : Fintype.card (Ai i.1) = Fintype.card (Ai j.1) := by exact_mod_cast h
    rw [hpow i.1, hpow j.1] at hnat
    exact Fin.ext (hlt_pow.injective hnat)
  have heval_eq : ∀ i : Fin (m + 1),
      (P - compatiblePoly G b₀).eval (pts i) = 0 := fun i ↦ by
    rw [Polynomial.eval_sub, sub_eq_zero]
    dsimp only [pts]
    rw [hP'.2 (Ai i.1) (bi i.1) (hbi_compat i.1) (hbi_alpha i.1),
      ← eval_compatiblePoly_of_inducedAssigning_eq hb₀ (Ai i.1) (bi i.1)
        (hbi_compat i.1) ((hbi_alpha i.1).trans hα₀.symm)]
  have hdeg_lt : (P - compatiblePoly G b₀).natDegree < (Finset.univ.image pts).card := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.natDegree_sub_le P (compatiblePoly G b₀)).trans_lt
      (Nat.lt_succ_of_le (max_le hP'.1 (natDegree_compatiblePoly_le b₀)))
  exact sub_eq_zero.mp
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - compatiblePoly G b₀)
      (Finset.univ.image pts)
      (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact heval_eq i)
      hdeg_lt)

/-- **Theorem 1.3 (`Assigningpolynomial-Express`)** instantiated at the canonical assigning
polynomial `assigningPoly G \alpha`. -/
theorem assigningPoly_eq_sum_isBCompatible [Finite V(G)] [Finite E(G)] {A : Type w}
    [AddCommGroup A] [Finite A] {b : V(G) → A} (hb : IsBCompatible G b) :
    assigningPoly G (inducedAssigning G b) = compatiblePoly G b := by
  obtain ⟨P, hP, -⟩ := exists_assigning_polynomial.{u, v, w, 0} hb
  exact isAssigningPoly_eq_sum_isBCompatible (isAssigningPoly_assigningPoly ⟨P, hP⟩) hb rfl

end AssigningPolynomials

end Papers.arxiv_2409_09634
