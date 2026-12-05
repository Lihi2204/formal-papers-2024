module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import Papers.arxiv_2412_18595.OptimalFullCrossing

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Convex.PathConnected
import Papers.arxiv_2412_18595.FaceAvoidancePath

/-!
# Locally Maximal Perimeter-Edge Redrawing and Skeleton Connectivity

This module proves Lemma 4.3 (`\label{lem:connected_skeleton}`) for locally maximal $1$-plane
drawings in `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Section 4.1) under
standard Lean axioms: every finite connected locally maximal $1$-plane drawing can be redrawn
without adding crossings (preserving local maximality) so that its skeleton is connected.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1,
Lemma 4.3 L818–828).
-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

section SkeletonConnectivity

variable {V : Type*}

private lemma mem_crossingBallQuadrant_iff (i : Fin 4) (w : Metric.ball (0 : ℂ) 1) :
    w ∈ crossingBallQuadrant i ↔
      match i with
      | 0 => 0 < (w : ℂ).re ∧ 0 < (w : ℂ).im
      | 1 => (w : ℂ).re < 0 ∧ 0 < (w : ℂ).im
      | 2 => (w : ℂ).re < 0 ∧ (w : ℂ).im < 0
      | 3 => 0 < (w : ℂ).re ∧ (w : ℂ).im < 0 := by
  fin_cases i <;> rfl

private lemma isPreconnected_crossingBallQuadrant' (i : Fin 4) :
    IsPreconnected (crossingBallQuadrant i) := by
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
  have hEq : ((↑) '' crossingBallQuadrant i : Set ℂ) =
      Metric.ball (0 : ℂ) 1 ∩
        match i with
        | 0 => {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}
        | 1 => {z : ℂ | z.re < 0} ∩ {z : ℂ | 0 < z.im}
        | 2 => {z : ℂ | z.re < 0} ∩ {z : ℂ | z.im < 0}
        | 3 => {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.im < 0} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_crossingBallQuadrant_iff] at hw
      fin_cases i <;> exact ⟨w.2, hw⟩
    · rintro ⟨hzb, hz⟩
      refine ⟨⟨z, hzb⟩, ?_, rfl⟩
      rw [mem_crossingBallQuadrant_iff]
      fin_cases i <;> exact hz
  rw [hEq]
  refine ((convex_ball (0 : ℂ) 1).inter ?_).isPreconnected
  fin_cases i
  · exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_lt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_gt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_lt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.imLm.isLinear 0)
  · exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.imLm.isLinear 0)

private abbrev triExtGraph {W : Type*} (G₀ : SimpleGraph W) (v₀ : W) : SimpleGraph (W ⊕ Bool) where
  Adj p q := match p, q with
    | Sum.inl r₁, Sum.inl r₂ => G₀.Adj r₁ r₂
    | Sum.inl r, Sum.inr _ => r = v₀
    | Sum.inr _, Sum.inl r => r = v₀
    | Sum.inr b₁, Sum.inr b₂ => b₁ ≠ b₂
  symm := ⟨fun p q h ↦ by
    cases p <;> cases q
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun p h ↦ by
    cases p
    · exact G₀.loopless.irrefl _ h
    · exact h rfl⟩

private abbrev triExtVertex {W : Type*} (ν₀ : W → ℂ) (z₁ z₂ : ℂ) : W ⊕ Bool → ℂ :=
  Sum.elim ν₀ fun b ↦ cond b z₂ z₁

private noncomputable abbrev triExtArc {W : Type*} {G₀ : SimpleGraph W} {v₀ : W} {ν₀ : W → ℂ}
    {z₁ z₂ : ℂ} (γ₀ : ∀ ⦃p q : W⦄, G₀.Adj p q → _root_.Path (ν₀ p) (ν₀ q))
    (α₀₁ : _root_.Path (ν₀ v₀) z₁) (α₀₂ : _root_.Path (ν₀ v₀) z₂) (α₁₂ : _root_.Path z₁ z₂) :
    ∀ ⦃p q : W ⊕ Bool⦄, (triExtGraph G₀ v₀).Adj p q →
      _root_.Path (triExtVertex ν₀ z₁ z₂ p) (triExtVertex ν₀ z₁ z₂ q)
  | Sum.inl _, Sum.inl _, h => γ₀ h
  | Sum.inl _, Sum.inr false, h => α₀₁.cast (congrArg ν₀ h.symm) rfl
  | Sum.inl _, Sum.inr true, h => α₀₂.cast (congrArg ν₀ h.symm) rfl
  | Sum.inr false, Sum.inl _, h => α₀₁.symm.cast rfl (congrArg ν₀ h.symm)
  | Sum.inr true, Sum.inl _, h => α₀₂.symm.cast rfl (congrArg ν₀ h.symm)
  | Sum.inr false, Sum.inr false, h => (h rfl).elim
  | Sum.inr false, Sum.inr true, _ => α₁₂
  | Sum.inr true, Sum.inr false, _ => α₁₂.symm
  | Sum.inr true, Sum.inr true, h => (h rfl).elim

private lemma isPlanarDrawing_triExtGraph {W : Type*} {G₀ : SimpleGraph W} {v₀ : W} {ν₀ : W → ℂ}
    {z₁ z₂ : ℂ} {γ₀ : ∀ ⦃p q : W⦄, G₀.Adj p q → _root_.Path (ν₀ p) (ν₀ q)}
    (hD₀ : G₀.IsPlanarDrawing ν₀ γ₀)
    {α₀₁ : _root_.Path (ν₀ v₀) z₁} {α₀₂ : _root_.Path (ν₀ v₀) z₂} {α₁₂ : _root_.Path z₁ z₂}
    (hz₁₂ : z₁ ≠ z₂)
    (hz₁_D₀ : z₁ ∉ G₀.planarDrawingSet ν₀ γ₀) (hz₂_D₀ : z₂ ∉ G₀.planarDrawingSet ν₀ γ₀)
    (h01_inj : Injective α₀₁) (h02_inj : Injective α₀₂) (h12_inj : Injective α₁₂)
    (h01_D₀ : ∀ t ∈ Ioo (0 : I) 1, α₀₁ t ∉ G₀.planarDrawingSet ν₀ γ₀)
    (h02_D₀ : ∀ t ∈ Ioo (0 : I) 1, α₀₂ t ∉ G₀.planarDrawingSet ν₀ γ₀)
    (h12_D₀ : ∀ t ∈ Ioo (0 : I) 1, α₁₂ t ∉ G₀.planarDrawingSet ν₀ γ₀)
    (hz₂_01 : z₂ ∉ α₀₁ '' Ioo (0 : I) 1) (hz₁_02 : z₁ ∉ α₀₂ '' Ioo (0 : I) 1)
    (h01_02 : Disjoint (α₀₁ '' Ioo (0 : I) 1) (α₀₂ '' Ioo (0 : I) 1))
    (h01_12 : Disjoint (α₀₁ '' Ioo (0 : I) 1) (α₁₂ '' Ioo (0 : I) 1))
    (h02_12 : Disjoint (α₀₂ '' Ioo (0 : I) 1) (α₁₂ '' Ioo (0 : I) 1)) :
    (triExtGraph G₀ v₀).IsPlanarDrawing (triExtVertex ν₀ z₁ z₂) (triExtArc γ₀ α₀₁ α₀₂ α₁₂) := by
  let D₀ := G₀.planarDrawingSet ν₀ γ₀
  have hr_D₀ : ∀ r : W, ν₀ r ∈ D₀ := fun r ↦ mem_planarDrawingSet_iff.mpr (Or.inl ⟨r, rfl⟩)
  have hend_notMem : ∀ {p q : ℂ} {α : _root_.Path p q}, Injective α →
      p ∉ α '' Ioo (0 : I) 1 ∧ q ∉ α '' Ioo (0 : I) 1 := fun {p q α} hinj ↦
    ⟨fun ⟨t, ht, hEq⟩ ↦ ht.1.ne' (hinj (hEq.trans α.source.symm)),
     fun ⟨t, ht, hEq⟩ ↦ ht.2.ne (hinj (hEq.trans α.target.symm))⟩
  have hsym_ioo : ∀ {p q : ℂ} (α : _root_.Path p q),
      α.symm '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := fun α ↦ by
    ext z; simp only [mem_image]
    refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨unitInterval.symm t, ⟨Subtype.mk_lt_mk.mpr
      (sub_pos.mpr (Subtype.mk_lt_mk.mp ht.2)), Subtype.mk_lt_mk.mpr
      (sub_lt_self _ (Subtype.mk_lt_mk.mp ht.1))⟩, h⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨unitInterval.symm t, ⟨Subtype.mk_lt_mk.mpr
      (sub_pos.mpr (Subtype.mk_lt_mk.mp ht.2)), Subtype.mk_lt_mk.mpr
      (sub_lt_self _ (Subtype.mk_lt_mk.mp ht.1))⟩, by simpa using h⟩⟩
  have hD₀_disj : ∀ {r₁ r₂ : W} (h₀ : G₀.Adj r₁ r₂) {S : Set ℂ},
      (∀ z ∈ S, z ∉ D₀) → Disjoint (γ₀ h₀ '' Ioo (0 : I) 1) S := fun {r₁ r₂} h₀ {S} hS ↦
    Set.disjoint_left.mpr fun _ ⟨t, _, hEq⟩ hzS ↦
      hS _ (hEq ▸ hzS) (mem_planarDrawingSet_iff.mpr (Or.inr ⟨r₁, r₂, h₀, mem_range_self t⟩))
  have harc_01 : (triExtArc γ₀ α₀₁ α₀₂ α₁₂ (p := Sum.inl v₀) (q := Sum.inr false) rfl : I → ℂ) =
      α₀₁ := rfl
  have harc_02 : (triExtArc γ₀ α₀₁ α₀₂ α₁₂ (p := Sum.inl v₀) (q := Sum.inr true) rfl : I → ℂ) =
      α₀₂ := rfl
  have harc_10 : (triExtArc γ₀ α₀₁ α₀₂ α₁₂ (p := Sum.inr false) (q := Sum.inl v₀) rfl : I → ℂ) =
      α₀₁.symm := rfl
  have harc_20 : (triExtArc γ₀ α₀₁ α₀₂ α₁₂ (p := Sum.inr true) (q := Sum.inl v₀) rfl : I → ℂ) =
      α₀₂.symm := rfl
  have harc_12 : ∀ h : (triExtGraph G₀ v₀).Adj (Sum.inr false) (Sum.inr true),
      (triExtArc γ₀ α₀₁ α₀₂ α₁₂ h : I → ℂ) = α₁₂ := fun _ ↦ rfl
  have harc_21 : ∀ h : (triExtGraph G₀ v₀).Adj (Sum.inr true) (Sum.inr false),
      (triExtArc γ₀ α₀₁ α₀₂ α₁₂ h : I → ℂ) = α₁₂.symm := fun _ ↦ rfl
  have harc_inl : ∀ {r₁ r₂ : W} (h : (triExtGraph G₀ v₀).Adj (Sum.inl r₁) (Sum.inl r₂)),
      (triExtArc γ₀ α₀₁ α₀₂ α₁₂ h : I → ℂ) = γ₀ h := fun _ ↦ rfl
  rw [isPlanarDrawing_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (r₁ | b₁) (r₂ | b₂) hEq
    · exact congrArg Sum.inl (hD₀.injective_vertex hEq)
    · cases b₂
      · change ν₀ r₁ = z₁ at hEq; exact (hz₁_D₀ (hEq ▸ hr_D₀ r₁)).elim
      · change ν₀ r₁ = z₂ at hEq; exact (hz₂_D₀ (hEq ▸ hr_D₀ r₁)).elim
    · cases b₁
      · change z₁ = ν₀ r₂ at hEq; exact (hz₁_D₀ (hEq.symm ▸ hr_D₀ r₂)).elim
      · change z₂ = ν₀ r₂ at hEq; exact (hz₂_D₀ (hEq.symm ▸ hr_D₀ r₂)).elim
    · cases b₁ <;> cases b₂ <;> first | rfl | exact (hz₁₂ hEq).elim | exact (hz₁₂ hEq.symm).elim
  · rintro (r₁ | b₁) (r₂ | b₂) h
    · exact hD₀.injective_arc h
    · subst h; cases b₂; exacts [h01_inj, h02_inj]
    · subst h; cases b₁
      exacts [(_root_.Path.injective_symm_iff _).mpr h01_inj,
        (_root_.Path.injective_symm_iff _).mpr h02_inj]
    · cases b₁ <;> cases b₂
      · exact (h rfl).elim
      · exact h12_inj
      · exact (_root_.Path.injective_symm_iff _).mpr h12_inj
      · exact (h rfl).elim
  · rintro (r₁ | b₁) (r₂ | b₂) h
    · exact hD₀.range_symm h
    · subst h; cases b₂ <;> exact _root_.Path.symm_range _
    · subst h; cases b₁ <;> exact (_root_.Path.symm_range _).symm
    · cases b₁ <;> cases b₂
      · exact (h rfl).elim
      · exact _root_.Path.symm_range _
      · exact (_root_.Path.symm_range _).symm
      · exact (h rfl).elim
  · rintro (r₁ | b₁) (r₂ | b₂) h (r | b) hmem
    · exact hD₀.vertex_notMem_image_Ioo h r hmem
    · obtain ⟨t, _, hEq⟩ := hmem
      have hD_mem : triExtVertex ν₀ z₁ z₂ (Sum.inr b) ∈ D₀ :=
        hEq ▸ mem_planarDrawingSet_iff.mpr (Or.inr ⟨r₁, r₂, h, mem_range_self t⟩)
      cases b; exacts [hz₁_D₀ hD_mem, hz₂_D₀ hD_mem]
    · subst h; obtain ⟨t, ht, hEq⟩ := hmem; cases b₂
      exacts [h01_D₀ t ht (hEq.symm ▸ hr_D₀ r), h02_D₀ t ht (hEq.symm ▸ hr_D₀ r)]
    · subst h; cases b₂ <;> cases b
      · exact (hend_notMem h01_inj).2 hmem
      · exact hz₂_01 hmem
      · exact hz₁_02 hmem
      · exact (hend_notMem h02_inj).2 hmem
    · subst h; cases b₁
      · rw [harc_10, hsym_ioo] at hmem; obtain ⟨t, ht, hEq⟩ := hmem
        exact h01_D₀ t ht (hEq.symm ▸ hr_D₀ r)
      · rw [harc_20, hsym_ioo] at hmem; obtain ⟨t, ht, hEq⟩ := hmem
        exact h02_D₀ t ht (hEq.symm ▸ hr_D₀ r)
    · subst h; cases b₁ <;> cases b
      · rw [harc_10, hsym_ioo] at hmem; exact (hend_notMem h01_inj).2 hmem
      · rw [harc_10, hsym_ioo] at hmem; exact hz₂_01 hmem
      · rw [harc_20, hsym_ioo] at hmem; exact hz₁_02 hmem
      · rw [harc_20, hsym_ioo] at hmem; exact (hend_notMem h02_inj).2 hmem
    · cases b₁ <;> cases b₂
      · exact (h rfl).elim
      · rw [harc_12] at hmem; obtain ⟨t, ht, hEq⟩ := hmem; exact h12_D₀ t ht (hEq.symm ▸ hr_D₀ r)
      · rw [harc_21, hsym_ioo] at hmem; obtain ⟨t, ht, hEq⟩ := hmem
        exact h12_D₀ t ht (hEq.symm ▸ hr_D₀ r)
      · exact (h rfl).elim
    · cases b₁ <;> cases b₂ <;> cases b
      all_goals try exact (h rfl).elim
      · rw [harc_12] at hmem; exact (hend_notMem h12_inj).1 hmem
      · rw [harc_12] at hmem; exact (hend_notMem h12_inj).2 hmem
      · rw [harc_21, hsym_ioo] at hmem; exact (hend_notMem h12_inj).1 hmem
      · rw [harc_21, hsym_ioo] at hmem; exact (hend_notMem h12_inj).2 hmem
  · rintro (r₁ | b₁) (r₂ | b₂) (r₃ | b₃) (r₄ | b₄) h₁ h₂ hne
    · exact hD₀.disjoint_image_Ioo h₁ h₂ fun h ↦ hne (by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap])
    · subst h₂; rw [harc_inl]; cases b₄
      · rw [harc_01]; exact hD₀_disj h₁ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h01_D₀ t ht
      · rw [harc_02]; exact hD₀_disj h₁ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h02_D₀ t ht
    · subst h₂; rw [harc_inl]; cases b₃
      · rw [harc_10, hsym_ioo]; exact hD₀_disj h₁ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h01_D₀ t ht
      · rw [harc_20, hsym_ioo]; exact hD₀_disj h₁ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h02_D₀ t ht
    · rw [harc_inl]; cases b₃ <;> cases b₄
      · exact (h₂ rfl).elim
      · rw [harc_12]; exact hD₀_disj h₁ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h12_D₀ t ht
      · rw [harc_21, hsym_ioo]; exact hD₀_disj h₁ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h12_D₀ t ht
      · exact (h₂ rfl).elim
    · subst h₁; rw [harc_inl]; cases b₂
      · rw [harc_01]; exact Disjoint.symm (hD₀_disj h₂ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h01_D₀ t ht)
      · rw [harc_02]; exact Disjoint.symm (hD₀_disj h₂ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h02_D₀ t ht)
    · subst h₁ h₂; cases b₂ <;> cases b₄
      · exact (hne rfl).elim
      · exact h01_02
      · exact h01_02.symm
      · exact (hne rfl).elim
    · subst h₁ h₂; cases b₂ <;> cases b₃
      · exact (hne Sym2.eq_swap).elim
      · rw [harc_01, harc_20, hsym_ioo]; exact h01_02
      · rw [harc_02, harc_10, hsym_ioo]; exact h01_02.symm
      · exact (hne Sym2.eq_swap).elim
    · subst h₁; cases b₂ <;> cases b₃ <;> cases b₄
      all_goals try exact (h₂ rfl).elim
      · rw [harc_01, harc_12]; exact h01_12
      · rw [harc_01, harc_21, hsym_ioo]; exact h01_12
      · rw [harc_02, harc_12]; exact h02_12
      · rw [harc_02, harc_21, hsym_ioo]; exact h02_12
    · subst h₁; rw [harc_inl]; cases b₁
      · rw [harc_10, hsym_ioo]
        exact Disjoint.symm (hD₀_disj h₂ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h01_D₀ t ht)
      · rw [harc_20, hsym_ioo]
        exact Disjoint.symm (hD₀_disj h₂ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h02_D₀ t ht)
    · subst h₁ h₂; cases b₁ <;> cases b₄
      · exact (hne Sym2.eq_swap).elim
      · rw [harc_10, harc_02, hsym_ioo]; exact h01_02
      · rw [harc_20, harc_01, hsym_ioo]; exact h01_02.symm
      · exact (hne Sym2.eq_swap).elim
    · subst h₁ h₂; cases b₁ <;> cases b₃
      · exact (hne rfl).elim
      · rw [harc_10, harc_20, hsym_ioo, hsym_ioo]; exact h01_02
      · rw [harc_20, harc_10, hsym_ioo, hsym_ioo]; exact h01_02.symm
      · exact (hne rfl).elim
    · subst h₁; cases b₁ <;> cases b₃ <;> cases b₄
      all_goals try exact (h₂ rfl).elim
      · rw [harc_10, harc_12, hsym_ioo]; exact h01_12
      · rw [harc_10, harc_21, hsym_ioo, hsym_ioo]; exact h01_12
      · rw [harc_20, harc_12, hsym_ioo]; exact h02_12
      · rw [harc_20, harc_21, hsym_ioo, hsym_ioo]; exact h02_12
    · rw [harc_inl]; cases b₁ <;> cases b₂
      · exact (h₁ rfl).elim
      · rw [harc_12]; exact Disjoint.symm (hD₀_disj h₂ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h12_D₀ t ht)
      · rw [harc_21, hsym_ioo]
        exact Disjoint.symm (hD₀_disj h₂ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ h12_D₀ t ht)
      · exact (h₁ rfl).elim
    · subst h₂; cases b₁ <;> cases b₂ <;> cases b₄
      all_goals try exact (h₁ rfl).elim
      · rw [harc_12, harc_01]; exact h01_12.symm
      · rw [harc_12, harc_02]; exact h02_12.symm
      · rw [harc_21, harc_01, hsym_ioo]; exact h01_12.symm
      · rw [harc_21, harc_02, hsym_ioo]; exact h02_12.symm
    · subst h₂; cases b₁ <;> cases b₂ <;> cases b₃
      all_goals try exact (h₁ rfl).elim
      · rw [harc_12, harc_10, hsym_ioo]; exact h01_12.symm
      · rw [harc_12, harc_20, hsym_ioo]; exact h02_12.symm
      · rw [harc_21, harc_10, hsym_ioo, hsym_ioo]; exact h01_12.symm
      · rw [harc_21, harc_20, hsym_ioo, hsym_ioo]; exact h02_12.symm
    · cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> simp at h₁ h₂ hne

private lemma exists_onePlaneDrawing_replace_edge [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {a b : V} (hab : G.Adj a b) (hcross_ab : IsCrossedEdge G ν γ s(a, b))
    {β : _root_.Path (ν a) (ν b)} (hβ_inj : Injective β)
    (hβ_ioo : β '' Ioo (0 : I) 1 ⊆
      ((G.deleteEdges {s(a, b)}).planarDrawingSet ν (fun _ _ h ↦ γ (deleteEdges_le _ h)))ᶜ) :
    ∃ (γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsOnePlaneDrawing G ν γ' ∧
      (∀ p : Sym2 (Sym2 V), G.EdgePairCrosses ν γ' p → G.EdgePairCrosses ν γ p) ∧
      (crossingPairs G ν γ').ncard < (crossingPairs G ν γ).ncard := by
  classical
  let γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) := fun u v h ↦
    if huv : u = a ∧ v = b then
      β.cast (congrArg ν huv.1) (congrArg ν huv.2)
    else if hvu : u = b ∧ v = a then
      β.symm.cast (congrArg ν hvu.1) (congrArg ν hvu.2)
    else γ h
  have hγ'_ne : ∀ {u v : V} (h : G.Adj u v), s(u, v) ≠ s(a, b) → γ' h = γ h := by
    intro u v h hne
    have h1 : ¬ (u = a ∧ v = b) := fun ⟨hu, hv⟩ ↦ hne (by rw [hu, hv])
    have h2 : ¬ (u = b ∧ v = a) := fun ⟨hu, hv⟩ ↦ hne (by rw [hu, hv, Sym2.eq_swap])
    simp [γ', h1, h2]
  have hβ_symm_ioo : β.symm '' Ioo (0 : I) 1 = β '' Ioo (0 : I) 1 := by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
      ((_root_.Path.injective_symm_iff β).mpr hβ_inj),
      ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hβ_inj, _root_.Path.symm_range, pair_comm]
  have hcoe_cast : ∀ {x y x' y' : ℂ} (p : _root_.Path x y) (hx : x' = x) (hy : y' = y),
      (p.cast hx hy : I → ℂ) = p := fun _ _ _ ↦ rfl
  have hba_ne : ¬ (b = a ∧ a = b) := fun ⟨hba, _⟩ ↦ hab.ne hba.symm
  have hγ'_eq : ∀ {u v : V} (h : G.Adj u v),
      s(u, v) = s(a, b) → γ' h '' Ioo (0 : I) 1 = β '' Ioo (0 : I) 1 := by
    intro u v h heq
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · dsimp only [γ']; rw [dite_eq_left_of_eq_true (eq_true ⟨hu, hv⟩), hcoe_cast]
    · dsimp only [γ']
      rw [dite_eq_right_of_eq_false (eq_false (fun ⟨h1, h2⟩ ↦ hba_ne ⟨hu ▸ h1, hv ▸ h2⟩)),
        dite_eq_left_of_eq_true (eq_true ⟨hu, hv⟩), hcoe_cast, hβ_symm_ioo]
  have hβ_disj_other : ∀ {u v : V} (h : G.Adj u v), s(u, v) ≠ s(a, b) →
      Disjoint (β '' Ioo (0 : I) 1) (γ h '' Ioo (0 : I) 1) := fun h hne ↦
    Set.disjoint_left.mpr fun _ hzβ hzγ ↦ hβ_ioo hzβ
      (mem_planarDrawingSet_iff.mpr
        (Or.inr ⟨_, _, deleteEdges_adj.mpr ⟨h, hne⟩, image_subset_range _ _ hzγ⟩))
  have hpair_disj_ab : ∀ {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → (s(u₁, v₁) = s(a, b) ∨ s(u₂, v₂) = s(a, b)) →
      Disjoint (γ' h₁ '' Ioo (0 : I) 1) (γ' h₂ '' Ioo (0 : I) 1) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne hor
    rcases hor with he₁ | he₂
    · rw [hγ'_eq h₁ he₁, hγ'_ne h₂ (he₁ ▸ hne).symm]
      exact hβ_disj_other h₂ (he₁ ▸ hne).symm
    · rw [hγ'_ne h₁ (he₂ ▸ hne), hγ'_eq h₂ he₂]
      exact (hβ_disj_other h₁ (he₂ ▸ hne)).symm
  have hgood' : G.IsGoodDrawing ν γ' := by
    rw [isGoodDrawing_iff]
    refine ⟨hD.isGoodDrawing.injective_vertex, ?_, ?_, ?_, ?_⟩
    · intro u v h
      by_cases huv : u = a ∧ v = b
      · dsimp only [γ']; rw [dite_eq_left_of_eq_true (eq_true huv), hcoe_cast]; exact hβ_inj
      · by_cases hvu : u = b ∧ v = a
        · dsimp only [γ']
          rw [dite_eq_right_of_eq_false (eq_false huv),
            dite_eq_left_of_eq_true (eq_true hvu), hcoe_cast]
          exact (_root_.Path.injective_symm_iff β).mpr hβ_inj
        · dsimp only [γ']
          rw [dite_eq_right_of_eq_false (eq_false huv),
            dite_eq_right_of_eq_false (eq_false hvu)]
          exact hD.isGoodDrawing.injective_arc h
    · intro u v h
      by_cases he : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · simp [γ', hu, hv, hba_ne, _root_.Path.symm_range]
        · simp [γ', hu, hv, hba_ne, _root_.Path.symm_range]
      · rw [hγ'_ne h.symm (Sym2.eq_swap.trans_ne he), hγ'_ne h he]
        exact hD.isGoodDrawing.range_symm h
    · intro u v h w
      by_cases he : s(u, v) = s(a, b)
      · rw [hγ'_eq h he]
        exact fun hzβ ↦ hβ_ioo hzβ (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, rfl⟩))
      · rw [hγ'_ne h he]; exact hD.isGoodDrawing.vertex_notMem_image_Ioo h w
    · intro u v u' v' h h' hne hinc
      by_cases he : s(u, v) = s(a, b) ∨ s(u', v') = s(a, b)
      · exact hpair_disj_ab h h' hne he
      · push Not at he; rw [hγ'_ne h he.1, hγ'_ne h' he.2]
        exact hD.isGoodDrawing.disjoint_image_Ioo_of_incident h h' hne hinc
  have hsimple' : G.IsSimpleDrawing ν γ' := by
    rw [isSimpleDrawing_iff]
    refine ⟨hgood', ?_, ?_⟩
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      by_cases he : s(u₁, v₁) = s(a, b) ∨ s(u₂, v₂) = s(a, b)
      · rw [Set.disjoint_iff_inter_eq_empty.mp (hpair_disj_ab h₁ h₂ hne he)]
        exact Set.finite_empty
      · push Not at he; rw [hγ'_ne h₁ he.1, hγ'_ne h₂ he.2]
        exact hD.isSimpleDrawing.2.1 h₁ h₂ hne
    · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
      by_cases he12 : s(u₁, v₁) = s(a, b) ∨ s(u₂, v₂) = s(a, b)
      · rw [Set.disjoint_iff_inter_eq_empty.mp (hpair_disj_ab h₁ h₂ h12 he12), empty_inter]
      · by_cases he3 : s(u₃, v₃) = s(a, b)
        · rw [inter_assoc, Set.disjoint_iff_inter_eq_empty.mp
            (hpair_disj_ab h₂ h₃ h23 (Or.inr he3)), inter_empty]
        · push Not at he12; rw [hγ'_ne h₁ he12.1, hγ'_ne h₂ he12.2, hγ'_ne h₃ he3]
          exact hD.isSimpleDrawing.2.2 h₁ h₂ h₃ h12 h13 h23
  have hD' : IsOnePlaneDrawing G ν γ' := by
    rw [isOnePlaneDrawing_iff]
    refine ⟨hsimple', ?_, ?_⟩
    · intro u v h
      by_cases he : s(u, v) = s(a, b)
      · refine Set.subsingleton_of_forall_eq (s(a, b), 0) fun q hq ↦ ?_
        obtain ⟨u', v', h', _, hne, hz⟩ := hq
        exact (Set.disjoint_left.mp (hpair_disj_ab h h' hne (Or.inl he)) hz.1 hz.2).elim
      · refine (hD.subsingleton_crossingIncidences h).anti fun q hq ↦ ?_
        obtain ⟨u', v', h', hq1, hne, hz⟩ := hq
        have he' : s(u', v') ≠ s(a, b) := fun hEq ↦
          Set.disjoint_left.mp (hpair_disj_ab h h' hne (Or.inr hEq)) hz.1 hz.2
        rw [hγ'_ne h he, hγ'_ne h' he'] at hz
        exact ⟨u', v', h', hq1, hne, hz⟩
    · intro u v u' v' h h' z hne hz
      have he : ¬ (s(u, v) = s(a, b) ∨ s(u', v') = s(a, b)) := fun hor ↦
        Set.disjoint_left.mp (hpair_disj_ab h h' hne hor) hz.1 hz.2
      push Not at he; rw [hγ'_ne h he.1, hγ'_ne h' he.2] at hz ⊢
      exact hD.arcsCrossAt h h' hne hz
  have hcross_sub : ∀ p : Sym2 (Sym2 V), G.EdgePairCrosses ν γ' p → G.EdgePairCrosses ν γ p := by
    rintro p ⟨u, v, u', v', h, h', rfl, hne, z, hz⟩
    have he : ¬ (s(u, v) = s(a, b) ∨ s(u', v') = s(a, b)) := fun hor ↦
      Set.disjoint_left.mp (hpair_disj_ab h h' hne hor) hz.1 hz.2
    push Not at he; rw [hγ'_ne h he.1, hγ'_ne h' he.2] at hz
    exact ⟨u, v, u', v', h, h', rfl, hne, z, hz⟩
  refine ⟨γ', hD', hcross_sub, Set.ncard_lt_ncard
    ⟨fun p hp ↦ hcross_sub p hp, fun hrev ↦ ?_⟩ (Set.toFinite _)⟩
  obtain ⟨e', hp_ab⟩ := hcross_ab
  obtain ⟨u, v, u', v', h, h', hpeq, hne, z, hz⟩ := hrev hp_ab
  have hor : s(u, v) = s(a, b) ∨ s(u', v') = s(a, b) := by
    rcases Sym2.eq_iff.mp hpeq with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [Or.inl h1.symm, Or.inr h1.symm]
  exact Set.disjoint_left.mp (hpair_disj_ab h h' hne hor) hz.1 hz.2

/-- **Single-step rerouting of a crossed cross-edge in a $1$-plane drawing**: if `x` is a crossing
of `e₁` and `e₂` and `s(a, b)` (`a ∈ e₁`, `b ∈ e₂`) is a crossed edge of `G`, then `s(a, b)` can be
redrawn as an uncrossed arc avoiding all other vertices and edges of `G`, strictly decreasing the
number of crossing pairs while preserving all remaining crossings. -/
private lemma exists_reroute_perimeter_edge [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {x : Crossing G ν γ} {e₁ e₂ : Sym2 V} (hx_eq : x.1 = s(e₁, e₂))
    {a b : V} (ha : a ∈ e₁) (hb : b ∈ e₂) (hab : G.Adj a b)
    (hcross_ab : IsCrossedEdge G ν γ s(a, b)) :
    ∃ (γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsOnePlaneDrawing G ν γ' ∧
      (∀ p : Sym2 (Sym2 V), G.EdgePairCrosses ν γ' p → G.EdgePairCrosses ν γ p) ∧
      (crossingPairs G ν γ').ncard < (crossingPairs G ν γ).ncard := by
  classical
  have hx_pair : G.EdgePairCrosses ν γ s(e₁, e₂) := hx_eq ▸ x.2
  have hnot_x : s(a, b) ∉ x.1 := by
    rw [hx_eq, Sym2.mem_iff]
    rintro (h1 | h2)
    · exact hD.isGoodDrawing.disjoint_of_edgePairCrosses hx_pair b
        ⟨h1 ▸ Sym2.mem_mk_right a b, hb⟩
    · exact hD.isGoodDrawing.disjoint_of_edgePairCrosses hx_pair a
        ⟨ha, h2 ▸ Sym2.mem_mk_left a b⟩
  let H := G.deleteEdges {s(a, b)}
  let γH : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v) := fun _ _ h ↦ γ (deleteEdges_le _ h)
  have hDH : IsOnePlaneDrawing H ν γH := hD.mono (deleteEdges_le _)
  have hxH_pf : H.EdgePairCrosses ν γH x.1 := by
    obtain ⟨u₀, u₂, u₁, u₃, h02, h13, hxeq, hne, z, hz⟩ := x.2
    exact ⟨u₀, u₂, u₁, u₃,
      deleteEdges_adj.mpr ⟨h02, fun h ↦ hnot_x (hxeq ▸ h ▸ Sym2.mem_mk_left _ _)⟩,
      deleteEdges_adj.mpr ⟨h13, fun h ↦ hnot_x (hxeq ▸ h ▸ Sym2.mem_mk_right _ _)⟩,
      hxeq, hne, z, hz⟩
  let xH : Crossing H ν γH := ⟨x.1, hxH_pf⟩
  obtain ⟨C⟩ := hDH.exists_localCrossingChart xH
  have ha_end : a ∈ crossingEndpoints xH.1 := ⟨e₁, hx_eq ▸ Sym2.mem_mk_left _ _, ha⟩
  have hb_end : b ∈ crossingEndpoints xH.1 := ⟨e₂, hx_eq ▸ Sym2.mem_mk_right _ _, hb⟩
  let PH := planarizationGraph H ν γH
  let νP := planarizationVertex hDH
  let γP := planarizationArc hDH
  have hDP : PH.IsPlanarDrawing νP γP := hDH.isPlanarDrawing_planarization
  let S₀ : Set (V ⊕ Crossing H ν γH) := {r | PH.Reachable (Sum.inr xH) r}
  have hS₀_closed : ∀ ⦃p q⦄, PH.Adj p q → (p ∈ S₀ ↔ q ∈ S₀) := fun _ _ hpq ↦
    ⟨fun hp ↦ hp.trans hpq.reachable, fun hq ↦ hq.trans hpq.symm.reachable⟩
  let G₀ := PH.induce S₀
  let ν₀ : S₀ → ℂ := νP ∘ Subtype.val
  let γ₀ : ∀ ⦃p q : S₀⦄, G₀.Adj p q → _root_.Path (ν₀ p) (ν₀ q) := fun _ _ h ↦ γP h
  have hD₀ : G₀.IsPlanarDrawing ν₀ γ₀ := by
    rw [isPlanarDrawing_iff]
    exact ⟨hDP.injective_vertex.comp Subtype.val_injective,
      fun _ _ h ↦ hDP.injective_arc h,
      fun _ _ h ↦ hDP.range_symm h,
      fun _ _ h r ↦ hDP.vertex_notMem_image_Ioo h r.1,
      fun _ _ _ _ h₁ h₂ hne ↦ hDP.disjoint_image_Ioo h₁ h₂
        fun h ↦ hne (Sym2.map.injective Subtype.val_injective h)⟩
  have hx_S₀ : Sum.inr xH ∈ S₀ := .refl _
  have haP : PH.Adj (Sum.inr xH) (Sum.inl a) := ha_end
  have hbP : PH.Adj (Sum.inr xH) (Sum.inl b) := hb_end
  have ha_S₀ : Sum.inl a ∈ S₀ := haP.reachable
  have hb_S₀ : Sum.inl b ∈ S₀ := hbP.reachable
  have hG₀_conn : G₀.Connected := by
    have : Nonempty S₀ := ⟨⟨Sum.inr xH, hx_S₀⟩⟩
    refine ⟨fun r₁ r₂ ↦ ?_⟩
    have hr : ∀ r : S₀, G₀.Reachable ⟨Sum.inr xH, hx_S₀⟩ r := fun r ↦ by
      obtain ⟨w⟩ := r.2
      exact ⟨w.induce S₀ fun v hv ↦ by
        obtain ⟨w₁, _, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
        exact ⟨w₁⟩⟩
    exact (hr r₁).symm.trans (hr r₂)
  have hG₀_card2 : 2 ≤ Nat.card S₀ := by
    have hne : (⟨Sum.inr xH, hx_S₀⟩ : S₀) ≠ ⟨Sum.inl a, ha_S₀⟩ := fun h ↦
      Sum.inr_ne_inl (congrArg Subtype.val h)
    have : Nontrivial S₀ := ⟨⟨_, _, hne⟩⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr this
  let D_P := PH.planarDrawingSet νP γP
  let D₀ := G₀.planarDrawingSet ν₀ γ₀
  have hD₀_sub_DP : D₀ ⊆ D_P := fun z hz ↦ by
    rw [mem_planarDrawingSet_iff] at hz ⊢
    rcases hz with ⟨r, rfl⟩ | ⟨p, q, hpq, hz⟩
    exacts [Or.inl ⟨r.1, rfl⟩, Or.inr ⟨p.1, q.1, hpq, hz⟩]
  let D_rest : Set ℂ := (PH.induce S₀ᶜ).planarDrawingSet (νP ∘ Subtype.val) (fun _ _ h ↦ γP h)
  have hD_rest_cpt : IsCompact D_rest := isCompact_planarDrawingSet
  have hDP_eq_union : D_P = D₀ ∪ D_rest := by
    ext z; simp only [mem_union, D_P, D₀, D_rest, mem_planarDrawingSet_iff]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨p, q, hpq, hz⟩)
      · by_cases hr : r ∈ S₀
        exacts [Or.inl (Or.inl ⟨⟨r, hr⟩, rfl⟩), Or.inr (Or.inl ⟨⟨r, hr⟩, rfl⟩)]
      · by_cases hp : p ∈ S₀
        · exact Or.inl (Or.inr ⟨⟨p, hp⟩, ⟨q, (hS₀_closed hpq).mp hp⟩, hpq, hz⟩)
        · exact Or.inr (Or.inr ⟨⟨p, hp⟩, ⟨q, fun hq ↦ hp ((hS₀_closed hpq).mpr hq)⟩, hpq, hz⟩)
    · rintro ((⟨r, rfl⟩ | ⟨p, q, hpq, hz⟩) | (⟨r, rfl⟩ | ⟨p, q, hpq, hz⟩))
      exacts [Or.inl ⟨r.1, rfl⟩, Or.inr ⟨p.1, q.1, hpq, hz⟩,
        Or.inl ⟨r.1, rfl⟩, Or.inr ⟨p.1, q.1, hpq, hz⟩]
  have hD₀_disj_rest : Disjoint D₀ D_rest := Set.disjoint_left.mpr fun z hz0 hzr ↦ by
    rw [mem_planarDrawingSet_iff] at hz0 hzr
    rcases hz0 with ⟨r, rfl⟩ | ⟨p, q, hpq, hz0⟩
    · rcases hzr with ⟨r', hr'⟩ | ⟨p', q', hpq', hz'⟩
      · exact r'.2 (hDP.injective_vertex hr' ▸ r.2)
      · have hne1 : r.1 ≠ p'.1 := fun h ↦ p'.2 (h ▸ r.2)
        have hne2 : r.1 ≠ q'.1 := fun h ↦ q'.2 (h ▸ r.2)
        exact hDP.vertex_notMem_range hpq' hne1 hne2 hz'
    · rcases hzr with ⟨r', rfl⟩ | ⟨p', q', hpq', hz'⟩
      · have hne1 : r'.1 ≠ p.1 := fun h ↦ r'.2 (h ▸ p.2)
        have hne2 : r'.1 ≠ q.1 := fun h ↦ r'.2 (h ▸ q.2)
        exact hDP.vertex_notMem_range hpq hne1 hne2 hz0
      · exact Set.disjoint_left.mp (hDP.disjoint_range_of_disjoint_pair hpq hpq'
          (Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
            simp only [mem_insert_iff, mem_singleton_iff, Function.Embedding.coe_subtype]
              at hw1 hw2
            rcases hw1 with rfl | rfl <;> rcases hw2 with hw2 | hw2
            exacts [p'.2 (hw2 ▸ p.2), q'.2 (hw2 ▸ p.2),
              p'.2 (hw2 ▸ q.2), q'.2 (hw2 ▸ q.2)])) hz0 hz'
  -- Sample interior points `z_a, z_b ∈ C.U` along the radial arcs to `a` and `b`, and pick the
  -- common quadrant `j : Fin 4` whose closure contains both `z_a` and `z_b`.
  have hrad_pt : ∀ (v : V) (e : Sym2 V) (he : e ∈ xH.1) (hv : v ∈ e),
      ∃ (z : C.U), (z : ℂ) ∈ edgeInterior γP s(Sum.inr xH, Sum.inl v) ∧
        (C.φ z : ℂ) ≠ 0 ∧
        ((e = s(C.u₀, C.u₂) → (C.φ z : ℂ).im = 0) ∧
          (e = s(C.u₁, C.u₃) → (C.φ z : ℂ).re = 0)) := by
    intro v e he hv
    have hv_end : v ∈ crossingEndpoints xH.1 := ⟨e, he, hv⟩
    have hvP : PH.Adj (Sum.inr xH) (Sum.inl v) := hv_end
    have hopen0 : IsOpen {t : I | γP hvP t ∈ C.U} := C.isOpen_U.preimage (γP hvP).continuous
    have h0_in : (0 : I) ∈ {t : I | γP hvP t ∈ C.U} := by
      change γP hvP 0 ∈ C.U
      rw [(γP hvP).source]
      exact C.mem_U
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen0 0 h0_in
    let t₀ : I := ⟨min (ε / 2) (1 / 2), le_min (half_pos hε).le (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have ht₀_ioo : t₀ ∈ Ioo (0 : I) 1 := ⟨Subtype.mk_lt_mk.mpr (lt_min (half_pos hε) (by norm_num)),
      Subtype.mk_lt_mk.mpr ((min_le_right _ _).trans_lt (by norm_num))⟩
    have ht₀_dist : dist t₀ 0 < ε := by
      change dist (t₀ : ℝ) 0 < ε
      rw [Real.dist_0_eq_abs, abs_of_nonneg t₀.2.1]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    let z : C.U := ⟨γP hvP t₀, hball ht₀_dist⟩
    have hz_int : (z : ℂ) ∈ edgeInterior γP s(Sum.inr xH, Sum.inl v) := by
      rw [hDP.edgeInterior_mk hvP]
      exact ⟨t₀, ht₀_ioo, rfl⟩
    have hz_ne0 : (C.φ z : ℂ) ≠ 0 := fun h0 ↦ by
      have hz_eq : z = ⟨crossingPoint hDH xH, C.mem_U⟩ :=
        C.φ.injective (Subtype.ext (h0.trans C.map_crossingPoint.symm))
      have hsrc : γP hvP t₀ = γP hvP 0 := by
        rw [(γP hvP).source]; exact congrArg Subtype.val hz_eq
      exact ht₀_ioo.1.ne' (hDP.injective_arc hvP hsrc)
    let hadj_part : H.Adj v
        (existsUnique_crossing_partner_vertex hDH.isGoodDrawing xH hv_end).choose :=
      (existsUnique_crossing_partner_vertex hDH.isGoodDrawing xH hv_end).choose_spec.1.1
    have hz_rng : (z : ℂ) ∈ range (γH hadj_part) := by
      change (crossingHalfArc hDH v xH hv_end).symm t₀ ∈ _
      rw [crossingHalfArc_def]
      exact ⟨_, rfl⟩
    have hrng_mk : ∀ {x₁ y₁ x₂ y₂ : V} (h₁ : H.Adj x₁ y₁) (h₂ : H.Adj x₂ y₂),
        s(x₁, y₁) = s(x₂, y₂) → range (γH h₁) = range (γH h₂) := fun h₁ h₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, (hDH.isGoodDrawing.range_symm h₁).symm]
    have he_eq : s(v, (existsUnique_crossing_partner_vertex
        hDH.isGoodDrawing xH hv_end).choose) = e := by
      have hm := (existsUnique_crossing_partner_vertex
        hDH.isGoodDrawing xH hv_end).choose_spec.1.2
      obtain ⟨e', hxeq⟩ := Sym2.mem_iff_exists.mp he
      have hx_p : H.EdgePairCrosses ν γH s(e, e') := by rw [← hxeq]; exact xH.2
      have hm' : s(v, (existsUnique_crossing_partner_vertex
          hDH.isGoodDrawing xH hv_end).choose) ∈ s(e, e') := by rwa [← hxeq]
      rcases Sym2.mem_iff.mp hm' with h1 | h2
      · exact h1
      · have hv_e' : v ∈ e' := by rw [← h2]; exact Sym2.mem_mk_left v _
        exact (hDH.isGoodDrawing.disjoint_of_edgePairCrosses hx_p v ⟨hv, hv_e'⟩).elim
    refine ⟨z, hz_int, hz_ne0,
      fun he02 ↦
        (C.mem_range_02_iff z).mp (hrng_mk hadj_part C.adj_02 (he_eq.trans he02) ▸ hz_rng),
      fun he13 ↦
        (C.mem_range_13_iff z).mp (hrng_mk hadj_part C.adj_13 (he_eq.trans he13) ▸ hz_rng)⟩
  obtain ⟨za, hza_int, hza_ne0, hza_ax⟩ :=
    hrad_pt a e₁ (hx_eq ▸ Sym2.mem_mk_left _ _) ha
  obtain ⟨zb, hzb_int, hzb_ne0, hzb_ax⟩ :=
    hrad_pt b e₂ (hx_eq ▸ Sym2.mem_mk_right _ _) hb
  have haxes_pair : ((C.φ za : ℂ).im = 0 ∧ (C.φ zb : ℂ).re = 0) ∨
      ((C.φ zb : ℂ).im = 0 ∧ (C.φ za : ℂ).re = 0) := by
    have hpair_eq : s(e₁, e₂) = s(s(C.u₀, C.u₂), s(C.u₁, C.u₃)) :=
      hx_eq.symm.trans C.crossing_eq
    rcases Sym2.eq_iff.mp hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hza_ax.1 h1, hzb_ax.2 h2⟩
    · exact Or.inr ⟨hzb_ax.1 h2, hza_ax.2 h1⟩
  have hex_quad : ∃ j : Fin 4,
      (za : ℂ) ∈ closure ((Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant j) ∧
      (zb : ℂ) ∈ closure ((Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant j) := by
    have hcl_pair : ∀ (wre wim : Metric.ball (0 : ℂ) 1),
        (wre : ℂ) ≠ 0 → (wim : ℂ) ≠ 0 → (wre : ℂ).im = 0 → (wim : ℂ).re = 0 →
        ∃ j : Fin 4, wre ∈ closure (crossingBallQuadrant j) ∧
          wim ∈ closure (crossingBallQuadrant j) := by
      intro wre wim hre_ne0 him_ne0 him0 hre0
      have hrx0 : (wre : ℂ).re ≠ 0 := fun h ↦ hre_ne0 (Complex.ext h him0)
      have hry0 : (wim : ℂ).im ≠ 0 := fun h ↦ him_ne0 (Complex.ext hre0 h)
      let j : Fin 4 :=
        if 0 < (wre : ℂ).re then (if 0 < (wim : ℂ).im then 0 else 3)
        else (if 0 < (wim : ℂ).im then 1 else 2)
      have hconv_mem : ∀ (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1),
          (⟨(1 - θ) • (wre : ℂ) + θ • (wim : ℂ),
            convex_ball (0 : ℂ) 1 wre.2 wim.2 (sub_nonneg.mpr hθ1.le) hθ0.le (by linarith)⟩ :
              Metric.ball (0 : ℂ) 1) ∈ crossingBallQuadrant j := by
        intro θ hθ0 hθ1
        have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
        rw [mem_crossingBallQuadrant_iff]
        by_cases hrx : 0 < (wre : ℂ).re <;> by_cases hry : 0 < (wim : ℂ).im
        · have hj : j = 0 := by simp [j, hrx, hry]
          rw [hj]; simp [him0, hre0, mul_pos h1 hrx, mul_pos hθ0 hry]
        · have hj : j = 3 := by simp [j, hrx, hry]
          have hry' : (wim : ℂ).im < 0 := lt_of_le_of_ne (not_lt.mp hry) hry0
          rw [hj]; simp [him0, hre0, mul_pos h1 hrx, mul_neg_of_pos_of_neg hθ0 hry']
        · have hj : j = 1 := by simp [j, hrx, hry]
          have hrx' : (wre : ℂ).re < 0 := lt_of_le_of_ne (not_lt.mp hrx) hrx0
          rw [hj]; simp [him0, hre0, mul_neg_of_pos_of_neg h1 hrx', mul_pos hθ0 hry]
        · have hj : j = 2 := by simp [j, hrx, hry]
          have hrx' : (wre : ℂ).re < 0 := lt_of_le_of_ne (not_lt.mp hrx) hrx0
          have hry' : (wim : ℂ).im < 0 := lt_of_le_of_ne (not_lt.mp hry) hry0
          rw [hj]
          simp [him0, hre0, mul_neg_of_pos_of_neg h1 hrx', mul_neg_of_pos_of_neg hθ0 hry']
      refine ⟨j, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_,
        Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
      · let θ : ℝ := min (ε / (2 * (‖(wim : ℂ) - (wre : ℂ)‖ + 1))) (1 / 2)
        have hden : 0 < ‖(wim : ℂ) - (wre : ℂ)‖ + 1 := by positivity
        have hθ0 : 0 < θ := lt_min (by positivity) (by norm_num)
        have hθ1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
        refine ⟨⟨(1 - θ) • (wre : ℂ) + θ • (wim : ℂ),
          convex_ball (0 : ℂ) 1 wre.2 wim.2 (sub_nonneg.mpr hθ1.le) hθ0.le (by linarith)⟩,
          hconv_mem θ hθ0 hθ1, ?_⟩
        rw [Subtype.dist_eq, dist_eq_norm]
        have hnorm_eq : (wre : ℂ) - ((1 - θ) • (wre : ℂ) + θ • (wim : ℂ)) =
            (-θ) • ((wim : ℂ) - (wre : ℂ)) :=
          Complex.ext (by simp; ring) (by simp; ring)
        rw [hnorm_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ0]
        have hle : θ * (‖(wim : ℂ) - (wre : ℂ)‖ + 1) ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le).trans_eq
            (by field_simp [hden.ne'])
        linarith [mul_nonneg hθ0.le (norm_nonneg ((wim : ℂ) - (wre : ℂ)))]
      · let η : ℝ := min (ε / (2 * (‖(wre : ℂ) - (wim : ℂ)‖ + 1))) (1 / 2)
        have hden : 0 < ‖(wre : ℂ) - (wim : ℂ)‖ + 1 := by positivity
        have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
        have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
        let θ : ℝ := 1 - η
        have hθ0 : 0 < θ := sub_pos.mpr hη1
        have hθ1 : θ < 1 := sub_lt_self 1 hη0
        refine ⟨⟨(1 - θ) • (wre : ℂ) + θ • (wim : ℂ),
          convex_ball (0 : ℂ) 1 wre.2 wim.2 (sub_nonneg.mpr hθ1.le) hθ0.le (by linarith)⟩,
          hconv_mem θ hθ0 hθ1, ?_⟩
        rw [Subtype.dist_eq, dist_eq_norm]
        have hnorm_eq : (wim : ℂ) - ((1 - θ) • (wre : ℂ) + θ • (wim : ℂ)) =
            (-η) • ((wre : ℂ) - (wim : ℂ)) :=
          Complex.ext (by dsimp only [θ]; simp; ring) (by dsimp only [θ]; simp; ring)
        rw [hnorm_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη0]
        have hle : η * (‖(wre : ℂ) - (wim : ℂ)‖ + 1) ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le).trans_eq
            (by field_simp [hden.ne'])
        linarith [mul_nonneg hη0.le (norm_nonneg ((wre : ℂ) - (wim : ℂ)))]
    have hmap_cl : ∀ {j : Fin 4} {u : C.U}, C.φ u ∈ closure (crossingBallQuadrant j) →
        (u : ℂ) ∈ closure ((Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant j) := by
      intro j u hu
      have hcont : Continuous (Subtype.val ∘ C.φ.symm) :=
        continuous_subtype_val.comp C.φ.symm.continuous
      have hmem : (Subtype.val ∘ C.φ.symm) (C.φ u) ∈
          (Subtype.val ∘ C.φ.symm) '' closure (crossingBallQuadrant j) := ⟨C.φ u, hu, rfl⟩
      simpa only [comp_apply, C.φ.symm_apply_apply] using
        image_closure_subset_closure_image hcont hmem
    rcases haxes_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨j, hja, hjb⟩ := hcl_pair (C.φ za) (C.φ zb) hza_ne0 hzb_ne0 h1 h2
      exact ⟨j, hmap_cl hja, hmap_cl hjb⟩
    · obtain ⟨j, hjb, hja⟩ := hcl_pair (C.φ zb) (C.φ za) hzb_ne0 hza_ne0 h1 h2
      exact ⟨j, hmap_cl hja, hmap_cl hjb⟩
  obtain ⟨j, hza_cl, hzb_cl⟩ := hex_quad
  let Q_j : Set ℂ := (Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant j
  have hQj_pre : IsPreconnected Q_j :=
    (isPreconnected_crossingBallQuadrant' j).image _
      (continuous_subtype_val.comp C.φ.symm.continuous).continuousOn
  let w_samp := crossingBallQuadrantSample j (1 / 2) (by norm_num) (by norm_num)
  let z_samp : ℂ := (C.φ.symm w_samp : ℂ)
  have hz_samp_Qj : z_samp ∈ Q_j :=
    ⟨w_samp, crossingBallQuadrantSample_mem j (by norm_num) (by norm_num), rfl⟩
  have hQj_disj_DP : Q_j ⊆ D_Pᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    have hax := (C.mem_drawingSet_iff (C.φ.symm w)).mp hmem
    rw [C.φ.apply_symm_apply] at hax
    rw [mem_crossingBallQuadrant_iff] at hw
    fin_cases j <;> dsimp at hw <;> rcases hax with h1 | h2 <;> linarith
  have hz_samp_D₀c : z_samp ∈ D₀ᶜ :=
    compl_subset_compl.mpr hD₀_sub_DP (hQj_disj_DP hz_samp_Qj)
  let f₀ : PlanarFace G₀ ν₀ γ₀ := ConnectedComponents.mk ⟨z_samp, hz_samp_D₀c⟩
  let U₀ : Set ℂ := faceSet D₀ f₀
  have hQj_sub_U₀ : Q_j ⊆ U₀ := by
    change Q_j ⊆ faceSet D₀ f₀
    rw [faceSet_mk hz_samp_D₀c]
    exact hQj_pre.subset_connectedComponentIn hz_samp_Qj
      (hQj_disj_DP.trans (compl_subset_compl.mpr hD₀_sub_DP))
  have hmem_fr_U₀ : ∀ {v : V} (hvP : PH.Adj (Sum.inr xH) (Sum.inl v)) (hvS : Sum.inl v ∈ S₀)
      {z : ℂ}, z ∈ edgeInterior γP s(Sum.inr xH, Sum.inl v) → z ∈ closure Q_j →
      ν v ∈ frontier U₀ := fun {v} hvP hvS {z} hzint hzcl ↦ by
    have hzint₀ : z ∈ G₀.edgeInterior γ₀ s(⟨Sum.inr xH, hx_S₀⟩, ⟨Sum.inl v, hvS⟩) := by
      rw [hD₀.edgeInterior_mk (u := ⟨Sum.inr xH, hx_S₀⟩) (v := ⟨Sum.inl v, hvS⟩) hvP]
      rwa [hDP.edgeInterior_mk hvP] at hzint
    have hzfr₀ : z ∈ frontier U₀ := ⟨closure_mono hQj_sub_U₀ hzcl, fun hint ↦
      faceSet_subset_compl f₀ (interior_subset hint)
        (mem_planarDrawingSet_iff.mpr (Or.inr ⟨⟨Sum.inr xH, hx_S₀⟩, ⟨Sum.inl v, hvS⟩, hvP,
          image_subset_range _ _ (hD₀.edgeInterior_mk (u := ⟨Sum.inr xH, hx_S₀⟩)
            (v := ⟨Sum.inl v, hvS⟩) hvP ▸ hzint₀)⟩))⟩
    exact range_subset_frontier_of_edgeInterior_inter hD₀ (u := ⟨Sum.inr xH, hx_S₀⟩)
      (v := ⟨Sum.inl v, hvS⟩) hvP f₀ ⟨z, hzint₀, hzfr₀⟩ (γP hvP).target_mem_range
  have hνa_fr : ν a ∈ frontier U₀ := hmem_fr_U₀ haP ha_S₀ hza_int hza_cl
  have hνb_fr : ν b ∈ frontier U₀ := hmem_fr_U₀ hbP hb_S₀ hzb_int hzb_cl
  have hK_rem_cpt : IsCompact (D_rest ∩ U₀) := by
    have hEq : D_rest ∩ U₀ = D_rest ∩ closure U₀ := Subset.antisymm
      (inter_subset_inter_right _ subset_closure) fun z ⟨hzr, hzcl⟩ ↦ by
        rw [closure_eq_self_union_frontier] at hzcl
        exact ⟨hzr, hzcl.resolve_right fun hzfr ↦ Set.disjoint_left.mp hD₀_disj_rest
          (frontier_faceSet_subset isCompact_planarDrawingSet.isClosed f₀ hzfr) hzr⟩
    rw [hEq]; exact hD_rest_cpt.inter_right isClosed_closure
  -- Construct injective path `β : Path (ν a) (ν b)` in `U₀ \ D_rest ⊆ D_Pᶜ`.
  have hβ_ex : ∃ β : _root_.Path (ν a) (ν b), Injective β ∧ β '' Ioo (0 : I) 1 ⊆ D_Pᶜ := by
    by_cases hbdd : Bornology.IsBounded U₀
    · obtain ⟨β, hβ_inj, hβ_ioo⟩ := exists_injective_path_in_faceSet_avoiding_compact hD₀ hG₀_conn
        hG₀_card2 f₀ hK_rem_cpt inter_subset_right hνa_fr hνb_fr
        (hDH.isGoodDrawing.injective_vertex.ne hab.ne) (fun h ↦ (h hbdd).elim)
      refine ⟨β, hβ_inj, fun z hz ↦ ?_⟩
      obtain ⟨hzU, hzK⟩ := hβ_ioo hz
      rw [hDP_eq_union]; rintro (hz0 | hzr)
      · exact faceSet_subset_compl f₀ hzU hz0
      · exact hzK ⟨hzr, hzU⟩
    · -- Unbounded case: add a tiny triangle `(Sum.inr xH, w1, w2)` inside the opposite open
      -- quadrant `j + 2` of `C`, whose open interior `T_int` gives `q₀ ∉ closure U₁`.
      let q_quad : Fin 4 := j + 2
      let sx : ℝ := match q_quad with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
      let sy : ℝ := match q_quad with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
      have hsx : sx = 1 ∨ sx = -1 := by fin_cases j <;> simp [sx, q_quad]
      have hsy : sy = 1 ∨ sy = -1 := by fin_cases j <;> simp [sy, q_quad]
      let c₁ : ℂ := ⟨sx / 2, sy / 4⟩
      let c₂ : ℂ := ⟨sx / 4, sy / 2⟩
      have hseg_ball : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
          s • c₁ + t • c₂ ∈ Metric.ball (0 : ℂ) 1 := fun {s t} hs ht hst ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have hre : (s • c₁ + t • c₂).re = (s / 2 + t / 4) * sx := by
          simp [c₁, c₂]; ring
        have him : (s • c₁ + t • c₂).im = (s / 4 + t / 2) * sy := by
          simp [c₁, c₂]; ring
        have hsx2 : sx ^ 2 = 1 := by rcases hsx with h | h <;> simp [h]
        have hsy2 : sy ^ 2 = 1 := by rcases hsy with h | h <;> simp [h]
        have hsq : ‖s • c₁ + t • c₂‖ ^ 2 < 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
          have : ((s / 2 + t / 4) * sx) * ((s / 2 + t / 4) * sx) +
              ((s / 4 + t / 2) * sy) * ((s / 4 + t / 2) * sy) =
              (s / 2 + t / 4) ^ 2 * sx ^ 2 + (s / 4 + t / 2) ^ 2 * sy ^ 2 := by ring
          rw [this, hsx2, hsy2, mul_one, mul_one]; nlinarith
        by_contra! hge; nlinarith [norm_nonneg (s • c₁ + t • c₂)]
      have hseg_quad : ∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t), 0 < s + t → (hst : s + t ≤ 1) →
          (⟨s • c₁ + t • c₂, hseg_ball hs ht hst⟩ : Metric.ball (0 : ℂ) 1) ∈
            crossingBallQuadrant q_quad := fun {s t} hs ht hpos hst ↦ by
        have h1 : 0 < s / 2 + t / 4 := by linarith
        have h2 : 0 < s / 4 + t / 2 := by linarith
        rw [mem_crossingBallQuadrant_iff]
        fin_cases j <;> simp [q_quad, c₁, c₂, sx, sy] <;> constructor <;> linarith
      let w0 : Metric.ball (0 : ℂ) 1 := ⟨0, by simp⟩
      let w1 : Metric.ball (0 : ℂ) 1 :=
        ⟨c₁, by simpa using hseg_ball zero_le_one le_rfl (by norm_num)⟩
      let w2 : Metric.ball (0 : ℂ) 1 :=
        ⟨c₂, by simpa using hseg_ball le_rfl zero_le_one (by norm_num)⟩
      have hw1_q : w1 ∈ crossingBallQuadrant q_quad := by
        simpa [w1] using hseg_quad zero_le_one le_rfl (by norm_num) (by norm_num)
      have hw2_q : w2 ∈ crossingBallQuadrant q_quad := by
        simpa [w2] using hseg_quad le_rfl zero_le_one (by norm_num) (by norm_num)
      let mkTriArc : ∀ (p q : Metric.ball (0 : ℂ) 1),
          (∀ t : I, ((1 - (t : ℝ)) • (p : ℂ) + (t : ℝ) • (q : ℂ)) ∈ Metric.ball (0 : ℂ) 1) →
          _root_.Path (C.φ.symm p : ℂ) (C.φ.symm q : ℂ) := fun p q hball ↦
        { toFun := fun t ↦ (C.φ.symm ⟨(1 - (t : ℝ)) • (p : ℂ) + (t : ℝ) • (q : ℂ), hball t⟩ : ℂ)
          continuous_toFun := continuous_subtype_val.comp (C.φ.symm.continuous.comp
            (Continuous.subtype_mk (by fun_prop) _))
          source' := by simp
          target' := by simp }
      have h01_b : ∀ t : I,
          (1 - (t : ℝ)) • (w0 : ℂ) + (t : ℝ) • (w1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
        fun t ↦ by simpa [w0, w1] using hseg_ball t.2.1 le_rfl (by linarith [t.2.2])
      have h02_b : ∀ t : I,
          (1 - (t : ℝ)) • (w0 : ℂ) + (t : ℝ) • (w2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
        fun t ↦ by simpa [w0, w2] using hseg_ball le_rfl t.2.1 (by linarith [t.2.2])
      have h12_b : ∀ t : I,
          (1 - (t : ℝ)) • (w1 : ℂ) + (t : ℝ) • (w2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
        fun t ↦ hseg_ball (sub_nonneg.mpr t.2.2) t.2.1 (by linarith)
      have h0_eq : (C.φ.symm w0 : ℂ) = ν₀ ⟨Sum.inr xH, hx_S₀⟩ := by
        have : C.φ.symm w0 = ⟨crossingPoint hDH xH, C.mem_U⟩ :=
          C.φ.injective (Subtype.ext (by simp [w0, C.map_crossingPoint]))
        exact congrArg Subtype.val this
      let α₀₁ : _root_.Path (ν₀ ⟨Sum.inr xH, hx_S₀⟩) (C.φ.symm w1 : ℂ) :=
        (mkTriArc w0 w1 h01_b).cast h0_eq.symm rfl
      let α₀₂ : _root_.Path (ν₀ ⟨Sum.inr xH, hx_S₀⟩) (C.φ.symm w2 : ℂ) :=
        (mkTriArc w0 w2 h02_b).cast h0_eq.symm rfl
      let α₁₂ : _root_.Path (C.φ.symm w1 : ℂ) (C.φ.symm w2 : ℂ) := mkTriArc w1 w2 h12_b
      let G₁ : SimpleGraph (S₀ ⊕ Bool) := triExtGraph G₀ ⟨Sum.inr xH, hx_S₀⟩
      let ν₁ : S₀ ⊕ Bool → ℂ := triExtVertex ν₀ (C.φ.symm w1) (C.φ.symm w2)
      let γ₁ : ∀ ⦃p q : S₀ ⊕ Bool⦄, G₁.Adj p q → _root_.Path (ν₁ p) (ν₁ q) :=
        triExtArc γ₀ α₀₁ α₀₂ α₁₂
      have hquad_disj_DP : ∀ w ∈ crossingBallQuadrant q_quad, (C.φ.symm w : ℂ) ∉ D_P :=
        fun w hw hD_mem ↦ by
          have hax := (C.mem_drawingSet_iff (C.φ.symm w)).mp hD_mem
          rw [C.φ.apply_symm_apply] at hax
          rw [mem_crossingBallQuadrant_iff] at hw
          fin_cases j <;> dsimp [q_quad] at hw <;> rcases hax with h1 | h2 <;> linarith
      have hc₁_ne_c₂ : c₁ ≠ c₂ := fun h ↦ by
        have h1 := congrArg Complex.re h; simp [c₁, c₂] at h1
        rcases hsx with h2 | h2 <;> linarith
      have h0_ne_c1 : (0 : ℂ) ≠ c₁ := fun h ↦ by
        have h1 := congrArg Complex.re h; simp [c₁] at h1; rcases hsx with h2 | h2 <;> linarith
      have h0_ne_c2 : (0 : ℂ) ≠ c₂ := fun h ↦ by
        have h1 := congrArg Complex.re h; simp [c₂] at h1; rcases hsx with h2 | h2 <;> linarith
      have hlin_tri : ∀ {s t : ℝ}, s • c₁ + t • c₂ = 0 → s = 0 ∧ t = 0 := fun {s t} h ↦ by
        have hre : (s / 2 + t / 4) * sx = 0 := by
          have := congrArg Complex.re h; simp [c₁, c₂] at this; linarith
        have him : (s / 4 + t / 2) * sy = 0 := by
          have := congrArg Complex.im h; simp [c₁, c₂] at this; linarith
        have hsx0 : sx ≠ 0 := by rcases hsx with h' | h' <;> simp [h']
        have hsy0 : sy ≠ 0 := by rcases hsy with h' | h' <;> simp [h']
        have h1 : s / 2 + t / 4 = 0 := (mul_eq_zero.mp hre).resolve_right hsx0
        have h2 : s / 4 + t / 2 = 0 := (mul_eq_zero.mp him).resolve_right hsy0
        constructor <;> linarith
      have hmk_inj : ∀ {p q : Metric.ball (0 : ℂ) 1} (hpq' : (p : ℂ) ≠ (q : ℂ))
          (hb : ∀ t : I, ((1 - (t : ℝ)) • (p : ℂ) + (t : ℝ) • (q : ℂ)) ∈ Metric.ball (0 : ℂ) 1),
          Injective (mkTriArc p q hb) := fun {p q} hpq' hb t₁ t₂ hEq ↦ by
        have hEq' : ((1 - (t₁ : ℝ)) • (p : ℂ) + (t₁ : ℝ) • (q : ℂ)) =
            ((1 - (t₂ : ℝ)) • (p : ℂ) + (t₂ : ℝ) • (q : ℂ)) :=
          congrArg Subtype.val (C.φ.symm.injective (Subtype.ext hEq))
        have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • ((q : ℂ) - (p : ℂ)) = 0 := by
          have := sub_eq_zero.mpr hEq'; convert this using 1; module
        exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right
          (sub_ne_zero.mpr hpq'.symm)))
      have hα₀₁_q : ∀ t : I, 0 < t →
          ∃ w ∈ crossingBallQuadrant q_quad, α₀₁ t = (C.φ.symm w : ℂ) :=
        fun t ht ↦ ⟨⟨(1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • c₁, h01_b t⟩, by
          simpa using hseg_quad t.2.1 le_rfl (by linarith [Subtype.mk_lt_mk.mp ht])
            (by linarith [t.2.2]), rfl⟩
      have hα₀₂_q : ∀ t : I, 0 < t →
          ∃ w ∈ crossingBallQuadrant q_quad, α₀₂ t = (C.φ.symm w : ℂ) :=
        fun t ht ↦ ⟨⟨(1 - (t : ℝ)) • (0 : ℂ) + (t : ℝ) • c₂, h02_b t⟩, by
          simpa using hseg_quad le_rfl t.2.1 (by linarith [Subtype.mk_lt_mk.mp ht])
            (by linarith [t.2.2]), rfl⟩
      have hα₁₂_q : ∀ t : I, ∃ w ∈ crossingBallQuadrant q_quad, α₁₂ t = (C.φ.symm w : ℂ) :=
        fun t ↦ ⟨⟨(1 - (t : ℝ)) • c₁ + (t : ℝ) • c₂, h12_b t⟩,
          hseg_quad (sub_nonneg.mpr t.2.2) t.2.1 (by linarith) (by linarith), rfl⟩
      have hr_mem_DP : ∀ r : S₀, ν₀ r ∈ D_P := fun r ↦
        hD₀_sub_DP (mem_planarDrawingSet_iff.mpr (Or.inl ⟨r, rfl⟩))
      have hD₁ : G₁.IsPlanarDrawing ν₁ γ₁ := by
        refine isPlanarDrawing_triExtGraph hD₀
          (fun hEq ↦ hc₁_ne_c₂ (congrArg Subtype.val (C.φ.symm.injective (Subtype.ext hEq))))
          (fun hz ↦ hquad_disj_DP w1 hw1_q (hD₀_sub_DP hz))
          (fun hz ↦ hquad_disj_DP w2 hw2_q (hD₀_sub_DP hz))
          (hmk_inj h0_ne_c1 h01_b) (hmk_inj h0_ne_c2 h02_b) (hmk_inj hc₁_ne_c₂ h12_b)
          (fun t ht hz ↦ let ⟨w, hw, hwt⟩ := hα₀₁_q t ht.1
            hquad_disj_DP w hw (hwt ▸ hD₀_sub_DP hz))
          (fun t ht hz ↦ let ⟨w, hw, hwt⟩ := hα₀₂_q t ht.1
            hquad_disj_DP w hw (hwt ▸ hD₀_sub_DP hz))
          (fun t _ hz ↦ let ⟨w, hw, hwt⟩ := hα₁₂_q t
            hquad_disj_DP w hw (hwt ▸ hD₀_sub_DP hz))
          (fun ⟨t, _, hEq⟩ ↦ ?_) (fun ⟨t, _, hEq⟩ ↦ ?_)
          (Set.disjoint_left.mpr fun _ ⟨t₁, ht₁, h1⟩ ⟨t₂, _, h2⟩ ↦ ?_)
          (Set.disjoint_left.mpr fun _ ⟨t₁, _, h1⟩ ⟨t₂, ht₂, h2⟩ ↦ ?_)
          (Set.disjoint_left.mpr fun _ ⟨t₁, _, h1⟩ ⟨t₂, ht₂, h2⟩ ↦ ?_)
        · have h1 := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext hEq))
          dsimp only [w0, w1, w2] at h1; simp only [smul_zero, zero_add] at h1
          have : (t : ℝ) • c₁ + (-1 : ℝ) • c₂ = 0 := by
            rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero]; exact h1
          linarith [(hlin_tri this).2]
        · have h1 := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext hEq))
          dsimp only [w0, w1, w2] at h1; simp only [smul_zero, zero_add] at h1
          have : (-1 : ℝ) • c₁ + (t : ℝ) • c₂ = 0 := by
            rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg, sub_eq_zero]; exact h1
          linarith [(hlin_tri this).1]
        · have hEq := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext (h1.trans h2.symm)))
          dsimp only [w0, w1, w2] at hEq; simp only [smul_zero, zero_add] at hEq
          have : (t₁ : ℝ) • c₁ + (-(t₂ : ℝ)) • c₂ = 0 := by
            rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]; exact hEq
          exact (Subtype.mk_lt_mk.mp ht₁.1).ne' (hlin_tri this).1
        · have hEq := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext (h1.trans h2.symm)))
          dsimp only [w0, w1, w2] at hEq; simp only [smul_zero, zero_add] at hEq
          have : ((t₁ : ℝ) - (1 - (t₂ : ℝ))) • c₁ + (-(t₂ : ℝ)) • c₂ = 0 := by
            have := sub_eq_zero.mpr hEq; convert this using 1; module
          exact (Subtype.mk_lt_mk.mp ht₂.1).ne' (neg_eq_zero.mp (hlin_tri this).2)
        · have hEq := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext (h1.trans h2.symm)))
          dsimp only [w0, w1, w2] at hEq; simp only [smul_zero, zero_add] at hEq
          have : (-(1 - (t₂ : ℝ))) • c₁ + ((t₁ : ℝ) - (t₂ : ℝ)) • c₂ = 0 := by
            have := sub_eq_zero.mpr hEq; convert this using 1; module
          exact (Subtype.mk_lt_mk.mp ht₂.2).ne (by linarith [(hlin_tri this).1])
      have hG₁_conn : G₁.Connected := by
        have : Nonempty (S₀ ⊕ Bool) := ⟨Sum.inr false⟩
        refine ⟨fun p q ↦ ?_⟩
        have hr : ∀ r : S₀ ⊕ Bool, G₁.Reachable (Sum.inl ⟨Sum.inr xH, hx_S₀⟩) r := by
          rintro (s | _)
          · obtain ⟨w⟩ := hG₀_conn.preconnected ⟨Sum.inr xH, hx_S₀⟩ s
            exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
          · exact SimpleGraph.Adj.reachable rfl
        exact (hr p).symm.trans (hr q)
      have hG₁_card2 : 2 ≤ Nat.card (S₀ ⊕ Bool) := by
        rw [Nat.card_sum]; have : Nat.card Bool = 2 := by simp
        omega
      let D₁ := G₁.planarDrawingSet ν₁ γ₁
      let w_q : Metric.ball (0 : ℂ) 1 :=
        ⟨(1 / 3 : ℝ) • c₁ + (1 / 3 : ℝ) • c₂,
          hseg_ball (by norm_num) (by norm_num) (by norm_num)⟩
      let q₀ : ℂ := (C.φ.symm w_q : ℂ)
      let T_int : Set ℂ := (Subtype.val ∘ C.φ.symm) ''
        {w : Metric.ball (0 : ℂ) 1 | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
          (w : ℂ) = s • c₁ + t • c₂}
      let T_cl : Set ℂ := (Subtype.val ∘ C.φ.symm) ''
        {w : Metric.ball (0 : ℂ) 1 | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
          (w : ℂ) = s • c₁ + t • c₂}
      have hT_int_open : IsOpen T_int := by
        let S_b : Set (Metric.ball (0 : ℂ) 1) :=
          {w | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ (w : ℂ) = s • c₁ + t • c₂}
        have hSb_open : IsOpen S_b := by
          let L : ℂ → ℝ × ℝ := fun z ↦
            ((8 * z.re * sx - 4 * z.im * sy) / 3, (-4 * z.re * sx + 8 * z.im * sy) / 3)
          have hL_eq : ∀ z : ℂ, (L z).1 • c₁ + (L z).2 • c₂ = z := fun z ↦ by
            have hsx2 : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
            have hsy2 : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
            apply Complex.ext
            · simp only [L, c₁, c₂, Complex.add_re, Complex.real_smul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              calc (8 * z.re * sx - 4 * z.im * sy) / 3 * (sx / 2) +
                    (-4 * z.re * sx + 8 * z.im * sy) / 3 * (sx / 4)
                  = z.re * (sx * sx) := by ring
                _ = z.re := by rw [hsx2, mul_one]
            · simp only [L, c₁, c₂, Complex.add_im, Complex.real_smul, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              calc (8 * z.re * sx - 4 * z.im * sy) / 3 * (sy / 4) +
                    (-4 * z.re * sx + 8 * z.im * sy) / 3 * (sy / 2)
                  = z.im * (sy * sy) := by ring
                _ = z.im := by rw [hsy2, mul_one]
          have hSb_eq : S_b = ({w : Metric.ball (0 : ℂ) 1 | (0 : ℝ) < (L w.1).1} ∩
              {w : Metric.ball (0 : ℂ) 1 | (0 : ℝ) < (L w.1).2}) ∩
              {w : Metric.ball (0 : ℂ) 1 | (L w.1).1 + (L w.1).2 < (1 : ℝ)} := by
            ext w; simp only [S_b, mem_inter_iff, mem_ofPred_eq]
            refine ⟨fun ⟨s, t, hs, ht, hst, hw⟩ ↦ ?_,
              fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨_, _, h1, h2, h3, (hL_eq w.1).symm⟩⟩
            have heq := hlin_tri (by
              have : (s - (L w.1).1) • c₁ + (t - (L w.1).2) • c₂ = 0 := by
                have h := hw.symm.trans (hL_eq w.1).symm
                have := sub_eq_zero.mpr h; convert this using 1; module
              exact this)
            rw [← sub_eq_zero.mp heq.1, ← sub_eq_zero.mp heq.2]; exact ⟨⟨hs, ht⟩, hst⟩
          rw [hSb_eq]
          have hL_cont : Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦ L w.1) := by
            dsimp only [L]; fun_prop
          exact ((isOpen_lt continuous_const (continuous_fst.comp hL_cont)).inter
            (isOpen_lt continuous_const (continuous_snd.comp hL_cont))).inter
            (isOpen_lt ((continuous_fst.comp hL_cont).add (continuous_snd.comp hL_cont))
              continuous_const)
        exact (C.isOpen_U.isOpenMap_subtype_val.comp C.φ.symm.isOpenMap) _ hSb_open
      have hT_disj_D₁ : Disjoint T_int D₁ := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, ⟨s, t, hs, ht, hst, hw⟩, rfl⟩ hzD₁
        have hwq : w ∈ crossingBallQuadrant q_quad := by
          have hsub : w = ⟨s • c₁ + t • c₂, hseg_ball hs.le ht.le hst.le⟩ := Subtype.ext hw
          rw [hsub]; exact hseg_quad hs.le ht.le (by linarith) hst.le
        rw [mem_planarDrawingSet_iff] at hzD₁
        rcases hzD₁ with ⟨r | b, hr⟩ | ⟨a₁, b₁, hab₁, hz₁⟩
        · change ν₀ r = (C.φ.symm w : ℂ) at hr
          exact hquad_disj_DP w hwq (hr ▸ hr_mem_DP r)
        · cases b
          · have h1 : (s - 1) • c₁ + t • c₂ = 0 := by
              have hEq := (congrArg Subtype.val
                (C.φ.symm.injective (Subtype.ext hr))).trans hw
              dsimp only [w1, w2] at hEq
              have := sub_eq_zero.mpr hEq.symm; convert this using 1; module
            linarith [(hlin_tri h1).2]
          · have h1 : s • c₁ + (t - 1) • c₂ = 0 := by
              have hEq := (congrArg Subtype.val
                (C.φ.symm.injective (Subtype.ext hr))).trans hw
              dsimp only [w1, w2] at hEq
              have := sub_eq_zero.mpr hEq.symm; convert this using 1; module
            linarith [(hlin_tri h1).1]
        · have hnot_tri : ∀ (u : I),
              (C.φ.symm w : ℂ) ≠ α₀₁ u ∧ (C.φ.symm w : ℂ) ≠ α₀₂ u ∧
                (C.φ.symm w : ℂ) ≠ α₁₂ u := fun u ↦ by
            refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_, fun hEq ↦ ?_⟩
            · have h1 := (congrArg Subtype.val
                (C.φ.symm.injective (Subtype.ext hEq))).symm.trans hw
              dsimp only [w0, w1, w2] at h1; simp only [smul_zero, zero_add] at h1
              have : (s - (u : ℝ)) • c₁ + t • c₂ = 0 := by
                have := sub_eq_zero.mpr h1.symm; convert this using 1; module
              linarith [(hlin_tri this).2]
            · have h1 := (congrArg Subtype.val
                (C.φ.symm.injective (Subtype.ext hEq))).symm.trans hw
              dsimp only [w0, w1, w2] at h1; simp only [smul_zero, zero_add] at h1
              have : s • c₁ + (t - (u : ℝ)) • c₂ = 0 := by
                have := sub_eq_zero.mpr h1.symm; convert this using 1; module
              linarith [(hlin_tri this).1]
            · have h1 := (congrArg Subtype.val
                (C.φ.symm.injective (Subtype.ext hEq))).symm.trans hw
              dsimp only [w0, w1, w2] at h1
              have : (s - (1 - (u : ℝ))) • c₁ + (t - (u : ℝ)) • c₂ = 0 := by
                have := sub_eq_zero.mpr h1.symm; convert this using 1; module
              linarith [(hlin_tri this).1, (hlin_tri this).2]
          rcases a₁ with r₁ | b₁' <;> rcases b₁ with r₂ | b₂'
          · exact hquad_disj_DP w hwq
              (hD₀_sub_DP (mem_planarDrawingSet_iff.mpr (Or.inr ⟨r₁, r₂, hab₁, hz₁⟩)))
          · subst hab₁; obtain ⟨u, hu⟩ := hz₁; cases b₂'
            exacts [(hnot_tri u).1 hu.symm, (hnot_tri u).2.1 hu.symm]
          · subst hab₁; obtain ⟨u, hu⟩ := hz₁; cases b₁'
            exacts [(hnot_tri (unitInterval.symm u)).1 hu.symm,
              (hnot_tri (unitInterval.symm u)).2.1 hu.symm]
          · obtain ⟨u, hu⟩ := hz₁; cases b₁' <;> cases b₂'
            · exact (hab₁ rfl).elim
            · exact (hnot_tri u).2.2 hu.symm
            · exact (hnot_tri (unitInterval.symm u)).2.2 hu.symm
            · exact (hab₁ rfl).elim
      have hq₀_T : q₀ ∈ T_int :=
        ⟨w_q, ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, rfl⟩, rfl⟩
      have hK_tri : IsCompact T_cl := by
        let fT : ℝ × ℝ → ℂ := fun p ↦
          if hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 then
            (C.φ.symm ⟨p.1 • c₁ + p.2 • c₂, hseg_ball hp.1 hp.2.1 hp.2.2⟩ : ℂ)
          else 0
        let S_tri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
        have hStri_cpt : IsCompact S_tri :=
          ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
            ((isClosed_le continuous_const continuous_fst).inter
              ((isClosed_le continuous_const continuous_snd).inter
                (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
            fun p ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
        have hfT_cont : ContinuousOn fT S_tri := by
          let gT : S_tri → ℂ := fun p ↦
            (C.φ.symm ⟨p.1.1 • c₁ + p.1.2 • c₂, hseg_ball p.2.1 p.2.2.1 p.2.2.2⟩ : ℂ)
          have hgT : Continuous gT := continuous_subtype_val.comp (C.φ.symm.continuous.comp
            (Continuous.subtype_mk (by fun_prop) _))
          refine continuousOn_iff_continuous_domRestrict.mpr (hgT.congr fun p ↦ ?_)
          dsimp only [Set.domRestrict, fT, gT]
          split_ifs with hp
          · rfl
          · exact (hp p.2).elim
        have hImg_eq : fT '' S_tri = T_cl := by
          ext z; simp only [mem_image, S_tri, T_cl, mem_ofPred_eq]
          refine ⟨fun ⟨⟨s, t⟩, hp, hz⟩ ↦ ⟨⟨s • c₁ + t • c₂, hseg_ball hp.1 hp.2.1 hp.2.2⟩,
            ⟨s, t, hp.1, hp.2.1, hp.2.2, rfl⟩, by simpa [fT, hp] using hz⟩,
            fun ⟨w, ⟨s, t, h1, h2, h3, hw⟩, hz⟩ ↦ ⟨(s, t), ⟨h1, h2, h3⟩, by
              have hw' : w = ⟨s • c₁ + t • c₂, hseg_ball h1 h2 h3⟩ := Subtype.ext hw
              simpa [fT, h1, h2, h3, hw'] using hz⟩⟩
        rw [← hImg_eq]; exact hStri_cpt.image_of_continuousOn hfT_cont
      have hT_sub_Tcl : T_int ⊆ T_cl := by
        rintro _ ⟨w, ⟨s, t, h1, h2, h3, hw⟩, rfl⟩
        exact ⟨w, ⟨s, t, h1.le, h2.le, h3.le, hw⟩, rfl⟩
      have hT_bdd : Bornology.IsBounded T_int := hK_tri.isBounded.subset hT_sub_Tcl
      have hα₀₁_D₁ : ∀ u : I, α₀₁ u ∈ D₁ := fun u ↦
        mem_planarDrawingSet_iff.mpr (Or.inr
          ⟨Sum.inl ⟨Sum.inr xH, hx_S₀⟩, Sum.inr false, rfl, mem_range_self u⟩)
      have hα₀₂_D₁ : ∀ u : I, α₀₂ u ∈ D₁ := fun u ↦
        mem_planarDrawingSet_iff.mpr (Or.inr
          ⟨Sum.inl ⟨Sum.inr xH, hx_S₀⟩, Sum.inr true, rfl, mem_range_self u⟩)
      have hα₁₂_D₁ : ∀ u : I, α₁₂ u ∈ D₁ := fun u ↦
        mem_planarDrawingSet_iff.mpr (Or.inr
          ⟨Sum.inr false, Sum.inr true, Bool.false_ne_true, mem_range_self u⟩)
      have hTcl_sdiff_sub : T_cl \ T_int ⊆ D₁ := by
        rintro _ ⟨⟨w, ⟨s, t, hs, ht, hst, hw⟩, rfl⟩, hnot⟩
        have hbnd : s = 0 ∨ t = 0 ∨ s + t = 1 := by
          by_contra! h
          exact hnot ⟨w, ⟨s, t, lt_of_le_of_ne hs h.1.symm, lt_of_le_of_ne ht h.2.1.symm,
            lt_of_le_of_ne hst h.2.2, hw⟩, rfl⟩
        rcases hbnd with rfl | rfl | hsum
        · let u : I := ⟨t, ht, by linarith⟩
          have hEq : (C.φ.symm w : ℂ) = α₀₂ u :=
            congrArg (Subtype.val ∘ C.φ.symm) (Subtype.ext (by simp [hw, w0, w2, u]))
          rw [Function.comp_apply, hEq]; exact hα₀₂_D₁ u
        · let u : I := ⟨s, hs, by linarith⟩
          have hEq : (C.φ.symm w : ℂ) = α₀₁ u :=
            congrArg (Subtype.val ∘ C.φ.symm) (Subtype.ext (by simp [hw, w0, w1, u]))
          rw [Function.comp_apply, hEq]; exact hα₀₁_D₁ u
        · let u : I := ⟨t, ht, by linarith⟩
          have hs_eq : s = 1 - t := by linarith
          have hEq : (C.φ.symm w : ℂ) = α₁₂ u :=
            congrArg (Subtype.val ∘ C.φ.symm) (Subtype.ext (by simp [hw, hs_eq, w1, w2, u]))
          rw [Function.comp_apply, hEq]; exact hα₁₂_D₁ u
      have hcl_T_sdiff_sub : closure T_int \ T_int ⊆ D₁ :=
        (sdiff_le_sdiff_right (hK_tri.isClosed.closure_subset_iff.mpr hT_sub_Tcl)).trans
          hTcl_sdiff_sub
      let Q_q : Set ℂ := (Subtype.val ∘ C.φ.symm) '' crossingBallQuadrant q_quad
      have hD₁_sub : D₁ ⊆ D₀ ∪ Q_q := by
        intro z hz; rw [mem_planarDrawingSet_iff] at hz
        rcases hz with ⟨r | b, rfl⟩ | ⟨a₁, b₁, hab₁, hz₁⟩
        · exact Or.inl (mem_planarDrawingSet_iff.mpr (Or.inl ⟨r, rfl⟩))
        · right; cases b
          · exact ⟨w1, hw1_q, rfl⟩
          · exact ⟨w2, hw2_q, rfl⟩
        · have htri_mem : ∀ (u : I),
              α₀₁ u ∈ D₀ ∪ Q_q ∧ α₀₂ u ∈ D₀ ∪ Q_q ∧ α₁₂ u ∈ D₀ ∪ Q_q := fun u ↦ by
            refine ⟨?_, ?_, ?_⟩
            · by_cases hu : u = 0
              · left; subst hu; rw [α₀₁.source]
                exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨_, rfl⟩)
              · right; obtain ⟨w, hw, hwz⟩ := hα₀₁_q u (lt_of_le_of_ne u.2.1 (Ne.symm hu))
                exact ⟨w, hw, hwz.symm⟩
            · by_cases hu : u = 0
              · left; subst hu; rw [α₀₂.source]
                exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨_, rfl⟩)
              · right; obtain ⟨w, hw, hwz⟩ := hα₀₂_q u (lt_of_le_of_ne u.2.1 (Ne.symm hu))
                exact ⟨w, hw, hwz.symm⟩
            · right; obtain ⟨w, hw, hwz⟩ := hα₁₂_q u; exact ⟨w, hw, hwz.symm⟩
          rcases a₁ with r₁ | b₁' <;> rcases b₁ with r₂ | b₂'
          · exact Or.inl (mem_planarDrawingSet_iff.mpr (Or.inr ⟨r₁, r₂, hab₁, hz₁⟩))
          · subst hab₁; obtain ⟨u, rfl⟩ := hz₁; cases b₂'
            exacts [(htri_mem u).1, (htri_mem u).2.1]
          · subst hab₁; obtain ⟨u, rfl⟩ := hz₁; cases b₁'
            exacts [(htri_mem (unitInterval.symm u)).1, (htri_mem (unitInterval.symm u)).2.1]
          · obtain ⟨u, rfl⟩ := hz₁; cases b₁' <;> cases b₂'
            · exact (hab₁ rfl).elim
            · exact (htri_mem u).2.2
            · exact (htri_mem (unitInterval.symm u)).2.2
            · exact (hab₁ rfl).elim
      have hD₁_disj_rest : Disjoint D₁ D_rest := Set.disjoint_left.mpr fun z hz1 hzr ↦ by
        rcases hD₁_sub hz1 with hz0 | ⟨w, hw, rfl⟩
        · exact Set.disjoint_left.mp hD₀_disj_rest hz0 hzr
        · exact hquad_disj_DP w hw (hDP_eq_union ▸ Or.inr hzr)
      have hD₀_sub_D₁ : D₀ ⊆ D₁ := fun z hz ↦ by
        rw [mem_planarDrawingSet_iff] at hz ⊢
        rcases hz with ⟨r, rfl⟩ | ⟨p, q, hpq, hz⟩
        exacts [Or.inl ⟨Sum.inl r, rfl⟩, Or.inr ⟨Sum.inl p, Sum.inl q, hpq, hz⟩]
      have hQj_disj_D₁ : Q_j ⊆ D₁ᶜ := by
        rintro _ ⟨wj, hwj, rfl⟩ hz1
        rcases hD₁_sub hz1 with hz0 | ⟨wq, hwq, hEq⟩
        · exact hQj_disj_DP ⟨wj, hwj, rfl⟩ (hD₀_sub_DP hz0)
        · have hw_eq : wq = wj := C.φ.symm.injective (Subtype.ext hEq)
          rw [hw_eq] at hwq
          rw [mem_crossingBallQuadrant_iff] at hwj hwq
          fin_cases j <;> simp [q_quad] at hwj hwq <;> linarith
      have hz_samp_D₁c : z_samp ∈ D₁ᶜ := hQj_disj_D₁ hz_samp_Qj
      let f₁ : PlanarFace G₁ ν₁ γ₁ := ConnectedComponents.mk ⟨z_samp, hz_samp_D₁c⟩
      let U₁ : Set ℂ := faceSet D₁ f₁
      have hU₁_sub_U₀ : U₁ ⊆ U₀ := by
        change faceSet D₁ f₁ ⊆ faceSet D₀ f₀
        rw [faceSet_mk hz_samp_D₁c, faceSet_mk hz_samp_D₀c]
        exact connectedComponentIn_mono _ (compl_subset_compl.mpr hD₀_sub_D₁)
      have hQj_sub_U₁ : Q_j ⊆ U₁ := by
        change Q_j ⊆ faceSet D₁ f₁
        rw [faceSet_mk hz_samp_D₁c]
        exact hQj_pre.subset_connectedComponentIn hz_samp_Qj hQj_disj_D₁
      have hmem_fr_U₁ : ∀ {v : V} (hvP : PH.Adj (Sum.inr xH) (Sum.inl v)) (hvS : Sum.inl v ∈ S₀)
          {z : ℂ}, z ∈ edgeInterior γP s(Sum.inr xH, Sum.inl v) → z ∈ closure Q_j →
          ν v ∈ frontier U₁ := fun {v} hvP hvS {z} hzint hzcl ↦ by
        let p₁ : S₀ ⊕ Bool := Sum.inl ⟨Sum.inr xH, hx_S₀⟩
        let q₁ : S₀ ⊕ Bool := Sum.inl ⟨Sum.inl v, hvS⟩
        have hpq₁ : G₁.Adj p₁ q₁ := hvP
        have hzint₁ : z ∈ G₁.edgeInterior γ₁ s(p₁, q₁) := by
          rw [hD₁.edgeInterior_mk hpq₁]
          rwa [hDP.edgeInterior_mk hvP] at hzint
        have hzfr₁ : z ∈ frontier U₁ := ⟨closure_mono hQj_sub_U₁ hzcl, fun hint ↦
          faceSet_subset_compl f₁ (interior_subset hint)
            (mem_planarDrawingSet_iff.mpr (Or.inr ⟨p₁, q₁, hpq₁,
              image_subset_range _ _ (hD₁.edgeInterior_mk hpq₁ ▸ hzint₁)⟩))⟩
        exact range_subset_frontier_of_edgeInterior_inter hD₁ hpq₁ f₁ ⟨z, hzint₁, hzfr₁⟩
          (γP hvP).target_mem_range
      have hνa_fr₁ : ν a ∈ frontier U₁ := hmem_fr_U₁ haP ha_S₀ hza_int hza_cl
      have hνb_fr₁ : ν b ∈ frontier U₁ := hmem_fr_U₁ hbP hb_S₀ hzb_int hzb_cl
      have hK_rem₁_cpt : IsCompact (D_rest ∩ U₁) := by
        have hEq : D_rest ∩ U₁ = D_rest ∩ closure U₁ := Subset.antisymm
          (inter_subset_inter_right _ subset_closure) fun z ⟨hzr, hzcl⟩ ↦ by
            rw [closure_eq_self_union_frontier] at hzcl
            exact ⟨hzr, hzcl.resolve_right fun hzfr ↦ Set.disjoint_left.mp hD₁_disj_rest
              (frontier_faceSet_subset isCompact_planarDrawingSet.isClosed f₁ hzfr) hzr⟩
        rw [hEq]; exact hD_rest_cpt.inter_right isClosed_closure
      have hU₁_pre : IsPreconnected U₁ := by
        change IsPreconnected (faceSet D₁ f₁)
        rw [faceSet_mk hz_samp_D₁c]
        exact isPreconnected_connectedComponentIn
      have hex_hole₁ : ¬ Bornology.IsBounded U₁ →
          ∃ z₀ : ℂ, z₀ ∉ closure U₁ ∧ IsPreconnected (U₁ᶜ \ {z₀}) := fun hunbdd₁ ↦ by
        have hT_disj_U₁ : Disjoint T_int U₁ := Set.disjoint_left.mpr fun z hzT hzU ↦ by
          have hU_sub : U₁ ⊆ T_int :=
            hU₁_pre.subset_of_closure_inter_subset hT_int_open
              ⟨z, hzU, hzT⟩ fun y ⟨hycl, hyU⟩ ↦ by
                by_contra hyT
                exact faceSet_subset_compl f₁ hyU (hcl_T_sdiff_sub ⟨hycl, hyT⟩)
          exact hunbdd₁ (hT_bdd.subset hU_sub)
        have hq₀_not_cl : q₀ ∉ closure U₁ := fun hcl ↦ by
          obtain ⟨z, hzT, hzU⟩ := _root_.mem_closure_iff.mp hcl T_int hT_int_open hq₀_T
          exact Set.disjoint_left.mp hT_disj_U₁ hzT hzU
        have hTcl_sub_U₁c : T_cl ⊆ U₁ᶜ := fun z hz hzU ↦ by
          by_cases hzT : z ∈ T_int
          · exact Set.disjoint_left.mp hT_disj_U₁ hzT hzU
          · exact faceSet_subset_compl f₁ hzU (hTcl_sdiff_sub ⟨hz, hzT⟩)
        have hD₁_pre : IsPreconnected D₁ := by
          let r₀ : S₀ ⊕ Bool := Sum.inr false
          have hr₀ : ν₁ r₀ ∈ D₁ := mem_planarDrawingSet_iff.mpr (Or.inl ⟨r₀, rfl⟩)
          have hjoin_walk : ∀ {p q : S₀ ⊕ Bool}, G₁.Walk p q → JoinedIn D₁ (ν₁ p) (ν₁ q) := by
            intro p q w
            induction w with
            | nil => exact JoinedIn.refl (mem_planarDrawingSet_iff.mpr (Or.inl ⟨_, rfl⟩))
            | @cons p' q' _ hpq _ ih =>
              exact JoinedIn.trans ⟨γ₁ hpq, fun u ↦
                mem_planarDrawingSet_iff.mpr (Or.inr ⟨p', q', hpq, mem_range_self u⟩)⟩ ih
          have hjoin_v : ∀ r : S₀ ⊕ Bool, JoinedIn D₁ (ν₁ r₀) (ν₁ r) := fun r ↦ by
            obtain ⟨w⟩ := hG₁_conn.preconnected r₀ r
            exact hjoin_walk w
          have hpc : IsPathConnected D₁ := ⟨ν₁ r₀, hr₀, fun {z} hz ↦ by
            rcases mem_planarDrawingSet_iff.mp hz with ⟨r, rfl⟩ | ⟨p, q, hpq, t, rfl⟩
            · exact hjoin_v r
            · exact (hjoin_v p).trans ⟨((γ₁ hpq).subpath 0 t).cast (γ₁ hpq).source.symm rfl,
                fun u ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨p, q, hpq, ⟨_, rfl⟩⟩)⟩⟩
          exact hpc.isConnected.isPreconnected
        have hD₁_sub_A : D₁ ⊆ U₁ᶜ \ {q₀} := fun z hz ↦
          ⟨fun hzU ↦ faceSet_subset_compl f₁ hzU hz,
            fun hEq ↦ Set.disjoint_left.mp hT_disj_D₁ (hEq ▸ hq₀_T) hz⟩
        have hex_Cy : ∀ y ∈ U₁ᶜ \ {q₀}, ∃ Cy : Set ℂ,
            IsPreconnected Cy ∧ y ∈ Cy ∧ Cy ⊆ U₁ᶜ \ {q₀} ∧ (Cy ∩ D₁).Nonempty := by
          intro y ⟨hyU₁c, hy_ne⟩
          by_cases hyD : y ∈ D₁
          · exact ⟨{y}, isPreconnected_singleton, rfl,
              singleton_subset_iff.mpr ⟨hyU₁c, hy_ne⟩, ⟨y, rfl, hyD⟩⟩
          · by_cases hyT : y ∈ T_int
            · obtain ⟨w, ⟨s, t, hs, ht, hst, hw⟩, rfl⟩ := hyT
              have hst_ne : ¬ (s = 1 / 3 ∧ t = 1 / 3) := fun ⟨hs3, ht3⟩ ↦ hy_ne (by
                have hwq_eq : w = w_q := Subtype.ext (by simp [hw, w_q, hs3, ht3])
                exact congrArg (Subtype.val ∘ C.φ.symm) hwq_eq)
              by_cases hs3 : s = 1 / 3
              · have ht3 : t ≠ 1 / 3 := fun ht3 ↦ hst_ne ⟨hs3, ht3⟩
                let pe : Metric.ball (0 : ℂ) 1 :=
                  ⟨t • c₂, by simpa using hseg_ball le_rfl ht.le (by linarith : (0 : ℝ) + t ≤ 1)⟩
                have hseg_pe : ∀ u : I,
                    ((1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ)) ∈ Metric.ball (0 : ℂ) 1 :=
                  fun u ↦ by
                    have hEq : (1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ) =
                        ((1 - (u : ℝ)) * s) • c₁ + t • c₂ := by
                      simp only [hw, pe]; module
                    rw [hEq]
                    exact hseg_ball (mul_nonneg (sub_nonneg.mpr u.2.2) hs.le) ht.le
                      (by nlinarith [u.2.1, u.2.2, hs.le, hst.le])
                let seg := mkTriArc w pe hseg_pe
                refine ⟨range seg, isPreconnected_range seg.continuous,
                  ⟨0, seg.source⟩, ?_, ⟨seg 1, mem_range_self 1, ?_⟩⟩
                · rintro _ ⟨u, rfl⟩
                  have hEq : (1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ) =
                      ((1 - (u : ℝ)) * s) • c₁ + t • c₂ := by simp only [hw, pe]; module
                  have hmem_Tcl : seg u ∈ T_cl :=
                    ⟨⟨(1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ), hseg_pe u⟩,
                      ⟨(1 - (u : ℝ)) * s, t, mul_nonneg (sub_nonneg.mpr u.2.2) hs.le, ht.le,
                        by nlinarith [u.2.1, u.2.2, hs.le, hst.le], hEq⟩, rfl⟩
                  refine ⟨hTcl_sub_U₁c hmem_Tcl, fun hq ↦ ht3 ?_⟩
                  have h1 := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext hq))
                  have h2 : (((1 - (u : ℝ)) * s) - 1 / 3) • c₁ + (t - 1 / 3) • c₂ = 0 := by
                    have h3 : (((1 - (u : ℝ)) * s) • c₁ + t • c₂) -
                        ((1 / 3 : ℝ) • c₁ + (1 / 3 : ℝ) • c₂) = 0 :=
                      sub_eq_zero.mpr (hEq.symm.trans h1)
                    convert h3 using 1; module
                  linarith [(hlin_tri h2).2]
                · let u₀ : I := ⟨t, ht.le, by linarith⟩
                  have hEq : seg 1 = α₀₂ u₀ := by
                    rw [seg.target]
                    exact congrArg (Subtype.val ∘ C.φ.symm)
                      (Subtype.ext (by simp [pe, w0, w2, u₀]))
                  exact hEq ▸ hα₀₂_D₁ u₀
              · let pe : Metric.ball (0 : ℂ) 1 :=
                  ⟨s • c₁, by simpa using hseg_ball hs.le le_rfl (by linarith : s + 0 ≤ 1)⟩
                have hseg_pe : ∀ u : I,
                    ((1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ)) ∈ Metric.ball (0 : ℂ) 1 :=
                  fun u ↦ by
                    have hEq : (1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ) =
                        s • c₁ + ((1 - (u : ℝ)) * t) • c₂ := by
                      simp only [hw, pe]; module
                    rw [hEq]
                    exact hseg_ball hs.le (mul_nonneg (sub_nonneg.mpr u.2.2) ht.le)
                      (by nlinarith [u.2.1, u.2.2, ht.le, hst.le])
                let seg := mkTriArc w pe hseg_pe
                refine ⟨range seg, isPreconnected_range seg.continuous,
                  ⟨0, seg.source⟩, ?_, ⟨seg 1, mem_range_self 1, ?_⟩⟩
                · rintro _ ⟨u, rfl⟩
                  have hEq : (1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ) =
                      s • c₁ + ((1 - (u : ℝ)) * t) • c₂ := by simp only [hw, pe]; module
                  have hmem_Tcl : seg u ∈ T_cl :=
                    ⟨⟨(1 - (u : ℝ)) • (w : ℂ) + (u : ℝ) • (pe : ℂ), hseg_pe u⟩,
                      ⟨s, (1 - (u : ℝ)) * t, hs.le, mul_nonneg (sub_nonneg.mpr u.2.2) ht.le,
                        by nlinarith [u.2.1, u.2.2, ht.le, hst.le], hEq⟩, rfl⟩
                  refine ⟨hTcl_sub_U₁c hmem_Tcl, fun hq ↦ hs3 ?_⟩
                  have h1 := congrArg Subtype.val (C.φ.symm.injective (Subtype.ext hq))
                  have h2 : (s - 1 / 3) • c₁ + (((1 - (u : ℝ)) * t) - 1 / 3) • c₂ = 0 := by
                    have h3 : (s • c₁ + ((1 - (u : ℝ)) * t) • c₂) -
                        ((1 / 3 : ℝ) • c₁ + (1 / 3 : ℝ) • c₂) = 0 :=
                      sub_eq_zero.mpr (hEq.symm.trans h1)
                    convert h3 using 1; module
                  linarith [(hlin_tri h2).1]
                · let u₀ : I := ⟨s, hs.le, by linarith⟩
                  have hEq : seg 1 = α₀₁ u₀ := by
                    rw [seg.target]
                    exact congrArg (Subtype.val ∘ C.φ.symm)
                      (Subtype.ext (by simp [pe, w0, w1, u₀]))
                  exact hEq ▸ hα₀₁_D₁ u₀
            · let W := connectedComponentIn D₁ᶜ y
              have hyW : y ∈ W := mem_connectedComponentIn hyD
              have hW_open : IsOpen W :=
                isCompact_planarDrawingSet.isClosed.isOpen_compl.connectedComponentIn
              refine ⟨closure W, isPreconnected_connectedComponentIn.closure,
                subset_closure hyW, ?_, ?_⟩
              · intro z hzcl
                refine ⟨fun hzU₁ ↦ ?_, fun hzq ↦ ?_⟩
                · obtain ⟨z', hz'U₁, hz'W⟩ := _root_.mem_closure_iff.mp hzcl U₁
                    (isOpen_faceSet isCompact_planarDrawingSet.isClosed f₁) hzU₁
                  have hU₁_eq : U₁ = connectedComponentIn D₁ᶜ z_samp := faceSet_mk hz_samp_D₁c
                  have hWU : W = U₁ := by
                    rw [hU₁_eq]
                    exact (connectedComponentIn_eq hz'W).trans
                      (connectedComponentIn_eq (hU₁_eq ▸ hz'U₁)).symm
                  exact hyU₁c (hWU ▸ hyW)
                · obtain ⟨z', hz'T, hz'W⟩ := _root_.mem_closure_iff.mp (hzq ▸ hzcl)
                    T_int hT_int_open hq₀_T
                  have hW_sub_T : W ⊆ T_int :=
                    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
                      hT_int_open ⟨z', hz'W, hz'T⟩ fun p ⟨hpcl, hpW⟩ ↦ by
                        by_contra hpT
                        exact connectedComponentIn_subset D₁ᶜ y hpW
                          (hcl_T_sdiff_sub ⟨hpcl, hpT⟩)
                  exact hyT (hW_sub_T hyW)
              · by_contra hdisj_empty
                have hcl_sub : closure W ⊆ D₁ᶜ := fun z hzcl hzD ↦
                  hdisj_empty ⟨z, hzcl, hzD⟩
                have hcl_W : closure W ⊆ W :=
                  isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
                    (subset_closure hyW) hcl_sub
                have hclopen : IsClopen W :=
                  ⟨closure_subset_iff_isClosed.mp hcl_W, hW_open⟩
                rcases isClopen_iff.mp hclopen with hW_emp | hW_univ
                · exact Set.notMem_empty y (hW_emp ▸ hyW)
                · have hmemW : ν₁ (Sum.inr false) ∈ W := hW_univ ▸ mem_univ _
                  exact connectedComponentIn_subset D₁ᶜ y hmemW
                    (mem_planarDrawingSet_iff.mpr (Or.inl ⟨Sum.inr false, rfl⟩))
        refine ⟨q₀, hq₀_not_cl, fun O₁ O₂ hO₁ hO₂ hsub hA₁ hA₂ ↦ ?_⟩
        have hD_split : (D₁ ∩ (O₁ ∩ O₂)).Nonempty ∨ D₁ ⊆ O₁ ∨ D₁ ⊆ O₂ := by
          by_cases h1 : (D₁ ∩ O₁).Nonempty
          · by_cases h2 : (D₁ ∩ O₂).Nonempty
            · exact Or.inl (hD₁_pre O₁ O₂ hO₁ hO₂ (hD₁_sub_A.trans hsub) h1 h2)
            · exact Or.inr (Or.inl fun z hz ↦ (hsub (hD₁_sub_A hz)).resolve_right
                fun hz2 ↦ h2 ⟨z, hz, hz2⟩)
          · exact Or.inr (Or.inr fun z hz ↦ (hsub (hD₁_sub_A hz)).resolve_left
              fun hz1 ↦ h1 ⟨z, hz, hz1⟩)
        rcases hD_split with ⟨z, hzD, hzO⟩ | hDO₁ | hDO₂
        · exact ⟨z, hD₁_sub_A hzD, hzO⟩
        · obtain ⟨y, hyA, hyO₂⟩ := hA₂
          obtain ⟨Cy, hCy_pre, hyCy, hCy_sub, w, hwCy, hwD⟩ := hex_Cy y hyA
          obtain ⟨z, hzCy, hzO⟩ := hCy_pre O₁ O₂ hO₁ hO₂ (hCy_sub.trans hsub)
            ⟨w, hwCy, hDO₁ hwD⟩ ⟨y, hyCy, hyO₂⟩
          exact ⟨z, hCy_sub hzCy, hzO⟩
        · obtain ⟨y, hyA, hyO₁⟩ := hA₁
          obtain ⟨Cy, hCy_pre, hyCy, hCy_sub, w, hwCy, hwD⟩ := hex_Cy y hyA
          obtain ⟨z, hzCy, hzO⟩ := hCy_pre O₁ O₂ hO₁ hO₂ (hCy_sub.trans hsub)
            ⟨y, hyCy, hyO₁⟩ ⟨w, hwCy, hDO₂ hwD⟩
          exact ⟨z, hCy_sub hzCy, hzO⟩
      obtain ⟨β, hβ_inj, hβ_ioo⟩ := exists_injective_path_in_faceSet_avoiding_compact
        hD₁ hG₁_conn hG₁_card2 f₁ hK_rem₁_cpt inter_subset_right hνa_fr₁ hνb_fr₁
        (hDH.isGoodDrawing.injective_vertex.ne hab.ne) hex_hole₁
      refine ⟨β, hβ_inj, fun z hz ↦ ?_⟩
      obtain ⟨hzU₁, hzK⟩ := hβ_ioo hz
      rw [hDP_eq_union]; rintro (hz0 | hzr)
      · exact faceSet_subset_compl f₀ (hU₁_sub_U₀ hzU₁) hz0
      · exact hzK ⟨hzr, hzU₁⟩
  obtain ⟨β, hβ_inj, hβ_ioo⟩ := hβ_ex
  exact exists_onePlaneDrawing_replace_edge hD hab hcross_ab hβ_inj
    (hDH.planarDrawingSet_planarization ▸ hβ_ioo)

private lemma exists_connected_skeleton_aux [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    (hconn : G.Connected) :
    ∀ (n : ℕ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsLocallyMaximalOnePlaneDrawing G ν γ → (crossingPairs G ν γ).ncard ≤ n →
      ∃ γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v),
        IsLocallyMaximalOnePlaneDrawing G ν γ' ∧
        (crossingPairs G ν γ').ncard ≤ (crossingPairs G ν γ).ncard ∧
        (skeleton G ν γ').Connected
  | n, γ, hLM, hn => by
    by_cases hsk : (skeleton G ν γ).Connected
    · exact ⟨γ, hLM, le_rfl, hsk⟩
    · have _ : Nonempty V := hconn.nonempty
      have hnot_all : ∃ p q : V, ¬ (skeleton G ν γ).Reachable p q := by
        by_contra hall; push Not at hall; exact hsk ⟨hall⟩
      obtain ⟨p₀, q₀, hpq₀⟩ := hnot_all
      have hex_edge : ∃ u₀ u₂ : V, G.Adj u₀ u₂ ∧ ¬ (skeleton G ν γ).Reachable u₀ u₂ := by
        obtain ⟨w⟩ := hconn.preconnected p₀ q₀
        induction w with
        | nil => exact (hpq₀ .rfl).elim
        | @cons u v q huv _ ih =>
          by_cases hreach : (skeleton G ν γ).Reachable u v
          · exact ih fun hvq ↦ hpq₀ (hreach.trans hvq)
          · exact ⟨u, v, huv, hreach⟩
      obtain ⟨u₀, u₂, h02, hnot_02⟩ := hex_edge
      have hcr_02 : IsCrossedEdge G ν γ s(u₀, u₂) := by
        by_contra hnc
        exact hnot_02 (SimpleGraph.Adj.reachable ⟨h02, hnc⟩)
      obtain ⟨e₂, hx_pf⟩ := hcr_02
      have he₂_mem : e₂ ∈ G.edgeSet := IsCrossedEdge.mem_edgeSet ⟨s(u₀, u₂), Sym2.eq_swap ▸ hx_pf⟩
      obtain ⟨u₁, u₃, rfl⟩ : ∃ u₁ u₃ : V, e₂ = s(u₁, u₃) := by
        induction e₂ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
      have h13 : G.Adj u₁ u₃ := he₂_mem
      let x : Crossing G ν γ := ⟨s(s(u₀, u₂), s(u₁, u₃)), hx_pf⟩
      obtain ⟨hadj01, _, hadj21, _⟩ := hLM.2 h02 h13 hx_pf
      have hex_a : ∃ a : V, a ∈ s(u₀, u₂) ∧ G.Adj a u₁ ∧ ¬ (skeleton G ν γ).Reachable a u₁ := by
        by_cases hr01 : (skeleton G ν γ).Reachable u₀ u₁
        · exact ⟨u₂, Sym2.mem_mk_right _ _, hadj21,
            fun hr21 ↦ hnot_02 (hr01.trans hr21.symm)⟩
        · exact ⟨u₀, Sym2.mem_mk_left _ _, hadj01, hr01⟩
      obtain ⟨a, ha_mem, ha1, hnot_a1⟩ := hex_a
      have hcr_a1 : IsCrossedEdge G ν γ s(a, u₁) := by
        by_contra hnc
        exact hnot_a1 (SimpleGraph.Adj.reachable ⟨ha1, hnc⟩)
      obtain ⟨γ₁, hD₁, hsub₁, hlt₁⟩ := exists_reroute_perimeter_edge hLM.1 (x := x) rfl ha_mem
        (Sym2.mem_mk_left u₁ u₃) ha1 hcr_a1
      have hLM₁ : IsLocallyMaximalOnePlaneDrawing G ν γ₁ :=
        ⟨hD₁, fun _ _ _ _ huv hwy hp ↦ hLM.2 huv hwy (hsub₁ _ hp)⟩
      cases n with
      | zero => omega
      | succ m =>
        obtain ⟨γ', hLM', hle', hsk'⟩ := exists_connected_skeleton_aux hconn m γ₁ hLM₁ (by omega)
        exact ⟨γ', hLM', hle'.trans hlt₁.le, hsk'⟩

/-- Connected-skeleton redrawing for locally maximal 1-plane drawings: every finite connected
locally maximal `1`-plane drawing can be redrawn without adding crossings (preserving local
maximality) so that its skeleton is connected. -/
theorem IsLocallyMaximalOnePlaneDrawing.exists_connected_skeleton [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hLM : IsLocallyMaximalOnePlaneDrawing G ν γ) (hconn : G.Connected) :
    ∃ γ' : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v),
      IsLocallyMaximalOnePlaneDrawing G ν γ' ∧
      (crossingPairs G ν γ').ncard ≤ (crossingPairs G ν γ).ncard ∧
      (skeleton G ν γ').Connected :=
  exists_connected_skeleton_aux hconn (crossingPairs G ν γ).ncard γ hLM le_rfl

/-- Connected-skeleton redrawing for locally maximal 1-planar graphs: every finite connected
locally maximal `1`-planar graph admits a locally maximal `1`-plane drawing with a connected
skeleton. -/
theorem IsLocallyMaximalOnePlanar.exists_connected_skeleton [Finite V] {G : SimpleGraph V}
    (hLM : IsLocallyMaximalOnePlanar G) (hconn : G.Connected) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsLocallyMaximalOnePlaneDrawing G ν γ ∧ (skeleton G ν γ).Connected := by
  obtain ⟨ν, γ, hD⟩ := hLM
  obtain ⟨γ', hD', -, hsk⟩ := hD.exists_connected_skeleton hconn
  exact ⟨ν, γ', hD', hsk⟩

end SkeletonConnectivity

end Papers.arxiv_2412_18595
