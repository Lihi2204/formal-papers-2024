/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan,
   Duong Thi Viet An, "Approximate optimality conditions and sensitivity analysis in nearly
   convex optimization", arXiv:2410.04710, https://arxiv.org/abs/2410.04710. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import Papers.arxiv_2410_04710.RelativeInterior
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Fenchel Conjugate of a Sum of Nearly Convex Functions

This module formalizes the exact infimal convolution formula for the Legendre–Fenchel conjugate
of a sum of two proper nearly convex functions on a finite-dimensional real inner product space
(Huy–Nam–Yen [15], Theorem 6.6), cited in Theorem 2.1 (`\label{sum-rule}`) of arXiv:2410.04710:

* `Papers.«arxiv-2410.04710».exists_fenchelConjugate_add_eq`: if `φ₁, φ₂ : E → EReal` are proper
  nearly convex functions satisfying `ri (dom φ₁) ∩ ri (dom φ₂) ≠ ∅`, then for every `ξ : E` with
  `(φ₁ + φ₂)⋆(ξ) ≠ ⊤`, there exist `ξ₁, ξ₂ : E` with `ξ₁ + ξ₂ = ξ` and
  `(φ₁ + φ₂)⋆(ξ) = φ₁⋆(ξ₁) + φ₂⋆(ξ₂)`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.04710`):

* Theorem 2.1 (lines 338–340): `exists_fenchelConjugate_add_eq`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

section FenchelConjugateSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma innerₗ_flip : (innerₗ E).flip = innerₗ E :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ real_inner_comm x y

/-- Every proper nearly convex function `φ` whose domain has nonempty relative interior admits
a continuous affine minorant, so `dom φ⋆ ≠ ∅`. -/
private theorem exists_fenchelConjugate_ne_top {φ : E → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (hφ : IsNearlyConvexFn φ)
    {x₀ : E} (hx₀_ri : x₀ ∈ intrinsicInterior ℝ (effDom φ)) :
    ∃ y₀ : E, TauCeti.fenchelConjugate (innerₗ E) φ y₀ ≠ ⊤ := by
  have hfx₀ : φ x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀_ri)
  set rx₀ := (φ x₀).toReal
  have hr_above : (x₀, rx₀ + 1) ∈ intrinsicInterior ℝ (epigraph φ) := by
    refine (hφ.mem_intrinsicInterior_epigraph_iff hbot).2 ⟨hx₀_ri, ?_⟩
    conv_lhs => rw [← EReal.coe_toReal hfx₀ (hbot x₀)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hr_below_not_cl : (x₀, rx₀ - 1) ∉ closure (epigraph φ) := by
    intro hcl_mem
    obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 (isNearlyConvexFn_iff.1 hφ)
    have h1 : (x₀, rx₀ + 1) ∈ intrinsicInterior ℝ C := by
      rwa [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC] at hr_above
    have h2 : (x₀, rx₀ - 1) ∈ intrinsicClosure ℝ C := by
      rw [intrinsicClosure_eq_closure]
      convert hcl_mem using 1
      exact (closure_eq_of_subset_closure hCD hDC).symm
    have hmid : (x₀, rx₀) ∈ intrinsicInterior ℝ (epigraph φ) := by
      rw [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC]
      refine hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        h1 h2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext
      · change (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ = x₀
        module
      · change (1 / 2 : ℝ) * (rx₀ + 1) + (1 / 2 : ℝ) * (rx₀ - 1) = rx₀
        ring
    have hlt := ((hφ.mem_intrinsicInterior_epigraph_iff hbot).1 hmid).2
    conv_lhs at hlt => rw [← EReal.coe_toReal hfx₀ (hbot x₀)]
    exact (EReal.coe_lt_coe_iff.1 hlt).false
  have hcl_conv : Convex ℝ (closure (epigraph φ)) := (isNearlyConvexFn_iff.1 hφ).convex_closure
  obtain ⟨f_sep, u, hbelow_sep, hepi_sep⟩ :=
    geometric_hahn_banach_point_closed hcl_conv isClosed_closure hr_below_not_cl
  let ℓ : E →L[ℝ] ℝ := f_sep.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let a : ℝ := f_sep (0, 1)
  have hf_decomp (x : E) (r : ℝ) : f_sep (x, r) = ℓ x + r * a := by
    have hxr : ((x, r) : E × ℝ) = (x, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hxr, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  rw [hf_decomp] at hbelow_sep
  have habove_sep : u < ℓ x₀ + rx₀ * a := by
    rw [← hf_decomp]
    exact hepi_sep (x₀, rx₀) (subset_closure (mem_epigraph_iff.2 (EReal.le_coe_toReal hfx₀)))
  have hapos : 0 < a := by linarith
  let y₀ : E := (InnerProductSpace.toDual ℝ E).symm ((-a⁻¹) • ℓ)
  refine ⟨y₀, ne_top_of_le_ne_top (EReal.coe_ne_top (-u / a))
    (TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_)⟩
  cases hφz : φ z with
  | bot => exact absurd hφz (hbot z)
  | top =>
    rw [EReal.sub_top]
    exact bot_le
  | coe rz =>
    have hrz : u < ℓ z + rz * a := by
      rw [← hf_decomp]
      exact hepi_sep (z, rz) (subset_closure (mem_epigraph_iff.2 (le_of_eq hφz)))
    have hinner : (innerₗ E z y₀ : ℝ) = (-a⁻¹) * ℓ z := by
      rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply,
        smul_apply, smul_eq_mul]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hinner]
    rw [le_div_iff₀ hapos]
    have hmul : (-a⁻¹ * ℓ z - rz) * a = -ℓ z - rz * a := by
      rw [sub_mul, neg_mul, neg_mul, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ hapos.ne', mul_one]
    linarith

/-- The real epigraph of the biconjugate `φ⋆⋆` of a proper nearly convex function `φ` with
nonempty conjugate domain equals `closure (epigraph φ)`. -/
private theorem epigraph_biconjugate_eq_closure {φ : E → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (htop_ne : ∃ x₀, φ x₀ ≠ ⊤)
    (hconj_ne : ∃ y₀, TauCeti.fenchelConjugate (innerₗ E) φ y₀ ≠ ⊤)
    (hφ : IsNearlyConvexFn φ) :
    epigraph (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ)) =
      closure (epigraph φ) := by
  let ψ := TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ)
  have hψ_lsc : LowerSemicontinuous ψ :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _
  have hψ_epi_closed : IsClosed (epigraph ψ) := by
    convert hψ_lsc.isClosed_epigraph.preimage (continuous_fst.prodMk
      (continuous_coe_real_ereal.comp continuous_snd)) using 1
    ext p
    exact mem_epigraph_iff
  have hsub1 : closure (epigraph φ) ⊆ epigraph ψ := by
    refine closure_minimal (fun ⟨x, r⟩ hxr ↦ ?_) hψ_epi_closed
    simp only [mem_epigraph_iff] at hxr ⊢
    have hle := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ E) φ x
    rw [innerₗ_flip] at hle
    exact hle.trans hxr
  refine subset_antisymm (fun ⟨x₀, t⟩ hx₀ψ ↦ ?_) hsub1
  by_contra hx₀_not_cl
  have hcl_conv : Convex ℝ (closure (epigraph φ)) := (isNearlyConvexFn_iff.1 hφ).convex_closure
  obtain ⟨f_sep, u, hx₀_sep, hepi_sep⟩ :=
    geometric_hahn_banach_point_closed hcl_conv isClosed_closure hx₀_not_cl
  let ℓ : E →L[ℝ] ℝ := f_sep.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let a : ℝ := f_sep (0, 1)
  have hf_decomp (x : E) (r : ℝ) : f_sep (x, r) = ℓ x + r * a := by
    have hxr : ((x, r) : E × ℝ) = (x, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hxr, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  rw [hf_decomp] at hx₀_sep
  have hepi_all (x : E) (r : ℝ) (hxr : φ x ≤ (r : EReal)) : u < ℓ x + r * a := by
    rw [← hf_decomp]
    exact hepi_sep (x, r) (subset_closure (mem_epigraph_iff.2 hxr))
  obtain ⟨x₁, hx₁⟩ := htop_ne
  have ha_nonneg : 0 ≤ a := by
    by_contra ha_neg
    push Not at ha_neg
    set r₁ := (φ x₁).toReal
    set s := |ℓ x₁ + r₁ * a - u| + 1
    have hr := hepi_all x₁ (r₁ + s / -a) ((EReal.le_coe_toReal hx₁).trans
      (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (div_nonneg (by positivity)
        (neg_nonneg.2 ha_neg.le)))))
    have hR : (r₁ + s / -a) * a = r₁ * a - s := by
      rw [add_mul, div_neg, neg_mul, div_mul_cancel₀ _ ha_neg.ne, sub_eq_add_neg]
    rw [hR] at hr
    linarith [le_abs_self (ℓ x₁ + r₁ * a - u)]
  have hminor : ∃ (ℓ' : E →L[ℝ] ℝ) (c : ℝ),
      (∀ z : E, ((ℓ' z + c : ℝ) : EReal) ≤ φ z) ∧ t < ℓ' x₀ + c := by
    rcases lt_or_eq_of_le ha_nonneg with hapos | ha0
    · refine ⟨(-a⁻¹) • ℓ, u / a, fun z ↦ ?_, ?_⟩
      · cases hφz : φ z with
        | bot => exact absurd hφz (hbot z)
        | top => exact le_top
        | coe rz =>
          have hr := hepi_all z rz (le_of_eq hφz)
          rw [smul_apply, smul_eq_mul, EReal.coe_le_coe_iff,
            neg_mul, ← sub_eq_neg_add, inv_mul_eq_div, div_sub_div_same, div_le_iff₀ hapos]
          linarith
      · rw [smul_apply, smul_eq_mul, neg_mul, ← sub_eq_neg_add,
          inv_mul_eq_div, div_sub_div_same, lt_div_iff₀ hapos]
        linarith
    · obtain ⟨y₀, hy₀⟩ := hconj_ne
      have hy₀_bot : TauCeti.fenchelConjugate (innerₗ E) φ y₀ ≠ ⊥ :=
        TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₁ y₀
      let ℓ₀ : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E y₀
      let c₀ : ℝ := -(TauCeti.fenchelConjugate (innerₗ E) φ y₀).toReal
      have hm₀z : ∀ (z : E) (rz : ℝ), φ z = (rz : EReal) → ℓ₀ z + c₀ ≤ rz := by
        intro z rz hφz
        have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ z y₀
        rw [hφz, ← EReal.coe_sub, ← EReal.coe_toReal hy₀ hy₀_bot, EReal.coe_le_coe_iff] at hsub
        have hℓ₀ : ℓ₀ z = innerₗ E z y₀ := by
          rw [innerₗ_apply_apply, real_inner_comm]
          rfl
        dsimp only [c₀]
        linarith
      rw [← ha0] at hx₀_sep hepi_all
      simp only [mul_zero, add_zero] at hx₀_sep hepi_all
      have hpos : 0 < u - ℓ x₀ := sub_pos.2 hx₀_sep
      set k := (|t| + |ℓ₀ x₀ + c₀| + 1) / (u - ℓ x₀)
      have hk : 0 ≤ k := div_nonneg (by positivity) hpos.le
      refine ⟨ℓ₀ + (-k) • ℓ, c₀ + k * u, fun z ↦ ?_, ?_⟩
      · cases hφz : φ z with
        | bot => exact absurd hφz (hbot z)
        | top => exact le_top
        | coe rz =>
          have h1 := hm₀z z rz hφz
          have huz : u < ℓ z := hepi_all z rz (le_of_eq hφz)
          rw [add_apply, smul_apply, smul_eq_mul, EReal.coe_le_coe_iff]
          nlinarith
      · rw [add_apply, smul_apply, smul_eq_mul]
        have hku : k * (u - ℓ x₀) = |t| + |ℓ₀ x₀ + c₀| + 1 := div_mul_cancel₀ _ hpos.ne'
        linarith [neg_abs_le (ℓ₀ x₀ + c₀), le_abs_self t]
  obtain ⟨ℓ', c, hle', hlt'⟩ := hminor
  let y : E := (InnerProductSpace.toDual ℝ E).symm ℓ'
  have hy_apply (z : E) : innerₗ E z y = ℓ' z := by
    rw [innerₗ_apply_apply, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hψ_ge : ((ℓ' x₀ + c : ℝ) : EReal) ≤ ψ x₀ := by
    rw [← hy_apply x₀]
    have h := TauCeti.coe_add_le_fenchelConjugate_flip_fenchelConjugate (innerₗ E)
      (fun z ↦ (hy_apply z).symm ▸ hle' z) x₀
    rwa [innerₗ_flip] at h
  simp only [mem_epigraph_iff] at hx₀ψ
  exact not_lt_of_ge (hψ_ge.trans hx₀ψ) (EReal.coe_lt_coe_iff.2 hlt')

/-- The biconjugate `φ⋆⋆` of a proper nearly convex function `φ` with nonempty conjugate domain
never takes `⊥` and has the same domain relative interior as `φ`. -/
private theorem biconjugate_properties {φ : E → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (htop_ne : ∃ x₀, φ x₀ ≠ ⊤)
    (hconj_ne : ∃ y₀, TauCeti.fenchelConjugate (innerₗ E) φ y₀ ≠ ⊤)
    (hφ : IsNearlyConvexFn φ) :
    (∀ x, TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ) x ≠ ⊥) ∧
      intrinsicInterior ℝ (effDom
        (TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ))) =
        intrinsicInterior ℝ (effDom φ) := by
  let ψ := TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ)
  have hepi_ψ : epigraph ψ = closure (epigraph φ) :=
    epigraph_biconjugate_eq_closure hbot htop_ne hconj_ne hφ
  have hψ_nc : IsNearlyConvexFn ψ := by
    rw [isNearlyConvexFn_iff, hepi_ψ]
    exact isNearlyConvex_of_convex (isNearlyConvexFn_iff.1 hφ).convex_closure
  have hψ_bot : ∀ x, ψ x ≠ ⊥ :=
    fun x ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ E) hconj_ne.choose_spec x
  refine ⟨hψ_bot, ?_⟩
  rw [hψ_nc.intrinsicInterior_effDom_eq ψ, hφ.intrinsicInterior_effDom_eq φ, hepi_ψ,
    (isNearlyConvexFn_iff.1 hφ).intrinsicInterior_closure_eq]

/-- Finite-dimensional Fenchel–Rockafellar conjugate exact infimal convolution under relative
interior domain intersection (`ri (dom f) ∩ ri (dom g) ≠ ∅`). -/
private theorem exists_fenchelConjugate_add_eq_convex {f g : E → EReal}
    (hf : Convex ℝ (epigraph f)) (hg : Convex ℝ (epigraph g))
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hri : (intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (effDom g)).Nonempty)
    {ξ : E} (hξ : TauCeti.fenchelConjugate (innerₗ E) (f + g) ξ ≠ ⊤) :
    ∃ ξ₁ ξ₂ : E, ξ₁ + ξ₂ = ξ ∧
      TauCeti.fenchelConjugate (innerₗ E) (f + g) ξ =
        TauCeti.fenchelConjugate (innerₗ E) f ξ₁ +
          TauCeti.fenchelConjugate (innerₗ E) g ξ₂ := by
  obtain ⟨x₀, hx₀f_ri, hx₀g_ri⟩ := hri
  have hfx₀ : f x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀f_ri)
  have hgx₀ : g x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀g_ri)
  let ft : E → EReal := fun x ↦ f x - ((innerₗ E x ξ : ℝ) : EReal)
  have hft_bot (x : E) : ft x ≠ ⊥ := by
    dsimp only [ft]
    rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff]
    exact ⟨hf_bot x, EReal.coe_ne_bot _⟩
  have hft_conv : Convex ℝ (epigraph ft) := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ a b ha hb hab
    simp only [mem_epigraph_iff, ft] at hr₁ hr₂ ⊢
    have hfx₁ : f x₁ ≠ ⊤ := by
      intro ht
      rw [ht, EReal.top_sub_coe] at hr₁
      exact not_le_of_gt (EReal.coe_lt_top r₁) hr₁
    have hfx₂ : f x₂ ≠ ⊤ := by
      intro ht
      rw [ht, EReal.top_sub_coe] at hr₂
      exact not_le_of_gt (EReal.coe_lt_top r₂) hr₂
    have h1 : f x₁ ≤ ((r₁ + innerₗ E x₁ ξ : ℝ) : EReal) := by
      rw [add_comm r₁, EReal.coe_add, add_comm]
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hr₁
    have h2 : f x₂ ≤ ((r₂ + innerₗ E x₂ ξ : ℝ) : EReal) := by
      rw [add_comm r₂, EReal.coe_add, add_comm]
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 hr₂
    have h1' : (x₁, r₁ + innerₗ E x₁ ξ) ∈ epigraph f := mem_epigraph_iff.2 h1
    have h2' : (x₂, r₂ + innerₗ E x₂ ξ) ∈ epigraph f := mem_epigraph_iff.2 h2
    have hcomb := hf h1' h2' ha hb hab
    rw [mem_epigraph_iff] at hcomb
    have hfst : ((a • (x₁, r₁ + innerₗ E x₁ ξ) + b • (x₂, r₂ + innerₗ E x₂ ξ) : E × ℝ)).1 =
        a • x₁ + b • x₂ := rfl
    have hsnd : ((a • (x₁, r₁ + innerₗ E x₁ ξ) + b • (x₂, r₂ + innerₗ E x₂ ξ) : E × ℝ)).2 =
        a * (r₁ + innerₗ E x₁ ξ) + b * (r₂ + innerₗ E x₂ ξ) := rfl
    rw [hfst, hsnd] at hcomb
    have hfx_comb : f (a • x₁ + b • x₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
    have hlin : innerₗ E (a • x₁ + b • x₂) ξ = a * innerₗ E x₁ ξ + b * innerₗ E x₂ ξ := by
      rw [innerₗ_apply_apply, inner_add_left, inner_smul_left, inner_smul_left]
      rfl
    rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_add]
    convert hcomb using 2
    change a * r₁ + b * r₂ + innerₗ E (a • x₁ + b • x₂) ξ =
      a * (r₁ + innerₗ E x₁ ξ) + b * (r₂ + innerₗ E x₂ ξ)
    linarith
  have heffDom_ft : effDom ft = effDom f := by
    ext x
    cases h : f x <;> simp [mem_effDom_iff, ft, h, ← EReal.coe_sub]
  have hinf_eq : (⨅ x : E, (ft x + g x)) = -TauCeti.fenchelConjugate (innerₗ E) (f + g) ξ := by
    have hneg : -(⨆ x, ((innerₗ E x ξ : ℝ) : EReal) - (f + g) x) =
        ⨅ x, -(((innerₗ E x ξ : ℝ) : EReal) - (f + g) x) :=
      OrderIso.map_iSup EReal.negOrderIso _
    rw [TauCeti.fenchelConjugate_apply, hneg]
    refine iInf_congr fun x ↦ ?_
    simp only [ft, Pi.add_apply]
    rw [EReal.neg_coe_sub, EReal.sub_coe_add_eq_add_sub]
  have hμ_bot : (⨅ x : E, (ft x + g x)) ≠ ⊥ := by
    rw [hinf_eq, ne_eq, EReal.neg_eq_bot_iff]
    exact hξ
  have hμ_top : (⨅ x : E, (ft x + g x)) ≠ ⊤ := by
    have hftx₀ : ft x₀ ≠ ⊤ := by
      rw [← mem_effDom_iff, heffDom_ft, mem_effDom_iff]
      exact hfx₀
    exact ne_top_of_le_ne_top (EReal.add_ne_top hftx₀ hgx₀) (iInf_le (fun x ↦ ft x + g x) x₀)
  set μ : ℝ := (⨅ x : E, (ft x + g x)).toReal
  have hμ_coe : (μ : EReal) = ⨅ x : E, (ft x + g x) := EReal.coe_toReal hμ_top hμ_bot
  let U : Set (WithLp 2 (E × ℝ)) := WithLp.toLp 2 '' TauCeti.strictEpigraph g
  let V : Set (WithLp 2 (E × ℝ)) :=
    WithLp.toLp 2 '' {q : E × ℝ | ft q.1 ≤ ((μ - q.2 : ℝ) : EReal)}
  have hg_epi : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    convert hg using 1
    ext p
    exact mem_epigraph_iff.symm
  have hU_conv : Convex ℝ U :=
    (TauCeti.convex_strictEpigraph_iff.2 hg_epi).linear_image
      ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap)
  have hV_conv : Convex ℝ V := by
    let aff : (E × ℝ) →ᵃ[ℝ] WithLp 2 (E × ℝ) :=
      { toFun := fun p : E × ℝ ↦ WithLp.toLp 2 (p.1, μ - p.2)
        linear :=
          { toFun := fun p : E × ℝ ↦ WithLp.toLp 2 (p.1, -p.2)
            map_add' := fun a b ↦ by
              apply WithLp.ofLp_injective 2
              ext <;> simp; ring
            map_smul' := fun c a ↦ by
              apply WithLp.ofLp_injective 2
              ext <;> simp }
        map_vadd' := fun p v ↦ by
          apply WithLp.ofLp_injective 2
          ext <;> simp [sub_eq_add_neg]; ring }
    have hV_img : aff '' epigraph ft = V := by
      ext q
      rcases q with ⟨x, r⟩
      simp only [V, aff, AffineMap.coe_mk, mem_image, mem_epigraph_iff, mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨a, s, has, heq⟩
        have h1 : a = x := congrArg (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).1) heq
        have h2 : μ - s = r := congrArg (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).2) heq
        subst h1 h2
        refine ⟨a, μ - s, ?_, rfl⟩
        simpa [sub_sub_cancel] using has
      · rintro ⟨a, r', hr', heq⟩
        have h1 : a = x := congrArg (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).1) heq
        have h2 : r' = r := congrArg (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).2) heq
        subst h1 h2
        exact ⟨a, μ - r', hr', by simp [sub_sub_cancel]⟩
    rw [← hV_img]
    exact hft_conv.affine_image aff
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨y, r⟩, hyU, rfl⟩ ⟨⟨x, s⟩, hxV, heq⟩
    have h1 : x = y := congrArg (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).1) heq
    have h2 : r = s := (congrArg (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).2) heq).symm
    subst h1 h2
    rw [TauCeti.mem_strictEpigraph_iff] at hyU
    simp only [mem_ofPred_eq] at hxV
    have hgy_top : g x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hyU.le
    have hftx_top : ft x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (μ - r)) hxV
    have hgy_lt : (g x).toReal < r := by
      rwa [← EReal.coe_toReal hgy_top (hg_bot x), EReal.coe_lt_coe_iff] at hyU
    have hftx_le : (ft x).toReal ≤ μ - r := by
      rwa [← EReal.coe_toReal hftx_top (hft_bot x), EReal.coe_le_coe_iff] at hxV
    have hsum_lt : ft x + g x < (μ : EReal) := by
      rw [← EReal.coe_toReal hftx_top (hft_bot x), ← EReal.coe_toReal hgy_top (hg_bot x),
        ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    have hle : (μ : EReal) ≤ ft x + g x := by
      rw [hμ_coe]
      exact iInf_le (fun z ↦ ft z + g z) x
    exact (hle.trans_lt hsum_lt).false
  have hu₀ : WithLp.toLp 2 (x₀, (g x₀).toReal + 1) ∈ U := by
    refine ⟨(x₀, (g x₀).toReal + 1), ?_, rfl⟩
    rw [TauCeti.mem_strictEpigraph_iff]
    dsimp only
    conv_lhs => rw [← EReal.coe_toReal hgx₀ (hg_bot x₀)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hftx₀ : ft x₀ ≠ ⊤ := by
    rw [← mem_effDom_iff, heffDom_ft, mem_effDom_iff]
    exact hfx₀
  have hv₀ : WithLp.toLp 2 (x₀, μ - (ft x₀).toReal) ∈ V := by
    refine ⟨(x₀, μ - (ft x₀).toReal), ?_, rfl⟩
    simp only [mem_ofPred_eq, sub_sub_cancel]
    exact EReal.le_coe_toReal hftx₀
  let Ω : Set (WithLp 2 (E × ℝ)) := U - V
  have hΩ_nc : IsNearlyConvex Ω := isNearlyConvex_of_convex (hU_conv.sub hV_conv)
  have hΩ_ne : Ω.Nonempty := ⟨_, sub_mem_sub hu₀ hv₀⟩
  have h0_not_Ω : (0 : WithLp 2 (E × ℝ)) ∉ intrinsicInterior ℝ Ω := by
    intro h0ri
    obtain ⟨u, hu, v, hv, huv⟩ := intrinsicInterior_subset h0ri
    have heq : u = v := sub_eq_zero.1 huv
    exact Set.disjoint_left.1 hdisj hu (heq ▸ hv)
  obtain ⟨w, z₀, hz₀Ω, hsep_le, hsep_lt⟩ := hΩ_nc.exists_proper_sep_point hΩ_ne h0_not_Ω
  simp only [inner_zero_right] at hsep_le hsep_lt
  set η₀ : E := (WithLp.ofLp w).1
  set α : ℝ := (WithLp.ofLp w).2
  have hw_inner (p : E × ℝ) : inner ℝ w (WithLp.toLp 2 p) = inner ℝ η₀ p.1 + α * p.2 := by
    rw [WithLp.prod_inner_apply]
    simp [η₀, α, mul_comm]
  have hsep_pair : ∀ {y x : E} {r s : ℝ}, g y < (r : EReal) →
      ft x ≤ ((μ - s : ℝ) : EReal) →
      inner ℝ η₀ x + α * s ≤ inner ℝ η₀ y + α * r := by
    intro y x r s hyr hxs
    have hmem : WithLp.toLp 2 (y, r) - WithLp.toLp 2 (x, s) ∈ Ω :=
      sub_mem_sub ⟨(y, r), TauCeti.mem_strictEpigraph_iff.2 hyr, rfl⟩ ⟨(x, s), hxs, rfl⟩
    have h0 := hsep_le _ hmem
    rw [inner_sub_right, hw_inner, hw_inner] at h0
    linarith
  have hα_pos : 0 < α := by
    have hα_nonneg : 0 ≤ α := by
      by_contra hα_neg
      push Not at hα_neg
      let s := μ - (ft x₀).toReal
      let r := max ((g x₀).toReal + 1) ((α * s - 1) / α)
      have hr_gt : g x₀ < (r : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal hgx₀ (hg_bot x₀)]
        rw [EReal.coe_lt_coe_iff]
        exact (lt_add_one _).trans_le (le_max_left _ _)
      have hxs : ft x₀ ≤ ((μ - s : ℝ) : EReal) := by
        simpa [s, sub_sub_cancel] using EReal.le_coe_toReal hftx₀
      have h1 := hsep_pair hr_gt hxs
      have h2 : α * r ≤ α * s - 1 :=
        (div_le_iff_of_neg hα_neg).1 (le_max_right _ _) |> fun h ↦ by rwa [mul_comm] at h
      linarith
    rcases lt_or_eq_of_le hα_nonneg with hgt | hα0
    · exact hgt
    · exfalso
      have hx₀_ft : x₀ ∈ effDom ft := by rw [heffDom_ft]; exact mem_effDom_iff.2 hfx₀
      have hx₀_g : x₀ ∈ effDom g := mem_effDom_iff.2 hgx₀
      have hdom_le : ∀ x ∈ effDom ft, ∀ y ∈ effDom g, inner ℝ η₀ x ≤ inner ℝ η₀ y := by
        intro x hx y hy
        have hx' : ft x ≠ ⊤ := mem_effDom_iff.1 hx
        have hy' : g y ≠ ⊤ := mem_effDom_iff.1 hy
        have hr_lt : g y < (((g y).toReal + 1 : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal hy' (hg_bot y)]
          rw [EReal.coe_lt_coe_iff]
          linarith
        have h1 := hsep_pair (y := y) (x := x) (r := (g y).toReal + 1) (s := μ - (ft x).toReal)
          hr_lt (by simpa [sub_sub_cancel] using EReal.le_coe_toReal hx')
        rw [← hα0] at h1
        linarith
      have hconst_g : ∀ y ∈ effDom g, inner ℝ η₀ y = inner ℝ η₀ x₀ := by
        intro y hy
        refine le_antisymm ?_ (hdom_le x₀ hx₀_ft y hy)
        have hv : y - x₀ ∈ (affineSpan ℝ (effDom g)).direction := by
          rw [direction_affineSpan]
          exact vsub_mem_vectorSpan ℝ hy (intrinsicInterior_subset hx₀g_ri)
        obtain ⟨t, htmem, htneg⟩ :=
          (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀g_ri hv).filter_mono
            nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
        replace htneg : t < 0 := mem_Iio.1 htneg
        have hle := hdom_le x₀ hx₀_ft _ htmem
        rw [inner_add_right, inner_smul_right, inner_sub_right] at hle
        nlinarith
      have hconst_f : ∀ x ∈ effDom ft, inner ℝ η₀ x = inner ℝ η₀ x₀ := by
        intro x hx
        refine le_antisymm (hdom_le x hx x₀ hx₀_g) ?_
        have hx_domf : x ∈ effDom f := by rwa [← heffDom_ft]
        have hv : x - x₀ ∈ (affineSpan ℝ (effDom f)).direction := by
          rw [direction_affineSpan]
          exact vsub_mem_vectorSpan ℝ hx_domf (intrinsicInterior_subset hx₀f_ri)
        obtain ⟨t, htmem, htneg⟩ :=
          (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀f_ri hv).filter_mono
            nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
        replace htneg : t < 0 := mem_Iio.1 htneg
        have htmem_ft : x₀ + t • (x - x₀) ∈ effDom ft := by rwa [heffDom_ft]
        have hle := hdom_le _ htmem_ft x₀ hx₀_g
        rw [inner_add_right, inner_smul_right, inner_sub_right] at hle
        nlinarith
      obtain ⟨_, ⟨⟨y, r⟩, hyU, rfl⟩, _, ⟨⟨x, s⟩, hxV, rfl⟩, rfl⟩ := hz₀Ω
      rw [inner_sub_right, hw_inner, hw_inner, ← hα0] at hsep_lt
      have hy_dom : y ∈ effDom g :=
        mem_effDom_iff.2 (ne_top_of_lt ((TauCeti.mem_strictEpigraph_iff).1 hyU))
      have hx_dom : x ∈ effDom ft :=
        mem_effDom_iff.2 (ne_top_of_le_ne_top (EReal.coe_ne_top _) hxV)
      rw [hconst_g y hy_dom, hconst_f x hx_dom] at hsep_lt
      linarith
  let ζ : E := α⁻¹ • η₀
  have hζ_ineq : ∀ {y x : E} {r s : ℝ}, g y < (r : EReal) →
      ft x ≤ ((μ - s : ℝ) : EReal) →
      inner ℝ ζ x + s ≤ inner ℝ ζ y + r := by
    intro y x r s hyr hxs
    have h1 := hsep_pair hyr hxs
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hα_pos.le)
    have hα_cancel : α⁻¹ * α = 1 := inv_mul_cancel₀ hα_pos.ne'
    have hmul' : α⁻¹ * inner ℝ η₀ x + s ≤ α⁻¹ * inner ℝ η₀ y + r := by
      calc α⁻¹ * inner ℝ η₀ x + s
          = α⁻¹ * (inner ℝ η₀ x + α * s) := by
            rw [mul_add, ← mul_assoc, hα_cancel, one_mul]
        _ ≤ α⁻¹ * (inner ℝ η₀ y + α * r) := hmul
        _ = α⁻¹ * inner ℝ η₀ y + r := by
            rw [mul_add, ← mul_assoc, hα_cancel, one_mul]
    simpa only [ζ, inner_smul_left, RCLike.conj_to_real] using hmul'
  have hconj_bound : ∀ (y x : E), ((innerₗ E y (-ζ) : ℝ) : EReal) - g y +
      (((innerₗ E x ζ : ℝ) : EReal) - ft x) ≤ ((-μ : ℝ) : EReal) := by
    intro y x
    rcases eq_or_ne (g y) ⊤ with hgy | hgy
    · rw [hgy, EReal.sub_top, EReal.bot_add]
      exact bot_le
    rcases eq_or_ne (ft x) ⊤ with hftx | hftx
    · rw [hftx, EReal.sub_top, EReal.add_bot]
      exact bot_le
    rw [← EReal.coe_toReal hgy (hg_bot y), ← EReal.coe_toReal hftx (hft_bot x),
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hyr : g y < (((g y).toReal + ε : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hgy (hg_bot y)]
      rw [EReal.coe_lt_coe_iff]
      linarith
    have hxs : ft x ≤ ((μ - (μ - (ft x).toReal) : ℝ) : EReal) := by
      simpa [sub_sub_cancel] using EReal.le_coe_toReal hftx
    have h1 : inner ℝ x ζ + (μ - (ft x).toReal) ≤ inner ℝ y ζ + ((g y).toReal + ε) := by
      simpa only [real_inner_comm] using hζ_ineq hyr hxs
    have hinner1 : (innerₗ E y (-ζ) : ℝ) = -inner ℝ y ζ := by
      rw [innerₗ_apply_apply, inner_neg_right]
    have hinner2 : (innerₗ E x ζ : ℝ) = inner ℝ x ζ := innerₗ_apply_apply x ζ
    rw [hinner1, hinner2]
    linarith
  let ξ₁ : E := ζ + ξ
  let ξ₂ : E := -ζ
  have hft_conj_eq : TauCeti.fenchelConjugate (innerₗ E) ft ζ =
      TauCeti.fenchelConjugate (innerₗ E) f ξ₁ := by
    rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
    refine iSup_congr fun x ↦ ?_
    simp only [ft, ξ₁, innerₗ_apply_apply, inner_add_right, real_inner_comm]
    cases hf_val : f x with
    | bot => exact absurd hf_val (hf_bot x)
    | top => simp
    | coe rx =>
      norm_cast
      ring
  have hf_le : TauCeti.fenchelConjugate (innerₗ E) f ξ₁ +
      TauCeti.fenchelConjugate (innerₗ E) g ξ₂ ≤
      TauCeti.fenchelConjugate (innerₗ E) (f + g) ξ := by
    rw [← hft_conj_eq]
    have hneg_mu : ((-μ : ℝ) : EReal) = TauCeti.fenchelConjugate (innerₗ E) (f + g) ξ := by
      rw [EReal.coe_neg, hμ_coe, hinf_eq, neg_neg]
    rw [← hneg_mu]
    have hsup1 : TauCeti.fenchelConjugate (innerₗ E) ft ζ +
        TauCeti.fenchelConjugate (innerₗ E) g ξ₂ =
        ⨆ (y : E) (x : E), (((innerₗ E y ξ₂ : ℝ) : EReal) - g y +
          (((innerₗ E x ζ : ℝ) : EReal) - ft x)) := by
      rw [add_comm, TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      refine le_antisymm ?_ ?_
      · refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
        obtain ⟨y, hy⟩ := lt_iSup_iff.1 ha
        obtain ⟨x, hx⟩ := lt_iSup_iff.1 hb
        exact (add_le_add hy.le hx.le).trans
          ((le_iSup _ x).trans (le_iSup (fun y' ↦ ⨆ x', ((innerₗ E y' ξ₂ : ℝ) : EReal) - g y' +
            (((innerₗ E x' ζ : ℝ) : EReal) - ft x')) y))
      · refine iSup_le fun y ↦ iSup_le fun x ↦ ?_
        exact add_le_add (le_iSup (fun y' ↦ ((innerₗ E y' ξ₂ : ℝ) : EReal) - g y') y)
          (le_iSup (fun x' ↦ ((innerₗ E x' ζ : ℝ) : EReal) - ft x') x)
    rw [hsup1]
    exact iSup_le fun y ↦ iSup_le fun x ↦ hconj_bound y x
  have hge := TauCeti.fenchelConjugate_add_le_infimalConv (innerₗ E) hf_bot hg_bot
    ⟨x₀, hfx₀, hgx₀⟩ ξ
  have hconv_le : TauCeti.infimalConv (TauCeti.fenchelConjugate (innerₗ E) f)
      (TauCeti.fenchelConjugate (innerₗ E) g) ξ ≤
      TauCeti.fenchelConjugate (innerₗ E) f ξ₁ + TauCeti.fenchelConjugate (innerₗ E) g ξ₂ := by
    have hsub : ξ - ξ₁ = ξ₂ := by
      dsimp only [ξ₁, ξ₂]
      abel
    rw [← hsub]
    exact TauCeti.infimalConv_le _ _ ξ ξ₁
  refine ⟨ξ₁, ξ₂, by dsimp only [ξ₁, ξ₂]; abel, le_antisymm (hge.trans hconv_le) hf_le⟩

/-- **Huy–Nam–Yen [15, Theorem 6.6]**: If `φ₁, φ₂ : E → EReal` are proper nearly convex functions
on a finite-dimensional real inner product space satisfying `ri (dom φ₁) ∩ ri (dom φ₂) ≠ ∅`, then
for every `ξ : E` with `(φ₁ + φ₂)⋆(ξ) ≠ ⊤` there exist `ξ₁, ξ₂ : E` with `ξ₁ + ξ₂ = ξ` and
`(φ₁ + φ₂)⋆(ξ) = φ₁⋆(ξ₁) + φ₂⋆(ξ₂)`. -/
theorem exists_fenchelConjugate_add_eq {φ₁ φ₂ : E → EReal}
    (hbot₁ : ∀ x, φ₁ x ≠ ⊥) (hbot₂ : ∀ x, φ₂ x ≠ ⊥)
    (hφ₁ : IsNearlyConvexFn φ₁) (hφ₂ : IsNearlyConvexFn φ₂)
    (hri : (intrinsicInterior ℝ (effDom φ₁) ∩ intrinsicInterior ℝ (effDom φ₂)).Nonempty)
    {ξ : E} (hξ : TauCeti.fenchelConjugate (innerₗ E) (φ₁ + φ₂) ξ ≠ ⊤) :
    ∃ ξ₁ ξ₂ : E, ξ₁ + ξ₂ = ξ ∧
      TauCeti.fenchelConjugate (innerₗ E) (φ₁ + φ₂) ξ =
        TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁ +
          TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂ := by
  obtain ⟨x₀, hx₀₁_ri, hx₀₂_ri⟩ := hri
  have hfx₀ : φ₁ x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀₁_ri)
  have hgx₀ : φ₂ x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀₂_ri)
  have hconj_ne₁ := exists_fenchelConjugate_ne_top hbot₁ hφ₁ hx₀₁_ri
  have hconj_ne₂ := exists_fenchelConjugate_ne_top hbot₂ hφ₂ hx₀₂_ri
  let ψ₁ := TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ₁)
  let ψ₂ := TauCeti.fenchelConjugate (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) φ₂)
  obtain ⟨hψ₁_bot, hψ₁_ri⟩ := biconjugate_properties hbot₁ ⟨x₀, hfx₀⟩ hconj_ne₁ hφ₁
  obtain ⟨hψ₂_bot, hψ₂_ri⟩ := biconjugate_properties hbot₂ ⟨x₀, hgx₀⟩ hconj_ne₂ hφ₂
  have hψ₁_conv : Convex ℝ (epigraph ψ₁) := by
    convert TauCeti.convex_epigraph_fenchelConjugate (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) φ₁) using 1
    ext p
    exact mem_epigraph_iff
  have hψ₂_conv : Convex ℝ (epigraph ψ₂) := by
    convert TauCeti.convex_epigraph_fenchelConjugate (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) φ₂) using 1
    ext p
    exact mem_epigraph_iff
  have hψ₁_le : ψ₁ ≤ φ₁ := by
    have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ E) φ₁
    rwa [innerₗ_flip] at h
  have hψ₂_le : ψ₂ ≤ φ₂ := by
    have h := TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ E) φ₂
    rwa [innerₗ_flip] at h
  have hconj_eq : TauCeti.fenchelConjugate (innerₗ E) (φ₁ + φ₂) =
      TauCeti.fenchelConjugate (innerₗ E) (ψ₁ + ψ₂) := by
    ext ζ
    refine le_antisymm
      (TauCeti.fenchelConjugate_antitone (innerₗ E) (add_le_add hψ₁_le hψ₂_le) ζ) ?_
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
    rcases eq_or_ne ((ψ₁ + ψ₂) x) ⊤ with htop | hne_top
    · rw [htop, EReal.sub_top]
      exact bot_le
    have hne_bot : (ψ₁ + ψ₂) x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hψ₁_bot x, hψ₂_bot x⟩
    have hψ₁x : ψ₁ x ≠ ⊤ := by
      intro ht
      rw [Pi.add_apply, ht, EReal.top_add_of_ne_bot (hψ₂_bot x)] at hne_top
      exact hne_top rfl
    have hψ₂x : ψ₂ x ≠ ⊤ := by
      intro ht
      rw [Pi.add_apply, ht, EReal.add_top_of_ne_bot (hψ₁_bot x)] at hne_top
      exact hne_top rfl
    have hrx₀₁ : (x₀, (φ₁ x₀).toReal + 1) ∈ intrinsicInterior ℝ (epigraph φ₁) := by
      refine (hφ₁.mem_intrinsicInterior_epigraph_iff hbot₁).2 ⟨hx₀₁_ri, ?_⟩
      conv_lhs => rw [← EReal.coe_toReal hfx₀ (hbot₁ x₀)]
      rw [EReal.coe_lt_coe_iff]
      linarith
    have hrx₀₂ : (x₀, (φ₂ x₀).toReal + 1) ∈ intrinsicInterior ℝ (epigraph φ₂) := by
      refine (hφ₂.mem_intrinsicInterior_epigraph_iff hbot₂).2 ⟨hx₀₂_ri, ?_⟩
      conv_lhs => rw [← EReal.coe_toReal hgx₀ (hbot₂ x₀)]
      rw [EReal.coe_lt_coe_iff]
      linarith
    refine EReal.ge_of_forall_gt_iff_ge.1 fun b hb ↦ ?_
    obtain ⟨C₁, hC₁, hC₁sub, hsubC₁⟩ := isNearlyConvex_iff.1 (isNearlyConvexFn_iff.1 hφ₁)
    obtain ⟨C₂, hC₂, hC₂sub, hsubC₂⟩ := isNearlyConvex_iff.1 (isNearlyConvexFn_iff.1 hφ₂)
    have hmem₁ : (x, (ψ₁ x).toReal) ∈ closure C₁ := by
      rw [← closure_eq_of_subset_closure hC₁sub hsubC₁,
        ← epigraph_biconjugate_eq_closure hbot₁ ⟨x₀, hfx₀⟩ hconj_ne₁ hφ₁, mem_epigraph_iff]
      exact EReal.le_coe_toReal hψ₁x
    have hmem₂ : (x, (ψ₂ x).toReal) ∈ closure C₂ := by
      rw [← closure_eq_of_subset_closure hC₂sub hsubC₂,
        ← epigraph_biconjugate_eq_closure hbot₂ ⟨x₀, hgx₀⟩ hconj_ne₂ hφ₂, mem_epigraph_iff]
      exact EReal.le_coe_toReal hψ₂x
    have hc₁ : (x₀, (φ₁ x₀).toReal + 1) ∈ intrinsicInterior ℝ C₁ := by
      rwa [IsNearlyConvex.intrinsicInterior_eq_core hC₁ hC₁sub hsubC₁] at hrx₀₁
    have hc₂ : (x₀, (φ₂ x₀).toReal + 1) ∈ intrinsicInterior ℝ C₂ := by
      rwa [IsNearlyConvex.intrinsicInterior_eq_core hC₂ hC₂sub hsubC₂] at hrx₀₂
    have hsum_toReal : ((ψ₁ + ψ₂) x).toReal = (ψ₁ x).toReal + (ψ₂ x).toReal := by
      conv_lhs =>
        rw [Pi.add_apply, ← EReal.coe_toReal hψ₁x (hψ₁_bot x),
          ← EReal.coe_toReal hψ₂x (hψ₂_bot x), ← EReal.coe_add]
      rw [EReal.toReal_coe]
    have hb_lt : b < innerₗ E x ζ - ((ψ₁ x).toReal + (ψ₂ x).toReal) := by
      rw [← EReal.coe_toReal hne_top hne_bot, hsum_toReal, ← EReal.coe_sub,
        EReal.coe_lt_coe_iff] at hb
      exact hb
    set δ := (innerₗ E x ζ - ((ψ₁ x).toReal + (ψ₂ x).toReal) - b) / (2 * (‖ζ‖ + 2))
    have hδpos : 0 < δ := by positivity
    let t := min (1 / 2 : ℝ) (δ / (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
      ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1))
    have htpos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let p₁ := (1 - t) • (x, (ψ₁ x).toReal) + t • (x₀, (φ₁ x₀).toReal + 1)
    let p₂ := (1 - t) • (x, (ψ₂ x).toReal) + t • (x₀, (φ₂ x₀).toReal + 1)
    have hp₁ : p₁ ∈ C₁ := intrinsicInterior_subset
      (hC₁.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc₁
        (by rwa [intrinsicClosure_eq_closure]) ⟨t, 1 - t, htpos, sub_pos.2 ht1,
          add_sub_cancel t 1, by dsimp only [p₁]; abel⟩)
    have hp₂ : p₂ ∈ C₂ := intrinsicInterior_subset
      (hC₂.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc₂
        (by rwa [intrinsicClosure_eq_closure]) ⟨t, 1 - t, htpos, sub_pos.2 ht1,
          add_sub_cancel t 1, by dsimp only [p₂]; abel⟩)
    have hp₁_fst : p₁.1 = p₂.1 := rfl
    have hsum_p : (φ₁ + φ₂) p₁.1 ≤ ((p₁.2 + p₂.2 : ℝ) : EReal) := by
      rw [Pi.add_apply, EReal.coe_add]
      exact add_le_add (mem_epigraph_iff.1 (hC₁sub hp₁))
        (hp₁_fst ▸ mem_epigraph_iff.1 (hC₂sub hp₂))
    have hdist_x : ‖p₁.1 - x‖ ≤ δ := by
      have heq : p₁.1 - x = (-t) • (x - x₀) := by
        change (1 - t) • x + t • x₀ - x = (-t) • (x - x₀)
        match_scalars <;> ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos htpos]
      have hnorm_le : ‖x - x₀‖ ≤ ‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ :=
        norm_fst_le ((x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1))
      have hle1 : ‖x - x₀‖ ≤ ‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
          ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1 := by
        linarith [norm_nonneg ((x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1))]
      calc t * ‖x - x₀‖ ≤
            (δ / (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
              ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1)) *
            (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
              ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1) :=
          mul_le_mul (min_le_right (1 / 2 : ℝ) _) hle1 (norm_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have hdist_r₁ : |p₁.2 - (ψ₁ x).toReal| ≤ δ := by
      have heq : p₁.2 - (ψ₁ x).toReal = (-t) * ((ψ₁ x).toReal - ((φ₁ x₀).toReal + 1)) := by
        change (1 - t) * (ψ₁ x).toReal + t * ((φ₁ x₀).toReal + 1) - (ψ₁ x).toReal = _
        ring
      rw [heq, abs_mul, abs_neg, abs_of_pos htpos]
      have hnorm_le : |(ψ₁ x).toReal - ((φ₁ x₀).toReal + 1)| ≤
          ‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ :=
        norm_snd_le ((x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1))
      have hle1 : |(ψ₁ x).toReal - ((φ₁ x₀).toReal + 1)| ≤
          ‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
          ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1 := by
        linarith [norm_nonneg ((x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1))]
      calc t * |(ψ₁ x).toReal - ((φ₁ x₀).toReal + 1)| ≤
            (δ / (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
              ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1)) *
            (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
              ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1) :=
          mul_le_mul (min_le_right (1 / 2 : ℝ) _) hle1 (abs_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have hdist_r₂ : |p₂.2 - (ψ₂ x).toReal| ≤ δ := by
      have heq : p₂.2 - (ψ₂ x).toReal = (-t) * ((ψ₂ x).toReal - ((φ₂ x₀).toReal + 1)) := by
        change (1 - t) * (ψ₂ x).toReal + t * ((φ₂ x₀).toReal + 1) - (ψ₂ x).toReal = _
        ring
      rw [heq, abs_mul, abs_neg, abs_of_pos htpos]
      have hnorm_le : |(ψ₂ x).toReal - ((φ₂ x₀).toReal + 1)| ≤
          ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ :=
        norm_snd_le ((x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1))
      have hle1 : |(ψ₂ x).toReal - ((φ₂ x₀).toReal + 1)| ≤
          ‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
          ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1 := by
        linarith [norm_nonneg ((x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1))]
      calc t * |(ψ₂ x).toReal - ((φ₂ x₀).toReal + 1)| ≤
            (δ / (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
              ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1)) *
            (‖(x, (ψ₁ x).toReal) - (x₀, (φ₁ x₀).toReal + 1)‖ +
              ‖(x, (ψ₂ x).toReal) - (x₀, (φ₂ x₀).toReal + 1)‖ + 1) :=
          mul_le_mul (min_le_right (1 / 2 : ℝ) _) hle1 (abs_nonneg _) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    have hinner_diff : |innerₗ E p₁.1 ζ - innerₗ E x ζ| ≤ δ * ‖ζ‖ := by
      rw [innerₗ_apply_apply, innerₗ_apply_apply, ← inner_sub_left]
      exact (abs_real_inner_le_norm (p₁.1 - x) ζ).trans
        (mul_le_mul_of_nonneg_right hdist_x (norm_nonneg ζ))
    have hb_p : ((b : ℝ) : EReal) ≤ (innerₗ E p₁.1 ζ : EReal) - (φ₁ + φ₂) p₁.1 := by
      have hle_real : b ≤ innerₗ E p₁.1 ζ - (p₁.2 + p₂.2) := by
        have h1 := (abs_le.1 hinner_diff).1
        have h2 := (abs_le.1 hdist_r₁).2
        have h3 := (abs_le.1 hdist_r₂).2
        have hδ_bound :
            δ * (‖ζ‖ + 2) ≤ (innerₗ E x ζ - ((ψ₁ x).toReal + (ψ₂ x).toReal) - b) / 2 := by
          dsimp only [δ]
          field_simp
          linarith
        nlinarith
      calc ((b : ℝ) : EReal)
          ≤ ((innerₗ E p₁.1 ζ - (p₁.2 + p₂.2) : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hle_real
        _ = (innerₗ E p₁.1 ζ : EReal) - ((p₁.2 + p₂.2 : ℝ) : EReal) := EReal.coe_sub _ _
        _ ≤ (innerₗ E p₁.1 ζ : EReal) - (φ₁ + φ₂) p₁.1 :=
            EReal.sub_le_sub (le_refl _) hsum_p
    exact hb_p.trans (TauCeti.sub_le_fenchelConjugate (innerₗ E) (φ₁ + φ₂) p₁.1 ζ)
  rw [hconj_eq] at hξ ⊢
  obtain ⟨ξ₁, ξ₂, hsum, heq⟩ := exists_fenchelConjugate_add_eq_convex
    hψ₁_conv hψ₂_conv hψ₁_bot hψ₂_bot ⟨x₀, hψ₁_ri.symm ▸ hx₀₁_ri, hψ₂_ri.symm ▸ hx₀₂_ri⟩ hξ
  refine ⟨ξ₁, ξ₂, hsum, ?_⟩
  rw [heq]
  have h1 :
      TauCeti.fenchelConjugate (innerₗ E) ψ₁ ξ₁ = TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁ := by
    have h := congrFun
      (TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (innerₗ E) φ₁) ξ₁
    rwa [innerₗ_flip] at h
  have h2 :
      TauCeti.fenchelConjugate (innerₗ E) ψ₂ ξ₂ = TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂ := by
    have h := congrFun
      (TauCeti.fenchelConjugate_fenchelConjugate_flip_fenchelConjugate (innerₗ E) φ₂) ξ₂
    rwa [innerₗ_flip] at h
  rw [h1, h2]

end FenchelConjugateSum

end Papers.arxiv_2410_04710
