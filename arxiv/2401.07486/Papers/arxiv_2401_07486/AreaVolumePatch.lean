module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "A derivation of first
   variation formulas from the strain-displacement relations in thin shell theory",
   arXiv:2401.07486 (v1), https://arxiv.org/abs/2401.07486. Original paper copyright (c) 2024
   Yoshiki Jikumaru, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md.
-/

public import Papers.arxiv_2401_07486.StrainDisplacement

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# First Variation of Area and Volume on Curvature-Line Patches

Pointwise first variation identities for the cross-product normal `R_α × R_β`, the area element
`dA`, and the enclosed-volume cone integrand `⟨R, R_α × R_β⟩`, together with the curvature-line
patch divergence theorem and patch first variation formulas for area and volume.

## Main declarations

- `Papers.arxiv_2401_07486.hasDerivAt_normalCross_variation`,
  `Papers.arxiv_2401_07486.hasDerivAt_areaElement_variation`,
  `Papers.arxiv_2401_07486.hasDerivAt_areaElement_div_sub_two_meanCurvature`.
- `Papers.arxiv_2401_07486.curvatureLineDiv_tangentialPosition`,
  `Papers.arxiv_2401_07486.hasDerivAt_normalCross_eq_step1`,
  `Papers.arxiv_2401_07486.inner_position_normalDeriv_eq_step2`,
  `Papers.arxiv_2401_07486.inner_position_hasDerivAt_normalCross`,
  `Papers.arxiv_2401_07486.hasDerivAt_inner_position_normalCross`.
- `Papers.arxiv_2401_07486.coordRect`, `Papers.arxiv_2401_07486.patchIntegral`,
  `Papers.arxiv_2401_07486.patchBoundaryFlux`, `Papers.arxiv_2401_07486.patchArea`,
  `Papers.arxiv_2401_07486.patchVolume`,
  `Papers.arxiv_2401_07486.patchVolume_eq_third_patchIntegral`,
  `Papers.arxiv_2401_07486.patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux`,
  `Papers.arxiv_2401_07486.hasDerivAt_intervalIntegral_double`,
  `Papers.arxiv_2401_07486.hasDerivAt_patchArea`,
  `Papers.arxiv_2401_07486.hasDerivAt_patchVolume`.

## Source correspondence

Corresponds to Sections 4 and 5 of `variation.tex` (`arXiv:2401.07486v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory PaperLib Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology Interval

noncomputable section

namespace Papers.arxiv_2401_07486

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Pointwise first variation of normal cross product and area element -/

section PointwiseAreaVariation

private lemma hasDerivAt_paramTangent_linear {R V : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hV : DifferentiableAt ℝ V p) (i : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p i)
      (vecPartialDeriv i V p) 0 := by
  have hdR := hR.differentiableAt (by norm_num)
  have hfun : (fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p i) =
      fun t : ℝ ↦ paramTangent R p i + t • vecPartialDeriv i V p := by
    funext t; have hd_tV : DifferentiableAt ℝ (fun q ↦ t • V q) p := hV.const_smul t
    rw [← vecPartialDeriv_self, vecPartialDeriv_add hdR hd_tV i,
      vecPartialDeriv_const_smul t hV i, vecPartialDeriv_self]
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (vecPartialDeriv i V p)).const_add
    (paramTangent R p i)

private lemma hasDerivAt_cross_of_hasDerivAt {f g : ℝ → ℝ³} {f' g' : ℝ³} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) :
    HasDerivAt (fun t ↦ (toLp 2 (ofLp (f t) ⨯₃ ofLp (g t)) : ℝ³))
      ((toLp 2 (ofLp f' ⨯₃ ofLp (g t₀)) : ℝ³) + (toLp 2 (ofLp (f t₀) ⨯₃ ofLp g') : ℝ³)) t₀ := by
  let P : Fin 3 → ℝ³ →L[ℝ] ℝ := fun k ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  let e : Fin 3 → ℝ³ := fun k ↦ EuclideanSpace.single k 1
  have hfc : ∀ k, HasDerivAt (fun t ↦ P k (f t)) (P k f') t₀ :=
    fun k ↦ (P k).hasFDerivAt.comp_hasDerivAt t₀ hf
  have hgc : ∀ k, HasDerivAt (fun t ↦ P k (g t)) (P k g') t₀ :=
    fun k ↦ (P k).hasFDerivAt.comp_hasDerivAt t₀ hg
  have hd0 := (((hfc 1).mul (hgc 2)).sub ((hfc 2).mul (hgc 1))).smul_const (e 0)
  have hd1 := (((hfc 2).mul (hgc 0)).sub ((hfc 0).mul (hgc 2))).smul_const (e 1)
  have hd2 := (((hfc 0).mul (hgc 1)).sub ((hfc 1).mul (hgc 0))).smul_const (e 2)
  refine (((hd0.add hd1).add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · ext k; fin_cases k <;> simp [cross_apply, P, e]
  · ext k; fin_cases k <;> simp [cross_apply, P, e] <;> ring

private lemma vecPartialDeriv_V_0_eq {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    vecPartialDeriv 0 V p = scaleFactor1 R p •
      (infNormalStrain1 R V p • unitTangent1 R p + infShearStrain1 R V p • unitTangent2 R p -
        infRotStrain1 R V p • unitNormal R p) := by
  have hh := deform_variation_paramTangent_0 hU hp hR hcurv hV 1
  have hlin : paramTangent (fun q ↦ R q + (1 : ℝ) • V q) p 0 =
      scaleFactor1 R p • unitTangent1 R p + vecPartialDeriv 0 V p := by
    simp only [one_smul]
    rw [← vecPartialDeriv_self, vecPartialDeriv_add (hR.differentiableAt (by norm_num)) hV 0,
      vecPartialDeriv_self, paramTangent_zero_eq_scaleFactor1_smul (hcurv p hp).1]
  rw [hlin, smul_add, inv_smul_smul₀ (hcurv p hp).scaleFactor1_pos.ne'] at hh
  have hsub := congrArg (fun x : ℝ³ ↦ scaleFactor1 R p • (x - unitTangent1 R p)) hh
  rw [add_sub_cancel_left, smul_inv_smul₀ (hcurv p hp).scaleFactor1_pos.ne'] at hsub
  rw [hsub]; simp only [one_mul, smul_sub, smul_add]; module

private lemma vecPartialDeriv_V_1_eq {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    vecPartialDeriv 1 V p = scaleFactor2 R p •
      (infShearStrain2 R V p • unitTangent1 R p + infNormalStrain2 R V p • unitTangent2 R p -
        infRotStrain2 R V p • unitNormal R p) := by
  have hh := deform_variation_paramTangent_1 hU hp hR hcurv hV 1
  have hlin : paramTangent (fun q ↦ R q + (1 : ℝ) • V q) p 1 =
      scaleFactor2 R p • unitTangent2 R p + vecPartialDeriv 1 V p := by
    simp only [one_smul]
    rw [← vecPartialDeriv_self, vecPartialDeriv_add (hR.differentiableAt (by norm_num)) hV 1,
      vecPartialDeriv_self, paramTangent_one_eq_scaleFactor2_smul (hcurv p hp).1]
  rw [hlin, smul_add, inv_smul_smul₀ (hcurv p hp).scaleFactor2_pos.ne'] at hh
  have hsub := congrArg (fun x : ℝ³ ↦ scaleFactor2 R p • (x - unitTangent2 R p)) hh
  rw [add_sub_cancel_left, smul_inv_smul₀ (hcurv p hp).scaleFactor2_pos.ne'] at hsub
  rw [hsub]; simp only [one_mul, smul_sub, smul_add]; module

private lemma cross_expansion_unitFrame {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p)
    (a₁ a₂ a₃ : ℝ) :
    (toLp 2 (ofLp (a₁ • unitTangent1 R p + a₂ • unitTangent2 R p + a₃ • unitNormal R p) ⨯₃
        ofLp (unitTangent2 R p)) : ℝ³) = -a₃ • unitTangent1 R p + a₁ • unitNormal R p := by
  have hN2 : (toLp 2 (ofLp (unitNormal R p) ⨯₃ ofLp (unitTangent2 R p)) : ℝ³) =
      -unitTangent1 R p := by
    rw [← cross_unitTangent2_unitNormal h]; ext k; fin_cases k <;> simp [cross_apply] <;> ring
  have hsplit : (toLp 2
      (ofLp (a₁ • unitTangent1 R p + a₂ • unitTangent2 R p + a₃ • unitNormal R p) ⨯₃
        ofLp (unitTangent2 R p)) : ℝ³) =
      a₁ • toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p)) +
        a₃ • toLp 2 (ofLp (unitNormal R p) ⨯₃ ofLp (unitTangent2 R p)) := by
    ext k; fin_cases k <;> simp [cross_apply]
  rw [hsplit, cross_unitTangent1_unitTangent2 h, hN2]; module

private lemma cross_unitTangent1_expansion {R : ℝ² → ℝ³} {p : ℝ²} (h : IsCurvatureLineAt R p)
    (b₁ b₂ b₃ : ℝ) :
    (toLp 2 (ofLp (unitTangent1 R p) ⨯₃
        ofLp (b₁ • unitTangent1 R p + b₂ • unitTangent2 R p + b₃ • unitNormal R p)) : ℝ³) =
      -b₃ • unitTangent2 R p + b₂ • unitNormal R p := by
  have h1N : (toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitNormal R p)) : ℝ³) =
      -unitTangent2 R p := by
    rw [← cross_unitNormal_unitTangent1 h]; ext k; fin_cases k <;> simp [cross_apply] <;> ring
  have hsplit : (toLp 2 (ofLp (unitTangent1 R p) ⨯₃
      ofLp (b₁ • unitTangent1 R p + b₂ • unitTangent2 R p + b₃ • unitNormal R p)) : ℝ³) =
      b₂ • toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p)) +
        b₃ • toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitNormal R p)) := by
    ext k; fin_cases k <;> simp [cross_apply] <;> ring
  rw [hsplit, cross_unitTangent1_unitTangent2 h, h1N]; module

/-- Pointwise first variation of the unnormalized normal cross product along `R + t • V` on an open
curvature-line domain:
`d/dt|_{t=0} (R + t • V)_α × (R + t • V)_β = (A₁ A₂) • (ϑ̄ e₁ + ψ̄ e₂ + (ε̄₁ + ε̄₂) N)`. -/
theorem hasDerivAt_normalCross_variation {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ normalCross (fun q ↦ R q + t • V q) p)
      ((scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p)) 0 := by
  have h := hcurv p hp; have hnc := h.1
  have hc := hasDerivAt_cross_of_hasDerivAt (hasDerivAt_paramTangent_linear hR hV 0)
    (hasDerivAt_paramTangent_linear hR hV 1)
  have h0_eq : (fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p 0) 0 =
      scaleFactor1 R p • unitTangent1 R p := by
    simpa using paramTangent_zero_eq_scaleFactor1_smul hnc
  have h1_eq : (fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p 1) 0 =
      scaleFactor2 R p • unitTangent2 R p := by
    simpa using paramTangent_one_eq_scaleFactor2_smul hnc
  have hc_l : ∀ (c : ℝ) (x y : ℝ³),
      (toLp 2 (ofLp (c • x) ⨯₃ ofLp y) : ℝ³) = c • toLp 2 (ofLp x ⨯₃ ofLp y) := by
    intro c x y; ext k; fin_cases k <;> simp [cross_apply]
  have hc_r : ∀ (c : ℝ) (x y : ℝ³),
      (toLp 2 (ofLp x ⨯₃ ofLp (c • y)) : ℝ³) = c • toLp 2 (ofLp x ⨯₃ ofLp y) := by
    intro c x y; ext k; fin_cases k <;> simp [cross_apply]
  have hderiv_eq :
      (toLp 2 (ofLp (vecPartialDeriv 0 V p) ⨯₃
          ofLp ((fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p 1) 0)) : ℝ³) +
        (toLp 2 (ofLp ((fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p 0) 0) ⨯₃
          ofLp (vecPartialDeriv 1 V p)) : ℝ³) =
      (scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p) := by
    rw [h0_eq, h1_eq, vecPartialDeriv_V_0_eq hU hp hR hcurv hV,
      vecPartialDeriv_V_1_eq hU hp hR hcurv hV, hc_l, hc_r, hc_l, hc_r,
      show infNormalStrain1 R V p • unitTangent1 R p + infShearStrain1 R V p • unitTangent2 R p -
          infRotStrain1 R V p • unitNormal R p =
        infNormalStrain1 R V p • unitTangent1 R p + infShearStrain1 R V p • unitTangent2 R p +
          (-infRotStrain1 R V p) • unitNormal R p from by rw [neg_smul, sub_eq_add_neg],
      show infShearStrain2 R V p • unitTangent1 R p + infNormalStrain2 R V p • unitTangent2 R p -
          infRotStrain2 R V p • unitNormal R p =
        infShearStrain2 R V p • unitTangent1 R p + infNormalStrain2 R V p • unitTangent2 R p +
          (-infRotStrain2 R V p) • unitNormal R p from by rw [neg_smul, sub_eq_add_neg],
      cross_expansion_unitFrame h, cross_unitTangent1_expansion h]
    simp only [neg_neg, smul_add, smul_smul]; module
  rwa [hderiv_eq] at hc

/-- First variation of the area element `dA = ‖R_α × R_β‖`:
`d/dt|_{t=0} areaElement (R + t • V) p = (ε̄₁ + ε̄₂) * areaElement R p`. -/
theorem hasDerivAt_areaElement_variation {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ areaElement (fun q ↦ R q + t • V q) p)
      ((infNormalStrain1 R V p + infNormalStrain2 R V p) * areaElement R p) 0 := by
  have h := hcurv p hp; have hnc := h.1
  have hnc_deriv := hasDerivAt_normalCross_variation hU hp hR hcurv hV
  have h0 : normalCross (fun q ↦ R q + (0 : ℝ) • V q) p = normalCross R p := by simp
  have hsq : HasDerivAt (fun t : ℝ ↦ ‖normalCross (fun q ↦ R q + t • V q) p‖ ^ 2)
      (2 * inner ℝ (normalCross R p) ((scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p))) 0 := by
    simpa [h0] using hnc_deriv.norm_sq
  have hinner :
      inner ℝ (normalCross R p) ((scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p)) =
      (infNormalStrain1 R V p + infNormalStrain2 R V p) * (areaElement R p) ^ 2 := by
    rw [normalCross_eq_scaleFactors_smul_unitNormal h, areaElement_eq_mul_scaleFactors h]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right,
      inner_unitNormal_unitTangent1, inner_unitNormal_unitTangent2,
      inner_self_unitNormal_of_ne_zero hnc]; ring
  rw [hinner] at hsq
  have harea_pos : 0 < areaElement R p := (areaElement_pos_iff R p).mpr hnc
  have hnorm_sq_ne : ‖normalCross (fun q ↦ R q + (0 : ℝ) • V q) p‖ ^ 2 ≠ 0 := by
    rw [h0, ← areaElement_eq_norm_normalCross]; exact (pow_pos harea_pos 2).ne'
  have hsqrt := (Real.hasDerivAt_sqrt hnorm_sq_ne).comp 0 hsq
  have hfun : (fun t : ℝ ↦ √(‖normalCross (fun q ↦ R q + t • V q) p‖ ^ 2)) =
      fun t : ℝ ↦ areaElement (fun q ↦ R q + t • V q) p := by
    funext t; rw [Real.sqrt_sq (norm_nonneg _), areaElement_eq_norm_normalCross]
  have hval : 1 / (2 * √(‖normalCross (fun q ↦ R q + (0 : ℝ) • V q) p‖ ^ 2)) *
      (2 * ((infNormalStrain1 R V p + infNormalStrain2 R V p) * areaElement R p ^ 2)) =
      (infNormalStrain1 R V p + infNormalStrain2 R V p) * areaElement R p := by
    rw [h0, ← areaElement_eq_norm_normalCross, Real.sqrt_sq (areaElement_nonneg R p)]
    field_simp [harea_pos.ne']
  simpa only [Function.comp_def, hfun, hval] using hsqrt

/-- Divergence-and-mean-curvature form of the area-element first variation:
`d/dt|_{t=0} areaElement (R + t • V) p = (div η - 2 H vₙ) * areaElement R p`. -/
theorem hasDerivAt_areaElement_div_sub_two_meanCurvature {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ areaElement (fun q ↦ R q + t • V q) p)
      ((curvatureLineDiv R (tangentialPart R V) p -
          2 * meanCurvature R p * normalComp R V p) * areaElement R p) 0 := by
  rw [← infNormalStrain1_add_infNormalStrain2 hU hp hR hcurv hV]
  exact hasDerivAt_areaElement_variation hU hp hR hcurv hV

end PointwiseAreaVariation

/-! ### Pointwise volume-variation identities -/

section PointwiseVolumeVariation

/-- Tangential position divergence identity on an open curvature-line domain:
`div (R - ⟨R, N⟩ N) = 2 (1 + H ⟨R, N⟩)`. -/
theorem curvatureLineDiv_tangentialPosition {R : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U) :
    curvatureLineDiv R (fun q ↦ R q - inner ℝ (R q) (unitNormal R q) • unitNormal R q) p =
      2 * (1 + meanCurvature R p * inner ℝ (R p) (unitNormal R p)) := by
  have h := hcurv p hp; have hnc := h.1
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  have hdR := hR.differentiableAt (by norm_num)
  have hde1 := differentiableAt_unitTangent1 hR hnc
  have hde2 := differentiableAt_unitTangent2 hR hnc
  have hev1 : (fun q ↦ inner ℝ (R q - inner ℝ (R q) (unitNormal R q) • unitNormal R q)
        (unitTangent1 R q) * scaleFactor2 R q) =
      fun q ↦ inner ℝ (R q) (unitTangent1 R q) * scaleFactor2 R q := by
    funext q; simp [inner_sub_left, real_inner_smul_left]
  have hev2 : (fun q ↦ inner ℝ (R q - inner ℝ (R q) (unitNormal R q) • unitNormal R q)
        (unitTangent2 R q) * scaleFactor1 R q) =
      fun q ↦ inner ℝ (R q) (unitTangent2 R q) * scaleFactor1 R q := by
    funext q; simp [inner_sub_left, real_inner_smul_left]
  have hderiv1 : Curvilinear.partialDeriv 0 (fun q ↦ inner ℝ (R q) (unitTangent1 R q)) p =
      scaleFactor1 R p - pCoeff R p * inner ℝ (R p) (unitTangent2 R p) -
        hCirc R p * inner ℝ (R p) (unitNormal R p) := by
    rw [partialDeriv_inner hdR hde1 0, vecPartialDeriv_self,
      paramTangent_zero_eq_scaleFactor1_smul hnc, real_inner_smul_left,
      inner_self_unitTangent1 hnc, mul_one, gauss_unitTangent1_0 hU hp hR hcurv,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hderiv2 : Curvilinear.partialDeriv 1 (fun q ↦ inner ℝ (R q) (unitTangent2 R q)) p =
      scaleFactor2 R p - qCoeff R p * inner ℝ (R p) (unitTangent1 R p) -
        kCirc R p * inner ℝ (R p) (unitNormal R p) := by
    rw [partialDeriv_inner hdR hde2 1, vecPartialDeriv_self,
      paramTangent_one_eq_scaleFactor2_smul hnc, real_inner_smul_left,
      inner_self_unitTangent2 hnc, mul_one, gauss_unitTangent2_1 hU hp hR hcurv,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  rw [curvatureLineDiv_def, hev1, hev2,
    Curvilinear.partialDeriv_mul (hdR.inner ℝ hde1) (differentiableAt_scaleFactor2 hR hnc) 0,
    Curvilinear.partialDeriv_mul (hdR.inner ℝ hde2) (differentiableAt_scaleFactor1 hR hnc) 1,
    hderiv1, hderiv2, partialDeriv_scaleFactor2_0 hnc, partialDeriv_scaleFactor1_1 hnc,
    meanCurvature_eq_half_sum_principalCurvatures hR h,
    hCirc_eq_neg_principalCurvature1_mul hnc, kCirc_eq_neg_principalCurvature2_mul hnc]
  field_simp [hA1, hA2]; ring

/-- Gradient-and-Weingarten decomposition of the cross-product normal variation:
`d/dt|_{t=0} (R + t • V)_α × (R + t • V)_β =
  -(A₁ A₂) ∇ vₙ + (div η - 2 H vₙ) (R_α × R_β) + (v₁ A₂) N_α + (v₂ A₁) N_β`. -/
theorem hasDerivAt_normalCross_eq_step1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ normalCross (fun q ↦ R q + t • V q) p)
      (-(scaleFactor1 R p * scaleFactor2 R p) • curvatureLineGrad R (normalComp R V) p +
        (curvatureLineDiv R (tangentialPart R V) p -
          2 * meanCurvature R p * normalComp R V p) • normalCross R p +
        (tangentialComp1 R V p * scaleFactor2 R p) • vecPartialDeriv 0 (unitNormal R) p +
        (tangentialComp2 R V p * scaleFactor1 R p) • vecPartialDeriv 1 (unitNormal R) p) 0 := by
  have h := hcurv p hp; have hnc := h.1
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  have hc := hasDerivAt_normalCross_variation hU hp hR hcurv hV
  have hgrad : curvatureLineGrad R (normalComp R V) p =
      (-infRotStrain1 R V p - principalCurvature1 R p * tangentialComp1 R V p) •
          unitTangent1 R p +
        (-infRotStrain2 R V p - principalCurvature2 R p * tangentialComp2 R V p) •
          unitTangent2 R p := by
    rw [curvatureLineGrad_def, infRotStrain1_def, infRotStrain2_def,
      hCirc_eq_neg_principalCurvature1_mul hnc, kCirc_eq_neg_principalCurvature2_mul hnc]
    congr 1 <;> congr 1
    · field_simp [hA1]; ring
    · field_simp [hA2]; ring
  have hcomb :
      (scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p) =
      -(scaleFactor1 R p * scaleFactor2 R p) • curvatureLineGrad R (normalComp R V) p +
        (curvatureLineDiv R (tangentialPart R V) p -
          2 * meanCurvature R p * normalComp R V p) • normalCross R p +
        (tangentialComp1 R V p * scaleFactor2 R p) • vecPartialDeriv 0 (unitNormal R) p +
        (tangentialComp2 R V p * scaleFactor1 R p) • vecPartialDeriv 1 (unitNormal R) p := by
    rw [hgrad, normalCross_eq_scaleFactors_smul_unitNormal h,
      ← infNormalStrain1_add_infNormalStrain2 hU hp hR hcurv hV,
      vecPartialDeriv_unitNormal_0 hR h, vecPartialDeriv_unitNormal_1 hR h,
      hCirc_eq_neg_principalCurvature1_mul hnc, kCirc_eq_neg_principalCurvature2_mul hnc]
    simp only [smul_add, smul_smul, sub_eq_add_neg]; module
  rwa [hcomb] at hc

/-- Pairing of the position vector `R` with the normal-derivative terms:
`⟨R, (v₁ A₂) N_α + (v₂ A₁) N_β⟩ = A₁ A₂ ⟨∇ ⟨R, N⟩, η⟩`. -/
theorem inner_position_normalDeriv_eq_step2 {R V : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    inner ℝ (R p)
        ((tangentialComp1 R V p * scaleFactor2 R p) • vecPartialDeriv 0 (unitNormal R) p +
          (tangentialComp2 R V p * scaleFactor1 R p) • vecPartialDeriv 1 (unitNormal R) p) =
      scaleFactor1 R p * scaleFactor2 R p *
        inner ℝ (curvatureLineGrad R (fun q ↦ inner ℝ (R q) (unitNormal R q)) p)
          (tangentialPart R V p) := by
  have hnc := h.1
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  have hdR := hR.differentiableAt (by norm_num); have hdN := differentiableAt_unitNormal hR hnc
  have hdRN_0 : Curvilinear.partialDeriv 0 (fun q ↦ inner ℝ (R q) (unitNormal R q)) p =
      inner ℝ (R p) (vecPartialDeriv 0 (unitNormal R) p) := by
    rw [partialDeriv_inner hdR hdN 0, vecPartialDeriv_self, inner_paramTangent_unitNormal, zero_add]
  have hdRN_1 : Curvilinear.partialDeriv 1 (fun q ↦ inner ℝ (R q) (unitNormal R q)) p =
      inner ℝ (R p) (vecPartialDeriv 1 (unitNormal R) p) := by
    rw [partialDeriv_inner hdR hdN 1, vecPartialDeriv_self, inner_paramTangent_unitNormal, zero_add]
  rw [curvatureLineGrad_def, tangentialPart_def, hdRN_0, hdRN_1]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_unitTangent1 hnc, inner_self_unitTangent2 hnc,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h]
  field_simp [hA1, hA2]; ring

/-- Pointwise variation of `⟨R, (R + t • V)_α × (R + t • V)_β⟩`:
`d/dt|_{t=0} ⟨R, (R + t • V)_α × (R + t • V)_β⟩ =
  (div (-vₙ R + ⟨R, N⟩ η) + 2 vₙ) * areaElement R p`. -/
theorem inner_position_hasDerivAt_normalCross {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (R p) (normalCross (fun q ↦ R q + t • V q) p))
      ((curvatureLineDiv R (fun q ↦ -normalComp R V q • R q +
          inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p +
        2 * normalComp R V p) * areaElement R p) 0 := by
  have h := hcurv p hp; have hnc := h.1
  have hdR := hR.differentiableAt (by norm_num)
  have hde1 := differentiableAt_unitTangent1 hR hnc
  have hde2 := differentiableAt_unitTangent2 hR hnc
  have hdN := differentiableAt_unitNormal hR hnc
  have hvn : DifferentiableAt ℝ (normalComp R V) p := hV.inner ℝ hdN
  have hRN : DifferentiableAt ℝ (fun q ↦ inner ℝ (R q) (unitNormal R q)) p := hdR.inner ℝ hdN
  have hη : DifferentiableAt ℝ (tangentialPart R V) p :=
    ((hV.inner ℝ hde1).smul hde1).fun_add ((hV.inner ℝ hde2).smul hde2)
  have hstep1 :=
    (hasDerivAt_const (0 : ℝ) (R p)).inner ℝ (hasDerivAt_normalCross_eq_step1 hU hp hR hcurv hV)
  have hd_w1 : DifferentiableAt ℝ (fun q ↦ (-normalComp R V) q • R q) p := hvn.neg.smul hdR
  have hd_w2 : DifferentiableAt ℝ
      (fun q ↦ inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p := hRN.smul hη
  have hdiv_neg :
      curvatureLineDiv R (fun q ↦ -normalComp R V q • R q +
          inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p =
      -curvatureLineDiv R (fun q ↦ normalComp R V q • R q) p +
        curvatureLineDiv R (fun q ↦ inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p := by
    have hfun : (fun q ↦ -normalComp R V q • R q +
          inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) =
        fun q ↦ (-normalComp R V) q • R q +
          inner ℝ (R q) (unitNormal R q) • tangentialPart R V q := by
      funext q; simp [neg_smul]
    rw [hfun, curvatureLineDiv_add hR hnc hd_w1 hd_w2]
    have hp0 := Curvilinear.partialDeriv_neg 0 (normalComp R V) p
    have hp1 := Curvilinear.partialDeriv_neg 1 (normalComp R V) p
    have hneg_smul : curvatureLineDiv R (fun q ↦ (-normalComp R V) q • R q) p =
        -curvatureLineDiv R (fun q ↦ normalComp R V q • R q) p := by
      rw [curvatureLineDiv_smul hR h hvn.neg hdR, curvatureLineDiv_smul hR h hvn hdR,
        curvatureLineGrad_def, curvatureLineGrad_def]
      change inner ℝ ((Curvilinear.partialDeriv 0 (fun y ↦ -normalComp R V y) p /
            scaleFactor1 R p) • unitTangent1 R p +
          (Curvilinear.partialDeriv 1 (fun y ↦ -normalComp R V y) p /
            scaleFactor2 R p) • unitTangent2 R p) (R p) +
        -normalComp R V p * curvatureLineDiv R R p = _
      rw [hp0, hp1]
      simp only [neg_div, neg_smul, inner_add_left, inner_neg_left, real_inner_smul_left]; ring
    rw [hneg_smul]
  have hdiv_R : curvatureLineDiv R R p =
      curvatureLineDiv R (fun q ↦ R q - inner ℝ (R q) (unitNormal R q) • unitNormal R q) p := by
    have hadd := curvatureLineDiv_add_normal_smul R
      (fun q ↦ R q - inner ℝ (R q) (unitNormal R q) • unitNormal R q)
      (fun q ↦ inner ℝ (R q) (unitNormal R q)) p
    have hfn : (fun q ↦ R q - inner ℝ (R q) (unitNormal R q) • unitNormal R q +
        inner ℝ (R q) (unitNormal R q) • unitNormal R q) = R := funext fun _ ↦ sub_add_cancel _ _
    rwa [hfn] at hadd
  have hdiv_vR : curvatureLineDiv R (fun q ↦ normalComp R V q • R q) p =
      inner ℝ (curvatureLineGrad R (normalComp R V) p) (R p) +
        normalComp R V p * (2 * (1 + meanCurvature R p * inner ℝ (R p) (unitNormal R p))) := by
    rw [curvatureLineDiv_smul hR h hvn hdR, hdiv_R,
      curvatureLineDiv_tangentialPosition hU hp hR hcurv]
  have hval :
      inner ℝ (R p) (-(scaleFactor1 R p * scaleFactor2 R p) •
          curvatureLineGrad R (normalComp R V) p +
        (curvatureLineDiv R (tangentialPart R V) p -
          2 * meanCurvature R p * normalComp R V p) • normalCross R p +
        (tangentialComp1 R V p * scaleFactor2 R p) • vecPartialDeriv 0 (unitNormal R) p +
        (tangentialComp2 R V p * scaleFactor1 R p) • vecPartialDeriv 1 (unitNormal R) p) +
      inner ℝ (0 : ℝ³) (normalCross (fun q ↦ R q + (0 : ℝ) • V q) p) =
      (curvatureLineDiv R (fun q ↦ -normalComp R V q • R q +
          inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p +
        2 * normalComp R V p) * areaElement R p := by
    rw [inner_zero_left, add_zero,
      add_assoc _ ((tangentialComp1 R V p * scaleFactor2 R p) • vecPartialDeriv 0 (unitNormal R) p)
        ((tangentialComp2 R V p * scaleFactor1 R p) • vecPartialDeriv 1 (unitNormal R) p),
      inner_add_right, inner_add_right, inner_position_normalDeriv_eq_step2 hR h,
      real_inner_smul_right, real_inner_smul_right, normalCross_eq_scaleFactors_smul_unitNormal h,
      real_inner_smul_right, areaElement_eq_mul_scaleFactors h, hdiv_neg, hdiv_vR,
      curvatureLineDiv_smul hR h hRN hη,
      real_inner_comm (R p) (curvatureLineGrad R (normalComp R V) p)]
    ring
  rwa [hval] at hstep1

/-- Full pointwise variation of the cone-volume integrand
`⟨R + t • V, (R + t • V)_α × (R + t • V)_β⟩`:
`d/dt|_{t=0} ⟨R + t • V, (R + t • V)_α × (R + t • V)_β⟩ =
  (3 vₙ + div (-vₙ R + ⟨R, N⟩ η)) * areaElement R p`. -/
theorem hasDerivAt_inner_position_normalCross {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (R p + t • V p) (normalCross (fun q ↦ R q + t • V q) p))
      ((3 * normalComp R V p +
          curvatureLineDiv R (fun q ↦ -normalComp R V q • R q +
            inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p) * areaElement R p) 0 := by
  have h := hcurv p hp
  have hpos : HasDerivAt (fun t : ℝ ↦ R p + t • V p) (V p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V p)).const_add (R p)
  have hnc := hasDerivAt_normalCross_variation hU hp hR hcurv hV
  have hinner := hpos.inner ℝ hnc
  have h0_pos : R p + (0 : ℝ) • V p = R p := by simp
  have h0_nc : normalCross (fun q ↦ R q + (0 : ℝ) • V q) p = normalCross R p := by simp
  have hV_nc : inner ℝ (V p) (normalCross R p) = normalComp R V p * areaElement R p := by
    rw [normalCross_eq_scaleFactors_smul_unitNormal h, areaElement_eq_mul_scaleFactors h,
      real_inner_smul_right, normalComp_def]; ring
  rw [h0_pos, h0_nc] at hinner
  have h2 := ((hasDerivAt_const (0 : ℝ) (R p)).inner ℝ hnc).unique
    (inner_position_hasDerivAt_normalCross hU hp hR hcurv hV)
  simp only [inner_zero_left, add_zero] at h2
  have hval :
      inner ℝ (R p) ((scaleFactor1 R p * scaleFactor2 R p) •
          (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
            (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p)) +
        inner ℝ (V p) (normalCross R p) =
      (3 * normalComp R V p +
        curvatureLineDiv R (fun q ↦ -normalComp R V q • R q +
          inner ℝ (R q) (unitNormal R q) • tangentialPart R V q) p) * areaElement R p := by
    rw [h2, hV_nc]; ring
  rwa [hval] at hinner

end PointwiseVolumeVariation

/-! ### Curvature-line patch divergence theorem and patch variation formulas -/

section PatchIntegralsAndTheorems

/-- Compact coordinate rectangle `[a₁, b₁] × [a₂, b₂]` in `ℝ²`. -/
def coordRect (a₁ b₁ a₂ b₂ : ℝ) : Set ℝ² := {p : ℝ² | p 0 ∈ Set.Icc a₁ b₁ ∧ p 1 ∈ Set.Icc a₂ b₂}
/-- Defining formula for `Papers.arxiv_2401_07486.coordRect`. -/
theorem coordRect_def (a₁ b₁ a₂ b₂ : ℝ) :
    coordRect a₁ b₁ a₂ b₂ = {p : ℝ² | p 0 ∈ Set.Icc a₁ b₁ ∧ p 1 ∈ Set.Icc a₂ b₂} := rfl

/-- Patch surface integral `∬_{[a₁,b₁]×[a₂,b₂]} f dA` on a coordinate rectangle. -/
def patchIntegral (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ² → ℝ) : ℝ :=
  ∫ α in a₁..b₁, ∫ β in a₂..b₂, f (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β])
/-- Defining formula for `Papers.arxiv_2401_07486.patchIntegral`. -/
theorem patchIntegral_def (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ² → ℝ) :
    patchIntegral R a₁ b₁ a₂ b₂ f =
      ∫ α in a₁..b₁, ∫ β in a₂..b₂, f (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β]) := rfl

/-- Outward-conormal boundary flux `∫_{∂R} ⟨W, t⟩ ds` around `[a₁, b₁] × [a₂, b₂]`. -/
def patchBoundaryFlux (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) (W : ℝ² → ℝ³) : ℝ :=
  (∫ β in a₂..b₂, inner ℝ (W (toLp 2 ![b₁, β])) (unitTangent1 R (toLp 2 ![b₁, β])) *
      scaleFactor2 R (toLp 2 ![b₁, β])) -
    (∫ β in a₂..b₂, inner ℝ (W (toLp 2 ![a₁, β])) (unitTangent1 R (toLp 2 ![a₁, β])) *
      scaleFactor2 R (toLp 2 ![a₁, β])) +
    ((∫ α in a₁..b₁, inner ℝ (W (toLp 2 ![α, b₂])) (unitTangent2 R (toLp 2 ![α, b₂])) *
        scaleFactor1 R (toLp 2 ![α, b₂])) -
      (∫ α in a₁..b₁, inner ℝ (W (toLp 2 ![α, a₂])) (unitTangent2 R (toLp 2 ![α, a₂])) *
        scaleFactor1 R (toLp 2 ![α, a₂])))
/-- Defining formula for `Papers.arxiv_2401_07486.patchBoundaryFlux`. -/
theorem patchBoundaryFlux_def (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) (W : ℝ² → ℝ³) :
    patchBoundaryFlux R a₁ b₁ a₂ b₂ W =
      (∫ β in a₂..b₂, inner ℝ (W (toLp 2 ![b₁, β])) (unitTangent1 R (toLp 2 ![b₁, β])) *
          scaleFactor2 R (toLp 2 ![b₁, β])) -
        (∫ β in a₂..b₂, inner ℝ (W (toLp 2 ![a₁, β])) (unitTangent1 R (toLp 2 ![a₁, β])) *
          scaleFactor2 R (toLp 2 ![a₁, β])) +
        ((∫ α in a₁..b₁, inner ℝ (W (toLp 2 ![α, b₂])) (unitTangent2 R (toLp 2 ![α, b₂])) *
            scaleFactor1 R (toLp 2 ![α, b₂])) -
          (∫ α in a₁..b₁, inner ℝ (W (toLp 2 ![α, a₂])) (unitTangent2 R (toLp 2 ![α, a₂])) *
            scaleFactor1 R (toLp 2 ![α, a₂]))) := rfl

/-- Patch area `∫_{a₁}^{b₁} ∫_{a₂}^{b₂} areaElement R (α, β) dβ dα`. -/
def patchArea (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  ∫ α in a₁..b₁, ∫ β in a₂..b₂, areaElement R (toLp 2 ![α, β])
/-- Defining formula for `Papers.arxiv_2401_07486.patchArea`. -/
theorem patchArea_def (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) :
    patchArea R a₁ b₁ a₂ b₂ =
      ∫ α in a₁..b₁, ∫ β in a₂..b₂, areaElement R (toLp 2 ![α, β]) := rfl

/-- Patch enclosed algebraic volume `(1 / 3) * ∫_{a₁}^{b₁} ∫_{a₂}^{b₂} ⟨R, R_α × R_β⟩ dβ dα`. -/
def patchVolume (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∫ α in a₁..b₁, ∫ β in a₂..b₂,
    inner ℝ (R (toLp 2 ![α, β])) (normalCross R (toLp 2 ![α, β]))
/-- Defining formula for `Papers.arxiv_2401_07486.patchVolume`. -/
theorem patchVolume_def (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) :
    patchVolume R a₁ b₁ a₂ b₂ =
      (1 / 3 : ℝ) * ∫ α in a₁..b₁, ∫ β in a₂..b₂,
        inner ℝ (R (toLp 2 ![α, β])) (normalCross R (toLp 2 ![α, β])) := rfl

/-- `patchVolume R a₁ b₁ a₂ b₂ = (1 / 3) * patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ ⟨R q, N q⟩)`. -/
theorem patchVolume_eq_third_patchIntegral (R : ℝ² → ℝ³) (a₁ b₁ a₂ b₂ : ℝ) :
    patchVolume R a₁ b₁ a₂ b₂ =
      (1 / 3 : ℝ) * patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ inner ℝ (R q) (unitNormal R q)) := by
  rw [patchVolume_def, patchIntegral_def]; congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ intervalIntegral.integral_congr fun β _ ↦ ?_
  by_cases hnc : normalCross R (toLp 2 ![α, β]) = 0
  · simp [hnc, areaElement_eq_norm_normalCross]
  · rw [unitNormal_def, real_inner_smul_right, areaElement_eq_norm_normalCross]
    field_simp [norm_ne_zero_iff.mpr hnc]

private lemma contDiff_toLp_fin_two (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : ℝ × ℝ ↦ (toLp 2 ![z.1, z.2] : ℝ²)) := by
  rw [show (fun z : ℝ × ℝ ↦ (toLp 2 ![z.1, z.2] : ℝ²)) =
      fun z ↦ z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1 by
    funext z; ext k; fin_cases k <;> simp]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma contDiffOn_scaleFactor1 {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (scaleFactor1 R) U := fun p hp ↦
  (contDiffAt_scaleFactor1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt

private lemma contDiffOn_scaleFactor2 {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (scaleFactor2 R) U := fun p hp ↦
  (contDiffAt_scaleFactor2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt

private lemma contDiffOn_unitTangent1 {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (unitTangent1 R) U := fun p hp ↦
  (contDiffAt_unitTangent1 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt

private lemma contDiffOn_unitTangent2 {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (unitTangent2 R) U := fun p hp ↦
  (contDiffAt_unitTangent2 ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt

private lemma contDiffOn_unitNormal {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0) :
    ContDiffOn ℝ 1 (unitNormal R) U := fun p hp ↦
  (contDiffAt_unitNormal ((hR p hp).contDiffAt (hU.mem_nhds hp)) (hnc p hp)).contDiffWithinAt

private lemma continuousOn_partialDeriv_of_contDiffOn {f : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) :
    ContinuousOn (Curvilinear.partialDeriv i f) U := by
  rw [show Curvilinear.partialDeriv i f = fun q ↦ fderiv ℝ f q (EuclideanSpace.single i 1) from
    funext fun q ↦ Curvilinear.partialDeriv_eq_fderiv i f q]
  exact (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
    (continuousOn_const (c := EuclideanSpace.single i 1))

private lemma continuousOn_areaElement {R : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) : ContinuousOn (areaElement R) U := by
  rw [show areaElement R = fun q ↦ ‖normalCross R q‖ from
    funext (areaElement_eq_norm_normalCross R)]
  exact fun p hp ↦
    (contDiffAt_normalCross ((hR p hp).contDiffAt (hU.mem_nhds hp))).continuousAt.norm
      |>.continuousWithinAt

private lemma continuousOn_curvatureLineDiv {R W : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hW : ContDiffOn ℝ 1 W U) : ContinuousOn (curvatureLineDiv R W) U := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  have hF1 := (hW.inner ℝ (contDiffOn_unitTangent1 hU hR hnc)).mul
    (contDiffOn_scaleFactor2 hU hR hnc)
  have hF2 := (hW.inner ℝ (contDiffOn_unitTangent2 hU hR hnc)).mul
    (contDiffOn_scaleFactor1 hU hR hnc)
  have hprod_ne : ∀ p ∈ U, scaleFactor1 R p * scaleFactor2 R p ≠ 0 := fun p hp ↦
    (mul_pos (hcurv p hp).scaleFactor1_pos (hcurv p hp).scaleFactor2_pos).ne'
  exact (((contDiffOn_scaleFactor1 hU hR hnc).continuousOn.mul
    (contDiffOn_scaleFactor2 hU hR hnc).continuousOn).inv₀ hprod_ne).mul
    ((continuousOn_partialDeriv_of_contDiffOn hU hF1 0).add
      (continuousOn_partialDeriv_of_contDiffOn hU hF2 1))

private lemma continuousOn_rect {f : ℝ² → ℝ} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hf : ContinuousOn f U) :
    ContinuousOn (fun z : ℝ × ℝ ↦ f (toLp 2 ![z.1, z.2])) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
  hf.comp (contDiff_toLp_fin_two ∞).continuous.continuousOn fun _ hz ↦ hsub ⟨hz.1, hz.2⟩

private lemma continuousOn_intervalIntegral_left {g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₂ : a₂ ≤ b₂) (hg : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    ContinuousOn (fun α ↦ ∫ β in a₂..b₂, g (α, β)) (Set.Icc a₁ b₁) := by
  simp_rw [intervalIntegral.integral_of_le ha₂]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Set.Ioc a₂ b₂))
    (bound := fun _ ↦ C) ?_ ?_ (integrableOn_const (by simp)) ?_
  · intro α hα
    exact ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun β hβ ↦ ⟨hα, hβ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro α hα; filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    exact hC (α, β) ⟨hα, Set.Ioc_subset_Icc_self hβ⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun α hα ↦ ⟨hα, Set.Ioc_subset_Icc_self hβ⟩

private lemma doubleIntegral_add {f g : ℝ × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hf : ContinuousOn f (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
    (hg : ContinuousOn g (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :
    (∫ α in a₁..b₁, ∫ β in a₂..b₂, (f (α, β) + g (α, β))) =
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, f (α, β)) + (∫ α in a₁..b₁, ∫ β in a₂..b₂, g (α, β)) := by
  have hin : ∀ α ∈ Set.uIcc a₁ b₁,
      (∫ β in a₂..b₂, (f (α, β) + g (α, β))) =
        (∫ β in a₂..b₂, f (α, β)) + (∫ β in a₂..b₂, g (α, β)) := by
    intro α hα; rw [Set.uIcc_of_le ha₁] at hα
    exact intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨hα, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable)
      ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨hα, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable)
  rw [intervalIntegral.integral_congr hin]
  exact intervalIntegral.integral_add
    ((continuousOn_intervalIntegral_left ha₂ hf).intervalIntegrable_of_Icc ha₁)
    ((continuousOn_intervalIntegral_left ha₂ hg).intervalIntegrable_of_Icc ha₁)

private lemma hasDerivAt_slice_toLp {F : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {α β : ℝ} (hp : toLp 2 ![α, β] ∈ U) :
    HasDerivAt (fun s : ℝ ↦ F (toLp 2 ![s, β]))
        (Curvilinear.partialDeriv 0 F (toLp 2 ![α, β])) α ∧
      HasDerivAt (fun t : ℝ ↦ F (toLp 2 ![α, t]))
        (Curvilinear.partialDeriv 1 F (toLp 2 ![α, β])) β := by
  have hdf := ((hF.differentiableOn one_ne_zero _ hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  refine ⟨?_, ?_⟩
  · have hl : HasDerivAt (fun s : ℝ ↦ (toLp 2 ![s, β] : ℝ²)) (EuclideanSpace.single 0 1) α := by
      rw [show (fun s : ℝ ↦ (toLp 2 ![s, β] : ℝ²)) =
          fun s ↦ (toLp 2 ![0, β] : ℝ²) + s • EuclideanSpace.single 0 1 by
        funext s; ext k; fin_cases k <;> simp]
      simpa using ((hasDerivAt_id α).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (toLp 2 ![0, β] : ℝ²)
    simpa [Curvilinear.partialDeriv_eq_fderiv, Function.comp_def] using hdf.comp_hasDerivAt α hl
  · have hl : HasDerivAt (fun t : ℝ ↦ (toLp 2 ![α, t] : ℝ²)) (EuclideanSpace.single 1 1) β := by
      rw [show (fun t : ℝ ↦ (toLp 2 ![α, t] : ℝ²)) =
          fun t ↦ (toLp 2 ![α, 0] : ℝ²) + t • EuclideanSpace.single 1 1 by
        funext t; ext k; fin_cases k <;> simp]
      simpa using ((hasDerivAt_id β).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (toLp 2 ![α, 0] : ℝ²)
    simpa [Curvilinear.partialDeriv_eq_fderiv, Function.comp_def] using hdf.comp_hasDerivAt β hl

/-- **Curvature-Line Patch Divergence Theorem**:
On a compact coordinate rectangle `coordRect a₁ b₁ a₂ b₂ ⊆ U`, for `C²` curvature-line `R` and
`C¹` vector field `W`,
`patchIntegral R a₁ b₁ a₂ b₂ (curvatureLineDiv R W) = patchBoundaryFlux R a₁ b₁ a₂ b₂ W`. -/
theorem patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux {R W : ℝ² → ℝ³} {U : Set ℝ²}
    {a₁ b₁ a₂ b₂ : ℝ} (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hW : ContDiffOn ℝ 1 W U) :
    patchIntegral R a₁ b₁ a₂ b₂ (curvatureLineDiv R W) = patchBoundaryFlux R a₁ b₁ a₂ b₂ W := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  let F₁ : ℝ² → ℝ := fun q ↦ inner ℝ (W q) (unitTangent1 R q) * scaleFactor2 R q
  let F₂ : ℝ² → ℝ := fun q ↦ inner ℝ (W q) (unitTangent2 R q) * scaleFactor1 R q
  have hF₁_cd : ContDiffOn ℝ 1 F₁ U :=
    (hW.inner ℝ (contDiffOn_unitTangent1 hU hR hnc)).mul (contDiffOn_scaleFactor2 hU hR hnc)
  have hF₂_cd : ContDiffOn ℝ 1 F₂ U :=
    (hW.inner ℝ (contDiffOn_unitTangent2 hU hR hnc)).mul (contDiffOn_scaleFactor1 hU hR hnc)
  have hcongr :
      patchIntegral R a₁ b₁ a₂ b₂ (curvatureLineDiv R W) =
      ∫ α in a₁..b₁, ∫ β in a₂..b₂,
        (Curvilinear.partialDeriv 0 F₁ (toLp 2 ![α, β]) +
          Curvilinear.partialDeriv 1 F₂ (toLp 2 ![α, β])) := by
    rw [patchIntegral_def]
    refine intervalIntegral.integral_congr fun α hα ↦ intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [Set.uIcc_of_le ha₁] at hα; rw [Set.uIcc_of_le ha₂] at hβ
    have hq := hcurv (toLp 2 ![α, β]) (hsub ⟨hα, hβ⟩)
    rw [curvatureLineDiv_def, areaElement_eq_mul_scaleFactors hq]
    have hmul := (mul_pos hq.scaleFactor1_pos hq.scaleFactor2_pos).ne'
    dsimp only [F₁, F₂]
    rw [mul_comm _ (scaleFactor1 R (toLp 2 ![α, β]) * scaleFactor2 R (toLp 2 ![α, β])),
      ← mul_assoc, mul_inv_cancel₀ hmul, one_mul]
  have hc1 := continuousOn_rect hsub (continuousOn_partialDeriv_of_contDiffOn hU hF₁_cd 0)
  have hc2 := continuousOn_rect hsub (continuousOn_partialDeriv_of_contDiffOn hU hF₂_cd 1)
  have hswap : (∫ α in a₁..b₁, ∫ β in a₂..b₂, Curvilinear.partialDeriv 0 F₁ (toLp 2 ![α, β])) =
      ∫ β in a₂..b₂, ∫ α in a₁..b₁, Curvilinear.partialDeriv 0 F₁ (toLp 2 ![α, β]) := by
    simp only [intervalIntegral.integral_of_le ha₁, intervalIntegral.integral_of_le ha₂]
    refine MeasureTheory.integral_integral_swap (f := fun α β ↦
      Curvilinear.partialDeriv 0 F₁ (toLp 2 ![α, β])) ?_
    rw [Measure.prod_restrict]
    exact (hc1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hpart1 :
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, Curvilinear.partialDeriv 0 F₁ (toLp 2 ![α, β])) =
      (∫ β in a₂..b₂, F₁ (toLp 2 ![b₁, β])) - (∫ β in a₂..b₂, F₁ (toLp 2 ![a₁, β])) := by
    have hftc : ∀ β ∈ Set.uIcc a₂ b₂,
        (∫ α in a₁..b₁, Curvilinear.partialDeriv 0 F₁ (toLp 2 ![α, β])) =
          F₁ (toLp 2 ![b₁, β]) - F₁ (toLp 2 ![a₁, β]) := fun β hβ ↦ by
      rw [Set.uIcc_of_le ha₂] at hβ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun α hα ↦ (hasDerivAt_slice_toLp hU hF₁_cd
          (hsub ⟨by rwa [Set.uIcc_of_le ha₁] at hα, hβ⟩)).1)
        ((hc1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun α hα ↦ ⟨by rwa [Set.uIcc_of_le ha₁] at hα, hβ⟩).intervalIntegrable)
    rw [hswap, intervalIntegral.integral_congr hftc]
    exact intervalIntegral.integral_sub
      (((continuousOn_rect hsub hF₁_cd.continuousOn).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨⟨ha₁, le_rfl⟩, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable)
      (((continuousOn_rect hsub hF₁_cd.continuousOn).comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun β hβ ↦ ⟨⟨le_rfl, ha₁⟩, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable)
  have hpart2 :
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, Curvilinear.partialDeriv 1 F₂ (toLp 2 ![α, β])) =
      (∫ α in a₁..b₁, F₂ (toLp 2 ![α, b₂])) - (∫ α in a₁..b₁, F₂ (toLp 2 ![α, a₂])) := by
    have hftc : ∀ α ∈ Set.uIcc a₁ b₁,
        (∫ β in a₂..b₂, Curvilinear.partialDeriv 1 F₂ (toLp 2 ![α, β])) =
          F₂ (toLp 2 ![α, b₂]) - F₂ (toLp 2 ![α, a₂]) := fun α hα ↦ by
      rw [Set.uIcc_of_le ha₁] at hα
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun β hβ ↦ (hasDerivAt_slice_toLp hU hF₂_cd
          (hsub ⟨hα, by rwa [Set.uIcc_of_le ha₂] at hβ⟩)).2)
        ((hc2.comp (continuous_const.prodMk continuous_id).continuousOn
          fun β hβ ↦ ⟨hα, by rwa [Set.uIcc_of_le ha₂] at hβ⟩).intervalIntegrable)
    rw [intervalIntegral.integral_congr hftc]
    exact intervalIntegral.integral_sub
      (((continuousOn_rect hsub hF₂_cd.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun α hα ↦ ⟨by rwa [Set.uIcc_of_le ha₁] at hα, ⟨ha₂, le_rfl⟩⟩).intervalIntegrable)
      (((continuousOn_rect hsub hF₂_cd.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun α hα ↦ ⟨by rwa [Set.uIcc_of_le ha₁] at hα, ⟨le_rfl, ha₂⟩⟩).intervalIntegrable)
  rw [hcongr, doubleIntegral_add ha₁ ha₂ hc1 hc2, hpart1, hpart2, patchBoundaryFlux_def]

/-- Differentiation under a double interval integral `t ↦ ∫_{a₁}^{b₁} ∫_{a₂}^{b₂} G(t, α, β) dβ dα`
at `t₀` when `G` is `C¹` on an open neighborhood of `{t₀} × [a₁, b₁] × [a₂, b₂]`. -/
theorem hasDerivAt_intervalIntegral_double {G : ℝ × ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ × ℝ)}
    (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {t₀ a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : {t₀} ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) ⊆ W) :
    HasDerivAt (fun t : ℝ ↦ ∫ α in a₁..b₁, ∫ β in a₂..b₂, G (t, α, β))
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, deriv (fun s : ℝ ↦ G (s, α, β)) t₀) t₀ := by
  obtain ⟨u, v, huo, _, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod isCompact_Icc) hW hsub
  have ht₀u : t₀ ∈ u := hu (Set.mem_singleton t₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (huo.mem_nhds ht₀u)
  have hK : Metric.closedBall t₀ (δ / 2) ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) ⊆ W := fun z hz ↦
    huv ⟨hball (Metric.closedBall_subset_ball (half_lt_self hδ) hz.1), hv hz.2⟩
  let G' : ℝ × ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (1, 0, 0)
  have hG'cont : ContinuousOn G' W :=
    (hG.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall t₀ (δ / 2)).prod (isCompact_Icc.prod isCompact_Icc))
      |>.exists_bound_of_continuousOn (hG'cont.mono hK)
  let I : ℝ → ℝ → ℝ := fun t α ↦ ∫ β in a₂..b₂, G (t, α, β)
  let I' : ℝ → ℝ → ℝ := fun t α ↦ ∫ β in a₂..b₂, G' (t, α, β)
  have hemb : ∀ t : ℝ, Continuous fun z : ℝ × ℝ ↦ (t, z.1, z.2) :=
    fun _ ↦ continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have hslice_G : ∀ t ∈ u, ContinuousOn (fun z : ℝ × ℝ ↦ G (t, z.1, z.2))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := fun t ht ↦
    hG.continuousOn.comp (hemb t).continuousOn fun z hz ↦ huv ⟨ht, hv hz⟩
  have hslice_G' : ContinuousOn (fun z : ℝ × ℝ ↦ G' (t₀, z.1, z.2))
      (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) :=
    hG'cont.comp (hemb t₀).continuousOn fun z hz ↦ hsub ⟨Set.mem_singleton t₀, hz⟩
  have hline3 : ∀ t α β : ℝ, HasDerivAt (fun s : ℝ ↦ (s, α, β)) (1, 0, 0) t := fun t α β ↦
    HasDerivAt.prodMk (hasDerivAt_id t)
      (HasDerivAt.prodMk (hasDerivAt_const t α) (hasDerivAt_const t β))
  have hdiff_inner : ∀ α ∈ Set.Icc a₁ b₁, ∀ t ∈ Metric.closedBall t₀ (δ / 2),
      HasDerivAt (fun s ↦ I s α) (I' t α) t := by
    intro α hα t ht
    let Gα : ℝ × ℝ → ℝ := fun z ↦ G (z.1, α, z.2)
    let Uα : Set (ℝ × ℝ) := {z : ℝ × ℝ | (z.1, α, z.2) ∈ W}
    have hUα : IsOpen Uα :=
      hW.preimage (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hcd_emb : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (z.1, α, z.2)) :=
      contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have hGα : ContDiffOn ℝ 1 Gα Uα := hG.comp hcd_emb.contDiffOn fun _ hz ↦ hz
    have hsubα : {t} ×ˢ Set.uIcc a₂ b₂ ⊆ Uα := by
      rintro ⟨s, β⟩ ⟨hs, hβ⟩; rw [Set.uIcc_of_le ha₂] at hβ
      exact hK ⟨(Set.mem_singleton_iff.mp hs) ▸ ht, hα, hβ⟩
    obtain ⟨_, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUα hGα hsubα
    have hcongr : (∫ β in a₂..b₂, fderiv ℝ Gα (t, β) (1, 0)) = I' t α := by
      refine intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [Set.uIcc_of_le ha₂] at hβ
      have hzt : (t, α, β) ∈ W := hK ⟨ht, hα, hβ⟩
      have hztα : (t, β) ∈ Uα := hzt
      have h1 := (((hG.differentiableOn one_ne_zero _ hzt).differentiableAt
        (hW.mem_nhds hzt)).hasFDerivAt.comp_hasDerivAt t (hline3 t α β)).deriv
      have h2 := (((hGα.differentiableOn one_ne_zero _ hztα).differentiableAt
        (hUα.mem_nhds hztα)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t β))).deriv
      change deriv (fun s ↦ G (s, α, β)) t = G' (t, α, β) at h1
      change deriv (fun s ↦ G (s, α, β)) t = fderiv ℝ Gα (t, β) (1, 0) at h2
      rw [← h2, h1]
    rwa [hcongr] at hd
  have hbound : ∀ α ∈ Ι a₁ b₁, ∀ t ∈ Metric.closedBall t₀ (δ / 2), ‖I' t α‖ ≤ C * (b₂ - a₂) := by
    intro α hα t ht
    have hα' : α ∈ Set.Icc a₁ b₁ := by
      have h1 := Set.uIoc_subset_uIcc hα; rwa [Set.uIcc_of_le ha₁] at h1
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₂) (b := b₂)
      (f := fun β ↦ G' (t, α, β)) (C := C) fun β hβ ↦ by
        rw [Set.uIoc_of_le ha₂] at hβ; exact hC (t, α, β) ⟨ht, hα', Set.Ioc_subset_Icc_self hβ⟩
    simpa [I', abs_of_nonneg (sub_nonneg.mpr ha₂), mul_comm] using hle
  have heq_deriv : (∫ α in a₁..b₁, I' t₀ α) =
      ∫ α in a₁..b₁, ∫ β in a₂..b₂, deriv (fun s : ℝ ↦ G (s, α, β)) t₀ := by
    refine intervalIntegral.integral_congr fun α hα ↦ intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [Set.uIcc_of_le ha₁] at hα; rw [Set.uIcc_of_le ha₂] at hβ
    have hzt : (t₀, α, β) ∈ W := hsub ⟨Set.mem_singleton t₀, hα, hβ⟩
    exact (((hG.differentiableOn one_ne_zero _ hzt).differentiableAt
      (hW.mem_nhds hzt)).hasFDerivAt.comp_hasDerivAt t₀ (hline3 t₀ α β)).deriv.symm
  rw [← heq_deriv]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a₁) (b := b₁) (F := I) (F' := I') (bound := fun _ ↦ C * (b₂ - a₂))
    (Metric.closedBall_mem_nhds t₀ (half_pos hδ)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [huo.mem_nhds ht₀u] with t ht
    exact ((continuousOn_intervalIntegral_left ha₂ (hslice_G t ht)).mono
      (by rw [Set.uIoc_of_le ha₁]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · exact (continuousOn_intervalIntegral_left ha₂ (hslice_G t₀ ht₀u)).intervalIntegrable_of_Icc ha₁
  · exact ((continuousOn_intervalIntegral_left ha₂ hslice_G').mono
      (by rw [Set.uIoc_of_le ha₁]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun α hα t ht ↦ hbound α hα t ht
  · exact Filter.Eventually.of_forall fun α hα t ht ↦
      hdiff_inner α (by have h1 := Set.uIoc_subset_uIcc hα; rwa [Set.uIcc_of_le ha₁] at h1) t ht

private lemma contDiffOn_normalCross_family {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hV : ContDiffOn ℝ 2 V U)
    {W : Set (ℝ × ℝ × ℝ)} (hWU : ∀ z ∈ W, toLp 2 ![z.2.1, z.2.2] ∈ U) :
    ContDiffOn ℝ 1
      (fun z : ℝ × ℝ × ℝ ↦ normalCross (fun q ↦ R q + z.1 • V q) (toLp 2 ![z.2.1, z.2.2])) W := by
  let P : ℝ × ℝ × ℝ → ℝ² := fun z ↦ toLp 2 ![z.2.1, z.2.2]
  have hP_cd : ContDiffOn ℝ 1 P W :=
    ((contDiff_toLp_fin_two 1).comp (contDiff_snd (n := 1))).contDiffOn
  have htR : ∀ i, ContDiffOn ℝ 1 (fun q ↦ paramTangent R q i) U := fun i p hp ↦
    (contDiffAt_paramTangent ((hR p hp).contDiffAt (hU.mem_nhds hp)) i).contDiffWithinAt
  have htV : ∀ i, ContDiffOn ℝ 1 (fun q ↦ paramTangent V q i) U := fun i p hp ↦
    (contDiffAt_paramTangent ((hV p hp).contDiffAt (hU.mem_nhds hp)) i).contDiffWithinAt
  let A : ℝ × ℝ × ℝ → ℝ³ := fun z ↦ paramTangent R (P z) 0 + z.1 • paramTangent V (P z) 0
  let B : ℝ × ℝ × ℝ → ℝ³ := fun z ↦ paramTangent R (P z) 1 + z.1 • paramTangent V (P z) 1
  have hfst1 : ContDiffOn ℝ 1 (Prod.fst : ℝ × ℝ × ℝ → ℝ) W := (contDiff_fst (n := 1)).contDiffOn
  have hA : ContDiffOn ℝ 1 A W := ((htR 0).comp hP_cd hWU).add (hfst1.smul ((htV 0).comp hP_cd hWU))
  have hB : ContDiffOn ℝ 1 B W := ((htR 1).comp hP_cd hWU).add (hfst1.smul ((htV 1).comp hP_cd hWU))
  let pr : Fin 3 → ℝ³ →L[ℝ] ℝ := fun k ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  have hAc : ∀ k, ContDiffOn ℝ 1 (fun z ↦ pr k (A z)) W := fun k ↦
    ((pr k).contDiff (n := 1)).contDiffOn.comp hA (mapsTo_univ _ _)
  have hBc : ∀ k, ContDiffOn ℝ 1 (fun z ↦ pr k (B z)) W := fun k ↦
    ((pr k).contDiff (n := 1)).contDiffOn.comp hB (mapsTo_univ _ _)
  let M₃ : ℝ × ℝ × ℝ → ℝ³ := fun z ↦
    ((pr 1 (A z) * pr 2 (B z) - pr 2 (A z) * pr 1 (B z)) • EuclideanSpace.single (0 : Fin 3) 1) +
      ((pr 2 (A z) * pr 0 (B z) - pr 0 (A z) * pr 2 (B z)) • EuclideanSpace.single (1 : Fin 3) 1) +
      ((pr 0 (A z) * pr 1 (B z) - pr 1 (A z) * pr 0 (B z)) • EuclideanSpace.single (2 : Fin 3) 1)
  have hM₃_cd : ContDiffOn ℝ 1 M₃ W :=
    ((((hAc 1).mul (hBc 2)).sub ((hAc 2).mul (hBc 1))).smul contDiffOn_const).add
      ((((hAc 2).mul (hBc 0)).sub ((hAc 0).mul (hBc 2))).smul contDiffOn_const)
      |>.add ((((hAc 0).mul (hBc 1)).sub ((hAc 1).mul (hBc 0))).smul contDiffOn_const)
  refine hM₃_cd.congr fun z hz ↦ ?_
  have hPz : P z ∈ U := hWU z hz
  have hdR := ((hR (P z) hPz).contDiffAt (hU.mem_nhds hPz)).differentiableAt (by norm_num)
  have hdV := ((hV (P z) hPz).contDiffAt (hU.mem_nhds hPz)).differentiableAt (by norm_num)
  have hd_zV : DifferentiableAt ℝ (fun q ↦ z.1 • V q) (P z) := hdV.const_smul z.1
  have ht0 : paramTangent (fun q ↦ R q + z.1 • V q) (P z) 0 = A z := by
    rw [← vecPartialDeriv_self, vecPartialDeriv_add hdR hd_zV 0,
      vecPartialDeriv_const_smul z.1 hdV 0, vecPartialDeriv_self, vecPartialDeriv_self]
  have ht1 : paramTangent (fun q ↦ R q + z.1 • V q) (P z) 1 = B z := by
    rw [← vecPartialDeriv_self, vecPartialDeriv_add hdR hd_zV 1,
      vecPartialDeriv_const_smul z.1 hdV 1, vecPartialDeriv_self, vecPartialDeriv_self]
  rw [normalCross_def, ht0, ht1]
  ext k; fin_cases k <;> simp [M₃, cross_apply, pr]

private lemma open_tube_around_compact_variation {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) {a₁ b₁ a₂ b₂ : ℝ} (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) :
    ∃ W : Set (ℝ × ℝ × ℝ), IsOpen W ∧ {0} ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) ⊆ W ∧
      (∀ z ∈ W, toLp 2 ![z.2.1, z.2.2] ∈ U) ∧
      (∀ z ∈ W, normalCross (fun q ↦ R q + z.1 • V q) (toLp 2 ![z.2.1, z.2.2]) ≠ 0) := by
  let P : ℝ × ℝ × ℝ → ℝ² := fun z ↦ toLp 2 ![z.2.1, z.2.2]
  let U₃ : Set (ℝ × ℝ × ℝ) := P ⁻¹' U
  have hU₃ : IsOpen U₃ := hU.preimage ((contDiff_toLp_fin_two ∞).continuous.comp continuous_snd)
  have hN₃_cont : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦ normalCross (fun q ↦ R q + z.1 • V q) (P z)) U₃ :=
    (contDiffOn_normalCross_family hU hR hV fun _ hz ↦ hz).continuousOn
  let W : Set (ℝ × ℝ × ℝ) :=
    U₃ ∩ (fun z : ℝ × ℝ × ℝ ↦ normalCross (fun q ↦ R q + z.1 • V q) (P z)) ⁻¹' {0}ᶜ
  refine ⟨W, hN₃_cont.isOpen_inter_preimage hU₃ isOpen_compl_singleton, ?_,
    fun _ hz ↦ hz.1, fun _ hz ↦ hz.2⟩
  intro z hz
  have hzU : z ∈ U₃ := hsub ⟨hz.2.1, hz.2.2⟩
  exact ⟨hzU, by simpa [Set.mem_singleton_iff.mp hz.1] using (hcurv (P z) hzU).1⟩

private lemma contDiffOn_tangentialPart {R V : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 2 R U) (hnc : ∀ p ∈ U, normalCross R p ≠ 0)
    (hV : ContDiffOn ℝ 2 V U) : ContDiffOn ℝ 1 (tangentialPart R V) U :=
  (((hV.of_le (by norm_num)).inner ℝ (contDiffOn_unitTangent1 hU hR hnc)).smul
    (contDiffOn_unitTangent1 hU hR hnc)).add
  (((hV.of_le (by norm_num)).inner ℝ (contDiffOn_unitTangent2 hU hR hnc)).smul
    (contDiffOn_unitTangent2 hU hR hnc))

private lemma doubleIntegral_const_mul_areaElement {R : ℝ² → ℝ³}
    (c : ℝ) (f : ℝ² → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    (∫ α in a₁..b₁, ∫ β in a₂..b₂,
      c * f (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β])) =
      c * patchIntegral R a₁ b₁ a₂ b₂ f := by
  rw [patchIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun β _ ↦ by ring

/-- First variation of patch area on a compact curvature-line coordinate rectangle
`coordRect a₁ b₁ a₂ b₂ ⊆ U`:
`d/dt|_{t=0} patchArea (R + t • V) a₁ b₁ a₂ b₂ =
  -2 * patchIntegral R a₁ b₁ a₂ b₂ (fun q ↦ meanCurvature R q * ⟨V q, unitNormal R q⟩) +
    patchBoundaryFlux R a₁ b₁ a₂ b₂ (tangentialPart R V)`. -/
theorem hasDerivAt_patchArea {R V : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ patchArea (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂)
      (-2 * patchIntegral R a₁ b₁ a₂ b₂
          (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q)) +
        patchBoundaryFlux R a₁ b₁ a₂ b₂ (tangentialPart R V)) 0 := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  obtain ⟨W, hWo, hsubW, hWU, hWnc⟩ := open_tube_around_compact_variation hU hR hcurv hV hsub
  let G : ℝ × ℝ × ℝ → ℝ := fun z ↦ areaElement (fun q ↦ R q + z.1 • V q) (toLp 2 ![z.2.1, z.2.2])
  have hG_cd : ContDiffOn ℝ 1 G W :=
    ((contDiffOn_normalCross_family hU hR hV hWU).norm ℝ hWnc).congr
      fun _ _ ↦ areaElement_eq_norm_normalCross _ _
  have hdiff := hasDerivAt_intervalIntegral_double hWo hG_cd ha₁ ha₂ hsubW
  have hη_cd := contDiffOn_tangentialPart hU hR hnc hV
  have hdiv := patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux hU ha₁ ha₂ hsub hR hcurv hη_cd
  have hmean_cont : ContinuousOn (meanCurvature R) U := by
    have hN_u := contDiffOn_unitNormal hU hR hnc
    have hh_c : ContinuousOn (hCirc R) U :=
      ((hN_u.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        (continuousOn_const (c := EuclideanSpace.single (0 : Fin 2) 1))).inner
        (contDiffOn_unitTangent1 hU hR hnc).continuousOn
    have hk_c : ContinuousOn (kCirc R) U :=
      ((hN_u.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
        (continuousOn_const (c := EuclideanSpace.single (1 : Fin 2) 1))).inner
        (contDiffOn_unitTangent2 hU hR hnc).continuousOn
    exact ((continuousOn_const (c := (1 / 2 : ℝ))).mul
      ((hh_c.neg.div (contDiffOn_scaleFactor1 hU hR hnc).continuousOn
          fun p hp ↦ (hcurv p hp).scaleFactor1_pos.ne').add
        (hk_c.neg.div (contDiffOn_scaleFactor2 hU hR hnc).continuousOn
          fun p hp ↦ (hcurv p hp).scaleFactor2_pos.ne'))).congr fun p hp ↦
      meanCurvature_eq_half_sum_principalCurvatures ((hR p hp).contDiffAt (hU.mem_nhds hp))
        (hcurv p hp)
  have hcongr_deriv :
      (∫ α in a₁..b₁, ∫ β in a₂..b₂, deriv (fun s : ℝ ↦ G (s, α, β)) 0) =
      -2 * patchIntegral R a₁ b₁ a₂ b₂
          (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q)) +
        patchBoundaryFlux R a₁ b₁ a₂ b₂ (tangentialPart R V) := by
    have hpt : ∀ α ∈ Set.uIcc a₁ b₁, ∀ β ∈ Set.uIcc a₂ b₂,
        deriv (fun s : ℝ ↦ G (s, α, β)) 0 =
          curvatureLineDiv R (tangentialPart R V) (toLp 2 ![α, β]) *
              areaElement R (toLp 2 ![α, β]) +
            (-2 * (meanCurvature R (toLp 2 ![α, β]) *
              inner ℝ (V (toLp 2 ![α, β])) (unitNormal R (toLp 2 ![α, β]))) *
              areaElement R (toLp 2 ![α, β])) := by
      intro α hα β hβ
      rw [Set.uIcc_of_le ha₁] at hα; rw [Set.uIcc_of_le ha₂] at hβ
      have hpU : toLp 2 ![α, β] ∈ U := hsub ⟨hα, hβ⟩
      have hd := (hasDerivAt_areaElement_div_sub_two_meanCurvature hU hpU
        ((hR _ hpU).contDiffAt (hU.mem_nhds hpU)) hcurv
        (((hV _ hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by norm_num))).deriv
      rw [hd, normalComp_def]; ring
    rw [intervalIntegral.integral_congr fun α hα ↦ intervalIntegral.integral_congr (hpt α hα)]
    have hc1 := continuousOn_rect
      (f := fun q ↦ curvatureLineDiv R (tangentialPart R V) q * areaElement R q)
      hsub ((continuousOn_curvatureLineDiv hU hR hcurv hη_cd).mul (continuousOn_areaElement hU hR))
    have hc2 := continuousOn_rect
      (f := fun q ↦ -2 * (meanCurvature R q * inner ℝ (V q) (unitNormal R q)) * areaElement R q)
      hsub (((continuousOn_const (c := (-2 : ℝ))).mul (hmean_cont.mul
        (hV.continuousOn.inner (contDiffOn_unitNormal hU hR hnc).continuousOn))).mul
        (continuousOn_areaElement hU hR))
    have hsplit := doubleIntegral_add ha₁ ha₂ hc1 hc2; dsimp only at hsplit
    rw [hsplit, ← patchIntegral_def, hdiv, doubleIntegral_const_mul_areaElement (-2)
      (fun q ↦ meanCurvature R q * inner ℝ (V q) (unitNormal R q))]; ring
  simpa only [patchArea_def, G, hcongr_deriv] using hdiff

/-- First variation of patch enclosed volume on a compact curvature-line coordinate rectangle
`coordRect a₁ b₁ a₂ b₂ ⊆ U`:
`d/dt|_{t=0} patchVolume (R + t • V) a₁ b₁ a₂ b₂ =
  patchIntegral R a₁ b₁ a₂ b₂ (normalComp R V) +
    (1 / 3) * patchBoundaryFlux R a₁ b₁ a₂ b₂
      (fun q ↦ inner ℝ (R q) (unitNormal R q) • tangentialPart R V q - normalComp R V q • R q)`. -/
theorem hasDerivAt_patchVolume {R V : ℝ² → ℝ³} {U : Set ℝ²} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hsub : coordRect a₁ b₁ a₂ b₂ ⊆ U) (hR : ContDiffOn ℝ 2 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ patchVolume (fun q ↦ R q + t • V q) a₁ b₁ a₂ b₂)
      (patchIntegral R a₁ b₁ a₂ b₂ (normalComp R V) +
        (1 / 3 : ℝ) * patchBoundaryFlux R a₁ b₁ a₂ b₂
          (fun q ↦ inner ℝ (R q) (unitNormal R q) • tangentialPart R V q -
            normalComp R V q • R q)) 0 := by
  have hnc : ∀ p ∈ U, normalCross R p ≠ 0 := fun p hp ↦ (hcurv p hp).1
  obtain ⟨W, hWo, hsubW, hWU, _⟩ := open_tube_around_compact_variation hU hR hcurv hV hsub
  let P : ℝ × ℝ × ℝ → ℝ² := fun z ↦ toLp 2 ![z.2.1, z.2.2]
  have hP_cd : ContDiffOn ℝ 1 P W :=
    ((contDiff_toLp_fin_two 1).comp (contDiff_snd (n := 1))).contDiffOn
  have hfst1 : ContDiffOn ℝ 1 (Prod.fst : ℝ × ℝ × ℝ → ℝ) W := (contDiff_fst (n := 1)).contDiffOn
  have hPos_cd : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × ℝ ↦ R (P z) + z.1 • V (P z)) W :=
    ((hR.of_le (by norm_num)).comp hP_cd hWU).add
      (hfst1.smul ((hV.of_le (by norm_num)).comp hP_cd hWU))
  let G : ℝ × ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (R (P z) + z.1 • V (P z)) (normalCross (fun q ↦ R q + z.1 • V q) (P z))
  have hdiff := (hasDerivAt_intervalIntegral_double hWo
    (hPos_cd.inner ℝ (contDiffOn_normalCross_family hU hR hV hWU)) ha₁ ha₂ hsubW).const_mul
    (1 / 3 : ℝ)
  let Z : ℝ² → ℝ³ := fun q ↦
    inner ℝ (R q) (unitNormal R q) • tangentialPart R V q - normalComp R V q • R q
  have hZ_cd : ContDiffOn ℝ 1 Z U :=
    (((hR.of_le (by norm_num)).inner ℝ (contDiffOn_unitNormal hU hR hnc)).smul
      (contDiffOn_tangentialPart hU hR hnc hV)).sub
    (((hV.of_le (by norm_num)).inner ℝ (contDiffOn_unitNormal hU hR hnc)).smul
      (hR.of_le (by norm_num)))
  have hdiv := patchIntegral_curvatureLineDiv_eq_patchBoundaryFlux hU ha₁ ha₂ hsub hR hcurv hZ_cd
  have hZ_eq : Z = fun q ↦
      -normalComp R V q • R q + inner ℝ (R q) (unitNormal R q) • tangentialPart R V q := by
    funext q; simp only [Z, neg_smul, sub_eq_add_neg, add_comm]
  have hcongr_deriv :
      (1 / 3 : ℝ) * (∫ α in a₁..b₁, ∫ β in a₂..b₂, deriv (fun s : ℝ ↦ G (s, α, β)) 0) =
      patchIntegral R a₁ b₁ a₂ b₂ (normalComp R V) +
        (1 / 3 : ℝ) * patchBoundaryFlux R a₁ b₁ a₂ b₂ Z := by
    have hpt : ∀ α ∈ Set.uIcc a₁ b₁, ∀ β ∈ Set.uIcc a₂ b₂,
        deriv (fun s : ℝ ↦ G (s, α, β)) 0 =
          3 * normalComp R V (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β]) +
            curvatureLineDiv R Z (toLp 2 ![α, β]) * areaElement R (toLp 2 ![α, β]) := by
      intro α hα β hβ
      rw [Set.uIcc_of_le ha₁] at hα; rw [Set.uIcc_of_le ha₂] at hβ
      have hpU : toLp 2 ![α, β] ∈ U := hsub ⟨hα, hβ⟩
      have hd := (hasDerivAt_inner_position_normalCross hU hpU
        ((hR _ hpU).contDiffAt (hU.mem_nhds hpU)) hcurv
        (((hV _ hpU).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by norm_num))).deriv
      rw [show (fun s : ℝ ↦ G (s, α, β)) =
          fun s : ℝ ↦ inner ℝ (R (toLp 2 ![α, β]) + s • V (toLp 2 ![α, β]))
            (normalCross (fun q ↦ R q + s • V q) (toLp 2 ![α, β])) from rfl, hd, hZ_eq]; ring
    rw [intervalIntegral.integral_congr fun α hα ↦ intervalIntegral.integral_congr (hpt α hα)]
    have hc1 := continuousOn_rect
      (f := fun q ↦ 3 * normalComp R V q * areaElement R q)
      hsub (((continuousOn_const (c := (3 : ℝ))).mul
        (hV.continuousOn.inner (contDiffOn_unitNormal hU hR hnc).continuousOn)).mul
        (continuousOn_areaElement hU hR))
    have hc2 := continuousOn_rect
      (f := fun q ↦ curvatureLineDiv R Z q * areaElement R q)
      hsub ((continuousOn_curvatureLineDiv hU hR hcurv hZ_cd).mul (continuousOn_areaElement hU hR))
    have hsplit := doubleIntegral_add ha₁ ha₂ hc1 hc2; dsimp only at hsplit
    rw [hsplit, ← patchIntegral_def, hdiv,
      doubleIntegral_const_mul_areaElement 3 (normalComp R V)]; ring
  simpa only [patchVolume_def, G, P, hcongr_deriv] using hdiff

end PatchIntegralsAndTheorems

end Papers.arxiv_2401_07486

end
