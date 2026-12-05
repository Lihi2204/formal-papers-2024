module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v1, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Pointwise Sub-Gradient Bounds and Phase Alignment for Degree-`j` Planar Mappings

This module develops the pointwise linear-algebraic and Wirtinger-analytic inequalities underlying
the free-Lagrangian Dirichlet energy minimization of degree-`j` mappings between concentric planar
annuli in David Kalaj, *Minimization of Dirichlet energy of `j`-degree mappings between annuli*
(`arXiv:2405.08902v1`, Sections 1.1, 3, and 4.1–4.3).

For an `ℝ`-linear endomorphism `L : ℂ →L[ℝ] ℂ` and a unit radial direction `u ∈ ℂ` (`‖u‖ = 1`),
we formalize the squared Hilbert–Schmidt norm `‖L 1‖^2 + ‖L i‖^2` and conformal norm squared
`(‖L 1‖^2 + ‖L i‖^2) / 2`, prove polar orthonormal frame invariance (`g_N = L u`, `g_T = L (i u)`),
bridge both norms and the real determinant to planar Wirtinger derivatives, and establish the
conformal, elastic (`c₁ > 0`), and non-elastic / sub-Nitsche (`-j^2 ≤ c₁ < 0`) pointwise
sub-gradient bounds together with their exact equality characterizations.

## Main declarations

- `Papers.arxiv_2405_08902.hilbertSchmidtNormSq`, `Papers.arxiv_2405_08902.conformalNormSq`:
  squared Hilbert–Schmidt norm and conformal norm squared on `ℂ →L[ℝ] ℂ`, with polar frame
  invariance (`Papers.arxiv_2405_08902.hilbertSchmidtNormSq_eq_polar`,
  `Papers.arxiv_2405_08902.det_eq_im_polar`), Wirtinger bridges
  (`Papers.arxiv_2405_08902.hilbertSchmidtNormSq_fderiv_eq_wirtinger`,
  `Papers.arxiv_2405_08902.conformalNormSq_fderiv_eq_wirtinger`,
  `Papers.arxiv_2405_08902.det_fderiv_eq_complexJacobian`), and Cauchy–Riemann equality
  (`Papers.arxiv_2405_08902.hilbertSchmidtNormSq_eq_two_mul_det_iff`,
  `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff_differentiableAt`).
- `Papers.arxiv_2405_08902.weighted_sq_add_le_sq_add`,
  `Papers.arxiv_2405_08902.subgradient_polar_le`,
  `Papers.arxiv_2405_08902.norm_mul_div_im_le`,
  `Papers.arxiv_2405_08902.re_conj_mul_div_norm_le`: elementary sub-gradient and
  radial/angular phase alignment inequalities with sharp equality characterizations.
- `Papers.arxiv_2405_08902.elasticAlpha`, `Papers.arxiv_2405_08902.elasticGamma`,
  `Papers.arxiv_2405_08902.elasticDelta`,
  `Papers.arxiv_2405_08902.elastic_subgradient_le_hilbertSchmidtNormSq`,
  `Papers.arxiv_2405_08902.elastic_subgradient_eq_hilbertSchmidtNormSq_iff`: elastic
  (`0 < c₁`) free-Lagrangian coefficients, pointwise sub-gradient lower bound, and unified
  equality characterization.
- `Papers.arxiv_2405_08902.nonelasticBeta`, `Papers.arxiv_2405_08902.nonelasticNu`,
  `Papers.arxiv_2405_08902.nonelasticMu`,
  `Papers.arxiv_2405_08902.nonelastic_subgradient_le_hilbertSchmidtNormSq`,
  `Papers.arxiv_2405_08902.nonelastic_subgradient_eq_hilbertSchmidtNormSq_iff`: non-elastic and
  sub-Nitsche (`-j^2 ≤ c₁ < 0`) free-Lagrangian coefficients, pointwise sub-gradient lower bound,
  and unified equality characterization covering both `√(j^2 ‖g‖^2 + c₁) > 0` and
  `√(j^2 ‖g‖^2 + c₁) = 0`.

## Source correspondence

- `arXiv:2405.08902v1` (`DegreeJEnergy.tex`):
  - Sections 1.1, 3 & 4.1(i): `Papers.arxiv_2405_08902.hilbertSchmidtNormSq`,
    `Papers.arxiv_2405_08902.conformalNormSq`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_eq_polar`,
    `Papers.arxiv_2405_08902.det_eq_im`, `Papers.arxiv_2405_08902.det_eq_im_polar`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_fderiv_eq_wirtinger`,
    `Papers.arxiv_2405_08902.conformalNormSq_fderiv_eq_wirtinger`,
    `Papers.arxiv_2405_08902.det_fderiv_eq_complexJacobian`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_sub_two_mul_det`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_sub_two_mul_det_polar`,
    `Papers.arxiv_2405_08902.two_mul_det_le_hilbertSchmidtNormSq`,
    `Papers.arxiv_2405_08902.det_le_conformalNormSq`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_eq_two_mul_det_iff`,
    `Papers.arxiv_2405_08902.conformalNormSq_eq_det_iff`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_eq_two_mul_det_iff_polar`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff`,
    `Papers.arxiv_2405_08902.hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff_differentiableAt`,
    `Papers.arxiv_2405_08902.conformalNormSq_fderiv_eq_det_iff_differentiableAt`.
  - `\label{general}`, `\label{simpli11eq}`:
    `Papers.arxiv_2405_08902.weighted_sq_add_le_sq_add`,
    `Papers.arxiv_2405_08902.weighted_sq_add_eq_sq_add_iff`,
    `Papers.arxiv_2405_08902.one_sub_sq_mul_sq_add_two_mul_le`,
    `Papers.arxiv_2405_08902.one_sub_sq_mul_sq_add_two_mul_eq_iff`,
    `Papers.arxiv_2405_08902.one_sub_sq_mul_sq_add_two_mul_right_le`,
    `Papers.arxiv_2405_08902.one_sub_sq_mul_sq_add_two_mul_right_eq_iff`.
  - `\label{ess}`: `Papers.arxiv_2405_08902.subgradient_polar_le`,
    `Papers.arxiv_2405_08902.subgradient_polar_le_hilbertSchmidtNormSq`.
  - `\label{lambda}`, `\label{tt}`: `Papers.arxiv_2405_08902.elasticAlpha`,
    `Papers.arxiv_2405_08902.elasticAlpha_nonneg`,
    `Papers.arxiv_2405_08902.elasticAlpha_pos`,
    `Papers.arxiv_2405_08902.one_sub_elasticAlpha_sq`,
    `Papers.arxiv_2405_08902.elasticAlpha_lt_one`,
    `Papers.arxiv_2405_08902.elasticGamma`, `Papers.arxiv_2405_08902.elasticDelta`,
    `Papers.arxiv_2405_08902.two_mul_one_sub_elasticAlpha_sq_mul_eq_elasticGamma_div`,
    `Papers.arxiv_2405_08902.two_mul_mul_one_sub_elasticAlpha_sq_mul_eq_elasticGamma`,
    `Papers.arxiv_2405_08902.neg_one_sub_elasticAlpha_sq_mul_sq_eq_elasticDelta`,
    `Papers.arxiv_2405_08902.re_conj_mul_div_norm_le`,
    `Papers.arxiv_2405_08902.re_conj_mul_div_norm_eq_iff`,
    `Papers.arxiv_2405_08902.re_conj_mul_div_norm_eq_iff_eq_smul`,
    `Papers.arxiv_2405_08902.norm_eq_and_re_conj_mul_div_norm_eq_iff`,
    `Papers.arxiv_2405_08902.elastic_subgradient_le_hilbertSchmidtNormSq`,
    `Papers.arxiv_2405_08902.elastic_subgradient_eq_hilbertSchmidtNormSq_iff`.
  - `\label{imaine}`, `\label{pavar}`:
    `Papers.arxiv_2405_08902.det_le_norm_mul_norm_polar`,
    `Papers.arxiv_2405_08902.det_eq_norm_mul_norm_polar_iff`,
    `Papers.arxiv_2405_08902.norm_mul_div_im_le`,
    `Papers.arxiv_2405_08902.norm_mul_div_im_eq_iff`,
    `Papers.arxiv_2405_08902.exists_re_mul_conj_eq_zero_and_norm_mul_div_im_ne`,
    `Papers.arxiv_2405_08902.norm_mul_div_im_eq_iff_eq_smul`,
    `Papers.arxiv_2405_08902.norm_eq_and_norm_mul_div_im_eq_iff`.
  - `\label{beta}`, `\label{beta1}`:
    `Papers.arxiv_2405_08902.nonelasticBeta`,
    `Papers.arxiv_2405_08902.nonelasticBeta_nonneg`,
    `Papers.arxiv_2405_08902.one_sub_nonelasticBeta_sq`,
    `Papers.arxiv_2405_08902.nonelasticBeta_lt_one`,
    `Papers.arxiv_2405_08902.nonelasticNu`, `Papers.arxiv_2405_08902.nonelasticMu`,
    `Papers.arxiv_2405_08902.neg_one_sub_nonelasticBeta_sq_mul_sq_eq_nonelasticMu`,
    `Papers.arxiv_2405_08902.two_mul_mul_one_sub_nonelasticBeta_sq_mul_eq_nonelasticNu`,
    `Papers.arxiv_2405_08902.nonelastic_subgradient_le_hilbertSchmidtNormSq`,
    `Papers.arxiv_2405_08902.nonelastic_subgradient_eq_hilbertSchmidtNormSq_iff`.

## Formalization Notes

- In `arXiv:2405.08902v1`, Section 4.1(i) writes `|g_N|^2 + |g_T|^2 \ge \det(Dg(z))` (mixing the
  Section 1.1 conformal normalization `(|h_x|^2 + |h_y|^2) / 2` with the Section 3–4
  Hilbert–Schmidt convention `|g_N|^2 + |g_T|^2 = |g_x|^2 + |g_y|^2`). Both conventions are
  formalized via `Papers.arxiv_2405_08902.two_mul_det_le_hilbertSchmidtNormSq` and
  `Papers.arxiv_2405_08902.det_le_conformalNormSq`.
- Equations `\label{imaine}` and `\label{pavaru}` state the equality conditions for
  `\mathrm{Im}(g_T \overline{g_N}) = |g_T \overline{g_N}|` and `|g|\,\mathrm{Im}(g_T / g) = |g_T|`
  as membership in `i\mathbb{R}`; exact equality additionally requires nonnegativity of the
  imaginary part (`\mathrm{Re} = 0` and `\mathrm{Im} \ge 0`), as witnessed on `g = 1`, `g_T = -i`
  in `Papers.arxiv_2405_08902.exists_re_mul_conj_eq_zero_and_norm_mul_div_im_ne`.
- In equation `\label{beta1}`, the second formula writes `\sqrt{G(t)^2 + c_1} / (j G(t))`,
  omitting the factor `j^2` inside `\sqrt{j^2 G(t)^2 + c_1}` from `\label{beta}`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08902

open Complex
open scoped ComplexConjugate

/-! ### 1. Hilbert–Schmidt Norm Squared, Polar Frame Invariance, and Conformal Bound -/

section HilbertSchmidtAndConformal

/-- The squared Hilbert–Schmidt norm `‖L 1‖ ^ 2 + ‖L i‖ ^ 2` of `L : ℂ →L[ℝ] ℂ`. -/
noncomputable def hilbertSchmidtNormSq (L : ℂ →L[ℝ] ℂ) : ℝ := ‖L 1‖ ^ 2 + ‖L I‖ ^ 2

lemma hilbertSchmidtNormSq_def (L : ℂ →L[ℝ] ℂ) : hilbertSchmidtNormSq L = ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 :=
  rfl

@[grind =]
lemma hilbertSchmidtNormSq_apply (L : ℂ →L[ℝ] ℂ) :
    hilbertSchmidtNormSq L = ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2405_08902.hilbertSchmidtNormSq`. -/
theorem hilbertSchmidtNormSq_nonneg (L : ℂ →L[ℝ] ℂ) : 0 ≤ hilbertSchmidtNormSq L := by
  rw [hilbertSchmidtNormSq_def]; positivity

@[simp, grind =]
lemma hilbertSchmidtNormSq_zero : hilbertSchmidtNormSq 0 = 0 := by simp [hilbertSchmidtNormSq_def]

private lemma eq_re_smul_one_add_im_smul_I (z : ℂ) : z = z.re • (1 : ℂ) + z.im • I := by
  apply Complex.ext <;> simp

private lemma clm_apply_eq_re_smul_add_im_smul (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L u = u.re • L 1 + u.im • L I := by
  conv_lhs => rw [eq_re_smul_one_add_im_smul_I u]
  rw [map_add, map_smul, map_smul]

private lemma clm_apply_I_mul_eq (L : ℂ →L[ℝ] ℂ) (u : ℂ) :
    L (I * u) = (-u.im) • L 1 + u.re • L I := by
  rw [clm_apply_eq_re_smul_add_im_smul]; simp

/-- `hilbertSchmidtNormSq L = 0` if and only if `L = 0`. -/
@[simp]
theorem hilbertSchmidtNormSq_eq_zero_iff {L : ℂ →L[ℝ] ℂ} : hilbertSchmidtNormSq L = 0 ↔ L = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hilbertSchmidtNormSq_zero⟩
  rw [hilbertSchmidtNormSq_def] at h
  have hL1 : L 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖L I‖]))
  have hLI : L I = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖L 1‖]))
  ext z
  rw [clm_apply_eq_re_smul_add_im_smul, hL1, hLI, smul_zero, smul_zero, add_zero, zero_apply]

/-- The conformal norm squared `hilbertSchmidtNormSq L / 2 = (‖L 1‖ ^ 2 + ‖L i‖ ^ 2) / 2` of
`L : ℂ →L[ℝ] ℂ`, matching the Section 1.1 normalization `|Dh|^2 = |h_z|^2 + |h_{\bar z}|^2`. -/
noncomputable def conformalNormSq (L : ℂ →L[ℝ] ℂ) : ℝ := hilbertSchmidtNormSq L / 2

lemma conformalNormSq_def (L : ℂ →L[ℝ] ℂ) : conformalNormSq L = hilbertSchmidtNormSq L / 2 := rfl

@[simp, grind =]
lemma conformalNormSq_apply (L : ℂ →L[ℝ] ℂ) : conformalNormSq L = hilbertSchmidtNormSq L / 2 := rfl

/-- Nonnegativity of `Papers.arxiv_2405_08902.conformalNormSq`. -/
theorem conformalNormSq_nonneg (L : ℂ →L[ℝ] ℂ) : 0 ≤ conformalNormSq L :=
  div_nonneg (hilbertSchmidtNormSq_nonneg L) zero_le_two

private lemma re_sq_add_im_sq_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have hns : normSq u = 1 := by rw [normSq_eq_norm_sq, hu, one_pow]
  rw [normSq_apply] at hns; linarith

/-- Polar orthonormal frame invariance of `hilbertSchmidtNormSq`: for `‖u‖ = 1`,
`hilbertSchmidtNormSq L = ‖L u‖ ^ 2 + ‖L (I * u)‖ ^ 2`. -/
theorem hilbertSchmidtNormSq_eq_polar {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    hilbertSchmidtNormSq L = ‖L u‖ ^ 2 + ‖L (I * u)‖ ^ 2 := by
  have hu2 := re_sq_add_im_sq_of_norm_eq_one hu
  rw [hilbertSchmidtNormSq_def, ← normSq_eq_norm_sq (L 1), ← normSq_eq_norm_sq (L I),
    ← normSq_eq_norm_sq (L u), ← normSq_eq_norm_sq (L (I * u)),
    clm_apply_eq_re_smul_add_im_smul L u, clm_apply_I_mul_eq L u]
  simp only [normSq_apply, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im]
  linear_combination -((L 1).re ^ 2 + (L 1).im ^ 2 + (L I).re ^ 2 + (L I).im ^ 2) * hu2

/-- Real determinant of `L : ℂ →L[ℝ] ℂ` in `{1, i}`: `L.det = (L I * conj (L 1)).im`. -/
theorem det_eq_im (L : ℂ →L[ℝ] ℂ) : L.det = (L I * starRingEnd ℂ (L 1)).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, coe_basisOneI, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coe_basisOneI_repr, mul_im,
    conj_re, conj_im]
  ring

/-- Polar orthonormal frame formula for the real determinant: for `‖u‖ = 1`,
`L.det = (L (I * u) * conj (L u)).im`, matching `\det[Dg(z)] = \mathrm{Im}(g_T \overline{g_N})`. -/
theorem det_eq_im_polar {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    L.det = (L (I * u) * starRingEnd ℂ (L u)).im := by
  have hu2 := re_sq_add_im_sq_of_norm_eq_one hu
  rw [det_eq_im, clm_apply_eq_re_smul_add_im_smul L u, clm_apply_I_mul_eq L u]
  simp only [real_smul, mul_im, add_re, add_im, mul_re, ofReal_re, ofReal_im, conj_re, conj_im]
  linear_combination -((L 1).re * (L I).im - (L I).re * (L 1).im) * hu2

/-- Wirtinger decomposition of the squared Hilbert–Schmidt norm of `fderiv ℝ f z`:
`hilbertSchmidtNormSq (fderiv ℝ f z) = 2 * (‖∂_z f(z)‖ ^ 2 + ‖∂_{\bar z} f(z)‖ ^ 2)`. -/
theorem hilbertSchmidtNormSq_fderiv_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    hilbertSchmidtNormSq (fderiv ℝ f z) =
      2 * (‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2) := by
  rw [hilbertSchmidtNormSq_def,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z 1,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z I,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [map_one, mul_one, conj_I, mul_neg, normSq_apply, add_re, add_im, mul_re, mul_im,
    I_re, I_im, neg_re, neg_im]
  ring

/-- Wirtinger decomposition of the conformal norm squared of `fderiv ℝ f z`:
`conformalNormSq (fderiv ℝ f z) = ‖∂_z f(z)‖ ^ 2 + ‖∂_{\bar z} f(z)‖ ^ 2`. -/
theorem conformalNormSq_fderiv_eq_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    conformalNormSq (fderiv ℝ f z) =
      ‖planarWirtingerDeriv f z‖ ^ 2 + ‖planarWirtingerDerivBar f z‖ ^ 2 := by
  rw [conformalNormSq_def, hilbertSchmidtNormSq_fderiv_eq_wirtinger]; ring

/-- Real Jacobian bridge: `(fderiv ℝ f z).det = complexJacobian f z` for all `f : ℂ → ℂ`, `z`. -/
theorem det_fderiv_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  rw [det_eq_im, complexJacobian_apply,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z 1,
    fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z I,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [map_one, mul_one, conj_I, mul_neg, normSq_apply, map_add, add_re, add_im, mul_re,
    mul_im, I_re, I_im, neg_re, neg_im, conj_re, conj_im]
  ring

/-- Exact Cauchy–Riemann defect identity:
`hilbertSchmidtNormSq L - 2 * L.det = ‖L I - I * L 1‖ ^ 2`. -/
theorem hilbertSchmidtNormSq_sub_two_mul_det (L : ℂ →L[ℝ] ℂ) :
    hilbertSchmidtNormSq L - 2 * L.det = ‖L I - I * L 1‖ ^ 2 := by
  rw [hilbertSchmidtNormSq_def, det_eq_im, ← normSq_eq_norm_sq (L 1), ← normSq_eq_norm_sq (L I),
    ← normSq_eq_norm_sq (L I - I * L 1)]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, I_re, I_im, conj_re, conj_im]; ring

/-- Polar Cauchy–Riemann defect identity: for `‖u‖ = 1`,
`hilbertSchmidtNormSq L - 2 * L.det = ‖L (I * u) - I * L u‖ ^ 2`. -/
theorem hilbertSchmidtNormSq_sub_two_mul_det_polar {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    hilbertSchmidtNormSq L - 2 * L.det = ‖L (I * u) - I * L u‖ ^ 2 := by
  rw [hilbertSchmidtNormSq_eq_polar hu, det_eq_im_polar hu, ← normSq_eq_norm_sq (L u),
    ← normSq_eq_norm_sq (L (I * u)), ← normSq_eq_norm_sq (L (I * u) - I * L u)]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, I_re, I_im, conj_re, conj_im]; ring

/-- Sharp conformal lower bound on `ℂ →L[ℝ] ℂ`: `2 * L.det ≤ hilbertSchmidtNormSq L`. -/
theorem two_mul_det_le_hilbertSchmidtNormSq (L : ℂ →L[ℝ] ℂ) :
    2 * L.det ≤ hilbertSchmidtNormSq L := by
  have h := sq_nonneg ‖L I - I * L 1‖
  rw [← hilbertSchmidtNormSq_sub_two_mul_det] at h; linarith

/-- Sharp conformal lower bound in conformal normalization: `L.det ≤ conformalNormSq L`. -/
theorem det_le_conformalNormSq (L : ℂ →L[ℝ] ℂ) : L.det ≤ conformalNormSq L := by
  rw [conformalNormSq_def]; linarith [two_mul_det_le_hilbertSchmidtNormSq L]

/-- Equality `hilbertSchmidtNormSq L = 2 * L.det` holds if and only if `L I = I * L 1`. -/
theorem hilbertSchmidtNormSq_eq_two_mul_det_iff (L : ℂ →L[ℝ] ℂ) :
    hilbertSchmidtNormSq L = 2 * L.det ↔ L I = I * L 1 := by
  rw [← sub_eq_zero, hilbertSchmidtNormSq_sub_two_mul_det, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- Equality `conformalNormSq L = L.det` holds if and only if `L I = I * L 1`. -/
theorem conformalNormSq_eq_det_iff (L : ℂ →L[ℝ] ℂ) :
    conformalNormSq L = L.det ↔ L I = I * L 1 := by
  rw [conformalNormSq_def, div_eq_iff (two_ne_zero' ℝ), mul_comm _ 2,
    hilbertSchmidtNormSq_eq_two_mul_det_iff]

/-- Polar conformal equality characterization: for `‖u‖ = 1`,
`hilbertSchmidtNormSq L = 2 * L.det ↔ L (I * u) = I * L u`. -/
theorem hilbertSchmidtNormSq_eq_two_mul_det_iff_polar {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    hilbertSchmidtNormSq L = 2 * L.det ↔ L (I * u) = I * L u := by
  rw [← sub_eq_zero, hilbertSchmidtNormSq_sub_two_mul_det_polar hu, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- Pointwise Wirtinger conformal equality characterization:
`hilbertSchmidtNormSq (fderiv ℝ f z) = 2 * (fderiv ℝ f z).det ↔ planarWirtingerDerivBar f z = 0`. -/
theorem hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff (f : ℂ → ℂ) (z : ℂ) :
    hilbertSchmidtNormSq (fderiv ℝ f z) = 2 * (fderiv ℝ f z).det ↔
      planarWirtingerDerivBar f z = 0 := by
  rw [hilbertSchmidtNormSq_eq_two_mul_det_iff, planarWirtingerDerivBar_eq_fderiv,
    mul_eq_zero_iff_left (inv_ne_zero (two_ne_zero' ℂ))]
  refine ⟨fun h ↦ by rw [h, ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel], fun h ↦ ?_⟩
  have hI := congrArg ((-I) * ·) h
  ring_nf at hI; rw [I_sq] at hI; linear_combination hI

/-- Cauchy–Riemann conformal energy equality at an `ℝ`-differentiable point:
`hilbertSchmidtNormSq (fderiv ℝ f z) = 2 * (fderiv ℝ f z).det ↔ DifferentiableAt ℂ f z`. -/
theorem hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    hilbertSchmidtNormSq (fderiv ℝ f z) = 2 * (fderiv ℝ f z).det ↔ DifferentiableAt ℂ f z := by
  rw [hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff,
    differentiableAt_iff_planarWirtingerDerivBar_eq_zero hf]

/-- Conformal-normalization Cauchy–Riemann equality at an `ℝ`-differentiable point:
`conformalNormSq (fderiv ℝ f z) = (fderiv ℝ f z).det ↔ DifferentiableAt ℂ f z`. -/
theorem conformalNormSq_fderiv_eq_det_iff_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    conformalNormSq (fderiv ℝ f z) = (fderiv ℝ f z).det ↔ DifferentiableAt ℂ f z := by
  rw [conformalNormSq_eq_det_iff, ← hilbertSchmidtNormSq_eq_two_mul_det_iff,
    hilbertSchmidtNormSq_fderiv_eq_two_mul_det_iff_differentiableAt hf]

end HilbertSchmidtAndConformal

/-! ### 2. Elementary Sub-Gradient and Phase Alignment Inequalities -/

section SubgradientAndPhaseAlignment

private lemma sq_add_sub_weighted_sq_add (α β a b : ℝ) :
    a ^ 2 + b ^ 2 - ((1 - α ^ 2) * a ^ 2 + (1 - β ^ 2) * b ^ 2 + 2 * α * β * b * a) =
      (α * a - β * b) ^ 2 := by ring

/-- Two-parameter quadratic inequality `(1 - α^2) a^2 + (1 - β^2) b^2 + 2 α β b a ≤ a^2 + b^2`. -/
theorem weighted_sq_add_le_sq_add (α β a b : ℝ) :
    (1 - α ^ 2) * a ^ 2 + (1 - β ^ 2) * b ^ 2 + 2 * α * β * b * a ≤ a ^ 2 + b ^ 2 := by
  have h := sq_nonneg (α * a - β * b)
  rw [← sq_add_sub_weighted_sq_add] at h; linarith

/-- Equality in `weighted_sq_add_le_sq_add` holds if and only if `α * a = β * b`. -/
theorem weighted_sq_add_eq_sq_add_iff {α β a b : ℝ} :
    (1 - α ^ 2) * a ^ 2 + (1 - β ^ 2) * b ^ 2 + 2 * α * β * b * a = a ^ 2 + b ^ 2 ↔
      α * a = β * b := by
  rw [eq_comm, ← sub_eq_zero, sq_add_sub_weighted_sq_add, sq_eq_zero_iff, sub_eq_zero]

/-- Specialization of `weighted_sq_add_le_sq_add` at `β = 1`. -/
theorem one_sub_sq_mul_sq_add_two_mul_le (α a b : ℝ) :
    (1 - α ^ 2) * a ^ 2 + 2 * α * b * a ≤ a ^ 2 + b ^ 2 := by
  simpa using weighted_sq_add_le_sq_add α 1 a b

/-- Equality `(1 - α^2) a^2 + 2 α b a = a^2 + b^2` holds if and only if `α * a = b`. -/
theorem one_sub_sq_mul_sq_add_two_mul_eq_iff {α a b : ℝ} :
    (1 - α ^ 2) * a ^ 2 + 2 * α * b * a = a ^ 2 + b ^ 2 ↔ α * a = b := by
  simpa using weighted_sq_add_eq_sq_add_iff (α := α) (β := 1) (a := a) (b := b)

/-- Specialization of `weighted_sq_add_le_sq_add` at `α = 1`. -/
theorem one_sub_sq_mul_sq_add_two_mul_right_le (β a b : ℝ) :
    (1 - β ^ 2) * b ^ 2 + 2 * β * b * a ≤ a ^ 2 + b ^ 2 := by
  simpa [add_comm] using weighted_sq_add_le_sq_add 1 β a b

/-- Equality `(1 - β^2) b^2 + 2 β b a = a^2 + b^2` holds if and only if `a = β * b`. -/
theorem one_sub_sq_mul_sq_add_two_mul_right_eq_iff {β a b : ℝ} :
    (1 - β ^ 2) * b ^ 2 + 2 * β * b * a = a ^ 2 + b ^ 2 ↔ a = β * b := by
  simpa [add_comm] using weighted_sq_add_eq_sq_add_iff (α := 1) (β := β) (a := a) (b := b)

private lemma im_eq_norm_iff (w : ℂ) : w.im = ‖w‖ ↔ w.re = 0 ∧ 0 ≤ w.im := by
  refine ⟨fun h ↦ ⟨?_, h ▸ norm_nonneg w⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · have hsq : w.re ^ 2 + w.im ^ 2 = w.im ^ 2 := by
      calc w.re ^ 2 + w.im ^ 2 = normSq w := by rw [normSq_apply]; ring
        _ = ‖w‖ ^ 2 := normSq_eq_norm_sq w
        _ = w.im ^ 2 := by rw [← h]
    exact sq_eq_zero_iff.mp (by linarith)
  · exact (sq_eq_sq₀ him (norm_nonneg w)).mp
      (by rw [← normSq_eq_norm_sq, normSq_apply, hre]; ring)

private lemma re_eq_norm_iff (w : ℂ) : w.re = ‖w‖ ↔ w.im = 0 ∧ 0 ≤ w.re := by
  simpa using im_eq_norm_iff (I * w)

/-- Polar Hadamard upper bound on the determinant: for `‖u‖ = 1`, `L.det ≤ ‖L (I * u)‖ * ‖L u‖`. -/
theorem det_le_norm_mul_norm_polar {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    L.det ≤ ‖L (I * u)‖ * ‖L u‖ := by
  rw [det_eq_im_polar hu]; exact (im_le_norm _).trans (by rw [norm_mul, norm_conj])

/-- Equality `L.det = ‖L (I * u)‖ * ‖L u‖` (for `‖u‖ = 1`) holds if and only if
`L (I * u) * conj (L u)` has zero real part and nonnegative imaginary part. -/
theorem det_eq_norm_mul_norm_polar_iff {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    L.det = ‖L (I * u)‖ * ‖L u‖ ↔
      (L (I * u) * starRingEnd ℂ (L u)).re = 0 ∧
        0 ≤ (L (I * u) * starRingEnd ℂ (L u)).im := by
  rw [det_eq_im_polar hu, ← norm_conj (L u), ← norm_mul, im_eq_norm_iff]

/-- Polar sub-gradient inequality: for `0 ≤ α ≤ 1`, `γ ∈ ℝ`, `L : ℂ →L[ℝ] ℂ`, and `‖u‖ = 1`,
`2 (1 - α^2) γ ‖L u‖ + 2 α L.det - (1 - α^2) γ^2 ≤ (1 - α^2) ‖L u‖^2 + 2 α ‖L (I * u)‖ ‖L u‖`. -/
theorem subgradient_polar_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (γ : ℝ)
    {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    2 * (1 - α ^ 2) * γ * ‖L u‖ + 2 * α * L.det - (1 - α ^ 2) * γ ^ 2 ≤
      (1 - α ^ 2) * ‖L u‖ ^ 2 + 2 * α * ‖L (I * u)‖ * ‖L u‖ := by
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hdet : 0 ≤ ‖L (I * u)‖ * ‖L u‖ - L.det := sub_nonneg.mpr (det_le_norm_mul_norm_polar hu)
  have hnn : 0 ≤ (1 - α ^ 2) * (‖L u‖ - γ) ^ 2 + 2 * α * (‖L (I * u)‖ * ‖L u‖ - L.det) :=
    add_nonneg (mul_nonneg h1α (sq_nonneg _)) (mul_nonneg (by linarith) hdet)
  linarith

/-- Combined polar sub-gradient bound against `hilbertSchmidtNormSq L` (`0 ≤ α ≤ 1`, `‖u‖ = 1`). -/
theorem subgradient_polar_le_hilbertSchmidtNormSq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (γ : ℝ)
    {L : ℂ →L[ℝ] ℂ} {u : ℂ} (hu : ‖u‖ = 1) :
    2 * (1 - α ^ 2) * γ * ‖L u‖ + 2 * α * L.det - (1 - α ^ 2) * γ ^ 2 ≤
      hilbertSchmidtNormSq L := by
  rw [hilbertSchmidtNormSq_eq_polar hu]
  exact (subgradient_polar_le hα₀ hα₁ γ hu).trans
    (one_sub_sq_mul_sq_add_two_mul_le α ‖L u‖ ‖L (I * u)‖)

private lemma div_eq_mul_conj_div_norm_sq {g : ℂ} (hg : g ≠ 0) (w : ℂ) :
    w / g = (w * conj g) / ((‖g‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : g * conj g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hcg : conj g ≠ 0 := by simpa using star_ne_zero.mpr hg
  rw [← hmul, mul_div_mul_right w g hcg]

private lemma norm_sq_mul_div_im {g : ℂ} (hg : g ≠ 0) (w : ℂ) :
    ‖g‖ ^ 2 * (w / g).im = (w * conj g).im := by
  rw [div_eq_mul_conj_div_norm_sq hg, div_ofReal_im,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]

private lemma norm_sq_mul_div_re {g : ℂ} (hg : g ≠ 0) (w : ℂ) :
    ‖g‖ ^ 2 * (w / g).re = (conj g * w).re := by
  rw [div_eq_mul_conj_div_norm_sq hg, div_ofReal_re,
    mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]
  simp only [mul_re, conj_re, conj_im]; ring

/-- Angular phase projection inequality: `‖g‖ * (gT / g).im ≤ ‖gT‖` for all `g, gT ∈ ℂ`. -/
theorem norm_mul_div_im_le (g gT : ℂ) : ‖g‖ * (gT / g).im ≤ ‖gT‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · calc ‖g‖ * (gT / g).im ≤ ‖g‖ * ‖gT / g‖ :=
          mul_le_mul_of_nonneg_left (im_le_norm _) (norm_nonneg g)
      _ = ‖g‖ * (‖gT‖ / ‖g‖) := by rw [norm_div]
      _ = ‖gT‖ := mul_div_cancel₀ ‖gT‖ (norm_ne_zero_iff.mpr hg)

/-- Sharp angular phase alignment: for `g ≠ 0`, `‖g‖ * (gT / g).im = ‖gT‖` holds if and only if
`(gT * conj g).re = 0` and `0 ≤ (gT * conj g).im`. -/
theorem norm_mul_div_im_eq_iff {g gT : ℂ} (hg : g ≠ 0) :
    ‖g‖ * (gT / g).im = ‖gT‖ ↔
      (gT * starRingEnd ℂ g).re = 0 ∧ 0 ≤ (gT * starRingEnd ℂ g).im := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [← mul_left_inj' hgn.ne', mul_right_comm, ← sq, norm_sq_mul_div_im hg, ← norm_conj g,
    ← norm_mul, im_eq_norm_iff]

/-- Counterexample showing that `(gT * conj g).re = 0` (`gT * conj g ∈ i ℝ`) alone does not imply
`‖g‖ * (gT / g).im = ‖gT‖` (`g = 1`, `gT = -I`). -/
theorem exists_re_mul_conj_eq_zero_and_norm_mul_div_im_ne :
    ∃ g gT : ℂ, g ≠ 0 ∧ (gT * starRingEnd ℂ g).re = 0 ∧ ‖g‖ * (gT / g).im ≠ ‖gT‖ :=
  ⟨1, -I, one_ne_zero, by simp, by norm_num⟩

/-- Under `g ≠ 0` and `‖gT‖ = k * ‖g‖`, `‖g‖ * (gT / g).im = ‖gT‖ ↔ gT = k • (I * g)`. -/
theorem norm_mul_div_im_eq_iff_eq_smul {g gT : ℂ} {k : ℝ} (hg : g ≠ 0)
    (hnorm : ‖gT‖ = k * ‖g‖) :
    ‖g‖ * (gT / g).im = ‖gT‖ ↔ gT = k • (I * g) := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  constructor
  · intro him
    have hk_im : (gT / g).im = k := by nlinarith [him, hnorm]
    have hk_norm : ‖gT / g‖ = k := by rw [norm_div, hnorm, mul_div_cancel_right₀ k hgn.ne']
    have hre : (gT / g).re = 0 := ((im_eq_norm_iff (gT / g)).mp (hk_im.trans hk_norm.symm)).1
    have hdiv : gT / g = (k : ℂ) * I := by apply Complex.ext <;> simp [hre, hk_im]
    calc gT = (gT / g) * g := (div_mul_cancel₀ gT hg).symm
      _ = ((k : ℂ) * I) * g := by rw [hdiv]
      _ = k • (I * g) := by rw [real_smul, mul_assoc]
  · intro hEq
    rw [hnorm, hEq, real_smul, ← mul_assoc, mul_div_cancel_right₀ _ hg]; simp [mul_comm]

/-- Joint norm and angular phase alignment characterization (`g ≠ 0`, `0 ≤ k`):
`‖gT‖ = k * ‖g‖ ∧ ‖g‖ * (gT / g).im = ‖gT‖ ↔ gT = k • (I * g)`. -/
theorem norm_eq_and_norm_mul_div_im_eq_iff {g gT : ℂ} {k : ℝ} (hg : g ≠ 0) (hk : 0 ≤ k) :
    ‖gT‖ = k * ‖g‖ ∧ ‖g‖ * (gT / g).im = ‖gT‖ ↔ gT = k • (I * g) := by
  refine ⟨fun ⟨hnorm, him⟩ ↦ (norm_mul_div_im_eq_iff_eq_smul hg hnorm).mp him, fun hEq ↦ ?_⟩
  have hnorm : ‖gT‖ = k * ‖g‖ := by
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, norm_mul, norm_I, one_mul]
  exact ⟨hnorm, (norm_mul_div_im_eq_iff_eq_smul hg hnorm).mpr hEq⟩

/-- Radial phase projection inequality: `(conj g * gN).re / ‖g‖ ≤ ‖gN‖` for all `g, gN ∈ ℂ`. -/
theorem re_conj_mul_div_norm_le (g gN : ℂ) : (starRingEnd ℂ g * gN).re / ‖g‖ ≤ ‖gN‖ := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [div_le_iff₀ (norm_pos_iff.mpr hg)]
    exact (re_le_norm _).trans (by rw [norm_mul, norm_conj, mul_comm])

/-- Sharp radial phase alignment: for `g ≠ 0`, `(conj g * gN).re / ‖g‖ = ‖gN‖` holds if and only
if `(conj g * gN).im = 0` and `0 ≤ (conj g * gN).re`. -/
theorem re_conj_mul_div_norm_eq_iff {g gN : ℂ} (hg : g ≠ 0) :
    (starRingEnd ℂ g * gN).re / ‖g‖ = ‖gN‖ ↔
      (starRingEnd ℂ g * gN).im = 0 ∧ 0 ≤ (starRingEnd ℂ g * gN).re := by
  rw [div_eq_iff (norm_ne_zero_iff.mpr hg), mul_comm ‖gN‖ ‖g‖, ← norm_conj g, ← norm_mul,
    re_eq_norm_iff]

/-- Under `g ≠ 0` and `‖gN‖ = m`, `(conj g * gN).re / ‖g‖ = ‖gN‖ ↔ gN = (m / ‖g‖ : ℝ) • g`. -/
theorem re_conj_mul_div_norm_eq_iff_eq_smul {g gN : ℂ} {m : ℝ} (hg : g ≠ 0)
    (hnorm : ‖gN‖ = m) :
    (starRingEnd ℂ g * gN).re / ‖g‖ = ‖gN‖ ↔ gN = (m / ‖g‖ : ℝ) • g := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  constructor
  · intro hre
    have hre_mul : (conj g * gN).re = m * ‖g‖ := by rwa [hnorm, div_eq_iff hgn.ne'] at hre
    have hdiv_re : (gN / g).re = m / ‖g‖ := by
      have hsq := norm_sq_mul_div_re hg gN
      rw [hre_mul] at hsq; rw [eq_div_iff hgn.ne']
      nlinarith [mul_div_cancel_right₀ m hgn.ne']
    have hdiv_norm : ‖gN / g‖ = m / ‖g‖ := by rw [norm_div, hnorm]
    have him : (gN / g).im = 0 := ((re_eq_norm_iff (gN / g)).mp (hdiv_re.trans hdiv_norm.symm)).1
    have hdiv : gN / g = ((m / ‖g‖ : ℝ) : ℂ) := by apply Complex.ext <;> simp [hdiv_re, him]
    calc gN = (gN / g) * g := (div_mul_cancel₀ gN hg).symm
      _ = ((m / ‖g‖ : ℝ) : ℂ) * g := by rw [hdiv]
      _ = (m / ‖g‖ : ℝ) • g := by rw [real_smul]
  · intro hEq
    rw [hnorm, hEq, real_smul, ← mul_assoc]
    have hcg : conj g * ((m / ‖g‖ : ℝ) : ℂ) * g = ((m / ‖g‖ : ℝ) : ℂ) * (conj g * g) := by ring
    rw [hcg, conj_mul', ← ofReal_pow, ← ofReal_mul, ofReal_re]; field_simp [hgn.ne']

/-- Joint norm and radial phase alignment characterization (`g ≠ 0`, `0 ≤ m`):
`‖gN‖ = m ∧ (conj g * gN).re / ‖g‖ = ‖gN‖ ↔ gN = (m / ‖g‖ : ℝ) • g`. -/
theorem norm_eq_and_re_conj_mul_div_norm_eq_iff {g gN : ℂ} {m : ℝ} (hg : g ≠ 0) (hm : 0 ≤ m) :
    ‖gN‖ = m ∧ (starRingEnd ℂ g * gN).re / ‖g‖ = ‖gN‖ ↔ gN = (m / ‖g‖ : ℝ) • g := by
  refine ⟨fun ⟨hnorm, hre⟩ ↦ (re_conj_mul_div_norm_eq_iff_eq_smul hg hnorm).mp hre, fun hEq ↦ ?_⟩
  have hnorm : ‖gN‖ = m := by
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm (norm_nonneg g)),
      div_mul_cancel₀ m (norm_ne_zero_iff.mpr hg)]
  exact ⟨hnorm, (re_conj_mul_div_norm_eq_iff_eq_smul hg hnorm).mpr hEq⟩

private lemma im_mul_conj_smul {g : ℂ} (hg : g ≠ 0) (c : ℝ) (w : ℂ) :
    (w * conj (c • g)).im = c * ‖g‖ * (‖g‖ * (w / g).im) := by
  have h := norm_sq_mul_div_im hg w
  rw [real_smul, map_mul, conj_ofReal]
  have him : (w * ((c : ℂ) * conj g)).im = c * (w * conj g).im := by
    simp only [mul_im, mul_re, ofReal_re, ofReal_im]; ring
  rw [him, ← h]; ring

private lemma im_smul_I_mul_mul_conj (k : ℝ) (g w : ℂ) :
    ((k • (I * g)) * conj w).im = k * (conj g * w).re := by
  simp only [real_smul, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]; ring

private lemma eq_zero_of_add_four_eq_zero {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a + b + c + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

end SubgradientAndPhaseAlignment

/-! ### 3. Elastic Sub-Gradient Inequality and Equality Characterization (`0 < c₁`) -/

section ElasticSubgradient

/-- The elastic weight `α(s) = j s / √(c₁ + j^2 s^2)` from Section 4.1(ii) (`0 < c₁`). -/
noncomputable def elasticAlpha (j : ℕ) (c₁ s : ℝ) : ℝ := (j : ℝ) * s / √(c₁ + (j : ℝ) ^ 2 * s ^ 2)

lemma elasticAlpha_def (j : ℕ) (c₁ s : ℝ) :
    elasticAlpha j c₁ s = (j : ℝ) * s / √(c₁ + (j : ℝ) ^ 2 * s ^ 2) := rfl

@[simp, grind =]
lemma elasticAlpha_apply (j : ℕ) (c₁ s : ℝ) :
    elasticAlpha j c₁ s = (j : ℝ) * s / √(c₁ + (j : ℝ) ^ 2 * s ^ 2) := rfl

/-- The elastic radial free-Lagrangian weight `γ(s) = 2 c₁ / √(j^2 s^2 + c₁)`. -/
noncomputable def elasticGamma (j : ℕ) (c₁ s : ℝ) : ℝ := 2 * c₁ / √((j : ℝ) ^ 2 * s ^ 2 + c₁)

lemma elasticGamma_def (j : ℕ) (c₁ s : ℝ) :
    elasticGamma j c₁ s = 2 * c₁ / √((j : ℝ) ^ 2 * s ^ 2 + c₁) := rfl

@[simp, grind =]
lemma elasticGamma_apply (j : ℕ) (c₁ s : ℝ) :
    elasticGamma j c₁ s = 2 * c₁ / √((j : ℝ) ^ 2 * s ^ 2 + c₁) := rfl

/-- The elastic radial density `δ(t) = -c₁ / t^2`. -/
noncomputable def elasticDelta (c₁ t : ℝ) : ℝ := -c₁ / t ^ 2

lemma elasticDelta_def (c₁ t : ℝ) : elasticDelta c₁ t = -c₁ / t ^ 2 := rfl

@[simp, grind =]
lemma elasticDelta_apply (c₁ t : ℝ) : elasticDelta c₁ t = -c₁ / t ^ 2 := rfl

/-- Nonnegativity of `elasticAlpha j c₁ s` for `0 ≤ s`. -/
theorem elasticAlpha_nonneg {c₁ s : ℝ} (j : ℕ) (hs : 0 ≤ s) : 0 ≤ elasticAlpha j c₁ s := by
  rw [elasticAlpha_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) hs) (Real.sqrt_nonneg _)

/-- Strict positivity of `elasticAlpha j c₁ s` for `0 < j`, `0 < c₁`, and `0 < s`. -/
theorem elasticAlpha_pos {j : ℕ} {c₁ s : ℝ} (hj : 0 < j) (hc₁ : 0 < c₁) (hs : 0 < s) :
    0 < elasticAlpha j c₁ s := by
  have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [elasticAlpha_def]
  exact div_pos (mul_pos hjr hs) (Real.sqrt_pos.mpr (by positivity))

/-- Exact identity `1 - elasticAlpha j c₁ s ^ 2 = c₁ / (j^2 s^2 + c₁)` for `0 < c₁`. -/
theorem one_sub_elasticAlpha_sq {c₁ : ℝ} (j : ℕ) (hc₁ : 0 < c₁) (s : ℝ) :
    1 - elasticAlpha j c₁ s ^ 2 = c₁ / ((j : ℝ) ^ 2 * s ^ 2 + c₁) := by
  have hden : 0 < c₁ + (j : ℝ) ^ 2 * s ^ 2 := by positivity
  rw [elasticAlpha_def, div_pow, Real.sq_sqrt hden.le]
  field_simp [hden.ne', (by linarith : (j : ℝ) ^ 2 * s ^ 2 + c₁ ≠ 0)]; ring

/-- Strict upper bound `elasticAlpha j c₁ s < 1` for `0 < c₁`. -/
theorem elasticAlpha_lt_one {c₁ : ℝ} (j : ℕ) (hc₁ : 0 < c₁) (s : ℝ) :
    elasticAlpha j c₁ s < 1 := by
  have h1 : 0 < 1 - elasticAlpha j c₁ s ^ 2 := by rw [one_sub_elasticAlpha_sq j hc₁ s]; positivity
  nlinarith [sq_nonneg (elasticAlpha j c₁ s - 1)]

/-- Identity `2 (1 - α^2) (√(j^2 s^2 + c₁) / t) = elasticGamma j c₁ s / t` for `0 < c₁`. -/
theorem two_mul_one_sub_elasticAlpha_sq_mul_eq_elasticGamma_div {c₁ : ℝ} (j : ℕ) (hc₁ : 0 < c₁)
    (s t : ℝ) :
    2 * (1 - elasticAlpha j c₁ s ^ 2) * (√((j : ℝ) ^ 2 * s ^ 2 + c₁) / t) =
      elasticGamma j c₁ s / t := by
  have hden : 0 < (j : ℝ) ^ 2 * s ^ 2 + c₁ := by positivity
  have h1 : 1 - elasticAlpha j c₁ s ^ 2 = c₁ / √((j : ℝ) ^ 2 * s ^ 2 + c₁) ^ 2 := by
    rw [one_sub_elasticAlpha_sq j hc₁ s, Real.sq_sqrt hden.le]
  rw [h1, elasticGamma_def]; field_simp [(Real.sqrt_pos.mpr hden).ne']

/-- Coefficient identity `2 t (1 - α^2) (√(j^2 s^2 + c₁) / t) = elasticGamma j c₁ s`
(`0 < c₁`, `t ≠ 0`). -/
theorem two_mul_mul_one_sub_elasticAlpha_sq_mul_eq_elasticGamma {c₁ t : ℝ} (j : ℕ) (hc₁ : 0 < c₁)
    (ht : t ≠ 0) (s : ℝ) :
    2 * t * (1 - elasticAlpha j c₁ s ^ 2) * (√((j : ℝ) ^ 2 * s ^ 2 + c₁) / t) =
      elasticGamma j c₁ s := by
  have h := two_mul_one_sub_elasticAlpha_sq_mul_eq_elasticGamma_div j hc₁ s t
  calc 2 * t * (1 - elasticAlpha j c₁ s ^ 2) * (√((j : ℝ) ^ 2 * s ^ 2 + c₁) / t)
      = t * (2 * (1 - elasticAlpha j c₁ s ^ 2) * (√((j : ℝ) ^ 2 * s ^ 2 + c₁) / t)) := by ring
    _ = t * (elasticGamma j c₁ s / t) := by rw [h]
    _ = elasticGamma j c₁ s := mul_div_cancel₀ _ ht

/-- Coefficient identity `-(1 - α^2) (√(j^2 s^2 + c₁) / t)^2 = elasticDelta c₁ t` (`0 < c₁`). -/
theorem neg_one_sub_elasticAlpha_sq_mul_sq_eq_elasticDelta {c₁ : ℝ} (j : ℕ) (hc₁ : 0 < c₁)
    (s t : ℝ) :
    -(1 - elasticAlpha j c₁ s ^ 2) * (√((j : ℝ) ^ 2 * s ^ 2 + c₁) / t) ^ 2 =
      elasticDelta c₁ t := by
  have hden : 0 < (j : ℝ) ^ 2 * s ^ 2 + c₁ := by positivity
  rw [one_sub_elasticAlpha_sq j hc₁ s, elasticDelta_def, div_pow, Real.sq_sqrt hden.le]
  field_simp [hden.ne']

private lemma elastic_subgradient_diff_eq {c₁ t : ℝ} (j : ℕ) (hc₁ : 0 < c₁)
    {u : ℂ} (hu : ‖u‖ = 1) (g : ℂ) (L : ℂ →L[ℝ] ℂ) :
    hilbertSchmidtNormSq L -
        (elasticGamma j c₁ ‖g‖ * ((conj g * L u).re / ‖g‖ / t) +
          2 * elasticAlpha j c₁ ‖g‖ * L.det + elasticDelta c₁ t) =
      (elasticAlpha j c₁ ‖g‖ * ‖L u‖ - ‖L (I * u)‖) ^ 2 +
        (1 - elasticAlpha j c₁ ‖g‖ ^ 2) * (‖L u‖ - √((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / t) ^ 2 +
        2 * (1 - elasticAlpha j c₁ ‖g‖ ^ 2) * (√((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / t) *
          (‖L u‖ - (conj g * L u).re / ‖g‖) +
        2 * elasticAlpha j c₁ ‖g‖ * (‖L (I * u)‖ * ‖L u‖ - L.det) := by
  have hγ := two_mul_one_sub_elasticAlpha_sq_mul_eq_elasticGamma_div j hc₁ ‖g‖ t
  have hδ := neg_one_sub_elasticAlpha_sq_mul_sq_eq_elasticDelta j hc₁ ‖g‖ t
  have hγ' : elasticGamma j c₁ ‖g‖ * ((conj g * L u).re / ‖g‖ / t) =
      (elasticGamma j c₁ ‖g‖ / t) * ((conj g * L u).re / ‖g‖) := by ring
  rw [hilbertSchmidtNormSq_eq_polar hu, hγ', ← hγ, ← hδ]; ring

/-- Elastic pointwise sub-gradient lower bound (`0 < j`, `0 < c₁`, `0 < t`, `‖u‖ = 1`, `g ≠ 0`). -/
theorem elastic_subgradient_le_hilbertSchmidtNormSq {j : ℕ} {c₁ t : ℝ} {u g : ℂ}
    (hj : 0 < j) (hc₁ : 0 < c₁) (ht : 0 < t) (hu : ‖u‖ = 1) (hg : g ≠ 0) (L : ℂ →L[ℝ] ℂ) :
    elasticGamma j c₁ ‖g‖ * ((starRingEnd ℂ g * L u).re / ‖g‖ / t) +
        2 * elasticAlpha j c₁ ‖g‖ * L.det + elasticDelta c₁ t ≤
      hilbertSchmidtNormSq L := by
  rw [← sub_nonneg, elastic_subgradient_diff_eq j hc₁ hu g L]
  have hα : 0 < elasticAlpha j c₁ ‖g‖ := elasticAlpha_pos hj hc₁ (norm_pos_iff.mpr hg)
  have h1α : 0 < 1 - elasticAlpha j c₁ ‖g‖ ^ 2 := by
    rw [one_sub_elasticAlpha_sq j hc₁ ‖g‖]; positivity
  have hA : 0 < √((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / t := div_pos (Real.sqrt_pos.mpr (by positivity)) ht
  have hmod : 0 ≤ ‖L u‖ - (conj g * L u).re / ‖g‖ :=
    sub_nonneg.mpr (re_conj_mul_div_norm_le g (L u))
  have hdet : 0 ≤ ‖L (I * u)‖ * ‖L u‖ - L.det := sub_nonneg.mpr (det_le_norm_mul_norm_polar hu)
  positivity

private lemma elasticAlpha_mul_sqrt_div {c₁ : ℝ} (j : ℕ) (hc₁ : 0 < c₁) (s t : ℝ) :
    elasticAlpha j c₁ s * (√((j : ℝ) ^ 2 * s ^ 2 + c₁) / t) = (j : ℝ) / t * s := by
  have hden : 0 < c₁ + (j : ℝ) ^ 2 * s ^ 2 := by positivity
  rw [elasticAlpha_def, add_comm ((j : ℝ) ^ 2 * s ^ 2) c₁]
  field_simp [(Real.sqrt_pos.mpr hden).ne']

/-- Unified equality characterization for the elastic pointwise sub-gradient bound (`0 < c₁`):
equality holds iff `L u = (√(j^2 ‖g‖^2 + c₁) / (t ‖g‖)) • g` and `L (I * u) = (j / t) • (I * g)`. -/
theorem elastic_subgradient_eq_hilbertSchmidtNormSq_iff {j : ℕ} {c₁ t : ℝ} {u g : ℂ}
    {L : ℂ →L[ℝ] ℂ} (hj : 0 < j) (hc₁ : 0 < c₁) (ht : 0 < t) (hu : ‖u‖ = 1) (hg : g ≠ 0) :
    hilbertSchmidtNormSq L =
        elasticGamma j c₁ ‖g‖ * ((starRingEnd ℂ g * L u).re / ‖g‖ / t) +
          2 * elasticAlpha j c₁ ‖g‖ * L.det + elasticDelta c₁ t ↔
      L u = (√((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / (t * ‖g‖) : ℝ) • g ∧
        L (I * u) = ((j : ℝ) / t : ℝ) • (I * g) := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hα : 0 < elasticAlpha j c₁ ‖g‖ := elasticAlpha_pos hj hc₁ hgn
  have h1α : 0 < 1 - elasticAlpha j c₁ ‖g‖ ^ 2 := by
    rw [one_sub_elasticAlpha_sq j hc₁ ‖g‖]; positivity
  let A : ℝ := √((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / t
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (by positivity)) ht
  have hAdiv : A / ‖g‖ = √((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / (t * ‖g‖) := div_div _ _ _
  rw [← sub_eq_zero, elastic_subgradient_diff_eq j hc₁ hu g L]
  constructor
  · intro hsum
    obtain ⟨h1, h2, h3, h4⟩ := eq_zero_of_add_four_eq_zero (sq_nonneg _)
      (mul_nonneg h1α.le (sq_nonneg _))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (re_conj_mul_div_norm_le g (L u))))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (det_le_norm_mul_norm_polar hu))) hsum
    have hnorm_N : ‖L u‖ = A :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left h1α.ne'))
    have hre_N : (conj g * L u).re / ‖g‖ = ‖L u‖ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by positivity))).symm
    have hLu : L u = (√((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / (t * ‖g‖) : ℝ) • g := by
      rw [← hAdiv]; exact (re_conj_mul_div_norm_eq_iff_eq_smul hg hnorm_N).mp hre_N
    have hnorm_T : ‖L (I * u)‖ = (j : ℝ) / t * ‖g‖ := by
      rw [← sub_eq_zero.mp (sq_eq_zero_iff.mp h1), hnorm_N]
      exact elasticAlpha_mul_sqrt_div j hc₁ ‖g‖ t
    have hdet_eq : L.det = ‖L (I * u)‖ * A := by
      rw [← sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by positivity)), hnorm_N]
    have him_T : ‖g‖ * (L (I * u) / g).im = ‖L (I * u)‖ := by
      rw [det_eq_im_polar hu, hLu, ← hAdiv, im_mul_conj_smul hg, div_mul_cancel₀ A hgn.ne']
        at hdet_eq
      nlinarith
    exact ⟨hLu, (norm_mul_div_im_eq_iff_eq_smul hg hnorm_T).mp him_T⟩
  · rintro ⟨hLu, hLT⟩
    rw [← hAdiv] at hLu
    obtain ⟨hnorm_N, hre_N⟩ := (norm_eq_and_re_conj_mul_div_norm_eq_iff hg hA.le).mpr hLu
    have hk0 : 0 ≤ (j : ℝ) / t := div_nonneg (Nat.cast_nonneg j) ht.le
    have hnorm_T : ‖L (I * u)‖ = (j : ℝ) / t * ‖g‖ :=
      ((norm_eq_and_norm_mul_div_im_eq_iff hg hk0).mpr hLT).1
    have h1 : elasticAlpha j c₁ ‖g‖ * ‖L u‖ - ‖L (I * u)‖ = 0 := by
      rw [hnorm_N, hnorm_T, elasticAlpha_mul_sqrt_div j hc₁ ‖g‖ t, sub_self]
    have hdet_eq : ‖L (I * u)‖ * ‖L u‖ - L.det = 0 := by
      rw [hnorm_T, det_eq_im_polar hu, hLT, im_smul_I_mul_mul_conj,
        (div_eq_iff hgn.ne').mp hre_N]; ring
    change (elasticAlpha j c₁ ‖g‖ * ‖L u‖ - ‖L (I * u)‖) ^ 2 +
        (1 - elasticAlpha j c₁ ‖g‖ ^ 2) * (‖L u‖ - A) ^ 2 +
        2 * (1 - elasticAlpha j c₁ ‖g‖ ^ 2) * A * (‖L u‖ - (conj g * L u).re / ‖g‖) +
        2 * elasticAlpha j c₁ ‖g‖ * (‖L (I * u)‖ * ‖L u‖ - L.det) = 0
    rw [h1, hdet_eq, hre_N, hnorm_N]; ring

end ElasticSubgradient

/-! ### 4. Non-Elastic and Sub-Nitsche Sub-Gradient Inequality (`-j^2 ≤ c₁ < 0`) -/

section NonelasticSubgradient

/-- The non-elastic weight `β(s) = √(j^2 s^2 + c₁) / (j s)` from Sections 4.1(iii) and 4.2. -/
noncomputable def nonelasticBeta (j : ℕ) (c₁ s : ℝ) : ℝ :=
  √((j : ℝ) ^ 2 * s ^ 2 + c₁) / ((j : ℝ) * s)

lemma nonelasticBeta_def (j : ℕ) (c₁ s : ℝ) :
    nonelasticBeta j c₁ s = √((j : ℝ) ^ 2 * s ^ 2 + c₁) / ((j : ℝ) * s) := rfl

@[simp, grind =]
lemma nonelasticBeta_apply (j : ℕ) (c₁ s : ℝ) :
    nonelasticBeta j c₁ s = √((j : ℝ) ^ 2 * s ^ 2 + c₁) / ((j : ℝ) * s) := rfl

/-- The non-elastic angular free-Lagrangian weight `ν(t) = -2 c₁ / (j t)`. -/
noncomputable def nonelasticNu (j : ℕ) (c₁ t : ℝ) : ℝ := -2 * c₁ / ((j : ℝ) * t)

lemma nonelasticNu_def (j : ℕ) (c₁ t : ℝ) : nonelasticNu j c₁ t = -2 * c₁ / ((j : ℝ) * t) := rfl

@[simp, grind =]
lemma nonelasticNu_apply (j : ℕ) (c₁ t : ℝ) : nonelasticNu j c₁ t = -2 * c₁ / ((j : ℝ) * t) := rfl

/-- The non-elastic radial density `μ(t) = c₁ / t^2`. -/
noncomputable def nonelasticMu (c₁ t : ℝ) : ℝ := c₁ / t ^ 2

lemma nonelasticMu_def (c₁ t : ℝ) : nonelasticMu c₁ t = c₁ / t ^ 2 := rfl

@[simp, grind =]
lemma nonelasticMu_apply (c₁ t : ℝ) : nonelasticMu c₁ t = c₁ / t ^ 2 := rfl

/-- Nonnegativity of `nonelasticBeta j c₁ s` for `0 ≤ s`. -/
theorem nonelasticBeta_nonneg {c₁ s : ℝ} (j : ℕ) (hs : 0 ≤ s) : 0 ≤ nonelasticBeta j c₁ s := by
  rw [nonelasticBeta_def]
  exact div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg j) hs)

private lemma rad_nonneg_of_ge_neg_sq {c₁ s : ℝ} (j : ℕ) (hc₁ : -(j : ℝ) ^ 2 ≤ c₁)
    (hs : 1 ≤ s) : 0 ≤ (j : ℝ) ^ 2 * s ^ 2 + c₁ := by
  nlinarith [sq_nonneg (j : ℝ), (by nlinarith : 1 ≤ s ^ 2)]

/-- Exact identity `1 - nonelasticBeta j c₁ s ^ 2 = -c₁ / (j^2 s^2)` (`0 < j`, `-j^2 ≤ c₁`,
`1 ≤ s`). -/
theorem one_sub_nonelasticBeta_sq {j : ℕ} {c₁ s : ℝ} (hj : 0 < j) (hc₁ : -(j : ℝ) ^ 2 ≤ c₁)
    (hs : 1 ≤ s) :
    1 - nonelasticBeta j c₁ s ^ 2 = -c₁ / ((j : ℝ) ^ 2 * s ^ 2) := by
  have hjr : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hs0 : s ≠ 0 := by linarith
  rw [nonelasticBeta_def, div_pow, Real.sq_sqrt (rad_nonneg_of_ge_neg_sq j hc₁ hs)]
  field_simp [hjr, hs0]; ring

/-- Strict upper bound `nonelasticBeta j c₁ s < 1` (`0 < j`, `-j^2 ≤ c₁ < 0`, `1 ≤ s`). -/
theorem nonelasticBeta_lt_one {j : ℕ} {c₁ s : ℝ} (hj : 0 < j) (hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁)
    (hc₁_hi : c₁ < 0) (hs : 1 ≤ s) :
    nonelasticBeta j c₁ s < 1 := by
  have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hs0 : 0 < s := by linarith
  have h1 : 0 < 1 - nonelasticBeta j c₁ s ^ 2 := by
    rw [one_sub_nonelasticBeta_sq hj hc₁_lo hs]
    exact div_pos (neg_pos.mpr hc₁_hi) (by positivity)
  nlinarith [sq_nonneg (nonelasticBeta j c₁ s - 1)]

/-- Coefficient identity `-(1 - β^2) (j s / t)^2 = nonelasticMu c₁ t` (`0 < j`, `-j^2 ≤ c₁`,
`1 ≤ s`). -/
theorem neg_one_sub_nonelasticBeta_sq_mul_sq_eq_nonelasticMu {j : ℕ} {c₁ s : ℝ} (hj : 0 < j)
    (hc₁ : -(j : ℝ) ^ 2 ≤ c₁) (hs : 1 ≤ s) (t : ℝ) :
    -(1 - nonelasticBeta j c₁ s ^ 2) * ((j : ℝ) * s / t) ^ 2 = nonelasticMu c₁ t := by
  have hjr : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hs0 : s ≠ 0 := by linarith
  rw [one_sub_nonelasticBeta_sq hj hc₁ hs, nonelasticMu_def, div_pow]; field_simp [hjr, hs0]

/-- Coefficient identity `2 s (1 - β^2) (j s / t) = nonelasticNu j c₁ t` (`0 < j`, `-j^2 ≤ c₁`,
`1 ≤ s`). -/
theorem two_mul_mul_one_sub_nonelasticBeta_sq_mul_eq_nonelasticNu {j : ℕ} {c₁ s : ℝ} (hj : 0 < j)
    (hc₁ : -(j : ℝ) ^ 2 ≤ c₁) (hs : 1 ≤ s) (t : ℝ) :
    2 * s * (1 - nonelasticBeta j c₁ s ^ 2) * ((j : ℝ) * s / t) = nonelasticNu j c₁ t := by
  have hjr : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hs0 : s ≠ 0 := by linarith
  rw [one_sub_nonelasticBeta_sq hj hc₁ hs, nonelasticNu_def]; field_simp [hjr, hs0]

private lemma nonelastic_subgradient_diff_eq {j : ℕ} {c₁ t : ℝ} (hj : 0 < j)
    (hc₁ : -(j : ℝ) ^ 2 ≤ c₁) {u g : ℂ} (hu : ‖u‖ = 1) (hg : 1 ≤ ‖g‖) (L : ℂ →L[ℝ] ℂ) :
    hilbertSchmidtNormSq L -
        (nonelasticNu j c₁ t * (L (I * u) / g).im +
          2 * nonelasticBeta j c₁ ‖g‖ * L.det + nonelasticMu c₁ t) =
      (‖L u‖ - nonelasticBeta j c₁ ‖g‖ * ‖L (I * u)‖) ^ 2 +
        (1 - nonelasticBeta j c₁ ‖g‖ ^ 2) * (‖L (I * u)‖ - (j : ℝ) * ‖g‖ / t) ^ 2 +
        2 * (1 - nonelasticBeta j c₁ ‖g‖ ^ 2) * ((j : ℝ) * ‖g‖ / t) *
          (‖L (I * u)‖ - ‖g‖ * (L (I * u) / g).im) +
        2 * nonelasticBeta j c₁ ‖g‖ * (‖L (I * u)‖ * ‖L u‖ - L.det) := by
  have hν := two_mul_mul_one_sub_nonelasticBeta_sq_mul_eq_nonelasticNu hj hc₁ hg t
  have hμ := neg_one_sub_nonelasticBeta_sq_mul_sq_eq_nonelasticMu hj hc₁ hg t
  rw [hilbertSchmidtNormSq_eq_polar hu, ← hν, ← hμ]; ring

/-- Non-elastic and sub-Nitsche pointwise sub-gradient lower bound (`0 < j`, `-j^2 ≤ c₁ < 0`,
`0 < t`, `‖u‖ = 1`, `1 ≤ ‖g‖`). -/
theorem nonelastic_subgradient_le_hilbertSchmidtNormSq {j : ℕ} {c₁ t : ℝ} {u g : ℂ}
    (hj : 0 < j) (hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁) (hc₁_hi : c₁ < 0) (ht : 0 < t)
    (hu : ‖u‖ = 1) (hg : 1 ≤ ‖g‖) (L : ℂ →L[ℝ] ℂ) :
    nonelasticNu j c₁ t * (L (I * u) / g).im +
        2 * nonelasticBeta j c₁ ‖g‖ * L.det + nonelasticMu c₁ t ≤
      hilbertSchmidtNormSq L := by
  rw [← sub_nonneg, nonelastic_subgradient_diff_eq hj hc₁_lo hu hg L]
  have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hgn : 0 < ‖g‖ := by linarith
  have h1β : 0 < 1 - nonelasticBeta j c₁ ‖g‖ ^ 2 := by
    rw [one_sub_nonelasticBeta_sq hj hc₁_lo hg]
    exact div_pos (neg_pos.mpr hc₁_hi) (by positivity)
  have hβ : 0 ≤ nonelasticBeta j c₁ ‖g‖ := nonelasticBeta_nonneg j hgn.le
  have hB : 0 < (j : ℝ) * ‖g‖ / t := div_pos (mul_pos hjr hgn) ht
  have him : 0 ≤ ‖L (I * u)‖ - ‖g‖ * (L (I * u) / g).im :=
    sub_nonneg.mpr (norm_mul_div_im_le g (L (I * u)))
  have hdet : 0 ≤ ‖L (I * u)‖ * ‖L u‖ - L.det := sub_nonneg.mpr (det_le_norm_mul_norm_polar hu)
  positivity

private lemma nonelasticBeta_mul_div {j : ℕ} {s : ℝ} (hj : 0 < j) (hs : 0 < s) (c₁ t : ℝ) :
    nonelasticBeta j c₁ s * ((j : ℝ) * s / t) = √((j : ℝ) ^ 2 * s ^ 2 + c₁) / t := by
  rw [nonelasticBeta_def]; field_simp [(Nat.cast_pos.mpr hj).ne', hs.ne']

/-- Unified equality characterization for the non-elastic and sub-Nitsche pointwise sub-gradient
bound (`-j^2 ≤ c₁ < 0`, `1 ≤ ‖g‖`), uniformly covering both `√(j^2 ‖g‖^2 + c₁) > 0` and
`√(j^2 ‖g‖^2 + c₁) = 0`. -/
theorem nonelastic_subgradient_eq_hilbertSchmidtNormSq_iff {j : ℕ} {c₁ t : ℝ} {u g : ℂ}
    {L : ℂ →L[ℝ] ℂ} (hj : 0 < j) (hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁) (hc₁_hi : c₁ < 0) (ht : 0 < t)
    (hu : ‖u‖ = 1) (hg : 1 ≤ ‖g‖) :
    hilbertSchmidtNormSq L =
        nonelasticNu j c₁ t * (L (I * u) / g).im +
          2 * nonelasticBeta j c₁ ‖g‖ * L.det + nonelasticMu c₁ t ↔
      L u = (√((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / (t * ‖g‖) : ℝ) • g ∧
        L (I * u) = ((j : ℝ) / t : ℝ) • (I * g) := by
  have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hgn : 0 < ‖g‖ := by linarith
  have hg0 : g ≠ 0 := norm_ne_zero_iff.mp hgn.ne'
  have h1β : 0 < 1 - nonelasticBeta j c₁ ‖g‖ ^ 2 := by
    rw [one_sub_nonelasticBeta_sq hj hc₁_lo hg]
    exact div_pos (neg_pos.mpr hc₁_hi) (by positivity)
  have hβ : 0 ≤ nonelasticBeta j c₁ ‖g‖ := nonelasticBeta_nonneg j hgn.le
  have hB : 0 < (j : ℝ) * ‖g‖ / t := div_pos (mul_pos hjr hgn) ht
  let M : ℝ := √((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / t
  have hM0 : 0 ≤ M := div_nonneg (Real.sqrt_nonneg _) ht.le
  have hMdiv : M / ‖g‖ = √((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / (t * ‖g‖) := div_div _ _ _
  rw [← sub_eq_zero, nonelastic_subgradient_diff_eq hj hc₁_lo hu hg L]
  constructor
  · intro hsum
    obtain ⟨h1, h2, h3, h4⟩ := eq_zero_of_add_four_eq_zero (sq_nonneg _)
      (mul_nonneg h1β.le (sq_nonneg _))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (norm_mul_div_im_le g (L (I * u)))))
      (mul_nonneg (by positivity) (sub_nonneg.mpr (det_le_norm_mul_norm_polar hu))) hsum
    have hnorm_T_B : ‖L (I * u)‖ = (j : ℝ) * ‖g‖ / t :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left h1β.ne'))
    have hnorm_T : ‖L (I * u)‖ = (j : ℝ) / t * ‖g‖ := by rw [hnorm_T_B]; ring
    have him_T : ‖g‖ * (L (I * u) / g).im = ‖L (I * u)‖ :=
      (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by positivity))).symm
    have hLT : L (I * u) = ((j : ℝ) / t : ℝ) • (I * g) :=
      (norm_mul_div_im_eq_iff_eq_smul hg0 hnorm_T).mp him_T
    have hnorm_N : ‖L u‖ = M := by
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h1), hnorm_T_B]
      exact nonelasticBeta_mul_div hj hgn c₁ t
    have hLu : L u = (√((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁) / (t * ‖g‖) : ℝ) • g := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg ((j : ℝ) ^ 2 * ‖g‖ ^ 2 + c₁)) with hsq0 | hsq_pos
      · have hM_zero : M = 0 := by simp [M, ← hsq0]
        rw [norm_eq_zero.mp (hnorm_N.trans hM_zero), ← hsq0, zero_div, zero_smul]
      · have hβ_pos : 0 < nonelasticBeta j c₁ ‖g‖ := by
          rw [nonelasticBeta_def]; exact div_pos hsq_pos (mul_pos hjr hgn)
        have hdet_eq : L.det = ‖L (I * u)‖ * ‖L u‖ :=
          (sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by positivity))).symm
        rw [hnorm_T, det_eq_im_polar hu, hLT, im_smul_I_mul_mul_conj] at hdet_eq
        have hjt : 0 < (j : ℝ) / t := div_pos hjr ht
        have hre_mul : (conj g * L u).re = ‖g‖ * ‖L u‖ := by nlinarith
        have hre_N : (conj g * L u).re / ‖g‖ = ‖L u‖ := by
          rw [hre_mul, mul_div_cancel_left₀ _ hgn.ne']
        rw [← hMdiv]; exact (re_conj_mul_div_norm_eq_iff_eq_smul hg0 hnorm_N).mp hre_N
    exact ⟨hLu, hLT⟩
  · rintro ⟨hLu, hLT⟩
    rw [← hMdiv] at hLu
    obtain ⟨hnorm_N, hre_N⟩ := (norm_eq_and_re_conj_mul_div_norm_eq_iff hg0 hM0).mpr hLu
    have hk0 : 0 ≤ (j : ℝ) / t := div_nonneg hjr.le ht.le
    obtain ⟨hnorm_T, him_T⟩ := (norm_eq_and_norm_mul_div_im_eq_iff hg0 hk0).mpr hLT
    have hnorm_T_B : ‖L (I * u)‖ = (j : ℝ) * ‖g‖ / t := by rw [hnorm_T]; ring
    have h1 : ‖L u‖ - nonelasticBeta j c₁ ‖g‖ * ‖L (I * u)‖ = 0 := by
      rw [hnorm_N, hnorm_T_B, nonelasticBeta_mul_div hj hgn c₁ t, sub_self]
    have hdet_eq : ‖L (I * u)‖ * ‖L u‖ - L.det = 0 := by
      rw [hnorm_T, det_eq_im_polar hu, hLT, im_smul_I_mul_mul_conj,
        (div_eq_iff hgn.ne').mp hre_N]; ring
    rw [h1, hdet_eq, him_T, hnorm_T_B]; ring

end NonelasticSubgradient

end Papers.arxiv_2405_08902
