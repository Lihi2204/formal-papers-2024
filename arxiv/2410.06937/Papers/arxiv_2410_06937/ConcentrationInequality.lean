/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Houdré, "A covariance
   representation and an elementary proof of the Gaussian concentration inequality",
   arXiv:2410.06937, https://arxiv.org/abs/2410.06937. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.Covariance.TailPrefactor
public import Papers.arxiv_2410_06937.CovarianceRepresentation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.MGFAnalytic
import PaperLib.Probability.LogSobolev.Gaussian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Elementary Proof of the Gaussian Concentration Inequality and Spectral / Maximum Refinements

This module formalizes the main Gaussian concentration inequality, every intermediate step of its
elementary covariance-representation proof, and the spectral, coordinate-maximum, and
Bobkov–Götze–Houdré prefactor refinements from Christian Houdré, *A Covariance Representation and an
Elementary Proof of the Gaussian Concentration Inequality* (`arXiv:2410.06937v1`):

1. **Covariance-weighted gradient supremum (`eq2`)**:
   `covGradWeightedNormSq S f := ⨆ x, ⟪gradient f x, S.toEuclideanLin (gradient f x)⟫_ℝ`, shown
   equal to `covGradSupSq S f = ⨆ x, ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2` for
   `S.PosSemidef`.
2. **Proof steps of the concentration inequality (`eq3`–`eq7`)**:
   - Tilted exponential covariance bound (`eq3`): for centered Lipschitz `f` (`E[f(X)] = 0`) and
     `t ≥ 0`, `E[f(X) exp(t f(X))] ≤ t * ‖Σ^{1/2} ∇f‖_∞^2 * E[exp(t f(X))]`.
   - MGF differential inequality (`eq4`): setting `h(t) = E[exp(t f(X))]` when `E[f(X)] = 0`,
     `h'(t) ≤ t * ‖Σ^{1/2} ∇f‖_∞^2 * h(t)` for all `t > 0`.
   - Centered sub-Gaussian MGF bound (`eq5`):
     `E[exp(t (f(X) - E[f(X)]))] ≤ exp(t^2 * ‖Σ^{1/2} ∇f‖_∞^2 / 2)` for all `t ∈ ℝ`.
   - Bienaymé–Chebyshev / Chernoff infimum (`eq6`):
     `P(f(X) - E[f(X)] ≥ x) ≤ inf_{t > 0} exp(-t x) E[exp(t (f(X) - E[f(X)]))] ≤ exp(-x^2 / (2 V))`.
   - Symmetric truncation approximation (`eq7`): Lipschitz contraction, covariance-weighted gradient
     seminorm non-increase, and `L¹` expectation convergence `E[f_n(X)] → E[f(X)]`.
3. **Main Gaussian concentration inequality (`eq1`)**: for `X ~ N(μ, Σ)` with `S.PosSemidef`, any
   Lipschitz `f : EuclideanSpace ℝ ι → ℝ` with `0 < covGradWeightedNormSq S f`, and all `x > 0`,
   `P(f(X) - E[f(X)] ≥ x) ≤ exp(-x^2 / (2 * covGradWeightedNormSq S f))`, together with the
   random-variable formulation, two-sided tail bound, and degenerate constancy when
   `covGradWeightedNormSq S f = 0`.
4. **Weak spectral second moment, coordinate maximum, and prefactor refinements (`eq8`–`eq13`,
   `eq23`)**:
   - Spectral bound (`eq8`–`eq9`): `covGradWeightedNormSq S f ≤ λ^* * ⨆ x, ‖gradient f x‖ ^ 2`
     where `λ^* = sup_{‖u‖ = 1} ⟪S u, u⟫_ℝ = sup_{‖u‖ = 1} E[|⟪X - μ, u⟫_ℝ|^2]`.
   - Coordinate maximum `coordMax x = max_i x_i` (`eq10`–`eq12`): disjoint supports of partial
     derivatives, `covGradWeightedNormSq S coordMax = max_i S_{i,i} = max_i Var(X_i)`, and
     strong-second-moment concentration.
   - Bobkov–Götze–Houdré `1 / x`-prefactor tail bounds (`eq13`, `eq23`).

## Main declarations

* `Papers.arxiv_2410_06937.covGradWeightedNormSq`,
  `Papers.arxiv_2410_06937.covGradWeightedNormSq_eq_covGradSupSq`
* `Papers.arxiv_2410_06937.tilted_exp_covariance_bound`,
  `Papers.arxiv_2410_06937.mgf_deriv_differential_ineq`,
  `Papers.arxiv_2410_06937.centered_mgf_subgaussian_bound`,
  `Papers.arxiv_2410_06937.chernoff_infimum_gaussian_tail`,
  `Papers.arxiv_2410_06937.truncation_contraction`,
  `Papers.arxiv_2410_06937.truncation_covGradWeightedNormSq_le`,
  `Papers.arxiv_2410_06937.truncation_tendsto_integral`
* `Papers.arxiv_2410_06937.gaussian_concentration_inequality`,
  `Papers.arxiv_2410_06937.gaussian_concentration_inequality_random_variable`,
  `Papers.arxiv_2410_06937.gaussian_concentration_two_sided`,
  `Papers.arxiv_2410_06937.gaussian_concentration_degenerate`
* `Papers.arxiv_2410_06937.weakSecondMoment`,
  `Papers.arxiv_2410_06937.weakSecondMoment_eq_iSup_integral_centered_sq`,
  `Papers.arxiv_2410_06937.covGradWeightedNormSq_le_weakSecondMoment_mul`,
  `Papers.arxiv_2410_06937.gaussian_concentration_spectral`
* `Papers.arxiv_2410_06937.strongSecondMoment`,
  `Papers.arxiv_2410_06937.strongSecondMoment_eq_sup_variance`,
  `Papers.arxiv_2410_06937.sum_partial_coordMax_eq_one_of_unique_max`,
  `Papers.arxiv_2410_06937.covGradWeightedNormSq_coordMax_eq_strongSecondMoment`,
  `Papers.arxiv_2410_06937.gaussian_concentration_coordMax`
* `Papers.arxiv_2410_06937.gaussian_concentration_bobkov_gotze_houdre`

## Source correspondence

* `main.tex` (`arXiv:2410.06937v1`):
  - Eqs. (1), (2) (`eq1`, `eq2`): `covGradWeightedNormSq`,
    `covGradWeightedNormSq_eq_covGradSupSq`, `gaussian_concentration_inequality`,
    `gaussian_concentration_inequality_random_variable`.
  - Proof of Eq. (1), Eqs. (6)–(10) (`eq3`–`eq7`): `tilted_exp_covariance_bound`,
    `mgf_deriv_differential_ineq`, `centered_mgf_subgaussian_bound`,
    `chernoff_infimum_gaussian_tail`, `truncation_contraction`,
    `truncation_covGradWeightedNormSq_le`, `truncation_tendsto_integral`.
  - Remark 2(i), Eqs. (11), (12) (`eq8`, `eq9`): `weakSecondMoment`,
    `weakSecondMoment_eq_iSup_integral_centered_sq`,
    `covGradWeightedNormSq_le_weakSecondMoment_mul`, `gaussian_concentration_spectral`.
  - Remark 2(ii), Eqs. (13)–(15) (`eq10`–`eq12`): `strongSecondMoment`,
    `strongSecondMoment_eq_sup_variance`, `sum_partial_coordMax_eq_one_of_unique_max`,
    `covGradWeightedNormSq_coordMax_eq_strongSecondMoment`, `gaussian_concentration_coordMax`.
  - Remark 2(iii), Eqs. (16), (17) (`eq13`, `eq23`):
    `gaussian_concentration_bobkov_gotze_houdre`.
* Eqs. (10) and (12) (source tags `eq7` and `eq9`) are formalized using the repaired symmetric
  truncation and centered directional second moment; see `README.md#formalization-notes` and
  `Papers/arxiv_2410_06937/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open EuclideanSpace Filter InnerProductSpace Matrix MeasureTheory Metric
open PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06937

section GradientNormDefinition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared covariance-weighted gradient supremum norm
`‖Σ^{1/2} ∇f‖_∞^2 := sup_{x ∈ ℝ^d} ⟪∇f(x), Σ ∇f(x)⟫_ℝ` from equation `(2)` of
`arXiv:2410.06937v1`. -/
def covGradWeightedNormSq (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ⨆ x : EuclideanSpace ℝ ι, ⟪gradient f x, S.toEuclideanLin (gradient f x)⟫_ℝ

/-- Definitional unfolding of `covGradWeightedNormSq`. -/
theorem covGradWeightedNormSq_def (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    covGradWeightedNormSq S f =
      ⨆ x : EuclideanSpace ℝ ι, ⟪gradient f x, S.toEuclideanLin (gradient f x)⟫_ℝ := by
  rw [covGradWeightedNormSq]

/-- For positive-semidefinite `S`, `covGradWeightedNormSq S f` coincides with
`covGradSupSq S f = ⨆ x, ‖(CFC.sqrt S).toEuclideanLin (gradient f x)‖ ^ 2`. -/
theorem covGradWeightedNormSq_eq_covGradSupSq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (f : EuclideanSpace ℝ ι → ℝ) :
    covGradWeightedNormSq S f = covGradSupSq S f :=
  (covGradSupSq_eq_iSup_inner hS f).symm

end GradientNormDefinition

section TruncationContraction

/-- **Equation `(7)` (contraction)**: the symmetric truncation `f_n = symmTrunc n f` satisfies
`|f_n(x) - f_n(y)| ≤ |f(x) - f(y)|`. -/
theorem truncation_contraction {ι : Type*} (n : ℕ) (f : EuclideanSpace ℝ ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    |symmTrunc n f x - symmTrunc n f y| ≤ |f x - f y| :=
  abs_symmTrunc_sub_le n f x y

end TruncationContraction

private lemma gradient_exp_mul_eq {ι : Type*} [Fintype ι] {g : EuclideanSpace ℝ ι → ℝ} {t : ℝ}
    (ht : 0 < t) (y : EuclideanSpace ℝ ι) :
    gradient (fun z ↦ Real.exp (t * g z)) y = (t * Real.exp (t * g y)) • gradient g y := by
  by_cases hd : DifferentiableAt ℝ g y
  · have hfd : HasFDerivAt (fun z ↦ Real.exp (t * g z))
        ((t * Real.exp (t * g y)) • fderiv ℝ g y) y := by
      have h1 : HasFDerivAt (fun z ↦ t * g z) (t • fderiv ℝ g y) y :=
        hd.hasFDerivAt.const_mul t
      have h2 := (Real.hasDerivAt_exp (t * g y)).comp_hasFDerivAt y h1
      simpa only [Function.comp_def, smul_smul, mul_comm (Real.exp (t * g y)) t] using h2
    rw [gradient, gradient, hfd.fderiv, map_smul]
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ Real.exp (t * g z)) y := fun hde ↦ hd <| by
      have hlog : DifferentiableAt ℝ (fun z ↦ t⁻¹ * Real.log (Real.exp (t * g z))) y :=
        (hde.log (Real.exp_pos _).ne').const_mul t⁻¹
      have heq : (fun z ↦ t⁻¹ * Real.log (Real.exp (t * g z))) = g := by
        ext z; rw [Real.log_exp, inv_mul_cancel_left₀ ht.ne']
      rwa [heq] at hlog
    rw [gradient, gradient, fderiv_zero_of_not_differentiableAt hnd,
      fderiv_zero_of_not_differentiableAt hd, map_zero, smul_zero]

section ConcentrationProofStepsDecidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_lipschitz_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    Integrable f (multivariateGaussian μ S) := by
  refine (((memLp_const |f 0|).add
    (((IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).norm).const_mul
      (K : ℝ))).integrable one_le_two).mono' hf.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hd := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at hd
  simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma measurePreserving_add_sqrt_stdGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    MeasurePreserving (fun z : EuclideanSpace ℝ ι ↦ μ + (CFC.sqrt S).toEuclideanLin z)
      (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian μ S) where
  measurable := by
    rw [show (fun z : EuclideanSpace ℝ ι ↦ μ + (CFC.sqrt S).toEuclideanLin z) =
      fun z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z from
      funext fun z ↦ by rw [Matrix.toEuclideanCLM_apply]]
    fun_prop
  map_eq := by
    rw [← multivariateGaussian_zero_one]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (CFC.sqrt S) μ
    have hsym : (CFC.sqrt S).transpose = CFC.sqrt S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    simp only [map_zero, zero_add, Matrix.mul_one, hsym,
      CFC.sqrt_mul_sqrt_self S hS.nonneg] at haff
    simpa only [add_comm _ μ] using haff

private lemma mgf_multivariateGaussian_sub_integral_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S ≤
      Real.exp (t ^ 2 * covGradSupSq S f / 2) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)
  have hmp := measurePreserving_add_sqrt_stdGaussian μ hS
  have hh_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hm : ∫ z, h z ∂ν = ∫ y, f y ∂multivariateGaussian μ S :=
    hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hsub := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hh_lip
  have hle := hsub.mgf_le t
  have hpull : ∫ x, Real.exp (t * (f x - ∫ y, f y ∂multivariateGaussian μ S))
        ∂multivariateGaussian μ S =
      ∫ z, Real.exp (t * (h z - ∫ w, h w ∂ν)) ∂ν := by
    rw [hm]
    exact (hmp.hasLaw.integral_comp (f := fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂_)))
      (Real.continuous_exp.comp
        (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable).symm
  rw [hpull]
  have hsq : ((Real.toNNReal (Real.sqrt (covGradSupSq S f)) : ℝ≥0) ^ 2 : ℝ≥0) =
      (covGradSupSq S f : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (covGradSupSq_nonneg S f)]
  simpa only [mgf, hsq, mul_comm (covGradSupSq S f)] using hle

private lemma integrable_exp_mul_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (s : ℝ) :
    Integrable (fun x ↦ Real.exp (s * f x)) (multivariateGaussian μ S) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)
  have hmp := measurePreserving_add_sqrt_stdGaussian μ hS
  have hh_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hsub := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hh_lip
  have hint_sub : Integrable (fun z ↦ Real.exp (s * (h z - ∫ w, h w ∂ν))) ν :=
    hsub.integrable_exp_mul s
  have hint_h : Integrable (fun z ↦ Real.exp (s * h z)) ν := by
    have hmul := hint_sub.const_mul (Real.exp (s * ∫ w, h w ∂ν))
    refine hmul.congr (.of_forall fun z ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  rw [← hmp.map_eq]
  exact (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous)).aestronglyMeasurable
    hmp.measurable.aemeasurable).mpr hint_h

private lemma hasDerivAt_mgf_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, Real.exp (s * f x) ∂multivariateGaussian μ S)
      (∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S) t := by
  have hmem : t ∈ interior (integrableExpSet f (multivariateGaussian μ S)) := by
    have huniv : integrableExpSet f (multivariateGaussian μ S) = Set.univ := by
      ext s; simp [integrableExpSet, integrable_exp_mul_multivariateGaussian μ hS hf s]
    rw [huniv, interior_univ]; trivial
  exact hasDerivAt_mgf hmem

private lemma integral_mul_exp_le_multivariateGaussian_of_integral_eq_zero
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hmean : ∫ x, f x ∂multivariateGaussian μ S = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S ≤
      t * covGradSupSq S f * ∫ x, Real.exp (t * f x) ∂multivariateGaussian μ S := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hmean]
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)
  let V : ℝ := covGradSupSq S f
  let L : ℝ≥0 := Real.toNNReal (Real.sqrt V)
  have hV_nn : 0 ≤ V := covGradSupSq_nonneg S f
  have hL_coe : (L : ℝ) = Real.sqrt V := Real.coe_toNNReal _ (Real.sqrt_nonneg V)
  have hL_sq : (L : ℝ) ^ 2 = V := by rw [hL_coe, Real.sq_sqrt hV_nn]
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ ι ↦ μ + (CFC.sqrt S).toEuclideanLin z)
      ν (multivariateGaussian μ S) := by
    simpa only [ν, multivariateGaussian_zero_one] using measurePreserving_add_sqrt_stdGaussian μ hS
  have hh_lip : LipschitzWith L h := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hh_mean : ∫ z, h z ∂ν = 0 := by
    rw [← hmean]; exact hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hlhs_eq : ∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S =
      ∫ z, h z * Real.exp (t * h z) ∂ν :=
    (hmp.hasLaw.integral_comp (f := fun x ↦ f x * Real.exp (t * f x))
      (hf.continuous.mul
        (Real.continuous_exp.comp (continuous_const.mul hf.continuous))).aestronglyMeasurable).symm
  have hrhs_eq : ∫ x, Real.exp (t * f x) ∂multivariateGaussian μ S =
      ∫ z, Real.exp (t * h z) ∂ν :=
    (hmp.hasLaw.integral_comp (f := fun x ↦ Real.exp (t * f x))
      (Real.continuous_exp.comp (continuous_const.mul hf.continuous)).aestronglyMeasurable).symm
  rw [hlhs_eq, hrhs_eq]
  have hstep (n : ℕ) :
      ∫ z, symmTrunc n h z * Real.exp (t * symmTrunc n h z) ∂ν -
        (∫ z, symmTrunc n h z ∂ν) * (∫ z, Real.exp (t * symmTrunc n h z) ∂ν) ≤
        t * V * ∫ z, Real.exp (t * symmTrunc n h z) ∂ν := by
    let hn := symmTrunc n h
    let gn : EuclideanSpace ℝ ι → ℝ := fun z ↦ Real.exp (t * hn z)
    have hhn_lip : LipschitzWith L hn := lipschitzWith_symmTrunc hh_lip n
    have hhn_bdd (z : EuclideanSpace ℝ ι) : |hn z| ≤ (n : ℝ) := by
      dsimp only [hn]
      rw [abs_le, symmTrunc_apply]
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hgn_lip : LipschitzWith (Real.toNNReal (t * Real.exp (t * (n : ℝ))) * L) gn :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have hbx : t * hn x ∈ Set.Icc (-(t * (n : ℝ))) (t * (n : ℝ)) := by
          have := abs_le.mp (hhn_bdd x)
          exact ⟨by nlinarith, by nlinarith⟩
        have hby : t * hn y ∈ Set.Icc (-(t * (n : ℝ))) (t * (n : ℝ)) := by
          have := abs_le.mp (hhn_bdd y)
          exact ⟨by nlinarith, by nlinarith⟩
        have hmvt : ‖Real.exp (t * hn x) - Real.exp (t * hn y)‖ ≤
            Real.exp (t * (n : ℝ)) * ‖t * hn x - t * hn y‖ :=
          Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ Real.differentiableAt_exp)
            (fun u hu ↦ by
              rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
              exact Real.exp_le_exp.mpr hu.2)
            (convex_Icc _ _) hby hbx
        rw [Real.dist_eq, NNReal.coe_mul,
          Real.coe_toNNReal _ (mul_nonneg ht_pos.le (Real.exp_nonneg _))]
        calc |Real.exp (t * hn x) - Real.exp (t * hn y)|
            ≤ Real.exp (t * (n : ℝ)) * |t * hn x - t * hn y| := by
              simpa only [Real.norm_eq_abs] using hmvt
          _ = t * Real.exp (t * (n : ℝ)) * |hn x - hn y| := by
              rw [← mul_sub, abs_mul, abs_of_pos ht_pos]; ring
          _ ≤ t * Real.exp (t * (n : ℝ)) * ((L : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hhn_lip.dist_le_mul x y)
                (mul_nonneg ht_pos.le (Real.exp_nonneg _))
          _ = t * Real.exp (t * (n : ℝ)) * (L : ℝ) * dist x y := by ring
    have hcov := covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef
      (0 : EuclideanSpace ℝ ι) Matrix.PosDef.one hhn_lip hgn_lip
    rw [hcov]
    have hJ_le : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (∫ p : EuclideanSpace ℝ (ι ⊕ ι),
          ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn (sumEquivProd p).1),
            gradient gn (sumEquivProd p).2⟫_ℝ ∂gaussianInterpLaw 0 1 α) ≤
          t * V * ∫ z, gn z ∂ν := fun α hα ↦ by
      let Pα := gaussianInterpLaw (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) α
      have hα' : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
      have hmp2 := measurePreserving_snd_gaussianInterpLaw
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one hα'
      have h1_lin (u : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by
        ext i; simp [Matrix.toEuclideanLin]
      have hgrad_le (z : EuclideanSpace ℝ ι) : ‖gradient hn z‖ ≤ (L : ℝ) :=
        norm_gradient_le_of_lipschitzWith hhn_lip z
      have hpt (p : EuclideanSpace ℝ (ι ⊕ ι)) :
          ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn (sumEquivProd p).1),
            gradient gn (sumEquivProd p).2⟫_ℝ ≤
            t * V * gn (sumEquivProd p).2 := by
        rw [h1_lin, gradient_exp_mul_eq ht_pos, real_inner_smul_right]
        have hinn : ⟪gradient hn (sumEquivProd p).1, gradient hn (sumEquivProd p).2⟫_ℝ ≤ V := by
          calc ⟪gradient hn (sumEquivProd p).1, gradient hn (sumEquivProd p).2⟫_ℝ
              ≤ ‖gradient hn (sumEquivProd p).1‖ * ‖gradient hn (sumEquivProd p).2‖ :=
                real_inner_le_norm _ _
            _ ≤ (L : ℝ) * (L : ℝ) :=
                mul_le_mul (hgrad_le _) (hgrad_le _) (norm_nonneg _) L.coe_nonneg
            _ = V := by rw [← sq, hL_sq]
        have hmul := mul_le_mul_of_nonneg_left hinn
          (mul_nonneg ht_pos.le (Real.exp_nonneg (t * hn (sumEquivProd p).2)))
        linarith
      have hmeas_lhs : Measurable (fun p : EuclideanSpace ℝ (ι ⊕ ι) ↦
          ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn (sumEquivProd p).1),
            gradient gn (sumEquivProd p).2⟫_ℝ) := by
        simp_rw [h1_lin]
        exact continuous_inner.measurable.comp
          (((TauCeti.measurable_gradient hn).comp (continuous_fst.comp
            sumEquivProd.continuous).measurable).prodMk
            ((TauCeti.measurable_gradient gn).comp (continuous_snd.comp
              sumEquivProd.continuous).measurable))
      have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (ι ⊕ ι) ↦
          ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn (sumEquivProd p).1),
            gradient gn (sumEquivProd p).2⟫_ℝ) Pα := by
        have hprob : IsProbabilityMeasure Pα := by
          dsimp only [Pα]; rw [gaussianInterpLaw_def]; infer_instance
        refine Integrable.of_bound hmeas_lhs.aestronglyMeasurable
          (t * V * Real.exp (t * (n : ℝ))) (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, h1_lin, gradient_exp_mul_eq ht_pos, real_inner_smul_right,
          abs_mul, abs_of_pos (mul_pos ht_pos (Real.exp_pos _))]
        have habs_inn :
            |⟪gradient hn (sumEquivProd p).1, gradient hn (sumEquivProd p).2⟫_ℝ| ≤ V :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hgrad_le _) (hgrad_le _) (norm_nonneg _) L.coe_nonneg).trans_eq
              (by rw [← sq, hL_sq]))
        have hexp_le : Real.exp (t * hn (sumEquivProd p).2) ≤ Real.exp (t * (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hhn_bdd _)).2 ht_pos.le)
        calc t * Real.exp (t * hn (sumEquivProd p).2) *
              |⟪gradient hn (sumEquivProd p).1, gradient hn (sumEquivProd p).2⟫_ℝ|
            ≤ t * Real.exp (t * (n : ℝ)) * V :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le ht_pos.le) habs_inn (abs_nonneg _)
                (mul_nonneg ht_pos.le (Real.exp_nonneg _))
          _ = t * V * Real.exp (t * (n : ℝ)) := by ring
      have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (ι ⊕ ι) ↦
          t * V * gn (sumEquivProd p).2) Pα := by
        have hprob : IsProbabilityMeasure Pα := by
          dsimp only [Pα]; rw [gaussianInterpLaw_def]; infer_instance
        refine Integrable.of_bound
          (continuous_const.mul (hgn_lip.continuous.comp
            (continuous_snd.comp sumEquivProd.continuous))).aestronglyMeasurable
          (t * V * Real.exp (t * (n : ℝ))) (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hhn_bdd _)).2 ht_pos.le))
          (mul_nonneg ht_pos.le hV_nn)
      calc ∫ p, ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn (sumEquivProd p).1),
              gradient gn (sumEquivProd p).2⟫_ℝ ∂Pα
          ≤ ∫ p, t * V * gn (sumEquivProd p).2 ∂Pα :=
            integral_mono hint_lhs hint_rhs hpt
        _ = t * V * ∫ p, gn (sumEquivProd p).2 ∂Pα := integral_const_mul _ _
        _ = t * V * ∫ z, gn z ∂ν := by
            congr 1
            exact hmp2.hasLaw.integral_comp hgn_lip.continuous.aestronglyMeasurable
    by_cases hint : IntervalIntegrable (fun α ↦
        ∫ p : EuclideanSpace ℝ (ι ⊕ ι),
          ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient hn (sumEquivProd p).1),
            gradient gn (sumEquivProd p).2⟫_ℝ ∂gaussianInterpLaw 0 1 α) volume 0 1
    · exact (intervalIntegral.integral_mono_on zero_le_one hint
        intervalIntegrable_const hJ_le).trans_eq
        (by simp only [intervalIntegral.integral_const, sub_zero, one_smul]; rfl)
    · rw [intervalIntegral.integral_undef hint]
      exact mul_nonneg (mul_nonneg ht_pos.le hV_nn) (integral_nonneg fun _ ↦ Real.exp_nonneg _)
  have hint_exp (s : ℝ) : Integrable (fun z ↦ Real.exp (s * h z)) ν := by
    have h1 := integrable_exp_mul_multivariateGaussian μ hS hf s
    exact hmp.integrable_comp_of_integrable h1
  have hdom_exp : Integrable (fun z ↦ Real.exp (t * h z) + Real.exp (-t * h z)) ν :=
    (hint_exp t).add (hint_exp (-t))
  have hdom_mul : Integrable (fun z ↦ Real.exp ((t + 1) * h z) + Real.exp (-(t + 1) * h z)) ν :=
    (hint_exp (t + 1)).add (hint_exp (-(t + 1)))
  have hsymm_abs (n : ℕ) (z : EuclideanSpace ℝ ι) : |symmTrunc n h z| ≤ |h z| := by
    rw [symmTrunc_apply, abs_le]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨le_max_of_le_left (le_min (neg_abs_le (h z)) (by linarith [abs_nonneg (h z)])),
      max_le (min_le_of_left_le (le_abs_self (h z))) (by linarith [abs_nonneg (h z)])⟩
  have hsymm_tendsto (z : EuclideanSpace ℝ ι) :
      Tendsto (fun n : ℕ ↦ symmTrunc n h z) atTop (𝓝 (h z)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |h z|) fun n hn ↦ ?_
    have hle : |h z| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    rw [symmTrunc_apply, min_eq_left (abs_le.mp hle).2, max_eq_left (abs_le.mp hle).1]
  have ht_mean : Tendsto (fun n : ℕ ↦ ∫ z, symmTrunc n h z ∂ν) atTop (𝓝 0) := by
    rw [← hh_mean]
    exact tendsto_integral_symmTrunc (integrable_lipschitz_multivariateGaussian 0 hh_lip)
  have ht_exp : Tendsto (fun n : ℕ ↦ ∫ z, Real.exp (t * symmTrunc n h z) ∂ν) atTop
      (𝓝 (∫ z, Real.exp (t * h z) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ Real.exp (t * h z) + Real.exp (-t * h z))
      (fun n ↦ (Real.continuous_exp.comp
        (continuous_const.mul (lipschitzWith_symmTrunc hh_lip n).continuous)).aestronglyMeasurable)
      hdom_exp (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : t * symmTrunc n h z ≤ t * |h z| :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hsymm_abs n z)) ht_pos.le
        have h2 : Real.exp (t * |h z|) ≤ Real.exp (t * h z) + Real.exp (-t * h z) := by
          rcases le_or_gt 0 (h z) with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-t * h z)]
          · rw [abs_of_neg h0, show t * -h z = -t * h z by ring]
            linarith [Real.exp_pos (t * h z)]
        exact (Real.exp_le_exp.mpr h1).trans h2)
      (.of_forall fun z ↦
        (Real.continuous_exp.tendsto (t * h z)).comp ((hsymm_tendsto z).const_mul t))
  have ht_mul : Tendsto (fun n : ℕ ↦ ∫ z, symmTrunc n h z * Real.exp (t * symmTrunc n h z) ∂ν)
      atTop (𝓝 (∫ z, h z * Real.exp (t * h z) ∂ν)) :=
    tendsto_integral_of_dominated_convergence
      (fun z ↦ Real.exp ((t + 1) * h z) + Real.exp (-(t + 1) * h z))
      (fun n ↦ ((lipschitzWith_symmTrunc hh_lip n).continuous.mul
        (Real.continuous_exp.comp
          (continuous_const.mul (lipschitzWith_symmTrunc hh_lip n).continuous)))
        |>.aestronglyMeasurable)
      hdom_mul (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |symmTrunc n h z| * Real.exp (t * symmTrunc n h z) ≤
            Real.exp |h z| * Real.exp (t * |h z|) :=
          mul_le_mul ((hsymm_abs n z).trans (by linarith [Real.add_one_le_exp |h z|]))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              ((le_abs_self _).trans (hsymm_abs n z)) ht_pos.le))
            (Real.exp_nonneg _) (Real.exp_nonneg _)
        have h2 : Real.exp |h z| * Real.exp (t * |h z|) = Real.exp ((t + 1) * |h z|) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp ((t + 1) * |h z|) ≤
            Real.exp ((t + 1) * h z) + Real.exp (-(t + 1) * h z) := by
          rcases le_or_gt 0 (h z) with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(t + 1) * h z)]
          · rw [abs_of_neg h0, show (t + 1) * -h z = -(t + 1) * h z by ring]
            linarith [Real.exp_pos ((t + 1) * h z)]
        exact h1.trans (h2.le.trans h3))
      (.of_forall fun z ↦
        (hsymm_tendsto z).mul
          ((Real.continuous_exp.tendsto (t * h z)).comp ((hsymm_tendsto z).const_mul t)))
  have ht_lhs : Tendsto (fun n : ℕ ↦
      ∫ z, symmTrunc n h z * Real.exp (t * symmTrunc n h z) ∂ν -
        (∫ z, symmTrunc n h z ∂ν) * (∫ z, Real.exp (t * symmTrunc n h z) ∂ν))
      atTop (𝓝 (∫ z, h z * Real.exp (t * h z) ∂ν)) := by
    simpa only [zero_mul, sub_zero] using ht_mul.sub (ht_mean.mul ht_exp)
  exact le_of_tendsto_of_tendsto ht_lhs (ht_exp.const_mul (t * V)) (.of_forall hstep)

private lemma measureReal_sub_integral_ge_le_sInf_mgf (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (x : ℝ) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      sInf ((fun t : ℝ ↦ Real.exp (-t * x) *
        ∫ y, Real.exp (t * (f y - ∫ z, f z ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S) ''
        Ioi 0) := by
  let P := multivariateGaussian μ S
  let m : ℝ := ∫ z, f z ∂P
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hmem : 0 < t := ht
  have hint_exp : Integrable (fun y ↦ Real.exp (t * (f y - m))) P := by
    have h1 := (integrable_exp_mul_multivariateGaussian μ hS hf t).const_mul (Real.exp (-(t * m)))
    refine h1.congr (.of_forall fun y ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun y ↦ Real.exp (t * (f y - m))) (.of_forall fun _ ↦ Real.exp_nonneg _)
    hint_exp (Real.exp (t * x))
  have hset : {y | x ≤ f y - m} = {y | Real.exp (t * x) ≤ Real.exp (t * (f y - m))} := by
    ext y; simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hmem.le,
      fun h ↦ le_of_mul_le_mul_left h hmem⟩
  rw [hset]
  have hdiv := mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg (-t * x))
  rw [← mul_assoc, ← Real.exp_add, show -t * x + t * x = 0 by ring, Real.exp_zero, one_mul] at hdiv
  exact hdiv

private lemma sInf_exp_neg_mul_add_quad_eq {V x : ℝ} (hV : 0 < V) (hx : 0 < x) :
    sInf ((fun t : ℝ ↦ Real.exp (-t * x) * Real.exp (t ^ 2 * V / 2)) '' Ioi 0) =
      Real.exp (-x ^ 2 / (2 * V)) := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨x / V, div_pos hx hV, ?_⟩
    · rintro _ ⟨s, _, rfl⟩; positivity
    · dsimp only; rw [← Real.exp_add]; congr 1; field_simp [hV.ne']; ring
  · refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp only; rw [← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ (t * V - x) ^ 2 / (2 * V) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : -t * x + t ^ 2 * V / 2 - (-x ^ 2 / (2 * V)) = (t * V - x) ^ 2 / (2 * V) := by
      field_simp [hV.ne']; ring
    linarith

private lemma measureReal_multivariateGaussian_sub_integral_ge_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)
  let m : ℝ := ∫ y, f y ∂multivariateGaussian μ S
  have hmp := measurePreserving_add_sqrt_stdGaussian μ hS
  have hh_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hm : ∫ z, h z ∂ν = m :=
    hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hmeas : MeasurableSet {y | x ≤ f y - m} :=
    measurableSet_le measurable_const (hf.continuous.measurable.sub measurable_const)
  have hset : (multivariateGaussian μ S).real {y | x ≤ f y - m} =
      ν.real {z | x ≤ h z - ∫ w, h w ∂ν} := by
    rw [hm, Measure.real, Measure.real, ← hmp.map_eq,
      Measure.map_apply hmp.measurable hmeas]
    rfl
  change (multivariateGaussian μ S).real {y | x ≤ f y - m} ≤ _
  rw [hset]
  have hle := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hh_lip hx
  have hsq : ((Real.toNNReal (Real.sqrt (covGradSupSq S f)) : ℝ≥0) : ℝ) ^ 2 =
      covGradSupSq S f := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
  simpa only [hsq] using hle

private lemma measureReal_multivariateGaussian_abs_sub_integral_ge_le (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} ≤
      2 * Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)
  let m : ℝ := ∫ y, f y ∂multivariateGaussian μ S
  have hmp := measurePreserving_add_sqrt_stdGaussian μ hS
  have hh_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hm : ∫ z, h z ∂ν = m :=
    hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hmeas : MeasurableSet {y | x ≤ |f y - m|} :=
    measurableSet_le measurable_const (hf.continuous.sub continuous_const).abs.measurable
  have hset : (multivariateGaussian μ S).real {y | x ≤ |f y - m|} =
      ν.real {z | x ≤ |h z - ∫ w, h w ∂ν|} := by
    rw [hm, Measure.real, Measure.real, ← hmp.map_eq,
      Measure.map_apply hmp.measurable hmeas]
    rfl
  change (multivariateGaussian μ S).real {y | x ≤ |f y - m|} ≤ _
  rw [hset]
  have hle := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hh_lip hx
  have hsq : ((Real.toNNReal (Real.sqrt (covGradSupSq S f)) : ℝ≥0) : ℝ) ^ 2 =
      covGradSupSq S f := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
  simpa only [hsq] using hle

private lemma measureReal_abs_sub_integral_ge_eq_zero_of_covGradSupSq_eq_zero
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (h0 : covGradSupSq S f = 0) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} = 0 := by
  let ν := stdGaussian (EuclideanSpace ℝ ι)
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)
  let m : ℝ := ∫ y, f y ∂multivariateGaussian μ S
  have hmp := measurePreserving_add_sqrt_stdGaussian μ hS
  have hh_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hm : ∫ z, h z ∂ν = m :=
    hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hconst : ∀ z, h z = h 0 := fun z ↦ by
    have hd := hh_lip.dist_le_mul z 0
    rw [h0, Real.sqrt_zero, Real.toNNReal_zero, NNReal.coe_zero, zero_mul] at hd
    exact dist_le_zero.mp hd
  have hmeas : MeasurableSet {y | x ≤ |f y - m|} :=
    measurableSet_le measurable_const (hf.continuous.sub continuous_const).abs.measurable
  have hset : (multivariateGaussian μ S).real {y | x ≤ |f y - m|} =
      ν.real {z | x ≤ |h z - ∫ w, h w ∂ν|} := by
    rw [hm, Measure.real, Measure.real, ← hmp.map_eq,
      Measure.map_apply hmp.measurable hmeas]
    rfl
  change (multivariateGaussian μ S).real {y | x ≤ |f y - m|} = 0
  rw [hset]
  have hempty : {z | x ≤ |h z - ∫ w, h w ∂ν|} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hint : ∫ w, h w ∂ν = h 0 := by
      simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
    rw [hconst z, hint, sub_self, abs_zero]
    exact hx
  rw [hempty, measureReal_empty]

private lemma maxEigenvalueQuad_eq_sSup_integral_sub_sq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    maxEigenvalueQuad S =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        ∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S) ''
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  rw [maxEigenvalueQuad_def]
  congr 1; ext r; simp only [Set.mem_image]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hvar : Var[fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ; multivariateGaussian μ S] =
      ⟪u, S.toEuclideanLin u⟫_ℝ := by
    rw [← covariance_self (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, dotProduct, mul_comm]
  have hmean : ∫ x, ⟪u, x⟫_ℝ ∂multivariateGaussian μ S = ⟪u, μ⟫_ℝ := by
    have h1 := (innerSL ℝ u).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian μ S))
    simpa only [innerSL_apply_apply, id_eq, integral_id_multivariateGaussian] using h1
  have hvar_eq : Var[fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ; multivariateGaussian μ S] =
      ∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S := by
    rw [variance_eq_integral (by fun_prop), hmean]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [← inner_sub_right, real_inner_comm]
  rw [← hvar_eq, hvar, real_inner_comm]

private lemma measureReal_sub_integral_ge_le_maxEigenvalueQuad [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (_hpos : 0 < maxEigenvalueQuad S * ⨆ x, ‖gradient f x‖ ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2))) := by
  rcases (covGradSupSq_nonneg S f).eq_or_lt with h0 | hVpos
  · rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · have hle : (multivariateGaussian μ S).real
          {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
        (multivariateGaussian μ S).real
          {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} :=
        measureReal_mono fun y (hy : x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S) ↦
          le_trans hy (le_abs_self _)
      rw [measureReal_abs_sub_integral_ge_eq_zero_of_covGradSupSq_eq_zero μ hS hf h0.symm hx_pos]
        at hle
      exact hle.trans (Real.exp_nonneg _)
  · refine (measureReal_multivariateGaussian_sub_integral_ge_le μ hS hf hVpos hx).trans ?_
    rw [Real.exp_le_exp]
    have hVle := covGradSupSq_le_maxEigenvalueQuad_mul hS hf
    have h1 : x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2)) ≤
        x ^ 2 / (2 * covGradSupSq S f) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
    have h2 : -(x ^ 2 / (2 * covGradSupSq S f)) ≤
        -(x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2))) :=
      neg_le_neg h1
    simpa only [neg_div] using h2

private lemma covGradSupSq_coordMax_eq_sup_variance [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    covGradSupSq S coordMax =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ variance (fun x : EuclideanSpace ℝ ι ↦ x i) (multivariateGaussian μ S)) := by
  rw [covGradSupSq_coordMax_eq_sup_diag hS]
  congr 1; ext i
  have hcoord : (fun x : EuclideanSpace ℝ ι ↦ x i) =
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [hcoord, ← covariance_self (by fun_prop),
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS]
  simp

private lemma measureReal_coordMax_sub_integral_ge_le [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) {x : ℝ} (hx : 0 ≤ x) :
    (multivariateGaussian μ S).real
      {y | x ≤ coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)) := by
  have hpos' : 0 < covGradSupSq S coordMax := by
    rwa [covGradSupSq_coordMax_eq_sup_diag hS]
  simpa only [covGradSupSq_coordMax_eq_sup_diag hS] using
    measureReal_multivariateGaussian_sub_integral_ge_le μ hS lipschitzWith_coordMax hpos' hx

/-- **Equation `(7)` (gradient seminorm bound)**: `covGradWeightedNormSq S (symmTrunc n f) ≤
covGradWeightedNormSq S f`. -/
theorem truncation_covGradWeightedNormSq_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (n : ℕ) :
    covGradWeightedNormSq S (symmTrunc n f) ≤ covGradWeightedNormSq S f := by
  rw [covGradWeightedNormSq_eq_covGradSupSq hS (symmTrunc n f),
    covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact covGradSupSq_symmTrunc_le hS hf n

/-- **Equation `(7)` (expectation convergence)**: `E[f_n(X)] → E[f(X)]` as `n → ∞`. -/
theorem truncation_tendsto_integral (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    Tendsto (fun n : ℕ ↦ ∫ x, symmTrunc n f x ∂multivariateGaussian μ S) atTop
      (𝓝 (∫ x, f x ∂multivariateGaussian μ S)) :=
  tendsto_integral_symmTrunc (integrable_lipschitz_multivariateGaussian μ hf)

/-- **Equation `(3)`**: for `X ~ N(μ, Σ)` with `S.PosSemidef`, any Lipschitz function `f` with
`E[f(X)] = 0`, and any `t ≥ 0`,
`E[f(X) exp(t f(X))] ≤ t * covGradWeightedNormSq S f * E[exp(t f(X))]`. -/
theorem tilted_exp_covariance_bound (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hmean : ∫ x, f x ∂multivariateGaussian μ S = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S ≤
      t * covGradWeightedNormSq S f * ∫ x, Real.exp (t * f x) ∂multivariateGaussian μ S := by
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact integral_mul_exp_le_multivariateGaussian_of_integral_eq_zero μ hS hf hmean ht

/-- **Equation `(4)`**: setting `h(t) = E[exp(t f(X))]` for a centered Lipschitz observable
`E[f(X)] = 0`, the derivative `h'(t)` satisfies `h'(t) ≤ t * covGradWeightedNormSq S f * h(t)` for
all `t > 0`. -/
theorem mgf_deriv_differential_ineq (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hmean : ∫ x, f x ∂multivariateGaussian μ S = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x, Real.exp (s * f x) ∂multivariateGaussian μ S)
      (∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S) t ∧
    ∫ x, f x * Real.exp (t * f x) ∂multivariateGaussian μ S ≤
      t * covGradWeightedNormSq S f * ∫ x, Real.exp (t * f x) ∂multivariateGaussian μ S :=
  ⟨hasDerivAt_mgf_multivariateGaussian μ hS hf t,
    tilted_exp_covariance_bound μ hS hf hmean ht.le⟩

/-- **Equation `(5)`**: centered sub-Gaussian moment-generating function bound
`E[exp(t (f(X) - E[f(X)]))] ≤ exp(t^2 * covGradWeightedNormSq S f / 2)` for all `t ∈ ℝ`. -/
theorem centered_mgf_subgaussian_bound (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ y, f y ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S ≤
      Real.exp (t ^ 2 * covGradWeightedNormSq S f / 2) := by
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact mgf_multivariateGaussian_sub_integral_le μ hS hf t

/-- **Equation `(6)`**: Bienaymé–Chebyshev / Chernoff infimum bound
`P(f(X) - E[f(X)] ≥ x) ≤ inf_{t > 0} exp(-t x) E[exp(t (f(X) - E[f(X)]))] ≤
 exp(-x^2 / (2 * covGradWeightedNormSq S f))` for `0 < covGradWeightedNormSq S f` and `x > 0`. -/
theorem chernoff_infimum_gaussian_tail (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < covGradWeightedNormSq S f) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      sInf ((fun t : ℝ ↦ Real.exp (-t * x) *
        ∫ y, Real.exp (t * (f y - ∫ z, f z ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S) ''
        Ioi 0) ∧
    sInf ((fun t : ℝ ↦ Real.exp (-t * x) *
      ∫ y, Real.exp (t * (f y - ∫ z, f z ∂multivariateGaussian μ S)) ∂multivariateGaussian μ S) ''
      Ioi 0) ≤
      Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) := by
  refine ⟨measureReal_sub_integral_ge_le_sInf_mgf μ hS hf x, ?_⟩
  have hpos' : 0 < covGradSupSq S f := by rwa [← covGradWeightedNormSq_eq_covGradSupSq hS f]
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f, ← sInf_exp_neg_mul_add_quad_eq hpos' hx]
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  refine csInf_le_of_le ?_ ⟨t, ht, rfl⟩ ?_
  · refine ⟨(0 : ℝ), ?_⟩
    rintro _ ⟨s, _, rfl⟩
    positivity
  · exact mul_le_mul_of_nonneg_left (mgf_multivariateGaussian_sub_integral_le μ hS hf t)
      (Real.exp_nonneg _)

end ConcentrationProofStepsDecidable

section MainConcentrationTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Main Theorem — Gaussian Concentration Inequality (`eq1`)**:
if `X ~ N(μ, Σ)` on `EuclideanSpace ℝ ι` with positive-semidefinite covariance `S` and
`f : EuclideanSpace ℝ ι → ℝ` is Lipschitz with `0 < covGradWeightedNormSq S f`, then for every
`x > 0`,
`P(f(X) - E[f(X)] ≥ x) ≤ exp(-x^2 / (2 * covGradWeightedNormSq S f))`. -/
theorem gaussian_concentration_inequality (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < covGradWeightedNormSq S f) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) := by
  have hpos' : 0 < covGradSupSq S f := by rwa [← covGradWeightedNormSq_eq_covGradSupSq hS f]
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact measureReal_multivariateGaussian_sub_integral_ge_le μ hS hf hpos' hx.le

/-- **Random-variable formulation of the Gaussian Concentration Inequality (`eq1`)**:
for any probability space `(Ω, P)` and measurable `X : Ω → EuclideanSpace ℝ ι` with law
`Measure.map X P = multivariateGaussian μ S`,
`P.real {ω | x ≤ f (X ω) - ∫ ω', f (X ω') ∂P} ≤ exp(-x^2 / (2 * covGradWeightedNormSq S f))`. -/
theorem gaussian_concentration_inequality_random_variable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX_meas : AEMeasurable X P) (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX_law : P.map X = multivariateGaussian μ S)
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < covGradWeightedNormSq S f) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x ≤ f (X ω) - ∫ ω', f (X ω') ∂P} ≤
      Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) := by
  have hf_int : Integrable f (P.map X) := by
    rw [hX_law]
    exact integrable_lipschitz_multivariateGaussian μ hf
  have hint : ∫ ω', f (X ω') ∂P = ∫ z, f z ∂multivariateGaussian μ S := by
    rw [← hX_law, integral_map hX_meas hf_int.aestronglyMeasurable]
  have hmeas : MeasurableSet {y | x ≤ f y - ∫ z, f z ∂P.map X} :=
    measurableSet_le measurable_const (hf.continuous.measurable.sub measurable_const)
  have hset : P.real {ω | x ≤ f (X ω) - ∫ ω', f (X ω') ∂P} =
      (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} := by
    rw [hint, ← hX_law, Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hX_meas hmeas]
    rfl
  rw [hset]
  exact gaussian_concentration_inequality μ hS hf hpos hx

/-- Two-sided Gaussian concentration bound `P(|f(X) - E[f(X)]| ≥ x) ≤
2 * exp(-x^2 / (2 * covGradWeightedNormSq S f))` for `x > 0`. -/
theorem gaussian_concentration_two_sided (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < covGradWeightedNormSq S f) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} ≤
      2 * Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) := by
  have hpos' : 0 < covGradSupSq S f := by rwa [← covGradWeightedNormSq_eq_covGradSupSq hS f]
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact measureReal_multivariateGaussian_abs_sub_integral_ge_le μ hS hf hpos' hx.le

/-- Degenerate case `covGradWeightedNormSq S f = 0`: `f(X) = f(μ) = E[f(X)]` almost surely and
`P(|f(X) - E[f(X)]| ≥ x) = 0` for every `x > 0`. -/
theorem gaussian_concentration_degenerate (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (h0 : covGradWeightedNormSq S f = 0) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ |f y - ∫ z, f z ∂multivariateGaussian μ S|} = 0 := by
  have h0' : covGradSupSq S f = 0 := by rwa [← covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact measureReal_abs_sub_integral_ge_eq_zero_of_covGradSupSq_eq_zero μ hS hf h0' hx

/-- **Equations `(13)` and `(23)` — Improved Bobkov–Götze–Houdré Gaussian Concentration
Inequality**: for `X ~ N(μ, Σ)` with `S.PosSemidef`, any Lipschitz `f` with
`0 < covGradWeightedNormSq S f`, and every `x > 0`,
`P(f(X) - E[f(X)] ≥ x) ≤ (E[(f(X) - E[f(X)])^+] / x) exp(-x^2 / (2 V)) ≤
 (√π / (2 √2 x)) √V exp(-x^2 / (2 V))` where `V = covGradWeightedNormSq S f`. -/
theorem gaussian_concentration_bobkov_gotze_houdre (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < covGradWeightedNormSq S f) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      ((∫ y, max (f y - ∫ z, f z ∂multivariateGaussian μ S) 0 ∂multivariateGaussian μ S) / x) *
        Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) ∧
    ((∫ y, max (f y - ∫ z, f z ∂multivariateGaussian μ S) 0 ∂multivariateGaussian μ S) / x) *
      Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) *
        Real.sqrt (covGradWeightedNormSq S f) *
        Real.exp (-x ^ 2 / (2 * covGradWeightedNormSq S f)) := by
  have hpos' : 0 < covGradSupSq S f := by rwa [← covGradWeightedNormSq_eq_covGradSupSq hS f]
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact ⟨measureReal_sub_integral_ge_le_posPart_div_mul_exp μ hS hf hpos' hx,
    posPart_div_mul_exp_le_sqrt_pi_prefactor μ hS hf hx⟩

end MainConcentrationTheorems

section WeakSecondMomentVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak second moment (largest eigenvalue) `λ^* = sup_{‖u‖ = 1} ⟪S u, u⟫_ℝ` from equation `(9)`
of `arXiv:2410.06937v1`. -/
def weakSecondMoment (S : Matrix ι ι ℝ) : ℝ :=
  maxEigenvalueQuad S

/-- **Equation `(9)`**: `weakSecondMoment S` equals the centered directional second-moment
supremum `sup_{‖u‖ = 1} E[⟪X - μ, u⟫_ℝ^2]` under `X ~ N(μ, Σ)`. -/
theorem weakSecondMoment_eq_iSup_integral_centered_sq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    weakSecondMoment S =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        ∫ x, ⟪x - μ, u⟫_ℝ ^ 2 ∂multivariateGaussian μ S) ''
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
  maxEigenvalueQuad_eq_sSup_integral_sub_sq μ hS

/-- Centered specialization of equation `(9)`: for `X ~ N(0, Σ)`,
`weakSecondMoment S = sup_{‖u‖ = 1} E[⟪X, u⟫_ℝ^2]`. -/
theorem weakSecondMoment_eq_iSup_integral_sq_of_zero_mean {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    weakSecondMoment S =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        ∫ x, ⟪x, u⟫_ℝ ^ 2 ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) S) ''
        Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := by
  simpa using weakSecondMoment_eq_iSup_integral_centered_sq (0 : EuclideanSpace ℝ ι) hS

end WeakSecondMomentVariance

section CoordMaxDerivativeSum

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Translation invariance `coordMax (x + t • 1) = coordMax x + t` and unit sum of partial
derivatives `∑ i, gradient coordMax x i = 1` at points with a unique maximum (`Remark 2(ii)`). -/
theorem sum_partial_coordMax_eq_one_of_unique_max {x : EuclideanSpace ℝ ι} {i₀ : ι}
    (h : ∀ j, j ≠ i₀ → x j < x i₀) :
    coordMax (x + (1 : ℝ) • WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))) = coordMax x + 1 ∧
      ∑ i : ι, gradient coordMax x i = 1 := by
  classical
  refine ⟨coordMax_add_smul_ones x 1, ?_⟩
  rw [gradient_coordMax_of_unique_max h]
  simp [EuclideanSpace.single]

end CoordMaxDerivativeSum

section SpectralMaximumAndPrefactorRefinements

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Equation `(8)`**: generic spectral upper bound
`covGradWeightedNormSq S f ≤ weakSecondMoment S * ⨆ x, ‖gradient f x‖ ^ 2`. -/
theorem covGradWeightedNormSq_le_weakSecondMoment_mul {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    covGradWeightedNormSq S f ≤ weakSecondMoment S * ⨆ x, ‖gradient f x‖ ^ 2 := by
  rw [covGradWeightedNormSq_eq_covGradSupSq hS f]
  exact covGradSupSq_le_maxEigenvalueQuad_mul hS hf

/-- Spectral weak-second-moment Gaussian concentration inequality (`Remark 2(i)`). -/
theorem gaussian_concentration_spectral (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < weakSecondMoment S * ⨆ x, ‖gradient f x‖ ^ 2) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * (weakSecondMoment S * ⨆ y, ‖gradient f y‖ ^ 2))) :=
  measureReal_sub_integral_ge_le_maxEigenvalueQuad μ hS hf hpos hx.le

/-- Strong second moment `σ^{*2} = max_{i ∈ ι} S i i` from `Remark 2(ii)` of
`arXiv:2410.06937v1`. -/
def strongSecondMoment (S : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i

/-- `strongSecondMoment S` equals the maximum coordinate variance `max_{i ∈ ι} Var(X_i)`. -/
theorem strongSecondMoment_eq_sup_variance (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    strongSecondMoment S =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ variance (fun x : EuclideanSpace ℝ ι ↦ x i) (multivariateGaussian μ S)) := by
  rw [strongSecondMoment, ← covGradSupSq_coordMax_eq_sup_diag hS,
    covGradSupSq_coordMax_eq_sup_variance μ hS]

/-- **Equations `(10)`–`(12)`**: for the coordinate maximum `coordMax x = max_{i ∈ ι} x_i`, partial
derivatives have disjoint supports (`i ≠ j → ∂_i f(x) * ∂_j f(x) = 0`), the quadratic form collapses
diagonally to `∑ i, S i i * (∂_i f(x)) ^ 2`, and `covGradWeightedNormSq S coordMax =
strongSecondMoment S`. -/
theorem covGradWeightedNormSq_coordMax_eq_strongSecondMoment {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (∀ (x : EuclideanSpace ℝ ι) {i j : ι}, i ≠ j →
      gradient coordMax x i * gradient coordMax x j = 0) ∧
    (∀ x : EuclideanSpace ℝ ι,
      ‖(CFC.sqrt S).toEuclideanLin (gradient coordMax x)‖ ^ 2 =
        ∑ i, S i i * (gradient coordMax x i) ^ 2) ∧
    covGradWeightedNormSq S coordMax = strongSecondMoment S := by
  refine ⟨fun x _ _ hij ↦ gradient_coordMax_mul_eq_zero_of_ne x hij,
    fun x ↦ norm_sqrt_gradient_coordMax_sq_eq_sum hS x, ?_⟩
  rw [covGradWeightedNormSq_eq_covGradSupSq hS coordMax, covGradSupSq_coordMax_eq_sup_diag hS,
    strongSecondMoment]

/-- Strong-second-moment Gaussian concentration inequality for the coordinate maximum
`M = max_{i ∈ ι} X_i` (`Remark 2(ii)`). -/
theorem gaussian_concentration_coordMax (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hpos : 0 < strongSecondMoment S) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
      {y | x ≤ coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S} ≤
      Real.exp (-x ^ 2 / (2 * strongSecondMoment S)) :=
  measureReal_coordMax_sub_integral_ge_le μ hS hpos hx.le

end SpectralMaximumAndPrefactorRefinements

end Papers.arxiv_2410_06937
