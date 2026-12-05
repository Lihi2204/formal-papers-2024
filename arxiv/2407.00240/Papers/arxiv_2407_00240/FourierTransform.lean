module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.FourierL2
public import Papers.arxiv_2407_00240.GaussianHermiteTransform
public import Papers.arxiv_2407_00240.IntegralFormulas
public import Papers.arxiv_2407_00240.SmoothMoments

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 4.1: Covariance via Fourier Transform, Series Expansion, and Paley–Wiener Equivalence

This module formalizes Section 4.1 of *Exact mean and covariance formulas after diagonal
transformations of a multivariate normal*:

1. **Double Fourier transform involution** `\hat{\hat{g}}(x) = (2π)⁻¹ g(-x)` and covariance
   integral `(\ref{tau.fint})` (`angularFourierScaled_angularFourierScaled_eq`,
   `transformedCovPair_eq_fourier_integral`,
   `transformedCovPair_eq_fourier_integral_of_integrable`).
2. **Fourier series expansion** (`Theorem \ref{thm.trans}`): for `f_i, f_j ∈ L²(ℝ)` with bounded
   `L²` inverse transforms `g_i, g_j` and `σ_{ij}^2 < σ_{ii} σ_{jj}`,
   `τ_{ij} = ∑_{k ≥ 1} G^*_{kij}(1/2) σ_{ij}^k / k!`, together with exact odd/even Gaussian moment
   estimates (`halfLineGaussianMoment*`, `norm_integral_mul_pow_exp_neg_sq_le`,
   `transformedCovPair_eq_tsum_fourierGStar`).
3. **Compact support agreement & Paley–Wiener equivalence** (lines 597–616):
   `F^*_{kj} = F_{kj}` and `G^*_{kij} = G_{kij}` when `g_i, g_j` have compact support
   (`fourierFStar_im_eq_zero_of_compactSupport`, `fourierFStar_eq_smoothF_of_compactSupport`,
   `fourierGStar_eq_smoothG_of_compactSupport`), real-valuedness `(F^*_{kj}(x)).im = 0` for `x > 0`
   on `L²` (`fourierFStar_im_eq_zero_of_pos`), and the Paley–Wiener characterization of
   band-limited functions via entire extensions of exponential type
   (`paleyWiener_compactSupport_iff_entire_exp_bound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators FourierTransform NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Double Fourier Transform Involution `\hat{\hat{g}}(x) = (2π)⁻¹ g(-x)` -/

/-- Double angular-frequency Fourier transform identity on `L¹(ℝ, ℂ)`:
if `g` is continuous and both `g` and `angularFourierScaled g` are integrable, then
`angularFourierScaled (angularFourierScaled g) x = (2π)⁻¹ * g (-x)` (Section 4.1, line 567). -/
theorem angularFourierScaled_angularFourierScaled_eq {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) (hghat_int : Integrable (angularFourierScaled g) volume)
    (x : ℝ) :
    angularFourierScaled (angularFourierScaled g) x = (2 * (Real.pi : ℂ))⁻¹ * g (-x) := by
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    norm_cast
    exact Real.two_pi_pos.ne'
  have h1 : ∀ y : ℝ, angularFourierScaled g y =
      (2 * (Real.pi : ℂ))⁻¹ * 𝓕 g (y / (2 * Real.pi)) := fun y ↦ by
    rw [angularFourierScaled_apply, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm (g v)]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  have hF_div_int : Integrable (fun y : ℝ ↦ 𝓕 g (y * (2 * Real.pi)⁻¹)) volume := by
    have hs := hghat_int.const_mul (2 * (Real.pi : ℂ))
    refine hs.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [h1 y, ← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, div_eq_mul_inv]
  have hF_int : Integrable (𝓕 g) volume :=
    (integrable_comp_mul_right_iff (𝓕 g) (inv_ne_zero Real.two_pi_pos.ne')).mp hF_div_int
  rw [angularFourierScaled_apply]
  have hrew : (∫ y : ℝ, angularFourierScaled g y * Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) =
      𝓕⁻ (𝓕 g) (-x) := by
    rw [fourierInv_eq_fourier_neg, neg_neg, Real.fourier_real_eq_integral_exp_smul]
    have hcomp := Measure.integral_comp_mul_right
      (fun u : ℝ ↦ 𝓕 g u * Complex.exp (-Complex.I * (x : ℂ) * ((u * (2 * Real.pi) : ℝ) : ℂ)))
      (2 * Real.pi)⁻¹
    rw [inv_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hcomp
    have hpt : (∫ y : ℝ, angularFourierScaled g y * Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, 𝓕 g (y * (2 * Real.pi)⁻¹) *
          Complex.exp (-Complex.I * (x : ℂ) *
            (((y * (2 * Real.pi)⁻¹) * (2 * Real.pi) : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [h1 y, div_eq_mul_inv, mul_assoc]
      have hy2 : y = y * (2 * Real.pi)⁻¹ * (2 * Real.pi) := by
        field_simp [Real.pi_ne_zero]
      exact congrArg (fun t : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        (𝓕 g (y * (2 * Real.pi)⁻¹) * Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))) hy2
    rw [hpt, hcomp, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm (𝓕 g u)]
    congr 2
    push_cast
    ring
  have hinv : 𝓕⁻ (𝓕 g) (-x) = g (-x) :=
    congrFun (hg_cont.fourierInv_fourier_eq hg_int hF_int) (-x)
  rw [hrew]
  exact congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) hinv

/-! ### 2. Fourier Transform Covariance Formula `(\ref{tau.fint})` -/

/-- Joint Fourier-Laplace expectation of a linear combination of two Gaussian coordinates:
`E[exp(-i (y X_i + z X_j))] = exp(-(y^2 σ_{ii} + 2 y z σ_{ij} + z^2 σ_{jj}) / 2)`. -/
theorem integral_cexp_neg_I_linear_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (y z : ℝ) :
    ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (-Complex.I * ((y : ℂ) * (x i : ℂ) + (z : ℂ) * (x j : ℂ)))
        ∂(multivariateGaussian 0 S) =
      Complex.exp (-(((y : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (y : ℂ) * (z : ℂ) * (S i j : ℂ) + (z : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
  let v : EuclideanSpace ℝ ι :=
    (-y) • EuclideanSpace.single i 1 + (-z) • EuclideanSpace.single j 1
  have hv_inner : ∀ x : EuclideanSpace ℝ ι, inner ℝ x v = -(y * x i + z * x j) := fun x ↦ by
    rw [real_inner_comm]
    simp only [v, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left, one_mul]
    ring
  have hcf := ProbabilityTheory.charFun_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS v
  rw [charFun_apply] at hcf
  have hlhs : (∫ x : EuclideanSpace ℝ ι, Complex.exp ((inner ℝ x v : ℂ) * Complex.I)
        ∂(multivariateGaussian 0 S)) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (-Complex.I * ((y : ℂ) * (x i : ℂ) + (z : ℂ) * (x j : ℂ)))
        ∂(multivariateGaussian 0 S) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hv_inner x]
    congr 1; push_cast; ring
  have hsymm : S j i = S i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
  have hquad : v.ofLp ⬝ᵥ S.mulVec v.ofLp =
      y ^ 2 * S i i + 2 * y * z * S i j + z ^ 2 * S j j := by
    have hvec : ∀ k : ι, S.mulVec v.ofLp k = -(y * S k i + z * S k j) := fun k ↦ by
      simp only [v, Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp only [v, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, add_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul,
      Finset.sum_add_distrib, hvec]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hsymm]
    ring
  rw [hlhs] at hcf
  rw [hcf]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad]
  congr 1; push_cast; ring

private lemma continuous_angularFourierScaled_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume) :
    Continuous (angularFourierScaled g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  simp only [ContinuousAt, angularFourierScaled_apply]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ ↦ ‖g y‖) (Eventually.of_forall fun _ ↦
      hg.aestronglyMeasurable.mul (by fun_prop))
    (Eventually.of_forall fun x ↦ Eventually.of_forall fun y ↦ by
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show -Complex.I * (x : ℂ) * (y : ℂ) = ((-(x * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one])
    hg.norm
    (Eventually.of_forall fun y ↦ Continuous.tendsto (by fun_prop) x₀))

private lemma norm_angularFourierScaled_le_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume)
    (x : ℝ) :
    ‖angularFourierScaled g x‖ ≤ (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖g y‖ := by
  rw [angularFourierScaled_apply, norm_mul, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop)).norm
      (.of_forall fun y ↦ by
        have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
          rw [show -Complex.I * (x : ℂ) * (y : ℂ) = ((-(x * y) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [norm_norm, norm_mul, hexp, mul_one])) hg.norm (.of_forall fun y ↦ by
          dsimp only
          have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
            rw [show -Complex.I * (x : ℂ) * (y : ℂ) = ((-(x * y) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, mul_one]))) (by positivity)

/-- Section 4.1 Equation `(\ref{tau.fint})` for `g_i, g_j ∈ L¹(ℝ, ℂ)` with real-valued transforms
`f_i = angularFourierScaled g_i` and `f_j = angularFourierScaled g_j` (valid for every
`S.PosSemidef`). -/
theorem transformedCovPair_eq_fourier_integral_of_integrable {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {g₁ g₂ : ℝ → ℂ} (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁_eq : ∀ x : ℝ, angularFourierScaled g₁ x = (f₁ x : ℂ))
    (hf₂_eq : ∀ x : ℝ, angularFourierScaled g₂ x = (f₂ x : ℂ)) :
    (transformedCovPair S i j f₁ f₂ : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
  have hf₁_meas : Measurable f₁ := by
    have hfeq : f₁ = fun x : ℝ ↦ (angularFourierScaled g₁ x).re := funext fun x ↦ by
      rw [hf₁_eq x, Complex.ofReal_re]
    rw [hfeq]
    exact (Complex.continuous_re.comp
      (continuous_angularFourierScaled_of_integrable hg₁)).measurable
  have hf₂_meas : Measurable f₂ := by
    have hfeq : f₂ = fun x : ℝ ↦ (angularFourierScaled g₂ x).re := funext fun x ↦ by
      rw [hf₂_eq x, Complex.ofReal_re]
    rw [hfeq]
    exact (Complex.continuous_re.comp
      (continuous_angularFourierScaled_of_integrable hg₂)).measurable
  let C₁ : ℝ := (2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖g₁ y‖
  let C₂ : ℝ := (2 * Real.pi)⁻¹ * ∫ z : ℝ, ‖g₂ z‖
  have hf₁_bd : ∀ x : ℝ, |f₁ x| ≤ C₁ := fun x ↦ by
    have h := norm_angularFourierScaled_le_of_integrable hg₁ x
    rw [hf₁_eq x, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hf₂_bd : ∀ x : ℝ, |f₂ x| ≤ C₂ := fun x ↦ by
    have h := norm_angularFourierScaled_le_of_integrable hg₂ x
    rw [hf₂_eq x, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hf₁_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i)) μ :=
    Integrable.of_bound
      (hf₁_meas.comp (EuclideanSpace.proj i).continuous.measurable).aestronglyMeasurable
      C₁ (.of_forall fun x ↦ hf₁_bd (x i))
  have hf₂_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₂ (x j)) μ :=
    Integrable.of_bound
      (hf₂_meas.comp (EuclideanSpace.proj j).continuous.measurable).aestronglyMeasurable
      C₂ (.of_forall fun x ↦ hf₂_bd (x j))
  have hmul_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i) * f₂ (x j)) μ :=
    Integrable.of_bound
      ((hf₁_meas.comp (EuclideanSpace.proj i).continuous.measurable).mul
        (hf₂_meas.comp (EuclideanSpace.proj j).continuous.measurable)).aestronglyMeasurable
      (C₁ * C₂) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf₁_bd _) (hf₂_bd _) (abs_nonneg _)
          (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)))
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hf₁_int hf₂_int hmul_int,
    Complex.ofReal_sub, Complex.ofReal_mul]
  change Complex.ofRealCLM (∫ x : EuclideanSpace ℝ ι, f₁ (x i) * f₂ (x j) ∂μ) -
    Complex.ofRealCLM (∫ x : EuclideanSpace ℝ ι, f₁ (x i) ∂μ) *
      Complex.ofRealCLM (∫ x : EuclideanSpace ℝ ι, f₂ (x j) ∂μ) = _
  rw [← Complex.ofRealCLM.integral_comp_comm hmul_int,
    ← Complex.ofRealCLM.integral_comp_comm hf₁_int,
    ← Complex.ofRealCLM.integral_comp_comm hf₂_int]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, ← hf₁_eq, ← hf₂_eq]
  have hmean1 : (∫ x : EuclideanSpace ℝ ι, angularFourierScaled g₁ (x i) ∂μ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2)) := by
    let F : ℝ × EuclideanSpace ℝ ι → ℂ :=
      fun p ↦ g₁ p.1 * Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 i : ℂ))
    have hF_int : Integrable F (volume.prod μ) := by
      refine (hg₁.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        ((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul (by fun_prop)) (.of_forall fun p ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 i : ℂ))‖ = 1 := by
        rw [show -Complex.I * (p.1 : ℂ) * (p.2 i : ℂ) = ((-(p.1 * p.2 i) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      dsimp only [F]
      rw [norm_mul, hexp, mul_one]
    simp only [angularFourierScaled_apply]
    rw [integral_const_mul]
    have hswap : (∫ a : EuclideanSpace ℝ ι, ∫ y : ℝ,
          g₁ y * Complex.exp (-Complex.I * (a i : ℂ) * (y : ℂ)) ∂volume ∂μ) =
        ∫ p : ℝ × EuclideanSpace ℝ ι, F p ∂(volume.prod μ) := by
      have hcomm : (fun a : EuclideanSpace ℝ ι ↦ ∫ y : ℝ,
            g₁ y * Complex.exp (-Complex.I * (a i : ℂ) * (y : ℂ)) ∂volume) =
          fun a : EuclideanSpace ℝ ι ↦ ∫ y : ℝ, F (y, a) ∂volume := by
        ext a; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only [F]; congr 2; ring
      rw [hcomm, ← integral_prod_symm F hF_int]
    rw [hswap, integral_prod F hF_int]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    have hc := integral_cexp_neg_I_linear_multivariateGaussian hS i j y 0
    convert hc using 2
    · ext x; congr 1; push_cast; ring
    · push_cast; ring
  have hmean2 : (∫ x : EuclideanSpace ℝ ι, angularFourierScaled g₂ (x j) ∂μ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2)) := by
    let F : ℝ × EuclideanSpace ℝ ι → ℂ :=
      fun p ↦ g₂ p.1 * Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 j : ℂ))
    have hF_int : Integrable F (volume.prod μ) := by
      refine (hg₂.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        ((hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul (by fun_prop)) (.of_forall fun p ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 j : ℂ))‖ = 1 := by
        rw [show -Complex.I * (p.1 : ℂ) * (p.2 j : ℂ) = ((-(p.1 * p.2 j) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      dsimp only [F]
      rw [norm_mul, hexp, mul_one]
    simp only [angularFourierScaled_apply]
    rw [integral_const_mul]
    have hswap : (∫ a : EuclideanSpace ℝ ι, ∫ z : ℝ,
          g₂ z * Complex.exp (-Complex.I * (a j : ℂ) * (z : ℂ)) ∂volume ∂μ) =
        ∫ p : ℝ × EuclideanSpace ℝ ι, F p ∂(volume.prod μ) := by
      have hcomm : (fun a : EuclideanSpace ℝ ι ↦ ∫ z : ℝ,
            g₂ z * Complex.exp (-Complex.I * (a j : ℂ) * (z : ℂ)) ∂volume) =
          fun a : EuclideanSpace ℝ ι ↦ ∫ z : ℝ, F (z, a) ∂volume := by
        ext a; refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [F]; congr 2; ring
      rw [hcomm, ← integral_prod_symm F hF_int]
    rw [hswap, integral_prod F hF_int]
    congr 1
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    have hc := integral_cexp_neg_I_linear_multivariateGaussian hS i j 0 z
    convert hc using 2
    · ext x; congr 1; push_cast; ring
    · push_cast; ring
  have hjoint : (∫ x : EuclideanSpace ℝ ι,
        angularFourierScaled g₁ (x i) * angularFourierScaled g₂ (x j) ∂μ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
            2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    let F : (ℝ × ℝ) × EuclideanSpace ℝ ι → ℂ := fun q ↦
      g₁ q.1.1 * g₂ q.1.2 *
        Complex.exp (-Complex.I * ((q.1.1 : ℂ) * (q.2 i : ℂ) + (q.1.2 : ℂ) * (q.2 j : ℂ)))
    have hg12 : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) (volume.prod volume) :=
      hg₁.mul_prod hg₂
    have hF_int : Integrable F ((volume.prod volume).prod μ) := by
      refine (hg12.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        ((hg12.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul (by fun_prop)) (.of_forall fun q ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I *
          ((q.1.1 : ℂ) * (q.2 i : ℂ) + (q.1.2 : ℂ) * (q.2 j : ℂ)))‖ = 1 := by
        rw [show -Complex.I * ((q.1.1 : ℂ) * (q.2 i : ℂ) + (q.1.2 : ℂ) * (q.2 j : ℂ)) =
            ((-(q.1.1 * q.2 i + q.1.2 * q.2 j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      dsimp only [F]
      rw [norm_mul, norm_mul, hexp, mul_one]
    have h1 : (∫ x : EuclideanSpace ℝ ι,
          angularFourierScaled g₁ (x i) * angularFourierScaled g₂ (x j) ∂μ) =
        (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
          ∫ x : EuclideanSpace ℝ ι, ∫ p : ℝ × ℝ, F (p, x) ∂(volume.prod volume) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [F]
      simp only [angularFourierScaled_apply]
      have hconst : ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ y : ℝ, g₁ y * Complex.exp (-Complex.I * (x i : ℂ) * (y : ℂ))) *
          ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ z : ℝ, g₂ z * Complex.exp (-Complex.I * (x j : ℂ) * (z : ℂ))) =
          (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
            ((∫ y : ℝ, g₁ y * Complex.exp (-Complex.I * (x i : ℂ) * (y : ℂ))) *
              (∫ z : ℝ, g₂ z * Complex.exp (-Complex.I * (x j : ℂ) * (z : ℂ)))) := by ring
      rw [hconst, ← integral_prod_mul (μ := volume) (ν := volume)]
      congr 1
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      have hexp_mul : Complex.exp (-Complex.I * (x i : ℂ) * (p.1 : ℂ)) *
            Complex.exp (-Complex.I * (x j : ℂ) * (p.2 : ℂ)) =
          Complex.exp (-Complex.I * ((p.1 : ℂ) * (x i : ℂ) + (p.2 : ℂ) * (x j : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc g₁ p.1 * Complex.exp (-Complex.I * (x i : ℂ) * (p.1 : ℂ)) *
            (g₂ p.2 * Complex.exp (-Complex.I * (x j : ℂ) * (p.2 : ℂ)))
          = g₁ p.1 * g₂ p.2 * (Complex.exp (-Complex.I * (x i : ℂ) * (p.1 : ℂ)) *
              Complex.exp (-Complex.I * (x j : ℂ) * (p.2 : ℂ))) := by ring
        _ = _ := by rw [hexp_mul]
    rw [h1, ← integral_prod_symm F hF_int, integral_prod F hF_int, Measure.volume_eq_prod ℝ ℝ]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul, integral_cexp_neg_I_linear_multivariateGaussian hS i j p.1 p.2]
  have hprod_means :
      ((2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2))) *
      ((2 * (Real.pi : ℂ))⁻¹ * ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2))) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    have hconst : ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2))) *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2))) =
        (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
          ((∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2))) *
            (∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2)))) := by ring
    rw [hconst, ← integral_prod_mul (μ := volume) (ν := volume), Measure.volume_eq_prod ℝ ℝ]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    calc g₁ p.1 * Complex.exp (-((p.1 : ℂ) ^ 2 * (S i i : ℂ) / 2)) *
          (g₂ p.2 * Complex.exp (-((p.2 : ℂ) ^ 2 * (S j j : ℂ) / 2)))
        = g₁ p.1 * g₂ p.2 *
            (Complex.exp (-((p.1 : ℂ) ^ 2 * (S i i : ℂ) / 2)) *
              Complex.exp (-((p.2 : ℂ) ^ 2 * (S j j : ℂ) / 2))) := by ring
      _ = g₁ p.1 * g₂ p.2 *
            Complex.exp (-((p.1 : ℂ) ^ 2 * (S i i : ℂ) / 2) +
              -((p.2 : ℂ) ^ 2 * (S j j : ℂ) / 2)) := by rw [← Complex.exp_add]
      _ = _ := by congr 2; ring
  have hint_a : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
      Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
      ((volume : Measure ℝ).prod volume) := by
    refine (hg₁.mul_prod hg₂).norm.mono'
      (((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
        (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul
        (by fun_prop)) (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)).re =
        -((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2) := by
      norm_cast
    rw [hre]
    let v : EuclideanSpace ℝ ι := p.1 • EuclideanSpace.single i 1 + p.2 • EuclideanSpace.single j 1
    have hv : 0 ≤ star v ⬝ᵥ S.mulVec v := hS.dotProduct_mulVec_nonneg v
    have hsymm : S j i = S i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
    have hv_eq : star v ⬝ᵥ S.mulVec v =
        p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j := by
      have hvec : ∀ k : ι, S.mulVec v.ofLp k = p.1 * S k i + p.2 * S k j := fun k ↦ by
        simp only [v, Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.single_apply, mul_add, mul_ite, mul_one, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      simp only [v, dotProduct, star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, add_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul,
        Finset.sum_add_distrib, hvec]
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, hsymm]
      ring
    rw [← hv_eq]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hint_b : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
      Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
      ((volume : Measure ℝ).prod volume) := by
    refine (hg₁.mul_prod hg₂).norm.mono'
      (((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
        (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul
        (by fun_prop)) (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)).re =
        -((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) := by
      norm_cast
    rw [hre]
    have hnn : 0 ≤ (p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2 := by
      have := hS.diag_nonneg (i := i); have := hS.diag_nonneg (i := j); positivity
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  rw [← Measure.volume_eq_prod ℝ ℝ] at hint_a hint_b
  rw [hmean1, hmean2, hjoint, hprod_means, ← mul_sub, ← integral_sub hint_a hint_b]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have hexp_split : Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
      Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) *
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]
  ring

/-! ### 3. Theorem `\ref{thm.trans}`: Fourier Power Series Expansion -/

/-- Half-line standard Gaussian moment `∫_{y > 0} y^k exp(-y^2 / 2) dy`. -/
def halfLineGaussianMoment (k : ℕ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), y ^ k * Real.exp (-(y ^ 2 / 2))

theorem halfLineGaussianMoment_def (k : ℕ) :
    halfLineGaussianMoment k = ∫ y in Set.Ioi (0 : ℝ), y ^ k * Real.exp (-(y ^ 2 / 2)) := rfl

private lemma integral_Ioi_pow_mul_exp_neg_half_sq_eq (k : ℕ) :
    halfLineGaussianMoment k = (1 / 2 : ℝ) * ∫ y : ℝ, |y| ^ k * Real.exp (-(y ^ 2 / 2)) := by
  have hint : Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-(y ^ 2 / 2))) volume := by
    have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).norm
    refine h.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
    ring_nf
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  have hneg : ∫ y in (Set.Ioi (0 : ℝ))ᶜ, |y| ^ k * Real.exp (-(y ^ 2 / 2)) =
      ∫ y in Set.Ioi (0 : ℝ), |y| ^ k * Real.exp (-(y ^ 2 / 2)) := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
    rw [hcompl]
    have hmap := integral_comp_neg_Ioi (0 : ℝ) (fun y : ℝ ↦ |y| ^ k * Real.exp (-(y ^ 2 / 2)))
    simp only [neg_zero] at hmap
    have hneg_fn : (fun x : ℝ ↦ |(-x)| ^ k * Real.exp (-((-x) ^ 2 / 2))) =
        fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2 / 2)) :=
      funext fun x ↦ by rw [abs_neg, neg_sq]
    rw [hneg_fn] at hmap
    exact hmap.symm
  have hpos_eq : ∫ y in Set.Ioi (0 : ℝ), |y| ^ k * Real.exp (-(y ^ 2 / 2)) =
      halfLineGaussianMoment k := by
    rw [halfLineGaussianMoment_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [abs_of_pos hy]
  rw [← hsplit, hneg, hpos_eq]
  ring

/-- Even half-line Gaussian moment (Section 4.1, line 592):
`∫_0^∞ y^{2m} exp(-y^2 / 2) dy = √(π / 2) * (2m - 1)‼`. -/
theorem halfLineGaussianMoment_two_mul (m : ℕ) :
    halfLineGaussianMoment (2 * m) =
      Real.sqrt (Real.pi / 2) * ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by
  rw [integral_Ioi_pow_mul_exp_neg_half_sq_eq]
  have hev : (fun y : ℝ ↦ |y| ^ (2 * m) * Real.exp (-(y ^ 2 / 2))) =
      fun y : ℝ ↦ y ^ (2 * m) * Real.exp (-(y ^ 2 / 2)) := by
    ext y; rw [pow_mul, sq_abs, ← pow_mul]
  rw [hev]
  have hgauss : ∫ y : ℝ, y ^ (2 * m) * Real.exp (-(y ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) * ∫ y : ℝ, y ^ (2 * m) ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    field_simp [hne]
  have hmom2m : ∫ y : ℝ, y ^ (2 * m) ∂(gaussianReal 0 1) =
      ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by
    simpa using integral_pow_two_mul_gaussianReal (v := 1) zero_le_one m
  rw [hgauss, hmom2m]
  have hpi : (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / 2) := by
    have hsq : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq zero_le_two]
    rw [hsq]; ring
  rw [← mul_assoc, hpi]

/-- Odd half-line Gaussian moment (Section 4.1, line 593):
`∫_0^∞ y^{2m + 1} exp(-y^2 / 2) dy = 2^m * m!`. -/
theorem halfLineGaussianMoment_two_mul_add_one (m : ℕ) :
    halfLineGaussianMoment (2 * m + 1) = (2 : ℝ) ^ m * (m.factorial : ℝ) := by
  have hgamma : ∫ u in Set.Ioi (0 : ℝ), u ^ m * Real.exp (-u) = (m.factorial : ℝ) := by
    have hg := Real.Gamma_eq_integral (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    rw [Real.Gamma_nat_eq_factorial] at hg
    rw [hg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, Real.rpow_natCast]
    ring
  have hcov : halfLineGaussianMoment (2 * m + 1) =
      (2 : ℝ) ^ m * ∫ u in Set.Ioi (0 : ℝ), u ^ m * Real.exp (-u) := by
    rw [halfLineGaussianMoment_def]
    have hbij : Set.BijOn (fun y : ℝ ↦ y ^ 2 / 2) (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      refine ⟨fun y hy ↦ by simp only [Set.mem_Ioi] at hy ⊢; positivity,
        fun y₁ hy₁ y₂ hy₂ h ↦ ?_,
        fun u hu ↦ ⟨Real.sqrt (2 * u), Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hu]), ?_⟩⟩
      · simp only [Set.mem_Ioi] at hy₁ hy₂
        have hsq : y₁ ^ 2 = y₂ ^ 2 := by linarith
        nlinarith
      · simp only [Set.mem_Ioi] at hu
        dsimp only
        rw [Real.sq_sqrt (by linarith)]
        ring
    have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ ↦ t ^ 2 / 2) y (Set.Ioi (0 : ℝ)) y := fun y _ ↦ by
      refine (((hasDerivAt_pow 2 y).div_const 2).congr_deriv ?_).hasDerivWithinAt
      push_cast; ring
    have hformula := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hbij.injOn
      (fun u : ℝ ↦ (2 : ℝ) ^ m * (u ^ m * Real.exp (-u)))
    rw [hbij.image_eq, integral_const_mul] at hformula
    rw [hformula]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp only [Set.mem_Ioi] at hy
    rw [abs_of_pos hy, smul_eq_mul, div_pow, pow_add, pow_one, ← pow_mul]
    have h2 : (2 : ℝ) ^ m * (y ^ (2 * m) / (2 : ℝ) ^ m * Real.exp (-(y ^ 2 / 2))) =
        y ^ (2 * m) * Real.exp (-(y ^ 2 / 2)) := by
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m_ne]
    rw [h2]; ring
  rw [hcov, hgamma]

private lemma halfLineGaussianMoment_sq_le_two_mul_factorial (k : ℕ) :
    halfLineGaussianMoment k ^ 2 ≤ 2 * (k.factorial : ℝ) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, halfLineGaussianMoment_two_mul m, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 2)]
    have hdf_sq : ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) ^ 2 ≤ ((2 * m).factorial : ℝ) := by
      have hnat : (2 ^ m * m.factorial) ^ 2 ≥ (2 * m).factorial := by
        induction m with
        | zero => simp
        | succ r ih =>
          have hstep1 : 2 ^ (r + 1) * (r + 1).factorial =
              (2 * (r + 1)) * (2 ^ r * r.factorial) := by
            rw [pow_succ, Nat.factorial_succ]; ring
          have hstep2 : (2 * (r + 1)).factorial =
              (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
              Nat.factorial_succ, Nat.factorial_succ]; ring
          rw [hstep1, hstep2]
          have hquad : (2 * (r + 1)) ^ 2 ≥ (2 * r + 2) * (2 * r + 1) := by nlinarith
          calc ((2 * (r + 1)) * (2 ^ r * r.factorial)) ^ 2
              = (2 * (r + 1)) ^ 2 * (2 ^ r * r.factorial) ^ 2 := by ring
            _ ≥ (2 * r + 2) * (2 * r + 1) * (2 * r).factorial :=
                Nat.mul_le_mul hquad ih
      have hreal : ((2 * m).factorial : ℝ) ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ)) ^ 2 := by
        exact_mod_cast hnat
      have hdf := doubleFactorial_two_mul_sub_one_div_factorial m
      rw [div_eq_iff (Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero)] at hdf
      have h2m_ne : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
      have hdf_eq : ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) =
          ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
        rw [hdf]; ring
      rw [hdf_eq, div_pow, div_le_iff₀ (sq_pos_of_ne_zero h2m_ne)]
      calc ((2 * m).factorial : ℝ) ^ 2
          = ((2 * m).factorial : ℝ) * ((2 * m).factorial : ℝ) := sq _
        _ ≤ ((2 * m).factorial : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) ^ 2 := by gcongr
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    exact mul_le_mul hpi hdf_sq (sq_nonneg _) (by positivity)
  · rw [halfLineGaussianMoment_two_mul_add_one m]
    have hnat : (2 ^ m * m.factorial) ^ 2 ≤ (2 * m + 1).factorial := by
      induction m with
      | zero => simp
      | succ r ih =>
        have hstep1 : 2 ^ (r + 1) * (r + 1).factorial =
            (2 * (r + 1)) * (2 ^ r * r.factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring
        have hstep2 : (2 * (r + 1) + 1).factorial =
            (2 * r + 3) * (2 * r + 2) * (2 * r + 1).factorial := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ]; ring
        rw [hstep1, hstep2]
        have hquad : (2 * (r + 1)) ^ 2 ≤ (2 * r + 3) * (2 * r + 2) := by nlinarith
        calc ((2 * (r + 1)) * (2 ^ r * r.factorial)) ^ 2
            = (2 * (r + 1)) ^ 2 * (2 ^ r * r.factorial) ^ 2 := by ring
          _ ≤ (2 * r + 3) * (2 * r + 2) * (2 * r + 1).factorial :=
              Nat.mul_le_mul hquad ih
    have hreal : ((2 : ℝ) ^ m * (m.factorial : ℝ)) ^ 2 ≤ ((2 * m + 1).factorial : ℝ) := by
      exact_mod_cast hnat
    linarith [show (0 : ℝ) ≤ ((2 * m + 1).factorial : ℝ) by positivity]

/-- Unified bound for the Gaussian weighted integral in Theorem `\ref{thm.trans}` (lines 589–593):
for `v > 0` and `‖g y‖ ≤ N`,
`‖∫ y, g y * y^k * exp(-y^2 * (v / 2)) dy‖ ≤ 2 * N * √(2 * k!) * v^(-(k + 1)/2)`. -/
theorem norm_integral_mul_pow_exp_neg_sq_le {g : ℝ → ℂ} {N v : ℝ} (hN : 0 ≤ N) (hv : 0 < v)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ N) (k : ℕ) :
    ‖∫ y : ℝ, g y * (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2 * ((v / 2 : ℝ) : ℂ)))‖ ≤
      2 * N * Real.sqrt (2 * (k.factorial : ℝ)) * v ^ (-(((k : ℝ) + 1) / 2)) := by
  have hint_pos : Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-(y ^ 2 * (v / 2)))) volume := by
    have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < v / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).norm
    refine h.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
    ring_nf
  have hnorm_le : ‖∫ y : ℝ, g y * (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2 * ((v / 2 : ℝ) : ℂ)))‖ ≤
      N * ∫ y : ℝ, |y| ^ k * Real.exp (-(y ^ 2 * (v / 2))) := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hint_pos.const_mul N).mono'
        ((hg_meas.mul (by fun_prop)).mul (by fun_prop)).norm (.of_forall fun y ↦ ?_))
      (hint_pos.const_mul N) (.of_forall fun y ↦ ?_))
    · rw [norm_norm, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp]
      have hre : (-((y : ℂ) ^ 2 * ((v / 2 : ℝ) : ℂ))).re = -(y ^ 2 * (v / 2)) := by
        norm_cast
      rw [hre]
      calc ‖g y‖ * |y| ^ k * Real.exp (-(y ^ 2 * (v / 2)))
          ≤ N * |y| ^ k * Real.exp (-(y ^ 2 * (v / 2))) := by gcongr; exact hg_bd y
        _ = N * (|y| ^ k * Real.exp (-(y ^ 2 * (v / 2)))) := by ring
    · dsimp only
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-((y : ℂ) ^ 2 * ((v / 2 : ℝ) : ℂ))).re = -(y ^ 2 * (v / 2)) := by
        norm_cast
      rw [hre]
      calc ‖g y‖ * |y| ^ k * Real.exp (-(y ^ 2 * (v / 2)))
          ≤ N * |y| ^ k * Real.exp (-(y ^ 2 * (v / 2))) := by gcongr; exact hg_bd y
        _ = N * (|y| ^ k * Real.exp (-(y ^ 2 * (v / 2)))) := by ring
  have hscaling : ∫ y : ℝ, |y| ^ k * Real.exp (-(y ^ 2 * (v / 2))) =
      v ^ (-(((k : ℝ) + 1) / 2)) * (2 * halfLineGaussianMoment k) := by
    have hsub := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ |y| ^ k * Real.exp (-(y ^ 2 * (v / 2)))) ((Real.sqrt v)⁻¹)
    have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have heq_fn : (fun u : ℝ ↦ |(Real.sqrt v)⁻¹ * u| ^ k *
          Real.exp (-(((Real.sqrt v)⁻¹ * u) ^ 2 * (v / 2)))) =
        fun u : ℝ ↦ (Real.sqrt v)⁻¹ ^ k * (|u| ^ k * Real.exp (-(u ^ 2 / 2))) := by
      ext u
      rw [abs_mul, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, mul_pow]
      have hsq_inv : (Real.sqrt v)⁻¹ ^ 2 * v = 1 := by
        calc (Real.sqrt v)⁻¹ ^ 2 * v = (Real.sqrt v)⁻¹ ^ 2 * Real.sqrt v ^ 2 := by
              rw [Real.sq_sqrt hv.le]
          _ = ((Real.sqrt v)⁻¹ * Real.sqrt v) ^ 2 := by rw [← mul_pow]
          _ = 1 := by rw [inv_mul_cancel₀ hsq_pos.ne', one_pow]
      have hexp : -((Real.sqrt v)⁻¹ ^ 2 * u ^ 2 * (v / 2)) = -(u ^ 2 / 2) := by
        calc -((Real.sqrt v)⁻¹ ^ 2 * u ^ 2 * (v / 2))
            = -(((Real.sqrt v)⁻¹ ^ 2 * v) * u ^ 2 / 2) := by ring
          _ = -(u ^ 2 / 2) := by rw [hsq_inv, one_mul]
      rw [hexp]; ring
    rw [heq_fn, integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr (inv_pos.mpr hsq_pos)),
      inv_inv] at hsub
    have hpow_v : (Real.sqrt v)⁻¹ * (Real.sqrt v)⁻¹ ^ k = v ^ (-(((k : ℝ) + 1) / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hv.le, ← Real.rpow_add hv]
      congr 1; ring
    have hhalf := integral_Ioi_pow_mul_exp_neg_half_sq_eq k
    have hsol : ∫ y : ℝ, |y| ^ k * Real.exp (-(y ^ 2 * (v / 2))) =
        (Real.sqrt v)⁻¹ * ((Real.sqrt v)⁻¹ ^ k * ∫ u : ℝ, |u| ^ k * Real.exp (-(u ^ 2 / 2))) := by
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    rw [hsol, ← mul_assoc, hpow_v]
    congr 1
    linarith
  have hmom_le : halfLineGaussianMoment k ≤ Real.sqrt (2 * (k.factorial : ℝ)) :=
    Real.le_sqrt_of_sq_le (halfLineGaussianMoment_sq_le_two_mul_factorial k)
  rw [hscaling] at hnorm_le
  calc ‖∫ y : ℝ, g y * (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2 * ((v / 2 : ℝ) : ℂ)))‖
      ≤ N * (v ^ (-(((k : ℝ) + 1) / 2)) * (2 * halfLineGaussianMoment k)) := hnorm_le
    _ ≤ N * (v ^ (-(((k : ℝ) + 1) / 2)) * (2 * Real.sqrt (2 * (k.factorial : ℝ)))) := by
        have hv_nn : 0 ≤ v ^ (-(((k : ℝ) + 1) / 2)) := Real.rpow_nonneg hv.le _
        gcongr
    _ = 2 * N * Real.sqrt (2 * (k.factorial : ℝ)) * v ^ (-(((k : ℝ) + 1) / 2)) := by ring

/-- **Theorem `\ref{thm.trans}`** (Section 4.1, lines 578–594): for bounded `g_i, g_j`
(`‖g_i y‖ ≤ N₁`, `‖g_j z‖ ≤ N₂`) and `σ_{ij}^2 < σ_{ii} σ_{jj}` (`0 < σ_{ii}, 0 < σ_{jj}`),
the Fourier covariance integral `(\ref{tau.fint})` expands as
`∑_{k ≥ 1} G^*_{kij}(1/2) σ_{ij}^k / k!`. -/
theorem fourierIntegral_eq_tsum_fourierGStar {g₁ g₂ : ℝ → ℂ} {N₁ N₂ σii σjj σij : ℝ}
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hii : 0 < σii) (hjj : 0 < σjj)
    (hdet : 0 < σii * σjj - σij ^ 2)
    (hg₁_meas : AEStronglyMeasurable g₁ volume) (hg₂_meas : AEStronglyMeasurable g₂ volume)
    (hg₁_bd : ∀ y : ℝ, ‖g₁ y‖ ≤ N₁) (hg₂_bd : ∀ z : ℝ, ‖g₂ z‖ ≤ N₂) :
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        (∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (σij : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2))) =
      ∑' k : ℕ, fourierGStar (k + 1) g₁ g₂ σii σjj (1 / 2) *
        (σij : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
  let r : ℝ := |σij| / (Real.sqrt σii * Real.sqrt σjj)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    rw [div_lt_one (by positivity)]
    have hsq : |σij| ^ 2 < (Real.sqrt σii * Real.sqrt σjj) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hii.le, Real.sq_sqrt hjj.le]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  let C : ℝ := (2 * N₁ * N₂) / (Real.pi ^ 2 * Real.sqrt σii * Real.sqrt σjj)
  have hC : 0 ≤ C := by positivity
  let term : ℕ → ℝ × ℝ → ℂ := fun k p ↦
    g₁ p.1 * g₂ p.2 * ((-((p.1 : ℂ) * (p.2 : ℂ) * (σij : ℂ))) ^ (k + 1) / ((k + 1).factorial : ℂ)) *
      Complex.exp (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2))
  have hterm_int : ∀ k : ℕ, Integrable (term k) ((volume : Measure ℝ).prod volume) := by
    intro k
    have h1 : Integrable (fun y : ℝ ↦ N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2)))))
        volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < σii / 2 by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ))).norm
      refine (h.const_mul N₁).congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    have h2 : Integrable (fun z : ℝ ↦ N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2)))))
        volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < σjj / 2 by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ))).norm
      refine (h.const_mul N₂).congr (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    have hdom := (h1.mul_prod h2).const_mul (|σij| ^ (k + 1) / ((k + 1).factorial : ℝ))
    have hmeas : AEStronglyMeasurable (term k) ((volume : Measure ℝ).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₁ p.1) (volume.prod volume) :=
        hg₁_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₂ p.2) (volume.prod volume) :=
        hg₂_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (((hm1.mul hm2).mul (by fun_prop)).mul (by fun_prop))
    refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2)).re =
        -(p.1 ^ 2 * (σii / 2)) + -(p.2 ^ 2 * (σjj / 2)) := by
      norm_cast; ring
    rw [hre, Real.exp_add, mul_pow, mul_pow]
    calc ‖g₁ p.1‖ * ‖g₂ p.2‖ * (|p.1| ^ (k + 1) * |p.2| ^ (k + 1) * |σij| ^ (k + 1) /
            ((k + 1).factorial : ℝ)) *
          (Real.exp (-(p.1 ^ 2 * (σii / 2))) * Real.exp (-(p.2 ^ 2 * (σjj / 2))))
        ≤ N₁ * N₂ * (|p.1| ^ (k + 1) * |p.2| ^ (k + 1) * |σij| ^ (k + 1) /
            ((k + 1).factorial : ℝ)) *
          (Real.exp (-(p.1 ^ 2 * (σii / 2))) * Real.exp (-(p.2 ^ 2 * (σjj / 2)))) := by
          gcongr
          · exact hg₁_bd p.1
          · exact hg₂_bd p.2
      _ = |σij| ^ (k + 1) / ((k + 1).factorial : ℝ) *
            (N₁ * (|p.1| ^ (k + 1) * Real.exp (-(p.1 ^ 2 * (σii / 2)))) *
              (N₂ * (|p.2| ^ (k + 1) * Real.exp (-(p.2 ^ 2 * (σjj / 2)))))) := by ring
  have hnorm_bound : ∀ k : ℕ,
      ∫ p : ℝ × ℝ, ‖term k p‖ ∂((volume : Measure ℝ).prod volume) ≤
        8 * N₁ * N₂ / (Real.sqrt σii * Real.sqrt σjj) * r ^ (k + 1) := by
    intro k
    have hdom1 : Integrable (fun y : ℝ ↦ N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2)))))
        volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < σii / 2 by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ))).norm
      refine (h.const_mul N₁).congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    have hdom2 : Integrable (fun z : ℝ ↦ N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2)))))
        volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < σjj / 2 by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ))).norm
      refine (h.const_mul N₂).congr (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    have hle_pt : ∀ p : ℝ × ℝ, ‖term k p‖ ≤
        (|σij| ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ((N₁ * (|p.1| ^ (k + 1) * Real.exp (-(p.1 ^ 2 * (σii / 2))))) *
            (N₂ * (|p.2| ^ (k + 1) * Real.exp (-(p.2 ^ 2 * (σjj / 2)))))) := fun p ↦ by
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2)).re =
          -(p.1 ^ 2 * (σii / 2)) + -(p.2 ^ 2 * (σjj / 2)) := by
        norm_cast; ring
      rw [hre, Real.exp_add, mul_pow, mul_pow]
      calc ‖g₁ p.1‖ * ‖g₂ p.2‖ * (|p.1| ^ (k + 1) * |p.2| ^ (k + 1) * |σij| ^ (k + 1) /
              ((k + 1).factorial : ℝ)) *
            (Real.exp (-(p.1 ^ 2 * (σii / 2))) * Real.exp (-(p.2 ^ 2 * (σjj / 2))))
          ≤ N₁ * N₂ * (|p.1| ^ (k + 1) * |p.2| ^ (k + 1) * |σij| ^ (k + 1) /
              ((k + 1).factorial : ℝ)) *
            (Real.exp (-(p.1 ^ 2 * (σii / 2))) * Real.exp (-(p.2 ^ 2 * (σjj / 2)))) := by
            gcongr
            · exact hg₁_bd p.1
            · exact hg₂_bd p.2
        _ = _ := by ring
    have hprod_eq := integral_prod_mul
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun y : ℝ ↦ N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2)))))
      (fun z : ℝ ↦ N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2)))))
    have hmono := integral_mono_ae (hterm_int k).norm ((hdom1.mul_prod hdom2).const_mul _)
      (.of_forall hle_pt)
    rw [integral_const_mul, hprod_eq] at hmono
    have hid1 : (∫ y : ℝ, N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2))))) ≤
        2 * N₁ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
          σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by
      have hsub := Measure.integral_comp_mul_left (fun y : ℝ ↦
        N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2))))) ((Real.sqrt σii)⁻¹)
      have hsq_pos : 0 < Real.sqrt σii := Real.sqrt_pos.mpr hii
      have heq_fn : (fun u : ℝ ↦ N₁ * (|(Real.sqrt σii)⁻¹ * u| ^ (k + 1) *
            Real.exp (-(((Real.sqrt σii)⁻¹ * u) ^ 2 * (σii / 2))))) =
          fun u : ℝ ↦ (Real.sqrt σii)⁻¹ ^ (k + 1) *
            (N₁ * (|u| ^ (k + 1) * Real.exp (-(u ^ 2 / 2)))) := by
        ext u
        rw [abs_mul, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, mul_pow]
        have hsq_inv : (Real.sqrt σii)⁻¹ ^ 2 * σii = 1 := by
          calc (Real.sqrt σii)⁻¹ ^ 2 * σii = (Real.sqrt σii)⁻¹ ^ 2 * Real.sqrt σii ^ 2 := by
                rw [Real.sq_sqrt hii.le]
            _ = ((Real.sqrt σii)⁻¹ * Real.sqrt σii) ^ 2 := by rw [← mul_pow]
            _ = 1 := by rw [inv_mul_cancel₀ hsq_pos.ne', one_pow]
        have hexp : -((Real.sqrt σii)⁻¹ ^ 2 * u ^ 2 * (σii / 2)) = -(u ^ 2 / 2) := by
          calc -((Real.sqrt σii)⁻¹ ^ 2 * u ^ 2 * (σii / 2))
              = -(((Real.sqrt σii)⁻¹ ^ 2 * σii) * u ^ 2 / 2) := by ring
            _ = -(u ^ 2 / 2) := by rw [hsq_inv, one_mul]
        rw [hexp]; ring
      rw [heq_fn, integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr (inv_pos.mpr hsq_pos)),
        inv_inv] at hsub
      have hpow_v : (Real.sqrt σii)⁻¹ * (Real.sqrt σii)⁻¹ ^ (k + 1) =
          σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hii.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hii.le, ← Real.rpow_add hii]
        congr 1; ring
      have hhalf := integral_Ioi_pow_mul_exp_neg_half_sq_eq (k + 1)
      have hmom := Real.le_sqrt_of_sq_le (halfLineGaussianMoment_sq_le_two_mul_factorial (k + 1))
      have hint_u : (∫ u : ℝ, N₁ * (|u| ^ (k + 1) * Real.exp (-(u ^ 2 / 2)))) =
          N₁ * (2 * halfLineGaussianMoment (k + 1)) := by
        rw [integral_const_mul]; congr 1; linarith
      have hsol : ∫ y : ℝ, N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2)))) =
          (Real.sqrt σii)⁻¹ * ((Real.sqrt σii)⁻¹ ^ (k + 1) *
            (N₁ * (2 * halfLineGaussianMoment (k + 1)))) := by
        rw [← hint_u, hsub, ← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
      calc ∫ y : ℝ, N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2))))
          = σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) *
              (N₁ * (2 * halfLineGaussianMoment (k + 1))) := by
            rw [hsol, ← mul_assoc, hpow_v]
        _ ≤ σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) *
              (N₁ * (2 * Real.sqrt (2 * ((k + 1).factorial : ℝ)))) := by
            have hv_nn : 0 ≤ σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := Real.rpow_nonneg hii.le _
            gcongr
        _ = 2 * N₁ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
              σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by ring
    have hid2 : (∫ z : ℝ, N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2))))) ≤
        2 * N₂ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
          σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by
      have hsub := Measure.integral_comp_mul_left (fun z : ℝ ↦
        N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2))))) ((Real.sqrt σjj)⁻¹)
      have hsq_pos : 0 < Real.sqrt σjj := Real.sqrt_pos.mpr hjj
      have heq_fn : (fun u : ℝ ↦ N₂ * (|(Real.sqrt σjj)⁻¹ * u| ^ (k + 1) *
            Real.exp (-(((Real.sqrt σjj)⁻¹ * u) ^ 2 * (σjj / 2))))) =
          fun u : ℝ ↦ (Real.sqrt σjj)⁻¹ ^ (k + 1) *
            (N₂ * (|u| ^ (k + 1) * Real.exp (-(u ^ 2 / 2)))) := by
        ext u
        rw [abs_mul, abs_of_pos (inv_pos.mpr hsq_pos), mul_pow, mul_pow]
        have hsq_inv : (Real.sqrt σjj)⁻¹ ^ 2 * σjj = 1 := by
          calc (Real.sqrt σjj)⁻¹ ^ 2 * σjj = (Real.sqrt σjj)⁻¹ ^ 2 * Real.sqrt σjj ^ 2 := by
                rw [Real.sq_sqrt hjj.le]
            _ = ((Real.sqrt σjj)⁻¹ * Real.sqrt σjj) ^ 2 := by rw [← mul_pow]
            _ = 1 := by rw [inv_mul_cancel₀ hsq_pos.ne', one_pow]
        have hexp : -((Real.sqrt σjj)⁻¹ ^ 2 * u ^ 2 * (σjj / 2)) = -(u ^ 2 / 2) := by
          calc -((Real.sqrt σjj)⁻¹ ^ 2 * u ^ 2 * (σjj / 2))
              = -(((Real.sqrt σjj)⁻¹ ^ 2 * σjj) * u ^ 2 / 2) := by ring
            _ = -(u ^ 2 / 2) := by rw [hsq_inv, one_mul]
        rw [hexp]; ring
      rw [heq_fn, integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr (inv_pos.mpr hsq_pos)),
        inv_inv] at hsub
      have hpow_v : (Real.sqrt σjj)⁻¹ * (Real.sqrt σjj)⁻¹ ^ (k + 1) =
          σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hjj.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hjj.le, ← Real.rpow_add hjj]
        congr 1; ring
      have hhalf := integral_Ioi_pow_mul_exp_neg_half_sq_eq (k + 1)
      have hmom := Real.le_sqrt_of_sq_le (halfLineGaussianMoment_sq_le_two_mul_factorial (k + 1))
      have hint_u : (∫ u : ℝ, N₂ * (|u| ^ (k + 1) * Real.exp (-(u ^ 2 / 2)))) =
          N₂ * (2 * halfLineGaussianMoment (k + 1)) := by
        rw [integral_const_mul]; congr 1; linarith
      have hsol : ∫ z : ℝ, N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2)))) =
          (Real.sqrt σjj)⁻¹ * ((Real.sqrt σjj)⁻¹ ^ (k + 1) *
            (N₂ * (2 * halfLineGaussianMoment (k + 1)))) := by
        rw [← hint_u, hsub, ← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
      calc ∫ z : ℝ, N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2))))
          = σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) *
              (N₂ * (2 * halfLineGaussianMoment (k + 1))) := by
            rw [hsol, ← mul_assoc, hpow_v]
        _ ≤ σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) *
              (N₂ * (2 * Real.sqrt (2 * ((k + 1).factorial : ℝ)))) := by
            have hv_nn : 0 ≤ σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := Real.rpow_nonneg hjj.le _
            gcongr
        _ = 2 * N₂ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
              σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) := by ring
    refine hmono.trans ?_
    calc |σij| ^ (k + 1) / ((k + 1).factorial : ℝ) *
          ((∫ y : ℝ, N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2))))) *
            ∫ z : ℝ, N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2)))))
        ≤ |σij| ^ (k + 1) / ((k + 1).factorial : ℝ) *
            ((2 * N₁ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
                σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2))) *
              (2 * N₂ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
                σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)))) := by
          gcongr
      _ = 8 * N₁ * N₂ / (Real.sqrt σii * Real.sqrt σjj) * r ^ (k + 1) := by
          have hsq_fac : Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
              Real.sqrt (2 * ((k + 1).factorial : ℝ)) = 2 * ((k + 1).factorial : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
          have hpow_ii : σii ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) =
              (Real.sqrt σii)⁻¹ * ((Real.sqrt σii)⁻¹) ^ (k + 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hii.le, ← Real.rpow_natCast,
              ← Real.rpow_mul hii.le, ← Real.rpow_add hii]
            congr 1; ring
          have hpow_jj : σjj ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) =
              (Real.sqrt σjj)⁻¹ * ((Real.sqrt σjj)⁻¹) ^ (k + 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hjj.le, ← Real.rpow_natCast,
              ← Real.rpow_mul hjj.le, ← Real.rpow_add hjj]
            congr 1; ring
          rw [hpow_ii, hpow_jj]
          calc |σij| ^ (k + 1) / ((k + 1).factorial : ℝ) *
                ((2 * N₁ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
                    ((Real.sqrt σii)⁻¹ * ((Real.sqrt σii)⁻¹) ^ (k + 1))) *
                  (2 * N₂ * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
                    ((Real.sqrt σjj)⁻¹ * ((Real.sqrt σjj)⁻¹) ^ (k + 1))))
              = 4 * N₁ * N₂ * (Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
                  Real.sqrt (2 * ((k + 1).factorial : ℝ))) / ((k + 1).factorial : ℝ) *
                  (Real.sqrt σii * Real.sqrt σjj)⁻¹ *
                  (|σij| / (Real.sqrt σii * Real.sqrt σjj)) ^ (k + 1) := by
                rw [div_pow, mul_pow, mul_inv]; ring
            _ = 4 * N₁ * N₂ * (2 * ((k + 1).factorial : ℝ)) / ((k + 1).factorial : ℝ) *
                  (Real.sqrt σii * Real.sqrt σjj)⁻¹ * r ^ (k + 1) := by
                rw [hsq_fac]
            _ = 8 * N₁ * N₂ / (Real.sqrt σii * Real.sqrt σjj) * r ^ (k + 1) := by
                field_simp [hfac_ne]; ring
  have hsum_norm : Summable fun k : ℕ ↦
      ∫ p : ℝ × ℝ, ‖term k p‖ ∂((volume : Measure ℝ).prod volume) := by
    have hgeom : Summable fun k : ℕ ↦
        8 * N₁ * N₂ / (Real.sqrt σii * Real.sqrt σjj) * r ^ (k + 1) := by
      have hg := (summable_geometric_of_lt_one hr_nn hr_lt).mul_left
        (8 * N₁ * N₂ / (Real.sqrt σii * Real.sqrt σjj) * r)
      refine hg.congr fun k ↦ ?_
      rw [pow_succ']; ring
    exact hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_bound
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hsum_norm
  have hpoint : (fun p : ℝ × ℝ ↦ ∑' k : ℕ, term k p) =
      fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
        (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (σij : ℂ))) - 1) *
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2)) := by
    ext p
    let w : ℂ := -((p.1 : ℂ) * (p.2 : ℂ) * (σij : ℂ))
    have hw_sum : HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp w
    have hexp_tail := (hasSum_nat_add_iff' 1).mpr hw_sum
    have hhead : ∑ i ∈ Finset.range 1, w ^ i / (i.factorial : ℂ) = 1 := by simp
    rw [hhead] at hexp_tail
    have hmul_tail := (hexp_tail.mul_left (g₁ p.1 * g₂ p.2)).mul_right
      (Complex.exp (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2)))
    rw [← hmul_tail.tsum_eq]
  conv_lhs => rw [← hpoint]
  rw [Measure.volume_eq_prod, ← hswap, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have h1 : Integrable (fun y : ℝ ↦ g₁ y * (y : ℂ) ^ (k + 1) *
      Complex.exp (-((y : ℂ) ^ 2 * ((σii * (1 / 2) : ℝ) : ℂ)))) volume := by
    have hdom : Integrable (fun y : ℝ ↦ N₁ * (|y| ^ (k + 1) * Real.exp (-(y ^ 2 * (σii / 2)))))
        volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < σii / 2 by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ))).norm
      refine (h.const_mul N₁).congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    refine hdom.mono' ((hg₁_meas.mul (by fun_prop)).mul (by fun_prop)) (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-((y : ℂ) ^ 2 * ((σii * (1 / 2) : ℝ) : ℂ))).re = -(y ^ 2 * (σii / 2)) := by
      norm_cast; ring
    rw [hre, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg₁_bd y)
      (pow_nonneg (abs_nonneg _) _)) (Real.exp_pos _).le
  have h2 : Integrable (fun z : ℝ ↦ g₂ z * (z : ℂ) ^ (k + 1) *
      Complex.exp (-((z : ℂ) ^ 2 * ((σjj * (1 / 2) : ℝ) : ℂ)))) volume := by
    have hdom : Integrable (fun z : ℝ ↦ N₂ * (|z| ^ (k + 1) * Real.exp (-(z ^ 2 * (σjj / 2)))))
        volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < σjj / 2 by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)] : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ))).norm
      refine (h.const_mul N₂).congr (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    refine hdom.mono' ((hg₂_meas.mul (by fun_prop)).mul (by fun_prop)) (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-((z : ℂ) ^ 2 * ((σjj * (1 / 2) : ℝ) : ℂ))).re = -(z ^ 2 * (σjj / 2)) := by
      norm_cast; ring
    rw [hre, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hg₂_bd z)
      (pow_nonneg (abs_nonneg _) _)) (Real.exp_pos _).le
  have hfactor : (∫ p : ℝ × ℝ, term k p ∂((volume : Measure ℝ).prod volume)) =
      ((-1 : ℂ) ^ (k + 1) * (σij : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) *
        ((∫ y : ℝ, g₁ y * (y : ℂ) ^ (k + 1) *
            Complex.exp (-((y : ℂ) ^ 2 * ((σii * (1 / 2) : ℝ) : ℂ)))) *
          (∫ z : ℝ, g₂ z * (z : ℂ) ^ (k + 1) *
            Complex.exp (-((z : ℂ) ^ 2 * ((σjj * (1 / 2) : ℝ) : ℂ))))) := by
    rw [← integral_prod_mul
      (fun y : ℝ ↦ g₁ y * (y : ℂ) ^ (k + 1) *
        Complex.exp (-((y : ℂ) ^ 2 * ((σii * (1 / 2) : ℝ) : ℂ))))
      (fun z : ℝ ↦ g₂ z * (z : ℂ) ^ (k + 1) *
        Complex.exp (-((z : ℂ) ^ 2 * ((σjj * (1 / 2) : ℝ) : ℂ)))),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [term]
    have hexp_add : Complex.exp (-((p.1 : ℂ) ^ 2 * ((σii * (1 / 2) : ℝ) : ℂ))) *
          Complex.exp (-((p.2 : ℂ) ^ 2 * ((σjj * (1 / 2) : ℝ) : ℂ))) =
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (σii : ℂ) + (p.2 : ℂ) ^ 2 * (σjj : ℂ)) / 2)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hneg_pow : (-((p.1 : ℂ) * (p.2 : ℂ) * (σij : ℂ))) ^ (k + 1) =
        (-1 : ℂ) ^ (k + 1) * (p.1 : ℂ) ^ (k + 1) * (p.2 : ℂ) ^ (k + 1) * (σij : ℂ) ^ (k + 1) := by
      rw [← neg_one_mul, mul_pow, mul_pow, mul_pow]; ring
    rw [hneg_pow, ← hexp_add]
    ring
  rw [hfactor]
  simp only [fourierGStar_def, fourierFStar_def]
  have hi_sq : (-Complex.I) ^ (k + 1) * (-Complex.I) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) := by
    rw [← mul_pow]
    congr 1
    calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  have h4pi : (4 * (Real.pi : ℂ) ^ 2)⁻¹ =
      (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ := by
    field_simp; ring
  rw [← hi_sq, h4pi]
  ring

/-- Combined **Theorem `\ref{thm.trans}`** on `transformedCovPair` (`paper.tex`, lines 578–584):
for `f_i, f_j ∈ L²(ℝ)` with `L²(ℝ)` inverse Fourier transforms `g_i, g_j` bounded by `N₁, N₂`
(zero `L¹` assumption on `g_i, g_j`) and `0 < σ_{ii} σ_{jj} - σ_{ij}^2`,
`τ_{ij} = ∑_{k ≥ 1} G^*_{kij}(1/2) σ_{ij}^k / k!`. -/
theorem transformedCovPair_eq_tsum_fourierGStar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℂ}
    (hf₁ : MemLp (fun x : ℝ ↦ (f₁ x : ℂ)) 2 volume)
    (hf₂ : MemLp (fun x : ℝ ↦ (f₂ x : ℂ)) 2 volume)
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (hfg₁ : angularFourierL2 (hg₁.toLp g₁) = hf₁.toLp (fun x : ℝ ↦ (f₁ x : ℂ)))
    (hfg₂ : angularFourierL2 (hg₂.toLp g₂) = hf₂.toLp (fun x : ℝ ↦ (f₂ x : ℂ)))
    {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hg₁_bd : ∀ y : ℝ, ‖g₁ y‖ ≤ N₁) (hg₂_bd : ∀ z : ℝ, ‖g₂ z‖ ≤ N₂) :
    (transformedCovPair S i j f₁ f₂ : ℂ) =
      ∑' k : ℕ, fourierGStar (k + 1) g₁ g₂ (S i i) (S j j) (1 / 2) *
        (S i j : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
  have hii : 0 < S i i := by
    by_contra hle
    have h0 : S i i = 0 := le_antisymm (not_lt.mp hle) (hS.diag_nonneg (i := i))
    rw [h0, zero_mul, zero_sub] at hdet
    linarith [sq_nonneg (S i j)]
  have hjj : 0 < S j j := by
    by_contra hle
    have h0 : S j j = 0 := le_antisymm (not_lt.mp hle) (hS.diag_nonneg (i := j))
    rw [h0, mul_zero, zero_sub] at hdet
    linarith [sq_nonneg (S i j)]
  rw [transformedCovPair_eq_fourier_integral hS hdet hf₁ hf₂ hg₁ hg₂ hfg₁ hfg₂,
    fourierIntegral_eq_tsum_fourierGStar hN₁ hN₂ hii hjj hdet hg₁.aestronglyMeasurable
      hg₂.aestronglyMeasurable hg₁_bd hg₂_bd]

/-! ### 4. Compact Support Agreement (`F^*_{kj} = F_{kj}`) and Paley–Wiener -/

private lemma hasDerivAt_fourierMoment_of_compactSupport {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0) (m : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ m *
        ∫ y : ℝ, g y * (y : ℂ) ^ m * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)))
      ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ (m + 1) *
        ∫ y : ℝ, g y * (y : ℂ) ^ (m + 1) * Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) x := by
  have _ := hR
  let F : ℝ → ℝ → ℂ := fun t y ↦
    g y * (y : ℂ) ^ m * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t y ↦
    g y * (y : ℂ) ^ m * (Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) * (-Complex.I * (y : ℂ)))
  have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun _ ↦
      (hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)
  have hF_int : Integrable (F x) volume := by
    refine (hg.norm.const_mul (R ^ m)).mono'
      ((hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)) (.of_forall fun y ↦ ?_)
    by_cases hy : |y| ≤ R
    · have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show -Complex.I * (x : ℂ) * (y : ℂ) = ((-(x * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]
      calc ‖g y‖ * |y| ^ m ≤ ‖g y‖ * R ^ m := by gcongr
        _ = R ^ m * ‖g y‖ := mul_comm _ _
    · simp [F, hsupp y (lt_of_not_ge hy)]
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    (hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)
  have hbound : ∀ᵐ (y : ℝ) ∂volume, ∀ t ∈ Metric.ball x 1, ‖F' t y‖ ≤ R ^ (m + 1) * ‖g y‖ := by
    refine Eventually.of_forall fun y t _ ↦ ?_
    by_cases hy : |y| ≤ R
    · have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show -Complex.I * (t : ℂ) * (y : ℂ) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [F', norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        norm_neg, one_mul, hexp]
      calc ‖g y‖ * |y| ^ m * |y| = ‖g y‖ * |y| ^ (m + 1) := by rw [pow_succ]; ring
        _ ≤ ‖g y‖ * R ^ (m + 1) := by gcongr
        _ = R ^ (m + 1) * ‖g y‖ := mul_comm _ _
    · simp [F', hsupp y (lt_of_not_ge hy)]
  have hdiff : ∀ᵐ (y : ℝ) ∂volume, ∀ t ∈ Metric.ball x 1, HasDerivAt (F · y) (F' t y) t :=
    Eventually.of_forall fun y t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (y : ℂ))
          (-Complex.I * (y : ℂ)) t := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)).mul_const
          (y : ℂ)
        simpa using h1
      exact (hlin.cexp.const_mul (g y * (y : ℂ) ^ m))
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas hbound
    (hg.norm.const_mul (R ^ (m + 1))) hdiff).2
  refine (hint_deriv.const_mul ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ m)).congr_deriv ?_
  dsimp only [F']
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [pow_succ, pow_succ]
  ring

/-- Differentiation formula for compactly supported `g ∈ L¹(ℝ, ℂ)` (Section 4.1, lines 598–600):
`iteratedDeriv n (fun x ↦ (angularFourierScaled g x).re) 0 =`
`((2π)⁻¹ * (-i)^n * ∫ g(y) y^n dy).re`. -/
theorem iteratedDeriv_re_angularFourierScaled_zero {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ (angularFourierScaled g x).re) 0 =
      ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ n * ∫ y : ℝ, g y * (y : ℂ) ^ n).re := by
  let Φ : ℕ → ℝ → ℂ := fun m x ↦
    (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ m *
      ∫ y : ℝ, g y * (y : ℂ) ^ m * Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))
  have hiter : ∀ m : ℕ, iteratedDeriv m (fun x : ℝ ↦ (angularFourierScaled g x).re) =
      fun x : ℝ ↦ (Φ m x).re := by
    intro m
    induction m with
    | zero =>
      ext x
      simp [Φ, angularFourierScaled_apply]
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_fourierMoment_of_compactSupport hR hg hsupp m x)).deriv
  rw [hiter n]
  simp [Φ]

private lemma fourierMoment_im_eq_zero_of_compactSupport {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0)
    {f : ℝ → ℝ} (hf_eq : ∀ x : ℝ, angularFourierScaled g x = (f x : ℂ)) (n : ℕ) :
    ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ n * ∫ y : ℝ, g y * (y : ℂ) ^ n).im = 0 := by
  let Φ : ℕ → ℝ → ℂ := fun m x ↦
    (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ m *
      ∫ y : ℝ, g y * (y : ℂ) ^ m * Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))
  have hΦ_im : ∀ (m : ℕ) (t : ℝ), (Φ m t).im = 0 := by
    intro m
    induction m with
    | zero =>
      intro t
      have h0 : Φ 0 t = angularFourierScaled g t := by
        simp [Φ, angularFourierScaled_apply]
      rw [h0, hf_eq t, Complex.ofReal_im]
    | succ m ih =>
      intro t
      have hd1 : HasDerivAt (fun s : ℝ ↦ (Φ m s).im) ((Φ (m + 1) t).im) t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_fourierMoment_of_compactSupport hR hg hsupp m t)
      have hd0 : HasDerivAt (fun s : ℝ ↦ (Φ m s).im) 0 t := by
        simpa only [ih] using hasDerivAt_const t (0 : ℝ)
      exact hd1.unique hd0
  simpa [Φ] using hΦ_im n 0

private lemma summable_fourierFStar_series_of_compactSupport {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0) (k : ℕ) (x : ℝ) :
    Summable (fun u : ℕ ↦
      (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k *
        ∫ y : ℝ, g y * (y : ℂ) ^ k *
          ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ))) := by
  have _ := hR
  have hbase : Summable fun u : ℕ ↦
      ∫ y : ℝ, g y * (y : ℂ) ^ k *
        ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ)) := by
    have hexp := (Real.summable_pow_div_factorial (|x| * R ^ 2)).mul_left
      (R ^ k * ∫ y : ℝ, ‖g y‖)
    refine hexp.of_norm_bounded fun u ↦ (norm_integral_le_integral_norm _).trans ?_
    have hbd : ∀ y : ℝ,
        ‖g y * (y : ℂ) ^ k * ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ))‖ ≤
          (R ^ k * ((|x| * R ^ 2) ^ u / (u.factorial : ℝ))) * ‖g y‖ := fun y ↦ by
      by_cases hy : |y| ≤ R
      · simp only [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, abs_neg]
        calc ‖g y‖ * |y| ^ k * ((|x| * |y| ^ 2) ^ u / (u.factorial : ℝ))
            ≤ ‖g y‖ * R ^ k * ((|x| * R ^ 2) ^ u / (u.factorial : ℝ)) := by gcongr
          _ = (R ^ k * ((|x| * R ^ 2) ^ u / (u.factorial : ℝ))) * ‖g y‖ := by ring
      · simp [hsupp y (lt_of_not_ge hy)]
    refine (integral_mono_ae ((hg.norm.const_mul _).mono'
      (((hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)).norm)
      (.of_forall fun y ↦ (norm_norm _).le.trans (hbd y)))
      (hg.norm.const_mul _) (.of_forall hbd)).trans_eq ?_
    rw [integral_const_mul]
    ring
  exact hbase.mul_left _

private lemma fourierFStar_eq_tsum_of_compactSupport {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0) (k : ℕ) (x : ℝ) :
    fourierFStar k g x =
      ∑' u : ℕ, (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k *
        ∫ y : ℝ, g y * (y : ℂ) ^ k *
          ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ)) := by
  have _ := hR
  let T : ℕ → ℝ → ℂ := fun u y ↦
    g y * (y : ℂ) ^ k * ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ))
  have hT_bd : ∀ u : ℕ, ∀ y : ℝ,
      ‖T u y‖ ≤ (R ^ k * ((|x| * R ^ 2) ^ u / (u.factorial : ℝ))) * ‖g y‖ := fun u y ↦ by
    by_cases hy : |y| ≤ R
    · simp only [T, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, abs_neg]
      calc ‖g y‖ * |y| ^ k * ((|x| * |y| ^ 2) ^ u / (u.factorial : ℝ))
          ≤ ‖g y‖ * R ^ k * ((|x| * R ^ 2) ^ u / (u.factorial : ℝ)) := by gcongr
        _ = (R ^ k * ((|x| * R ^ 2) ^ u / (u.factorial : ℝ))) * ‖g y‖ := by ring
    · simp [T, hsupp y (lt_of_not_ge hy)]
  have hT_int : ∀ u : ℕ, Integrable (T u) volume := fun u ↦
    (hg.norm.const_mul _).mono'
      ((hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)) (.of_forall (hT_bd u))
  have hT_sum : Summable fun u : ℕ ↦ ∫ y : ℝ, ‖T u y‖ := by
    have hexp := (Real.summable_pow_div_factorial (|x| * R ^ 2)).mul_left
      (R ^ k * ∫ y : ℝ, ‖g y‖)
    refine hexp.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun u ↦ ?_
    refine (integral_mono_ae (hT_int u).norm (hg.norm.const_mul _)
      (.of_forall (hT_bd u))).trans_eq ?_
    rw [integral_const_mul]
    ring
  rw [fourierFStar_def]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hT_int hT_sum
  have hpt : (fun y : ℝ ↦ ∑' u : ℕ, T u y) =
      fun y : ℝ ↦ g y * (y : ℂ) ^ k * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))) := by
    ext y
    dsimp only [T]
    rw [tsum_mul_left,
      (NormedSpace.expSeries_div_hasSum_exp (((-x : ℝ) : ℂ) * (y : ℂ) ^ 2)).tsum_eq,
      ← Complex.exp_eq_exp_ℂ]
    congr 2; push_cast; ring
  rw [← hpt, ← hswap, ← tsum_mul_left]

private lemma fourierFStar_series_term_eq (g : ℝ → ℂ) (k u : ℕ) (x : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k *
        (∫ y : ℝ, g y * (y : ℂ) ^ k *
          ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ))) =
      (((x ^ u * (u.factorial : ℝ)⁻¹ : ℝ) : ℂ)) *
        ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ (2 * u + k) *
          ∫ y : ℝ, g y * (y : ℂ) ^ (2 * u + k)) := by
  have hi : (-Complex.I) ^ (2 * u + k) = (-Complex.I) ^ k * ((-1 : ℂ)) ^ u := by
    rw [pow_add, pow_mul, mul_comm]
    congr 2
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  have hlhs : (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k *
        (∫ y : ℝ, g y * (y : ℂ) ^ k *
          ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ))) =
      ∫ y : ℝ, ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ k) *
        (g y * (y : ℂ) ^ k *
          ((((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u / (u.factorial : ℂ))) :=
    (integral_const_mul _ _).symm
  have hrhs : (((x ^ u * (u.factorial : ℝ)⁻¹ : ℝ) : ℂ)) *
        ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ (2 * u + k) *
          ∫ y : ℝ, g y * (y : ℂ) ^ (2 * u + k)) =
      ∫ y : ℝ, ((((x ^ u * (u.factorial : ℝ)⁻¹ : ℝ) : ℂ)) *
        ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ (2 * u + k))) *
        (g y * (y : ℂ) ^ (2 * u + k)) := by
    rw [← mul_assoc, ← integral_const_mul]
  rw [hlhs, hrhs]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hy_pow : (y : ℂ) ^ (2 * u + k) = (y : ℂ) ^ k * ((y : ℂ) ^ 2) ^ u := by
    rw [add_comm, pow_add, pow_mul]
  have hx_pow : (((-x : ℝ) : ℂ) * (y : ℂ) ^ 2) ^ u =
      (x : ℂ) ^ u * (-1 : ℂ) ^ u * ((y : ℂ) ^ 2) ^ u := by
    rw [show ((-x : ℝ) : ℂ) * (y : ℂ) ^ 2 = (x : ℂ) * (-1 : ℂ) * (y : ℂ) ^ 2 by
      push_cast; ring, mul_pow, mul_pow]
  rw [hi, hy_pow, hx_pow]
  push_cast
  ring

/-- Vanishing imaginary part `(fourierFStar k g x).im = 0` for compactly supported `g ∈ L¹(ℝ, ℂ)`
whose Fourier transform `angularFourierScaled g` is real-valued on `ℝ`. -/
theorem fourierFStar_im_eq_zero_of_compactSupport {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0)
    {f : ℝ → ℝ} (hf_eq : ∀ x : ℝ, angularFourierScaled g x = (f x : ℂ))
    (k : ℕ) (x : ℝ) :
    (fourierFStar k g x).im = 0 := by
  have hsum_c := summable_fourierFStar_series_of_compactSupport hR hg hsupp k x
  have htsum_eq := fourierFStar_eq_tsum_of_compactSupport hR hg hsupp k x
  have hmap := Complex.imCLM.map_tsum hsum_c
  simp only [Complex.imCLM_apply] at hmap
  rw [htsum_eq, hmap]
  refine (tsum_congr fun u ↦ ?_).trans tsum_zero
  rw [fourierFStar_series_term_eq g k u x, Complex.im_ofReal_mul,
    fourierMoment_im_eq_zero_of_compactSupport hR hg hsupp hf_eq (2 * u + k), mul_zero]

/-- Compact-support agreement `F^*_{kj}(x) = F_{kj}(x)` as complex numbers
(Section 4.1, lines 606–610). -/
theorem fourierFStar_eq_smoothF_of_compactSupport {g : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : Integrable g volume) (hsupp : ∀ y : ℝ, R < |y| → g y = 0)
    {f : ℝ → ℝ} (hf_eq : ∀ x : ℝ, angularFourierScaled g x = (f x : ℂ))
    (k : ℕ) (x : ℝ) :
    (smoothF k f x : ℂ) = fourierFStar k g x := by
  have hfeq : f = fun t : ℝ ↦ (angularFourierScaled g t).re := funext fun t ↦ by
    rw [hf_eq t, Complex.ofReal_re]
  have hre_eq : smoothF k f x = (fourierFStar k g x).re := by
    have hsum_c := summable_fourierFStar_series_of_compactSupport hR hg hsupp k x
    have htsum_eq := fourierFStar_eq_tsum_of_compactSupport hR hg hsupp k x
    have hmap := Complex.reCLM.map_tsum hsum_c
    simp only [Complex.reCLM_apply] at hmap
    rw [smoothF_def, htsum_eq, hmap]
    refine tsum_congr fun u ↦ ?_
    rw [hfeq, iteratedDeriv_re_angularFourierScaled_zero hR hg hsupp (2 * u + k),
      fourierFStar_series_term_eq g k u x, Complex.re_ofReal_mul]
    ring
  apply Complex.ext
  · rw [Complex.ofReal_re, hre_eq]
  · rw [Complex.ofReal_im, fourierFStar_im_eq_zero_of_compactSupport hR hg hsupp hf_eq k x]

/-- Compact-support agreement `G^*_{kij}(x) = G_{kij}(x)` as complex numbers
(Section 4.1, lines 608–610). -/
theorem fourierGStar_eq_smoothG_of_compactSupport
    {g₁ g₂ : ℝ → ℂ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hsupp₁ : ∀ y : ℝ, R₁ < |y| → g₁ y = 0) (hsupp₂ : ∀ z : ℝ, R₂ < |z| → g₂ z = 0)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁_eq : ∀ x : ℝ, angularFourierScaled g₁ x = (f₁ x : ℂ))
    (hf₂_eq : ∀ x : ℝ, angularFourierScaled g₂ x = (f₂ x : ℂ))
    (k : ℕ) (σii σjj x : ℝ) :
    (smoothG k f₁ f₂ σii σjj x : ℂ) = fourierGStar k g₁ g₂ σii σjj x := by
  rw [smoothG_def, fourierGStar_def, Complex.ofReal_mul,
    fourierFStar_eq_smoothF_of_compactSupport hR₁ hg₁ hsupp₁ hf₁_eq k (σii * x),
    fourierFStar_eq_smoothF_of_compactSupport hR₂ hg₂ hsupp₂ hf₂_eq k (σjj * x)]

/-- Paley–Wiener equivalence (Section 4.1, lines 615–616): a continuous function `f : ℝ → ℂ` is
`σ`-band-limited (its Fourier transform is supported in `[-σ, σ]`) iff `f ∈ L²(ℝ)` and `f` extends
to an entire function of exponential type `σ`. -/
theorem paleyWiener_compactSupport_iff_entire_exp_bound {σ : ℝ} (hσ : 0 ≤ σ)
    {f : ℝ → ℂ} (hf_cont : Continuous f) :
    IsBandLimited σ f ↔
      MemLp f 2 volume ∧
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F (x : ℂ) = f x) ∧
          ∃ C ≥ 0, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (σ * |z.im|) :=
  isBandLimited_continuous_iff_exists_entire_exp_bound hσ hf_cont


end Papers.arxiv_2407_00240
