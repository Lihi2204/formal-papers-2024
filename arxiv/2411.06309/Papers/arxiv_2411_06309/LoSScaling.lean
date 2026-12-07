module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v2), https://arxiv.org/abs/2411.06309v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2411_06309.LoSOptimization
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Line-of-Sight Scaling Laws, Central Limit Theorem, and Performance Metrics

This module formalizes the probabilistic Line-of-Sight (LoS) channel-gain scaling laws, the
Central Limit Theorem justification for i.i.d. uniform-phase steering vectors, exact proper
complex Gaussian moment and product-expectation derivations, closed-form relative gain difference
`η` and normalized suboptimal gain `ρ`, qualitative monotonicity and asymptotic properties, and
numerical benchmarks from Nerini–Gradoni–Clerckx (`arXiv:2411.06309v2`), all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_06309.uniformMeasure_zero_two_pi_eq_restrict_Ico`,
  `Papers.arxiv_2411_06309.isUniform_Ico_two_pi_iff_hasLaw`,
  `Papers.arxiv_2411_06309.integral_exp_I_mul_uniform_two_pi`,
  `Papers.arxiv_2411_06309.integral_mul_exp_I_mul_uniform_two_pi`,
  `Papers.arxiv_2411_06309.covMatrix_complexToRealEuclidean_mul_exp_I_mul`:
  unit-modulus uniform-phase `[0, 2π)` steering entries, zero mean, unit variance, zero
  pseudo-variance, and real 2D covariance `(1/2) I_2` of independent steering entry products.
* `Papers.arxiv_2411_06309.tendstoInDistribution_complexToRealEuclidean_losInnerProd`,
  `Papers.arxiv_2411_06309.tendstoInDistribution_losInnerProd_properComplexGaussian`,
  `Papers.arxiv_2411_06309.exists_iid_uniform_phase_clt_witness`,
  `Papers.arxiv_2411_06309.iIndepFun_losHopInnerProd`:
  Central Limit Theorem convergence of `(√N_I)⁻¹ ∑_{n < N_I} b_n a_n` to `CN(0, 1)`, unconditional
  joint realization on the canonical infinite product space, and mutual independence of the `L`
  hop scalar products under mutually independent steering vectors.
* `Papers.arxiv_2411_06309.integral_norm_properComplexGaussian_smul_one`,
  `Papers.arxiv_2411_06309.integral_norm_sq_properComplexGaussian_smul_one`,
  `Papers.arxiv_2411_06309.integral_losPhysicsGain_properComplexGaussian`,
  `Papers.arxiv_2411_06309.integral_losWidelyUsedGain_properComplexGaussian`,
  `Papers.arxiv_2411_06309.integral_losSuboptGain_add_properComplexGaussian`,
  `Papers.arxiv_2411_06309.integral_losSuboptGain_sub_properComplexGaussian`:
  genuine Bochner-integral derivations of `E[‖H‖^2]`, `E[‖H'‖^2]`, and `E[‖H^{Sub}‖^2]` against
  `properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`.
* `Papers.arxiv_2411_06309.relativeGainDiff`,
  `Papers.arxiv_2411_06309.normalizedSuboptGain`,
  `Papers.arxiv_2411_06309.losEta`, `Papers.arxiv_2411_06309.losRho`,
  `Papers.arxiv_2411_06309.relativeGainDiff_losExpectedGain_eq_losEta`,
  `Papers.arxiv_2411_06309.normalizedSuboptGain_losExpectedGain_add_eq_losRho`,
  `Papers.arxiv_2411_06309.normalizedSuboptGain_losExpectedGain_sub_eq_losRho`:
  closed-form relative difference `η` and normalized suboptimal gain `ρ` from integral ratios.
* `Papers.arxiv_2411_06309.losEta_pos`, `Papers.arxiv_2411_06309.losEta_strictAnti_right`,
  `Papers.arxiv_2411_06309.losEta_strictMono_left`,
  `Papers.arxiv_2411_06309.tendsto_losEta_atTop`,
  `Papers.arxiv_2411_06309.losRho_mem_Ioo`,
  `Papers.arxiv_2411_06309.integral_losGain_strict_chain`,
  `Papers.arxiv_2411_06309.losRho_strictAnti_left`,
  `Papers.arxiv_2411_06309.losRho_strictMono_right`,
  `Papers.arxiv_2411_06309.tendsto_losRho_atTop`,
  `Papers.arxiv_2411_06309.losEta_four_sixteen_gt_four`,
  `Papers.arxiv_2411_06309.losEta_four_oneTwoEight_gt`,
  `Papers.arxiv_2411_06309.abs_losRho_four_sixteen_sub_lt`,
  `Papers.arxiv_2411_06309.abs_losRho_four_oneTwoEight_sub_lt`:
  strict monotonicity, ordering of expected gains, asymptotic limits, and quantitative `L = 4`
  benchmarks.

## Source correspondence

* `main.tex`: Section VI (`\label{sec:gain-los}`, lines 728–766), and Section VIII-A
  (`\label{sec:results}`, lines
  946–1035),
  `\label{eq:rho2}`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2411_06309

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Uniform-Phase Steering Entries and Central Limit Theorem -/

section UniformPhaseAndCLT

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity

/-- On `[0, 2π)`, `TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)` coincides with Lebesgue
measure restricted to `Set.Ico 0 (2 * Real.pi)` normalized by `(2π)⁻¹`. -/
theorem uniformMeasure_zero_two_pi_eq_restrict_Ico :
    uniformMeasure 0 (2 * Real.pi) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  rw [uniformMeasure_eq_smul, sub_zero, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]

/-- Equivalence between `MeasureTheory.pdf.IsUniform Φ (Set.Ico 0 (2 * Real.pi)) P volume` and
`HasLaw Φ (uniformMeasure 0 (2 * Real.pi)) P`. -/
theorem isUniform_Ico_two_pi_iff_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Φ : Ω → ℝ) :
    pdf.IsUniform Φ (Set.Ico (0 : ℝ) (2 * Real.pi)) P volume ↔
      HasLaw Φ (uniformMeasure 0 (2 * Real.pi)) P := by
  have hcond :
      ProbabilityTheory.cond volume (Set.Ico (0 : ℝ) (2 * Real.pi)) =
        uniformMeasure 0 (2 * Real.pi) := by
    ext t ht
    rw [ProbabilityTheory.cond_apply measurableSet_Ico, Real.volume_Ico, sub_zero,
      uniformMeasure_zero_two_pi_eq_restrict_Ico, smul_apply, smul_eq_mul,
      Measure.restrict_apply ht, inter_comm]
  change HasLaw Φ (ProbabilityTheory.cond volume (Set.Ico (0 : ℝ) (2 * Real.pi))) P ↔ _
  rw [hcond]

/-- Exact vanishing of the unweighted phase integral `∫_{0}^{2π} exp(j θ) dθ = 0`. -/
theorem intervalIntegral_exp_I_mul_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ : ℂ)) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (x : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    have h2 := (h1.cexp).const_mul (-Complex.I)
    convert h2 using 1
    calc
      Complex.exp (Complex.I * (θ : ℂ))
          = (-Complex.I * Complex.I) * Complex.exp (Complex.I * (θ : ℂ)) := by simp
      _ = -Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) := by ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.ofReal_mul]
    exact Complex.exp_two_pi_mul_I
  rw [hper]
  simp

/-- Exact vanishing of the unweighted squared phase integral `∫_{0}^{2π} (exp(j θ))^2 dθ = 0`. -/
theorem intervalIntegral_exp_I_mul_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ ↦ (-Complex.I / 2) * (Complex.exp (Complex.I * (x : ℂ))) ^ 2)
        ((Complex.exp (Complex.I * (θ : ℂ))) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    have h2 := ((h1.cexp).pow 2).const_mul (-Complex.I / 2)
    convert h2 using 1
    have hI : (-Complex.I / 2) * ((2 : ℂ) * Complex.I) = 1 := by
      calc
        (-Complex.I / 2) * ((2 : ℂ) * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by simp
    calc
      (Complex.exp (Complex.I * (θ : ℂ))) ^ 2
          = ((-Complex.I / 2) * ((2 : ℂ) * Complex.I)) *
              (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 := by rw [hI, one_mul]
      _ = (-Complex.I / 2) *
            ((2 : ℕ) * (Complex.exp (Complex.I * (θ : ℂ))) ^ (2 - 1) *
              (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)) := by push_cast; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ))) ^ 2)
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.ofReal_mul]
    exact Complex.exp_two_pi_mul_I
  rw [hper]
  simp

/-- A unit-modulus complex random variable `exp(j Φ)` with uniform phase `Φ ~ Unif(0, 2π)` has
exact mean `0`. -/
theorem integral_exp_I_mul_uniform_two_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → ℝ} (hΦ : HasLaw Φ (uniformMeasure 0 (2 * Real.pi)) P) :
    ∫ ω, Complex.exp (Complex.I * (Φ ω : ℂ)) ∂P = 0 := by
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
  rw [← integral_map hΦ.aemeasurable hcont.aestronglyMeasurable, hΦ.map_eq,
    integral_uniformMeasure two_pi_pos.le, intervalIntegral_exp_I_mul_two_pi, smul_zero]

/-- Every phase-exponential random variable `exp(j Φ)` has unit second moment
`E[|exp(j Φ)|^2] = 1` on any probability space. -/
theorem integral_norm_exp_I_mul_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Φ : Ω → ℝ) :
    ∫ ω, ‖Complex.exp (Complex.I * (Φ ω : ℂ))‖ ^ 2 ∂P = 1 := by
  have hnorm (ω : Ω) : ‖Complex.exp (Complex.I * (Φ ω : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (Φ ω)
  simp [hnorm]

/-- A unit-modulus complex random variable `exp(j Φ)` with uniform phase `Φ ~ Unif(0, 2π)` has
zero pseudo-variance `E[(exp(j Φ))^2] = 0` (circularly symmetric second-order moments). -/
theorem integral_exp_I_mul_sq_uniform_two_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → ℝ} (hΦ : HasLaw Φ (uniformMeasure 0 (2 * Real.pi)) P) :
    ∫ ω, (Complex.exp (Complex.I * (Φ ω : ℂ))) ^ 2 ∂P = 0 := by
  have hcont : Continuous (fun θ : ℝ ↦ (Complex.exp (Complex.I * (θ : ℂ))) ^ 2) := by fun_prop
  rw [← integral_map hΦ.aemeasurable hcont.aestronglyMeasurable, hΦ.map_eq,
    integral_uniformMeasure two_pi_pos.le, intervalIntegral_exp_I_mul_sq_two_pi, smul_zero]

private lemma memLp_of_unit_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℂ} (hW : AEMeasurable W P) (hnorm : ∀ ω, ‖W ω‖ = 1)
    (p : ℝ≥0∞) : MemLp W p P :=
  MemLp.of_bound hW.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by rw [hnorm ω])

private lemma mean_and_covMatrix_complexToRealEuclidean_of_proper_unit {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℂ}
    (hW : AEMeasurable W P) (hnorm : ∀ ω, ‖W ω‖ = 1) (hmean : ∫ ω, W ω ∂P = 0)
    (hpseudo : ∫ ω, (W ω) ^ 2 ∂P = 0) :
    let X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun ω ↦ complexToRealEuclidean (Fin 1) (fun _ ↦ W ω)
    (∫ ω, X ω ∂P = 0) ∧
      TauCeti.covMatrix (P.map X) =
        complexGaussianRealCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro X
  have hWLp1 : Integrable W P := (memLp_of_unit_norm hW hnorm 1).integrable le_rfl
  have hWsqLp1 : Integrable (fun ω ↦ (W ω) ^ 2) P :=
    Integrable.of_bound ((hW.pow_const 2).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [norm_pow, hnorm ω, one_pow])
  have hre_Lp2 : MemLp (fun ω ↦ (W ω).re) 2 P :=
    MemLp.of_bound (Complex.continuous_re.measurable.comp_aemeasurable hW).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm (W ω)).trans_eq (hnorm ω))
  have him_Lp2 : MemLp (fun ω ↦ (W ω).im) 2 P :=
    MemLp.of_bound (Complex.continuous_im.measurable.comp_aemeasurable hW).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm (W ω)).trans_eq (hnorm ω))
  have hre_mean : ∫ ω, (W ω).re ∂P = 0 := by
    have h := Complex.reCLM.integral_comp_comm hWLp1
    simp only [Complex.reCLM_apply, hmean, Complex.zero_re] at h; exact h
  have him_mean : ∫ ω, (W ω).im ∂P = 0 := by
    have h := Complex.imCLM.integral_comp_comm hWLp1
    simp only [Complex.imCLM_apply, hmean, Complex.zero_im] at h; exact h
  have hsum_sq : ∫ ω, (W ω).re ^ 2 ∂P + ∫ ω, (W ω).im ^ 2 ∂P = 1 := by
    rw [← integral_add hre_Lp2.integrable_sq him_Lp2.integrable_sq]
    have hpt (ω : Ω) : (W ω).re ^ 2 + (W ω).im ^ 2 = 1 := by
      have hns := Complex.normSq_eq_norm_sq (W ω)
      rw [hnorm ω, one_pow, Complex.normSq_apply] at hns; linarith
    simp [hpt]
  have hdiff_sq : ∫ ω, (W ω).re ^ 2 ∂P - ∫ ω, (W ω).im ^ 2 ∂P = 0 := by
    rw [← integral_sub hre_Lp2.integrable_sq him_Lp2.integrable_sq]
    have hpt : (fun ω ↦ (W ω).re ^ 2 - (W ω).im ^ 2) = fun ω ↦ ((W ω) ^ 2).re := by
      ext ω; simp [sq]
    rw [hpt]
    have h := Complex.reCLM.integral_comp_comm hWsqLp1
    simp only [Complex.reCLM_apply, hpseudo, Complex.zero_re] at h; exact h
  have hprod_reim : ∫ ω, (W ω).re * (W ω).im ∂P = 0 := by
    have h2 : ∫ ω, ((W ω) ^ 2).im ∂P = 0 := by
      have h := Complex.imCLM.integral_comp_comm hWsqLp1
      simp only [Complex.imCLM_apply, hpseudo, Complex.zero_im] at h; exact h
    have hpt : (fun ω ↦ ((W ω) ^ 2).im) = fun ω ↦ 2 * ((W ω).re * (W ω).im) := by
      ext ω; simp [sq]; ring
    rw [hpt, integral_const_mul] at h2; linarith
  have hre2_val : ∫ ω, (W ω).re ^ 2 ∂P = 2⁻¹ := by linarith
  have him2_val : ∫ ω, (W ω).im ^ 2 ∂P = 2⁻¹ := by linarith
  let c1 : ℂ →L[ℝ] Fin 1 → ℂ := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℂ
  let L1 := (complexToRealEuclidean (Fin 1)).toContinuousLinearMap.comp c1
  have hXLp2 : MemLp X 2 P := L1.comp_memLp' (memLp_of_unit_norm hW hnorm 2)
  have hXmean : ∫ ω, X ω ∂P = 0 := by
    have h := L1.integral_comp_comm hWLp1
    simp only [L1, ContinuousLinearMap.comp_apply, hmean, map_zero] at h; exact h
  refine ⟨hXmean, ?_⟩
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rw [covMatrix_map_apply hXLp2]
  · simp only [X, complexToRealEuclidean_apply, Sum.elim_inl,
      complexGaussianRealCovariance_inl_inl, Matrix.one_apply_eq, Complex.one_re]
    rw [covariance_eq_sub hre_Lp2 hre_Lp2]
    simp only [Pi.mul_apply, ← sq, hre2_val, hre_mean]; ring
  · simp only [X, complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
      complexGaussianRealCovariance_inl_inr, Matrix.one_apply_eq, Complex.one_im]
    rw [covariance_eq_sub hre_Lp2 him_Lp2]
    simp only [Pi.mul_apply, hprod_reim, hre_mean, him_mean]; ring
  · simp only [X, complexToRealEuclidean_apply, Sum.elim_inr, Sum.elim_inl,
      complexGaussianRealCovariance_inr_inl, Matrix.one_apply_eq, Complex.one_im]
    rw [covariance_comm, covariance_eq_sub hre_Lp2 him_Lp2]
    simp only [Pi.mul_apply, hprod_reim, hre_mean, him_mean]; ring
  · simp only [X, complexToRealEuclidean_apply, Sum.elim_inr,
      complexGaussianRealCovariance_inr_inr, Matrix.one_apply_eq, Complex.one_re]
    rw [covariance_eq_sub him_Lp2 him_Lp2]
    simp only [Pi.mul_apply, ← sq, him2_val, him_mean]; ring

/-- The product `exp(j Φ_b) * exp(j Φ_a)` of two independent uniform-phase `[0, 2π)` steering
entries has unit modulus, mean `0`, second moment (complex variance) `1`, and pseudo-variance
`0`. -/
theorem integral_mul_exp_I_mul_uniform_two_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φ_b Φ_a : Ω → ℝ}
    (hΦ_b : HasLaw Φ_b (uniformMeasure 0 (2 * Real.pi)) P)
    (hΦ_a : HasLaw Φ_a (uniformMeasure 0 (2 * Real.pi)) P)
    (hindep : IndepFun Φ_b Φ_a P) :
    (∀ ω, ‖Complex.exp (Complex.I * (Φ_b ω : ℂ)) * Complex.exp (Complex.I * (Φ_a ω : ℂ))‖ = 1) ∧
      (∫ ω, Complex.exp (Complex.I * (Φ_b ω : ℂ)) * Complex.exp (Complex.I * (Φ_a ω : ℂ)) ∂P =
        0) ∧
      (∫ ω, ‖Complex.exp (Complex.I * (Φ_b ω : ℂ)) *
        Complex.exp (Complex.I * (Φ_a ω : ℂ))‖ ^ 2 ∂P = 1) ∧
      (∫ ω, (Complex.exp (Complex.I * (Φ_b ω : ℂ)) *
        Complex.exp (Complex.I * (Φ_a ω : ℂ))) ^ 2 ∂P = 0) := by
  have hnorm (ω : Ω) :
      ‖Complex.exp (Complex.I * (Φ_b ω : ℂ)) * Complex.exp (Complex.I * (Φ_a ω : ℂ))‖ = 1 := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf1 : Measurable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
  have hf2 : Measurable (fun θ : ℝ ↦ (Complex.exp (Complex.I * (θ : ℂ))) ^ 2) := by fun_prop
  have hind1 := hindep.comp hf1 hf1
  have hind2 := hindep.comp hf2 hf2
  have hmean :
      ∫ ω, Complex.exp (Complex.I * (Φ_b ω : ℂ)) * Complex.exp (Complex.I * (Φ_a ω : ℂ)) ∂P =
        0 := by
    have h := hind1.integral_mul_eq_mul_integral
      (hf1.comp_aemeasurable hΦ_b.aemeasurable).aestronglyMeasurable
      (hf1.comp_aemeasurable hΦ_a.aemeasurable).aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp_apply, integral_exp_I_mul_uniform_two_pi hΦ_b,
      integral_exp_I_mul_uniform_two_pi hΦ_a, zero_mul] at h
    exact h
  have hpseudo :
      ∫ ω, (Complex.exp (Complex.I * (Φ_b ω : ℂ)) *
        Complex.exp (Complex.I * (Φ_a ω : ℂ))) ^ 2 ∂P = 0 := by
    have hpt :
        (fun ω ↦ (Complex.exp (Complex.I * (Φ_b ω : ℂ)) *
          Complex.exp (Complex.I * (Φ_a ω : ℂ))) ^ 2) =
        (fun ω ↦ (Complex.exp (Complex.I * (Φ_b ω : ℂ))) ^ 2 *
          (Complex.exp (Complex.I * (Φ_a ω : ℂ))) ^ 2) := by
      ext ω; exact mul_pow _ _ 2
    rw [hpt]
    have h := hind2.integral_mul_eq_mul_integral
      (hf2.comp_aemeasurable hΦ_b.aemeasurable).aestronglyMeasurable
      (hf2.comp_aemeasurable hΦ_a.aemeasurable).aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp_apply, integral_exp_I_mul_sq_uniform_two_pi hΦ_b,
      integral_exp_I_mul_sq_uniform_two_pi hΦ_a, zero_mul] at h
    exact h
  refine ⟨hnorm, hmean, ?_, hpseudo⟩
  simp_rw [hnorm]
  simp

/-- The real 2D Euclidean representation of the product `exp(j Φ_b) * exp(j Φ_a)` of two
independent uniform-phase `[0, 2π)` steering entries has mean `0` and covariance matrix
`(2⁻¹ : ℝ) • 1 = complexGaussianRealCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ)`. -/
theorem covMatrix_complexToRealEuclidean_mul_exp_I_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ_b Φ_a : Ω → ℝ}
    (hΦ_b : HasLaw Φ_b (uniformMeasure 0 (2 * Real.pi)) P)
    (hΦ_a : HasLaw Φ_a (uniformMeasure 0 (2 * Real.pi)) P)
    (hindep : IndepFun Φ_b Φ_a P) :
    let X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun ω ↦ complexToRealEuclidean (Fin 1)
        (fun _ ↦ Complex.exp (Complex.I * (Φ_b ω : ℂ)) * Complex.exp (Complex.I * (Φ_a ω : ℂ)))
    (∫ ω, X ω ∂P = 0) ∧
      TauCeti.covMatrix (P.map X) =
        complexGaussianRealCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      complexGaussianRealCovariance (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
  intro X
  obtain ⟨hnorm, hmean, _, hpseudo⟩ := integral_mul_exp_I_mul_uniform_two_pi hΦ_b hΦ_a hindep
  have hf : Measurable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
  have hW : AEMeasurable
      (fun ω ↦ Complex.exp (Complex.I * (Φ_b ω : ℂ)) * Complex.exp (Complex.I * (Φ_a ω : ℂ))) P :=
    (hf.comp_aemeasurable hΦ_b.aemeasurable).mul (hf.comp_aemeasurable hΦ_a.aemeasurable)
  obtain ⟨hXmean, hXcov⟩ :=
    mean_and_covMatrix_complexToRealEuclidean_of_proper_unit hW hnorm hmean hpseudo
  refine ⟨hXmean, hXcov, ?_⟩
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv]

/-- **Central Limit Theorem for normalized LoS steering inner products (real 2D Euclidean form)**:
for an i.i.d. sequence of independent uniform-phase `[0, 2π)` steering pairs `(Φ_b n, Φ_a n)`,
the `(√N_I)⁻¹`-normalized inner product `(√N_I)⁻¹ • ∑_{n < N_I} exp(j Φ_b n) exp(j Φ_a n)` mapped
via `complexToRealEuclidean (Fin 1)` converges in distribution as `N_I → ∞` to `CN(0, 1)`. -/
theorem tendstoInDistribution_complexToRealEuclidean_losInnerProd {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Φ_b Φ_a : ℕ → Ω → ℝ} {Z : Ω' → Fin 1 → ℂ}
    (hindep_seq : iIndepFun (fun n ω ↦ (Φ_b n ω, Φ_a n ω)) P)
    (hΦ_b : ∀ n, HasLaw (Φ_b n) (uniformMeasure 0 (2 * Real.pi)) P)
    (hΦ_a : ∀ n, HasLaw (Φ_a n) (uniformMeasure 0 (2 * Real.pi)) P)
    (hindep_ab : ∀ n, IndepFun (Φ_b n) (Φ_a n) P)
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P') :
    TendstoInDistribution
      (fun (N_I : ℕ) ω ↦ complexToRealEuclidean (Fin 1) (fun _ ↦
        (Real.sqrt (N_I : ℝ))⁻¹ • ∑ n ∈ Finset.range N_I,
          Complex.exp (Complex.I * (Φ_b n ω : ℂ)) * Complex.exp (Complex.I * (Φ_a n ω : ℂ))))
      atTop (fun ω' ↦ complexToRealEuclidean (Fin 1) (Z ω')) (fun _ ↦ P) P' := by
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun p ↦
    complexToRealEuclidean (Fin 1)
      (fun _ ↦ Complex.exp (Complex.I * (p.1 : ℂ)) * Complex.exp (Complex.I * (p.2 : ℂ)))
  have hg_cont : Continuous g := by
    dsimp [g]
    exact (complexToRealEuclidean (Fin 1)).continuous.comp
      (continuous_pi fun _ ↦ by fun_prop)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := fun n ω ↦ g (Φ_b n ω, Φ_a n ω)
  have hX_indep : iIndepFun X P := hindep_seq.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
  have hpair_law (n : ℕ) :
      P.map (fun ω ↦ (Φ_b n ω, Φ_a n ω)) =
        (uniformMeasure 0 (2 * Real.pi)).prod (uniformMeasure 0 (2 * Real.pi)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hΦ_b n).aemeasurable (hΦ_a n).aemeasurable).mp
      (hindep_ab n), (hΦ_b n).map_eq, (hΦ_a n).map_eq]
  have hX_ident (n : ℕ) : IdentDistrib (X n) (X 0) P P := by
    have hpair_id : IdentDistrib (fun ω ↦ (Φ_b n ω, Φ_a n ω))
        (fun ω ↦ (Φ_b 0 ω, Φ_a 0 ω)) P P :=
      ⟨(hΦ_b n).aemeasurable.prodMk (hΦ_a n).aemeasurable,
        (hΦ_b 0).aemeasurable.prodMk (hΦ_a 0).aemeasurable, by rw [hpair_law n, hpair_law 0]⟩
    exact hpair_id.comp hg_cont.measurable
  obtain ⟨hX0_mean, hX0_cov, _⟩ :=
    covMatrix_complexToRealEuclidean_mul_exp_I_mul (hΦ_b 0) (hΦ_a 0) (hindep_ab 0)
  have hX0_Lp2 : MemLp (X 0) 2 P := by
    let c1 : ℂ →L[ℝ] Fin 1 → ℂ := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℂ
    have hf : Measurable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    have hW : AEMeasurable (fun ω ↦
        Complex.exp (Complex.I * (Φ_b 0 ω : ℂ)) * Complex.exp (Complex.I * (Φ_a 0 ω : ℂ))) P :=
      (hf.comp_aemeasurable (hΦ_b 0).aemeasurable).mul
        (hf.comp_aemeasurable (hΦ_a 0).aemeasurable)
    obtain ⟨hnorm, _, _, _⟩ :=
      integral_mul_exp_I_mul_uniform_two_pi (hΦ_b 0) (hΦ_a 0) (hindep_ab 0)
    exact ((complexToRealEuclidean (Fin 1)).toContinuousLinearMap.comp c1).comp_memLp'
      (memLp_of_unit_norm hW hnorm 2)
  have hZ_real : HasLaw (fun ω' ↦ complexToRealEuclidean (Fin 1) (Z ω'))
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P' := by
    have h := hZ.complexToRealEuclidean_properComplexGaussianMeasure
    rw [hX0_cov]
    simpa only [map_zero] using h
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hX_indep hX_ident hX0_Lp2 hZ_real
  refine hclt.congr (fun N_I ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  change (Real.sqrt (N_I : ℝ))⁻¹ • (∑ k ∈ Finset.range N_I, X k ω - (N_I : ℝ) • ∫ ω', X 0 ω' ∂P) =
    complexToRealEuclidean (Fin 1) _
  rw [hX0_mean, smul_zero, sub_zero]
  have hlin :
      (fun _ : Fin 1 ↦ (Real.sqrt (N_I : ℝ))⁻¹ • ∑ n ∈ Finset.range N_I,
        Complex.exp (Complex.I * (Φ_b n ω : ℂ)) * Complex.exp (Complex.I * (Φ_a n ω : ℂ))) =
      (Real.sqrt (N_I : ℝ))⁻¹ • ∑ n ∈ Finset.range N_I,
        (fun _ : Fin 1 ↦ Complex.exp (Complex.I * (Φ_b n ω : ℂ)) *
          Complex.exp (Complex.I * (Φ_a n ω : ℂ))) := by
    ext _; simp
  rw [hlin, map_smul, map_sum]

/-- **Central Limit Theorem for normalized LoS steering inner products (`CN(0, 1)` form)**:
for an i.i.d. sequence of independent uniform-phase `[0, 2π)` steering pairs `(Φ_b n, Φ_a n)`,
`(√N_I)⁻¹ • ∑_{n < N_I} exp(j Φ_b n) exp(j Φ_a n)` converges in distribution in `Fin 1 → ℂ`
directly to `properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)`. -/
theorem tendstoInDistribution_losInnerProd_properComplexGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ_b Φ_a : ℕ → Ω → ℝ}
    (hindep_seq : iIndepFun (fun n ω ↦ (Φ_b n ω, Φ_a n ω)) P)
    (hΦ_b : ∀ n, HasLaw (Φ_b n) (uniformMeasure 0 (2 * Real.pi)) P)
    (hΦ_a : ∀ n, HasLaw (Φ_a n) (uniformMeasure 0 (2 * Real.pi)) P)
    (hindep_ab : ∀ n, IndepFun (Φ_b n) (Φ_a n) P) :
    TendstoInDistribution
      (fun (N_I : ℕ) ω (_ : Fin 1) ↦
        (Real.sqrt (N_I : ℝ))⁻¹ • ∑ n ∈ Finset.range N_I,
          Complex.exp (Complex.I * (Φ_b n ω : ℂ)) * Complex.exp (Complex.I * (Φ_a n ω : ℂ)))
      atTop id (fun _ ↦ P)
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  have hreal := tendstoInDistribution_complexToRealEuclidean_losInnerProd
    hindep_seq hΦ_b hΦ_a hindep_ab (Z := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hcomp := hreal.continuous_comp (complexToRealEuclidean (Fin 1)).symm.continuous
  refine hcomp.congr (fun N_I ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  · simp [Function.comp]
  · simp [Function.comp]

/-- Unconditional canonical infinite-product realization certifying joint satisfiability of all
i.i.d. uniform-phase `[0, 2π)` steering hypotheses and resulting `CN(0, 1)` Central Limit Theorem
convergence. -/
theorem exists_iid_uniform_phase_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Φ_b Φ_a : ℕ → Ω → ℝ),
      iIndepFun (fun n ω ↦ (Φ_b n ω, Φ_a n ω)) P ∧
      (∀ n, HasLaw (Φ_b n) (uniformMeasure 0 (2 * Real.pi)) P) ∧
      (∀ n, HasLaw (Φ_a n) (uniformMeasure 0 (2 * Real.pi)) P) ∧
      (∀ n, IndepFun (Φ_b n) (Φ_a n) P) ∧
      TendstoInDistribution
        (fun (N_I : ℕ) ω (_ : Fin 1) ↦
          (Real.sqrt (N_I : ℝ))⁻¹ • ∑ n ∈ Finset.range N_I,
            Complex.exp (Complex.I * (Φ_b n ω : ℂ)) * Complex.exp (Complex.I * (Φ_a n ω : ℂ)))
        atTop id (fun _ ↦ P)
        (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  let μU : Measure ℝ := uniformMeasure 0 (2 * Real.pi)
  have _ : IsProbabilityMeasure μU := isProbabilityMeasure_uniformMeasure two_pi_pos
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μU.prod μU)
  let Φ_b (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω n).1
  let Φ_a (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω n).2
  have hindep_seq : iIndepFun (fun n (ω : ℕ → ℝ × ℝ) ↦ (Φ_b n ω, Φ_a n ω)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μU.prod μU) (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
  have hmp (n : ℕ) : MeasurePreserving (Function.eval n) P (μU.prod μU) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μU.prod μU) n
  have hΦ_b (n : ℕ) : HasLaw (Φ_b n) μU P := by
    refine ⟨(measurable_fst.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
    change (P.map (Prod.fst ∘ Function.eval n)) = μU
    rw [← Measure.map_map measurable_fst (measurable_pi_apply n), (hmp n).map_eq,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hΦ_a (n : ℕ) : HasLaw (Φ_a n) μU P := by
    refine ⟨(measurable_snd.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
    change (P.map (Prod.snd ∘ Function.eval n)) = μU
    rw [← Measure.map_map measurable_snd (measurable_pi_apply n), (hmp n).map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hindep_ab (n : ℕ) : IndepFun (Φ_b n) (Φ_a n) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hΦ_b n).aemeasurable (hΦ_a n).aemeasurable,
      (hΦ_b n).map_eq, (hΦ_a n).map_eq]
    exact (hmp n).map_eq
  exact ⟨ℕ → ℝ × ℝ, inferInstance, P, inferInstance, Φ_b, Φ_a, hindep_seq, hΦ_b, hΦ_a, hindep_ab,
    tendstoInDistribution_losInnerProd_properComplexGaussian hindep_seq hΦ_b hΦ_a hindep_ab⟩

/-- Across all `L` hops (`1 ≤ L`), when the `2 L` incoming and outgoing steering vectors
`(a_{IT,1}, b_{RI,L}, a_{hop}, b_{hop})` are mutually independent random vectors, the `L` hop
scalar products `losVecOut b_RI b_hop ℓ ⬝ᵥ losVecIn a_IT a_hop ℓ` (`ℓ : Fin L`) are mutually
independent complex random variables. -/
theorem iIndepFun_losHopInnerProd {L N_I : ℕ} (hL : 1 ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a_IT b_RI : Ω → Fin N_I → ℂ} {a_hop b_hop : Fin (L - 1) → Ω → Fin N_I → ℂ}
    (ha_IT : AEMeasurable a_IT P) (hb_RI : AEMeasurable b_RI P)
    (ha_hop : ∀ p, AEMeasurable (a_hop p) P) (hb_hop : ∀ p, AEMeasurable (b_hop p) P)
    (hindep : iIndepFun (Sum.elim (Sum.elim (fun _ : Unit ↦ a_IT) (fun _ : Unit ↦ b_RI))
      (Sum.elim a_hop b_hop)) P) :
    iIndepFun (fun (ℓ : Fin L) ω ↦
      losVecOut (b_RI ω) (fun p ↦ b_hop p ω) ℓ ⬝ᵥ
        losVecIn (a_IT ω) (fun p ↦ a_hop p ω) ℓ) P := by
  classical
  let K := (Unit ⊕ Unit) ⊕ (Fin (L - 1) ⊕ Fin (L - 1))
  let V : K → Ω → Fin N_I → ℂ :=
    Sum.elim (Sum.elim (fun _ : Unit ↦ a_IT) (fun _ : Unit ↦ b_RI)) (Sum.elim a_hop b_hop)
  have hV_meas : ∀ k : K, AEMeasurable (V k) P := by
    rintro ((⟨⟩ | ⟨⟩) | (p | p))
    · exact ha_IT
    · exact hb_RI
    · exact ha_hop p
    · exact hb_hop p
  let idxIn (ℓ : Fin L) : K :=
    if h : ℓ.1 = 0 then Sum.inl (Sum.inl ()) else Sum.inr (Sum.inl ⟨ℓ.1 - 1, by omega⟩)
  let idxOut (ℓ : Fin L) : K :=
    if h : ℓ.1 = L - 1 then Sum.inl (Sum.inr ()) else Sum.inr (Sum.inr ⟨ℓ.1, by omega⟩)
  let S (ℓ : Fin L) : Finset K := {idxOut ℓ, idxIn ℓ}
  have hdisj : Pairwise (Disjoint on S) := by
    intro ℓ₁ ℓ₂ hne
    have hval_ne : ℓ₁.1 ≠ ℓ₂.1 := fun h ↦ hne (Fin.ext h)
    rw [Function.onFun, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    refine ⟨?_, ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · dsimp [idxOut]
        split_ifs with h1 h2
        · omega
        · rintro ⟨⟩
        · rintro ⟨⟩
        · intro hp
          injection hp with hp'
          injection hp' with hp''
          have h := congrArg Fin.val hp''
          simp only at h
          omega
      · dsimp [idxOut, idxIn]
        split_ifs <;> rintro ⟨⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩
      · dsimp [idxIn, idxOut]
        split_ifs <;> rintro ⟨⟩
      · dsimp [idxIn]
        split_ifs with h1 h2
        · omega
        · rintro ⟨⟩
        · rintro ⟨⟩
        · intro hp
          injection hp with hp'
          injection hp' with hp''
          have h := congrArg Fin.val hp''
          simp only at h
          omega
  have hblock := iIndepFun.finsets_comp hV_meas hindep S hdisj
  let iOut (ℓ : Fin L) : S ℓ := ⟨idxOut ℓ, Finset.mem_insert_self _ _⟩
  let iIn (ℓ : Fin L) : S ℓ :=
    ⟨idxIn ℓ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let g (ℓ : Fin L) : (S ℓ → Fin N_I → ℂ) → ℂ := fun u ↦ u (iOut ℓ) ⬝ᵥ u (iIn ℓ)
  have hg_meas (ℓ : Fin L) : Measurable (g ℓ) :=
    Continuous.measurable (by dsimp [g, dotProduct]; fun_prop)
  have hcomp := hblock.comp g hg_meas
  refine hcomp.congr fun ℓ ↦ Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp [Function.comp, g, iOut, iIn]
  have hout : V (idxOut ℓ) ω = losVecOut (b_RI ω) (fun p ↦ b_hop p ω) ℓ := by
    dsimp [V, idxOut]
    split_ifs with hlast
    · have hℓ : ℓ = ⟨L - 1, by omega⟩ := Fin.ext hlast
      rw [hℓ, losVecOut_last hL]; rfl
    · rw [losVecOut_of_lt _ _ (by omega : ℓ.1 < L - 1)]; rfl
  have hin : V (idxIn ℓ) ω = losVecIn (a_IT ω) (fun p ↦ a_hop p ω) ℓ := by
    dsimp [V, idxIn]
    split_ifs with h0
    · have hℓ : ℓ = ⟨0, hL⟩ := Fin.ext h0
      rw [hℓ, losVecIn_zero hL]; rfl
    · rw [losVecIn_of_pos _ _ (by omega : 0 < ℓ.1)]; rfl
  rw [hout, hin]

end UniformPhaseAndCLT

/-! ### Genuine `CN(0, N_I)` Moment and Multi-Hop Expectation Derivations -/

section GaussianScalingLaws

private lemma posSemidef_natCast_smul_one (L N_I : ℕ) :
    (((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))).PosSemidef := by
  have heq : ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      (N_I : ℝ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j; simp
  rw [heq]
  exact Matrix.PosSemidef.one.smul (Nat.cast_nonneg N_I)

/-- First absolute moment `E[|c_ℓ|] = √(π / 4 · N_I)` under
`properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_norm_properComplexGaussian_smul_one {L N_I : ℕ} (hNI : 0 < N_I) (ℓ : Fin L) :
    ∫ c, ‖c ℓ‖ ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Real.sqrt (Real.pi / 4 * (N_I : ℝ)) := by
  let C : Matrix (Fin L) (Fin L) ℂ := (N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
  have hC : C.PosSemidef := posSemidef_natCast_smul_one L N_I
  have hdiag : (C ℓ ℓ).re = (N_I : ℝ) := by simp [C]
  have hpos : 0 < (C ℓ ℓ).re := by rw [hdiag]; exact Nat.cast_pos.mpr hNI
  have hmap := map_norm_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ) hC ℓ hpos
  simp only [Pi.zero_apply, sub_zero, hdiag] at hmap
  have hmeas : AEMeasurable (fun c : Fin L → ℂ ↦ ‖c ℓ‖)
      (properComplexGaussianMeasure (0 : Fin L → ℂ) C) :=
    (continuous_norm.comp (continuous_apply ℓ)).measurable.aemeasurable
  have hint :
      ∫ c, ‖c ℓ‖ ∂properComplexGaussianMeasure (0 : Fin L → ℂ) C =
        ∫ x, x ∂chiMeasure 2 (Real.sqrt ((N_I : ℝ) / 2)) := by
    rw [← hmap]
    exact (integral_map hmeas aestronglyMeasurable_id).symm
  rw [hint, integral_id_chiMeasure (by norm_num : (0 : ℝ) ≤ 2)
    (Real.sqrt_pos.mpr (by positivity))]
  have hg1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num [Real.Gamma_one]
  have hg2 : Real.Gamma (((2 : ℝ) + 1) / 2) = 2⁻¹ * Real.sqrt Real.pi := by
    have hsplit : ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by ring
    rw [hsplit, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hg1, hg2, div_one]
  have hsqrt2 : Real.sqrt ((N_I : ℝ) / 2) * Real.sqrt 2 = Real.sqrt (N_I : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hmul : Real.sqrt ((N_I : ℝ) / 2) * Real.sqrt 2 * (2⁻¹ * Real.sqrt Real.pi) =
      Real.sqrt (Real.pi / 4 * (N_I : ℝ)) := by
    rw [hsqrt2]
    have hlhs : Real.sqrt (N_I : ℝ) * (2⁻¹ * Real.sqrt Real.pi) =
        Real.sqrt (2⁻¹ ^ 2) * Real.sqrt Real.pi * Real.sqrt (N_I : ℝ) := by
      rw [Real.sqrt_sq (by positivity)]; ring
    rw [hlhs, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  exact hmul

/-- Equivalent form `E[|c_ℓ|] = √(π N_I) / 2` under
`properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_norm_properComplexGaussian_smul_one_eq_div_two {L N_I : ℕ} (hNI : 0 < N_I)
    (ℓ : Fin L) :
    ∫ c, ‖c ℓ‖ ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Real.sqrt (Real.pi * (N_I : ℝ)) / 2 := by
  rw [integral_norm_properComplexGaussian_smul_one hNI ℓ]
  have h1 : Real.pi / 4 * (N_I : ℝ) = (Real.pi * (N_I : ℝ)) / 2 ^ 2 := by ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

/-- Second absolute moment `E[|c_ℓ|^2] = N_I` under
`properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_norm_sq_properComplexGaussian_smul_one (L N_I : ℕ) (ℓ : Fin L) :
    ∫ c, ‖c ℓ‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      (N_I : ℝ) := by
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ)
    (posSemidef_natCast_smul_one L N_I) ℓ
  simpa using h

/-- Vanishing real-part expectation `E[Re(c_ℓ)] = 0` under
`properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_re_properComplexGaussian_smul_one (L N_I : ℕ) (ℓ : Fin L) :
    ∫ c, (c ℓ).re ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) = 0 := by
  let μ := properComplexGaussianMeasure (0 : Fin L → ℂ)
    ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  let Lre : (Fin L → ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) ℓ)
  have hint_id : Integrable (fun c : Fin L → ℂ ↦ c) μ :=
    integrable_pi_iff.mpr fun j ↦
      (memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) j 1 (by simp)).integrable le_rfl
  have h := Lre.integral_comp_comm hint_id
  have hid : ∫ c, c ∂μ = 0 := integral_id_properComplexGaussianMeasure _ _
  simp only [hid, map_zero] at h
  exact h

private lemma integrable_norm_coord (L N_I : ℕ) (ℓ : Fin L) :
    Integrable (fun c : Fin L → ℂ ↦ ‖c ℓ‖)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) :=
  ((memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ)
    ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) ℓ 1 (by simp)).integrable le_rfl).norm

private lemma integrable_norm_sq_coord (L N_I : ℕ) (ℓ : Fin L) :
    Integrable (fun c : Fin L → ℂ ↦ ‖c ℓ‖ ^ 2)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) := by
  simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin L → ℂ)
    ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) ℓ

private lemma integrable_re_coord (L N_I : ℕ) (ℓ : Fin L) :
    Integrable (fun c : Fin L → ℂ ↦ (c ℓ).re)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) :=
  Complex.reCLM.integrable_comp
    ((memLp_apply_properComplexGaussianMeasure (0 : Fin L → ℂ)
      ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) ℓ 1 (by simp)).integrable le_rfl)

/-- Single-hop optimal physics-compliant expectation
`E[(|c_ℓ| + N_I)^2] = N_I^2 + √(π N_I) N_I + N_I` for `0 < N_I`. -/
theorem integral_norm_add_natCast_sq_properComplexGaussian_smul_one {L N_I : ℕ} (hNI : 0 < N_I)
    (ℓ : Fin L) :
    ∫ c, (‖c ℓ‖ + (N_I : ℝ)) ^ 2 ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      (N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) + (N_I : ℝ) := by
  let μ := properComplexGaussianMeasure (0 : Fin L → ℂ)
    ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  have h1 := integrable_norm_sq_coord L N_I ℓ
  have h2 := (integrable_norm_coord L N_I ℓ).const_mul (2 * (N_I : ℝ))
  have h12 : Integrable (fun c : Fin L → ℂ ↦ ‖c ℓ‖ ^ 2 + 2 * (N_I : ℝ) * ‖c ℓ‖) μ := h1.add h2
  have h3 : Integrable (fun _ : Fin L → ℂ ↦ (N_I : ℝ) ^ 2) μ := integrable_const _
  have hpt : (fun c : Fin L → ℂ ↦ (‖c ℓ‖ + (N_I : ℝ)) ^ 2) =
      fun c ↦ (‖c ℓ‖ ^ 2 + 2 * (N_I : ℝ) * ‖c ℓ‖) + (N_I : ℝ) ^ 2 := by
    ext c; ring
  rw [hpt, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    integral_norm_sq_properComplexGaussian_smul_one L N_I ℓ,
    integral_norm_properComplexGaussian_smul_one_eq_div_two hNI ℓ]
  ring

/-- Single-hop suboptimal physics-compliant expectation `E[|c_ℓ + N_I|^2] = N_I^2 + N_I`. -/
theorem integral_norm_complex_add_natCast_sq_properComplexGaussian_smul_one (L N_I : ℕ)
    (ℓ : Fin L) :
    ∫ c, ‖c ℓ + (N_I : ℂ)‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      (N_I : ℝ) ^ 2 + (N_I : ℝ) := by
  let μ := properComplexGaussianMeasure (0 : Fin L → ℂ)
    ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  have h1 := integrable_norm_sq_coord L N_I ℓ
  have h2 : Integrable (fun _ : Fin L → ℂ ↦ (N_I : ℝ) ^ 2) μ := integrable_const _
  have h12 : Integrable (fun c : Fin L → ℂ ↦ ‖c ℓ‖ ^ 2 + (N_I : ℝ) ^ 2) μ := h1.add h2
  have h3 := (integrable_re_coord L N_I ℓ).const_mul (2 * (N_I : ℝ))
  have hpt : (fun c : Fin L → ℂ ↦ ‖c ℓ + (N_I : ℂ)‖ ^ 2) =
      fun c ↦ (‖c ℓ‖ ^ 2 + (N_I : ℝ) ^ 2) + 2 * (N_I : ℝ) * (c ℓ).re := by
    ext c; exact norm_add_natCast_sq (c ℓ) N_I
  rw [hpt, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    integral_norm_sq_properComplexGaussian_smul_one L N_I ℓ,
    integral_re_properComplexGaussian_smul_one L N_I ℓ]
  ring

/-- Single-hop suboptimal physics-compliant expectation `E[|N_I - c_ℓ|^2] = N_I^2 + N_I`,
matching the hop factors in `l2_opNorm_channelPhysics_losWidelyUsedOptPhase_sq`. -/
theorem integral_norm_natCast_sub_sq_properComplexGaussian_smul_one (L N_I : ℕ) (ℓ : Fin L) :
    ∫ c, ‖(N_I : ℂ) - c ℓ‖ ^ 2 ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      (N_I : ℝ) ^ 2 + (N_I : ℝ) := by
  let μ := properComplexGaussianMeasure (0 : Fin L → ℂ)
    ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
  have h1 := integrable_norm_sq_coord L N_I ℓ
  have h2 : Integrable (fun _ : Fin L → ℂ ↦ (N_I : ℝ) ^ 2) μ := integrable_const _
  have h12 : Integrable (fun c : Fin L → ℂ ↦ ‖c ℓ‖ ^ 2 + (N_I : ℝ) ^ 2) μ := h1.add h2
  have h3 := (integrable_re_coord L N_I ℓ).const_mul (2 * (N_I : ℝ))
  have hpt : (fun c : Fin L → ℂ ↦ ‖(N_I : ℂ) - c ℓ‖ ^ 2) =
      fun c ↦ (‖c ℓ‖ ^ 2 + (N_I : ℝ) ^ 2) - 2 * (N_I : ℝ) * (c ℓ).re := by
    ext c; exact norm_natCast_sub_sq N_I (c ℓ)
  rw [hpt, integral_sub h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    integral_norm_sq_properComplexGaussian_smul_one L N_I ℓ,
    integral_re_properComplexGaussian_smul_one L N_I ℓ]
  ring

private lemma map_complexToRealPi_properComplexGaussian_smul_one (L N_I : ℕ) :
    (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))).map (complexToRealPi (Fin L)) =
      Measure.pi (fun _ : Fin L ⊕ Fin L ↦ gaussianReal 0 ((N_I : ℝ) / 2).toNNReal) := by
  let s : ℝ := (N_I : ℝ) / 2
  have hs : 0 ≤ s := by positivity
  have hcov :
      complexGaussianRealCovariance ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
        s • (1 : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ) := by
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [s, h]
  have hscale :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin L ⊕ Fin L))
        (s • (1 : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin L ⊕ Fin L))
        (1 : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ)).map (fun z ↦ Real.sqrt s • z) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin L ⊕ Fin L))
      Matrix.PosSemidef.one (0 : EuclideanSpace ℝ (Fin L ⊕ Fin L)) (Real.sqrt s)
    simpa [Real.sq_sqrt hs] using h.symm
  have h1 := multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin L ⊕ Fin L))
  simp only [PiLp.zero_apply] at h1
  have hpi_scale :
      (Measure.pi fun _ : Fin L ⊕ Fin L ↦ gaussianReal 0 1).map
        (fun x : Fin L ⊕ Fin L → ℝ ↦ fun j ↦ Real.sqrt s * x j) =
      Measure.pi (fun _ : Fin L ⊕ Fin L ↦ gaussianReal 0 s.toNNReal) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    congr 1; funext j
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext; push_cast
    rw [mul_one, Real.sq_sqrt hs, Real.coe_toNNReal s hs]
  have hpi_comp : (complexToRealPi (Fin L) : (Fin L → ℂ) → (Fin L ⊕ Fin L → ℝ)) =
      (EuclideanSpace.equiv (Fin L ⊕ Fin L) ℝ) ∘ (complexToRealEuclidean (Fin L)) := by
    funext z; exact (ofLp_complexToRealEuclidean (Fin L) z).symm
  rw [hpi_comp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero, hcov, hscale, h1,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), ← hpi_scale]
  congr 1

/-- Mutual independence of the `L` coordinates `c ↦ c ℓ` under the isotropic proper complex
Gaussian measure `properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem iIndepFun_eval_properComplexGaussian_smul_one (L N_I : ℕ) :
    iIndepFun (fun (ℓ : Fin L) (c : Fin L → ℂ) ↦ c ℓ)
      (properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) := by
  let ν : Measure ℝ := gaussianReal 0 ((N_I : ℝ) / 2).toNNReal
  let fib : Fin L ⊕ Fin L → Fin L := Sum.elim id id
  let g (ℓ : Fin L) : (∀ k : {k : Fin L ⊕ Fin L // fib k = ℓ}, ℝ) → ℂ :=
    fun u ↦ (u ⟨Sum.inl ℓ, rfl⟩ : ℂ) + (u ⟨Sum.inr ℓ, rfl⟩ : ℂ) * Complex.I
  have hg_meas (ℓ : Fin L) : Measurable (g ℓ) := by
    dsimp [g]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).add
      ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)).mul measurable_const)
  let νc (ℓ : Fin L) : Measure ℂ :=
    (Measure.pi fun _ : {k : Fin L ⊕ Fin L // fib k = ℓ} ↦ ν).map (g ℓ)
  let _hprob (ℓ : Fin L) : IsProbabilityMeasure (νc ℓ) :=
    ⟨by rw [Measure.map_apply (hg_meas ℓ) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp_fib : MeasurePreserving (fun (x : Fin L ⊕ Fin L → ℝ) (ℓ : Fin L) ↦ g ℓ (fun k ↦ x k.1))
      (Measure.pi fun _ : Fin L ⊕ Fin L ↦ ν) (Measure.pi νc) :=
    TauCeti.measurePreserving_pi_fiberwise fib (fun _ ↦ ν) νc
      (fun ℓ ↦ ⟨hg_meas ℓ, rfl⟩)
  have hsymm_eq :
      ((complexToRealPi (Fin L)).symm : (Fin L ⊕ Fin L → ℝ) → (Fin L → ℂ)) =
        fun x ℓ ↦ g ℓ (fun k ↦ x k.1) := by
    funext x ℓ
    exact complexToRealPi_symm_apply (Fin L) x ℓ
  have hμ_eq :
      properComplexGaussianMeasure (0 : Fin L → ℂ)
        ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) = Measure.pi νc := by
    calc
      properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
          = ((properComplexGaussianMeasure (0 : Fin L → ℂ)
              ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))).map
                (complexToRealPi (Fin L))).map (complexToRealPi (Fin L)).symm := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
            simp
      _ = (Measure.pi fun _ : Fin L ⊕ Fin L ↦ ν).map (complexToRealPi (Fin L)).symm := by
            rw [map_complexToRealPi_properComplexGaussian_smul_one L N_I]
      _ = Measure.pi νc := by
            rw [hsymm_eq]
            exact hmp_fib.map_eq
  rw [hμ_eq]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

private lemma integral_losScaledProd_properComplexGaussian (L N_R N_T N_I : ℕ) (Λ val : ℝ)
    (g : ℂ → ℝ) (hg : Measurable g)
    (hcoord : ∀ ℓ : Fin L,
      ∫ c, g (c ℓ) ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) = val) :
    ∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, g (c ℓ)) * (N_R : ℝ) * (N_T : ℝ))
        ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Λ ^ 2 * val ^ L * (N_R : ℝ) * (N_T : ℝ) := by
  have hind := (iIndepFun_eval_properComplexGaussian_smul_one L N_I).comp
    (fun _ ↦ g) (fun _ ↦ hg)
  have hprod :
      ∫ c, (∏ ℓ : Fin L, g (c ℓ)) ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
        ∏ ℓ : Fin L, ∫ c, g (c ℓ) ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) :=
    by simpa [Function.comp_def] using (hind.integral_prod_eq_prod_integral
      fun ℓ ↦ (hg.comp (measurable_pi_apply ℓ)).aestronglyMeasurable)
  have hpt :
      (fun c : Fin L → ℂ ↦ Λ ^ 2 * (∏ ℓ : Fin L, g (c ℓ)) * (N_R : ℝ) * (N_T : ℝ)) =
      fun c ↦ (Λ ^ 2 * (N_R : ℝ) * (N_T : ℝ)) * ∏ ℓ : Fin L, g (c ℓ) := by
    ext c; ring
  rw [hpt, integral_const_mul, hprod]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **Scaling law of the physics-compliant multi-RIS LoS channel gain**:
`E[‖H‖^2] = Λ^2 (N_I^2 + √(π N_I) N_I + N_I)^L N_R N_T` proved as a genuine Bochner integral
against `properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_losPhysicsGain_properComplexGaussian {L N_R N_T N_I : ℕ} (hNI : 0 < N_I)
    (Λ : ℝ) :
    ∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, (‖c ℓ‖ + (N_I : ℝ)) ^ 2) * (N_R : ℝ) * (N_T : ℝ))
        ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Λ ^ 2 * ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) + (N_I : ℝ)) ^ L *
        (N_R : ℝ) * (N_T : ℝ) :=
  integral_losScaledProd_properComplexGaussian L N_R N_T N_I Λ _
    (fun z ↦ (‖z‖ + (N_I : ℝ)) ^ 2) (by fun_prop)
    (fun ℓ ↦ integral_norm_add_natCast_sq_properComplexGaussian_smul_one hNI ℓ)

/-- **Scaling law of the widely used multi-RIS LoS channel gain**:
`E[‖H'‖^2] = Λ^2 N_I^{2 L} N_R N_T` as a Bochner integral against
`properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_losWidelyUsedGain_properComplexGaussian (L N_R N_T N_I : ℕ) (Λ : ℝ) :
    ∫ _c, (Λ ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ))
        ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Λ ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ) := by
  rw [integral_const, probReal_univ, one_smul]

/-- **Scaling law of the suboptimal physics-compliant multi-RIS LoS channel gain (`|c_ℓ + N_I|^2`
form)**: `E[‖H^{Sub}‖^2] = Λ^2 (N_I^2 + N_I)^L N_R N_T` proved as a genuine Bochner integral
against `properComplexGaussianMeasure 0 ((N_I : ℂ) • 1)`. -/
theorem integral_losSuboptGain_add_properComplexGaussian (L N_R N_T N_I : ℕ) (Λ : ℝ) :
    ∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, ‖c ℓ + (N_I : ℂ)‖ ^ 2) * (N_R : ℝ) * (N_T : ℝ))
        ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Λ ^ 2 * ((N_I : ℝ) ^ 2 + (N_I : ℝ)) ^ L * (N_R : ℝ) * (N_T : ℝ) :=
  integral_losScaledProd_properComplexGaussian L N_R N_T N_I Λ _
    (fun z ↦ ‖z + (N_I : ℂ)‖ ^ 2) (by fun_prop)
    (fun ℓ ↦ integral_norm_complex_add_natCast_sq_properComplexGaussian_smul_one L N_I ℓ)

/-- **Scaling law of the suboptimal physics-compliant multi-RIS LoS channel gain (`|N_I - c_ℓ|^2`
form)**: `E[‖H^{Sub}‖^2] = Λ^2 (N_I^2 + N_I)^L N_R N_T`, matching the deterministic hop formula
`l2_opNorm_channelPhysics_losWidelyUsedOptPhase_sq` from `LoSOptimization.lean`. -/
theorem integral_losSuboptGain_sub_properComplexGaussian (L N_R N_T N_I : ℕ) (Λ : ℝ) :
    ∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, ‖(N_I : ℂ) - c ℓ‖ ^ 2) * (N_R : ℝ) * (N_T : ℝ))
        ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
          ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)) =
      Λ ^ 2 * ((N_I : ℝ) ^ 2 + (N_I : ℝ)) ^ L * (N_R : ℝ) * (N_T : ℝ) :=
  integral_losScaledProd_properComplexGaussian L N_R N_T N_I Λ _
    (fun z ↦ ‖(N_I : ℂ) - z‖ ^ 2) (by fun_prop)
    (fun ℓ ↦ integral_norm_natCast_sub_sq_properComplexGaussian_smul_one L N_I ℓ)

end GaussianScalingLaws

/-! ### Relative Difference `η` and Normalized Gain `ρ` -/

section PerformanceMetrics

/-- Relative difference `(E[‖H‖^2] - E[‖H'‖^2]) / E[‖H'‖^2]` between the physics-compliant and
widely used average channel gains. -/
noncomputable def relativeGainDiff (eg egPrime : ℝ) : ℝ :=
  (eg - egPrime) / egPrime

lemma relativeGainDiff_def :
    relativeGainDiff = fun eg egPrime ↦ (eg - egPrime) / egPrime := by
  rfl

@[simp]
lemma relativeGainDiff_apply (eg egPrime : ℝ) :
    relativeGainDiff eg egPrime = (eg - egPrime) / egPrime := by
  rfl

/-- Normalized suboptimal channel gain `E[‖H^{Sub}‖^2] / E[‖H‖^2]` quantifying performance
degradation when RIS phases are optimized using the widely used model. -/
noncomputable def normalizedSuboptGain (egSub eg : ℝ) : ℝ :=
  egSub / eg

lemma normalizedSuboptGain_def :
    normalizedSuboptGain = fun egSub eg ↦ egSub / eg := by
  rfl

@[simp]
lemma normalizedSuboptGain_apply (egSub eg : ℝ) :
    normalizedSuboptGain egSub eg = egSub / eg := by
  rfl

/-- Closed-form LoS relative gain difference
`η = ((N_I + √(π N_I) + 1)^L - N_I^L) / N_I^L`. -/
noncomputable def losEta (L N_I : ℕ) : ℝ :=
  (((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) ^ L - (N_I : ℝ) ^ L) / (N_I : ℝ) ^ L

lemma losEta_def :
    losEta = fun (L N_I : ℕ) ↦
      (((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) ^ L - (N_I : ℝ) ^ L) /
        (N_I : ℝ) ^ L := by
  rfl

@[simp]
lemma losEta_apply (L N_I : ℕ) :
    losEta L N_I =
      (((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) ^ L - (N_I : ℝ) ^ L) /
        (N_I : ℝ) ^ L := by
  rfl

/-- Closed-form LoS normalized suboptimal gain
`ρ = ((N_I + 1) / (N_I + √(π N_I) + 1))^L`. -/
noncomputable def losRho (L N_I : ℕ) : ℝ :=
  (((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1)) ^ L

lemma losRho_def :
    losRho = fun (L N_I : ℕ) ↦
      (((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1)) ^ L := by
  rfl

@[simp]
lemma losRho_apply (L N_I : ℕ) :
    losRho L N_I =
      (((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1)) ^ L := by
  rfl

/-- Substituting the genuine Bochner-integral expectations `E[‖H‖^2]` and `E[‖H'‖^2]` into
`relativeGainDiff` yields `losEta L N_I` whenever `Λ ≠ 0`, `0 < N_R`, `0 < N_T`, and `0 < N_I`. -/
theorem relativeGainDiff_losExpectedGain_eq_losEta {L N_R N_T N_I : ℕ} {Λ : ℝ}
    (hΛ : Λ ≠ 0) (hNR : 0 < N_R) (hNT : 0 < N_T) (hNI : 0 < N_I) :
    relativeGainDiff
        (∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, (‖c ℓ‖ + (N_I : ℝ)) ^ 2) * (N_R : ℝ) * (N_T : ℝ))
          ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
            ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))
        (∫ _c, (Λ ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ))
          ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
            ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) =
      losEta L N_I := by
  rw [integral_losPhysicsGain_properComplexGaussian hNI Λ,
    integral_losWidelyUsedGain_properComplexGaussian L N_R N_T N_I Λ,
    relativeGainDiff_apply, losEta_apply]
  have hfac1 :
      ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) + (N_I : ℝ)) ^ L =
        (N_I : ℝ) ^ L * ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) ^ L := by
    rw [← mul_pow]
    congr 1; ring
  have hfac2 : (N_I : ℝ) ^ (2 * L) = (N_I : ℝ) ^ L * (N_I : ℝ) ^ L := by
    rw [pow_mul, sq, mul_pow]
  have hNR0 : (N_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNR.ne'
  have hNT0 : (N_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  have hNI0 : (N_I : ℝ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr hNI.ne')
  have hΛ2 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ
  rw [hfac1, hfac2]
  field_simp [hNR0, hNT0, hNI0, hΛ2]

/-- Substituting the genuine Bochner-integral expectations `E[‖H^{Sub}‖^2]` (`|c_ℓ + N_I|^2` form)
and `E[‖H‖^2]` into `normalizedSuboptGain` yields `losRho L N_I` whenever `Λ ≠ 0`, `0 < N_R`,
`0 < N_T`, and `0 < N_I`. -/
theorem normalizedSuboptGain_losExpectedGain_add_eq_losRho {L N_R N_T N_I : ℕ} {Λ : ℝ}
    (hΛ : Λ ≠ 0) (hNR : 0 < N_R) (hNT : 0 < N_T) (hNI : 0 < N_I) :
    normalizedSuboptGain
        (∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, ‖c ℓ + (N_I : ℂ)‖ ^ 2) * (N_R : ℝ) * (N_T : ℝ))
          ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
            ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))
        (∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, (‖c ℓ‖ + (N_I : ℝ)) ^ 2) * (N_R : ℝ) * (N_T : ℝ))
          ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
            ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) =
      losRho L N_I := by
  rw [integral_losSuboptGain_add_properComplexGaussian L N_R N_T N_I Λ,
    integral_losPhysicsGain_properComplexGaussian hNI Λ,
    normalizedSuboptGain_apply, losRho_apply, div_pow]
  have hfac1 :
      ((N_I : ℝ) ^ 2 + (N_I : ℝ)) ^ L = (N_I : ℝ) ^ L * ((N_I : ℝ) + 1) ^ L := by
    rw [← mul_pow]
    congr 1; ring
  have hfac2 :
      ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) + (N_I : ℝ)) ^ L =
        (N_I : ℝ) ^ L * ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) ^ L := by
    rw [← mul_pow]
    congr 1; ring
  have hNR0 : (N_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNR.ne'
  have hNT0 : (N_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  have hNI0 : (N_I : ℝ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr hNI.ne')
  have hden0 : ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) ^ L ≠ 0 := by positivity
  have hΛ2 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ
  rw [hfac1, hfac2]
  field_simp [hNR0, hNT0, hNI0, hden0, hΛ2]

/-- Substituting the genuine Bochner-integral expectations `E[‖H^{Sub}‖^2]` (`|N_I - c_ℓ|^2` form)
and `E[‖H‖^2]` into `normalizedSuboptGain` yields `losRho L N_I` whenever `Λ ≠ 0`, `0 < N_R`,
`0 < N_T`, and `0 < N_I`. -/
theorem normalizedSuboptGain_losExpectedGain_sub_eq_losRho {L N_R N_T N_I : ℕ} {Λ : ℝ}
    (hΛ : Λ ≠ 0) (hNR : 0 < N_R) (hNT : 0 < N_T) (hNI : 0 < N_I) :
    normalizedSuboptGain
        (∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, ‖(N_I : ℂ) - c ℓ‖ ^ 2) * (N_R : ℝ) * (N_T : ℝ))
          ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
            ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)))
        (∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, (‖c ℓ‖ + (N_I : ℝ)) ^ 2) * (N_R : ℝ) * (N_T : ℝ))
          ∂properComplexGaussianMeasure (0 : Fin L → ℂ)
            ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))) =
      losRho L N_I := by
  rw [integral_losSuboptGain_sub_properComplexGaussian L N_R N_T N_I Λ,
    ← integral_losSuboptGain_add_properComplexGaussian L N_R N_T N_I Λ]
  exact normalizedSuboptGain_losExpectedGain_add_eq_losRho hΛ hNR hNT hNI

end PerformanceMetrics

/-! ### Monotonicity, Asymptotics, and Numerical Benchmarks -/

section QualitativeAndBenchmarks

private lemma sqrt_pi_mul_div_natCast {N_I : ℕ} (hNI : 1 ≤ N_I) :
    Real.sqrt (Real.pi * (N_I : ℝ)) / (N_I : ℝ) =
      Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) := by
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hNI_ne : (N_I : ℝ) ≠ 0 := hNI_pos.ne'
  calc
    Real.sqrt (Real.pi * (N_I : ℝ)) / (N_I : ℝ)
        = Real.sqrt (Real.pi * (N_I : ℝ)) / Real.sqrt ((N_I : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hNI_pos.le]
    _ = Real.sqrt ((Real.pi * (N_I : ℝ)) / (N_I : ℝ) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
    _ = Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) := by
          congr 1; field_simp [hNI_ne]

private lemma losEta_eq_pow_sub_one {L N_I : ℕ} (hNI : 1 ≤ N_I) :
    losEta L N_I =
      (1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹) ^ L - 1 := by
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hNI_ne : (N_I : ℝ) ≠ 0 := hNI_pos.ne'
  have hNI_pow_ne : (N_I : ℝ) ^ L ≠ 0 := pow_ne_zero L hNI_ne
  rw [losEta_apply, sub_div, div_self hNI_pow_ne, ← div_pow]
  congr 2
  calc
    ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) / (N_I : ℝ)
        = (N_I : ℝ) / (N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) / (N_I : ℝ) +
            1 / (N_I : ℝ) := by ring
    _ = 1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹ := by
          rw [div_self hNI_ne, sqrt_pi_mul_div_natCast hNI, one_div]

/-- For `1 ≤ L` and `1 ≤ N_I`, the relative difference `losEta L N_I` is strictly positive:
structural scattering strictly increases the average LoS channel gain over the widely used
model. -/
theorem losEta_pos {L N_I : ℕ} (hL : 1 ≤ L) (hNI : 1 ≤ N_I) :
    0 < losEta L N_I := by
  rw [losEta_eq_pow_sub_one hNI, sub_pos]
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hbase : 1 < 1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹ := by
    have h1 : 0 < Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < (N_I : ℝ)⁻¹ := inv_pos.mpr hNI_pos
    linarith
  exact one_lt_pow₀ hbase (by omega)

/-- For `1 ≤ L`, `losEta L N_I` is strictly decreasing in the number of RIS elements `N_I`
(`1 ≤ N₁ < N₂ → losEta L N₂ < losEta L N₁`). -/
theorem losEta_strictAnti_right {L N₁ N₂ : ℕ} (hL : 1 ≤ L) (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂) :
    losEta L N₂ < losEta L N₁ := by
  have hN₂ : 1 ≤ N₂ := by omega
  rw [losEta_eq_pow_sub_one hN₂, losEta_eq_pow_sub_one hN₁, sub_lt_sub_iff_right]
  have h1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hlt_cast : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN
  have hinv_lt : (N₂ : ℝ)⁻¹ < (N₁ : ℝ)⁻¹ := inv_strictAnti₀ h1_pos hlt_cast
  have hsqrt_lt : Real.sqrt (Real.pi * (N₂ : ℝ)⁻¹) < Real.sqrt (Real.pi * (N₁ : ℝ)⁻¹) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hinv_lt Real.pi_pos)
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)

/-- For `1 ≤ N_I`, `losEta L N_I` is strictly increasing in the number of RISs `L`
(`L₁ < L₂ → losEta L₁ N_I < losEta L₂ N_I`). -/
theorem losEta_strictMono_left {L₁ L₂ N_I : ℕ} (hNI : 1 ≤ N_I) (hL : L₁ < L₂) :
    losEta L₁ N_I < losEta L₂ N_I := by
  rw [losEta_eq_pow_sub_one hNI, losEta_eq_pow_sub_one hNI, sub_lt_sub_iff_right]
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hbase : 1 < 1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹ := by
    have h1 : 0 < Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < (N_I : ℝ)⁻¹ := inv_pos.mpr hNI_pos
    linarith
  exact pow_lt_pow_right₀ hbase hL

/-- Asymptotic vanishing `losEta L N_I → 0` as `N_I → ∞` for any fixed number of RISs `L`. -/
theorem tendsto_losEta_atTop (L : ℕ) :
    Tendsto (fun N_I : ℕ ↦ losEta L N_I) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N_I : ℕ ↦ (N_I : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun N_I : ℕ ↦ Real.sqrt (Real.pi * (N_I : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul Real.pi).sqrt
  have hbase :
      Tendsto (fun N_I : ℕ ↦ 1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹)
        atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hsqrt).add hinv
  have hpow :
      Tendsto (fun N_I : ℕ ↦ (1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹) ^ L - 1)
        atTop (𝓝 0) := by
    simpa using (hbase.pow L).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N_I hNI
  exact (losEta_eq_pow_sub_one hNI).symm

/-- For `1 ≤ L` and `1 ≤ N_I`, the normalized suboptimal gain `losRho L N_I` lies strictly in
`(0, 1)`. -/
theorem losRho_mem_Ioo {L N_I : ℕ} (hL : 1 ≤ L) (hNI : 1 ≤ N_I) :
    0 < losRho L N_I ∧ losRho L N_I < 1 := by
  rw [losRho_apply]
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (N_I : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hbase_pos : 0 < ((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) := by
    positivity
  have hbase_lt : ((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨pow_pos hbase_pos L, pow_lt_one₀ hbase_pos.le hbase_lt (by omega)⟩

/-- Strict ordering `E[‖H'‖^2] < E[‖H^{Sub}‖^2] < E[‖H‖^2]` of the widely used, suboptimal
physics-compliant, and optimal physics-compliant average LoS channel gains for `1 ≤ L`, `0 < N_R`,
`0 < N_T`, `1 ≤ N_I`, and `Λ ≠ 0`. -/
theorem integral_losGain_strict_chain {L N_R N_T N_I : ℕ} {Λ : ℝ}
    (hL : 1 ≤ L) (hNR : 0 < N_R) (hNT : 0 < N_T) (hNI : 1 ≤ N_I) (hΛ : Λ ≠ 0) :
    let μ := properComplexGaussianMeasure (0 : Fin L → ℂ)
      ((N_I : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ))
    (∫ _c, (Λ ^ 2 * (N_I : ℝ) ^ (2 * L) * (N_R : ℝ) * (N_T : ℝ)) ∂μ <
      ∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, ‖(N_I : ℂ) - c ℓ‖ ^ 2) * (N_R : ℝ) * (N_T : ℝ)) ∂μ) ∧
    (∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, ‖(N_I : ℂ) - c ℓ‖ ^ 2) * (N_R : ℝ) * (N_T : ℝ)) ∂μ <
      ∫ c, (Λ ^ 2 * (∏ ℓ : Fin L, (‖c ℓ‖ + (N_I : ℝ)) ^ 2) * (N_R : ℝ) * (N_T : ℝ)) ∂μ) := by
  intro μ
  have hNI0 : 0 < N_I := by omega
  rw [integral_losWidelyUsedGain_properComplexGaussian L N_R N_T N_I Λ,
    integral_losSuboptGain_sub_properComplexGaussian L N_R N_T N_I Λ,
    integral_losPhysicsGain_properComplexGaussian hNI0 Λ]
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := Nat.cast_pos.mpr hNI0
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr hNR
  have hNT_pos : (0 : ℝ) < (N_T : ℝ) := Nat.cast_pos.mpr hNT
  have hΛ_pos : 0 < Λ ^ 2 := sq_pos_of_ne_zero hΛ
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hNI_pos
  have hpow1 : (N_I : ℝ) ^ (2 * L) < ((N_I : ℝ) ^ 2 + (N_I : ℝ)) ^ L := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  have hpow2 :
      ((N_I : ℝ) ^ 2 + (N_I : ℝ)) ^ L <
        ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) + (N_I : ℝ)) ^ L :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  exact ⟨mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hpow1 hΛ_pos) hNR_pos) hNT_pos,
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hpow2 hΛ_pos) hNR_pos) hNT_pos⟩

/-- For `1 ≤ N_I`, `losRho L N_I` is strictly decreasing in the number of RISs `L`
(`L₁ < L₂ → losRho L₂ N_I < losRho L₁ N_I`). -/
theorem losRho_strictAnti_left {L₁ L₂ N_I : ℕ} (hNI : 1 ≤ N_I) (hL : L₁ < L₂) :
    losRho L₂ N_I < losRho L₁ N_I := by
  rw [losRho_apply, losRho_apply]
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * (N_I : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hbase_pos : 0 < ((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) := by
    positivity
  have hbase_lt : ((N_I : ℝ) + 1) / ((N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact pow_lt_pow_right_of_lt_one₀ hbase_pos hbase_lt hL

/-- For `1 ≤ L`, `losRho L N_I` is strictly increasing in the number of RIS elements `N_I`
(`1 ≤ N₁ < N₂ → losRho L N₁ < losRho L N₂`). -/
theorem losRho_strictMono_right {L N₁ N₂ : ℕ} (hL : 1 ≤ L) (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂) :
    losRho L N₁ < losRho L N₂ := by
  rw [losRho_apply, losRho_apply]
  let u₁ : ℝ := Real.sqrt (N₁ : ℝ)
  let u₂ : ℝ := Real.sqrt (N₂ : ℝ)
  have h1_ge : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hlt_cast : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN
  have hu₁_ge : 1 ≤ u₁ := by
    dsimp [u₁]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1_ge
  have hu_lt : u₁ < u₂ := Real.sqrt_lt_sqrt (by positivity) hlt_cast
  have hu₁_sq : u₁ ^ 2 = (N₁ : ℝ) := Real.sq_sqrt (by positivity)
  have hu₂_sq : u₂ ^ 2 = (N₂ : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt₁ : Real.sqrt (Real.pi * (N₁ : ℝ)) = Real.sqrt Real.pi * u₁ :=
    Real.sqrt_mul Real.pi_pos.le (N₁ : ℝ)
  have hsqrt₂ : Real.sqrt (Real.pi * (N₂ : ℝ)) = Real.sqrt Real.pi * u₂ :=
    Real.sqrt_mul Real.pi_pos.le (N₂ : ℝ)
  have hden₁ : 0 < (N₁ : ℝ) + Real.sqrt (Real.pi * (N₁ : ℝ)) + 1 := by positivity
  have hden₂ : 0 < (N₂ : ℝ) + Real.sqrt (Real.pi * (N₂ : ℝ)) + 1 := by positivity
  have hbase_lt :
      ((N₁ : ℝ) + 1) / ((N₁ : ℝ) + Real.sqrt (Real.pi * (N₁ : ℝ)) + 1) <
        ((N₂ : ℝ) + 1) / ((N₂ : ℝ) + Real.sqrt (Real.pi * (N₂ : ℝ)) + 1) := by
    rw [div_lt_div_iff₀ hden₁ hden₂, hsqrt₁, hsqrt₂, ← hu₁_sq, ← hu₂_sq]
    have hdiff :
        (u₂ ^ 2 + 1) * (u₁ ^ 2 + Real.sqrt Real.pi * u₁ + 1) -
          (u₁ ^ 2 + 1) * (u₂ ^ 2 + Real.sqrt Real.pi * u₂ + 1) =
        Real.sqrt Real.pi * (u₂ - u₁) * (u₁ * u₂ - 1) := by
      ring
    have hsub1 : 0 < u₂ - u₁ := sub_pos.mpr hu_lt
    have hsub2 : 0 < u₁ * u₂ - 1 := by
      have hprod : 1 < u₁ * u₂ := by nlinarith
      linarith
    have hpos : 0 < Real.sqrt Real.pi * (u₂ - u₁) * (u₁ * u₂ - 1) := by positivity
    linarith
  exact pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)

/-- Asymptotic convergence `losRho L N_I → 1` as `N_I → ∞` for any fixed number of RISs `L`. -/
theorem tendsto_losRho_atTop (L : ℕ) :
    Tendsto (fun N_I : ℕ ↦ losRho L N_I) atTop (𝓝 1) := by
  have hinv : Tendsto (fun N_I : ℕ ↦ (N_I : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun N_I : ℕ ↦ Real.sqrt (Real.pi * (N_I : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul Real.pi).sqrt
  have hnum : Tendsto (fun N_I : ℕ ↦ 1 + (N_I : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hden :
      Tendsto (fun N_I : ℕ ↦ 1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹)
        atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hsqrt).add hinv
  have hpow :
      Tendsto (fun N_I : ℕ ↦
        ((1 + (N_I : ℝ)⁻¹) / (1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹)) ^ L)
        atTop (𝓝 1) := by
    simpa using (hnum.div hden one_ne_zero).pow L
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N_I hNI
  have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by exact_mod_cast (by omega : 0 < N_I)
  have hNI_ne : (N_I : ℝ) ≠ 0 := hNI_pos.ne'
  rw [losRho_apply]
  congr 1
  have h1 : (N_I : ℝ) + 1 = (N_I : ℝ) * (1 + (N_I : ℝ)⁻¹) := by field_simp [hNI_ne]
  have h2 :
      (N_I : ℝ) + Real.sqrt (Real.pi * (N_I : ℝ)) + 1 =
        (N_I : ℝ) * (1 + Real.sqrt (Real.pi * (N_I : ℝ)⁻¹) + (N_I : ℝ)⁻¹) := by
    rw [← sqrt_pi_mul_div_natCast hNI]
    field_simp [hNI_ne]
  rw [h1, h2, mul_div_mul_left _ _ hNI_ne]

private lemma sqrt_sixteen_pi_bounds :
    (7 : ℝ) < Real.sqrt (Real.pi * 16) ∧ Real.sqrt (Real.pi * 16) < 71 / 10 := by
  have hlo : (7 : ℝ) ^ 2 < Real.pi * 16 := by linarith [Real.pi_gt_d2]
  have hhi : Real.pi * 16 < (71 / 10 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlo
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71 / 10)]
    exact Real.sqrt_lt_sqrt (by positivity) hhi

private lemma sqrt_oneTwoEight_pi_bounds :
    (20 : ℝ) < Real.sqrt (Real.pi * 128) ∧ Real.sqrt (Real.pi * 128) < 201 / 10 := by
  have hlo : (20 : ℝ) ^ 2 < Real.pi * 128 := by linarith [Real.pi_gt_d2]
  have hhi : Real.pi * 128 < (201 / 10 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlo
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 201 / 10)]
    exact Real.sqrt_lt_sqrt (by positivity) hhi

/-- Quantitative benchmark (`L = 4, N_I = 16`): the LoS relative gain difference exceeds
`400%` (`4 < losEta 4 16`). -/
theorem losEta_four_sixteen_gt_four : 4 < losEta 4 16 := by
  rw [losEta_apply]
  push_cast
  have hlo := sqrt_sixteen_pi_bounds.1
  have hpow : (24 : ℝ) ^ 4 < (16 + Real.sqrt (Real.pi * 16) + 1) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  linarith

/-- Quantitative benchmark (`L = 4, N_I = 128`): the LoS relative gain difference exceeds
`80%` (`4 / 5 < losEta 4 128`). -/
theorem losEta_four_oneTwoEight_gt : (4 : ℝ) / 5 < losEta 4 128 := by
  rw [losEta_apply]
  push_cast
  have hlo := sqrt_oneTwoEight_pi_bounds.1
  have hpow : (149 : ℝ) ^ 4 < (128 + Real.sqrt (Real.pi * 128) + 1) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
  linarith

/-- Quantitative benchmark (`L = 4, N_I = 16`): the LoS normalized suboptimal gain is within
`1%` of `25%` (`|losRho 4 16 - 25 / 100| < 1 / 100`). -/
theorem abs_losRho_four_sixteen_sub_lt : |losRho 4 16 - 25 / 100| < 1 / 100 := by
  rw [losRho_apply, abs_sub_lt_iff]
  push_cast
  obtain ⟨hlo, hhi⟩ := sqrt_sixteen_pi_bounds
  have hden_pos : 0 < 16 + Real.sqrt (Real.pi * 16) + 1 := by positivity
  have hbase_gt : (17 : ℝ) / (241 / 10) < (16 + 1) / (16 + Real.sqrt (Real.pi * 16) + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hbase_lt : (16 + 1) / (16 + Real.sqrt (Real.pi * 16) + 1) < (17 : ℝ) / 24 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hpow_gt : ((17 : ℝ) / (241 / 10)) ^ 4 <
      ((16 + 1) / (16 + Real.sqrt (Real.pi * 16) + 1)) ^ 4 :=
    pow_lt_pow_left₀ hbase_gt (by norm_num) (by decide)
  have hpow_lt : ((16 + 1) / (16 + Real.sqrt (Real.pi * 16) + 1)) ^ 4 < ((17 : ℝ) / 24) ^ 4 :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by decide)
  constructor <;> linarith

/-- Quantitative benchmark (`L = 4, N_I = 128`): the LoS normalized suboptimal gain is within
`1%` of `56%` (`|losRho 4 128 - 56 / 100| < 1 / 100`). -/
theorem abs_losRho_four_oneTwoEight_sub_lt : |losRho 4 128 - 56 / 100| < 1 / 100 := by
  rw [losRho_apply, abs_sub_lt_iff]
  push_cast
  obtain ⟨hlo, hhi⟩ := sqrt_oneTwoEight_pi_bounds
  have hden_pos : 0 < 128 + Real.sqrt (Real.pi * 128) + 1 := by positivity
  have hbase_gt :
      (129 : ℝ) / (1491 / 10) < (128 + 1) / (128 + Real.sqrt (Real.pi * 128) + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hbase_lt : (128 + 1) / (128 + Real.sqrt (Real.pi * 128) + 1) < (129 : ℝ) / 149 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hpow_gt : ((129 : ℝ) / (1491 / 10)) ^ 4 <
      ((128 + 1) / (128 + Real.sqrt (Real.pi * 128) + 1)) ^ 4 :=
    pow_lt_pow_left₀ hbase_gt (by norm_num) (by decide)
  have hpow_lt : ((128 + 1) / (128 + Real.sqrt (Real.pi * 128) + 1)) ^ 4 <
      ((129 : ℝ) / 149) ^ 4 :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by decide)
  constructor <;> linarith

end QualitativeAndBenchmarks

end Papers.arxiv_2411_06309
