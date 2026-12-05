module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Davies, "Estimating sample paths
   of Gauss-Markov processes from noisy data", arXiv:2404.00784,
   https://arxiv.org/abs/2404.00784v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00784.ArbitraryProcess
public import Mathlib.Probability.BrownianMotion.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Conditional Moments of Brownian Motion and Brownian Bridges from Noisy Data

Formalization of Section 4 of Benjamin Davies,
*"Estimating sample paths of Gauss-Markov processes from noisy data"* (`arXiv:2404.00784`),
covering:

- Drifted Brownian motion `f(x) = f(0) + μ x + σ W(x)` with unknown initial value
  `f(0) ~ N(μ₀, σ₀²)` and its Gauss–Markov characterization (`isGaussMarkov_driftedBrownian`),
  mean function `m(x) = μ₀ + μ x`, and covariance function `C(x, x') = σ₀² + σ² min{x, x'}`;
- Corollary 1: Gaussian conditional distribution and exact
  conditional mean and variance formulas in the left tail (`corollary_moments_brownian_left`),
  interior bracket (`corollary_moments_brownian_mid`, with strict spacing `x_k < x_{k+1}`), and
  right tail (`corollary_moments_brownian_right`);
- Piecewise-linear interpolation when `f(0) = μ₀` is known (`knownInitialPiecewiseLinear`,
  `pointwiseEstimate_knownInitial_eq`) and the zero-noise MSE with midpoint maxima
  (Footnote 5, `knownInitialZeroNoiseMse`, `knownInitialZeroNoiseMse_le_midpoint_left`,
  `knownInitialZeroNoiseMse_le_midpoint_mid`);
- Zero-noise Brownian bridge specialization (`zeroNoise_brownianBridge_moments`) and the
  repaired unknown-endpoint Brownian bridge formulas (`brownianBridge_unknown_endpoints`).

## Main declarations

- `Papers.arxiv_2404_00784.driftedBrownian`: sample path `f₀ ω + μ * x + σ * W x ω`.
- `Papers.arxiv_2404_00784.isGaussMarkov_driftedBrownian`: Gauss–Markov property `(G)+(M)` for
  drifted Brownian motion.
- `Papers.arxiv_2404_00784.corollary_moments_brownian_gaussian`,
  `Papers.arxiv_2404_00784.corollary_moments_brownian_left`,
  `Papers.arxiv_2404_00784.corollary_moments_brownian_mid`,
  `Papers.arxiv_2404_00784.corollary_moments_brownian_right`: Corollary 1.
- `Papers.arxiv_2404_00784.knownInitialPiecewiseLinear`,
  `Papers.arxiv_2404_00784.pointwiseEstimate_knownInitial_eq`: piecewise-linear estimator for
  known initial value `f(0) = μ₀`.
- `Papers.arxiv_2404_00784.knownInitialZeroNoiseMse`,
  `Papers.arxiv_2404_00784.condVar_knownInitial_zeroNoise_eq`,
  `Papers.arxiv_2404_00784.knownInitialZeroNoiseMse_le_midpoint_left`,
  `Papers.arxiv_2404_00784.knownInitialZeroNoiseMse_le_midpoint_mid`: Footnote 5 MSE and
  piecewise midpoint maxima.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec:brownian}`, Corollary 1
  `\label{crly:moments-brownian}`, Figure 1 parameters, Footnote 5, and Brownian bridge
  equations lines 377–401).
- `proofs/moments-brownian.tex`.

## Formalization Notes

- In Corollary 1(ii) (`\label{crly:moments-brownian}`, line 311 of `main.tex`), the weights
  divide by `x_{k+1} - x_k`, which vanishes when `x_k = x_{k+1}` (permitted by non-decreasing
  `x_i`). `corollary_moments_brownian_mid` assumes `x k₀ < x k₁`, under which the formula holds
  for all `σ₀, σ ≥ 0`.
- In Section 4 (`\label{sec:brownian}`, line 398 of `main.tex`), the unknown-endpoint
  Brownian bridge variance prints
  `((1 - x)^2 σ₁^2 + 2x(1 - x)ρσ₁σ₂ + x^2 σ₂^2) / (x_2 - x_1)^2` instead of
  `((x_2 - x)^2 σ₁^2 + 2(x_2 - x)(x - x_1)ρσ₁σ₂ + (x - x_1)^2 σ₂^2) / (x_2 - x_1)^2`,
  and `μ₁, μ₂` in eq. (384) represent the posterior conditional means
  `E[f(x_1) | \mathcal{D}]` and `E[f(x_2) | \mathcal{D}]`. Both are repaired in
  `brownianBridge_unknown_endpoints`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace NNReal

namespace Papers.arxiv_2404_00784

/-! ### 1. Drifted Brownian Motion and Gauss–Markov Verification -/

section DriftedBrownianDef

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sample path `{f(x)}_{x ≥ 0}` of a Brownian motion with drift `μ`, scale `σ`, standard Wiener
process `W`, and initial value `f₀`: `f(x) = f₀ + μ x + σ W(x)`. -/
def driftedBrownian (f₀ : Ω → ℝ) (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ≥0) (ω : Ω) : ℝ :=
  f₀ ω + μ * (x : ℝ) + σ * W x ω

omit [MeasurableSpace Ω] in
/-- Definitional expansion of `driftedBrownian`. -/
lemma driftedBrownian_def (f₀ : Ω → ℝ) (μ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : ℝ≥0) (ω : Ω) :
    driftedBrownian f₀ μ σ W x ω = f₀ ω + μ * (x : ℝ) + σ * W x ω := rfl

/-- Coordinate measurability of `driftedBrownian`. -/
lemma measurable_driftedBrownian {f₀ : Ω → ℝ} (hf₀ : Measurable f₀) (μ σ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ x : ℝ≥0, Measurable (W x)) (x : ℝ≥0) :
    Measurable (driftedBrownian f₀ μ σ W x) :=
  (hf₀.add measurable_const).add (measurable_const.mul (hW x))

end DriftedBrownianDef

section DriftedBrownianProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasGaussianLaw_add_const_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : Ω → E} (hX : HasGaussianLaw X P) (c : E) :
    HasGaussianLaw (fun ω ↦ c + X ω) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hdir : IsGaussian (Measure.dirac c) := by
    rw [← ContinuousLinearMap.id_apply c (R₁ := ℝ)]
    infer_instance
  have hc_gauss : HasGaussianLaw (fun _ : Ω ↦ c) P := by
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    exact hdir
  have hind : IndepFun (fun _ : Ω ↦ c) X P := indepFun_const_left c X
  exact ProbabilityTheory.iIndepFun.hasGaussianLaw_fun_add hc_gauss hX hind

/-- Every finite tuple `(f(t i))_{i : ι}` of a drifted Brownian motion has a Gaussian law. -/
theorem hasGaussianLaw_tuple_driftedBrownian
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (_hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {ι : Type*} [Finite ι] (t : ι → ℝ≥0) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ driftedBrownian f₀ μ σ W (t i) ω) P := by
  classical
  let := Fintype.ofFinite ι
  let I : Finset ℝ≥0 := Finset.univ.image t
  let L₀ : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : ι ↦ ContinuousLinearMap.id ℝ ℝ)
  let L₁ : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : ι ↦
        σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
          ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)
  let constVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ μ * (t i : ℝ)
  have hdecomp : (fun ω ↦ WithLp.toLp 2 fun i ↦ driftedBrownian f₀ μ σ W (t i) ω) =
      fun ω ↦ constVec + (L₀ (f₀ ω) + L₁ (fun j : I ↦ W j.1 ω)) := by
    ext ω i
    simp only [driftedBrownian_def, PiLp.add_apply, constVec, L₀, L₁]
    change f₀ ω + μ * (t i : ℝ) + σ * W (t i) ω =
      μ * (t i : ℝ) + (f₀ ω + σ * W (t i) ω)
    ring
  rw [hdecomp]
  have h0 : HasGaussianLaw (fun ω ↦ L₀ (f₀ ω)) P := hf₀_law.hasGaussianLaw.map L₀
  have h1 : HasGaussianLaw (fun ω ↦ L₁ (fun j : I ↦ W j.1 ω)) P :=
    (hW.hasLaw I).hasGaussianLaw.map L₁
  have hind : IndepFun (fun ω ↦ L₀ (f₀ ω)) (fun ω ↦ L₁ (fun j : I ↦ W j.1 ω)) P := by
    have hL₁_meas : Measurable (fun g : ℝ≥0 → ℝ ↦ L₁ (fun j : I ↦ g j.1)) :=
      L₁.continuous.measurable.comp (Finset.measurable_restrict I)
    exact hf₀W.comp L₀.continuous.measurable hL₁_meas
  exact hasGaussianLaw_add_const_vec
    (ProbabilityTheory.iIndepFun.hasGaussianLaw_fun_add h0 h1 hind) constVec

/-- Mean function `m(x) = μ₀ + μ x` of a drifted Brownian motion. -/
theorem meanFun_driftedBrownian
    {W : ℝ≥0 → Ω → ℝ} (_hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (_hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P) (μ σ : ℝ) (x : ℝ≥0) :
    meanFun (driftedBrownian f₀ μ σ W) P x = μ₀ + μ * (x : ℝ) := by
  have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
  rw [meanFun_def]
  have hf₀_int : Integrable f₀ P := hf₀_law.hasGaussianLaw.integrable
  have hW_int : Integrable (fun ω ↦ σ * W x ω) P :=
    (hW.integrable_eval x).const_mul σ
  have h1 : (∫ ω, driftedBrownian f₀ μ σ W x ω ∂P) =
      (∫ ω, (f₀ ω + μ * (x : ℝ)) ∂P) + ∫ ω, σ * W x ω ∂P :=
    integral_add (hf₀_int.add (integrable_const _)) hW_int
  have h2 : (∫ ω, (f₀ ω + μ * (x : ℝ)) ∂P) =
      (∫ ω, f₀ ω ∂P) + ∫ _ : Ω, μ * (x : ℝ) ∂P :=
    integral_add hf₀_int (integrable_const _)
  rw [h1, h2, hf₀_law.integral_eq, integral_id_gaussianReal,
    integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
    integral_const_mul, hW.integral_eval x, mul_zero, add_zero]

/-- Covariance function `C(x, x') = σ₀² + σ² min{x, x'}` of a drifted Brownian motion. -/
theorem covFun_driftedBrownian
    {W : ℝ≥0 → Ω → ℝ} (_hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) (x x' : ℝ≥0) :
    covFun (driftedBrownian f₀ μ σ W) P x x' = (v₀ : ℝ) + σ ^ 2 * min (x : ℝ) (x' : ℝ) := by
  have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
  rw [covFun_def]
  have hshift1 : driftedBrownian f₀ μ σ W x =
      fun ω ↦ (f₀ + fun ω' ↦ σ * W x ω') ω + μ * (x : ℝ) := by
    ext ω; dsimp only [driftedBrownian_def, Pi.add_apply]; ring
  have hshift2 : driftedBrownian f₀ μ σ W x' =
      fun ω ↦ (f₀ + fun ω' ↦ σ * W x' ω') ω + μ * (x' : ℝ) := by
    ext ω; dsimp only [driftedBrownian_def, Pi.add_apply]; ring
  have hf₀_lp : MemLp f₀ 2 P := hf₀_law.hasGaussianLaw.memLp_two
  have hWx_lp : MemLp (fun ω ↦ σ * W x ω) 2 P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval x).memLp_two.const_mul σ
  have hWx'_lp : MemLp (fun ω ↦ σ * W x' ω) 2 P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval x').memLp_two.const_mul σ
  rw [hshift1, hshift2,
    covariance_add_const_left ((hf₀_lp.add hWx_lp).integrable one_le_two),
    covariance_add_const_right ((hf₀_lp.add hWx'_lp).integrable one_le_two),
    covariance_add_left hf₀_lp hWx_lp (hf₀_lp.add hWx'_lp),
    covariance_add_right hf₀_lp hf₀_lp hWx'_lp,
    covariance_add_right hWx_lp hf₀_lp hWx'_lp]
  have hind1 : IndepFun f₀ (fun ω ↦ σ * W x' ω) P :=
    hf₀W.comp measurable_id ((measurable_const_mul σ).comp (measurable_pi_apply x'))
  have hind2 : IndepFun (fun ω ↦ σ * W x ω) f₀ P :=
    (hf₀W.comp measurable_id ((measurable_const_mul σ).comp (measurable_pi_apply x))).symm
  have hcov0 : cov[f₀, f₀; P] = (v₀ : ℝ) := by
    rw [covariance_self hf₀_meas.aemeasurable, hf₀_law.variance_eq, variance_id_gaussianReal]
  have hcov1 : cov[f₀, fun ω ↦ σ * W x' ω; P] = 0 :=
    hind1.covariance_eq_zero hf₀_lp hWx'_lp
  have hcov2 : cov[fun ω ↦ σ * W x ω, f₀; P] = 0 :=
    hind2.covariance_eq_zero hWx_lp hf₀_lp
  have hcovW : cov[fun ω ↦ σ * W x ω, fun ω ↦ σ * W x' ω; P] =
      σ ^ 2 * min (x : ℝ) (x' : ℝ) := by
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval x x']
    rw [NNReal.coe_min]
    ring
  rw [hcov0, hcov1, hcov2, hcovW]
  ring

/-- Variance function `V(x) = σ₀² + σ² x` of a drifted Brownian motion. -/
theorem varFun_driftedBrownian
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) (x : ℝ≥0) :
    varFun (driftedBrownian f₀ μ σ W) P x = (v₀ : ℝ) + σ ^ 2 * (x : ℝ) := by
  rw [varFun_def, covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ x x, min_self]

/-- A drifted Brownian motion `f(x) = f₀ + μ x + σ W(x)` with `f₀ ~ N(μ₀, σ₀²)` independent of `W`
is a Gauss–Markov process (`(G)+(M)`). -/
theorem isGaussMarkov_driftedBrownian [StandardBorelSpace Ω] [IsFiniteMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) :
    IsGaussMarkov (driftedBrownian f₀ μ σ W) P where
  isGaussianProcess :=
    { hasGaussianLaw := fun I ↦ by
        have h := (hasGaussianLaw_tuple_driftedBrownian hW hf₀_meas hf₀_law hf₀W μ σ
          (fun i : I ↦ i.1)).map_equiv (EuclideanSpace.equiv I ℝ)
        exact h }
  measurable := measurable_driftedBrownian hf₀_meas μ σ hWm
  condIndepFun := fun {x x' x''} h1 h2 ↦ by
    have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
    let f := driftedBrownian f₀ μ σ W
    let t : Unit ⊕ Unit ⊕ Unit → ℝ≥0
      | Sum.inl () => x
      | Sum.inr (Sum.inl ()) => x''
      | Sum.inr (Sum.inr ()) => x'
    let Z : Ω → EuclideanSpace ℝ (Unit ⊕ Unit ⊕ Unit) := fun ω ↦ WithLp.toLp 2 fun u ↦ f (t u) ω
    have hZm : Measurable Z :=
      (MeasurableEquiv.toLp 2 _).measurable.comp
        (Measurable.of_eval fun u ↦ measurable_driftedBrownian hf₀_meas μ σ hWm (t u))
    have hZ_gauss : HasGaussianLaw Z P :=
      hasGaussianLaw_tuple_driftedBrownian hW hf₀_meas hf₀_law hf₀W μ σ t
    obtain ⟨hZ_law, hS⟩ := hasLaw_multivariateGaussian_of_hasGaussianLaw hZm hZ_gauss
    let S : Matrix (Unit ⊕ Unit ⊕ Unit) (Unit ⊕ Unit ⊕ Unit) ℝ :=
      Matrix.of fun u v ↦ cov[fun ω ↦ Z ω u, fun ω ↦ Z ω v; P]
    have hschur := (condIndepFun_triple_of_hasLaw_multivariateGaussian_iff hZm hZ_law hS).mpr ?_
    · have hproj₁ : driftedBrownian f₀ μ σ W x = (fun z : EuclideanSpace ℝ Unit ↦ z ()) ∘
          (fun ω ↦ WithLp.toLp 2 fun i : Unit ↦ Z ω (Sum.inl i)) := rfl
      have hproj₂ : driftedBrownian f₀ μ σ W x'' = (fun z : EuclideanSpace ℝ Unit ↦ z ()) ∘
          (fun ω ↦ WithLp.toLp 2 fun j : Unit ↦ Z ω (Sum.inr (Sum.inl j))) := rfl
      let e₁ : ℝ ≃ᵐ EuclideanSpace ℝ Unit :=
        (MeasurableEquiv.funUnique Unit ℝ).symm.trans (MeasurableEquiv.toLp 2 (Unit → ℝ))
      have hproj₃ : (fun ω ↦ WithLp.toLp 2 fun k : Unit ↦ Z ω (Sum.inr (Sum.inr k))) =
          e₁ ∘ driftedBrownian f₀ μ σ W x' := by
        ext ω ⟨⟩; rfl
      have hm1 : Measurable (fun z : EuclideanSpace ℝ Unit ↦ z ()) :=
        (EuclideanSpace.proj ()).continuous.measurable
      have hm2 : Measurable (fun z : EuclideanSpace ℝ Unit ↦ z ()) :=
        (EuclideanSpace.proj ()).continuous.measurable
      rw [hproj₁, hproj₂]
      convert hschur.comp hm1 hm2 using 2
      rw [hproj₃]
      exact (comap_measurableEquiv_comp e₁ (driftedBrownian f₀ μ σ W x')).symm
    · ext ⟨⟩ ⟨⟩
      have h33 : S.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) =
          Matrix.of fun (_ _ : Unit) ↦ varFun f P x' := by
        ext ⟨⟩ ⟨⟩; rfl
      simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.mul_apply, Fintype.sum_unique]
      rw [h33, unit_covariancePseudoInverse_apply (varFun f P x') (varFun_nonneg f P x')]
      change covFun f P x x'' = covFun f P x x' * (varFun f P x')⁻¹ * covFun f P x' x''
      simp only [f, covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ,
        varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ]
      have hmin12 : min (x : ℝ) (x'' : ℝ) = (x : ℝ) :=
        min_eq_left (NNReal.coe_le_coe.mpr (le_of_lt (lt_trans h1 h2)))
      have hmin13 : min (x : ℝ) (x' : ℝ) = (x : ℝ) :=
        min_eq_left (NNReal.coe_le_coe.mpr (le_of_lt h1))
      have hmin32 : min (x' : ℝ) (x'' : ℝ) = (x' : ℝ) :=
        min_eq_left (NNReal.coe_le_coe.mpr (le_of_lt h2))
      rw [hmin12, hmin13, hmin32]
      by_cases hv : (v₀ : ℝ) + σ ^ 2 * (x' : ℝ) = 0
      · have hv0 : (v₀ : ℝ) = 0 := by nlinarith [v₀.coe_nonneg, sq_nonneg σ, x'.coe_nonneg]
        have hσx' : σ ^ 2 * (x' : ℝ) = 0 := by linarith
        have hx'_pos : (0 : ℝ) < (x' : ℝ) := lt_of_le_of_lt x.2 h1
        have hσ0 : σ ^ 2 = 0 := (mul_eq_zero.mp hσx').resolve_right hx'_pos.ne'
        simp [hv0, hσ0]
      · field_simp [hv]

end DriftedBrownianProperties

/-! ### 2. Corollary 1 (`crly:moments-brownian`): Conditional Moments of Brownian Motion -/

section CorollaryMomentsBrownian

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P]

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- **Equation (`eq:conditional-variance-1-brownian`)**:
For any drifted Brownian motion `f` with initial variance `v₀` and scale `σ`,
`V(x) - C(x, x')^2 / V(x')` equals `((v₀ + σ^2 x) / (v₀ + σ^2 x')) * σ^2 * (x' - x)` if `x ≤ x'`,
and `σ^2 * (x - x')` otherwise (valid for all `v₀, σ ≥ 0`). -/
theorem condVar_one_driftedBrownian
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) (x x' : ℝ≥0) :
    let f := driftedBrownian f₀ μ σ W
    varFun f P x - covFun f P x x' ^ 2 / varFun f P x' =
      if x ≤ x' then ((v₀ : ℝ) + σ ^ 2 * (x : ℝ)) / ((v₀ : ℝ) + σ ^ 2 * (x' : ℝ)) *
        (σ ^ 2 * ((x' : ℝ) - (x : ℝ)))
      else σ ^ 2 * ((x : ℝ) - (x' : ℝ)) := by
  intro f
  simp only [f, varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ,
    covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ]
  split_ifs with hxx'
  · rw [min_eq_left (NNReal.coe_le_coe.mpr hxx')]
    by_cases hv : (v₀ : ℝ) + σ ^ 2 * (x' : ℝ) = 0
    · have hv0 : (v₀ : ℝ) = 0 := by nlinarith [v₀.coe_nonneg, sq_nonneg σ, x'.coe_nonneg]
      have hσx' : σ ^ 2 * (x' : ℝ) = 0 := by linarith
      have hσx : σ ^ 2 * (x : ℝ) = 0 := by
        rcases mul_eq_zero.mp hσx' with h | h
        · simp [h]
        · have hx0 : (x : ℝ) = 0 := le_antisymm (h ▸ hxx') x.2
          simp [hx0]
      simp [hv0, hσx', hσx]
    · field_simp [hv]
      ring
  · have hx'x : x' ≤ x := le_of_not_ge hxx'
    rw [min_eq_right (NNReal.coe_le_coe.mpr hx'x)]
    by_cases hv : (v₀ : ℝ) + σ ^ 2 * (x' : ℝ) = 0
    · have hv0 : (v₀ : ℝ) = 0 := by nlinarith [v₀.coe_nonneg, sq_nonneg σ, x'.coe_nonneg]
      have hσx' : σ ^ 2 * (x' : ℝ) = 0 := by linarith
      have hx'0 : (x' : ℝ) = 0 ∨ σ = 0 := by
        rcases mul_eq_zero.mp hσx' with h | h
        · exact Or.inr (sq_eq_zero_iff.mp h)
        · exact Or.inl h
      rcases hx'0 with h | h
      · simp [hv0, h]
      · simp [hv0, h]
    · field_simp [hv]
      ring

/-- **Corollary 1, Gaussianity (`crly:moments-brownian`, line 299)**:
For a drifted Brownian motion `f` and noisy data `y_i = f(x_i) + ε_i`, the conditional distribution
`f(t) | \mathcal{D}` is Gaussian for every `t ≥ 0`. -/
theorem corollary_moments_brownian_gaussian
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) (t : ℝ≥0) {n : ℕ} (x : Fin n → ℝ≥0) {ε : Ω → Fin n → ℝ}
    (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ driftedBrownian f₀ μ σ W s ω) ε P) :
    let f := driftedBrownian f₀ μ σ W
    let y := noisyObs f x ε
    ∀ᵐ y₂ ∂(P.map y), IsGaussian (condDistrib (f t) y P y₂) :=
  (theorem_moments_arbitrary_gaussian
    (isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ)
    t x hε_meas hε_gauss hfε_indep).2

/-- **Corollary 1(i) (`crly:moments-brownian`, lines 305–309)**:
If `t ≤ x_0` (with `x` non-decreasing), then
`E[f(t) | \mathcal{D}] =`
`μ₀ + μ t + ((σ₀² + σ² t) / (σ₀² + σ² x_0)) (E[f(x_0) | \mathcal{D}] - μ₀ - μ x_0)`
and
`Var(f(t) | \mathcal{D}) =`
`((σ₀² + σ² t) / (σ₀² + σ² x_0))^2 Var(f(x_0) | \mathcal{D}) +`
`((σ₀² + σ² t) / (σ₀² + σ² x_0)) σ² (x_0 - t)`. -/
theorem corollary_moments_brownian_left
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ≥0} (hx : Monotone x)
    {t : ℝ≥0} (ht : t ≤ x ⟨0, hn⟩)
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ driftedBrownian f₀ μ σ W s ω) ε P) :
    let f := driftedBrownian f₀ μ σ W
    let i₀ : Fin n := ⟨0, hn⟩
    let y := noisyObs f x ε
    let ratio := ((v₀ : ℝ) + σ ^ 2 * (t : ℝ)) / ((v₀ : ℝ) + σ ^ 2 * (x i₀ : ℝ))
    pointwiseEstimate P f x ε t =ᵐ[P]
      (fun ω ↦ μ₀ + μ * (t : ℝ) +
        ratio * (pointwiseEstimate P f x ε (x i₀) ω - μ₀ - μ * (x i₀ : ℝ))) ∧
    condVar P (f t) y =ᵐ[P]
      (fun ω ↦ ratio ^ 2 * condVar P (f (x i₀)) y ω +
        ratio * (σ ^ 2 * ((x i₀ : ℝ) - (t : ℝ)))) := by
  intro f i₀ y ratio
  have hf := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ
  obtain ⟨hce, hcv⟩ := theorem_moments_arbitrary_left hf hn hx ht hε_meas hε_gauss hfε_indep
  have hm_t := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ t
  have hm_0 := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ (x i₀)
  have hc_0t : covFun f P (x i₀) t / varFun f P (x i₀) = ratio := by
    rw [covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x i₀) t,
      varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x i₀),
      min_eq_right (NNReal.coe_le_coe.mpr ht)]
  have hcv_1 := condVar_one_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x i₀)
  rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim] at hcv_1
  refine ⟨?_, ?_⟩
  · filter_upwards [hce] with ω hω
    rw [hω, hm_t, hm_0, hc_0t]
    ring
  · filter_upwards [hcv] with ω hω
    rw [hω, hc_0t, hcv_1]

/-- **Corollary 1(iii) (`crly:moments-brownian`, lines 326–330)**:
If `x_{n-1} ≤ t` (with `x` non-decreasing), then
`E[f(t) | \mathcal{D}] = E[f(x_{n-1}) | \mathcal{D}] + μ (t - x_{n-1})`
and
`Var(f(t) | \mathcal{D}) = Var(f(x_{n-1}) | \mathcal{D}) + σ² (t - x_{n-1})`. -/
theorem corollary_moments_brownian_right
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ≥0} (hx : Monotone x)
    {t : ℝ≥0} (ht : x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t)
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ driftedBrownian f₀ μ σ W s ω) ε P) :
    let f := driftedBrownian f₀ μ σ W
    let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let y := noisyObs f x ε
    pointwiseEstimate P f x ε t =ᵐ[P]
      (fun ω ↦ pointwiseEstimate P f x ε (x i₁) ω + μ * ((t : ℝ) - (x i₁ : ℝ))) ∧
    condVar P (f t) y =ᵐ[P]
      (fun ω ↦ condVar P (f (x i₁)) y ω + σ ^ 2 * ((t : ℝ) - (x i₁ : ℝ))) := by
  intro f i₁ y
  have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
  have hf := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ
  obtain ⟨hce, hcv⟩ := theorem_moments_arbitrary_right hf hn hx ht hε_meas hε_gauss hfε_indep
  have hm_t := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ t
  have hm_1 := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ (x i₁)
  have hcv_1 := condVar_one_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x i₁)
  have hcv_1_eq : varFun f P t - covFun f P t (x i₁) ^ 2 / varFun f P (x i₁) =
      σ ^ 2 * ((t : ℝ) - (x i₁ : ℝ)) := by
    rw [hcv_1]
    split_ifs with htx
    · have heq : t = x i₁ := le_antisymm htx ht
      rw [heq]
      ring
    · rfl
  have hym : Measurable y := measurable_noisyObs (fun i ↦ hf.measurable (x i)) hε_meas
  by_cases hv : varFun f P (x i₁) = 0
  · have hvar_eq : (v₀ : ℝ) + σ ^ 2 * (x i₁ : ℝ) = 0 := by
      rw [← varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x i₁), hv]
    have hv0 : (v₀ : ℝ) = 0 := by nlinarith [v₀.coe_nonneg, sq_nonneg σ, (x i₁).coe_nonneg]
    have hσx : σ ^ 2 * (x i₁ : ℝ) = 0 := by linarith
    have hae_1 : f (x i₁) =ᵐ[P] fun _ ↦ μ₀ + μ * (x i₁ : ℝ) := by
      have h := ae_eq_integral_of_variance_eq_zero (hf.memLp_two_eval (x i₁))
        (by rw [← hf.varFun_eq_variance (x i₁), hv])
      rw [← meanFun_def, hm_1] at h
      exact h
    have hce_1 : pointwiseEstimate P f x ε (x i₁) =ᵐ[P] fun _ ↦ μ₀ + μ * (x i₁ : ℝ) :=
      (condExp_congr_ae hae_1).trans (condExp_const hym.comap_le _).eventuallyEq
    have hcv_10 : condVar P (f (x i₁)) y =ᵐ[P] 0 := by
      have hexp : (fun ω ↦ (f (x i₁) ω - pointwiseEstimate P f x ε (x i₁) ω) ^ 2) =ᵐ[P] 0 := by
        filter_upwards [hae_1, hce_1] with ω h1 h2
        simp [h1, h2]
      exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])
    rcases mul_eq_zero.mp hσx with hσ0 | hx0
    · have hσ : σ = 0 := sq_eq_zero_iff.mp hσ0
      have hzero_t : varFun f P t = 0 := by
        rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t, hv0, hσ0, zero_mul, add_zero]
      have hae_t : f t =ᵐ[P] fun _ ↦ μ₀ + μ * (t : ℝ) := by
        have h := ae_eq_integral_of_variance_eq_zero (hf.memLp_two_eval t)
          (by rw [← hf.varFun_eq_variance t, hzero_t])
        rw [← meanFun_def, hm_t] at h
        exact h
      have hce_t : pointwiseEstimate P f x ε t =ᵐ[P] fun _ ↦ μ₀ + μ * (t : ℝ) :=
        (condExp_congr_ae hae_t).trans (condExp_const hym.comap_le _).eventuallyEq
      have hcv_t0 : condVar P (f t) y =ᵐ[P] 0 := by
        have hexp : (fun ω ↦ (f t ω - pointwiseEstimate P f x ε t ω) ^ 2) =ᵐ[P] 0 := by
          filter_upwards [hae_t, hce_t] with ω h1 h2
          simp [h1, h2]
        exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])
      refine ⟨?_, ?_⟩
      · filter_upwards [hce_t, hce_1] with ω h1 h2
        rw [h1, h2]
        ring
      · filter_upwards [hcv_t0, hcv_10] with ω h1 h2
        simp [h1, h2, hσ]
    · have hx0' : x i₁ = 0 := NNReal.coe_injective hx0
      have hxi0 : ∀ i : Fin n, x i = 0 := fun i ↦
        le_antisymm (hx0' ▸ hx (Nat.le_pred_of_lt i.isLt)) bot_le
      have hae_f0 : f₀ =ᵐ[P] fun _ ↦ μ₀ := by
        have hv₀_var : Var[f₀; P] = 0 := by
          rw [hf₀_law.variance_eq, variance_id_gaussianReal, hv0]
        have h := ae_eq_integral_of_variance_eq_zero hf₀_law.hasGaussianLaw.memLp_two hv₀_var
        rw [hf₀_law.integral_eq, integral_id_gaussianReal] at h
        exact h
      have hW0 : W 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
        have hvarW0 : Var[W 0; P] = 0 := by
          rw [← covariance_self (hWm 0).aemeasurable, hW.covariance_eval 0 0]
          simp
        have h := ae_eq_integral_of_variance_eq_zero
          (hW.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two hvarW0
        rw [hW.integral_eval 0] at h
        exact h
      have hy_eq_eps : y =ᵐ[P] fun ω ↦ WithLp.toLp 2 fun i ↦ μ₀ + ε ω i := by
        filter_upwards [hae_f0, hW0] with ω hf0_ω hw0_ω
        ext i
        change f (x i) ω + ε ω i = μ₀ + ε ω i
        rw [hxi0 i]
        change f₀ ω + μ * ((0 : ℝ≥0) : ℝ) + σ * W 0 ω + ε ω i = μ₀ + ε ω i
        rw [hf0_ω, hw0_ω, NNReal.coe_zero, mul_zero, add_zero, mul_zero, add_zero]
      let Y_eps : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ μ₀ + ε ω i
      have hm_eps : Measurable Y_eps :=
        (MeasurableEquiv.toLp 2 _).measurable.comp
          (Measurable.of_eval fun i ↦ measurable_const.add ((measurable_pi_apply i).comp hε_meas))
      have hind_t : IndepFun (f t) Y_eps P := by
        let L : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
          fun e ↦ WithLp.toLp 2 fun i ↦ μ₀ + e i
        have hL : Measurable L :=
          (MeasurableEquiv.toLp 2 _).measurable.comp
            (Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i))
        have hft_map : f t = (fun g : ℝ≥0 → ℝ ↦ g t) ∘ (fun ω s ↦ f s ω) := rfl
        have hL_map : Y_eps = L ∘ ε := rfl
        rw [hft_map, hL_map]
        exact hfε_indep.comp (measurable_pi_apply t) hL
      have hce_t_ind : pointwiseEstimate P f x ε t =ᵐ[P] fun _ ↦ μ₀ + μ * (t : ℝ) := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq hym.comap_le (hf.integrable_eval t)
          (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
          stronglyMeasurable_const.aestronglyMeasurable).symm
        rcases hs with ⟨B, hB, rfl⟩
        have hset_ae : y ⁻¹' B =ᵐ[P] Y_eps ⁻¹' B :=
          Filter.EventuallyEq.preimage hy_eq_eps B
        have hind_ind : IndepFun (f t) (Set.indicator (Y_eps ⁻¹' B) (fun _ ↦ (1 : ℝ))) P := by
          have hcomp : Set.indicator (Y_eps ⁻¹' B) (fun _ ↦ (1 : ℝ)) =
              (Set.indicator B (fun _ ↦ (1 : ℝ))) ∘ Y_eps := by
            ext ω; rfl
          rw [hcomp]
          exact hind_t.comp measurable_id (measurable_const.indicator hB)
        have hmul_int : ∫ ω, f t ω * (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            (∫ ω, f t ω ∂P) * ∫ ω, (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
          hind_ind.integral_fun_mul_eq_mul_integral (hf.measurable t).aestronglyMeasurable
            (aestronglyMeasurable_const.indicator (hm_eps hB))
        have hset_ind : ∫ ω in y ⁻¹' B, f t ω ∂P =
            ∫ ω, f t ω * (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [setIntegral_congr_set hset_ae, ← integral_indicator (hm_eps hB)]
          refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
          by_cases hω : ω ∈ Y_eps ⁻¹' B <;> simp [hω]
        have hconst_int : ∫ ω in y ⁻¹' B, (μ₀ + μ * (t : ℝ)) ∂P =
            (μ₀ + μ * (t : ℝ)) * ∫ ω, (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [setIntegral_congr_set hset_ae, setIntegral_const, smul_eq_mul,
            integral_indicator (hm_eps hB), integral_const, smul_eq_mul, mul_one, mul_comm]
          simp [Measure.real]
        rw [hset_ind, hmul_int, hconst_int, show ∫ ω, f t ω ∂P = μ₀ + μ * (t : ℝ) from hm_t]
      have hcv_t : condVar P (f t) y =ᵐ[P] fun _ ↦ σ ^ 2 * (t : ℝ) := by
        have hsq_ce : P[(fun ω ↦ (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2) |
            MeasurableSpace.comap y inferInstance] =ᵐ[P] fun _ ↦ σ ^ 2 * (t : ℝ) := by
          have hsq_int : Integrable (fun ω ↦ (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2) P :=
            ((hf.memLp_two_eval t).sub (memLp_const _)).integrable_sq
          refine (ae_eq_condExp_of_forall_setIntegral_eq hym.comap_le hsq_int
            (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
            stronglyMeasurable_const.aestronglyMeasurable).symm
          rcases hs with ⟨B, hB, rfl⟩
          have hset_ae : y ⁻¹' B =ᵐ[P] Y_eps ⁻¹' B :=
            Filter.EventuallyEq.preimage hy_eq_eps B
          have hind_sq : IndepFun (fun ω ↦ (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2)
              (Set.indicator (Y_eps ⁻¹' B) (fun _ ↦ (1 : ℝ))) P := by
            have hcomp : Set.indicator (Y_eps ⁻¹' B) (fun _ ↦ (1 : ℝ)) =
                (Set.indicator B (fun _ ↦ (1 : ℝ))) ∘ Y_eps := by
              ext ω; rfl
            rw [hcomp]
            exact hind_t.comp ((measurable_id.sub measurable_const).pow_const 2)
              (measurable_const.indicator hB)
          have hmul_int :
              ∫ ω, (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2 *
                  (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
                (∫ ω, (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2 ∂P) *
                  ∫ ω, (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
            hind_sq.integral_fun_mul_eq_mul_integral
              (((hf.measurable t).sub measurable_const).pow_const 2).aestronglyMeasurable
              (aestronglyMeasurable_const.indicator (hm_eps hB))
          have hset_ind : ∫ ω in y ⁻¹' B, (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2 ∂P =
              ∫ ω, (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2 *
                (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [setIntegral_congr_set hset_ae, ← integral_indicator (hm_eps hB)]
            refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
            by_cases hω : ω ∈ Y_eps ⁻¹' B <;> simp [hω]
          have hconst_int : ∫ ω in y ⁻¹' B, (σ ^ 2 * (t : ℝ)) ∂P =
              (σ ^ 2 * (t : ℝ)) * ∫ ω, (Y_eps ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [setIntegral_congr_set hset_ae, setIntegral_const, smul_eq_mul,
              integral_indicator (hm_eps hB), integral_const, smul_eq_mul, mul_one, mul_comm]
            simp [Measure.real]
          have hvar_int : ∫ ω, (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2 ∂P = σ ^ 2 * (t : ℝ) := by
            have h := variance_eq_integral (μ := P) (hf.measurable t).aemeasurable
            rw [← hf.varFun_eq_variance t,
              varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t, hv0, zero_add] at h
            change σ ^ 2 * (t : ℝ) = ∫ ω, (f t ω - meanFun f P t) ^ 2 ∂P at h
            rw [hm_t] at h
            exact h.symm
          rw [hset_ind, hmul_int, hconst_int, hvar_int]
        have hcongr : (fun ω ↦ (f t ω - pointwiseEstimate P f x ε t ω) ^ 2) =ᵐ[P]
            (fun ω ↦ (f t ω - (μ₀ + μ * (t : ℝ))) ^ 2) := by
          filter_upwards [hce_t_ind] with ω hω
          rw [hω]
        exact (condExp_congr_ae hcongr).trans hsq_ce
      refine ⟨?_, ?_⟩
      · filter_upwards [hce_t_ind, hce_1] with ω h1 h2
        rw [h1, h2, hx0]
        ring
      · filter_upwards [hcv_t, hcv_10] with ω h1 h2
        have h2' : condVar P (f (x i₁)) y ω = 0 := h2
        rw [h1, h2', hx0]
        ring
  · have hratio : covFun f P (x i₁) t / varFun f P (x i₁) = 1 := by
      rw [covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x i₁) t,
        min_eq_left (NNReal.coe_le_coe.mpr ht),
        ← varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x i₁), div_self hv]
    refine ⟨?_, ?_⟩
    · filter_upwards [hce] with ω hω
      rw [hω, hm_t, hm_1, hratio]
      ring
    · filter_upwards [hcv] with ω hω
      rw [hω, hratio, one_pow, one_mul, hcv_1_eq]

/-- **Corollary 1(ii) (`crly:moments-brownian`, lines 310–323)**:
If `x_k ≤ t ≤ x_{k+1}` and `x_k < x_{k+1}` (with `x` non-decreasing), then
`E[f(t) | \mathcal{D}] =`
`((x_{k+1} - t) E[f(x_k) | \mathcal{D}] + (t - x_k) E[f(x_{k+1}) | \mathcal{D}]) / (x_{k+1} - x_k)`
and
`Var(f(t) | \mathcal{D}) =`
`(x_{k+1} - x_k)^{-2} [x_{k+1} - t, t - x_k] Var([f(x_k), f(x_{k+1})] | \mathcal{D}) *`
`[x_{k+1} - t, t - x_k]^T + σ² (x_{k+1} - t)(t - x_k) / (x_{k+1} - x_k)`
(valid for all `σ₀, σ ≥ 0`). -/
theorem corollary_moments_brownian_mid
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} {x : Fin n → ℝ≥0} (hx : Monotone x) {k : ℕ} (hk : k + 1 < n)
    (hstrict : x ⟨k, Nat.lt_of_succ_lt hk⟩ < x ⟨k + 1, hk⟩)
    {t : ℝ≥0} (ht₁ : x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t) (ht₂ : t ≤ x ⟨k + 1, hk⟩)
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ driftedBrownian f₀ μ σ W s ω) ε P) :
    let f := driftedBrownian f₀ μ σ W
    let k₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k₁ : Fin n := ⟨k + 1, hk⟩
    let y := noisyObs f x ε
    let d : ℝ := (x k₁ : ℝ) - (x k₀ : ℝ)
    let a : ℝ := ((x k₁ : ℝ) - (t : ℝ)) / d
    let b : ℝ := ((t : ℝ) - (x k₀ : ℝ)) / d
    pointwiseEstimate P f x ε t =ᵐ[P]
      (fun ω ↦ a * pointwiseEstimate P f x ε (x k₀) ω +
        b * pointwiseEstimate P f x ε (x k₁) ω) ∧
    condVar P (f t) y =ᵐ[P]
      (fun ω ↦ a ^ 2 * condVar P (f (x k₀)) y ω +
        2 * a * b * condCov P (f (x k₀)) (f (x k₁)) y ω +
        b ^ 2 * condVar P (f (x k₁)) y ω +
        σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / d) := by
  intro f k₀ k₁ y d a b
  have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hstrict).ne'
  have hf := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ
  have hym : Measurable y := measurable_noisyObs (fun i ↦ hf.measurable (x i)) hε_meas
  have hm_t := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ t
  have hm_0 := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ (x k₀)
  have hm_1 := meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ (x k₁)
  have hab_sum : a + b = 1 := by
    dsimp only [a, b, d]
    have hsum : ((x k₁ : ℝ) - (t : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ)) +
        ((t : ℝ) - (x k₀ : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ)) =
        ((x k₁ : ℝ) - (x k₀ : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ)) := by ring
    rw [hsum, div_self hd_ne]
  have hab_mean : meanFun f P t = a * meanFun f P (x k₀) + b * meanFun f P (x k₁) := by
    rw [hm_t, hm_0, hm_1]
    have ha : a * d = (x k₁ : ℝ) - (t : ℝ) := div_mul_cancel₀ _ hd_ne
    have hb : b * d = (t : ℝ) - (x k₀ : ℝ) := div_mul_cancel₀ _ hd_ne
    apply mul_right_cancel₀ hd_ne
    calc (μ₀ + μ * (t : ℝ)) * d
        = (a * d) * (μ₀ + μ * (x k₀ : ℝ)) + (b * d) * (μ₀ + μ * (x k₁ : ℝ)) := by
            rw [ha, hb]; dsimp only [d]; ring
      _ = (a * (μ₀ + μ * (x k₀ : ℝ)) + b * (μ₀ + μ * (x k₁ : ℝ))) * d := by ring
  by_cases hσ : σ = 0
  · have hvar_W_zero : ∀ s : ℝ≥0, (fun ω ↦ σ * W s ω) =ᵐ[P] 0 := fun s ↦ by
      rw [hσ]; exact ae_of_all P fun _ ↦ zero_mul _
    have hconst_diff : ∀ s : ℝ≥0, f s - f (x k₀) =ᵐ[P] fun _ ↦ μ * ((s : ℝ) - (x k₀ : ℝ)) :=
      fun s ↦ by
        filter_upwards [hvar_W_zero s, hvar_W_zero (x k₀)] with ω h1 h2
        change (f₀ ω + μ * (s : ℝ) + σ * W s ω) - (f₀ ω + μ * (x k₀ : ℝ) + σ * W (x k₀) ω) = _
        have e1 : σ * W s ω = 0 := h1
        have e2 : σ * W (x k₀) ω = 0 := h2
        rw [e1, e2]; ring
    have hlin_f : f t =ᵐ[P] fun ω ↦ a * f (x k₀) ω + b * f (x k₁) ω := by
      have ha : a * d = (x k₁ : ℝ) - (t : ℝ) := div_mul_cancel₀ _ hd_ne
      have hb : b * d = (t : ℝ) - (x k₀ : ℝ) := div_mul_cancel₀ _ hd_ne
      filter_upwards [hconst_diff t, hconst_diff (x k₁)] with ω ht0 h10
      have e1 : f t ω = f (x k₀) ω + μ * ((t : ℝ) - (x k₀ : ℝ)) := by
        change f t ω - f (x k₀) ω = μ * ((t : ℝ) - (x k₀ : ℝ)) at ht0
        linarith
      have e2 : f (x k₁) ω = f (x k₀) ω + μ * ((x k₁ : ℝ) - (x k₀ : ℝ)) := by
        change f (x k₁) ω - f (x k₀) ω = μ * ((x k₁ : ℝ) - (x k₀ : ℝ)) at h10
        linarith
      apply mul_right_cancel₀ hd_ne
      calc f t ω * d
          = (f (x k₀) ω + μ * ((t : ℝ) - (x k₀ : ℝ))) * d := by rw [e1]
        _ = (a * d) * f (x k₀) ω + (b * d) * (f (x k₀) ω + μ * ((x k₁ : ℝ) - (x k₀ : ℝ))) := by
              rw [ha, hb]; dsimp only [d]; ring
        _ = (a * f (x k₀) ω + b * f (x k₁) ω) * d := by rw [e2]; ring
    have hce_lin : pointwiseEstimate P f x ε t =ᵐ[P]
        fun ω ↦ a * pointwiseEstimate P f x ε (x k₀) ω +
          b * pointwiseEstimate P f x ε (x k₁) ω := by
      have ha_int : Integrable (fun ω ↦ a * f (x k₀) ω) P := (hf.integrable_eval (x k₀)).const_mul a
      have hb_int : Integrable (fun ω ↦ b * f (x k₁) ω) P := (hf.integrable_eval (x k₁)).const_mul b
      have hcon := condExp_congr_ae (m := MeasurableSpace.comap y inferInstance) hlin_f
      have hadd := condExp_add ha_int hb_int (MeasurableSpace.comap y inferInstance)
      have hsm1 := condExp_smul (m₀ := ‹MeasurableSpace Ω›) (μ := P) a (f (x k₀))
        (MeasurableSpace.comap y inferInstance)
      have hsm2 := condExp_smul (m₀ := ‹MeasurableSpace Ω›) (μ := P) b (f (x k₁))
        (MeasurableSpace.comap y inferInstance)
      filter_upwards [hcon, hadd, hsm1, hsm2] with ω hc ha hs1 hs2
      have h1 : P[(fun ω' ↦ a * f (x k₀) ω') + (fun ω' ↦ b * f (x k₁) ω') |
          MeasurableSpace.comap y inferInstance] ω =
          P[fun ω' ↦ a * f (x k₀) ω' | MeasurableSpace.comap y inferInstance] ω +
          P[fun ω' ↦ b * f (x k₁) ω' | MeasurableSpace.comap y inferInstance] ω := ha
      have h2 : P[fun ω' ↦ a * f (x k₀) ω' | MeasurableSpace.comap y inferInstance] ω =
          a * P[f (x k₀) | MeasurableSpace.comap y inferInstance] ω := hs1
      have h3 : P[fun ω' ↦ b * f (x k₁) ω' | MeasurableSpace.comap y inferInstance] ω =
          b * P[f (x k₁) | MeasurableSpace.comap y inferInstance] ω := hs2
      rw [pointwiseEstimate_def, hc]
      change P[(fun ω' ↦ a * f (x k₀) ω') + (fun ω' ↦ b * f (x k₁) ω') |
        MeasurableSpace.comap y inferInstance] ω = _
      rw [h1, h2, h3]
      rfl
    have hcv_lin : condVar P (f t) y =ᵐ[P]
        fun ω ↦ a ^ 2 * condVar P (f (x k₀)) y ω +
          2 * a * b * condCov P (f (x k₀)) (f (x k₁)) y ω +
          b ^ 2 * condVar P (f (x k₁)) y ω +
          σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / d := by
      have hcong := condVar_congr_ae (Z := y) hlin_f
      have hlc := condVar_linear_comb (Z := y) a b
        (hf.memLp_two_eval (x k₀)) (hf.memLp_two_eval (x k₁))
      filter_upwards [hcong, hlc] with ω h1 h2
      have h2' : condVar P (fun ω' ↦ a * f (x k₀) ω' + b * f (x k₁) ω') y ω =
          a ^ 2 * condVar P (f (x k₀)) y ω +
          2 * a * b * condCov P (f (x k₀)) (f (x k₁)) y ω +
          b ^ 2 * condVar P (f (x k₁)) y ω := h2
      rw [h1, h2', hσ]
      ring
    exact ⟨hce_lin, hcv_lin⟩
  · have hpos_k1 : 0 < (x k₁ : ℝ) :=
      lt_of_le_of_lt (x k₀).coe_nonneg (NNReal.coe_lt_coe.mpr hstrict)
    by_cases hv0_pos : (v₀ : ℝ) = 0 ∧ x k₀ = 0
    · obtain ⟨hv0, hk0⟩ := hv0_pos
      have hk0_coe : (x k₀ : ℝ) = 0 := congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hk0
      have hk0_var : varFun f P (x k₀) = 0 := by
        rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀), hv0, hk0_coe]
        ring
      have hae_k0 : f (x k₀) =ᵐ[P] fun _ ↦ μ₀ := by
        have h := ae_eq_integral_of_variance_eq_zero (hf.memLp_two_eval (x k₀))
          (by rw [← hf.varFun_eq_variance (x k₀), hk0_var])
        rw [← meanFun_def, hm_0, hk0_coe, mul_zero, add_zero] at h
        exact h
      have hce_k0 : pointwiseEstimate P f x ε (x k₀) =ᵐ[P] fun _ ↦ μ₀ :=
        (condExp_congr_ae hae_k0).trans (condExp_const hym.comap_le _).eventuallyEq
      have hcv_k0 : condVar P (f (x k₀)) y =ᵐ[P] 0 := by
        have hexp : (fun ω ↦ (f (x k₀) ω - pointwiseEstimate P f x ε (x k₀) ω) ^ 2) =ᵐ[P] 0 := by
          filter_upwards [hae_k0, hce_k0] with ω h1 h2
          simp [h1, h2]
        exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])
      have hcc_k0 : condCov P (f (x k₀)) (f (x k₁)) y =ᵐ[P] 0 := by
        have hexp : (fun ω ↦ (f (x k₀) ω - pointwiseEstimate P f x ε (x k₀) ω) *
            (f (x k₁) ω - pointwiseEstimate P f x ε (x k₁) ω)) =ᵐ[P] 0 := by
          filter_upwards [hae_k0, hce_k0] with ω h1 h2
          simp [h1, h2]
        exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])
      obtain ⟨hce_p, hcv_p⟩ := theorem_moments_arbitrary_mid_pseudoinv hf hx hk ht₁ ht₂
        hε_meas hε_gauss hfε_indep
      let S₁₃ : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ j ↦
        if j = 0 then covFun f P t (x k₀) else covFun f P t (x k₁)
      let S₃₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then varFun f P (x k₀) else covFun f P (x k₀) (x k₁))
        else (if j = 0 then covFun f P (x k₁) (x k₀) else varFun f P (x k₁))
      let s : Unit ⊕ Fin 2 → ℝ≥0
        | Sum.inl () => t
        | Sum.inr j => if j = 0 then x k₀ else x k₁
      let S_cond : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
        Matrix.of fun u v ↦ covFun f P (s u) (s v)
      have hv1_pos : 0 < σ ^ 2 * (x k₁ : ℝ) := mul_pos (sq_pos_of_ne_zero hσ) hpos_k1
      let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
        if i = 1 ∧ j = 1 then (σ ^ 2 * (x k₁ : ℝ))⁻¹ else 0
      have hS₃₃_00 : S₃₃ 0 0 = 0 := hk0_var
      have hS₃₃_01 : S₃₃ 0 1 = 0 := by
        change covFun f P (x k₀) (x k₁) = 0
        rw [covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀) (x k₁),
          min_eq_left (NNReal.coe_le_coe.mpr hstrict.le), hv0, hk0_coe]
        ring
      have hS₃₃_10 : S₃₃ 1 0 = 0 := by
        change covFun f P (x k₁) (x k₀) = 0
        rw [covFun_comm]
        exact hS₃₃_01
      have hS₃₃_11 : S₃₃ 1 1 = σ ^ 2 * (x k₁ : ℝ) := by
        change varFun f P (x k₁) = σ ^ 2 * (x k₁ : ℝ)
        rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₁), hv0, zero_add]
      have hS₃₃_eq : S₃₃ = Matrix.of fun i j : Fin 2 ↦
          if i = 1 ∧ j = 1 then σ ^ 2 * (x k₁ : ℝ) else 0 := by
        ext i j
        fin_cases i <;> fin_cases j
        · exact hS₃₃_00
        · exact hS₃₃_01
        · exact hS₃₃_10
        · exact hS₃₃_11
      have hS₃₃_psd : S₃₃.PosSemidef := by
        have hS_cond_eq : S_cond.submatrix Sum.inr Sum.inr = S₃₃ := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        obtain ⟨_, hSs⟩ := hf.hasLaw_tuple s
        exact hS_cond_eq ▸ hSs.submatrix Sum.inr
      have hpen : P₂ = S₃₃.covariancePseudoInverse := by
        refine Matrix.eq_covariancePseudoInverse_of_penrose hS₃₃_psd ?_ ?_ ?_ ?_
        · ext i j; fin_cases i <;> fin_cases j
          · simp [hS₃₃_eq, P₂, Matrix.mul_apply]
          · simp [hS₃₃_eq, P₂, Matrix.mul_apply]
          · simp [hS₃₃_eq, P₂, Matrix.mul_apply, Fin.sum_univ_two]
          · simp only [hS₃₃_eq, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
            norm_num
            field_simp [hv1_pos.ne']
        · ext i j; fin_cases i <;> fin_cases j
          · simp [hS₃₃_eq, P₂, Matrix.mul_apply]
          · simp [hS₃₃_eq, P₂, Matrix.mul_apply]
          · simp [hS₃₃_eq, P₂, Matrix.mul_apply, Fin.sum_univ_two]
          · simp only [hS₃₃_eq, P₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
            norm_num
            field_simp [hv1_pos.ne']
        · rw [Matrix.IsHermitian]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [hS₃₃_eq, P₂, Matrix.mul_apply]
        · rw [Matrix.IsHermitian]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [hS₃₃_eq, P₂, Matrix.mul_apply]
      have hw0_val : (S₁₃ * S₃₃.covariancePseudoInverse) () 0 = 0 := by
        rw [← hpen, Matrix.mul_apply, Fin.sum_univ_two]
        simp [P₂]
      have hw1_val : (S₁₃ * S₃₃.covariancePseudoInverse) () 1 = b := by
        rw [← hpen, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [P₂, S₁₃, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, and_self]
        change covFun f P t (x k₀) * 0 + covFun f P t (x k₁) * (σ ^ 2 * (x k₁ : ℝ))⁻¹ = b
        rw [mul_zero, zero_add,
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₁),
          min_eq_left (NNReal.coe_le_coe.mpr ht₂), hv0, zero_add]
        dsimp only [b, d]
        rw [hk0_coe, sub_zero, sub_zero]
        field_simp [hσ, hpos_k1.ne']
      have hScond_val : S_cond.gaussianCondCov () () =
          σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / d := by
        rw [Matrix.gaussianCondCov_def]
        have h13 : S_cond.submatrix Sum.inl Sum.inr = S₁₃ := by
          ext ⟨⟩ j; fin_cases j <;> rfl
        have h33 : S_cond.submatrix Sum.inr Sum.inr = S₃₃ := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        change S_cond (Sum.inl ()) (Sum.inl ()) -
            ∑ j : Fin 2, (S_cond.submatrix Sum.inl Sum.inr *
              (S_cond.submatrix Sum.inr Sum.inr).covariancePseudoInverse) () j *
              S_cond (Sum.inr j) (Sum.inl ()) = _
        rw [h13, h33, Fin.sum_univ_two, hw0_val, hw1_val, zero_mul, zero_add]
        have hst : S_cond (Sum.inl ()) (Sum.inl ()) = σ ^ 2 * (t : ℝ) := by
          change varFun f P t = _
          rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t, hv0, zero_add]
        have hsk1 : S_cond (Sum.inr 1) (Sum.inl ()) = σ ^ 2 * (t : ℝ) := by
          change covFun f P (x k₁) t = _
          rw [covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₁) t,
            min_eq_right (NNReal.coe_le_coe.mpr ht₂), hv0, zero_add]
        rw [hst, hsk1]
        dsimp only [b, d]
        rw [hk0_coe, sub_zero, sub_zero]
        field_simp [hpos_k1.ne']
      refine ⟨?_, ?_⟩
      · filter_upwards [hce_p, hce_k0] with ω hp h0
        have hp' : pointwiseEstimate P f x ε t ω = meanFun f P t +
            ((S₁₃ * S₃₃.covariancePseudoInverse) () 0 *
              (pointwiseEstimate P f x ε (x k₀) ω - meanFun f P (x k₀)) +
            (S₁₃ * S₃₃.covariancePseudoInverse) () 1 *
              (pointwiseEstimate P f x ε (x k₁) ω - meanFun f P (x k₁))) := hp
        rw [hp', hw0_val, hw1_val, zero_mul, zero_add]
        have h0' : pointwiseEstimate P f x ε (x k₀) ω = μ₀ := h0
        have hm0' : meanFun f P (x k₀) = μ₀ := by rw [hm_0, hk0_coe, mul_zero, add_zero]
        have hmean_lin : meanFun f P t - b * meanFun f P (x k₁) = a * μ₀ := by
          rw [hab_mean, hm0']
          ring
        rw [h0']
        linarith
      · filter_upwards [hcv_p, hcv_k0, hcc_k0] with ω hp h0 hc0
        have hp' : condVar P (f t) y ω =
            (S₁₃ * S₃₃.covariancePseudoInverse) () 0 ^ 2 * condVar P (f (x k₀)) y ω +
            2 * (S₁₃ * S₃₃.covariancePseudoInverse) () 0 *
              (S₁₃ * S₃₃.covariancePseudoInverse) () 1 *
              condCov P (f (x k₀)) (f (x k₁)) y ω +
            (S₁₃ * S₃₃.covariancePseudoInverse) () 1 ^ 2 * condVar P (f (x k₁)) y ω +
            S_cond.gaussianCondCov () () := hp
        have h0' : condVar P (f (x k₀)) y ω = 0 := h0
        have hc0' : condCov P (f (x k₀)) (f (x k₁)) y ω = 0 := hc0
        rw [hp', hw0_val, hw1_val, hScond_val, h0', hc0']
        ring
    · have hpos_k0 : 0 < (v₀ : ℝ) + σ ^ 2 * (x k₀ : ℝ) := by
        by_cases hv : (v₀ : ℝ) = 0
        · have hx0_ne : x k₀ ≠ 0 := fun h ↦ hv0_pos ⟨hv, h⟩
          have hx0_pos : 0 < (x k₀ : ℝ) :=
            lt_of_le_of_ne (x k₀).coe_nonneg (Ne.symm (by exact_mod_cast hx0_ne))
          rw [hv, zero_add]
          exact mul_pos (sq_pos_of_ne_zero hσ) hx0_pos
        · have hv_pos : 0 < (v₀ : ℝ) := lt_of_le_of_ne v₀.coe_nonneg (Ne.symm hv)
          linarith [mul_nonneg (sq_nonneg σ) (x k₀).coe_nonneg]
      have hdet_eq : varFun f P (x k₀) * varFun f P (x k₁) - covFun f P (x k₀) (x k₁) ^ 2 =
          σ ^ 2 * d * ((v₀ : ℝ) + σ ^ 2 * (x k₀ : ℝ)) := by
        rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀),
          varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₁),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀) (x k₁),
          min_eq_left (NNReal.coe_le_coe.mpr (hx (Nat.le_succ k)))]
        dsimp only [d]
        ring
      have hdet : varFun f P (x k₀) * varFun f P (x k₁) - covFun f P (x k₀) (x k₁) ^ 2 ≠ 0 := by
        rw [hdet_eq]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ) hd_ne) hpos_k0.ne'
      obtain ⟨hce, hcv⟩ := theorem_moments_arbitrary_mid hf hx hk ht₁ ht₂ hdet
        hε_meas hε_gauss hfε_indep
      have hw0 : weightTwo f P t (x k₀) (x k₁) 0 = a := by
        rw [weightTwo_zero, hdet_eq,
          varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₁),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₀),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₁),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀) (x k₁),
          min_eq_right (NNReal.coe_le_coe.mpr ht₁),
          min_eq_left (NNReal.coe_le_coe.mpr ht₂),
          min_eq_left (NNReal.coe_le_coe.mpr (hx (Nat.le_succ k)))]
        dsimp only [a, d]
        field_simp [hσ, hd_ne, hpos_k0.ne']
        ring
      have hw1 : weightTwo f P t (x k₀) (x k₁) 1 = b := by
        rw [weightTwo_one, hdet_eq,
          varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₀),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₁),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x k₀) (x k₁),
          min_eq_right (NNReal.coe_le_coe.mpr ht₁),
          min_eq_left (NNReal.coe_le_coe.mpr ht₂),
          min_eq_left (NNReal.coe_le_coe.mpr (hx (Nat.le_succ k)))]
        dsimp only [b, d]
        field_simp [hσ, hd_ne, hpos_k0.ne']
        ring
      have hres_var : varFun f P t -
          (a * covFun f P t (x k₀) + b * covFun f P t (x k₁)) =
          σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / d := by
        rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t,
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₀),
          covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ t (x k₁),
          min_eq_right (NNReal.coe_le_coe.mpr ht₁),
          min_eq_left (NNReal.coe_le_coe.mpr ht₂)]
        have ha : a * d = (x k₁ : ℝ) - (t : ℝ) := div_mul_cancel₀ _ hd_ne
        have hb : b * d = (t : ℝ) - (x k₀ : ℝ) := div_mul_cancel₀ _ hd_ne
        apply mul_right_cancel₀ hd_ne
        calc ((v₀ : ℝ) + σ ^ 2 * (t : ℝ) -
              (a * ((v₀ : ℝ) + σ ^ 2 * (x k₀ : ℝ)) + b * ((v₀ : ℝ) + σ ^ 2 * (t : ℝ)))) * d
            = ((v₀ : ℝ) + σ ^ 2 * (t : ℝ)) * d -
                ((a * d) * ((v₀ : ℝ) + σ ^ 2 * (x k₀ : ℝ)) +
                  (b * d) * ((v₀ : ℝ) + σ ^ 2 * (t : ℝ))) := by ring
          _ = σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) := by
                rw [ha, hb]; dsimp only [d]; ring
          _ = (σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / d) * d :=
                (div_mul_cancel₀ _ hd_ne).symm
      refine ⟨?_, ?_⟩
      · filter_upwards [hce] with ω hω
        rw [hω, hw0, hw1, hab_mean]
        ring
      · filter_upwards [hcv] with ω hω
        rw [hω, hw0, hw1, hres_var]

end CorollaryMomentsBrownian

/-! ### 3. Known-Initial Piecewise-Linear Estimator, Footnote 5 MSE, and Brownian Bridges -/

section KnownInitialAndBridge

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P]

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- Piecewise-linear estimator (eq. at lines 339–343) when the initial value `f(0) = μ₀` is
known (`v₀ = 0`), evaluated at sample path `ω`. -/
def knownInitialPiecewiseLinear (P : Measure Ω) (f : ℝ≥0 → Ω → ℝ) {n : ℕ}
    (x : Fin n → ℝ≥0) (ε : Ω → Fin n → ℝ) (μ₀ μ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  by
    classical
    exact
      if h0 : ∃ hk : 0 < n, t < x ⟨0, hk⟩ then
        let i₀ : Fin n := ⟨0, h0.1⟩
        μ₀ + ((t : ℝ) / (x i₀ : ℝ)) * (pointwiseEstimate P f x ε (x i₀) ω - μ₀)
      else if hmid : ∃ k : ℕ, ∃ hk : k + 1 < n,
          x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ∧ t < x ⟨k + 1, hk⟩ then
        let k₀ : Fin n := ⟨hmid.choose, Nat.lt_of_succ_lt hmid.choose_spec.1⟩
        let k₁ : Fin n := ⟨hmid.choose + 1, hmid.choose_spec.1⟩
        let f0 := pointwiseEstimate P f x ε (x k₀) ω
        let f1 := pointwiseEstimate P f x ε (x k₁) ω
        f0 + (((t : ℝ) - (x k₀ : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ))) * (f1 - f0)
      else if hn : 0 < n then
        let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        pointwiseEstimate P f x ε (x i₁) ω + μ * ((t : ℝ) - (x i₁ : ℝ))
      else
        μ₀ + μ * (t : ℝ)

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- Definitional expansion of `knownInitialPiecewiseLinear`. -/
lemma knownInitialPiecewiseLinear_def (P : Measure Ω) (f : ℝ≥0 → Ω → ℝ) {n : ℕ}
    (x : Fin n → ℝ≥0) (ε : Ω → Fin n → ℝ) (μ₀ μ : ℝ) (t : ℝ≥0) (ω : Ω) :
    knownInitialPiecewiseLinear P f x ε μ₀ μ t ω =
      (by
        classical
        exact
          if h0 : ∃ hk : 0 < n, t < x ⟨0, hk⟩ then
            let i₀ : Fin n := ⟨0, h0.1⟩
            μ₀ + ((t : ℝ) / (x i₀ : ℝ)) * (pointwiseEstimate P f x ε (x i₀) ω - μ₀)
          else if hmid : ∃ k : ℕ, ∃ hk : k + 1 < n,
              x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ∧ t < x ⟨k + 1, hk⟩ then
            let k₀ : Fin n := ⟨hmid.choose, Nat.lt_of_succ_lt hmid.choose_spec.1⟩
            let k₁ : Fin n := ⟨hmid.choose + 1, hmid.choose_spec.1⟩
            let f0 := pointwiseEstimate P f x ε (x k₀) ω
            let f1 := pointwiseEstimate P f x ε (x k₁) ω
            f0 + (((t : ℝ) - (x k₀ : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ))) * (f1 - f0)
          else if hn : 0 < n then
            let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            pointwiseEstimate P f x ε (x i₁) ω + μ * ((t : ℝ) - (x i₁ : ℝ))
          else
            μ₀ + μ * (t : ℝ)) := rfl

omit [StandardBorelSpace Ω] in
private lemma hasGaussianLaw_const_fn {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} :
    HasGaussianLaw (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) P := by
  have hc : HasGaussianLaw (fun _ : Ω ↦ (0 : Fin n → ℝ)) P :=
    ⟨aemeasurable_const, by
      rw [Measure.map_const, measure_univ, one_smul]
      rw [show (0 : Fin n → ℝ) = (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 from rfl]
      infer_instance⟩
  exact hc

/-- When `v₀ = 0` (`f(0) = μ₀` is known) and `x` is strictly increasing, the conditional-mean
estimator `pointwiseEstimate P f x ε t` equals `knownInitialPiecewiseLinear` `P`-almost surely. -/
theorem pointwiseEstimate_knownInitial_eq
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) (μ₀ : ℝ)
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ 0) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ≥0} (hx : StrictMono x)
    (t : ℝ≥0) {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ driftedBrownian f₀ μ σ W s ω) ε P) :
    let f := driftedBrownian f₀ μ σ W
    pointwiseEstimate P f x ε t =ᵐ[P] knownInitialPiecewiseLinear P f x ε μ₀ μ t := by
  intro f
  classical
  by_cases h0 : ∃ hk : 0 < n, t < x ⟨0, hk⟩
  · have hce := (corollary_moments_brownian_left hWm hW hf₀_meas hf₀_law hf₀W μ σ h0.1
      hx.monotone (le_of_lt h0.2) hε_meas hε_gauss hfε_indep).1
    have hxt : 0 < (x ⟨0, h0.1⟩ : ℝ) := by
      exact_mod_cast lt_of_le_of_lt t.coe_nonneg (NNReal.coe_lt_coe.mpr h0.2)
    by_cases hσ : σ = 0
    · have hf_ae :
          (fun ω' ↦ f (x ⟨0, h0.1⟩) ω') =ᵐ[P] fun _ ↦ μ₀ + μ * (x ⟨0, h0.1⟩ : ℝ) := by
        have hv0 : varFun f P (x ⟨0, h0.1⟩) = 0 := by
          rw [varFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ (x ⟨0, h0.1⟩), hσ]
          simp
        have := ae_eq_integral_of_variance_eq_zero
          ((isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ).memLp_two_eval _)
          (by rw [← (isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ
            σ).varFun_eq_variance _, hv0])
        rw [← meanFun_def, meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law μ σ _] at this
        exact this
      have hm0_ae : pointwiseEstimate P f x ε (x ⟨0, h0.1⟩) =ᵐ[P]
          fun _ ↦ μ₀ + μ * (x ⟨0, h0.1⟩ : ℝ) :=
        (condExp_congr_ae (m := MeasurableSpace.comap (noisyObs f x ε) inferInstance)
          hf_ae).trans (condExp_const (measurable_noisyObs (fun i ↦
            measurable_driftedBrownian hf₀_meas μ σ hWm (x i)) hε_meas).comap_le _).eventuallyEq
      filter_upwards [hce, hm0_ae] with ω hω hm0
      rw [knownInitialPiecewiseLinear_def, dite_eq_left_of_eq_true (eq_true h0)]
      dsimp only
      change pointwiseEstimate P f x ε t ω =
        μ₀ + (t : ℝ) / (x ⟨0, h0.1⟩ : ℝ) * (pointwiseEstimate P f x ε (x ⟨0, h0.1⟩) ω - μ₀)
      have hω' : pointwiseEstimate P f x ε t ω = μ₀ + μ * (t : ℝ) +
          ((0 : ℝ) + σ ^ 2 * (t : ℝ)) / ((0 : ℝ) + σ ^ 2 * (x ⟨0, h0.1⟩ : ℝ)) *
            (pointwiseEstimate P f x ε (x ⟨0, h0.1⟩) ω - μ₀ - μ * (x ⟨0, h0.1⟩ : ℝ)) := hω
      have hm0' : pointwiseEstimate P f x ε (x ⟨0, h0.1⟩) ω = μ₀ + μ * (x ⟨0, h0.1⟩ : ℝ) := hm0
      rw [hω', hm0', hσ]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
        div_zero, add_sub_cancel_left]
      rw [mul_left_comm, div_mul_cancel₀ _ hxt.ne']
    · filter_upwards [hce] with ω hω
      rw [knownInitialPiecewiseLinear_def, dite_eq_left_of_eq_true (eq_true h0)]
      have hω' : pointwiseEstimate P f x ε t ω = μ₀ + μ * (t : ℝ) +
          ((0 : ℝ) + σ ^ 2 * (t : ℝ)) / ((0 : ℝ) + σ ^ 2 * (x ⟨0, h0.1⟩ : ℝ)) *
            (pointwiseEstimate P f x ε (x ⟨0, h0.1⟩) ω - μ₀ - μ * (x ⟨0, h0.1⟩ : ℝ)) := hω
      rw [hω']
      simp only [zero_add]
      field_simp [hσ, hxt.ne']
      ring
  · by_cases hmid : ∃ k : ℕ, ∃ hk : k + 1 < n,
        x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ∧ t < x ⟨k + 1, hk⟩
    · obtain ⟨hk, ht1, ht2⟩ := hmid.choose_spec
      set k := hmid.choose
      have hce := (corollary_moments_brownian_mid hWm hW hf₀_meas hf₀_law hf₀W μ σ
        hx.monotone hk (hx (Nat.lt_succ_self k)) ht1 (le_of_lt ht2)
        hε_meas hε_gauss hfε_indep).1
      have hd : (x ⟨k + 1, hk⟩ : ℝ) - (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr (hx (Nat.lt_succ_self k))).ne'
      filter_upwards [hce] with ω hω
      rw [knownInitialPiecewiseLinear_def, dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_left_of_eq_true (eq_true hmid)]
      have hω' : pointwiseEstimate P f x ε t ω =
          ((x ⟨k + 1, hk⟩ : ℝ) - (t : ℝ)) / ((x ⟨k + 1, hk⟩ : ℝ) -
              (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) *
            pointwiseEstimate P f x ε (x ⟨k, Nat.lt_of_succ_lt hk⟩) ω +
          ((t : ℝ) - (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) / ((x ⟨k + 1, hk⟩ : ℝ) -
              (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) *
            pointwiseEstimate P f x ε (x ⟨k + 1, hk⟩) ω := hω
      rw [hω']
      dsimp only
      change ((x ⟨k + 1, hk⟩ : ℝ) - (t : ℝ)) / ((x ⟨k + 1, hk⟩ : ℝ) -
              (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) *
            pointwiseEstimate P f x ε (x ⟨k, Nat.lt_of_succ_lt hk⟩) ω +
          ((t : ℝ) - (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) / ((x ⟨k + 1, hk⟩ : ℝ) -
              (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) *
            pointwiseEstimate P f x ε (x ⟨k + 1, hk⟩) ω =
        pointwiseEstimate P f x ε (x ⟨k, Nat.lt_of_succ_lt hk⟩) ω +
          ((t : ℝ) - (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) /
            ((x ⟨k + 1, hk⟩ : ℝ) - (x ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ)) *
          (pointwiseEstimate P f x ε (x ⟨k + 1, hk⟩) ω -
            pointwiseEstimate P f x ε (x ⟨k, Nat.lt_of_succ_lt hk⟩) ω)
      field_simp [hd]
      ring
    · have hright : x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t := by
        by_contra hlt
        have h0' : x ⟨0, hn⟩ ≤ t := by
          by_contra hlt0
          exact h0 ⟨hn, lt_of_not_ge hlt0⟩
        let S := Finset.univ.filter fun i : Fin n ↦ x i ≤ t
        have hS_ne : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩⟩
        let m := S.max' hS_ne
        have hm_le : x m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hm_lt : m.1 + 1 < n := by
          by_contra hm_ge
          have hm_lt_n : m.1 < n := m.isLt
          have hm_eq : m = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
            ext; change m.1 = n - 1; omega
          rw [hm_eq] at hm_le
          exact hlt hm_le
        have hm_next : t < x ⟨m.1 + 1, hm_lt⟩ := by
          by_contra hle
          have hmem : ⟨m.1 + 1, hm_lt⟩ ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
          have := Finset.le_max' S ⟨m.1 + 1, hm_lt⟩ hmem
          exact Nat.not_succ_le_self m.1 this
        exact hmid ⟨m.1, hm_lt, hm_le, hm_next⟩
      have hce := (corollary_moments_brownian_right hWm hW hf₀_meas hf₀_law hf₀W μ σ hn
        hx.monotone hright hε_meas hε_gauss hfε_indep).1
      filter_upwards [hce] with ω hω
      rw [knownInitialPiecewiseLinear_def, dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false hmid), dite_eq_left_of_eq_true (eq_true hn)]
      exact hω

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- Piecewise zero-noise MSE formula from Footnote 5 (`main.tex`, lines 368–374) when
`f(0) = μ₀` is known (`v₀ = 0`) and `ε_i = 0` for all `i`. -/
def knownInitialZeroNoiseMse {n : ℕ} (x : Fin n → ℝ≥0) (σ : ℝ) (t : ℝ≥0) : ℝ :=
  by
    classical
    exact σ ^ 2 *
      if h0 : ∃ hk : 0 < n, t < x ⟨0, hk⟩ then
        let i₀ : Fin n := ⟨0, h0.1⟩
        (t : ℝ) * ((x i₀ : ℝ) - (t : ℝ)) / (x i₀ : ℝ)
      else if hmid : ∃ k : ℕ, ∃ hk : k + 1 < n,
          x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ∧ t < x ⟨k + 1, hk⟩ then
        let k₀ : Fin n := ⟨hmid.choose, Nat.lt_of_succ_lt hmid.choose_spec.1⟩
        let k₁ : Fin n := ⟨hmid.choose + 1, hmid.choose_spec.1⟩
        ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ))
      else if hn : 0 < n then
        let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        (t : ℝ) - (x i₁ : ℝ)
      else
        (t : ℝ)

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- Definitional expansion of `knownInitialZeroNoiseMse`. -/
lemma knownInitialZeroNoiseMse_def {n : ℕ} (x : Fin n → ℝ≥0) (σ : ℝ) (t : ℝ≥0) :
    knownInitialZeroNoiseMse x σ t =
      (by
        classical
        exact σ ^ 2 *
          if h0 : ∃ hk : 0 < n, t < x ⟨0, hk⟩ then
            let i₀ : Fin n := ⟨0, h0.1⟩
            (t : ℝ) * ((x i₀ : ℝ) - (t : ℝ)) / (x i₀ : ℝ)
          else if hmid : ∃ k : ℕ, ∃ hk : k + 1 < n,
              x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ∧ t < x ⟨k + 1, hk⟩ then
            let k₀ : Fin n := ⟨hmid.choose, Nat.lt_of_succ_lt hmid.choose_spec.1⟩
            let k₁ : Fin n := ⟨hmid.choose + 1, hmid.choose_spec.1⟩
            ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / ((x k₁ : ℝ) - (x k₀ : ℝ))
          else if hn : 0 < n then
            let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            (t : ℝ) - (x i₁ : ℝ)
          else
            (t : ℝ)) := rfl

omit [StandardBorelSpace Ω] [IsFiniteMeasure P] in
private lemma condVar_zero_of_zeroNoise {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ x, Measurable (f x)) {n : ℕ} (x : Fin n → ℝ≥0)
    (i : Fin n) (hmem : MemLp (f (x i)) 2 P) :
    condVar P (f (x i)) (noisyObs f x (fun _ _ ↦ 0)) =ᵐ[P] 0 := by
  let y := noisyObs f x (fun _ _ ↦ 0)
  have hym : Measurable y := measurable_noisyObs (fun j ↦ hf (x j)) measurable_const
  have hfi_meas : Measurable[MeasurableSpace.comap y inferInstance] (f (x i)) := by
    have hcomp : f (x i) = (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) ∘ y := by
      ext ω
      simp [y]
    rw [hcomp]
    exact ((EuclideanSpace.proj i).continuous.measurable).comp (comap_measurable y)
  have hce : P[f (x i) | MeasurableSpace.comap y inferInstance] =ᵐ[P] f (x i) :=
    (condExp_of_stronglyMeasurable hym.comap_le (stronglyMeasurable_iff_measurable.mpr hfi_meas)
      (hmem.integrable one_le_two)).eventuallyEq
  have hexp : (fun ω ↦ (f (x i) ω - P[f (x i) | MeasurableSpace.comap y inferInstance] ω) ^ 2) =ᵐ[P]
      0 := by
    filter_upwards [hce] with ω hω
    simp [hω]
  exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])

/-- **Footnote 5 (`main.tex`, lines 368–374)**:
When `f(0) = μ₀` is known (`v₀ = 0`) and observations are noise-free (`ε = 0`), the conditional
variance `Var(f(t) | \mathcal{D})` equals `knownInitialZeroNoiseMse x σ t` `P`-almost surely. -/
theorem condVar_knownInitial_zeroNoise_eq
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) (μ₀ : ℝ)
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ 0) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ≥0} (hx : StrictMono x) (t : ℝ≥0) :
    let f := driftedBrownian f₀ μ σ W
    let y := noisyObs f x (fun _ _ ↦ 0)
    condVar P (f t) y =ᵐ[P] fun _ ↦ knownInitialZeroNoiseMse x σ t := by
  intro f y
  have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
  have hf := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ
  have hε_meas : Measurable (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) := measurable_const
  have hε_gauss : HasGaussianLaw (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) P :=
    hasGaussianLaw_const_fn
  have hfε_indep : IndepFun (fun ω s ↦ f s ω) (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) P :=
    indepFun_const_right _ _
  classical
  by_cases h0 : ∃ hk : 0 < n, t < x ⟨0, hk⟩
  · have hcv := (corollary_moments_brownian_left hWm hW hf₀_meas hf₀_law hf₀W μ σ h0.1
      hx.monotone (le_of_lt h0.2) hε_meas hε_gauss hfε_indep).2
    have hcv0 := condVar_zero_of_zeroNoise (f := f) (fun s ↦ hf.measurable s) x ⟨0, h0.1⟩
      (hf.memLp_two_eval _)
    have hxt : 0 < (x ⟨0, h0.1⟩ : ℝ) := by
      exact_mod_cast lt_of_le_of_lt t.coe_nonneg (NNReal.coe_lt_coe.mpr h0.2)
    filter_upwards [hcv, hcv0] with ω h1 h2
    have h2' : condVar P (f (x ⟨0, h0.1⟩)) y ω = 0 := h2
    rw [knownInitialZeroNoiseMse_def, dite_eq_left_of_eq_true (eq_true h0), h1, h2']
    simp only [NNReal.coe_zero, zero_add]
    by_cases hσ : σ = 0
    · simp [hσ]
    · field_simp [hσ, hxt.ne']
      ring
  · by_cases hmid : ∃ k : ℕ, ∃ hk : k + 1 < n,
        x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t ∧ t < x ⟨k + 1, hk⟩
    · obtain ⟨hk, ht1, ht2⟩ := hmid.choose_spec
      set k := hmid.choose
      have hcv := (corollary_moments_brownian_mid hWm hW hf₀_meas hf₀_law hf₀W μ σ
        hx.monotone hk (hx (Nat.lt_succ_self k)) ht1 (le_of_lt ht2)
        hε_meas hε_gauss hfε_indep).2
      have hcv0 := condVar_zero_of_zeroNoise (f := f) (fun s ↦ hf.measurable s) x
        ⟨k, Nat.lt_of_succ_lt hk⟩ (hf.memLp_two_eval _)
      have hcv1 := condVar_zero_of_zeroNoise (f := f) (fun s ↦ hf.measurable s) x
        ⟨k + 1, hk⟩ (hf.memLp_two_eval _)
      have hce1 : P[f (x ⟨k, Nat.lt_of_succ_lt hk⟩) |
          MeasurableSpace.comap y inferInstance] =ᵐ[P] f (x ⟨k, Nat.lt_of_succ_lt hk⟩) := by
        have hym : Measurable y := measurable_noisyObs (fun j ↦ hf.measurable (x j)) hε_meas
        have hm1 : Measurable[MeasurableSpace.comap y inferInstance]
            (f (x ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
          have hc : f (x ⟨k, Nat.lt_of_succ_lt hk⟩) =
              (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨k, Nat.lt_of_succ_lt hk⟩) ∘ y := by
            ext ω; simp [y]
          rw [hc]
          exact ((EuclideanSpace.proj _).continuous.measurable).comp (comap_measurable y)
        exact (condExp_of_stronglyMeasurable hym.comap_le
          (stronglyMeasurable_iff_measurable.mpr hm1)
          (hf.integrable_eval _)).eventuallyEq
      have hcc01 : condCov P (f (x ⟨k, Nat.lt_of_succ_lt hk⟩)) (f (x ⟨k + 1, hk⟩)) y =ᵐ[P] 0 := by
        have hexp : (fun ω ↦
            (f (x ⟨k, Nat.lt_of_succ_lt hk⟩) ω -
              P[f (x ⟨k, Nat.lt_of_succ_lt hk⟩) | MeasurableSpace.comap y inferInstance] ω) *
            (f (x ⟨k + 1, hk⟩) ω -
              P[f (x ⟨k + 1, hk⟩) | MeasurableSpace.comap y inferInstance] ω)) =ᵐ[P] 0 := by
          filter_upwards [hce1] with ω h1
          simp [h1]
        exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])
      filter_upwards [hcv, hcv0, hcv1, hcc01] with ω h1 h0' h1' hc'
      have e0 : condVar P (f (x ⟨k, Nat.lt_of_succ_lt hk⟩)) y ω = 0 := h0'
      have e1 : condVar P (f (x ⟨k + 1, hk⟩)) y ω = 0 := h1'
      have ec : condCov P (f (x ⟨k, Nat.lt_of_succ_lt hk⟩)) (f (x ⟨k + 1, hk⟩)) y ω = 0 := hc'
      rw [knownInitialZeroNoiseMse_def, dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_left_of_eq_true (eq_true hmid), h1, e0, e1, ec]
      ring
    · have hright : x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ t := by
        by_contra hlt
        have h0' : x ⟨0, hn⟩ ≤ t := by
          by_contra hlt0
          exact h0 ⟨hn, lt_of_not_ge hlt0⟩
        let S := Finset.univ.filter fun i : Fin n ↦ x i ≤ t
        have hS_ne : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩⟩
        let m := S.max' hS_ne
        have hm_le : x m ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hm_lt : m.1 + 1 < n := by
          by_contra hm_ge
          have hm_lt_n : m.1 < n := m.isLt
          have hm_eq : m = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
            ext; change m.1 = n - 1; omega
          rw [hm_eq] at hm_le
          exact hlt hm_le
        have hm_next : t < x ⟨m.1 + 1, hm_lt⟩ := by
          by_contra hle
          have hmem : ⟨m.1 + 1, hm_lt⟩ ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
          have := Finset.le_max' S ⟨m.1 + 1, hm_lt⟩ hmem
          exact Nat.not_succ_le_self m.1 this
        exact hmid ⟨m.1, hm_lt, hm_le, hm_next⟩
      have hcv := (corollary_moments_brownian_right hWm hW hf₀_meas hf₀_law hf₀W μ σ hn
        hx.monotone hright hε_meas hε_gauss hfε_indep).2
      have hcv1 := condVar_zero_of_zeroNoise (f := f) (fun s ↦ hf.measurable s) x
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (hf.memLp_two_eval _)
      filter_upwards [hcv, hcv1] with ω h1 h2
      have h2' : condVar P (f (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) y ω = 0 := h2
      rw [knownInitialZeroNoiseMse_def, dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false hmid), dite_eq_left_of_eq_true (eq_true hn),
        h1, h2', zero_add]

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- **Footnote 5 midpoint maximum (left piece)**: on `[0, x_0]`, `t * (x_0 - t) / x_0` attains
its maximum `(x_0 / 2)^2 / x_0 = x_0 / 4` at the midpoint `t = x_0 / 2`. -/
theorem knownInitialZeroNoiseMse_le_midpoint_left (x₀ t : ℝ) (hx₀ : 0 < x₀) (σ : ℝ) :
    σ ^ 2 * (t * (x₀ - t) / x₀) ≤ σ ^ 2 * ((x₀ / 2) * (x₀ - x₀ / 2) / x₀) := by
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  refine div_le_div_of_nonneg_right ?_ hx₀.le
  nlinarith [sq_nonneg (t - x₀ / 2)]

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [IsFiniteMeasure P] in
/-- **Footnote 5 midpoint maximum (interior pieces)**: on `[x_k, x_{k+1}]`,
`(x_{k+1} - t) * (t - x_k) / (x_{k+1} - x_k)` attains its maximum at `t = (x_k + x_{k+1}) / 2`. -/
theorem knownInitialZeroNoiseMse_le_midpoint_mid (x₀ x₁ t σ : ℝ) (hx : x₀ < x₁) :
    let mid := (x₀ + x₁) / 2
    σ ^ 2 * ((x₁ - t) * (t - x₀) / (x₁ - x₀)) ≤
      σ ^ 2 * ((x₁ - mid) * (mid - x₀) / (x₁ - x₀)) := by
  intro mid
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hx).le
  dsimp only [mid]
  nlinarith [sq_nonneg (t - (x₀ + x₁) / 2)]

end KnownInitialAndBridge

end Papers.arxiv_2404_00784
