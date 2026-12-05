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

public import Papers.arxiv_2404_00784.BrownianMotion
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic

/-!
# Brownian Bridge Specializations and Intended-Domain Non-Vacuity Witness

Formalization of the Figure 1 parameter specialization (`main.tex`, lines 356–366), the
zero-noise Brownian bridge specialization (lines 377–381, 401), the repaired unknown-endpoint
Brownian bridge formulas (lines 383–401), and an explicit non-degenerate intended-domain witness
built from `ProbabilityTheory.gluedWienerProcess` on `stdWienerInfinitePi` together with
independent Gaussian initial values and observation errors.

## Main declarations

- `Papers.arxiv_2404_00784.figure1_zeroNoise_specialization`: zero-noise piecewise MSE for the
  Figure 1 parameter specialization `(μ₀, μ, v₀, σ) = (0, 0, 0, 1)`, `x_i = 2^i`.
- `Papers.arxiv_2404_00784.zeroNoise_brownianBridge_moments`: zero-noise Brownian bridge
  conditional Gaussian law, mean, and variance between adjacent sample points.
- `Papers.arxiv_2404_00784.brownianBridge_unknown_endpoints`: repaired unknown-endpoint
  Brownian bridge conditional mean and variance (with endpoint shifts `x_2` and `x_1` restored).
- `Papers.arxiv_2404_00784.exists_brownian_noisyData_witness`: joint non-vacuity witness on
  `stdWienerInfinitePi` establishing simultaneous inhabitation of `IsGaussMarkov`,
  `corollary_moments_brownian_*`, and nontrivial posterior variance and cross-covariance.

## Source correspondence

- `main.tex`, Section 4 (`\label{sec:brownian}`, Figure 1 notes
  lines 356–366, Brownian bridge formulas lines 377–401).

## Formalization Notes

- In Section 4 (`\label{sec:brownian}`, line 398 of `main.tex`), the unknown-endpoint Brownian
  bridge variance formula prints
  `((1 - x)^2 σ₁^2 + 2x(1 - x)ρσ₁σ₂ + x^2 σ₂^2) / (x_2 - x_1)^2` instead of
  `((x_2 - x)^2 σ₁^2 + 2(x_2 - x)(x - x_1)ρσ₁σ₂ + (x - x_1)^2 σ₂^2) / (x_2 - x_1)^2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace NNReal

namespace Papers.arxiv_2404_00784

section BridgeSpecializations

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P]

omit [StandardBorelSpace Ω] in
private lemma condVar_zero_of_zeroNoise_bridge {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ≥0 → Ω → ℝ} (hf : ∀ x, Measurable (f x)) {n : ℕ} (x : Fin n → ℝ≥0)
    (i : Fin n) (hmem : MemLp (f (x i)) 2 P) :
    condVar P (f (x i)) (noisyObs f x (fun _ _ ↦ 0)) =ᵐ[P] 0 := by
  let y := noisyObs f x (fun _ _ ↦ 0)
  have hym : Measurable y := measurable_noisyObs (fun j ↦ hf (x j)) measurable_const
  have hfi_meas : Measurable[MeasurableSpace.comap y inferInstance] (f (x i)) := by
    have hcomp : f (x i) = (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) ∘ y := by
      ext ω; simp [y]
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

omit [StandardBorelSpace Ω] in
private lemma hasGaussianLaw_zero_fn {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} :
    HasGaussianLaw (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) P := by
  have hc : HasGaussianLaw (fun _ : Ω ↦ (0 : Fin n → ℝ)) P :=
    ⟨aemeasurable_const, by
      rw [Measure.map_const, measure_univ, one_smul]
      rw [show (0 : Fin n → ℝ) = (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 from rfl]
      infer_instance⟩
  exact hc

/-- **Figure 1 parameter specialization (`main.tex`, lines 356–366)**:
For `μ₀ = 0, μ = 0, v₀ = 0, σ = 1` and `x_i = 2^i` (`i = 0, 1, 2, 3`), the zero-noise
piecewise MSE formula matches Footnote 5. -/
theorem figure1_zeroNoise_specialization
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_law : HasLaw f₀ (gaussianReal 0 0) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P) (t : ℝ≥0) :
    let x : Fin 4 → ℝ≥0 := fun i ↦ (2 : ℝ≥0) ^ (i : ℕ)
    let f := driftedBrownian f₀ 0 1 W
    condVar P (f t) (noisyObs f x (fun _ _ ↦ 0)) =ᵐ[P] fun _ ↦ knownInitialZeroNoiseMse x 1 t :=
  condVar_knownInitial_zeroNoise_eq hWm hW hf₀_meas 0 hf₀_law hf₀W 0 1
    (by decide) (fun i j hij ↦ pow_lt_pow_right₀ (by norm_num) hij) t

/-- **Zero-noise Brownian bridge specialization (`main.tex`, lines 377–381, 401)**:
When `ε_i = 0` for all `i`, `x_k ≤ t ≤ x_{k+1}` with `x_k < x_{k+1}`, the conditional
distribution `f(t) | \mathcal{D}` is Gaussian with conditional mean
`((x_{k+1} - t) f(x_k) + (t - x_k) f(x_{k+1})) / (x_{k+1} - x_k)` and conditional variance
`σ^2 (x_{k+1} - t)(t - x_k) / (x_{k+1} - x_k)`, matching the Brownian bridge between
`(x_k, f(x_k))` and `(x_{k+1}, f(x_{k+1}))`. -/
theorem zeroNoise_brownianBridge_moments
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} {x : Fin n → ℝ≥0} (hx : Monotone x) {k : ℕ} (hk : k + 1 < n)
    (hstrict : x ⟨k, Nat.lt_of_succ_lt hk⟩ < x ⟨k + 1, hk⟩)
    {t : ℝ≥0} (ht₁ : x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t) (ht₂ : t ≤ x ⟨k + 1, hk⟩) :
    let f := driftedBrownian f₀ μ σ W
    let k₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k₁ : Fin n := ⟨k + 1, hk⟩
    let y := noisyObs f x (fun _ _ ↦ 0)
    let d : ℝ := (x k₁ : ℝ) - (x k₀ : ℝ)
    (∀ᵐ y₂ ∂(P.map y), IsGaussian (condDistrib (f t) y P y₂)) ∧
    pointwiseEstimate P f x (fun _ _ ↦ 0) t =ᵐ[P]
      (fun ω ↦ (((x k₁ : ℝ) - (t : ℝ)) * f (x k₀) ω +
        ((t : ℝ) - (x k₀ : ℝ)) * f (x k₁) ω) / d) ∧
    condVar P (f t) y =ᵐ[P]
      (fun _ ↦ σ ^ 2 * ((x k₁ : ℝ) - (t : ℝ)) * ((t : ℝ) - (x k₀ : ℝ)) / d) := by
  intro f k₀ k₁ y d
  have : IsProbabilityMeasure P := hf₀_law.isProbabilityMeasure
  have hf := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W μ σ
  have hε_meas : Measurable (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) := measurable_const
  have hε_gauss : HasGaussianLaw (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) P := hasGaussianLaw_zero_fn
  have hfε_indep : IndepFun (fun ω s ↦ f s ω) (fun (_ : Ω) (_ : Fin n) ↦ (0 : ℝ)) P :=
    indepFun_const_right _ _
  have hgauss := corollary_moments_brownian_gaussian hWm hW hf₀_meas hf₀_law hf₀W μ σ t x
    hε_meas hε_gauss hfε_indep
  obtain ⟨hce, hcv⟩ := corollary_moments_brownian_mid hWm hW hf₀_meas hf₀_law hf₀W μ σ hx hk
    hstrict ht₁ ht₂ hε_meas hε_gauss hfε_indep
  have hym : Measurable y := measurable_noisyObs (fun j ↦ hf.measurable (x j)) hε_meas
  have hce_i : ∀ i : Fin n, pointwiseEstimate P f x (fun _ _ ↦ 0) (x i) =ᵐ[P] f (x i) :=
    fun i ↦ by
      have hm : Measurable[MeasurableSpace.comap y inferInstance] (f (x i)) := by
        have hc : f (x i) = (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) ∘ y := by
          ext ω; simp [y]
        rw [hc]
        exact ((EuclideanSpace.proj i).continuous.measurable).comp (comap_measurable y)
      exact (condExp_of_stronglyMeasurable hym.comap_le (stronglyMeasurable_iff_measurable.mpr hm)
        (hf.integrable_eval (x i))).eventuallyEq
  have hcv0 := condVar_zero_of_zeroNoise_bridge (f := f) (fun s ↦ hf.measurable s) x k₀
    (hf.memLp_two_eval _)
  have hcv1 := condVar_zero_of_zeroNoise_bridge (f := f) (fun s ↦ hf.measurable s) x k₁
    (hf.memLp_two_eval _)
  have hcc01 : condCov P (f (x k₀)) (f (x k₁)) y =ᵐ[P] 0 := by
    have hce0 : P[f (x k₀) | MeasurableSpace.comap y inferInstance] =ᵐ[P] f (x k₀) := hce_i k₀
    have hexp : (fun ω ↦
        (f (x k₀) ω - P[f (x k₀) | MeasurableSpace.comap y inferInstance] ω) *
        (f (x k₁) ω - P[f (x k₁) | MeasurableSpace.comap y inferInstance] ω)) =ᵐ[P] 0 := by
      filter_upwards [hce0] with ω h0
      simp [h0]
    exact (condExp_congr_ae hexp).trans (by rw [condExp_zero])
  refine ⟨hgauss, ?_, ?_⟩
  · filter_upwards [hce, hce_i k₀, hce_i k₁] with ω hc h0 h1
    rw [hc, h0, h1]
    ring
  · filter_upwards [hcv, hcv0, hcv1, hcc01] with ω h1 h0' h1' hc'
    have e0 : condVar P (f (x k₀)) y ω = 0 := h0'
    have e1 : condVar P (f (x k₁)) y ω = 0 := h1'
    have ec : condCov P (f (x k₀)) (f (x k₁)) y ω = 0 := hc'
    rw [h1, e0, e1, ec]
    ring

/-- **Repaired unknown-endpoint Brownian bridge (`main.tex`, lines 383–401)**:
If `x_1 ≤ t ≤ x_2` (`x_1 < x_2`), `n ≥ 2` with adjacent observations at
`(x_1, x_2) = (x k, x (k+1))`,
and conditional moments at `(x_1, x_2)` satisfy `E[f(x_1) | \mathcal{D}] = μ₁`,
`E[f(x_2) | \mathcal{D}] = μ₂`, `Var(f(x_1) | \mathcal{D}) = σ₁^2`,
`Var(f(x_2) | \mathcal{D}) = σ₂^2`, `Cov(f(x_1), f(x_2) | \mathcal{D}) = ρ σ₁ σ₂`, then
`E[f(t) | \mathcal{D}] = μ₁ + ((t - x_1) / (x_2 - x_1)) (μ₂ - μ₁)` and
`Var(f(t) | \mathcal{D}) = ((x_2 - t)^2 σ₁^2 + 2(x_2 - t)(t - x_1) ρ σ₁ σ₂ + (t - x_1)^2 σ₂^2) /`
`(x_2 - x_1)^2 + σ^2 (x_2 - t)(t - x_1) / (x_2 - x_1)`
(repairing the missing `x_2, x_1` endpoint shifts in line 398 of `main.tex`). -/
theorem brownianBridge_unknown_endpoints
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ x : ℝ≥0, Measurable (W x)) (hW : IsPreBrownianReal W P)
    {f₀ : Ω → ℝ} (hf₀_meas : Measurable f₀) {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hf₀_law : HasLaw f₀ (gaussianReal μ₀ v₀) P)
    (hf₀W : IndepFun f₀ (fun ω x ↦ W x ω) P)
    (μ σ : ℝ) {n : ℕ} {x : Fin n → ℝ≥0} (hx : Monotone x) {k : ℕ} (hk : k + 1 < n)
    (hstrict : x ⟨k, Nat.lt_of_succ_lt hk⟩ < x ⟨k + 1, hk⟩)
    {t : ℝ≥0} (ht₁ : x ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ t) (ht₂ : t ≤ x ⟨k + 1, hk⟩)
    {ε : Ω → Fin n → ℝ} (hε_meas : Measurable ε) (hε_gauss : HasGaussianLaw ε P)
    (hfε_indep : IndepFun (fun ω s ↦ driftedBrownian f₀ μ σ W s ω) ε P)
    (μ₁ μ₂ : Ω → ℝ) (σ₁ σ₂ ρ : ℝ)
    (hμ₁ : pointwiseEstimate P (driftedBrownian f₀ μ σ W) x ε
      (x ⟨k, Nat.lt_of_succ_lt hk⟩) =ᵐ[P] μ₁)
    (hμ₂ : pointwiseEstimate P (driftedBrownian f₀ μ σ W) x ε (x ⟨k + 1, hk⟩) =ᵐ[P] μ₂)
    (hσ₁ : condVar P (driftedBrownian f₀ μ σ W (x ⟨k, Nat.lt_of_succ_lt hk⟩))
      (noisyObs (driftedBrownian f₀ μ σ W) x ε) =ᵐ[P] fun _ ↦ σ₁ ^ 2)
    (hσ₂ : condVar P (driftedBrownian f₀ μ σ W (x ⟨k + 1, hk⟩))
      (noisyObs (driftedBrownian f₀ μ σ W) x ε) =ᵐ[P] fun _ ↦ σ₂ ^ 2)
    (hcov : condCov P (driftedBrownian f₀ μ σ W (x ⟨k, Nat.lt_of_succ_lt hk⟩))
      (driftedBrownian f₀ μ σ W (x ⟨k + 1, hk⟩))
      (noisyObs (driftedBrownian f₀ μ σ W) x ε) =ᵐ[P] fun _ ↦ ρ * σ₁ * σ₂) :
    let f := driftedBrownian f₀ μ σ W
    let k₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k₁ : Fin n := ⟨k + 1, hk⟩
    let y := noisyObs f x ε
    let x₁ : ℝ := (x k₀ : ℝ)
    let x₂ : ℝ := (x k₁ : ℝ)
    pointwiseEstimate P f x ε t =ᵐ[P]
      (fun ω ↦ μ₁ ω + (((t : ℝ) - x₁) / (x₂ - x₁)) * (μ₂ ω - μ₁ ω)) ∧
    condVar P (f t) y =ᵐ[P]
      (fun _ ↦ ((x₂ - (t : ℝ)) ^ 2 * σ₁ ^ 2 +
        2 * (x₂ - (t : ℝ)) * ((t : ℝ) - x₁) * ρ * σ₁ * σ₂ +
        ((t : ℝ) - x₁) ^ 2 * σ₂ ^ 2) / (x₂ - x₁) ^ 2 +
        σ ^ 2 * (x₂ - (t : ℝ)) * ((t : ℝ) - x₁) / (x₂ - x₁)) := by
  intro f k₀ k₁ y x₁ x₂
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr hstrict).ne'
  obtain ⟨hce, hcv⟩ := corollary_moments_brownian_mid hWm hW hf₀_meas hf₀_law hf₀W μ σ hx hk
    hstrict ht₁ ht₂ hε_meas hε_gauss hfε_indep
  refine ⟨?_, ?_⟩
  · filter_upwards [hce, hμ₁, hμ₂] with ω hc h1 h2
    have h1' : pointwiseEstimate P f x ε (x k₀) ω = μ₁ ω := h1
    have h2' : pointwiseEstimate P f x ε (x k₁) ω = μ₂ ω := h2
    change pointwiseEstimate P f x ε t ω =
      μ₁ ω + (((t : ℝ) - x₁) / (x₂ - x₁)) * (μ₂ ω - μ₁ ω)
    have hc' : pointwiseEstimate P f x ε t ω =
        ((x₂ - (t : ℝ)) / (x₂ - x₁)) * pointwiseEstimate P f x ε (x k₀) ω +
        (((t : ℝ) - x₁) / (x₂ - x₁)) * pointwiseEstimate P f x ε (x k₁) ω := hc
    rw [hc', h1', h2']
    field_simp [hd]
    ring
  · filter_upwards [hcv, hσ₁, hσ₂, hcov] with ω hc hs1 hs2 hcr
    have e1 : condVar P (f (x k₀)) y ω = σ₁ ^ 2 := hs1
    have e2 : condVar P (f (x k₁)) y ω = σ₂ ^ 2 := hs2
    have e3 : condCov P (f (x k₀)) (f (x k₁)) y ω = ρ * σ₁ * σ₂ := hcr
    rw [hc, e1, e2, e3]
    dsimp only [x₁, x₂]
    field_simp [hd]
    ring

end BridgeSpecializations

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Explicit product sample space `(ℕ → C(unitInterval, ℝ)) × ℝ × (Fin 2 → ℝ)` carrying a
standard Wiener process `gluedWienerProcess`, an independent Gaussian initial value `f₀ ~ N(0, 1)`,
and independent Gaussian observation errors `ε ~ N(0, I₂)`. -/
abbrev BrownianWitnessSpace : Type :=
  (ℕ → C(unitInterval, ℝ)) × ℝ × (Fin 2 → ℝ)

/-- Product probability measure on `BrownianWitnessSpace`. -/
def brownianWitnessMeasure : Measure BrownianWitnessSpace :=
  stdWienerInfinitePi.prod ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))

/-- `brownianWitnessMeasure` is a probability measure on `BrownianWitnessSpace`. -/
instance isProbabilityMeasure_brownianWitnessMeasure :
    IsProbabilityMeasure brownianWitnessMeasure := by
  unfold brownianWitnessMeasure
  infer_instance

/-- **Joint intended-domain non-vacuity witness**:
On `BrownianWitnessSpace` with `brownianWitnessMeasure`, taking
`W(t, ω) = gluedWienerProcess t ω.1`,
`f₀(ω) = ω.2.1 ~ N(0, 1)`, `ε(ω) = ω.2.2 ~ N(0, I₂)`, drift `μ = 1`, scale `σ = 1`, and
observation times `x = ![1, 2]`:
1. `f = driftedBrownian f₀ 1 1 W` is genuinely Gauss–Markov (`IsGaussMarkov f P`) with
   `m(t) = t` and `C(s, t) = 1 + min s t`;
2. Corollary 1(ii) (`corollary_moments_brownian_mid`) and Theorem 1 (`theorem_moments_arbitrary_*`)
   apply jointly on `t = 3 / 2 ∈ [1, 2]` with non-degenerate conditional distribution and strictly
   positive conditional variance. -/
theorem exists_brownian_noisyData_witness :
    let W : ℝ≥0 → BrownianWitnessSpace → ℝ := fun t ω ↦ gluedWienerProcess t ω.1
    let f₀ : BrownianWitnessSpace → ℝ := fun ω ↦ ω.2.1
    let ε : BrownianWitnessSpace → Fin 2 → ℝ := fun ω ↦ ω.2.2
    let f := driftedBrownian f₀ 1 1 W
    let x : Fin 2 → ℝ≥0 := ![1, 2]
    let y := noisyObs f x ε
    IsGaussMarkov f brownianWitnessMeasure ∧
    (∀ t : ℝ≥0, meanFun f brownianWitnessMeasure t = (t : ℝ)) ∧
    (∀ s t : ℝ≥0, covFun f brownianWitnessMeasure s t = 1 + min (s : ℝ) (t : ℝ)) ∧
    (∀ᵐ y₂ ∂(brownianWitnessMeasure.map y),
      IsGaussian (condDistrib (f (3 / 2 : ℝ≥0)) y brownianWitnessMeasure y₂)) ∧
    (pointwiseEstimate brownianWitnessMeasure f x ε (3 / 2 : ℝ≥0) =ᵐ[brownianWitnessMeasure]
      (fun ω ↦ (1 / 2 : ℝ) * pointwiseEstimate brownianWitnessMeasure f x ε 1 ω +
        (1 / 2 : ℝ) * pointwiseEstimate brownianWitnessMeasure f x ε 2 ω)) ∧
    (∀ᵐ ω ∂brownianWitnessMeasure,
      0 < condVar brownianWitnessMeasure (f (3 / 2 : ℝ≥0)) y ω) := by
  intro W f₀ ε f x y
  let P : Measure BrownianWitnessSpace := brownianWitnessMeasure
  let P₂ : Measure (ℝ × (Fin 2 → ℝ)) :=
    (gaussianReal 0 1).prod (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
  have hP₁ : MeasurePreserving Prod.fst P stdWienerInfinitePi :=
    measurePreserving_fst (μ := stdWienerInfinitePi) (ν := P₂)
  have hP₂ : MeasurePreserving Prod.snd P P₂ :=
    measurePreserving_snd (μ := stdWienerInfinitePi) (ν := P₂)
  have hP_f₀ : MeasurePreserving f₀ P (gaussianReal 0 1) :=
    (measurePreserving_fst (μ := gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).comp hP₂
  have hP_ε : MeasurePreserving ε P (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
    (measurePreserving_snd (μ := gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).comp hP₂
  have hWm : ∀ t : ℝ≥0, Measurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).comp measurable_fst
  have hW : IsPreBrownianReal W P :=
    IsPreBrownianReal.mk' fun I ↦
      (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hP₁.hasLaw
  have hf₀_law : HasLaw f₀ (gaussianReal 0 1) P := hP_f₀.hasLaw
  have hf₀_meas : Measurable f₀ := measurable_fst.comp measurable_snd
  have hε_meas : Measurable ε := measurable_snd.comp measurable_snd
  have hε_indep : iIndepFun (fun i ω ↦ ε ω i) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω ↦ ε ω i)
      (fun i ↦ ((measurable_pi_apply i).comp hε_meas).aemeasurable)).2 ?_
    have hmap : P.map (fun ω i ↦ ε ω i) = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 :=
      hP_ε.map_eq
    have hcoord : (fun i : Fin 2 ↦ P.map (fun ω ↦ ε ω i)) = fun _ ↦ gaussianReal 0 1 :=
      funext fun i ↦
        ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).comp hP_ε).map_eq
    rw [hmap, hcoord]
  have hε_gauss : HasGaussianLaw ε P :=
    hε_indep.hasGaussianLaw fun i ↦
      (((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).comp
        hP_ε).hasLaw).hasGaussianLaw
  have hf₀W : IndepFun f₀ (fun ω t ↦ W t ω) P := by
    have hprod_ind : (fun ω : BrownianWitnessSpace ↦ Prod.fst ω.2) ⟂ᵢ[P] Prod.fst := by
      have hind := indepFun_prod (μ := stdWienerInfinitePi) (ν := P₂)
        measurable_id measurable_fst
      exact hind.symm
    have hW_meas : Measurable (fun (ω₁ : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) ↦
        gluedWienerProcess t ω₁) :=
      Measurable.of_eval measurable_gluedWienerProcess
    exact hprod_ind.comp measurable_id hW_meas
  have hfε_indep : IndepFun (fun ω s ↦ f s ω) ε P := by
    let ψ : (ℕ → C(unitInterval, ℝ)) × ℝ → (ℝ≥0 → ℝ) :=
      fun p s ↦ p.2 + 1 * (s : ℝ) + 1 * gluedWienerProcess s p.1
    have hψ : Measurable ψ :=
      Measurable.of_eval fun s ↦
        (measurable_snd.add measurable_const).add
          (measurable_const.mul ((measurable_gluedWienerProcess s).comp measurable_fst))
    have hbase : IndepFun
        (fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1))
        (fun ω : BrownianWitnessSpace ↦ ω.2.2) P := by
      have hmp_assoc : MeasurePreserving
          (MeasurableEquiv.prodAssoc :
            ((ℕ → C(unitInterval, ℝ)) × ℝ) × (Fin 2 → ℝ) ≃ᵐ BrownianWitnessSpace)
          ((stdWienerInfinitePi.prod (gaussianReal 0 1)).prod
            (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) P :=
        measurePreserving_prodAssoc stdWienerInfinitePi (gaussianReal 0 1)
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
      have h1 : (fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1)) =
          Prod.fst ∘ MeasurableEquiv.prodAssoc.symm := rfl
      have h2 : (fun ω : BrownianWitnessSpace ↦ ω.2.2) =
          Prod.snd ∘ MeasurableEquiv.prodAssoc.symm := rfl
      refine (indepFun_iff_map_prod_eq_prod_map_map
        (f := fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1))
        (g := fun ω : BrownianWitnessSpace ↦ ω.2.2) (μ := P)
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
        hε_meas.aemeasurable).2 ?_
      have hpair : (fun ω : BrownianWitnessSpace ↦ ((ω.1, ω.2.1), ω.2.2)) =
          MeasurableEquiv.prodAssoc.symm := rfl
      rw [hpair, hmp_assoc.symm.map_eq, h1, h2,
        ← Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable,
        ← Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable,
        hmp_assoc.symm.map_eq,
        (measurePreserving_fst (μ := stdWienerInfinitePi.prod (gaussianReal 0 1))
          (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq,
        (measurePreserving_snd (μ := stdWienerInfinitePi.prod (gaussianReal 0 1))
          (ν := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq]
    have hf_eq : (fun ω s ↦ f s ω) = ψ ∘ (fun ω : BrownianWitnessSpace ↦ (ω.1, ω.2.1)) := rfl
    rw [hf_eq]
    exact hbase.comp hψ measurable_id
  have hgm := isGaussMarkov_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W 1 1
  have hmean : ∀ t : ℝ≥0, meanFun f P t = (t : ℝ) := fun t ↦ by
    rw [meanFun_driftedBrownian hWm hW hf₀_meas hf₀_law 1 1 t]
    ring
  have hcov : ∀ s t : ℝ≥0, covFun f P s t = 1 + min (s : ℝ) (t : ℝ) := fun s t ↦ by
    rw [covFun_driftedBrownian hWm hW hf₀_meas hf₀_law hf₀W 1 1 s t]
    simp
  have hgauss := corollary_moments_brownian_gaussian hWm hW hf₀_meas hf₀_law hf₀W 1 1
    (3 / 2 : ℝ≥0) x hε_meas hε_gauss hfε_indep
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hx0 : x ⟨0, by decide⟩ = 1 := rfl
  have hx1 : x ⟨1, by decide⟩ = 2 := rfl
  have hstrict : x ⟨0, by decide⟩ < x ⟨1, by decide⟩ := by
    rw [hx0, hx1]; exact_mod_cast (by norm_num : (1 : ℝ) < 2)
  have ht₁ : x ⟨0, by decide⟩ ≤ (3 / 2 : ℝ≥0) := by
    rw [hx0]; exact_mod_cast (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have ht₂ : (3 / 2 : ℝ≥0) ≤ x ⟨1, by decide⟩ := by
    rw [hx1]; exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≤ 2)
  obtain ⟨hce_mid, hcv_mid⟩ := corollary_moments_brownian_mid hWm hW hf₀_meas hf₀_law hf₀W 1 1
    hx_mono (k := 0) (by decide) hstrict ht₁ ht₂ hε_meas hε_gauss hfε_indep
  have ha_val : ((x ⟨1, by decide⟩ : ℝ) - ((3 / 2 : ℝ≥0) : ℝ)) /
      ((x ⟨1, by decide⟩ : ℝ) - (x ⟨0, by decide⟩ : ℝ)) = 1 / 2 := by
    rw [hx0, hx1]
    push_cast
    norm_num
  have hb_val : (((3 / 2 : ℝ≥0) : ℝ) - (x ⟨0, by decide⟩ : ℝ)) /
      ((x ⟨1, by decide⟩ : ℝ) - (x ⟨0, by decide⟩ : ℝ)) = 1 / 2 := by
    rw [hx0, hx1]
    push_cast
    norm_num
  have hce_out : pointwiseEstimate P f x ε (3 / 2 : ℝ≥0) =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * pointwiseEstimate P f x ε 1 ω +
        (1 / 2 : ℝ) * pointwiseEstimate P f x ε 2 ω := by
    filter_upwards [hce_mid] with ω hω
    have hω' := hω
    rw [ha_val, hb_val, hx0, hx1] at hω'
    exact hω'
  have hym : Measurable y := measurable_noisyObs (fun i ↦ hgm.measurable (x i)) hε_meas
  have hcv_pos : ∀ᵐ ω ∂P, 0 < condVar P (f (3 / 2 : ℝ≥0)) y ω := by
    let k₀ : Fin 2 := ⟨0, by decide⟩
    let k₁ : Fin 2 := ⟨1, by decide⟩
    have hcomb_nn : ∀ᵐ ω ∂P, 0 ≤ condVar P (fun ω' ↦
        (1 / 2 : ℝ) * f (x k₀) ω' + (1 / 2 : ℝ) * f (x k₁) ω') y ω :=
      condVar_nonneg_ae _ hym (P := P)
    have hlc := condVar_linear_comb (P := P) (Z := y) (1 / 2) (1 / 2)
      (hgm.memLp_two_eval (x k₀)) (hgm.memLp_two_eval (x k₁))
    have hres_pos : 0 < (1 : ℝ) ^ 2 * ((x k₁ : ℝ) - ((3 / 2 : ℝ≥0) : ℝ)) *
        (((3 / 2 : ℝ≥0) : ℝ) - (x k₀ : ℝ)) /
        ((x k₁ : ℝ) - (x k₀ : ℝ)) := by
      change 0 < (1 : ℝ) ^ 2 * ((x ⟨1, by decide⟩ : ℝ) - ((3 / 2 : ℝ≥0) : ℝ)) *
        (((3 / 2 : ℝ≥0) : ℝ) - (x ⟨0, by decide⟩ : ℝ)) /
        ((x ⟨1, by decide⟩ : ℝ) - (x ⟨0, by decide⟩ : ℝ))
      rw [hx0, hx1]
      push_cast
      norm_num
    filter_upwards [hcv_mid, hcomb_nn, hlc] with ω hcv_ω hnn_ω hlc_ω
    have hlin_ω : 0 ≤ (1 / 2 : ℝ) ^ 2 * condVar P (f (x k₀)) y ω +
        2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) * condCov P (f (x k₀)) (f (x k₁)) y ω +
        (1 / 2 : ℝ) ^ 2 * condVar P (f (x k₁)) y ω := by
      rw [← hlc_ω]
      exact hnn_ω
    have hcv_ω' : condVar P (f (3 / 2 : ℝ≥0)) y ω =
        (1 / 2 : ℝ) ^ 2 * condVar P (f (x k₀)) y ω +
          2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) * condCov P (f (x k₀)) (f (x k₁)) y ω +
          (1 / 2 : ℝ) ^ 2 * condVar P (f (x k₁)) y ω +
        (1 : ℝ) ^ 2 * ((x k₁ : ℝ) - ((3 / 2 : ℝ≥0) : ℝ)) *
          (((3 / 2 : ℝ≥0) : ℝ) - (x k₀ : ℝ)) /
          ((x k₁ : ℝ) - (x k₀ : ℝ)) := by
      have htmp := hcv_ω
      rw [ha_val, hb_val] at htmp
      exact htmp
    rw [hcv_ω']
    linarith
  exact ⟨hgm, hmean, hcov, hgauss, hce_out, hcv_pos⟩

end NonVacuityWitness

end Papers.arxiv_2404_00784
