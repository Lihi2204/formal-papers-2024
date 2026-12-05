module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_20934.HypergeometricODE
public import Papers.arxiv_2412_20934.OptimalDiffusion

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gamma (CIR) and Normal (Ornstein–Uhlenbeck) Diffusion Processes (Table 1, Rows 3–4)

This module formalizes Section 5.1, Rows 3–4 (the Cox–Ingersoll–Ross / Gamma
diffusion on $(0, \infty)$ and the Ornstein–Uhlenbeck / Normal diffusion on $(-\infty, \infty)$)
of Saber Jafarizadeh, *Optimal Diffusion Processes*, `arXiv:2412.20934v1`
(`Diffusion_Process_ArXiv_Format.tex`, lines 2817–2990), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Row 3 — CIR / Gamma Process (`-1 < α`, `I = (0, ∞)`)**: stationary density
   `gammaDiffusionDensity α`, first moment `α + 1`, stationary variance `α + 1`, linear drift
   `gammaDiffusionDrift α`, volatility `gammaDiffusionVolatility`, reversibility, average variance
   `α + 1`, optimality (`spectralGap = 1`), and Laguerre eigenfunctions `gammaDiffusionEigenfn n α`
   (`₁F₁(-n; α + 1; x)`) solving the CIR differential equation and forming Sturm–Liouville and
   generator eigenpairs with eigenvalue `n`.
2. **Row 4 — Ornstein–Uhlenbeck / Normal Process (`x₀ : ℝ`, `0 < σ`, `I = (-∞, ∞)`)**: stationary
   density `normalDiffusionDensity x₀ σ`, first moment `x₀`, stationary variance `σ ^ 2`, linear
   drift `normalDiffusionDrift x₀`, volatility `normalDiffusionVolatility σ`, reversibility,
   average variance `σ ^ 2`, optimality (`spectralGap = 1`), Hermite eigenfunctions
   `normalDiffusionEigenfn n x₀ σ` (`H_n((x - x₀) / σ)`) solving the Ornstein–Uhlenbeck ODE and
   forming Sturm–Liouville and generator eigenpairs with eigenvalue `n`, and a counterexample
   showing that the printed Row 4 drift $\mu(x) = -x$, variance $\sigma^2(x)/2 = 1$, average
   variance $\widehat{\sigma}^2/2 = 1$, and ODE $\phi_n'' - x\phi_n' + n\phi_n = 0$ apply only to
   the standardized case $(x_0, \sigma) = (0, 1)$.

## Main declarations

* **Row 3 (CIR / Gamma Process)**: `Papers.arxiv_2412_20934.gammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_gammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryMeasure_gammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_gammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_gammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.gammaDiffusionDrift`,
  `Papers.arxiv_2412_20934.gammaDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_gammaDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_gammaDiffusion`,
  `Papers.arxiv_2412_20934.gammaDiffusion_optimal`,
  `Papers.arxiv_2412_20934.gammaDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.gammaDiffusionEigenfn_ode`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_gammaDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_gammaDiffusionEigenfn`.
* **Row 4 (Ornstein–Uhlenbeck / Normal Process)**:
  `Papers.arxiv_2412_20934.normalDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_normalDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryMeasure_normalDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_normalDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_normalDiffusionDensity`,
  `Papers.arxiv_2412_20934.normalDiffusionDrift`,
  `Papers.arxiv_2412_20934.normalDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_normalDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_normalDiffusion`,
  `Papers.arxiv_2412_20934.normalDiffusion_optimal`,
  `Papers.arxiv_2412_20934.normalDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.normalDiffusionEigenfn_ode`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_normalDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_normalDiffusionEigenfn`,
  `Papers.arxiv_2412_20934.normalDiffusion_table1_printed_counterexample`.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1:
  - Row 3 (CIR Process / Gamma density, lines 2817–2902)
  - Row 4 (Ornstein–Uhlenbeck Process / Normal density, lines 2908–2990)

## Formalization Notes

* **Table 1, Row 4 (Ornstein–Uhlenbeck Process)**: the stationary density $\pi(x) =
  \frac{e^{-(x - x_0)^2/(2\sigma^2)}}{\sqrt{2\pi\sigma^2}}$, moments $(m_1, m_2 - m_1^2) =
  (x_0, \sigma^2)$, and eigenfunctions $H_n((x - x_0)/\sigma)$ are stated for general
  $(x_0, \sigma)$, whereas the printed ODE $\phi_n'' - x\phi_n' + n\phi_n = 0$, variance function
  $\sigma^2(x)/2 = 1$, average variance $\widehat{\sigma}^2/2 = 1$, and drift $\mu(x) = -x$ omit
  the affine scaling $(x - x_0)/\sigma$ and hold only when $(x_0, \sigma) = (0, 1)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20934

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Shared Polynomial Helpers -/

section Helpers

private lemma openInterval_zero_top : openInterval 0 ⊤ = Set.Ioi (0 : ℝ) := by
  rw [← EReal.coe_zero, openInterval_coe_top]

private lemma rightFilter_zero : rightFilter 0 = nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
  rw [← EReal.coe_zero, rightFilter_coe]

private lemma integrable_finset_sum_fun {μ : Measure ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_poly_comp_aff (P : ℝ[X]) (p q : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ x : ℝ, P.eval (p + q * x) = Q.eval x := by
  refine ⟨P.comp (C p + C q * X), natDegree_comp_le.trans ?_, fun x ↦ ?_⟩
  · have hd : (C p + C q * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    simpa using Nat.mul_le_mul_left P.natDegree hd
  · simp [eval_comp]

private lemma integrableOn_poly_mul_gammaDensity {α : ℝ} (hα : -1 < α) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * ProbabilityTheory.gammaPDFReal (α + 1) 1 x) (Ioi 0) := by
  have hα1 : 0 < α + 1 := by linarith
  have hsum : Integrable (fun x : ℝ ↦ ∑ i ∈ range (P.natDegree + 1),
      P.coeff i * x ^ i) (ProbabilityTheory.gammaMeasure (α + 1) 1) :=
    integrable_finset_sum_fun _ fun i _ ↦
      (TauCeti.Probability.integrable_pow_gammaMeasure hα1 zero_lt_one i).const_mul (P.coeff i)
  have hint_m : Integrable (fun x : ℝ ↦ P.eval x) (ProbabilityTheory.gammaMeasure (α + 1) 1) := by
    refine hsum.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [eval_eq_sum_range]
  rw [TauCeti.Probability.integrable_gammaMeasure_iff hα1 zero_lt_one] at hint_m
  refine hint_m.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [smul_eq_mul, mul_comm]

private lemma integrable_poly_mul_gaussianPDFReal (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x *
      ProbabilityTheory.gaussianPDFReal x₀ (Real.toNNReal (σ ^ 2)) x) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at hv0
    nlinarith
  have hmem : ∀ i : ℕ, Integrable (fun x : ℝ ↦ x ^ i) (ProbabilityTheory.gaussianReal x₀ v) := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · have hp : ((i : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have hlp := (ProbabilityTheory.memLp_id_gaussianReal' (μ := x₀) (v := v) (i : ℝ≥0) hp)
      have hsq := hlp.integrable_norm_rpow (by exact_mod_cast hi) ENNReal.coe_ne_top
      have hnorm : Integrable (fun x : ℝ ↦ ‖x ^ i‖) (ProbabilityTheory.gaussianReal x₀ v) := by
        refine hsq.congr (ae_of_all _ fun x ↦ ?_)
        simp [Real.rpow_natCast]
      exact (integrable_norm_iff (measurable_id.pow_const i).aestronglyMeasurable).mp hnorm
  have hsum : Integrable (fun x : ℝ ↦ ∑ i ∈ range (P.natDegree + 1), P.coeff i * x ^ i)
      (ProbabilityTheory.gaussianReal x₀ v) :=
    integrable_finset_sum_fun _ fun i _ ↦ (hmem i).const_mul (P.coeff i)
  have hint_m : Integrable (fun x : ℝ ↦ P.eval x) (ProbabilityTheory.gaussianReal x₀ v) := by
    refine hsum.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [eval_eq_sum_range]
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hint_m
  refine hint_m.congr (ae_of_all _ fun x ↦ ?_)
  simp [smul_eq_mul, mul_comm]

end Helpers

/-! ### 1. Row 3: Cox–Ingersoll–Ross (CIR) / Gamma Diffusion Process -/

section Row3CIR

/-- Stationary probability density of the CIR / Gamma diffusion process on `(0, ∞)`:
$\pi(x) = \frac{x^\alpha e^{-x}}{\Gamma(\alpha + 1)}$ for $x > 0$ and $0$ otherwise. -/
@[expose] def gammaDiffusionDensity (α x : ℝ) : ℝ :=
  if 0 < x then ProbabilityTheory.gammaPDFReal (α + 1) 1 x else 0

/-- Definitional function equality for `gammaDiffusionDensity`. -/
lemma gammaDiffusionDensity_def (α : ℝ) :
    gammaDiffusionDensity α =
      fun x ↦ if 0 < x then ProbabilityTheory.gammaPDFReal (α + 1) 1 x else 0 := rfl

/-- Pointwise evaluation of `gammaDiffusionDensity`. -/
@[simp, grind =] lemma gammaDiffusionDensity_apply (α x : ℝ) :
    gammaDiffusionDensity α x =
      if 0 < x then ProbabilityTheory.gammaPDFReal (α + 1) 1 x else 0 := rfl

/-- Explicit power-exponential formula for `gammaDiffusionDensity` on `(0, ∞)`. -/
theorem gammaDiffusionDensity_of_pos {α x : ℝ} (hx : 0 < x) :
    gammaDiffusionDensity α x = x ^ α * Real.exp (-x) / Real.Gamma (α + 1) := by
  rw [gammaDiffusionDensity_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
    TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  simp [div_eq_mul_inv]; ring

/-- Vanishing of `gammaDiffusionDensity` on `(-∞, 0]`. -/
theorem gammaDiffusionDensity_of_nonpos {α x : ℝ} (hx : x ≤ 0) :
    gammaDiffusionDensity α x = 0 := by
  rw [gammaDiffusionDensity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx))]

private lemma gammaDiffusionDensity_ae_eq_gammaPDFReal (α : ℝ) :
    gammaDiffusionDensity α =ᵐ[volume] ProbabilityTheory.gammaPDFReal (α + 1) 1 := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [gammaDiffusionDensity_of_nonpos hneg.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right (not_le.mpr hneg)]
  · exact False.elim (hx rfl)
  · rw [gammaDiffusionDensity_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]

private lemma isStationaryDensityOn_and_measure_gamma {α : ℝ} (hα : -1 < α) :
    IsStationaryDensityOn 0 ⊤ (gammaDiffusionDensity α) ∧
      stationaryMeasure 0 ⊤ (gammaDiffusionDensity α) =
        ProbabilityTheory.gammaMeasure (α + 1) 1 := by
  have hα1 : 0 < α + 1 := by linarith
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (α + 1) 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα1 zero_lt_one
  have hμ : ProbabilityTheory.gammaMeasure (α + 1) 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gammaDiffusionDensity α x)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [gammaDiffusionDensity_ae_eq_gammaPDFReal α] with x hx
    rw [hx]
  have hcont : ContinuousOn (gammaDiffusionDensity α) (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    have hc : ContinuousOn (fun x : ℝ ↦ x ^ α * Real.exp (-x) / Real.Gamma (α + 1)) (Ioi 0) :=
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).div_const _
    exact hc.congr fun x hx ↦ gammaDiffusionDensity_of_pos hx
  have hpos : ∀ x ∈ openInterval 0 ⊤, 0 < gammaDiffusionDensity α x := by
    intro x hx; rw [openInterval_zero_top] at hx
    have hx' : 0 < x := hx
    rw [gammaDiffusionDensity_of_pos hx']
    have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos hα1
    positivity
  have hoff : ∀ x ∉ openInterval 0 ⊤, gammaDiffusionDensity α x = 0 := by
    intro x hx; rw [openInterval_zero_top, Set.mem_Ioi, not_lt] at hx
    exact gammaDiffusionDensity_of_nonpos hx
  have hmem : MemLp id 2 (ProbabilityTheory.gammaMeasure (α + 1) 1) :=
    TauCeti.Probability.memLp_id_gammaMeasure hα1 zero_lt_one
  exact isStationaryDensityOn_of_withDensity (EReal.coe_lt_top 0) hμ hcont hpos hoff hmem

/-- For `-1 < α`, `gammaDiffusionDensity α` is a stationary probability density on `(0, ∞)`. -/
theorem isStationaryDensityOn_gammaDiffusionDensity {α : ℝ} (hα : -1 < α) :
    IsStationaryDensityOn 0 ⊤ (gammaDiffusionDensity α) :=
  (isStationaryDensityOn_and_measure_gamma hα).1

/-- For `-1 < α`, the stationary measure of `gammaDiffusionDensity α` on `(0, ∞)` equals
`ProbabilityTheory.gammaMeasure (α + 1) 1`. -/
theorem stationaryMeasure_gammaDiffusionDensity {α : ℝ} (hα : -1 < α) :
    stationaryMeasure 0 ⊤ (gammaDiffusionDensity α) = ProbabilityTheory.gammaMeasure (α + 1) 1 :=
  (isStationaryDensityOn_and_measure_gamma hα).2

/-- First moment of the CIR / Gamma stationary density (`-1 < α`): `m₁ = α + 1`. -/
theorem firstMoment_gammaDiffusionDensity {α : ℝ} (hα : -1 < α) :
    firstMoment 0 ⊤ (gammaDiffusionDensity α) = α + 1 := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_gamma hα
  rw [firstMoment_eq_integral hπ, hμ,
    TauCeti.Probability.integral_id_gammaMeasure (by linarith) zero_lt_one, div_one]

/-- Stationary variance of the CIR / Gamma stationary density (`-1 < α`): `m₂ - m₁² = α + 1`. -/
theorem stationaryVariance_gammaDiffusionDensity {α : ℝ} (hα : -1 < α) :
    stationaryVariance 0 ⊤ (gammaDiffusionDensity α) = α + 1 := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_gamma hα
  rw [stationaryVariance_eq_variance hπ, hμ,
    TauCeti.Probability.variance_id_gammaMeasure (by linarith) zero_lt_one, one_pow, div_one]

/-- Drift coefficient $\mu(x) = \alpha + 1 - x$ of the CIR diffusion process (Table 1, Row 3). -/
@[expose] def gammaDiffusionDrift (α x : ℝ) : ℝ :=
  α + 1 - x

/-- Definitional function equality for `gammaDiffusionDrift`. -/
lemma gammaDiffusionDrift_def (α : ℝ) :
    gammaDiffusionDrift α = fun x ↦ α + 1 - x := rfl

/-- Pointwise evaluation of `gammaDiffusionDrift`. -/
@[simp, grind =] lemma gammaDiffusionDrift_apply (α x : ℝ) :
    gammaDiffusionDrift α x = α + 1 - x := rfl

/-- Volatility coefficient $\sigma(x) = \sqrt{2x}$ of the CIR diffusion process
($\sigma^2(x)/2 = x$, Table 1, Row 3). -/
@[expose] def gammaDiffusionVolatility (x : ℝ) : ℝ :=
  Real.sqrt (2 * x)

/-- Definitional function equality for `gammaDiffusionVolatility`. -/
lemma gammaDiffusionVolatility_def :
    gammaDiffusionVolatility = fun x ↦ Real.sqrt (2 * x) := rfl

/-- Pointwise evaluation of `gammaDiffusionVolatility`. -/
@[simp, grind =] lemma gammaDiffusionVolatility_apply (x : ℝ) :
    gammaDiffusionVolatility x = Real.sqrt (2 * x) := rfl

private lemma half_sq_gammaVolatility {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 = x := by
  rw [gammaDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma hasDerivAt_gammaVarianceMulDensity {α x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility y ^ 2 * gammaDiffusionDensity α y)
      (gammaDiffusionDrift α x * gammaDiffusionDensity α x) x := by
  let C₀ : ℝ := (Real.Gamma (α + 1))⁻¹
  have heq :
      (fun y ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility y ^ 2 * gammaDiffusionDensity α y) =ᶠ[𝓝 x]
      fun y ↦ C₀ * (y ^ (α + 1) * Real.exp (-y)) := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ?_
    have hy' : 0 < y := hy
    rw [half_sq_gammaVolatility hy'.le, gammaDiffusionDensity_of_pos hy']
    have hp : y * y ^ α = y ^ (α + 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy', add_comm 1 α]
    dsimp only [C₀]
    calc
      y * (y ^ α * Real.exp (-y) / Real.Gamma (α + 1))
        = (Real.Gamma (α + 1))⁻¹ * ((y * y ^ α) * Real.exp (-y)) := by ring
      _ = (Real.Gamma (α + 1))⁻¹ * (y ^ (α + 1) * Real.exp (-y)) := by rw [hp]
  have hd_pow := Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  refine ((hd_pow.mul hd_exp).const_mul C₀).congr_of_eventuallyEq heq |>.congr_deriv ?_
  rw [gammaDiffusionDrift_apply, gammaDiffusionDensity_of_pos hx, add_sub_cancel_right]
  have hp : x ^ (α + 1) = x * x ^ α := by
    rw [add_comm α 1, Real.rpow_add hx, Real.rpow_one]
  rw [hp]
  dsimp only [C₀]
  ring

/-- For `-1 < α`, the CIR process is a reversible diffusion on `(0, ∞)`. -/
theorem isReversibleDiffusionOn_gammaDiffusion {α : ℝ} (hα : -1 < α) :
    IsReversibleDiffusionOn 0 ⊤ (gammaDiffusionDrift α) gammaDiffusionVolatility
      (gammaDiffusionDensity α) := by
  have hα1 : 0 < α + 1 := by linarith
  have hπ := isStationaryDensityOn_gammaDiffusionDensity hα
  have hcont_σ : ContinuousOn gammaDiffusionVolatility (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hint_var : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 * gammaDiffusionDensity α x)
      (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    have hint_x : IntegrableOn (fun x ↦ x * gammaDiffusionDensity α x) (Ioi 0) := by
      rw [← openInterval_zero_top]; exact integrableOn_id_mul_density hπ
    refine hint_x.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; rw [half_sq_gammaVolatility (le_of_lt hx)]
  have hdb : ∀ x ∈ openInterval 0 ⊤,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility y ^ 2 * gammaDiffusionDensity α y)
        (gammaDiffusionDrift α x * gammaDiffusionDensity α x) x := by
    intro x hx; rw [openInterval_zero_top] at hx
    exact hasDerivAt_gammaVarianceMulDensity hx
  have hright : Tendsto (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
      gammaDiffusionDensity α x) (rightFilter 0) (nhds 0) := by
    rw [rightFilter_zero]
    let C₀ : ℝ := (Real.Gamma (α + 1))⁻¹
    have ht1 : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : ContinuousWithinAt (fun x : ℝ ↦ x ^ (α + 1)) (Ioi 0) 0 :=
        (Real.continuous_rpow_const hα1.le).continuousWithinAt
      simpa [Real.zero_rpow hα1.ne'] using hc.tendsto
    have ht2 : Tendsto (fun x : ℝ ↦ C₀ * Real.exp (-x)) (nhdsWithin 0 (Ioi 0)) (nhds C₀) := by
      have hc : ContinuousAt (fun x : ℝ ↦ C₀ * Real.exp (-x)) 0 :=
        ContinuousAt.const_mul (Real.continuous_exp.comp continuous_neg).continuousAt C₀
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ ↦ x ^ (α + 1) * (C₀ * Real.exp (-x)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ht1.mul ht2
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [half_sq_gammaVolatility (le_of_lt hx), gammaDiffusionDensity_of_pos hx]
    have hp : x * x ^ α = x ^ (α + 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, add_comm 1 α]
    dsimp only [C₀]
    calc
      x ^ (α + 1) * ((Real.Gamma (α + 1))⁻¹ * Real.exp (-x))
        = (Real.Gamma (α + 1))⁻¹ * ((x * x ^ α) * Real.exp (-x)) := by rw [hp]; ring
      _ = x * (x ^ α * Real.exp (-x) / Real.Gamma (α + 1)) := by ring
  have hleft : Tendsto (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
      gammaDiffusionDensity α x) (leftFilter ⊤) (nhds 0) := by
    have hint_deriv : IntegrableOn (fun x ↦ gammaDiffusionDrift α x * gammaDiffusionDensity α x)
        (Ioi 0) := by
      have heq : (fun x ↦ gammaDiffusionDrift α x * gammaDiffusionDensity α x) =
          fun x ↦ (α + 1) * gammaDiffusionDensity α x - x * gammaDiffusionDensity α x := by
        ext x; rw [gammaDiffusionDrift_apply]; ring
      have hint_pi : IntegrableOn (gammaDiffusionDensity α) (Ioi 0) := by
        rw [← openInterval_zero_top]; exact hπ.integrableOn_pi
      have hint_x : IntegrableOn (fun x ↦ x * gammaDiffusionDensity α x) (Ioi 0) := by
        rw [← openInterval_zero_top]; exact integrableOn_id_mul_density hπ
      rw [heq]; exact (hint_pi.const_mul (α + 1)).sub hint_x
    refine tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x hx ↦ hasDerivAt_gammaVarianceMulDensity hx) ?_ hint_deriv
    rwa [← openInterval_zero_top]
  exact ⟨hπ, hcont_σ, hint_var, hdb, hright, hleft⟩

/-- Average variance of the CIR diffusion process (`-1 < α`):
$\widehat{\sigma}^2 / 2 = \alpha + 1$. -/
theorem averageVariance_gammaDiffusion {α : ℝ} (hα : -1 < α) :
    averageVariance 0 ⊤ gammaDiffusionVolatility (gammaDiffusionDensity α) = α + 1 := by
  rw [averageVariance_def, openInterval_zero_top]
  have heq : EqOn (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 * gammaDiffusionDensity α x)
      (fun x ↦ x * gammaDiffusionDensity α x) (Ioi 0) := fun x hx ↦ by
    dsimp only; rw [half_sq_gammaVolatility (le_of_lt hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  simpa [firstMoment_def, openInterval_zero_top] using firstMoment_gammaDiffusionDensity hα

/-- Optimality of the CIR diffusion process (`-1 < α`): spectral gap $\lambda_1^* = 1$ and
optimal rate $\widehat{\sigma}^2 / (2(m_2 - m_1^2)) = 1$. -/
theorem gammaDiffusion_optimal {α : ℝ} (hα : -1 < α) :
    let σ_hat_sq := 2 * averageVariance 0 ⊤ gammaDiffusionVolatility (gammaDiffusionDensity α)
    spectralGap 0 ⊤ gammaDiffusionVolatility (gammaDiffusionDensity α) =
        optimalRate 0 ⊤ (gammaDiffusionDensity α) σ_hat_sq ∧
      optimalRate 0 ⊤ (gammaDiffusionDensity α) σ_hat_sq = 1 ∧
      spectralGap 0 ⊤ gammaDiffusionVolatility (gammaDiffusionDensity α) = 1 := by
  intro σ_hat_sq
  have hrev := isReversibleDiffusionOn_gammaDiffusion hα
  have havg : averageVariance 0 ⊤ gammaDiffusionVolatility (gammaDiffusionDensity α) =
      σ_hat_sq / 2 := by
    dsimp only [σ_hat_sq]; ring
  have hσ : 0 < σ_hat_sq := by
    dsimp only [σ_hat_sq]; rw [averageVariance_gammaDiffusion hα]; linarith
  obtain ⟨_, _, _, _, hgap⟩ := isOptimal_of_linear_drift hrev
    (a := -1) (b := α + 1)
    (fun x _ ↦ by rw [gammaDiffusionDrift_apply]; ring) havg hσ
  have hrate : optimalRate 0 ⊤ (gammaDiffusionDensity α) σ_hat_sq = 1 := by
    dsimp [σ_hat_sq]
    rw [optimalRate_def, averageVariance_gammaDiffusion hα,
      stationaryVariance_gammaDiffusionDensity hα]
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp [hα1]
  exact ⟨hgap, hrate, hgap.trans hrate⟩

/-- Generalized Laguerre eigenfunction $L_n^\alpha(x) = {}_1F_1(-n; \alpha + 1; x)$ of the CIR
diffusion process (Table 1, Row 3). -/
@[expose] def gammaDiffusionEigenfn (n : ℕ) (α x : ℝ) : ℝ :=
  confluentHypergeometricPoly n (α + 1) x

/-- Definitional function equality for `gammaDiffusionEigenfn`. -/
lemma gammaDiffusionEigenfn_def (n : ℕ) (α : ℝ) :
    gammaDiffusionEigenfn n α = fun x ↦ confluentHypergeometricPoly n (α + 1) x := rfl

/-- Pointwise evaluation of `gammaDiffusionEigenfn`. -/
@[simp, grind =] lemma gammaDiffusionEigenfn_apply (n : ℕ) (α x : ℝ) :
    gammaDiffusionEigenfn n α x = confluentHypergeometricPoly n (α + 1) x := rfl

/-- Second-order CIR / Laguerre differential equation on `ℝ` (`-1 < α`):
$x \phi_n''(x) + (\alpha + 1 - x)\phi_n'(x) + n\phi_n(x) = 0$. -/
theorem gammaDiffusionEigenfn_ode (n : ℕ) {α : ℝ} (hα : -1 < α) (x : ℝ) :
    x * deriv (deriv (gammaDiffusionEigenfn n α)) x +
      gammaDiffusionDrift α x * deriv (gammaDiffusionEigenfn n α) x +
      (n : ℝ) * gammaDiffusionEigenfn n α x = 0 := by
  have hα1 : 0 < α + 1 := by linarith
  simpa [gammaDiffusionEigenfn_def, gammaDiffusionDrift_apply] using
    confluentHypergeometricPoly_ode n (fun k _ ↦ by positivity) x

private lemma exists_poly_gammaEigenfn (n : ℕ) (α : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ x : ℝ, gammaDiffusionEigenfn n α x = P.eval x := by
  let P : ℝ[X] := ∑ r ∈ range (n + 1),
    Polynomial.C (((r.factorial : ℝ)⁻¹ * (ascPochhammer ℝ r).eval (-(n : ℝ)) *
      ((ascPochhammer ℝ r).eval (α + 1))⁻¹)) * X ^ r
  refine ⟨P, ?_, fun x ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    exact (natDegree_C_mul_X_pow_le _ _).trans hrn
  · rw [gammaDiffusionEigenfn_apply, confluentHypergeometricPoly_def]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

/-- For `-1 < α` and every `n : ℕ`, `gammaDiffusionEigenfn n α` is a Sturm–Liouville eigenpair on
`(0, ∞)` with eigenvalue $\lambda_n = n$. -/
theorem isSturmLiouvilleEigenpair_gammaDiffusionEigenfn (n : ℕ) {α : ℝ} (hα : -1 < α) :
    IsSturmLiouvilleEigenpair 0 ⊤ gammaDiffusionVolatility (gammaDiffusionDensity α)
      (n : ℝ) (gammaDiffusionEigenfn n α) := by
  have hrev := isReversibleDiffusionOn_gammaDiffusion hα
  obtain ⟨P, _, hP_eq⟩ := exists_poly_gammaEigenfn n α
  have hP_fun : gammaDiffusionEigenfn n α = fun x ↦ P.eval x := funext hP_eq
  have hdiff1 : ∀ x : ℝ, DifferentiableAt ℝ (gammaDiffusionEigenfn n α) x := fun x ↦ by
    rw [hP_fun]; exact P.differentiable x
  have hd_eq : deriv (gammaDiffusionEigenfn n α) = fun x ↦ (derivative P).eval x := by
    ext x; rw [hP_fun]; exact (P.hasDerivAt x).deriv
  have hdiff2 : ∀ x : ℝ, DifferentiableAt ℝ (deriv (gammaDiffusionEigenfn n α)) x := fun x ↦ by
    rw [hd_eq]; exact (derivative P).differentiable x
  have hint_poly : ∀ Q : ℝ[X],
      IntegrableOn (fun x ↦ Q.eval x * gammaDiffusionDensity α x) (Ioi 0) := by
    intro Q
    refine (integrableOn_poly_mul_gammaDensity hα Q).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx' : 0 < x := hx
    dsimp only; rw [gammaDiffusionDensity_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx' h)]
  have hint_var_dP_sq : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
        gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x ^ 2) (Ioi 0) := by
    refine (hint_poly (X * (derivative P) ^ 2)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only; rw [half_sq_gammaVolatility (le_of_lt hx), hd_eq]; simp; ring
  have hode : ∀ x ∈ openInterval 0 ⊤,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility y ^ 2 *
        gammaDiffusionDensity α y * deriv (gammaDiffusionEigenfn n α) y)
        (-(n : ℝ) * gammaDiffusionDensity α x * gammaDiffusionEigenfn n α x) x := by
    intro x hx; rw [openInterval_zero_top] at hx
    have hprod := (hrev.detailed_balance x (by rw [openInterval_zero_top]; exact hx)).mul
      (hdiff2 x).hasDerivAt
    refine hprod.congr_deriv ?_
    have hode_pt := gammaDiffusionEigenfn_ode n hα x
    rw [half_sq_gammaVolatility (le_of_lt hx)]
    linear_combination gammaDiffusionDensity α x * hode_pt
  have hflux_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
      gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x)
      (rightFilter 0) (nhds 0) := by
    have hlim := hrev.tendsto_right_zero.mul ((hdiff2 0).continuousAt.tendsto.mono_left (by
      rw [rightFilter_zero]; exact nhdsWithin_le_nhds))
    simpa [mul_assoc] using hlim
  have hflux_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
      gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x)
      (leftFilter ⊤) (nhds 0) := by
    have hint_f : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
        gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x) (Ioi 0) := by
      refine (hint_poly (X * derivative P)).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      dsimp only; rw [half_sq_gammaVolatility (le_of_lt hx), hd_eq]; simp; ring
    have hint_f' : IntegrableOn (fun x ↦ -(n : ℝ) * gammaDiffusionDensity α x *
        gammaDiffusionEigenfn n α x) (Ioi 0) := by
      have h0 : IntegrableOn (fun x ↦ -(n : ℝ) * (P.eval x * gammaDiffusionDensity α x))
          (Ioi 0) :=
        (hint_poly P).const_mul (-(n : ℝ))
      refine h0.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only; rw [hP_fun]; ring
    exact tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x hx ↦ hode x (by rw [openInterval_zero_top]; exact hx)) hint_f hint_f'
  have hmul_right : Tendsto (fun x ↦ gammaDiffusionEigenfn n α x *
      ((1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
        gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x))
      (rightFilter 0) (nhds 0) := by
    have hlim := ((hdiff1 0).continuousAt.tendsto.mono_left (by
      rw [rightFilter_zero]; exact nhdsWithin_le_nhds)).mul hflux_right
    simpa using hlim
  have hmul_left : Tendsto (fun x ↦ gammaDiffusionEigenfn n α x *
      ((1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
        gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x))
      (leftFilter ⊤) (nhds 0) := by
    have hint_g : IntegrableOn (fun x ↦ gammaDiffusionEigenfn n α x *
        ((1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
          gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x)) (Ioi 0) := by
      refine (hint_poly (X * (derivative P * P))).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      dsimp only; rw [half_sq_gammaVolatility (le_of_lt hx), hd_eq, hP_fun]; simp; ring
    have hint_g' : IntegrableOn (fun x ↦
        deriv (gammaDiffusionEigenfn n α) x *
          ((1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
            gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x) +
        gammaDiffusionEigenfn n α x *
          (-(n : ℝ) * gammaDiffusionDensity α x * gammaDiffusionEigenfn n α x)) (Ioi 0) := by
      have h1 : IntegrableOn (fun x ↦ gammaDiffusionEigenfn n α x *
          (-(n : ℝ) * gammaDiffusionDensity α x * gammaDiffusionEigenfn n α x)) (Ioi 0) := by
        have h0 : IntegrableOn (fun x ↦ -(n : ℝ) * ((P ^ 2).eval x * gammaDiffusionDensity α x))
            (Ioi 0) :=
          (hint_poly (P ^ 2)).const_mul (-(n : ℝ))
        refine h0.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
        dsimp only; rw [hP_fun]; simp; ring
      have h2 : IntegrableOn (fun x ↦ deriv (gammaDiffusionEigenfn n α) x *
          ((1 / 2 : ℝ) * gammaDiffusionVolatility x ^ 2 *
            gammaDiffusionDensity α x * deriv (gammaDiffusionEigenfn n α) x)) (Ioi 0) := by
        refine hint_var_dP_sq.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi; dsimp only; ring
      exact h2.add h1
    refine tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0) (fun x hx ↦ ?_)
      hint_g hint_g'
    exact (hdiff1 x).hasDerivAt.mul (hode x (by rw [openInterval_zero_top]; exact hx))
  refine ⟨fun x _ ↦ hdiff1 x, hode, hflux_right, hflux_left, hmul_right, hmul_left, ?_, ?_, ?_⟩
  · rw [openInterval_zero_top]
    refine (hint_poly (P ^ 2)).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [hP_fun]; simp; ring
  · rw [openInterval_zero_top]
    exact hint_var_dP_sq
  · by_contra hall; push Not at hall
    have hlim1 : Tendsto (gammaDiffusionEigenfn n α) (𝓝[>] 0) (𝓝 1) := by
      have h1 : gammaDiffusionEigenfn n α 0 = 1 := by
        rw [gammaDiffusionEigenfn_apply, confluentHypergeometricPoly_eval_zero]
      rw [← h1]
      exact (hdiff1 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (gammaDiffusionEigenfn n α) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        rw [← openInterval_zero_top] at hx; exact (hall x hx).symm)
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

/-- For `-1 < α` and every `n : ℕ`, `gammaDiffusionEigenfn n α` is a generator eigenpair on
`(0, ∞)` with eigenvalue $\lambda_n = n$. -/
theorem isGeneratorEigenpair_gammaDiffusionEigenfn (n : ℕ) {α : ℝ} (hα : -1 < α) :
    IsGeneratorEigenpair 0 ⊤ (gammaDiffusionDrift α) gammaDiffusionVolatility
      (gammaDiffusionDensity α) (n : ℝ) (gammaDiffusionEigenfn n α) := by
  have hrev := isReversibleDiffusionOn_gammaDiffusion hα
  have hsl := isSturmLiouvilleEigenpair_gammaDiffusionEigenfn n hα
  obtain ⟨P, _, hP_eq⟩ := exists_poly_gammaEigenfn n α
  have hd_eq : deriv (gammaDiffusionEigenfn n α) = fun x ↦ (derivative P).eval x := by
    ext x; rw [funext hP_eq]; exact (P.hasDerivAt x).deriv
  exact isGeneratorEigenpair_of_isSturmLiouvilleEigenpair hrev hsl fun x _ ↦ by
    rw [hd_eq]; exact (derivative P).differentiable x

end Row3CIR

/-! ### 2. Row 4: Ornstein–Uhlenbeck / Normal Diffusion Process -/

section Row4OrnsteinUhlenbeck

/-- Stationary probability density of the Ornstein–Uhlenbeck / Normal diffusion process on `ℝ`:
$\pi(x) = \frac{1}{\sqrt{2\pi\sigma^2}} e^{-\frac{(x - x_0)^2}{2\sigma^2}}$. -/
@[expose] def normalDiffusionDensity (x₀ σ x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal x₀ (Real.toNNReal (σ ^ 2)) x

/-- Definitional function equality for `normalDiffusionDensity`. -/
lemma normalDiffusionDensity_def (x₀ σ : ℝ) :
    normalDiffusionDensity x₀ σ =
      ProbabilityTheory.gaussianPDFReal x₀ (Real.toNNReal (σ ^ 2)) := rfl

/-- Pointwise evaluation of `normalDiffusionDensity`. -/
@[simp, grind =] lemma normalDiffusionDensity_apply (x₀ σ x : ℝ) :
    normalDiffusionDensity x₀ σ x =
      ProbabilityTheory.gaussianPDFReal x₀ (Real.toNNReal (σ ^ 2)) x := rfl

private lemma toNNReal_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) : Real.toNNReal (σ ^ 2) ≠ 0 := by
  intro h
  have hv0 : (Real.toNNReal (σ ^ 2) : ℝ) = 0 := by simp [h]
  rw [Real.coe_toNNReal _ (sq_nonneg σ)] at hv0
  nlinarith

private lemma isStationaryDensityOn_and_measure_normal (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsStationaryDensityOn ⊥ ⊤ (normalDiffusionDensity x₀ σ) ∧
      stationaryMeasure ⊥ ⊤ (normalDiffusionDensity x₀ σ) =
        ProbabilityTheory.gaussianReal x₀ (Real.toNNReal (σ ^ 2)) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := toNNReal_sq_ne_zero hσ
  have hμ : ProbabilityTheory.gaussianReal x₀ v =
      volume.withDensity (fun x ↦ ENNReal.ofReal (normalDiffusionDensity x₀ σ x)) := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero x₀ hv]
    congr 1
  have hcont : ContinuousOn (normalDiffusionDensity x₀ σ) (openInterval ⊥ ⊤) := by
    rw [normalDiffusionDensity_def, ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  have hpos : ∀ x ∈ openInterval ⊥ ⊤, 0 < normalDiffusionDensity x₀ σ x := fun x _ ↦
    ProbabilityTheory.gaussianPDFReal_pos x₀ v x hv
  have hoff : ∀ x ∉ openInterval ⊥ ⊤, normalDiffusionDensity x₀ σ x = 0 := by
    intro x hx; simp at hx
  have hmem : MemLp id 2 (ProbabilityTheory.gaussianReal x₀ v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  exact isStationaryDensityOn_of_withDensity (by simp : (⊥ : EReal) < ⊤) hμ hcont hpos hoff hmem

/-- For every `x₀ : ℝ` and `0 < σ`, `normalDiffusionDensity x₀ σ` is a stationary probability
density on `(-∞, ∞)`. -/
theorem isStationaryDensityOn_normalDiffusionDensity (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsStationaryDensityOn ⊥ ⊤ (normalDiffusionDensity x₀ σ) :=
  (isStationaryDensityOn_and_measure_normal x₀ hσ).1

/-- For every `x₀ : ℝ` and `0 < σ`, the stationary measure of `normalDiffusionDensity x₀ σ` on
`(-∞, ∞)` equals `ProbabilityTheory.gaussianReal x₀ (Real.toNNReal (σ ^ 2))`. -/
theorem stationaryMeasure_normalDiffusionDensity (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    stationaryMeasure ⊥ ⊤ (normalDiffusionDensity x₀ σ) =
      ProbabilityTheory.gaussianReal x₀ (Real.toNNReal (σ ^ 2)) :=
  (isStationaryDensityOn_and_measure_normal x₀ hσ).2

/-- First moment of the Ornstein–Uhlenbeck / Normal stationary density (`0 < σ`): `m₁ = x₀`. -/
theorem firstMoment_normalDiffusionDensity (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    firstMoment ⊥ ⊤ (normalDiffusionDensity x₀ σ) = x₀ := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_normal x₀ hσ
  rw [firstMoment_eq_integral hπ, hμ, ProbabilityTheory.integral_id_gaussianReal]

/-- Stationary variance of the Ornstein–Uhlenbeck / Normal stationary density (`0 < σ`):
`m₂ - m₁² = σ ^ 2`. -/
theorem stationaryVariance_normalDiffusionDensity (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    stationaryVariance ⊥ ⊤ (normalDiffusionDensity x₀ σ) = σ ^ 2 := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_normal x₀ hσ
  rw [stationaryVariance_eq_variance hπ, hμ, ProbabilityTheory.variance_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg σ)]

/-- Rescaled drift coefficient $\mu(x) = -(x - x_0)$ of the Ornstein–Uhlenbeck diffusion process
with stationary density $\mathcal{N}(x_0, \sigma^2)$ and diffusion variance
$\sigma_{\mathrm{diff}}^2(x)/2 = \sigma^2$. -/
@[expose] def normalDiffusionDrift (x₀ x : ℝ) : ℝ :=
  -(x - x₀)

/-- Definitional function equality for `normalDiffusionDrift`. -/
lemma normalDiffusionDrift_def (x₀ : ℝ) :
    normalDiffusionDrift x₀ = fun x ↦ -(x - x₀) := rfl

/-- Pointwise evaluation of `normalDiffusionDrift`. -/
@[simp, grind =] lemma normalDiffusionDrift_apply (x₀ x : ℝ) :
    normalDiffusionDrift x₀ x = -(x - x₀) := rfl

/-- Rescaled volatility coefficient $\sigma_{\mathrm{diff}}(x) = \sqrt{2\sigma^2}$ of the
Ornstein–Uhlenbeck diffusion process ($\sigma_{\mathrm{diff}}^2(x)/2 = \sigma^2$). -/
@[expose] def normalDiffusionVolatility (σ _ : ℝ) : ℝ :=
  Real.sqrt (2 * σ ^ 2)

/-- Definitional function equality for `normalDiffusionVolatility`. -/
lemma normalDiffusionVolatility_def (σ : ℝ) :
    normalDiffusionVolatility σ = fun _ ↦ Real.sqrt (2 * σ ^ 2) := rfl

/-- Pointwise evaluation of `normalDiffusionVolatility`. -/
@[simp, grind =] lemma normalDiffusionVolatility_apply (σ x : ℝ) :
    normalDiffusionVolatility σ x = Real.sqrt (2 * σ ^ 2) := rfl

private lemma half_sq_normalVolatility (σ x : ℝ) :
    (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 = σ ^ 2 := by
  rw [normalDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma hasDerivAt_normalVarianceMulDensity (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ y ^ 2 *
        normalDiffusionDensity x₀ σ y)
      (normalDiffusionDrift x₀ x * normalDiffusionDensity x₀ σ x) x := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ v x).const_mul (σ ^ 2)
  have hfun : (fun y ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ y ^ 2 *
        normalDiffusionDensity x₀ σ y) =
      fun y ↦ σ ^ 2 * ProbabilityTheory.gaussianPDFReal x₀ v y := by
    ext y; rw [half_sq_normalVolatility, normalDiffusionDensity_apply]
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [normalDiffusionDrift_apply, normalDiffusionDensity_apply, hv_coe]
  dsimp only [v]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp [hσ2]

/-- For every `x₀ : ℝ` and `0 < σ`, the rescaled Ornstein–Uhlenbeck process is a reversible
diffusion on `(-∞, ∞)`. -/
theorem isReversibleDiffusionOn_normalDiffusion (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsReversibleDiffusionOn ⊥ ⊤ (normalDiffusionDrift x₀) (normalDiffusionVolatility σ)
      (normalDiffusionDensity x₀ σ) := by
  have hπ := isStationaryDensityOn_normalDiffusionDensity x₀ hσ
  have hcont_σ : ContinuousOn (normalDiffusionVolatility σ) (openInterval ⊥ ⊤) :=
    continuousOn_const
  have hint_var : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 * normalDiffusionDensity x₀ σ x)
      (openInterval ⊥ ⊤) := by
    rw [openInterval_bot_top]
    refine (hπ.integrable.const_mul (σ ^ 2)).integrableOn.congr_fun (fun x _ ↦ ?_)
      MeasurableSet.univ
    dsimp only; rw [half_sq_normalVolatility]
  have hdb : ∀ x ∈ openInterval ⊥ ⊤,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ y ^ 2 *
        normalDiffusionDensity x₀ σ y)
        (normalDiffusionDrift x₀ x * normalDiffusionDensity x₀ σ x) x := fun x _ ↦
    hasDerivAt_normalVarianceMulDensity x₀ hσ x
  have hint_deriv : Integrable (fun x ↦ normalDiffusionDrift x₀ x *
      normalDiffusionDensity x₀ σ x) := by
    have heq : (fun x ↦ normalDiffusionDrift x₀ x * normalDiffusionDensity x₀ σ x) =
        fun x ↦ x₀ * normalDiffusionDensity x₀ σ x - x * normalDiffusionDensity x₀ σ x := by
      ext x; rw [normalDiffusionDrift_apply]; ring
    rw [heq]
    have h0 : Integrable (fun x ↦ normalDiffusionDensity x₀ σ x) := hπ.integrable
    have h1 : Integrable (fun x ↦ x * normalDiffusionDensity x₀ σ x) := by
      simpa [openInterval_bot_top] using integrableOn_id_mul_density hπ
    exact (h0.const_mul x₀).sub h1
  have hint_flux : Integrable (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
      normalDiffusionDensity x₀ σ x) := by
    simpa [openInterval_bot_top] using hint_var
  have hright : Tendsto (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
      normalDiffusionDensity x₀ σ x) (rightFilter ⊥) (nhds 0) :=
    tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable (b := 0)
      (fun x _ ↦ hasDerivAt_normalVarianceMulDensity x₀ hσ x)
      hint_flux.integrableOn hint_deriv.integrableOn
  have hleft : Tendsto (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
      normalDiffusionDensity x₀ σ x) (leftFilter ⊤) (nhds 0) :=
    tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x _ ↦ hasDerivAt_normalVarianceMulDensity x₀ hσ x)
      hint_flux.integrableOn hint_deriv.integrableOn
  exact ⟨hπ, hcont_σ, hint_var, hdb, hright, hleft⟩

/-- Average variance of the rescaled Ornstein–Uhlenbeck diffusion process (`0 < σ`):
$\widehat{\sigma}^2 / 2 = \sigma^2$. -/
theorem averageVariance_normalDiffusion (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    averageVariance ⊥ ⊤ (normalDiffusionVolatility σ) (normalDiffusionDensity x₀ σ) = σ ^ 2 := by
  have hπ := isStationaryDensityOn_normalDiffusionDensity x₀ hσ
  rw [averageVariance_def, openInterval_bot_top]
  have heq : EqOn (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
        normalDiffusionDensity x₀ σ x)
      (fun x ↦ σ ^ 2 * normalDiffusionDensity x₀ σ x) univ := fun x _ ↦ by
    dsimp only; rw [half_sq_normalVolatility]
  rw [setIntegral_congr_fun MeasurableSet.univ heq, integral_const_mul]
  have hmass : ∫ x in (univ : Set ℝ), normalDiffusionDensity x₀ σ x = 1 := by
    simpa [openInterval_bot_top] using hπ.integral_eq_one
  rw [hmass, mul_one]

/-- Optimality of the rescaled Ornstein–Uhlenbeck diffusion process (`0 < σ`): spectral gap
$\lambda_1^* = 1$ and optimal rate $\widehat{\sigma}^2 / (2(m_2 - m_1^2)) = 1$. -/
theorem normalDiffusion_optimal (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let σ_hat_sq := 2 * averageVariance ⊥ ⊤ (normalDiffusionVolatility σ)
      (normalDiffusionDensity x₀ σ)
    spectralGap ⊥ ⊤ (normalDiffusionVolatility σ) (normalDiffusionDensity x₀ σ) =
        optimalRate ⊥ ⊤ (normalDiffusionDensity x₀ σ) σ_hat_sq ∧
      optimalRate ⊥ ⊤ (normalDiffusionDensity x₀ σ) σ_hat_sq = 1 ∧
      spectralGap ⊥ ⊤ (normalDiffusionVolatility σ) (normalDiffusionDensity x₀ σ) = 1 := by
  intro σ_hat_sq
  have hrev := isReversibleDiffusionOn_normalDiffusion x₀ hσ
  have havg : averageVariance ⊥ ⊤ (normalDiffusionVolatility σ)
      (normalDiffusionDensity x₀ σ) = σ_hat_sq / 2 := by
    dsimp only [σ_hat_sq]; ring
  have hσ_pos : 0 < σ_hat_sq := by
    dsimp only [σ_hat_sq]; rw [averageVariance_normalDiffusion x₀ hσ]; positivity
  obtain ⟨_, _, _, _, hgap⟩ := isOptimal_of_linear_drift hrev
    (a := -1) (b := x₀)
    (fun x _ ↦ by rw [normalDiffusionDrift_apply]; ring) havg hσ_pos
  have hrate : optimalRate ⊥ ⊤ (normalDiffusionDensity x₀ σ) σ_hat_sq = 1 := by
    dsimp [σ_hat_sq]
    rw [optimalRate_def, averageVariance_normalDiffusion x₀ hσ,
      stationaryVariance_normalDiffusionDensity x₀ hσ]
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp [hσ2]
  exact ⟨hgap, hrate, hgap.trans hrate⟩

/-- Probabilists' Hermite eigenfunction $H_n\left(\frac{x - x_0}{\sigma}\right)$ of the
Ornstein–Uhlenbeck diffusion process (Table 1, Row 4). -/
@[expose] def normalDiffusionEigenfn (n : ℕ) (x₀ σ x : ℝ) : ℝ :=
  ouHermitePoly n x₀ σ x

/-- Definitional function equality for `normalDiffusionEigenfn`. -/
lemma normalDiffusionEigenfn_def (n : ℕ) (x₀ σ : ℝ) :
    normalDiffusionEigenfn n x₀ σ = fun x ↦ ouHermitePoly n x₀ σ x := rfl

/-- Pointwise evaluation of `normalDiffusionEigenfn`. -/
@[simp, grind =] lemma normalDiffusionEigenfn_apply (n : ℕ) (x₀ σ x : ℝ) :
    normalDiffusionEigenfn n x₀ σ x = ouHermitePoly n x₀ σ x := rfl

/-- Rescaled second-order Ornstein–Uhlenbeck differential equation on `ℝ` (`0 < σ`):
$\sigma^2 \phi_n''(x) - (x - x_0)\phi_n'(x) + n\phi_n(x) = 0$. -/
theorem normalDiffusionEigenfn_ode (n : ℕ) (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    σ ^ 2 * deriv (deriv (normalDiffusionEigenfn n x₀ σ)) x +
      normalDiffusionDrift x₀ x * deriv (normalDiffusionEigenfn n x₀ σ) x +
      (n : ℝ) * normalDiffusionEigenfn n x₀ σ x = 0 := by
  rw [normalDiffusionEigenfn_def, normalDiffusionDrift_apply]
  linear_combination ouHermitePoly_ode n x₀ hσ.ne' x

private lemma exists_poly_normalEigenfn (n : ℕ) (x₀ σ : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ ∀ x : ℝ, normalDiffusionEigenfn n x₀ σ x = P.eval x := by
  let Q₀ : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)
  obtain ⟨P, hP_deg, hP_eq⟩ := exists_poly_comp_aff Q₀ (-x₀ / σ) σ⁻¹
  refine ⟨P, hP_deg.trans
    ((natDegree_map_le : Q₀.natDegree ≤ (hermite n).natDegree).trans
      natDegree_hermite.le), fun x ↦ ?_⟩
  rw [← hP_eq x, normalDiffusionEigenfn_apply, ouHermitePoly_def]
  have harg : -x₀ / σ + σ⁻¹ * x = (x - x₀) / σ := by ring
  rw [harg, eval_map, aeval_def]
  rfl

/-- For every `x₀ : ℝ`, `0 < σ`, and `n : ℕ`, `normalDiffusionEigenfn n x₀ σ` is a
Sturm–Liouville eigenpair on `(-∞, ∞)` with eigenvalue $\lambda_n = n$. -/
theorem isSturmLiouvilleEigenpair_normalDiffusionEigenfn (n : ℕ) (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsSturmLiouvilleEigenpair ⊥ ⊤ (normalDiffusionVolatility σ) (normalDiffusionDensity x₀ σ)
      (n : ℝ) (normalDiffusionEigenfn n x₀ σ) := by
  have hrev := isReversibleDiffusionOn_normalDiffusion x₀ hσ
  obtain ⟨P, _, hP_eq⟩ := exists_poly_normalEigenfn n x₀ σ
  have hP_fun : normalDiffusionEigenfn n x₀ σ = fun x ↦ P.eval x := funext hP_eq
  have hdiff1 : ∀ x : ℝ, DifferentiableAt ℝ (normalDiffusionEigenfn n x₀ σ) x := fun x ↦ by
    rw [hP_fun]; exact P.differentiable x
  have hd_eq : deriv (normalDiffusionEigenfn n x₀ σ) = fun x ↦ (derivative P).eval x := by
    ext x; rw [hP_fun]; exact (P.hasDerivAt x).deriv
  have hdiff2 : ∀ x : ℝ, DifferentiableAt ℝ (deriv (normalDiffusionEigenfn n x₀ σ)) x := fun x ↦ by
    rw [hd_eq]; exact (derivative P).differentiable x
  have hint_poly : ∀ Q : ℝ[X],
      Integrable (fun x ↦ Q.eval x * normalDiffusionDensity x₀ σ x) := fun Q ↦
    integrable_poly_mul_gaussianPDFReal x₀ hσ Q
  have hint_var_dP_sq : Integrable
      (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
        normalDiffusionDensity x₀ σ x * deriv (normalDiffusionEigenfn n x₀ σ) x ^ 2) := by
    refine ((hint_poly ((derivative P) ^ 2)).const_mul (σ ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [half_sq_normalVolatility, hd_eq]; simp; ring
  have hode : ∀ x ∈ openInterval ⊥ ⊤,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ y ^ 2 *
        normalDiffusionDensity x₀ σ y * deriv (normalDiffusionEigenfn n x₀ σ) y)
        (-(n : ℝ) * normalDiffusionDensity x₀ σ x * normalDiffusionEigenfn n x₀ σ x) x := by
    intro x _
    have hprod := (hrev.detailed_balance x (by simp)).mul (hdiff2 x).hasDerivAt
    refine hprod.congr_deriv ?_
    have hode_pt := normalDiffusionEigenfn_ode n x₀ hσ x
    rw [half_sq_normalVolatility]
    linear_combination normalDiffusionDensity x₀ σ x * hode_pt
  have hint_f : Integrable (fun x ↦ (1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
      normalDiffusionDensity x₀ σ x * deriv (normalDiffusionEigenfn n x₀ σ) x) := by
    refine ((hint_poly (derivative P)).const_mul (σ ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [half_sq_normalVolatility, hd_eq]; ring
  have hint_f' : Integrable (fun x ↦ -(n : ℝ) * normalDiffusionDensity x₀ σ x *
      normalDiffusionEigenfn n x₀ σ x) := by
    refine ((hint_poly P).const_mul (-(n : ℝ))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hP_fun]; ring
  have hint_g : Integrable (fun x ↦ normalDiffusionEigenfn n x₀ σ x *
      ((1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
        normalDiffusionDensity x₀ σ x * deriv (normalDiffusionEigenfn n x₀ σ) x)) := by
    refine ((hint_poly (derivative P * P)).const_mul (σ ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [half_sq_normalVolatility, hd_eq, hP_fun]; simp; ring
  have hint_g' : Integrable (fun x ↦
      deriv (normalDiffusionEigenfn n x₀ σ) x *
        ((1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
          normalDiffusionDensity x₀ σ x * deriv (normalDiffusionEigenfn n x₀ σ) x) +
      normalDiffusionEigenfn n x₀ σ x *
        (-(n : ℝ) * normalDiffusionDensity x₀ σ x * normalDiffusionEigenfn n x₀ σ x)) := by
    have h1 : Integrable (fun x ↦ normalDiffusionEigenfn n x₀ σ x *
        (-(n : ℝ) * normalDiffusionDensity x₀ σ x * normalDiffusionEigenfn n x₀ σ x)) := by
      refine ((hint_poly (P ^ 2)).const_mul (-(n : ℝ))).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hP_fun]; simp; ring
    have h2 : Integrable (fun x ↦ deriv (normalDiffusionEigenfn n x₀ σ) x *
        ((1 / 2 : ℝ) * normalDiffusionVolatility σ x ^ 2 *
          normalDiffusionDensity x₀ σ x * deriv (normalDiffusionEigenfn n x₀ σ) x)) :=
      hint_var_dP_sq.congr (ae_of_all _ fun x ↦ by ring)
    exact h2.add h1
  have hflux_right := tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable (b := 0)
    (fun x _ ↦ hode x (by simp)) hint_f.integrableOn hint_f'.integrableOn
  have hflux_left := tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
    (fun x _ ↦ hode x (by simp)) hint_f.integrableOn hint_f'.integrableOn
  have hmul_right := tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable (b := 0)
    (fun x _ ↦ (hdiff1 x).hasDerivAt.mul (hode x (by simp)))
    hint_g.integrableOn hint_g'.integrableOn
  have hmul_left := tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
    (fun x _ ↦ (hdiff1 x).hasDerivAt.mul (hode x (by simp)))
    hint_g.integrableOn hint_g'.integrableOn
  refine ⟨fun x _ ↦ hdiff1 x, hode, hflux_right, hflux_left, hmul_right, hmul_left, ?_, ?_, ?_⟩
  · rw [openInterval_bot_top]
    refine (hint_poly (P ^ 2)).integrableOn.congr_fun (fun x _ ↦ ?_) MeasurableSet.univ
    dsimp only; rw [hP_fun]; simp; ring
  · rw [openInterval_bot_top]
    exact hint_var_dP_sq.integrableOn
  · by_contra hall; push Not at hall
    have hQ₀ : ((hermite n).map (Int.castRingHom ℝ)).Monic :=
      (hermite_monic n).map (Int.castRingHom ℝ)
    refine hQ₀.ne_zero (Polynomial.funext fun y ↦ ?_)
    rw [eval_zero, eval_map]
    have hval := hall (x₀ + σ * y) (by simp)
    rw [normalDiffusionEigenfn_apply, ouHermitePoly_def,
      show (x₀ + σ * y - x₀) / σ = y by field_simp [hσ.ne']; ring, aeval_def] at hval
    exact hval

/-- For every `x₀ : ℝ`, `0 < σ`, and `n : ℕ`, `normalDiffusionEigenfn n x₀ σ` is a generator
eigenpair on `(-∞, ∞)` with eigenvalue $\lambda_n = n$. -/
theorem isGeneratorEigenpair_normalDiffusionEigenfn (n : ℕ) (x₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsGeneratorEigenpair ⊥ ⊤ (normalDiffusionDrift x₀) (normalDiffusionVolatility σ)
      (normalDiffusionDensity x₀ σ) (n : ℝ) (normalDiffusionEigenfn n x₀ σ) := by
  have hrev := isReversibleDiffusionOn_normalDiffusion x₀ hσ
  have hsl := isSturmLiouvilleEigenpair_normalDiffusionEigenfn n x₀ hσ
  obtain ⟨P, _, hP_eq⟩ := exists_poly_normalEigenfn n x₀ σ
  have hd_eq : deriv (normalDiffusionEigenfn n x₀ σ) = fun x ↦ (derivative P).eval x := by
    ext x; rw [funext hP_eq]; exact (P.hasDerivAt x).deriv
  exact isGeneratorEigenpair_of_isSturmLiouvilleEigenpair hrev hsl fun x _ ↦ by
    rw [hd_eq]; exact (derivative P).differentiable x

/-- Counterexample (Table 1, Row 4, Ornstein–Uhlenbeck Process): for the general normal density
$\mathcal{N}(x_0, \sigma^2)$ with `x₀ = 1` and `σ = 2`, the printed Table 1 average variance `1`
disagrees with `σ ^ 2 = 4`, the printed drift `μ(x) = -x` with unit variance `σ_diff^2 / 2 = 1`
fails detailed balance at `x = 0`, and the printed first-mode ODE
$\phi_1''(x) - x\phi_1'(x) + \phi_1(x) = 0$ fails for $\phi_1(x) = H_1((x - x_0)/\sigma) =
(x - 1)/2$ at `x = 0`. -/
theorem normalDiffusion_table1_printed_counterexample :
    let printedAvgVar : ℝ := 1
    let printedDrift : ℝ → ℝ := fun x ↦ -x
    let printedVol : ℝ → ℝ := fun _ ↦ Real.sqrt 2
    printedAvgVar ≠ averageVariance ⊥ ⊤ (normalDiffusionVolatility 2)
        (normalDiffusionDensity 1 2) ∧
      deriv (fun y ↦ (1 / 2 : ℝ) * printedVol y ^ 2 * normalDiffusionDensity 1 2 y) 0 ≠
        printedDrift 0 * normalDiffusionDensity 1 2 0 ∧
      deriv (deriv (normalDiffusionEigenfn 1 1 2)) 0 -
        0 * deriv (normalDiffusionEigenfn 1 1 2) 0 +
        1 * normalDiffusionEigenfn 1 1 2 0 ≠ 0 := by
  have hσ : (0 : ℝ) < 2 := by norm_num
  have havg := averageVariance_normalDiffusion 1 hσ
  have hdb0 : deriv (fun y ↦ (1 / 2 : ℝ) * (Real.sqrt 2) ^ 2 * normalDiffusionDensity 1 2 y) 0 =
      (1 / 4 : ℝ) * normalDiffusionDensity 1 2 0 := by
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 1 (Real.toNNReal ((2 : ℝ) ^ 2)) 0
    have hv_coe : ((Real.toNNReal ((2 : ℝ) ^ 2) : ℝ≥0) : ℝ) = 4 := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    have hfun : (fun y ↦ (1 / 2 : ℝ) * (Real.sqrt 2) ^ 2 * normalDiffusionDensity 1 2 y) =
        ProbabilityTheory.gaussianPDFReal 1 (Real.toNNReal ((2 : ℝ) ^ 2)) := by
      ext y; rw [Real.sq_sqrt zero_le_two, normalDiffusionDensity_apply]; ring
    rw [hfun, hd.deriv, hv_coe, normalDiffusionDensity_apply]
    ring
  have hφ1 : normalDiffusionEigenfn 1 1 2 = fun y : ℝ ↦ (y - 1) / 2 := by
    ext y; simp [normalDiffusionEigenfn_apply, ouHermitePoly_one]
  have hdφ1 : deriv (normalDiffusionEigenfn 1 1 2) = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
    ext y; rw [hφ1]
    have hd : HasDerivAt (fun z : ℝ ↦ (z - 1) / 2) (1 / 2 : ℝ) y := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const 1).div_const 2
    exact hd.deriv
  have hddφ1 : deriv (deriv (normalDiffusionEigenfn 1 1 2)) 0 = 0 := by rw [hdφ1]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [havg]; norm_num
  · rw [hdb0]
    have hpos0 : 0 < normalDiffusionDensity 1 2 0 :=
      ProbabilityTheory.gaussianPDFReal_pos 1 (Real.toNNReal ((2 : ℝ) ^ 2)) 0
        (toNNReal_sq_ne_zero hσ)
    linarith
  · rw [hddφ1, hdφ1, hφ1]; norm_num

end Row4OrnsteinUhlenbeck

end Papers.arxiv_2412_20934
