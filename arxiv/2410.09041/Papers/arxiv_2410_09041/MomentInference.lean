module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Beckman, Heyrim Cho, Linh Huynh,
   "Inferring birth versus death dynamics for ecological interactions in stochastic
   heterogeneous populations", arXiv:2410.09041 (v1), https://arxiv.org/abs/2410.09041v1, DOI:
   https://doi.org/10.1007/s11538-025-01477-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Skellam.Transforms
public import TauCeti.Probability.Moments.SampleMean
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Probability.Moments.Variance

/-!
# Moment-Based Birth-Death Rate Inference

This module formalizes the moment-based birth and death rate inference theory and the
non-parametric grid-binned empirical estimator for stochastic heterogeneous birth-death processes
from Beckman, Cho, and Huynh (*Inferring birth versus death dynamics for ecological interactions
in stochastic heterogeneous populations*, `arXiv:2410.09041v1`, DOI `10.1007/s11538-025-01477-3`).

In a multi-type birth-death process, deterministic mean increments determine only the net growth
rate `λ - μ`, whereas combining the conditional mean `E[ΔN_k | N]` and conditional variance
`Var(ΔN_k | N)` over a short time step `Δt` disambiguates the individual birth rate `λ` and death
rate `μ`.

## Main declarations

* `Papers.arxiv_2410_09041.birthRateFromEV` and `Papers.arxiv_2410_09041.deathRateFromEV`:
  exact algebraic recovery of birth and death rates from `(mean, variance)` and step `dt`.
* `Papers.arxiv_2410_09041.hasLaw_birthSubDeath_skellam`,
  `Papers.arxiv_2410_09041.integral_birthSubDeath_eq`,
  `Papers.arxiv_2410_09041.variance_birthSubDeath_eq`,
  `Papers.arxiv_2410_09041.birthRate_eq_birthRateFromEV`, and
  `Papers.arxiv_2410_09041.deathRate_eq_deathRateFromEV`: Skellam increment law, mean, variance,
  and exact rate inversion for independent Poisson birth and death counts.
* `Papers.arxiv_2410_09041.IsSingleStepAsymptoticLaw`,
  `Papers.arxiv_2410_09041.tendsto_birthRateFromEV_of_isSingleStep`, and
  `Papers.arxiv_2410_09041.tendsto_deathRateFromEV_of_isSingleStep`: small-`dt` asymptotic
  convergence of the mean-variance rate estimators under single-step jump laws.
* `Papers.arxiv_2410_09041.gridCellIndex`, `Papers.arxiv_2410_09041.gridCellMidpoint`,
  `Papers.arxiv_2410_09041.inGridCell`, `Papers.arxiv_2410_09041.IncrementSample`,
  `Papers.arxiv_2410_09041.cellSamples`, `Papers.arxiv_2410_09041.sampleMean`,
  `Papers.arxiv_2410_09041.sampleVarUnbiased`, `Papers.arxiv_2410_09041.sampleVarBiased`,
  `Papers.arxiv_2410_09041.inferredCellBirthRate`, and
  `Papers.arxiv_2410_09041.inferredCellDeathRate`: state-space grid binning and empirical
  moment-based rate estimators.
* `Papers.arxiv_2410_09041.integral_sampleMean_eq`,
  `Papers.arxiv_2410_09041.mse_sampleMean_eq`,
  `Papers.arxiv_2410_09041.integral_sampleVarUnbiased_eq`,
  `Papers.arxiv_2410_09041.integral_inferredBirthRate_eq`, and
  `Papers.arxiv_2410_09041.integral_inferredDeathRate_eq`: unbiasedness of the Bessel-corrected
  empirical birth and death rate estimators and `O(1/m)` mean-square consistency of the sample
  mean across `m ≥ 2` pairwise independent trajectory increments.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics NNReal Topology

namespace Papers.arxiv_2410_09041

/-! ### Exact Rate Inversion from Increment Mean and Variance -/

/-- Estimated birth rate `(variance + mean) / (2 * dt)` from an increment `(mean, variance)` pair
over time step `dt`. -/
def birthRateFromEV (meanVar : ℝ × ℝ) (dt : ℝ) : ℝ :=
  (meanVar.2 + meanVar.1) / (2 * dt)

/-- Estimated death rate `(variance - mean) / (2 * dt)` from an increment `(mean, variance)` pair
over time step `dt`. -/
def deathRateFromEV (meanVar : ℝ × ℝ) (dt : ℝ) : ℝ :=
  (meanVar.2 - meanVar.1) / (2 * dt)

theorem birthRateFromEV_def (meanVar : ℝ × ℝ) (dt : ℝ) :
    birthRateFromEV meanVar dt = (meanVar.2 + meanVar.1) / (2 * dt) :=
  rfl

theorem deathRateFromEV_def (meanVar : ℝ × ℝ) (dt : ℝ) :
    deathRateFromEV meanVar dt = (meanVar.2 - meanVar.1) / (2 * dt) :=
  rfl

@[simp]
theorem birthRateFromEV_zero_dt (meanVar : ℝ × ℝ) :
    birthRateFromEV meanVar 0 = 0 := by
  simp [birthRateFromEV_def]

@[simp]
theorem deathRateFromEV_zero_dt (meanVar : ℝ × ℝ) :
    deathRateFromEV meanVar 0 = 0 := by
  simp [deathRateFromEV_def]

/-- Subtracting the inferred death rate from the inferred birth rate recovers `mean / dt`. -/
@[simp]
theorem birthRateFromEV_sub_deathRateFromEV (meanVar : ℝ × ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    birthRateFromEV meanVar dt - deathRateFromEV meanVar dt = meanVar.1 / dt := by
  rw [birthRateFromEV_def, deathRateFromEV_def]
  field_simp
  ring

/-- Adding the inferred birth and death rates recovers `variance / dt`. -/
@[simp]
theorem birthRateFromEV_add_deathRateFromEV (meanVar : ℝ × ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    birthRateFromEV meanVar dt + deathRateFromEV meanVar dt = meanVar.2 / dt := by
  rw [birthRateFromEV_def, deathRateFromEV_def]
  field_simp
  ring

/-- Exact recovery of the birth rate when the increment mean equals `dt * (rateB - rateD)` and the
increment variance equals `dt * (rateB + rateD)` for `dt ≠ 0`. -/
theorem birthRateFromEV_eq_of_eq {meanVar : ℝ × ℝ} {dt rateB rateD : ℝ} (hdt : dt ≠ 0)
    (hmean : meanVar.1 = dt * (rateB - rateD)) (hvar : meanVar.2 = dt * (rateB + rateD)) :
    birthRateFromEV meanVar dt = rateB := by
  rw [birthRateFromEV_def, hmean, hvar]
  field_simp
  ring

/-- Exact recovery of the death rate when the increment mean equals `dt * (rateB - rateD)` and the
increment variance equals `dt * (rateB + rateD)` for `dt ≠ 0`. -/
theorem deathRateFromEV_eq_of_eq {meanVar : ℝ × ℝ} {dt rateB rateD : ℝ} (hdt : dt ≠ 0)
    (hmean : meanVar.1 = dt * (rateB - rateD)) (hvar : meanVar.2 = dt * (rateB + rateD)) :
    deathRateFromEV meanVar dt = rateD := by
  rw [deathRateFromEV_def, hmean, hvar]
  field_simp
  ring

@[simp]
theorem birthRateFromEV_pair_mul (dt rateB rateD : ℝ) (hdt : dt ≠ 0) :
    birthRateFromEV (dt * (rateB - rateD), dt * (rateB + rateD)) dt = rateB :=
  birthRateFromEV_eq_of_eq hdt rfl rfl

@[simp]
theorem deathRateFromEV_pair_mul (dt rateB rateD : ℝ) (hdt : dt ≠ 0) :
    deathRateFromEV (dt * (rateB - rateD), dt * (rateB + rateD)) dt = rateD :=
  deathRateFromEV_eq_of_eq hdt rfl rfl

/-! ### Poisson and Skellam Increment Moment Identities -/

/-- The signed net change `(B : ℤ) - (D : ℤ)` of independent Poisson birth and death counts with
rates `rateB * dt` and `rateD * dt` follows the Skellam distribution with those parameters. -/
theorem hasLaw_birthSubDeath_skellam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B D : Ω → ℕ} {rateB rateD dt : ℝ≥0} (hBD : IndepFun B D P)
    (hB : HasLaw B (poissonMeasure (rateB * dt)) P)
    (hD : HasLaw D (poissonMeasure (rateD * dt)) P) :
    HasLaw (fun ω ↦ (B ω : ℤ) - (D ω : ℤ))
      (TauCeti.Probability.skellamMeasure (rateB * dt) (rateD * dt)) P :=
  hBD.hasLaw_sub_skellamMeasure hB hD

/-- The expected net population increment of independent Poisson birth and death counts is
`dt * (rateB - rateD)`. -/
theorem integral_birthSubDeath_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B D : Ω → ℕ} {rateB rateD dt : ℝ≥0} (hBD : IndepFun B D P)
    (hB : HasLaw B (poissonMeasure (rateB * dt)) P)
    (hD : HasLaw D (poissonMeasure (rateD * dt)) P) :
    ∫ ω, ((B ω : ℝ) - (D ω : ℝ)) ∂P = (dt : ℝ) * ((rateB : ℝ) - rateD) := by
  have hlaw := hasLaw_birthSubDeath_skellam hBD hB hD
  have hint := TauCeti.Probability.integral_intCast_skellamMeasure (rateB * dt) (rateD * dt)
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)] at hint
  simp only [Int.cast_sub, Int.cast_natCast, NNReal.coe_mul] at hint
  rw [hint]
  ring

/-- The variance of the net population increment of independent Poisson birth and death counts is
`dt * (rateB + rateD)`. -/
theorem variance_birthSubDeath_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B D : Ω → ℕ} {rateB rateD dt : ℝ≥0} (hBD : IndepFun B D P)
    (hB : HasLaw B (poissonMeasure (rateB * dt)) P)
    (hD : HasLaw D (poissonMeasure (rateD * dt)) P) :
    variance (fun ω ↦ (B ω : ℝ) - (D ω : ℝ)) P = (dt : ℝ) * ((rateB : ℝ) + rateD) := by
  have hlaw := hasLaw_birthSubDeath_skellam hBD hB hD
  have hcomp : (fun ω ↦ (B ω : ℝ) - (D ω : ℝ)) =
      (Int.cast : ℤ → ℝ) ∘ (fun ω ↦ (B ω : ℤ) - (D ω : ℤ)) := by
    ext ω
    simp
  rw [hcomp, ← variance_map (by fun_prop) hlaw.aemeasurable, hlaw.map_eq,
    TauCeti.Probability.variance_intCast_skellamMeasure]
  push_cast
  ring

/-- Exact recovery of the birth rate `rateB` from the mean and variance of independent Poisson
birth and death counts over positive step `dt`. -/
theorem birthRate_eq_birthRateFromEV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B D : Ω → ℕ} {rateB rateD dt : ℝ≥0} (hdt : 0 < dt) (hBD : IndepFun B D P)
    (hB : HasLaw B (poissonMeasure (rateB * dt)) P)
    (hD : HasLaw D (poissonMeasure (rateD * dt)) P) :
    birthRateFromEV
      (∫ ω, ((B ω : ℝ) - (D ω : ℝ)) ∂P,
        variance (fun ω ↦ (B ω : ℝ) - (D ω : ℝ)) P) dt = rateB := by
  rw [integral_birthSubDeath_eq hBD hB hD, variance_birthSubDeath_eq hBD hB hD]
  exact birthRateFromEV_eq_of_eq (NNReal.coe_ne_zero.mpr hdt.ne') rfl rfl

/-- Exact recovery of the death rate `rateD` from the mean and variance of independent Poisson
birth and death counts over positive step `dt`. -/
theorem deathRate_eq_deathRateFromEV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B D : Ω → ℕ} {rateB rateD dt : ℝ≥0} (hdt : 0 < dt) (hBD : IndepFun B D P)
    (hB : HasLaw B (poissonMeasure (rateB * dt)) P)
    (hD : HasLaw D (poissonMeasure (rateD * dt)) P) :
    deathRateFromEV
      (∫ ω, ((B ω : ℝ) - (D ω : ℝ)) ∂P,
        variance (fun ω ↦ (B ω : ℝ) - (D ω : ℝ)) P) dt = rateD := by
  rw [integral_birthSubDeath_eq hBD hB hD, variance_birthSubDeath_eq hBD hB hD]
  exact deathRateFromEV_eq_of_eq (NNReal.coe_ne_zero.mpr hdt.ne') rfl rfl

/-! ### Small-Step Asymptotic Birth-Death Rate Recovery -/

/-- A family of integer-valued increment laws `ν dt` satisfies the single-step birth-death
asymptotics with birth rate `rateB` and death rate `rateD` as `dt → 0⁺` when, eventually on
`𝓝[>] 0`, `ν dt` is a probability measure with finite second moment, unit upward and downward jumps
occur with probabilities `rateB * dt + o(dt)` and `rateD * dt + o(dt)`, and higher-order jumps
have second moment `o(dt)`. -/
def IsSingleStepAsymptoticLaw (ν : ℝ → Measure ℤ) (rateB rateD : ℝ) : Prop :=
  (∀ᶠ dt in 𝓝[>] (0 : ℝ), IsProbabilityMeasure (ν dt)) ∧
  (∀ᶠ dt in 𝓝[>] (0 : ℝ), Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) (ν dt)) ∧
  ((fun dt : ℝ ↦ (ν dt).real {1} - rateB * dt) =o[𝓝[>] 0] id) ∧
  ((fun dt : ℝ ↦ (ν dt).real {-1} - rateD * dt) =o[𝓝[>] 0] id) ∧
  ((fun dt : ℝ ↦
    ∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) ∂ν dt) =o[𝓝[>] 0] id)

private lemma norm_intCast_le_sq (z : ℤ) : ‖(z : ℝ)‖ ≤ (z : ℝ) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    rw [Real.norm_eq_abs, ← sq_abs (z : ℝ)]
    nlinarith [abs_nonneg (z : ℝ)]

private lemma tendsto_div_of_sub_mul_isLittleO {F : ℝ → ℝ} {L : ℝ}
    (hF : (fun dt ↦ F dt - L * dt) =o[𝓝[>] 0] id) :
    Tendsto (fun dt ↦ F dt / dt) (𝓝[>] 0) (𝓝 L) := by
  have hdiv : Tendsto (fun dt ↦ (F dt - L * dt) / dt) (𝓝[>] 0) (𝓝 0) :=
    hF.tendsto_div_nhds_zero
  have hcongr : (fun dt ↦ (F dt - L * dt) / dt) =ᶠ[𝓝[>] 0] (fun dt ↦ F dt / dt - L) := by
    filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
    field_simp
  simpa using (hdiv.congr' hcongr).add_const L

private lemma integrable_intCast_of_integrable_sq {μ : Measure ℤ}
    (hsq : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) μ) :
    Integrable (fun z : ℤ ↦ (z : ℝ)) μ :=
  hsq.mono' (by fun_prop) (.of_forall norm_intCast_le_sq)

private lemma intCast_split (z : ℤ) :
    (z : ℝ) = (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z -
      Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z) +
      (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  · rcases eq_or_ne z 1 with rfl | h1'
    · simp
    · rcases eq_or_ne z (-1) with rfl | hm1' <;> simp [*]

private lemma intCast_sq_split (z : ℤ) :
    (z : ℝ) ^ 2 = (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z +
      Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z) +
      (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  · rcases eq_or_ne z 1 with rfl | h1'
    · simp
    · rcases eq_or_ne z (-1) with rfl | hm1' <;> simp [*]

private lemma integrable_rem_intCast {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hz : Integrable (fun z : ℤ ↦ (z : ℝ)) μ) :
    Integrable (fun z : ℤ ↦ if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) μ := by
  have h1 : Integrable (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)
  have hm1 : Integrable (Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (-1))
  have hrew : (fun z : ℤ ↦ if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) =
      fun z : ℤ ↦ (z : ℝ) - Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z +
        Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z := by
    ext z
    linarith [intCast_split z]
  rw [hrew]
  exact (hz.sub h1).add hm1

private lemma integrable_rem_sq {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hsq : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) μ) :
    Integrable (fun z : ℤ ↦ if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) μ := by
  have h1 : Integrable (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)
  have hm1 : Integrable (Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (-1))
  have hrew : (fun z : ℤ ↦ if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) =
      fun z : ℤ ↦ (z : ℝ) ^ 2 - Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z -
        Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z := by
    ext z
    linarith [intCast_sq_split z]
  rw [hrew]
  exact (hsq.sub h1).sub hm1

private lemma integral_intCast_eq_decomp {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hsq : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) μ) :
    ∫ z : ℤ, (z : ℝ) ∂μ = μ.real {1} - μ.real {-1} +
      ∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) ∂μ := by
  have h1 : Integrable (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)
  have hm1 : Integrable (Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (-1))
  have h1m1 : Integrable (fun z : ℤ ↦ Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z -
      Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z) μ := h1.sub hm1
  have hrem := integrable_rem_intCast (integrable_intCast_of_integrable_sq hsq)
  have hsplit : (fun z : ℤ ↦ (z : ℝ)) =
      fun z : ℤ ↦ (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z -
        Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z) +
        (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) :=
    funext intCast_split
  rw [hsplit, integral_add h1m1 hrem, integral_sub h1 hm1,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton 1),
    integral_indicator_const (1 : ℝ) (measurableSet_singleton (-1))]
  simp [measureReal_def]

private lemma integral_intCast_sq_eq_decomp {μ : Measure ℤ} [IsFiniteMeasure μ]
    (hsq : Integrable (fun z : ℤ ↦ (z : ℝ) ^ 2) μ) :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂μ = μ.real {1} + μ.real {-1} +
      ∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) ∂μ := by
  have h1 : Integrable (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)
  have hm1 : Integrable (Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (-1))
  have h1m1 : Integrable (fun z : ℤ ↦ Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z +
      Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z) μ := h1.add hm1
  have hrem := integrable_rem_sq hsq
  have hsplit : (fun z : ℤ ↦ (z : ℝ) ^ 2) =
      fun z : ℤ ↦ (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z +
        Set.indicator ({-1} : Set ℤ) (fun _ ↦ (1 : ℝ)) z) +
        (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) :=
    funext intCast_sq_split
  rw [hsplit, integral_add h1m1 hrem, integral_add h1 hm1,
    integral_indicator_const (1 : ℝ) (measurableSet_singleton 1),
    integral_indicator_const (1 : ℝ) (measurableSet_singleton (-1))]
  simp [measureReal_def]

/-- Under a single-step birth-death asymptotic law, the scaled first moment `(∫ z, z dν(dt)) / dt`
converges to `rateB - rateD` as `dt → 0⁺`. -/
theorem tendsto_integral_div_dt_of_isSingleStep {ν : ℝ → Measure ℤ} {rateB rateD : ℝ}
    (hν : IsSingleStepAsymptoticLaw ν rateB rateD) :
    Tendsto (fun dt ↦ (∫ z : ℤ, (z : ℝ) ∂ν dt) / dt) (𝓝[>] 0) (𝓝 (rateB - rateD)) := by
  rcases hν with ⟨hprob, hsq, hB, hD, hhi⟩
  have hdom : (fun dt : ℝ ↦
      ∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) ∂ν dt) =O[𝓝[>] 0]
      (fun dt : ℝ ↦
        ∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) ∂ν dt) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hprob, hsq] with dt hprob_dt hsq_dt
    have hf1 := integrable_rem_intCast (integrable_intCast_of_integrable_sq hsq_dt)
    have hf2 := integrable_rem_sq hsq_dt
    rw [one_mul]
    calc ‖∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)) ∂ν dt‖
        ≤ ∫ z : ℤ, ‖if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ)‖ ∂ν dt :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) ∂ν dt := by
          refine integral_mono hf1.norm hf2 fun z ↦ ?_
          split_ifs
          · simp
          · exact norm_intCast_le_sq z
      _ ≤ ‖∫ z : ℤ, (if z = 0 ∨ z = 1 ∨ z = -1 then (0 : ℝ) else (z : ℝ) ^ 2) ∂ν dt‖ :=
          Real.le_norm_self _
  have hrem1 := hdom.trans_isLittleO hhi
  refine tendsto_div_of_sub_mul_isLittleO ?_
  have hcomb := (hB.sub hD).add hrem1
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [hprob, hsq] with dt hprob_dt hsq_dt
  rw [integral_intCast_eq_decomp hsq_dt]
  ring

/-- Under a single-step birth-death asymptotic law, the scaled second moment
`(∫ z, z ^ 2 dν(dt)) / dt` converges to `rateB + rateD` as `dt → 0⁺`. -/
theorem tendsto_integral_sq_div_dt_of_isSingleStep {ν : ℝ → Measure ℤ} {rateB rateD : ℝ}
    (hν : IsSingleStepAsymptoticLaw ν rateB rateD) :
    Tendsto (fun dt ↦ (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν dt) / dt) (𝓝[>] 0) (𝓝 (rateB + rateD)) := by
  rcases hν with ⟨hprob, hsq, hB, hD, hhi⟩
  refine tendsto_div_of_sub_mul_isLittleO ?_
  have hcomb := (hB.add hD).add hhi
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [hprob, hsq] with dt hprob_dt hsq_dt
  rw [integral_intCast_sq_eq_decomp hsq_dt]
  ring

/-- Under a single-step birth-death asymptotic law, the scaled variance `Var(z; ν(dt)) / dt`
converges to `rateB + rateD` as `dt → 0⁺`. -/
theorem tendsto_variance_div_dt_of_isSingleStep {ν : ℝ → Measure ℤ} {rateB rateD : ℝ}
    (hν : IsSingleStepAsymptoticLaw ν rateB rateD) :
    Tendsto (fun dt ↦ variance (Int.cast : ℤ → ℝ) (ν dt) / dt)
      (𝓝[>] 0) (𝓝 (rateB + rateD)) := by
  have hm := tendsto_integral_div_dt_of_isSingleStep hν
  have hm2 := tendsto_integral_sq_div_dt_of_isSingleStep hν
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hcorr : Tendsto (fun dt : ℝ ↦ dt * ((∫ z : ℤ, (z : ℝ) ∂ν dt) / dt) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul (hm.pow 2)
  have hdiff : Tendsto
      (fun dt : ℝ ↦ (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν dt) / dt -
        dt * ((∫ z : ℤ, (z : ℝ) ∂ν dt) / dt) ^ 2)
      (𝓝[>] 0) (𝓝 (rateB + rateD)) := by
    simpa using hm2.sub hcorr
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hν.1, hν.2.1] with dt (hdt : 0 < dt) hprob_dt hsq_dt
  have hmem : MemLp (Int.cast : ℤ → ℝ) 2 (ν dt) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hsq_dt
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  field_simp

/-- Under a single-step birth-death asymptotic law, the moment-inferred birth rate converges to
`rateB` as `dt → 0⁺`. -/
theorem tendsto_birthRateFromEV_of_isSingleStep {ν : ℝ → Measure ℤ} {rateB rateD : ℝ}
    (hν : IsSingleStepAsymptoticLaw ν rateB rateD) :
    Tendsto
      (fun dt ↦ birthRateFromEV
        (∫ z : ℤ, (z : ℝ) ∂ν dt, variance (Int.cast : ℤ → ℝ) (ν dt)) dt)
      (𝓝[>] 0) (𝓝 rateB) := by
  have hm := tendsto_integral_div_dt_of_isSingleStep hν
  have hv := tendsto_variance_div_dt_of_isSingleStep hν
  have havg : Tendsto
      (fun dt ↦ (variance (Int.cast : ℤ → ℝ) (ν dt) / dt +
        (∫ z : ℤ, (z : ℝ) ∂ν dt) / dt) / 2)
      (𝓝[>] 0) (𝓝 rateB) := by
    have hlim : ((rateB + rateD) + (rateB - rateD)) / 2 = rateB := by ring
    simpa [hlim] using (hv.add hm).div_const 2
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  rw [birthRateFromEV_def]
  field_simp

/-- Under a single-step birth-death asymptotic law, the moment-inferred death rate converges to
`rateD` as `dt → 0⁺`. -/
theorem tendsto_deathRateFromEV_of_isSingleStep {ν : ℝ → Measure ℤ} {rateB rateD : ℝ}
    (hν : IsSingleStepAsymptoticLaw ν rateB rateD) :
    Tendsto
      (fun dt ↦ deathRateFromEV
        (∫ z : ℤ, (z : ℝ) ∂ν dt, variance (Int.cast : ℤ → ℝ) (ν dt)) dt)
      (𝓝[>] 0) (𝓝 rateD) := by
  have hm := tendsto_integral_div_dt_of_isSingleStep hν
  have hv := tendsto_variance_div_dt_of_isSingleStep hν
  have havg : Tendsto
      (fun dt ↦ (variance (Int.cast : ℤ → ℝ) (ν dt) / dt -
        (∫ z : ℤ, (z : ℝ) ∂ν dt) / dt) / 2)
      (𝓝[>] 0) (𝓝 rateD) := by
    have hlim : ((rateB + rateD) - (rateB - rateD)) / 2 = rateD := by ring
    simpa [hlim] using (hv.sub hm).div_const 2
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dt (hdt : 0 < dt)
  rw [deathRateFromEV_def]
  field_simp

/-! ### Non-Parametric Grid-Binned Empirical Rate Estimators -/

/-- Grid cell multi-index `⌊x_k / dx⌋` assigned to a state vector `x : Fin n → ℝ` on a uniform
grid of spacing `dx`. -/
def gridCellIndex {n : ℕ} (dx : ℝ) (x : Fin n → ℝ) : Fin n → ℕ :=
  fun k ↦ Nat.floor (x k / dx)

theorem gridCellIndex_def {n : ℕ} (dx : ℝ) (x : Fin n → ℝ) :
    gridCellIndex dx x = fun k ↦ Nat.floor (x k / dx) :=
  rfl

@[simp]
theorem gridCellIndex_apply {n : ℕ} (dx : ℝ) (x : Fin n → ℝ) (k : Fin n) :
    gridCellIndex dx x k = Nat.floor (x k / dx) :=
  rfl

/-- Midpoint `(idx_k + 1 / 2) * dx` of the grid cell indexed by `idx : Fin n → ℕ` with uniform
grid spacing `dx`. -/
def gridCellMidpoint {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ) : Fin n → ℝ :=
  fun k ↦ ((idx k : ℝ) + 1 / 2) * dx

theorem gridCellMidpoint_def {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ) :
    gridCellMidpoint dx idx = fun k ↦ ((idx k : ℝ) + 1 / 2) * dx :=
  rfl

@[simp]
theorem gridCellMidpoint_apply {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ) (k : Fin n) :
    gridCellMidpoint dx idx k = ((idx k : ℝ) + 1 / 2) * dx :=
  rfl

/-- Membership predicate `idx_k * dx ≤ x_k < (idx_k + 1) * dx` for all coordinates `k`, stating
that `x` lies in the half-open grid block indexed by `idx`. -/
def inGridCell {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ k, (idx k : ℝ) * dx ≤ x k ∧ x k < ((idx k : ℝ) + 1) * dx

theorem inGridCell_def {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ) (x : Fin n → ℝ) :
    inGridCell dx idx x ↔ ∀ k, (idx k : ℝ) * dx ≤ x k ∧ x k < ((idx k : ℝ) + 1) * dx :=
  Iff.rfl

/-- On the nonnegative orthant with positive grid spacing `dx > 0`, a state vector `x` belongs to
grid cell `idx` if and only if `gridCellIndex dx x = idx`. -/
theorem inGridCell_iff_eq_gridCellIndex {n : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {idx : Fin n → ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) :
    inGridCell dx idx x ↔ gridCellIndex dx x = idx := by
  rw [inGridCell_def, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [gridCellIndex_apply, Nat.floor_eq_iff (div_nonneg (hx k) hdx.le),
    le_div_iff₀ hdx, div_lt_iff₀ hdx]

/-- For positive grid spacing `dx > 0`, the midpoint of cell `idx` lies strictly inside cell
`idx`. -/
theorem gridCellMidpoint_mem_inGridCell {n : ℕ} {dx : ℝ} (hdx : 0 < dx)
    (idx : Fin n → ℕ) :
    inGridCell dx idx (gridCellMidpoint dx idx) := by
  intro k
  rw [gridCellMidpoint_apply]
  constructor <;> nlinarith

/-- For positive grid spacing `dx > 0`, the grid cells partition the state space uniquely: any
point lying in both `idx₁` and `idx₂` satisfies `idx₁ = idx₂`. -/
theorem inGridCell_unique {n : ℕ} {dx : ℝ} (hdx : 0 < dx)
    {idx₁ idx₂ : Fin n → ℕ} {x : Fin n → ℝ}
    (h1 : inGridCell dx idx₁ x) (h2 : inGridCell dx idx₂ x) :
    idx₁ = idx₂ := by
  ext k
  have h12 : (idx₁ k : ℝ) * dx < ((idx₂ k : ℝ) + 1) * dx := (h1 k).1.trans_lt (h2 k).2
  have h21 : (idx₂ k : ℝ) * dx < ((idx₁ k : ℝ) + 1) * dx := (h2 k).1.trans_lt (h1 k).2
  have hlt1 : idx₁ k < idx₂ k + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hdx).mp h12
  have hlt2 : idx₂ k < idx₁ k + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hdx).mp h21
  omega

/-- An observed state-increment pair `(pos, inc)` in `ℝⁿ`, recording a state vector `pos` at time
`t` and the corresponding increment `inc = N(t + dt) - N(t)` over step `dt`. -/
@[ext]
structure IncrementSample (n : ℕ) where
  /-- Base population state vector $\boldsymbol{N}(t) \in \mathbb{R}^n$. -/
  pos : Fin n → ℝ
  /-- Observed increment vector $\boldsymbol{N}(t + \Delta t) - \boldsymbol{N}(t)$. -/
  inc : Fin n → ℝ

/-- Subset of increment samples whose base position `s.pos` maps to grid cell `idx`. -/
def cellSamples {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ)
    (samples : Finset (IncrementSample n)) : Finset (IncrementSample n) :=
  samples.filter fun s ↦ gridCellIndex dx s.pos = idx

theorem cellSamples_def {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ)
    (samples : Finset (IncrementSample n)) :
    cellSamples dx idx samples = samples.filter fun s ↦ gridCellIndex dx s.pos = idx :=
  rfl

@[simp]
theorem mem_cellSamples {n : ℕ} (dx : ℝ) (idx : Fin n → ℕ)
    (samples : Finset (IncrementSample n)) (s : IncrementSample n) :
    s ∈ cellSamples dx idx samples ↔ s ∈ samples ∧ gridCellIndex dx s.pos = idx := by
  simp [cellSamples_def]

/-- Empirical sample mean `(∑ i ∈ s, f i) / s.card` over a finite sample set `s`. -/
def sampleMean {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / s.card

theorem sampleMean_def {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    sampleMean s f = (∑ i ∈ s, f i) / s.card :=
  rfl

/-- Bessel-corrected (unbiased) empirical sample variance
`(∑ i ∈ s, (f i - sampleMean s f) ^ 2) / (s.card - 1)`. -/
def sampleVarUnbiased {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (f i - sampleMean s f) ^ 2) / ((s.card : ℝ) - 1)

theorem sampleVarUnbiased_def {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    sampleVarUnbiased s f = (∑ i ∈ s, (f i - sampleMean s f) ^ 2) / ((s.card : ℝ) - 1) :=
  rfl

/-- Uncorrected (biased) empirical sample variance
`(∑ i ∈ s, (f i - sampleMean s f) ^ 2) / s.card`. -/
def sampleVarBiased {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (f i - sampleMean s f) ^ 2) / s.card

theorem sampleVarBiased_def {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    sampleVarBiased s f = (∑ i ∈ s, (f i - sampleMean s f) ^ 2) / s.card :=
  rfl

/-- Non-parametric grid-binned birth rate estimate for subtype `k` in cell `idx`: returns `0` when
fewer than `minCount` samples fall in cell `idx`, and otherwise applies `birthRateFromEV` to the
empirical mean and Bessel-corrected variance of the `k`-th increment coordinate in that cell. -/
def inferredCellBirthRate {n : ℕ} (dx dt : ℝ) (minCount : ℕ)
    (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n) : ℝ :=
  let cell := cellSamples dx idx samples
  if cell.card < minCount then 0
  else birthRateFromEV
    (sampleMean cell (fun s ↦ s.inc k), sampleVarUnbiased cell (fun s ↦ s.inc k)) dt

theorem inferredCellBirthRate_def {n : ℕ} (dx dt : ℝ) (minCount : ℕ)
    (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n) :
    inferredCellBirthRate dx dt minCount samples idx k =
      let cell := cellSamples dx idx samples
      if cell.card < minCount then 0
      else birthRateFromEV
        (sampleMean cell (fun s ↦ s.inc k), sampleVarUnbiased cell (fun s ↦ s.inc k)) dt :=
  rfl

/-- Non-parametric grid-binned death rate estimate for subtype `k` in cell `idx`: returns `0` when
fewer than `minCount` samples fall in cell `idx`, and otherwise applies `deathRateFromEV` to the
empirical mean and Bessel-corrected variance of the `k`-th increment coordinate in that cell. -/
def inferredCellDeathRate {n : ℕ} (dx dt : ℝ) (minCount : ℕ)
    (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n) : ℝ :=
  let cell := cellSamples dx idx samples
  if cell.card < minCount then 0
  else deathRateFromEV
    (sampleMean cell (fun s ↦ s.inc k), sampleVarUnbiased cell (fun s ↦ s.inc k)) dt

theorem inferredCellDeathRate_def {n : ℕ} (dx dt : ℝ) (minCount : ℕ)
    (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n) :
    inferredCellDeathRate dx dt minCount samples idx k =
      let cell := cellSamples dx idx samples
      if cell.card < minCount then 0
      else deathRateFromEV
        (sampleMean cell (fun s ↦ s.inc k), sampleVarUnbiased cell (fun s ↦ s.inc k)) dt :=
  rfl

/-- Net growth rate conservation for the grid-binned estimator: on any cell meeting the minimum
count threshold `minCount ≤ cell.card` with `dt ≠ 0`, the difference of inferred birth and death
rates equals the cell sample mean divided by `dt`. -/
theorem inferredCellBirthRate_sub_deathRate {n : ℕ} (dx dt : ℝ) (minCount : ℕ)
    (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n)
    (hcount : minCount ≤ (cellSamples dx idx samples).card) (hdt : dt ≠ 0) :
    inferredCellBirthRate dx dt minCount samples idx k -
        inferredCellDeathRate dx dt minCount samples idx k =
      sampleMean (cellSamples dx idx samples) (fun s ↦ s.inc k) / dt := by
  have hnot : ¬ (cellSamples dx idx samples).card < minCount := not_lt.mpr hcount
  rw [inferredCellBirthRate_def, inferredCellDeathRate_def]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_right hnot]
  exact birthRateFromEV_sub_deathRateFromEV _ hdt

/-- Total transition rate conservation for the grid-binned estimator: on any cell meeting the
minimum count threshold `minCount ≤ cell.card` with `dt ≠ 0`, the sum of inferred birth and death
rates equals the Bessel-corrected cell sample variance divided by `dt`. -/
theorem inferredCellBirthRate_add_deathRate {n : ℕ} (dx dt : ℝ) (minCount : ℕ)
    (samples : Finset (IncrementSample n)) (idx : Fin n → ℕ) (k : Fin n)
    (hcount : minCount ≤ (cellSamples dx idx samples).card) (hdt : dt ≠ 0) :
    inferredCellBirthRate dx dt minCount samples idx k +
        inferredCellDeathRate dx dt minCount samples idx k =
      sampleVarUnbiased (cellSamples dx idx samples) (fun s ↦ s.inc k) / dt := by
  have hnot : ¬ (cellSamples dx idx samples).card < minCount := not_lt.mpr hcount
  rw [inferredCellBirthRate_def, inferredCellDeathRate_def]
  dsimp only
  rw [ite_eq_right hnot, ite_eq_right hnot]
  exact birthRateFromEV_add_deathRateFromEV _ hdt

/-! ### Unbiasedness and Mean-Square Consistency of Empirical Rate Estimators -/

private lemma sampleMean_eq_finiteMean {m : ℕ} (f : Fin m → ℝ) :
    sampleMean Finset.univ f = TauCeti.finiteMean ℝ f := by
  rw [sampleMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, div_eq_inv_mul]

private lemma sum_sub_sampleMean_sq {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) (μ : ℝ) :
    ∑ i : Fin m, (y i - sampleMean Finset.univ y) ^ 2 =
      ∑ i : Fin m, (y i - μ) ^ 2 - (m : ℝ) * (sampleMean Finset.univ y - μ) ^ 2 := by
  set yb := sampleMean Finset.univ y
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_y : ∑ i : Fin m, y i = (m : ℝ) * yb := by
    dsimp [yb]
    rw [sampleMean_def, Finset.card_univ, Fintype.card_fin]
    field_simp
  have hsum_dev : ∑ i : Fin m, (y i - yb) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_self]
  have hexp : ∑ i : Fin m, (y i - μ) ^ 2 =
      ∑ i : Fin m, (y i - yb) ^ 2 + 2 * (yb - μ) * (∑ i : Fin m, (y i - yb)) +
        (m : ℝ) * (yb - μ) ^ 2 := by
    have hpt : ∀ i : Fin m,
        (y i - μ) ^ 2 = (y i - yb) ^ 2 + 2 * (yb - μ) * (y i - yb) + (yb - μ) ^ 2 := by
      intro i
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_dev, mul_zero, add_zero] at hexp
  linarith

private lemma memLp_sampleMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y : Fin m → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) :
    MemLp (fun ω ↦ sampleMean Finset.univ (fun i ↦ Y i ω)) 2 P := by
  have hrew : (fun ω ↦ sampleMean Finset.univ (fun i ↦ Y i ω)) =
      fun ω ↦ ∑ i : Fin m, (m : ℝ)⁻¹ * Y i ω := by
    ext ω
    rw [sampleMean_def, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul, Finset.mul_sum]
  rw [hrew]
  have h := memLp_finsetSum' (Finset.univ : Finset (Fin m))
    (fun i _ ↦ (hY i).const_mul (m : ℝ)⁻¹)
  convert h using 1
  ext ω
  simp only [Finset.sum_apply]

private lemma integrable_sum_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y : Fin m → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) (μ : ℝ) :
    Integrable (fun ω ↦ ∑ i : Fin m, (Y i ω - μ) ^ 2) P := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hsub : MemLp (fun ω ↦ Y i ω - μ) 2 P := (hY i).sub (memLp_const μ)
  exact (memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).1 hsub

private lemma integrable_sampleMean_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Y : Fin m → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) (μ : ℝ) :
    Integrable (fun ω ↦ (sampleMean Finset.univ (fun i ↦ Y i ω) - μ) ^ 2) P := by
  have hsub : MemLp (fun ω ↦ sampleMean Finset.univ (fun i ↦ Y i ω) - μ) 2 P :=
    (memLp_sampleMean hY).sub (memLp_const μ)
  exact (memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).1 hsub

private lemma integrable_sampleVarUnbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {Y : Fin m → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 P) (μ : ℝ) :
    Integrable (fun ω ↦ sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) P := by
  have hrew : (fun ω ↦ sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) =
      fun ω ↦ ((∑ i : Fin m, (Y i ω - μ) ^ 2) -
        (m : ℝ) * (sampleMean Finset.univ (fun i ↦ Y i ω) - μ) ^ 2) / ((m : ℝ) - 1) := by
    ext ω
    rw [sampleVarUnbiased_def, Finset.card_univ, Fintype.card_fin,
      sum_sub_sampleMean_sq hm (fun i ↦ Y i ω) μ]
  rw [hrew]
  exact ((integrable_sum_sub_sq hY μ).sub
    ((integrable_sampleMean_sub_sq hY μ).const_mul (m : ℝ))).div_const ((m : ℝ) - 1)

/-- Unbiasedness of the empirical sample mean across `m ≥ 2` pairwise independent increment
samples with common mean `dt * (rateB - rateD)`. -/
theorem integral_sampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {dt rateB rateD : ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = dt * (rateB - rateD)) :
    ∫ ω, sampleMean Finset.univ (fun i ↦ Y i ω) ∂P = dt * (rateB - rateD) := by
  have hm_pos : 0 < m := by omega
  have hint : ∀ i, Integrable (Y i) P := fun i ↦ (hY i).integrable one_le_two
  simp only [sampleMean_def, Finset.card_univ, Fintype.card_fin]
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp

/-- `O(1/m)` mean-square consistency of the empirical sample mean across `m ≥ 2` pairwise
independent square-integrable increment samples with common mean `dt * (rateB - rateD)` and
common variance `dt * (rateB + rateD)`. -/
theorem mse_sampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {dt rateB rateD : ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = dt * (rateB - rateD))
    (hvar : ∀ i, variance (Y i) P = dt * (rateB + rateD))
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∫ ω, (sampleMean Finset.univ (fun i ↦ Y i ω) - dt * (rateB - rateD)) ^ 2 ∂P =
      (dt * (rateB + rateD)) / m := by
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  simp_rw [sampleMean_eq_finiteMean]
  rw [TauCeti.integral_finiteMean_sub_sq hY hmean hindep]
  have hterm : ∀ i : Fin m,
      ∫ ω, (Y i ω - dt * (rateB - rateD)) ^ 2 ∂P = dt * (rateB + rateD) := by
    intro i
    rw [← hmean i, ← variance_eq_integral (hY i).aemeasurable, hvar i]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  field_simp

/-- Exact unbiasedness of the Bessel-corrected empirical sample variance across `m ≥ 2` pairwise
independent square-integrable increment samples. -/
theorem integral_sampleVarUnbiased_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {dt rateB rateD : ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = dt * (rateB - rateD))
    (hvar : ∀ i, variance (Y i) P = dt * (rateB + rateD))
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∫ ω, sampleVarUnbiased Finset.univ (fun i ↦ Y i ω) ∂P = dt * (rateB + rateD) := by
  have hm_pos : 0 < m := by omega
  set μ := dt * (rateB - rateD)
  set σ2 := dt * (rateB + rateD)
  have hrew : (fun ω ↦ sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) =
      fun ω ↦ ((∑ i : Fin m, (Y i ω - μ) ^ 2) -
        (m : ℝ) * (sampleMean Finset.univ (fun i ↦ Y i ω) - μ) ^ 2) / ((m : ℝ) - 1) := by
    ext ω
    rw [sampleVarUnbiased_def, Finset.card_univ, Fintype.card_fin,
      sum_sub_sampleMean_sq hm_pos (fun i ↦ Y i ω) μ]
  have hint_sq : ∀ i : Fin m, Integrable (fun ω ↦ (Y i ω - μ) ^ 2) P := fun i ↦
    (memLp_two_iff_integrable_sq ((hY i).sub (memLp_const μ)).aestronglyMeasurable).1
      ((hY i).sub (memLp_const μ))
  have hint_sum := integrable_sum_sub_sq hY μ
  have hint_mean_sq := integrable_sampleMean_sub_sq hY μ
  rw [hrew, integral_div, integral_sub hint_sum (hint_mean_sq.const_mul (m : ℝ)),
    integral_finsetSum Finset.univ fun i _ ↦ hint_sq i, integral_const_mul,
    mse_sampleMean_eq hm hY hmean hvar hindep]
  have hterm : ∀ i : Fin m, ∫ ω, (Y i ω - μ) ^ 2 ∂P = σ2 := by
    intro i
    have hmi : ∫ ω, Y i ω ∂P = μ := hmean i
    have hvi : variance (Y i) P = σ2 := hvar i
    rw [← hmi, ← variance_eq_integral (hY i).aemeasurable, hvi]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp
  ring

/-- Expected value of the uncorrected (biased) empirical sample variance across `m ≥ 2` pairwise
independent samples, exhibiting the exact `(m - 1) / m` downward bias factor. -/
theorem integral_sampleVarBiased_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {dt rateB rateD : ℝ} (hY : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = dt * (rateB - rateD))
    (hvar : ∀ i, variance (Y i) P = dt * (rateB + rateD))
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∫ ω, sampleVarBiased Finset.univ (fun i ↦ Y i ω) ∂P =
      ((m : ℝ) - 1) / m * (dt * (rateB + rateD)) := by
  have hm_pos : 0 < m := by omega
  have hrew : (fun ω ↦ sampleVarBiased Finset.univ (fun i ↦ Y i ω)) =
      fun ω ↦ (((m : ℝ) - 1) / m) * sampleVarUnbiased Finset.univ (fun i ↦ Y i ω) := by
    ext ω
    rw [sampleVarBiased_def, sampleVarUnbiased_def, Finset.card_univ, Fintype.card_fin]
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    field_simp
  rw [hrew, integral_const_mul, integral_sampleVarUnbiased_eq hm hY hmean hvar hindep]

/-- Exact unbiasedness of the empirical birth rate estimator across `m ≥ 2` pairwise independent
square-integrable increment samples with positive step `dt > 0`. -/
theorem integral_inferredBirthRate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {dt rateB rateD : ℝ} (hdt : 0 < dt) (hY : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = dt * (rateB - rateD))
    (hvar : ∀ i, variance (Y i) P = dt * (rateB + rateD))
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∫ ω, birthRateFromEV
      (sampleMean Finset.univ (fun i ↦ Y i ω),
        sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) dt ∂P = rateB := by
  have hm_pos : 0 < m := by omega
  have hM_int : Integrable (fun ω ↦ sampleMean Finset.univ (fun i ↦ Y i ω)) P :=
    (memLp_sampleMean hY).integrable one_le_two
  have hV_int : Integrable (fun ω ↦ sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) P :=
    integrable_sampleVarUnbiased hm_pos hY (dt * (rateB - rateD))
  simp only [birthRateFromEV_def]
  rw [integral_div, integral_add hV_int hM_int,
    integral_sampleVarUnbiased_eq hm hY hmean hvar hindep,
    integral_sampleMean_eq hm hY hmean]
  have hdt_ne : dt ≠ 0 := hdt.ne'
  field_simp
  ring

/-- Exact unbiasedness of the empirical death rate estimator across `m ≥ 2` pairwise independent
square-integrable increment samples with positive step `dt > 0`. -/
theorem integral_inferredDeathRate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {Y : Fin m → Ω → ℝ}
    {dt rateB rateD : ℝ} (hdt : 0 < dt) (hY : ∀ i, MemLp (Y i) 2 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = dt * (rateB - rateD))
    (hvar : ∀ i, variance (Y i) P = dt * (rateB + rateD))
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P) :
    ∫ ω, deathRateFromEV
      (sampleMean Finset.univ (fun i ↦ Y i ω),
        sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) dt ∂P = rateD := by
  have hm_pos : 0 < m := by omega
  have hM_int : Integrable (fun ω ↦ sampleMean Finset.univ (fun i ↦ Y i ω)) P :=
    (memLp_sampleMean hY).integrable one_le_two
  have hV_int : Integrable (fun ω ↦ sampleVarUnbiased Finset.univ (fun i ↦ Y i ω)) P :=
    integrable_sampleVarUnbiased hm_pos hY (dt * (rateB - rateD))
  simp only [deathRateFromEV_def]
  rw [integral_div, integral_sub hV_int hM_int,
    integral_sampleVarUnbiased_eq hm hY hmean hvar hindep,
    integral_sampleMean_eq hm hY hmean]
  have hdt_ne : dt ≠ 0 := hdt.ne'
  field_simp
  ring

/-! ### Canonical Domain Witnesses -/

/-- Canonical single-step birth-death transition kernel supported on `{-1, 0, 1}` with upward jump
mass `rateB * dt`, downward jump mass `rateD * dt`, and holding mass `1 - (rateB + rateD) * dt`
when `0 ≤ dt` and `(rateB + rateD) * dt ≤ 1`. -/
def singleStepJumpKernel (rateB rateD : ℝ≥0) (dt : ℝ) : Measure ℤ :=
  if 0 ≤ dt ∧ ((rateB : ℝ) + rateD) * dt ≤ 1 then
    ENNReal.ofReal ((rateB : ℝ) * dt) • Measure.dirac 1 +
      ENNReal.ofReal ((rateD : ℝ) * dt) • Measure.dirac (-1) +
      ENNReal.ofReal (1 - ((rateB : ℝ) + rateD) * dt) • Measure.dirac 0
  else
    Measure.dirac 0

private lemma eventually_singleStepJumpKernel_valid (rateB rateD : ℝ≥0) :
    ∀ᶠ dt in 𝓝[>] (0 : ℝ), 0 ≤ dt ∧ ((rateB : ℝ) + rateD) * dt ≤ 1 := by
  have hlim : Tendsto (fun dt : ℝ ↦ ((rateB : ℝ) + rateD) * dt) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := (rateB : ℝ) + rateD)).mul hid
  have hle : ∀ᶠ dt in 𝓝[>] (0 : ℝ), ((rateB : ℝ) + rateD) * dt ≤ 1 :=
    hlim.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hle] with dt (hdt : 0 < dt) hle_dt
  exact ⟨hdt.le, hle_dt⟩

/-- Joint satisfiability witness: for arbitrary nonnegative rates `rateB` and `rateD`, the
canonical single-step transition kernel `singleStepJumpKernel rateB rateD` satisfies
`IsSingleStepAsymptoticLaw`. -/
theorem isSingleStepAsymptoticLaw_singleStepKernel (rateB rateD : ℝ≥0) :
    IsSingleStepAsymptoticLaw (singleStepJumpKernel rateB rateD) rateB rateD := by
  have hval := eventually_singleStepJumpKernel_valid rateB rateD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hval] with dt ⟨hdt0, hdt1⟩
    simp only [singleStepJumpKernel, hdt0, hdt1, and_self, ↓reduceIte]
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (mul_nonneg rateB.coe_nonneg hdt0) (mul_nonneg rateD.coe_nonneg hdt0),
      ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hdt1)]
    have hsum : (rateB : ℝ) * dt + (rateD : ℝ) * dt + (1 - ((rateB : ℝ) + rateD) * dt) = 1 := by
      ring
    rw [hsum, ENNReal.ofReal_one]
  · filter_upwards [hval] with dt ⟨hdt0, hdt1⟩
    simp only [singleStepJumpKernel, hdt0, hdt1, and_self, ↓reduceIte]
    refine ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top) |>.add_measure
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
  · refine (Asymptotics.isLittleO_const_left.mpr (Or.inl rfl)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hval] with dt ⟨hdt0, hdt1⟩
    simp only [singleStepJumpKernel, hdt0, hdt1, and_self, ↓reduceIte, measureReal_def,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' 1 (measurableSet_singleton 1),
      Measure.dirac_apply' (-1) (measurableSet_singleton 1),
      Measure.dirac_apply' 0 (measurableSet_singleton 1)]
    simp only [NNReal.zero_le_coe, ENNReal.ofReal_mul, ENNReal.ofReal_coe_nnreal,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one, Int.reduceNeg,
      reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem, mul_zero, add_zero,
      zero_ne_one, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [ENNReal.toReal_ofReal hdt0]
    ring
  · refine (Asymptotics.isLittleO_const_left.mpr (Or.inl rfl)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hval] with dt ⟨hdt0, hdt1⟩
    simp only [singleStepJumpKernel, hdt0, hdt1, and_self, ↓reduceIte, measureReal_def,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' 1 (measurableSet_singleton (-1)),
      Measure.dirac_apply' (-1) (measurableSet_singleton (-1)),
      Measure.dirac_apply' 0 (measurableSet_singleton (-1))]
    simp only [NNReal.zero_le_coe, ENNReal.ofReal_mul, ENNReal.ofReal_coe_nnreal,
      Int.reduceNeg, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true,
      Set.indicator_of_notMem, mul_zero, Set.indicator_of_mem, Pi.one_apply, mul_one, zero_add,
      zero_eq_neg, one_ne_zero, add_zero, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [ENNReal.toReal_ofReal hdt0]
    ring
  · refine (Asymptotics.isLittleO_const_left.mpr (Or.inl rfl)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hval] with dt ⟨hdt0, hdt1⟩
    simp only [singleStepJumpKernel, hdt0, hdt1, and_self, ↓reduceIte]
    rw [integral_add_measure
      (((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top))
      ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top),
      integral_add_measure
        ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)]
    simp [integral_smul_measure, integral_dirac]

/-- Concrete two-species coculture increment dataset witness on a uniform state-space grid of
spacing `dx = 10` (matching the prostate cancer coculture discretization scale), verifying
non-vacuous grid binning and cell rate evaluation. -/
def pc3CocultureSamplePair : Finset (IncrementSample 2) :=
  Finset.univ.map
    ⟨fun i : Fin 2 ↦ if i = 0 then ⟨![842, 1], ![1, 0]⟩ else ⟨![845, 3], ![-1, 1]⟩, by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · have h0 : (![842, 1] : Fin 2 → ℝ) 0 = (![845, 3] : Fin 2 → ℝ) 0 :=
          congr_fun (congr_arg IncrementSample.pos hij) 0
        norm_num at h0
      · have h0 : (![845, 3] : Fin 2 → ℝ) 0 = (![842, 1] : Fin 2 → ℝ) 0 :=
          congr_fun (congr_arg IncrementSample.pos hij) 0
        norm_num at h0
      · rfl⟩

theorem pc3CocultureSamplePair_cell_card :
    (cellSamples 10 ![84, 0] pc3CocultureSamplePair).card = 2 := by
  have hfloor : ∀ (x : ℝ) (n : ℕ), (n : ℝ) ≤ x / 10 → x / 10 < (n : ℝ) + 1 →
      Nat.floor (x / 10) = n := fun x n hlo hhi ↦
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hlo)).2 ⟨hlo, hhi⟩
  have h1 : gridCellIndex 10 (![842, 1] : Fin 2 → ℝ) = ![84, 0] := by
    ext k
    fin_cases k <;> apply hfloor <;> norm_num
  have h2 : gridCellIndex 10 (![845, 3] : Fin 2 → ℝ) = ![84, 0] := by
    ext k
    fin_cases k <;> apply hfloor <;> norm_num
  have hsub : cellSamples 10 ![84, 0] pc3CocultureSamplePair = pc3CocultureSamplePair := by
    ext s
    simp only [mem_cellSamples, pc3CocultureSamplePair, Finset.mem_map, Finset.mem_univ,
      true_and, and_iff_left_iff_imp, forall_exists_index]
    rintro i rfl
    fin_cases i
    · exact h1
    · exact h2
  rw [hsub, pc3CocultureSamplePair, Finset.card_map, Finset.card_fin]

end Papers.arxiv_2410_09041
