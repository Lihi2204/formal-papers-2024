module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golrokh Nouri, Paul Tupper, "Optimal Dosing
   Schedules for Substances Inducing Tolerance", arXiv:2403.10709,
   https://arxiv.org/abs/2403.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2403_10709.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Tolerance Regimes, Impulse Limits, and Dosing Schedules

Formalization of the analytical regime comparisons, rapid-bolus limits, constant-dosage
equilibria, acute-versus-long-term tolerance dichotomy, and four-week iso-dose caffeine regimens
from Nouri and Tupper (`arXiv:2403.10709`) under standard Lean axioms.

## Main declarations

- `rectPulse`, `bolusConc`, `bolusEffect`, `bolusPeakTime`: rapid rectangular pulse, zero-duration
  bolus limit, Bateman bi-exponential response, unique peak time, and fast-$k_2$ singular limit.
- `effectDrug`, `effectDrugAndTol`, `effectWithdrawal`: constant-dosing steady states, coupled
  four-ODE convergence, washout limit, and $k_4$ estimation formula (`caffeineParams_calibration`).
- `effect_ge_baseline₀_of_acuteOnly`, `acute_second_dose_attenuation`,
  `eventually_effect_lt_baseline₀_after_cessation`: structural dichotomy between acute-only
  no-withdrawal attenuation and long-term post-cessation withdrawal under rate-scale separation.
- `dailyRegimen`, `onThenOffRegimen`, `weekdayRegimen`: iso-dose four-week caffeine regimens,
  superposition formulas, and daily baseline decrease (`dailyRegimen_baselineEffect_strictAnti`).

## Source correspondence

- `optimal_consumption.tex` (`arXiv:2403.10709v1`):
  - Section 2.1, `\label{eq:fastdose1}` (lines 251–264): bolus limit and Bateman peak analysis.
  - Section 2.2, `\label{eqn:k4_set}` (lines 266–283) & Section 3.2 (lines 348–363): constant-dose
    equilibria, $k_4$ estimation, and caffeine calibration.
  - Section 3.1 (lines 297–303) & Section 5 (line 496): acute vs. long-term tolerance dichotomy.
  - Section 3.2 (lines 365–376): iso-dose caffeine regimen definitions and baseline monotonicity.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2403_10709

/-! ### 1. Single rapid dose with no tolerance -/

/-- Rectangular dosing pulse of total mass `totalDose` delivered uniformly over `[0, τ]`. -/
noncomputable def rectPulse (totalDose τ t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 τ then totalDose / τ else 0
theorem rectPulse_def (totalDose τ : ℝ) :
    rectPulse totalDose τ = fun t ↦ if t ∈ Set.Icc 0 τ then totalDose / τ else 0 := rfl
@[grind =] theorem rectPulse_apply (totalDose τ t : ℝ) :
    rectPulse totalDose τ t = if t ∈ Set.Icc 0 τ then totalDose / τ else 0 := rfl
@[simp, grind =] theorem rectPulse_of_mem {totalDose τ t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    rectPulse totalDose τ t = totalDose / τ := by simp [rectPulse_apply, ht]
@[simp, grind =] theorem rectPulse_of_not_mem {totalDose τ t : ℝ} (ht : t ∉ Set.Icc 0 τ) :
    rectPulse totalDose τ t = 0 := by simp [rectPulse_apply, ht]

/-- Nonnegativity of `rectPulse` for nonnegative total dose and duration. -/
theorem rectPulse_nonneg {totalDose τ t : ℝ} (hd : 0 ≤ totalDose) (hτ : 0 ≤ τ) :
    0 ≤ rectPulse totalDose τ t := by
  rw [rectPulse_apply]; split_ifs; exacts [div_nonneg hd hτ, le_rfl]

/-- Local integrability of `rectPulse totalDose τ` with respect to Lebesgue measure. -/
theorem locallyIntegrable_rectPulse (totalDose τ : ℝ) :
    LocallyIntegrable (rectPulse totalDose τ) volume := by
  rw [show rectPulse totalDose τ = Set.indicator (Set.Icc 0 τ) (fun _ ↦ totalDose / τ)
    from funext fun t ↦ by simp [rectPulse_apply, Set.indicator]]
  exact (locallyIntegrable_const _).indicator measurableSet_Icc

/-- Total delivered mass of `rectPulse totalDose τ` over `[0, T]` when `0 < τ ≤ T`. -/
theorem integral_rectPulse {totalDose τ T : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) :
    ∫ t in (0 : ℝ)..T, rectPulse totalDose τ t = totalDose := by
  have hi : ∀ a b, IntervalIntegrable (rectPulse totalDose τ) volume a b := fun a b ↦
    ((locallyIntegrable_rectPulse totalDose τ).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ T),
    intervalIntegral.integral_congr (fun t ht ↦ rectPulse_of_mem (by rwa [uIcc_of_le hτ.le] at ht)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hτ.ne',
    intervalIntegral.integral_of_le hτT,
    setIntegral_eq_zero_of_forall_eq_zero (fun t ht ↦
      rectPulse_of_not_mem (fun hm ↦ by linarith [ht.1, hm.2])), add_zero]

/-- Plasma concentration under `rectPulse totalDose τ` during `[0, τ]` from zero conc. -/
theorem evolve_conc_rectPulse_on_Icc (p : SubstanceParams) {x₀ : SubstanceState}
    (hx₀ : x₀.conc = 0) {totalDose τ t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    (evolve p x₀ 0 (rectPulse totalDose τ) t).conc =
      p.k₇ * (totalDose / τ) * (1 - Real.exp (-p.k₁ * t)) := by
  rw [evolve_congr p x₀ (t₀ := 0) (t := t) (D₁ := rectPulse totalDose τ)
      (D₂ := fun _ ↦ totalDose / τ) fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; exact rectPulse_of_mem ⟨hs.1, hs.2.trans ht.2⟩,
    evolve_conc, relaxFlow_const, hx₀]; simp only [zero_sub, sub_zero]; ring

/-- Plasma concentration under `rectPulse totalDose τ` for `t ≥ τ > 0` from zero conc. -/
theorem evolve_conc_rectPulse_of_ge (p : SubstanceParams) {x₀ : SubstanceState}
    (hx₀ : x₀.conc = 0) {totalDose τ t : ℝ} (hτ : 0 < τ) (hτt : τ ≤ t) :
    (evolve p x₀ 0 (rectPulse totalDose τ) t).conc =
      p.k₇ * totalDose * ((Real.exp (p.k₁ * τ) - 1) / τ) * Real.exp (-p.k₁ * t) := by
  rw [← congrArg SubstanceState.conc
      (evolve_trans p x₀ 0 τ t (locallyIntegrable_rectPulse totalDose τ)),
    evolve_conc, relaxFlow_apply, intervalIntegral.integral_of_le hτt,
    setIntegral_eq_zero_of_forall_eq_zero (fun s hs ↦ by
      rw [rectPulse_of_not_mem (fun hm ↦ by linarith [hs.1, hm.2]), mul_zero, mul_zero]),
    mul_zero, add_zero, evolve_conc_rectPulse_on_Icc p hx₀ ⟨hτ.le, le_rfl⟩,
    show Real.exp (-p.k₁ * (t - τ)) = Real.exp (-p.k₁ * t) * Real.exp (p.k₁ * τ) by
      rw [← Real.exp_add]; ring_nf]
  have hc : Real.exp (p.k₁ * τ) * Real.exp (-p.k₁ * τ) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-p.k₁ * t) * Real.exp (p.k₁ * τ) *
        (p.k₇ * (totalDose / τ) * (1 - Real.exp (-p.k₁ * τ)))
      = p.k₇ * (totalDose / τ) *
          (Real.exp (p.k₁ * τ) - Real.exp (p.k₁ * τ) * Real.exp (-p.k₁ * τ)) *
          Real.exp (-p.k₁ * t) := by ring
    _ = p.k₇ * totalDose * ((Real.exp (p.k₁ * τ) - 1) / τ) * Real.exp (-p.k₁ * t) := by
        rw [hc]; ring

/-- Instantaneous bolus plasma concentration profile after an impulse dose at `t = 0`. -/
noncomputable def bolusConc (p : SubstanceParams) (totalDose t : ℝ) : ℝ :=
  p.k₁ * p.k₇ * totalDose * Real.exp (-p.k₁ * t)
theorem bolusConc_def (p : SubstanceParams) (totalDose : ℝ) :
    bolusConc p totalDose = fun t ↦ p.k₁ * p.k₇ * totalDose * Real.exp (-p.k₁ * t) := rfl
@[simp, grind =] theorem bolusConc_apply (p : SubstanceParams) (totalDose t : ℝ) :
    bolusConc p totalDose t = p.k₁ * p.k₇ * totalDose * Real.exp (-p.k₁ * t) := rfl
theorem bolusConc_zero (p : SubstanceParams) (totalDose : ℝ) :
    bolusConc p totalDose 0 = p.k₁ * p.k₇ * totalDose := by simp [bolusConc_apply]

/-- Homogeneous first-order decay ODE satisfied by `bolusConc`. -/
theorem hasDerivAt_bolusConc (p : SubstanceParams) (totalDose t : ℝ) :
    HasDerivAt (bolusConc p totalDose) (-p.k₁ * bolusConc p totalDose t) t := by
  have hd : HasDerivAt (fun u ↦ p.k₁ * p.k₇ * totalDose * Real.exp (-p.k₁ * u))
      (p.k₁ * p.k₇ * totalDose * (Real.exp (-p.k₁ * t) * (-p.k₁))) t := by
    simpa using (((hasDerivAt_id t).const_mul (-p.k₁)).exp).const_mul (p.k₁ * p.k₇ * totalDose)
  rw [bolusConc_def]; convert hd using 1; ring

private lemma tendsto_exp_sub_one_div_nhdsGT (k : ℝ) :
    Tendsto (fun τ : ℝ ↦ (Real.exp (k * τ) - 1) / τ) (𝓝[>] 0) (𝓝 k) := by
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (k * τ)) k 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul k).exp
    rw [show (fun x : ℝ ↦ Real.exp (k * id x)) = fun τ ↦ Real.exp (k * τ) from rfl] at h0
    convert h0 using 1; simp [id_eq]
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h
  have hnhds : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (Real.exp (k * τ) - 1)) (𝓝[>] 0) (𝓝 k) := by
    convert hd.tendsto_slope_zero.mono_left hmono using 2 with τ; simp
  exact hnhds.congr fun τ ↦ by simp [smul_eq_mul, div_eq_inv_mul]

/-- Peak plasma concentration at end `τ` of a pulse converges to `p.k₁ * p.k₇ * totalDose`. -/
theorem tendsto_rectPulse_conc_at_end (p : SubstanceParams) {x₀ : SubstanceState}
    (hx₀ : x₀.conc = 0) (totalDose : ℝ) :
    Tendsto (fun τ ↦ (evolve p x₀ 0 (rectPulse totalDose τ) τ).conc)
      (𝓝[>] 0) (𝓝 (p.k₁ * p.k₇ * totalDose)) := by
  have hslope : Tendsto (fun τ : ℝ ↦ (1 - Real.exp (-p.k₁ * τ)) / τ) (𝓝[>] 0) (𝓝 p.k₁) := by
    rw [← show (fun τ : ℝ ↦ -((Real.exp (-p.k₁ * τ) - 1) / τ)) =
        fun τ : ℝ ↦ (1 - Real.exp (-p.k₁ * τ)) / τ from funext fun τ ↦ by ring]
    simpa using (tendsto_exp_sub_one_div_nhdsGT (-p.k₁)).neg
  have hlim : Tendsto (fun τ ↦ p.k₇ * totalDose * ((1 - Real.exp (-p.k₁ * τ)) / τ))
      (𝓝[>] 0) (𝓝 (p.k₁ * p.k₇ * totalDose)) := by
    convert hslope.const_mul (p.k₇ * totalDose) using 2; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [evolve_conc_rectPulse_on_Icc p hx₀ ⟨hτ.le, le_rfl⟩]; ring

/-- For `t > 0`, plasma concentration under `rectPulse totalDose τ` converges to `bolusConc`. -/
theorem tendsto_rectPulse_conc_of_pos (p : SubstanceParams) {x₀ : SubstanceState}
    (hx₀ : x₀.conc = 0) (totalDose : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ ↦ (evolve p x₀ 0 (rectPulse totalDose τ) t).conc)
      (𝓝[>] 0) (𝓝 (bolusConc p totalDose t)) := by
  have hlim : Tendsto
      (fun τ ↦ p.k₇ * totalDose * ((Real.exp (p.k₁ * τ) - 1) / τ) * Real.exp (-p.k₁ * t))
      (𝓝[>] 0) (𝓝 (bolusConc p totalDose t)) := by
    convert ((tendsto_exp_sub_one_div_nhdsGT p.k₁).const_mul (p.k₇ * totalDose)).mul_const _
      using 2; simp [bolusConc_apply]; ring
  refine hlim.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds ht)] with τ hτ
  exact (evolve_conc_rectPulse_of_ge p hx₀ hτ.1 hτ.2.le).symm

/-- Idealized tolerance-free bolus effect response solving $F'(t) = k_2(k_6 C(t) - F(t))$. -/
noncomputable def bolusEffect (p : SubstanceParams) (totalDose t : ℝ) : ℝ :=
  p.baseline₀ + relaxFlow p.k₂ 0 0 (fun s ↦ p.k₆ * bolusConc p totalDose s) t
theorem bolusEffect_def (p : SubstanceParams) (totalDose : ℝ) :
    bolusEffect p totalDose = fun t ↦
      p.baseline₀ + relaxFlow p.k₂ 0 0 (fun s ↦ p.k₆ * bolusConc p totalDose s) t := rfl
@[grind =] theorem bolusEffect_apply (p : SubstanceParams) (totalDose t : ℝ) :
    bolusEffect p totalDose t =
      p.baseline₀ + relaxFlow p.k₂ 0 0 (fun s ↦ p.k₆ * bolusConc p totalDose s) t := rfl
@[simp] theorem bolusEffect_zero (p : SubstanceParams) (totalDose : ℝ) :
    bolusEffect p totalDose 0 = p.baseline₀ := by simp [bolusEffect_apply]

theorem relaxFlow_exp_decay (k₁ k₂ c t₀ t : ℝ) (hne : k₂ ≠ k₁) :
    relaxFlow k₂ 0 t₀ (fun s ↦ c * Real.exp (-k₁ * (s - t₀))) t =
      (k₂ / (k₂ - k₁)) * c * (Real.exp (-k₁ * (t - t₀)) - Real.exp (-k₂ * (t - t₀))) := by
  let y : ℝ → ℝ := fun s ↦
    (k₂ / (k₂ - k₁)) * c * (Real.exp (-k₁ * (s - t₀)) - Real.exp (-k₂ * (s - t₀)))
  have hy : y = relaxFlow k₂ 0 t₀ (fun s ↦ c * Real.exp (-k₁ * (s - t₀))) := by
    refine eq_relaxFlow_of_hasDerivAt (by fun_prop) (by simp [y]) fun s ↦ ?_
    have hd1 : HasDerivAt (fun u ↦ Real.exp (-k₁ * (u - t₀)))
        (Real.exp (-k₁ * (s - t₀)) * (-k₁)) s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul (-k₁)).exp
    have hd2 : HasDerivAt (fun u ↦ Real.exp (-k₂ * (u - t₀)))
        (Real.exp (-k₂ * (s - t₀)) * (-k₂)) s := by
      simpa using (((hasDerivAt_id s).sub_const t₀).const_mul (-k₂)).exp
    convert (hd1.sub hd2).const_mul ((k₂ / (k₂ - k₁)) * c) using 1
    simp only [y]; field_simp [sub_ne_zero.mpr hne]; ring
  exact congrFun hy.symm t

/-- Closed-form Bateman bi-exponential formula for `bolusEffect` when `p.k₂ ≠ p.k₁`. -/
theorem bolusEffect_eq_of_ne (p : SubstanceParams) (totalDose t : ℝ) (hne : p.k₂ ≠ p.k₁) :
    bolusEffect p totalDose t =
      p.baseline₀ + (p.k₂ / (p.k₂ - p.k₁)) * (p.k₆ * p.k₁ * p.k₇ * totalDose) *
        (Real.exp (-p.k₁ * t) - Real.exp (-p.k₂ * t)) := by
  rw [bolusEffect_apply, show (fun s ↦ p.k₆ * bolusConc p totalDose s) =
      fun s ↦ (p.k₆ * p.k₁ * p.k₇ * totalDose) * Real.exp (-p.k₁ * (s - 0)) from
      funext fun s ↦ by simp [bolusConc_apply]; ring,
    relaxFlow_exp_decay p.k₁ p.k₂ _ 0 t hne]; simp only [sub_zero]

/-- Closed-form resonant Bateman formula for `bolusEffect` when `p.k₂ = p.k₁`. -/
theorem bolusEffect_eq_of_eq (p : SubstanceParams) (totalDose t : ℝ) (heq : p.k₂ = p.k₁) :
    bolusEffect p totalDose t =
      p.baseline₀ + p.k₂ * (p.k₆ * p.k₁ * p.k₇ * totalDose) * t * Real.exp (-p.k₁ * t) := by
  let A : ℝ := p.k₆ * p.k₁ * p.k₇ * totalDose
  let y : ℝ → ℝ := fun s ↦ p.k₂ * A * s * Real.exp (-p.k₁ * s)
  have hy : y = relaxFlow p.k₂ 0 0 (fun s ↦ p.k₆ * bolusConc p totalDose s) := by
    refine eq_relaxFlow_of_hasDerivAt (by simp only [bolusConc_apply]; fun_prop)
      (by simp [y]) fun s ↦ ?_
    have h1 : HasDerivAt (fun u ↦ p.k₂ * A * u) (p.k₂ * A) s := by
      simpa using (hasDerivAt_id s).const_mul (p.k₂ * A)
    have h2 : HasDerivAt (fun u ↦ Real.exp (-p.k₁ * u)) (Real.exp (-p.k₁ * s) * (-p.k₁)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-p.k₁)).exp
    convert h1.mul h2 using 1; simp only [y, bolusConc_apply, A, heq]; ring
  rw [bolusEffect_apply, ← hy]

private lemma tendsto_div_sub_atTop (a : ℝ) : Tendsto (fun k : ℝ ↦ k / (k - a)) atTop (𝓝 1) := by
  have hden : Tendsto (fun k : ℝ ↦ (1 - a / k)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
  simp only [sub_zero, inv_one] at hden
  refine hden.congr' ?_
  filter_upwards [eventually_gt_atTop (max a 0)] with k hk
  field_simp [((le_max_right a 0).trans_lt hk).ne',
    sub_ne_zero.mpr ((le_max_left a 0).trans_lt hk).ne']

/-- Fast-response singular limit: for `t > 0`, as `k₂ → ∞`, `bolusEffect` converges to
`p.baseline₀ + p.k₆ * bolusConc p totalDose t`. -/
theorem tendsto_bolusEffect_k₂_atTop (p : SubstanceParams) (totalDose : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k₂ ↦ bolusEffect { p with k₂ := k₂ } totalDose t)
      atTop (𝓝 (p.baseline₀ + p.k₆ * bolusConc p totalDose t)) := by
  have hexp : Tendsto (fun k₂ : ℝ ↦ Real.exp (-k₂ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const ht))).congr fun k₂ ↦ by simp [neg_mul]
  let A : ℝ := p.k₆ * p.k₁ * p.k₇ * totalDose
  have hlim : Tendsto (fun k₂ ↦ p.baseline₀ + (k₂ / (k₂ - p.k₁)) * A *
      (Real.exp (-p.k₁ * t) - Real.exp (-k₂ * t))) atTop
      (𝓝 (p.baseline₀ + p.k₆ * bolusConc p totalDose t)) := by
    convert tendsto_const_nhds.add
      (((tendsto_div_sub_atTop p.k₁).mul_const A).mul (tendsto_const_nhds.sub hexp)) using 2
    simp only [A, bolusConc_apply]; ring
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop p.k₁] with k₂ hk₂
  simpa [A] using (bolusEffect_eq_of_ne { p with k₂ := k₂ } totalDose t hk₂.ne').symm

/-- Time to peak effect $\ln(k_2 / k_1) / (k_2 - k_1)$ for the Bateman bi-exponential response. -/
noncomputable def bolusPeakTime (k₁ k₂ : ℝ) : ℝ := Real.log (k₂ / k₁) / (k₂ - k₁)
theorem bolusPeakTime_def (k₁ : ℝ) :
    bolusPeakTime k₁ = fun k₂ ↦ Real.log (k₂ / k₁) / (k₂ - k₁) := rfl
@[grind =] theorem bolusPeakTime_apply (k₁ k₂ : ℝ) :
    bolusPeakTime k₁ k₂ = Real.log (k₂ / k₁) / (k₂ - k₁) := rfl

theorem bolusPeakTime_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) : 0 < bolusPeakTime k₁ k₂ :=
  div_pos (Real.log_pos ((one_lt_div hk₁).mpr hk₁₂)) (sub_pos.mpr hk₁₂)

private lemma bateman_diff_exp_lt {k₁ k₂ t : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (ht : t ≠ bolusPeakTime k₁ k₂) :
    Real.exp (-k₁ * t) - Real.exp (-k₂ * t) <
      Real.exp (-k₁ * bolusPeakTime k₁ k₂) - Real.exp (-k₂ * bolusPeakTime k₁ k₂) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-k₁ * u) - Real.exp (-k₂ * u)
  let tStar : ℝ := bolusPeakTime k₁ k₂
  have hdiff : 0 < k₂ - k₁ := sub_pos.mpr hk₁₂
  have hexp_star : Real.exp ((k₂ - k₁) * tStar) = k₂ / k₁ := by
    rw [show (k₂ - k₁) * tStar = Real.log (k₂ / k₁) by
        simp only [tStar, bolusPeakTime_apply]; field_simp [hdiff.ne'],
      Real.exp_log (div_pos (hk₁.trans hk₁₂) hk₁)]
  have hderiv : ∀ u, HasDerivAt g (Real.exp (-k₂ * u) * (k₂ - k₁ * Real.exp ((k₂ - k₁) * u))) u :=
    fun u ↦ by
      have hd1 : HasDerivAt (fun s ↦ Real.exp (-k₁ * s)) (Real.exp (-k₁ * u) * (-k₁)) u := by
        simpa using ((hasDerivAt_id u).const_mul (-k₁)).exp
      have hd2 : HasDerivAt (fun s ↦ Real.exp (-k₂ * s)) (Real.exp (-k₂ * u) * (-k₂)) u := by
        simpa using ((hasDerivAt_id u).const_mul (-k₂)).exp
      convert hd1.sub hd2 using 1
      have he : Real.exp (-k₂ * u) * Real.exp ((k₂ - k₁) * u) = Real.exp (-k₁ * u) := by
        rw [← Real.exp_add]; ring_nf
      rw [mul_sub, mul_left_comm _ k₁, he]; ring
  have hmono : StrictMonoOn g (Set.Iic tStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic tStar) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Iic] at hu; rw [(hderiv u).deriv]
    have hlt := (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu hdiff)).trans_eq hexp_star
    exact mul_pos (Real.exp_pos _) (by linarith [(lt_div_iff₀ hk₁).mp hlt])
  have hanti : StrictAntiOn g (Set.Ici tStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici tStar) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici] at hu; rw [(hderiv u).deriv]
    have hgt := hexp_star.symm.trans_lt (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu hdiff))
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [(div_lt_iff₀ hk₁).mp hgt])
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact hmono hlt.le le_rfl hlt
  · exact hanti le_rfl hgt.le hgt

/-- `bolusPeakTime p.k₁ p.k₂` strictly maximizes `bolusEffect p totalDose` globally on `ℝ`. -/
theorem bolusEffect_lt_bolusEffect_peakTime (p : SubstanceParams) (totalDose t : ℝ)
    (hk₁ : 0 < p.k₁) (hk₁₂ : p.k₁ < p.k₂) (hamp : 0 < p.k₆ * p.k₁ * p.k₇ * totalDose)
    (ht : t ≠ bolusPeakTime p.k₁ p.k₂) :
    bolusEffect p totalDose t < bolusEffect p totalDose (bolusPeakTime p.k₁ p.k₂) := by
  rw [bolusEffect_eq_of_ne p totalDose t hk₁₂.ne',
    bolusEffect_eq_of_ne p totalDose (bolusPeakTime p.k₁ p.k₂) hk₁₂.ne']
  linarith [mul_lt_mul_of_pos_left (bateman_diff_exp_lt hk₁ hk₁₂ ht)
    (mul_pos (div_pos (hk₁.trans hk₁₂) (sub_pos.mpr hk₁₂)) hamp)]

/-- `bolusPeakTime p.k₁ p.k₂` is the unique maximizer of `bolusEffect p totalDose` on `[0, ∞)`. -/
theorem isMaxOn_bolusEffect_bolusPeakTime (p : SubstanceParams) (totalDose : ℝ)
    (hk₁ : 0 < p.k₁) (hk₁₂ : p.k₁ < p.k₂) (hamp : 0 < p.k₆ * p.k₁ * p.k₇ * totalDose) :
    IsMaxOn (bolusEffect p totalDose) (Set.Ici 0) (bolusPeakTime p.k₁ p.k₂) ∧
      ∀ t ∈ Set.Ici 0,
        bolusEffect p totalDose t = bolusEffect p totalDose (bolusPeakTime p.k₁ p.k₂) →
          t = bolusPeakTime p.k₁ p.k₂ := by
  refine ⟨fun t _ ↦ ?_, fun t _ hEq ↦ by_contra fun hne ↦
    (bolusEffect_lt_bolusEffect_peakTime p totalDose t hk₁ hk₁₂ hamp hne).ne hEq⟩
  by_cases ht : t = bolusPeakTime p.k₁ p.k₂
  · simp [ht]
  · exact (bolusEffect_lt_bolusEffect_peakTime p totalDose t hk₁ hk₁₂ hamp ht).le

/-- As `k₂ → ∞` with `0 < k₁`, the Bateman peak time `bolusPeakTime k₁ k₂` converges to `0`. -/
theorem tendsto_bolusPeakTime_atTop {k₁ : ℝ} (hk₁ : 0 < k₁) :
    Tendsto (bolusPeakTime k₁) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun k₂ : ℝ ↦ Real.log k₂ / k₂) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.congr fun _ ↦ by simp
  have hprod : Tendsto (fun k₂ : ℝ ↦ ((Real.log k₂ / k₂) - (Real.log k₁ / k₂)) *
      (k₂ / (k₂ - k₁))) atTop (𝓝 ((0 - 0) * 1)) :=
    (hlog_div.sub (tendsto_const_nhds.div_atTop tendsto_id)).mul (tendsto_div_sub_atTop k₁)
  simp only [sub_zero, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max k₁ 0)] with k₂ hk₂
  have hk₂pos : 0 < k₂ := (le_max_right k₁ 0).trans_lt hk₂
  have hsub : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr ((le_max_left k₁ 0).trans_lt hk₂).ne'
  rw [bolusPeakTime_apply, Real.log_div hk₂pos.ne' hk₁.ne']; field_simp [hk₂pos.ne', hsub]

/-- As `k₂ → ∞` with `0 < p.k₁`, peak Bateman effect converges to
`p.baseline₀ + p.k₆ * p.k₁ * p.k₇ * totalDose`. -/
theorem tendsto_bolusEffect_peak_atTop (p : SubstanceParams) (totalDose : ℝ) (hk₁ : 0 < p.k₁) :
    Tendsto (fun k₂ ↦ bolusEffect { p with k₂ := k₂ } totalDose (bolusPeakTime p.k₁ k₂))
      atTop (𝓝 (p.baseline₀ + p.k₆ * p.k₁ * p.k₇ * totalDose)) := by
  have he1 : Tendsto (fun k₂ ↦ Real.exp (-p.k₁ * bolusPeakTime p.k₁ k₂)) atTop (𝓝 1) := by
    simpa using ((tendsto_bolusPeakTime_atTop hk₁).const_mul (-p.k₁)).rexp
  have hprod_atTop : Tendsto (fun k₂ ↦ k₂ * bolusPeakTime p.k₁ k₂) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hk₁))
    filter_upwards [eventually_ge_atTop (max (2 * p.k₁) 1)] with k₂ hk₂
    have hk₁₂ : p.k₁ < k₂ := by linarith [le_max_left (2 * p.k₁) 1]
    have hratio : 1 ≤ k₂ / (k₂ - p.k₁) := by rw [one_le_div (sub_pos.mpr hk₁₂)]; linarith
    simp only [Function.comp_apply, id_eq]
    rw [bolusPeakTime_apply, show k₂ * (Real.log (k₂ / p.k₁) / (k₂ - p.k₁)) =
        Real.log (k₂ / p.k₁) * (k₂ / (k₂ - p.k₁)) by ring]
    exact le_mul_of_one_le_right (Real.log_nonneg ((one_le_div hk₁).mpr hk₁₂.le)) hratio
  have he2 : Tendsto (fun k₂ ↦ Real.exp (-k₂ * bolusPeakTime p.k₁ k₂)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod_atTop)).congr
      fun k₂ ↦ by simp [neg_mul]
  let A : ℝ := p.k₆ * p.k₁ * p.k₇ * totalDose
  have hlim : Tendsto (fun k₂ : ℝ ↦ p.baseline₀ + (k₂ / (k₂ - p.k₁)) * A *
      (Real.exp (-p.k₁ * bolusPeakTime p.k₁ k₂) - Real.exp (-k₂ * bolusPeakTime p.k₁ k₂)))
      atTop (𝓝 (p.baseline₀ + A)) := by
    simpa using tendsto_const_nhds.add
      ((((tendsto_div_sub_atTop p.k₁).mul_const A)).mul (he1.sub he2))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop p.k₁] with k₂ hk₂
  simpa [A] using (bolusEffect_eq_of_ne { p with k₂ := k₂ } totalDose
    (bolusPeakTime p.k₁ k₂) hk₂.ne').symm

/-- Asymptotic rate-`k₁` decay of `bolusEffect` when `p.k₁ < p.k₂`. -/
theorem tendsto_exp_mul_bolusEffect_sub_baseline₀ (p : SubstanceParams) (totalDose : ℝ)
    (hk₁₂ : p.k₁ < p.k₂) :
    Tendsto (fun t ↦ Real.exp (p.k₁ * t) * (bolusEffect p totalDose t - p.baseline₀))
      atTop (𝓝 ((p.k₂ / (p.k₂ - p.k₁)) * (p.k₆ * p.k₁ * p.k₇ * totalDose))) := by
  let C : ℝ := (p.k₂ / (p.k₂ - p.k₁)) * (p.k₆ * p.k₁ * p.k₇ * totalDose)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(p.k₂ - p.k₁) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr (sub_pos.mpr hk₁₂))).mpr tendsto_id)
  refine (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul C :
      Tendsto (fun t : ℝ ↦ C * (1 - Real.exp (-(p.k₂ - p.k₁) * t))) atTop (𝓝 C)).congr
    fun t ↦ ?_
  rw [bolusEffect_eq_of_ne p totalDose t hk₁₂.ne',
    show Real.exp (-(p.k₂ - p.k₁) * t) = Real.exp (p.k₁ * t) * Real.exp (-p.k₂ * t) by
      rw [← Real.exp_add]; ring_nf,
    show (1 : ℝ) = Real.exp (p.k₁ * t) * Real.exp (-p.k₁ * t) by rw [← Real.exp_add]; simp]; ring

/-! ### 2. Constant dosage and long-term tolerance equilibria -/

/-- Pre-tolerance steady-state effect $E_{\mathrm{drug}} = E_0 + k_6 k_7 D$ under constant
dosing `d₀`. -/
def effectDrug (p : SubstanceParams) (d₀ : ℝ) : ℝ := p.baseline₀ + p.k₆ * p.k₇ * d₀
theorem effectDrug_def (p : SubstanceParams) :
    effectDrug p = fun d₀ ↦ p.baseline₀ + p.k₆ * p.k₇ * d₀ := rfl
@[simp, grind =] theorem effectDrug_apply (p : SubstanceParams) (d₀ : ℝ) :
    effectDrug p d₀ = p.baseline₀ + p.k₆ * p.k₇ * d₀ := rfl

/-- Post-tolerance steady-state effect $E_{\mathrm{drug+tol}} = E_0 - k_4 k_7 D + k_6 k_7 D$
under constant dosing `d₀` with acute tolerance disabled (`cHalf = ⊤`). -/
def effectDrugAndTol (p : SubstanceParams) (d₀ : ℝ) : ℝ :=
  p.baseline₀ - p.k₄ * p.k₇ * d₀ + p.k₆ * p.k₇ * d₀
theorem effectDrugAndTol_def (p : SubstanceParams) :
    effectDrugAndTol p = fun d₀ ↦ p.baseline₀ - p.k₄ * p.k₇ * d₀ + p.k₆ * p.k₇ * d₀ := rfl
@[simp, grind =] theorem effectDrugAndTol_apply (p : SubstanceParams) (d₀ : ℝ) :
    effectDrugAndTol p d₀ = p.baseline₀ - p.k₄ * p.k₇ * d₀ + p.k₆ * p.k₇ * d₀ := rfl

/-- Withdrawal baseline effect $E_0 - k_4 k_7 D$ after steady constant dosing `d₀` when the
drug is abruptly removed. -/
def effectWithdrawal (p : SubstanceParams) (d₀ : ℝ) : ℝ := p.baseline₀ - p.k₄ * p.k₇ * d₀
theorem effectWithdrawal_def (p : SubstanceParams) :
    effectWithdrawal p = fun d₀ ↦ p.baseline₀ - p.k₄ * p.k₇ * d₀ := rfl
@[simp, grind =] theorem effectWithdrawal_apply (p : SubstanceParams) (d₀ : ℝ) :
    effectWithdrawal p d₀ = p.baseline₀ - p.k₄ * p.k₇ * d₀ := rfl

theorem tendsto_evolve_const_dose_conc (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ d₀ : ℝ) (hk₁ : 0 < p.k₁) :
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).conc) atTop (𝓝 (p.k₇ * d₀)) := by
  simp_rw [evolve_conc]
  exact tendsto_relaxFlow_atTop hk₁ continuous_const.locallyIntegrable tendsto_const_nhds

theorem tendsto_evolve_const_dose_concMem (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ d₀ : ℝ) (hk₁ : 0 < p.k₁) (hk₅ : 0 < p.k₅) :
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).concMem) atTop (𝓝 (p.k₇ * d₀)) := by
  simp_rw [evolve_concMem]
  exact tendsto_relaxFlow_atTop hk₅
    (continuous_evolve_conc p x₀ t₀ continuous_const.locallyIntegrable).locallyIntegrable
    (tendsto_evolve_const_dose_conc p x₀ t₀ d₀ hk₁)

theorem tendsto_evolve_const_dose_idealEffect (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ d₀ : ℝ) (hk₁ : 0 < p.k₁) (hk₂ : 0 < p.k₂) :
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).idealEffect)
      atTop (𝓝 (p.k₆ * p.k₇ * d₀)) := by
  simp_rw [evolve_idealEffect]
  exact tendsto_relaxFlow_atTop hk₂
    (continuous_const.mul
      (continuous_evolve_conc p x₀ t₀ continuous_const.locallyIntegrable)).locallyIntegrable
    (by simpa [mul_assoc] using (tendsto_evolve_const_dose_conc p x₀ t₀ d₀ hk₁).const_mul p.k₆)

theorem tendsto_evolve_const_dose_baselineEffect (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ d₀ : ℝ) (hk₁ : 0 < p.k₁) (hk₃ : 0 < p.k₃) (hk₅ : 0 < p.k₅) :
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).baselineEffect)
      atTop (𝓝 (effectWithdrawal p d₀)) := by
  simp_rw [evolve_baselineEffect]
  exact tendsto_relaxFlow_atTop hk₃
    (continuous_const.sub (continuous_const.mul
      (continuous_evolve_concMem p x₀ t₀ continuous_const.locallyIntegrable))).locallyIntegrable
    (by
      simpa [effectWithdrawal_apply, mul_assoc] using (tendsto_const_nhds (x := p.baseline₀)).sub
        ((tendsto_evolve_const_dose_concMem p x₀ t₀ d₀ hk₁ hk₅).const_mul p.k₄))

/-- Full coupled four-ODE convergence under constant dosing `fun _ ↦ d₀`, plus effect convergence
to `effectDrugAndTol p d₀` when `p.cHalf = ⊤`. -/
theorem tendsto_evolve_const_dose (p : SubstanceParams) (x₀ : SubstanceState) (t₀ d₀ : ℝ)
    (hk₁ : 0 < p.k₁) (hk₂ : 0 < p.k₂) (hk₃ : 0 < p.k₃) (hk₅ : 0 < p.k₅) :
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).conc) atTop (𝓝 (p.k₇ * d₀)) ∧
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).concMem) atTop (𝓝 (p.k₇ * d₀)) ∧
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).idealEffect)
      atTop (𝓝 (p.k₆ * p.k₇ * d₀)) ∧
    Tendsto (fun t ↦ (evolve p x₀ t₀ (fun _ ↦ d₀) t).baselineEffect)
      atTop (𝓝 (effectWithdrawal p d₀)) ∧
    (p.cHalf = ⊤ → Tendsto (fun t ↦ effect p (evolve p x₀ t₀ (fun _ ↦ d₀) t))
      atTop (𝓝 (effectDrugAndTol p d₀))) := by
  have hf := tendsto_evolve_const_dose_idealEffect p x₀ t₀ d₀ hk₁ hk₂
  have heb := tendsto_evolve_const_dose_baselineEffect p x₀ t₀ d₀ hk₁ hk₃ hk₅
  refine ⟨tendsto_evolve_const_dose_conc p x₀ t₀ d₀ hk₁,
    tendsto_evolve_const_dose_concMem p x₀ t₀ d₀ hk₁ hk₅, hf, heb, fun htop ↦ ?_⟩
  simp_rw [effect_of_cHalf_top htop]
  convert heb.add hf using 2; simp [effectWithdrawal_apply, effectDrugAndTol_apply]

/-- Washout convergence under zero dosing from `x₀`, valid for any `p.cHalf ∈ [0, ∞]`. -/
theorem tendsto_evolve_zero_dose (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (hk₁ : 0 < p.k₁) (hk₂ : 0 < p.k₂) (hk₃ : 0 < p.k₃) (hk₅ : 0 < p.k₅) :
    Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).conc) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).concMem) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).idealEffect) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).baselineEffect) atTop (𝓝 p.baseline₀) ∧
    Tendsto (fun t ↦ effect p (evolve p x₀ t₀ 0 t)) atTop (𝓝 p.baseline₀) := by
  obtain ⟨hc, hm, hf, heb, _⟩ := tendsto_evolve_const_dose p x₀ t₀ 0 hk₁ hk₂ hk₃ hk₅
  simp only [mul_zero, effectWithdrawal_apply, sub_zero] at hc hm hf heb
  change Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).conc) atTop (𝓝 0) at hc
  change Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).concMem) atTop (𝓝 0) at hm
  change Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).idealEffect) atTop (𝓝 0) at hf
  change Tendsto (fun t ↦ (evolve p x₀ t₀ 0 t).baselineEffect) atTop (𝓝 p.baseline₀) at heb
  refine ⟨hc, hm, hf, heb, ?_⟩
  have hden : Tendsto (fun t ↦ 1 + (evolve p x₀ t₀ 0 t).concMem * (p.cHalf⁻¹).toReal)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hm.mul_const (p.cHalf⁻¹).toReal)
  simp_rw [effect_apply]; simpa using heb.add (hf.div hden one_ne_zero)

theorem effectWithdrawal_lt_baseline₀ {p : SubstanceParams} {d₀ : ℝ}
    (hd : 0 < d₀) (hk₄ : 0 < p.k₄) (hk₇ : 0 < p.k₇) : effectWithdrawal p d₀ < p.baseline₀ := by
  simp only [effectWithdrawal_apply]; nlinarith [mul_pos (mul_pos hk₄ hk₇) hd]

theorem baseline₀_lt_effectDrug {p : SubstanceParams} {d₀ : ℝ}
    (hd : 0 < d₀) (hk₆ : 0 < p.k₆) (hk₇ : 0 < p.k₇) : p.baseline₀ < effectDrug p d₀ := by
  simp only [effectDrug_apply]; nlinarith [mul_pos (mul_pos hk₆ hk₇) hd]

theorem effectDrugAndTol_lt_effectDrug {p : SubstanceParams} {d₀ : ℝ}
    (hd : 0 < d₀) (hk₄ : 0 < p.k₄) (hk₇ : 0 < p.k₇) :
    effectDrugAndTol p d₀ < effectDrug p d₀ := by
  simp only [effectDrugAndTol_apply, effectDrug_apply]; nlinarith [mul_pos (mul_pos hk₄ hk₇) hd]

theorem effectDrugAndTol_gt_baseline₀_iff {p : SubstanceParams} {d₀ : ℝ} (hpos : 0 < p.k₇ * d₀) :
    p.baseline₀ < effectDrugAndTol p d₀ ↔ p.k₄ < p.k₆ := by
  simp only [effectDrugAndTol_apply]
  rw [show p.baseline₀ - p.k₄ * p.k₇ * d₀ + p.k₆ * p.k₇ * d₀ =
      p.baseline₀ + (p.k₆ - p.k₄) * (p.k₇ * d₀) by ring,
    lt_add_iff_pos_right, mul_pos_iff_of_pos_right hpos, sub_pos]

theorem effectDrugAndTol_lt_baseline₀_iff {p : SubstanceParams} {d₀ : ℝ} (hpos : 0 < p.k₇ * d₀) :
    effectDrugAndTol p d₀ < p.baseline₀ ↔ p.k₆ < p.k₄ := by
  simp only [effectDrugAndTol_apply]
  rw [show p.baseline₀ - p.k₄ * p.k₇ * d₀ + p.k₆ * p.k₇ * d₀ =
      p.baseline₀ - (p.k₄ - p.k₆) * (p.k₇ * d₀) by ring,
    sub_lt_self_iff, mul_pos_iff_of_pos_right hpos, sub_pos]

theorem effectDrugAndTol_eq_baseline₀_iff {p : SubstanceParams} {d₀ : ℝ} (hpos : 0 < p.k₇ * d₀) :
    effectDrugAndTol p d₀ = p.baseline₀ ↔ p.k₄ = p.k₆ := by
  simp only [effectDrugAndTol_apply]
  rw [show p.baseline₀ - p.k₄ * p.k₇ * d₀ + p.k₆ * p.k₇ * d₀ =
      p.baseline₀ + (p.k₆ - p.k₄) * (p.k₇ * d₀) by ring,
    add_eq_left, mul_eq_zero, or_iff_left hpos.ne', sub_eq_zero, eq_comm]

/-- Guarded algebraic parameter estimation formula for `p.k₄` from steady-state observations. -/
theorem estimate_k₄_eq (p : SubstanceParams) (d₀ : ℝ)
    (hk₆ : p.k₆ ≠ 0) (hk₇ : p.k₇ ≠ 0) (hd : d₀ ≠ 0) :
    p.k₆ * ((effectDrug p d₀ - effectDrugAndTol p d₀) / (effectDrug p d₀ - p.baseline₀)) =
      p.k₄ := by
  simp only [effectDrug_apply, effectDrugAndTol_apply]; field_simp [hk₆, hk₇, hd]; ring

/-- Verification of the calibrated caffeine parameter identities at steady state. -/
theorem caffeineParams_calibration :
    2.5 / (caffeineParams.k₁ * 1e5) = caffeineParams.k₇ ∧ 1 / 2.5 = caffeineParams.k₆ ∧
      caffeineParams.k₆ * ((2 - 0.5) / (2 - 0)) = caffeineParams.k₄ := by
  simp only [caffeineParams_k₁, caffeineParams_k₇, caffeineParams_k₆, caffeineParams_k₄]; norm_num

/-! ### 3. Acute no-withdrawal vs. long-term withdrawal dichotomy -/

/-- Acute tolerance alone (`k₄ = 0` or `k₃ = 0`) never exhibits withdrawal below `p.baseline₀`. -/
theorem effect_ge_baseline₀_of_acuteOnly (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ t : ℝ) (D : ℝ → ℝ) (hoff : p.k₄ = 0 ∨ p.k₃ = 0)
    (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₅ : 0 ≤ p.k₅) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇)
    (hc₀ : 0 ≤ x₀.conc) (hm₀ : 0 ≤ x₀.concMem) (hf₀ : 0 ≤ x₀.idealEffect)
    (heb₀ : x₀.baselineEffect = p.baseline₀) (ht : t₀ ≤ t) (hD : ∀ s ∈ Set.Icc t₀ t, 0 ≤ D s) :
    p.baseline₀ ≤ effect p (evolve p x₀ t₀ D t) := by
  have hm := evolve_concMem_nonneg hk₁ hk₅ hk₇ hc₀ hm₀ ht hD
  have hf := evolve_idealEffect_nonneg hk₁ hk₂ hk₆ hk₇ hc₀ hf₀ ht hD
  rw [effect_apply, evolve_baselineEffect_eq_baseline₀ p x₀ t₀ D t hoff heb₀]
  linarith [div_nonneg hf (zero_le_one.trans (effect_denom_ge_one p hm))]

/-- Specialization of `effect_ge_baseline₀_of_acuteOnly` to `nicotineParams`. -/
theorem nicotineParams_no_withdrawal (x₀ : SubstanceState) (t₀ t : ℝ) (D : ℝ → ℝ)
    (hc₀ : 0 ≤ x₀.conc) (hm₀ : 0 ≤ x₀.concMem) (hf₀ : 0 ≤ x₀.idealEffect)
    (heb₀ : x₀.baselineEffect = nicotineParams.baseline₀) (ht : t₀ ≤ t)
    (hD : ∀ s ∈ Set.Icc t₀ t, 0 ≤ D s) :
    nicotineParams.baseline₀ ≤ effect nicotineParams (evolve nicotineParams x₀ t₀ D t) := by
  refine effect_ge_baseline₀_of_acuteOnly nicotineParams x₀ t₀ t D (Or.inl nicotineParams_k₄)
    ?_ ?_ ?_ ?_ ?_ hc₀ hm₀ hf₀ heb₀ ht hD <;>
    simp only [nicotineParams_k₁, nicotineParams_k₂, nicotineParams_k₅,
      nicotineParams_k₆, nicotineParams_k₇] <;> norm_num

/-- Under `HasAcuteOnly p`, higher prior `concMem` `m₂ > m₁` yields higher `concMem` and
strictly attenuated `effect` at a subsequent identical dose. -/
theorem acute_second_dose_attenuation (p : SubstanceParams) (hp : HasAcuteOnly p)
    (c m₁ m₂ f t₁ t : ℝ) (D : ℝ → ℝ) (hm₁₂ : m₁ < m₂)
    (hm_nonneg : 0 ≤ (evolve p ⟨c, m₁, f, p.baseline₀⟩ t₁ D t).concMem)
    (hf_pos : 0 < (evolve p ⟨c, m₁, f, p.baseline₀⟩ t₁ D t).idealEffect) :
    (evolve p ⟨c, m₁, f, p.baseline₀⟩ t₁ D t).concMem <
        (evolve p ⟨c, m₂, f, p.baseline₀⟩ t₁ D t).concMem ∧
      effect p (evolve p ⟨c, m₂, f, p.baseline₀⟩ t₁ D t) <
        effect p (evolve p ⟨c, m₁, f, p.baseline₀⟩ t₁ D t) := by
  let x₁ : SubstanceState := ⟨c, m₁, f, p.baseline₀⟩
  let x₂ : SubstanceState := ⟨c, m₂, f, p.baseline₀⟩
  have hconc : ∀ s, (evolve p x₁ t₁ D s).conc = (evolve p x₂ t₁ D s).conc := fun s ↦ by
    simp [evolve_conc, x₁, x₂]
  have hideal : (evolve p x₁ t₁ D t).idealEffect = (evolve p x₂ t₁ D t).idealEffect := by
    rw [evolve_idealEffect, evolve_idealEffect]; simp_rw [hconc]; simp only [x₁, x₂]
  have heb₁ : (evolve p x₁ t₁ D t).baselineEffect = p.baseline₀ :=
    evolve_baselineEffect_eq_baseline₀ p x₁ t₁ D t (Or.inl hp.1) rfl
  have heb₂ : (evolve p x₂ t₁ D t).baselineEffect = p.baseline₀ :=
    evolve_baselineEffect_eq_baseline₀ p x₂ t₁ D t (Or.inl hp.1) rfl
  have hmem : (evolve p x₁ t₁ D t).concMem < (evolve p x₂ t₁ D t).concMem := by
    rw [evolve_concMem, evolve_concMem, relaxFlow_apply, relaxFlow_apply]; simp_rw [← hconc]
    simpa [x₁, x₂] using mul_lt_mul_of_pos_left hm₁₂ (Real.exp_pos (-p.k₅ * (t - t₁)))
  refine ⟨hmem, ?_⟩
  have hanti := effect_strictAntiOn_concMem (p := p)
    (f := (evolve p x₁ t₁ D t).idealEffect) (eb := p.baseline₀)
    hf_pos hp.2.1.ne' hp.2.2.ne hm_nonneg hmem
  have heff₁ : effect p (evolve p x₁ t₁ D t) = effect p
      ⟨0, (evolve p x₁ t₁ D t).concMem, (evolve p x₁ t₁ D t).idealEffect, p.baseline₀⟩ := by
    simp [effect_apply, heb₁]
  have heff₂ : effect p (evolve p x₂ t₁ D t) = effect p
      ⟨0, (evolve p x₂ t₁ D t).concMem, (evolve p x₁ t₁ D t).idealEffect, p.baseline₀⟩ := by
    simp [effect_apply, heb₂, hideal]
  rw [heff₁, heff₂]; exact hanti

/-- Specialization of `acute_second_dose_attenuation` to `nicotineParams`. -/
theorem nicotine_second_dose_attenuation (c m₁ m₂ f t₁ t : ℝ) (D : ℝ → ℝ) (hm₁₂ : m₁ < m₂)
    (hm_nonneg : 0 ≤ (evolve nicotineParams ⟨c, m₁, f, nicotineParams.baseline₀⟩ t₁ D t).concMem)
    (hf_pos : 0 < (evolve nicotineParams ⟨c, m₁, f, nicotineParams.baseline₀⟩ t₁ D t).idealEffect) :
    (evolve nicotineParams ⟨c, m₁, f, nicotineParams.baseline₀⟩ t₁ D t).concMem <
        (evolve nicotineParams ⟨c, m₂, f, nicotineParams.baseline₀⟩ t₁ D t).concMem ∧
      effect nicotineParams (evolve nicotineParams ⟨c, m₂, f, nicotineParams.baseline₀⟩ t₁ D t) <
        effect nicotineParams
          (evolve nicotineParams ⟨c, m₁, f, nicotineParams.baseline₀⟩ t₁ D t) :=
  acute_second_dose_attenuation nicotineParams hasAcuteOnly_nicotineParams
    c m₁ m₂ f t₁ t D hm₁₂ hm_nonneg hf_pos

theorem baseline₀_sub_evolve_baselineEffect (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ t : ℝ) (D : ℝ → ℝ) (hD : LocallyIntegrable D volume) :
    p.baseline₀ - (evolve p x₀ t₀ D t).baselineEffect =
      relaxFlow p.k₃ (p.baseline₀ - x₀.baselineEffect) t₀
        (fun s ↦ p.k₄ * (evolve p x₀ t₀ D s).concMem) t := by
  let m : ℝ → ℝ := fun s ↦ (evolve p x₀ t₀ D s).concMem
  have hm_cont : Continuous m := continuous_evolve_concMem p x₀ t₀ hD
  have hg₁ : LocallyIntegrable (fun s ↦ p.baseline₀ - p.k₄ * m s) volume :=
    (continuous_const.sub (continuous_const.mul hm_cont)).locallyIntegrable
  have hg₂ : LocallyIntegrable (fun s ↦ p.k₄ * m s) volume :=
    (continuous_const.mul hm_cont).locallyIntegrable
  have hadd := relaxFlow_add p.k₃ x₀.baselineEffect (p.baseline₀ - x₀.baselineEffect) t₀ hg₁ hg₂ t
  rw [show x₀.baselineEffect + (p.baseline₀ - x₀.baselineEffect) = p.baseline₀ by ring,
    show (fun s ↦ p.baseline₀ - p.k₄ * m s) + (fun s ↦ p.k₄ * m s) = fun _ ↦ p.baseline₀ from
      funext fun s ↦ by simp,
    relaxFlow_const, ← evolve_baselineEffect p x₀ t₀ D t] at hadd
  linarith [show p.baseline₀ + (p.baseline₀ - p.baseline₀) * Real.exp (-p.k₃ * (t - t₀)) =
    p.baseline₀ by ring]

theorem relaxFlow_exp_lb {k y₀ t₀ s : ℝ} {g : ℝ → ℝ} (hk : 0 ≤ k) (ht : t₀ ≤ s)
    (hg : ∀ u ∈ Set.Icc t₀ s, 0 ≤ g u) :
    Real.exp (-k * (s - t₀)) * y₀ ≤ relaxFlow k y₀ t₀ g s := by
  rw [relaxFlow_apply]
  have hi : 0 ≤ k * ∫ u in t₀..s, Real.exp (-k * (s - u)) * g u :=
    mul_nonneg hk (intervalIntegral.integral_nonneg ht fun u hu ↦
      mul_nonneg (Real.exp_nonneg _) (hg u hu))
  linarith

/-- Under `HasLongTermOnly p` with `max k₃ k₅ < min k₁ k₂`, stopping a substance after positive
exposure produces post-cessation withdrawal below `p.baseline₀`. -/
theorem eventually_effect_lt_baseline₀_after_cessation (p : SubstanceParams)
    (hp : HasLongTermOnly p) (hk₁ : 0 < p.k₁) (hk₂ : 0 < p.k₂) (hk₃ : 0 < p.k₃)
    (hk₅ : 0 < p.k₅) (hk₆ : 0 ≤ p.k₆) (hsep : max p.k₃ p.k₅ < min p.k₁ p.k₂)
    (x₀ : SubstanceState) (t₀ t₁ : ℝ) (D : ℝ → ℝ) (hD : LocallyIntegrable D volume)
    (hstop : ∀ t ≥ t₁, D t = 0)
    (hc₁ : 0 ≤ (evolve p x₀ t₀ D t₁).conc) (hm₁ : 0 ≤ (evolve p x₀ t₀ D t₁).concMem)
    (heb₁ : (evolve p x₀ t₀ D t₁).baselineEffect ≤ p.baseline₀)
    (hpos₁ : 0 < (evolve p x₀ t₀ D t₁).conc ∨ 0 < (evolve p x₀ t₀ D t₁).concMem ∨
      (evolve p x₀ t₀ D t₁).baselineEffect < p.baseline₀) :
    ∃ T ≥ t₁, ∀ t ≥ T, effect p (evolve p x₀ t₀ D t) < p.baseline₀ := by
  let x₁ : SubstanceState := evolve p x₀ t₀ D t₁
  have hk₄ : 0 < p.k₄ := hp.1
  have hli0 : LocallyIntegrable (0 : ℝ → ℝ) volume := locallyIntegrable_const 0
  have hzero_flow : ∀ t ≥ t₁, evolve p x₀ t₀ D t = evolve p x₁ t₁ 0 t := fun t ht ↦ by
    rw [← evolve_trans p x₀ t₀ t₁ t hD]
    exact evolve_congr p x₁ fun s hs ↦ hstop s (by rw [uIcc_of_le ht] at hs; exact hs.1)
  have hc_eq : ∀ y : SubstanceState, ∀ a t,
      (evolve p y a 0 t).conc = Real.exp (-p.k₁ * (t - a)) * y.conc := fun y a t ↦ by
    rw [evolve_conc, show (fun r ↦ p.k₇ * (0 : ℝ → ℝ) r) = 0 from funext fun _ ↦ mul_zero _,
      relaxFlow_zero_fun]
  have hc_nn : ∀ t, 0 ≤ (evolve p x₁ t₁ 0 t).conc := fun t ↦ by
    rw [hc_eq]; exact mul_nonneg (Real.exp_nonneg _) hc₁
  have hm_nn : ∀ t ≥ t₁, 0 ≤ (evolve p x₁ t₁ 0 t).concMem := fun t ht ↦ by
    rw [evolve_concMem]; exact relaxFlow_nonneg hk₅.le hm₁ ht fun s _ ↦ hc_nn s
  let t₂ : ℝ := t₁ + 1
  let x₂ : SubstanceState := evolve p x₁ t₁ 0 t₂
  have hx₂_lt : x₂.baselineEffect < p.baseline₀ := by
    rw [← sub_pos, baseline₀_sub_evolve_baselineEffect p x₁ t₁ t₂ 0 hli0]
    have hpos_of_mem : ∀ tm, t₁ ≤ tm → tm < t₂ → 0 < (evolve p x₁ t₁ 0 tm).concMem →
        0 < relaxFlow p.k₃ (p.baseline₀ - x₁.baselineEffect) t₁
          (fun s ↦ p.k₄ * (evolve p x₁ t₁ 0 s).concMem) t₂ := fun tm htm₁ htm₂ hm_tm ↦ by
      refine relaxFlow_pos_of_pos_on_subinterval (a := tm) (b := t₂) hk₃ (sub_nonneg.mpr heb₁)
        htm₁ htm₂ le_rfl (continuous_const.mul (continuous_evolve_concMem p x₁ t₁
          hli0)).locallyIntegrable (fun s hs ↦ mul_nonneg hk₄.le (hm_nn s hs.1))
        ⟨p.k₄ * (Real.exp (-p.k₅) * (evolve p x₁ t₁ 0 tm).concMem),
          mul_pos hk₄ (mul_pos (Real.exp_pos _) hm_tm), fun s hs ↦ ?_⟩
      refine mul_le_mul_of_nonneg_left ?_ hk₄.le
      rw [congrArg SubstanceState.concMem (evolve_trans p x₁ t₁ tm s hli0).symm, evolve_concMem]
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          have hle : s - tm ≤ 1 := by dsimp [t₂] at hs; linarith [hs.2, htm₁]
          nlinarith [hk₅, hle])) hm_tm.le) (relaxFlow_exp_lb hk₅.le hs.1.le fun u _ ↦ ?_)
      have htm_c := hc_nn tm
      simp only [evolve_conc, show (fun r ↦ p.k₇ * (0 : ℝ → ℝ) r) = 0 from
        funext fun _ ↦ mul_zero _, relaxFlow_zero_fun] at htm_c ⊢
      exact mul_nonneg (Real.exp_nonneg _) htm_c
    rcases hpos₁ with hc_pos | hm_pos | heb_lt
    · refine hpos_of_mem (t₁ + 1 / 2) (by norm_num) (by norm_num [t₂]) ?_
      rw [evolve_concMem]
      refine relaxFlow_pos_of_pos_on_subinterval (a := t₁) (b := t₁ + 1 / 2) hk₅ hm₁ le_rfl
        (by norm_num) le_rfl (continuous_evolve_conc p x₁ t₁ hli0).locallyIntegrable
        (fun s _ ↦ hc_nn s) ⟨Real.exp (-p.k₁) * x₁.conc, mul_pos (Real.exp_pos _) hc_pos,
        fun s hs ↦ by rw [hc_eq]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          have hle : s - t₁ ≤ 1 := by linarith [hs.2]
          nlinarith [hk₁, hle])) hc₁⟩
    · exact hpos_of_mem t₁ le_rfl (by norm_num [t₂]) (by simpa [x₁] using hm_pos)
    · rw [relaxFlow_apply]
      have h1 := mul_pos (Real.exp_pos (-p.k₃ * (t₂ - t₁))) (sub_pos.mpr heb_lt)
      have h2 : 0 ≤ p.k₃ * ∫ s in t₁..t₂, Real.exp (-p.k₃ * (t₂ - s)) *
          (p.k₄ * (evolve p x₁ t₁ 0 s).concMem) :=
        mul_nonneg hk₃.le (intervalIntegral.integral_nonneg (by norm_num [t₂]) fun s hs ↦
          mul_nonneg (Real.exp_nonneg _) (mul_nonneg hk₄.le (hm_nn s hs.1)))
      linarith
  have heb_lb : ∀ t ≥ t₂, Real.exp (-p.k₃ * (t - t₂)) * (p.baseline₀ - x₂.baselineEffect) ≤
      p.baseline₀ - (evolve p x₁ t₁ 0 t).baselineEffect := fun t ht ↦ by
    rw [(evolve_trans p x₁ t₁ t₂ t hli0).symm,
      baseline₀_sub_evolve_baselineEffect p x₂ t₂ t 0 hli0]
    refine relaxFlow_exp_lb hk₃.le ht fun s hs ↦ ?_
    rw [evolve_trans p x₁ t₁ t₂ s hli0]
    exact mul_nonneg hk₄.le (hm_nn s (by dsimp [t₂] at hs; linarith [hs.1]))
  let kFast : ℝ := min p.k₁ p.k₂
  let μ : ℝ := (max p.k₃ p.k₅ + kFast) / 2
  have hμ_gt : p.k₃ < μ := by have := le_max_left p.k₃ p.k₅; dsimp [μ, kFast] at hsep ⊢; linarith
  have hgap : 0 < kFast - μ := by dsimp [μ, kFast] at hsep ⊢; linarith
  have hf_ub : ∀ t ≥ t₁, (evolve p x₁ t₁ 0 t).idealEffect ≤ Real.exp (-kFast * (t - t₁)) *
      (|x₁.idealEffect| + p.k₂ * p.k₆ * x₁.conc * (t - t₁)) := fun t ht ↦ by
    rw [evolve_idealEffect, relaxFlow_apply]
    have h1 : Real.exp (-p.k₂ * (t - t₁)) * x₁.idealEffect ≤
        Real.exp (-kFast * (t - t₁)) * |x₁.idealEffect| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sub_nonneg.mpr ht)))
          (abs_nonneg _))
    have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-p.k₂ * (t - s)) *
        (p.k₆ * (evolve p x₁ t₁ 0 s).conc)) volume t₁ t :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_const.mul (continuous_evolve_conc p x₁ t₁ hli0))).intervalIntegrable t₁ t
    have hmono := intervalIntegral.integral_mono_on ht hi1 intervalIntegrable_const fun s hs ↦ by
      rw [hc_eq]
      have he1 := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right p.k₁ p.k₂)) (sub_nonneg.mpr hs.2))
      have he2 := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left p.k₁ p.k₂)) (sub_nonneg.mpr hs.1))
      calc Real.exp (-p.k₂ * (t - s)) * (p.k₆ * (Real.exp (-p.k₁ * (s - t₁)) * x₁.conc))
          ≤ Real.exp (-kFast * (t - s)) * (p.k₆ * (Real.exp (-kFast * (s - t₁)) * x₁.conc)) :=
            mul_le_mul he1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he2 hc₁) hk₆)
              (mul_nonneg hk₆ (mul_nonneg (Real.exp_nonneg _) hc₁)) (Real.exp_nonneg _)
        _ = p.k₆ * x₁.conc * Real.exp (-kFast * (t - t₁)) := by
            rw [show Real.exp (-kFast * (t - t₁)) = Real.exp (-kFast * (t - s)) *
              Real.exp (-kFast * (s - t₁)) by rw [← Real.exp_add]; ring_nf]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h2 := mul_le_mul_of_nonneg_left hmono hk₂.le
    linarith [show Real.exp (-kFast * (t - t₁)) * |x₁.idealEffect| +
        p.k₂ * (p.k₆ * x₁.conc * ((t - t₁) * Real.exp (-kFast * (t - t₁)))) =
        Real.exp (-kFast * (t - t₁)) *
          (|x₁.idealEffect| + p.k₂ * p.k₆ * x₁.conc * (t - t₁)) by ring]
  have hbound_lim : Tendsto (fun t ↦ Real.exp (-(kFast - μ) * (t - t₁)) *
      (|x₁.idealEffect| + p.k₂ * p.k₆ * x₁.conc * (t - t₁))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ ↦ t - t₁) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₁) tendsto_id
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(kFast - μ) * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hgap)).mpr tendsto_id)
    have hlin : Tendsto (fun u : ℝ ↦ u * Real.exp (-(kFast - μ) * u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (kFast - μ) hgap
    have h2 : Tendsto (fun t ↦ Real.exp (-(kFast - μ) * (t - t₁)) *
        (p.k₂ * p.k₆ * x₁.conc * (t - t₁))) atTop (𝓝 0) := by
      rw [show (fun t ↦ Real.exp (-(kFast - μ) * (t - t₁)) *
          (p.k₂ * p.k₆ * x₁.conc * (t - t₁))) =
          fun t ↦ p.k₂ * p.k₆ * x₁.conc * ((t - t₁) * Real.exp (-(kFast - μ) * (t - t₁)))
          from funext fun t ↦ by ring]
      simpa [mul_zero] using (hlin.comp hshift).const_mul (p.k₂ * p.k₆ * x₁.conc)
    simpa [mul_add] using ((hexp.comp hshift).mul_const |x₁.idealEffect|).add h2
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hbound_lim.eventually (gt_mem_nhds (sub_pos.mpr hx₂_lt)))
  refine ⟨max t₂ T₀, le_trans (by norm_num [t₂]) (le_max_left t₂ T₀), fun t ht ↦ ?_⟩
  have htt₂ : t₂ ≤ t := (le_max_left t₂ T₀).trans ht
  have htt₁ : t₁ ≤ t := (by norm_num [t₂] : t₁ ≤ t₂).trans htt₂
  rw [hzero_flow t htt₁, effect_of_cHalf_top hp.2]
  have hf_scaled : Real.exp (μ * (t - t₁)) * (evolve p x₁ t₁ 0 t).idealEffect <
      p.baseline₀ - x₂.baselineEffect := by
    have hmul := mul_le_mul_of_nonneg_left (hf_ub t htt₁) (Real.exp_nonneg (μ * (t - t₁)))
    rw [← mul_assoc, show Real.exp (μ * (t - t₁)) * Real.exp (-kFast * (t - t₁)) =
      Real.exp (-(kFast - μ) * (t - t₁)) by rw [← Real.exp_add]; ring_nf] at hmul
    exact hmul.trans_lt (hT₀ t ((le_max_right t₂ T₀).trans ht))
  have heb_scaled : p.baseline₀ - x₂.baselineEffect ≤
      Real.exp (μ * (t - t₁)) * (p.baseline₀ - (evolve p x₁ t₁ 0 t).baselineEffect) := by
    have hmul := mul_le_mul_of_nonneg_left (heb_lb t htt₂) (Real.exp_nonneg (μ * (t - t₁)))
    rw [← mul_assoc, show Real.exp (μ * (t - t₁)) * Real.exp (-p.k₃ * (t - t₂)) =
      Real.exp (μ * (t₂ - t₁) + (μ - p.k₃) * (t - t₂)) by rw [← Real.exp_add]; ring_nf] at hmul
    have hge1 : 1 ≤ Real.exp (μ * (t₂ - t₁) + (μ - p.k₃) * (t - t₂)) := Real.one_le_exp (by
      rw [show t₂ - t₁ = 1 by norm_num [t₂], mul_one]
      exact add_nonneg (hk₃.trans hμ_gt).le
        (mul_nonneg (sub_nonneg.mpr hμ_gt.le) (sub_nonneg.mpr htt₂)))
    exact (le_mul_of_one_le_left (sub_nonneg.mpr hx₂_lt.le) hge1).trans hmul
  linarith [lt_of_mul_lt_mul_left (hf_scaled.trans_le heb_scaled) (Real.exp_nonneg (μ * (t - t₁)))]

theorem caffeine_pos_consts :
    0 < caffeineParams.k₁ ∧ 0 < caffeineParams.k₂ ∧ 0 < caffeineParams.k₃ ∧
      0 < caffeineParams.k₄ ∧ 0 < caffeineParams.k₅ ∧ 0 < caffeineParams.k₆ ∧
      0 < caffeineParams.k₇ := by
  simp only [caffeineParams_k₁, caffeineParams_k₂, caffeineParams_k₃, caffeineParams_k₄,
    caffeineParams_k₅, caffeineParams_k₆, caffeineParams_k₇]; norm_num

/-- Instantiation of post-cessation withdrawal to `caffeineParams`. -/
theorem caffeineParams_eventually_withdrawal (t₁ a b c : ℝ) (D : ℝ → ℝ)
    (ht₁ : 0 ≤ t₁) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t₁) (hc : 0 < c)
    (hD : LocallyIntegrable D volume) (hD_nn : ∀ s ∈ Set.Icc 0 t₁, 0 ≤ D s)
    (hD_pos : ∀ s ∈ Set.Ioo a b, c ≤ D s) (hstop : ∀ t ≥ t₁, D t = 0) :
    ∃ T ≥ t₁, ∀ t ≥ T, effect caffeineParams (evolve caffeineParams 0 0 D t) < 0 := by
  obtain ⟨hk₁, hk₂, hk₃, hk₄, hk₅, hk₆, hk₇⟩ := caffeine_pos_consts
  have hc_pos : 0 < (evolve caffeineParams 0 0 D t₁).conc := by
    rw [evolve_conc]
    exact relaxFlow_pos_of_pos_on_subinterval hk₁ le_rfl ha hab hb (hD.smul caffeineParams.k₇)
      (fun s hs ↦ mul_nonneg hk₇.le (hD_nn s hs))
      ⟨caffeineParams.k₇ * c, mul_pos hk₇ hc, fun s hs ↦
        mul_le_mul_of_nonneg_left (hD_pos s hs) hk₇.le⟩
  have hm_nn : 0 ≤ (evolve caffeineParams 0 0 D t₁).concMem :=
    evolve_concMem_nonneg hk₁.le hk₅.le hk₇.le le_rfl le_rfl ht₁ hD_nn
  have heb_le : (evolve caffeineParams 0 0 D t₁).baselineEffect ≤ caffeineParams.baseline₀ := by
    rw [← sub_nonneg, baseline₀_sub_evolve_baselineEffect caffeineParams 0 0 t₁ D hD,
      caffeineParams_baseline₀, zero_baselineEffect, sub_zero]
    exact relaxFlow_nonneg hk₃.le le_rfl ht₁ fun s hs ↦
      mul_nonneg hk₄.le (evolve_concMem_nonneg hk₁.le hk₅.le hk₇.le le_rfl le_rfl hs.1
        fun u hu ↦ hD_nn u ⟨hu.1, hu.2.trans hs.2⟩)
  simpa [caffeineParams_baseline₀] using
    eventually_effect_lt_baseline₀_after_cessation caffeineParams hasLongTermOnly_caffeineParams
      hk₁ hk₂ hk₃ hk₅ hk₆.le caffeineParams_slow_rates_lt_fast_rates 0 0 t₁ D hD hstop
      hc_pos.le hm_nn heb_le (Or.inl hc_pos)

/-! ### 4. Three four-week iso-dose caffeine regimens -/

/-- Single 15-minute dosing pulse of caffeine mass `massUg` (μg) on day `day`. -/
noncomputable def singleDayDose (massUg : ℝ) (day : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735) then
    massUg / 15 else 0
theorem singleDayDose_def (massUg : ℝ) (day : ℕ) : singleDayDose massUg day = fun t ↦
    if t ∈ Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735) then
      massUg / 15 else 0 := rfl
@[grind =] theorem singleDayDose_apply (massUg : ℝ) (day : ℕ) (t : ℝ) :
    singleDayDose massUg day t =
      if t ∈ Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735) then
        massUg / 15 else 0 := rfl
@[grind =] theorem singleDayDose_of_mem {massUg : ℝ} {day : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735)) :
    singleDayDose massUg day t = massUg / 15 := by
  rw [singleDayDose_apply, ite_eq_left_iff]; exact fun h ↦ (h ht).elim
@[grind =] theorem singleDayDose_of_not_mem {massUg : ℝ} {day : ℕ} {t : ℝ}
    (ht : t ∉ Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735)) :
    singleDayDose massUg day t = 0 := by
  rw [singleDayDose_apply, ite_eq_right_iff]; exact fun h ↦ (ht h).elim

theorem singleDayDose_eq_rectPulse (massUg : ℝ) (day : ℕ) (t : ℝ) :
    singleDayDose massUg day t = rectPulse massUg 15 (t - ((day : ℝ) * minutesPerDay + 720)) := by
  have hmem : t - ((day : ℝ) * minutesPerDay + 720) ∈ Set.Icc 0 15 ↔
      t ∈ Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735) :=
    ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩, fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  simp only [singleDayDose_apply, rectPulse_apply, hmem]

theorem singleDayDose_nonneg {massUg : ℝ} (hm : 0 ≤ massUg) (day : ℕ) (t : ℝ) :
    0 ≤ singleDayDose massUg day t := by
  rw [singleDayDose_eq_rectPulse]; exact rectPulse_nonneg hm (by norm_num)

theorem locallyIntegrable_singleDayDose (massUg : ℝ) (day : ℕ) :
    LocallyIntegrable (singleDayDose massUg day) volume := by
  rw [show singleDayDose massUg day = Set.indicator
      (Set.Icc ((day : ℝ) * minutesPerDay + 720) ((day : ℝ) * minutesPerDay + 735))
      (fun _ ↦ massUg / 15) from funext fun t ↦ by simp [singleDayDose_apply, Set.indicator]]
  exact (locallyIntegrable_const _).indicator measurableSet_Icc

theorem integral_singleDayDose {massUg T : ℝ} {day : ℕ} (hT : (day : ℝ) * minutesPerDay + 735 ≤ T) :
    ∫ t in (0 : ℝ)..T, singleDayDose massUg day t = massUg := by
  let a : ℝ := (day : ℝ) * minutesPerDay + 720
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hi : ∀ u v, IntervalIntegrable (rectPulse massUg 15) volume u v := fun u v ↦
    ((locallyIntegrable_rectPulse massUg 15).integrableOn_isCompact
      isCompact_uIcc).intervalIntegrable
  rw [show (∫ t in (0 : ℝ)..T, singleDayDose massUg day t) =
      ∫ u in (-a)..(T - a), rectPulse massUg 15 u by
      simp_rw [singleDayDose_eq_rectPulse]; simp [a, zero_sub],
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-a) 0) (hi 0 (T - a)),
    intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦
      rectPulse_of_not_mem (fun hm ↦ by linarith [hu.2, hm.1])),
    zero_add, integral_rectPulse (by norm_num) (by dsimp [a] at hT ⊢; linarith)]

/-- Regimen 1: one 100 mg (`1e5` μg) cup every day at noon for 28 days. -/
noncomputable def dailyRegimen (t : ℝ) : ℝ := ∑ d ∈ Finset.range 28, singleDayDose 1e5 d t
theorem dailyRegimen_def :
    dailyRegimen = fun t ↦ ∑ d ∈ Finset.range 28, singleDayDose 1e5 d t := rfl
@[grind =] theorem dailyRegimen_apply (t : ℝ) :
    dailyRegimen t = ∑ d ∈ Finset.range 28, singleDayDose 1e5 d t := rfl

/-- Regimen 2: two 100 mg (`2e5` μg) cups every day for the first 14 days, then zero. -/
noncomputable def onThenOffRegimen (t : ℝ) : ℝ := ∑ d ∈ Finset.range 14, singleDayDose 2e5 d t
theorem onThenOffRegimen_def :
    onThenOffRegimen = fun t ↦ ∑ d ∈ Finset.range 14, singleDayDose 2e5 d t := rfl
@[grind =] theorem onThenOffRegimen_apply (t : ℝ) :
    onThenOffRegimen t = ∑ d ∈ Finset.range 14, singleDayDose 2e5 d t := rfl

/-- Regimen 3: 140 mg (`1.4e5` μg) on weekdays (`d % 7 < 5`) for 4 weeks, zero on weekends. -/
noncomputable def weekdayRegimen (t : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range 28).filter (fun d ↦ d % 7 < 5), singleDayDose 1.4e5 d t
theorem weekdayRegimen_def : weekdayRegimen =
    fun t ↦ ∑ d ∈ (Finset.range 28).filter (fun d ↦ d % 7 < 5), singleDayDose 1.4e5 d t := rfl
@[grind =] theorem weekdayRegimen_apply (t : ℝ) : weekdayRegimen t =
    ∑ d ∈ (Finset.range 28).filter (fun d ↦ d % 7 < 5), singleDayDose 1.4e5 d t := rfl

private lemma locallyIntegrable_sum_singleDayDose (S : Finset ℕ) (massUg : ℝ) :
    LocallyIntegrable (fun t ↦ ∑ d ∈ S, singleDayDose massUg d t) volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using locallyIntegrable_zero
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (locallyIntegrable_singleDayDose massUg a).add ih

theorem locallyIntegrable_dailyRegimen : LocallyIntegrable dailyRegimen volume :=
  locallyIntegrable_sum_singleDayDose _ _
theorem locallyIntegrable_onThenOffRegimen : LocallyIntegrable onThenOffRegimen volume :=
  locallyIntegrable_sum_singleDayDose _ _
theorem locallyIntegrable_weekdayRegimen : LocallyIntegrable weekdayRegimen volume :=
  locallyIntegrable_sum_singleDayDose _ _

private lemma integral_sum_singleDayDose (S : Finset ℕ) (massUg : ℝ) (hS : ∀ d ∈ S, d < 28) :
    ∫ t in (0 : ℝ)..(28 * minutesPerDay), (∑ d ∈ S, singleDayDose massUg d t) =
      (S.card : ℝ) * massUg := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hi : ∀ f : ℝ → ℝ, LocallyIntegrable f volume →
          IntervalIntegrable f volume 0 (28 * minutesPerDay) := fun f hf ↦
        (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      rw [intervalIntegral.integral_add (hi _ (locallyIntegrable_singleDayDose massUg a))
          (hi _ (locallyIntegrable_sum_singleDayDose s massUg)),
        integral_singleDayDose (by
          have : (a : ℝ) + 1 ≤ 28 := by exact_mod_cast hS a (Finset.mem_insert_self a s)
          rw [minutesPerDay_eq]; linarith),
        ih (fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)), Finset.card_insert_of_notMem ha]
      push_cast; ring

theorem integral_dailyRegimen : ∫ t in (0 : ℝ)..(28 * minutesPerDay), dailyRegimen t = 2.8e6 := by
  rw [dailyRegimen_def, integral_sum_singleDayDose _ _ (fun _ h ↦ Finset.mem_range.mp h)]; norm_num

theorem integral_onThenOffRegimen :
    ∫ t in (0 : ℝ)..(28 * minutesPerDay), onThenOffRegimen t = 2.8e6 := by
  rw [onThenOffRegimen_def,
    integral_sum_singleDayDose _ _ (fun _ h ↦ (Finset.mem_range.mp h).trans (by norm_num))]
  norm_num

theorem integral_weekdayRegimen :
    ∫ t in (0 : ℝ)..(28 * minutesPerDay), weekdayRegimen t = 2.8e6 := by
  rw [weekdayRegimen_def, integral_sum_singleDayDose _ _
      (fun _ h ↦ Finset.mem_range.mp (Finset.mem_filter.mp h).1),
    show ((Finset.range 28).filter (fun d ↦ d % 7 < 5)).card = 20 by decide]; norm_num

/-- Single 100 mg noon cup trajectory from zero initial state under `caffeineParams`. -/
noncomputable def singleCupTraj (t : ℝ) : SubstanceState :=
  evolve caffeineParams 0 0 (singleDayDose 1e5 0) t
theorem singleCupTraj_def :
    singleCupTraj = fun t ↦ evolve caffeineParams 0 0 (singleDayDose 1e5 0) t := rfl
@[grind =] theorem singleCupTraj_apply (t : ℝ) :
    singleCupTraj t = evolve caffeineParams 0 0 (singleDayDose 1e5 0) t := rfl

private lemma integral_eq_zero_of_Ioo_uIcc {a b : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioo (min a b) (max a b), g s = 0) : ∫ s in a..b, g s = 0 := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      hg s (by rwa [min_eq_left hab, max_eq_right hab])
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        hg s (by rwa [min_eq_right hba, max_eq_left hba]), neg_zero]

private lemma evolve_eq_zero_of_baseline₀_zero_of_Ioo {p : SubstanceParams}
    (hp : p.baseline₀ = 0) {t₀ t : ℝ} {D : ℝ → ℝ}
    (hD : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), D s = 0) : evolve p 0 t₀ D t = 0 := by
  have hc : ∀ r ∈ uIcc t₀ t, (evolve p 0 t₀ D r).conc = 0 := fun r hr ↦ by
    rw [evolve_conc, relaxFlow_apply, zero_conc, mul_zero, zero_add,
      integral_eq_zero_of_Ioo_uIcc fun s hs ↦ by
        rw [hD s ⟨(le_min (min_le_left t₀ t) hr.1).trans_lt hs.1,
          hs.2.trans_le (max_le (le_max_left t₀ t) hr.2)⟩, mul_zero, mul_zero], mul_zero]
  have hm : ∀ r ∈ uIcc t₀ t, (evolve p 0 t₀ D r).concMem = 0 := fun r hr ↦ by
    rw [evolve_concMem, zero_concMem, relaxFlow_congr (g₂ := 0)
      (fun s hs ↦ hc s (uIcc_subset_uIcc left_mem_uIcc hr hs)), relaxFlow_zero_fun]; simp
  ext
  · exact hc t right_mem_uIcc
  · exact hm t right_mem_uIcc
  · rw [evolve_idealEffect, zero_idealEffect,
      relaxFlow_congr (g₂ := 0) (fun s hs ↦ by simp [hc s hs]), relaxFlow_zero_fun]; simp
  · rw [evolve_baselineEffect, zero_baselineEffect,
      relaxFlow_congr (g₂ := 0) (fun s hs ↦ by simp [hp, hm s hs]), relaxFlow_zero_fun]; simp

/-- Before the first dose at `t = 720`, `singleCupTraj t = 0`. -/
theorem singleCupTraj_eq_zero_of_le_720 {t : ℝ} (ht : t ≤ 720) : singleCupTraj t = 0 :=
  evolve_eq_zero_of_baseline₀_zero_of_Ioo caffeineParams_baseline₀ fun s hs ↦
    singleDayDose_of_not_mem (fun hm ↦ by
      simp only [Nat.cast_zero, zero_mul, zero_add] at hm
      linarith [hs.2, hm.1, max_le (by norm_num : (0 : ℝ) ≤ 720) ht])

/-- Trajectory of a single 100 mg (`1e5` μg), 15-minute pulse starting at `t = 0` under
`caffeineParams` from zero initial state. -/
noncomputable def rectPulseTraj (u : ℝ) : SubstanceState :=
  evolve caffeineParams 0 0 (rectPulse 1e5 15) u
theorem rectPulseTraj_def :
    rectPulseTraj = fun u ↦ evolve caffeineParams 0 0 (rectPulse 1e5 15) u := rfl
@[grind =] theorem rectPulseTraj_apply (u : ℝ) :
    rectPulseTraj u = evolve caffeineParams 0 0 (rectPulse 1e5 15) u := rfl

theorem rectPulseTraj_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : rectPulseTraj u = 0 :=
  evolve_eq_zero_of_baseline₀_zero_of_Ioo caffeineParams_baseline₀ fun s hs ↦
    rectPulse_of_not_mem (fun hm ↦ by linarith [hs.2, hm.1, max_le le_rfl hu])

theorem singleCupTraj_eq_rectPulse (t : ℝ) : singleCupTraj t = rectPulseTraj (t - 720) := by
  rcases le_or_gt t 720 with ht | ht
  · rw [singleCupTraj_eq_zero_of_le_720 ht, rectPulseTraj_eq_zero_of_nonpos (by linarith)]
  · rw [singleCupTraj_apply, ← evolve_trans caffeineParams 0 0 720 t
        (locallyIntegrable_singleDayDose 1e5 0),
      ← singleCupTraj_apply 720, singleCupTraj_eq_zero_of_le_720 le_rfl,
      evolve_congr caffeineParams 0 (D₂ := fun s ↦ rectPulse 1e5 15 (s - 720))
        (fun s _ ↦ by simpa using singleDayDose_eq_rectPulse 1e5 0 s)]
    simpa [rectPulseTraj, zero_add] using
      evolve_shift caffeineParams 0 0 720 (rectPulse 1e5 15) (t - 720)

theorem singleCupTraj_nonneg (t : ℝ) :
    0 ≤ (singleCupTraj t).conc ∧ 0 ≤ (singleCupTraj t).concMem ∧
      0 ≤ (singleCupTraj t).idealEffect ∧ (singleCupTraj t).baselineEffect ≤ 0 := by
  rcases le_or_gt t 720 with ht | ht
  · simp [singleCupTraj_eq_zero_of_le_720 ht]
  · obtain ⟨hk₁, hk₂, hk₃, hk₄, hk₅, hk₆, hk₇⟩ := caffeine_pos_consts
    have hnn : ∀ s ∈ Set.Icc 0 t, 0 ≤ singleDayDose 1e5 0 s := fun s _ ↦
      singleDayDose_nonneg (by norm_num) 0 s
    refine ⟨evolve_conc_nonneg hk₁.le hk₇.le le_rfl (by linarith) hnn,
      evolve_concMem_nonneg hk₁.le hk₅.le hk₇.le le_rfl le_rfl (by linarith) hnn,
      evolve_idealEffect_nonneg hk₁.le hk₂.le hk₆.le hk₇.le le_rfl le_rfl (by linarith) hnn, ?_⟩
    rw [singleCupTraj_apply, ← sub_nonneg, zero_sub]
    have hsub := baseline₀_sub_evolve_baselineEffect caffeineParams 0 0 t
      (singleDayDose 1e5 0) (locallyIntegrable_singleDayDose 1e5 0)
    rw [caffeineParams_baseline₀, zero_baselineEffect, sub_zero, zero_sub] at hsub
    rw [hsub]
    exact relaxFlow_nonneg hk₃.le le_rfl (by linarith) fun s hs ↦
      mul_nonneg hk₄.le (evolve_concMem_nonneg hk₁.le hk₅.le hk₇.le le_rfl le_rfl hs.1
        fun u hu ↦ hnn u ⟨hu.1, hu.2.trans hs.2⟩)

theorem rectPulseTraj_conc_on_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 15) :
    (rectPulseTraj u).conc = (250 / 3) * (1 - Real.exp (-caffeineParams.k₁ * u)) := by
  rw [rectPulseTraj, evolve_conc_rectPulse_on_Icc caffeineParams zero_conc hu, caffeineParams_k₇]
  ring

theorem rectPulseTraj_conc_step_15 {u : ℝ} (hu : 15 ≤ u) :
    (rectPulseTraj u).conc =
      (rectPulseTraj 15).conc * Real.exp (-caffeineParams.k₁ * (u - 15)) := by
  have ht := congrArg SubstanceState.conc
    (evolve_trans caffeineParams 0 0 15 u (locallyIntegrable_rectPulse 1e5 15))
  change _ = (rectPulseTraj u).conc at ht
  rw [← ht, evolve_conc, relaxFlow_apply, intervalIntegral.integral_of_le hu,
    setIntegral_eq_zero_of_forall_eq_zero (fun s hs ↦ by
      rw [rectPulse_of_not_mem (fun hm ↦ by linarith [hs.1, hm.2]), mul_zero, mul_zero])]
  simp [rectPulseTraj, mul_comm]

theorem rectPulseTraj_conc_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < (rectPulseTraj u).conc := by
  have hk₁ := caffeine_pos_consts.1
  rcases le_or_gt u 15 with hu15 | hu15
  · rw [rectPulseTraj_conc_on_Icc ⟨hu.le, hu15⟩]
    exact mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
  · rw [rectPulseTraj_conc_step_15 hu15.le, rectPulseTraj_conc_on_Icc ⟨by norm_num, le_rfl⟩]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))
      (Real.exp_pos _)

/-- Strictly negative baseline effect on `singleCupTraj t` for all `t > 720`. -/
theorem singleCupTraj_baselineEffect_neg_of_gt_720 {t : ℝ} (ht : 720 < t) :
    (singleCupTraj t).baselineEffect < 0 := by
  rw [singleCupTraj_eq_rectPulse]
  obtain ⟨hk₁, _, hk₃, hk₄, hk₅, _, _⟩ := caffeine_pos_consts
  let u : ℝ := t - 720; let b : ℝ := min u 15
  have hb : 0 < b := lt_min (by dsimp [u]; linarith) (by norm_num)
  have hb_le : b ≤ 15 := min_le_right u 15
  have hconc_nn : ∀ s, 0 ≤ (rectPulseTraj s).conc := fun s ↦ by
    simpa [singleCupTraj_eq_rectPulse] using (singleCupTraj_nonneg (s + 720)).1
  have hm_nn : ∀ s ≥ 0, 0 ≤ (rectPulseTraj s).concMem := fun s hs ↦ by
    simpa [singleCupTraj_eq_rectPulse] using (singleCupTraj_nonneg (s + 720)).2.1
  have hm_mid : 0 < (rectPulseTraj (3 * b / 4)).concMem := by
    rw [rectPulseTraj, evolve_concMem]
    refine relaxFlow_pos_of_pos_on_subinterval (a := b / 2) (b := 3 * b / 4) hk₅ le_rfl
      (by linarith) (by linarith) le_rfl (continuous_evolve_conc caffeineParams 0 0
        (locallyIntegrable_rectPulse 1e5 15)).locallyIntegrable (fun s _ ↦ hconc_nn s)
      ⟨(rectPulseTraj (b / 2)).conc, rectPulseTraj_conc_pos_of_pos (by linarith), fun s hs ↦ ?_⟩
    change (rectPulseTraj (b / 2)).conc ≤ (rectPulseTraj s).conc
    rw [rectPulseTraj_conc_on_Icc (u := b / 2) ⟨by linarith [hb], by linarith [hb_le]⟩,
      rectPulseTraj_conc_on_Icc (u := s) ⟨by linarith [hs.1, hb], by linarith [hs.2, hb_le]⟩]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (Real.exp_le_exp.mpr (by nlinarith [hs.1, hk₁])) 1) (by norm_num)
  rw [← neg_pos]
  have hsub := baseline₀_sub_evolve_baselineEffect caffeineParams 0 0 u (rectPulse 1e5 15)
    (locallyIntegrable_rectPulse 1e5 15)
  rw [caffeineParams_baseline₀, zero_baselineEffect, sub_zero, zero_sub] at hsub
  change 0 < -(evolve caffeineParams 0 0 (rectPulse 1e5 15) u).baselineEffect; rw [hsub]
  refine relaxFlow_pos_of_pos_on_subinterval (a := 3 * b / 4) (b := b) hk₃ le_rfl
    (by linarith) (by linarith) (min_le_left u 15) (continuous_const.mul
      (continuous_evolve_concMem caffeineParams 0 0
        (locallyIntegrable_rectPulse 1e5 15))).locallyIntegrable
    (fun s hs ↦ mul_nonneg hk₄.le (hm_nn s hs.1))
    ⟨caffeineParams.k₄ * (Real.exp (-caffeineParams.k₅ * b) * (rectPulseTraj (3 * b / 4)).concMem),
      mul_pos hk₄ (mul_pos (Real.exp_pos _) hm_mid), fun s hs ↦ ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hk₄.le
  have htrans := (congrArg SubstanceState.concMem
    (evolve_trans caffeineParams 0 0 (3 * b / 4) s (locallyIntegrable_rectPulse 1e5 15))).symm
  rw [htrans, evolve_concMem]
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      nlinarith [hs.1, hs.2, hk₅, hb])) hm_mid.le) (relaxFlow_exp_lb hk₅.le hs.1.le fun r _ ↦ ?_)
  rw [evolve_trans caffeineParams 0 0 (3 * b / 4) r (locallyIntegrable_rectPulse 1e5 15)]
  exact hconc_nn r

private lemma evolve_caffeine_singleDayDose (massUg : ℝ) (d : ℕ) (t : ℝ) :
    evolve caffeineParams 0 0 (singleDayDose massUg d) t =
      (massUg / 1e5) • singleCupTraj (t - (d : ℝ) * minutesPerDay) := by
  let δ : ℝ := (d : ℝ) * minutesPerDay
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have heq : singleDayDose massUg d = fun s ↦ (massUg / 1e5) * singleDayDose 1e5 d s := by
    ext s; simp only [singleDayDose_apply]; split_ifs <;> [ring; ring]
  have hsmul := evolve_smul_of_baseline₀_zero caffeineParams_baseline₀
    (massUg / 1e5) 0 0 (singleDayDose 1e5 d) t
  rw [← heq, smul_zero] at hsmul; rw [hsmul]; congr 1
  have hshift_fn : singleDayDose 1e5 d = fun s ↦ singleDayDose 1e5 0 (s - δ) := by
    ext s; simp only [singleDayDose_eq_rectPulse, δ]; ring_nf
  have hδ0 : evolve caffeineParams 0 0 (singleDayDose 1e5 d) δ = 0 :=
    evolve_eq_zero_of_baseline₀_zero_of_Ioo caffeineParams_baseline₀ fun s hs ↦ by
      rw [hshift_fn]; exact singleDayDose_of_not_mem (fun hm ↦ by
        simp only [Nat.cast_zero, zero_mul, zero_add] at hm; linarith [hs.2, hm.1, max_eq_right hδ])
  rw [← evolve_trans caffeineParams 0 0 δ t (locallyIntegrable_singleDayDose 1e5 d), hδ0,
    evolve_congr caffeineParams 0 (D₂ := fun s ↦ singleDayDose 1e5 0 (s - δ))
      (fun s _ ↦ congrFun hshift_fn s)]
  simpa [singleCupTraj_apply, zero_add, δ] using
    evolve_shift caffeineParams 0 0 δ (singleDayDose 1e5 0) (t - δ)

private lemma evolve_caffeine_sum_singleDayDose (S : Finset ℕ) (massUg t : ℝ) :
    evolve caffeineParams 0 0 (fun s ↦ ∑ d ∈ S, singleDayDose massUg d s) t =
      ∑ d ∈ S, (massUg / 1e5) • singleCupTraj (t - (d : ℝ) * minutesPerDay) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [show (fun s : ℝ ↦ (0 : ℝ)) = 0 from rfl,
        evolve_zero_of_baseline₀_zero caffeineParams_baseline₀]
  | @insert a s ha ih =>
      rw [show (fun u ↦ ∑ d ∈ insert a s, singleDayDose massUg d u) =
          singleDayDose massUg a + fun u ↦ ∑ d ∈ s, singleDayDose massUg d u from
          funext fun u ↦ Finset.sum_insert ha,
        Finset.sum_insert ha, ← ih, ← add_zero (0 : SubstanceState),
        evolve_add_of_baseline₀_zero caffeineParams_baseline₀ 0 0 0
          (locallyIntegrable_singleDayDose massUg a)
          (locallyIntegrable_sum_singleDayDose s massUg) t,
        evolve_caffeine_singleDayDose, add_zero]

theorem evolve_dailyRegimen_eq (t : ℝ) :
    evolve caffeineParams 0 0 dailyRegimen t =
      ∑ d ∈ Finset.range 28, singleCupTraj (t - (d : ℝ) * minutesPerDay) := by
  rw [dailyRegimen_def, evolve_caffeine_sum_singleDayDose]
  exact Finset.sum_congr rfl fun d _ ↦ by norm_num

theorem evolve_onThenOffRegimen_eq (t : ℝ) :
    evolve caffeineParams 0 0 onThenOffRegimen t =
      ∑ d ∈ Finset.range 14, (2 : ℝ) • singleCupTraj (t - (d : ℝ) * minutesPerDay) := by
  rw [onThenOffRegimen_def, evolve_caffeine_sum_singleDayDose]
  exact Finset.sum_congr rfl fun d _ ↦ by norm_num

theorem evolve_weekdayRegimen_eq (t : ℝ) :
    evolve caffeineParams 0 0 weekdayRegimen t =
      ∑ d ∈ (Finset.range 28).filter (fun d ↦ d % 7 < 5),
        (1.4 : ℝ) • singleCupTraj (t - (d : ℝ) * minutesPerDay) := by
  rw [weekdayRegimen_def, evolve_caffeine_sum_singleDayDose]
  exact Finset.sum_congr rfl fun d _ ↦ by norm_num

theorem evolve_dailyRegimen_prefix {m : ℕ} (hm : m < 28) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 minutesPerDay) :
    evolve caffeineParams 0 0 dailyRegimen ((m : ℝ) * minutesPerDay + τ) =
      ∑ d ∈ Finset.range (m + 1),
        singleCupTraj ((m : ℝ) * minutesPerDay + τ - (d : ℝ) * minutesPerDay) := by
  rw [evolve_dailyRegimen_eq]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd ↦ ?_).symm
  have hmd : m + 1 ≤ d := by simpa [Finset.mem_range] using hd
  exact singleCupTraj_eq_zero_of_le_720 (by
    have : (m : ℝ) + 1 ≤ d := by exact_mod_cast hmd
    rw [minutesPerDay_eq] at hτ ⊢; nlinarith [hτ.2])

/-- Exact one-day state increment under `dailyRegimen` for `n + 1 < 28` and `τ ∈ [0, 1440]`. -/
theorem evolve_dailyRegimen_succ_sub {n : ℕ} (hn : n + 1 < 28) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 minutesPerDay) :
    evolve caffeineParams 0 0 dailyRegimen (((n + 1 : ℕ) : ℝ) * minutesPerDay + τ) -
        evolve caffeineParams 0 0 dailyRegimen ((n : ℝ) * minutesPerDay + τ) =
      singleCupTraj (((n + 1 : ℕ) : ℝ) * minutesPerDay + τ) := by
  rw [evolve_dailyRegimen_prefix hn hτ, evolve_dailyRegimen_prefix (Nat.lt_of_succ_lt hn) hτ,
    Finset.sum_range_succ']
  have hshift : ∑ d ∈ Finset.range (n + 1), singleCupTraj
      (((n + 1 : ℕ) : ℝ) * minutesPerDay + τ - ((d + 1 : ℕ) : ℝ) * minutesPerDay) =
      ∑ d ∈ Finset.range (n + 1),
        singleCupTraj ((n : ℝ) * minutesPerDay + τ - (d : ℝ) * minutesPerDay) :=
    Finset.sum_congr rfl fun d _ ↦ by congr 1; push_cast; ring
  rw [hshift, Nat.cast_zero, zero_mul, sub_zero, add_sub_cancel_left]

/-- Strict day-over-day decrease of `baselineEffect` under `dailyRegimen`. -/
theorem dailyRegimen_baselineEffect_strictAnti {n : ℕ} (hn : n + 1 < 28) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 minutesPerDay) :
    (evolve caffeineParams 0 0 dailyRegimen
        (((n + 1 : ℕ) : ℝ) * minutesPerDay + τ)).baselineEffect <
      (evolve caffeineParams 0 0 dailyRegimen ((n : ℝ) * minutesPerDay + τ)).baselineEffect := by
  have hsub := congrArg SubstanceState.baselineEffect (evolve_dailyRegimen_succ_sub hn hτ)
  rw [sub_baselineEffect] at hsub
  have hneg := singleCupTraj_baselineEffect_neg_of_gt_720
    (t := ((n + 1 : ℕ) : ℝ) * minutesPerDay + τ) (by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [minutesPerDay_eq] at hτ ⊢; nlinarith [hτ.1])
  linarith

end Papers.arxiv_2403_10709
