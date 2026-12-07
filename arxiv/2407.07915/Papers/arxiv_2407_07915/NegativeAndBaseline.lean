module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth M. Stokes, Tim Rogers, Richard James,
   "Speed and shape of population fronts with density-dependent diffusion", arXiv:2407.07915
   (v2), https://arxiv.org/abs/2407.07915v2, DOI: https://doi.org/10.1007/s11538-024-01381-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_07915.TravellingWave
public import Papers.arxiv_2407_07915.VariationalPrinciple

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Case Studies: Negative Density Dependence and Positive Diffusion Over a Baseline

Formalizes the first two case studies of density-dependent Fisher–KPP diffusion:
- Section : negative density-dependent diffusion `D(u) = 1 - α u`, the
  `α → ∞` limiting front profile `u(z) = (1/2) * (1 - tanh(z/4))`, and the variational upper
  bound `c^2 ≤ 4 f'(0) D(0) = c_L^2` whenever `D(u)` attains its maximum at `u = 0`.
- Section : positive density-dependent diffusion over a baseline `D(u) = u + δ`
  (`δ ≥ 0`), evaluation of the Beta-function trial family `s(u) = (u / (1 - u))^β` for `β ∈ (0, 2)`,
  supremum transition at `δ = 1/2` between the pushed speed `(1 + 2δ)/√2` and linear speed `2√δ`,
  exact phase-plane trajectory `V(u) = u(1 - u) / (√2 (u + δ))`, implicit wave profile `z(u)`, and
  the `δ = 0` sharp-fronted wave `u(z) = max(0, 1 - (1/2) exp(z/√2))`.

## Main declarations

* `negLinearDiffusion`, `negLinearDiffusion_linearSpeed`, `negLinearInfLimitProfile`,
  `negLinearInfLimitProfile_hasDerivAt`: linear diffusion `1 - α u` and `α → ∞` profile.
* `integral_id_div_trial_le_two_mul`, `variational_upper_bound_of_max_at_zero`: variational
  upper bound `2 * variationalQuotient D f s ≤ c_L^2` when `D` has maximum at `u = 0` for
  admissible trial functions `s` on `(0, 1)`.
* `baselineDiffusion`, `betaTrial`, `betaTrial_hasDerivAt`, `betaTrial_variationalQuotient`,
  `betaTrial_supremum_formula`: Beta-function trial evaluation and supremum transition at `δ = 1/2`.
* `baselineSelectedSpeed`, `baseline_variational_speed_lower_bound`, `baselineExactV`,
  `baselineExactV_solves_ode`, `baselineExactV_eq_variationalMaximizerV`,
  `baselineExactV_achieves_variational_bound`: variational speed lower bound, exact phase-plane
  solution for `0 ≤ δ < 1/2`, and tightness.
* `baselineWaveInverse`, `baselineWaveInverse_hasDerivAt`, `sharpFrontZeroDelta`,
  `sharpFrontZeroDelta_solves_ode`: implicit wave profile `z(u)` and `δ = 0` sharp front.

## Source correspondence

From `main.tex` (`arXiv:2407.07915v2`):
* Section  (lines 202–214): `negLinearDiffusion`,
  `negLinearDiffusion_linearSpeed`, `negLinearInfLimitProfile`,
  `negLinearInfLimitProfile_hasDerivAt`, `integral_id_div_trial_le_two_mul`,
  `variational_upper_bound_of_max_at_zero`.
*  (line 229): `betaTrial`, `betaTrial_hasDerivAt`.
*  (line 234): `betaTrial_variationalQuotient`,
  `betaTrial_supremum_formula`, `baselineSelectedSpeed`, `baseline_variational_speed_lower_bound`.
*  (line 245) & line 250: `baselineExactV`, `baselineExactV_solves_ode`,
  `baselineExactV_eq_variationalMaximizerV`, `baselineExactV_achieves_variational_bound`.
*  (line 268): `baselineWaveInverse`, `baselineWaveInverse_half`,
  `baselineWaveInverse_hasDerivAt`.
* Section 1 (line 93) & Section  (line 271): `sharpFrontZeroDelta`,
  `sharpFrontZeroDelta_zero`, `sharpFrontZeroDelta_eq_zero_of_ge`, `sharpFrontZeroDelta_solves_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_07915

/-! ### Section 3.1: Negative Density Dependence and Low-Density Maximum -/

/-- Negative density-dependent linear diffusion `D(u) = 1 - α * u`. -/
def negLinearDiffusion (α u : ℝ) : ℝ := 1 - α * u

/-- Definitional expansion of `negLinearDiffusion`. -/
theorem negLinearDiffusion_def (α u : ℝ) : negLinearDiffusion α u = 1 - α * u := by
  unfold negLinearDiffusion; rfl

/-- For `D(u) = 1 - α * u` and unit logistic growth `f(u) = u * (1 - u)`, the linear wavespeed
at `u = 0` is `c_L = 2` independent of `α`. -/
theorem negLinearDiffusion_linearSpeed (α : ℝ) :
    linearWaveSpeed (negLinearDiffusion α 0) (deriv unitLogistic 0) = 2 := by
  rw [linearWaveSpeed_def]
  simp [negLinearDiffusion]

/-- The `α → ∞` limiting wavefront profile `u(z) = (1 / 2) * (1 - tanh(z / 4))` for
`D(u) = 1 - α * u`. -/
def negLinearInfLimitProfile (z : ℝ) : ℝ := (1 / 2) * (1 - Real.tanh (z / 4))

/-- Definitional expansion of `negLinearInfLimitProfile`. -/
theorem negLinearInfLimitProfile_def (z : ℝ) :
    negLinearInfLimitProfile z = (1 / 2) * (1 - Real.tanh (z / 4)) := by
  unfold negLinearInfLimitProfile; rfl

/-- Centering of the `α → ∞` limiting profile at `z = 0`: `u(0) = 1 / 2`. -/
@[simp, grind =]
theorem negLinearInfLimitProfile_zero : negLinearInfLimitProfile 0 = 1 / 2 := by
  simp [negLinearInfLimitProfile]

/-- Derivative of the `α → ∞` limiting profile: `u'(z) = -(1 / 2) * f(u(z))`, solving the
`D = 0, c = 2` reduced ODE `2 * u'(z) + u(z) * (1 - u(z)) = 0`. -/
theorem negLinearInfLimitProfile_hasDerivAt (z : ℝ) :
    HasDerivAt negLinearInfLimitProfile
      (-(1 / 2) * unitLogistic (negLinearInfLimitProfile z)) z := by
  have hz4 : HasDerivAt (fun w : ℝ ↦ w / 4) (1 / 4 : ℝ) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((4 : ℝ)⁻¹)
  have htanh : HasDerivAt (fun w : ℝ ↦ Real.tanh (w / 4))
      ((1 - Real.tanh (z / 4) ^ 2) * (1 / 4)) z := by
    have h1 := (Real.hasDerivAt_tanh (z / 4)).comp z hz4
    change HasDerivAt (fun w : ℝ ↦ Real.tanh (w / 4))
      (1 / Real.cosh (z / 4) ^ 2 * (1 / 4)) z at h1
    have hsech : 1 / Real.cosh (z / 4) ^ 2 = 1 - Real.tanh (z / 4) ^ 2 := by
      have hcosh : Real.cosh (z / 4) ≠ 0 := (Real.cosh_pos (z / 4)).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      have hid := Real.cosh_sq_sub_sinh_sq (z / 4)
      field_simp [hcosh]
      linarith
    rwa [hsech] at h1
  have hprof : HasDerivAt negLinearInfLimitProfile
      ((1 / 2) * (0 - (1 - Real.tanh (z / 4) ^ 2) * (1 / 4))) z :=
    ((hasDerivAt_const z (1 : ℝ)).sub htanh).const_mul (1 / 2 : ℝ)
  convert hprof using 1
  unfold negLinearInfLimitProfile
  rw [unitLogistic_def]
  ring

/-- Pointwise derivative of `u ^ 2 / s u` on `(0, 1]` when `s u ≠ 0`. -/
private lemma hasDerivAt_sq_div_trial {s : ℝ → ℝ} {u : ℝ}
    (hs_diff : HasDerivAt s (deriv s u) u) (hs_ne : s u ≠ 0) :
    HasDerivAt (fun w ↦ w ^ 2 / s w) (2 * (u / s u) - u ^ 2 * deriv s u / s u ^ 2) u := by
  have hnum : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * u) u := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w * w) (1 * u + u * 1) u :=
      (hasDerivAt_id u).mul (hasDerivAt_id u)
    simpa [pow_two, two_mul] using h1
  convert hnum.div hs_diff hs_ne using 1
  field_simp [hs_ne]

/-- If `a ^ 2 / s a` converges to `L` as `a → 0⁺` while `0 < s u` and `u / s u` is integrable on
`0..1`, then `L = 0`. -/
private lemma tendsto_sq_div_trial_zero {s : ℝ → ℝ} {L : ℝ}
    (hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < s u)
    (hint₁ : IntervalIntegrable (fun u ↦ u / s u) volume 0 1)
    (hlim : Tendsto (fun a ↦ a ^ 2 / s a) (𝓝[>] 0) (𝓝 L)) :
    L = 0 := by
  have hL_nonneg : 0 ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact div_nonneg (sq_nonneg a) (hs_pos a ha).le
  by_contra hL_ne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), L / 2 < a ^ 2 / s a :=
    hlim.eventually (Ioi_mem_nhds (half_lt_self hL_pos))
  have hev' : ∀ᶠ a in 𝓝[>] (0 : ℝ), L / 2 < a ^ 2 / s a ∧ a ∈ Set.Ioo (0 : ℝ) 1 :=
    hev.and (Ioo_mem_nhdsGT zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev'
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev'
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ₀_lt_one : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) δ₀,
      (L / 2) * (Real.log δ₀ - Real.log a) ≤ ∫ u in (0 : ℝ)..1, u / s u := by
    intro a ha
    have ha_lt_one : a < 1 := lt_trans ha.2 hδ₀_lt_one
    have hlog_int :
        (∫ u in a..δ₀, (L / 2) * u⁻¹) = (L / 2) * (Real.log δ₀ - Real.log a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha.1 hδ₀_pos,
        Real.log_div hδ₀_pos.ne' ha.1.ne']
    have hint_log : IntervalIntegrable (fun u ↦ (L / 2) * u⁻¹) volume a δ₀ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ha.2.le]
      intro u hu
      exact (continuousAt_const.mul
        (continuousAt_inv₀ (lt_of_lt_of_le ha.1 hu.1).ne')).continuousWithinAt
    have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨ha.1.le, ha_lt_one.le⟩
    have hδ₀_mem : δ₀ ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨hδ₀_pos.le, hδ₀_lt_one.le⟩
    have hint_us : IntervalIntegrable (fun u ↦ u / s u) volume a δ₀ :=
      hint₁.mono_set (Set.uIcc_subset_uIcc ha_mem hδ₀_mem)
    have hmono1 : (∫ u in a..δ₀, (L / 2) * u⁻¹) ≤ ∫ u in a..δ₀, u / s u := by
      refine intervalIntegral.integral_mono_on ha.2.le hint_log hint_us fun u hu ↦ ?_
      have hu_pos : 0 < u := lt_of_lt_of_le ha.1 hu.1
      have hu_lt_δ : u < δ := lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hδ_pos))
      have hdist : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
        exact hu_lt_δ
      have hpair := hδ_prop hdist hu_pos
      have hu_gt : L / 2 < u ^ 2 / s u := hpair.1
      have hsu_pos : 0 < s u := hs_pos u hpair.2
      have hmul : (L / 2) * s u < u ^ 2 := (lt_div_iff₀ hsu_pos).mp hu_gt
      have hmul' : (L / 2) * u⁻¹ * s u ≤ u := by
        calc
          (L / 2) * u⁻¹ * s u = ((L / 2) * s u) * u⁻¹ := by ring
          _ ≤ u ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right hmul.le (inv_nonneg.mpr hu_pos.le)
          _ = u := by field_simp [hu_pos.ne']
      exact (le_div_iff₀ hsu_pos).mpr hmul'
    have hmono2 : (∫ u in a..δ₀, u / s u) ≤ ∫ u in (0 : ℝ)..1, u / s u := by
      rw [intervalIntegral.integral_of_le ha.2.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set (hint₁.1.mono_set Set.Ioo_subset_Ioc_self) ?_
        (Eventually.of_forall fun u hu ↦
          ⟨lt_of_le_of_lt ha.1.le hu.1, lt_of_lt_of_le hu.2 hδ₀_lt_one.le⟩)
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      exact div_nonneg hu.1.le (hs_pos u hu).le
    linarith
  have htop : Tendsto (fun a ↦ (L / 2) * (Real.log δ₀ - Real.log a)) (𝓝[>] 0) atTop := by
    have hlog : Tendsto (fun a ↦ Real.log δ₀ - Real.log a) (𝓝[>] 0) atTop := by
      convert Filter.Tendsto.atTop_add
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        (tendsto_const_nhds (x := Real.log δ₀)) using 2
      dsimp only [Function.comp_apply]
      ring
    exact hlog.const_mul_atTop (half_pos hL_pos)
  have hcontra : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ u in (0 : ℝ)..1, u / s u) + 1 < (L / 2) * (Real.log δ₀ - Real.log a) :=
    htop.eventually (Filter.eventually_gt_atTop _)
  obtain ⟨a, ha_int, ha_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₀_pos) hcontra).exists
  linarith [hbound a ha_int]

/-- **Integration by parts and Cauchy–Schwarz bound for trial functions**: for `s` positive and
strictly increasing on `(0, 1)` with `u / s u`, `u ^ 2 * deriv s u / s u ^ 2`, and `1 / deriv s u`
integrable on `0..1`,
`∫₀¹ u² s'(u) / s(u)² du ≤ 2 ∫₀¹ (u / s(u)) du` and
`∫₀¹ (u / s(u)) du ≤ 2 ∫₀¹ (1 / s'(u)) du` (with exact equality `2 ∫₀¹ (u / s(u)) du` when
`u ^ 2 / s u → 0` as `u → 1⁻`, in particular when `s(u) → ∞` as `u → 1⁻`). -/
theorem integral_id_div_trial_le_two_mul {s : ℝ → ℝ}
    (hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (deriv s u) u)
    (hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < s u)
    (hs'_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv s u)
    (hint₁ : IntervalIntegrable (fun u ↦ u / s u) volume 0 1)
    (hint₂ : IntervalIntegrable (fun u ↦ u ^ 2 * deriv s u / s u ^ 2) volume 0 1)
    (hint₃ : IntervalIntegrable (fun u ↦ 1 / deriv s u) volume 0 1) :
    (∫ u in (0 : ℝ)..1, u ^ 2 * deriv s u / s u ^ 2) ≤ 2 * (∫ u in (0 : ℝ)..1, u / s u) ∧
      (∫ u in (0 : ℝ)..1, u / s u) ≤ 2 * (∫ u in (0 : ℝ)..1, 1 / deriv s u) := by
  let g : ℝ → ℝ := fun u ↦ 2 * (u / s u) - u ^ 2 * deriv s u / s u ^ 2
  have hint_g : IntervalIntegrable g volume 0 1 := (hint₁.const_mul 2).sub hint₂
  have hsub_ab : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      (∫ u in a..b, g u) = b ^ 2 / s b - a ^ 2 / s a := by
    intro a b ha hab hb
    have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨ha.le, (lt_of_le_of_lt hab hb).le⟩
    have hb_mem : b ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨(lt_of_lt_of_le ha hab).le, hb.le⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w ↦ w ^ 2 / s w)
      (fun u hu ↦ ?_) (hint_g.mono_set (Set.uIcc_subset_uIcc ha_mem hb_mem))
    rw [Set.uIcc_of_le hab] at hu
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
    exact hasDerivAt_sq_div_trial (hs_diff u hu_ioo) (hs_pos u hu_ioo).ne'
  have hlim_b : ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun b ↦ ∫ u in a..b, g u) (𝓝[<] 1) (𝓝 (∫ u in a..1, g u)) := by
    intro a ha ha1
    have hcont : ContinuousOn (fun b ↦ ∫ u in a..b, g u) (Set.Icc 0 1) := by
      have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨ha.le, ha1.le⟩
      simpa [Set.uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hint_g ha_mem
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun b hb ↦ ⟨hb.1.le, hb.2.le⟩
    exact (hcont 1 h1_mem).tendsto.mono_left (nhdsWithin_le_of_mem hnhds)
  have h_le_a1 : ∀ a : ℝ, 0 < a → a < 1 → -a ^ 2 / s a ≤ ∫ u in a..1, g u := by
    intro a ha ha1
    have ht_nonneg : ∀ᶠ b in 𝓝[<] (1 : ℝ), -a ^ 2 / s a ≤ ∫ u in a..b, g u := by
      filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
      rw [hsub_ab a b ha hb.1.le hb.2]
      have hb_pos : 0 ≤ b ^ 2 / s b := div_nonneg (sq_nonneg b) (hs_pos b ⟨by linarith [hb.1],
        hb.2⟩).le
      linarith [show -a ^ 2 / s a = -(a ^ 2 / s a) by ring]
    exact ge_of_tendsto (hlim_b a ha ha1) ht_nonneg
  have hlim_a : Tendsto (fun a ↦ ∫ u in a..1, g u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, g u)) := by
    have h1_mem : (1 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨zero_le_one, le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hcont : ContinuousOn (fun a ↦ ∫ u in a..1, g u) (Set.uIcc (0 : ℝ) 1) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval' hint_g h1_mem
      have heq : (fun a ↦ ∫ u in a..1, g u) = (fun a ↦ -(∫ u in 1..a, g u)) := by
        ext a; exact intervalIntegral.integral_symm 1 a
      rw [heq]
      exact h1.neg
    have hnhds : Set.uIcc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨ha.1.le, ha.2.le⟩
    exact (hcont 0 h0_mem).tendsto.mono_left (nhdsWithin_le_of_mem hnhds)
  have hg_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, g u := by
    by_contra hneg
    push Not at hneg
    set ε : ℝ := -(∫ u in (0 : ℝ)..1, g u)
    have hε_pos : 0 < ε := by linarith
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∫ u in a..1, g u < -(ε / 2) :=
      hlim_a.eventually (Iio_mem_nhds (by linarith))
    have hev' : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (∫ u in a..1, g u) < -(ε / 2) ∧ a ∈ Set.Ioo (0 : ℝ) 1 :=
      hev.and (Ioo_mem_nhdsGT zero_lt_one)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev'
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev'
    let δ₀ : ℝ := min (δ / 2) (1 / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
    have hδ₀_lt_one : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) δ₀,
        (ε / 2) * (Real.log δ₀ - Real.log a) ≤ ∫ u in (0 : ℝ)..1, u / s u := by
      intro a ha
      have ha_lt_one : a < 1 := lt_trans ha.2 hδ₀_lt_one
      have hlog_int :
          (∫ u in a..δ₀, (ε / 2) * u⁻¹) = (ε / 2) * (Real.log δ₀ - Real.log a) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha.1 hδ₀_pos,
          Real.log_div hδ₀_pos.ne' ha.1.ne']
      have hint_log : IntervalIntegrable (fun u ↦ (ε / 2) * u⁻¹) volume a δ₀ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ha.2.le]
        intro u hu
        exact (continuousAt_const.mul
          (continuousAt_inv₀ (lt_of_lt_of_le ha.1 hu.1).ne')).continuousWithinAt
      have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨ha.1.le, ha_lt_one.le⟩
      have hδ₀_mem : δ₀ ∈ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨hδ₀_pos.le, hδ₀_lt_one.le⟩
      have hint_us : IntervalIntegrable (fun u ↦ u / s u) volume a δ₀ :=
        hint₁.mono_set (Set.uIcc_subset_uIcc ha_mem hδ₀_mem)
      have hmono1 : (∫ u in a..δ₀, (ε / 2) * u⁻¹) ≤ ∫ u in a..δ₀, u / s u := by
        refine intervalIntegral.integral_mono_on ha.2.le hint_log hint_us fun u hu ↦ ?_
        have hu_pos : 0 < u := lt_of_lt_of_le ha.1 hu.1
        have hu_lt_δ : u < δ := lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _)
          (half_lt_self hδ_pos))
        have hdist : dist u 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
          exact hu_lt_δ
        have hpair := hδ_prop hdist hu_pos
        have hga : -u ^ 2 / s u ≤ ∫ w in u..1, g w := h_le_a1 u hu_pos hpair.2.2
        have hga_neg : -(u ^ 2 / s u) = -u ^ 2 / s u := by ring
        have h_sq_gt : ε / 2 < u ^ 2 / s u := by linarith [hpair.1, hga, hga_neg]
        have hsu_pos : 0 < s u := hs_pos u hpair.2
        have hmul : (ε / 2) * s u < u ^ 2 := (lt_div_iff₀ hsu_pos).mp h_sq_gt
        have hmul' : (ε / 2) * u⁻¹ * s u ≤ u := by
          calc
            (ε / 2) * u⁻¹ * s u = ((ε / 2) * s u) * u⁻¹ := by ring
            _ ≤ u ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right hmul.le (inv_nonneg.mpr hu_pos.le)
            _ = u := by field_simp [hu_pos.ne']
        exact (le_div_iff₀ hsu_pos).mpr hmul'
      have hmono2 : (∫ u in a..δ₀, u / s u) ≤ ∫ u in (0 : ℝ)..1, u / s u := by
        rw [intervalIntegral.integral_of_le ha.2.le, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_mono_set (hint₁.1.mono_set Set.Ioo_subset_Ioc_self) ?_
          (Eventually.of_forall fun u hu ↦
            ⟨lt_of_le_of_lt ha.1.le hu.1, lt_of_lt_of_le hu.2 hδ₀_lt_one.le⟩)
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
        exact div_nonneg hu.1.le (hs_pos u hu).le
      linarith
    have htop : Tendsto (fun a ↦ (ε / 2) * (Real.log δ₀ - Real.log a)) (𝓝[>] 0) atTop := by
      have hlog : Tendsto (fun a ↦ Real.log δ₀ - Real.log a) (𝓝[>] 0) atTop := by
        convert Filter.Tendsto.atTop_add
          (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
          (tendsto_const_nhds (x := Real.log δ₀)) using 2
        dsimp only [Function.comp_apply]
        ring
      exact hlog.const_mul_atTop (half_pos hε_pos)
    have hcontra : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (∫ u in (0 : ℝ)..1, u / s u) + 1 < (ε / 2) * (Real.log δ₀ - Real.log a) :=
      htop.eventually (Filter.eventually_gt_atTop _)
    obtain ⟨a, ha_int, ha_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₀_pos) hcontra).exists
    linarith [hbound a ha_int]
  have hg_expand : (∫ u in (0 : ℝ)..1, g u) =
      2 * (∫ u in (0 : ℝ)..1, u / s u) - (∫ u in (0 : ℝ)..1, u ^ 2 * deriv s u / s u ^ 2) := by
    rw [intervalIntegral.integral_sub (hint₁.const_mul 2) hint₂,
      intervalIntegral.integral_const_mul]
  have hle₁ : (∫ u in (0 : ℝ)..1, u ^ 2 * deriv s u / s u ^ 2) ≤
      2 * (∫ u in (0 : ℝ)..1, u / s u) := by
    linarith
  set A : ℝ := ∫ u in (0 : ℝ)..1, u ^ 2 * deriv s u / s u ^ 2
  set B : ℝ := ∫ u in (0 : ℝ)..1, u / s u
  set C : ℝ := ∫ u in (0 : ℝ)..1, 1 / deriv s u
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      div_nonneg hu.1.le (hs_pos u hu).le
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      div_nonneg zero_le_one (hs'_pos u hu).le
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hnonneg_q : 0 ≤ ∫ u in (0 : ℝ)..1,
        (u ^ 2 * deriv s u / s u ^ 2 - 2 * t * (u / s u) + t ^ 2 * (1 / deriv s u)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_
      have hsu : s u ≠ 0 := (hs_pos u hu).ne'
      have hs'u : deriv s u ≠ 0 := (hs'_pos u hu).ne'
      have hsq : 0 ≤ (1 / deriv s u) * (u * deriv s u / s u - t) ^ 2 := by
        have := (hs'_pos u hu).le
        positivity
      have hid_u : (1 / deriv s u) * (u * deriv s u / s u - t) ^ 2 =
          u ^ 2 * deriv s u / s u ^ 2 - 2 * t * (u / s u) + t ^ 2 * (1 / deriv s u) := by
        field_simp [hsu, hs'u]
        ring
      linarith
    have hlin : (∫ u in (0 : ℝ)..1,
        (u ^ 2 * deriv s u / s u ^ 2 - 2 * t * (u / s u) + t ^ 2 * (1 / deriv s u))) =
        A - 2 * t * B + t ^ 2 * C := by
      rw [intervalIntegral.integral_add (hint₂.sub (hint₁.const_mul (2 * t)))
          (hint₃.const_mul (t ^ 2)),
        intervalIntegral.integral_sub hint₂ (hint₁.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hcs : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
    · rw [← hC0, mul_zero]
      by_cases hB0 : B = 0
      · simp [hB0]
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
        have h1 := hquad ((A + 1) / (2 * B))
        rw [← hC0, mul_zero, add_zero] at h1
        have h2 : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
          field_simp [hB_pos.ne']
        linarith
    · have h1 := hquad (B / C)
      have h2 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hC_pos.ne']
        ring
      rw [h2] at h1
      have h3 : B ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hC_pos).mp h3
  have hle₂ : B ≤ 2 * C := by
    rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
    · rw [← hB0]
      linarith
    · have h1 : B ^ 2 ≤ (2 * B) * C := le_trans hcs (mul_le_mul_of_nonneg_right hle₁ hC_nonneg)
      have h2 : B * B ≤ B * (2 * C) := by linarith
      exact le_of_mul_le_mul_left h2 hB_pos
  exact ⟨hle₁, hle₂⟩

/-- **Low-density diffusion maximum upper bound**: if `0 ≤ D(u) ≤ D₀` and `f(u) ≤ f'₀ * u`
on `(0, 1)`, then every admissible trial function `s` on `(0, 1)` (including blow-up trials
with `s(u) → ∞` as `u → 1⁻`) satisfies
`2 * variationalQuotient D f s ≤ 4 * f'₀ * D₀ = (linearWaveSpeed D₀ f'₀) ^ 2`. In particular,
when `D` attains its maximum `D₀ = D(0)` at `u = 0` and `f(u) ≤ f'(0) * u`, the variational
supremum cannot exceed `c_L^2`. -/
theorem variational_upper_bound_of_max_at_zero {D f s : ℝ → ℝ} {D₀ f'₀ : ℝ}
    (hD_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ D u)
    (hD_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1, D u ≤ D₀)
    (hf_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f u ≤ f'₀ * u)
    (hD₀ : 0 ≤ D₀) (hf'₀ : 0 ≤ f'₀)
    (hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (deriv s u) u)
    (hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < s u)
    (hs'_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv s u)
    (hint₀ : IntervalIntegrable (fun u ↦ f u * D u / s u) volume 0 1)
    (hint₁ : IntervalIntegrable (fun u ↦ u / s u) volume 0 1)
    (hint₂ : IntervalIntegrable (fun u ↦ u ^ 2 * deriv s u / s u ^ 2) volume 0 1)
    (hint₃ : IntervalIntegrable (fun u ↦ 1 / deriv s u) volume 0 1)
    (hden_pos : 0 < ∫ u in (0 : ℝ)..1, 1 / deriv s u) :
    2 * variationalQuotient D f s ≤ 4 * f'₀ * D₀ ∧
      4 * f'₀ * D₀ = (linearWaveSpeed D₀ f'₀) ^ 2 := by
  have hnum_le : (∫ u in (0 : ℝ)..1, f u * D u / s u) ≤
      ∫ u in (0 : ℝ)..1, (f'₀ * D₀) * (u / s u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (hint₀.1.mono_set Set.Ioo_subset_Ioc_self)
      ((hint₁.const_mul (f'₀ * D₀)).1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo
      fun u hu ↦ ?_
    have hsu : 0 < s u := hs_pos u hu
    have hprod : f u * D u ≤ (f'₀ * u) * D₀ :=
      mul_le_mul (hf_le u hu) (hD_le u hu) (hD_nonneg u hu) (mul_nonneg hf'₀ hu.1.le)
    have hdiv : f u * D u / s u ≤ (f'₀ * u) * D₀ / s u :=
      div_le_div_of_nonneg_right hprod hsu.le
    have heq : (f'₀ * u) * D₀ / s u = (f'₀ * D₀) * (u / s u) := by ring
    linarith
  rw [intervalIntegral.integral_const_mul] at hnum_le
  have hcs := (integral_id_div_trial_le_two_mul hs_diff hs_pos hs'_pos hint₁ hint₂ hint₃).2
  have hmul : (∫ u in (0 : ℝ)..1, f u * D u / s u) ≤
      (2 * f'₀ * D₀) * (∫ u in (0 : ℝ)..1, 1 / deriv s u) := by
    calc
      (∫ u in (0 : ℝ)..1, f u * D u / s u)
        ≤ (f'₀ * D₀) * (∫ u in (0 : ℝ)..1, u / s u) := hnum_le
      _ ≤ (f'₀ * D₀) * (2 * (∫ u in (0 : ℝ)..1, 1 / deriv s u)) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hf'₀ hD₀)
      _ = (2 * f'₀ * D₀) * (∫ u in (0 : ℝ)..1, 1 / deriv s u) := by ring
  have hquot : 2 * variationalQuotient D f s ≤ 4 * f'₀ * D₀ := by
    rw [variationalQuotient_def, mul_div_assoc', div_le_iff₀ hden_pos]
    linarith
  have hlin_sq : 4 * f'₀ * D₀ = (linearWaveSpeed D₀ f'₀) ^ 2 := by
    rw [linearWaveSpeed_def, mul_pow, Real.sq_sqrt (mul_nonneg hf'₀ hD₀)]
    ring
  exact ⟨hquot, hlin_sq⟩

/-! ### Section 3.2: Positive Density Dependence Over a Baseline `D(u) = u + δ` -/

/-- Positive density-dependent diffusion over a baseline: `D(u) = u + δ`. -/
def baselineDiffusion (δ u : ℝ) : ℝ := u + δ

/-- Definitional expansion of `baselineDiffusion`. -/
theorem baselineDiffusion_def (δ u : ℝ) : baselineDiffusion δ u = u + δ := by
  unfold baselineDiffusion; rfl

/-- Derivative of `baselineDiffusion δ` at `u` is `1`. -/
theorem hasDerivAt_baselineDiffusion (δ u : ℝ) : HasDerivAt (baselineDiffusion δ) 1 u :=
  (hasDerivAt_id u).add_const δ

/-- Derivative of `baselineDiffusion δ` at `u`. -/
@[simp]
theorem deriv_baselineDiffusion (δ u : ℝ) : deriv (baselineDiffusion δ) u = 1 :=
  (hasDerivAt_baselineDiffusion δ u).deriv

/-- For `δ ≥ 0`, the linear wavespeed of `D(u) = u + δ` with unit logistic growth is `2 * √δ`. -/
theorem baselineDiffusion_linearSpeed (δ : ℝ) :
    linearWaveSpeed (baselineDiffusion δ 0) (deriv unitLogistic 0) = 2 * Real.sqrt δ := by
  rw [linearWaveSpeed_def]
  simp [baselineDiffusion]

/-- One-parameter Beta-function trial family `s(u) = (u / (1 - u)) ^ β`. -/
def betaTrial (β u : ℝ) : ℝ := (u / (1 - u)) ^ β

/-- Definitional expansion of `betaTrial`. -/
theorem betaTrial_def (β u : ℝ) : betaTrial β u = (u / (1 - u)) ^ β := by
  unfold betaTrial; rfl

/-- Factorization of `betaTrial β u` as `u ^ β * (1 - u) ^ (-β)` on `(0, 1)`. -/
private lemma betaTrial_eq_rpow_mul {β u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    betaTrial β u = u ^ β * (1 - u) ^ (-β) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  unfold betaTrial
  rw [Real.div_rpow hu.1.le h1u.le, Real.rpow_neg h1u.le, div_eq_mul_inv]

/-- Derivative of `betaTrial β` on `(0, 1)`:
`s'(u) = β * u ^ (β - 1) * (1 - u) ^ (-β - 1)`. -/
theorem betaTrial_hasDerivAt (β : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (betaTrial β) (β * u ^ (β - 1) * (1 - u) ^ (-β - 1)) u := by
  have hu_pos : 0 < u := hu.1
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ β) (β * u ^ (β - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
  have hd2 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ (-β)) (β * (1 - u) ^ (-β - 1)) u := by
    have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1 : ℝ) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hpow := (Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1u_pos.ne')).comp u hsub
    change HasDerivAt (fun w : ℝ ↦ (1 - w) ^ (-β))
      ((-β) * (1 - u) ^ (-β - 1) * (-1)) u at hpow
    convert hpow using 1
    ring
  have hprod : HasDerivAt (fun w : ℝ ↦ w ^ β * (1 - w) ^ (-β))
      (β * u ^ (β - 1) * (1 - u) ^ (-β - 1)) u := by
    convert hd1.mul hd2 using 1
    have hu_split : u ^ β = u ^ (β - 1) * u := by
      conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one]
    have h1u_split : (1 - u) ^ (-β) = (1 - u) ^ (-β - 1) * (1 - u) := by
      conv_lhs => rw [show -β = (-β - 1) + 1 by ring, Real.rpow_add h1u_pos, Real.rpow_one]
    rw [hu_split, h1u_split]
    ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
  exact betaTrial_eq_rpow_mul hw

/-- Derivative value `deriv (betaTrial β) u` on `(0, 1)`. -/
@[simp]
theorem betaTrial_deriv (β : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (betaTrial β) u = β * u ^ (β - 1) * (1 - u) ^ (-β - 1) :=
  (betaTrial_hasDerivAt β hu).deriv

/-- Gamma function evaluations at `4` and `5`. -/
private lemma gamma_four_eq : Real.Gamma 4 = 6 := by
  have h2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h2]
    norm_num
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h3]
  norm_num

private lemma gamma_five_eq : Real.Gamma 5 = 24 := by
  rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_four_eq]
  norm_num

/-- **Beta-function evaluation of the variational quotient**: for `δ : ℝ` and `0 < β < 2`,
`2 * variationalQuotient (baselineDiffusion δ) unitLogistic (betaTrial β) =
  (1 / 2) * β * (2 - β + 4 * δ)`. -/
theorem betaTrial_variationalQuotient (δ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    2 * variationalQuotient (baselineDiffusion δ) unitLogistic (betaTrial β) =
      (1 / 2) * β * (2 - β + 4 * δ) := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ2
  have h3β : 0 < 3 - β := by linarith
  have hβp2 : 0 < β + 2 := by linarith
  let f₁ : ℝ → ℝ := fun u ↦ u ^ ((3 - β) - 1) * (1 - u) ^ ((β + 2) - 1)
  let f₂ : ℝ → ℝ := fun u ↦ δ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((β + 2) - 1))
  have hint_f₁ : IntervalIntegrable f₁ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h3β, hβp2⟩
  have hint_f₂ : IntervalIntegrable f₂ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h2β, hβp2⟩).const_mul δ
  have hnum_congr :
      (∫ u in (0 : ℝ)..1, unitLogistic u * baselineDiffusion δ u / betaTrial β u) =
        ∫ u in (0 : ℝ)..1, (f₁ u + f₂ u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    rw [betaTrial_eq_rpow_mul hu]
    unfold baselineDiffusion
    rw [unitLogistic_def]
    dsimp only [f₁, f₂]
    have hu_rpow2 : u * u ^ (-β) = u ^ ((2 - β) - 1) := by
      calc
        u * u ^ (-β) = u ^ (1 : ℝ) * u ^ (-β) := by rw [Real.rpow_one]
        _ = u ^ (1 + -β) := (Real.rpow_add hu_pos 1 (-β)).symm
        _ = u ^ ((2 - β) - 1) := by ring_nf
    have hu_rpow1 : u * (u * u ^ (-β)) = u ^ ((3 - β) - 1) := by
      calc
        u * (u * u ^ (-β)) = u ^ (1 : ℝ) * u ^ ((2 - β) - 1) := by
          rw [hu_rpow2, Real.rpow_one]
        _ = u ^ (1 + ((2 - β) - 1)) := (Real.rpow_add hu_pos 1 ((2 - β) - 1)).symm
        _ = u ^ ((3 - β) - 1) := by ring_nf
    have h1u_rpow : (1 - u) * (1 - u) ^ β = (1 - u) ^ ((β + 2) - 1) := by
      calc
        (1 - u) * (1 - u) ^ β = (1 - u) ^ (1 : ℝ) * (1 - u) ^ β := by rw [Real.rpow_one]
        _ = (1 - u) ^ (1 + β) := (Real.rpow_add h1u_pos 1 β).symm
        _ = (1 - u) ^ ((β + 2) - 1) := by ring_nf
    have heq : u * (1 - u) * (u + δ) / (u ^ β * (1 - u) ^ (-β)) =
        u * (u * u ^ (-β)) * ((1 - u) * (1 - u) ^ β) +
          δ * ((u * u ^ (-β)) * ((1 - u) * (1 - u) ^ β)) := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hu_pos.le,
        ← Real.rpow_neg h1u_pos.le, neg_neg]
      ring
    rw [heq, hu_rpow1, hu_rpow2, h1u_rpow]
  have hnum_eval :
      (∫ u in (0 : ℝ)..1, unitLogistic u * baselineDiffusion δ u / betaTrial β u) =
        ((2 - β + 4 * δ) / 24) * (Real.Gamma (2 - β) * Real.Gamma (β + 2)) := by
    rw [hnum_congr, intervalIntegral.integral_add hint_f₁ hint_f₂,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div h3β hβp2]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div h2β hβp2]
    have hsum1 : (3 - β) + (β + 2) = 5 := by ring
    have hsum2 : (2 - β) + (β + 2) = 4 := by ring
    have hg3 : Real.Gamma (3 - β) = (2 - β) * Real.Gamma (2 - β) := by
      rw [show 3 - β = (2 - β) + 1 by ring, Real.Gamma_add_one h2β.ne']
    rw [hsum1, hsum2, hg3, gamma_five_eq, gamma_four_eq]
    ring
  have hden_congr :
      (∫ u in (0 : ℝ)..1, 1 / deriv (betaTrial β) u) =
        ∫ u in (0 : ℝ)..1, (1 / β) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((β + 2) - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [betaTrial_deriv β hu, one_div, mul_inv, mul_inv, ← Real.rpow_neg hu.1.le,
      ← Real.rpow_neg (sub_pos.mpr hu.2).le, ← one_div]
    have he1 : -(β - 1) = (2 - β) - 1 := by ring
    have he2 : -(-β - 1) = (β + 2) - 1 := by ring
    rw [he1, he2]
    ring
  have hden_eval :
      (∫ u in (0 : ℝ)..1, 1 / deriv (betaTrial β) u) =
        (1 / (6 * β)) * (Real.Gamma (2 - β) * Real.Gamma (β + 2)) := by
    rw [hden_congr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.betaIntegral_eq_gamma_div h2β hβp2]
    have hsum : (2 - β) + (β + 2) = 4 := by ring
    rw [hsum, gamma_four_eq]
    ring
  rw [variationalQuotient_def, hnum_eval, hden_eval]
  have hg_ne : Real.Gamma (2 - β) * Real.Gamma (β + 2) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos h2β).ne' (Real.Gamma_pos_of_pos hβp2).ne'
  field_simp [hβ0.ne', hg_ne]
  ring

/-- **Supremum transition at `δ = 1 / 2`**:
`sup_{β ∈ (0, 2)} (1 / 4) * β * (2 - β + 4 * δ)` equals `(1 + 2 * δ) ^ 2 / 4` for
`0 ≤ δ < 1 / 2` (attained at `β = 1 + 2 * δ`) and `2 * δ` for `1 / 2 ≤ δ` (attained as
`β → 2⁻`). -/
theorem betaTrial_supremum_formula {δ : ℝ} (hδ : 0 ≤ δ) :
    sSup ((fun β ↦ (1 / 4) * β * (2 - β + 4 * δ)) '' Set.Ioo 0 2) =
      if δ < 1 / 2 then (1 + 2 * δ) ^ 2 / 4 else 2 * δ := by
  let S : Set ℝ := (fun β ↦ (1 / 4) * β * (2 - β + 4 * δ)) '' Set.Ioo 0 2
  have hS_ne : S.Nonempty := ⟨(1 / 4) * 1 * (2 - 1 + 4 * δ), 1, by norm_num, rfl⟩
  split_ifs with hlt
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hS_ne ?_ ?_
    · rintro _ ⟨β, _, rfl⟩
      have hsq : 0 ≤ (1 / 4 : ℝ) * (β - (1 + 2 * δ)) ^ 2 := by positivity
      linarith
    · intro w hw
      refine ⟨(1 + 2 * δ) ^ 2 / 4, ⟨1 + 2 * δ, ⟨by linarith, by linarith⟩, by ring⟩, hw⟩
  · push Not at hlt
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hS_ne ?_ ?_
    · rintro _ ⟨β, hβ, rfl⟩
      have h1 : 0 < 2 - β := sub_pos.mpr hβ.2
      have h2 : 0 < 4 * δ - β := by linarith [hβ.2]
      have hprod : 0 < (1 / 4 : ℝ) * (2 - β) * (4 * δ - β) := by positivity
      have hid : 2 * δ - (1 / 4) * β * (2 - β + 4 * δ) =
          (1 / 4) * (2 - β) * (4 * δ - β) := by ring
      linarith
    · intro w hw
      have hgap : 0 < 2 * δ - w := sub_pos.mpr hw
      have hden : 0 < δ + 1 := by linarith
      let ε : ℝ := min 1 ((2 * δ - w) / (δ + 1))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hgap hden)
      have hε_le_one : ε ≤ 1 := min_le_left _ _
      have hε_le_gap : ε ≤ (2 * δ - w) / (δ + 1) := min_le_right _ _
      let β : ℝ := 2 - ε
      refine ⟨(1 / 4) * β * (2 - β + 4 * δ), ⟨β, ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩,
        rfl⟩, ?_⟩
      have hfac1 : δ - 1 / 2 + ε / 4 < δ + 1 := by linarith
      have hfac2 : ε * (δ - 1 / 2 + ε / 4) ≤ ((2 * δ - w) / (δ + 1)) * (δ - 1 / 2 + ε / 4) :=
        mul_le_mul_of_nonneg_right hε_le_gap (by linarith)
      have hfac3 : ((2 * δ - w) / (δ + 1)) * (δ - 1 / 2 + ε / 4) <
          ((2 * δ - w) / (δ + 1)) * (δ + 1) :=
        mul_lt_mul_of_pos_left hfac1 (div_pos hgap hden)
      have hfac4 : ((2 * δ - w) / (δ + 1)) * (δ + 1) = 2 * δ - w := by
        field_simp [hden.ne']
      have hid : 2 * δ - (1 / 4) * β * (2 - β + 4 * δ) = ε * (δ - 1 / 2 + ε / 4) := by
        dsimp [β]
        ring
      linarith

/-- Selected wavespeed `c(δ)` for `D(u) = u + δ`: pushed speed `(1 + 2δ) / √2` for `δ < 1/2`
and linear speed `2 * √δ` for `δ ≥ 1/2`. -/
def baselineSelectedSpeed (δ : ℝ) : ℝ :=
  if δ < 1 / 2 then (1 + 2 * δ) / Real.sqrt 2 else 2 * Real.sqrt δ

/-- Definitional expansion of `baselineSelectedSpeed`. -/
theorem baselineSelectedSpeed_def (δ : ℝ) :
    baselineSelectedSpeed δ =
      if δ < 1 / 2 then (1 + 2 * δ) / Real.sqrt 2 else 2 * Real.sqrt δ := by
  unfold baselineSelectedSpeed; rfl

/-- Helper: integrability of `1 / deriv (betaTrial β)` on `0..1` for `0 < β < 2`. -/
private lemma betaTrial_inv_deriv_integrable {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    IntervalIntegrable (fun u ↦ 1 / deriv (betaTrial β) u) volume 0 1 := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ2
  have hβp2 : 0 < β + 2 := by linarith
  have hint_beta : IntervalIntegrable
      (fun u ↦ (1 / β) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((β + 2) - 1))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h2β, hβp2⟩).const_mul (1 / β)
  refine hint_beta.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine ae_iff.mpr ?_
  have hsub : {u : ℝ | ¬(u ∈ uIoc 0 1 →
      (1 / β) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((β + 2) - 1)) =
        1 / deriv (betaTrial β) u)} ⊆ {1} := by
    intro u hu
    simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le zero_le_one, mem_Ioc] at hu
    rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
    · exact mem_singleton 1
    · exfalso
      apply hu.2
      have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.1, hu1⟩
      rw [betaTrial_deriv β hu_ioo, one_div, one_div, mul_assoc, mul_inv, mul_inv,
        ← Real.rpow_neg hu_ioo.1.le, ← Real.rpow_neg (sub_pos.mpr hu_ioo.2).le]
      have he1 : -(β - 1) = (2 - β) - 1 := by ring
      have he2 : -(-β - 1) = (β + 2) - 1 := by ring
      rw [he1, he2]
  exact measure_mono_null hsub (measure_singleton 1)

/-- Helper: strict positivity of `∫ u in 0..1, 1 / deriv (betaTrial β) u` for `0 < β < 2`. -/
private lemma betaTrial_inv_deriv_integral_pos {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    0 < ∫ u in (0 : ℝ)..1, 1 / deriv (betaTrial β) u := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ2
  have hβp2 : 0 < β + 2 := by linarith
  have hden_congr :
      (∫ u in (0 : ℝ)..1, 1 / deriv (betaTrial β) u) =
        ∫ u in (0 : ℝ)..1, (1 / β) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((β + 2) - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [betaTrial_deriv β hu, one_div, one_div, mul_assoc, mul_inv, mul_inv,
      ← Real.rpow_neg hu.1.le, ← Real.rpow_neg (sub_pos.mpr hu.2).le]
    have he1 : -(β - 1) = (2 - β) - 1 := by ring
    have he2 : -(-β - 1) = (β + 2) - 1 := by ring
    rw [he1, he2]
  rw [hden_congr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    Real.betaIntegral_eq_gamma_div h2β hβp2]
  have hG1 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos h2β
  have hG2 : 0 < Real.Gamma (β + 2) := Real.Gamma_pos_of_pos hβp2
  have hG3 : 0 < Real.Gamma ((2 - β) + (β + 2)) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Helper: integrability of `unitLogistic * baselineDiffusion δ / betaTrial β` on `0..1` for
`0 < β < 2`. -/
private lemma betaTrial_numerator_integrable (δ : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    IntervalIntegrable
      (fun u ↦ unitLogistic u * baselineDiffusion δ u / betaTrial β u) volume 0 1 := by
  have h2β : 0 < 2 - β := sub_pos.mpr hβ2
  have h3β : 0 < 3 - β := by linarith
  have hβp2 : 0 < β + 2 := by linarith
  let f₁ : ℝ → ℝ := fun u ↦ u ^ ((3 - β) - 1) * (1 - u) ^ ((β + 2) - 1)
  let f₂ : ℝ → ℝ := fun u ↦ δ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((β + 2) - 1))
  have hint_f₁ : IntervalIntegrable f₁ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h3β, hβp2⟩
  have hint_f₂ : IntervalIntegrable f₂ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨h2β, hβp2⟩).const_mul δ
  refine (hint_f₁.add hint_f₂).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine ae_iff.mpr ?_
  have hsub : {u : ℝ | ¬(u ∈ uIoc 0 1 →
      f₁ u + f₂ u = unitLogistic u * baselineDiffusion δ u / betaTrial β u)} ⊆ {1} := by
    intro u hu
    simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le zero_le_one, mem_Ioc] at hu
    rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
    · exact mem_singleton 1
    · exfalso
      apply hu.2
      have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.1, hu1⟩
      have hu_pos : 0 < u := hu_ioo.1
      have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_ioo.2
      rw [betaTrial_eq_rpow_mul hu_ioo, unitLogistic_def]
      unfold baselineDiffusion
      dsimp only [f₁, f₂]
      have hu_rpow2 : u * u ^ (-β) = u ^ ((2 - β) - 1) := by
        calc
          u * u ^ (-β) = u ^ (1 : ℝ) * u ^ (-β) := by rw [Real.rpow_one]
          _ = u ^ (1 + -β) := (Real.rpow_add hu_pos 1 (-β)).symm
          _ = u ^ ((2 - β) - 1) := by ring_nf
      have hu_rpow1 : u * (u * u ^ (-β)) = u ^ ((3 - β) - 1) := by
        calc
          u * (u * u ^ (-β)) = u ^ (1 : ℝ) * u ^ ((2 - β) - 1) := by
            rw [hu_rpow2, Real.rpow_one]
          _ = u ^ (1 + ((2 - β) - 1)) := (Real.rpow_add hu_pos 1 ((2 - β) - 1)).symm
          _ = u ^ ((3 - β) - 1) := by ring_nf
      have h1u_rpow : (1 - u) * (1 - u) ^ β = (1 - u) ^ ((β + 2) - 1) := by
        calc
          (1 - u) * (1 - u) ^ β = (1 - u) ^ (1 : ℝ) * (1 - u) ^ β := by rw [Real.rpow_one]
          _ = (1 - u) ^ (1 + β) := (Real.rpow_add h1u_pos 1 β).symm
          _ = (1 - u) ^ ((β + 2) - 1) := by ring_nf
      have heq : u * (1 - u) * (u + δ) / (u ^ β * (1 - u) ^ (-β)) =
          u * (u * u ^ (-β)) * ((1 - u) * (1 - u) ^ β) +
            δ * ((u * u ^ (-β)) * ((1 - u) * (1 - u) ^ β)) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hu_pos.le,
          ← Real.rpow_neg h1u_pos.le, neg_neg]
        ring
      rw [heq, hu_rpow1, hu_rpow2, h1u_rpow]
  exact measure_mono_null hsub (measure_singleton 1)

/-- **Baseline variational speed lower bound (Eq. 18)**: for `δ ≥ 0`, any solution `(c, V)` of
`IsReducedPhaseODE (baselineDiffusion δ) unitLogistic c V (Set.Ioo 0 1)` admissible against the
`betaTrial β` (`β ∈ (0, 2)`) family satisfies `(1 / 2) * c ^ 2 ≥ (1 + 2 * δ)^2 / 4` when
`δ < 1 / 2` and `(1 / 2) * c ^ 2 ≥ 2 * δ` when `1 / 2 ≤ δ`; equivalently, for `0 ≤ c`,
`baselineSelectedSpeed δ ≤ c`. -/
theorem baseline_variational_speed_lower_bound {δ c : ℝ} {V : ℝ → ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hODE : IsReducedPhaseODE (baselineDiffusion δ) unitLogistic c V (Set.Ioo 0 1))
    (hDV : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun w ↦ baselineDiffusion δ w * V w)
        (deriv (fun w ↦ baselineDiffusion δ w * V w) u) u)
    (hint_phi : ∀ β ∈ Set.Ioo (0 : ℝ) 2, IntervalIntegrable
      (fun u ↦ variationalIntegrandPhi (baselineDiffusion δ) (betaTrial β) c u (V u)) volume 0 1)
    (hbdy₀ : ∀ β ∈ Set.Ioo (0 : ℝ) 2,
      Tendsto (fun u ↦ (baselineDiffusion δ u * V u) ^ 2 / betaTrial β u) (𝓝[>] 0) (𝓝 0))
    (hbdy₁ : ∀ β ∈ Set.Ioo (0 : ℝ) 2,
      Tendsto (fun u ↦ (baselineDiffusion δ u * V u) ^ 2 / betaTrial β u) (𝓝[<] 1) (𝓝 0)) :
    (if δ < 1 / 2 then (1 + 2 * δ) ^ 2 / 4 else 2 * δ) ≤ (1 / 2) * c ^ 2 ∧
      baselineSelectedSpeed δ ≤ c := by
  have hbound_beta : ∀ β ∈ Set.Ioo (0 : ℝ) 2, (1 / 4) * β * (2 - β + 4 * δ) ≤ (1 / 2) * c ^ 2 := by
    intro β hβ
    have hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (betaTrial β) (deriv (betaTrial β) u) u := fun u hu ↦ by
      have hd := betaTrial_hasDerivAt β hu
      rw [hd.deriv]
      exact hd
    have hs_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, betaTrial β u ≠ 0 := fun u hu ↦ by
      rw [betaTrial_eq_rpow_mul hu]
      exact mul_ne_zero (Real.rpow_pos_of_pos hu.1 _).ne'
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).ne'
    have hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (betaTrial β) u := fun u hu ↦ by
      rw [betaTrial_deriv β hu]
      exact mul_pos (mul_pos hβ.1 (Real.rpow_pos_of_pos hu.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
    have hlb := variational_speed_lower_bound hODE hDV hs_diff hs_ne hs_pos
      (betaTrial_numerator_integrable δ hβ.1 hβ.2) (hint_phi β hβ)
      (betaTrial_inv_deriv_integrable hβ.1 hβ.2) (betaTrial_inv_deriv_integral_pos hβ.1 hβ.2)
      (hbdy₀ β hβ) (hbdy₁ β hβ)
    rw [betaTrial_variationalQuotient δ hβ.1 hβ.2] at hlb
    linarith
  have hsup_le : sSup ((fun β ↦ (1 / 4) * β * (2 - β + 4 * δ)) '' Set.Ioo 0 2) ≤
      (1 / 2) * c ^ 2 := by
    refine csSup_le ⟨(1 / 4) * 1 * (2 - 1 + 4 * δ), 1, by norm_num, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact hbound_beta β hβ
  rw [betaTrial_supremum_formula hδ] at hsup_le
  refine ⟨hsup_le, ?_⟩
  rw [baselineSelectedSpeed_def]
  split_ifs with hlt
  · have hsup_hlt : (1 + 2 * δ) ^ 2 / 4 ≤ (1 / 2) * c ^ 2 := by
      rwa [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))] at hsup_le
    have hsq : ((1 + 2 * δ) / Real.sqrt 2) ^ 2 ≤ c ^ 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      linarith
    have hnonneg : 0 ≤ (1 + 2 * δ) / Real.sqrt 2 := by positivity
    nlinarith
  · have hsup_nlt : 2 * δ ≤ (1 / 2) * c ^ 2 := by
      rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))] at hsup_le
    have hsq : (2 * Real.sqrt δ) ^ 2 ≤ c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ]
      linarith
    have hnonneg : 0 ≤ 2 * Real.sqrt δ := by positivity
    nlinarith

/-- Exact phase-plane trajectory `V(u) = u * (1 - u) / (√2 * (u + δ))` for `D(u) = u + δ` at
speed `c = (1 + 2 * δ) / √2`. -/
def baselineExactV (δ u : ℝ) : ℝ := u * (1 - u) / (Real.sqrt 2 * (u + δ))

/-- Definitional expansion of `baselineExactV`. -/
theorem baselineExactV_def (δ u : ℝ) :
    baselineExactV δ u = u * (1 - u) / (Real.sqrt 2 * (u + δ)) := by
  unfold baselineExactV; rfl

/-- **Exact phase-plane solution**: for every `δ ≥ 0`, `baselineExactV δ` solves the reduced
phase-plane ODE on `(0, 1)` with diffusion `D(u) = u + δ`, unit logistic growth, and speed
`c = (1 + 2 * δ) / √2`. -/
theorem baselineExactV_solves_ode {δ : ℝ} (hδ : 0 ≤ δ) :
    IsReducedPhaseODE (baselineDiffusion δ) unitLogistic
      ((1 + 2 * δ) / Real.sqrt 2) (baselineExactV δ) (Set.Ioo 0 1) := by
  rw [isReducedPhaseODE_def]
  intro u hu
  have huδ_pos : 0 < u + δ := add_pos_of_pos_of_nonneg hu.1 hδ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcongr : (fun w ↦ baselineDiffusion δ w * baselineExactV δ w) =ᶠ[𝓝 u]
      (fun w ↦ w * (1 - w) / Real.sqrt 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
    have hwδ : w + δ ≠ 0 := (add_pos_of_pos_of_nonneg hw.1 hδ).ne'
    unfold baselineDiffusion baselineExactV
    field_simp [hwδ, hsqrt2]
  have hderiv_simple :
      HasDerivAt (fun w : ℝ ↦ w * (1 - w) / Real.sqrt 2) ((1 - 2 * u) / Real.sqrt 2) u := by
    have hnum : HasDerivAt (fun w : ℝ ↦ w * (1 - w)) (1 - 2 * u) u := by
      have h0 : HasDerivAt unitLogistic (1 - 2 * u) u := hasDerivAt_unitLogistic u
      have hfn : unitLogistic = fun w : ℝ ↦ w * (1 - w) := by
        ext w; exact unitLogistic_def w
      rwa [hfn] at h0
    exact hnum.div_const (Real.sqrt 2)
  have hderiv : deriv (fun w ↦ baselineDiffusion δ w * baselineExactV δ w) u =
      (1 - 2 * u) / Real.sqrt 2 :=
    (hderiv_simple.congr_of_eventuallyEq hcongr).deriv
  rw [hderiv]
  unfold baselineExactV
  rw [unitLogistic_def]
  have h1 : (u * (1 - u) / (Real.sqrt 2 * (u + δ))) * ((1 - 2 * u) / Real.sqrt 2) -
      (1 + 2 * δ) / Real.sqrt 2 * (u * (1 - u) / (Real.sqrt 2 * (u + δ))) + u * (1 - u) =
      u * (1 - u) * ((1 - 2 * u) - (1 + 2 * δ) + Real.sqrt 2 ^ 2 * (u + δ)) /
        (Real.sqrt 2 ^ 2 * (u + δ)) := by
    field_simp [hsqrt2, huδ_pos.ne']
  rw [h1, hsqrt2_sq]
  ring

/-- **Variational maximizer match**: for `0 ≤ δ < 1 / 2` and `u ∈ (0, 1)`, `baselineExactV δ u`
equals the pointwise variational maximizer `v_max(u)` for the optimal Beta-trial exponent
`β = 1 + 2 * δ` and speed `c = (1 + 2 * δ) / √2`. -/
theorem baselineExactV_eq_variationalMaximizerV {δ u : ℝ} (hδ : 0 ≤ δ)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    baselineExactV δ u =
      variationalMaximizerV (baselineDiffusion δ) (betaTrial (1 + 2 * δ))
        ((1 + 2 * δ) / Real.sqrt 2) u := by
  have hu_pos : 0 < u := hu.1
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have huδ_pos : 0 < u + δ := add_pos_of_pos_of_nonneg hu_pos hδ
  have hβ_pos : 0 < 1 + 2 * δ := by linarith
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  unfold baselineExactV baselineDiffusion
  rw [variationalMaximizerV_def, betaTrial_eq_rpow_mul hu, betaTrial_deriv (1 + 2 * δ) hu]
  have hu_pow : u ^ (1 + 2 * δ) = u ^ ((1 + 2 * δ) - 1) * u := by
    conv_lhs =>
      rw [show (1 + 2 * δ : ℝ) = ((1 + 2 * δ) - 1) + 1 by ring, Real.rpow_add hu_pos,
        Real.rpow_one]
  have h1u_pow : (1 - u) ^ (-(1 + 2 * δ)) = (1 - u) ^ (-(1 + 2 * δ) - 1) * (1 - u) := by
    conv_lhs =>
      rw [show -(1 + 2 * δ : ℝ) = (-(1 + 2 * δ) - 1) + 1 by ring, Real.rpow_add h1u_pos,
        Real.rpow_one]
  rw [hu_pow, h1u_pow]
  have hu_ne : u ^ ((1 + 2 * δ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hu_pos _).ne'
  have h1u_ne : (1 - u) ^ (-(1 + 2 * δ) - 1) ≠ 0 := (Real.rpow_pos_of_pos h1u_pos _).ne'
  field_simp [hsqrt2, huδ_pos.ne', hβ_pos.ne', hu_ne, h1u_ne]

/-- **Tightness of the variational speed bound for `0 ≤ δ < 1 / 2`**: the exact phase-plane
trajectory `baselineExactV δ` and optimal trial `betaTrial (1 + 2 * δ)` satisfy every hypothesis
of `optimal_trial_ode_achieves_bound` and attain
`2 * variationalQuotient (baselineDiffusion δ) unitLogistic (betaTrial (1 + 2 * δ)) =
  ((1 + 2 * δ) / √2) ^ 2`. -/
theorem baselineExactV_achieves_variational_bound {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1 / 2) :
    2 * variationalQuotient (baselineDiffusion δ) unitLogistic (betaTrial (1 + 2 * δ)) =
      ((1 + 2 * δ) / Real.sqrt 2) ^ 2 := by
  set β : ℝ := 1 + 2 * δ
  set c : ℝ := (1 + 2 * δ) / Real.sqrt 2
  have hβ0 : 0 < β := by linarith
  have hβ2 : β < 2 := by linarith
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hDV : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun w ↦ baselineDiffusion δ w * baselineExactV δ w)
        (deriv (fun w ↦ baselineDiffusion δ w * baselineExactV δ w) u) u := by
    intro u hu
    have hcongr : (fun w ↦ baselineDiffusion δ w * baselineExactV δ w) =ᶠ[𝓝 u]
        (fun w ↦ w * (1 - w) / Real.sqrt 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
      have hwδ : w + δ ≠ 0 := (add_pos_of_pos_of_nonneg hw.1 hδ₀).ne'
      unfold baselineDiffusion baselineExactV
      field_simp [hwδ, hsqrt2]
    have hnum : HasDerivAt (fun w : ℝ ↦ w * (1 - w) / Real.sqrt 2)
        ((1 - 2 * u) / Real.sqrt 2) u := by
      have h0 : HasDerivAt unitLogistic (1 - 2 * u) u := hasDerivAt_unitLogistic u
      have hfn : unitLogistic = fun w : ℝ ↦ w * (1 - w) := by ext w; exact unitLogistic_def w
      rw [hfn] at h0
      exact h0.div_const (Real.sqrt 2)
    have h0' := hnum.congr_of_eventuallyEq hcongr
    rw [h0'.deriv]
    exact h0'
  have hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (betaTrial β) (deriv (betaTrial β) u) u := fun u hu ↦ by
    have hd := betaTrial_hasDerivAt β hu
    rw [hd.deriv]
    exact hd
  have hs_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, betaTrial β u ≠ 0 := fun u hu ↦ by
    rw [betaTrial_eq_rpow_mul hu]
    exact mul_ne_zero (Real.rpow_pos_of_pos hu.1 _).ne'
      (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).ne'
  have hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (betaTrial β) u := fun u hu ↦ by
    rw [betaTrial_deriv β hu]
    exact mul_pos (mul_pos hβ0 (Real.rpow_pos_of_pos hu.1 _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
  have hD_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, baselineDiffusion δ u ≠ 0 := fun u hu ↦ by
    unfold baselineDiffusion
    linarith [hu.1]
  have hOpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      deriv (betaTrial β) u =
        c * betaTrial β u / (baselineDiffusion δ u * baselineExactV δ u) := by
    intro u hu
    have hmax := baselineExactV_eq_variationalMaximizerV hδ₀ hu
    have hV_ne : baselineExactV δ u ≠ 0 := by
      unfold baselineExactV
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have huδ : 0 < u + δ := add_pos_of_pos_of_nonneg hu.1 hδ₀
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hpos : 0 < u * (1 - u) / (Real.sqrt 2 * (u + δ)) := by
        exact div_pos (mul_pos hu.1 h1u) (mul_pos hsqrt2_pos huδ)
      exact hpos.ne'
    rw [variationalMaximizerV_def] at hmax
    have huδ : baselineDiffusion δ u ≠ 0 := hD_ne u hu
    have hmul2 : baselineExactV δ u * (deriv (betaTrial β) u * baselineDiffusion δ u) =
        c * betaTrial β u :=
      (eq_div_iff (mul_ne_zero (hs_pos u hu).ne' huδ)).mp hmax
    rw [eq_div_iff (mul_ne_zero huδ hV_ne)]
    linarith
  have hint_phi : IntervalIntegrable (fun u ↦ variationalIntegrandPhi (baselineDiffusion δ)
      (betaTrial β) c u (baselineExactV δ u)) volume 0 1 := by
    refine ((betaTrial_inv_deriv_integrable hβ0 hβ2).const_mul (c ^ 2 / 2)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine ae_iff.mpr ?_
    have hsub : {u : ℝ | ¬(u ∈ uIoc 0 1 →
        (c ^ 2 / 2) * (1 / deriv (betaTrial β) u) =
          variationalIntegrandPhi (baselineDiffusion δ) (betaTrial β) c u
            (baselineExactV δ u))} ⊆ {1} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, not_imp, uIoc_of_le zero_le_one, mem_Ioc] at hu
      rcases eq_or_lt_of_le hu.1.2 with rfl | hu1
      · exact mem_singleton 1
      · exfalso
        apply hu.2
        have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.1, hu1⟩
        have hphi := (variationalIntegrandPhi_eq_iff (baselineExactV δ u) (hs_ne u hu_ioo)
          (hs_pos u hu_ioo) (hD_ne u hu_ioo)).mpr
            (baselineExactV_eq_variationalMaximizerV hδ₀ hu_ioo)
        rw [hphi]
        ring
    exact measure_mono_null hsub (measure_singleton 1)
  have hflux_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (baselineDiffusion δ u * baselineExactV δ u) ^ 2 / betaTrial β u =
        (1 / 2) * u ^ (2 - β) * (1 - u) ^ (2 + β) := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have huδ : baselineDiffusion δ u ≠ 0 := hD_ne u hu
    unfold baselineDiffusion baselineExactV
    rw [betaTrial_eq_rpow_mul hu]
    have hsq2 : ((u + δ) * (u * (1 - u) / (Real.sqrt 2 * (u + δ)))) ^ 2 =
        (u ^ 2 * (1 - u) ^ 2) / 2 := by
      have hid : (u + δ) * (u * (1 - u) / (Real.sqrt 2 * (u + δ))) = u * (1 - u) / Real.sqrt 2 := by
        field_simp [huδ, hsqrt2]
      rw [hid, div_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hsq2, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hu_pos.le, ← Real.rpow_neg h1u_pos.le,
      neg_neg]
    have hu2 : u ^ 2 * u ^ (-β) = u ^ (2 - β) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]
      ring_nf
    have h1u2 : (1 - u) ^ 2 * (1 - u) ^ β = (1 - u) ^ (2 + β) := by
      rw [← Real.rpow_natCast (1 - u) 2, ← Real.rpow_add h1u_pos]
      ring_nf
    calc
      u ^ 2 * (1 - u) ^ 2 / 2 * (u ^ (-β) * (1 - u) ^ β)
        = (1 / 2) * (u ^ 2 * u ^ (-β)) * ((1 - u) ^ 2 * (1 - u) ^ β) := by ring
      _ = (1 / 2) * u ^ (2 - β) * (1 - u) ^ (2 + β) := by rw [hu2, h1u2]
  have hbdy₀ : Tendsto (fun u ↦ (baselineDiffusion δ u * baselineExactV δ u) ^ 2 / betaTrial β u)
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ ↦ (1 / 2) * u ^ (2 - β) * (1 - u) ^ (2 + β)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (2 - β)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ ↦ u ^ (2 - β)) 0 :=
          continuousAt_id.rpow continuousAt_const (Or.inr (sub_pos.mpr hβ2))
        have ht0 : Tendsto (fun u : ℝ ↦ u ^ (2 - β)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (2 - β))) := hc.tendsto
        rw [Real.zero_rpow (sub_pos.mpr hβ2).ne'] at ht0
        exact ht0.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (2 + β)) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ (2 + β)) 0 :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
        have ht0 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (2 + β)) (𝓝 0) (𝓝 ((1 - 0 : ℝ) ^ (2 + β))) :=
          hc.tendsto
        rw [sub_zero, Real.one_rpow] at ht0
        exact ht0.mono_left nhdsWithin_le_nhds
      have hmul := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h1).mul h2
      simpa using hmul
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact (hflux_eq u hu).symm
  have hbdy₁ : Tendsto (fun u ↦ (baselineDiffusion δ u * baselineExactV δ u) ^ 2 / betaTrial β u)
      (𝓝[<] 1) (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ ↦ (1 / 2) * u ^ (2 - β) * (1 - u) ^ (2 + β)) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (2 - β)) (𝓝[<] 1) (𝓝 1) := by
        have hc : ContinuousAt (fun u : ℝ ↦ u ^ (2 - β)) 1 :=
          continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)
        have ht1 : Tendsto (fun u : ℝ ↦ u ^ (2 - β)) (𝓝 1) (𝓝 ((1 : ℝ) ^ (2 - β))) := hc.tendsto
        rw [Real.one_rpow] at ht1
        exact ht1.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (2 + β)) (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ (2 + β)) 1 :=
          (continuousAt_const.sub continuousAt_id).rpow continuousAt_const (Or.inr (by linarith))
        have ht1 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (2 + β)) (𝓝 1) (𝓝 ((1 - 1 : ℝ) ^ (2 + β))) :=
          hc.tendsto
        rw [sub_self, Real.zero_rpow (by linarith)] at ht1
        exact ht1.mono_left nhdsWithin_le_nhds
      have hmul := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h1).mul h2
      simpa using hmul
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (hflux_eq u hu).symm
  exact optimal_trial_ode_achieves_bound (baselineExactV_solves_ode hδ₀) hDV hs_diff hs_ne hs_pos
    hD_ne hOpt (betaTrial_numerator_integrable δ hβ0 hβ2) hint_phi
    (betaTrial_inv_deriv_integral_pos hβ0 hβ2).ne' hbdy₀ hbdy₁

/-- Implicit wavefront profile `z(u) = √2 * ((1 + δ) * log(1 - u) - δ * log(u) + log(2))`
satisfying `z(1/2) = 0` and `dz/du = -1 / V(u)`. -/
def baselineWaveInverse (δ u : ℝ) : ℝ :=
  Real.sqrt 2 * ((1 + δ) * Real.log (1 - u) - δ * Real.log u + Real.log 2)

/-- Definitional expansion of `baselineWaveInverse`. -/
theorem baselineWaveInverse_def (δ u : ℝ) :
    baselineWaveInverse δ u =
      Real.sqrt 2 * ((1 + δ) * Real.log (1 - u) - δ * Real.log u + Real.log 2) := by
  unfold baselineWaveInverse; rfl

/-- Normalization `z(1 / 2) = 0` of the implicit wavefront profile. -/
theorem baselineWaveInverse_half (δ : ℝ) : baselineWaveInverse δ (1 / 2) = 0 := by
  unfold baselineWaveInverse
  have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  have hhalf' : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
  rw [hhalf, hhalf', Real.log_inv]
  ring

/-- Derivative of the implicit wavefront profile `z(u)` on `(0, 1)`:
`dz/du = -1 / baselineExactV δ u`. -/
theorem baselineWaveInverse_hasDerivAt (δ : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (baselineWaveInverse δ) (-(1 / baselineExactV δ u)) u := by
  have hu_pos : 0 < u := hu.1
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1 : ℝ) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have hlog1 : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) ((1 - u)⁻¹ * (-1)) u :=
    (Real.hasDerivAt_log h1u_pos.ne').comp u hsub
  have hlog2 : HasDerivAt (fun w : ℝ ↦ Real.log w) u⁻¹ u :=
    Real.hasDerivAt_log hu_pos.ne'
  have hall : HasDerivAt (baselineWaveInverse δ)
      (Real.sqrt 2 * ((1 + δ) * ((1 - u)⁻¹ * (-1)) - δ * u⁻¹)) u :=
    (((hlog1.const_mul (1 + δ)).sub (hlog2.const_mul δ)).add_const (Real.log 2)).const_mul
      (Real.sqrt 2)
  convert hall using 1
  unfold baselineExactV
  field_simp [hu_pos.ne', h1u_pos.ne']
  ring

/-- Exact sharp-fronted travelling wave `u(z) = max(0, 1 - (1 / 2) * exp(z / √2))` for
degenerate diffusion `D(u) = u` (`δ = 0`) moving at speed `c = 1 / √2`. -/
def sharpFrontZeroDelta (z : ℝ) : ℝ := max 0 (1 - (1 / 2) * Real.exp (z / Real.sqrt 2))

/-- Definitional expansion of `sharpFrontZeroDelta`. -/
theorem sharpFrontZeroDelta_def (z : ℝ) :
    sharpFrontZeroDelta z = max 0 (1 - (1 / 2) * Real.exp (z / Real.sqrt 2)) := by
  unfold sharpFrontZeroDelta; rfl

/-- Centering `u(0) = 1 / 2` of the sharp-fronted wave at `δ = 0`. -/
@[simp, grind =]
theorem sharpFrontZeroDelta_zero : sharpFrontZeroDelta 0 = 1 / 2 := by
  simp only [sharpFrontZeroDelta, zero_div, Real.exp_zero, mul_one]
  norm_num

/-- Vanishing of the sharp-fronted wave ahead of the front edge `z ≥ √2 * log 2`. -/
theorem sharpFrontZeroDelta_eq_zero_of_ge {z : ℝ} (hz : Real.sqrt 2 * Real.log 2 ≤ z) :
    sharpFrontZeroDelta z = 0 := by
  unfold sharpFrontZeroDelta
  refine max_eq_left ?_
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiv : Real.log 2 ≤ z / Real.sqrt 2 := (le_div_iff₀ hsqrt2_pos).mpr (by linarith)
  have hexp : (2 : ℝ) ≤ Real.exp (z / Real.sqrt 2) := by
    simpa [Real.exp_log zero_lt_two] using Real.exp_le_exp.mpr hdiv
  linarith

/-- **Sharp-fronted travelling-wave ODE**: on the active support `z < √2 * log 2`,
`sharpFrontZeroDelta` solves `IsTravellingWaveODE` for `D(u) = u` (`δ = 0`), unit logistic
growth, and speed `c = 1 / √2`. -/
theorem sharpFrontZeroDelta_solves_ode :
    IsTravellingWaveODE (baselineDiffusion 0) unitLogistic (1 / Real.sqrt 2)
      sharpFrontZeroDelta (Set.Iio (Real.sqrt 2 * Real.log 2)) := by
  rw [isTravellingWaveODE_def _ _ _ _ _]
  intro z hz
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let smoothU : ℝ → ℝ := fun w ↦ 1 - (1 / 2) * Real.exp (w / Real.sqrt 2)
  have hs_pos_on : ∀ w ∈ Set.Iio (Real.sqrt 2 * Real.log 2), 0 < smoothU w := by
    intro w hw
    have hw_lt : w < Real.sqrt 2 * Real.log 2 := hw
    have hdiv : w / Real.sqrt 2 < Real.log 2 :=
      (div_lt_iff₀ hsqrt2_pos).mpr (by linarith)
    have hexp : Real.exp (w / Real.sqrt 2) < 2 := by
      simpa [Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hdiv
    dsimp [smoothU]
    linarith
  have hcongr : sharpFrontZeroDelta =ᶠ[𝓝 z] smoothU := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with w hw
    unfold sharpFrontZeroDelta
    exact max_eq_right (hs_pos_on w hw).le
  have hd1_smooth : ∀ w : ℝ, HasDerivAt smoothU
      (-(1 / (2 * Real.sqrt 2)) * Real.exp (w / Real.sqrt 2)) w := by
    intro w
    have hw_div : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt 2) ((Real.sqrt 2)⁻¹) w := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id w).mul_const ((Real.sqrt 2)⁻¹)
    have hexp := (Real.hasDerivAt_exp (w / Real.sqrt 2)).comp w hw_div
    change HasDerivAt (fun t : ℝ ↦ Real.exp (t / Real.sqrt 2))
      (Real.exp (w / Real.sqrt 2) * (Real.sqrt 2)⁻¹) w at hexp
    have hsub := (hasDerivAt_const w (1 : ℝ)).sub (hexp.const_mul (1 / 2 : ℝ))
    convert hsub using 1
    ring
  have hd1_eq : deriv sharpFrontZeroDelta =ᶠ[𝓝 z]
      (fun w ↦ -(1 / (2 * Real.sqrt 2)) * Real.exp (w / Real.sqrt 2)) := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with w hw
    have hcongr_w : sharpFrontZeroDelta =ᶠ[𝓝 w] smoothU := by
      filter_upwards [isOpen_Iio.mem_nhds hw] with t ht
      unfold sharpFrontZeroDelta
      exact max_eq_right (hs_pos_on t ht).le
    exact ((hd1_smooth w).congr_of_eventuallyEq hcongr_w).deriv
  have hd1_z : deriv sharpFrontZeroDelta z =
      -(1 / (2 * Real.sqrt 2)) * Real.exp (z / Real.sqrt 2) :=
    hd1_eq.eq_of_nhds
  have hd2_aux : HasDerivAt
      (fun w : ℝ ↦ -(1 / (2 * Real.sqrt 2)) * Real.exp (w / Real.sqrt 2))
      (-(1 / 4) * Real.exp (z / Real.sqrt 2)) z := by
    have hw_div : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt 2) ((Real.sqrt 2)⁻¹) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const ((Real.sqrt 2)⁻¹)
    have hexp := (Real.hasDerivAt_exp (z / Real.sqrt 2)).comp z hw_div
    change HasDerivAt (fun t : ℝ ↦ Real.exp (t / Real.sqrt 2))
      (Real.exp (z / Real.sqrt 2) * (Real.sqrt 2)⁻¹) z at hexp
    convert hexp.const_mul (-(1 / (2 * Real.sqrt 2))) using 1
    field_simp [hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  have hd2_z : deriv (deriv sharpFrontZeroDelta) z = -(1 / 4) * Real.exp (z / Real.sqrt 2) :=
    (hd2_aux.congr_of_eventuallyEq hd1_eq).deriv
  have hval_z : sharpFrontZeroDelta z = 1 - (1 / 2) * Real.exp (z / Real.sqrt 2) :=
    hcongr.eq_of_nhds
  rw [deriv_baselineDiffusion, hval_z, hd1_z, hd2_z]
  unfold baselineDiffusion
  rw [unitLogistic_def]
  have hsq_term : (-(1 / (2 * Real.sqrt 2)) * Real.exp (z / Real.sqrt 2)) ^ 2 =
      (1 / 8) * Real.exp (z / Real.sqrt 2) ^ 2 := by
    field_simp [hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  have hlin_term : (1 / Real.sqrt 2) * (-(1 / (2 * Real.sqrt 2)) * Real.exp (z / Real.sqrt 2)) =
      -(1 / 4) * Real.exp (z / Real.sqrt 2) := by
    field_simp [hsqrt2_ne]
    nlinarith [hsqrt2_sq]
  rw [hsq_term, hlin_term]
  ring

end Papers.arxiv_2407_07915
