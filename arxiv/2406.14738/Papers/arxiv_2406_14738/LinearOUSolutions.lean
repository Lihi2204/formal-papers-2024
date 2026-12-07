module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v2),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_2406_14738.Defs
public import TauCeti.Probability.BrownianMotion.Martingale

import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary

/-!
# Linear Ornstein–Uhlenbeck Solutions and Exact-Velocity Innovations

This module formalizes the explicit Ornstein–Uhlenbeck (OU) solution representations,
continuous-time and discrete-time innovation martingale characterizations for exact velocity
observations, velocity $L^2$-continuity helpers, and grid-based Brownian / integrated-Brownian
helpers from Section 2 of Jan Albrecht and Sebastian Reich, *Parameter estimation for partially
observed second-order diffusion processes* (`arXiv:2406.14738v2`).

## Main declarations

* `Papers.arxiv_2406_14738.gridTime`, `Papers.arxiv_2406_14738.zeroDriftVel`,
  `Papers.arxiv_2406_14738.zeroDriftPos`, `Papers.arxiv_2406_14738.isLinearOU_zeroDrift`,
  `Papers.arxiv_2406_14738.IsLinearOU.zero_drift_vel`,
  `Papers.arxiv_2406_14738.IsLinearOU.zero_drift_pos`: explicit zero-drift OU solutions and
  sample-path increment identities.
* `Papers.arxiv_2406_14738.ouVel`, `Papers.arxiv_2406_14738.ouPos`,
  `Papers.arxiv_2406_14738.isLinearOU_ouProcess`: general-drift OU solution constructed from
  `ProbabilityTheory.ornsteinUhlenbeckPathwise`.
* `Papers.arxiv_2406_14738.continuousInnovation_eq_of_isLinearOU`,
  `Papers.arxiv_2406_14738.martingale_continuousInnovation_at_opt`,
  `Papers.arxiv_2406_14738.integral_weightedInnovationDrift_eq_zero_iff`,
  `Papers.arxiv_2406_14738.weightedInnovationIntegral`,
  `Papers.arxiv_2406_14738.martingale_weightedInnovationIntegral_iff`,
  `Papers.arxiv_2406_14738.exists_wiener_filtered_ou_witness`: continuous-time innovation identity,
  martingale property at $\theta_\ast$, weighted-drift uniqueness, full martingale characterization
  of the weighted stochastic innovation integral, and canonical Wiener-space non-vacuity witness.
* `Papers.arxiv_2406_14738.integral_trueVelSGDSum_eq`,
  `Papers.arxiv_2406_14738.integral_trueVelSGDSum_eq_zero_iff`,
  `Papers.arxiv_2406_14738.tendsto_trueVelSGDSum`: exact finite-horizon expectation and zero-drift
  continuum limit of the discrete true-velocity SGD sum (see `TrueVelInnovationLimit` for the
  general-$\theta_\ast$, general-$U_0$ $L^1$ limit and martingale characterization).
* `Papers.arxiv_2406_14738.integral_sq_vel_sub_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.continuousOn_integral_sq`: quantitative $O(\tau)$
  velocity increment second-moment bound and continuity of $t \mapsto \mathbb{E}[(U_t^\dagger)^2]$.
* `Papers.arxiv_2406_14738.IsLinearOU.velHalfApprox_eq`,
  `Papers.arxiv_2406_14738.IsLinearOU.xiTilde_eq_brownian_decomp`,
  `Papers.arxiv_2406_14738.IsLinearOU.xiTilde_eq_integratedBrownian`: half-step velocity and
  second-order difference representations via Brownian and integrated Brownian increments.

## Source correspondence

* `draft_v1.tex`, Section 2:
  * Eq. (9) (line 116) and Eqs. (10)–(11) (lines 122–128): `zeroDriftVel`,
    `zeroDriftPos`, `isLinearOU_zeroDrift`, `IsLinearOU.zero_drift_vel`,
    `IsLinearOU.zero_drift_pos`, `ouVel`, `ouPos`, `isLinearOU_ouProcess`.
  * Eq. (12) (line 132) & Eq. (13) (line 140):
    `continuousInnovation_eq_of_isLinearOU`, `continuousInnovation_eq_of_eq_theta_star`,
    `martingale_continuousInnovation_at_opt`.
  * Eq. (14) (line 149): `weightedInnovationDrift_eq_zero_of_eq`,
    `integral_weightedInnovationDrift_eq_zero_iff`, `weightedInnovationIntegral`,
    `martingale_weightedInnovationIntegral_iff`, `exists_wiener_filtered_ou_witness` (with dummy
    index $\theta_t$ in the integrand on line 149 read as $\theta_s$ to match line 151).
  * Eq. (15) (line 155) & Eq. (16) (line 160):
    `integral_trueVelSGDSum_eq`, `integral_trueVelSGDSum_eq_zero_iff`, `tendsto_trueVelSGDSum`
    (general case in `TrueVelInnovationLimit`).
  * Eq. (17) (line 167), Eq. (21) (line 191), and Eq. (25) (line 219):
    `IsLinearOU.velHalfApprox_eq_timeAverage`, `IsLinearOU.velHalfApprox_eq`,
    `IsLinearOU.xiTilde_eq_brownian_decomp`, `IsLinearOU.xiTilde_eq_integratedBrownian`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators Real

namespace Papers.arxiv_2406_14738

section BrownianGridHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Nonnegative sample grid time $t_k = (k\tau)_+ \in \mathbb{R}_{\ge 0}$. -/
noncomputable def gridTime (τ : ℝ) (k : ℤ) : ℝ≥0 :=
  (sampleTime τ k).toNNReal

/-- Definitional expansion of `gridTime`. -/
theorem gridTime_def (τ : ℝ) (k : ℤ) : gridTime τ k = (sampleTime τ k).toNNReal := by
  rfl

theorem coe_gridTime {τ : ℝ} (hτ : 0 ≤ τ) {k : ℤ} (hk : 0 ≤ k) :
    (gridTime τ k : ℝ) = (k : ℝ) * τ := by
  rw [gridTime_def, Real.coe_toNNReal _ (sampleTime_nonneg hτ hk), sampleTime_def]

theorem gridTime_zero (τ : ℝ) : gridTime τ 0 = 0 := by
  rw [gridTime_def]
  exact NNReal.eq (by simp [sampleTime_def])

theorem gridTime_add_one {τ : ℝ} (hτ : 0 ≤ τ) {k : ℤ} (hk : 0 ≤ k) :
    gridTime τ (k + 1) = gridTime τ k + τ.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_add, coe_gridTime hτ (by omega), coe_gridTime hτ hk, Real.coe_toNNReal _ hτ]
  push_cast
  ring

theorem continuous_toNNReal_comp {B : ℝ≥0 → ℝ} (hBc : Continuous B) :
    Continuous (fun r : ℝ ↦ B r.toNNReal) :=
  hBc.comp continuous_real_toNNReal

theorem memLp2_eval {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  hB.toIsPreBrownianReal.memLp_eval t (p := 2) (by simp)

theorem memLp_eval_sub {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (t s : ℝ≥0) : MemLp (fun ω ↦ B t ω - B s ω) 2 P :=
  (memLp2_eval hB t).sub (memLp2_eval hB s)

theorem integral_add_sq {P : Measure Ω} {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂P =
      (∫ ω, (X ω) ^ 2 ∂P) + 2 * (∫ ω, X ω * Y ω ∂P) + (∫ ω, (Y ω) ^ 2 ∂P) := by
  have hXY : Integrable (fun ω ↦ 2 * (X ω * Y ω)) P := (hX.integrable_mul hY).const_mul 2
  rw [show (fun ω ↦ (X ω + Y ω) ^ 2) = fun ω ↦ ((X ω) ^ 2 + 2 * (X ω * Y ω)) + (Y ω) ^ 2 by
        ext ω; ring,
    MeasureTheory.integral_add (f := fun ω ↦ (X ω) ^ 2 + 2 * (X ω * Y ω))
      (g := fun ω ↦ (Y ω) ^ 2) (hX.integrable_sq.add hXY) hY.integrable_sq,
    MeasureTheory.integral_add (f := fun ω ↦ (X ω) ^ 2) (g := fun ω ↦ 2 * (X ω * Y ω))
      hX.integrable_sq hXY,
    integral_const_mul]

theorem integral_sub_sq {P : Measure Ω} {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂P =
      (∫ ω, (X ω) ^ 2 ∂P) - 2 * (∫ ω, X ω * Y ω ∂P) + (∫ ω, (Y ω) ^ 2 ∂P) := by
  have hXY : Integrable (fun ω ↦ 2 * (X ω * Y ω)) P := (hX.integrable_mul hY).const_mul 2
  rw [show (fun ω ↦ (X ω - Y ω) ^ 2) = fun ω ↦ ((X ω) ^ 2 - 2 * (X ω * Y ω)) + (Y ω) ^ 2 by
        ext ω; ring,
    MeasureTheory.integral_add (f := fun ω ↦ (X ω) ^ 2 - 2 * (X ω * Y ω))
      (g := fun ω ↦ (Y ω) ^ 2) (hX.integrable_sq.sub hXY) hY.integrable_sq,
    MeasureTheory.integral_sub (f := fun ω ↦ (X ω) ^ 2) (g := fun ω ↦ 2 * (X ω * Y ω))
      hX.integrable_sq hXY,
    integral_const_mul]

theorem integral_sub_const_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) - 2 * c * P[X] + c ^ 2 := by
  have hXc : Integrable (fun ω ↦ 2 * c * X ω) P := (hX.integrable one_le_two).const_mul (2 * c)
  rw [show (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ ((X ω) ^ 2 - 2 * c * X ω) + c ^ 2 by
        ext ω; ring,
    MeasureTheory.integral_add (f := fun ω ↦ (X ω) ^ 2 - 2 * c * X ω) (g := fun _ ↦ c ^ 2)
      (hX.integrable_sq.sub hXc) (integrable_const _),
    MeasureTheory.integral_sub (f := fun ω ↦ (X ω) ^ 2) (g := fun ω ↦ 2 * c * X ω)
      hX.integrable_sq hXc,
    integral_const_mul, integral_const, probReal_univ, one_smul]

theorem integral_add_two_sq_le {P : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂P ≤ 2 * (∫ ω, (X ω) ^ 2 ∂P) + 2 * (∫ ω, (Y ω) ^ 2 ∂P) := by
  have h2X := hX.integrable_sq.const_mul 2
  have h2Y := hY.integrable_sq.const_mul 2
  have h1 : ∫ ω, (X ω + Y ω) ^ 2 ∂P ≤ ∫ ω, (2 * (X ω) ^ 2 + 2 * (Y ω) ^ 2) ∂P :=
    integral_mono (hX.add hY).integrable_sq (h2X.add h2Y)
      fun ω ↦ by dsimp; nlinarith [sq_nonneg (X ω - Y ω)]
  have hadd : ∫ ω, (2 * (X ω) ^ 2 + 2 * (Y ω) ^ 2) ∂P =
      2 * (∫ ω, (X ω) ^ 2 ∂P) + 2 * (∫ ω, (Y ω) ^ 2 ∂P) := by
    rw [MeasureTheory.integral_add (f := fun ω ↦ 2 * (X ω) ^ 2) (g := fun ω ↦ 2 * (Y ω) ^ 2)
      h2X h2Y, integral_const_mul, integral_const_mul]
  exact h1.trans_eq hadd

theorem integral_mul_integratedBrownian_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (t : ℝ≥0) {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    {g : ℝ → ℝ} (hg : ∀ u ∈ uIcc (0 : ℝ) (t : ℝ), ∫ ω, Y ω * B u.toNNReal ω ∂P = g u) :
    ∫ ω, Y ω * integratedBrownian B t ω ∂P = ∫ u in (0 : ℝ)..(t : ℝ), g u := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Y_L2 : Lp ℝ 2 P := hY.toLp Y
  have hin : (∫ ω, Y ω * integratedBrownian B t ω ∂P) =
      (innerSL ℝ Y_L2) (∫ u in (0 : ℝ)..(t : ℝ), hB.toIsPreBrownianReal.toL2 u.toNNReal) := by
    rw [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hY.coeFn_toLp, hB.integratedBrownian_ae_eq_toL2_integral t] with ω h1 h2
    dsimp only [Y_L2]
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hin, ← (innerSL ℝ Y_L2).intervalIntegral_comp_comm
    (hB.toIsPreBrownianReal.continuous_toL2_toNNReal.intervalIntegrable 0 (t : ℝ))]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  change ⟪Y_L2, hB.toIsPreBrownianReal.toL2 u.toNNReal⟫_ℝ = g u
  rw [L2.inner_def, ← hg u hu]
  refine integral_congr_ae ?_
  filter_upwards [hY.coeFn_toLp, hB.toIsPreBrownianReal.coeFn_toL2 u.toNNReal] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem integral_brownian_mul {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (s t : ℝ≥0) : ∫ ω, B s ω * B t ω ∂P = min (s : ℝ) (t : ℝ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have h1 : (∫ ω, B s ω * B t ω ∂P) =
      ⟪hB.toIsPreBrownianReal.toL2 s, hB.toIsPreBrownianReal.toL2 t⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hB.toIsPreBrownianReal.coeFn_toL2 s,
      hB.toIsPreBrownianReal.coeFn_toL2 t] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, hB.toIsPreBrownianReal.inner_toL2, NNReal.coe_min]

theorem integral_mul_integratedBrownian {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (τ : ℝ≥0) :
    ∫ ω, B τ ω * integratedBrownian B τ ω ∂P = (τ : ℝ) ^ 2 / 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine (integral_mul_integratedBrownian_eq hB τ (memLp2_eval hB τ)
    (g := fun u ↦ u) fun u hu ↦ ?_).trans (by rw [integral_id]; ring)
  rw [uIcc_of_le (NNReal.coe_nonneg τ)] at hu
  rw [integral_brownian_mul hB τ u.toNNReal, Real.coe_toNNReal _ hu.1, min_eq_right hu.2]

theorem integral_mul_integratedBrownian_shift_eq_zero {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (t₀ τ : ℝ≥0) {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hind : ∀ u : ℝ≥0, IndepFun Y (fun ω ↦ B (t₀ + u) ω - B t₀ ω) P) :
    ∫ ω, Y ω * integratedBrownian (fun s ω' ↦ B (t₀ + s) ω' - B t₀ ω') τ ω ∂P = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Bs : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (t₀ + s) ω - B t₀ ω
  have hBs := hB.shift t₀
  rw [integral_mul_integratedBrownian_eq hBs τ hY (g := fun _ ↦ 0) fun u _ ↦ ?_,
    intervalIntegral.integral_zero]
  rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hind u.toNNReal)
      hY.aestronglyMeasurable (hBs.toIsPreBrownianReal.integrable_eval _).aestronglyMeasurable,
    hBs.toIsPreBrownianReal.integral_eval, mul_zero]

theorem intervalIntegral_sub_grid_eq (B : ℝ≥0 → Ω → ℝ) {τ : ℝ} (hτ : 0 < τ)
    {ω : Ω} (hBc : Continuous (B · ω)) {m : ℤ} (hm : 0 ≤ m) :
    (∫ r in sampleTime τ m..sampleTime τ (m + 1),
      (B r.toNNReal ω - B (sampleTime τ m).toNNReal ω)) =
      integratedBrownian B (gridTime τ (m + 1)) ω -
        integratedBrownian B (gridTime τ m) ω - τ * B (gridTime τ m) ω := by
  have hWc := continuous_toNNReal_comp hBc
  rw [intervalIntegral.integral_sub (hWc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    show sampleTime τ (m + 1) - sampleTime τ m = τ by
      rw [sampleTime_add_one τ m]; ring]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hWc.intervalIntegrable 0 (sampleTime τ m))
    (hWc.intervalIntegrable (sampleTime τ m) (sampleTime τ (m + 1)))
  have hI (k : ℤ) (hk : 0 ≤ k) :
      (∫ r in (0 : ℝ)..sampleTime τ k, B r.toNNReal ω) = integratedBrownian B (gridTime τ k) ω := by
    rw [integratedBrownian_apply, gridTime_def,
      Real.coe_toNNReal _ (sampleTime_nonneg hτ.le hk)]
  have h1 := hI (m + 1) (by omega)
  have h2 := hI m hm
  change (∫ r in sampleTime τ m..sampleTime τ (m + 1), B r.toNNReal ω) -
    τ * B (gridTime τ m) ω = _
  linarith [hadj, h1, h2]

theorem intervalIntegral_sub_eq_integratedBrownian_shift (B : ℝ≥0 → Ω → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {m : ℤ} (hm : 0 ≤ m) (ω : Ω) :
    (∫ t in sampleTime τ m..sampleTime τ (m + 1),
      (B t.toNNReal ω - B (sampleTime τ m).toNNReal ω)) =
      integratedBrownian (fun s ω' ↦ B (gridTime τ m + s) ω' - B (gridTime τ m) ω')
        τ.toNNReal ω := by
  have hsm : 0 ≤ sampleTime τ m := sampleTime_nonneg hτ hm
  rw [sampleTime_add_one]
  have hc := intervalIntegral.integral_comp_add_left
    (fun t : ℝ ↦ B t.toNNReal ω - B (sampleTime τ m).toNNReal ω) (sampleTime τ m) (a := 0) (b := τ)
  simp only [add_zero] at hc
  rw [← hc, integratedBrownian_apply, Real.coe_toNNReal _ hτ]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hτ] at hs
  have hnn : (sampleTime τ m + s).toNNReal = gridTime τ m + s.toNNReal := NNReal.eq <| by
    rw [Real.coe_toNNReal _ (add_nonneg hsm hs.1), NNReal.coe_add, coe_gridTime hτ hm,
      Real.coe_toNNReal _ hs.1, sampleTime_def]
  rw [hnn, gridTime_def]

end BrownianGridHelpers

/-! ### Part 1: Zero-drift and general-drift linear OU sample-path representations -/

section LinearOUSolutionTheory

variable {Ω : Type*}

/-- Explicit zero-drift Ornstein–Uhlenbeck velocity trajectory
$U_t = U_0 + \sqrt{\sigma}(W_t - W_0)$. -/
noncomputable def zeroDriftVel (U₀ : Ω → ℝ) (σ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  U₀ ω + Real.sqrt σ * (W t ω - W 0 ω)

/-- Definitional expansion of `zeroDriftVel`. -/
theorem zeroDriftVel_def (U₀ : Ω → ℝ) (σ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    zeroDriftVel U₀ σ W t ω = U₀ ω + Real.sqrt σ * (W t ω - W 0 ω) := by
  rfl

/-- Explicit zero-drift Ornstein–Uhlenbeck position trajectory
$X_t = X_0 + t U_0 + \sqrt{\sigma}\int_0^t (W_r - W_0)\,\mathrm{d}r$. -/
noncomputable def zeroDriftPos (X₀ U₀ : Ω → ℝ) (σ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  X₀ ω + t * U₀ ω + Real.sqrt σ * ∫ r in (0 : ℝ)..t, (W r ω - W 0 ω)

/-- Definitional expansion of `zeroDriftPos`. -/
theorem zeroDriftPos_def (X₀ U₀ : Ω → ℝ) (σ : ℝ) (W : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    zeroDriftPos X₀ U₀ σ W t ω =
      X₀ ω + t * U₀ ω + Real.sqrt σ * ∫ r in (0 : ℝ)..t, (W r ω - W 0 ω) := by
  rfl

/-- For any driving process `W` with continuous sample paths, `(W, zeroDriftPos, zeroDriftVel)`
solves the zero-drift linear OU system `IsLinearOU 0 σ`. -/
theorem isLinearOU_zeroDrift (X₀ U₀ : Ω → ℝ) (σ : ℝ) {W : ℝ → Ω → ℝ}
    (hWc : ∀ ω, Continuous (W · ω)) :
    IsLinearOU 0 σ W (zeroDriftPos X₀ U₀ σ W) (zeroDriftVel U₀ σ W) := by
  rw [isLinearOU_def]
  intro ω s t _ _
  have hw : Continuous (fun r : ℝ ↦ W r ω - W 0 ω) := (hWc ω).sub continuous_const
  refine ⟨?_, by simp only [zeroDriftVel_def, neg_zero, zero_mul, zero_add]; ring⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hw.intervalIntegrable 0 s) (hw.intervalIntegrable s t)
  simp only [zeroDriftPos_def, zeroDriftVel_def]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hw.intervalIntegrable s t).const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, ← hsplit]
  ring

/-- Velocity increment identity $U_t^\dagger = U_s^\dagger + \sqrt{\sigma}(W_t^\dagger -
W_s^\dagger)$ for any zero-drift linear OU solution. -/
theorem IsLinearOU.zero_drift_vel {σ : ℝ} {W X U : ℝ → Ω → ℝ} (hOU : IsLinearOU 0 σ W X U)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    U t ω = U s ω + Real.sqrt σ * (W t ω - W s ω) := by
  have h := ((isLinearOU_def 0 σ W X U).mp hOU ω s t hs hst).2
  simp only [neg_zero, zero_mul, zero_add] at h
  linarith

/-- Position increment identity $X_t^\dagger = X_s^\dagger + (t - s) U_s^\dagger +
\sqrt{\sigma}\int_s^t (W_r^\dagger - W_s^\dagger)\,\mathrm{d}r$ for a zero-drift linear OU
solution. -/
theorem IsLinearOU.zero_drift_pos {σ : ℝ} {W X U : ℝ → Ω → ℝ} (hOU : IsLinearOU 0 σ W X U)
    {ω : Ω} (hWc : Continuous (W · ω)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    X t ω = X s ω + (t - s) * U s ω + Real.sqrt σ * ∫ r in s..t, (W r ω - W s ω) := by
  have hx := ((isLinearOU_def 0 σ W X U).mp hOU ω s t hs hst).1
  have hcongr : (∫ r in s..t, U r ω) =
      ∫ r in s..t, (U s ω + Real.sqrt σ * (W r ω - W s ω)) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hst] at hr
      exact hOU.zero_drift_vel hs hr.1 ω
  rw [hcongr,
    intervalIntegral.integral_add (f := fun _ ↦ U s ω)
      (g := fun r ↦ Real.sqrt σ * (W r ω - W s ω))
      intervalIntegrable_const
      (((hWc.sub continuous_const).intervalIntegrable s t).const_mul _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul (f := fun r ↦ W r ω - W s ω)] at hx
  linarith

/-- General-drift linear Ornstein–Uhlenbeck velocity process built from Doob's pathwise
solution `ProbabilityTheory.ornsteinUhlenbeckPathwise`. -/
noncomputable def ouVel (θ_star σ u₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.ornsteinUhlenbeckPathwise θ_star 0 (Real.sqrt σ) u₀ B t.toNNReal ω

/-- Definitional expansion of `ouVel`. -/
theorem ouVel_def (θ_star σ u₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ouVel θ_star σ u₀ B t ω =
      ProbabilityTheory.ornsteinUhlenbeckPathwise θ_star 0 (Real.sqrt σ) u₀ B t.toNNReal ω := by
  rfl

/-- General-drift linear Ornstein–Uhlenbeck position process obtained by integrating `ouVel`
from initial position $x_0$. -/
noncomputable def ouPos (θ_star σ x₀ u₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  x₀ + ∫ r in (0 : ℝ)..t, ouVel θ_star σ u₀ B r ω

/-- Definitional expansion of `ouPos`. -/
theorem ouPos_def (θ_star σ x₀ u₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ouPos θ_star σ x₀ u₀ B t ω = x₀ + ∫ r in (0 : ℝ)..t, ouVel θ_star σ u₀ B r ω := by
  rfl

@[simp]
theorem ouVel_zero (θ_star σ u₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ouVel θ_star σ u₀ B 0 ω = u₀ := by
  rw [ouVel_def, Real.toNNReal_zero, ProbabilityTheory.ornsteinUhlenbeckPathwise_zero]

theorem continuous_ouVel (θ_star σ u₀ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous (B · ω)) : Continuous (fun t : ℝ ↦ ouVel θ_star σ u₀ B t ω) := by
  simp_rw [ouVel_def]
  exact (ProbabilityTheory.continuous_ornsteinUhlenbeckPathwise θ_star 0 (Real.sqrt σ) u₀ hBc).comp
    continuous_real_toNNReal

/-- Decomposition of `ouVel` into deterministic exponential decay from initial velocity `u₀` plus
the zero-initial-velocity OU fluctuation. -/
theorem ouVel_eq_exp_add_zero (θ_star σ u₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    ouVel θ_star σ u₀ B t ω =
      Real.exp (-θ_star * (t.toNNReal : ℝ)) * u₀ + ouVel θ_star σ 0 B t ω := by
  simp only [ouVel_def, ProbabilityTheory.ornsteinUhlenbeckPathwise_apply, sub_zero, zero_add]
  ring

/-- For any $\theta_\ast \in \mathbb{R}$, $\sigma \in \mathbb{R}$, and driving process `B` with
continuous sample paths, `(fun r ω ↦ B r.toNNReal ω, ouPos, ouVel)` solves `IsLinearOU θ_star σ`. -/
theorem isLinearOU_ouProcess (θ_star σ x₀ u₀ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hBc : ∀ ω, Continuous (B · ω)) :
    IsLinearOU θ_star σ (fun r ω ↦ B r.toNNReal ω)
      (ouPos θ_star σ x₀ u₀ B) (ouVel θ_star σ u₀ B) := by
  rw [isLinearOU_def]
  intro ω s t hs hst
  have huc : Continuous (fun r : ℝ ↦ ouVel θ_star σ u₀ B r ω) :=
    continuous_ouVel θ_star σ u₀ (hBc ω)
  have hpos : ouPos θ_star σ x₀ u₀ B t ω - ouPos θ_star σ x₀ u₀ B s ω =
      ∫ r in s..t, ouVel θ_star σ u₀ B r ω := by
    simp only [ouPos_def]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (huc.intervalIntegrable 0 s) (huc.intervalIntegrable s t)
    linarith
  refine ⟨hpos, ?_⟩
  have heq (r : ℝ) (hr : 0 ≤ r) :
      ouVel θ_star σ u₀ B r ω =
        u₀ - θ_star * (∫ u in (0 : ℝ)..r, ouVel θ_star σ u₀ B u ω) +
          Real.sqrt σ * (B r.toNNReal ω - B 0 ω) := by
    have hi := ProbabilityTheory.ornsteinUhlenbeckPathwise_eq_integral θ_star 0 (Real.sqrt σ) u₀
      (hBc ω) r.toNNReal
    rw [Real.coe_toNNReal _ hr] at hi
    simpa only [ouVel_def, sub_zero] using hi
  have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (huc.intervalIntegrable 0 s) (huc.intervalIntegrable s t)
  rw [heq t (hs.trans hst), heq s hs, ← hsub]
  ring

/-- Half-step finite-difference velocity equals the local time average on $[t_n, t_{n+1}]$ for
any solution of `IsLinearOU`. -/
theorem IsLinearOU.velHalfApprox_eq_timeAverage {θ_star σ : ℝ} {W X U : ℝ → Ω → ℝ}
    (hOU : IsLinearOU θ_star σ W X U) {τ : ℝ} (hτ : 0 ≤ τ) {n : ℤ} (hn : 0 ≤ n) (ω : Ω) :
    velHalfApprox (X · ω) τ n =
      (1 / τ) * ∫ t in sampleTime τ n..sampleTime τ (n + 1), U t ω := by
  have hX := ((isLinearOU_def θ_star σ W X U).mp hOU ω (sampleTime τ n) (sampleTime τ (n + 1))
    (sampleTime_nonneg hτ hn) (by rw [sampleTime_add_one]; linarith)).1
  exact Papers.arxiv_2406_14738.velHalfApprox_eq_timeAverage hX

/-- Half-step finite-difference velocity identity for a zero-drift linear OU process:
$\tilde U_{n+1/2} = U_{t_n}^\dagger +
\frac{\sqrt{\sigma}}{\tau}\int_{t_n}^{t_{n+1}}(W_t^\dagger - W_{t_n}^\dagger)\,\mathrm{d}t$. -/
theorem IsLinearOU.velHalfApprox_eq {σ : ℝ} {W X U : ℝ → Ω → ℝ} (hOU : IsLinearOU 0 σ W X U)
    {ω : Ω} (hWc : Continuous (W · ω)) {τ : ℝ} (hτ : 0 < τ) {n : ℤ} (hn : 0 ≤ n) :
    velHalfApprox (X · ω) τ n = U (sampleTime τ n) ω + (Real.sqrt σ / τ) *
      ∫ t in sampleTime τ n..sampleTime τ (n + 1), (W t ω - W (sampleTime τ n) ω) := by
  have hx := hOU.zero_drift_pos (t := sampleTime τ (n + 1)) hWc (sampleTime_nonneg hτ.le hn)
    (by rw [sampleTime_add_one τ n]; linarith)
  rw [show sampleTime τ (n + 1) - sampleTime τ n = τ by rw [sampleTime_add_one τ n]; ring] at hx
  rw [velHalfApprox_def, smul_eq_mul, hx]
  have := hτ.ne'
  field_simp
  ring

/-- Second-order half-step velocity difference decomposition for a zero-drift linear OU
solution. -/
theorem IsLinearOU.xiTilde_eq_brownian_decomp {σ : ℝ} (hσ : 0 < σ) {W X U : ℝ → Ω → ℝ}
    (hOU : IsLinearOU 0 σ W X U) {ω : Ω} (hWc : Continuous (W · ω)) {τ : ℝ} (hτ : 0 < τ)
    {n : ℤ} (hn : 1 ≤ n) :
    xiTilde (X · ω) σ τ n = (W (sampleTime τ n) ω - W (sampleTime τ (n - 1)) ω) / Real.sqrt τ +
      (1 / Real.sqrt τ) *
        (((∫ t in sampleTime τ n..sampleTime τ (n + 1), (W t ω - W (sampleTime τ n) ω)) -
          (∫ t in sampleTime τ (n - 1)..sampleTime τ n, (W t ω - W (sampleTime τ (n - 1)) ω))) /
            τ) := by
  have hu1 := hOU.velHalfApprox_eq hWc hτ (by omega : 0 ≤ n)
  have hu0 := hOU.velHalfApprox_eq hWc hτ (by omega : 0 ≤ n - 1)
  rw [sub_add_cancel] at hu0
  have hst : sampleTime τ (n - 1) ≤ sampleTime τ n := by
    have h1 := sampleTime_add_one τ (n - 1)
    rw [sub_add_cancel] at h1
    linarith
  have hvd := hOU.zero_drift_vel (sampleTime_nonneg hτ.le (by omega : 0 ≤ n - 1)) hst ω
  rw [xiTilde_def, hu1, hu0, Real.sqrt_mul hσ.le, hvd]
  have := (Real.sqrt_pos.mpr hσ).ne'
  have := (Real.sqrt_pos.mpr hτ).ne'
  field_simp
  ring

/-- Pathwise reduction of $\tilde\Xi_n$ to the second-order difference of `integratedBrownian`:
$\tilde\Xi_n = \frac{1}{\tau\sqrt{\tau}}(\mathcal{I}_{t_{n+1}} - 2\mathcal{I}_{t_n} +
\mathcal{I}_{t_{n-1}})$. -/
theorem IsLinearOU.xiTilde_eq_integratedBrownian {B : ℝ≥0 → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U)
    {ω : Ω} (hBc : Continuous (B · ω)) {τ : ℝ} (hτ : 0 < τ) {n : ℤ} (hn : 1 ≤ n) :
    xiTilde (X · ω) σ τ n = (1 / (τ * Real.sqrt τ)) *
      (integratedBrownian B (sampleTime τ (n + 1)).toNNReal ω -
        2 * integratedBrownian B (sampleTime τ n).toNNReal ω +
        integratedBrownian B (sampleTime τ (n - 1)).toNNReal ω) := by
  have hint1 := intervalIntegral_sub_grid_eq B hτ hBc (by omega : 0 ≤ n - 1)
  rw [sub_add_cancel] at hint1
  have hcongr (m : ℤ) :
      (∫ t in sampleTime τ m..sampleTime τ (m + 1), (W t ω - W (sampleTime τ m) ω)) =
        ∫ t in sampleTime τ m..sampleTime τ (m + 1),
          (B t.toNNReal ω - B (sampleTime τ m).toNNReal ω) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [hW, hW]
  have hcn1 := hcongr (n - 1)
  simp only [sub_add_cancel] at hcn1
  have hWc : Continuous (W · ω) := by
    simpa only [show (W · ω) = fun r ↦ B r.toNNReal ω from funext fun r ↦ hW r ω] using
      continuous_toNNReal_comp hBc
  rw [hOU.xiTilde_eq_brownian_decomp hσ hWc hτ hn, hcongr n, hcn1,
    intervalIntegral_sub_grid_eq B hτ hBc (by omega : 0 ≤ n), hint1, hW, hW]
  change (B (gridTime τ n) ω - B (gridTime τ (n - 1)) ω) / Real.sqrt τ + _ = _
  have := hτ.ne'
  have := (Real.sqrt_pos.mpr hτ).ne'
  field_simp
  simp only [gridTime_def]
  ring

theorem velHalfApprox_ae_eq_sum [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {k : ℤ} (hk : 0 ≤ k) :
    (fun ω ↦ velHalfApprox (X · ω) τ k) =ᵐ[P]
      fun ω ↦ U 0 ω + Real.sqrt σ * (B (gridTime τ k) ω - B 0 ω) + (Real.sqrt σ / τ) *
        integratedBrownian (fun s ω' ↦ B (gridTime τ k + s) ω' - B (gridTime τ k) ω')
          τ.toNNReal ω := by
  filter_upwards [hB.cont] with ω hBc
  have hWc : Continuous (W · ω) := by
    simpa only [show (W · ω) = fun r ↦ B r.toNNReal ω from funext fun r ↦ hW r ω] using
      continuous_toNNReal_comp hBc
  rw [hOU.velHalfApprox_eq hWc hτ hk, hOU.zero_drift_vel le_rfl (sampleTime_nonneg hτ.le hk) ω,
    ← intervalIntegral_sub_eq_integratedBrownian_shift B hτ.le hk ω]
  simp only [hW, Real.toNNReal_zero, gridTime_def]

theorem memLp_velHalfApprox [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0_mem : MemLp (U 0) 2 P) {k : ℤ} (hk : 0 ≤ k) :
    MemLp (fun ω ↦ velHalfApprox (X · ω) τ k) 2 P :=
  ((hU0_mem.add ((memLp_eval_sub hB (gridTime τ k) 0).const_mul (Real.sqrt σ))).add
    (((hB.shift (gridTime τ k)).memLp_integratedBrownian τ.toNNReal).const_mul
      (Real.sqrt σ / τ))).ae_eq (velHalfApprox_ae_eq_sum hB hτ hW hOU hk).symm

end LinearOUSolutionTheory

/-! ### Part 2: Continuous-time and discrete true-velocity innovation martingales -/

section InnovationMartingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Pathwise substitution of a linear OU velocity solution into the continuous-time innovation
integral yields `continuousInnovation`. -/
theorem continuousInnovation_eq_of_isLinearOU {θ : ℝ → ℝ} {θ_star σ : ℝ}
    {W X U : ℝ → Ω → ℝ} (hOU : IsLinearOU θ_star σ W X U) (ω : Ω) {t : ℝ} (ht : 0 ≤ t)
    (hIntθ : IntervalIntegrable (fun s ↦ θ s * U s ω) volume 0 t)
    (hIntU : IntervalIntegrable (fun s ↦ U s ω) volume 0 t) :
    (U t ω - U 0 ω + ∫ s in (0 : ℝ)..t, θ s * U s ω) =
      continuousInnovation θ θ_star σ (U · ω) (W · ω) t := by
  have hU := ((isLinearOU_def θ_star σ W X U).mp hOU ω 0 t le_rfl ht).2
  have hcongr : (fun s ↦ (θ s - θ_star) * U s ω) =
      fun s ↦ θ s * U s ω - θ_star * U s ω := by
    ext s; ring
  rw [continuousInnovation_def, hcongr,
    intervalIntegral.integral_sub hIntθ (hIntU.const_mul θ_star),
    intervalIntegral.integral_const_mul, hU]
  ring

/-- At $\theta_s = \theta_\ast$ on $[0, t]$, $I_t = \sqrt{\sigma}(W_t - W_0)$. -/
theorem continuousInnovation_eq_of_eq_theta_star {θ : ℝ → ℝ} {θ_star σ : ℝ} {U W : ℝ → ℝ} {t : ℝ}
    (hθ : ∀ s ∈ uIcc (0 : ℝ) t, θ s = θ_star) :
    continuousInnovation θ θ_star σ U W t = Real.sqrt σ * (W t - W 0) := by
  rw [continuousInnovation_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
    (fun s hs ↦ by simp [hθ s hs]), intervalIntegral.integral_zero, zero_add]

/-- When `B` is a pre-Brownian motion relative to `ℱ` and $\theta \equiv \theta_\ast$,
$I_t = \sqrt{\sigma}(B_t - B_0)$ is an `ℱ`-martingale. -/
theorem martingale_continuousInnovation_at_opt {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (θ_star σ : ℝ) (U : ℝ → Ω → ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ continuousInnovation (fun _ ↦ θ_star) θ_star σ
      (U · ω) (fun r ↦ B r.toNNReal ω) t) ℱ P := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  rw [show (fun (t : ℝ≥0) ω ↦ continuousInnovation (fun _ ↦ θ_star) θ_star σ
        (U · ω) (fun r ↦ B r.toNNReal ω) t) = fun (t : ℝ≥0) ω ↦ Real.sqrt σ * (B t ω - B 0 ω) by
    ext t ω; rw [continuousInnovation_eq_of_eq_theta_star (fun _ _ ↦ rfl)]; simp]
  have hB0 : ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (B 0) := fun t ↦
    (hB.adapted 0).stronglyMeasurable.mono (ℱ.mono bot_le)
  refine ⟨fun t ↦ ((hB.adapted t).stronglyMeasurable.sub (hB0 t)).const_mul _, fun s t hst ↦ ?_⟩
  have hce0 := condExp_of_stronglyMeasurable (ℱ.le s) (hB0 s) (hB.integrable_eval 0)
  filter_upwards [MeasureTheory.condExp_smul (μ := P) (Real.sqrt σ) (B t - B 0) (ℱ s),
    MeasureTheory.condExp_sub (m := ℱ s) (hB.integrable_eval t) (hB.integrable_eval 0),
    hB.martingale.condExp_ae_eq hst] with ω h1 h2 h3
  change P[Real.sqrt σ • (B t - B 0) | ℱ s] ω = _
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2, h3, hce0]

/-- The weighted innovation drift vanishes when $\theta_s = \theta_\ast$ on $[0, t]$. -/
theorem weightedInnovationDrift_eq_zero_of_eq {α θ : ℝ → ℝ} {θ_star : ℝ} {U : ℝ → ℝ} {t : ℝ}
    (hθ : ∀ s ∈ uIcc (0 : ℝ) t, θ s = θ_star) :
    weightedInnovationDrift α θ θ_star U t = 0 := by
  rw [weightedInnovationDrift_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
    (fun s hs ↦ by simp [hθ s hs]), intervalIntegral.integral_zero]

/-- Uniqueness of the optimal drift parameter from zero weighted drift expectation:
for continuous $\alpha_s > 0$, continuous $\theta$, and $\mathbb{E}[(U_s^\dagger)^2] > 0$ on
$(0, T)$, the weighted innovation drift vanishes in expectation on $[0, T]$ iff
$\theta = \theta_\ast$. -/
theorem integral_weightedInnovationDrift_eq_zero_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {α θ : ℝ → ℝ} {θ_star T : ℝ} (hT : 0 < T)
    (hα_cont : ContinuousOn α (Icc 0 T)) (hα_pos : ∀ s ∈ Icc 0 T, 0 < α s)
    (hθ_cont : ContinuousOn θ (Icc 0 T)) {U : ℝ → Ω → ℝ}
    (hint : Integrable (fun p : Ω × ℝ ↦ α p.2 * U p.2 p.1 * ((θ p.2 - θ_star) * U p.2 p.1))
      (P.prod (volume.restrict (Ioc 0 T))))
    (hvar_cont : ContinuousOn (fun s ↦ ∫ ω, (U s ω) ^ 2 ∂P) (Icc 0 T))
    (hvar_pos : ∀ s ∈ Ioo 0 T, 0 < ∫ ω, (U s ω) ^ 2 ∂P) :
    (∀ t ∈ Icc 0 T, P[fun ω ↦ weightedInnovationDrift α θ θ_star (U · ω) t] = 0) ↔
      (∀ s ∈ Icc 0 T, θ s = θ_star) := by
  refine ⟨fun hzero ↦ ?_, fun hθ t ht ↦ ?_⟩
  · let g : ℝ → ℝ := fun s ↦ α s * (θ s - θ_star) * ∫ ω, (U s ω) ^ 2 ∂P
    have hg : ContinuousOn g (Icc 0 T) :=
      (hα_cont.mul (hθ_cont.sub continuousOn_const)).mul hvar_cont
    have hg_int : ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, g s = 0 := fun t ht ↦ by
      have h1 := hzero t ht
      simp_rw [weightedInnovationDrift_def, intervalIntegral.integral_of_le ht.1] at h1
      rw [MeasureTheory.integral_integral_swap (hint.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)))] at h1
      rw [intervalIntegral.integral_of_le ht.1]
      refine (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_).trans h1
      dsimp only [g]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    have hIoo : ∀ s ∈ Ioo 0 T, θ s = θ_star := fun s hs ↦ by
      have hd := intervalIntegral.integral_hasDerivAt_right
        ((hg.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        (ContinuousOn.stronglyMeasurableAtFilter (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) T))
          (hg.mono Ioo_subset_Icc_self) s hs)
        (hg.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hd0 := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦ hg_int t (Ioo_subset_Icc_self ht))
      rcases mul_eq_zero.mp (hd.unique hd0) with h1 | h2
      · rcases mul_eq_zero.mp h1 with hα0 | hθ0
        · exact absurd hα0 (hα_pos s (Ioo_subset_Icc_self hs)).ne'
        · linarith
      · exact absurd h2 (hvar_pos s hs).ne'
    intro s hs
    obtain ⟨u, hum, hul⟩ := mem_closure_iff_seq_limit.mp (by rw [closure_Ioo hT.ne]; exact hs)
    exact tendsto_nhds_unique ((hθ_cont.continuousWithinAt hs).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hul
          (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hum n))))
      (tendsto_const_nhds.congr fun n ↦ (hIoo (u n) (hum n)).symm)
  · rw [integral_congr_ae (ae_of_all _ fun ω ↦ weightedInnovationDrift_eq_zero_of_eq fun s hs ↦ ?_),
      integral_zero]
    rw [uIcc_of_le ht.1] at hs
    exact hθ s ⟨hs.1, hs.2.trans ht.2⟩

/-- Full weighted continuous-time innovation stochastic integral
$\int_0^t \alpha_s U_s^\dagger (\mathrm{d}U_s^\dagger + \theta_s U_s^\dagger\,\mathrm{d}s) =
\int_0^t \alpha_s (\theta_s - \theta_\ast) (U_s^\dagger)^2\,\mathrm{d}s +
\sqrt{\sigma}\int_0^t \alpha_s U_s^\dagger\,\mathrm{d}B_s$
for a linear Ornstein–Uhlenbeck process `IsLinearOU θ_star σ`. -/
noncomputable def weightedInnovationIntegral {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (α θ : ℝ → ℝ) (θ_star σ : ℝ) (U : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  weightedInnovationDrift α θ θ_star (U · ω) (t : ℝ) +
    Real.sqrt σ * hB.itoIntegral (fun s ω' ↦ α (s : ℝ) * U (s : ℝ) ω') t ω

/-- Definitional expansion of `weightedInnovationIntegral`. -/
theorem weightedInnovationIntegral_def {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (α θ : ℝ → ℝ) (θ_star σ : ℝ) (U : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    weightedInnovationIntegral hB α θ θ_star σ U t ω =
      weightedInnovationDrift α θ θ_star (U · ω) (t : ℝ) +
        Real.sqrt σ * hB.itoIntegral (fun s ω' ↦ α (s : ℝ) * U (s : ℝ) ω') t ω := by
  rfl

/-- Full martingale characterization of the weighted innovation stochastic integral (Section 2,
Eq. (14)): for continuous $\alpha_s > 0$, continuous $\theta$, and $\mathbb{E}[(U_s^\dagger)^2] > 0$
on $(0, T)$, the horizon-$T$-stopped process
$t \mapsto \int_0^{t \wedge T} \alpha_s U_s^\dagger (\mathrm{d}U_s^\dagger +
\theta_s U_s^\dagger\,\mathrm{d}s)$ is an `ℱ`-martingale if and only if
$\theta_s = \theta_\ast$ for all $s \in [0, T]$. -/
theorem martingale_weightedInnovationIntegral_iff {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {α θ : ℝ → ℝ} {θ_star σ T : ℝ} (hT : 0 < T)
    (hα_cont : ContinuousOn α (Icc 0 T)) (hα_pos : ∀ s ∈ Icc 0 T, 0 < α s)
    (hθ_cont : ContinuousOn θ (Icc 0 T)) {U : ℝ → Ω → ℝ}
    (hH : TauCeti.BrownianIntegrable ℱ P (fun s ω ↦ α (s : ℝ) * U (s : ℝ) ω))
    (hint : Integrable (fun p : Ω × ℝ ↦ α p.2 * U p.2 p.1 * ((θ p.2 - θ_star) * U p.2 p.1))
      (P.prod (volume.restrict (Ioc 0 T))))
    (hvar_cont : ContinuousOn (fun s ↦ ∫ ω, (U s ω) ^ 2 ∂P) (Icc 0 T))
    (hvar_pos : ∀ s ∈ Ioo 0 T, 0 < ∫ ω, (U s ω) ^ 2 ∂P) :
    Martingale (fun (t : ℝ≥0) ω ↦
        weightedInnovationIntegral hB α θ θ_star σ U (min t T.toNNReal) ω) ℱ P ↔
      ∀ s ∈ Icc 0 T, θ s = θ_star := by
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ α (s : ℝ) * U (s : ℝ) ω
  let M : ℝ≥0 → Ω → ℝ := hB.itoIntegral H
  have hM : Martingale M ℱ P := hB.martingale_itoIntegral hc hH
  constructor
  · intro hMart
    have hdrift_zero : ∀ t ∈ Icc 0 T,
        P[fun ω ↦ weightedInnovationDrift α θ θ_star (U · ω) t] = 0 := by
      intro t ht
      let t' : ℝ≥0 := t.toNNReal
      have ht'_coe : (t' : ℝ) = t := Real.coe_toNNReal t ht.1
      have hmin : min t' T.toNNReal = t' :=
        min_eq_left (Real.toNNReal_le_toNNReal ht.2)
      have hint_tot := hMart.integrable t'
      have hint_ito : Integrable (fun ω ↦ Real.sqrt σ * M t' ω) P :=
        ((hB.memLp_itoIntegral hc hH t').integrable one_le_two).const_mul _
      have hint_drift : Integrable (fun ω ↦ weightedInnovationDrift α θ θ_star (U · ω) t) P := by
        have heq : (fun ω ↦ weightedInnovationDrift α θ θ_star (U · ω) t) =
            fun ω ↦ weightedInnovationIntegral hB α θ θ_star σ U (min t' T.toNNReal) ω -
              Real.sqrt σ * M t' ω := by
          ext ω
          rw [hmin, weightedInnovationIntegral_def, ht'_coe]
          ring
        rw [heq]
        exact hint_tot.sub hint_ito
      have hce0 := hMart.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t')
      have heq0 : P[fun ω ↦ weightedInnovationIntegral hB α θ θ_star σ U (min t' T.toNNReal) ω] =
          P[fun ω ↦ weightedInnovationIntegral hB α θ θ_star σ U (min 0 T.toNNReal) ω] := by
        rw [← MeasureTheory.integral_condExp (ℱ.le 0), integral_congr_ae hce0]
      have h0_val : P[fun ω ↦ weightedInnovationIntegral hB α θ θ_star σ U (min 0 T.toNNReal) ω] =
          0 := by
        have hmin0 : min (0 : ℝ≥0) T.toNNReal = 0 := min_eq_left (zero_le : (0 : ℝ≥0) ≤ T.toNNReal)
        simp_rw [hmin0, weightedInnovationIntegral_def, NNReal.coe_zero,
          weightedInnovationDrift_def, intervalIntegral.integral_same, zero_add]
        rw [integral_const_mul, hB.integral_itoIntegral_eq_zero hc hH 0, mul_zero]
      rw [h0_val, hmin] at heq0
      have hsplit : P[fun ω ↦ weightedInnovationIntegral hB α θ θ_star σ U t' ω] =
          P[fun ω ↦ weightedInnovationDrift α θ θ_star (U · ω) t] +
            P[fun ω ↦ Real.sqrt σ * M t' ω] := by
        simp_rw [weightedInnovationIntegral_def, ht'_coe]
        exact MeasureTheory.integral_add hint_drift hint_ito
      rw [hsplit, integral_const_mul, hB.integral_itoIntegral_eq_zero hc hH t', mul_zero,
        add_zero] at heq0
      exact heq0
    exact (integral_weightedInnovationDrift_eq_zero_iff hT hα_cont hα_pos hθ_cont hint
      hvar_cont hvar_pos).mp hdrift_zero
  · intro hθ
    have heq : (fun (t : ℝ≥0) ω ↦
        weightedInnovationIntegral hB α θ θ_star σ U (min t T.toNNReal) ω) =
        fun (t : ℝ≥0) ω ↦ Real.sqrt σ * M (min t T.toNNReal) ω := by
      ext t ω
      rw [weightedInnovationIntegral_def]
      have hzero : weightedInnovationDrift α θ θ_star (U · ω) ((min t T.toNNReal : ℝ≥0) : ℝ) =
          0 := by
        refine weightedInnovationDrift_eq_zero_of_eq fun s hs ↦ ?_
        have hle : ((min t T.toNNReal : ℝ≥0) : ℝ) ≤ T := by
          calc ((min t T.toNNReal : ℝ≥0) : ℝ) ≤ (T.toNNReal : ℝ) :=
                NNReal.coe_le_coe.mpr (min_le_right _ _)
            _ = T := Real.coe_toNNReal T hT.le
        rw [uIcc_of_le (NNReal.coe_nonneg _)] at hs
        exact hθ s ⟨hs.1, hs.2.trans hle⟩
      rw [hzero, zero_add]
    rw [heq]
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · exact ((hM.stronglyAdapted (min t T.toNNReal)).mono (ℱ.mono (min_le_left _ _))).const_mul _
    · have hsmul : P[Real.sqrt σ • M (min t T.toNNReal) | ℱ s] =ᵐ[P]
          Real.sqrt σ • P[M (min t T.toNNReal) | ℱ s] :=
        MeasureTheory.condExp_smul (μ := P) (Real.sqrt σ) (M (min t T.toNNReal)) (ℱ s)
      have hmul_eq : (fun ω ↦ Real.sqrt σ * M (min t T.toNNReal) ω) =
          Real.sqrt σ • M (min t T.toNNReal) := rfl
      dsimp only
      rw [hmul_eq]
      by_cases hs : s ≤ T.toNNReal
      · have hmin_s : min s T.toNNReal = s := min_eq_left hs
        have hle_st : s ≤ min t T.toNNReal := le_min hst hs
        filter_upwards [hsmul, hM.condExp_ae_eq hle_st] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, hmin_s, smul_eq_mul]
      · have hTs : T.toNNReal ≤ s := le_of_not_ge hs
        have hmin_s : min s T.toNNReal = T.toNNReal := min_eq_right hTs
        have hmin_t : min t T.toNNReal = T.toNNReal := min_eq_right (hTs.trans hst)
        have hmeas : StronglyMeasurable[ℱ s] (M T.toNNReal) :=
          (hM.stronglyAdapted T.toNNReal).mono (ℱ.mono hTs)
        have hce := condExp_of_stronglyMeasurable (ℱ.le s) hmeas (hM.integrable T.toNNReal)
        filter_upwards [hsmul] with ω h1
        rw [hmin_t] at h1 ⊢
        rw [h1, Pi.smul_apply, hce, hmin_s, smul_eq_mul]

private lemma trueVelSGDTerm_ae_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0 : ∀ᵐ ω ∂P, U 0 ω = 0) (θ_c : ℝ) (n : ℕ) :
    (fun ω ↦ U (sampleTime τ n) ω * (U (sampleTime τ (n + 1)) ω - U (sampleTime τ n) ω +
      (θ_c / 2) * (U (sampleTime τ (n + 1)) ω + U (sampleTime τ n) ω) * τ)) =ᵐ[P]
    fun ω ↦ (1 + (θ_c / 2) * τ) * σ *
        (B (gridTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)) +
      θ_c * τ * σ * (B (gridTime τ n) ω) ^ 2 := by
  have hU_ae (k : ℕ) : U (sampleTime τ k) =ᵐ[P] fun ω ↦ Real.sqrt σ * B (gridTime τ k) ω := by
    filter_upwards [hU0, hB.eval_zero_ae_eq_zero] with ω h0 hB0
    have hvel := hOU.zero_drift_vel le_rfl (sampleTime_nonneg hτ.le (Nat.cast_nonneg k)) ω
    rwa [h0, zero_add, hW, hW, Real.toNNReal_zero, hB0, sub_zero] at hvel
  filter_upwards [hU_ae n, hU_ae (n + 1)] with ω hun hun1
  rw [Nat.cast_add, Nat.cast_one] at hun1
  rw [hun, hun1]
  linear_combination ((1 + θ_c / 2 * τ) *
    (B (gridTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)) +
    θ_c * τ * (B (gridTime τ n) ω) ^ 2) * (Real.mul_self_sqrt hσ)

private lemma integral_trueVelSGDTerm_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0 : ∀ᵐ ω ∂P, U 0 ω = 0) (θ_c : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ U (sampleTime τ n) ω *
      (U (sampleTime τ (n + 1)) ω - U (sampleTime τ n) ω +
        (θ_c / 2) * (U (sampleTime τ (n + 1)) ω + U (sampleTime τ n) ω) * τ)) P ∧
      P[fun ω ↦ U (sampleTime τ n) ω *
        (U (sampleTime τ (n + 1)) ω - U (sampleTime τ n) ω +
          (θ_c / 2) * (U (sampleTime τ (n + 1)) ω + U (sampleTime τ n) ω) * τ)] =
        θ_c * τ ^ 2 * σ * (n : ℝ) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hterm := trueVelSGDTerm_ae_eq hB hσ hτ hW hOU hU0 θ_c n
  have hm1 : Integrable (fun ω ↦ (1 + (θ_c / 2) * τ) * σ *
      (B (gridTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω))) P :=
    ((memLp2_eval hB (gridTime τ n)).integrable_mul
      ((memLp2_eval hB (gridTime τ (n + 1))).sub (memLp2_eval hB (gridTime τ n)))).const_mul _
  have hm2 : Integrable (fun ω ↦ θ_c * τ * σ * (B (gridTime τ n) ω) ^ 2) P :=
    (memLp2_eval hB (gridTime τ n)).integrable_sq.const_mul _
  have hint : Integrable (fun ω ↦ U (sampleTime τ n) ω *
      (U (sampleTime τ (n + 1)) ω - U (sampleTime τ n) ω +
        (θ_c / 2) * (U (sampleTime τ (n + 1)) ω + U (sampleTime τ n) ω) * τ)) P :=
    (integrable_congr hterm).mpr (hm1.add hm2)
  have hcross :
      ∫ ω, B (gridTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω) ∂P = 0 := by
    have hle : gridTime τ n ≤ gridTime τ (n + 1) := by
      rw [← NNReal.coe_le_coe, coe_gridTime hτ.le (Nat.cast_nonneg n),
        coe_gridTime hτ.le (by positivity)]
      push_cast; nlinarith
    simpa [Pi.sub_apply, hB.toIsPreBrownianReal.integral_eval] using
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
        (hB.toIsPreBrownianReal.hasIndepIncrements.indepFun_eval_sub
          (zero_le : (0 : ℝ≥0) ≤ gridTime τ n) hle hB.eval_zero_ae_eq_zero)
        (hB.toIsPreBrownianReal.integrable_eval _).aestronglyMeasurable
        ((hB.toIsPreBrownianReal.integrable_eval _).sub
          (hB.toIsPreBrownianReal.integrable_eval _)).aestronglyMeasurable
  have hsq : ∫ ω, (B (gridTime τ n) ω) ^ 2 ∂P = (n : ℝ) * τ := by
    have h := hB.toIsPreBrownianReal.integral_sub_sq (zero_le : (0 : ℝ≥0) ≤ gridTime τ n)
    have hcongr : (fun ω ↦ (B (gridTime τ n) ω - B 0 ω) ^ 2) =ᵐ[P]
        fun ω ↦ (B (gridTime τ n) ω) ^ 2 := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
      simp [h0]
    rw [integral_congr_ae hcongr, coe_gridTime hτ.le (Nat.cast_nonneg n)] at h
    simpa using h
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae hterm,
    MeasureTheory.integral_add (f := fun ω ↦ (1 + (θ_c / 2) * τ) * σ *
      (B (gridTime τ n) ω * (B (gridTime τ (n + 1)) ω - B (gridTime τ n) ω)))
      (g := fun ω ↦ θ_c * τ * σ * (B (gridTime τ n) ω) ^ 2) hm1 hm2,
    integral_const_mul, integral_const_mul, hcross, hsq]
  ring

/-- Exact expectation of a single true-velocity SGD step at $\theta_\ast = 0$, $U_0 = 0$. -/
theorem integral_trueVelSGDStep_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0 : ∀ᵐ ω ∂P, U 0 ω = 0)
    (c₁ c₂ θ_c : ℝ) (n : ℕ) :
    P[fun ω ↦ trueVelSGDStep (U · ω) τ c₁ c₂ n θ_c] =
      θ_c - learningRate c₁ c₂ (sampleTime τ n) * (θ_c * τ ^ 2 * σ * (n : ℝ)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hint, heq⟩ := integral_trueVelSGDTerm_eq hB hσ hτ hW hOU hU0 θ_c n
  have hmul : (fun ω ↦ trueVelSGDStep (U · ω) τ c₁ c₂ n θ_c) =
      fun ω ↦ θ_c - learningRate c₁ c₂ (sampleTime τ n) * (U (sampleTime τ n) ω *
        (U (sampleTime τ (n + 1)) ω - U (sampleTime τ n) ω +
          (θ_c / 2) * (U (sampleTime τ (n + 1)) ω + U (sampleTime τ n) ω) * τ)) := by
    ext ω
    simp only [trueVelSGDStep_def]
    ring
  rw [hmul, MeasureTheory.integral_sub (f := fun _ ↦ θ_c)
      (g := fun ω ↦ learningRate c₁ c₂ (sampleTime τ n) * (U (sampleTime τ n) ω *
        (U (sampleTime τ (n + 1)) ω - U (sampleTime τ n) ω +
          (θ_c / 2) * (U (sampleTime τ (n + 1)) ω + U (sampleTime τ n) ω) * τ)))
      (integrable_const _) (hint.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, heq]

/-- Exact expectation of the discrete true-velocity SGD sum at $\theta_\ast = 0$, $U_0 = 0$:
$\mathbb{E}[\text{trueVelSGDSum}(U, \theta_c, \tau, N)] =
\theta_c \tau^2 \sigma \sum_{n < N} n$. -/
theorem integral_trueVelSGDSum_eq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0 : ∀ᵐ ω ∂P, U 0 ω = 0) (θ_c : ℝ) (N : ℕ) :
    P[fun ω ↦ trueVelSGDSum (U · ω) (fun _ ↦ θ_c) τ N] =
      θ_c * τ ^ 2 * σ * ∑ n ∈ Finset.range N, (n : ℝ) := by
  simp_rw [trueVelSGDSum_def]
  rw [integral_finsetSum _ fun n _ ↦
      (integral_trueVelSGDTerm_eq hB hσ hτ hW hOU hU0 θ_c n).1]
  refine (Finset.sum_congr rfl fun n _ ↦
    (integral_trueVelSGDTerm_eq hB hσ hτ hW hOU hU0 θ_c n).2).trans ?_
  rw [Finset.mul_sum]

/-- Discrete-time true-velocity martingale characterization: for $N \ge 2$, $\tau > 0$,
and $\sigma > 0$, the discrete true-velocity SGD sum has zero expectation iff $\theta_c = 0$. -/
theorem integral_trueVelSGDSum_eq_zero_iff {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0 : ∀ᵐ ω ∂P, U 0 ω = 0) (θ_c : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    P[fun ω ↦ trueVelSGDSum (U · ω) (fun _ ↦ θ_c) τ N] = 0 ↔ θ_c = 0 := by
  rw [integral_trueVelSGDSum_eq hB hσ.le hτ hW hOU hU0 θ_c N]
  have hsum_pos : 0 < ∑ n ∈ Finset.range N, (n : ℝ) := by
    have hle : (1 : ℝ) ≤ ∑ n ∈ Finset.range N, (n : ℝ) := by
      simpa using Finset.single_le_sum (fun n _ ↦ Nat.cast_nonneg n)
        (Finset.mem_range.mpr (by omega : 1 < N))
    linarith
  have hcoef : τ ^ 2 * σ * ∑ n ∈ Finset.range N, (n : ℝ) ≠ 0 := by positivity
  rw [mul_assoc θ_c, mul_assoc θ_c, mul_eq_zero, or_iff_left hcoef]

/-- Continuum limit ($T = N\tau$ fixed, $N \to \infty$) of the discrete true-velocity SGD sum
expectation at $\theta_\ast = 0, U_0 = 0$: converges to $\frac{1}{2}\theta_c \sigma T^2$,
which vanishes iff $\theta_c = 0$. -/
theorem tendsto_trueVelSGDSum {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ T : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) (hU0 : ∀ᵐ ω ∂P, U 0 ω = 0) (θ_c : ℝ) :
    Tendsto (fun N : ℕ ↦
      let τ := T / (N : ℝ)
      P[fun ω ↦ trueVelSGDSum (U · ω) (fun _ ↦ θ_c) τ N])
      atTop (𝓝 ((1 / 2 : ℝ) * θ_c * σ * T ^ 2)) := by
  have hev : (fun N : ℕ ↦
      let τ := T / (N : ℝ)
      P[fun ω ↦ trueVelSGDSum (U · ω) (fun _ ↦ θ_c) τ N]) =ᶠ[atTop]
      fun N : ℕ ↦ (1 - 1 / (N : ℝ)) * ((1 / 2 : ℝ) * θ_c * σ * T ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only
    rw [integral_trueVelSGDSum_eq hB hσ (div_pos hT hNp) hW hOU hU0 θ_c N]
    have hsum : (∑ n ∈ Finset.range N, (n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hnat := Finset.sum_range_id N
      have hcast : (2 * ∑ n ∈ Finset.range N, (n : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) := by
        have hd : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
        have hnat2 : 2 * (∑ i ∈ Finset.range N, i) = N * (N - 1) := by
          rw [hnat, Nat.mul_div_cancel' hd]
        have h2 := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat2
        simpa [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hN] using h2
      linarith
    rw [hsum]
    have hNne : (N : ℝ) ≠ 0 := hNp.ne'
    field_simp
  rw [tendsto_congr' hev]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const _

/-- Cauchy–Schwarz inequality for interval integrals of continuous real functions. -/
theorem sq_intervalIntegral_le_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, (f u) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hf1 : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hf2 : IntervalIntegrable (fun u ↦ (f u) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
  have hl : 0 < b - a := sub_pos.mpr hlt
  let c : ℝ := (∫ u in a..b, f u) / (b - a)
  have hnn : 0 ≤ ∫ u in a..b, (f u - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rw [show (fun u : ℝ ↦ (f u - c) ^ 2) = fun u ↦ ((f u) ^ 2 - (2 * c) * f u) + c ^ 2 by
        ext u; ring,
    intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hc : c * (b - a) = ∫ u in a..b, f u := div_mul_cancel₀ _ hl.ne'
  have h1 := mul_nonneg hl.le hnn
  have h2 : (b - a) * (((∫ u in a..b, (f u) ^ 2) - 2 * c * (∫ u in a..b, f u)) +
      c ^ 2 * (b - a)) = (b - a) * (∫ u in a..b, (f u) ^ 2) - (∫ u in a..b, f u) ^ 2 := by
    calc _ = (b - a) * (∫ u in a..b, (f u) ^ 2) - 2 * (c * (b - a)) * (∫ u in a..b, f u) +
          (c * (b - a)) ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  linarith

/-- Quantitative $O(r - s)$ velocity increment second-moment bound for any `IsLinearOU θ_star σ`
solution with uniformly bounded second moments on $(0, T]$. -/
theorem integral_sq_vel_sub_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ T M_U : ℝ} (hσ : 0 ≤ σ) (_hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T)
    (hUs_mem : MemLp (U s) 2 P) (hUr_mem : MemLp (U r) 2 P) :
    ∫ ω, (U r ω - U s ω) ^ 2 ∂P ≤ 2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * (r - s) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hBdiff_mem : MemLp (fun ω ↦ B r.toNNReal ω - B s.toNNReal ω) 2 P :=
    memLp_eval_sub hB r.toNNReal s.toNNReal
  have hBdiff_sq : ∫ ω, (B r.toNNReal ω - B s.toNNReal ω) ^ 2 ∂P = r - s := by
    have h := hB.toIsPreBrownianReal.integral_sub_sq (Real.toNNReal_le_toNNReal hsr)
    simpa [Real.coe_toNNReal r (hs.trans hsr), Real.coe_toNNReal s hs] using h
  have hInt_Ioc : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc s r)).prod P) :=
    hU_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc hs hr) le_rfl) le_rfl)
  have hint_fn : Integrable (fun ω ↦ ∫ u in s..r, (U u ω) ^ 2 ∂volume) P := by
    simp_rw [intervalIntegral.integral_of_le hsr]
    exact hInt_Ioc.integral_prod_right
  have hpt : ∀ ω, (U r ω - U s ω) ^ 2 ≤
      2 * θ_star ^ 2 * (r - s) * (∫ u in s..r, (U u ω) ^ 2 ∂volume) +
        2 * σ * (B r.toNNReal ω - B s.toNNReal ω) ^ 2 := by
    intro ω
    have heq := ((isLinearOU_def _ _ _ _ _).mp hOU ω s r hs hsr).2
    rw [hW, hW] at heq
    have hcs := sq_intervalIntegral_le_of_continuous (hUc ω) hsr
    have hsq2 : (U r ω - U s ω) ^ 2 ≤
        2 * (θ_star * ∫ u in s..r, U u ω) ^ 2 +
          2 * (Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω)) ^ 2 := by
      have hsub : U r ω - U s ω =
          -(θ_star * ∫ u in s..r, U u ω) +
            Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω) := by
        linarith
      rw [hsub]
      nlinarith [sq_nonneg (-(θ_star * ∫ u in s..r, U u ω) -
        Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω))]
    have ht1 : (θ_star * ∫ u in s..r, U u ω) ^ 2 ≤
        θ_star ^ 2 * (r - s) * ∫ u in s..r, (U u ω) ^ 2 := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have ht2 : (Real.sqrt σ * (B r.toNNReal ω - B s.toNNReal ω)) ^ 2 =
        σ * (B r.toNNReal ω - B s.toNNReal ω) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hσ]
    linarith
  have hint_lhs : Integrable (fun ω ↦ (U r ω - U s ω) ^ 2) P :=
    (hUr_mem.sub hUs_mem).integrable_sq
  have hint_rhs1 : Integrable (fun ω ↦ 2 * θ_star ^ 2 * (r - s) *
      ∫ u in s..r, (U u ω) ^ 2 ∂volume) P :=
    hint_fn.const_mul _
  have hint_rhs2 : Integrable (fun ω ↦ 2 * σ * (B r.toNNReal ω - B s.toNNReal ω) ^ 2) P :=
    hBdiff_mem.integrable_sq.const_mul _
  have hle_int := MeasureTheory.integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hpt
  have hswap : ∫ ω, (∫ u in s..r, (U u ω) ^ 2 ∂volume) ∂P =
      ∫ u in s..r, (∫ ω, (U u ω) ^ 2 ∂P) ∂volume := by
    simp_rw [intervalIntegral.integral_of_le hsr]
    exact MeasureTheory.integral_integral_swap hInt_Ioc.swap
  have hbound_int : ∫ u in s..r, (∫ ω, (U u ω) ^ 2 ∂P) ∂volume ≤ M_U * (r - s) := by
    rw [intervalIntegral.integral_of_le hsr]
    have hset : ∫ u in Ioc s r, (∫ ω, (U u ω) ^ 2 ∂P) ∂volume ≤
        ∫ _ in Ioc s r, M_U ∂volume := by
      refine setIntegral_mono_on hInt_Ioc.integral_prod_left
        (integrableOn_const (hs := by simp)) measurableSet_Ioc fun u hu ↦ ?_
      exact hU_bound u ⟨lt_of_le_of_lt hs hu.1, hu.2.trans hr⟩
    refine hset.trans ?_
    simp [Real.volume_real_Ioc_of_le hsr, smul_eq_mul, mul_comm]
  dsimp only [Pi.add_apply] at hle_int
  rw [MeasureTheory.integral_add hint_rhs1 hint_rhs2, integral_const_mul,
    integral_const_mul, hswap, hBdiff_sq] at hle_int
  have hfac : 2 * θ_star ^ 2 * (r - s) * ∫ u in s..r, (∫ ω, (U u ω) ^ 2 ∂P) ∂volume ≤
      2 * θ_star ^ 2 * (r - s) * (M_U * (r - s)) :=
    mul_le_mul_of_nonneg_left hbound_int (by positivity [sub_nonneg.mpr hsr])
  linarith

private lemma sq_integral_mul_le_mul_sq_of_memLp {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P) := by
  rw [sq_abs]
  set A := ∫ ω, (f ω) ^ 2 ∂P
  set B := ∫ ω, f ω * g ω ∂P
  set C := ∫ ω, (g ω) ^ 2 ∂P
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hg0 : (fun ω ↦ (g ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg.integrable_sq).mp hC0.symm
    have hfg0 : (fun ω ↦ f ω * g ω) =ᵐ[P] 0 := by
      filter_upwards [hg0] with ω hω
      have hgω : g ω = 0 := sq_eq_zero_iff.mp hω
      simp [hgω]
    have hB0 : B = 0 := by
      dsimp only [B]
      rw [integral_congr_ae hfg0]
      simp
    rw [hB0, ← hC0]; norm_num
  · have hint_f2 : Integrable (fun ω ↦ C ^ 2 * (f ω) ^ 2) P := hf.integrable_sq.const_mul _
    have hint_fg : Integrable (fun ω ↦ 2 * B * C * (f ω * g ω)) P :=
      (hf.integrable_mul hg).const_mul _
    have hint_g2 : Integrable (fun ω ↦ B ^ 2 * (g ω) ^ 2) P := hg.integrable_sq.const_mul _
    have hint_comb : ∫ ω, (C * f ω - B * g ω) ^ 2 ∂P = C * (A * C - B ^ 2) := by
      have hexp : ∫ ω, (C * f ω - B * g ω) ^ 2 ∂P =
          ∫ ω, (C ^ 2 * (f ω) ^ 2 - 2 * B * C * (f ω * g ω)) + B ^ 2 * (g ω) ^ 2 ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      rw [hexp, MeasureTheory.integral_add
          (f := fun ω ↦ C ^ 2 * (f ω) ^ 2 - 2 * B * C * (f ω * g ω))
          (g := fun ω ↦ B ^ 2 * (g ω) ^ 2) (hint_f2.sub hint_fg) hint_g2,
        MeasureTheory.integral_sub (f := fun ω ↦ C ^ 2 * (f ω) ^ 2)
          (g := fun ω ↦ 2 * B * C * (f ω * g ω)) hint_f2 hint_fg,
        integral_const_mul, integral_const_mul, integral_const_mul]
      change C ^ 2 * A - 2 * B * C * B + B ^ 2 * C = C * (A * C - B ^ 2)
      ring
    have hnn : 0 ≤ C * (A * C - B ^ 2) := by
      rw [← hint_comb]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_nn : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hnn hCpos
    linarith

/-- Continuity of the velocity second-moment profile $t \mapsto \mathbb{E}[(U_t^\dagger)^2]$ on
$[0, T]$ for any square-integrable solution of `IsLinearOU θ_star σ`. -/
theorem IsLinearOU.continuousOn_integral_sq {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ T M_U : ℝ} (hσ : 0 ≤ σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hUc : ∀ ω, Continuous (U · ω))
    (hU_mem : ∀ t ∈ Icc 0 T, MemLp (U t) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U) :
    ContinuousOn (fun t ↦ ∫ ω, (U t ω) ^ 2 ∂P) (Icc 0 T) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let M₀ : ℝ := max M_U (∫ ω, (U 0 ω) ^ 2 ∂P)
  have hM₀_nonneg : 0 ≤ M₀ := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (le_max_right _ _)
  have hU_bound' : ∀ t ∈ Icc 0 T, ∫ ω, (U t ω) ^ 2 ∂P ≤ M₀ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact le_max_right _ _
    · exact (hU_bound t ⟨hpos, ht.2⟩).trans (le_max_left _ _)
  have hdiff_bound : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      |∫ ω, (U r ω) ^ 2 ∂P - ∫ ω, (U s ω) ^ 2 ∂P| ≤
        Real.sqrt (4 * M₀) * Real.sqrt (2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * |r - s|) := by
    intro s hs r hr
    have hcs_abs : |∫ ω, (U r ω) ^ 2 ∂P - ∫ ω, (U s ω) ^ 2 ∂P| ^ 2 ≤
        (∫ ω, (U r ω - U s ω) ^ 2 ∂P) * (∫ ω, (U r ω + U s ω) ^ 2 ∂P) := by
      have heq : ∫ ω, (U r ω) ^ 2 ∂P - ∫ ω, (U s ω) ^ 2 ∂P =
          ∫ ω, (U r ω - U s ω) * (U r ω + U s ω) ∂P := by
        rw [← MeasureTheory.integral_sub (hU_mem r hr).integrable_sq (hU_mem s hs).integrable_sq]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      rw [heq]
      exact (sq_integral_mul_le_mul_sq_of_memLp (hU_mem r hr |>.sub (hU_mem s hs))
        (hU_mem r hr |>.add (hU_mem s hs)))
    have hsum_bd : ∫ ω, (U r ω + U s ω) ^ 2 ∂P ≤ 4 * M₀ := by
      have h2 := integral_add_two_sq_le (hU_mem r hr) (hU_mem s hs)
      linarith [hU_bound' r hr, hU_bound' s hs]
    have hsub_bd : ∫ ω, (U r ω - U s ω) ^ 2 ∂P ≤
        2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * |r - s| := by
      rcases le_total s r with hsr | hrs
      · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
        exact integral_sq_vel_sub_le hB hσ hT hW hOU hUc hU_int hU_bound hs.1 hsr hr.2
          (hU_mem s hs) (hU_mem r hr)
      · have heq : (fun ω ↦ (U r ω - U s ω) ^ 2) = fun ω ↦ (U s ω - U r ω) ^ 2 := by
          ext ω; ring
        rw [heq, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
        have h := integral_sq_vel_sub_le hB hσ hT hW hOU hUc hU_int hU_bound hr.1 hrs hs.2
          (hU_mem r hr) (hU_mem s hs)
        simpa [sub_sq, show (s - r) ^ 2 = (r - s) ^ 2 by ring] using h
    have hprod : |∫ ω, (U r ω) ^ 2 ∂P - ∫ ω, (U s ω) ^ 2 ∂P| ^ 2 ≤
        (4 * M₀) * (2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * |r - s|) := by
      calc |∫ ω, (U r ω) ^ 2 ∂P - ∫ ω, (U s ω) ^ 2 ∂P| ^ 2
          ≤ (∫ ω, (U r ω - U s ω) ^ 2 ∂P) * (∫ ω, (U r ω + U s ω) ^ 2 ∂P) := hcs_abs
        _ ≤ (2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * |r - s|) * (4 * M₀) := by
            exact mul_le_mul hsub_bd hsum_bd (integral_nonneg fun _ ↦ sq_nonneg _)
              (by have : 0 ≤ ∫ ω, (U r ω - U s ω) ^ 2 ∂P :=
                    integral_nonneg fun _ ↦ sq_nonneg _
                  linarith)
        _ = _ := by ring
    have hnn1 : 0 ≤ 4 * M₀ := by positivity
    have hnn2 : 0 ≤ 2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * |r - s| := by
      have : 0 ≤ ∫ ω, (U r ω - U s ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hprod
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  have hcont_rhs : Continuous fun r : ℝ ↦
      Real.sqrt (4 * M₀) * Real.sqrt (2 * θ_star ^ 2 * M_U * (r - s) ^ 2 + 2 * σ * |r - s|) := by
    fun_prop
  have hval_s : Real.sqrt (4 * M₀) *
      Real.sqrt (2 * θ_star ^ 2 * M_U * (s - s) ^ 2 + 2 * σ * |s - s|) = 0 := by simp
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hcont_rhs.continuousAt) ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  have h1 := hdiff_bound s hs r hr
  have h2 := hδ_lt hdist
  rw [hval_s, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 h2

/-- Product `AEStronglyMeasurable` on `Ioc 0 T × Ω` for a path-continuous adapted process. -/
theorem aestronglyMeasurable_uncurry_Ioc {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 < T) {U : ℝ → Ω → ℝ} (hUc : ∀ ω, Continuous (U · ω))
    (hUm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (U t) P) :
    AEStronglyMeasurable (Function.uncurry U) ((volume.restrict (Ioc 0 T)).prod P) := by
  let μ := (volume.restrict (Ioc 0 T)).prod P
  let approx : ℕ → ℝ × Ω → ℝ := fun m p ↦
    ∑ j ∈ Finset.range (m + 1),
      let a := (j : ℝ) * T / ((m : ℝ) + 1)
      let b := ((j : ℝ) + 1) * T / ((m : ℝ) + 1)
      (Ioc a b).indicator (fun _ ↦ U a p.2) p.1
  have hmeas_approx (m : ℕ) : AEStronglyMeasurable (approx m) μ := by
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (m + 1)) fun j hj ↦ ?_
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    let a := (j : ℝ) * T / ((m : ℝ) + 1)
    let b := ((j : ℝ) + 1) * T / ((m : ℝ) + 1)
    have ha : a ∈ Icc 0 T := by
      refine ⟨by positivity, ?_⟩
      dsimp only [a]
      rw [div_le_iff₀ (by positivity)]
      have : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ m + 1)
      nlinarith
    have hUa : AEStronglyMeasurable (fun p : ℝ × Ω ↦ U a p.2) μ :=
      (hUm a ha).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hUa.indicator (measurableSet_Ioc.preimage measurable_fst)
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun m ↦ approx m p) atTop (𝓝 (Function.uncurry U p)) := by
    have hmem : ∀ᵐ p ∂μ, p.1 ∈ Ioc 0 T := by
      have hs : MeasurableSet (Ioc 0 T ×ˢ (univ : Set Ω)) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      change μ {p : ℝ × Ω | p.1 ∈ Ioc 0 T}ᶜ = 0
      rw [show {p : ℝ × Ω | p.1 ∈ Ioc 0 T}ᶜ = (Ioc 0 T)ᶜ ×ˢ (univ : Set Ω) by ext ⟨r, ω⟩; simp]
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    filter_upwards [hmem] with p hp
    have hcont : ContinuousAt (U · p.2) p.1 := (hUc p.2).continuousAt
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let q : ℝ := p.1 * ((m : ℝ) + 1) / T
    let j : ℕ := Nat.ceil q - 1
    have hq_pos : 0 < q := by positivity [hp.1]
    have hq_le : q ≤ (m : ℝ) + 1 := by
      dsimp only [q]
      rw [div_le_iff₀ hT]
      nlinarith [hp.2]
    have hj_lt : j < m + 1 := by
      have hceil_le : Nat.ceil q ≤ m + 1 := Nat.ceil_le.mpr (by push_cast; exact hq_le)
      have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_ceil_iff.mpr hq_pos
      dsimp only [j]; omega
    have hj_mem : p.1 ∈ Ioc ((j : ℝ) * T / ((m : ℝ) + 1))
        (((j : ℝ) + 1) * T / ((m : ℝ) + 1)) := by
      have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_ceil_iff.mpr hq_pos
      have hj_eq : (j : ℝ) + 1 = (Nat.ceil q : ℝ) := by
        dsimp only [j]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]; ring
      have hj_lt_q : (j : ℝ) < q := by
        by_contra! hle
        have h1 : Nat.ceil q ≤ j := Nat.ceil_le.mpr hle
        dsimp only [j] at h1; omega
      have hq_le_j1 : q ≤ (j : ℝ) + 1 := by rw [hj_eq]; exact Nat.le_ceil q
      constructor
      · rw [div_lt_iff₀ hm1]
        have : (j : ℝ) * T < p.1 * ((m : ℝ) + 1) := by
          dsimp only [q] at hj_lt_q
          exact (lt_div_iff₀ hT).mp hj_lt_q
        linarith
      · rw [le_div_iff₀ hm1]
        have : p.1 * ((m : ℝ) + 1) ≤ ((j : ℝ) + 1) * T := by
          dsimp only [q] at hq_le_j1
          exact (div_le_iff₀ hT).mp hq_le_j1
        linarith
    have happrox_eq : approx m p = U ((j : ℝ) * T / ((m : ℝ) + 1)) p.2 := by
      dsimp only [approx]
      rw [Finset.sum_eq_single j]
      · simp [hj_mem]
      · intro k hk hkj
        rw [Finset.mem_range] at hk
        by_cases hkl : k < j
        · have hk1 : ((k : ℝ) + 1) * T / ((m : ℝ) + 1) ≤ (j : ℝ) * T / ((m : ℝ) + 1) := by
            gcongr; exact_mod_cast hkl
          have hnot : p.1 ∉ Ioc ((k : ℝ) * T / ((m : ℝ) + 1))
              (((k : ℝ) + 1) * T / ((m : ℝ) + 1)) := fun h ↦ by linarith [hj_mem.1, h.2]
          simp [hnot]
        · have hjk : j + 1 ≤ k := by omega
          have hk0 : ((j : ℝ) + 1) * T / ((m : ℝ) + 1) ≤ (k : ℝ) * T / ((m : ℝ) + 1) := by
            gcongr; exact_mod_cast hjk
          have hnot : p.1 ∉ Ioc ((k : ℝ) * T / ((m : ℝ) + 1))
              (((k : ℝ) + 1) * T / ((m : ℝ) + 1)) := fun h ↦ by linarith [hj_mem.2, h.1]
          simp [hnot]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj_lt) hnot
    rw [happrox_eq]
    apply hδ_lt
    rw [Real.dist_eq]
    have hstep : T / ((m : ℝ) + 1) < δ := by
      have hN' : (N : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : N < m + 1)
      rw [div_lt_iff₀ hm1]
      have h1 := (div_lt_iff₀ hδ).mp (lt_trans hN hN')
      linarith
    have hsub1 : 0 < p.1 - (j : ℝ) * T / ((m : ℝ) + 1) := sub_pos.mpr hj_mem.1
    have hsub2 : p.1 - (j : ℝ) * T / ((m : ℝ) + 1) ≤ T / ((m : ℝ) + 1) := by
      have h2 := hj_mem.2
      have heq : ((j : ℝ) + 1) * T / ((m : ℝ) + 1) - (j : ℝ) * T / ((m : ℝ) + 1) =
          T / ((m : ℝ) + 1) := by ring
      linarith
    rw [abs_of_neg (by linarith), neg_sub]
    linarith
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_approx hlim

/-- `L²(P)` membership of an interval integral `ω ↦ ∫ r in a..b, U r ω`. -/
theorem memLp_intervalIntegral_U {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {U : ℝ → Ω → ℝ} (hUc : ∀ ω, Continuous (U · ω))
    (hUm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (U t) P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    MemLp (fun ω ↦ ∫ r in a..b, U r ω) 2 P := by
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry U)
      ((volume.restrict (Ioc 0 T)).prod P) :=
    aestronglyMeasurable_uncurry_Ioc hT hUc hUm
  have hmeas_Ioc : AEStronglyMeasurable (Function.uncurry U)
      ((volume.restrict (Ioc a b)).prod P) :=
    hmeas_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) le_rfl)
  have hInt_Ioc2 : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc a b)).prod P) :=
    hU_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) le_rfl)
  have hMemLp_Ioc : MemLp (Function.uncurry U) 2 ((volume.restrict (Ioc a b)).prod P) :=
    memLp_two_iff_integrable_sq hmeas_Ioc |>.mpr hInt_Ioc2
  have hInt_Ioc1 : Integrable (Function.uncurry U) ((volume.restrict (Ioc a b)).prod P) :=
    hMemLp_Ioc.integrable one_le_two
  have hmeas_int : AEStronglyMeasurable (fun ω ↦ ∫ r in a..b, U r ω) P := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact hInt_Ioc1.integral_prod_right.aestronglyMeasurable
  refine memLp_two_iff_integrable_sq hmeas_int |>.mpr ?_
  have hint_sq : Integrable (fun ω ↦ (b - a) * ∫ r in Ioc a b, (U r ω) ^ 2 ∂volume) P :=
    hInt_Ioc2.integral_prod_right.const_mul _
  refine hint_sq.mono' (hmeas_int.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [intervalIntegral.integral_of_le hab] using sq_intervalIntegral_le_of_continuous (hUc ω) hab

/-- Cauchy–Schwarz bound `∫ |f * g| ≤ √(∫ f² * ∫ g²)` for `MemLp · 2 P`. -/
theorem integral_mul_abs_le_sqrt_mul_sqrt {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω| * |g ω| ∂P ≤
      Real.sqrt ((∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P)) := by
  have hsq : |∫ ω, |f ω| * |g ω| ∂P| ^ 2 ≤
      (∫ ω, (|f ω|) ^ 2 ∂P) * (∫ ω, (|g ω|) ^ 2 ∂P) :=
    sq_integral_mul_le_mul_sq_of_memLp hf.abs hg.abs
  have hnn : 0 ≤ ∫ ω, |f ω| * |g ω| ∂P := integral_nonneg fun _ ↦ by positivity
  rw [abs_of_nonneg hnn] at hsq
  simp_rw [sq_abs] at hsq
  exact Real.le_sqrt_of_sq_le hsq

/-- Canonical Wiener-space witness on `stdWienerInfinitePi` driven by `gluedWienerProcess`
showing that all joint hypotheses of `martingale_weightedInnovationIntegral_iff` (and of the
$L^1$ true-velocity limit theorem) are simultaneously inhabited at $\theta_\ast = 1, \sigma = 1$,
$T = 1$, $M_U = 1$ with natural filtration `Filtration.natural gluedWienerProcess _`. -/
theorem exists_wiener_filtered_ou_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))))
        (B : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ)
        (hB : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B stdWienerInfinitePi)
        (W X U : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ),
        (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ B t ω)) ∧
        (∀ r ω, W r ω = B r.toNNReal ω) ∧
        IsLinearOU 1 1 W X U ∧
        (∀ ω, Continuous (U · ω)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, StronglyMeasurable[ℱ s.toNNReal] (U s)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, MemLp (U s) 2 stdWienerInfinitePi) ∧
        Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (U p.1 p.2) ^ 2)
          ((volume.restrict (Ioc 0 1)).prod stdWienerInfinitePi) ∧
        (∀ u ∈ Ioc (0 : ℝ) 1, ∫ ω, (U u ω) ^ 2 ∂stdWienerInfinitePi ≤ 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, 0 < ∫ ω, (U s ω) ^ 2 ∂stdWienerInfinitePi) ∧
        TauCeti.BrownianIntegrable ℱ stdWienerInfinitePi (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω) ∧
        (∀ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) →
          (Martingale (fun (t : ℝ≥0) ω ↦
            weightedInnovationIntegral hB (fun _ ↦ 1) θ 1 1 U (min t 1) ω)
            ℱ stdWienerInfinitePi ↔ ∀ s ∈ Icc (0 : ℝ) 1, θ s = 1)) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let B := gluedWienerProcess
  have hB : IsBrownianReal B P := isBrownianReal_gluedWienerProcess
  have hB_sm : ∀ t, StronglyMeasurable (B t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural B hB_sm
  have hBf : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hB_sm
  let W : ℝ → Ω → ℝ := fun r ω ↦ B r.toNNReal ω
  let U := ouVel 1 1 0 B
  let X := ouPos 1 1 0 0 B
  have hBc : ∀ ω, Continuous (B · ω) := continuous_gluedWienerProcess
  have hOU : IsLinearOU 1 1 W X U := isLinearOU_ouProcess 1 1 0 0 hBc
  have hUc : ∀ ω, Continuous (U · ω) := fun ω ↦ continuous_ouVel 1 1 0 (hBc ω)
  have hU_adapt : StronglyAdapted ℱ (fun s : ℝ≥0 ↦ U (s : ℝ)) := by
    have hB_sa : StronglyAdapted ℱ B := fun s ↦ (hBf.adapted s).stronglyMeasurable
    have h1 := ProbabilityTheory.stronglyAdapted_ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 1) 0
      hB_sa hBc
    intro s
    have h1s := h1 s
    rw [Real.sqrt_one] at h1s
    change StronglyMeasurable[ℱ s] (fun ω ↦
      ornsteinUhlenbeckPathwise 1 0 (Real.sqrt 1) 0 B (s : ℝ).toNNReal ω)
    rw [Real.sqrt_one, Real.toNNReal_coe]
    exact h1s
  have hU_pred : IsStronglyPredictable ℱ (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω) := by
    have hcont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ (1 : ℝ) * U (s : ℝ) ω) := fun ω ↦
      continuous_const.mul ((hUc ω).comp continuous_subtype_val)
    have had : StronglyAdapted ℱ (fun (s : ℝ≥0) ω ↦ (1 : ℝ) * U (s : ℝ) ω) := fun s ↦
      (hU_adapt s).const_mul 1
    exact had.isStronglyPredictable_of_continuous hcont
  have hU_eq (r : ℝ) (ω : Ω) :
      U r ω = ornsteinUhlenbeckPathwise 1 0 1 0 B r.toNNReal ω := by
    dsimp only [U]; rw [ouVel_def, Real.sqrt_one]
  have hOU_unit (u : ℝ) :
      ∫ ω, (U u ω) ^ 2 ∂P = (1 / 2 : ℝ) * (1 - Real.exp (-2 * (u.toNNReal : ℝ))) := by
    have hv := hB.variance_ornsteinUhlenbeckPathwise one_pos 0 1 0 u.toNNReal
    have hm := hB.integral_ornsteinUhlenbeckPathwise 1 0 1 0 u.toNNReal
    have hmem := hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 u.toNNReal
    rw [variance_eq_integral hmem.aemeasurable, hm, ornsteinUhlenbeckMean_apply] at hv
    simp only [mul_zero, add_zero, sub_zero] at hv
    rw [coe_ornsteinUhlenbeckVar one_pos u.toNNReal.coe_nonneg 1] at hv
    simp_rw [funext (hU_eq u)]
    rw [hv]; simp only [mul_one, one_pow]
  have hU_mem_all (r : ℝ) : MemLp (U r) 2 P := by
    simp_rw [funext (hU_eq r)]
    exact hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
  have hU_int_T : ∀ {T : ℝ}, 0 < T →
      Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P) := by
    intro T hT
    have hmeas : AEStronglyMeasurable (Function.uncurry U)
        ((volume.restrict (Ioc 0 T)).prod P) :=
      aestronglyMeasurable_uncurry_Ioc hT hUc fun s _ ↦ (hU_mem_all s).aestronglyMeasurable
    refine integrable_prod_iff (f := fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) (hmeas.pow 2) |>.mpr
      ⟨Eventually.of_forall fun r ↦ (hU_mem_all r).integrable_sq, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), hOU_unit]
    have : Continuous (fun r : ℝ ↦ (r.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (by fun_prop : Continuous fun r : ℝ ↦
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r.toNNReal : ℝ)))).integrableOn_Ioc.integrable
  have hH_bi : TauCeti.BrownianIntegrable ℱ P (fun s ω ↦ (1 : ℝ) * U (s : ℝ) ω) := by
    refine ⟨hU_pred, fun T ↦ ?_⟩
    have heq_f : Function.uncurry (fun (s : ℝ≥0) ω ↦ (1 : ℝ) * U (s : ℝ) ω) =
        (Function.uncurry U) ∘ (fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), p.2)) := by
      ext ⟨s, ω⟩; simp
    rw [heq_f]
    rcases eq_or_lt_of_le (NNReal.coe_nonneg T) with hT0 | hTpos
    · have hzero : Measure.comap NNReal.toReal (volume.restrict (Ioc (0 : ℝ) T)) = 0 := by
        rw [← hT0, Ioc_self, Measure.restrict_empty, Measure.comap_zero]
      rw [hzero, Measure.zero_prod]
      simp
    · have hmeas_R : AEStronglyMeasurable (Function.uncurry U)
          ((volume.restrict (Ioc (0 : ℝ) T)).prod P) :=
        aestronglyMeasurable_uncurry_Ioc hTpos hUc fun s _ ↦ (hU_mem_all s).aestronglyMeasurable
      have hMemLp_R : MemLp (Function.uncurry U) 2
          ((volume.restrict (Ioc (0 : ℝ) T)).prod P) :=
        memLp_two_iff_integrable_sq hmeas_R |>.mpr (hU_int_T hTpos)
      have hembNN : MeasurableEmbedding (NNReal.toReal) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ici
      have hmpNN : MeasurePreserving NNReal.toReal
          (Measure.comap NNReal.toReal (volume.restrict (Ioc (0 : ℝ) T)))
          (volume.restrict (Ioc (0 : ℝ) T)) := by
        refine ⟨hembNN.measurable, Measure.ext fun s hs ↦ ?_⟩
        have hrange : range NNReal.toReal = Ici (0 : ℝ) := NNReal.range_coe
        rw [Measure.map_apply hembNN.measurable hs, hembNN.comap_apply,
          image_preimage_eq_inter_range, hrange, inter_comm,
          Measure.restrict_apply (measurableSet_Ici.inter hs), Measure.restrict_apply hs,
          inter_assoc]
        congr 1
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ici]
        exact ⟨fun h ↦ h.2, fun ⟨h1, h2, h3⟩ ↦ ⟨h2.le, h1, h2, h3⟩⟩
      exact hMemLp_R.comp_measurePreserving (hmpNN.prod (MeasurePreserving.id P))
  refine ⟨inferInstance, ℱ, B, hBf, W, X, U, hB.cont, fun _ _ ↦ rfl, hOU, hUc,
    fun s hs ↦ ?_, fun s _ ↦ hU_mem_all s, hU_int_T one_pos, ?_, ?_, hH_bi, ?_⟩
  · simpa [Real.coe_toNNReal s hs.1] using hU_adapt s.toNNReal
  · intro u hu
    rw [hOU_unit, Real.coe_toNNReal u hu.1.le]
    nlinarith [Real.exp_pos (-2 * u)]
  · intro s hs
    rw [hOU_unit, Real.coe_toNNReal s hs.1.le]
    have hexp : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hs.1])
    linarith
  · intro θ hθ_cont
    have hvar_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < ∫ ω, (U s ω) ^ 2 ∂P := fun s hs ↦ by
      rw [hOU_unit, Real.coe_toNNReal s hs.1.le]
      have hexp : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hs.1])
      linarith
    have hvar_cont : ContinuousOn (fun s ↦ ∫ ω, (U s ω) ^ 2 ∂P) (Icc 0 1) := by
      simp_rw [hOU_unit]
      have : Continuous (fun s : ℝ ↦ (s.toNNReal : ℝ)) :=
        NNReal.continuous_coe.comp continuous_real_toNNReal
      exact (by fun_prop : Continuous fun s : ℝ ↦
        (1 / 2 : ℝ) * (1 - Real.exp (-2 * (s.toNNReal : ℝ)))).continuousOn
    have hmeas_prod : AEStronglyMeasurable (Function.uncurry U)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) :=
      aestronglyMeasurable_uncurry_Ioc one_pos hUc fun s _ ↦ (hU_mem_all s).aestronglyMeasurable
    have hint_prod : Integrable (fun p : Ω × ℝ ↦ (1 : ℝ) * U p.2 p.1 * ((θ p.2 - 1) * U p.2 p.1))
        (P.prod (volume.restrict (Ioc 0 1))) := by
      obtain ⟨M_θ, hMθ⟩ : ∃ M_θ : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |θ s - 1| ≤ M_θ := by
        rcases (isCompact_Icc.image_of_continuousOn (hθ_cont.sub continuousOn_const).abs).bddAbove
          with ⟨M_θ, hM⟩
        exact ⟨M_θ, fun s hs ↦ hM ⟨s, hs, rfl⟩⟩
      have hswap : Integrable (fun p : ℝ × Ω ↦ (1 : ℝ) * U p.1 p.2 * ((θ p.1 - 1) * U p.1 p.2))
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) := by
        refine ((hU_int_T one_pos).const_mul M_θ).mono' ?_ ?_
        · have hθ_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ θ p.1 - 1)
              ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) := by
            have h1 : AEStronglyMeasurable (fun s : ℝ ↦ θ s - 1)
                (volume.restrict (Ioc (0 : ℝ) 1)) :=
              ((hθ_cont.sub continuousOn_const).mono Ioc_subset_Icc_self).aestronglyMeasurable
                measurableSet_Ioc
            exact h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          exact (hmeas_prod.const_mul 1).mul (hθ_meas.mul hmeas_prod)
        · rw [Measure.restrict_prod_eq_prod_univ,
            ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
          refine ae_of_all _ fun ⟨s, ω⟩ hmem ↦ ?_
          have hsIcc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hmem.1
          rw [Real.norm_eq_abs, show (1 : ℝ) * U s ω * ((θ s - 1) * U s ω) =
              (θ s - 1) * (U s ω) ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg (U s ω))]
          exact mul_le_mul_of_nonneg_right (hMθ s hsIcc) (sq_nonneg _)
      exact hswap.swap.congr (ae_of_all _ fun ⟨_, _⟩ ↦ by simp)
    simpa only [Real.toNNReal_one] using martingale_weightedInnovationIntegral_iff (σ := 1)
      hBf hB.cont one_pos continuousOn_const (fun _ _ ↦ zero_lt_one) hθ_cont hH_bi hint_prod
      hvar_cont hvar_pos

end InnovationMartingales

end Papers.arxiv_2406_14738
