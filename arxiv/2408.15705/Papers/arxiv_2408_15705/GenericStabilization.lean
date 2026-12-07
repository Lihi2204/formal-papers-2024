module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.LyapunovStability
public import Papers.arxiv_2408_15705.Observability

import all Papers.arxiv_2408_15705.InhomogeneousLinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Generic Exponential Stabilization via Observability (`Theorem th:ES.2`)

This module completes the formalization of `arXiv:2408.15705v2` (Section 3.2, `main.tex:628–654`
and `main.tex:778–887`, Theorem `th:ES.2`), deducing uniform linear and small-data nonlinear
exponential stabilization from the linear observability inequality (`Observability.lean`):

1. **Zero-forcing trace reduction and linear energy-trace dissipation**: proves
   `inhomTraceUxRCLM_zero_right`, `inhomTraceZ1RCLM_zero_right`, `inhomTraceVx0RCLM_zero_right`,
   and `totalEnergy_hsSemigroup_add_traces_le` (`main.tex:634`).
2. **Uniform linear exponential decay (`\eqref{eq:Obs.0}`, `main.tex:636–654`)**: combines
   `linear_observability_inequality` (`T > h`) with `totalEnergy_hsSemigroup_add_traces_le` to
   obtain `hsSemigroup_step_contraction` (`‖S(T) U₀‖ ≤ δ ‖U₀‖` with `δ ∈ (0, 1)`) and
   `linear_exponential_stabilization`.
3. **Duhamel splitting and nonlinear Morawetz bound (`\eqref{eq:ES.nl}`–`\eqref{eq:nl.0}`)**:
   proves `localNonlinearTraj_eq_semigroup_add_inhom` (`U = U₁ + U₂`),
   `norm_localNonlinearTraj_terminal_le_of_step_contraction`, and the `H¹` Kato-space Morawetz
   estimate `norm_localNonlinearKato_le_of_morawetz` (`‖w‖ ≤ genericStabilizationKatoBound * ‖U₀‖`)
   for `‖U₀‖ ≤ 3 / (32 * L^(3/2))` by combining `lyapunovV1_inhomStateTraj_sub_eq`,
   `hsForcing_morawetz_pairing_eq`, `setIntegral_value_pow_three_le`, and
   `three_mul_setIntegral_morawetz_mixed_le`.
4. **Generic nonlinear exponential stabilization (`Theorem th:ES.2`, `main.tex:187–192`)**: proves
   `localNonlinearTraj_terminal_contraction`, `generic_exponential_stabilization_of_horizon`,
   `generic_exponential_stabilization`, and the non-degenerate domain check
   `nonvacuity_generic_exponential_stabilization`.

## Main declarations

* `Papers.«arxiv-2408.15705».totalEnergy_hsSemigroup_add_traces_le`: linear energy-trace
  dissipation inequality on `[0, T]`.
* `Papers.«arxiv-2408.15705».hsSemigroup_step_contraction`,
  `Papers.«arxiv-2408.15705».linear_exponential_stabilization`: one-step contraction and uniform
  exponential decay of `hsSemigroup`.
* `Papers.«arxiv-2408.15705».morawetzLinearConst`,
  `Papers.«arxiv-2408.15705».genericStabilizationKatoBound`,
  `Papers.«arxiv-2408.15705».norm_localNonlinearKato_le_of_morawetz`: nonlinear Morawetz
  gradient and Kato-norm estimate (`\eqref{eq:nl.0}`).
* `Papers.«arxiv-2408.15705».generic_exponential_stabilization_of_horizon`,
  `Papers.«arxiv-2408.15705».generic_exponential_stabilization`: **Theorem `th:ES.2`**.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 3.2, `\eqref{eq:Obs.0}` (`main.tex:628–654`):
    `totalEnergy_hsSemigroup_add_traces_le`, `hsSemigroup_step_contraction`, and
    `linear_exponential_stabilization`.
  * Section 1.1 & Section 3.2, Theorem `th:ES.2` (`main.tex:187–192`, `778–887`):
    `localNonlinearTraj_eq_semigroup_add_inhom`,
    `norm_localNonlinearTraj_terminal_le_of_step_contraction`,
    `norm_localNonlinearKato_le_of_morawetz`, `generic_exponential_stabilization_of_horizon`, and
    `generic_exponential_stabilization`.

## Source notes

* In the proof of Theorem `th:ES.2` (`main.tex:820, 863`), fixing the Young parameter at `1 / 2`
  produces a coefficient `(1 / 2) max (9 C L^2 / 4, 1)` that cannot be absorbed into `3 / 4` when
  `L` is large; absorbing the cubic and mixed nonlinear terms via the small-data threshold
  `‖U₀‖ ≤ 3 / (32 * (L * Real.sqrt L))` (using `\eqref{eq:nlT.1}`–`\eqref{eq:nlT.2}`,
  `main.tex:591–608`) avoids this restriction and establishes Theorem `th:ES.2` for all `L > 0`.

-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Zero-Forcing Trace Reduction and Linear Exponential Decay (`main.tex:628–654`) -/

section LinearExponentialDecay

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β) (T : ℝ) [Fact (0 < T)]

omit [Fact (0 < T)] in
private lemma classicalForcingToLp_zero :
    classicalForcingToLp L α β h T (classicalForcingZero L α β h) = 0 := by
  apply Lp.ext
  filter_upwards [(memLp_classicalForcing L α β h T (classicalForcingZero L α β h)).coeFn_toLp,
    Lp.coeFn_zero (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))] with s h1 h2
  exact h1.trans ((show (classicalForcingZero L α β h).toFun s = 0 from rfl).trans h2.symm)

private lemma classicalInhomCurve_zero_forcing
    (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    classicalInhomCurve hcond U₀ (classicalForcingZero L α β h) t =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (U₀ : HirotaSatsumaState L β h) := by
  let τ : Icc 0 T := ⟨t, ht0, htT⟩
  rw [← classicalInhomTraj_apply hcond T U₀ _ τ, ← inhomStateTrajCLM_apply_coe,
    classicalForcingToLp_zero, inhomStateTrajCLM_zero_right]

/-- At zero forcing `f = 0`, `inhomTraceUxRCLM` reduces to `linearTraceUxRCLM`. -/
theorem inhomTraceUxRCLM_zero_right (U₀ : HirotaSatsumaState L β h) :
    inhomTraceUxRCLM L α β h hcond T (U₀, 0) = linearTraceUxRCLM L α β h hcond T U₀ := by
  let trI := inhomTraceUxRCLM L α β h hcond T
  let trL := linearTraceUxRCLM L α β h hcond T
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀
    (isClosed_eq (trI.continuous.comp (continuous_id.prodMk continuous_const)) trL.continuous)
    fun U ↦ ?_
  rw [← classicalForcingToLp_zero L α β h T, inhomTraceUxRCLM_apply_coe,
    linearTraceUxRCLM_apply_coe]
  apply Lp.ext
  filter_upwards [(memLp_classicalInhomTraceUx hcond T U (classicalForcingZero L α β h)).coeFn_toLp,
    (memLp_linearTraceUxR L α β h hcond T U).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  rw [h1, h2, classicalInhomUxL_def, classicalInhomLiftU_of_nonneg hcond U _ ht.1.le]
  congr 2
  refine hsLiftU_eq_of_value_eq (L := L) (α := α) (β := β) (h := h) _ ?_
  rw [value_hsLiftU, classicalInhomCurve_zero_forcing L α β h hcond T U ht.1.le ht.2.le]

/-- At zero forcing `f = 0`, `inhomTraceZ1RCLM` reduces to `linearTraceZ1RCLM`. -/
theorem inhomTraceZ1RCLM_zero_right (U₀ : HirotaSatsumaState L β h) :
    inhomTraceZ1RCLM L α β h hcond T (U₀, 0) = linearTraceZ1RCLM L α β h hcond T U₀ := by
  let trI := inhomTraceZ1RCLM L α β h hcond T
  let trL := linearTraceZ1RCLM L α β h hcond T
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀
    (isClosed_eq (trI.continuous.comp (continuous_id.prodMk continuous_const)) trL.continuous)
    fun U ↦ ?_
  rw [← classicalForcingToLp_zero L α β h T, inhomTraceZ1RCLM_apply_coe,
    linearTraceZ1RCLM_apply_coe]
  apply Lp.ext
  filter_upwards [(memLp_classicalInhomTraceZ1 hcond T U (classicalForcingZero L α β h)).coeFn_toLp,
    (memLp_linearTraceZ1R L α β h hcond T U).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  rw [h1, h2, classicalInhomZ1_def, classicalInhomLiftZ_of_nonneg hcond U _ ht.1.le]
  congr 2
  refine hsLiftZ_eq_of_value_eq (L := L) (α := α) (β := β) (h := h) _ ?_
  rw [value_hsLiftZ, classicalInhomCurve_zero_forcing L α β h hcond T U ht.1.le ht.2.le]

/-- At zero forcing `f = 0`, `inhomTraceVx0RCLM` reduces to `linearTraceVx0RCLM`. -/
theorem inhomTraceVx0RCLM_zero_right (U₀ : HirotaSatsumaState L β h) :
    inhomTraceVx0RCLM L α β h hcond T (U₀, 0) = linearTraceVx0RCLM L α β h hcond T U₀ := by
  let trI := inhomTraceVx0RCLM L α β h hcond T
  let trL := linearTraceVx0RCLM L α β h hcond T
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on U₀
    (isClosed_eq (trI.continuous.comp (continuous_id.prodMk continuous_const)) trL.continuous)
    fun U ↦ ?_
  rw [← classicalForcingToLp_zero L α β h T, inhomTraceVx0RCLM_apply_coe,
    linearTraceVx0RCLM_apply_coe]
  apply Lp.ext
  filter_upwards
    [(memLp_classicalInhomTraceVx0 hcond T U (classicalForcingZero L α β h)).coeFn_toLp,
    (memLp_linearTraceVx0R L α β h hcond T U).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
  rw [h1, h2, classicalInhomVx0_def, classicalInhomLiftV_of_nonneg hcond U _ ht.1.le]
  congr 2
  refine hsLiftV_eq_of_value_eq (L := L) (α := α) (β := β) (h := h) _ ?_
  rw [value_hsLiftV, classicalInhomCurve_zero_forcing L α β h hcond T U ht.1.le ht.2.le]

/-- Quantitative linear energy-trace dissipation inequality on `[0, T]` (`main.tex:634`) for all
initial states `U₀ ∈ H`:
`E(S(T) U₀) + dissipationConst α β * (‖u_x(·, L)‖² + ‖z(·, 1)‖² + ‖v_x(·, 0)‖²) ≤ E(U₀)`. -/
theorem totalEnergy_hsSemigroup_add_traces_le (U₀ : HirotaSatsumaState L β h) :
    HirotaSatsumaState.totalEnergy
        ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀) +
      dissipationConst α β *
        (‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +
          ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 +
          ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2) ≤
      HirotaSatsumaState.totalEnergy U₀ := by
  have hT : 0 < T := Fact.out
  have hen := totalEnergy_inhomStateTraj_sub_le L α β h hcond T U₀ 0 le_rfl hT.le le_rfl
  have hrhs0 : ∫ r in Ioo 0 T, ⟪(0 : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) r,
      HirotaSatsumaState.spatialPairCLM
        (inhomStateTrajCLM L α β h hcond T (U₀, 0) (Set.projIcc 0 T hT.le r))⟫_ℝ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl le_rfl)
      (Lp.coeFn_zero (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T)))] with r hr
    simp only [hr, Pi.zero_apply, inner_zero_left]
  rw [hrhs0] at hen
  simp only [inhomStateTrajCLM_zero_right,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply,
    inhomTraceUxRCLM_zero_right, inhomTraceZ1RCLM_zero_right, inhomTraceVx0RCLM_zero_right,
    setIntegral_sq_eq_norm_sq] at hen
  linarith

/-- One-step contraction of `hsSemigroup` at any observation time `T > h` (`\eqref{eq:Obs.0}`,
`main.tex:636–641`): there exists `δ ∈ (0, 1)` such that `‖S(T) U₀‖ ≤ δ * ‖U₀‖` for all
`U₀ ∈ H`. -/
theorem hsSemigroup_step_contraction (hhT : h < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ U₀ : HirotaSatsumaState L β h,
      ‖(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀‖ ≤ δ * ‖U₀‖ := by
  have hβ : 0 < β := Fact.out
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  obtain ⟨Cobs, hCobs_pos, hobs⟩ := linear_observability_inequality L α β h hcond T hhT
  let C₁ : ℝ := Cobs / (2 * dissipationConst α β)
  have hC₁_pos : 0 < C₁ := div_pos hCobs_pos (by positivity)
  let δ : ℝ := Real.sqrt (C₁ / (1 + C₁))
  have hfrac_pos : 0 < C₁ / (1 + C₁) := div_pos hC₁_pos (by linarith)
  have hfrac_lt : C₁ / (1 + C₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨δ, Real.sqrt_pos.mpr hfrac_pos,
    (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hfrac_lt), fun U₀ ↦ ?_⟩
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let trsum : ℝ := ‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +
    ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 +
    ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2
  have hdiss := totalEnergy_hsSemigroup_add_traces_le L α β h hcond T U₀
  have hmono := totalEnergy_hsSemigroup_le L α β h hcond U₀ T
  have hE₀_le : HirotaSatsumaState.totalEnergy U₀ ≤ C₁ * (dissipationConst α β * trsum) := by
    rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq]
    have hc1 : C₁ * dissipationConst α β = Cobs / 2 := by
      dsimp only [C₁]; field_simp [hK.ne']
    calc (1 / 2 : ℝ) * ‖U₀‖ ^ 2
        ≤ (1 / 2 : ℝ) * (Cobs * trsum) := by gcongr; exact hobs U₀
      _ = (Cobs / 2) * trsum := by ring
      _ = C₁ * (dissipationConst α β * trsum) := by rw [← hc1, mul_assoc]
  have hstep : (1 + C₁) * HirotaSatsumaState.totalEnergy (S.realOperator T U₀) ≤
      C₁ * HirotaSatsumaState.totalEnergy U₀ := by
    have hmul : C₁ * HirotaSatsumaState.totalEnergy (S.realOperator T U₀) +
        C₁ * (dissipationConst α β * trsum) ≤ C₁ * HirotaSatsumaState.totalEnergy U₀ := by
      linarith [mul_le_mul_of_nonneg_left hdiss hC₁_pos.le]
    have hST_le : HirotaSatsumaState.totalEnergy (S.realOperator T U₀) ≤
        C₁ * (dissipationConst α β * trsum) := hmono.trans hE₀_le
    linarith
  rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
    HirotaSatsumaState.totalEnergy_eq_half_norm_sq] at hstep
  have hsq : ‖S.realOperator T U₀‖ ^ 2 ≤ (δ * ‖U₀‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hfrac_pos.le]
    have hmul : (1 + C₁) * ‖S.realOperator T U₀‖ ^ 2 ≤ C₁ * ‖U₀‖ ^ 2 := by linarith
    calc ‖S.realOperator T U₀‖ ^ 2
        ≤ (C₁ * ‖U₀‖ ^ 2) / (1 + C₁) := (le_div_iff₀' (by linarith)).2 hmul
      _ = C₁ / (1 + C₁) * ‖U₀‖ ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Uniform linear exponential stabilization (`main.tex:642–654`) for any observation time
`T > h`: there exist `κ, μ > 0` such that `E(S(t) U₀) ≤ κ * E(U₀) * exp (-μ * t)` for all
`U₀ ∈ H` and all `t ≥ 0`. -/
theorem linear_exponential_stabilization (hhT : h < T) :
    ∃ κ > 0, ∃ μ > 0, ∀ (U₀ : HirotaSatsumaState L β h) {t : ℝ}, 0 ≤ t →
      HirotaSatsumaState.totalEnergy
          ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t U₀) ≤
        κ * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-μ * t) := by
  have hβ : 0 < β := Fact.out
  have hh : 0 < h := Fact.out
  have hT : 0 < T := Fact.out
  obtain ⟨δ, hδ_pos, hδ_lt, hstep⟩ := hsSemigroup_step_contraction L α β h hcond T hhT
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let δ₂ : ℝ := δ ^ 2
  have hδ₂_pos : 0 < δ₂ := sq_pos_of_pos hδ_pos
  have hδ₂_lt : δ₂ < 1 := by
    have h : δ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hδ_lt hδ_pos.le two_ne_zero
    simpa only [one_pow] using h
  let κ : ℝ := 1 / δ₂
  let μ : ℝ := -(Real.log δ₂) / T
  have hlog_neg : Real.log δ₂ < 0 := Real.log_neg hδ₂_pos hδ₂_lt
  have hκ_pos : 0 < κ := div_pos one_pos hδ₂_pos
  have hμ_pos : 0 < μ := div_pos (neg_pos.mpr hlog_neg) hT
  refine ⟨κ, hκ_pos, μ, hμ_pos, fun U₀ t ht ↦ ?_⟩
  have hgrid_norm : ∀ m : ℕ, ‖S.realOperator ((m : ℝ) * T) U₀‖ ≤ δ ^ m * ‖U₀‖ := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have heq : S.realOperator (((m + 1 : ℕ) : ℝ) * T) U₀ =
          S.realOperator T (S.realOperator ((m : ℝ) * T) U₀) := by
        rw [show (((m + 1 : ℕ) : ℝ) * T) = T + (m : ℝ) * T by push_cast; ring]
        exact S.realOperator_add_apply T ((m : ℝ) * T) hT.le (by positivity) U₀
      rw [heq]
      calc ‖S.realOperator T (S.realOperator ((m : ℝ) * T) U₀)‖
          ≤ δ * ‖S.realOperator ((m : ℝ) * T) U₀‖ := hstep _
        _ ≤ δ * (δ ^ m * ‖U₀‖) := mul_le_mul_of_nonneg_left ih hδ_pos.le
        _ = δ ^ (m + 1) * ‖U₀‖ := by rw [pow_succ']; ring
  let m : ℕ := Nat.floor (t / T)
  have hm_le : (m : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have ht_lt : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hm_nn : 0 ≤ (m : ℝ) * T := by positivity
  have hE_ant := totalEnergy_hsSemigroup_antitone L α β h hcond U₀ hm_nn hm_le
  have hE_grid : HirotaSatsumaState.totalEnergy (S.realOperator ((m : ℝ) * T) U₀) ≤
      δ₂ ^ m * HirotaSatsumaState.totalEnergy U₀ := by
    rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
      HirotaSatsumaState.totalEnergy_eq_half_norm_sq]
    have hsq : ‖S.realOperator ((m : ℝ) * T) U₀‖ ^ 2 ≤ (δ ^ m * ‖U₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgrid_norm m) 2
    calc (1 / 2 : ℝ) * ‖S.realOperator ((m : ℝ) * T) U₀‖ ^ 2
        ≤ (1 / 2 : ℝ) * (δ ^ m * ‖U₀‖) ^ 2 := by gcongr
      _ = δ₂ ^ m * ((1 / 2 : ℝ) * ‖U₀‖ ^ 2) := by
          dsimp only [δ₂]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]; ring
  have hpow_exp : δ₂ ^ m = Real.exp (-μ * ((m : ℝ) * T)) := by
    nth_rw 1 [← Real.exp_log hδ₂_pos]
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [μ]; field_simp [hT.ne']
  have hexp_le : Real.exp (-μ * ((m : ℝ) * T)) ≤ κ * Real.exp (-μ * t) := by
    have hμT : Real.exp (μ * T) = κ := by
      dsimp only [μ, κ]; rw [div_mul_cancel₀ _ hT.ne', Real.exp_neg, Real.exp_log hδ₂_pos, one_div]
    have harg : -μ * ((m : ℝ) * T) ≤ μ * T + (-μ * t) := by
      have : -μ * ((m : ℝ) * T) = μ * T + (-μ * (((m : ℝ) + 1) * T)) := by ring
      linarith [mul_le_mul_of_nonneg_left ht_lt.le hμ_pos.le]
    calc Real.exp (-μ * ((m : ℝ) * T))
        ≤ Real.exp (μ * T + (-μ * t)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (μ * T) * Real.exp (-μ * t) := Real.exp_add _ _
      _ = κ * Real.exp (-μ * t) := by rw [hμT]
  have hE₀_nn : 0 ≤ HirotaSatsumaState.totalEnergy U₀ :=
    HirotaSatsumaState.totalEnergy_nonneg hβ.le hh.le U₀
  calc HirotaSatsumaState.totalEnergy (S.realOperator t U₀)
      ≤ HirotaSatsumaState.totalEnergy (S.realOperator ((m : ℝ) * T) U₀) := hE_ant
    _ ≤ δ₂ ^ m * HirotaSatsumaState.totalEnergy U₀ := hE_grid
    _ = Real.exp (-μ * ((m : ℝ) * T)) * HirotaSatsumaState.totalEnergy U₀ := by rw [hpow_exp]
    _ ≤ (κ * Real.exp (-μ * t)) * HirotaSatsumaState.totalEnergy U₀ :=
        mul_le_mul_of_nonneg_right hexp_le hE₀_nn
    _ = κ * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-μ * t) := by ring

end LinearExponentialDecay

/-! ### 2. Nonlinear Splitting and Morawetz Bound (`\eqref{eq:ES.nl}`–`\eqref{eq:nl.0}`) -/

section NonlinearSplitting

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- Duhamel decomposition `U = U₁ + U₂` of `localNonlinearTraj` into the linear semigroup orbit
and the zero-initial-data forced trajectory (`main.tex:780–801`). -/
theorem localNonlinearTraj_eq_semigroup_add_inhom {T : ℝ} [Fact (0 < T)]
    {U₀ : HirotaSatsumaState L β h} (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) (t : Icc 0 T) :
    localNonlinearTraj L α β h hcond T hU₀ t =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t.1 U₀ +
        inhomStateTrajCLM L α β h hcond T
          (0, katoHSForcing (Fact.out : 0 < L) (localNonlinearKato L α β h hcond T hU₀)) t := by
  have hL : 0 < L := Fact.out
  let f := katoHSForcing hL (localNonlinearKato L α β h hcond T hU₀)
  have hU_eq : localNonlinearTraj L α β h hcond T hU₀ t =
      inhomStateTrajCLM L α β h hcond T (U₀, f) t :=
    (localNonlinearTraj_eq_bochnerDuhamel L α β h hcond T hU₀ t).trans
      (inhomStateTrajCLM_apply_eq_bochnerDuhamel L α β h hcond T U₀ f t).symm
  have hsplit : (U₀, f) = (U₀, 0) + (0, f) := Prod.ext (add_zero U₀).symm (zero_add f).symm
  rw [hU_eq, hsplit, (inhomStateTrajCLM L α β h hcond T).map_add, ContinuousMap.add_apply,
    inhomStateTrajCLM_zero_right]

/-- Terminal-state estimate `\eqref{eq:ES.nl}` (`main.tex:804–811`): given a one-step linear
contraction `‖S(T) U₀‖ ≤ δ * ‖U₀‖`,
`‖U(T)‖ ≤ δ * ‖U₀‖ + 6 * katoNonlinearityConst L T * ‖w‖ ^ 2`. -/
theorem norm_localNonlinearTraj_terminal_le_of_step_contraction {T : ℝ} [Fact (0 < T)]
    {δ : ℝ} {U₀ : HirotaSatsumaState L β h}
    (hstep : ‖(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator T U₀‖ ≤
      δ * ‖U₀‖)
    (hU₀ : ‖U₀‖ ≤ nonlinearSmallRadius L α β T) :
    ‖localNonlinearTraj L α β h hcond T hU₀
        ⟨T, right_mem_Icc.2 (Fact.out : 0 < T).le⟩‖ ≤
      δ * ‖U₀‖ +
        6 * katoNonlinearityConst L T * ‖localNonlinearKato L α β h hcond T hU₀‖ ^ 2 := by
  have hL : 0 < L := Fact.out
  have hT : 0 < T := Fact.out
  let w := localNonlinearKato L α β h hcond T hU₀
  let f := katoHSForcing hL w
  have hU2 : ‖inhomStateTrajCLM L α β h hcond T (0, f) ⟨T, right_mem_Icc.2 hT.le⟩‖ ≤
      6 * katoNonlinearityConst L T * ‖w‖ ^ 2 := by
    calc ‖inhomStateTrajCLM L α β h hcond T (0, f) ⟨T, right_mem_Icc.2 hT.le⟩‖
        ≤ ‖inhomStateTrajCLM L α β h hcond T (0, f)‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ 2 * (‖(0 : HirotaSatsumaState L β h)‖ + ‖f‖) :=
          norm_inhomStateTrajCLM_le L α β h hcond T 0 f
      _ = 2 * ‖f‖ := by rw [norm_zero, zero_add]
      _ ≤ 2 * (3 * katoNonlinearityConst L T * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_katoHSForcing_le hL w) zero_le_two
      _ = 6 * katoNonlinearityConst L T * ‖w‖ ^ 2 := by ring
  rw [localNonlinearTraj_eq_semigroup_add_inhom L α β h hcond hU₀ ⟨T, right_mem_Icc.2 hT.le⟩]
  exact (norm_add_le _ _).trans (add_le_add hstep hU2)

end NonlinearSplitting

section MorawetzConstants

/-- Linear Morawetz energy-trace constant `L / 2 + (L / 2) * (α ^ 2 + β ^ 2) / (2 * K_{α,β})`
controlling `∫₀ᵀ ((3/4) ‖u_x‖² + (3/2) ‖v_x‖²) dt` in `\eqref{eq:nl.0}`. -/
@[expose] def morawetzLinearConst (L α β : ℝ) : ℝ :=
  L / 2 + (L / 2) * (α ^ 2 + β ^ 2) / (2 * dissipationConst α β)

/-- Uniform `T`-independent Kato-norm multiplier
`1 + √((8 / 3) * morawetzLinearConst L α β)` on `‖U₀‖` for small initial data. -/
@[expose] def genericStabilizationKatoBound (L α β : ℝ) : ℝ :=
  1 + Real.sqrt ((8 / 3 : ℝ) * morawetzLinearConst L α β)

/-- Positivity of `morawetzLinearConst L α β`. -/
theorem morawetzLinearConst_pos (L α β : ℝ) [Fact (0 < L)] [Fact (0 < β)]
    (hcond : IsAdmissibleGain α β) : 0 < morawetzLinearConst L α β := by
  have hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  unfold morawetzLinearConst
  positivity

/-- Positivity of `genericStabilizationKatoBound L α β`. -/
theorem genericStabilizationKatoBound_pos (L α β : ℝ) :
    0 < genericStabilizationKatoBound L α β := by
  unfold genericStabilizationKatoBound
  linarith [Real.sqrt_nonneg ((8 / 3 : ℝ) * morawetzLinearConst L α β)]

private lemma norm_fst_le_norm_spatialPair' (L : ℝ) (y : SpatialPairL2 L) :
    ‖SpatialPairL2.fst y‖ ≤ ‖y‖ := by
  have hsq : ‖SpatialPairL2.fst y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.snd y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_snd_le_norm_spatialPair' (L : ℝ) (y : SpatialPairL2 L) :
    ‖SpatialPairL2.snd y‖ ≤ ‖y‖ := by
  have hsq : ‖SpatialPairL2.snd y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.fst y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_sq_spatialDeriv_eq_add (L : ℝ) {T : ℝ}
    (g : Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T))) :
    ‖g‖ ^ 2 =
      ‖(SpatialPairL2.fstCLM L).compLpL 2 (volume.restrict (Ioo 0 T)) g‖ ^ 2 +
        ‖(SpatialPairL2.sndCLM L).compLpL 2 (volume.restrict (Ioo 0 T)) g‖ ^ 2 := by
  let μ := volume.restrict (Ioo 0 T)
  let fstLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.fstCLM L).compLpL 2 μ
  let sndLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.sndCLM L).compLpL 2 μ
  rw [← Lp.integral_norm_sq_eq_norm_sq g, ← Lp.integral_norm_sq_eq_norm_sq (fstLp g),
    ← Lp.integral_norm_sq_eq_norm_sq (sndLp g),
    ← integral_add (Lp.memLp (fstLp g)).norm.integrable_sq
      (Lp.memLp (sndLp g)).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [(SpatialPairL2.fstCLM L).coeFn_compLpL g,
    (SpatialPairL2.sndCLM L).coeFn_compLpL g] with τ h1 h2
  change ‖g τ‖ ^ 2 = ‖fstLp g τ‖ ^ 2 + ‖sndLp g τ‖ ^ 2
  rw [h1, h2, SpatialPairL2.fstCLM_apply, SpatialPairL2.sndCLM_apply, SpatialPairL2.norm_sq_eq]

end MorawetzConstants

section SpatialNormHelpers

variable (L β h : ℝ) [Fact (0 < β)] [Fact (0 < h)]

private lemma norm_u_le_norm_state' (U : HirotaSatsumaState L β h) : ‖U.u‖ ≤ ‖U‖ := by
  have hsq : ‖U.u‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [HirotaSatsumaState.norm_sq_eq]
    have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
    linarith [sq_nonneg ‖U.v‖, mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖U.z‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_spatialPairCLM_le' (U : HirotaSatsumaState L β h) :
    ‖HirotaSatsumaState.spatialPairCLM U‖ ≤ ‖U‖ := by
  rw [HirotaSatsumaState.spatialPairCLM_apply]
  have hsq : ‖SpatialPairL2.mkPair U.u U.v‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [SpatialPairL2.norm_sq_mkPair, HirotaSatsumaState.norm_sq_eq]
    have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
    linarith [mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖U.z‖)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end SpatialNormHelpers

section MorawetzIntegrability

variable (L β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]

private lemma integrable_morawetz_nonlinear_pairing {T : ℝ} [Fact (0 < T)]
    (U : C(Icc 0 T, HirotaSatsumaState L β h))
    (f : Lp (SpatialPairL2 L) 1 (volume.restrict (Ioo 0 T))) :
    Integrable (fun τ ↦
      affineWeightBilinear L L (-1) (U (Set.projIcc 0 T (Fact.out : 0 < T).le τ)).u
          (SpatialPairL2.fst (f τ)) +
        affineWeightBilinear L 0 1 (U (Set.projIcc 0 T (Fact.out : 0 < T).le τ)).v
          (SpatialPairL2.snd (f τ)))
      (volume.restrict (Ioo 0 T)) := by
  have hT : 0 < T := Fact.out
  let μ := volume.restrict (Ioo 0 T)
  let Bu := affineWeightBilinear L L (-1)
  let Bv := affineWeightBilinear L 0 1
  let C : ℝ := (‖Bu‖ + ‖Bv‖) * ‖U‖
  have hproj : Continuous fun τ : ℝ ↦ U (Set.projIcc 0 T hT.le τ) :=
    U.continuous.comp continuous_projIcc
  have hf_meas : AEStronglyMeasurable (⇑f) μ := Lp.aestronglyMeasurable f
  have h1_meas : AEStronglyMeasurable
      (fun τ ↦ Bu (U (Set.projIcc 0 T hT.le τ)).u (SpatialPairL2.fst (f τ))) μ :=
    (Bu.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((HirotaSatsumaState.uCLM.continuous.comp hproj).aestronglyMeasurable.prodMk
        ((SpatialPairL2.fstCLM L).continuous.comp_aestronglyMeasurable hf_meas))).congr
      (ae_of_all _ fun τ ↦ by
        simp only [Function.comp_apply, HirotaSatsumaState.uCLM_apply, SpatialPairL2.fstCLM_apply])
  have h2_meas : AEStronglyMeasurable
      (fun τ ↦ Bv (U (Set.projIcc 0 T hT.le τ)).v (SpatialPairL2.snd (f τ))) μ :=
    (Bv.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      ((HirotaSatsumaState.vCLM.continuous.comp hproj).aestronglyMeasurable.prodMk
        ((SpatialPairL2.sndCLM L).continuous.comp_aestronglyMeasurable hf_meas))).congr
      (ae_of_all _ fun τ ↦ by
        simp only [Function.comp_apply, HirotaSatsumaState.vCLM_apply, SpatialPairL2.sndCLM_apply])
  refine (((Lp.memLp f).integrable le_rfl).norm.const_mul C).mono' (h1_meas.add h2_meas) ?_
  filter_upwards with τ
  let τ' := Set.projIcc 0 T hT.le τ
  have hu : ‖(U τ').u‖ ≤ ‖U‖ :=
    (norm_u_le_norm_state' L β h (U τ')).trans (ContinuousMap.norm_coe_le_norm U τ')
  have hv : ‖(U τ').v‖ ≤ ‖U‖ := by
    have hsq : ‖(U τ').v‖ ^ 2 ≤ ‖U τ'‖ ^ 2 := by
      rw [HirotaSatsumaState.norm_sq_eq]
      have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
      linarith [sq_nonneg ‖(U τ').u‖, mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖(U τ').z‖)]
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans (ContinuousMap.norm_coe_le_norm U τ')
  have hb1 : ‖Bu (U τ').u (SpatialPairL2.fst (f τ))‖ ≤ ‖Bu‖ * ‖U‖ * ‖f τ‖ :=
    (Bu.le_opNorm₂ _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
        (norm_fst_le_norm_spatialPair' L (f τ)) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hb2 : ‖Bv (U τ').v (SpatialPairL2.snd (f τ))‖ ≤ ‖Bv‖ * ‖U‖ * ‖f τ‖ :=
    (Bv.le_opNorm₂ _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
        (norm_snd_le_norm_spatialPair' L (f τ)) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc ‖Bu (U τ').u (SpatialPairL2.fst (f τ)) + Bv (U τ').v (SpatialPairL2.snd (f τ))‖
      ≤ ‖Bu (U τ').u (SpatialPairL2.fst (f τ))‖ + ‖Bv (U τ').v (SpatialPairL2.snd (f τ))‖ :=
        norm_add_le _ _
    _ ≤ ‖Bu‖ * ‖U‖ * ‖f τ‖ + ‖Bv‖ * ‖U‖ * ‖f τ‖ := add_le_add hb1 hb2
    _ = C * ‖f τ‖ := by dsimp only [C]; ring

end MorawetzIntegrability

section NonlinearMorawetzBounds

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- Nonlinear Morawetz gradient and Kato-space estimate (`\eqref{eq:nl.0}`–`\eqref{eq:nl.1}`,
`main.tex:812–870`): whenever `‖U₀‖ ≤ nonlinearSmallRadius L α β T` and
`‖U₀‖ ≤ 3 / (32 * (L * Real.sqrt L))`, the local nonlinear Kato solution `w` satisfies
`‖w‖ ≤ genericStabilizationKatoBound L α β * ‖U₀‖`. -/
theorem norm_localNonlinearKato_le_of_morawetz {T : ℝ} [Fact (0 < T)]
    {U₀ : HirotaSatsumaState L β h} (hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β T)
    (hU₀_m : ‖U₀‖ ≤ 3 / (32 * (L * Real.sqrt L))) :
    ‖localNonlinearKato L α β h hcond T hU₀_wp‖ ≤
      genericStabilizationKatoBound L α β * ‖U₀‖ := by
  let hL : 0 < L := Fact.out
  have hβ : 0 < β := Fact.out
  have hh : 0 < h := Fact.out
  have hT : 0 < T := Fact.out
  have hK : 0 < dissipationConst α β := dissipationConst_pos hβ hcond
  let μ := volume.restrict (Ioo 0 T)
  let fstLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.fstCLM L).compLpL 2 μ
  let sndLp : Lp (SpatialPairL2 L) 2 μ →L[ℝ] Lp (SpatialL2 L) 2 μ :=
    (SpatialPairL2.sndCLM L).compLpL 2 μ
  let w := localNonlinearKato L α β h hcond T hU₀_wp
  let U := localNonlinearTraj L α β h hcond T hU₀_wp
  let f := katoHSForcing (Fact.out : 0 < L) w
  have hU_eq : inhomStateTrajCLM L α β h hcond T (U₀, f) = U :=
    ContinuousMap.ext fun τ ↦
      (inhomStateTrajCLM_apply_eq_bochnerDuhamel L α β h hcond T U₀ f τ).trans
        (localNonlinearTraj_eq_bochnerDuhamel L α β h hcond T hU₀_wp τ).symm
  have hw_eq : inhomKatoCLM L α β h hcond T (U₀, f) = w :=
    KatoSpace.ext_traj <| ContinuousMap.ext fun τ ↦ by
      rw [inhomKatoCLM_traj_apply, hU_eq, localNonlinearKato_traj_apply]
  have hv1 := lyapunovV1_inhomStateTraj_sub_eq (L := L) (α := α) (β := β) (h := h) hcond T U₀ f
  dsimp only at hv1
  rw [hU_eq, hw_eq] at hv1
  have hv1_T_nn : 0 ≤ lyapunovV1 L (U ⟨T, right_mem_Icc.2 hT.le⟩) := lyapunovV1_nonneg _
  have hv1_0_le : lyapunovV1 L U₀ ≤ (L / 2 : ℝ) * ‖U₀‖ ^ 2 := by
    refine (lyapunovV1_le_half_L_mul_norm_sq U₀).trans ?_
    rw [HirotaSatsumaState.norm_sq_eq]
    have hz_nn : 0 ≤ β * h * ‖U₀.z‖ ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left (show ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 ≤
      ‖U₀.u‖ ^ 2 + ‖U₀.v‖ ^ 2 + β * h * ‖U₀.z‖ ^ 2 by linarith) (by positivity : 0 ≤ L / 2)]
  have htr_le : (L / 2 : ℝ) * ∫ r in Ioo 0 T,
      (α * inhomTraceUxRCLM L α β h hcond T (U₀, f) r +
        β * inhomTraceZ1RCLM L α β h hcond T (U₀, f) r) ^ 2 ≤
      ((L / 2 : ℝ) * (α ^ 2 + β ^ 2) / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 := by
    let trU := inhomTraceUxRCLM L α β h hcond T (U₀, f)
    let trZ := inhomTraceZ1RCLM L α β h hcond T (U₀, f)
    have hcs_int : ∫ r in Ioo 0 T, (α * trU r + β * trZ r) ^ 2 ≤
        (α ^ 2 + β ^ 2) * ((∫ r in Ioo 0 T, (trU r) ^ 2) + ∫ r in Ioo 0 T, (trZ r) ^ 2) := by
      have hi_sum : Integrable (fun r ↦ (α ^ 2 + β ^ 2) * ((trU r) ^ 2 + (trZ r) ^ 2)) μ :=
        ((Lp.memLp trU).integrable_sq.add (Lp.memLp trZ).integrable_sq).const_mul _
      have hi_lhs : Integrable (fun r ↦ (α * trU r + β * trZ r) ^ 2) μ := by
        have hsum := ((Lp.memLp trU).const_mul α).add ((Lp.memLp trZ).const_mul β)
        refine hsum.integrable_sq.congr ?_
        filter_upwards with r; simp [Pi.add_apply]
      have hmono := integral_mono_ae hi_lhs hi_sum (ae_of_all _ fun r ↦ by
        nlinarith [sq_nonneg (α * trZ r - β * trU r)])
      rw [MeasureTheory.integral_const_mul,
        integral_add (Lp.memLp trU).integrable_sq (Lp.memLp trZ).integrable_sq] at hmono
      exact hmono
    have hdiss := totalEnergy_localNonlinearTraj_add_traces_le hcond hU₀_wp le_rfl hT.le le_rfl
    have hEn_nn := HirotaSatsumaState.totalEnergy_nonneg hβ.le hh.le
      (U ⟨T, right_mem_Icc.2 hT.le⟩)
    have hvx_nn : 0 ≤ ∫ r in Ioo 0 T, (inhomTraceVx0RCLM L α β h hcond T (U₀, f) r) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    simp only [localNonlinearTraj_zero, HirotaSatsumaState.totalEnergy_eq_half_norm_sq] at hdiss
    have hsum_tr : (∫ r in Ioo 0 T, (trU r) ^ 2) + (∫ r in Ioo 0 T, (trZ r) ^ 2) ≤
        (1 / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 := by
      have hmul : dissipationConst α β * ((∫ r in Ioo 0 T, (trU r) ^ 2) +
          (∫ r in Ioo 0 T, (trZ r) ^ 2)) ≤ (1 / 2 : ℝ) * ‖U₀‖ ^ 2 := by
        have hvx' : 0 ≤ dissipationConst α β *
            ∫ r in Ioo 0 T, (inhomTraceVx0RCLM L α β h hcond T (U₀, f) r) ^ 2 :=
          mul_nonneg hK.le hvx_nn
        have htr' : dissipationConst α β * ((∫ r in Ioo 0 T, (trU r) ^ 2) +
            (∫ r in Ioo 0 T, (trZ r) ^ 2)) ≤
            dissipationConst α β * (((∫ r in Ioo 0 T, (trU r) ^ 2) +
              (∫ r in Ioo 0 T, (trZ r) ^ 2)) +
              ∫ r in Ioo 0 T, (inhomTraceVx0RCLM L α β h hcond T (U₀, f) r) ^ 2) := by
          rw [mul_add]; linarith
        have hEn_tr : 0 ≤ (1 / 2 : ℝ) * ‖U ⟨T, right_mem_Icc.2 hT.le⟩‖ ^ 2 := by positivity
        dsimp only [trU, trZ, U, f, w] at hdiss htr' hEn_tr ⊢
        linarith
      calc (∫ r in Ioo 0 T, (trU r) ^ 2) + (∫ r in Ioo 0 T, (trZ r) ^ 2)
          ≤ ((1 / 2 : ℝ) * ‖U₀‖ ^ 2) / dissipationConst α β := (le_div_iff₀ hK).2 (by linarith)
        _ = (1 / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 := by ring
    calc (L / 2 : ℝ) * ∫ r in Ioo 0 T, (α * trU r + β * trZ r) ^ 2
        ≤ (L / 2 : ℝ) * ((α ^ 2 + β ^ 2) *
            ((1 / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hcs_int.trans (mul_le_mul_of_nonneg_left hsum_tr (by positivity))) (by positivity)
      _ = ((L / 2 : ℝ) * (α ^ 2 + β ^ 2) / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 := by ring
  have hnl_int := integrable_morawetz_nonlinear_pairing L β h U f
  have hgrad_dom : Integrable (fun τ ↦ (3 / 8 : ℝ) *
      (‖fstLp w.spatialDeriv τ‖ ^ 2 + ‖sndLp w.spatialDeriv τ‖ ^ 2)) μ :=
    ((Lp.memLp (fstLp w.spatialDeriv)).norm.integrable_sq.add
      (Lp.memLp (sndLp w.spatialDeriv)).norm.integrable_sq).const_mul _
  have hae_nl : ∀ᵐ τ ∂μ,
      affineWeightBilinear L L (-1) (U (Set.projIcc 0 T hT.le τ)).u (SpatialPairL2.fst (f τ)) +
          affineWeightBilinear L 0 1 (U (Set.projIcc 0 T hT.le τ)).v (SpatialPairL2.snd (f τ)) ≤
        (3 / 8 : ℝ) * (‖fstLp w.spatialDeriv τ‖ ^ 2 + ‖sndLp w.spatialDeriv τ‖ ^ 2) := by
    filter_upwards [(KatoSpace.isZeroBoundary_iff w).mp
        (localNonlinearKato_isZeroBoundary L α β h hcond T hU₀_wp),
      katoHSForcing_apply_ae hL w, w.spatialValue_ae_eq_traj,
      (SpatialPairL2.fstCLM L).coeFn_compLpL w.spatialDeriv,
      (SpatialPairL2.sndCLM L).coeFn_compLpL w.spatialDeriv,
      w.spatialDeriv_apply_ae] with τ hzb hf hv hfst hsnd hsd
    let p := w.sobolev τ
    let u := SpatialH1Pair.fst p
    let v := SpatialH1Pair.snd p
    have hu0 : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := hzb.1
    have hv0 : v ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := hzb.2
    have htraj_pt : spatialH1PairValueCLM L p =
        HirotaSatsumaState.spatialPairCLM (U (Set.projIcc 0 T hT.le τ)) := by
      rw [hv, ← localNonlinearKato_traj_apply L α β h hcond T hU₀_wp]
    have hu_pt : (U (Set.projIcc 0 T hT.le τ)).u = W1p.value u := by
      have h1 := congrArg SpatialPairL2.fst htraj_pt
      rw [spatialH1PairValueCLM_apply, HirotaSatsumaState.spatialPairCLM_apply,
        SpatialPairL2.fst_mkPair, SpatialPairL2.fst_mkPair] at h1
      exact h1.symm
    have hv_pt : (U (Set.projIcc 0 T hT.le τ)).v = W1p.value v := by
      have h1 := congrArg SpatialPairL2.snd htraj_pt
      rw [spatialH1PairValueCLM_apply, HirotaSatsumaState.spatialPairCLM_apply,
        SpatialPairL2.snd_mkPair, SpatialPairL2.snd_mkPair] at h1
      exact h1.symm
    have hgu_pt : fstLp w.spatialDeriv τ = W1p.gradient u := by
      dsimp only [fstLp]
      rw [hfst, hsd, spatialH1PairGradCLM_apply, SpatialPairL2.fstCLM_apply,
        SpatialPairL2.fst_mkPair]
    have hgv_pt : sndLp w.spatialDeriv τ = W1p.gradient v := by
      dsimp only [sndLp]
      rw [hsnd, hsd, spatialH1PairGradCLM_apply, SpatialPairL2.sndCLM_apply,
        SpatialPairL2.snd_mkPair]
    have hu_norm : ‖W1p.value u‖ ≤ 3 / (32 * (L * Real.sqrt L)) := by
      rw [← hu_pt]
      exact ((norm_u_le_norm_state' L β h _).trans
        (norm_localNonlinearTraj_le hcond hU₀_wp _)).trans hU₀_m
    have hLsqrt : 0 < L * Real.sqrt L := by positivity
    have hcub_coeff : (L * Real.sqrt L) * ‖W1p.value u‖ ≤ 3 / 32 := by
      have h1 := mul_le_mul_of_nonneg_left hu_norm hLsqrt.le
      have heq : (L * Real.sqrt L) * (3 / (32 * (L * Real.sqrt L))) = 3 / 32 := by
        field_simp [hLsqrt.ne']
      exact h1.trans_eq heq
    have hmix_coeff : 3 * (L * Real.sqrt L) * ‖W1p.value u‖ ≤ 9 / 32 := by
      linarith
    have hcub : ∫ x in Ioo 0 L, (W1p.value u x) ^ 3 ≤ (3 / 32 : ℝ) * ‖W1p.gradient u‖ ^ 2 :=
      (setIntegral_value_pow_three_le hL hu0).trans
        (mul_le_mul_of_nonneg_right hcub_coeff (sq_nonneg _))
    have hmix : 3 * ∫ x in Ioo 0 L, (L - 2 * x) * W1p.value u x * W1p.value v x *
          W1p.gradient v x ≤ (9 / 32 : ℝ) * ‖W1p.gradient v‖ ^ 2 :=
      (three_mul_setIntegral_morawetz_mixed_le hL hv0).trans
        (mul_le_mul_of_nonneg_right hmix_coeff (sq_nonneg _))
    have hmor := hsForcing_morawetz_pairing_eq (L := L) hu0 1
    rw [inner_hsForcing_spatialH1PairValueCLM_eq_zero hu0, zero_add, one_mul, one_mul] at hmor
    rw [hf, hu_pt, hv_pt, hgu_pt, hgv_pt, hmor]
    linarith [sq_nonneg ‖W1p.gradient u‖, sq_nonneg ‖W1p.gradient v‖]
  have hnl_le : ∫ r in Ioo 0 T,
      (affineWeightBilinear L L (-1) (U (Set.projIcc 0 T hT.le r)).u (SpatialPairL2.fst (f r)) +
        affineWeightBilinear L 0 1 (U (Set.projIcc 0 T hT.le r)).v (SpatialPairL2.snd (f r))) ≤
      (3 / 8 : ℝ) * (‖fstLp w.spatialDeriv‖ ^ 2 + ‖sndLp w.spatialDeriv‖ ^ 2) := by
    have h1 := integral_mono_ae hnl_int hgrad_dom hae_nl
    rw [MeasureTheory.integral_const_mul,
      integral_add (Lp.memLp (fstLp w.spatialDeriv)).norm.integrable_sq
        (Lp.memLp (sndLp w.spatialDeriv)).norm.integrable_sq,
      Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq] at h1
    exact h1
  have hderiv_sq : (3 / 8 : ℝ) * ‖w.spatialDeriv‖ ^ 2 ≤ morawetzLinearConst L α β * ‖U₀‖ ^ 2 := by
    rw [norm_sq_spatialDeriv_eq_add L w.spatialDeriv]
    have hm_eq : (L / 2 : ℝ) * ‖U₀‖ ^ 2 +
        ((L / 2 : ℝ) * (α ^ 2 + β ^ 2) / (2 * dissipationConst α β)) * ‖U₀‖ ^ 2 =
        morawetzLinearConst L α β * ‖U₀‖ ^ 2 := by
      unfold morawetzLinearConst; ring
    have hnn_u : 0 ≤ ‖fstLp w.spatialDeriv‖ ^ 2 := sq_nonneg _
    have hnn_v : 0 ≤ ‖sndLp w.spatialDeriv‖ ^ 2 := sq_nonneg _
    linarith [hv1, hv1_T_nn, hv1_0_le, htr_le, hnl_le, hm_eq]
  have hderiv : ‖w.spatialDeriv‖ ≤ Real.sqrt ((8 / 3 : ℝ) * morawetzLinearConst L α β) * ‖U₀‖ := by
    have hm_nn : 0 ≤ (8 / 3 : ℝ) * morawetzLinearConst L α β :=
      mul_nonneg (by norm_num) (morawetzLinearConst_pos L α β hcond).le
    have hsq : ‖w.spatialDeriv‖ ^ 2 ≤
        (Real.sqrt ((8 / 3 : ℝ) * morawetzLinearConst L α β) * ‖U₀‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_nn]
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have htraj : ‖w.traj‖ ≤ ‖U₀‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun τ ↦ ?_
    rw [localNonlinearKato_traj_apply]
    exact (norm_spatialPairCLM_le' L β h _).trans (norm_localNonlinearTraj_le hcond hU₀_wp τ)
  rw [KatoSpace.norm_def, genericStabilizationKatoBound]
  linarith

end NonlinearMorawetzBounds

/-! ### 3. Generic Exponential Stabilization (`Theorem th:ES.2`, `main.tex:187–192`) -/

section GenericExponentialStabilization

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- One-step nonlinear contraction at horizon `T > h`: there exist `r > 0` (with
`r ≤ nonlinearSmallRadius L α β T`) and `θ ∈ (0, 1)` such that every initial state
`U₀` with `‖U₀‖ ≤ r` satisfies `‖localNonlinearTraj ... (T)‖ ≤ θ * ‖U₀‖`. -/
theorem localNonlinearTraj_terminal_contraction (T : ℝ) [Fact (0 < T)] (hhT : h < T) :
    ∃ r > 0, ∃ hr_wp : r ≤ nonlinearSmallRadius L α β T,
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ (U₀ : HirotaSatsumaState L β h) (hU₀ : ‖U₀‖ ≤ r),
          ‖localNonlinearTraj L α β h hcond T (hU₀.trans hr_wp)
              ⟨T, right_mem_Icc.2 (Fact.out : 0 < T).le⟩‖ ≤ θ * ‖U₀‖ := by
  have hL : 0 < L := Fact.out
  obtain ⟨δ, hδ_pos, hδ_lt, hstep⟩ := hsSemigroup_step_contraction L α β h hcond T hhT
  let θ : ℝ := (δ + 1) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  let C_nl : ℝ := 6 * katoNonlinearityConst L T * (genericStabilizationKatoBound L α β) ^ 2
  have hK_pos : 0 < katoNonlinearityConst L T := katoNonlinearityConst_pos hL
  have hC_kato_pos : 0 < genericStabilizationKatoBound L α β :=
    genericStabilizationKatoBound_pos L α β
  have hC_nl_pos : 0 < C_nl := by positivity
  let r : ℝ := min (min (nonlinearSmallRadius L α β T) (3 / (32 * (L * Real.sqrt L))))
    ((1 - δ) / (2 * C_nl))
  have hr_pos : 0 < r :=
    lt_min (lt_min (nonlinearSmallRadius_pos hcond) (div_pos (by norm_num) (by positivity)))
      (div_pos (by linarith) (by positivity))
  have hr_wp : r ≤ nonlinearSmallRadius L α β T := (min_le_left _ _).trans (min_le_left _ _)
  have hr_m : r ≤ 3 / (32 * (L * Real.sqrt L)) := (min_le_left _ _).trans (min_le_right _ _)
  have hr_nl : r ≤ (1 - δ) / (2 * C_nl) := min_le_right _ _
  refine ⟨r, hr_pos, hr_wp, θ, hθ_pos, hθ_lt, fun U₀ hU₀ ↦ ?_⟩
  have hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β T := hU₀.trans hr_wp
  have hU₀_m : ‖U₀‖ ≤ 3 / (32 * (L * Real.sqrt L)) := hU₀.trans hr_m
  have hterm := norm_localNonlinearTraj_terminal_le_of_step_contraction L α β h hcond (hstep U₀)
    hU₀_wp
  have hkato := norm_localNonlinearKato_le_of_morawetz L α β h hcond hU₀_wp hU₀_m
  have hquad : 6 * katoNonlinearityConst L T * ‖localNonlinearKato L α β h hcond T hU₀_wp‖ ^ 2 ≤
      C_nl * ‖U₀‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hkato 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * katoNonlinearityConst L T)
    refine h2.trans_eq ?_
    dsimp only [C_nl]; rw [mul_pow]; ring
  have hlin_nl : C_nl * ‖U₀‖ ≤ (1 - δ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hU₀.trans hr_nl) hC_nl_pos.le
    have heq : C_nl * ((1 - δ) / (2 * C_nl)) = (1 - δ) / 2 := by field_simp [hC_nl_pos.ne']
    exact h1.trans_eq heq
  have hC_nl_u : C_nl * ‖U₀‖ ^ 2 ≤ ((1 - δ) / 2) * ‖U₀‖ := by
    calc C_nl * ‖U₀‖ ^ 2 = (C_nl * ‖U₀‖) * ‖U₀‖ := by ring
      _ ≤ ((1 - δ) / 2) * ‖U₀‖ := mul_le_mul_of_nonneg_right hlin_nl (norm_nonneg _)
  have hcomb : δ * ‖U₀‖ + ((1 - δ) / 2) * ‖U₀‖ = θ * ‖U₀‖ := by dsimp only [θ]; ring
  linarith

/-- Generic exponential stabilization along `globalNonlinearState` at any horizon `T > h`
(`main.tex:871–887`). -/
theorem generic_exponential_stabilization_of_horizon (T : ℝ) [Fact (0 < T)] (hhT : h < T) :
    ∃ r > 0, ∃ hr_wp : r ≤ nonlinearSmallRadius L α β T,
      ∃ κ₀ > 0, ∃ lam₀ > 0,
        ∀ (U₀ : HirotaSatsumaState L β h) (hU₀ : ‖U₀‖ ≤ r) {t : ℝ}, 0 ≤ t →
          HirotaSatsumaState.totalEnergy
              (globalNonlinearState L α β h hcond T (hU₀.trans hr_wp) t) ≤
            κ₀ * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam₀ * t) := by
  have hβ : 0 < β := Fact.out
  have hh : 0 < h := Fact.out
  have hT : 0 < T := Fact.out
  obtain ⟨r, hr_pos, hr_wp, θ, hθ_pos, hθ_lt, hstep⟩ :=
    localNonlinearTraj_terminal_contraction L α β h hcond T hhT
  let θ₂ : ℝ := θ ^ 2
  have hθ₂_pos : 0 < θ₂ := sq_pos_of_pos hθ_pos
  have hθ₂_lt : θ₂ < 1 := by
    have h1 : θ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hθ_lt hθ_pos.le two_ne_zero
    simpa only [one_pow] using h1
  let κ₀ : ℝ := 1 / θ₂
  let lam₀ : ℝ := -(Real.log θ₂) / T
  have hlog_neg : Real.log θ₂ < 0 := Real.log_neg hθ₂_pos hθ₂_lt
  have hκ₀_pos : 0 < κ₀ := div_pos one_pos hθ₂_pos
  have hlam₀_pos : 0 < lam₀ := div_pos (neg_pos.mpr hlog_neg) hT
  refine ⟨r, hr_pos, hr_wp, κ₀, hκ₀_pos, lam₀, hlam₀_pos, fun U₀ hU₀ t ht ↦ ?_⟩
  let hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β T := hU₀.trans hr_wp
  let U := globalNonlinearState L α β h hcond T hU₀_wp
  have hgrid_norm : ∀ m : ℕ, ‖U ((m : ℝ) * T)‖ ≤ θ ^ m * ‖U₀‖ := by
    intro m
    induction m with
    | zero => simp [U]
    | succ m ih =>
      have hm_r : ‖U ((m : ℝ) * T)‖ ≤ r :=
        (norm_globalNonlinearState_le L α β h hcond T hU₀_wp (by positivity)).trans hU₀
      obtain ⟨hm_bd, hbl_eq⟩ := globalNonlinearState_block_eq L α β h hcond T hU₀_wp m hT.le le_rfl
      have hsucc : U (((m + 1 : ℕ) : ℝ) * T) =
          localNonlinearTraj L α β h hcond T hm_bd ⟨T, right_mem_Icc.2 hT.le⟩ := by
        rw [show (((m + 1 : ℕ) : ℝ) * T) = (m : ℝ) * T + T by push_cast; ring]
        exact hbl_eq
      have hstep_m := hstep (U ((m : ℝ) * T)) hm_r
      have hlocal_congr :
          localNonlinearTraj L α β h hcond T hm_bd ⟨T, right_mem_Icc.2 hT.le⟩ =
            localNonlinearTraj L α β h hcond T (hm_r.trans hr_wp)
              ⟨T, right_mem_Icc.2 hT.le⟩ := rfl
      rw [hsucc, hlocal_congr]
      exact hstep_m.trans ((mul_le_mul_of_nonneg_left ih hθ_pos.le).trans_eq
        (by rw [pow_succ']; ring))
  let m : ℕ := Nat.floor (t / T)
  have hm_le : (m : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have ht_lt : t < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hm_nn : 0 ≤ (m : ℝ) * T := by positivity
  have hE_ant := totalEnergy_globalNonlinearState_antitone L α β h hcond T hU₀_wp hm_nn hm_le
  have hE_grid : HirotaSatsumaState.totalEnergy (U ((m : ℝ) * T)) ≤
      θ₂ ^ m * HirotaSatsumaState.totalEnergy U₀ := by
    rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq,
      HirotaSatsumaState.totalEnergy_eq_half_norm_sq]
    have hsq : ‖U ((m : ℝ) * T)‖ ^ 2 ≤ (θ ^ m * ‖U₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgrid_norm m) 2
    calc (1 / 2 : ℝ) * ‖U ((m : ℝ) * T)‖ ^ 2
        ≤ (1 / 2 : ℝ) * (θ ^ m * ‖U₀‖) ^ 2 := by gcongr
      _ = θ₂ ^ m * ((1 / 2 : ℝ) * ‖U₀‖ ^ 2) := by
          dsimp only [θ₂]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]; ring
  have hpow_exp : θ₂ ^ m = Real.exp (-lam₀ * ((m : ℝ) * T)) := by
    nth_rw 1 [← Real.exp_log hθ₂_pos]
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [lam₀]; field_simp [hT.ne']
  have hexp_le : Real.exp (-lam₀ * ((m : ℝ) * T)) ≤ κ₀ * Real.exp (-lam₀ * t) := by
    have hlamT : Real.exp (lam₀ * T) = κ₀ := by
      dsimp only [lam₀, κ₀]
      rw [div_mul_cancel₀ _ hT.ne', Real.exp_neg, Real.exp_log hθ₂_pos, one_div]
    have harg : -lam₀ * ((m : ℝ) * T) ≤ lam₀ * T + (-lam₀ * t) := by
      have : -lam₀ * ((m : ℝ) * T) = lam₀ * T + (-lam₀ * (((m : ℝ) + 1) * T)) := by ring
      linarith [mul_le_mul_of_nonneg_left ht_lt.le hlam₀_pos.le]
    calc Real.exp (-lam₀ * ((m : ℝ) * T))
        ≤ Real.exp (lam₀ * T + (-lam₀ * t)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (lam₀ * T) * Real.exp (-lam₀ * t) := Real.exp_add _ _
      _ = κ₀ * Real.exp (-lam₀ * t) := by rw [hlamT]
  have hE₀_nn : 0 ≤ HirotaSatsumaState.totalEnergy U₀ :=
    HirotaSatsumaState.totalEnergy_nonneg hβ.le hh.le U₀
  calc HirotaSatsumaState.totalEnergy (U t)
      ≤ HirotaSatsumaState.totalEnergy (U ((m : ℝ) * T)) := hE_ant
    _ ≤ θ₂ ^ m * HirotaSatsumaState.totalEnergy U₀ := hE_grid
    _ = Real.exp (-lam₀ * ((m : ℝ) * T)) * HirotaSatsumaState.totalEnergy U₀ := by rw [hpow_exp]
    _ ≤ (κ₀ * Real.exp (-lam₀ * t)) * HirotaSatsumaState.totalEnergy U₀ :=
        mul_le_mul_of_nonneg_right hexp_le hE₀_nn
    _ = κ₀ * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam₀ * t) := by ring

include hcond in
/-- **Theorem `th:ES.2` (`arXiv:2408.15705v2`, Section 1.1 & Section 3.2, `main.tex:187–192`,
`778–887`)**: for any `L > 0`, `h > 0`, and admissible gains `(α, β)` satisfying
`IsAdmissibleGain α β`, there exist a small-data radius `r > 0` and generic constants
`κ₀, lam₀ > 0` such that every initial datum `U₀ ∈ H` with `‖U₀‖ ≤ r` admits a global mild
solution `U : ℝ → H` (`U 0 = U₀`, continuous on `[0, ∞)`, norm-nonincreasing, energy-nonincreasing,
and reproducing the local Kato fixed-point solution on every block `[m (h + 1), (m + 1) (h + 1)]`)
satisfying `E(U(t)) ≤ κ₀ * E(U₀) * exp (-lam₀ * t)` for all `t ≥ 0`. -/
theorem generic_exponential_stabilization :
    ∃ r > 0, ∃ κ₀ > 0, ∃ lam₀ > 0,
      ∀ U₀ : HirotaSatsumaState L β h, ‖U₀‖ ≤ r →
        ∃ U : ℝ → HirotaSatsumaState L β h,
          U 0 = U₀ ∧ ContinuousOn U (Ici 0) ∧
          (∀ t ≥ 0, ‖U t‖ ≤ ‖U₀‖) ∧
          (∀ s t, 0 ≤ s → s ≤ t →
            HirotaSatsumaState.totalEnergy (U t) ≤ HirotaSatsumaState.totalEnergy (U s)) ∧
          (∀ [Fact (0 < h + 1)],
            ∀ m : ℕ, ∃ hm : ‖U ((m : ℝ) * (h + 1))‖ ≤ nonlinearSmallRadius L α β (h + 1),
              ∀ τ : ℝ, ∀ hτ0 : 0 ≤ τ, ∀ hτT : τ ≤ h + 1,
                U ((m : ℝ) * (h + 1) + τ) =
                  localNonlinearTraj L α β h hcond (h + 1) hm ⟨τ, hτ0, hτT⟩) ∧
          (∀ t ≥ 0, HirotaSatsumaState.totalEnergy (U t) ≤
            κ₀ * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam₀ * t)) := by
  have hh : 0 < h := Fact.out
  have _ : Fact (0 < h + 1) := ⟨by linarith⟩
  obtain ⟨r, hr_pos, hr_wp, κ₀, hκ₀_pos, lam₀, hlam₀_pos, hdec⟩ :=
    generic_exponential_stabilization_of_horizon L α β h hcond (h + 1) (lt_add_one h)
  refine ⟨r, hr_pos, κ₀, hκ₀_pos, lam₀, hlam₀_pos, fun U₀ hU₀ ↦ ?_⟩
  let hU₀_wp : ‖U₀‖ ≤ nonlinearSmallRadius L α β (h + 1) := hU₀.trans hr_wp
  refine ⟨globalNonlinearState L α β h hcond (h + 1) hU₀_wp,
    globalNonlinearState_zero L α β h hcond (h + 1) hU₀_wp,
    continuousOn_globalNonlinearState L α β h hcond (h + 1) hU₀_wp,
    fun t ht ↦ norm_globalNonlinearState_le L α β h hcond (h + 1) hU₀_wp ht,
    fun s t hs hst ↦ totalEnergy_globalNonlinearState_antitone L α β h hcond (h + 1) hU₀_wp hs hst,
    fun {_} m ↦ by
      obtain ⟨hm, _⟩ := globalNonlinearState_block_eq L α β h hcond (h + 1) hU₀_wp m le_rfl
        (by linarith)
      refine ⟨hm, fun τ hτ0 hτT ↦ (globalNonlinearState_block_eq L α β h hcond (h + 1) hU₀_wp m
        hτ0 hτT).2.trans ?_⟩
      rfl,
    fun t ht ↦ hdec U₀ hU₀ ht⟩

local instance instFactPosOneGS : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance instFactPosOneFourthGS : Fact (0 < (1 / 4 : ℝ)) := ⟨by norm_num⟩

/-- Joint intended-domain non-vacuity check for `generic_exponential_stabilization` at
`(L, α, β, h) = (1, 1 / 8, 1 / 4, 1)` on a strictly positive-energy delay datum `U₀ ≠ 0`. -/
theorem nonvacuity_generic_exponential_stabilization :
    IsAdmissibleGain (1 / 8) (1 / 4) ∧
      ∃ r > 0, ∃ κ₀ > 0, ∃ lam₀ > 0,
        ∃ U₀ : HirotaSatsumaState 1 (1 / 4) 1,
          0 < HirotaSatsumaState.totalEnergy U₀ ∧ ‖U₀‖ ≤ r ∧
            ∃ U : ℝ → HirotaSatsumaState 1 (1 / 4) 1,
              U 0 = U₀ ∧ ContinuousOn U (Ici 0) ∧
              (∀ [Fact (0 < (1 + 1 : ℝ))],
                ∀ m : ℕ, ∃ hm : ‖U ((m : ℝ) * (1 + 1))‖ ≤
                    nonlinearSmallRadius 1 (1 / 8) (1 / 4) (1 + 1),
                  ∀ τ : ℝ, ∀ hτ0 : 0 ≤ τ, ∀ hτT : τ ≤ 1 + 1,
                    U ((m : ℝ) * (1 + 1) + τ) =
                      localNonlinearTraj 1 (1 / 8) (1 / 4) 1
                        isAdmissibleGain_one_eighth_one_fourth (1 + 1) hm ⟨τ, hτ0, hτT⟩) ∧
              (∀ t ≥ 0, HirotaSatsumaState.totalEnergy (U t) ≤
                κ₀ * HirotaSatsumaState.totalEnergy U₀ * Real.exp (-lam₀ * t)) := by
  refine ⟨isAdmissibleGain_one_eighth_one_fourth, ?_⟩
  obtain ⟨r, hr_pos, κ₀, hκ₀_pos, lam₀, hlam₀_pos, hmain⟩ :=
    generic_exponential_stabilization 1 (1 / 8) (1 / 4) 1 isAdmissibleGain_one_eighth_one_fourth
  let μ1 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
  let zConst : DelayL2 := (memLp_const (1 : ℝ)).toLp _
  have hzConst_norm : ‖zConst‖ = 1 := by
    have hsq : ‖zConst‖ ^ 2 = 1 := by
      rw [← setIntegral_sq_eq_norm_sq]
      have hae : (fun ρ ↦ (zConst ρ) ^ 2) =ᵐ[μ1] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ρ hρ
        rw [hρ]; norm_num
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one]
    exact le_antisymm
      (le_of_sq_le_sq (by linarith) zero_le_one)
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  let W₀ : HirotaSatsumaState 1 (1 / 4) 1 := ⟨0, 0, zConst⟩
  have hW₀_norm : ‖W₀‖ = 1 / 2 := by
    have hsq : ‖W₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [HirotaSatsumaState.norm_sq_eq]
      simp only [W₀, norm_zero, zero_pow two_ne_zero, zero_add, mul_one, hzConst_norm, one_pow]
      norm_num
    exact le_antisymm (le_of_sq_le_sq (by linarith) (by norm_num))
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  let U₀ : HirotaSatsumaState 1 (1 / 4) 1 := (2 * r) • W₀
  have hU₀_norm : ‖U₀‖ = r := by
    dsimp only [U₀]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hW₀_norm]; ring
  have hU₀_E : 0 < HirotaSatsumaState.totalEnergy U₀ := by
    rw [HirotaSatsumaState.totalEnergy_eq_half_norm_sq, hU₀_norm]
    positivity
  obtain ⟨U, h0, hcont, -, -, hblock, hdec⟩ := hmain U₀ hU₀_norm.le
  exact ⟨r, hr_pos, κ₀, hκ₀_pos, lam₀, hlam₀_pos, U₀, hU₀_E, hU₀_norm.le, U, h0, hcont,
    hblock, hdec⟩

end GenericExponentialStabilization

end Papers.arxiv_2408_15705

end
