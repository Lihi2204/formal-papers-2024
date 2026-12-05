module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak, Łukasz Płociniczak,
   "Optimal strategy for trail running with nutrition and fatigue factors", arXiv:2401.02919v1,
   https://arxiv.org/abs/2401.02919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02919.Model

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Filippov Existence of Optimal Trail-Running Controls and Skorokhod Overflow Bounds

This module formalizes standard Lean axioms existence of optimal measurable trail-running controls
for Section 3
(`\label{eqn:OptimalControl}`) of Bogna Jaszczak and Łukasz Płociniczak, *Optimal strategy for trail
running with nutrition and fatigue factors* (`main.tex`), inside
`namespace Papers.arxiv_2401_02919`:

1. **Uniform a priori Grönwall state bounds (`γ = 0`)**: defines the uniform velocity bound
   `Dynamics.trailVelBound` and establishes trajectory-independent `L∞` bounds on `[0, 1]` for all
   four states `(x, v, E, Q)` along arbitrary `Dynamics.IsOverflowTrailProcess` and
   `Dynamics.IsCaratheodoryTrailProcess` solutions without sign restrictions on
   `(ι, β, κ, χ, φ, ω)`.
2. **Skorokhod minimal-overflow bounding lemma**: defines `Dynamics.skorokhodOverflowBound` and
   proves that every `Dynamics.IsOverflowTrailProcess` with integrable tank-overflow rate `w` admits
   a minimal-reflection replacement `(EStar, wStar)` preserving `(x, v, Q, f)` and bounding `wStar`
   almost everywhere in `[0, skorokhodOverflowBound ...]`, together with a sharpness counterexample
   showing `IntegrableOn w (Icc 0 1)` is required to rule out non-integrable Bochner junk values.
3. **Filippov optimal control existence (under standard Lean axioms)**: embeds the 4-state
   non-autonomous system into an
   autonomous 5-state control-affine system on `Fin 5 → ℝ` and applies
   `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine` to obtain distance-maximizing
   measurable controls for both `Dynamics.IsCaratheodoryTrailProcess` (including unconditional
   sub-capacity and active half-energy corollaries) and `Dynamics.IsOverflowTrailProcess`
   (including unconditional unit-initial-energy existence on zero-initial-slope continuous routes
   and arbitrary Lipschitz mountain routes).
4. **Non-vacuity and compactness-sharpness witnesses**: exhibits a concrete strictly positive
   parameter witness with `0 < xStar 1` and proves that replacing the compact control interval
   `[0, 1]` by `(0, 1)` destroys existence of an optimal control.

## Main declarations

- `Dynamics.trailVelBound`, `Dynamics.trailVelBound_nonneg`,
  `Dynamics.abs_vel_le_trailVelBound_of_overflow`, `Dynamics.abs_pos_le_of_overflow`,
  `Dynamics.abs_energy_le_one_of_overflow`, `Dynamics.abs_fatigue_le_of_overflow`,
  `Dynamics.abs_vel_le_trailVelBound_of_caratheodory`, `Dynamics.abs_pos_le_of_caratheodory`,
  `Dynamics.abs_energy_le_one_of_caratheodory`, `Dynamics.abs_fatigue_le_of_caratheodory`.
- `Dynamics.skorokhodOverflowBound`, `Dynamics.skorokhodOverflowBound_nonneg`,
  `Dynamics.exists_bounded_overflow_of_isOverflowTrailProcess`.
- `Dynamics.exists_max_distance_caratheodoryTrailProcess`,
  `Dynamics.exists_max_distance_caratheodoryTrailProcess_subcap`,
  `Dynamics.exists_max_distance_caratheodoryTrailProcess_active_half`.
- `Dynamics.exists_max_distance_overflowTrailProcess`,
  `Dynamics.exists_max_distance_overflowTrailProcess_unit_init_of_sin_zero`,
  `Dynamics.skorokhodOverflow_exists_unit_init_of_lipschitz`,
  `Dynamics.exists_max_distance_overflowTrailProcess_unit_init`.
- `Dynamics.witness_filippov_optimal_caratheodory_pos`,
  `Dynamics.witness_filippov_open_control_no_maximizer`,
  `Dynamics.witness_filippov_overflow_nonintegrable_no_bound`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eqn:MainEqNondim}`, `\label{eqn:OptimalControl}` (`lines 255–292`):
  `Dynamics.trailVelBound`, `Dynamics.abs_vel_le_trailVelBound_of_overflow`,
  `Dynamics.abs_pos_le_of_overflow`, `Dynamics.abs_energy_le_one_of_overflow`,
  `Dynamics.abs_fatigue_le_of_overflow`, `Dynamics.abs_vel_le_trailVelBound_of_caratheodory`,
  `Dynamics.abs_pos_le_of_caratheodory`, `Dynamics.abs_energy_le_one_of_caratheodory`,
  `Dynamics.abs_fatigue_le_of_caratheodory`, `Dynamics.skorokhodOverflowBound`,
  `Dynamics.exists_bounded_overflow_of_isOverflowTrailProcess`,
  `Dynamics.exists_max_distance_caratheodoryTrailProcess`,
  `Dynamics.exists_max_distance_caratheodoryTrailProcess_subcap`,
  `Dynamics.exists_max_distance_caratheodoryTrailProcess_active_half`,
  `Dynamics.exists_max_distance_overflowTrailProcess`,
  `Dynamics.exists_max_distance_overflowTrailProcess_unit_init_of_sin_zero`,
  `Dynamics.skorokhodOverflow_exists_unit_init_of_lipschitz`,
  `Dynamics.exists_max_distance_overflowTrailProcess_unit_init`,
  `Dynamics.witness_filippov_optimal_caratheodory_pos`,
  `Dynamics.witness_filippov_open_control_no_maximizer`,
  `Dynamics.witness_filippov_overflow_nonintegrable_no_bound`.

## Formalization Notes

1. **Initial-time upper energy constraint infeasibility (`\eqref{eqn:MainEqNondim}`,
   `\eqref{eqn:OptimalControl}`)**: as established in
   `Dynamics.not_exists_caratheodoryTrailProcess_unit_init`, no `IsCaratheodoryTrailProcess` exists
   from `(0, 0, 1, 0)` when `0 < κ + φ * N 0`. Filippov optimal control existence is established
   both for parameterized initial energy `E₀`
   (`Dynamics.exists_max_distance_caratheodoryTrailProcess` and its unconditional sub-capacity /
   active half-energy corollaries) and for the tank-overflow state-constraint relaxation
   (`Dynamics.exists_max_distance_overflowTrailProcess` and its unconditional `E₀ = 1`
   specializations), guarding `IntegrableOn w (Icc 0 1)` against totalized non-integrable Bochner
   integrals (`Dynamics.witness_filippov_overflow_nonintegrable_no_bound`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology intervalIntegral

namespace Papers.arxiv_2401_02919

/-! ### 1. Uniform a priori Grönwall state bounds (`γ = 0`) -/

/-- Uniform a priori Grönwall velocity bound `(|v₀| + |ι| + |β|) * exp |ι|` on `[0, 1]` for the
drag-free (`γ = 0`) nondimensional generalized Keller velocity equation. -/
noncomputable def trailVelBound (ι β v₀ : ℝ) : ℝ :=
  (|v₀| + |ι| + |β|) * Real.exp |ι|

/-- Definitional unfolding of `Dynamics.trailVelBound`. -/
lemma trailVelBound_def (ι β v₀ : ℝ) :
    trailVelBound ι β v₀ = (|v₀| + |ι| + |β|) * Real.exp |ι| := rfl

/-- Evaluation formula for `Dynamics.trailVelBound`. -/
@[simp, grind =] lemma trailVelBound_apply (ι β v₀ : ℝ) :
    trailVelBound ι β v₀ = (|v₀| + |ι| + |β|) * Real.exp |ι| := rfl

/-- Nonnegativity of `Dynamics.trailVelBound`. -/
theorem trailVelBound_nonneg (ι β v₀ : ℝ) : 0 ≤ trailVelBound ι β v₀ := by
  rw [trailVelBound_apply]; positivity

section StateBounds

variable {ι β κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ} {α N x v E Q f w : ℝ → ℝ}

/-- Uniform velocity bound `|v t| ≤ trailVelBound ι β v₀` on `[0, 1]` along any drag-free (`γ = 0`)
`IsOverflowTrailProcess`, requiring no sign or regularity assumptions on `ι, β, κ, χ, φ, ω, α, N`.
-/
theorem abs_vel_le_trailVelBound_of_overflow
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) :
    ∀ t ∈ Icc 0 1, |v t| ≤ trailVelBound ι β v₀ := by
  rw [isOverflowTrailProcess_iff] at hproc
  rcases hproc with ⟨_, _, hf_ae, _, _, _, hv_c, _, _, hint⟩
  have hk_int : IntegrableOn (fun _ : ℝ ↦ |ι|) (Icc 0 1) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hk_nn : ∀ᵐ s ∂volume.restrict (Icc 0 1), 0 ≤ (fun _ : ℝ ↦ |ι|) s :=
    Eventually.of_forall fun _ ↦ abs_nonneg ι
  have hgr : ∀ r ∈ Icc (0 : ℝ) 1,
      |v r| ≤ (|v₀| + |ι| + |β|) + ∫ s in (0 : ℝ)..r, |ι| * |v s| := by
    intro r hr
    have hsub_u : uIcc 0 r ⊆ Icc 0 1 := by
      rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have h1_ii : IntervalIntegrable (fun _ : ℝ ↦ |ι| + |β|) volume 0 r := intervalIntegrable_const
    have h2_ii : IntervalIntegrable (fun s : ℝ ↦ |ι| * |v s|) volume 0 r :=
      ((continuousOn_const.mul hv_c.abs).mono hsub_u).intervalIntegrable
    have hpt : ∀ᵐ s, s ∈ Ioc 0 r →
        ‖nondimVelocityRHS ι β 0 (α (x s)) (f s) (v s)‖ ≤ (|ι| + |β|) + |ι| * |v s| := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_ae] with s hfs hsr
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hsr.1.le, hsr.2.trans hr.2⟩
      have hf_abs : |f s| ≤ 1 := abs_le.mpr ⟨by linarith [(hfs hs01).1], (hfs hs01).2⟩
      have hsin_abs : |Real.sin (α (x s))| ≤ 1 := Real.abs_sin_le_one _
      rw [Real.norm_eq_abs, nondimVelocityRHS_apply,
        show ι * (f s - v s) - β * Real.sin (α (x s)) - 0 * v s ^ 2 =
          (ι * f s - β * Real.sin (α (x s))) + (-ι * v s) by ring]
      calc |(ι * f s - β * Real.sin (α (x s))) + (-ι * v s)|
        _ ≤ |ι * f s - β * Real.sin (α (x s))| + |-ι * v s| := abs_add_le _ _
        _ ≤ (|ι * f s| + |β * Real.sin (α (x s))|) + |ι| * |v s| := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul, abs_neg]
        _ = |ι| * |f s| + |β| * |Real.sin (α (x s))| + |ι| * |v s| := by rw [abs_mul, abs_mul]
        _ ≤ |ι| * 1 + |β| * 1 + |ι| * |v s| := by gcongr
        _ = (|ι| + |β|) + |ι| * |v s| := by ring
    have hint_le : ‖∫ s in (0 : ℝ)..r, nondimVelocityRHS ι β 0 (α (x s)) (f s) (v s)‖ ≤
        (|ι| + |β|) + ∫ s in (0 : ℝ)..r, |ι| * |v s| := by
      calc ‖∫ s in (0 : ℝ)..r, nondimVelocityRHS ι β 0 (α (x s)) (f s) (v s)‖
        _ ≤ ∫ s in (0 : ℝ)..r, ((|ι| + |β|) + |ι| * |v s|) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt (h1_ii.add h2_ii)
        _ = r * (|ι| + |β|) + ∫ s in (0 : ℝ)..r, |ι| * |v s| := by
            rw [intervalIntegral.integral_add h1_ii h2_ii, intervalIntegral.integral_const,
              sub_zero, smul_eq_mul]
        _ ≤ 1 * (|ι| + |β|) + ∫ s in (0 : ℝ)..r, |ι| * |v s| := by gcongr; exact hr.2
        _ = (|ι| + |β|) + ∫ s in (0 : ℝ)..r, |ι| * |v s| := by ring
    rw [Real.norm_eq_abs] at hint_le
    rw [(hint r hr).2.1]
    linarith [abs_add_le v₀ (∫ s in (0 : ℝ)..r, nondimVelocityRHS ι β 0 (α (x s)) (f s) (v s))]
  intro t ht
  have hbound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hv_c.abs hk_int hk_nn hgr t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
  have hexp_le : Real.exp (t * |ι|) ≤ Real.exp |ι| :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2, abs_nonneg ι])
  rw [trailVelBound_apply]
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- Uniform displacement bound `|x t| ≤ |x₀| + trailVelBound ι β v₀` on `[0, 1]` along any drag-free
(`γ = 0`) `IsOverflowTrailProcess`. -/
theorem abs_pos_le_of_overflow
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) :
    ∀ t ∈ Icc 0 1, |x t| ≤ |x₀| + trailVelBound ι β v₀ := by
  have hv_bdd := abs_vel_le_trailVelBound_of_overflow hproc
  rw [isOverflowTrailProcess_iff] at hproc
  intro t ht
  have hint_le : ‖∫ s in (0 : ℝ)..t, v s‖ ≤ trailVelBound ι β v₀ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs]
      exact hv_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint_le
  rw [(hproc.2.2.2.2.2.2.2.2.2 t ht).1]
  nlinarith [abs_add_le x₀ (∫ s in (0 : ℝ)..t, v s), trailVelBound_nonneg ι β v₀, ht.2]

/-- Uniform energy bound `|E t| ≤ 1` on `[0, 1]` along any drag-free (`γ = 0`)
`IsOverflowTrailProcess`. -/
theorem abs_energy_le_one_of_overflow
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) :
    ∀ t ∈ Icc 0 1, |E t| ≤ 1 := by
  rw [isOverflowTrailProcess_iff] at hproc
  intro t ht
  exact abs_le.mpr ⟨by linarith [(hproc.2.2.2.2.1 t ht).1], (hproc.2.2.2.2.1 t ht).2⟩

/-- Uniform fatigue bound `|Q t| ≤ |Q₀| + trailVelBound ι β v₀` on `[0, 1]` along any drag-free
(`γ = 0`) `IsOverflowTrailProcess`. -/
theorem abs_fatigue_le_of_overflow
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) :
    ∀ t ∈ Icc 0 1, |Q t| ≤ |Q₀| + trailVelBound ι β v₀ := by
  have hv_bdd := abs_vel_le_trailVelBound_of_overflow hproc
  rw [isOverflowTrailProcess_iff] at hproc
  rcases hproc with ⟨_, _, hf_ae, _, _, _, _, _, _, hint⟩
  intro t ht
  have hae_le : ∀ᵐ s, s ∈ uIoc 0 t → ‖f s * v s‖ ≤ trailVelBound ι β v₀ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_ae] with s hfs hst
    rw [uIoc_of_le ht.1] at hst
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1.le, hst.2.trans ht.2⟩
    have hf_abs : |f s| ≤ 1 := abs_le.mpr ⟨by linarith [(hfs hs01).1], (hfs hs01).2⟩
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [one_mul] using mul_le_mul hf_abs (hv_bdd s hs01) (abs_nonneg _) zero_le_one
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_le
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint_le
  rw [(hint t ht).2.2.2]
  nlinarith [abs_add_le Q₀ (∫ s in (0 : ℝ)..t, f s * v s), trailVelBound_nonneg ι β v₀, ht.2]

/-- Uniform velocity bound `|v t| ≤ trailVelBound ι β v₀` on `[0, 1]` along any drag-free (`γ = 0`)
`IsCaratheodoryTrailProcess`. -/
theorem abs_vel_le_trailVelBound_of_caratheodory
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    ∀ t ∈ Icc 0 1, |v t| ≤ trailVelBound ι β v₀ :=
  abs_vel_le_trailVelBound_of_overflow hproc.isOverflowTrailProcess_zero

/-- Uniform displacement bound `|x t| ≤ |x₀| + trailVelBound ι β v₀` on `[0, 1]` along any drag-free
(`γ = 0`) `IsCaratheodoryTrailProcess`. -/
theorem abs_pos_le_of_caratheodory
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    ∀ t ∈ Icc 0 1, |x t| ≤ |x₀| + trailVelBound ι β v₀ :=
  abs_pos_le_of_overflow hproc.isOverflowTrailProcess_zero

/-- Uniform energy bound `|E t| ≤ 1` on `[0, 1]` along any drag-free (`γ = 0`)
`IsCaratheodoryTrailProcess`. -/
theorem abs_energy_le_one_of_caratheodory
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    ∀ t ∈ Icc 0 1, |E t| ≤ 1 :=
  abs_energy_le_one_of_overflow hproc.isOverflowTrailProcess_zero

/-- Uniform fatigue bound `|Q t| ≤ |Q₀| + trailVelBound ι β v₀` on `[0, 1]` along any drag-free
(`γ = 0`) `IsCaratheodoryTrailProcess`. -/
theorem abs_fatigue_le_of_caratheodory
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    ∀ t ∈ Icc 0 1, |Q t| ≤ |Q₀| + trailVelBound ι β v₀ :=
  abs_fatigue_le_of_overflow hproc.isOverflowTrailProcess_zero

end StateBounds

/-! ### 2. Skorokhod minimal-overflow bounding lemma -/

/-- Uniform upper bound `|κ| + |χ| * trailVelBound ι β v₀ + |φ| * M_N + |ω| * (|Q₀| + trailVelBound
ι β v₀)` on the Skorokhod minimal tank-overflow rate along any drag-free (`γ = 0`) trail process
whose exogenous nutrition curve satisfies `|N t| ≤ M_N` on `[0, 1]`. -/
noncomputable def skorokhodOverflowBound (ι β κ χ φ ω v₀ Q₀ M_N : ℝ) : ℝ :=
  |κ| + |χ| * trailVelBound ι β v₀ + |φ| * M_N + |ω| * (|Q₀| + trailVelBound ι β v₀)

/-- Definitional unfolding of `Dynamics.skorokhodOverflowBound`. -/
lemma skorokhodOverflowBound_def (ι β κ χ φ ω v₀ Q₀ M_N : ℝ) :
    skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N =
      |κ| + |χ| * trailVelBound ι β v₀ + |φ| * M_N + |ω| * (|Q₀| + trailVelBound ι β v₀) := rfl

/-- Evaluation formula for `Dynamics.skorokhodOverflowBound`. -/
@[simp, grind =] lemma skorokhodOverflowBound_apply (ι β κ χ φ ω v₀ Q₀ M_N : ℝ) :
    skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N =
      |κ| + |χ| * trailVelBound ι β v₀ + |φ| * M_N + |ω| * (|Q₀| + trailVelBound ι β v₀) := rfl

/-- Nonnegativity of `Dynamics.skorokhodOverflowBound` whenever `0 ≤ M_N`. -/
theorem skorokhodOverflowBound_nonneg (ι β κ χ φ ω v₀ Q₀ : ℝ) {M_N : ℝ} (hM_N : 0 ≤ M_N) :
    0 ≤ skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N := by
  rw [skorokhodOverflowBound_apply]
  have hv := trailVelBound_nonneg ι β v₀
  positivity

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clampUnit_mem (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clampUnit_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma monotone_clampUnit : Monotone clampUnit :=
  monotone_const.max (monotone_const.min monotone_id)

private lemma abs_clampUnit_sub_le (s t : ℝ) : |clampUnit t - clampUnit s| ≤ |t - s| := by
  dsimp only [clampUnit]; grind

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by grind

private noncomputable def skorokhodRunningSup (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun s ↦ max 0 (G s - 1)) '' Icc 0 (clampUnit t))

/-- Monotonicity, global Lipschitz continuity, zero initial value, and `[0, 1]` reflection bounds
for `skorokhodRunningSup G`. -/
private lemma skorokhodRunningSup_spec {G : ℝ → ℝ} {W : ℝ}
    (hW : 0 ≤ W) (hG0 : G 0 ≤ 1)
    (hG_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |G t - G s| ≤ W * |t - s|)
    (hG_dom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 t, max 0 (G s - 1) ≤ G t) :
    skorokhodRunningSup G 0 = 0 ∧
      Monotone (skorokhodRunningSup G) ∧
      LipschitzWith (Real.toNNReal W) (skorokhodRunningSup G) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G t - skorokhodRunningSup G t ∈ Icc 0 1 := by
  let g : ℝ → ℝ := fun s ↦ max 0 (G s - 1)
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal W) fun t ht s hs ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hW]; exact hG_lip s hs t ht).continuousOn
  have hg_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g t - g s| ≤ W * |t - s| :=
    fun s hs t ht ↦ (abs_max_zero_sub_le (G t - 1) (G s - 1)).trans <| by
      simpa only [sub_sub_sub_cancel_right] using hG_lip s hs t ht
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_const.max continuous_id).comp_continuousOn (hG_cont.sub continuousOn_const)
  have hNe : ∀ t : ℝ, (g '' Icc 0 (clampUnit t)).Nonempty := fun t ↦
    ⟨g 0, mem_image_of_mem g ⟨le_rfl, (clampUnit_mem t).1⟩⟩
  have hBdd : ∀ t : ℝ, BddAbove (g '' Icc 0 (clampUnit t)) := fun t ↦
    (isCompact_Icc.image_of_continuousOn
      (hg_cont.mono (Icc_subset_Icc_right (clampUnit_mem t).2))).bddAbove
  have h0 : skorokhodRunningSup G 0 = 0 := by
    have hcl0 : clampUnit 0 = 0 := clampUnit_of_mem ⟨le_rfl, zero_le_one⟩
    have hg0 : g 0 = 0 := max_eq_left (by linarith)
    simp [skorokhodRunningSup, g, hcl0, hg0]
  have hmono : Monotone (skorokhodRunningSup G) := fun t₁ t₂ ht₁₂ ↦
    csSup_le_csSup (hBdd t₂) (hNe t₁)
      (image_mono (Icc_subset_Icc_right (monotone_clampUnit ht₁₂)))
  have hord : ∀ a b : ℝ, a ≤ b → skorokhodRunningSup G b ≤ skorokhodRunningSup G a + W * (b - a) :=
    fun a b hab ↦ csSup_le (hNe b) <| by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsa : s ≤ clampUnit a
      · have hgs_le : g s ≤ skorokhodRunningSup G a :=
          le_csSup (hBdd a) (mem_image_of_mem g ⟨hs.1, hsa⟩)
        have hmul_nn : 0 ≤ W * (b - a) := mul_nonneg hW (sub_nonneg.mpr hab)
        dsimp only [g] at hgs_le
        linarith
      · push Not at hsa
        set s₁ : ℝ := clampUnit a
        have hs₁_le : g s₁ ≤ skorokhodRunningSup G a :=
          le_csSup (hBdd a) (mem_image_of_mem g ⟨(clampUnit_mem a).1, le_rfl⟩)
        have hdiff_s : |s - s₁| ≤ b - a := by
          rw [abs_of_nonneg (sub_nonneg.mpr hsa.le)]
          have h1 := abs_clampUnit_sub_le a b
          rw [abs_of_nonneg (sub_nonneg.mpr (monotone_clampUnit hab)),
            abs_of_nonneg (sub_nonneg.mpr hab)] at h1
          linarith [hs.2]
        have hgl := hg_lip s₁ (clampUnit_mem a) s ⟨hs.1, hs.2.trans (clampUnit_mem b).2⟩
        linarith [le_abs_self (g s - g s₁), mul_le_mul_of_nonneg_left hdiff_s hW]
  have hlip : LipschitzWith (Real.toNNReal W) (skorokhodRunningSup G) :=
    LipschitzWith.of_dist_le_mul fun t₂ t₁ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hW]
      rcases le_total t₁ t₂ with h12 | h21
      · rw [abs_of_nonneg (sub_nonneg.mpr (hmono h12)), abs_of_nonneg (sub_nonneg.mpr h12)]
        linarith [hord t₁ t₂ h12]
      · rw [abs_sub_comm _ (skorokhodRunningSup G t₁), abs_sub_comm t₂ t₁,
          abs_of_nonneg (sub_nonneg.mpr (hmono h21)), abs_of_nonneg (sub_nonneg.mpr h21)]
        linarith [hord t₂ t₁ h21]
  refine ⟨h0, hmono, hlip, fun t ht ↦ ?_⟩
  have hcl : clampUnit t = t := clampUnit_of_mem ht
  have hge : g t ≤ skorokhodRunningSup G t :=
    le_csSup (hBdd t) (mem_image_of_mem g ⟨ht.1, by simp [hcl]⟩)
  have hle : skorokhodRunningSup G t ≤ G t := csSup_le (hNe t) <| by
    rintro _ ⟨s, hs, rfl⟩; rw [hcl] at hs; exact hG_dom t ht s hs
  exact ⟨by linarith, by linarith [le_max_right 0 (G t - 1)]⟩

/-- **Skorokhod minimal-overflow bounding theorem.** Given `E₀ ∈ [0, 1]`, a continuous nutrition
curve `N` on `[0, 1]` bounded by `|N t| ≤ M_N` (`0 ≤ M_N`), and any drag-free (`γ = 0`)
`IsOverflowTrailProcess` with `IntegrableOn w (Icc 0 1)`, replacing `(E, w)` by the Skorokhod
running-supremum reflection preserves `(x, v, Q, f)` and `IsOverflowTrailProcess` while bounding the
new overflow rate `wStar` almost everywhere in `[0, skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N]`.
-/
theorem exists_bounded_overflow_of_isOverflowTrailProcess
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ M_N : ℝ} {α N x v E Q f w : ℝ → ℝ}
    (hE₀ : E₀ ∈ Icc 0 1) (hN_cont : ContinuousOn N (Icc 0 1)) (hM_N : 0 ≤ M_N)
    (hN_bdd : ∀ t ∈ Icc 0 1, |N t| ≤ M_N)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w)
    (hw_int : IntegrableOn w (Icc 0 1)) :
    ∃ EStar wStar : ℝ → ℝ,
      IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v EStar Q f wStar ∧
      IntegrableOn wStar (Icc 0 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1),
        wStar t ∈ Icc 0 (skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N)) := by
  have hv_bdd := abs_vel_le_trailVelBound_of_overflow hproc
  have hQ_bdd := abs_fatigue_le_of_overflow hproc
  rw [isOverflowTrailProcess_iff] at hproc
  rcases hproc with ⟨hf_meas, _, hf_ae, hw_ae, hE_box, hx_c, hv_c, _, hQ_c, hint⟩
  set W_max : ℝ := skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N
  have hW_nn : 0 ≤ W_max := skorokhodOverflowBound_nonneg ι β κ χ φ ω v₀ Q₀ hM_N
  let gE : ℝ → ℝ := fun s ↦ nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s)
  have hgE_meas : AEStronglyMeasurable gE (volume.restrict (Icc 0 1)) := by
    rw [show gE = fun s ↦ κ - χ * f s * v s + φ * N s - ω * Q s by
      ext s; exact nondimEnergyRHS_apply ..]
    exact (((aestronglyMeasurable_const.sub
      ((aestronglyMeasurable_const.mul hf_meas).mul
        (hv_c.aestronglyMeasurable measurableSet_Icc))).add
      (aestronglyMeasurable_const.mul (hN_cont.aestronglyMeasurable measurableSet_Icc))).sub
      (aestronglyMeasurable_const.mul (hQ_c.aestronglyMeasurable measurableSet_Icc)))
  have hgE_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 1), |gE s| ≤ W_max := by
    filter_upwards [hf_ae, ae_restrict_mem measurableSet_Icc] with s hfs hs
    have hf_abs : |f s| ≤ 1 := abs_le.mpr ⟨by linarith [hfs.1], hfs.2⟩
    rw [show gE s = (κ - χ * f s * v s) + (φ * N s - ω * Q s) by
      dsimp only [gE]; rw [nondimEnergyRHS_apply]; ring]
    calc |(κ - χ * f s * v s) + (φ * N s - ω * Q s)|
      _ ≤ (|κ| + |χ * f s * v s|) + (|φ * N s| + |ω * Q s|) :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
      _ = |κ| + |χ| * |f s| * |v s| + |φ| * |N s| + |ω| * |Q s| := by simp only [abs_mul]; ring
      _ ≤ |κ| + |χ| * 1 * trailVelBound ι β v₀ + |φ| * M_N +
            |ω| * (|Q₀| + trailVelBound ι β v₀) := by
          gcongr
          · exact hv_bdd s hs
          · exact hN_bdd s hs
          · exact hQ_bdd s hs
      _ = W_max := by rw [mul_one, ← skorokhodOverflowBound_apply]
  have hgE_int : IntegrableOn gE (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := W_max)).mono' hgE_meas
      (hgE_bdd.mono fun s hs ↦ by rwa [Real.norm_eq_abs])
  let G : ℝ → ℝ := fun t ↦ E₀ + ∫ s in (0 : ℝ)..t, gE s
  have hG_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |G t - G s| ≤ W_max * |t - s| := by
    have hord : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        |G b - G a| ≤ W_max * (b - a) := fun a ha b hb hab ↦ by
      have hi1 : IntervalIntegrable gE volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
          (hgE_int.mono_set (Icc_subset_Icc_right ha.2))
      have hi2 : IntervalIntegrable gE volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hgE_int.mono_set (Icc_subset_Icc ha.1 hb.2))
      have hdiff : G b - G a = ∫ τ in a..b, gE τ := by
        dsimp only [G]
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          add_sub_cancel_left]
      rw [hdiff, ← Real.norm_eq_abs]
      have hae_ab : ∀ᵐ τ, τ ∈ uIoc a b → ‖gE τ‖ ≤ W_max := by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgE_bdd] with τ hτ hτab
        rw [uIoc_of_le hab] at hτab; rw [Real.norm_eq_abs]
        exact hτ ⟨ha.1.trans hτab.1.le, hτab.2.trans hb.2⟩
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
        intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_ab
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s hs t ht hst
    · rw [abs_sub_comm (G t) (G s), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hord t ht s hs hts
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal W_max) fun t ht s hs ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hW_nn]; exact hG_lip s hs t ht
      ).continuousOn
  have hG_dom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 t, max 0 (G s - 1) ≤ G t := by
    intro t ht s hst
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1, hst.2.trans ht.2⟩
    have hE_eq : ∀ r ∈ Icc (0 : ℝ) 1, E r = G r - ∫ τ in (0 : ℝ)..r, w τ := fun r hr ↦ by
      rw [(hint r hr).2.2.1, intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hgE_int.mono_set (Icc_subset_Icc_right hr.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hw_int.mono_set (Icc_subset_Icc_right hr.2)))]
      dsimp only [G]; ring
    have hw_mono : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        (∫ τ in (0 : ℝ)..a, w τ) ≤ ∫ τ in (0 : ℝ)..b, w τ := fun a ha b hb hab ↦ by
      have hnn : 0 ≤ ∫ τ in a..b, w τ :=
        intervalIntegral.integral_nonneg_of_ae_restrict hab
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.1 hb.2) hw_ae)
      linarith [intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
          (hw_int.mono_set (Icc_subset_Icc_right ha.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hw_int.mono_set (Icc_subset_Icc ha.1 hb.2)))]
    have h0 : (0 : ℝ) ≤ ∫ τ in (0 : ℝ)..t, w τ := by
      simpa only [intervalIntegral.integral_same] using hw_mono 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    exact max_le (by linarith [hE_eq t ht, (hE_box t ht).1])
      (by linarith [hw_mono s hs01 t ht hst.2, hE_eq s hs01, hE_eq t ht,
        (hE_box s hs01).2, (hE_box t ht).1])
  obtain ⟨hI0, hImono, hIlip, hEStar_box⟩ :=
    skorokhodRunningSup_spec hW_nn (by simp [G, hE₀.2]) hG_lip hG_dom
  let IStar : ℝ → ℝ := skorokhodRunningSup G
  have hIStar_ac : AbsolutelyContinuousOnInterval IStar 0 1 :=
    hIlip.lipschitzOnWith.absolutelyContinuousOnInterval
  let wStar : ℝ → ℝ := deriv IStar
  let EStar : ℝ → ℝ := fun t ↦ G t - IStar t
  have hwStar_int : IntegrableOn wStar (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      hIStar_ac.intervalIntegrable_deriv
  have hwStar_mem_all : ∀ t : ℝ, wStar t ∈ Icc 0 W_max := fun t ↦ by
    refine ⟨hImono.deriv_nonneg, ?_⟩
    have hn := norm_deriv_le_of_lipschitz hIlip (x₀ := t)
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hW_nn] at hn
    exact (le_abs_self _).trans hn
  refine ⟨EStar, wStar, ?_, hwStar_int, Eventually.of_forall hwStar_mem_all⟩
  rw [isOverflowTrailProcess_iff]
  refine ⟨hf_meas, hwStar_int.aestronglyMeasurable, hf_ae,
    Eventually.of_forall fun t ↦ (hwStar_mem_all t).1,
    hEStar_box, hx_c, hv_c, hG_cont.sub hIlip.continuous.continuousOn, hQ_c, fun t ht ↦ ?_⟩
  obtain ⟨hx_t, hv_t, _, hQ_t⟩ := hint t ht
  refine ⟨hx_t, hv_t, ?_, hQ_t⟩
  have hsub_u : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hftc : ∫ s in (0 : ℝ)..t, wStar s = IStar t := by
    simpa only [wStar, IStar, hI0, sub_zero] using (hIStar_ac.mono hsub_u).integral_deriv_eq_sub
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hgE_int.mono_set (Icc_subset_Icc_right ht.2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hwStar_int.mono_set (Icc_subset_Icc_right ht.2))), hftc]
  dsimp only [EStar, G]; ring

/-! ### 3. Filippov optimal control existence (under standard Lean axioms)-/

private def mkState5 (a₀ a₁ a₂ a₃ a₄ : ℝ) : Fin 5 → ℝ
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄

private def mkCtrl2 (u₀ u₁ : ℝ) : Fin 2 → ℝ
  | 0 => u₀
  | 1 => u₁

private def ctrlBox (W : ℝ) : Fin 2 → Set ℝ
  | 0 => Icc 0 1
  | 1 => Icc 0 W

private lemma mkCtrl2_decomp (u₀ u₁ : ℝ) :
    mkCtrl2 u₀ u₁ = u₀ • mkCtrl2 1 0 + u₁ • mkCtrl2 0 1 := by
  ext k; match k with | 0 => simp [mkCtrl2] | 1 => simp [mkCtrl2]

private noncomputable def trailAffineDrift (ι β κ φ ω : ℝ) (α NExt : ℝ → ℝ)
    (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  mkState5 1 (z 2) (-ι * z 2 - β * Real.sin (α (z 1))) (κ + φ * NExt (z 0) - ω * z 4) 0

private def trailAffineCtrl (ι χ : ℝ) : Fin 2 → (Fin 5 → ℝ) → (Fin 5 → ℝ)
  | 0 => fun z ↦ mkState5 0 0 ι (-χ * z 2) (z 2)
  | 1 => fun _ ↦ mkState5 0 0 0 (-1) 0

private lemma continuous_trailAffineDrift {ι β κ φ ω : ℝ} {α NExt : ℝ → ℝ}
    (hα : Continuous α) (hNExt : Continuous NExt) :
    Continuous (trailAffineDrift ι β κ φ ω α NExt) :=
  continuous_pi fun i ↦ match i with
    | 0 => continuous_const
    | 1 => continuous_apply 2
    | 2 => (continuous_const.mul (continuous_apply 2)).sub
        (continuous_const.mul (Real.continuous_sin.comp (hα.comp (continuous_apply 1))))
    | 3 => (continuous_const.add (continuous_const.mul (hNExt.comp (continuous_apply 0)))).sub
        (continuous_const.mul (continuous_apply 4))
    | 4 => continuous_const

private lemma continuous_trailAffineCtrl (ι χ : ℝ) (k : Fin 2) :
    Continuous (trailAffineCtrl ι χ k) :=
  match k with
  | 0 => continuous_pi fun i ↦ match i with
    | 0 => continuous_const
    | 1 => continuous_const
    | 2 => continuous_const
    | 3 => continuous_const.mul (continuous_apply 2)
    | 4 => continuous_apply 2
  | 1 => continuous_const

private lemma integrableOn_trailAffineRHS {ι β κ χ φ ω W : ℝ} {α NExt : ℝ → ℝ}
    (hα : Continuous α) (hNExt : Continuous NExt)
    {z : ℝ → (Fin 5 → ℝ)} {u : ℝ → (Fin 2 → ℝ)}
    (hz : ContinuousOn z (Icc 0 1))
    (hu_m : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_U : ∀ᵐ s ∂volume.restrict (Icc 0 1), u s ∈ Set.pi Set.univ (ctrlBox W)) :
    IntegrableOn (fun s ↦ trailAffineDrift ι β κ φ ω α NExt (z s) +
      ∑ k : Fin 2, u s k • trailAffineCtrl ι χ k (z s)) (Icc 0 1) := by
  have hd : IntegrableOn (fun s ↦ trailAffineDrift ι β κ φ ω α NExt (z s)) (Icc 0 1) :=
    ((continuous_trailAffineDrift hα hNExt).comp_continuousOn hz).integrableOn_Icc
  have hc0 : IntegrableOn (fun s ↦ u s 0 • trailAffineCtrl ι χ 0 (z s)) (Icc 0 1) := by
    have hF0z : IntegrableOn (fun s ↦ trailAffineCtrl ι χ 0 (z s)) (Icc 0 1) :=
      ((continuous_trailAffineCtrl ι χ 0).comp_continuousOn hz).integrableOn_Icc
    refine hF0z.norm.mono' (((continuous_apply 0).comp_aestronglyMeasurable hu_m).smul
      hF0z.aestronglyMeasurable) ?_
    filter_upwards [hu_U] with s hs
    have hs0 : u s 0 ∈ Icc (0 : ℝ) 1 := hs 0 trivial
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs0.2
  have hc1 : IntegrableOn (fun s ↦ u s 1 • trailAffineCtrl ι χ 1 (z s)) (Icc 0 1) := by
    have hF1z : IntegrableOn (fun s ↦ trailAffineCtrl ι χ 1 (z s)) (Icc 0 1) :=
      ((continuous_trailAffineCtrl ι χ 1).comp_continuousOn hz).integrableOn_Icc
    refine (hF1z.norm.const_mul W).mono'
      (((continuous_apply 1).comp_aestronglyMeasurable hu_m).smul hF1z.aestronglyMeasurable) ?_
    filter_upwards [hu_U] with s hs
    have hs1 : u s 1 ∈ Icc (0 : ℝ) W := hs 1 trivial
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1.1]
    exact mul_le_mul_of_nonneg_right hs1.2 (norm_nonneg _)
  have hsum : (fun s ↦ trailAffineDrift ι β κ φ ω α NExt (z s) +
      ∑ k : Fin 2, u s k • trailAffineCtrl ι χ k (z s)) =
      fun s ↦ (trailAffineDrift ι β κ φ ω α NExt (z s) + u s 0 • trailAffineCtrl ι χ 0 (z s)) +
        u s 1 • trailAffineCtrl ι χ 1 (z s) := by
    ext s i; simp [Fin.sum_univ_two, add_assoc]
  rw [hsum]; exact (hd.add hc0).add hc1

private lemma tendsto_sub_one_div_succ (M : ℝ) :
    Tendsto (fun j : ℕ ↦ M - 1 / ((j : ℝ) + 1)) atTop (𝓝 M) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x := M)).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))

private lemma trailAffine_state_eq_of_overflow
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ W : ℝ} {α N x v E Q f w : ℝ → ℝ}
    (hα : Continuous α) (hN_cont : ContinuousOn N (Icc 0 1))
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w)
    (hw_mem : ∀ᵐ t ∂volume.restrict (Icc 0 1), w t ∈ Icc 0 W) :
    let y : ℝ → Fin 5 → ℝ := fun t ↦ mkState5 t (x t) (v t) (E t) (Q t)
    let u : ℝ → Fin 2 → ℝ := fun t ↦ mkCtrl2 (f t) (w t)
    let NExt : ℝ → ℝ := fun τ ↦ N (clampUnit τ)
    ∀ t ∈ Icc (0 : ℝ) 1, y t = y 0 + ∫ s in (0 : ℝ)..t,
      (trailAffineDrift ι β κ φ ω α NExt (y s) +
        ∑ k : Fin 2, u s k • trailAffineCtrl ι χ k (y s)) := by
  intro y u NExt t ht
  have hNExt_cont : Continuous NExt := hN_cont.comp_continuous continuous_clampUnit clampUnit_mem
  have hp_all := isOverflowTrailProcess_iff.mp hproc
  have hy_cont : ContinuousOn y (Icc 0 1) := continuousOn_pi.mpr fun i ↦ match i with
    | 0 => continuousOn_id | 1 => hp_all.2.2.2.2.2.1 | 2 => hp_all.2.2.2.2.2.2.1
    | 3 => hp_all.2.2.2.2.2.2.2.1 | 4 => hp_all.2.2.2.2.2.2.2.2.1
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)) := by
    rw [show u = fun s ↦ f s • mkCtrl2 1 0 + w s • mkCtrl2 0 1 by
      ext s k; exact congrFun (mkCtrl2_decomp (f s) (w s)) k]
    exact (hp_all.1.smul_const _).add (hp_all.2.1.smul_const _)
  have hu_mem : ∀ᵐ s ∂volume.restrict (Icc 0 1), u s ∈ Set.pi Set.univ (ctrlBox W) := by
    filter_upwards [hp_all.2.2.1, hw_mem] with s hfs hws k _
    match k with | 0 => exact hfs | 1 => exact hws
  have h_ii : IntervalIntegrable (fun s ↦ trailAffineDrift ι β κ φ ω α NExt (y s) +
      ∑ k : Fin 2, u s k • trailAffineCtrl ι χ k (y s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_trailAffineRHS hα hNExt_cont hy_cont hu_meas hu_mem).mono_set
        (Icc_subset_Icc_right ht.2))
  have hy0 : y 0 = mkState5 0 x₀ v₀ E₀ Q₀ := by
    ext i; match i with
      | 0 => rfl | 1 => exact hproc.init_x | 2 => exact hproc.init_v
      | 3 => exact hproc.init_E | 4 => exact hproc.init_Q
  have hp := hp_all.2.2.2.2.2.2.2.2.2 t ht
  rw [hy0]; ext i
  have hproj : (∫ s in (0 : ℝ)..t, (trailAffineDrift ι β κ φ ω α NExt (y s) +
      ∑ k : Fin 2, u s k • trailAffineCtrl ι χ k (y s))) i =
      ∫ s in (0 : ℝ)..t, (trailAffineDrift ι β κ φ ω α NExt (y s) +
        ∑ k : Fin 2, u s k • trailAffineCtrl ι χ k (y s)) i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).intervalIntegral_comp_comm h_ii).symm
  simp only [Pi.add_apply]; rw [hproj]
  match i with
  | 0 =>
    change t = 0 + _; simp [trailAffineDrift, trailAffineCtrl, mkState5, Fin.sum_univ_two]
  | 1 =>
    simpa only [trailAffineDrift, trailAffineCtrl, y, mkState5, Fin.sum_univ_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] using hp.1
  | 2 =>
    change v t = v₀ + _; rw [hp.2.1]; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [trailAffineDrift, trailAffineCtrl, y, u, mkState5, mkCtrl2, Fin.sum_univ_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, nondimVelocityRHS_apply]; ring
  | 3 =>
    change E t = E₀ + _; rw [hp.2.2.1]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hNs : NExt s = N s := by simp [NExt, clampUnit_of_mem ⟨hs.1, hs.2.trans ht.2⟩]
    simp only [trailAffineDrift, trailAffineCtrl, y, u, mkState5, mkCtrl2, Fin.sum_univ_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, nondimEnergyRHS_apply, hNs]; ring
  | 4 =>
    change Q t = Q₀ + _; rw [hp.2.2.2]; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [trailAffineDrift, trailAffineCtrl, y, u, mkState5, mkCtrl2, Fin.sum_univ_two,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Unified control-affine sequential compactness helper for `IsOverflowTrailProcess` with uniform
almost-everywhere overflow bound `w_seq j t ∈ [0, W]`. -/
private lemma exists_subseq_bounded_overflow_tendsto
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ W : ℝ} {α N : ℝ → ℝ}
    (hα : Continuous α) (hN_cont : ContinuousOn N (Icc 0 1))
    {x_seq v_seq E_seq Q_seq f_seq w_seq : ℕ → ℝ → ℝ}
    (hproc : ∀ j, IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N
      (x_seq j) (v_seq j) (E_seq j) (Q_seq j) (f_seq j) (w_seq j))
    (hw_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 1), w_seq j t ∈ Icc 0 W) :
    ∃ (ψ : ℕ → ℕ) (xStar vStar EStar QStar fStar wStar : ℝ → ℝ),
      StrictMono ψ ∧
      IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N
        xStar vStar EStar QStar fStar wStar ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1), wStar t ∈ Icc 0 W) ∧
      Tendsto (fun r ↦ x_seq (ψ r) 1) atTop (𝓝 (xStar 1)) := by
  let NExt : ℝ → ℝ := fun τ ↦ N (clampUnit τ)
  have hNExt_cont : Continuous NExt := hN_cont.comp_continuous continuous_clampUnit clampUnit_mem
  let U : Set (Fin 2 → ℝ) := Set.pi Set.univ (ctrlBox W)
  have hU_comp : IsCompact U := isCompact_univ_pi fun k ↦ match k with
    | 0 => isCompact_Icc | 1 => isCompact_Icc
  have hU_conv : Convex ℝ U := convex_pi fun k _ ↦ match k with
    | 0 => convex_Icc 0 1 | 1 => convex_Icc 0 W
  let y : ℕ → ℝ → (Fin 5 → ℝ) := fun j t ↦
    mkState5 t (x_seq j t) (v_seq j t) (E_seq j t) (Q_seq j t)
  let u : ℕ → ℝ → (Fin 2 → ℝ) := fun j t ↦ mkCtrl2 (f_seq j t) (w_seq j t)
  have hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Icc 0 1)) := fun j ↦ by
    have hp := isOverflowTrailProcess_iff.mp (hproc j)
    rw [show u j = fun t ↦ f_seq j t • mkCtrl2 1 0 + w_seq j t • mkCtrl2 0 1 by
      ext t k; exact congrFun (mkCtrl2_decomp (f_seq j t) (w_seq j t)) k]
    exact (hp.1.smul_const _).add (hp.2.1.smul_const _)
  have hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 1), u j t ∈ U := fun j ↦ by
    filter_upwards [(isOverflowTrailProcess_iff.mp (hproc j)).2.2.1, hw_mem j] with t hft hwt k _
    match k with | 0 => exact hft | 1 => exact hwt
  set R : ℝ := 1 + |x₀| + |Q₀| + trailVelBound ι β v₀
  have hR_nn : 0 ≤ R := by have := trailVelBound_nonneg ι β v₀; positivity
  have hy_bdd : ∃ R₀, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖y j t‖ ≤ R₀ := by
    refine ⟨R, fun j t ht ↦ (pi_norm_le_iff_of_nonneg hR_nn).mpr fun i ↦ ?_⟩
    have hvb := trailVelBound_nonneg ι β v₀
    match i with
    | 0 =>
      change ‖t‖ ≤ R; rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, abs_nonneg x₀, abs_nonneg Q₀]
    | 1 =>
      change ‖x_seq j t‖ ≤ R; rw [Real.norm_eq_abs]
      linarith [abs_pos_le_of_overflow (hproc j) t ht, abs_nonneg Q₀]
    | 2 =>
      change ‖v_seq j t‖ ≤ R; rw [Real.norm_eq_abs]
      linarith [abs_vel_le_trailVelBound_of_overflow (hproc j) t ht, abs_nonneg x₀, abs_nonneg Q₀]
    | 3 =>
      change ‖E_seq j t‖ ≤ R; rw [Real.norm_eq_abs]
      linarith [abs_energy_le_one_of_overflow (hproc j) t ht, abs_nonneg x₀, abs_nonneg Q₀]
    | 4 =>
      change ‖Q_seq j t‖ ≤ R; rw [Real.norm_eq_abs]
      linarith [abs_fatigue_le_of_overflow (hproc j) t ht, abs_nonneg x₀]
  have hy0 : ∀ j, y j 0 = mkState5 0 x₀ v₀ E₀ Q₀ := fun j ↦ by
    ext i; match i with
      | 0 => rfl | 1 => exact (hproc j).init_x | 2 => exact (hproc j).init_v
      | 3 => exact (hproc j).init_E | 4 => exact (hproc j).init_Q
  obtain ⟨ψ, y_lim, u_lim, hψ_mono, hu_lim_meas, hu_lim_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine zero_lt_one hU_comp hU_conv
      (continuous_trailAffineDrift hα hNExt_cont) (continuous_trailAffineCtrl ι χ) hu_meas hu_mem
      hy_bdd fun j ↦ trailAffine_state_eq_of_overflow hα hN_cont (hproc j) (hw_mem j)
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using hy_lim_ac.continuousOn
  have hy_lim0 : y_lim 0 = mkState5 0 x₀ v₀ E₀ Q₀ :=
    tendsto_nhds_unique (hy_unif.tendsto_at ⟨le_rfl, zero_le_one⟩)
      (by simpa only [hy0] using tendsto_const_nhds)
  have hy_lim_time : ∀ t ∈ Icc (0 : ℝ) 1, y_lim t 0 = t := fun t ht ↦
    tendsto_nhds_unique
      (((continuous_apply (0 : Fin 5)).tendsto (y_lim t)).comp (hy_unif.tendsto_at ht))
      tendsto_const_nhds
  have hEStar_box : ∀ t ∈ Icc (0 : ℝ) 1, y_lim t 3 ∈ Icc 0 1 := fun t ht ↦
    isClosed_Icc.mem_of_tendsto
      (((continuous_apply (3 : Fin 5)).tendsto (y_lim t)).comp (hy_unif.tendsto_at ht))
      (Eventually.of_forall fun r ↦ (isOverflowTrailProcess_iff.mp (hproc (ψ r))).2.2.2.2.1 t ht)
  have hx1_tend : Tendsto (fun r ↦ x_seq (ψ r) 1) atTop (𝓝 (y_lim 1 1)) :=
    ((continuous_apply (1 : Fin 5)).tendsto (y_lim 1)).comp
      (hy_unif.tendsto_at ⟨zero_le_one, le_rfl⟩)
  refine ⟨ψ, fun t ↦ y_lim t 1, fun t ↦ y_lim t 2, fun t ↦ y_lim t 3, fun t ↦ y_lim t 4,
    fun t ↦ u_lim t 0, fun t ↦ u_lim t 1, hψ_mono, ?_,
    hu_lim_mem.mono fun t ht ↦ ht 1 trivial, hx1_tend⟩
  rw [isOverflowTrailProcess_iff]
  refine ⟨(continuous_apply 0).comp_aestronglyMeasurable hu_lim_meas,
    (continuous_apply 1).comp_aestronglyMeasurable hu_lim_meas,
    hu_lim_mem.mono fun t ht ↦ ht 0 trivial,
    hu_lim_mem.mono fun t ht ↦ (ht 1 trivial).1, hEStar_box,
    (continuous_apply 1).comp_continuousOn hy_lim_cont,
    (continuous_apply 2).comp_continuousOn hy_lim_cont,
    (continuous_apply 3).comp_continuousOn hy_lim_cont,
    (continuous_apply 4).comp_continuousOn hy_lim_cont, fun t ht ↦ ?_⟩
  have h_ii : IntervalIntegrable (fun s ↦ trailAffineDrift ι β κ φ ω α NExt (y_lim s) +
      ∑ k : Fin 2, u_lim s k • trailAffineCtrl ι χ k (y_lim s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_trailAffineRHS hα hNExt_cont hy_lim_cont hu_lim_meas hu_lim_mem).mono_set
        (Icc_subset_Icc_right ht.2))
  have hproj_eq : ∀ i : Fin 5, y_lim t i = (mkState5 0 x₀ v₀ E₀ Q₀) i +
      ∫ s in (0 : ℝ)..t, (trailAffineDrift ι β κ φ ω α NExt (y_lim s) +
        ∑ k : Fin 2, u_lim s k • trailAffineCtrl ι χ k (y_lim s)) i := fun i ↦ by
    have h1 := congrFun (hy_lim_eq t ht) i
    have hp_comm : (∫ s in (0 : ℝ)..t, (trailAffineDrift ι β κ φ ω α NExt (y_lim s) +
        ∑ k : Fin 2, u_lim s k • trailAffineCtrl ι χ k (y_lim s))) i =
        ∫ s in (0 : ℝ)..t, (trailAffineDrift ι β κ φ ω α NExt (y_lim s) +
          ∑ k : Fin 2, u_lim s k • trailAffineCtrl ι χ k (y_lim s)) i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).intervalIntegral_comp_comm h_ii).symm
    rw [hy_lim0, Pi.add_apply, hp_comm] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [trailAffineDrift, trailAffineCtrl, mkState5, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] using hproj_eq 1
  · rw [hproj_eq 2]; change v₀ + _ = v₀ + _; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [trailAffineDrift, trailAffineCtrl, mkState5, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, nondimVelocityRHS_apply]; ring
  · rw [hproj_eq 3]; change E₀ + _ = E₀ + _; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hNs : NExt (y_lim s 0) = N s := by
      rw [hy_lim_time s hs01]; simp [NExt, clampUnit_of_mem hs01]
    simp only [trailAffineDrift, trailAffineCtrl, mkState5, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, nondimEnergyRHS_apply, hNs]; ring
  · rw [hproj_eq 4]; change Q₀ + _ = Q₀ + _; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [trailAffineDrift, trailAffineCtrl, mkState5, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring

/-- **Filippov existence of optimal distance-maximizing Carathéodory trail controls.**
Whenever `α` is continuous on `ℝ`, `N` is continuous on `[0, 1]`, and at least one drag-free
(`γ = 0`) `IsCaratheodoryTrailProcess` exists from `(x₀, v₀, E₀, Q₀)`, there exists an admissible
`IsCaratheodoryTrailProcess` `(xStar, vStar, EStar, QStar, fStar)` maximizing both `x 1` and
`∫ s in 0..1, v s` over all admissible `IsCaratheodoryTrailProcess` trajectories. -/
theorem exists_max_distance_caratheodoryTrailProcess
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ} {α N : ℝ → ℝ}
    (hα : Continuous α) (hN_cont : ContinuousOn N (Icc 0 1))
    (hne : ∃ x v E Q f, IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    ∃ xStar vStar EStar QStar fStar : ℝ → ℝ,
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N xStar vStar EStar QStar fStar ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f →
        x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  let S_val : Set ℝ := {r : ℝ | ∃ x v E Q f,
    IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f ∧ r = x 1}
  have hS_ne : S_val.Nonempty := by
    rcases hne with ⟨x, v, E, Q, f, hp⟩; exact ⟨x 1, x, v, E, Q, f, hp, rfl⟩
  have hS_bdd : BddAbove S_val := by
    refine ⟨|x₀| + trailVelBound ι β v₀, ?_⟩
    rintro r ⟨x, v, E, Q, f, hp, rfl⟩
    exact (le_abs_self _).trans (abs_pos_le_of_caratheodory hp 1 ⟨zero_le_one, le_rfl⟩)
  set M : ℝ := sSup S_val
  have hex_seq : ∀ j : ℕ, ∃ x v E Q f,
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f ∧
      M - 1 / ((j : ℝ) + 1) < x 1 := fun j ↦ by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨r, ⟨x, v, E, Q, f, hp, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup hS_ne (sub_lt_self M (div_pos one_pos hpos))
    exact ⟨x, v, E, Q, f, hp, hr⟩
  choose x_seq v_seq E_seq Q_seq f_seq h_seq using hex_seq
  have hx_tend : Tendsto (fun j ↦ x_seq j 1) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_sub_one_div_succ M) tendsto_const_nhds
      (fun j ↦ (h_seq j).2.le)
      (fun j ↦ le_csSup hS_bdd ⟨x_seq j, v_seq j, E_seq j, Q_seq j, f_seq j, (h_seq j).1, rfl⟩)
  obtain ⟨ψ, xStar, vStar, EStar, QStar, fStar, wStar, hψ_mono, hov_lim, hw_zero, hx_sub_tend⟩ :=
    exists_subseq_bounded_overflow_tendsto (W := 0) hα hN_cont
      (fun j ↦ (h_seq j).1.isOverflowTrailProcess_zero)
      (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hxStar_eq : xStar 1 = M :=
    tendsto_nhds_unique hx_sub_tend (hx_tend.comp hψ_mono.tendsto_atTop)
  have hcara_lim : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N
      xStar vStar EStar QStar fStar := by
    rw [isOverflowTrailProcess_iff] at hov_lim
    rcases hov_lim with ⟨hf_m, _, hf_ae, _, hE_box, hx_c, hv_c, hE_c, hQ_c, hint⟩
    rw [isCaratheodoryTrailProcess_iff]
    refine ⟨hf_m, hf_ae, hE_box, hx_c, hv_c, hE_c, hQ_c, fun t ht ↦ ?_⟩
    obtain ⟨hx_t, hv_t, hE_t, hQ_t⟩ := hint t ht
    refine ⟨hx_t, hv_t, ?_, hQ_t⟩
    rw [hE_t]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw_zero] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1.le, hst.2.trans ht.2⟩
    rw [le_antisymm (hs hs01).2 (hs hs01).1, sub_zero]
  refine ⟨xStar, vStar, EStar, QStar, fStar, hcara_lim, fun x v E Q f hp ↦ ?_⟩
  have hle_x : x 1 ≤ xStar 1 := hxStar_eq ▸ le_csSup hS_bdd ⟨x, v, E, Q, f, hp, rfl⟩
  exact ⟨hle_x, by linarith [hp.final_x, hcara_lim.final_x]⟩

/-- **Unconditional Filippov existence under sub-capacity initial energy.**
On flat terrain (`α = 0`, `γ = 0`) starting from `(0, 0, E₀, 0)` with `0 ≤ E₀`, `0 ≤ κ`, `0 ≤ φ`,
`N` continuous on `[0, 1]` satisfying `0 ≤ N t ≤ 1`, and `E₀ + κ + φ ≤ 1`, an optimal
`IsCaratheodoryTrailProcess` exists unconditionally with no external nonemptiness hypothesis. -/
theorem exists_max_distance_caratheodoryTrailProcess_subcap
    (ι β χ ω : ℝ) {E₀ κ φ : ℝ} {N : ℝ → ℝ}
    (hE₀ : 0 ≤ E₀) (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hN_cont : ContinuousOn N (Icc 0 1))
    (hN_bounds : ∀ t ∈ Icc 0 1, 0 ≤ N t ∧ N t ≤ 1) (hcap : E₀ + κ + φ ≤ 1) :
    ∃ xStar vStar EStar QStar fStar : ℝ → ℝ,
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N
        xStar vStar EStar QStar fStar ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 E₀ 0 (fun _ ↦ 0) N x v E Q f →
        x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  obtain ⟨x, v, E, Q, f, hp⟩ :=
    exists_piecewiseTrailProcess_of_subcap_init ι β 0 χ ω hE₀ hκ hφ hN_cont hN_bounds hcap
  exact exists_max_distance_caratheodoryTrailProcess continuous_const hN_cont
    ⟨x, v, E, Q, f, hp.isCaratheodoryTrailProcess continuous_const hN_cont⟩

/-- **Unconditional active Filippov existence at `E₀ = 1 / 2` with strictly positive distance.**
On drag-free flat terrain (`γ = 0`, `α = 0`) starting at `(0, 0, 1 / 2, 0)` with `0 < ι`,
`0 ≤ κ, χ, φ, ω`, continuous `N` on `[0, 1]` valued in `[0, 1]`, `κ + φ ≤ 1 / 2`, and
`χ + ω ≤ 1 / 2`, an optimal `IsCaratheodoryTrailProcess` exists unconditionally and achieves
`0 < xStar 1`. -/
theorem exists_max_distance_caratheodoryTrailProcess_active_half
    (β : ℝ) {ι κ χ φ ω : ℝ} {N : ℝ → ℝ}
    (hι : 0 < ι) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hφ : 0 ≤ φ) (hω : 0 ≤ ω)
    (hN_cont : ContinuousOn N (Icc 0 1)) (hN_bounds : ∀ t ∈ Icc (0 : ℝ) 1, N t ∈ Icc 0 1)
    (hsup : κ + φ ≤ 1 / 2) (hloss : χ + ω ≤ 1 / 2) :
    ∃ xStar vStar EStar QStar fStar : ℝ → ℝ,
      IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N
        xStar vStar EStar QStar fStar ∧
      0 < xStar 1 ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N x v E Q f →
        x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  let NExt : ℝ → ℝ := fun s ↦ N (clampUnit s)
  have hNExt_cont : Continuous NExt := hN_cont.comp_continuous continuous_clampUnit clampUnit_mem
  have hNExt_bounds : ∀ t ∈ Icc (0 : ℝ) 1, NExt t ∈ Icc 0 1 := fun t _ ↦
    hN_bounds _ (clampUnit_mem t)
  rcases exists_active_piecewiseTrailProcess β hι hκ hχ hφ hω hNExt_cont hNExt_bounds
      hsup hloss with ⟨_, hcara_ext, _, hx1_pos⟩
  have hcara_N : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0) N
      (fun t ↦ t + (Real.exp (-ι * t) - 1) / ι) (fun t ↦ 1 - Real.exp (-ι * t))
      (fun t ↦ 1 / 2 + ∫ s in (0 : ℝ)..t,
        nondimEnergyRHS κ χ φ ω 1 (1 - Real.exp (-ι * s)) (NExt s)
          (s + (Real.exp (-ι * s) - 1) / ι))
      (fun t ↦ t + (Real.exp (-ι * t) - 1) / ι) (fun _ ↦ 1) := by
    rw [isCaratheodoryTrailProcess_iff] at hcara_ext ⊢
    rcases hcara_ext with ⟨hf_m, hf_ae, hE_box, hx_c, hv_c, hE_c, hQ_c, hint⟩
    refine ⟨hf_m, hf_ae, hE_box, hx_c, hv_c, hE_c, hQ_c, fun t ht ↦ ?_⟩
    obtain ⟨hx_t, hv_t, hE_t, hQ_t⟩ := hint t ht
    refine ⟨hx_t, hv_t, ?_, hQ_t⟩
    rw [hE_t]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [NExt, clampUnit_of_mem ⟨hs.1, hs.2.trans ht.2⟩]
  obtain ⟨xStar, vStar, EStar, QStar, fStar, hStar, hmax⟩ :=
    exists_max_distance_caratheodoryTrailProcess continuous_const hN_cont
      ⟨_, _, _, _, _, hcara_N⟩
  exact ⟨xStar, vStar, EStar, QStar, fStar, hStar,
    hx1_pos.trans_le (hmax _ _ _ _ _ hcara_N).1, hmax⟩

/-- **Filippov existence of optimal tank-overflow trail controls.**
Whenever `α` is continuous on `ℝ`, `N` is continuous on `[0, 1]`, `E₀ ∈ [0, 1]`, and at least one
drag-free (`γ = 0`) `IsOverflowTrailProcess` with integrable overflow rate
`IntegrableOn w (Icc 0 1)` exists, there exists an admissible `IsOverflowTrailProcess` with
`IntegrableOn wStar (Icc 0 1)` maximizing both `x 1` and `∫ s in 0..1, v s` among all
`IsOverflowTrailProcess` trajectories with integrable overflow rate. -/
theorem exists_max_distance_overflowTrailProcess
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ} {α N : ℝ → ℝ}
    (hα : Continuous α) (hN_cont : ContinuousOn N (Icc 0 1)) (hE₀ : E₀ ∈ Icc 0 1)
    (hne : ∃ x v E Q f w,
      IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w ∧
        IntegrableOn w (Icc 0 1)) :
    ∃ xStar vStar EStar QStar fStar wStar : ℝ → ℝ,
      IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N xStar vStar EStar QStar fStar wStar ∧
      IntegrableOn wStar (Icc 0 1) ∧
      ∀ x v E Q f w : ℝ → ℝ,
        IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w →
        IntegrableOn w (Icc 0 1) →
        x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hN_cont
  set M_N : ℝ := max M₀ 0
  have hM_N : 0 ≤ M_N := le_max_right M₀ 0
  have hN_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |N t| ≤ M_N := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ t ht).trans (le_max_left M₀ 0)
  set W : ℝ := skorokhodOverflowBound ι β κ χ φ ω v₀ Q₀ M_N
  let S_val : Set ℝ := {r : ℝ | ∃ x v E Q f w,
    IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w ∧
      IntegrableOn w (Icc 0 1) ∧ r = x 1}
  have hS_ne : S_val.Nonempty := by
    rcases hne with ⟨x, v, E, Q, f, w, hp, hw⟩; exact ⟨x 1, x, v, E, Q, f, w, hp, hw, rfl⟩
  have hS_bdd : BddAbove S_val := by
    refine ⟨|x₀| + trailVelBound ι β v₀, ?_⟩
    rintro r ⟨x, v, E, Q, f, _, hp, _, rfl⟩
    exact (le_abs_self _).trans (abs_pos_le_of_overflow hp 1 ⟨zero_le_one, le_rfl⟩)
  set M : ℝ := sSup S_val
  have hex_seq : ∀ j : ℕ, ∃ x v E Q f w,
      IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1), w t ∈ Icc 0 W) ∧
      M - 1 / ((j : ℝ) + 1) < x 1 ∧ x 1 ≤ M := fun j ↦ by
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    obtain ⟨r, ⟨x, v, E, Q, f, w, hp, hw, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup hS_ne (sub_lt_self M (div_pos one_pos hpos))
    have hx_le : x 1 ≤ M := le_csSup hS_bdd ⟨x, v, E, Q, f, w, hp, hw, rfl⟩
    obtain ⟨E', w', hp', _, hw'_bdd⟩ :=
      exists_bounded_overflow_of_isOverflowTrailProcess hE₀ hN_cont hM_N hN_bdd hp hw
    exact ⟨x, v, E', Q, f, w', hp', hw'_bdd, hr, hx_le⟩
  choose x_seq v_seq E_seq Q_seq f_seq w_seq h_seq using hex_seq
  have hx_tend : Tendsto (fun j ↦ x_seq j 1) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_sub_one_div_succ M) tendsto_const_nhds
      (fun j ↦ (h_seq j).2.2.1.le) (fun j ↦ (h_seq j).2.2.2)
  obtain ⟨ψ, xStar, vStar, EStar, QStar, fStar, wStar, hψ_mono, hStar, hwStar_bdd, hx_sub⟩ :=
    exists_subseq_bounded_overflow_tendsto hα hN_cont
      (fun j ↦ (h_seq j).1) (fun j ↦ (h_seq j).2.1)
  have hxStar_eq : xStar 1 = M :=
    tendsto_nhds_unique hx_sub (hx_tend.comp hψ_mono.tendsto_atTop)
  have hwStar_int : IntegrableOn wStar (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := W)).mono'
      (isOverflowTrailProcess_iff.mp hStar).2.1
      (hwStar_bdd.mono fun t ht ↦ by rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
  refine ⟨xStar, vStar, EStar, QStar, fStar, wStar, hStar, hwStar_int,
    fun x v E Q f w hp hw ↦ ?_⟩
  have hle_x : x 1 ≤ xStar 1 := hxStar_eq ▸ le_csSup hS_bdd ⟨x, v, E, Q, f, w, hp, hw, rfl⟩
  exact ⟨hle_x, by linarith [hp.final_x, hStar.final_x]⟩

/-- **Unconditional unit-initial-energy tank-overflow Filippov existence with `sin(α 0) = 0`.**
Whenever `0 ≤ κ`, `0 ≤ φ`, `α` is continuous on `ℝ` with `Real.sin (α 0) = 0`, and `N` is continuous
and nonnegative on `[0, 1]`, an optimal `IsOverflowTrailProcess` starting from `(0, 0, 1, 0)` exists
unconditionally. -/
theorem exists_max_distance_overflowTrailProcess_unit_init_of_sin_zero
    (ι β χ ω : ℝ) {κ φ : ℝ} {α N : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hφ : 0 ≤ φ) (hα : Continuous α) (hα0 : Real.sin (α 0) = 0)
    (hN_cont : ContinuousOn N (Icc 0 1)) (hN_nonneg : ∀ t ∈ Icc 0 1, 0 ≤ N t) :
    ∃ xStar vStar EStar QStar fStar wStar : ℝ → ℝ,
      IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 α N xStar vStar EStar QStar fStar wStar ∧
      IntegrableOn wStar (Icc 0 1) ∧
      ∀ x v E Q f w : ℝ → ℝ,
        IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 α N x v E Q f w →
        IntegrableOn w (Icc 0 1) →
        x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  have hov := exists_overflowTrailProcess_unit_init ι β 0 χ ω hκ hφ hN_cont hN_nonneg hα0
  have hw_int : IntegrableOn (fun t ↦ κ + φ * N t) (Icc 0 1) :=
    (continuousOn_const.add (continuousOn_const.mul hN_cont)).integrableOn_Icc
  exact exists_max_distance_overflowTrailProcess hα hN_cont ⟨zero_le_one, le_rfl⟩
    ⟨_, _, _, _, _, _, hov, hw_int⟩

/-- **Unit-initial-energy tank-overflow feasibility on arbitrary Lipschitz mountain routes.**
For any `K_α : ℝ≥0` with `LipschitzWith K_α α`, `0 ≤ κ`, `0 ≤ φ`, and continuous nonnegative `N` on
`[0, 1]` (without requiring `sin(α 0) = 0`), passive coasting `f = 0`, `Q = 0`, `E = 1`,
`w t = κ + φ * N t` along the unique Carathéodory solution of
`(x', v') = (v, -ι * v - β * sin(α x))` from `(0, 0)` satisfies `IsOverflowTrailProcess` with
`IntegrableOn w (Icc 0 1)`. -/
theorem skorokhodOverflow_exists_unit_init_of_lipschitz
    (ι β χ ω : ℝ) {κ φ : ℝ} {K_α : ℝ≥0} {α N : ℝ → ℝ}
    (hα_lip : LipschitzWith K_α α) (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hN_cont : ContinuousOn N (Icc 0 1)) (hN_nonneg : ∀ t ∈ Icc 0 1, 0 ≤ N t) :
    ∃ x v : ℝ → ℝ,
      IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 α N x v (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun t ↦ κ + φ * N t) ∧
      IntegrableOn (fun t ↦ κ + φ * N t) (Icc 0 1) := by
  let F_xv : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦ (p.2, -ι * p.2 - β * Real.sin (α p.1))
  set k_lip : ℝ := 1 + |ι| + |β| * (K_α : ℝ)
  have hk_nn : 0 ≤ k_lip := by positivity
  have hF_lip : ODE.IsCaratheodoryLipschitzOn F_xv 0 1 (fun _ ↦ k_lip) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hk_nn, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun t p q ↦ ?_⟩
    have h1 : |p.1 - q.1| ≤ ‖p - q‖ := by
      simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p - q)
    have h2 : |p.2 - q.2| ≤ ‖p - q‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
    have hsin : |Real.sin (α p.1) - Real.sin (α q.1)| ≤ (K_α : ℝ) * ‖p - q‖ := by
      have hα_pq : |α p.1 - α q.1| ≤ (K_α : ℝ) * |p.1 - q.1| := by
        simpa only [Real.dist_eq] using hα_lip.dist_le_mul p.1 q.1
      exact (Real.abs_sin_sub_sin_le (α p.1) (α q.1)).trans
        (hα_pq.trans (mul_le_mul_of_nonneg_left h1 K_α.coe_nonneg))
    have h1_le_k : 1 ≤ k_lip := by
      dsimp only [k_lip]; linarith [abs_nonneg ι, mul_nonneg (abs_nonneg β) K_α.coe_nonneg]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change |p.2 - q.2| ≤ k_lip * ‖p - q‖
      nlinarith [h2, h1_le_k, norm_nonneg (p - q)]
    · change |(-ι * p.2 - β * Real.sin (α p.1)) - (-ι * q.2 - β * Real.sin (α q.1))| ≤
        k_lip * ‖p - q‖
      rw [show (-ι * p.2 - β * Real.sin (α p.1)) - (-ι * q.2 - β * Real.sin (α q.1)) =
        (-ι * (p.2 - q.2)) - (β * (Real.sin (α p.1) - Real.sin (α q.1))) by ring]
      calc |(-ι * (p.2 - q.2)) - (β * (Real.sin (α p.1) - Real.sin (α q.1)))|
        _ ≤ |ι| * |p.2 - q.2| + |β| * |Real.sin (α p.1) - Real.sin (α q.1)| := by
            simpa only [abs_mul, abs_neg] using
              abs_sub (-ι * (p.2 - q.2)) (β * (Real.sin (α p.1) - Real.sin (α q.1)))
        _ ≤ |ι| * ‖p - q‖ + |β| * ((K_α : ℝ) * ‖p - q‖) := by gcongr
        _ ≤ k_lip * ‖p - q‖ := by dsimp only [k_lip]; nlinarith [norm_nonneg (p - q)]
  let sol : ℝ → ℝ × ℝ := hF_lip.forwardSol (0, 0)
  have hsol_cont : ContinuousOn sol (Icc 0 1) := hF_lip.continuousOn_forwardSol (0, 0)
  have hF_comp_int : IntegrableOn (fun s ↦ F_xv s (sol s)) (Icc 0 1) :=
    hF_lip.integrableOn_comp hsol_cont
  let x : ℝ → ℝ := fun t ↦ (sol t).1
  let v : ℝ → ℝ := fun t ↦ (sol t).2
  have hw_cont : ContinuousOn (fun t ↦ κ + φ * N t) (Icc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul hN_cont)
  refine ⟨x, v, ?_, hw_cont.integrableOn_Icc⟩
  rw [isOverflowTrailProcess_iff]
  refine ⟨aestronglyMeasurable_const, hw_cont.aestronglyMeasurable measurableSet_Icc,
    Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht ↦ add_nonneg hκ (mul_nonneg hφ (hN_nonneg t ht))),
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    continuous_fst.comp_continuousOn hsol_cont,
    continuous_snd.comp_continuousOn hsol_cont,
    continuousOn_const, continuousOn_const, fun t ht ↦ ?_⟩
  have h_ii : IntervalIntegrable (fun s ↦ F_xv s (sol s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hF_comp_int.mono_set (Icc_subset_Icc_right ht.2))
  have hsol_eq : sol t = (0, 0) + ∫ s in (0 : ℝ)..t, F_xv s (sol s) :=
    hF_lip.forwardSol_eq_add_intervalIntegral (0, 0) t ht
  have hfst_comm : (∫ s in (0 : ℝ)..t, F_xv s (sol s)).1 =
      ∫ s in (0 : ℝ)..t, (F_xv s (sol s)).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm h_ii).symm
  have hsnd_comm : (∫ s in (0 : ℝ)..t, F_xv s (sol s)).2 =
      ∫ s in (0 : ℝ)..t, (F_xv s (sol s)).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm h_ii).symm
  have hx_eq : x t = 0 + ∫ s in (0 : ℝ)..t, v s := by
    have h1 := congrArg Prod.fst hsol_eq
    rw [Prod.fst_add, hfst_comm] at h1
    exact h1
  have hv_eq : v t = 0 + ∫ s in (0 : ℝ)..t, nondimVelocityRHS ι β 0 (α (x s)) 0 (v s) := by
    have h2 := congrArg Prod.snd hsol_eq
    rw [Prod.snd_add, hsnd_comm] at h2
    change (sol t).2 = 0 + _; rw [h2]; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [x, v, F_xv, nondimVelocityRHS_apply]; ring
  have hE_eq : (1 : ℝ) = 1 + ∫ s in (0 : ℝ)..t,
      (nondimEnergyRHS κ χ φ ω 0 (v s) (N s) 0 - (κ + φ * N s)) := by
    have hzero : ∀ s : ℝ, nondimEnergyRHS κ χ φ ω 0 (v s) (N s) 0 - (κ + φ * N s) = 0 := fun s ↦ by
      rw [nondimEnergyRHS_apply]; ring
    simp only [hzero, intervalIntegral.integral_zero, add_zero]
  exact ⟨hx_eq, hv_eq, hE_eq, by simp⟩

/-- **Unconditional unit-initial-energy tank-overflow Filippov existence on Lipschitz routes.**
For any `K_α : ℝ≥0` with `LipschitzWith K_α α`, `0 ≤ κ`, `0 ≤ φ`, and continuous nonnegative `N` on
`[0, 1]` (requiring neither `sin(α 0) = 0` nor any external nonemptiness hypothesis), an optimal
`IsOverflowTrailProcess` starting from `(0, 0, 1, 0)` exists unconditionally. -/
theorem exists_max_distance_overflowTrailProcess_unit_init
    (ι β χ ω : ℝ) {κ φ : ℝ} {K_α : ℝ≥0} {α N : ℝ → ℝ}
    (hα_lip : LipschitzWith K_α α) (hκ : 0 ≤ κ) (hφ : 0 ≤ φ)
    (hN_cont : ContinuousOn N (Icc 0 1)) (hN_nonneg : ∀ t ∈ Icc 0 1, 0 ≤ N t) :
    ∃ xStar vStar EStar QStar fStar wStar : ℝ → ℝ,
      IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 α N xStar vStar EStar QStar fStar wStar ∧
      IntegrableOn wStar (Icc 0 1) ∧
      ∀ x v E Q f w : ℝ → ℝ,
        IsOverflowTrailProcess ι β 0 κ χ φ ω 0 0 1 0 α N x v E Q f w →
        IntegrableOn w (Icc 0 1) →
        x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  obtain ⟨x, v, hov, hw_int⟩ :=
    skorokhodOverflow_exists_unit_init_of_lipschitz ι β χ ω hα_lip hκ hφ hN_cont hN_nonneg
  exact exists_max_distance_overflowTrailProcess hα_lip.continuous hN_cont ⟨zero_le_one, le_rfl⟩
    ⟨x, v, _, _, _, _, hov, hw_int⟩

/-! ### 4. `[Nontrivial]` non-vacuity and compactness-sharpness witnesses -/

/-- `[Nontrivial]` positive witness with strictly positive physiological parameters
`0 < ι, β, κ, χ, φ, ω` and logistic carbohydrate oxidation `nutritionRate 1 1 (1 / 2)` for which an
optimal `IsCaratheodoryTrailProcess` exists and achieves strictly positive optimal distance
`0 < xStar 1`. -/
theorem witness_filippov_optimal_caratheodory_pos :
    ∃ ι β κ χ φ ω : ℝ, 0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 < ω ∧
      ∃ xStar vStar EStar QStar fStar : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0)
          (nutritionRate 1 1 (1 / 2)) xStar vStar EStar QStar fStar ∧
        0 < xStar 1 ∧
        ∀ x v E Q f : ℝ → ℝ,
          IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 0 (1 / 2) 0 (fun _ ↦ 0)
            (nutritionRate 1 1 (1 / 2)) x v E Q f →
          x 1 ≤ xStar 1 ∧ (∫ s in (0 : ℝ)..1, v s) ≤ ∫ s in (0 : ℝ)..1, vStar s := by
  refine ⟨1, 1, 1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hN_cont : ContinuousOn (nutritionRate 1 1 (1 / 2)) (Icc 0 1) := fun t ht ↦
    (hasDerivAt_nutritionRate_of_mem_Ici zero_le_one zero_lt_one (by norm_num) ht.1)
      |>.continuousAt.continuousWithinAt
  have hN_box : ∀ t ∈ Icc (0 : ℝ) 1, nutritionRate 1 1 (1 / 2) t ∈ Icc 0 1 := fun t ht ↦ by
    have hmem := nutritionRate_mem_Ico zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ht.1
    exact ⟨by linarith [hmem.1], hmem.2.le⟩
  exact exists_max_distance_caratheodoryTrailProcess_active_half 1 zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hN_cont hN_box
    (by norm_num) (by norm_num)

/-- **Compactness-sharpness counterexample for Filippov's theorem.**
When the compact control interval `Icc 0 1` is replaced by the non-compact open interval `Ioo 0 1`
for the drag-free flat Keller velocity equation `v' = f - v`, `v(0) = 0` (`ι = 1`), no measurable
control `fStar` valued in `Ioo 0 1` on `[0, 1]` maximizes the distance `∫ t in 0..1, v t`. -/
theorem witness_filippov_open_control_no_maximizer :
    ¬ ∃ vStar fStar : ℝ → ℝ,
      AEStronglyMeasurable fStar (volume.restrict (Icc 0 1)) ∧
      (∀ t ∈ Icc 0 1, fStar t ∈ Ioo 0 1) ∧
      ContinuousOn vStar (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1,
        vStar t = ∫ s in (0 : ℝ)..t, nondimVelocityRHS 1 0 0 0 (fStar s) (vStar s)) ∧
      ∀ v f : ℝ → ℝ,
        AEStronglyMeasurable f (volume.restrict (Icc 0 1)) →
        (∀ t ∈ Icc 0 1, f t ∈ Ioo 0 1) →
        ContinuousOn v (Icc 0 1) →
        (∀ t ∈ Icc 0 1, v t = ∫ s in (0 : ℝ)..t, nondimVelocityRHS 1 0 0 0 (f s) (v s)) →
        (∫ t in (0 : ℝ)..1, v t) ≤ ∫ t in (0 : ℝ)..1, vStar t := by
  rintro ⟨v, f, hf_meas, hf_open, hv_cont, hv_eq, hmax⟩
  have hf_int : IntegrableOn f (Icc 0 1) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).mono' hf_meas
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hf_open t ht).1]; exact (hf_open t ht).2.le)
  have hv_int : IntegrableOn v (Icc 0 1) := hv_cont.integrableOn_Icc
  have hv0 : v 0 = 0 := by
    simpa only [intervalIntegral.integral_same] using hv_eq 0 ⟨le_rfl, zero_le_one⟩
  have hv_eq_sub : ∀ t ∈ Icc (0 : ℝ) 1, v t = v 0 + ∫ s in (0 : ℝ)..t, (f s - v s) := by
    intro t ht; rw [hv0, zero_add, hv_eq t ht]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [nondimVelocityRHS_apply]; ring
  obtain ⟨hv_ac, hv_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one (hf_int.sub hv_int)).mpr hv_eq_sub
  let vCeil : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hvCeil_cont : Continuous vCeil :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hexp_ac : AbsolutelyContinuousOnInterval Real.exp 0 1 :=
    (Real.contDiff_exp.contDiffOn (s := uIcc 0 1)).absolutelyContinuousOnInterval
  have h1_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 1 :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  let gap : ℝ → ℝ := fun t ↦ (Real.exp t - 1) - Real.exp t * v t
  have hgap_ac : AbsolutelyContinuousOnInterval gap 0 1 :=
    (hexp_ac.sub h1_ac).sub (hexp_ac.mul hv_ac)
  have hgap_rhs_int : IntegrableOn (fun s ↦ Real.exp s * (1 - f s)) (Icc 0 1) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Real.exp 1)).mono'
      ((Real.continuous_exp.continuousOn.aestronglyMeasurable measurableSet_Icc).mul
        (aestronglyMeasurable_const.sub hf_meas)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hfs := hf_open s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s), abs_of_pos (sub_pos.mpr hfs.2)]
    calc Real.exp s * (1 - f s) ≤ Real.exp 1 * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr hs.2) (by linarith [hfs.1])
            (by linarith [hfs.2]) (Real.exp_pos 1).le
      _ = Real.exp 1 := mul_one _
  have hgap_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      HasDerivAt gap (Real.exp t * (1 - f t)) t := by
    filter_upwards [hv_deriv] with t hvt
    refine (((Real.hasDerivAt_exp t).sub_const 1).sub ((Real.hasDerivAt_exp t).mul hvt)).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring)
  have hgap_eq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hgap_rhs_int).mp ⟨hgap_ac, hgap_deriv⟩
  have hgap0 : gap 0 = 0 := by simp [gap, hv0]
  have hv_lt_ceil : ∀ t ∈ Ioo (0 : ℝ) 1, v t < vCeil t := fun t ht ↦ by
    have hg_ii : IntervalIntegrable (fun s ↦ Real.exp s * (1 - f s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
        (hgap_rhs_int.mono_set (Icc_subset_Icc_right ht.2.le))
    have hgap_pos : 0 < gap t := by
      rw [hgap_eq t (Ioo_subset_Icc_self ht), hgap0, zero_add]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on hg_ii
        (fun s hs ↦ mul_pos (Real.exp_pos s)
          (sub_pos.mpr (hf_open s ⟨hs.1.le, (hs.2.trans ht.2).le⟩).2)) ht.1
    have hfac : gap t = Real.exp t * (vCeil t - v t) := by
      dsimp only [gap, vCeil]
      have hexp_inv : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    rw [hfac] at hgap_pos
    exact sub_pos.mp (pos_of_mul_pos_right hgap_pos (Real.exp_pos t).le)
  let f₁ : ℝ → ℝ := fun t ↦ (f t + 1) / 2
  let v₁ : ℝ → ℝ := fun t ↦ (v t + vCeil t) / 2
  have hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (Icc 0 1)) := by
    rw [show f₁ = fun t ↦ (1 / 2 : ℝ) * (f t + 1) by ext t; dsimp only [f₁]; ring]
    exact (hf_meas.add_const 1).const_mul (1 / 2)
  have hf₁_open : ∀ t ∈ Icc (0 : ℝ) 1, f₁ t ∈ Ioo 0 1 := fun t ht ↦
    ⟨by dsimp only [f₁]; linarith [(hf_open t ht).1],
      by dsimp only [f₁]; linarith [(hf_open t ht).2]⟩
  have hv₁_cont : ContinuousOn v₁ (Icc 0 1) :=
    (hv_cont.add hvCeil_cont.continuousOn).div_const 2
  have hv₁_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      v₁ t = ∫ s in (0 : ℝ)..t, nondimVelocityRHS 1 0 0 0 (f₁ s) (v₁ s) := fun t ht ↦ by
    have hfv_ii : IntervalIntegrable (fun s ↦ f s - v s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hf_int.sub hv_int).mono_set (Icc_subset_Icc_right ht.2))
    have hexp_ii : IntervalIntegrable (fun s ↦ Real.exp (-s)) volume 0 t :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t
    have hvCeil_int_eq : ∫ s in (0 : ℝ)..t, Real.exp (-s) = vCeil t := by
      have hd : ∀ s : ℝ, HasDerivAt vCeil (Real.exp (-s)) s := fun s ↦
        ((hasDerivAt_const s 1).sub (hasDerivAt_neg s).exp).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hexp_ii]; simp [vCeil]
    have hrew : (fun s ↦ nondimVelocityRHS 1 0 0 0 (f₁ s) (v₁ s)) =
        fun s ↦ (1 / 2 : ℝ) * (f s - v s) + (1 / 2 : ℝ) * Real.exp (-s) := by
      ext s; dsimp only [f₁, v₁, vCeil]; rw [nondimVelocityRHS_apply]; ring
    rw [hrew, intervalIntegral.integral_add (hfv_ii.const_mul _) (hexp_ii.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hvCeil_int_eq]
    have hv_t := hv_eq_sub t ht
    rw [hv0, zero_add] at hv_t
    rw [← hv_t]; dsimp only [v₁]; ring
  have hle_max := hmax v₁ f₁ hf₁_meas hf₁_open hv₁_cont hv₁_eq
  have hv_ii : IntervalIntegrable v volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hv_int
  have hvCeil_ii : IntervalIntegrable vCeil volume 0 1 := hvCeil_cont.intervalIntegrable 0 1
  have hdiff_pos : 0 < ∫ t in (0 : ℝ)..1, (vCeil t - v t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hvCeil_ii.sub hv_ii)
      (fun t ht ↦ sub_pos.mpr (hv_lt_ceil t ht)) zero_lt_one
  rw [intervalIntegral.integral_sub hvCeil_ii hv_ii] at hdiff_pos
  have hv₁_int_eq : (∫ t in (0 : ℝ)..1, v₁ t) =
      ((∫ t in (0 : ℝ)..1, v t) + ∫ t in (0 : ℝ)..1, vCeil t) / 2 := by
    rw [show v₁ = fun t ↦ (1 / 2 : ℝ) * (v t + vCeil t) by ext t; dsimp only [v₁]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hv_ii hvCeil_ii]
    ring
  linarith

/-- **Sharpness of `IntegrableOn w (Icc 0 1)` in
`exists_bounded_overflow_of_isOverflowTrailProcess`.**
With strictly positive parameters `(ι, β, κ, χ, φ, ω) = (1, 1, 1, 4, 1, 1)`, the non-integrable
rate `w s = s⁻¹` satisfies `IsOverflowTrailProcess` along
`(x t, v t, E t, Q t, f t) = (t, 1, 1, t, 1)` because Mathlib's totalized Bochner integral evaluates
non-integrable integrals on `(0, t]` to `0`, yet no `(EStar, wStar)` with
`IntegrableOn wStar (Icc 0 1)` satisfies `IsOverflowTrailProcess` for the same `(x, v, Q, f)`. -/
theorem witness_filippov_overflow_nonintegrable_no_bound :
    IsOverflowTrailProcess 1 1 0 1 4 1 1 0 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun t ↦ t) (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t) (fun _ ↦ 1) (fun s ↦ s⁻¹) ∧
      ¬ ∃ EStar wStar : ℝ → ℝ,
        IsOverflowTrailProcess 1 1 0 1 4 1 1 0 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
          (fun t ↦ t) (fun _ ↦ 1) EStar (fun t ↦ t) (fun _ ↦ 1) wStar ∧
        IntegrableOn wStar (Icc 0 1) := by
  refine ⟨?_, ?_⟩
  · rw [isOverflowTrailProcess_iff]
    refine ⟨aestronglyMeasurable_const, measurable_inv.aestronglyMeasurable,
      Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      ae_restrict_of_forall_mem measurableSet_Icc (fun s hs ↦ inv_nonneg.mpr hs.1),
      fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
      continuousOn_id, continuousOn_const, continuousOn_const, continuousOn_id, fun t ht ↦ ?_⟩
    refine ⟨by simp, by simp [nondimVelocityRHS_apply], ?_, by simp⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · have hnot_inv : ¬ IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 0 t := by
        rw [intervalIntegrable_inv_iff]; push Not; exact ⟨ht_pos.ne, left_mem_uIcc⟩
      have hpoly_ii : IntervalIntegrable
          (fun s : ℝ ↦ nondimEnergyRHS 1 4 1 1 1 1 0 s) volume 0 t := by
        rw [show (fun s : ℝ ↦ nondimEnergyRHS 1 4 1 1 1 1 0 s) = fun s ↦ -3 - s by
          ext s; rw [nondimEnergyRHS_apply]; ring]
        exact (continuous_const.sub continuous_id).intervalIntegrable 0 t
      have hnot_diff : ¬ IntervalIntegrable
          (fun s : ℝ ↦ nondimEnergyRHS 1 4 1 1 1 1 0 s - s⁻¹) volume 0 t := fun hdiff ↦
        hnot_inv ((hpoly_ii.sub hdiff).congr fun s _ ↦ by ring)
      rw [intervalIntegral.integral_undef hnot_diff, add_zero]
  · rintro ⟨EStar, wStar, hStar, hw_int⟩
    rw [isOverflowTrailProcess_iff] at hStar
    rcases hStar with ⟨_, _, _, hw_nn, hE_box, _, _, _, _, hint⟩
    have hE1_mem := hE_box 1 ⟨zero_le_one, le_rfl⟩
    have hE1_eq := (hint 1 ⟨zero_le_one, le_rfl⟩).2.2.1
    have hg_ii : IntervalIntegrable (fun s : ℝ ↦ nondimEnergyRHS 1 4 1 1 1 1 0 s) volume 0 1 := by
      rw [show (fun s : ℝ ↦ nondimEnergyRHS 1 4 1 1 1 1 0 s) = fun s ↦ -3 - s by
        ext s; rw [nondimEnergyRHS_apply]; ring]
      exact (continuous_const.sub continuous_id).intervalIntegrable 0 1
    have hw_ii : IntervalIntegrable wStar volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hw_int
    have hle_ae : (fun s : ℝ ↦ nondimEnergyRHS 1 4 1 1 1 1 0 s - wStar s)
        ≤ᵐ[volume.restrict (Icc 0 1)] fun _ : ℝ ↦ (-3 : ℝ) := by
      filter_upwards [hw_nn, ae_restrict_mem measurableSet_Icc] with s hws hs
      rw [nondimEnergyRHS_apply]; linarith [hs.1]
    have hint_le := intervalIntegral.integral_mono_ae_restrict zero_le_one
      (hg_ii.sub hw_ii) intervalIntegrable_const hle_ae
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    linarith [hE1_mem.1, hE1_eq]

end Papers.arxiv_2401_02919
