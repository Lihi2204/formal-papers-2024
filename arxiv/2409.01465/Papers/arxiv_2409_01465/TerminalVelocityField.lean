module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho,
   "Terminal Soft Landing Guidance Law Using Analytic Gravity Turn Trajectory", arXiv:2409.01465
   (v1), https://arxiv.org/abs/2409.01465, DOI: https://doi.org/10.2514/1.G007903. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01465.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Terminal Gravity-Turn Velocity Vector Field

Existence, uniqueness, Newton root-finding structure, line-of-sight comparison, parameter
monotonicity, and time-to-go identities for the terminal gravity-turn velocity vector field
under standard Lean axioms.

## Main declarations

- Case 1 (`x_go > 0`, `β > 1`, `g > 0`): `gtDenom_pos`, `hasDerivAt_gtAngleFn`,
  `gtAngleDeriv_pos`, `strictMonoOn_gtAngleFn`, `tendsto_gtAngleFn_atTop`,
  `tendsto_gtAngleFn_atBot`, `existsUnique_gtAngleFn_eq_zero`, `gtSolutionAngle`,
  `gtSolutionSpeed`, `existsUnique_gtResiduals_eq_zero`, `gtNewtonInit`, `gtNewtonStep`.
- Case 2 (`x_go = 0`): `gtFxRes_vertical`, `gtFzRes_vertical`,
  `existsUnique_gtResiduals_vertical`, `gtFzRes_neg_pi_div_two_ne_zero_of_pos`.
- Section 3.2 properties and errata witnesses: `tan_gtSolutionAngle_sub_slope`,
  `slope_lt_tan_gtSolutionAngle`, `gtNewtonInit_lt_gtSolutionAngle`,
  `counterexample_fpa_los_comp_numerator`, `gtSolutionAngle_strictAntiOn_beta`,
  `counterexample_gtSolutionSpeed_not_mono_beta`, `gtSolutionSpeed_strictMonoOn_beta_steep`,
  `gtTimeToGo_eq_gtFinalTime_sub`.

## Source correspondence

`main.tex` (`arXiv:2409.01465v1`), Section 3
(`\eqref{eqn_13}`–`\eqref{t_go_eq}`):
- Case 1 existence, uniqueness, and Newton iteration: `\eqref{h_eqn}`–`\eqref{v_sol}`.
- Case 2 vertical landing solution: `\eqref{1d_sol}`.
- Line-of-sight comparison, `β`-sensitivity, and `t_go`: `\eqref{fpa_los_comp}`–`\eqref{t_go_eq}`.

## Formalization Notes

See `README.md#formalization-notes` for two compiled discrepancies in `arXiv:2409.01465v1`:
1. The numerator of `\eqref{fpa_los_comp}` (L265) is printed as
   `4\beta^2 + 3(\beta - s_{\gamma^*})^2` instead of `3(\beta - s_{\gamma^*})^2 + \beta^2 - 1`.
2. The monotonicity claim (L270) that larger `\beta` makes `v^*` larger fails in general
   (even for `z_{\mathrm{go}} < 0`); `v^*` is strictly increasing in `\beta` under the steepness
   condition `\gamma^* \le -\pi / 4`.
-/

public section

namespace Papers.arxiv_2409_01465

open Filter Topology

/-! ### 1. Section 3.1 Case 1: Existence and Uniqueness for `x_go > 0` -/

section CaseOne

/-- Positivity of `(2 * β - sin γ) * cos γ` for `β > 1` and `γ ∈ (-π / 2, π / 2)`. -/
theorem gtDenom_pos {β γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < (2 * β - Real.sin γ) * Real.cos γ :=
  mul_pos (by linarith [Real.sin_le_one γ]) (Real.cos_pos_of_mem_Ioo hγ)

private lemma gtAngleDenom_pos {β γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 2 * β * Real.cos γ - Real.sin γ * Real.cos γ := by
  linarith [gtDenom_pos hβ hγ]

/-- Derivative of the single-variable flight-path-angle root function `h(γ)`. -/
theorem hasDerivAt_gtAngleFn {β xGo zGo γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (gtAngleFn β xGo zGo) (gtAngleDeriv β γ) γ := by
  have hDpos := (gtAngleDenom_pos hβ hγ).ne'
  have hN : HasDerivAt (fun t ↦ 2 * β * Real.sin t - Real.sin t ^ 2 - 1)
      (2 * β * Real.cos γ - 2 * Real.sin γ * Real.cos γ) γ := by
    have hs := Real.hasDerivAt_sin γ
    have h1 := ((hs.const_mul (2 * β)).sub (hs.mul hs)).sub_const 1
    have heq : (fun t ↦ 2 * β * Real.sin t - Real.sin t * Real.sin t - 1) =
        fun t ↦ 2 * β * Real.sin t - Real.sin t ^ 2 - 1 := by funext t; ring
    rw [← heq]; convert h1 using 1; ring
  have hD : HasDerivAt (fun t ↦ 2 * β * Real.cos t - Real.sin t * Real.cos t)
      (2 * β * (-Real.sin γ) - (Real.cos γ * Real.cos γ + Real.sin γ * (-Real.sin γ))) γ :=
    ((Real.hasDerivAt_cos γ).const_mul (2 * β)).sub
      ((Real.hasDerivAt_sin γ).mul (Real.hasDerivAt_cos γ))
  have hq := (hN.div hD hDpos).sub_const (gtKappa β xGo zGo)
  rw [gtAngleFn_def, gtAngleDeriv_apply]
  convert hq using 1; congr 1; ring_nf; rw [Real.cos_sq']; ring

/-- Strict positivity of `gtAngleDeriv β γ` on `(-π / 2, π / 2)` for `β > 1`. -/
theorem gtAngleDeriv_pos {β γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < gtAngleDeriv β γ := by
  rw [gtAngleDeriv_apply]
  have hsq : 0 ≤ 3 * (β - Real.sin γ) ^ 2 := by positivity
  exact div_pos (by nlinarith) (sq_pos_of_ne_zero (gtAngleDenom_pos hβ hγ).ne')

/-- Nonvanishing of `gtAngleDeriv β γ` on `(-π / 2, π / 2)` for `β > 1`. -/
theorem gtAngleDeriv_ne_zero {β γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gtAngleDeriv β γ ≠ 0 :=
  (gtAngleDeriv_pos hβ hγ).ne'

/-- Strict monotonicity of `gtAngleFn β xGo zGo` on `(-π / 2, π / 2)` for `β > 1`. -/
theorem strictMonoOn_gtAngleFn {β : ℝ} (hβ : 1 < β) (xGo zGo : ℝ) :
    StrictMonoOn (gtAngleFn β xGo zGo) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun γ hγ ↦ (hasDerivAt_gtAngleFn hβ hγ).continuousAt.continuousWithinAt
  · intro γ hγ; rw [interior_Ioo] at hγ
    rw [(hasDerivAt_gtAngleFn hβ hγ).deriv]; exact gtAngleDeriv_pos hβ hγ

private lemma tendsto_gtDenom_nhdsGT_right {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun γ ↦ 2 * β * Real.cos γ - Real.sin γ * Real.cos γ)
      (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
  have hc : Continuous (fun γ ↦ 2 * β * Real.cos γ - Real.sin γ * Real.cos γ) := by fun_prop
  have h0 : Tendsto (fun γ ↦ 2 * β * Real.cos γ - Real.sin γ * Real.cos γ)
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    rw [Real.cos_pi_div_two]; ring
  have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) := Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [Real.pi_pos]))) self_mem_nhdsWithin
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
    (by filter_upwards [hmem] with γ hγ; exact gtAngleDenom_pos hβ hγ)

private lemma tendsto_gtDenom_nhdsGT_left {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun γ ↦ 2 * β * Real.cos γ - Real.sin γ * Real.cos γ)
      (𝓝[>] (-(Real.pi / 2))) (𝓝[>] 0) := by
  have hc : Continuous (fun γ ↦ 2 * β * Real.cos γ - Real.sin γ * Real.cos γ) := by fun_prop
  have h0 : Tendsto (fun γ ↦ 2 * β * Real.cos γ - Real.sin γ * Real.cos γ)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 0) := by
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    rw [Real.cos_neg, Real.cos_pi_div_two]; ring
  have hmem : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝[>] (-(Real.pi / 2)) :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [Real.pi_pos])))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
    (by filter_upwards [hmem] with γ hγ; exact gtAngleDenom_pos hβ hγ)

/-- Right-endpoint blow-up `gtAngleFn β xGo zGo γ → +∞` as `γ → (π / 2)⁻`. -/
theorem tendsto_gtAngleFn_atTop {β : ℝ} (hβ : 1 < β) (xGo zGo : ℝ) :
    Tendsto (gtAngleFn β xGo zGo) (𝓝[<] (Real.pi / 2)) atTop := by
  have hc : Continuous (fun γ ↦ 2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) := by fun_prop
  have hnum : Tendsto (fun γ ↦ 2 * β * Real.sin γ - Real.sin γ ^ 2 - 1)
      (𝓝[<] (Real.pi / 2)) (𝓝 (2 * β - 2)) := by
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    rw [Real.sin_pi_div_two]; ring
  have hquot : Tendsto (fun γ ↦ (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) /
      (2 * β * Real.cos γ - Real.sin γ * Real.cos γ)) (𝓝[<] (Real.pi / 2)) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop (by linarith) hnum
      (tendsto_inv_nhdsGT_zero.comp (tendsto_gtDenom_nhdsGT_right hβ))
  simpa [gtAngleFn_def, sub_eq_add_neg] using hquot.atTop_add tendsto_const_nhds

/-- Left-endpoint blow-down `gtAngleFn β xGo zGo γ → -∞` as `γ → (-π / 2)⁺`. -/
theorem tendsto_gtAngleFn_atBot {β : ℝ} (hβ : 1 < β) (xGo zGo : ℝ) :
    Tendsto (gtAngleFn β xGo zGo) (𝓝[>] (-(Real.pi / 2))) atBot := by
  have hc : Continuous (fun γ ↦ 2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) := by fun_prop
  have hnum : Tendsto (fun γ ↦ 2 * β * Real.sin γ - Real.sin γ ^ 2 - 1)
      (𝓝[>] (-(Real.pi / 2))) (𝓝 (-2 * β - 2)) := by
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    rw [Real.sin_neg, Real.sin_pi_div_two]; ring
  have hquot : Tendsto (fun γ ↦ (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) /
      (2 * β * Real.cos γ - Real.sin γ * Real.cos γ)) (𝓝[>] (-(Real.pi / 2))) atBot := by
    simpa [div_eq_mul_inv] using Tendsto.neg_mul_atTop (by linarith : -2 * β - 2 < 0) hnum
      (tendsto_inv_nhdsGT_zero.comp (tendsto_gtDenom_nhdsGT_left hβ))
  simpa [gtAngleFn_def, sub_eq_add_neg] using hquot.atBot_add tendsto_const_nhds

/-- Existence and uniqueness of a root `γ* ∈ (-π / 2, π / 2)` for `gtAngleFn β xGo zGo`. -/
theorem existsUnique_gtAngleFn_eq_zero {β : ℝ} (hβ : 1 < β) (xGo zGo : ℝ) :
    ∃! γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), gtAngleFn β xGo zGo γ = 0 := by
  have haIoo : ∀ᶠ γ in 𝓝[>] (-(Real.pi / 2)), γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [Real.pi_pos])))
  obtain ⟨a, haMem, haNeg⟩ :=
    (haIoo.and ((tendsto_gtAngleFn_atBot hβ xGo zGo).eventually (eventually_lt_atBot 0))).exists
  have hbIoo : ∀ᶠ γ in 𝓝[<] (Real.pi / 2), γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith [Real.pi_pos]))) self_mem_nhdsWithin
  obtain ⟨b, hbMem, hbPos⟩ :=
    (hbIoo.and ((tendsto_gtAngleFn_atTop hβ xGo zGo).eventually (eventually_gt_atTop 0))).exists
  have hMono := strictMonoOn_gtAngleFn hβ xGo zGo
  have hab : a ≤ b := by by_contra hba; linarith [hMono hbMem haMem (lt_of_not_ge hba)]
  have hSub : Set.Icc a b ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun γ hγ ↦
    ⟨lt_of_lt_of_le haMem.1 hγ.1, lt_of_le_of_lt hγ.2 hbMem.2⟩
  have hCont : ContinuousOn (gtAngleFn β xGo zGo) (Set.Icc a b) := fun γ hγ ↦
    (hasDerivAt_gtAngleFn hβ (hSub hγ)).continuousAt.continuousWithinAt
  obtain ⟨γ, hγIcc, hγZero⟩ := intermediate_value_Icc hab hCont ⟨haNeg.le, hbPos.le⟩
  exact ⟨γ, ⟨hSub hγIcc, hγZero⟩, fun γ' ⟨hγ'Mem, hγ'Zero⟩ ↦
    hMono.injOn hγ'Mem (hSub hγIcc) (hγ'Zero.trans hγZero.symm)⟩

/-- Unique flight-path angle `γ* ∈ (-π / 2, π / 2)` solving `h(γ*) = 0` for `β > 1`
and `x_{\mathrm{go}} > 0`. -/
noncomputable def gtSolutionAngle (β xGo zGo : ℝ) : ℝ :=
  if h : 1 < β ∧ 0 < xGo then (existsUnique_gtAngleFn_eq_zero h.1 xGo zGo).exists.choose else 0

/-- Membership `gtSolutionAngle β xGo zGo ∈ (-π / 2, π / 2)` for `1 < β` and `0 < xGo`. -/
theorem gtSolutionAngle_mem {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    gtSolutionAngle β xGo zGo ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h : 1 < β ∧ 0 < xGo := ⟨hβ, hx⟩; rw [gtSolutionAngle]; split_ifs
  exact (existsUnique_gtAngleFn_eq_zero h.1 xGo zGo).exists.choose_spec.1

/-- Root property `gtAngleFn β xGo zGo (gtSolutionAngle β xGo zGo) = 0`. -/
theorem gtAngleFn_gtSolutionAngle {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    gtAngleFn β xGo zGo (gtSolutionAngle β xGo zGo) = 0 := by
  have h : 1 < β ∧ 0 < xGo := ⟨hβ, hx⟩; rw [gtSolutionAngle]; split_ifs
  exact (existsUnique_gtAngleFn_eq_zero h.1 xGo zGo).exists.choose_spec.2

/-- Specification package for `gtSolutionAngle`. -/
theorem gtSolutionAngle_spec {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    gtSolutionAngle β xGo zGo ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      gtAngleFn β xGo zGo (gtSolutionAngle β xGo zGo) = 0 :=
  ⟨gtSolutionAngle_mem hβ hx, gtAngleFn_gtSolutionAngle hβ hx⟩

/-- Uniqueness characterization of `gtSolutionAngle` inside `(-π / 2, π / 2)`. -/
theorem gtSolutionAngle_eq_iff {β xGo zGo γ : ℝ} (hβ : 1 < β) (hx : 0 < xGo)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gtSolutionAngle β xGo zGo = γ ↔ gtAngleFn β xGo zGo γ = 0 :=
  ⟨fun h ↦ h ▸ gtAngleFn_gtSolutionAngle hβ hx, fun hzero ↦
    (strictMonoOn_gtAngleFn hβ xGo zGo).injOn (gtSolutionAngle_mem hβ hx) hγ
      ((gtAngleFn_gtSolutionAngle hβ hx).trans hzero.symm)⟩

/-- Reference terminal speed `v*` determined by `gtSolutionAngle`. -/
noncomputable def gtSolutionSpeed (β g xGo zGo : ℝ) : ℝ :=
  gtSpeedFromAngle β g xGo (gtSolutionAngle β xGo zGo)

/-- Definitional rewrite for `gtSolutionSpeed`. -/
theorem gtSolutionSpeed_def (β g xGo zGo : ℝ) :
    gtSolutionSpeed β g xGo zGo = gtSpeedFromAngle β g xGo (gtSolutionAngle β xGo zGo) := by rfl

/-- Positivity of `gtSolutionSpeed` for `1 < β`, `0 < g`, and `0 < xGo`. -/
theorem gtSolutionSpeed_pos {β g xGo zGo : ℝ} (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo) :
    0 < gtSolutionSpeed β g xGo zGo := by
  rw [gtSolutionSpeed_def, gtSpeedFromAngle_apply]
  have h1 : 0 < 4 * β ^ 2 - 1 := by nlinarith
  have h2 := gtDenom_pos hβ (gtSolutionAngle_mem hβ hx (zGo := zGo))
  exact Real.sqrt_pos.mpr (by positivity)

/-- Squared expression for `gtSolutionSpeed`. -/
theorem gtSolutionSpeed_sq {β g xGo zGo : ℝ} (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo) :
    gtSolutionSpeed β g xGo zGo ^ 2 =
      ((4 * β ^ 2 - 1) * g * xGo) /
        ((2 * β - Real.sin (gtSolutionAngle β xGo zGo)) *
          Real.cos (gtSolutionAngle β xGo zGo)) := by
  rw [gtSolutionSpeed_def, gtSpeedFromAngle_apply]
  have h1 : 0 < 4 * β ^ 2 - 1 := by nlinarith
  have h2 := gtDenom_pos hβ (gtSolutionAngle_mem hβ hx (zGo := zGo))
  exact Real.sq_sqrt (by positivity)

/-- Vanishing of `gtFxRes` at `(gtSolutionSpeed, gtSolutionAngle)`. -/
theorem gtFxRes_gtSolution {β g xGo zGo : ℝ} (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo) :
    gtFxRes β g (gtSolutionSpeed β g xGo zGo) (gtSolutionAngle β xGo zGo) xGo = 0 := by
  rw [gtFxRes_apply, gtSolutionSpeed_sq hβ hg hx]
  have hden := (gtDenom_pos hβ (gtSolutionAngle_mem hβ hx (zGo := zGo))).ne'
  rw [show 2 * β * Real.cos (gtSolutionAngle β xGo zGo) -
      Real.sin (gtSolutionAngle β xGo zGo) * Real.cos (gtSolutionAngle β xGo zGo) =
      (2 * β - Real.sin (gtSolutionAngle β xGo zGo)) *
        Real.cos (gtSolutionAngle β xGo zGo) by ring, div_mul_cancel₀ _ hden, sub_self]

/-- Vanishing of `gtFzRes` at `(gtSolutionSpeed, gtSolutionAngle)`. -/
theorem gtFzRes_gtSolution {β g xGo zGo : ℝ} (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo) :
    gtFzRes β g (gtSolutionSpeed β g xGo zGo) (gtSolutionAngle β xGo zGo) zGo = 0 := by
  have hfn := gtAngleFn_gtSolutionAngle hβ hx (zGo := zGo)
  rw [gtAngleFn_apply, gtKappa_apply, sub_eq_zero] at hfn
  have hden1 := (gtAngleDenom_pos hβ (gtSolutionAngle_mem hβ hx (zGo := zGo))).ne'
  have hden2 : (4 * β ^ 2 - 1) * xGo ≠ 0 := (mul_pos (by nlinarith) hx).ne'
  have hcross := (div_eq_div_iff hden1 hden2).mp hfn
  rw [gtFzRes_apply, gtSolutionSpeed_sq hβ hg hx]
  have hden := (gtDenom_pos hβ (gtSolutionAngle_mem hβ hx (zGo := zGo))).ne'
  rw [sub_eq_zero, div_mul_eq_mul_div, div_eq_iff hden]
  have hmul := congrArg (fun t ↦ g * t) hcross; linarith

/-- Equivalence between solving both residual equations and equaling
`(gtSolutionSpeed, gtSolutionAngle)`. -/
theorem gtResiduals_eq_zero_iff {β g xGo zGo v γ : ℝ} (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo)
    (hv : 0 < v) (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gtFxRes β g v γ xGo = 0 ∧ gtFzRes β g v γ zGo = 0 ↔
      v = gtSolutionSpeed β g xGo zGo ∧ γ = gtSolutionAngle β xGo zGo := by
  constructor
  · rintro ⟨hfx, hfz⟩
    rw [gtFxRes_apply, sub_eq_zero] at hfx; rw [gtFzRes_apply, sub_eq_zero] at hfz
    have hDpos := gtDenom_pos hβ hγ
    have h4 : 0 < (4 * β ^ 2 - 1) * xGo := mul_pos (by nlinarith) hx
    have hvsq : v ^ 2 = ((4 * β ^ 2 - 1) * g * xGo) / ((2 * β - Real.sin γ) * Real.cos γ) := by
      rw [eq_div_iff hDpos.ne']; linarith
    have hAngle : gtAngleFn β xGo zGo γ = 0 := by
      rw [gtAngleFn_apply, gtKappa_apply, sub_eq_zero,
        div_eq_div_iff (gtAngleDenom_pos hβ hγ).ne' h4.ne']
      have hmul : v ^ 2 * (2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) *
          ((2 * β - Real.sin γ) * Real.cos γ) =
          (4 * β ^ 2 - 4) * g * zGo * ((2 * β - Real.sin γ) * Real.cos γ) := by rw [hfz]
      rw [hvsq, mul_right_comm, div_mul_cancel₀ _ hDpos.ne'] at hmul
      exact mul_left_cancel₀ hg.ne' (by linarith)
    have hγEq := ((gtSolutionAngle_eq_iff hβ hx hγ).mpr hAngle).symm; subst hγEq
    have hsqEq : v ^ 2 = gtSolutionSpeed β g xGo zGo ^ 2 := by
      rw [gtSolutionSpeed_sq hβ hg hx, hvsq]
    exact ⟨by nlinarith [gtSolutionSpeed_pos (zGo := zGo) hβ hg hx], rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨gtFxRes_gtSolution hβ hg hx, gtFzRes_gtSolution hβ hg hx⟩

/-- Existence and uniqueness of `(v*, γ*)` solving `f_x = f_z = 0` for `1 < β`, `0 < g`,
and `0 < xGo`. -/
theorem existsUnique_gtResiduals_eq_zero {β g xGo zGo : ℝ}
    (hβ : 1 < β) (hg : 0 < g) (hx : 0 < xGo) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      gtFxRes β g p.1 p.2 xGo = 0 ∧ gtFzRes β g p.1 p.2 zGo = 0 := by
  refine ⟨(gtSolutionSpeed β g xGo zGo, gtSolutionAngle β xGo zGo),
    ⟨gtSolutionSpeed_pos hβ hg hx, gtSolutionAngle_mem hβ hx,
      gtFxRes_gtSolution hβ hg hx, gtFzRes_gtSolution hβ hg hx⟩, ?_⟩
  rintro ⟨v, γ⟩ ⟨hv, hγ, hfx, hfz⟩
  have heq := (gtResiduals_eq_zero_iff hβ hg hx hv hγ).mp ⟨hfx, hfz⟩
  exact Prod.ext heq.1 heq.2

/-- Initial Newton iterate `γ^(0) = arctan (z_{\mathrm{go}} / x_{\mathrm{go}})`. -/
noncomputable def gtNewtonInit (xGo zGo : ℝ) : ℝ := Real.arctan (zGo / xGo)

/-- Definitional rewrite for `gtNewtonInit`. -/
theorem gtNewtonInit_def (xGo zGo : ℝ) :
    gtNewtonInit xGo zGo = Real.arctan (zGo / xGo) := by rfl

/-- The initial Newton iterate always lies in `(-π / 2, π / 2)`. -/
theorem gtNewtonInit_mem_Ioo (xGo zGo : ℝ) :
    gtNewtonInit xGo zGo ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- One Newton iteration step for solving `h(γ) = 0`. -/
noncomputable def gtNewtonStep (β xGo zGo γ : ℝ) : ℝ :=
  γ - gtAngleFn β xGo zGo γ / gtAngleDeriv β γ

/-- Definitional rewrite for `gtNewtonStep`. -/
theorem gtNewtonStep_def (β xGo zGo γ : ℝ) :
    gtNewtonStep β xGo zGo γ = γ - gtAngleFn β xGo zGo γ / gtAngleDeriv β γ := by rfl

/-- Fixed-point characterization of `gtNewtonStep` on `(-π / 2, π / 2)`. -/
theorem gtNewtonStep_fixedPoint_iff {β xGo zGo γ : ℝ} (hβ : 1 < β) (hx : 0 < xGo)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gtNewtonStep β xGo zGo γ = γ ↔ γ = gtSolutionAngle β xGo zGo := by
  rw [gtNewtonStep_def, sub_eq_self, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun hfn ↦ ((gtSolutionAngle_eq_iff hβ hx hγ).mpr hfn).symm)
      (fun hder ↦ absurd hder (gtAngleDeriv_ne_zero hβ hγ)),
    fun h ↦ Or.inl ((gtSolutionAngle_eq_iff hβ hx hγ).mp h.symm)⟩

end CaseOne

/-! ### 2. Section 3.1 Case 2: Vertical Descent Solution (`x_go = 0`) -/

section CaseTwo

/-- Nonnegativity of `gtVerticalSpeed`. -/
theorem gtVerticalSpeed_nonneg (β g zGo : ℝ) : 0 ≤ gtVerticalSpeed β g zGo := by
  rw [gtVerticalSpeed_apply]; exact Real.sqrt_nonneg _

/-- Strict positivity of `gtVerticalSpeed` for `1 < β`, `0 < g`, and `zGo ≠ 0`. -/
theorem gtVerticalSpeed_pos {β g zGo : ℝ} (hβ : 1 < β) (hg : 0 < g) (hz : zGo ≠ 0) :
    0 < gtVerticalSpeed β g zGo := by
  rw [gtVerticalSpeed_apply]
  have h1 : 0 < β - 1 := sub_pos.mpr hβ; have h2 : 0 < |zGo| := abs_pos.mpr hz
  exact Real.sqrt_pos.mpr (by positivity)

/-- Vanishing of `gtFxRes` at `(gtVerticalSpeed β g zGo, -(π / 2))` when
`x_{\mathrm{go}} = 0`. -/
theorem gtFxRes_vertical (β g zGo : ℝ) :
    gtFxRes β g (gtVerticalSpeed β g zGo) (-(Real.pi / 2)) 0 = 0 := by
  rw [gtFxRes_apply, Real.cos_neg, Real.cos_pi_div_two]; ring

/-- Vanishing of `gtFzRes` at `(gtVerticalSpeed β g zGo, -(π / 2))` for `1 < β`, `0 < g`,
and `z_{\mathrm{go}} ≤ 0`. -/
theorem gtFzRes_vertical {β g zGo : ℝ} (hβ : 1 < β) (hg : 0 < g) (hz : zGo ≤ 0) :
    gtFzRes β g (gtVerticalSpeed β g zGo) (-(Real.pi / 2)) zGo = 0 := by
  rw [gtFzRes_apply, Real.sin_neg, Real.sin_pi_div_two, gtVerticalSpeed_apply]
  have h1 : 0 < β - 1 := sub_pos.mpr hβ
  rw [Real.sq_sqrt (by positivity), abs_of_nonpos hz]; ring

/-- Equivalence for vertical landing solutions with `v > 0` and `γ ∈ [-π / 2, π / 2)`
when `z_{\mathrm{go}} < 0`. -/
theorem gtResiduals_vertical_eq_iff {β g zGo v γ : ℝ} (hβ : 1 < β) (hg : 0 < g)
    (hz : zGo < 0) (hv : 0 < v) (hγ : γ ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2)) :
    gtFxRes β g v γ 0 = 0 ∧ gtFzRes β g v γ zGo = 0 ↔
      v = gtVerticalSpeed β g zGo ∧ γ = -(Real.pi / 2) := by
  constructor
  · rintro ⟨hfx, hfz⟩; rw [gtFxRes_apply] at hfx
    have hfac : v ^ 2 * (2 * β - Real.sin γ) * Real.cos γ = 0 := by linarith
    have h2β : 0 < 2 * β - Real.sin γ := by linarith [Real.sin_le_one γ]
    have hcos : Real.cos γ = 0 := (mul_eq_zero.mp hfac).resolve_left
      (by linarith [mul_pos (sq_pos_of_pos hv) h2β])
    have hγEq : γ = -(Real.pi / 2) := (eq_or_lt_of_le hγ.1).elim Eq.symm fun h ↦
      False.elim (by linarith [Real.cos_pos_of_mem_Ioo ⟨h, hγ.2⟩])
    subst hγEq; rw [gtFzRes_apply, Real.sin_neg, Real.sin_pi_div_two] at hfz
    have hvsq : v ^ 2 = 2 * (β - 1) * g * (-zGo) := by
      have hfac2 : -2 * (β + 1) * (v ^ 2 - 2 * (β - 1) * g * (-zGo)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac2 with h0 | h0 <;> [exfalso; exact (by linarith)]; linarith
    rw [gtVerticalSpeed_apply, abs_of_neg hz]
    have h1 : 0 < β - 1 := sub_pos.mpr hβ; have h2 : 0 < -zGo := neg_pos.mpr hz
    have hsq : v ^ 2 = Real.sqrt (2 * (β - 1) * g * (-zGo)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hvsq]
    exact ⟨by nlinarith [Real.sqrt_nonneg (2 * (β - 1) * g * (-zGo))], rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨gtFxRes_vertical β g zGo, gtFzRes_vertical hβ hg hz.le⟩

/-- Existence and uniqueness of the vertical descent solution when `x_{\mathrm{go}} = 0`
and `z_{\mathrm{go}} < 0`. -/
theorem existsUnique_gtResiduals_vertical {β g zGo : ℝ} (hβ : 1 < β) (hg : 0 < g)
    (hz : zGo < 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) ∧
      gtFxRes β g p.1 p.2 0 = 0 ∧ gtFzRes β g p.1 p.2 zGo = 0 := by
  refine ⟨(gtVerticalSpeed β g zGo, -(Real.pi / 2)),
    ⟨gtVerticalSpeed_pos hβ hg hz.ne, ⟨le_rfl, by linarith [Real.pi_pos]⟩,
      gtFxRes_vertical β g zGo, gtFzRes_vertical hβ hg hz.le⟩, ?_⟩
  rintro ⟨v, γ⟩ ⟨hv, hγ, hfx, hfz⟩
  have heq := (gtResiduals_vertical_eq_iff hβ hg hz hv hγ).mp ⟨hfx, hfz⟩
  exact Prod.ext heq.1 heq.2

/-- When `z_{\mathrm{go}} > 0` (target above the lander), `γ = -π / 2` cannot solve
`f_z = 0`. -/
theorem gtFzRes_neg_pi_div_two_ne_zero_of_pos {β g zGo : ℝ} (hβ : 1 < β) (hg : 0 < g)
    (hz : 0 < zGo) (v : ℝ) :
    gtFzRes β g v (-(Real.pi / 2)) zGo ≠ 0 := by
  rw [gtFzRes_apply, Real.sin_neg, Real.sin_pi_div_two,
    show v ^ 2 * (2 * β * (-1) - (-1) ^ 2 - 1) = -(2 * (β + 1) * v ^ 2) by ring,
    show (4 * β ^ 2 - 4) * g * zGo = 4 * (β + 1) * ((β - 1) * g * zGo) by ring]
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have hp1 : 0 ≤ 2 * (β + 1) * v ^ 2 := by positivity
  have hp2 : 0 < 4 * (β + 1) * ((β - 1) * g * zGo) := by positivity
  linarith

end CaseTwo

/-! ### 3. Section 3.2 Properties, Monotonicity, and Errata Counterexamples -/

section Properties

/-- Exact difference between `tan γ*` and the line-of-sight slope
`z_{\mathrm{go}} / x_{\mathrm{go}}`. -/
theorem tan_gtSolutionAngle_sub_slope {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    let γStar := gtSolutionAngle β xGo zGo
    Real.tan γStar - zGo / xGo =
      (3 * (β - Real.sin γStar) ^ 2 + β ^ 2 - 1) /
        ((4 * β ^ 2 - 4) *
          (2 * β * Real.cos γStar - Real.sin γStar * Real.cos γStar)) := by
  dsimp only; set γStar := gtSolutionAngle β xGo zGo
  have hγ := gtSolutionAngle_mem hβ hx (zGo := zGo)
  have hcos : Real.cos γStar ≠ 0 := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have hDne := (gtAngleDenom_pos hβ hγ).ne'
  have h44 : 4 * β ^ 2 - 4 ≠ 0 := by nlinarith
  have h41 : 4 * β ^ 2 - 1 ≠ 0 := by nlinarith
  have hfn : gtAngleFn β xGo zGo γStar = 0 := gtAngleFn_gtSolutionAngle hβ hx
  rw [gtAngleFn_apply, gtKappa_apply, sub_eq_zero] at hfn
  have hslope : zGo / xGo =
      ((4 * β ^ 2 - 1) * (2 * β * Real.sin γStar - Real.sin γStar ^ 2 - 1)) /
        ((4 * β ^ 2 - 4) * (2 * β * Real.cos γStar - Real.sin γStar * Real.cos γStar)) := by
    have hcross := (div_eq_div_iff hDne (mul_ne_zero h41 hx.ne')).mp hfn
    rw [div_eq_div_iff hx.ne' (mul_ne_zero h44 hDne)]; linarith
  rw [Real.tan_eq_sin_div_cos, hslope, div_sub_div _ _ hcos (mul_ne_zero h44 hDne),
    div_eq_div_iff (mul_ne_zero hcos (mul_ne_zero h44 hDne)) (mul_ne_zero h44 hDne)]
  ring

/-- Strict above-line-of-sight slope inequality `z_{\mathrm{go}} / x_{\mathrm{go}} < tan γ*`. -/
theorem slope_lt_tan_gtSolutionAngle {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    zGo / xGo < Real.tan (gtSolutionAngle β xGo zGo) := by
  have hdiff := tan_gtSolutionAngle_sub_slope (zGo := zGo) hβ hx
  dsimp only at hdiff; set γStar := gtSolutionAngle β xGo zGo
  have hγ := gtSolutionAngle_mem hβ hx (zGo := zGo)
  have hsq : 0 ≤ 3 * (β - Real.sin γStar) ^ 2 := by positivity
  have hnum : 0 < 3 * (β - Real.sin γStar) ^ 2 + β ^ 2 - 1 := by nlinarith
  have hden := mul_pos (by nlinarith : 0 < 4 * β ^ 2 - 4) (gtAngleDenom_pos hβ hγ)
  linarith [show 0 < Real.tan γStar - zGo / xGo by rw [hdiff]; exact div_pos hnum hden]

private lemma arctan_strictMono : StrictMono Real.arctan :=
  strictMono_of_deriv_pos fun x ↦ by rw [(Real.hasDerivAt_arctan x).deriv]; positivity

/-- Strict above-line-of-sight angle inequality
`arctan (z_{\mathrm{go}} / x_{\mathrm{go}}) < γ*`. -/
theorem gtNewtonInit_lt_gtSolutionAngle {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    gtNewtonInit xGo zGo < gtSolutionAngle β xGo zGo := by
  have hγ := gtSolutionAngle_mem hβ hx (zGo := zGo)
  rw [gtNewtonInit_def]
  calc
    Real.arctan (zGo / xGo) < Real.arctan (Real.tan (gtSolutionAngle β xGo zGo)) :=
      arctan_strictMono (slope_lt_tan_gtSolutionAngle hβ hx)
    _ = gtSolutionAngle β xGo zGo := Real.arctan_tan hγ.1 hγ.2

/-- Explicit witness disproving the literal numerator `4β^2 + 3(β - sin γ*)^2` at
`β = 2`, `x_{\mathrm{go}} = 16`, `z_{\mathrm{go}} = -5`, where `γ* = 0`. -/
theorem counterexample_fpa_los_comp_witness :
    let γStar := gtSolutionAngle 2 16 (-5)
    γStar = 0 ∧
      Real.tan γStar - (-5 : ℝ) / 16 = 5 / 16 ∧
      (4 * (2 : ℝ) ^ 2 + 3 * (2 - Real.sin γStar) ^ 2) /
          ((4 * (2 : ℝ) ^ 2 - 4) *
            (2 * 2 * Real.cos γStar - Real.sin γStar * Real.cos γStar)) = 7 / 12 ∧
      Real.tan γStar - (-5 : ℝ) / 16 ≠
        (4 * (2 : ℝ) ^ 2 + 3 * (2 - Real.sin γStar) ^ 2) /
          ((4 * (2 : ℝ) ^ 2 - 4) *
            (2 * 2 * Real.cos γStar - Real.sin γStar * Real.cos γStar)) := by
  dsimp only
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_zero.mpr (div_pos Real.pi_pos two_pos), div_pos Real.pi_pos two_pos⟩
  have hγ : gtSolutionAngle 2 16 (-5) = 0 :=
    (gtSolutionAngle_eq_iff (by norm_num) (by norm_num) h0mem).mpr (by
      rw [gtAngleFn_apply, gtKappa_apply, Real.sin_zero, Real.cos_zero]; norm_num)
  refine ⟨hγ, ?_, ?_, ?_⟩ <;> simp only [hγ, Real.tan_zero, Real.sin_zero, Real.cos_zero] <;>
    norm_num

/-- Negation of the literal `tan γ* - z_{\mathrm{go}} / x_{\mathrm{go}}` formula with
numerator `4β^2 + 3(β - sin γ*)^2`. -/
theorem counterexample_fpa_los_comp_numerator :
    ¬ (∀ β xGo zGo : ℝ, 1 < β → 0 < xGo →
      let γStar := gtSolutionAngle β xGo zGo
      Real.tan γStar - zGo / xGo =
        (4 * β ^ 2 + 3 * (β - Real.sin γStar) ^ 2) /
          ((4 * β ^ 2 - 4) *
            (2 * β * Real.cos γStar - Real.sin γStar * Real.cos γStar))) := fun hall ↦
  counterexample_fpa_los_comp_witness.2.2.2 (hall 2 16 (-5) (by norm_num) (by norm_num))

private noncomputable def gtSlopeRatio (β γ : ℝ) : ℝ :=
  ((4 * β ^ 2 - 1) / (4 * (β ^ 2 - 1))) *
    ((2 * β * Real.sin γ - Real.sin γ ^ 2 - 1) / (2 * β - Real.sin γ)) / Real.cos γ

private lemma gtSlopeRatio_eq_mul_gtAngleFn {β γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gtSlopeRatio β γ = ((4 * β ^ 2 - 1) / (4 * β ^ 2 - 4)) * gtAngleFn β 1 0 γ := by
  rw [gtSlopeRatio, gtAngleFn_apply, gtKappa_apply]
  have hcos := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have h2β : 2 * β - Real.sin γ ≠ 0 := by linarith [Real.sin_le_one γ]
  have hβ1 : β ^ 2 - 1 ≠ 0 := by nlinarith
  have h44 : 4 * β ^ 2 - 4 ≠ 0 := by nlinarith
  simp only [mul_zero, zero_div, sub_zero]
  rw [show 2 * β * Real.cos γ - Real.sin γ * Real.cos γ =
      (2 * β - Real.sin γ) * Real.cos γ by ring]
  field_simp [hcos, h2β, hβ1, h44]

private lemma gtSlopeRatio_gtSolutionAngle {β xGo zGo : ℝ} (hβ : 1 < β) (hx : 0 < xGo) :
    gtSlopeRatio β (gtSolutionAngle β xGo zGo) = zGo / xGo := by
  have hγ := gtSolutionAngle_mem hβ hx (zGo := zGo)
  have hfn := gtAngleFn_gtSolutionAngle hβ hx (zGo := zGo)
  rw [gtAngleFn_apply, gtKappa_apply, sub_eq_zero] at hfn
  have h1 : gtAngleFn β 1 0 (gtSolutionAngle β xGo zGo) =
      ((4 * β ^ 2 - 4) * zGo) / ((4 * β ^ 2 - 1) * xGo) := by
    rw [gtAngleFn_apply, gtKappa_apply]; simpa [mul_zero, zero_div, sub_zero] using hfn
  rw [gtSlopeRatio_eq_mul_gtAngleFn hβ hγ, h1]
  have h41 : 4 * β ^ 2 - 1 ≠ 0 := by nlinarith
  have h44 : 4 * β ^ 2 - 4 ≠ 0 := by nlinarith
  have hβ1 : β ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h41, h44, hβ1, hx.ne']

private lemma hasDerivAt_gtSlopeRatio_beta {β γ : ℝ} (hβ : 1 < β)
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun b ↦ gtSlopeRatio b γ)
      ((8 * β ^ 4 - 24 * β ^ 3 * Real.sin γ + 24 * β ^ 2 * Real.sin γ ^ 2 -
        6 * β * Real.sin γ ^ 3 + 2 * β ^ 2 - 6 * β * Real.sin γ + 2) /
        (4 * (β ^ 2 - 1) ^ 2 * (2 * β - Real.sin γ) ^ 2 * Real.cos γ)) β := by
  have hβ2 : β ^ 2 - 1 ≠ 0 := by nlinarith
  have h4β : 4 * (β ^ 2 - 1) ≠ 0 := by nlinarith
  have h2β : 2 * β - Real.sin γ ≠ 0 := by linarith [Real.sin_le_one γ]
  have hcos := (Real.cos_pos_of_mem_Ioo hγ).ne'
  have hsq : HasDerivAt (fun b : ℝ ↦ b ^ 2) (2 * β) β := by
    have hm := (hasDerivAt_id' β).mul (hasDerivAt_id' β)
    have heq : (fun b : ℝ ↦ b * b) = fun b ↦ b ^ 2 := by funext b; ring
    rw [← heq]; convert hm using 1; ring
  have hf1 : HasDerivAt (fun b ↦ (4 * b ^ 2 - 1) / (4 * (b ^ 2 - 1)))
      ((8 * β * (4 * (β ^ 2 - 1)) - (4 * β ^ 2 - 1) * (8 * β)) /
        (4 * (β ^ 2 - 1)) ^ 2) β := by
    have ha : HasDerivAt (fun b ↦ 4 * b ^ 2 - 1) (8 * β) β := by
      convert (hsq.const_mul 4).sub_const 1 using 1; ring
    have hb : HasDerivAt (fun b ↦ 4 * (b ^ 2 - 1)) (8 * β) β := by
      convert ((hsq.sub_const 1).const_mul 4) using 1; ring
    exact ha.div hb h4β
  have hf2 : HasDerivAt (fun b ↦ (2 * b * Real.sin γ - Real.sin γ ^ 2 - 1) / (2 * b - Real.sin γ))
      (2 / (2 * β - Real.sin γ) ^ 2) β := by
    have ha : HasDerivAt (fun b ↦ 2 * b * Real.sin γ - Real.sin γ ^ 2 - 1) (2 * Real.sin γ) β := by
      have h1 := ((hasDerivAt_id' β).const_mul 2).mul_const (Real.sin γ)
      convert (h1.sub_const (Real.sin γ ^ 2)).sub_const 1 using 1; ring
    have hb : HasDerivAt (fun b ↦ 2 * b - Real.sin γ) 2 β := by
      convert ((hasDerivAt_id' β).const_mul 2).sub_const (Real.sin γ) using 1; ring
    convert ha.div hb h2β using 1; field_simp [h2β]; ring
  have hprod : HasDerivAt (fun b ↦ gtSlopeRatio b γ) _ β := (hf1.mul hf2).div_const (Real.cos γ)
  convert hprod using 1; field_simp [hβ2, h4β, h2β, hcos]; ring

private lemma strictMonoOn_gtSlopeRatio_beta {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    StrictMonoOn (fun β ↦ gtSlopeRatio β γ) (Set.Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
  · exact fun β hβ ↦ (hasDerivAt_gtSlopeRatio_beta hβ hγ).continuousAt.continuousWithinAt
  · intro β hβ; rw [interior_Ioi] at hβ; rw [(hasDerivAt_gtSlopeRatio_beta hβ hγ).deriv]
    have ht : 0 < β - 1 := sub_pos.mpr hβ
    have hu : 0 ≤ 1 - Real.sin γ := sub_nonneg.mpr (Real.sin_le_one γ)
    have hcos := Real.cos_pos_of_mem_Ioo hγ
    have hβ2 : β ^ 2 - 1 ≠ 0 := by nlinarith [hβ.out]
    have h2β : 2 * β - Real.sin γ ≠ 0 := by linarith [Real.sin_le_one γ, hβ.out]
    have hnumPos : 0 < 8 * β ^ 4 - 24 * β ^ 3 * Real.sin γ + 24 * β ^ 2 * Real.sin γ ^ 2 -
        6 * β * Real.sin γ ^ 3 + 2 * β ^ 2 - 6 * β * Real.sin γ + 2 := by
      rw [show 8 * β ^ 4 - 24 * β ^ 3 * Real.sin γ + 24 * β ^ 2 * Real.sin γ ^ 2 -
          6 * β * Real.sin γ ^ 3 + 2 * β ^ 2 - 6 * β * Real.sin γ + 2 =
          2 * (4 * (β - 1) ^ 4 + 12 * (β - 1) ^ 3 * (1 - Real.sin γ) + 4 * (β - 1) ^ 3 +
            12 * (β - 1) ^ 2 * (1 - Real.sin γ) ^ 2 + 12 * (β - 1) ^ 2 * (1 - Real.sin γ) +
            (β - 1) ^ 2 + 3 * (β - 1) * (1 - Real.sin γ) ^ 3 +
            15 * (β - 1) * (1 - Real.sin γ) ^ 2 + 3 * (1 - Real.sin γ) ^ 3 +
            3 * (1 - Real.sin γ) ^ 2) by ring]
      positivity
    exact div_pos hnumPos (by positivity)

/-- Strict antitonicity of the solution flight-path angle `γ*` with respect to `β > 1`
for fixed `x_{\mathrm{go}} > 0` and `z_{\mathrm{go}}`. -/
theorem gtSolutionAngle_strictAntiOn_beta {xGo zGo : ℝ} (hx : 0 < xGo) :
    StrictAntiOn (fun β ↦ gtSolutionAngle β xGo zGo) (Set.Ioi 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hγ₁ := gtSolutionAngle_mem hβ₁ hx (zGo := zGo)
  have hγ₂ := gtSolutionAngle_mem hβ₂ hx (zGo := zGo)
  have hRatioLt : gtSlopeRatio β₁ (gtSolutionAngle β₂ xGo zGo) <
      gtSlopeRatio β₁ (gtSolutionAngle β₁ xGo zGo) := calc
    gtSlopeRatio β₁ (gtSolutionAngle β₂ xGo zGo)
        < gtSlopeRatio β₂ (gtSolutionAngle β₂ xGo zGo) :=
      strictMonoOn_gtSlopeRatio_beta hγ₂ hβ₁ hβ₂ hlt
    _ = zGo / xGo := gtSlopeRatio_gtSolutionAngle hβ₂ hx
    _ = gtSlopeRatio β₁ (gtSolutionAngle β₁ xGo zGo) := (gtSlopeRatio_gtSolutionAngle hβ₁ hx).symm
  have h4pos : 0 < (4 * β₁ ^ 2 - 1) / (4 * β₁ ^ 2 - 4) :=
    div_pos (by nlinarith [hβ₁.out]) (by nlinarith [hβ₁.out])
  rw [gtSlopeRatio_eq_mul_gtAngleFn hβ₁ hγ₂, gtSlopeRatio_eq_mul_gtAngleFn hβ₁ hγ₁] at hRatioLt
  have hfnLt := (mul_lt_mul_iff_right₀ h4pos).mp hRatioLt
  by_contra hle; linarith [(strictMonoOn_gtAngleFn hβ₁ 1 0).monotoneOn hγ₁ hγ₂ (le_of_not_gt hle)]

private lemma arcsin_mem_Ioo_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    Real.arcsin x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨lt_of_le_of_ne (Real.neg_pi_div_two_le_arcsin x) ?_,
    lt_of_le_of_ne (Real.arcsin_le_pi_div_two x) ?_⟩ <;> intro heq <;>
    have hs := congrArg Real.sin heq
  · rw [Real.sin_neg, Real.sin_pi_div_two,
      Real.sin_arcsin (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le] at hs; linarith [(abs_lt.mp hx).1]
  · rw [Real.sin_pi_div_two,
      Real.sin_arcsin (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le] at hs; linarith [(abs_lt.mp hx).2]

private lemma cos_arcsin_four_fifths : Real.cos (Real.arcsin (4 / 5 : ℝ)) = 3 / 5 := by
  rw [Real.cos_arcsin, show (1 : ℝ) - (4 / 5) ^ 2 = (3 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma cos_arcsin_three_fifths : Real.cos (Real.arcsin (3 / 5 : ℝ)) = 4 / 5 := by
  rw [Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Explicit counterexample at `z_{\mathrm{go}} = 0` disproving monotonicity of `v*` in `β`. -/
theorem counterexample_gtSolutionSpeed_not_mono_beta_zero :
    (1 : ℝ) < 41 / 40 ∧ (41 / 40 : ℝ) < 17 / 15 ∧
      gtSolutionSpeed (17 / 15) 1 1 0 < gtSolutionSpeed (41 / 40) 1 1 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hs₁ : Real.sin (Real.arcsin (4 / 5 : ℝ)) = 4 / 5 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hs₂ : Real.sin (Real.arcsin (3 / 5 : ℝ)) = 3 / 5 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hγ₁ : gtSolutionAngle (41 / 40) 1 0 = Real.arcsin (4 / 5) :=
    (gtSolutionAngle_eq_iff (zGo := 0) (by norm_num) (by norm_num)
      (arcsin_mem_Ioo_of_abs_lt (by norm_num))).mpr
      (by rw [gtAngleFn_apply, gtKappa_apply, hs₁, cos_arcsin_four_fifths]; norm_num)
  have hγ₂ : gtSolutionAngle (17 / 15) 1 0 = Real.arcsin (3 / 5) :=
    (gtSolutionAngle_eq_iff (zGo := 0) (by norm_num) (by norm_num)
      (arcsin_mem_Ioo_of_abs_lt (by norm_num))).mpr
      (by rw [gtAngleFn_apply, gtKappa_apply, hs₂, cos_arcsin_three_fifths]; norm_num)
  have hv₁sq : gtSolutionSpeed (41 / 40) 1 1 0 ^ 2 = 427 / 100 := by
    rw [gtSolutionSpeed_sq (by norm_num) (by norm_num) (by norm_num), hγ₁, hs₁,
      cos_arcsin_four_fifths]; norm_num
  have hv₂sq : gtSolutionSpeed (17 / 15) 1 1 0 ^ 2 = 931 / 300 := by
    rw [gtSolutionSpeed_sq (by norm_num) (by norm_num) (by norm_num), hγ₂, hs₂,
      cos_arcsin_three_fifths]; norm_num
  nlinarith [gtSolutionSpeed_pos (β := 41 / 40) (g := 1) (xGo := 1) (zGo := 0)
      (by norm_num) (by norm_num) (by norm_num),
    gtSolutionSpeed_pos (β := 17 / 15) (g := 1) (xGo := 1) (zGo := 0)
      (by norm_num) (by norm_num) (by norm_num)]

/-- Explicit counterexample with `z_{\mathrm{go}} < 0` (`x_{\mathrm{go}} = 4087`,
`z_{\mathrm{go}} = -5134`) disproving monotonicity of `v*` in `β`. -/
theorem counterexample_gtSolutionSpeed_not_mono_beta_neg :
    (1 : ℝ) < 101 / 100 ∧ (101 / 100 : ℝ) < 6 / 5 ∧ (-5134 : ℝ) < 0 ∧
      gtSolutionSpeed (6 / 5) 1 4087 (-5134) <
        gtSolutionSpeed (101 / 100) 1 4087 (-5134) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hs₁ : Real.sin (Real.arcsin (4 / 5 : ℝ)) = 4 / 5 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hγ₁ : gtSolutionAngle (101 / 100) 4087 (-5134) = Real.arcsin (4 / 5) :=
    (gtSolutionAngle_eq_iff (zGo := -5134) (by norm_num) (by norm_num)
      (arcsin_mem_Ioo_of_abs_lt (by norm_num))).mpr
      (by rw [gtAngleFn_apply, gtKappa_apply, hs₁, cos_arcsin_four_fifths]; norm_num)
  have hv₁sq : gtSolutionSpeed (101 / 100) 1 4087 (-5134) ^ 2 = 171989 / 10 := by
    rw [gtSolutionSpeed_sq (by norm_num) (by norm_num) (by norm_num), hγ₁, hs₁,
      cos_arcsin_four_fifths]; norm_num
  have h35 := arcsin_mem_Ioo_of_abs_lt (x := (3 / 5 : ℝ)) (by norm_num)
  have hγLmem : -Real.arcsin (3 / 5 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [h35.2], by linarith [h35.1]⟩
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_zero.mpr (div_pos Real.pi_pos two_pos), div_pos Real.pi_pos two_pos⟩
  have hsL : Real.sin (-Real.arcsin (3 / 5 : ℝ)) = -(3 / 5) := by
    rw [Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num)]
  have hcL : Real.cos (-Real.arcsin (3 / 5 : ℝ)) = 4 / 5 := by
    rw [Real.cos_neg, cos_arcsin_three_fifths]
  have hfnL : gtAngleFn (6 / 5) 4087 (-5134) (-Real.arcsin (3 / 5)) < 0 := by
    rw [gtAngleFn_apply, gtKappa_apply, hsL, hcL]; norm_num
  have hfn0 : 0 < gtAngleFn (6 / 5) 4087 (-5134) 0 := by
    rw [gtAngleFn_apply, gtKappa_apply, Real.sin_zero, Real.cos_zero]; norm_num
  set γ₂ := gtSolutionAngle (6 / 5) 4087 (-5134)
  have hγ₂mem := gtSolutionAngle_mem (β := 6 / 5) (xGo := 4087) (zGo := -5134)
    (by norm_num) (by norm_num)
  have hγ₂fn := gtAngleFn_gtSolutionAngle (β := 6 / 5) (xGo := 4087) (zGo := -5134)
    (by norm_num) (by norm_num)
  have hMono := strictMonoOn_gtAngleFn (β := 6 / 5) (by norm_num) 4087 (-5134)
  have hLlt : -Real.arcsin (3 / 5 : ℝ) < γ₂ := by
    by_contra hle; exact absurd (hMono.monotoneOn hγ₂mem hγLmem (le_of_not_gt hle)) (by linarith)
  have hlt0 : γ₂ < 0 := by
    by_contra hle; exact absurd (hMono.monotoneOn h0mem hγ₂mem (le_of_not_gt hle)) (by linarith)
  have hsinL : -(3 / 5 : ℝ) < Real.sin γ₂ := by
    rw [← hsL]
    exact Real.strictMonoOn_sin ⟨hγLmem.1.le, hγLmem.2.le⟩ ⟨hγ₂mem.1.le, hγ₂mem.2.le⟩ hLlt
  have hsin0 : Real.sin γ₂ < 0 := by
    rw [← Real.sin_zero]
    exact Real.strictMonoOn_sin ⟨hγ₂mem.1.le, hγ₂mem.2.le⟩ ⟨h0mem.1.le, h0mem.2.le⟩ hlt0
  have hcos2 := Real.cos_pos_of_mem_Ioo hγ₂mem
  have hcosSq : (4 / 5 : ℝ) ^ 2 < Real.cos γ₂ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq γ₂]
  have hcosGt : 4 / 5 < Real.cos γ₂ := by nlinarith
  have hdenGt : 48 / 25 < (2 * (6 / 5 : ℝ) - Real.sin γ₂) * Real.cos γ₂ := by nlinarith
  have hv₂sq : gtSolutionSpeed (6 / 5) 1 4087 (-5134) ^ 2 < 486353 / 48 := by
    rw [gtSolutionSpeed_sq (by norm_num) (by norm_num) (by norm_num)]
    change ((4 * (6 / 5 : ℝ) ^ 2 - 1) * 1 * 4087) /
        ((2 * (6 / 5) - Real.sin γ₂) * Real.cos γ₂) < 486353 / 48
    rw [show (4 * (6 / 5 : ℝ) ^ 2 - 1) * 1 * 4087 = 486353 / 25 by norm_num,
      div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hp1 := gtSolutionSpeed_pos (β := 101 / 100) (g := 1) (xGo := 4087) (zGo := -5134)
    (by norm_num) (by norm_num) (by norm_num)
  have hp2 := gtSolutionSpeed_pos (β := 6 / 5) (g := 1) (xGo := 4087) (zGo := -5134)
    (by norm_num) (by norm_num) (by norm_num)
  nlinarith

/-- Disproof of the claim that larger `β` always produces a larger terminal speed `v*`
(even under `z_{\mathrm{go}} < 0`). -/
theorem counterexample_gtSolutionSpeed_not_mono_beta :
    ¬ (∀ β₁ β₂ g xGo zGo : ℝ, 1 < β₁ → β₁ < β₂ → 0 < g → 0 < xGo → zGo < 0 →
      gtSolutionSpeed β₁ g xGo zGo ≤ gtSolutionSpeed β₂ g xGo zGo) := by
  intro hall; have hce := counterexample_gtSolutionSpeed_not_mono_beta_neg
  linarith [hall (101 / 100) (6 / 5) 1 4087 (-5134) hce.1 hce.2.1 (by norm_num) (by norm_num)
    hce.2.2.1, hce.2.2.2]

/-- Sufficient steepness condition (`γ*(β₁) ≤ -π / 4`) guaranteeing that `v*` strictly
increases with `β`. -/
theorem gtSolutionSpeed_strictMonoOn_beta_steep {β₁ β₂ g xGo zGo : ℝ}
    (hβ₁ : 1 < β₁) (hβ : β₁ < β₂) (hg : 0 < g) (hx : 0 < xGo)
    (hsteep : gtSolutionAngle β₁ xGo zGo ≤ -(Real.pi / 4)) :
    gtSolutionSpeed β₁ g xGo zGo < gtSolutionSpeed β₂ g xGo zGo := by
  have hβ₂ : 1 < β₂ := hβ₁.trans hβ
  set γ₁ := gtSolutionAngle β₁ xGo zGo; set γ₂ := gtSolutionAngle β₂ xGo zGo
  have hγ₁mem := gtSolutionAngle_mem hβ₁ hx (zGo := zGo)
  have hγ₂mem := gtSolutionAngle_mem hβ₂ hx (zGo := zGo)
  have hγLt : γ₂ < γ₁ := gtSolutionAngle_strictAntiOn_beta hx hβ₁ hβ₂ hβ
  have hDenMono : StrictMonoOn (fun γ ↦ (2 * β₂ - Real.sin γ) * Real.cos γ)
      (Set.Ioc (-(Real.pi / 2)) (-(Real.pi / 4))) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun γ _ ↦ ((Continuous.sub continuous_const Real.continuous_sin).mul
        Real.continuous_cos).continuousAt.continuousWithinAt
    · intro γ hγ; rw [interior_Ioc] at hγ
      have hderiv : HasDerivAt (fun t ↦ (2 * β₂ - Real.sin t) * Real.cos t)
          (2 * Real.sin γ ^ 2 - 2 * β₂ * Real.sin γ - 1) γ := by
        have h1 : HasDerivAt (fun t ↦ 2 * β₂ - Real.sin t) (-Real.cos γ) γ := by
          convert (hasDerivAt_const γ (2 * β₂)).sub (Real.hasDerivAt_sin γ) using 1; ring
        convert h1.mul (Real.hasDerivAt_cos γ) using 1; nlinarith [Real.sin_sq_add_cos_sq γ]
      rw [hderiv.deriv]
      have hsinLt : Real.sin γ < Real.sin (-(Real.pi / 4)) := Real.strictMonoOn_sin
        ⟨hγ.1.le, by linarith [hγ.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hγ.2
      rw [Real.sin_neg, Real.sin_pi_div_four] at hsinLt
      have hsqrtSq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hsqrtPos : 0 < Real.sqrt 2 / 2 := by positivity
      have hposNeg : Real.sqrt 2 / 2 < -Real.sin γ := by linarith
      have hsq : 1 / 2 < Real.sin γ ^ 2 := by nlinarith
      nlinarith
  have hDenLt := hDenMono ⟨hγ₂mem.1, hγLt.le.trans hsteep⟩ ⟨hγ₁mem.1, hsteep⟩ hγLt
  have hD₁pos := gtDenom_pos hβ₁ hγ₁mem; have hD₂₁pos := gtDenom_pos hβ₂ hγ₁mem
  have hD₂₂pos := gtDenom_pos hβ₂ hγ₂mem
  have hStep1 : ((4 * β₁ ^ 2 - 1) * g * xGo) / ((2 * β₁ - Real.sin γ₁) * Real.cos γ₁) <
      ((4 * β₂ ^ 2 - 1) * g * xGo) / ((2 * β₂ - Real.sin γ₁) * Real.cos γ₁) := by
    rw [div_lt_div_iff₀ hD₁pos hD₂₁pos]
    have hcos₁ := Real.cos_pos_of_mem_Ioo hγ₁mem
    have hsub1 : 0 < β₁ - Real.sin γ₁ := by linarith [Real.sin_le_one γ₁]
    have hsub2 : 0 < β₂ - Real.sin γ₁ := by linarith [Real.sin_le_one γ₁]
    linarith [show 0 < (β₂ - β₁) * (4 * β₁ * (β₂ - Real.sin γ₁) +
        4 * β₂ * (β₁ - Real.sin γ₁) + 2) * g * xGo * Real.cos γ₁ by positivity]
  have hStep2 := div_lt_div_of_pos_left
    (mul_pos (mul_pos (by nlinarith : 0 < 4 * β₂ ^ 2 - 1) hg) hx) hD₂₂pos hDenLt
  have hvsq : gtSolutionSpeed β₁ g xGo zGo ^ 2 < gtSolutionSpeed β₂ g xGo zGo ^ 2 := by
    rw [gtSolutionSpeed_sq hβ₁ hg hx, gtSolutionSpeed_sq hβ₂ hg hx]; exact hStep1.trans hStep2
  nlinarith [gtSolutionSpeed_pos (zGo := zGo) hβ₁ hg hx,
    gtSolutionSpeed_pos (zGo := zGo) hβ₂ hg hx]

/-- Equivalence between `gtTimeToGo` and `gtFinalTime - t₀`. -/
theorem gtTimeToGo_eq_gtFinalTime_sub (β g t₀ v γ : ℝ) :
    gtTimeToGo β g v γ = gtFinalTime β g t₀ v γ - t₀ := by
  simp only [gtTimeToGo_apply, gtFinalTime_apply]; ring

/-- Strict positivity of `gtTimeToGo` for `1 < β`, `0 < g`, and `0 < v`. -/
theorem gtTimeToGo_pos {β g v γ : ℝ} (hβ : 1 < β) (hg : 0 < g) (hv : 0 < v) :
    0 < gtTimeToGo β g v γ := by
  rw [gtTimeToGo_apply]; have h1 : 0 < β ^ 2 - 1 := by nlinarith
  have h2 : 0 < β - Real.sin γ := by linarith [Real.sin_le_one γ]
  positivity

end Properties

end Papers.arxiv_2409_01465
