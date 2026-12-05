module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01884.DiffHardy
public import Papers.arxiv_2408_01884.TranscendentalRoot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Asymptotics, Non-Improvability, and Differential Birman--Hardy Inequalities

This module formalizes Remark 3.2 (`\lb{r3.2}`) and Theorem 3.3 (`\lb{t3.3}`, eqs.
`\lb{1.10}` and `\lb{3.17}`--`\lb{3.20}`) of Fritz Gesztesy and Michael M. H. Pang,
*Optimal Power-Weighted Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli*
(`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».tendsto_diffHardyConst_atTop_right`,
  `Papers.«arxiv-2408.01884».tendsto_diffHardyConst_nhdsGT_left`,
  `Papers.«arxiv-2408.01884».tendsto_diffHardyConst_nhdsGT_atTop`,
  `Papers.«arxiv-2408.01884».tendsto_diffHardyExtremal_atTop_right`,
  `Papers.«arxiv-2408.01884».tendsto_diffHardyExtremal_nhdsGT_left`,
  `Papers.«arxiv-2408.01884».not_tendsto_diffHardyExtremal_nhdsGT_atTop`:
  limiting behavior of the differential Hardy constant and extremal function as `b → ∞`,
  `a → 0⁺`, or jointly `(a, b) → (0⁺, ∞)` (Remark `\lb{r3.2}`(i)).
* `Papers.«arxiv-2408.01884».optimalIntegralHardyConst_lt_diffHardyConst`,
  `Papers.«arxiv-2408.01884».integral_deriv_eq_zero_of_tsupport_subset_Ioo`,
  `Papers.«arxiv-2408.01884».not_dense_deriv_testFunction_in_L2`:
  strict comparison `K < M` between the integral and differential Hardy constants and
  non-density of `{g' ∈ C_0^∞((a, b)) | g ∈ C_0^∞((a, b))}` in `L^2((a, b))`
  (Remark `\lb{r3.2}`(ii)).
* `Papers.«arxiv-2408.01884».not_exists_pos_continuousOn_improvement_diffHardy`:
  impossibility of improving the first-order differential Hardy inequality by adding a positive
  continuous integrable weight term (Remark `\lb{r3.2}`(iii)).
* `Papers.«arxiv-2408.01884».evalIteratedGradientReal`,
  `Papers.«arxiv-2408.01884».wkpLowerOrderIterL`,
  `Papers.«arxiv-2408.01884».wkpScalarDerivL`,
  `Papers.«arxiv-2408.01884».wkpScalarDerivL_ofTestFunctionₗ_ae`:
  continuous scalar weak-derivative projections on 1D `W^{m,2}((a, b))`.
* `Papers.«arxiv-2408.01884».birmanHardy_diff_ineq_smooth`,
  `Papers.«arxiv-2408.01884».birmanHardy_diff_ineq_smooth_setIntegral`,
  `Papers.«arxiv-2408.01884».birmanHardy_diff_ineq_wkp0`:
  iterated higher-order Birman--Hardy inequalities on `C_c^∞((a, b); 𝕜)` and `W_0^{m,2}((a, b))`
  for `k ≤ m` (Theorem `\lb{t3.3}`).

## Source correspondence

* `\lb{r3.2}` items (i), (ii), (iii): `tendsto_diffHardyConst_atTop_right`,
  `tendsto_diffHardyConst_nhdsGT_left`, `tendsto_diffHardyConst_nhdsGT_atTop`,
  `tendsto_diffHardyExtremal_atTop_right`, `tendsto_diffHardyExtremal_nhdsGT_left`,
  `not_tendsto_diffHardyExtremal_nhdsGT_atTop`, `optimalIntegralHardyConst_lt_diffHardyConst`,
  `not_dense_deriv_testFunction_in_L2`, `not_exists_pos_continuousOn_improvement_diffHardy`.
* `\lb{1.10}`, `\lb{t3.3}`, `\lb{3.17}`--`\lb{3.20}`: `birmanHardy_diff_ineq_smooth`,
  `birmanHardy_diff_ineq_smooth_setIntegral`, `birmanHardy_diff_ineq_wkp0`.

## Formalization Notes

* In Remark `\lb{r3.2}`(i) (`main.tex:824`), while `diffHardyConst α a b → (1 - α)^2 / 4` holds
  both one-sidedly and jointly as `(a, b) → (0⁺, ∞)` (`tendsto_diffHardyConst_nhdsGT_atTop`), the
  extremal function `diffHardyExtremal α a b x` converges to `0` only in the one-sided limits
  `b → ∞` and `a → 0⁺`, NOT in the unrestricted joint limit `(a, b) → (0⁺, ∞)` (along
  `a = x / t, b = x * t` as `t → ∞`, `diffHardyExtremal α (x / t) (x * t) x = x^((1 - α) / 2) > 0`,
  disproved in `not_tendsto_diffHardyExtremal_nhdsGT_atTop`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Gradient Topology


/-- For fixed `a > 0`, as `b → ∞`, `diffHardyConst α a b` converges to `(1 - α)^2 / 4`. -/
theorem tendsto_diffHardyConst_atTop_right {α a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun b ↦ diffHardyConst α a b) Filter.atTop (nhds ((1 - α) ^ 2 / 4)) := by
  have hlog : Filter.Tendsto (fun b : ℝ ↦ Real.log (b / a)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const ha tendsto_id)
  have hsq : Filter.Tendsto (fun b : ℝ ↦ (Real.pi / Real.log (b / a)) ^ 2) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).pow 2
  simpa [diffHardyConst_def] using tendsto_const_nhds.add hsq

/-- For fixed `b > 0`, as `a → 0⁺`, `diffHardyConst α a b` converges to `(1 - α)^2 / 4`. -/
theorem tendsto_diffHardyConst_nhdsGT_left {α b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun a ↦ diffHardyConst α a b) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - α) ^ 2 / 4)) := by
  have hba : Filter.Tendsto (fun a : ℝ ↦ b / a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
  have hlog : Filter.Tendsto (fun a : ℝ ↦ Real.log (b / a)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop :=
    Real.tendsto_log_atTop.comp hba
  have hsq : Filter.Tendsto (fun a : ℝ ↦ (Real.pi / Real.log (b / a)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).pow 2
  simpa [diffHardyConst_def] using tendsto_const_nhds.add hsq

/-- Joint limit: as `(a, b) → (0⁺, ∞)`, `diffHardyConst α a b` converges to `(1 - α)^2 / 4`
(Remark `\lb{r3.2}`(i)). -/
theorem tendsto_diffHardyConst_nhdsGT_atTop (α : ℝ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ diffHardyConst α p.1 p.2)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) (nhds ((1 - α) ^ 2 / 4)) := by
  have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p.1)⁻¹)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_fst
  have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.2)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop := tendsto_snd
  have hdiv : Filter.Tendsto (fun p : ℝ × ℝ ↦ p.2 / p.1)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop := by
    simpa only [div_eq_mul_inv] using h2.atTop_mul_atTop₀ h1
  have hlog : Filter.Tendsto (fun p : ℝ × ℝ ↦ Real.log (p.2 / p.1))
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) Filter.atTop :=
    Real.tendsto_log_atTop.comp hdiv
  have hsq : Filter.Tendsto (fun p : ℝ × ℝ ↦ (Real.pi / Real.log (p.2 / p.1)) ^ 2)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).pow 2
  simpa [diffHardyConst_def] using tendsto_const_nhds.add hsq

/-- For fixed `0 < a < x`, as `b → ∞`, the extremal function `diffHardyExtremal α a b x`
converges pointwise to `0`. -/
theorem tendsto_diffHardyExtremal_atTop_right {α a x : ℝ} (ha : 0 < a) (hax : a < x) :
    Filter.Tendsto (fun b ↦ diffHardyExtremal α a b x) Filter.atTop (nhds 0) := by
  have hxpos : 0 < x := ha.trans hax
  have hlog : Filter.Tendsto (fun b : ℝ ↦ Real.log (b / a)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const ha tendsto_id)
  have hupper : Filter.Tendsto
      (fun b : ℝ ↦ x ^ ((1 - α) / 2) * (Real.pi * Real.log (x / a) / Real.log (b / a)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop hlog).const_mul (x ^ ((1 - α) / 2))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [Filter.eventually_gt_atTop x] with b hxb
    exact (diffHardyExtremal_pos_on_Ioo ha (hax.trans hxb) ⟨hax, hxb⟩).le
  · filter_upwards [Filter.eventually_gt_atTop x] with b hxb
    rw [diffHardyExtremal_def]
    have hlog_xa : 0 < Real.log (x / a) := Real.log_pos ((one_lt_div ha).mpr hax)
    have hlog_ba : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr (hax.trans hxb))
    have harg_nonneg : 0 ≤ Real.pi * Real.log (x / a) / Real.log (b / a) :=
      div_nonneg (mul_pos Real.pi_pos hlog_xa).le hlog_ba.le
    exact mul_le_mul_of_nonneg_left (Real.sin_le harg_nonneg)
      (Real.rpow_pos_of_pos hxpos _).le

/-- For fixed `0 < x < b`, as `a → 0⁺`, the extremal function `diffHardyExtremal α a b x`
converges pointwise to `0`. -/
theorem tendsto_diffHardyExtremal_nhdsGT_left {α b x : ℝ} (hx : 0 < x) (hxb : x < b) :
    Filter.Tendsto (fun a ↦ diffHardyExtremal α a b x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hb : 0 < b := hx.trans hxb
  have hba : Filter.Tendsto (fun a : ℝ ↦ b / a) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hb tendsto_inv_nhdsGT_zero
  have hlog : Filter.Tendsto (fun a : ℝ ↦ Real.log (b / a)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop :=
    Real.tendsto_log_atTop.comp hba
  have hquot : Filter.Tendsto (fun a : ℝ ↦ Real.log (x / a) / Real.log (b / a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hlim : Filter.Tendsto (fun a : ℝ ↦ 1 - Real.log (b / x) / Real.log (b / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with a ha
    have ha_pos : 0 < a := ha.1
    have hlog_ba : Real.log (b / a) ≠ 0 :=
      (Real.log_pos ((one_lt_div ha_pos).mpr (ha.2.trans hxb))).ne'
    have hdiv_eq : x / a = (b / a) / (b / x) := by field_simp [ha_pos.ne', hx.ne', hb.ne']
    rw [hdiv_eq, Real.log_div (div_pos hb ha_pos).ne' (div_pos hb hx).ne',
      sub_div, div_self hlog_ba]
  have hsin : Filter.Tendsto
      (fun a : ℝ ↦ Real.sin (Real.pi * Real.log (x / a) / Real.log (b / a)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have harg : Filter.Tendsto (fun a : ℝ ↦ Real.pi * Real.log (x / a) / Real.log (b / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
      simpa [mul_div_assoc] using hquot.const_mul Real.pi
    simpa only [Function.comp_def, Real.sin_pi] using
      (Real.continuous_sin.tendsto Real.pi).comp harg
  simpa [diffHardyExtremal_def] using hsin.const_mul (x ^ ((1 - α) / 2))

/-- Counterexample to the joint limit claim in Remark `\lb{r3.2}`(i): for every `α : ℝ` and
`0 < x`, `diffHardyExtremal α a b x` does not converge to `0` as `(a, b) → (0⁺, ∞)`, because
along `(x / t, x * t)` with `t → ∞` (`1 < t`, so `0 < a < x < b`),
`diffHardyExtremal α (x / t) (x * t) x = x ^ ((1 - α) / 2) > 0`. -/
theorem not_tendsto_diffHardyExtremal_nhdsGT_atTop (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ¬ Filter.Tendsto (fun p : ℝ × ℝ ↦ diffHardyExtremal α p.1 p.2 x)
      ((nhdsWithin 0 (Set.Ioi 0)) ×ˢ Filter.atTop) (nhds 0) := by
  intro htend
  have hγ_a : Filter.Tendsto (fun t : ℝ ↦ x / t) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_pos hx ht
  have hγ_b : Filter.Tendsto (fun t : ℝ ↦ x * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hx tendsto_id
  have hcomp := htend.comp (hγ_a.prodMk hγ_b)
  have hev : ∀ᶠ t : ℝ in Filter.atTop,
      diffHardyExtremal α (x / t) (x * t) x = x ^ ((1 - α) / 2) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    have hlog_t : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hquot : Real.log (x / (x / t)) / Real.log ((x * t) / (x / t)) = 1 / 2 := by
      have hx1 : x / (x / t) = t := by field_simp [hx.ne']
      have hx2 : (x * t) / (x / t) = t ^ 2 := by field_simp [hx.ne']
      rw [hx1, hx2, Real.log_pow]
      push_cast
      field_simp [hlog_t]
    rw [diffHardyExtremal_def, mul_div_assoc, hquot, mul_one_div, Real.sin_pi_div_two, mul_one]
  have hlim : Filter.Tendsto (fun _ : ℝ ↦ x ^ ((1 - α) / 2)) Filter.atTop (nhds 0) :=
    hcomp.congr' hev
  exact (Real.rpow_pos_of_pos hx ((1 - α) / 2)).ne' (tendsto_const_nhds_iff.mp hlim)

/-- For `0 < a < b` and any continuous strictly positive weight `w` on `(a, b)` for which
`w * (diffHardyExtremal α a b)^2` is integrable on `(a, b)`, the power-weighted differential Hardy
inequality cannot be improved by adding `∫ w * |u|^2`: there exists `u ∈ W_0^{1,2}((a, b))`
violating the improved inequality. -/
theorem not_exists_pos_continuousOn_improvement_diffHardy {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hwc : ContinuousOn w (Set.Ioo a b)) (hwpos : ∀ x ∈ Set.Ioo a b, 0 < w x)
    (hwint : IntegrableOn (fun x ↦ w x * (diffHardyExtremal α a b x) ^ 2) (Set.Ioo a b) volume) :
    ∃ u : TauCeti.W1p0 volume (intervalOpen a b) 2,
      ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient u.1 x) ^ 2 <
        diffHardyConst α a b *
            (∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value u.1 x) ^ 2) +
          ∫ x in Set.Ioo a b, w x * (TauCeti.W1p.value u.1 x) ^ 2 := by
  obtain ⟨u, hv, hg⟩ := exists_w1p0_diffHardyExtremal (α := α) ha hab
  refine ⟨u, ?_⟩
  have h1 : ∫ x in Set.Ioo a b, x ^ α * (TauCeti.W1p.gradient u.1 x) ^ 2 =
      ∫ x in Set.Ioo a b, x ^ α * (deriv (diffHardyExtremal α a b) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  have h2 : ∫ x in Set.Ioo a b, x ^ (α - 2) * (TauCeti.W1p.value u.1 x) ^ 2 =
      ∫ x in Set.Ioo a b, x ^ (α - 2) * (diffHardyExtremal α a b x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx]
  have h3 : ∫ x in Set.Ioo a b, w x * (TauCeti.W1p.value u.1 x) ^ 2 =
      ∫ x in Set.Ioo a b, w x * (diffHardyExtremal α a b x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx]
  rw [h1, h2, h3, diffHardy_equality_extremal ha hab, lt_add_iff_pos_right]
  let c : ℝ := (2 * a + b) / 3
  let d : ℝ := (a + 2 * b) / 3
  have hcd : c < d := by dsimp only [c, d]; linarith
  have hIcc_sub : Set.Icc c d ⊆ Set.Ioo a b := fun x hx ↦
    ⟨by dsimp only [c] at hx; linarith [hx.1], by dsimp only [d] at hx; linarith [hx.2]⟩
  let g : ℝ → ℝ := fun x ↦ w x * (diffHardyExtremal α a b x) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc c d) :=
    (hwc.mono hIcc_sub).mul
      (((contDiffOn_diffHardyExtremal (α := α) (b := b) ha (n := 1)).continuousOn.mono
        (fun x hx ↦ ha.trans (hIcc_sub hx).1)).pow 2)
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hcd.le) hg_cont
  have hm_pos : 0 < g x₀ :=
    mul_pos (hwpos x₀ (hIcc_sub hx₀))
      (sq_pos_of_pos (diffHardyExtremal_pos_on_Ioo ha hab (hIcc_sub hx₀)))
  have hlow : 0 < ∫ x in Set.Icc c d, g x := by
    have hconst : ∫ _ in Set.Icc c d, g x₀ ≤ ∫ x in Set.Icc c d, g x :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        hg_cont.integrableOn_Icc measurableSet_Icc fun x hx ↦ hx₀_min hx
    rw [setIntegral_const, Real.volume_real_Icc_of_le hcd.le, smul_eq_mul] at hconst
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hcd) hm_pos) hconst
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] g :=
    (ae_restrict_iff' measurableSet_Ioo).mpr <| Filter.Eventually.of_forall fun x hx ↦
      mul_nonneg (hwpos x hx).le (sq_nonneg _)
  exact lt_of_lt_of_le hlow
    (setIntegral_mono_set hwint hnonneg (Filter.Eventually.of_forall hIcc_sub))

/-! ### Scalar weak-derivative projections on 1D `W^{m,2}((a, b))` -/

/-- Continuous `ℝ`-linear evaluation of a `j`-th iterated gradient on `ℝ` along repeated unit
direction `1`, identifying `TauCeti.IteratedGradient ℝ j` with `ℝ`. -/
noncomputable def evalIteratedGradientReal :
    (j : ℕ) → TauCeti.IteratedGradient ℝ j →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 => (evalIteratedGradientReal j).comp
      (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ j) (1 : ℝ))

/-- Evaluating `evalIteratedGradientReal` at order `0` acts as the identity on `ℝ`. -/
theorem evalIteratedGradientReal_zero (v : ℝ) :
    evalIteratedGradientReal 0 v = v :=
  rfl

/-- Evaluating `evalIteratedGradientReal` at order `j + 1` evaluates along unit direction `1` and
recurses to order `j`. -/
theorem evalIteratedGradientReal_succ (j : ℕ) (v : TauCeti.IteratedGradient ℝ (j + 1)) :
    evalIteratedGradientReal (j + 1) v = evalIteratedGradientReal j (v 1) :=
  rfl

private lemma evalIteratedGradientReal_iteratedGradientChain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (x : ℝ) :
    evalIteratedGradientReal j (TauCeti.iteratedGradientChain f j x) =
      iteratedDeriv (j + 1) f x := by
  induction j generalizing x with
  | zero =>
    rw [evalIteratedGradientReal_zero, TauCeti.iteratedGradientChain_zero, gradient_eq_deriv',
      iteratedDeriv_one]
  | succ j ih =>
    rw [evalIteratedGradientReal_succ, TauCeti.iteratedGradientChain_succ]
    have hdiff : DifferentiableAt ℝ (TauCeti.iteratedGradientChain f j) x :=
      (TauCeti.contDiffAt_iteratedGradientChain (m := 1) hf.contDiffAt j
        (by simp)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (evalIteratedGradientReal j ∘ TauCeti.iteratedGradientChain f j)
        (evalIteratedGradientReal j (fderiv ℝ (TauCeti.iteratedGradientChain f j) x 1)) x := by
      have hfd := (evalIteratedGradientReal j).hasFDerivAt.comp x hdiff.hasFDerivAt
      simpa using hfd.hasDerivAt
    have hfun : evalIteratedGradientReal j ∘ TauCeti.iteratedGradientChain f j =
        iteratedDeriv (j + 1) f := by
      ext t
      exact ih t
    rw [← hcomp.deriv, hfun, ← iteratedDeriv_succ]

/-- Iterated continuous lower-order projection `W^{m,2}((a, b)) →L[ℝ] W^{r,2}((a, b))` for
`r ≤ m`, obtained by composing `TauCeti.Wkp.lowerOrderL`. -/
noncomputable def wkpLowerOrderIterL (a b : ℝ) :
    (m r : ℕ) → r ≤ m →
      TauCeti.Wkp volume (intervalOpen a b) 2 m →L[ℝ]
        TauCeti.Wkp volume (intervalOpen a b) 2 r
  | 0, 0, _ => ContinuousLinearMap.id ℝ _
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, r, h =>
      if heq : r = m + 1 then
        heq ▸ ContinuousLinearMap.id ℝ _
      else
        (wkpLowerOrderIterL a b m r (Nat.le_of_lt_succ (lt_of_le_of_ne h heq))).comp
          (TauCeti.Wkp.lowerOrderL m)

/-- The iterated lower-order projection from order `m` to itself is the identity map. -/
@[simp]
theorem wkpLowerOrderIterL_self (a b : ℝ) (m : ℕ) :
    wkpLowerOrderIterL a b m m le_rfl = ContinuousLinearMap.id ℝ _ := by
  cases m with
  | zero => rfl
  | succ m => simp [wkpLowerOrderIterL]

/-- For `r ≤ m`, projecting from order `m + 1` to order `r` factors through one step of
`TauCeti.Wkp.lowerOrderL`. -/
theorem wkpLowerOrderIterL_succ_of_le (a b : ℝ) {m r : ℕ} (h : r ≤ m) :
    wkpLowerOrderIterL a b (m + 1) r (Nat.le_succ_of_le h) =
      (wkpLowerOrderIterL a b m r h).comp (TauCeti.Wkp.lowerOrderL m) := by
  have hne : r ≠ m + 1 := by omega
  simp [wkpLowerOrderIterL, hne]

/-- Applying `wkpLowerOrderIterL` to an embedded test function recovers its lower-order
embedding. -/
theorem wkpLowerOrderIterL_ofTestFunctionₗ (a b : ℝ) {m r : ℕ} (hrm : r ≤ m)
    (φ : 𝓓(intervalOpen a b, ℝ)) :
    wkpLowerOrderIterL a b m r hrm (TauCeti.Wkp.ofTestFunctionₗ m φ) =
      TauCeti.Wkp.ofTestFunctionₗ r φ := by
  induction m with
  | zero =>
    obtain rfl := Nat.le_zero.mp hrm
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hrm with rfl | hlt
    · rw [wkpLowerOrderIterL_self]
      rfl
    · have hle : r ≤ m := Nat.le_of_lt_succ hlt
      rw [wkpLowerOrderIterL_succ_of_le a b hle, ContinuousLinearMap.comp_apply,
        TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrder_ofTestFunctionₗ, ih hle]

/-- Continuous `ℝ`-linear projection sending `u ∈ W^{m,2}((a, b))` to its `r`-th weak scalar
derivative in `L²((a, b))` for `r ≤ m`. -/
noncomputable def wkpScalarDerivL (a b : ℝ) (m : ℕ) :
    (r : ℕ) → r ≤ m →
      TauCeti.Wkp volume (intervalOpen a b) 2 m →L[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Ioo a b))
  | 0, _ => TauCeti.Wkp.valueL m
  | j + 1, hrm =>
      ((evalIteratedGradientReal j).compLpL 2 (volume.restrict (Set.Ioo a b))).comp
        ((TauCeti.Wkp.iteratedGradientL j).comp (wkpLowerOrderIterL a b m (j + 1) hrm))

/-- The `0`-th scalar weak-derivative projection is `TauCeti.Wkp.valueL m`. -/
@[simp]
theorem wkpScalarDerivL_zero (a b : ℝ) (m : ℕ) :
    wkpScalarDerivL a b m 0 (Nat.zero_le m) = TauCeti.Wkp.valueL m :=
  rfl

/-- On an embedded test function `φ ∈ C_c^∞((a, b))`, the `r`-th scalar weak-derivative projection
agrees almost everywhere on `(a, b)` with the classical `r`-th derivative `iteratedDeriv r φ`. -/
theorem wkpScalarDerivL_ofTestFunctionₗ_ae (a b : ℝ) {m r : ℕ} (hrm : r ≤ m)
    (φ : 𝓓(intervalOpen a b, ℝ)) :
    wkpScalarDerivL a b m r hrm (TauCeti.Wkp.ofTestFunctionₗ m φ) =ᵐ[volume.restrict (Set.Ioo a b)]
      iteratedDeriv r (φ : ℝ → ℝ) := by
  cases r with
  | zero =>
    have h := TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := intervalOpen a b) 2 φ
    rw [← TauCeti.Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := intervalOpen a b) (p := 2)
      m φ, ← TauCeti.Wkp.valueL_apply] at h
    exact h
  | succ j =>
    have hstep :
        TauCeti.Wkp.iteratedGradientL j
          (wkpLowerOrderIterL a b m (j + 1) hrm (TauCeti.Wkp.ofTestFunctionₗ m φ)) =
        TauCeti.iteratedGradientTestFunctionLp (mu := volume) (Omega := intervalOpen a b)
          2 j φ := by
      rw [wkpLowerOrderIterL_ofTestFunctionₗ, TauCeti.Wkp.iteratedGradientL_apply,
        TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
    have hcomp := (evalIteratedGradientReal j).coeFn_compLpL (p := 2)
      (μ := volume.restrict ((intervalOpen a b : TopologicalSpace.Opens ℝ) : Set ℝ))
      (TauCeti.iteratedGradientTestFunctionLp (mu := volume) (Omega := intervalOpen a b) 2 j φ)
    have hchain := TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := intervalOpen a b) 2 j φ
    have hres :
        ((evalIteratedGradientReal j).compLpL 2
            (volume.restrict ((intervalOpen a b : TopologicalSpace.Opens ℝ) : Set ℝ)))
          (TauCeti.Wkp.iteratedGradientL j
            (wkpLowerOrderIterL a b m (j + 1) hrm (TauCeti.Wkp.ofTestFunctionₗ m φ))) =ᵐ[
          volume.restrict ((intervalOpen a b : TopologicalSpace.Opens ℝ) : Set ℝ)]
        iteratedDeriv (j + 1) (φ : ℝ → ℝ) := by
      rw [hstep]
      filter_upwards [hcomp, hchain] with x hx1 hx2
      rw [hx1, hx2, TauCeti.iteratedGradientTestFunction_def]
      exact evalIteratedGradientReal_iteratedGradientChain φ.contDiff j x
    exact hres

/-! ### Iterated higher-order Birman--Hardy inequalities in differential form -/

private lemma tsupport_iteratedDeriv_subset {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (r : ℕ) (f : 𝕜 → E) :
    tsupport (iteratedDeriv r f) ⊆ tsupport f := by
  induction r with
  | zero =>
    rw [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact (tsupport_deriv_subset (𝕜 := 𝕜)).trans ih

/-- Iterated higher-order power-weighted differential Birman--Hardy inequality for compactly
supported smooth functions `f ∈ C_c^∞((a, b); 𝕜)` (`[RCLike 𝕜]`), written with interval integrals.
-/
theorem birmanHardy_diff_ineq_smooth {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) {k m : ℕ} (hkm : k ≤ m) {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ Set.Ioo a b) :
    (∏ j ∈ Finset.Icc 1 k,
        ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2)) *
      ∫ x in a..b, x ^ (α - 2 * (k : ℝ)) * ‖iteratedDeriv (m - k) f x‖ ^ 2 ≤
    ∫ x in a..b, x ^ α * ‖iteratedDeriv m f x‖ ^ 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hkm' : k ≤ m := Nat.le_of_succ_le hkm
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 k,
        ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    let g : ℝ → 𝕜 := iteratedDeriv (m - (k + 1)) f
    have hg_cd : ContDiff ℝ 1 g := by
      have hnat : ContDiff ℝ (m - (k + 1) + 1 : ℕ) f := hf.of_le (by simp)
      exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hnat).2
    have hg_ts : tsupport g ⊆ Set.Ioo a b :=
      (tsupport_iteratedDeriv_subset (m - (k + 1)) f).trans hts
    have hg_supp : HasCompactSupport g :=
      hsupp.mono' ((subset_tsupport g).trans (tsupport_iteratedDeriv_subset (m - (k + 1)) f))
    have hstep := diffHardy_ineq_smooth (α := α - 2 * (k : ℝ)) ha hab hg_cd hg_supp hg_ts
    have hderiv_g : deriv g = iteratedDeriv (m - k) f := by
      have heq : m - (k + 1) + 1 = m - k := by omega
      rw [← heq, iteratedDeriv_succ]
    have hconst : diffHardyConst (α - 2 * (k : ℝ)) a b =
        (2 * ((k + 1 : ℕ) : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2 := by
      rw [diffHardyConst_def]
      push_cast
      ring
    have hexp : α - 2 * (k : ℝ) - 2 = α - 2 * ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hderiv_g, hconst, hexp] at hstep
    have hprod_succ :
        (∏ j ∈ Finset.Icc 1 (k + 1),
            ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2)) =
          (∏ j ∈ Finset.Icc 1 k,
              ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2)) *
            ((2 * ((k + 1 : ℕ) : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2) :=
      Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)) _
    rw [hprod_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep hprod_nonneg).trans (ih hkm')

/-- Set-integral form of `birmanHardy_diff_ineq_smooth` over `Set.Ioo a b`. -/
theorem birmanHardy_diff_ineq_smooth_setIntegral {𝕜 : Type*} [RCLike 𝕜] {α a b : ℝ} (ha : 0 < a)
    (hab : a < b) {k m : ℕ} (hkm : k ≤ m) {f : ℝ → 𝕜} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ Set.Ioo a b) :
    (∏ j ∈ Finset.Icc 1 k,
        ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2)) *
      ∫ x in Set.Ioo a b, x ^ (α - 2 * (k : ℝ)) * ‖iteratedDeriv (m - k) f x‖ ^ 2 ≤
    ∫ x in Set.Ioo a b, x ^ α * ‖iteratedDeriv m f x‖ ^ 2 := by
  have h := birmanHardy_diff_ineq_smooth (α := α) ha hab hkm hf hsupp hts
  rwa [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo] at h

private lemma continuousOn_rpow_Icc {a b : ℝ} (ha : 0 < a) (β : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ β) (Set.Icc a b) :=
  continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc a b) ↦ Or.inl (ha.trans_le hx.1).ne'

private lemma memLp_top_rpow_mul_bilin {a b β : ℝ} (ha : 0 < a) :
    MemLp (fun x : ℝ ↦ (x ^ β) • ContinuousLinearMap.mul ℝ ℝ) ⊤
      (volume.restrict (Set.Ioo a b)) :=
  ((continuousOn_rpow_Icc (b := b) ha β).smul continuousOn_const).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤

private lemma continuous_weighted_sq_integral {a b β : ℝ} (ha : 0 < a) {s : Set ℝ}
    (hs : s = Set.Ioo a b) :
    Continuous (fun u : Lp ℝ 2 (volume.restrict s) ↦
      ∫ x in Set.Ioo a b, x ^ β * (u x) ^ 2) := by
  subst hs
  let μ := volume.restrict (Set.Ioo a b)
  have hB := memLp_top_rpow_mul_bilin (a := a) (b := b) (β := β) ha
  let B := hB.toLp (fun x : ℝ ↦ (x ^ β) • ContinuousLinearMap.mul ℝ ℝ)
  have hcont : Continuous (fun u : Lp ℝ 2 μ ↦ TauCeti.lpBilinearMap μ B u u) :=
    (TauCeti.lpBilinearMap μ B).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)
  refine hcont.congr fun u ↦ ?_
  rw [TauCeti.lpBilinearMap_apply]
  refine integral_congr_ae ?_
  filter_upwards [hB.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

/-- Iterated higher-order power-weighted differential Birman--Hardy inequality on the zero-boundary
Sobolev space `W_0^{m,2}((a, b))`. -/
theorem birmanHardy_diff_ineq_wkp0 {α a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k m : ℕ} (hkm : k ≤ m) (f : TauCeti.Wkp0 volume (intervalOpen a b) 2 m) :
    (∏ j ∈ Finset.Icc 1 k,
        ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2)) *
      ∫ x in Set.Ioo a b,
        x ^ (α - 2 * (k : ℝ)) * (wkpScalarDerivL a b m (m - k) (Nat.sub_le m k) f.1 x) ^ 2 ≤
    ∫ x in Set.Ioo a b,
      x ^ α * (wkpScalarDerivL a b m m le_rfl f.1 x) ^ 2 := by
  let C : ℝ := ∏ j ∈ Finset.Icc 1 k,
    ((2 * (j : ℝ) - 1 - α) ^ 2 / 4 + (Real.pi / Real.log (b / a)) ^ 2)
  have hL : Continuous (fun u : TauCeti.Wkp volume (intervalOpen a b) 2 m ↦
      C * ∫ x in Set.Ioo a b,
        x ^ (α - 2 * (k : ℝ)) * (wkpScalarDerivL a b m (m - k) (Nat.sub_le m k) u x) ^ 2) :=
    continuous_const.mul
      ((continuous_weighted_sq_integral (b := b) (β := α - 2 * (k : ℝ)) ha rfl).comp
        (wkpScalarDerivL a b m (m - k) (Nat.sub_le m k)).continuous)
  have hR : Continuous (fun u : TauCeti.Wkp volume (intervalOpen a b) 2 m ↦
      ∫ x in Set.Ioo a b, x ^ α * (wkpScalarDerivL a b m m le_rfl u x) ^ 2) :=
    (continuous_weighted_sq_integral (b := b) (β := α) ha rfl).comp
      (wkpScalarDerivL a b m m le_rfl).continuous
  have hsub := TauCeti.wkp0Submodule_subset_of_isClosed (mu := volume) (Omega := intervalOpen a b)
    (p := 2) m (isClosed_le hL hR) fun φ ↦ ?_
  · exact hsub f.2
  · have h1 := wkpScalarDerivL_ofTestFunctionₗ_ae a b (Nat.sub_le m k) φ
    have h2 := wkpScalarDerivL_ofTestFunctionₗ_ae a b (le_rfl : m ≤ m) φ
    have hlhs : ∫ x in Set.Ioo a b,
        x ^ (α - 2 * (k : ℝ)) *
          (wkpScalarDerivL a b m (m - k) (Nat.sub_le m k) (TauCeti.Wkp.ofTestFunctionₗ m φ) x) ^ 2 =
        ∫ x in Set.Ioo a b,
          x ^ (α - 2 * (k : ℝ)) * ‖iteratedDeriv (m - k) (φ : ℝ → ℝ) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hrhs : ∫ x in Set.Ioo a b,
        x ^ α * (wkpScalarDerivL a b m m le_rfl (TauCeti.Wkp.ofTestFunctionₗ m φ) x) ^ 2 =
        ∫ x in Set.Ioo a b, x ^ α * ‖iteratedDeriv m (φ : ℝ → ℝ) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h2] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    change C * _ ≤ _
    rw [hlhs, hrhs]
    exact birmanHardy_diff_ineq_smooth_setIntegral ha hab hkm φ.contDiff
      φ.hasCompactSupport φ.tsupport_subset


/-! ### Constant comparison and non-density of test-function derivatives (Remark 3.2 (ii)) -/

/-- For every `α : ℝ` and `0 < a < b`, the optimal integral Hardy constant
`optimalIntegralHardyConst α a b` is strictly smaller than the optimal differential Hardy constant
`diffHardyConst α a b`. -/
theorem optimalIntegralHardyConst_lt_diffHardyConst {α a b : ℝ} (ha : 0 < a) (hab : a < b) :
    optimalIntegralHardyConst α a b < diffHardyConst α a b := by
  rw [diffHardyConst_def]
  exact optimalIntegralHardyConst_lt_diffConst ha hab

/-- Every compactly supported `C^1` function `g` with `tsupport g ⊆ (a, b)` has vanishing
integral `∫ x in Set.Ioo a b, deriv g x = 0`. -/
theorem integral_deriv_eq_zero_of_tsupport_subset_Ioo {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hts : tsupport g ⊆ Set.Ioo a b) :
    ∫ x in Set.Ioo a b, deriv g x = 0 := by
  have ha_not : a ∉ tsupport g := fun h ↦ lt_irrefl a (hts h).1
  have hb_not : b ∉ tsupport g := fun h ↦ lt_irrefl b (hts h).2
  have hga : g a = 0 := image_eq_zero_of_notMem_tsupport ha_not
  have hgb : g b = 0 := image_eq_zero_of_notMem_tsupport hb_not
  have hd_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hg.differentiable one_ne_zero x).hasDerivAt)
    (hd_cont.intervalIntegrable a b)
  rw [hga, hgb, sub_self, intervalIntegral.integral_of_le hab.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  exact hftc

/-- Consequently, `{g' ∈ C_0^∞((a, b)) | g ∈ C_0^∞((a, b))}` is not `L^2((a, b))`-dense in
`C_0^∞((a, b))`: for any integrable function `φ` with `∫ x in Set.Ioo a b, φ x ≠ 0`, the squared
`L^2((a, b))` distance from `φ` to `deriv g` is bounded below by
`(∫ x in Set.Ioo a b, φ x)^2 / (b - a) > 0`. -/
theorem not_dense_deriv_testFunction_in_L2 {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Set.Ioo a b) volume)
    (hφ_mean : ∫ x in Set.Ioo a b, φ x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ Set.Ioo a b →
      IntegrableOn (fun x ↦ (φ x - deriv g x) ^ 2) (Set.Ioo a b) volume →
      δ ≤ ∫ x in Set.Ioo a b, (φ x - deriv g x) ^ 2 := by
  let I0 : ℝ := ∫ x in Set.Ioo a b, φ x
  let c : ℝ := I0 / (b - a)
  refine ⟨I0 ^ 2 / (b - a),
    div_pos (sq_pos_of_ne_zero hφ_mean) (sub_pos.mpr hab), fun g hg hts hsq ↦ ?_⟩
  have hd_int : IntegrableOn (deriv g) (Set.Ioo a b) volume :=
    (hg.continuous_deriv le_rfl).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hdiff_int : IntegrableOn (fun x ↦ φ x - deriv g x) (Set.Ioo a b) volume :=
    hφ_int.sub hd_int
  have hmean : ∫ x in Set.Ioo a b, (φ x - deriv g x) = I0 := by
    rw [MeasureTheory.integral_sub hφ_int hd_int,
      integral_deriv_eq_zero_of_tsupport_subset_Ioo hab hg hts, sub_zero]
  have hfin : volume (Set.Ioo a b) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  have hnonneg : 0 ≤ ∫ x in Set.Ioo a b, ((φ x - deriv g x) - c) ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : ∫ x in Set.Ioo a b, ((φ x - deriv g x) - c) ^ 2 =
      (∫ x in Set.Ioo a b, (φ x - deriv g x) ^ 2) -
        2 * c * (∫ x in Set.Ioo a b, (φ x - deriv g x)) +
        c ^ 2 * (b - a) := by
    let f1 : ℝ → ℝ := fun x ↦ (φ x - deriv g x) ^ 2
    let f2 : ℝ → ℝ := fun x ↦ 2 * c * (φ x - deriv g x)
    have heq : (fun x ↦ ((φ x - deriv g x) - c) ^ 2) = (f1 - f2) + fun _ ↦ c ^ 2 := by
      ext x; simp [f1, f2]; ring
    rw [heq]
    change ∫ x in Set.Ioo a b, ((f1 - f2) x + c ^ 2) = _
    rw [MeasureTheory.integral_add (hsq.sub (hdiff_int.const_mul (2 * c)))
      (integrableOn_const hfin.ne)]
    change (∫ x in Set.Ioo a b, (f1 x - f2 x)) + _ = _
    rw [MeasureTheory.integral_sub hsq (hdiff_int.const_mul (2 * c)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, mul_comm (b - a)]
  rw [h1, hmean] at hnonneg
  have hc_mul : c * (b - a) = I0 := div_mul_cancel₀ I0 (sub_pos.mpr hab).ne'
  have hident : I0 ^ 2 / (b - a) = 2 * c * I0 - c ^ 2 * (b - a) := by
    calc I0 ^ 2 / (b - a) = I0 * (I0 / (b - a)) := by ring
      _ = (c * (b - a)) * c := by rw [hc_mul]
      _ = 2 * c * (c * (b - a)) - c ^ 2 * (b - a) := by ring
      _ = 2 * c * I0 - c ^ 2 * (b - a) := by rw [hc_mul]
  linarith

end Papers.arxiv_2408_01884
