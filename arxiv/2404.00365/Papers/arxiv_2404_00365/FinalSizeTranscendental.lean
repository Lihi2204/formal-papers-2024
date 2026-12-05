module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samiran Ghosh, Malay Banerjee, Vitaly
   Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination
   decision", arXiv:2404.00365 (v1), https://arxiv.org/abs/2404.00365. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_00365.FinalSizeBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transcendental Final-Size Equation and Monotonicity

This module formalizes the transcendental final-size ratio functions
`G(x) = log x / (x - 1)` and `G_{ι₀}(x) = log x / (x - 1 - ι₀)`, their strict monotonicity,
boundary asymptotics, unique roots `x* ∈ (0, 1)`, monotone comparative statics with respect to
`Λ = β * (1 - ρ₀) * S₀ / k`, and the lower bound `x* ≤ S_f / S₀` on the surviving susceptible
fraction (Section 4.1, `\eqref{final_size_F2}`) of Ghosh, Banerjee, and Volpert, *"An
age-distributed immuno-epidemiological model with information-based vaccination decision"*
(`arXiv:2404.00365v1`).

## Main declarations

* Transcendental final-size ratio functions:
  `finalSizeRatioFn`, `finalSizeRatioFn_def`, `finalSizeRatioFn_apply`,
  `finalSizeRatioFnWithInit`, `finalSizeRatioFnWithInit_def`, `finalSizeRatioFnWithInit_apply`.
* Zero-initial-infection ratio function `G(x) = log x / (x - 1)` and root `x*`:
  `continuousOn_finalSizeRatioFn`, `hasDerivAt_finalSizeRatioFn`, `strictAntiOn_finalSizeRatioFn`,
  `tendsto_finalSizeRatioFn_nhdsGT_zero`, `tendsto_finalSizeRatioFn_nhdsLT_one`,
  `existsUnique_finalSizeRoot`, `finalSizeRoot`, `finalSizeRoot_mem_Ioo`,
  `finalSizeRatioFn_finalSizeRoot`, `finalSizeRoot_eq_of_eq`,
  `le_finalSizeRoot_of_finalSizeRatioFn_le`, `finalSizeRatioFn_le_of_le_root`,
  `strictAntiOn_finalSizeRoot`.
* Nonzero-initial-infection ratio function `G_{ι₀}(x) = log x / (x - 1 - ι₀)` and lower bound:
  `continuousOn_finalSizeRatioFnWithInit`, `hasDerivAt_finalSizeRatioFnWithInit`,
  `strictAntiOn_finalSizeRatioFnWithInit`, `tendsto_finalSizeRatioFnWithInit_nhdsGT_zero`,
  `tendsto_finalSizeRatioFnWithInit_nhdsLT_one`, `existsUnique_finalSizeRootWithInit`,
  `finalSizeRootWithInit`, `finalSizeRootWithInit_mem_Ioo`,
  `finalSizeRatioFnWithInit_finalSizeRootWithInit`, `strictAntiOn_finalSizeRootWithInit`,
  `finalSize_lower_bound_withInit`.

## Source correspondence

* Section 4.1 (`\label{final_size_F2}`, lines 652–659):
  `finalSizeRatioFn`, `finalSizeRatioFnWithInit`, `strictAntiOn_finalSizeRatioFn`,
  `existsUnique_finalSizeRoot`, `finalSizeRoot`, `le_finalSizeRoot_of_finalSizeRatioFn_le`,
  `strictAntiOn_finalSizeRoot`, `existsUnique_finalSizeRootWithInit`, `finalSizeRootWithInit`,
  `finalSize_lower_bound_withInit`.

## Formalization Notes

* In Section 4.1 (lines 652–656 of `arXiv:2404.00365v1`), `finalSizeRatioFn x = log x / (x - 1)` is
  strictly decreasing on `(0, 1)` (`strictAntiOn_finalSizeRatioFn`), so the upper bound on
  `log (S₀ / S_f) / (S₀ - S_f)` gives `finalSizeRatioFn x ≤ Λ`, which implies the lower bound
  `x* ≤ x` on the surviving susceptible fraction (`le_finalSizeRoot_of_finalSizeRatioFn_le`,
  `finalSize_lower_bound_withInit`), rather than `x ≤ x*`; moreover `x*` is strictly decreasing
  in `Λ` (`strictAntiOn_finalSizeRoot`), hence strictly increasing in `k`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2404_00365

/-! ### Private Helpers -/

section TranscendentalHelpers

private lemma log_sub_inv_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - x⁻¹ - Real.log x < 0 := by
  have hlog_lt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx.1)
    ((one_lt_inv₀ hx.1).mpr hx.2).ne'
  rw [Real.log_inv] at hlog_lt
  linarith

private lemma existsUnique_root_of_strictAntiOn {f : ℝ → ℝ} {L₀ Λ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo 0 1))
    (hf_anti : StrictAntiOn f (Set.Ioo 0 1))
    (htend0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htend1 : Filter.Tendsto f (nhdsWithin 1 (Set.Iio 1)) (nhds L₀))
    (hΛ : L₀ < Λ) :
    ∃! x_star ∈ Set.Ioo (0 : ℝ) 1, f x_star = Λ := by
  have hIoo_0 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  have hIoo_1 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  obtain ⟨a, ha_gt, ha_mem⟩ :=
    ((htend0.eventually (Filter.eventually_gt_atTop Λ)).and hIoo_0).exists
  obtain ⟨b, hb_lt, hb_mem⟩ :=
    ((htend1.eventually (eventually_lt_nhds hΛ)).and hIoo_1).exists
  have hab : a ≤ b := by
    by_contra hba
    have hG := hf_anti hb_mem ha_mem (not_le.mp hba)
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 :=
    fun x hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2.trans_lt hb_mem.2⟩
  obtain ⟨x_star, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab
    (hf_cont.mono hsub) ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨x_star, ⟨hsub hx_mem, hx_eq⟩, fun y ⟨hy, hy_eq⟩ ↦
    hf_anti.injOn hy (hsub hx_mem) (hy_eq.trans hx_eq.symm)⟩

end TranscendentalHelpers

/-! ### Transcendental Final-Size Equation and Monotonicity -/

section TranscendentalFinalSize

/-- Transcendental final-size ratio function `G(x) = log x / (x - 1)` on `(0, 1)`. -/
noncomputable def finalSizeRatioFn (x : ℝ) : ℝ :=
  Real.log x / (x - 1)

/-- Definitional equality for `finalSizeRatioFn`. -/
theorem finalSizeRatioFn_def (x : ℝ) :
    finalSizeRatioFn x = Real.log x / (x - 1) :=
  rfl

/-- Pointwise evaluation lemma for `finalSizeRatioFn`. -/
@[simp, grind =]
theorem finalSizeRatioFn_apply (x : ℝ) :
    finalSizeRatioFn x = Real.log x / (x - 1) :=
  rfl

/-- Transcendental final-size ratio function with nonzero initial infected ratio `ι₀ > 0`:
`G_{ι₀}(x) = log x / (x - 1 - ι₀)`. -/
noncomputable def finalSizeRatioFnWithInit (ι₀ x : ℝ) : ℝ :=
  Real.log x / (x - 1 - ι₀)

/-- Definitional equality for `finalSizeRatioFnWithInit`. -/
theorem finalSizeRatioFnWithInit_def (ι₀ x : ℝ) :
    finalSizeRatioFnWithInit ι₀ x = Real.log x / (x - 1 - ι₀) :=
  rfl

/-- Pointwise evaluation lemma for `finalSizeRatioFnWithInit`. -/
@[simp, grind =]
theorem finalSizeRatioFnWithInit_apply (ι₀ x : ℝ) :
    finalSizeRatioFnWithInit ι₀ x = Real.log x / (x - 1 - ι₀) :=
  rfl

/-- Continuity of `finalSizeRatioFn` on `(0, 1)`. -/
theorem continuousOn_finalSizeRatioFn :
    ContinuousOn finalSizeRatioFn (Set.Ioo 0 1) :=
  ContinuousOn.div (Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne')
    (continuousOn_id.sub continuousOn_const) fun _ hx ↦ sub_ne_zero.mpr hx.2.ne

/-- Derivative of `finalSizeRatioFn` at any point `x ∈ (0, 1)`. -/
theorem hasDerivAt_finalSizeRatioFn {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt finalSizeRatioFn ((1 - x⁻¹ - Real.log x) / (x - 1) ^ 2) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.log y / (y - 1))
      ((x⁻¹ * (x - 1) - Real.log x * 1) / (x - 1) ^ 2) x :=
    (Real.hasDerivAt_log hx.1.ne').div ((hasDerivAt_id x).sub_const 1) (sub_ne_zero.mpr hx.2.ne)
  refine hdiv.congr_deriv ?_
  field_simp [hx.1.ne', sub_ne_zero.mpr hx.2.ne]

/-- `finalSizeRatioFn` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_finalSizeRatioFn :
    StrictAntiOn finalSizeRatioFn (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) continuousOn_finalSizeRatioFn fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_finalSizeRatioFn hx).deriv]
  exact div_neg_of_neg_of_pos (log_sub_inv_neg_of_mem_Ioo hx)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))

/-- Right-hand limit at `0`: `lim_{x → 0+} finalSizeRatioFn x = +∞`. -/
theorem tendsto_finalSizeRatioFn_nhdsGT_zero :
    Filter.Tendsto finalSizeRatioFn (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hneglog : Filter.Tendsto (fun x : ℝ ↦ -Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - x)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (hneglog.atTop_mul_pos zero_lt_one hinv).congr fun x ↦ ?_
  rw [finalSizeRatioFn_apply, show (1 - x) = -(x - 1) by ring, inv_neg]
  ring

/-- Left-hand limit at `1`: `lim_{x → 1-} finalSizeRatioFn x = 1`. -/
theorem tendsto_finalSizeRatioFn_nhdsLT_one :
    Filter.Tendsto finalSizeRatioFn (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  simp only [inv_one] at hslope
  refine (hslope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))).congr fun x ↦ ?_
  simp [slope_def_field, finalSizeRatioFn_apply]

/-- Existence and uniqueness of `x* ∈ (0, 1)` solving `finalSizeRatioFn x* = Λ` for any
`Λ > 1`. -/
theorem existsUnique_finalSizeRoot {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃! x_star ∈ Set.Ioo (0 : ℝ) 1, finalSizeRatioFn x_star = Λ :=
  existsUnique_root_of_strictAntiOn continuousOn_finalSizeRatioFn strictAntiOn_finalSizeRatioFn
    tendsto_finalSizeRatioFn_nhdsGT_zero tendsto_finalSizeRatioFn_nhdsLT_one hΛ

/-- Unique root `x* ∈ (0, 1)` of `finalSizeRatioFn x* = Λ` for `Λ > 1` (defaulting to `1`
for `Λ ≤ 1`). -/
noncomputable def finalSizeRoot (Λ : ℝ) : ℝ :=
  by classical exact if h : 1 < Λ then (existsUnique_finalSizeRoot h).exists.choose else 1

/-- Membership `finalSizeRoot Λ ∈ (0, 1)` for `1 < Λ`. -/
theorem finalSizeRoot_mem_Ioo {Λ : ℝ} (hΛ : 1 < Λ) :
    finalSizeRoot Λ ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  dsimp only [finalSizeRoot]
  split_ifs
  exact (existsUnique_finalSizeRoot hΛ).exists.choose_spec.1

/-- Defining equation `finalSizeRatioFn (finalSizeRoot Λ) = Λ` for `1 < Λ`. -/
theorem finalSizeRatioFn_finalSizeRoot {Λ : ℝ} (hΛ : 1 < Λ) :
    finalSizeRatioFn (finalSizeRoot Λ) = Λ := by
  classical
  dsimp only [finalSizeRoot]
  split_ifs
  exact (existsUnique_finalSizeRoot hΛ).exists.choose_spec.2

/-- Characterization of `finalSizeRoot Λ` as the unique root in `(0, 1)`. -/
theorem finalSizeRoot_eq_of_eq {Λ x : ℝ} (hΛ : 1 < Λ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (heq : finalSizeRatioFn x = Λ) :
    finalSizeRoot Λ = x :=
  (existsUnique_finalSizeRoot hΛ).unique
    ⟨finalSizeRoot_mem_Ioo hΛ, finalSizeRatioFn_finalSizeRoot hΛ⟩ ⟨hx, heq⟩

/-- Monotonicity direction for the transcendental final-size inequality:
if `x, x* ∈ (0, 1)`, `finalSizeRatioFn x* = Λ`, and `finalSizeRatioFn x ≤ Λ`, then `x* ≤ x`
(equivalently `1 - x ≤ 1 - x*`). -/
theorem le_finalSizeRoot_of_finalSizeRatioFn_le {Λ x x_star : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_star : x_star ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : finalSizeRatioFn x_star = Λ) (hle : finalSizeRatioFn x ≤ Λ) :
    x_star ≤ x := by
  by_contra hlt
  have hG := strictAntiOn_finalSizeRatioFn hx hx_star (not_le.mp hlt)
  linarith

/-- Converse inequality: if `x, x* ∈ (0, 1)`, `finalSizeRatioFn x* = Λ`, and `x* ≤ x`,
then `finalSizeRatioFn x ≤ Λ`. -/
theorem finalSizeRatioFn_le_of_le_root {Λ x x_star : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_star : x_star ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : finalSizeRatioFn x_star = Λ) (hle : x_star ≤ x) :
    finalSizeRatioFn x ≤ Λ := by
  rw [← hroot]
  exact strictAntiOn_finalSizeRatioFn.antitoneOn hx_star hx hle

/-- `finalSizeRoot` is strictly decreasing in `Λ` on `(1, ∞)`. -/
theorem strictAntiOn_finalSizeRoot :
    StrictAntiOn finalSizeRoot (Set.Ioi 1) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt
  have hx₁ := finalSizeRoot_mem_Ioo hΛ₁
  have hx₂ := finalSizeRoot_mem_Ioo hΛ₂
  have heq₁ := finalSizeRatioFn_finalSizeRoot hΛ₁
  have heq₂ := finalSizeRatioFn_finalSizeRoot hΛ₂
  by_contra hle
  have hG := strictAntiOn_finalSizeRatioFn.antitoneOn hx₁ hx₂ (not_lt.mp hle)
  linarith

/-- Continuity of `finalSizeRatioFnWithInit ι₀` on `(0, 1)` for `0 < ι₀`. -/
theorem continuousOn_finalSizeRatioFnWithInit {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    ContinuousOn (finalSizeRatioFnWithInit ι₀) (Set.Ioo 0 1) :=
  ContinuousOn.div (Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne')
    ((continuousOn_id.sub continuousOn_const).sub continuousOn_const)
    fun _ hx ↦ by linarith [hx.2, hι₀]

/-- Derivative of `finalSizeRatioFnWithInit ι₀` at `x ∈ (0, 1)` for `0 < ι₀`. -/
theorem hasDerivAt_finalSizeRatioFnWithInit {ι₀ x : ℝ} (hι₀ : 0 < ι₀)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (finalSizeRatioFnWithInit ι₀)
      ((1 - (1 + ι₀) / x - Real.log x) / (x - 1 - ι₀) ^ 2) x := by
  have hden_ne : x - 1 - ι₀ ≠ 0 := by linarith [hx.2, hι₀]
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.log y / (y - 1 - ι₀))
      ((x⁻¹ * (x - 1 - ι₀) - Real.log x * 1) / (x - 1 - ι₀) ^ 2) x :=
    (Real.hasDerivAt_log hx.1.ne').div
      (((hasDerivAt_id x).sub_const 1).sub_const ι₀) hden_ne
  refine hdiv.congr_deriv ?_
  field_simp [hx.1.ne', hden_ne]
  ring

/-- `finalSizeRatioFnWithInit ι₀` is strictly decreasing on `(0, 1)` for `0 < ι₀`. -/
theorem strictAntiOn_finalSizeRatioFnWithInit {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    StrictAntiOn (finalSizeRatioFnWithInit ι₀) (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (continuousOn_finalSizeRatioFnWithInit hι₀) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_finalSizeRatioFnWithInit hι₀ hx).deriv]
  have hden_ne : x - 1 - ι₀ ≠ 0 := by linarith [hx.2, hι₀]
  have hnum : 1 - (1 + ι₀) / x - Real.log x < 0 := by
    have h1 := log_sub_inv_neg_of_mem_Ioo hx
    have h2 : 0 < ι₀ / x := div_pos hι₀ hx.1
    have hEq : 1 - (1 + ι₀) / x - Real.log x = (1 - x⁻¹ - Real.log x) - ι₀ / x := by
      field_simp [hx.1.ne']
      ring
    linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero hden_ne)

/-- Right-hand limit at `0`: `lim_{x → 0+} finalSizeRatioFnWithInit ι₀ x = +∞` for `0 < ι₀`. -/
theorem tendsto_finalSizeRatioFnWithInit_nhdsGT_zero {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    Filter.Tendsto (finalSizeRatioFnWithInit ι₀) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hneglog : Filter.Tendsto (fun x : ℝ ↦ -Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 + ι₀ - x)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + ι₀)⁻¹) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 + ι₀ - x)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by dsimp; linarith)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (hneglog.atTop_mul_pos (inv_pos.mpr (by linarith)) hinv).congr fun x ↦ ?_
  rw [finalSizeRatioFnWithInit_apply, show (1 + ι₀ - x) = -(x - 1 - ι₀) by ring, inv_neg]
  ring

/-- Left-hand limit at `1`: `lim_{x → 1-} finalSizeRatioFnWithInit ι₀ x = 0` for `0 < ι₀`. -/
theorem tendsto_finalSizeRatioFnWithInit_nhdsLT_one {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    Filter.Tendsto (finalSizeRatioFnWithInit ι₀) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hcont : ContinuousAt (finalSizeRatioFnWithInit ι₀) 1 :=
    ContinuousAt.div (Real.continuousAt_log one_ne_zero)
      ((continuousAt_id.sub continuousAt_const).sub continuousAt_const) (by dsimp; linarith)
  simpa [finalSizeRatioFnWithInit_apply] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Existence and uniqueness of `x* ∈ (0, 1)` solving `finalSizeRatioFnWithInit ι₀ x* = Λ`
for any `0 < ι₀` and `0 < Λ`. -/
theorem existsUnique_finalSizeRootWithInit {ι₀ Λ : ℝ} (hι₀ : 0 < ι₀) (hΛ : 0 < Λ) :
    ∃! x_star ∈ Set.Ioo (0 : ℝ) 1, finalSizeRatioFnWithInit ι₀ x_star = Λ :=
  existsUnique_root_of_strictAntiOn (continuousOn_finalSizeRatioFnWithInit hι₀)
    (strictAntiOn_finalSizeRatioFnWithInit hι₀)
    (tendsto_finalSizeRatioFnWithInit_nhdsGT_zero hι₀)
    (tendsto_finalSizeRatioFnWithInit_nhdsLT_one hι₀) hΛ

/-- Unique root `x* ∈ (0, 1)` of `finalSizeRatioFnWithInit ι₀ x* = Λ` for `0 < ι₀` and `0 < Λ`
(defaulting to `1` outside that domain). -/
noncomputable def finalSizeRootWithInit (ι₀ Λ : ℝ) : ℝ := by
  classical
  exact if h : 0 < ι₀ ∧ 0 < Λ then (existsUnique_finalSizeRootWithInit h.1 h.2).exists.choose else 1

/-- Membership `finalSizeRootWithInit ι₀ Λ ∈ (0, 1)` for `0 < ι₀` and `0 < Λ`. -/
theorem finalSizeRootWithInit_mem_Ioo {ι₀ Λ : ℝ} (hι₀ : 0 < ι₀) (hΛ : 0 < Λ) :
    finalSizeRootWithInit ι₀ Λ ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  dsimp only [finalSizeRootWithInit]
  split_ifs with h
  · exact (existsUnique_finalSizeRootWithInit h.1 h.2).exists.choose_spec.1
  · exact absurd ⟨hι₀, hΛ⟩ h

/-- Defining equation `finalSizeRatioFnWithInit ι₀ (finalSizeRootWithInit ι₀ Λ) = Λ` for
`0 < ι₀` and `0 < Λ`. -/
theorem finalSizeRatioFnWithInit_finalSizeRootWithInit {ι₀ Λ : ℝ} (hι₀ : 0 < ι₀) (hΛ : 0 < Λ) :
    finalSizeRatioFnWithInit ι₀ (finalSizeRootWithInit ι₀ Λ) = Λ := by
  classical
  dsimp only [finalSizeRootWithInit]
  split_ifs with h
  · exact (existsUnique_finalSizeRootWithInit h.1 h.2).exists.choose_spec.2
  · exact absurd ⟨hι₀, hΛ⟩ h

/-- `finalSizeRootWithInit ι₀` is strictly decreasing in `Λ` on `(0, ∞)` for `0 < ι₀`. -/
theorem strictAntiOn_finalSizeRootWithInit {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    StrictAntiOn (finalSizeRootWithInit ι₀) (Set.Ioi 0) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt
  have hx₁ := finalSizeRootWithInit_mem_Ioo hι₀ hΛ₁
  have hx₂ := finalSizeRootWithInit_mem_Ioo hι₀ hΛ₂
  have heq₁ := finalSizeRatioFnWithInit_finalSizeRootWithInit hι₀ hΛ₁
  have heq₂ := finalSizeRatioFnWithInit_finalSizeRootWithInit hι₀ hΛ₂
  by_contra hle
  have hG := (strictAntiOn_finalSizeRatioFnWithInit hι₀).antitoneOn hx₁ hx₂ (not_lt.mp hle)
  linarith

/-- Lower bound `x* ≤ S_f / S₀` (equivalently `S₀ * x* ≤ S_f`) on the surviving susceptible
fraction for any global solution with `0 < S₀`, `0 < I₀`, `0 < β`, `0 < k`, and `0 ≤ ρ₀ < 1`,
where `x*` is the unique root of `finalSizeRatioFnWithInit (I₀ / S₀) x* = β * (1 - ρ₀) * S₀ / k`. -/
theorem finalSize_lower_bound_withInit
    {β S₀ I₀ R₀ D₀ ρ₀ k S_f : ℝ} {r d : ℝ → ℝ}
    {m : (ℝ → ℝ) → ℝ → ℝ} {P : ℝ → ℝ} {S I R D ρ : ℝ → ℝ}
    (hsol : IsGlobalAgeIndepEpidemicSolution β S₀ I₀ R₀ D₀ ρ₀ r d m P S I R D ρ)
    (hβ_pos : 0 < β)
    (hr_cont : ContinuousOn r (Set.Ici 0)) (hr_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ r t)
    (hd_cont : ContinuousOn d (Set.Ici 0)) (hd_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ d t)
    (hcond : SubunitaryRecoveryDeathIndep r d)
    (hS₀_pos : 0 < S₀) (hI₀_pos : 0 < I₀) (hR₀ : R₀ = 0) (hD₀ : D₀ = 0)
    (hρ₀ : 0 ≤ ρ₀ ∧ ρ₀ < 1)
    (hPm_cont : ContinuousOn (fun t ↦ P (m I t)) (Set.Ici 0))
    (hk_pos : 0 < k)
    (hPm_ge : ∀ ζ ∈ Set.Ici (0 : ℝ), k ≤ P (m I ζ))
    (hS_tendsto : Filter.Tendsto S Filter.atTop (nhds S_f)) :
    let x_star := finalSizeRootWithInit (I₀ / S₀) (β * (1 - ρ₀) * S₀ / k)
    x_star ∈ Set.Ioo (0 : ℝ) 1 ∧
    finalSizeRatioFnWithInit (I₀ / S₀) x_star = β * (1 - ρ₀) * S₀ / k ∧
    x_star ≤ S_f / S₀ ∧ S₀ * x_star ≤ S_f := by
  have hSf_pos := finalSusceptible_pos hsol hβ_pos.le hr_cont hr_nonneg hd_cont hd_nonneg hcond
    hS₀_pos hI₀_pos.le hR₀ hD₀ ⟨hρ₀.1, hρ₀.2.le⟩ hPm_cont hk_pos hPm_ge hS_tendsto
  obtain ⟨hSf_lt, hratio_le⟩ := finalSize_bound_repaired hsol hβ_pos hr_cont hr_nonneg hd_cont
    hd_nonneg hcond hS₀_pos hI₀_pos hR₀ hD₀ hρ₀ hPm_cont hk_pos hPm_ge hS_tendsto
  have hι₀_pos : 0 < I₀ / S₀ := div_pos hI₀_pos hS₀_pos
  have hΛ_pos : 0 < β * (1 - ρ₀) * S₀ / k :=
    div_pos (mul_pos (mul_pos hβ_pos (sub_pos.mpr hρ₀.2)) hS₀_pos) hk_pos
  have hx_mem : S_f / S₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hSf_pos hS₀_pos, (div_lt_one hS₀_pos).mpr hSf_lt⟩
  have hx_star_mem := finalSizeRootWithInit_mem_Ioo hι₀_pos hΛ_pos
  have hx_star_eq := finalSizeRatioFnWithInit_finalSizeRootWithInit hι₀_pos hΛ_pos
  have hG_eq : finalSizeRatioFnWithInit (I₀ / S₀) (S_f / S₀) =
      S₀ * (Real.log (S₀ / S_f) / (I₀ + S₀ - S_f)) := by
    rw [finalSizeRatioFnWithInit_apply]
    rw [show Real.log (S_f / S₀) = -Real.log (S₀ / S_f) by rw [← inv_div S₀ S_f, Real.log_inv]]
    have h1 : S_f / S₀ - 1 - I₀ / S₀ = -(I₀ + S₀ - S_f) / S₀ := by
      field_simp [hS₀_pos.ne']
      ring
    rw [h1, div_div_eq_mul_div, neg_mul, neg_div_neg_eq, mul_comm (Real.log (S₀ / S_f)) S₀,
      mul_div_assoc]
  have hG_le : finalSizeRatioFnWithInit (I₀ / S₀) (S_f / S₀) ≤
      finalSizeRatioFnWithInit (I₀ / S₀)
        (finalSizeRootWithInit (I₀ / S₀) (β * (1 - ρ₀) * S₀ / k)) := by
    rw [hG_eq, hx_star_eq]
    calc
      S₀ * (Real.log (S₀ / S_f) / (I₀ + S₀ - S_f))
          ≤ S₀ * (β * (1 - ρ₀) / k) := mul_le_mul_of_nonneg_left hratio_le hS₀_pos.le
      _ = β * (1 - ρ₀) * S₀ / k := by ring
  have hle_div : finalSizeRootWithInit (I₀ / S₀) (β * (1 - ρ₀) * S₀ / k) ≤ S_f / S₀ := by
    by_contra hlt
    have hstrict := strictAntiOn_finalSizeRatioFnWithInit hι₀_pos hx_mem hx_star_mem
      (not_le.mp hlt)
    linarith
  exact ⟨hx_star_mem, hx_star_eq, hle_div, (le_div_iff₀' hS₀_pos).mp hle_div⟩

end TranscendentalFinalSize

end Papers.arxiv_2404_00365
