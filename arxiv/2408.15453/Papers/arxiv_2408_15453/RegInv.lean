module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15453.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regularized Inverse Function `ℱ(s)` and Quantitative Error Bounds (`arXiv:2408.15453`, Sec. 2.1)

Formalizes the odd regularized inverse function `ℱ(s) = (1 - exp(-(5 s κ_qsvt)²)) / s`
(Eq. (7) `\label{eq:F}`) on `[-1, -κ_qsvt⁻¹] ∪ [κ_qsvt⁻¹, 1]` (Eq. (8) `\label{eq:interv}`).

## Main results

* `regInv_neg`, `regInv_zero`, `tendsto_regInv_zero`, `continuous_regInv`, `abs_regInv_le`:
  oddness, continuous removable singularity at `0`, and global uniform bound `|ℱ(s)| ≤ 5 κ_qsvt`.
* `regInv_rel_err_eq`, `regInv_rel_err_le`, `regInv_abs_err_le`, `normalizedTarget_err_le`:
  exact relative error `exp(-(5 s κ_qsvt)²)` and uniform bounds `≤ exp(-25)` on `invDomain κ_qsvt`.
* `strictAntiOn_regInv`: strict monotonicity of `ℱ(s)` on `[κ_qsvt⁻¹, ∞)` for `κ_qsvt > 0`.
* `exp_neg_25_gt_ten_pow_neg_11`, `regInv_endpoint_rel_err_gt_ten_pow_neg_12`,
  `regInvParam_rel_err_lt_ten_pow_neg_12_of_six`: formalization-note counterexample showing that
  at `|s| = κ_qsvt⁻¹` the exact relative error is `exp(-25) > 10⁻¹¹ > 10⁻¹²` (whereas the paper
  writes `ε ≤ 10⁻¹²` at `main.tex:258`), together with the sharp `exp(-25) < 1.4 × 10⁻¹¹` bound
  and the width-`c ≥ 6` repair achieving `< 10⁻¹²`.
-/

public section

namespace Papers.arxiv_2408_15453

/-- Bridge `regInv κ = regInvParam 5 κ`. -/
theorem regInv_eq_regInvParam (κ s : ℝ) : regInv κ s = regInvParam 5 κ s := by
  rw [regInv_eq, regInvParam_eq]

/-- Value of `regInvParam` at `s = 0` (matching the continuous limit `0`). -/
@[simp]
theorem regInvParam_zero (c κ : ℝ) : regInvParam c κ 0 = 0 := by
  rw [regInvParam_eq, div_zero]

/-- Value of `ℱ(s)` at `s = 0`. -/
@[simp]
theorem regInv_zero (κ : ℝ) : regInv κ 0 = 0 := by
  rw [regInv_eq_regInvParam, regInvParam_zero]

/-- `regInvParam` is an odd function of `s` (Sec. 2.1, Eq. (7)). -/
theorem regInvParam_neg (c κ s : ℝ) : regInvParam c κ (-s) = -regInvParam c κ s := by
  rw [regInvParam_eq, regInvParam_eq]
  have hsq : (c * (-s) * κ) ^ 2 = (c * s * κ) ^ 2 := by ring
  rw [hsq, div_neg]

/-- `ℱ(s)` is an odd function of `s` (Sec. 2.1, Eq. (7) `\label{eq:F}`). -/
theorem regInv_neg (κ s : ℝ) : regInv κ (-s) = -regInv κ s := by
  simp only [regInv_eq_regInvParam, regInvParam_neg]

/-- `regInvParam c κ s > 0` for `c > 0`, `κ > 0`, `s > 0`. -/
theorem regInvParam_pos_of_pos {c κ s : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hs : 0 < s) :
    0 < regInvParam c κ s := by
  rw [regInvParam_eq]
  have hprod : 0 < c * s * κ := by positivity
  have hexp : Real.exp (-(c * s * κ) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact div_pos (sub_pos.mpr hexp) hs

/-- `ℱ(s) > 0` for `κ > 0` and `s > 0`. -/
theorem regInv_pos_of_pos {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) : 0 < regInv κ s := by
  rw [regInv_eq_regInvParam]
  exact regInvParam_pos_of_pos (by norm_num) hκ hs

/-- Quadratic upper bound `|regInvParam c κ s| ≤ (c * κ)² * |s|` for all `s : ℝ`. -/
theorem abs_regInvParam_le_sq_mul_abs (c κ s : ℝ) :
    |regInvParam c κ s| ≤ (c * κ) ^ 2 * |s| := by
  by_cases hs : s = 0
  · subst hs; simp [regInvParam_zero]
  · rw [regInvParam_eq, abs_div]
    have hnonneg : 0 ≤ 1 - Real.exp (-(c * s * κ) ^ 2) := by
      have : Real.exp (-(c * s * κ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have hle : 1 - Real.exp (-(c * s * κ) ^ 2) ≤ (c * s * κ) ^ 2 := by
      have h1 := Real.add_one_le_exp (-(c * s * κ) ^ 2)
      linarith
    rw [abs_of_nonneg hnonneg, div_le_iff₀ (abs_pos.mpr hs)]
    have hsq : (c * s * κ) ^ 2 = (c * κ) ^ 2 * |s| * |s| := by
      calc (c * s * κ) ^ 2 = (c * κ) ^ 2 * s ^ 2 := by ring
        _ = (c * κ) ^ 2 * |s| ^ 2 := by rw [sq_abs]
        _ = (c * κ) ^ 2 * |s| * |s| := by ring
    linarith

/-- Uniform global bound `|regInvParam c κ s| ≤ c * κ` for `c ≥ 0`, `κ ≥ 0`, and all `s : ℝ`. -/
theorem abs_regInvParam_le {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ) (s : ℝ) :
    |regInvParam c κ s| ≤ c * κ := by
  by_cases hs : s = 0
  · subst hs; rw [regInvParam_zero, abs_zero]; positivity
  · rw [regInvParam_eq, abs_div]
    have hnonneg : 0 ≤ 1 - Real.exp (-(c * s * κ) ^ 2) := by
      have : Real.exp (-(c * s * κ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    rw [abs_of_nonneg hnonneg, div_le_iff₀ (abs_pos.mpr hs)]
    set u := c * |s| * κ
    have hu_sq : (c * s * κ) ^ 2 = u ^ 2 := by
      dsimp only [u]
      calc (c * s * κ) ^ 2 = (c * κ) ^ 2 * s ^ 2 := by ring
        _ = (c * κ) ^ 2 * |s| ^ 2 := by rw [sq_abs]
        _ = (c * |s| * κ) ^ 2 := by ring
    rw [hu_sq]
    have hkey : 1 - Real.exp (-u ^ 2) ≤ u := by
      by_cases h1 : u ≤ 1
      · have hexp := Real.add_one_le_exp (-u ^ 2)
        have hu0 : 0 ≤ u := by dsimp only [u]; positivity
        nlinarith
      · have hexp_pos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
        linarith
    calc 1 - Real.exp (-u ^ 2) ≤ u := hkey
      _ = c * κ * |s| := by dsimp only [u]; ring

/-- Uniform global bound `|ℱ(s)| ≤ 5 * κ_qsvt` for `κ_qsvt ≥ 0` and all `s : ℝ`
(confirming `ℱ` is finite everywhere, including on `[-κ_qsvt⁻¹, κ_qsvt⁻¹]`, Sec. 2.1). -/
theorem abs_regInv_le {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) : |regInv κ s| ≤ 5 * κ := by
  rw [regInv_eq_regInvParam]
  exact abs_regInvParam_le (by norm_num) hκ s

/-- Removable singularity limit `lim_{s → 0} regInvParam c κ s = 0`. -/
theorem tendsto_regInvParam_zero (c κ : ℝ) :
    Filter.Tendsto (regInvParam c κ) (nhds 0) (nhds 0) := by
  refine squeeze_zero_norm (a := fun s ↦ (c * κ) ^ 2 * |s|) (fun s ↦ ?_) ?_
  · exact abs_regInvParam_le_sq_mul_abs c κ s
  · have h : Filter.Tendsto (fun s : ℝ ↦ (c * κ) ^ 2 * |s|) (nhds 0)
        (nhds ((c * κ) ^ 2 * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).continuousAt
    simpa using h

/-- Removable singularity limit `lim_{s → 0} ℱ(s) = 0`. -/
theorem tendsto_regInv_zero (κ : ℝ) : Filter.Tendsto (regInv κ) (nhds 0) (nhds 0) := by
  have hfun : regInv κ = regInvParam 5 κ := funext (regInv_eq_regInvParam κ)
  rw [hfun]
  exact tendsto_regInvParam_zero 5 κ

/-- `regInvParam c κ` is continuous on all of `ℝ`. -/
theorem continuous_regInvParam (c κ : ℝ) : Continuous (regInvParam c κ) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, regInvParam_zero]
    exact tendsto_regInvParam_zero c κ
  · have hEq : regInvParam c κ = fun t ↦ (1 - Real.exp (-(c * t * κ) ^ 2)) / t := by
      funext t; exact regInvParam_eq c κ t
    rw [hEq]
    have hnum : Continuous fun t : ℝ ↦ 1 - Real.exp (-(c * t * κ) ^ 2) := by
      fun_prop
    exact hnum.continuousAt.div continuousAt_id hs

/-- `ℱ(s)` is continuous on all of `ℝ` (Sec. 2.1, `main.tex:263`). -/
theorem continuous_regInv (κ : ℝ) : Continuous (regInv κ) := by
  have hfun : regInv κ = regInvParam 5 κ := funext (regInv_eq_regInvParam κ)
  rw [hfun]
  exact continuous_regInvParam 5 κ

/-- Exact pointwise residual `regInvParam c κ s - s⁻¹ = -exp(-(c s κ)²) / s` for `s ≠ 0`. -/
theorem regInvParam_sub_inv {c κ s : ℝ} (hs : s ≠ 0) :
    regInvParam c κ s - s⁻¹ = -Real.exp (-(c * s * κ) ^ 2) / s := by
  rw [regInvParam_eq]
  field_simp [hs]
  ring

/-- Exact pointwise residual `ℱ(s) - s⁻¹ = -exp(-(5 s κ)²) / s` for `s ≠ 0`. -/
theorem regInv_sub_inv {κ s : ℝ} (hs : s ≠ 0) :
    regInv κ s - s⁻¹ = -Real.exp (-(5 * s * κ) ^ 2) / s := by
  rw [regInv_eq_regInvParam]
  exact regInvParam_sub_inv hs

/-- Exact relative error `|regInvParam c κ s - s⁻¹| / |s⁻¹| = exp(-(c s κ)²)` for `s ≠ 0`. -/
theorem regInvParam_rel_err_eq {c κ s : ℝ} (hs : s ≠ 0) :
    |regInvParam c κ s - s⁻¹| / |s⁻¹| = Real.exp (-(c * s * κ) ^ 2) := by
  rw [regInvParam_sub_inv hs, abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_inv]
  field_simp [abs_ne_zero.mpr hs]

/-- Exact relative error `|ℱ(s) - s⁻¹| / |s⁻¹| = exp(-(5 s κ)²)` for `s ≠ 0`
(Sec. 2.1, Fig. 2b & Eq. (7)). -/
theorem regInv_rel_err_eq {κ s : ℝ} (hs : s ≠ 0) :
    |regInv κ s - s⁻¹| / |s⁻¹| = Real.exp (-(5 * s * κ) ^ 2) := by
  rw [regInv_eq_regInvParam]
  exact regInvParam_rel_err_eq hs

/-- Points in `invDomain κ` (for `0 ≤ κ`) satisfy `κ⁻¹ ≤ |s|` and `|s| ≤ 1`. -/
theorem inv_le_abs_of_mem_invDomain {κ s : ℝ} (hκ : 0 ≤ κ) (hs : s ∈ invDomain κ) :
    κ⁻¹ ≤ |s| ∧ |s| ≤ 1 := by
  have hinv_nonneg : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ
  rw [mem_invDomain_iff] at hs
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · exact le_trans (by linarith) (neg_le_abs s)
    · rw [abs_le]; constructor <;> linarith
  · constructor
    · exact le_trans h1 (le_abs_self s)
    · rw [abs_le]; constructor <;> linarith

/-- Uniform relative-error bound `|regInvParam c κ s - s⁻¹| / |s⁻¹| ≤ exp(-c²)` on
`invDomain κ` for `κ > 0`. -/
theorem regInvParam_rel_err_le {c κ s : ℝ} (hκ : 0 < κ) (hs : s ∈ invDomain κ) :
    |regInvParam c κ s - s⁻¹| / |s⁻¹| ≤ Real.exp (-c ^ 2) := by
  have hdom := inv_le_abs_of_mem_invDomain hκ.le hs
  have hs_abs_pos : 0 < |s| := lt_of_lt_of_le (inv_pos.mpr hκ) hdom.1
  have hs_ne : s ≠ 0 := abs_pos.mp hs_abs_pos
  rw [regInvParam_rel_err_eq hs_ne, Real.exp_le_exp]
  have h1 : 1 ≤ |s| * κ := by
    have := mul_le_mul_of_nonneg_right hdom.1 hκ.le
    rwa [inv_mul_cancel₀ hκ.ne'] at this
  have hsq : 1 ≤ (s * κ) ^ 2 := by
    have : 1 ≤ (|s| * κ) ^ 2 := by nlinarith
    simpa [mul_pow, sq_abs] using this
  have hcsq : c ^ 2 ≤ (c * s * κ) ^ 2 := by
    have : (c * s * κ) ^ 2 = c ^ 2 * (s * κ) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg c]
  linarith

/-- Uniform relative-error bound `|ℱ(s) - s⁻¹| / |s⁻¹| ≤ exp(-25)` on
`[-1, -κ_qsvt⁻¹] ∪ [κ_qsvt⁻¹, 1]` (sharp bound for Sec. 2.1, Eqs. (7)–(8)). -/
theorem regInv_rel_err_le {κ s : ℝ} (hκ : 0 < κ) (hs : s ∈ invDomain κ) :
    |regInv κ s - s⁻¹| / |s⁻¹| ≤ Real.exp (-25) := by
  rw [regInv_eq_regInvParam]
  have h := regInvParam_rel_err_le (c := 5) hκ hs
  have h25 : (-(5 : ℝ) ^ 2) = -25 := by norm_num
  rwa [h25] at h

/-- Uniform absolute-error bound `|ℱ(s) - s⁻¹| ≤ κ_qsvt · exp(-25)` on `invDomain κ_qsvt`. -/
theorem regInv_abs_err_le {κ s : ℝ} (hκ : 0 < κ) (hs : s ∈ invDomain κ) :
    |regInv κ s - s⁻¹| ≤ κ * Real.exp (-25) := by
  have hdom := inv_le_abs_of_mem_invDomain hκ.le hs
  have hs_abs_pos : 0 < |s| := lt_of_lt_of_le (inv_pos.mpr hκ) hdom.1
  have hrel := regInv_rel_err_le hκ hs
  rw [div_le_iff₀ (abs_pos.mpr (inv_ne_zero (abs_pos.mp hs_abs_pos)))] at hrel
  have hinv_le : |s⁻¹| ≤ κ := by
    rw [abs_inv]
    exact (inv_le_comm₀ hs_abs_pos hκ).mpr hdom.1
  calc |regInv κ s - s⁻¹| ≤ Real.exp (-25) * |s⁻¹| := hrel
    _ ≤ Real.exp (-25) * κ := by gcongr
    _ = κ * Real.exp (-25) := mul_comm _ _

/-- Uniform error bound `|normalizedTarget η κ s - (η / κ) * s⁻¹| ≤ |η| * exp(-25)` on
`invDomain κ` (Sec. 2.2, `main.tex:285`). -/
theorem normalizedTarget_err_le {η κ s : ℝ} (hκ : 0 < κ) (hs : s ∈ invDomain κ) :
    |normalizedTarget η κ s - η / κ * s⁻¹| ≤ |η| * Real.exp (-25) := by
  rw [normalizedTarget_eq]
  have hrew : η * regInv κ s / κ - η / κ * s⁻¹ = (η / κ) * (regInv κ s - s⁻¹) := by ring
  rw [hrew, abs_mul, abs_div, abs_of_pos hκ]
  calc |η| / κ * |regInv κ s - s⁻¹|
      ≤ |η| / κ * (κ * Real.exp (-25)) := by
        gcongr
        exact regInv_abs_err_le hκ hs
    _ = |η| * Real.exp (-25) := by field_simp [hκ.ne']

/-- Auxiliary bound `(2 u² + 1) exp(-u²) < 1` for `2 < u²`. -/
private lemma two_mul_sq_add_one_mul_exp_neg_sq_lt_one {u : ℝ} (hu : 2 < u ^ 2) :
    (2 * u ^ 2 + 1) * Real.exp (-u ^ 2) < 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := u ^ 2) (sq_nonneg u) 3
  have hexp_gt : 2 * u ^ 2 + 1 < Real.exp (u ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    nlinarith
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (u ^ 2) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_lt_one hpos]
  exact hexp_gt

/-- Derivative of `regInv κ` at `s ≠ 0`. -/
theorem hasDerivAt_regInv {κ s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (regInv κ)
      (((2 * (5 * s * κ) ^ 2 + 1) * Real.exp (-(5 * s * κ) ^ 2) - 1) / s ^ 2) s := by
  have hfun : regInv κ = fun t ↦ (1 - Real.exp (-(5 * t * κ) ^ 2)) / t := by
    funext t; exact regInv_eq κ t
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ 5 * t * κ) (5 * κ) s := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have := (h0.const_mul (5 : ℝ)).mul_const κ
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ ↦ -(5 * t * κ) ^ 2) (-(2 * (5 * s * κ) * (5 * κ))) s := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (5 * t * κ) ^ 2) (2 * (5 * s * κ) ^ 1 * (5 * κ)) s :=
      h1.pow 2
    have hneg : HasDerivAt (fun t : ℝ ↦ -((5 * t * κ) ^ 2))
        (-(2 * (5 * s * κ) ^ 1 * (5 * κ))) s := hsq.neg
    simpa [pow_one] using hneg
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(5 * t * κ) ^ 2))
      (2 * (5 * s * κ) * (5 * κ) * Real.exp (-(5 * s * κ) ^ 2)) s := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(5 * t * κ) ^ 2))
        (Real.exp (-(5 * s * κ) ^ 2) * (-(2 * (5 * s * κ) * (5 * κ)))) s := h2.exp
    have hsub := (hasDerivAt_const s (1 : ℝ)).sub hexp
    have hd : 0 - Real.exp (-(5 * s * κ) ^ 2) * -(2 * (5 * s * κ) * (5 * κ)) =
        2 * (5 * s * κ) * (5 * κ) * Real.exp (-(5 * s * κ) ^ 2) := by ring
    rwa [hd] at hsub
  have hq : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-(5 * t * κ) ^ 2)) / t)
      ((2 * (5 * s * κ) * (5 * κ) * Real.exp (-(5 * s * κ) ^ 2) * s -
        (1 - Real.exp (-(5 * s * κ) ^ 2)) * 1) / s ^ 2) s :=
    h3.div (hasDerivAt_id s) hs
  have hd : (2 * (5 * s * κ) * (5 * κ) * Real.exp (-(5 * s * κ) ^ 2) * s -
      (1 - Real.exp (-(5 * s * κ) ^ 2)) * 1) / s ^ 2 =
      ((2 * (5 * s * κ) ^ 2 + 1) * Real.exp (-(5 * s * κ) ^ 2) - 1) / s ^ 2 := by ring
  rwa [hd] at hq

/-- `ℱ(s)` is strictly decreasing on `[κ_qsvt⁻¹, ∞)` for `κ_qsvt > 0`
(used in Sec. 4.1 to identify the extreme singular values of `A_ℱ`). -/
theorem strictAntiOn_regInv {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (regInv κ) (Set.Ici κ⁻¹) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici κ⁻¹) (continuous_regInv κ).continuousOn ?_
  intro s hs
  rw [interior_Ici] at hs
  have hs_pos : 0 < s := lt_trans (inv_pos.mpr hκ) hs
  rw [(hasDerivAt_regInv hs_pos.ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hs_pos)
  have hsk : 1 < s * κ := by
    have := mul_lt_mul_of_pos_right hs hκ
    rwa [inv_mul_cancel₀ hκ.ne'] at this
  have hu : 2 < (5 * s * κ) ^ 2 := by nlinarith
  have hlt := two_mul_sq_add_one_mul_exp_neg_sq_lt_one hu
  linarith

/-! ### Formalization Note 1: Exact Error Bound vs. `ε ≤ 10⁻¹²` at `main.tex:258` -/

/-- Exact lower bound `10⁻¹¹ < exp(-25)` (and hence `10⁻¹² < exp(-25)`). -/
theorem exp_neg_25_gt_ten_pow_neg_11 : (10 : ℝ) ^ (-11 : ℤ) < Real.exp (-25) := by
  have he : Real.exp 1 < 11 / 4 := by
    have := Real.exp_one_lt_d9
    linarith
  have h25 : Real.exp 25 < (10 : ℝ) ^ (11 : ℕ) := by
    have hexp25 : Real.exp 25 = (Real.exp 1) ^ (25 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp25]
    have hpow : (Real.exp 1) ^ (25 : ℕ) < (11 / 4 : ℝ) ^ (25 : ℕ) :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hnum : (11 / 4 : ℝ) ^ (25 : ℕ) < (10 : ℝ) ^ (11 : ℕ) := by norm_num
    exact lt_trans hpow hnum
  have h11 : (10 : ℝ) ^ (-11 : ℤ) = ((10 : ℝ) ^ (11 : ℕ))⁻¹ := by norm_num
  rw [h11, Real.exp_neg]
  exact inv_strictAnti₀ (Real.exp_pos 25) h25

/-- `10⁻¹² < exp(-25)`. -/
theorem exp_neg_25_gt_ten_pow_neg_12 : (10 : ℝ) ^ (-12 : ℤ) < Real.exp (-25) := by
  have h11 : (10 : ℝ) ^ (-12 : ℤ) < (10 : ℝ) ^ (-11 : ℤ) := by norm_num
  exact lt_trans h11 exp_neg_25_gt_ten_pow_neg_11

/-- Tight upper bound `exp(-25) < 1.4 × 10⁻¹¹` (the true accuracy of `ℱ(s)` at `|s| = κ_qsvt⁻¹`). -/
theorem exp_neg_25_lt_fourteen_ten_pow_neg_12 :
    Real.exp (-25) < 14 * (10 : ℝ) ^ (-12 : ℤ) := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h25 : (10 : ℝ) ^ (12 : ℕ) / 14 < Real.exp 25 := by
    have hexp25 : Real.exp 25 = (Real.exp 1) ^ (25 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp25]
    have hpow : (2718 / 1000 : ℝ) ^ (25 : ℕ) < (Real.exp 1) ^ (25 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (10 : ℝ) ^ (12 : ℕ) / 14 < (2718 / 1000 : ℝ) ^ (25 : ℕ) := by norm_num
    exact lt_trans hnum hpow
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (12 : ℕ) / 14 := by positivity
  have hinv := inv_strictAnti₀ hpos h25
  have hrhs : ((10 : ℝ) ^ (12 : ℕ) / 14)⁻¹ = 14 * (10 : ℝ) ^ (-12 : ℤ) := by norm_num
  rwa [hrhs] at hinv

/-- **Formalization Note 1 (counterexample to `ε ≤ 10⁻¹²`, `main.tex:251-258`):**
For every `κ ≥ 1`, the endpoint `s = κ⁻¹` lies in `invDomain κ = [-1, -κ⁻¹] ∪ [κ⁻¹, 1]`,
yet the relative error, absolute error, and `η_qsvt = 0.125` normalized error of `ℱ(s)` all
strictly exceed `10⁻¹²` (since `exp(-25) > 10⁻¹¹` and `0.125 · exp(-25) > 1.25 × 10⁻¹²`). -/
theorem regInv_endpoint_rel_err_gt_ten_pow_neg_12 {κ : ℝ} (hκ : 1 ≤ κ) :
    κ⁻¹ ∈ invDomain κ ∧
      (10 : ℝ) ^ (-12 : ℤ) < |regInv κ κ⁻¹ - (κ⁻¹)⁻¹| / |(κ⁻¹)⁻¹| ∧
      (10 : ℝ) ^ (-12 : ℤ) < |regInv κ κ⁻¹ - (κ⁻¹)⁻¹| ∧
      (10 : ℝ) ^ (-12 : ℤ) <
        |normalizedTarget etaQSVTDefault κ κ⁻¹ - etaQSVTDefault / κ * (κ⁻¹)⁻¹| := by
  have hκ_pos : 0 < κ := by linarith
  have hinv_le : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  have hmem : κ⁻¹ ∈ invDomain κ := (mem_invDomain_iff κ κ⁻¹).mpr (Or.inr ⟨le_rfl, hinv_le⟩)
  have hne : κ⁻¹ ≠ 0 := inv_ne_zero hκ_pos.ne'
  have hrel_eq : |regInv κ κ⁻¹ - (κ⁻¹)⁻¹| / |(κ⁻¹)⁻¹| = Real.exp (-25) := by
    rw [regInv_rel_err_eq hne]
    congr 1
    have hmul : 5 * κ⁻¹ * κ = 5 := by field_simp [hκ_pos.ne']
    rw [hmul]; norm_num
  have habs_eq : |regInv κ κ⁻¹ - (κ⁻¹)⁻¹| = κ * Real.exp (-25) := by
    rw [regInv_sub_inv hne, abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_inv,
      abs_of_pos hκ_pos, div_inv_eq_mul, mul_comm]
    congr 2
    have hmul : 5 * κ⁻¹ * κ = 5 := by field_simp [hκ_pos.ne']
    rw [hmul]; norm_num
  have hnorm_eq :
      |normalizedTarget etaQSVTDefault κ κ⁻¹ - etaQSVTDefault / κ * (κ⁻¹)⁻¹| =
        (1 / 8 : ℝ) * Real.exp (-25) := by
    rw [normalizedTarget_eq, etaQSVTDefault_eq]
    have hrew : (1 / 8 : ℝ) * regInv κ κ⁻¹ / κ - 1 / 8 / κ * (κ⁻¹)⁻¹ =
        (1 / 8 / κ) * (regInv κ κ⁻¹ - (κ⁻¹)⁻¹) := by ring
    rw [hrew, abs_mul, habs_eq, abs_of_pos (by positivity : (0 : ℝ) < 1 / 8 / κ)]
    field_simp [hκ_pos.ne']
  have h11 := exp_neg_25_gt_ten_pow_neg_11
  refine ⟨hmem, ?_, ?_, ?_⟩
  · rw [hrel_eq]; exact exp_neg_25_gt_ten_pow_neg_12
  · rw [habs_eq]
    have : Real.exp (-25) ≤ κ * Real.exp (-25) := by nlinarith [Real.exp_pos (-25)]
    exact lt_of_lt_of_le exp_neg_25_gt_ten_pow_neg_12 this
  · rw [hnorm_eq]
    have h12 : (10 : ℝ) ^ (-12 : ℤ) < (1 / 8 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) := by norm_num
    have h11' : (1 / 8 : ℝ) * (10 : ℝ) ^ (-11 : ℤ) < (1 / 8 : ℝ) * Real.exp (-25) := by
      gcongr
    exact lt_trans h12 h11'

/-- Sharp repair for Formalization Note 1: increasing the Gaussian width parameter from `5` to
any `c ≥ 6` guarantees relative error `< 10⁻¹²` uniformly across `invDomain κ`. -/
theorem regInvParam_rel_err_lt_ten_pow_neg_12_of_six {c κ s : ℝ}
    (hc : 6 ≤ c) (hκ : 0 < κ) (hs : s ∈ invDomain κ) :
    |regInvParam c κ s - s⁻¹| / |s⁻¹| < (10 : ℝ) ^ (-12 : ℤ) := by
  have hrel := regInvParam_rel_err_le (c := c) hκ hs
  have hc36 : Real.exp (-c ^ 2) ≤ Real.exp (-36) := Real.exp_le_exp.mpr (by nlinarith)
  have he : (27 / 10 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h36 : (10 : ℝ) ^ (12 : ℕ) < Real.exp 36 := by
    have hexp36 : Real.exp 36 = (Real.exp 1) ^ (36 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp36]
    have hpow : (27 / 10 : ℝ) ^ (36 : ℕ) < (Real.exp 1) ^ (36 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hnum : (10 : ℝ) ^ (12 : ℕ) < (27 / 10 : ℝ) ^ (36 : ℕ) := by norm_num
    exact lt_trans hnum hpow
  have hlt : Real.exp (-36) < (10 : ℝ) ^ (-12 : ℤ) := by
    have h12 : (10 : ℝ) ^ (-12 : ℤ) = ((10 : ℝ) ^ (12 : ℕ))⁻¹ := by norm_num
    rw [h12, Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) h36
  exact lt_of_le_of_lt (le_trans hrel hc36) hlt

end Papers.arxiv_2408_15453
