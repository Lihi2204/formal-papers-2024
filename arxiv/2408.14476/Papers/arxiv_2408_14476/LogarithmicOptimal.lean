module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassili N. Kolokoltsov, Egor M. Dranov,
   Denis E. Piskun, "A new approach to the theory of optimal income tax", arXiv:2408.14476 (v1),
   https://arxiv.org/abs/2408.14476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14476.LogarithmicUtility

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Tax Rate and Certified Benchmarks Under Logarithmic Utility

Formalization of the monotonicity of utility standard deviation (Fig. 3), location of the unique
optimal tax rate (line 665, Fig. 2), and two-criteria mean-standard-deviation optimum (line 688,
Fig. 4) for `A = 1, s = 10^12` in Section 5 (`\label{seclogut}`, lines 654–689) of Vassili N.
Kolokoltsov, Egor M. Dranov, and Denis E. Piskun, *"A new approach to the theory of optimal income
tax"* (`arXiv:2408.14476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `logG₂_one_zero`, `logG₂_one_one`, `strictMonoOn_logG₂_one`: boundary values `G₂(1, 0) = 0`,
  `G₂(1, 1) = 1`, and strict monotonicity of `β ↦ G₂(1, β)` on `[0, 1]` (Fig. 3).
* `logExpectedUtilityCurve_one_max_bounds`: enclosure `0.6137 < β_max < 0.6139` of the unique
  global maximizer and `|U(1, 0.6138, 10^12) - 25.4788| < 1e-4` (line 665, Fig. 2).
* `logTwoCriteriaObj`, `logTwoCriteriaObj_one_benchmark`: two-criteria objective
  `V = U - c * σ_u` and certified bounds `|U(1, 0.427, 10^12) - 25.428| < 1e-3`,
  `|G₂(1, 0.427) - 0.188| < 1e-3`, and `V(1, 1, 10^12, 0.6138) < V(1, 1, 10^12, 0.427)`
  (line 688, Fig. 4).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ProbabilityTheory Topology ENNReal Interval

namespace Papers.arxiv_2408_14476

/-! ### Monotonicity of Utility Standard Deviation and Benchmarks (`A = 1`, `s = 10^12`) -/

/-- At zero retention rate `β = 0`, the standard deviation `G₂(1, 0)` vanishes (Fig. 3). -/
theorem logG₂_one_zero : logG₂ 1 0 = 0 := by simp [logG₂_def]

/-- At full retention rate `β = 1`, the standard deviation `G₂(1, 1)` equals `1` (Fig. 3). -/
theorem logG₂_one_one : logG₂ 1 1 = 1 := by simp [logG₂_def]

private noncomputable def logVarM (x : ℝ) : ℝ := (1 / x) * ∫ t in (1 : ℝ)..x, logIntegrand 1 t
private noncomputable def logVarS (x : ℝ) : ℝ := (1 / x) * ∫ t in (1 : ℝ)..x, (logIntegrand 1 t) ^ 2
private noncomputable def logVarV (x : ℝ) : ℝ := logVarS x - (logVarM x) ^ 2
private noncomputable def logVarD (x : ℝ) : ℝ := 1 - (1 + 2 * Real.log ((x + 1) / 2)) / x

private lemma pos_of_mem_uIcc_one {x t : ℝ} (hx : 0 < x) (ht : t ∈ Set.uIcc 1 x) : 0 < t :=
  (Set.mem_uIcc.mp ht).elim (fun h ↦ zero_lt_one.trans_le h.1) (fun h ↦ hx.trans_le h.1)

private lemma logIntegrand_one_eq {t : ℝ} (ht : 0 < t) :
    logIntegrand 1 t = 2 * Real.log ((t + 1) / 2) - Real.log t := by
  have ht1 : 0 < t + 1 := by linarith
  simp only [logIntegrand_def, kConst_def, Real.log_one, add_comm 1 t,
    Real.log_div ht1.ne' (two_ne_zero (α := ℝ))]; norm_num; ring

private lemma logVarM_eq {x : ℝ} (hx : 0 < x) :
    logVarM x = 2 * ((x + 1) / x) * Real.log ((x + 1) / 2) - Real.log x - 1 + 1 / x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1x : 1 + 1 / (1 / x) = x + 1 := by field_simp [hx.ne']; exact add_comm 1 x
  have hlog_inv : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  rw [show logVarM x = logF₁ 1 (1 / x) by simp [logVarM, logF₁_def],
    logF₁_eq zero_lt_one (one_div_pos.mpr hx)]
  simp only [kConst_def, Real.log_one, h1x, hlog_inv, Real.log_div hx1.ne' (two_ne_zero (α := ℝ))]
  field_simp [hx.ne']; norm_num; ring

private lemma logIntegrand_one_sub_logVarM {x : ℝ} (hx : 0 < x) :
    logIntegrand 1 x - logVarM x = logVarD x := by
  rw [logIntegrand_one_eq hx, logVarM_eq hx, logVarD]; field_simp [hx.ne']; ring

private lemma hasDerivAt_logHalfPlusOne {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 1 + 2 * Real.log ((t + 1) / 2)) (2 / (x + 1)) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id' x).add_const 1).div_const 2
  convert ((h1.log (by positivity)).const_mul 2).const_add 1 using 1; field_simp [hx1.ne']

private lemma hasDerivAt_logVarD {x : ℝ} (hx : 0 < x) :
    HasDerivAt logVarD ((1 + 2 * Real.log ((x + 1) / 2) - 2 * x / (x + 1)) / x ^ 2) x := by
  have hx1 : 0 < x + 1 := by linarith
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub
    ((hasDerivAt_logHalfPlusOne hx).fun_div (hasDerivAt_id' x) hx.ne') using 1
  · ext t; simp [logVarD]
  · field_simp [hx.ne', hx1.ne']; ring

private lemma logVarD_one : logVarD 1 = 0 := by simp only [logVarD]; norm_num

private lemma strictMonoOn_logVarD : StrictMonoOn logVarD (Set.Ici 1) := by
  let numD : ℝ → ℝ := fun x ↦ 1 + 2 * Real.log ((x + 1) / 2) - 2 * x / (x + 1)
  have hnum_deriv : ∀ x : ℝ, 0 < x → HasDerivAt numD (2 * x / (x + 1) ^ 2) x := by
    intro x hx; have hx1 : 0 < x + 1 := by linarith
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t / (t + 1)) (2 / (x + 1) ^ 2) x := by
      convert (((hasDerivAt_id' x).const_mul 2).fun_div ((hasDerivAt_id' x).add_const 1) hx1.ne')
        using 1; field_simp [hx1.ne']; ring
    convert (hasDerivAt_logHalfPlusOne hx).fun_sub hd2 using 1; field_simp [hx1.ne']; ring
  have hnum_mono : StrictMonoOn numD (Set.Ici 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun x hx ↦ (hnum_deriv x (by linarith [show 1 ≤ x from hx])).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx
                     exact (hnum_deriv x (by linarith [show 1 < x from hx])).hasDerivWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; have hx1 : 1 < x := hx; positivity)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun x hx ↦
      (hasDerivAt_logVarD (by linarith [show 1 ≤ x from hx])).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx
                   exact (hasDerivAt_logVarD (by linarith [show 1 < x from hx])).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ici] at hx; have hx1 : (1 : ℝ) < x := hx
  have hnum_pos : 0 < numD x := by
    have h0 : numD 1 = 0 := by simp [numD]; norm_num
    rw [← h0]; exact hnum_mono le_rfl hx1.le hx1
  dsimp only [numD] at hnum_pos; exact div_pos hnum_pos (sq_pos_of_pos (by linarith))

private lemma logVarD_mem_Ioo {x : ℝ} (hx : 1 < x) : logVarD x ∈ Set.Ioo 0 1 := by
  refine ⟨by rw [← logVarD_one]; exact strictMonoOn_logVarD le_rfl hx.le hx, ?_⟩
  simp only [logVarD, sub_lt_self_iff]
  have : 0 < Real.log ((x + 1) / 2) := Real.log_pos (by linarith); positivity

private lemma hasDerivAt_logIntegrand_one {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logIntegrand 1) (2 / (1 + t) - 1 / t) t := by
  have ht1 : 0 < 1 + t := by linarith
  have hd1t : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
  have hd1 : HasDerivAt (fun x : ℝ ↦ kConst 1 + 2 * Real.log (1 + x)) (2 / (1 + t)) t := by
    convert ((hd1t.log ht1.ne').const_mul 2).const_add (kConst 1) using 1; ring
  convert hd1.fun_sub (Real.hasDerivAt_log ht.ne') using 1
  · ext x; simp only [logIntegrand_def]; norm_num
  · rw [one_div]

private lemma hasDerivAt_mul_logVarV {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ t * logVarV t) ((logVarD x) ^ 2) x := by
  have hcont_ioi : ContinuousOn (logIntegrand 1) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_logIntegrand_one ht).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (logIntegrand 1) (Set.uIcc 1 x) :=
    hcont_ioi.mono (fun _ ht ↦ pos_of_mem_uIcc_one hx ht)
  have hI1 : HasDerivAt (fun u ↦ ∫ t in (1 : ℝ)..u, logIntegrand 1 t) (logIntegrand 1 x) x :=
    intervalIntegral.integral_hasDerivAt_right hcont1.intervalIntegrable
      (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi (x := x) hx)
      (hasDerivAt_logIntegrand_one hx).continuousAt
  have hI2 : HasDerivAt (fun u ↦ ∫ t in (1 : ℝ)..u, (logIntegrand 1 t) ^ 2)
      ((logIntegrand 1 x) ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont1.pow 2).intervalIntegrable
      ((hcont_ioi.pow 2).stronglyMeasurableAtFilter isOpen_Ioi (x := x) hx)
      ((hasDerivAt_logIntegrand_one hx).continuousAt.pow 2)
  have hM : HasDerivAt logVarM ((logIntegrand 1 x - logVarM x) / x) x := by
    convert hI1.fun_div (hasDerivAt_id' x) hx.ne' using 1
    · ext t; simp [logVarM, div_eq_mul_inv, mul_comm]
    · simp only [logVarM]; field_simp [hx.ne']
  have hprod : HasDerivAt (fun t ↦ t * (logVarM t) ^ 2)
      ((logVarM x) ^ 2 + x * (2 * logVarM x * ((logIntegrand 1 x - logVarM x) / x))) x := by
    convert (hasDerivAt_id' x).fun_mul (hM.fun_mul hM) using 1
    · ext t; simp [sq]
    · ring
  refine (hI2.fun_sub hprod).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have ht0 : 0 < t := ht; simp only [logVarV, logVarS]; field_simp [ht0.ne']
  · rw [← logIntegrand_one_sub_logVarM hx]; field_simp [hx.ne']; ring

private lemma mul_logVarV_eq_integral {x : ℝ} (hx : 1 ≤ x) :
    x * logVarV x = ∫ t in (1 : ℝ)..x, (logVarD t) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hcontD : ContinuousOn (fun t ↦ (logVarD t) ^ 2) (Set.uIcc 1 x) := fun t ht ↦
    ((hasDerivAt_logVarD (pos_of_mem_uIcc_one hx0 ht)).continuousAt.pow 2).continuousWithinAt
  have h0 : 1 * logVarV 1 = 0 := by simp [logVarV, logVarS, logVarM]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_mul_logVarV (pos_of_mem_uIcc_one hx0 ht)) hcontD.intervalIntegrable
  linarith

private lemma logVarV_le_sq_logVarD {x : ℝ} (hx : 1 < x) :
    0 < logVarV x ∧ logVarV x < (logVarD x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hD_mem := logVarD_mem_Ioo hx
  have hcontD : ContinuousOn (fun t ↦ (logVarD t) ^ 2) (Set.Icc 1 x) := fun t ht ↦
    ((hasDerivAt_logVarD (by linarith [ht.1])).continuousAt.pow 2).continuousWithinAt
  have hpos_int : 0 < ∫ t in (1 : ℝ)..x, (logVarD t) ^ 2 :=
    intervalIntegral.integral_pos hx hcontD (fun t _ ↦ sq_nonneg _)
      ⟨x, ⟨hx.le, le_rfl⟩, sq_pos_of_pos hD_mem.1⟩
  have hle_int : ∫ t in (1 : ℝ)..x, (logVarD t) ^ 2 ≤ (x - 1) * (logVarD x) ^ 2 := by
    have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx.le
      (hcontD.intervalIntegrable_of_Icc hx.le) intervalIntegrable_const (fun t ht ↦ by
        have h0 : 0 ≤ logVarD t := by
          rw [← logVarD_one]; exact strictMonoOn_logVarD.monotoneOn le_rfl ht.1 ht.1
        exact sq_le_sq' (by linarith [hD_mem.1])
          (strictMonoOn_logVarD.monotoneOn ht.1 (le_trans (le_refl 1) hx.le) ht.2))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hi
  rw [← mul_logVarV_eq_integral hx.le] at hpos_int hle_int
  refine ⟨pos_of_mul_pos_right hpos_int hx0.le, ?_⟩; nlinarith [hD_mem.1]

private lemma hasDerivAt_logVarV {x : ℝ} (hx : 0 < x) :
    HasDerivAt logVarV (((logVarD x) ^ 2 - logVarV x) / x) x := by
  refine ((hasDerivAt_mul_logVarV hx).fun_div (hasDerivAt_id' x) hx.ne').congr_of_eventuallyEq ?_
    |>.congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have ht0 : 0 < t := ht; field_simp [ht0.ne']
  · field_simp [hx.ne']

private lemma strictMonoOn_logVarV : StrictMonoOn logVarV (Set.Ioi 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 1)
    (fun x hx ↦ (hasDerivAt_logVarV (zero_lt_one.trans hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx
                   exact (hasDerivAt_logVarV (zero_lt_one.trans hx)).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioi] at hx
                   exact div_pos (sub_pos.mpr (logVarV_le_sq_logVarD hx).2) (zero_lt_one.trans hx))

private lemma logG₂_one_eq_sqrt_logVarV {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    logG₂ 1 β = Real.sqrt (logVarV (1 / logBudgetRatio 1 β)) := by
  rw [logG₂_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hβ0 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hβ1 h)), logF₂_def]
  simp only [logVarV, logVarS, logVarM, logF₁_def, div_one, one_div_one_div]

private lemma strictAntiOn_logBudgetRatio_one : StrictAntiOn (logBudgetRatio 1) (Set.Ioo 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt; have hβ₁0 : 0 < β₁ := hβ₁.1; have hβ₂0 : 0 < β₂ := hβ₂.1
  rw [logBudgetRatio_eq_div zero_lt_one hβ₁0 hβ₁.2, logBudgetRatio_eq_div zero_lt_one hβ₂0 hβ₂.2]
  have hr₁ : 0 < Real.sqrt ((1 + 1) * β₁ * (2 + (1 - 1) * β₁)) := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : 0 < Real.sqrt ((1 + 1) * β₂ * (2 + (1 - 1) * β₂)) := Real.sqrt_pos.mpr (by positivity)
  have hr_lt : Real.sqrt ((1 + 1) * β₁ * (2 + (1 - 1) * β₁)) <
      Real.sqrt ((1 + 1) * β₂ * (2 + (1 - 1) * β₂)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [hβ₁.2, hβ₂.2]

/-- For `A = 1`, the utility standard deviation `β ↦ logG₂ 1 β` is strictly increasing on
`[0, 1]` from `logG₂ 1 0 = 0` to `logG₂ 1 1 = 1` (Fig. 3). -/
theorem strictMonoOn_logG₂_one : StrictMonoOn (logG₂ 1) (Set.Icc 0 1) := by
  have h_ioo : ∀ β ∈ Set.Ioo (0 : ℝ) 1, logG₂ 1 β ∈ Set.Ioo 0 1 := by
    intro β hβ; have hσ := logBudgetRatio_mem_Ioo zero_lt_one hβ.1 hβ.2
    have hx : 1 < 1 / logBudgetRatio 1 β := one_lt_one_div hσ.1 hσ.2
    have hV := logVarV_le_sq_logVarD hx; have hD := logVarD_mem_Ioo hx
    rw [logG₂_one_eq_sqrt_logVarV hβ.1 hβ.2]
    exact ⟨Real.sqrt_pos.mpr hV.1, (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith [hD.1, hD.2])⟩
  have h_mono_ioo : StrictMonoOn (logG₂ 1) (Set.Ioo 0 1) := by
    intro β₁ hβ₁ β₂ hβ₂ hlt
    have hσ₁ := logBudgetRatio_mem_Ioo zero_lt_one hβ₁.1 hβ₁.2
    have hσ₂ := logBudgetRatio_mem_Ioo zero_lt_one hβ₂.1 hβ₂.2
    have hx₁ : 1 < 1 / logBudgetRatio 1 β₁ := one_lt_one_div hσ₁.1 hσ₁.2
    have hx_lt : 1 / logBudgetRatio 1 β₁ < 1 / logBudgetRatio 1 β₂ :=
      one_div_lt_one_div_of_lt hσ₂.1 (strictAntiOn_logBudgetRatio_one hβ₁ hβ₂ hlt)
    rw [logG₂_one_eq_sqrt_logVarV hβ₁.1 hβ₁.2, logG₂_one_eq_sqrt_logVarV hβ₂.1 hβ₂.2]
    exact Real.sqrt_lt_sqrt (logVarV_le_sq_logVarD hx₁).1.le
      (strictMonoOn_logVarV hx₁ (hx₁.trans hx_lt) hx_lt)
  intro β₁ hβ₁ β₂ hβ₂ hlt
  rcases eq_or_lt_of_le hβ₁.1 with rfl | hβ₁0
  · rw [logG₂_one_zero]; rcases eq_or_lt_of_le hβ₂.2 with rfl | hβ₂1
    · rw [logG₂_one_one]; exact zero_lt_one
    · exact (h_ioo β₂ ⟨hlt, hβ₂1⟩).1
  · rcases eq_or_lt_of_le hβ₂.2 with rfl | hβ₂1
    · rw [logG₂_one_one]; exact (h_ioo β₁ ⟨hβ₁0, hlt⟩).2
    · exact h_mono_ioo ⟨hβ₁0, hlt.trans hβ₂1⟩ ⟨hβ₁0.trans hlt, hβ₂1⟩ hlt

private lemma integral_sq_eq (a b : ℝ) : ∫ t in a..b, t ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t : ℝ ↦ t ^ 3 / 3) (f' := fun t : ℝ ↦ t ^ 2)
    (fun t _ ↦ by convert ((hasDerivAt_id' t).pow 3).div_const 3 using 1; ring)
    ((continuous_pow 2).intervalIntegrable a b)]; ring

private lemma log_one_add_quad_bounds {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : |x| ≤ r) :
    x - x ^ 2 / 2 - (r / (3 * (1 - r))) * x ^ 2 ≤ Real.log (1 + x) ∧
      Real.log (1 + x) ≤ x - x ^ 2 / 2 + (r / (3 * (1 - r))) * x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hx_lo : -r ≤ x := (abs_le.mp hx).1; have hx_hi : x ≤ r := (abs_le.mp hx).2
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hpos_uIcc : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 < 1 + t := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1, h.2]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by simpa using (hasDerivAt_id' t).const_add 1
    have hdp : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - t) t := by
      have h1 := hasDerivAt_id' t; convert h1.sub ((h1.pow 2).div_const 2) using 1; ring
    convert (hd1.log (hpos_uIcc t ht).ne').sub hdp using 1; field_simp [(hpos_uIcc t ht).ne']; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / (1 + t)) (Set.uIcc 0 x) :=
    ContinuousOn.div (continuous_pow 2).continuousOn
      (continuous_const.add continuous_id).continuousOn (fun t ht ↦ (hpos_uIcc t ht).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hint
  have hrem_nonneg : 0 ≤ (r / (3 * (1 - r))) * x ^ 2 := by positivity
  rcases le_or_gt 0 x with hx0 | hx0
  · have h_lo : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ 2 / (1 + t) := by
      simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0
        intervalIntegrable_const hcont.intervalIntegrable
        (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [ht.1]))
    have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0
      hcont.intervalIntegrable ((continuous_pow 2).intervalIntegrable 0 x)
      (fun t ht ↦ div_le_self (sq_nonneg t) (by linarith [ht.1]))
    rw [integral_sq_eq] at h2
    have hle_c : r / 3 ≤ r / (3 * (1 - r)) :=
      div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith)
    have h3 : (x ^ 3 - 0 ^ 3) / 3 ≤ (r / (3 * (1 - r))) * x ^ 2 := by nlinarith [sq_nonneg x]
    dsimp only [f] at hint; constructor <;> linarith
  · have h_symm := intervalIntegral.integral_symm (μ := MeasureTheory.volume) x 0
      (f := fun t : ℝ ↦ t ^ 2 / (1 + t))
    have hcont' : ContinuousOn (fun t : ℝ ↦ t ^ 2 / (1 + t)) (Set.Icc x 0) :=
      ContinuousOn.div (continuous_pow 2).continuousOn
        (continuous_const.add continuous_id).continuousOn (fun t ht ↦ by linarith [ht.1])
    have h_lo : 0 ≤ ∫ t in x..(0 : ℝ), t ^ 2 / (1 + t) := by
      simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0.le
        intervalIntegrable_const (hcont'.intervalIntegrable_of_Icc hx0.le)
        (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [ht.1]))
    have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0.le
      (hcont'.intervalIntegrable_of_Icc hx0.le)
      (((continuous_pow 2).const_mul (1 / (1 - r))).intervalIntegrable x 0) (fun t ht ↦ by
        calc t ^ 2 / (1 + t) ≤ t ^ 2 / (1 - r) :=
              div_le_div_of_nonneg_left (sq_nonneg t) h1r (by linarith [ht.1])
          _ = (1 / (1 - r)) * t ^ 2 := by ring)
    rw [intervalIntegral.integral_const_mul, integral_sq_eq] at h2
    have h3 : 1 / (1 - r) * ((0 ^ 3 - x ^ 3) / 3) ≤ (r / (3 * (1 - r))) * x ^ 2 := by
      have hx3 : -x ^ 3 ≤ r * x ^ 2 := by
        calc -x ^ 3 = (-x) * x ^ 2 := by ring
          _ ≤ r * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
      have heq1 : 1 / (1 - r) * ((0 ^ 3 - x ^ 3) / 3) = (1 / (3 * (1 - r))) * (-x ^ 3) := by
        field_simp [h1r.ne']; ring
      have hle2 : (1 / (3 * (1 - r))) * (-x ^ 3) ≤ (1 / (3 * (1 - r))) * (r * x ^ 2) :=
        mul_le_mul_of_nonneg_left hx3 (by positivity)
      have heq3 : (1 / (3 * (1 - r))) * (r * x ^ 2) = (r / (3 * (1 - r))) * x ^ 2 := by
        field_simp [h1r.ne']
      linarith
    dsimp only [f] at hint; constructor <;> linarith

private def ratLogBound (hi : Bool) (q : ℚ) : ℚ :=
  let (l2, l2o, l3, l5, sgn) : ℚ × ℚ × ℚ × ℚ × ℚ :=
    if hi then
      (693147181 / 10 ^ 9, 693147180 / 10 ^ 9, 1098612289 / 10 ^ 9, 1609437913 / 10 ^ 9, 1)
    else
      (693147180 / 10 ^ 9, 693147181 / 10 ^ 9, 1098612288 / 10 ^ 9, 1609437912 / 10 ^ 9, -1)
  let (lc, u) : ℚ × ℚ :=
    if q ≤ 8 / 7 then (0, q - 1)
    else if q ≤ 10 / 7 then (l5 - 2 * l2o, 4 * q / 5 - 1)
    else if q ≤ 12 / 7 then (l3 - l2o, 2 * q / 3 - 1)
    else if q ≤ 16 / 7 then (l2, q / 2 - 1)
    else if q ≤ 20 / 7 then (l5 - l2o, 2 * q / 5 - 1)
    else if q ≤ 3 then (l3, q / 3 - 1)
    else if q ≤ 24 / 7 then
      (l5 + l2 - (if hi then l3 - 1 / 10 ^ 9 else l3 + 1 / 10 ^ 9),
       3 * q / 10 - 1)
    else if q ≤ 32 / 7 then (2 * l2, q / 4 - 1)
    else (l5, q / 5 - 1)
  lc + u - u ^ 2 / 2 + sgn * (1 / 18) * u ^ 2

private lemma log_rat_shift {q c : ℚ} {lc_lo lc_hi : ℝ} (hc : 0 < c)
    (hclo : lc_lo ≤ Real.log (c : ℝ)) (hchi : Real.log (c : ℝ) ≤ lc_hi)
    (hu : |q / c - 1| ≤ 1 / 7) :
    lc_lo + ((q / c - 1 : ℚ) : ℝ) - ((q / c - 1 : ℚ) : ℝ) ^ 2 / 2 -
        (1 / 18 : ℝ) * ((q / c - 1 : ℚ) : ℝ) ^ 2 ≤ Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ lc_hi + ((q / c - 1 : ℚ) : ℝ) - ((q / c - 1 : ℚ) : ℝ) ^ 2 / 2 +
        (1 / 18 : ℝ) * ((q / c - 1 : ℚ) : ℝ) ^ 2 := by
  have huR : |(q : ℝ) / (c : ℝ) - 1| ≤ 1 / 7 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hu; push_cast at h; exact h
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have h1u : 0 < 1 + ((q : ℝ) / (c : ℝ) - 1) := by linarith [(abs_le.mp huR).1]
  have hlog : Real.log (q : ℝ) = Real.log (c : ℝ) + Real.log (1 + ((q : ℝ) / (c : ℝ) - 1)) := by
    have hq : (q : ℝ) = (c : ℝ) * (1 + ((q : ℝ) / (c : ℝ) - 1)) := by field_simp [hcR.ne']; ring
    conv_lhs => rw [hq]
    rw [Real.log_mul hcR.ne' h1u.ne']
  obtain ⟨hlo, hhi⟩ := log_one_add_quad_bounds (by norm_num) (by norm_num) huR
  have hrc : ((1 / 7 : ℝ) / (3 * (1 - 1 / 7))) = 1 / 18 := by norm_num
  rw [hrc] at hlo hhi; push_cast; rw [hlog]; constructor <;> linarith

private lemma log_rat_bounds (q : ℚ) (hq1 : 1 ≤ q) (hq5 : q ≤ 5) :
    (ratLogBound false q : ℝ) ≤ Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ (ratLogBound true q : ℝ) := by
  have hl2_lo : (693147180 / 10 ^ 9 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (693147181 / 10 ^ 9 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_lo : (1098612288 / 10 ^ 9 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3_hi : Real.log 3 ≤ (1098612289 / 10 ^ 9 : ℝ) := by linarith [Real.log_three_lt_d9]
  have hl5_lo : (1609437912 / 10 ^ 9 : ℝ) ≤ Real.log 5 := by linarith [Real.log_five_gt_d9]
  have hl5_hi : Real.log 5 ≤ (1609437913 / 10 ^ 9 : ℝ) := by linarith [Real.log_five_lt_d9]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp only [ratLogBound, Bool.false_eq_true, ↓reduceIte]; split_ifs with h1 h2 h3 h4' h5 h6 h7 h8
  · have hu : |q / 1 - 1| ≤ 1 / 7 := by rw [div_one, abs_le]; constructor <;> linarith
    simpa [div_one] using
      log_rat_shift (q := q) (c := 1) (lc_lo := 0) (lc_hi := 0) zero_lt_one (by simp) (by simp) hu
  · have hc_lo : (1609437912 / 10 ^ 9 - 2 * (693147181 / 10 ^ 9) : ℝ) ≤
        Real.log ((5 / 4 : ℚ) : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num)]; linarith [h4]
    have hc_hi : Real.log ((5 / 4 : ℚ) : ℝ) ≤
        (1609437913 / 10 ^ 9 - 2 * (693147180 / 10 ^ 9) : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num)]; linarith [h4]
    have hu : |q / (5 / 4) - 1| ≤ 1 / 7 := by
      rw [show q / (5 / 4 : ℚ) = 4 * q / 5 by ring, abs_le]; constructor <;> linarith
    simpa [show q / (5 / 4 : ℚ) = 4 * q / 5 by ring] using
      log_rat_shift (q := q) (c := 5 / 4) (by norm_num) hc_lo hc_hi hu
  · have hc_lo : (1098612288 / 10 ^ 9 - 693147181 / 10 ^ 9 : ℝ) ≤ Real.log ((3 / 2 : ℚ) : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num)]; linarith
    have hc_hi : Real.log ((3 / 2 : ℚ) : ℝ) ≤ (1098612289 / 10 ^ 9 - 693147180 / 10 ^ 9 : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num)]; linarith
    have hu : |q / (3 / 2) - 1| ≤ 1 / 7 := by
      rw [show q / (3 / 2 : ℚ) = 2 * q / 3 by ring, abs_le]; constructor <;> linarith
    simpa [show q / (3 / 2 : ℚ) = 2 * q / 3 by ring] using
      log_rat_shift (q := q) (c := 3 / 2) (by norm_num) hc_lo hc_hi hu
  · have hu : |q / 2 - 1| ≤ 1 / 7 := by rw [abs_le]; constructor <;> linarith
    simpa using log_rat_shift (q := q) (c := 2) zero_lt_two hl2_lo hl2_hi hu
  · have hc_lo : (1609437912 / 10 ^ 9 - 693147181 / 10 ^ 9 : ℝ) ≤ Real.log ((5 / 2 : ℚ) : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num)]; linarith
    have hc_hi : Real.log ((5 / 2 : ℚ) : ℝ) ≤ (1609437913 / 10 ^ 9 - 693147180 / 10 ^ 9 : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num)]; linarith
    have hu : |q / (5 / 2) - 1| ≤ 1 / 7 := by
      rw [show q / (5 / 2 : ℚ) = 2 * q / 5 by ring, abs_le]; constructor <;> linarith
    simpa [show q / (5 / 2 : ℚ) = 2 * q / 5 by ring] using
      log_rat_shift (q := q) (c := 5 / 2) (by norm_num) hc_lo hc_hi hu
  · have hu : |q / 3 - 1| ≤ 1 / 7 := by rw [abs_le]; constructor <;> linarith
    simpa using log_rat_shift (q := q) (c := 3) (by norm_num) hl3_lo hl3_hi hu
  · have hc_lo : (1609437912 / 10 ^ 9 + 693147180 / 10 ^ 9 -
        (1098612288 / 10 ^ 9 + 1 / 10 ^ 9) : ℝ) ≤ Real.log ((10 / 3 : ℚ) : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num),
        show (10 : ℝ) = 5 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    have hc_hi : Real.log ((10 / 3 : ℚ) : ℝ) ≤ (1609437913 / 10 ^ 9 + 693147181 / 10 ^ 9 -
        (1098612289 / 10 ^ 9 - 1 / 10 ^ 9) : ℝ) := by
      push_cast; rw [Real.log_div (by norm_num) (by norm_num),
        show (10 : ℝ) = 5 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    have hu : |q / (10 / 3) - 1| ≤ 1 / 7 := by
      rw [show q / (10 / 3 : ℚ) = 3 * q / 10 by ring, abs_le]; constructor <;> linarith
    simpa [show q / (10 / 3 : ℚ) = 3 * q / 10 by ring] using
      log_rat_shift (q := q) (c := 10 / 3) (by norm_num) hc_lo hc_hi hu
  · have hu : |q / 4 - 1| ≤ 1 / 7 := by rw [abs_le]; constructor <;> linarith
    simpa using log_rat_shift (q := q) (c := 4) (by norm_num) (by linarith) (by linarith) hu
  · have hu : |q / 5 - 1| ≤ 1 / 7 := by rw [abs_le]; constructor <;> linarith
    simpa using log_rat_shift (q := q) (c := 5) (by norm_num) hl5_lo hl5_hi hu

private lemma logExpectedUtilityCurve_one_eq {s β : ℝ} (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) :
    logExpectedUtilityCurve 1 s β = Real.log s + Real.log β + 2 * Real.log (logBudgetRatio 1 β) +
      2 * (1 + logBudgetRatio 1 β) * Real.log ((1 + 1 / logBudgetRatio 1 β) / 2) +
      logBudgetRatio 1 β - 1 := by
  set σ := logBudgetRatio 1 β; have hσ_pos : 0 < σ := (logBudgetRatio_mem_Ioo zero_lt_one hβ0 hβ1).1
  rw [logExpectedUtilityCurve_def, logBalancedAlpha_def, logG₁_def,
    logF₁_eq zero_lt_one hσ_pos, kConst_def]
  simp only [Real.log_one]
  rw [Real.log_mul (mul_ne_zero hβ0.ne' hs.ne') hσ_pos.ne', Real.log_mul hβ0.ne' hs.ne',
    Real.log_div (by positivity) (two_ne_zero (α := ℝ)), one_div]; ring

private lemma log_one_add_interval {r a b m2 x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha : -r ≤ a) (hb : b ≤ r) (ha2 : a ^ 2 ≤ m2) (hb2 : b ^ 2 ≤ m2) (hxa : a ≤ x) (hxb : x ≤ b) :
    a - a ^ 2 / 2 - (r / (3 * (1 - r))) * m2 ≤ Real.log (1 + x) ∧
      Real.log (1 + x) ≤ b - b ^ 2 / 2 + (r / (3 * (1 - r))) * m2 := by
  obtain ⟨hlo, hhi⟩ := log_one_add_quad_bounds hr0 hr1 (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hc : 0 ≤ r / (3 * (1 - r)) := div_nonneg hr0.le (by linarith)
  have hx2_le : x ^ 2 ≤ m2 := by
    rcases le_total 0 x with hx | hx
    · exact le_trans (by nlinarith) hb2
    · exact le_trans (by nlinarith) ha2
  have hmon1 : 0 ≤ (x - a) * (2 - a - x) := mul_nonneg (by linarith) (by linarith)
  have hmon2 : 0 ≤ (b - x) * (2 - x - b) := mul_nonneg (by linarith) (by linarith)
  constructor <;> nlinarith

private lemma logBudgetRatio_one_bounds_6138 :
    (0.1214195 : ℝ) < logBudgetRatio 1 (3069 / 5000) ∧
      logBudgetRatio 1 (3069 / 5000) < 0.1214196 := by
  have hr_lo : (1.56690778 : ℝ) <
      Real.sqrt ((1 + 1) * (3069 / 5000) * (2 + (1 - 1) * (3069 / 5000))) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr_hi : Real.sqrt ((1 + 1) * (3069 / 5000) * (2 + (1 - 1) * (3069 / 5000))) <
      1.566907785 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr : (1 + 1) * (3069 / 5000 : ℝ) * (2 + (1 - 1) * (3069 / 5000)) = 3069 / 1250 := by
    norm_num
  rw [hr] at hr_lo hr_hi; rw [logBudgetRatio_def]
  rw [show (1 : ℝ) / (1 - 3069 / 5000) = 5000 / 1931 by norm_num,
    show (1 : ℝ) + 1 * (3069 / 5000) = 8069 / 5000 by norm_num]
  constructor <;> (ring_nf; linarith)

private lemma logBudgetRatio_one_bounds_427 :
    (0.2095903 : ℝ) < logBudgetRatio 1 (427 / 1000) ∧
      logBudgetRatio 1 (427 / 1000) < 0.2095904 := by
  have hr_lo : (1.30690474 : ℝ) <
      Real.sqrt ((1 + 1) * (427 / 1000) * (2 + (1 - 1) * (427 / 1000))) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr_hi : Real.sqrt ((1 + 1) * (427 / 1000) * (2 + (1 - 1) * (427 / 1000))) <
      1.30690475 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr : (1 + 1) * (427 / 1000 : ℝ) * (2 + (1 - 1) * (427 / 1000)) = 427 / 250 := by norm_num
  rw [hr] at hr_lo hr_hi; rw [logBudgetRatio_def]
  rw [show (1 : ℝ) / (1 - 427 / 1000) = 1000 / 573 by norm_num,
    show (1 : ℝ) + 1 * (427 / 1000) = 1427 / 1000 by norm_num]
  constructor <;> (ring_nf; linarith)

/-- For `A = 1` and `s = 10 ^ 12`, the unique global maximizer `β_max` of expected optimal
logarithmic utility satisfies `0.6137 < β_max < 0.6139`, and the value at `β = 0.6138` satisfies
`|logExpectedUtilityCurve 1 (10 ^ 12) 0.6138 - 25.4788| < 1e-4` (Fig. 2). -/
theorem logExpectedUtilityCurve_one_max_bounds :
    (∃ β_max ∈ Set.Ioo (0 : ℝ) 1,
      IsMaxOn (logExpectedUtilityCurve 1 (10 ^ 12)) (Set.Ioo 0 1) β_max ∧
      0.6137 < β_max ∧ β_max < 0.6139) ∧
    |logExpectedUtilityCurve 1 (10 ^ 12) 0.6138 - 25.4788| < 1e-4 := by
  have hs : (0 : ℝ) < 10 ^ 12 := by norm_num
  obtain ⟨β₀, ⟨hβ₀_mem, hβ₀_max⟩, _⟩ := exists_unique_isMaxOn_logExpectedUtilityCurve zero_lt_one hs
  set z₀ := logZOfBeta 1 β₀; have hσ₀ := logBudgetRatio_mem_Ioo zero_lt_one hβ₀_mem.1 hβ₀_mem.2
  have hz₀_pos : 0 < z₀ := div_pos (sub_pos.mpr hσ₀.2) (mul_pos (by norm_num) hσ₀.1)
  have hβ₀_eq : logBetaOfZ 1 z₀ = β₀ := logBetaOfZ_logZOfBeta zero_lt_one hβ₀_mem.1 hβ₀_mem.2
  have hmaxZ : IsMaxOn (logCurveZ 1 (10 ^ 12)) (Set.Ioi 0) z₀ := isMaxOn_iff.mpr fun z hz ↦ by
    rw [← logExpectedUtilityCurve_logBetaOfZ zero_lt_one hs hz,
      ← logExpectedUtilityCurve_logBetaOfZ zero_lt_one hs hz₀_pos, hβ₀_eq]
    exact (isMaxOn_iff.mp hβ₀_max) _ (logBetaOfZ_mem_Ioo zero_lt_one hz)
  have hderivZ : -(1 * (1 + 1) / (1 + (1 + 1) * z₀) ^ 2) * logScoreZ 1 z₀ = 0 :=
    (hmaxZ.isLocalMax (isOpen_Ioi.mem_nhds hz₀_pos)).hasDerivAt_eq_zero
      (hasDerivAt_logCurveZ zero_lt_one hz₀_pos)
  have hsc_z₀ : logScoreZ 1 z₀ = 0 := by
    have hden : 0 < 1 + (1 + 1) * z₀ := by linarith
    have hfac : -(1 * (1 + 1) / (1 + (1 + 1) * z₀) ^ 2) ≠ 0 := by
      intro h; rw [neg_eq_zero, div_eq_zero_iff] at h
      rcases h with h | h <;> linarith [sq_pos_of_pos hden]
    exact (mul_eq_zero.mp hderivZ).resolve_left hfac
  have hlog92 : Real.log (9 / 2 : ℝ) = 2 * Real.log 3 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hz₁_lt : (123 / 34 : ℝ) < z₀ := by
    by_contra hle; push Not at hle
    have h1 := (strictMonoOn_logScoreZ zero_lt_one).monotoneOn hz₀_pos (by norm_num) hle
    have hsc1 : logScoreZ 1 (123 / 34) = 2 * Real.log (157 / 34) - 59089 / 19311 := by
      simp only [logScoreZ_def]; norm_num; ring
    have h157 : Real.log (157 / 34 : ℝ) = 2 * Real.log 3 - Real.log 2 + Real.log (1 + 4 / 153) := by
      rw [show (157 / 34 : ℝ) = (9 / 2) * (1 + 4 / 153) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), hlog92]
    have hhi := (log_one_add_interval (r := 1 / 30) (a := 4 / 153) (b := 4 / 153) (m2 := 1 / 1400)
      (x := 4 / 153) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl le_rfl).2
    simp only [hsc_z₀, hsc1, h157] at h1; linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  have hlt_z₂ : z₀ < 76 / 21 := by
    by_contra hle; push Not at hle
    have h1 := (strictMonoOn_logScoreZ zero_lt_one).monotoneOn (by norm_num) hz₀_pos hle
    have hsc2 : logScoreZ 1 (76 / 21) = 2 * Real.log (97 / 21) - 22557 / 7372 := by
      simp only [logScoreZ_def]; norm_num; ring
    have h97 : Real.log (97 / 21 : ℝ) = 2 * Real.log 3 - Real.log 2 + Real.log (1 + 5 / 189) := by
      rw [show (97 / 21 : ℝ) = (9 / 2) * (1 + 5 / 189) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), hlog92]
    have hlo := (log_one_add_interval (r := 1 / 30) (a := 5 / 189) (b := 5 / 189) (m2 := 1 / 1400)
      (x := 5 / 189) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl le_rfl).1
    simp only [hsc_z₀, hsc2, h97] at h1; linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  have hβ_mono : ∀ a b : ℝ, 0 < a → a < b → logBetaOfZ 1 a < logBetaOfZ 1 b := by
    intro a b ha hab; simp only [logBetaOfZ_def]; have hb0 : 0 < b := ha.trans hab
    rw [div_lt_div_iff₀ (by linarith [sq_nonneg a]) (by linarith [sq_nonneg b])]
    have : 0 < 4 * (b - a) * (b + a + 2 * a * b) := mul_pos (by linarith) (by positivity)
    linarith
  have hβ_lo : (0.6137 : ℝ) < β₀ := by
    rw [← hβ₀_eq]; exact lt_trans (by simp [logBetaOfZ_def]; norm_num)
      (hβ_mono (123 / 34) z₀ (by norm_num) hz₁_lt)
  have hβ_hi : β₀ < 0.6139 := by
    rw [← hβ₀_eq]; exact lt_trans (hβ_mono z₀ (76 / 21) hz₀_pos hlt_z₂)
      (by simp [logBetaOfZ_def]; norm_num)
  refine ⟨⟨β₀, hβ₀_mem, hβ₀_max, hβ_lo, hβ_hi⟩, ?_⟩
  rw [show (0.6138 : ℝ) = 3069 / 5000 by norm_num,
    logExpectedUtilityCurve_one_eq hs (by norm_num) (by norm_num)]
  obtain ⟨hσ_lo, hσ_hi⟩ := logBudgetRatio_one_bounds_6138; set σ := logBudgetRatio 1 (3069 / 5000)
  have hlogs : Real.log ((10 : ℝ) ^ 12) = 12 * (Real.log 2 + Real.log 5) := by
    rw [Real.log_pow, Real.log_ten_eq]; norm_num
  have hlogβ : Real.log (3069 / 5000 : ℝ) = Real.log 3 - Real.log 5 + Real.log (1 + 23 / 1000) := by
    rw [show (3069 / 5000 : ℝ) = (3 / 5) * (1 + 23 / 1000) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have hlogσ : Real.log σ = -3 * Real.log 2 + Real.log (1 + (8 * σ - 1)) := by
    conv_lhs => rw [show σ = (2 : ℝ)⁻¹ ^ 3 * (1 + (8 * σ - 1)) by ring]
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow, Real.log_inv]; push_cast; ring
  have hinv_lo : 1 / (0.1214196 : ℝ) < 1 / σ := one_div_lt_one_div_of_lt (by linarith) hσ_hi
  have hinv_hi : 1 / σ < 1 / (0.1214195 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hσ_lo
  have hlogq : Real.log ((1 + 1 / σ) / 2) =
      2 * Real.log 3 - Real.log 2 + Real.log (1 + ((1 + 1 / σ) / 9 - 1)) := by
    conv_lhs => rw [show (1 + 1 / σ) / 2 = (9 / 2) * (1 + ((1 + 1 / σ) / 9 - 1)) by ring]
    rw [Real.log_mul (by norm_num) (by linarith), hlog92]
  obtain ⟨hb0_lo, hb0_hi⟩ := log_one_add_interval (r := 1 / 30) (a := 23 / 1000) (b := 23 / 1000)
    (m2 := 6 / 10000) (x := 23 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
  obtain ⟨h1_lo, h1_hi⟩ := log_one_add_interval (r := 1 / 30) (a := -0.028644) (b := -0.028632)
    (m2 := 83 / 100000) (x := 8 * σ - 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨h2_lo, h2_hi⟩ := log_one_add_interval (r := 1 / 30) (a := 0.026211) (b := 0.026215)
    (m2 := 69 / 100000) (x := (1 + 1 / σ) / 9 - 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hrem : ((1 / 30 : ℝ) / (3 * (1 - 1 / 30))) = 1 / 87 := by norm_num
  rw [hrem] at hb0_lo hb0_hi h1_lo h1_hi h2_lo h2_hi
  have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
  have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
  have hq_lo : (1.52993 : ℝ) ≤ Real.log ((1 + 1 / σ) / 2) := by rw [hlogq]; linarith
  have hq_hi : Real.log ((1 + 1 / σ) / 2) ≤ (1.52996 : ℝ) := by rw [hlogq]; linarith
  have hterm_lo : (3.43138 : ℝ) ≤ 2 * (1 + σ) * Real.log ((1 + 1 / σ) / 2) := by nlinarith
  have hterm_hi : 2 * (1 + σ) * Real.log ((1 + 1 / σ) / 2) ≤ (3.43146 : ℝ) := by nlinarith
  have hrest_lo : (22.04733 : ℝ) ≤ Real.log ((10 : ℝ) ^ 12) + Real.log (3069 / 5000) +
      2 * Real.log σ + σ - 1 := by rw [hlogs, hlogβ, hlogσ]; linarith
  have hrest_hi : Real.log ((10 : ℝ) ^ 12) + Real.log (3069 / 5000) +
      2 * Real.log σ + σ - 1 ≤ (22.04743 : ℝ) := by rw [hlogs, hlogβ, hlogσ]; linarith
  rw [abs_lt]; constructor <;> linarith

/-- Two-criteria mean-standard-deviation objective `V(A, c, s, β) = U(A, β, s) - c * σ_u(A, β)`
(line 685). -/
noncomputable def logTwoCriteriaObj (A c s β : ℝ) : ℝ :=
  logExpectedUtilityCurve A s β - c * logG₂ A β

private def ratLogVarDLo (q : ℚ) : ℚ := max 0 (1 - (1 + 2 * ratLogBound true ((q + 1) / 2)) / q)
private def ratLogVarDHi (q : ℚ) : ℚ := 1 - (1 + 2 * ratLogBound false ((q + 1) / 2)) / q
private def ratLogVarDLoSq200 (k : ℕ) : ℚ := (ratLogVarDLo (1 + (k : ℚ) * (377 / 20000))) ^ 2
private def ratLogVarDHiSq200 (k : ℕ) : ℚ :=
  (ratLogVarDHi (1 + ((k + 1 : ℕ) : ℚ) * (377 / 20000))) ^ 2
private def ratLogVarDLoSq1 (k : ℕ) : ℚ := (ratLogVarDLo (1 + (k : ℚ) * 1)) ^ 2

private def sumRangeQFrom (f : ℕ → ℚ) (start : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumRangeQFrom f start n + f (start + n)

private lemma sumRangeQFrom_eq_sum (f : ℕ → ℚ) (start n : ℕ) :
    sumRangeQFrom f start n = ∑ k ∈ Finset.range n, f (start + k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRangeQFrom, Finset.sum_range_succ, ih]

private lemma sum_range_200_eq (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range 200, f k =
      sumRangeQFrom f 0 50 + sumRangeQFrom f 50 50 +
      sumRangeQFrom f 100 50 + sumRangeQFrom f 150 50 := by
  have h1 : 200 = 50 + 50 + 50 + 50 := rfl
  rw [h1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [sumRangeQFrom_eq_sum, zero_add]

private lemma logVarD_rat_bounds (q : ℚ) (hq1 : 1 ≤ q) (hq9 : q ≤ 9) :
    (ratLogVarDLo q : ℝ) ≤ logVarD (q : ℝ) ∧ logVarD (q : ℝ) ≤ (ratLogVarDHi q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) < q)
  have hq1R : (q : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr (by exact_mod_cast hq1)
  have h0 : 0 ≤ logVarD (q : ℝ) := by
    rw [← logVarD_one]; exact strictMonoOn_logVarD.monotoneOn le_rfl hq1R hq1R
  obtain ⟨hlo, hhi⟩ := log_rat_bounds ((q + 1) / 2) (by linarith) (by linarith)
  simp only [ratLogVarDLo, ratLogVarDHi, logVarD, Rat.cast_max, Rat.cast_zero]
  push_cast at hlo hhi ⊢
  refine ⟨max_le h0 ?_, ?_⟩
  · rw [sub_le_sub_iff_left]; exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
  · rw [sub_le_sub_iff_left]; exact div_le_div_of_nonneg_right (by linarith) hq_pos.le

private lemma ratLogVarD_sum_lo (a h : ℚ) (ha : 1 ≤ a) (hh : 0 ≤ h) (N : ℕ)
    (hN : a + (N : ℚ) * h ≤ 9) :
    ((∑ k ∈ Finset.range N, (ratLogVarDLo (a + (k : ℚ) * h)) ^ 2 : ℚ) : ℝ) ≤
      ∑ k ∈ Finset.range N, (logVarD ((a : ℝ) + (k : ℝ) * (h : ℝ))) ^ 2 := by
  push_cast; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkh : (0 : ℚ) ≤ (k : ℚ) * h := by positivity
  have hk1 : (1 : ℚ) ≤ a + (k : ℚ) * h := by linarith
  have hk5 : a + (k : ℚ) * h ≤ 9 := by
    have : (k : ℚ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
    nlinarith
  have hb := (logVarD_rat_bounds (a + (k : ℚ) * h) hk1 hk5).1; push_cast at hb
  have h0_lo : 0 ≤ (ratLogVarDLo (a + (k : ℚ) * h) : ℝ) := Rat.cast_nonneg.mpr (le_max_left 0 _)
  exact sq_le_sq' (by linarith) hb

private lemma ratLogVarD_sum_hi (a h : ℚ) (ha : 1 ≤ a) (hh : 0 ≤ h) (N : ℕ)
    (hN : a + (N : ℚ) * h ≤ 9) :
    ∑ k ∈ Finset.range N, (logVarD ((a : ℝ) + ((k : ℝ) + 1) * (h : ℝ))) ^ 2 ≤
      ((∑ k ∈ Finset.range N, (ratLogVarDHi (a + ((k + 1 : ℕ) : ℚ) * h)) ^ 2 : ℚ) : ℝ) := by
  push_cast; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkh : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * h := by positivity
  have hk1 : (1 : ℚ) ≤ a + ((k + 1 : ℕ) : ℚ) * h := by linarith
  have hk5 : a + ((k + 1 : ℕ) : ℚ) * h ≤ 9 := by
    have : ((k + 1 : ℕ) : ℚ) ≤ N := by exact_mod_cast Finset.mem_range.mp hk
    nlinarith
  have hb := (logVarD_rat_bounds (a + ((k + 1 : ℕ) : ℚ) * h) hk1 hk5).2; push_cast at hb
  have hk1R : ((a : ℝ) + ((k : ℝ) + 1) * (h : ℝ)) ∈ Set.Ici (1 : ℝ) :=
    Set.mem_Ici.mpr (by exact_mod_cast hk1)
  have h0_lo : 0 ≤ logVarD ((a : ℝ) + ((k : ℝ) + 1) * (h : ℝ)) := by
    rw [← logVarD_one]; exact strictMonoOn_logVarD.monotoneOn le_rfl hk1R hk1R
  exact sq_le_sq' (by linarith [h0_lo.trans hb]) hb

private lemma integral_logVarD_sq_riemann (a h : ℝ) (ha : 1 ≤ a) (hh : 0 < h) (N : ℕ) :
    h * ∑ k ∈ Finset.range N, (logVarD (a + k * h)) ^ 2 ≤
      ∫ t in a..(a + N * h), (logVarD t) ^ 2 ∧
    ∫ t in a..(a + N * h), (logVarD t) ^ 2 ≤
      h * ∑ k ∈ Finset.range N, (logVarD (a + (k + 1) * h)) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    set b := a + (N : ℝ) * h; set c := a + ((N + 1 : ℕ) : ℝ) * h
    have hb1 : 1 ≤ b := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith
    have hbc : b ≤ c := by simp only [b, c, Nat.cast_add, Nat.cast_one]; nlinarith
    have hcb : c - b = h := by simp only [b, c, Nat.cast_add, Nat.cast_one]; ring
    have hcont : ContinuousOn (fun t : ℝ ↦ (logVarD t) ^ 2) (Set.Icc b c) := fun t ht ↦
      ((hasDerivAt_logVarD (by linarith [ht.1])).continuousAt.pow 2).continuousWithinAt
    have hcont' : ContinuousOn (fun t : ℝ ↦ (logVarD t) ^ 2) (Set.uIcc a b) := fun t ht ↦
      ((hasDerivAt_logVarD (by rcases Set.mem_uIcc.mp ht with h1 | h1 <;>
        linarith [h1.1])).continuousAt.pow 2).continuousWithinAt
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := a) (b := b) (c := c) hcont'.intervalIntegrable (hcont.intervalIntegrable_of_Icc hbc)
    have h_step_lo : h * (logVarD b) ^ 2 ≤ ∫ t in b..c, (logVarD t) ^ 2 := by
      have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hbc
        intervalIntegrable_const (hcont.intervalIntegrable_of_Icc hbc) (fun t ht ↦ by
          have h0 : 0 ≤ logVarD b := by
            rw [← logVarD_one]; exact strictMonoOn_logVarD.monotoneOn le_rfl hb1 hb1
          have hle := strictMonoOn_logVarD.monotoneOn hb1 (hb1.trans ht.1) ht.1
          exact sq_le_sq' (by linarith [h0, hle]) hle)
      rw [intervalIntegral.integral_const, smul_eq_mul, hcb] at hi; exact hi
    have h_step_hi : ∫ t in b..c, (logVarD t) ^ 2 ≤ h * (logVarD c) ^ 2 := by
      have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hbc
        (hcont.intervalIntegrable_of_Icc hbc) intervalIntegrable_const (fun t ht ↦ by
          have h0 : 0 ≤ logVarD t := by
            rw [← logVarD_one]
            exact strictMonoOn_logVarD.monotoneOn le_rfl (hb1.trans ht.1) (hb1.trans ht.1)
          have hle := strictMonoOn_logVarD.monotoneOn (hb1.trans ht.1) (hb1.trans hbc) ht.2
          exact sq_le_sq' (by linarith [h0, hle]) hle)
      rw [intervalIntegral.integral_const, smul_eq_mul, hcb] at hi; exact hi
    rw [Finset.sum_range_succ, mul_add, Finset.sum_range_succ, mul_add, ← hadj]
    simp only [b, c, Nat.cast_add, Nat.cast_one] at h_step_lo h_step_hi ih ⊢
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma riemann_lo_c0 : (973 / 10000 : ℚ) ≤ sumRangeQFrom ratLogVarDLoSq200 0 50 := by
  norm_num [sumRangeQFrom, ratLogVarDLoSq200, ratLogVarDLo, ratLogBound]
private lemma riemann_lo_c1 : (10328 / 10000 : ℚ) ≤ sumRangeQFrom ratLogVarDLoSq200 50 50 := by
  norm_num [sumRangeQFrom, ratLogVarDLoSq200, ratLogVarDLo, ratLogBound]
private lemma riemann_lo_c2 : (28239 / 10000 : ℚ) ≤ sumRangeQFrom ratLogVarDLoSq200 100 50 := by
  norm_num [sumRangeQFrom, ratLogVarDLoSq200, ratLogVarDLo, ratLogBound]
private lemma riemann_lo_c3 : (49084 / 10000 : ℚ) ≤ sumRangeQFrom ratLogVarDLoSq200 150 50 := by
  norm_num [sumRangeQFrom, ratLogVarDLoSq200, ratLogVarDLo, ratLogBound]

private lemma riemann_hi_c0 : sumRangeQFrom ratLogVarDHiSq200 0 50 ≤ (1080 / 10000 : ℚ) := by
  norm_num [sumRangeQFrom, ratLogVarDHiSq200, ratLogVarDHi, ratLogBound]
private lemma riemann_hi_c1 : sumRangeQFrom ratLogVarDHiSq200 50 50 ≤ (10720 / 10000 : ℚ) := by
  norm_num [sumRangeQFrom, ratLogVarDHiSq200, ratLogVarDHi, ratLogBound]
private lemma riemann_hi_c2 : sumRangeQFrom ratLogVarDHiSq200 100 50 ≤ (28725 / 10000 : ℚ) := by
  norm_num [sumRangeQFrom, ratLogVarDHiSq200, ratLogVarDHi, ratLogBound]
private lemma riemann_hi_c3 : sumRangeQFrom ratLogVarDHiSq200 150 50 ≤ (49598 / 10000 : ℚ) := by
  norm_num [sumRangeQFrom, ratLogVarDHiSq200, ratLogVarDHi, ratLogBound]

private lemma riemann_logVarD_lo :
    (0.1670 : ℝ) < (377 / 20000 : ℝ) *
      ∑ k ∈ Finset.range 200, (logVarD (1 + k * (377 / 20000))) ^ 2 := by
  have hq : (1670 / 10000 : ℚ) < (377 / 20000 : ℚ) *
      ∑ k ∈ Finset.range 200, ratLogVarDLoSq200 k := by
    rw [sum_range_200_eq]; linarith [riemann_lo_c0, riemann_lo_c1, riemann_lo_c2, riemann_lo_c3]
  have hqR : ((1670 / 10000 : ℚ) : ℝ) < (((377 / 20000 : ℚ) *
      ∑ k ∈ Finset.range 200, ratLogVarDLoSq200 k : ℚ) : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hq
  dsimp only [ratLogVarDLoSq200] at hqR; push_cast at hqR; norm_num at hqR
  have hsum := ratLogVarD_sum_lo 1 (377 / 20000) le_rfl (by norm_num) 200 (by norm_num)
  push_cast at hsum; norm_num at hsum
  have hres := hqR.trans_le (mul_le_mul_of_nonneg_left hsum (by norm_num))
  linarith

private lemma riemann_logVarD_hi :
    (377 / 20000 : ℝ) *
      ∑ k ∈ Finset.range 200, (logVarD (1 + (k + 1) * (377 / 20000))) ^ 2 < 0.1699 := by
  have hq : (377 / 20000 : ℚ) * ∑ k ∈ Finset.range 200, ratLogVarDHiSq200 k < 1699 / 10000 := by
    rw [sum_range_200_eq]; linarith [riemann_hi_c0, riemann_hi_c1, riemann_hi_c2, riemann_hi_c3]
  have hqR : (((377 / 20000 : ℚ) *
      ∑ k ∈ Finset.range 200, ratLogVarDHiSq200 k : ℚ) : ℝ) < ((1699 / 10000 : ℚ) : ℝ) :=
    (Rat.cast_lt (K := ℝ)).mpr hq
  dsimp only [ratLogVarDHiSq200] at hqR; push_cast at hqR; norm_num at hqR
  have hsum := ratLogVarD_sum_hi 1 (377 / 20000) le_rfl (by norm_num) 200 (by norm_num)
  push_cast at hsum; norm_num at hsum
  have hres := (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_lt hqR
  linarith

/-- Certified benchmark values at `A = 1`, `s = 10 ^ 12`, `c = 1`, `β = 0.427`:
`|U(1, 0.427, 10^12) - 25.428| < 1e-3`, `|logG₂ 1 0.427 - 0.188| < 1e-3`, and strict improvement
`V(1, 1, 10^12, 0.6138) < V(1, 1, 10^12, 0.427)` over the pure-mean maximizer `β = 0.6138`
(line 688, Fig. 4). -/
theorem logTwoCriteriaObj_one_benchmark :
    |logExpectedUtilityCurve 1 (10 ^ 12) 0.427 - 25.428| < 1e-3 ∧
    |logG₂ 1 0.427 - 0.188| < 1e-3 ∧
    logTwoCriteriaObj 1 1 (10 ^ 12) 0.6138 < logTwoCriteriaObj 1 1 (10 ^ 12) 0.427 := by
  have hs : (0 : ℝ) < 10 ^ 12 := by norm_num
  have hβ_eq : (0.427 : ℝ) = 427 / 1000 := by norm_num
  obtain ⟨hσ_lo, hσ_hi⟩ := logBudgetRatio_one_bounds_427; set σ := logBudgetRatio 1 (427 / 1000)
  have hU427 : |logExpectedUtilityCurve 1 (10 ^ 12) 0.427 - 25.428| < 1e-3 := by
    rw [hβ_eq, logExpectedUtilityCurve_one_eq hs (by norm_num) (by norm_num)]
    have hlogs : Real.log ((10 : ℝ) ^ 12) = 12 * (Real.log 2 + Real.log 5) := by
      rw [Real.log_pow, Real.log_ten_eq]; norm_num
    have hlogβ : Real.log (427 / 1000 : ℝ) =
        2 * Real.log 2 - 2 * Real.log 3 + Real.log (1 + (-157 / 4000)) := by
      rw [show (427 / 1000 : ℝ) = (2 ^ 2 * (3 : ℝ)⁻¹ ^ 2) * (1 + (-157 / 4000)) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow, Real.log_inv]; norm_num; ring
    have hlogσ : Real.log σ =
        Real.log 5 - 3 * Real.log 2 - Real.log 3 + Real.log (1 + (24 * σ / 5 - 1)) := by
      conv_lhs => rw [show σ = (5 * (2 : ℝ)⁻¹ ^ 3 * (3 : ℝ)⁻¹) * (1 + (24 * σ / 5 - 1)) by ring]
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_inv, Real.log_inv]
      norm_num; ring
    have hinv_lo : 1 / (0.2095904 : ℝ) < 1 / σ := one_div_lt_one_div_of_lt (by linarith) hσ_hi
    have hinv_hi : 1 / σ < 1 / (0.2095903 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hσ_lo
    have hlogq : Real.log ((1 + 1 / σ) / 2) = 3 * Real.log 3 - Real.log 2 - Real.log 5 +
        Real.log (1 + (5 * (1 + 1 / σ) / 27 - 1)) := by
      conv_lhs => rw [show (1 + 1 / σ) / 2 =
        ((3 : ℝ) ^ 3 * (2 : ℝ)⁻¹ * (5 : ℝ)⁻¹) * (1 + (5 * (1 + 1 / σ) / 27 - 1)) by ring]
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_inv, Real.log_inv]
      norm_num; ring
    obtain ⟨h0_lo, h0_hi⟩ := log_one_add_interval (r := 1 / 12)
      (a := -157 / 4000) (b := -157 / 4000)
      (m2 := 16 / 10000) (x := -157 / 4000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    obtain ⟨h1_lo, h1_hi⟩ := log_one_add_interval (r := 1 / 12) (a := 0.006033) (b := 0.006034)
      (m2 := 4 / 100000) (x := 24 * σ / 5 - 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    obtain ⟨h2_lo, h2_hi⟩ := log_one_add_interval (r := 1 / 12) (a := 0.06874) (b := 0.06875)
      (m2 := 48 / 10000) (x := 5 * (1 + 1 / σ) / 27 - 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    have hl2_lo := Real.log_two_gt_d9; have hl2_hi := Real.log_two_lt_d9
    have hl3_lo := Real.log_three_gt_d9; have hl3_hi := Real.log_three_lt_d9
    have hrem : ((1 / 12 : ℝ) / (3 * (1 - 1 / 12))) = 1 / 33 := by norm_num
    rw [hrem] at h0_lo h0_hi h1_lo h1_hi h2_lo h2_hi
    have hl5_lo := Real.log_five_gt_d9; have hl5_hi := Real.log_five_lt_d9
    have hq_lo : (1.05945 : ℝ) ≤ Real.log ((1 + 1 / σ) / 2) := by rw [hlogq]; linarith
    have hq_hi : Real.log ((1 + 1 / σ) / 2) ≤ (1.05982 : ℝ) := by rw [hlogq]; linarith
    have hterm_lo : (2.56300 : ℝ) ≤ 2 * (1 + σ) * Real.log ((1 + 1 / σ) / 2) := by nlinarith
    have hterm_hi : 2 * (1 + σ) * Real.log ((1 + 1 / σ) / 2) ≤ (2.56395 : ℝ) := by nlinarith
    have hrest_lo : (22.86440 : ℝ) ≤ Real.log ((10 : ℝ) ^ 12) + Real.log (427 / 1000) +
        2 * Real.log σ + σ - 1 := by rw [hlogs, hlogβ, hlogσ]; linarith
    have hrest_hi : Real.log ((10 : ℝ) ^ 12) + Real.log (427 / 1000) +
        2 * Real.log σ + σ - 1 ≤ (22.86455 : ℝ) := by rw [hlogs, hlogβ, hlogσ]; linarith
    change |Real.log ((10 : ℝ) ^ 12) + Real.log (427 / 1000) + 2 * Real.log σ +
      2 * (1 + σ) * Real.log ((1 + 1 / σ) / 2) + σ - 1 - 25.428| < 1e-3
    rw [abs_lt]; constructor <;> linarith
  have hx_lo : (4.77121 : ℝ) < 1 / σ :=
    lt_trans (by norm_num) (one_div_lt_one_div_of_lt (by linarith) hσ_hi)
  have hx_hi : 1 / σ < 4.77122 :=
    lt_trans (one_div_lt_one_div_of_lt (by norm_num) hσ_lo) (by norm_num)
  have hG427 : |logG₂ 1 0.427 - 0.188| < 1e-3 := by
    rw [hβ_eq, logG₂_one_eq_sqrt_logVarV (by norm_num) (by norm_num), abs_lt]
    set x := 1 / σ; have hx1 : 1 ≤ x := by linarith
    have hint_eq := mul_logVarV_eq_integral hx1
    obtain ⟨hriem_lo, hriem_hi⟩ :=
      integral_logVarD_sq_riemann 1 (377 / 20000) le_rfl (by norm_num) 200
    rw [show (1 : ℝ) + (200 : ℕ) * (377 / 20000) = 477 / 100 by norm_num] at hriem_lo hriem_hi
    have hsum_lo := riemann_logVarD_lo; have hsum_hi := riemann_logVarD_hi
    have hcont_tail : ContinuousOn (fun t : ℝ ↦ (logVarD t) ^ 2) (Set.Icc (477 / 100) x) :=
      fun t ht ↦ ((hasDerivAt_logVarD (by linarith [ht.1])).continuousAt.pow 2).continuousWithinAt
    have hcont_head : ContinuousOn (fun t : ℝ ↦ (logVarD t) ^ 2) (Set.uIcc 1 (477 / 100)) :=
      fun t ht ↦ ((hasDerivAt_logVarD (by rcases Set.mem_uIcc.mp ht with h1 | h1 <;>
        linarith [h1.1])).continuousAt.pow 2).continuousWithinAt
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := (1 : ℝ)) (b := 477 / 100) (c := x)
      hcont_head.intervalIntegrable (hcont_tail.intervalIntegrable_of_Icc (by linarith))
    have htail_lo : 0 ≤ ∫ t in (477 / 100 : ℝ)..x, (logVarD t) ^ 2 := by
      simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (by linarith : (477 / 100 : ℝ) ≤ x)
        intervalIntegrable_const (hcont_tail.intervalIntegrable_of_Icc (by linarith))
        (fun t _ ↦ sq_nonneg _)
    have htail_hi : ∫ t in (477 / 100 : ℝ)..x, (logVarD t) ^ 2 ≤ (x - 477 / 100) * (1 / 4) := by
      have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (g := fun _ ↦ (1 / 4 : ℝ)) (by linarith : (477 / 100 : ℝ) ≤ x)
        (hcont_tail.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
        (fun t ht ↦ by
          have hD := logVarD_mem_Ioo (by linarith [ht.1] : 1 < t)
          have h5 : logVarD 5 ≤ ((1 / 2 : ℚ) : ℝ) :=
            (logVarD_rat_bounds 5 (by norm_num) (by norm_num)).2.trans
              ((Rat.cast_le (K := ℝ)).mpr
                (by norm_num [ratLogVarDHi, ratLogBound] : ratLogVarDHi 5 ≤ (1 / 2 : ℚ)))
          push_cast at h5
          have hD5 : logVarD t ≤ 1 / 2 :=
            (strictMonoOn_logVarD.monotoneOn (by linarith [ht.1] : 1 ≤ t) (by norm_num)
              (by linarith [ht.2] : t ≤ 5)).trans h5
          nlinarith [hD.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi; exact hi
    have hV_lo : (0.187 : ℝ) ^ 2 < logVarV x := by nlinarith
    have hV_hi : logVarV x < 0.189 ^ 2 := by nlinarith
    exact ⟨by linarith [(Real.lt_sqrt (by norm_num)).mpr hV_lo],
      by linarith [(Real.sqrt_lt' (by norm_num)).mpr hV_hi]⟩
  have hG6138 : (1 / 4 : ℝ) < logG₂ 1 0.6138 := by
    rw [show (0.6138 : ℝ) = 3069 / 5000 by norm_num,
      logG₂_one_eq_sqrt_logVarV (by norm_num) (by norm_num)]
    obtain ⟨_, hσ6_hi⟩ := logBudgetRatio_one_bounds_6138
    set x6 := 1 / logBudgetRatio 1 (3069 / 5000)
    have hx6_gt8 : (8 : ℝ) < x6 := lt_trans (by norm_num) (one_div_lt_one_div_of_lt
      (logBudgetRatio_mem_Ioo zero_lt_one (by norm_num) (by norm_num)).1 hσ6_hi)
    have hV8_lt : logVarV 8 < logVarV x6 :=
      strictMonoOn_logVarV (Set.mem_Ioi.mpr (by norm_num))
        (Set.mem_Ioi.mpr (by linarith [hx6_gt8])) hx6_gt8
    obtain ⟨hriem8, _⟩ := integral_logVarD_sq_riemann 1 1 le_rfl zero_lt_one 7
    rw [show (1 : ℝ) + (7 : ℕ) * 1 = 8 by norm_num,
      ← mul_logVarV_eq_integral (by norm_num : (1 : ℝ) ≤ 8)] at hriem8
    simp only [mul_one, one_mul] at hriem8
    have hsum8 : (1 / 2 : ℝ) < ∑ k ∈ Finset.range 7, (logVarD (1 + (k : ℝ))) ^ 2 := by
      have h0 : (26 / 50 : ℚ) ≤ sumRangeQFrom ratLogVarDLoSq1 0 7 := by
        norm_num [sumRangeQFrom, ratLogVarDLoSq1, ratLogVarDLo, ratLogBound]
      have hq : (1 / 2 : ℚ) < ∑ k ∈ Finset.range 7, ratLogVarDLoSq1 k := by
        rw [sumRangeQFrom_eq_sum] at h0; simp only [zero_add] at h0; norm_num at h0; linarith
      have hqR : ((1 / 2 : ℚ) : ℝ) < ((∑ k ∈ Finset.range 7, ratLogVarDLoSq1 k : ℚ) : ℝ) :=
        (Rat.cast_lt (K := ℝ)).mpr hq
      dsimp only [ratLogVarDLoSq1] at hqR; push_cast at hqR; norm_num at hqR
      have hsum := ratLogVarD_sum_lo 1 1 le_rfl zero_le_one 7 (by norm_num)
      push_cast at hsum; norm_num at hsum
      convert hqR.trans_le hsum using 2
    have hsum8' : (1 / 2 : ℝ) < ∑ x ∈ Finset.range 7, logVarD (1 + ↑x) ^ 2 := by
      simpa using hsum8
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hU6138_hi := (abs_lt.mp logExpectedUtilityCurve_one_max_bounds.2).2
  have hU427_lo := (abs_lt.mp hU427).1; have hG427_hi := (abs_lt.mp hG427).2
  refine ⟨hU427, hG427, ?_⟩
  simp only [logTwoCriteriaObj]; linarith

end Papers.arxiv_2408_14476
