module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05399.ContinuousSpectraBasic
public import Papers.arxiv_2412_05399.DiscreteSpectra
public import Papers.arxiv_2412_05399.ManufacturedSolutions

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Table 1 Variable-Coefficient Spectra (Cases 3a–4b)

Formalization of the Section 6 (`\label{sec:discrete_spec}`, line 828) continuous-vs-discrete
spectral analysis for Table 1 variable-coefficient parameter Cases `3a`, `3b`, `4a`, and `4b`:
exact travel-time integrals, continuous Case 3 spectra and rational real-part brackets (`≈ -1.4`,
`≈ 1.49`), and universal FSBP discrete eigenvalue real-part bounds (including `uniformCenteredDiff`
instantiations) in Brittany A. Erickson, `arXiv:2412.05399`, under standard Lean axioms.

## Main declarations

- Exact Case 3a/3b integrals and continuous spectra: `travelTimeIntegral_table1_case3a`,
  `coeffTravelIntegral_table1_case3a_a`, `coeffTravelIntegral_table1_case3a_d`,
  `coeffTravelIntegral_table1_case3b_a`, `coeffTravelIntegral_table1_case3b_d`,
  `log_eleven_div_six_bounds`, `re_table1_case3a_eigenvalue`, `re_table1_case3a_bounds`,
  `isContinuousEigenmode_table1_case3a_iff`, `re_table1_case3b_eigenvalue`,
  `re_table1_case3b_bounds`, `isContinuousEigenmode_table1_case3b_iff`,
  `table1_case3a_max_on_Icc`, `table1_case3b_max_on_Icc`.
- Universal FSBP discrete eigenvalue bounds: `re_le_table1_case3a`, `re_le_table1_case3b`,
  `re_le_table1_case3_uniformCentered`, `re_le_table1_case4a`, `re_le_table1_case4b`,
  `re_le_table1_case4_uniformCentered`.

## Source correspondence (`main.tex`, line 828)

- Section 6, line 828: Cases 3a and 3b continuous eigenvalue real-part brackets (`≈ -1.4` and
  `≈ 1.49`), and Cases 3a, 3b, 4a, and 4b discrete eigenvalue real-part bounds for FSBP operators
  exact on `span {1, id}`.
-/

public section

namespace Papers.arxiv_2412_05399

open MeasureTheory Set
open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. Cases 3a and 3b Travel-Time Integrals and Continuous Spectra -/

section VariableSpectra

private lemma integral_linear_div_case3CBar (p q : ℝ) :
    ∫ x in (0 : ℝ)..2, (p + q * x) / (12 + 5 * x) =
      2 * q / 5 + ((5 * p - 12 * q) / 25) * Real.log (11 / 6) := by
  let F : ℝ → ℝ := fun x ↦ (q / 5) * x + ((5 * p - 12 * q) / 25) * Real.log (12 + 5 * x)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 2, HasDerivAt F ((p + q * x) / (12 + 5 * x)) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hpos : 0 < 12 + 5 * x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ ↦ (q / 5) * t) (q / 5) x := by
      simpa using ((hasDerivAt_id' x).const_mul (q / 5))
    have hlin : HasDerivAt (fun t : ℝ ↦ 12 + 5 * t) 5 x := by
      simpa using ((hasDerivAt_id' x).const_mul 5).const_add 12
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (12 + 5 * t)) (5 * (12 + 5 * x)⁻¹) x := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_log hpos.ne').comp x hlin).congr_deriv (by ring)
    refine (h1.add (hlog.const_mul ((5 * p - 12 * q) / 25))).congr_deriv ?_
    field_simp [hpos.ne']
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (p + q * x) / (12 + 5 * x)) (uIcc 0 2) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun x hx ↦ (by linarith [hx.1] : 12 + 5 * x ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hdiff : Real.log 22 - Real.log 12 = Real.log (11 / 6) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  dsimp [F]
  norm_num
  linear_combination ((5 * p - 12 * q) / 25) * hdiff

/-- Exact Case 3a/3b travel-time integral `I_{cBar}(2) = 2 * log (11 / 6)`. -/
theorem travelTimeIntegral_table1_case3a :
    travelTimeIntegral (table1CBar .case3a) table1Length = 2 * Real.log (11 / 6) := by
  rw [travelTimeIntegral_def, coeffTravelIntegral_def, table1Length_eq]
  have heq : (fun y : ℝ ↦ (1 : ℝ → ℝ) y / table1CBar .case3a y) =
      fun y : ℝ ↦ (10 + 0 * y) / (12 + 5 * y) := by
    funext y
    simp only [Pi.one_apply, table1CBar_case3a]
    have hnz : 12 + 5 * y = 0 ↔ 12 / 10 + 5 / 10 * y = 0 := by
      constructor <;> intro hz <;> linarith
    by_cases h : 12 + 5 * y = 0
    · simp [h, hnz.mp h]
    · have h' : 12 / 10 + 5 / 10 * y ≠ 0 := mt hnz.mpr h
      field_simp [h, h']
      ring
  rw [heq, integral_linear_div_case3CBar 10 0]
  norm_num

/-- Exact Case 3a weighted travel integral `I_{cBar/a}(2) = -4 + (17 / 5) * log (11 / 6)`. -/
theorem coeffTravelIntegral_table1_case3a_a :
    coeffTravelIntegral (table1CBar .case3a) (table1A .case3a) table1Length =
      -4 + (17 / 5) * Real.log (11 / 6) := by
  rw [coeffTravelIntegral_def, table1Length_eq]
  have heq : (fun y : ℝ ↦ table1A .case3a y / table1CBar .case3a y) =
      fun y : ℝ ↦ (-7 + (-10) * y) / (12 + 5 * y) := by
    funext y
    simp only [table1A_case3a, table1CBar_case3a]
    have hnz : 12 + 5 * y = 0 ↔ 12 / 10 + 5 / 10 * y = 0 := by
      constructor <;> intro hz <;> linarith
    by_cases h : 12 + 5 * y = 0
    · simp [h, hnz.mp h]
    · have h' : 12 / 10 + 5 / 10 * y ≠ 0 := mt hnz.mpr h
      field_simp [h, h']
      ring
  rw [heq, integral_linear_div_case3CBar (-7) (-10)]
  ring

/-- Exact Case 3a weighted travel integral `I_{cBar/d}(2) = 2 / 5 - (77 / 25) * log (11 / 6)`. -/
theorem coeffTravelIntegral_table1_case3a_d :
    coeffTravelIntegral (table1CBar .case3a) (table1D .case3a) table1Length =
      2 / 5 - (77 / 25) * Real.log (11 / 6) := by
  rw [coeffTravelIntegral_def, table1Length_eq]
  have heq : (fun y : ℝ ↦ table1D .case3a y / table1CBar .case3a y) =
      fun y : ℝ ↦ (-13 + 1 * y) / (12 + 5 * y) := by
    funext y
    simp only [table1D_case3a, table1CBar_case3a]
    have hnz : 12 + 5 * y = 0 ↔ 12 / 10 + 5 / 10 * y = 0 := by
      constructor <;> intro hz <;> linarith
    by_cases h : 12 + 5 * y = 0
    · simp [h, hnz.mp h]
    · have h' : 12 / 10 + 5 / 10 * y ≠ 0 := mt hnz.mpr h
      field_simp [h, h']
  rw [heq, integral_linear_div_case3CBar (-13) 1]
  ring

/-- Exact Case 3b weighted travel integral `I_{cBar/a}(2) = 4 - (17 / 5) * log (11 / 6)`. -/
theorem coeffTravelIntegral_table1_case3b_a :
    coeffTravelIntegral (table1CBar .case3b) (table1A .case3b) table1Length =
      4 - (17 / 5) * Real.log (11 / 6) := by
  rw [coeffTravelIntegral_def, table1Length_eq]
  have heq : (fun y : ℝ ↦ table1A .case3b y / table1CBar .case3b y) =
      fun y : ℝ ↦ (7 + 10 * y) / (12 + 5 * y) := by
    funext y
    simp only [table1A_case3b, table1CBar_case3b]
    have hnz : 12 + 5 * y = 0 ↔ 12 / 10 + 5 / 10 * y = 0 := by
      constructor <;> intro hz <;> linarith
    by_cases h : 12 + 5 * y = 0
    · simp [h, hnz.mp h]
    · have h' : 12 / 10 + 5 / 10 * y ≠ 0 := mt hnz.mpr h
      field_simp [h, h']
  rw [heq, integral_linear_div_case3CBar 7 10]
  ring

/-- Exact Case 3b weighted travel integral `I_{cBar/d}(2) = 2 / 5 + (53 / 25) * log (11 / 6)`. -/
theorem coeffTravelIntegral_table1_case3b_d :
    coeffTravelIntegral (table1CBar .case3b) (table1D .case3b) table1Length =
      2 / 5 + (53 / 25) * Real.log (11 / 6) := by
  rw [coeffTravelIntegral_def, table1Length_eq]
  have heq : (fun y : ℝ ↦ table1D .case3b y / table1CBar .case3b y) =
      fun y : ℝ ↦ (13 + 1 * y) / (12 + 5 * y) := by
    funext y
    simp only [table1D_case3b, table1CBar_case3b]
    have hnz : 12 + 5 * y = 0 ↔ 12 / 10 + 5 / 10 * y = 0 := by
      constructor <;> intro hz <;> linarith
    by_cases h : 12 + 5 * y = 0
    · simp [h, hnz.mp h]
    · have h' : 12 / 10 + 5 / 10 * y ≠ 0 := mt hnz.mpr h
      field_simp [h, h']
  rw [heq, integral_linear_div_case3CBar 13 1]
  ring

/-- High-precision rational bracket on `Real.log (11 / 6)` via `Real.sum_range_le_log_div` and
`Real.log_div_le_sum_range_add` at `x = 5 / 17`, `n = 3`. -/
theorem log_eleven_div_six_bounds :
    (303 / 500 : ℝ) < Real.log (11 / 6) ∧ Real.log (11 / 6) < (607 / 1000 : ℝ) := by
  have hx0 : (0 : ℝ) ≤ 5 / 17 := by norm_num
  have hx1 : (5 / 17 : ℝ) < 1 := by norm_num
  have hdiv : (1 + (5 / 17 : ℝ)) / (1 - 5 / 17) = 11 / 6 := by norm_num
  have hlb := Real.sum_range_le_log_div hx0 hx1 3
  have hub := Real.log_div_le_sum_range_add hx0 hx1 3
  rw [hdiv] at hlb hub
  norm_num [Finset.sum_range_succ] at hlb hub
  exact ⟨by linarith, by linarith⟩

/-- Exact real part `2 / 25 - (9 / 10) / Real.log (11 / 6)` of Case 3a continuous eigenvalues. -/
theorem re_table1_case3a_eigenvalue (n : ℤ) :
    (case3Eigenvalue (table1A .case3a) (table1D .case3a) (table1CBar .case3a)
      table1Length table1ReflCoeff table1ReflCoeff n).re =
      2 / 25 - (9 / 10) / Real.log (11 / 6) := by
  rw [re_case3Eigenvalue, table1ReflCoeff_eq, mul_one, abs_one, Real.log_one, zero_add,
    coeffTravelIntegral_table1_case3a_a, coeffTravelIntegral_table1_case3a_d,
    travelTimeIntegral_table1_case3a]
  have hlog : Real.log (11 / 6) ≠ 0 :=
    (by linarith [log_eleven_div_six_bounds.1] : 0 < Real.log (11 / 6)).ne'
  field_simp [hlog]
  ring

/-- Sharp numerical bracket `-29 / 20 < Re(s_n) < -27 / 20` (`-1.45 < Re < -1.35`, and hence
`-3 / 2 < Re < -13 / 10`, matching `≈ -1.4` on line 828) for Case 3a continuous eigenvalues. -/
theorem re_table1_case3a_bounds (n : ℤ) :
    let r := (case3Eigenvalue (table1A .case3a) (table1D .case3a) (table1CBar .case3a)
      table1Length table1ReflCoeff table1ReflCoeff n).re;
    -(29 / 20 : ℝ) < r ∧ r < -(27 / 20 : ℝ) := by
  rw [re_table1_case3a_eigenvalue]
  obtain ⟨hlb, hub⟩ := log_eleven_div_six_bounds
  have hpos : 0 < Real.log (11 / 6) := by linarith
  have h1 : (9 / 10 : ℝ) / Real.log (11 / 6) < (9 / 10) / (303 / 500) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hlb
  have h2 : (9 / 10 : ℝ) / (607 / 1000) < (9 / 10) / Real.log (11 / 6) :=
    div_lt_div_of_pos_left (by norm_num) hpos hub
  exact ⟨by linarith, by linarith⟩

/-- Exact characterization of the Table 1 Case 3a continuous spectrum. -/
theorem isContinuousEigenmode_table1_case3a_iff (s : ℂ) :
    (∃ What, IsContinuousEigenmode (table1A .case3a) (table1B .case3a) (table1C .case3a)
        (table1D .case3a) (table1CBar .case3a) table1Length table1ReflCoeff
        table1ReflCoeff s What) ↔
      ∃ n : ℤ, s = case3Eigenvalue (table1A .case3a) (table1D .case3a) (table1CBar .case3a)
        table1Length table1ReflCoeff table1ReflCoeff n := by
  have hb : table1B .case3a = 0 := funext table1B_case3a
  have hc : table1C .case3a = 0 := funext table1C_case3a
  have ha_cont : ContinuousOn (table1A .case3a) (Icc 0 table1Length) := by
    rw [show table1A .case3a = fun x ↦ -(7 / 10) - x from funext table1A_case3a]
    fun_prop
  have hd_cont : ContinuousOn (table1D .case3a) (Icc 0 table1Length) := by
    rw [show table1D .case3a = fun x ↦ -(13 / 10) + (10 : ℝ)⁻¹ * x from funext table1D_case3a]
    fun_prop
  have hcB_cont : ContinuousOn (table1CBar .case3a) (Icc 0 table1Length) := by
    rw [show table1CBar .case3a = fun x ↦ 12 / 10 + 5 / 10 * x from funext table1CBar_case3a]
    fun_prop
  rw [hb, hc, isContinuousEigenmode_case3_iff _ _ _ _ _ _ table1Length_pos ha_cont hd_cont
    hcB_cont (table1CBar_pos .case3a)]
  simp [table1ReflCoeff_eq]

/-- Exact real part `(11 / 10) / Real.log (11 / 6) - 8 / 25` of Case 3b continuous eigenvalues. -/
theorem re_table1_case3b_eigenvalue (n : ℤ) :
    (case3Eigenvalue (table1A .case3b) (table1D .case3b) (table1CBar .case3b)
      table1Length table1ReflCoeff table1ReflCoeff n).re =
      (11 / 10) / Real.log (11 / 6) - 8 / 25 := by
  have hcB_eq : table1CBar .case3b = table1CBar .case3a := by
    ext x; simp only [table1CBar_case3a, table1CBar_case3b]
  rw [re_case3Eigenvalue, table1ReflCoeff_eq, mul_one, abs_one, Real.log_one, zero_add,
    coeffTravelIntegral_table1_case3b_a, coeffTravelIntegral_table1_case3b_d,
    hcB_eq, travelTimeIntegral_table1_case3a]
  have hlog : Real.log (11 / 6) ≠ 0 :=
    (by linarith [log_eleven_div_six_bounds.1] : 0 < Real.log (11 / 6)).ne'
  field_simp [hlog]
  ring

/-- Sharp numerical bracket `149 / 100 < Re(s_n) < 3 / 2` (`1.49 < Re < 1.50`, matching
`≈ 1.49` on line 828) for Case 3b continuous eigenvalues. -/
theorem re_table1_case3b_bounds (n : ℤ) :
    let r := (case3Eigenvalue (table1A .case3b) (table1D .case3b) (table1CBar .case3b)
      table1Length table1ReflCoeff table1ReflCoeff n).re;
    (149 / 100 : ℝ) < r ∧ r < (3 / 2 : ℝ) := by
  rw [re_table1_case3b_eigenvalue]
  obtain ⟨hlb, hub⟩ := log_eleven_div_six_bounds
  have hpos : 0 < Real.log (11 / 6) := by linarith
  have h1 : (11 / 10 : ℝ) / (607 / 1000) < (11 / 10) / Real.log (11 / 6) :=
    div_lt_div_of_pos_left (by norm_num) hpos hub
  have h2 : (11 / 10 : ℝ) / Real.log (11 / 6) < (11 / 10) / (303 / 500) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hlb
  exact ⟨by linarith, by linarith⟩

/-- Exact characterization of the Table 1 Case 3b continuous spectrum. -/
theorem isContinuousEigenmode_table1_case3b_iff (s : ℂ) :
    (∃ What, IsContinuousEigenmode (table1A .case3b) (table1B .case3b) (table1C .case3b)
        (table1D .case3b) (table1CBar .case3b) table1Length table1ReflCoeff
        table1ReflCoeff s What) ↔
      ∃ n : ℤ, s = case3Eigenvalue (table1A .case3b) (table1D .case3b) (table1CBar .case3b)
        table1Length table1ReflCoeff table1ReflCoeff n := by
  have hb : table1B .case3b = 0 := funext table1B_case3b
  have hc : table1C .case3b = 0 := funext table1C_case3b
  have ha_cont : ContinuousOn (table1A .case3b) (Icc 0 table1Length) := by
    rw [show table1A .case3b = fun x ↦ 7 / 10 + x from funext table1A_case3b]
    fun_prop
  have hd_cont : ContinuousOn (table1D .case3b) (Icc 0 table1Length) := by
    rw [show table1D .case3b = fun x ↦ 13 / 10 + (10 : ℝ)⁻¹ * x from funext table1D_case3b]
    fun_prop
  have hcB_cont : ContinuousOn (table1CBar .case3b) (Icc 0 table1Length) := by
    rw [show table1CBar .case3b = fun x ↦ 12 / 10 + 5 / 10 * x from funext table1CBar_case3b]
    fun_prop
  rw [hb, hc, isContinuousEigenmode_case3_iff _ _ _ _ _ _ table1Length_pos ha_cont hd_cont
    hcB_cont (table1CBar_pos .case3b)]
  simp [table1ReflCoeff_eq]

/-- Maximum values of `table1A .case3a` (`-7 / 10` at `0`) and `table1D .case3a` (`-11 / 10` at
`2`) on `[0, 2]` (line 828). -/
theorem table1_case3a_max_on_Icc :
    IsGreatest (table1A .case3a '' Icc 0 2) (-(7 / 10)) ∧
      IsGreatest (table1D .case3a '' Icc 0 2) (-(11 / 10)) := by
  refine ⟨⟨⟨0, by norm_num, by simp⟩, ?_⟩, ⟨⟨2, by norm_num, by simp; norm_num⟩, ?_⟩⟩ <;>
    rintro y ⟨x, hx, rfl⟩ <;> simp <;> linarith [hx.1, hx.2]

/-- Maximum values of `table1A .case3b` (`27 / 10` at `2`) and `table1D .case3b` (`3 / 2` at `2`)
on `[0, 2]` (line 828). -/
theorem table1_case3b_max_on_Icc :
    IsGreatest (table1A .case3b '' Icc 0 2) (27 / 10) ∧
      IsGreatest (table1D .case3b '' Icc 0 2) (3 / 2) := by
  refine ⟨⟨⟨2, by norm_num, by simp; norm_num⟩, ?_⟩, ⟨⟨2, by norm_num, by simp; norm_num⟩, ?_⟩⟩ <;>
    rintro y ⟨x, hx, rfl⟩ <;> simp <;> linarith [hx.1, hx.2]

end VariableSpectra

/-! ### 2. Universal FSBP Discrete Eigenvalue Bounds for Cases 3a, 3b, 4a, and 4b -/

section VariableDiscreteBounds

private lemma mulVec_table1CBar_linear_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hid : (fun t : ℝ ↦ t) ∈ F) (k : Table1Case)
    (hk : k = .case3a ∨ k = .case3b ∨ k = .case4a ∨ k = .case4b) :
    D *ᵥ (fun i ↦ table1CBar k (x i)) = fun _ ↦ (1 / 2 : ℝ) := by
  have hlin : table1CBar k = fun t : ℝ ↦ 12 / 10 + 5 / 10 * t := by
    ext t
    rcases hk with rfl | rfl | rfl | rfl <;> simp
  have hcB_mem : table1CBar k ∈ F := by
    have heq : table1CBar k = (12 / 10 : ℝ) • (fun _ : ℝ ↦ (1 : ℝ)) +
        (5 / 10 : ℝ) • (fun t : ℝ ↦ t) := by
      rw [hlin]
      ext t
      simp
    rw [heq]
    exact F.add_mem (F.smul_mem _ h1) (F.smul_mem _ hid)
  have hderiv := hFSBP.exact hcB_mem
  have hnodal : nodalEval x (table1CBar k) = fun i ↦ table1CBar k (x i) := rfl
  rw [hnodal] at hderiv
  rw [hderiv]
  ext i
  rw [nodalDeriv_apply]
  have hd : HasDerivAt (table1CBar k) (1 / 2 : ℝ) (x i) := by
    rw [hlin]
    have hraw := ((hasDerivAt_id' (x i)).const_mul (5 / 10 : ℝ)).const_add (12 / 10 : ℝ)
    simpa using hraw.congr_deriv (by norm_num)
  exact hd.deriv

/-- Universal Case 3a discrete eigenvalue bound (`s.re ≤ -17/20 < -7/10 < 0`, strict left-half-plane
stability) for every FSBP operator on `[0, 2]` exact on `span {1, id}`. -/
theorem re_le_table1_case3a {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hG : IsClosedGrid 0 table1Length x) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun t : ℝ ↦ t) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case3a (x i))
      (fun i ↦ table1B .case3a (x i)) (fun i ↦ table1C .case3a (x i))
      (fun i ↦ table1D .case3a (x i)) (fun i ↦ table1CBar .case3a (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case3a (x 0))) (-(table1CBar .case3a (x (Fin.last N)))) s) :
    s.re ≤ -(17 / 20) := by
  have hDc := mulVec_table1CBar_linear_eq hFSBP h1 hid .case3a (Or.inl rfl)
  have hc0 : 0 ≤ table1CBar .case3a (x 0) :=
    (table1CBar_pos .case3a _ (hG.mem_Icc 0)).le
  have hcL : 0 ≤ table1CBar .case3a (x (Fin.last N)) :=
    (table1CBar_pos .case3a _ (hG.mem_Icc (Fin.last N))).le
  refine re_le_of_isDiscreteEigenvalue_skew hFSBP hc0 hcL
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun _ ↦ by simp) (fun i ↦ ?_) hs
  have hxi := hG.mem_Icc i
  rw [table1Length_eq] at hxi
  rw [hDc]
  simp only [table1A_case3a, table1D_case3a]
  exact ⟨by linarith [hxi.1, hxi.2], by linarith [hxi.1, hxi.2]⟩

/-- Universal Case 3b discrete eigenvalue bound (`s.re ≤ 49 / 20 ≤ 27 / 10`) for every FSBP
operator on `[0, 2]` exact on `span {1, id}`. -/
theorem re_le_table1_case3b {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hG : IsClosedGrid 0 table1Length x) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun t : ℝ ↦ t) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case3b (x i))
      (fun i ↦ table1B .case3b (x i)) (fun i ↦ table1C .case3b (x i))
      (fun i ↦ table1D .case3b (x i)) (fun i ↦ table1CBar .case3b (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case3b (x 0))) (-(table1CBar .case3b (x (Fin.last N)))) s) :
    s.re ≤ 49 / 20 ∧ s.re ≤ 27 / 10 := by
  have hDc := mulVec_table1CBar_linear_eq hFSBP h1 hid .case3b (Or.inr (Or.inl rfl))
  have hc0 : 0 ≤ table1CBar .case3b (x 0) :=
    (table1CBar_pos .case3b _ (hG.mem_Icc 0)).le
  have hcL : 0 ≤ table1CBar .case3b (x (Fin.last N)) :=
    (table1CBar_pos .case3b _ (hG.mem_Icc (Fin.last N))).le
  have hle : s.re ≤ 49 / 20 := by
    refine re_le_of_isDiscreteEigenvalue_skew hFSBP hc0 hcL
      table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun _ ↦ by simp) (fun i ↦ ?_) hs
    have hxi := hG.mem_Icc i
    rw [table1Length_eq] at hxi
    rw [hDc]
    simp only [table1A_case3b, table1D_case3b]
    exact ⟨by linarith [hxi.1, hxi.2], by linarith [hxi.1, hxi.2]⟩
  exact ⟨hle, by linarith⟩

/-- Concrete `uniformCenteredDiff 2 N` (`1 ≤ N`) discrete eigenvalue bounds for Cases 3a and 3b. -/
theorem re_le_table1_case3_uniformCentered {N : ℕ} (hN : 1 ≤ N) :
    (∀ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case3a (uniformGrid table1Length N i))
      (fun i ↦ table1B .case3a (uniformGrid table1Length N i))
      (fun i ↦ table1C .case3a (uniformGrid table1Length N i))
      (fun i ↦ table1D .case3a (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case3a (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case3a (uniformGrid table1Length N 0)))
      (-(table1CBar .case3a (uniformGrid table1Length N (Fin.last N)))) s →
      s.re ≤ -(17 / 20)) ∧
    (∀ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case3b (uniformGrid table1Length N i))
      (fun i ↦ table1B .case3b (uniformGrid table1Length N i))
      (fun i ↦ table1C .case3b (uniformGrid table1Length N i))
      (fun i ↦ table1D .case3b (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case3b (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case3b (uniformGrid table1Length N 0)))
      (-(table1CBar .case3b (uniformGrid table1Length N (Fin.last N)))) s →
      s.re ≤ 49 / 20 ∧ s.re ≤ 27 / 10) := by
  have hG := isClosedGrid_uniformGrid hN table1Length_pos
  have hFSBP := isFSBPOperator_uniformCenteredDiff hN table1Length_pos
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hid : (fun t : ℝ ↦ t) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  exact ⟨fun _ hs ↦ re_le_table1_case3a hG hFSBP h1 hid hs,
    fun _ hs ↦ re_le_table1_case3b hG hFSBP h1 hid hs⟩

/-- Universal Case 4a discrete eigenvalue bound (`s.re ≤ 7 / 4 ≤ 2`) for every FSBP operator on
`[0, 2]` exact on `span {1, id}` (`b + c = -3x + 3x = 0`). -/
theorem re_le_table1_case4a {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hG : IsClosedGrid 0 table1Length x) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun t : ℝ ↦ t) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case4a (x i))
      (fun i ↦ table1B .case4a (x i)) (fun i ↦ table1C .case4a (x i))
      (fun i ↦ table1D .case4a (x i)) (fun i ↦ table1CBar .case4a (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case4a (x 0))) (-(table1CBar .case4a (x (Fin.last N)))) s) :
    s.re ≤ 7 / 4 := by
  have hDc := mulVec_table1CBar_linear_eq hFSBP h1 hid .case4a (Or.inr (Or.inr (Or.inl rfl)))
  have hc0 : 0 ≤ table1CBar .case4a (x 0) :=
    (table1CBar_pos .case4a _ (hG.mem_Icc 0)).le
  have hcL : 0 ≤ table1CBar .case4a (x (Fin.last N)) :=
    (table1CBar_pos .case4a _ (hG.mem_Icc (Fin.last N))).le
  refine re_le_of_isDiscreteEigenvalue_skew hFSBP hc0 hcL
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun i ↦ by simp) (fun i ↦ ?_) hs
  have hxi := hG.mem_Icc i
  rw [table1Length_eq] at hxi
  rw [hDc]
  simp only [table1A_case4a, table1D_case4a]
  exact ⟨by linarith [hxi.1, hxi.2], by linarith [hxi.1, hxi.2]⟩

/-- Universal Case 4b discrete eigenvalue bound (`s.re ≤ 11`) for every FSBP operator on `[0, 2]`
exact on `span {1, id}`. -/
theorem re_le_table1_case4b {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hG : IsClosedGrid 0 table1Length x) (hFSBP : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (hid : (fun t : ℝ ↦ t) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case4b (x i))
      (fun i ↦ table1B .case4b (x i)) (fun i ↦ table1C .case4b (x i))
      (fun i ↦ table1D .case4b (x i)) (fun i ↦ table1CBar .case4b (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case4b (x 0))) (-(table1CBar .case4b (x (Fin.last N)))) s) :
    s.re ≤ 11 := by
  have hDc := mulVec_table1CBar_linear_eq hFSBP h1 hid .case4b (Or.inr (Or.inr (Or.inr rfl)))
  have hc0 : 0 ≤ table1CBar .case4b (x 0) :=
    (table1CBar_pos .case4b _ (hG.mem_Icc 0)).le
  have hcL : 0 ≤ table1CBar .case4b (x (Fin.last N)) :=
    (table1CBar_pos .case4b _ (hG.mem_Icc (Fin.last N))).le
  refine re_le_of_isDiscreteEigenvalue_quad hFSBP hc0 hcL
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun i u v ↦ ?_) hs
  have hxi := hG.mem_Icc i
  rw [table1Length_eq] at hxi
  rw [hDc]
  simp only [table1A_case4b, table1B_case4b, table1C_case4b, table1D_case4b]
  have hpos : 0 < 47 / 2 - 8 * x i := by linarith [hxi.2]
  have hdisc : 0 ≤ 1739 / 4 - 195 * x i - 9 * x i ^ 2 := by
    have hid_eq : 1739 / 4 - 195 * x i - 9 * x i ^ 2 =
        35 / 4 + 195 * (2 - x i) + 9 * (2 - x i) * (2 + x i) := by ring
    rw [hid_eq]
    have h2m : 0 ≤ 2 - x i := by linarith [hxi.2]
    have h2p : 0 ≤ 2 + x i := by linarith [hxi.1]
    nlinarith [mul_nonneg h2m h2p]
  have hmul : 0 ≤ (47 / 2 - 8 * x i) * ((37 / 2 - 2 * x i) * u ^ 2 -
      10 * x i * (u * v) + (47 / 2 - 8 * x i) * v ^ 2) := by
    have hsq : (47 / 2 - 8 * x i) * ((37 / 2 - 2 * x i) * u ^ 2 -
        10 * x i * (u * v) + (47 / 2 - 8 * x i) * v ^ 2) =
        ((47 / 2 - 8 * x i) * v - 5 * x i * u) ^ 2 +
          (1739 / 4 - 195 * x i - 9 * x i ^ 2) * u ^ 2 := by ring
    rw [hsq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg u))
  have hquad_nn : 0 ≤ (37 / 2 - 2 * x i) * u ^ 2 - 10 * x i * (u * v) +
      (47 / 2 - 8 * x i) * v ^ 2 :=
    nonneg_of_mul_nonneg_right hmul hpos
  linarith

/-- Concrete `uniformCenteredDiff 2 N` (`1 ≤ N`) discrete eigenvalue bounds for Cases 4a and 4b. -/
theorem re_le_table1_case4_uniformCentered {N : ℕ} (hN : 1 ≤ N) :
    (∀ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case4a (uniformGrid table1Length N i))
      (fun i ↦ table1B .case4a (uniformGrid table1Length N i))
      (fun i ↦ table1C .case4a (uniformGrid table1Length N i))
      (fun i ↦ table1D .case4a (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case4a (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case4a (uniformGrid table1Length N 0)))
      (-(table1CBar .case4a (uniformGrid table1Length N (Fin.last N)))) s → s.re ≤ 7 / 4) ∧
    (∀ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case4b (uniformGrid table1Length N i))
      (fun i ↦ table1B .case4b (uniformGrid table1Length N i))
      (fun i ↦ table1C .case4b (uniformGrid table1Length N i))
      (fun i ↦ table1D .case4b (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case4b (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case4b (uniformGrid table1Length N 0)))
      (-(table1CBar .case4b (uniformGrid table1Length N (Fin.last N)))) s → s.re ≤ 11) := by
  have hG := isClosedGrid_uniformGrid hN table1Length_pos
  have hFSBP := isFSBPOperator_uniformCenteredDiff hN table1Length_pos
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hid : (fun t : ℝ ↦ t) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  exact ⟨fun _ hs ↦ re_le_table1_case4a hG hFSBP h1 hid hs,
    fun _ hs ↦ re_le_table1_case4b hG hFSBP h1 hid hs⟩

end VariableDiscreteBounds

end Papers.arxiv_2412_05399
