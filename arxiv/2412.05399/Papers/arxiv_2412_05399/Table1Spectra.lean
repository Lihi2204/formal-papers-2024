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
public import Papers.arxiv_2412_05399.ContinuousSpectraCase2
public import Papers.arxiv_2412_05399.DiscreteSpectra
public import Papers.arxiv_2412_05399.ManufacturedSolutions

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Sqrt

/-!
# Table 1 Constant-Coefficient Spectra (Cases 1a–2b)

Formalization of the Section 7 (`\label{sec:discrete_spec}`) continuous-vs-discrete spectral
analysis for Table 1 constant-coefficient parameter Cases `1a`, `1b`, `2a`, and `2b`, exact
`s = -2` Case 2a eigenpairs, verification that `s₀ = 11/2 = 5.5` (and `5` is not a Case 2b
continuous eigenvalue), and universal FSBP eigenvalue real-part bounds in Brittany A. Erickson,
`arXiv:2412.05399v3`, under standard Lean axioms.

## Main declarations

- Cases 1a & 1b: `table1_case1a_eigenvalue_eq`, `re_table1_case1a_eigenvalue`,
  `isContinuousEigenmode_table1_case1a_iff`, `re_le_table1_case1a`,
  `re_le_table1_case1a_uniformCentered`, `table1_case1b_eigenvalue_eq`,
  `re_table1_case1b_eigenvalue`, `isContinuousEigenmode_table1_case1b_iff`,
  `re_le_table1_case1b`, `re_le_table1_case1b_uniformCentered`.
- Cases 2a & 2b: `table1_case2a_eigenvalue0_eq`, `im_ne_zero_and_re_table1_case2a_branches`,
  `isContinuousEigenmode_table1_case2a_iff`, `re_le_table1_case2a`,
  `isDiscreteEigenpair_table1_case2a_neg_two`, `re_le_and_neg_two_table1_case2a_uniformCentered`,
  `table1_case2b_eigenvalue0_eq`, `table1_case2b_branches_n1`,
  `im_ne_zero_and_re_table1_case2b_branches`, `isContinuousEigenmode_table1_case2b_iff`,
  `disproof_case2b_s0_eq_five`, `re_le_table1_case2b`, `re_le_table1_case2b_uniformCentered`.

## Source correspondence (`main.tex`, Section 7 `\label{sec:discrete_spec}`)

- Cases 1a and 1b continuous spectra and discrete real-part bounds.
- Case 2a continuous spectrum (`s₀ = -2`, `s_n^±`), discrete real-part bound, and exact `s = -2`
  discrete eigenpair.
- Case 2b continuous spectrum (`s₀ = 11/2 = 5.5`, `s₁^±`, `s_n^±`), universal FSBP bound
  `s.re ≤ 23/4`, and confirmation (`disproof_case2b_s0_eq_five`) that `s = 5` is not in the
  Case 2b continuous spectrum.
-/

public section

namespace Papers.arxiv_2412_05399

open MeasureTheory Set
open scoped Matrix
open NumericalAnalysis.SummationByParts

/-! ### 1. Complex Square-Root and FSBP Constant-Coefficient Helpers -/

section Helpers

private lemma mulVec_const_eq_zero {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (c₀ : ℝ) :
    D *ᵥ (fun _ ↦ c₀) = 0 := by
  have hsm : (fun _ : Fin (N + 1) ↦ c₀) = c₀ • (fun _ ↦ (1 : ℝ)) := by ext i; simp
  rw [hsm, Matrix.mulVec_smul, hFSBP.mulVec_one_eq_zero h1, smul_zero]

private lemma complex_sqrt_ofReal_neg {r : ℝ} (hr : r < 0) :
    (Complex.sqrt (r : ℂ)).im ≠ 0 ∧ (Complex.sqrt (r : ℂ)).re = 0 := by
  set w := Complex.sqrt (r : ℂ)
  have hsq : w ^ 2 = (r : ℂ) := Complex.sq_sqrt (r : ℂ)
  have hre : w.re ^ 2 - w.im ^ 2 = r := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have him : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hsq
    rw [sq, Complex.mul_im, Complex.ofReal_im] at h
    linarith
  have him_ne : w.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith
  have hre0 : w.re = 0 := by
    rcases mul_eq_zero.mp him with h2 | him0
    · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · exact absurd him0 him_ne
  exact ⟨him_ne, hre0⟩

private lemma complex_sqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (Complex.sqrt (r : ℂ)).im = 0 ∧ (Complex.sqrt (r : ℂ)).re = Real.sqrt r := by
  set w := Complex.sqrt (r : ℂ)
  have hsq : w ^ 2 = (r : ℂ) := Complex.sq_sqrt (r : ℂ)
  have hre : w.re ^ 2 - w.im ^ 2 = r := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have him : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hsq
    rw [sq, Complex.mul_im, Complex.ofReal_im] at h
    linarith
  have hre_nn : 0 ≤ w.re := Complex.sqrt_re_nonneg (r : ℂ)
  have him0 : w.im = 0 := by
    by_contra him_ne
    have hre0 : w.re = 0 := by
      rcases mul_eq_zero.mp him with h2 | h0
      · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      · exact absurd h0 him_ne
    rw [hre0] at hre
    nlinarith [sq_pos_iff.mpr him_ne]
  have hwsq : w.re ^ 2 = r := by
    rw [him0] at hre
    simpa using hre
  exact ⟨him0, ((Real.sqrt_eq_iff_mul_self_eq hr hre_nn).mpr
    (by simpa [sq] using hwsq.symm)).symm⟩

end Helpers

/-! ### 2. Cases 1a and 1b -/

section Cases1

/-- Exact analytic Case 1a eigenvalue formula $s_n = -1 + \frac{3}{5}\pi i n$ (line 813). -/
theorem table1_case1a_eigenvalue_eq (n : ℤ) :
    case1Eigenvalue (-7 / 10) (-13 / 10) (12 / 10) 2 1 1 n =
      -1 + (3 / 5 : ℂ) * Real.pi * Complex.I * n := by
  rw [case1Eigenvalue_def]
  norm_num [Complex.log_one]
  ring

/-- Real part of every Table 1 Case 1a continuous eigenvalue equals `-1 < 0`. -/
theorem re_table1_case1a_eigenvalue (n : ℤ) :
    (case1Eigenvalue (-7 / 10) (-13 / 10) (12 / 10) 2 1 1 n).re = -1 := by
  rw [table1_case1a_eigenvalue_eq]
  have him : ((3 / 5 : ℂ) * Real.pi * Complex.I * n).re = 0 := by
    have h : (3 / 5 : ℂ) * Real.pi * Complex.I * n =
        ((3 / 5 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  simp [him]

/-- Exact characterization of the Table 1 Case 1a continuous spectrum. -/
theorem isContinuousEigenmode_table1_case1a_iff (s : ℂ) :
    (∃ What, IsContinuousEigenmode (table1A .case1a) (table1B .case1a) (table1C .case1a)
        (table1D .case1a) (table1CBar .case1a) table1Length table1ReflCoeff
        table1ReflCoeff s What) ↔
      ∃ n : ℤ, s = -1 + (3 / 5 : ℂ) * Real.pi * Complex.I * n := by
  have ha : table1A .case1a = fun _ ↦ -(7 / 10 : ℝ) := funext table1A_case1a
  have hb : table1B .case1a = 0 := funext table1B_case1a
  have hc : table1C .case1a = 0 := funext table1C_case1a
  have hd : table1D .case1a = fun _ ↦ -(13 / 10 : ℝ) := funext table1D_case1a
  have hcB : table1CBar .case1a = fun _ ↦ (12 / 10 : ℝ) := funext table1CBar_case1a
  rw [ha, hb, hc, hd, hcB, table1Length_eq, table1ReflCoeff_eq,
    isContinuousEigenmode_case1_iff _ _ _ _ _ _ (by norm_num) (by norm_num)]
  simp only [mul_one, ne_eq, one_ne_zero, not_false_eq_true, true_and]
  refine exists_congr fun n ↦ ?_
  rw [show -(7 / 10 : ℝ) = -7 / 10 by ring, show -(13 / 10 : ℝ) = -13 / 10 by ring,
    table1_case1a_eigenvalue_eq]

/-- Universal Case 1a discrete eigenvalue bound (`s.re ≤ -7/10 < 0`) for any FSBP operator exact on
constants (Section 6, line 813). -/
theorem re_le_table1_case1a {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case1a (x i))
      (fun i ↦ table1B .case1a (x i)) (fun i ↦ table1C .case1a (x i))
      (fun i ↦ table1D .case1a (x i)) (fun i ↦ table1CBar .case1a (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case1a (x 0))) (-(table1CBar .case1a (x (Fin.last N)))) s) :
    s.re ≤ -(7 / 10) := by
  have hDc : D *ᵥ (fun i ↦ table1CBar .case1a (x i)) = 0 := by
    simp only [table1CBar_case1a]
    exact mulVec_const_eq_zero hFSBP h1 (12 / 10)
  refine re_le_of_isDiscreteEigenvalue_skew hFSBP (by simp; norm_num) (by simp; norm_num)
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun _ ↦ by simp)
    (fun i ↦ by rw [hDc]; simp; norm_num) hs

/-- Concrete instantiation of the Case 1a discrete bound for `uniformCenteredDiff 2 N` (`1 ≤ N`).
-/
theorem re_le_table1_case1a_uniformCentered {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case1a (uniformGrid table1Length N i))
      (fun i ↦ table1B .case1a (uniformGrid table1Length N i))
      (fun i ↦ table1C .case1a (uniformGrid table1Length N i))
      (fun i ↦ table1D .case1a (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case1a (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case1a (uniformGrid table1Length N 0)))
      (-(table1CBar .case1a (uniformGrid table1Length N (Fin.last N)))) s) :
    s.re ≤ -(7 / 10) :=
  re_le_table1_case1a (isFSBPOperator_uniformCenteredDiff hN table1Length_pos)
    (Submodule.subset_span (Set.mem_insert _ _)) hs

/-- Exact analytic Case 1b eigenvalue formula $s_n = 1 + \frac{3}{5}\pi i n$ (line 814). -/
theorem table1_case1b_eigenvalue_eq (n : ℤ) :
    case1Eigenvalue (7 / 10) (13 / 10) (12 / 10) 2 1 1 n =
      1 + (3 / 5 : ℂ) * Real.pi * Complex.I * n := by
  rw [case1Eigenvalue_def]
  norm_num [Complex.log_one]
  ring

/-- Real part of every Table 1 Case 1b continuous eigenvalue equals `1 > 0`. -/
theorem re_table1_case1b_eigenvalue (n : ℤ) :
    (case1Eigenvalue (7 / 10) (13 / 10) (12 / 10) 2 1 1 n).re = 1 := by
  rw [table1_case1b_eigenvalue_eq]
  have him : ((3 / 5 : ℂ) * Real.pi * Complex.I * n).re = 0 := by
    have h : (3 / 5 : ℂ) * Real.pi * Complex.I * n =
        ((3 / 5 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  simp [him]

/-- Exact characterization of the Table 1 Case 1b continuous spectrum. -/
theorem isContinuousEigenmode_table1_case1b_iff (s : ℂ) :
    (∃ What, IsContinuousEigenmode (table1A .case1b) (table1B .case1b) (table1C .case1b)
        (table1D .case1b) (table1CBar .case1b) table1Length table1ReflCoeff
        table1ReflCoeff s What) ↔
      ∃ n : ℤ, s = 1 + (3 / 5 : ℂ) * Real.pi * Complex.I * n := by
  have ha : table1A .case1b = fun _ ↦ (7 / 10 : ℝ) := funext table1A_case1b
  have hb : table1B .case1b = 0 := funext table1B_case1b
  have hc : table1C .case1b = 0 := funext table1C_case1b
  have hd : table1D .case1b = fun _ ↦ (13 / 10 : ℝ) := funext table1D_case1b
  have hcB : table1CBar .case1b = fun _ ↦ (12 / 10 : ℝ) := funext table1CBar_case1b
  rw [ha, hb, hc, hd, hcB, table1Length_eq, table1ReflCoeff_eq,
    isContinuousEigenmode_case1_iff _ _ _ _ _ _ (by norm_num) (by norm_num)]
  simp only [mul_one, ne_eq, one_ne_zero, not_false_eq_true, true_and]
  refine exists_congr fun n ↦ ?_
  rw [table1_case1b_eigenvalue_eq]

/-- Universal Case 1b discrete eigenvalue bound (`s.re ≤ 13/10`, line 815) for any FSBP operator
exact on constants. -/
theorem re_le_table1_case1b {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case1b (x i))
      (fun i ↦ table1B .case1b (x i)) (fun i ↦ table1C .case1b (x i))
      (fun i ↦ table1D .case1b (x i)) (fun i ↦ table1CBar .case1b (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case1b (x 0))) (-(table1CBar .case1b (x (Fin.last N)))) s) :
    s.re ≤ 13 / 10 := by
  have hDc : D *ᵥ (fun i ↦ table1CBar .case1b (x i)) = 0 := by
    simp only [table1CBar_case1b]
    exact mulVec_const_eq_zero hFSBP h1 (12 / 10)
  refine re_le_of_isDiscreteEigenvalue_skew hFSBP (by simp; norm_num) (by simp; norm_num)
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun _ ↦ by simp)
    (fun i ↦ by rw [hDc]; simp; norm_num) hs

/-- Concrete instantiation of the Case 1b discrete bound for `uniformCenteredDiff 2 N` (`1 ≤ N`).
-/
theorem re_le_table1_case1b_uniformCentered {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case1b (uniformGrid table1Length N i))
      (fun i ↦ table1B .case1b (uniformGrid table1Length N i))
      (fun i ↦ table1C .case1b (uniformGrid table1Length N i))
      (fun i ↦ table1D .case1b (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case1b (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case1b (uniformGrid table1Length N 0)))
      (-(table1CBar .case1b (uniformGrid table1Length N (Fin.last N)))) s) :
    s.re ≤ 13 / 10 :=
  re_le_table1_case1b (isFSBPOperator_uniformCenteredDiff hN table1Length_pos)
    (Submodule.subset_span (Set.mem_insert _ _)) hs

end Cases1

/-! ### 3. Case 2a -/

section Case2a

/-- Exact Case 2a real root `s₀ = -2` (line 817). -/
theorem table1_case2a_eigenvalue0_eq : case2Eigenvalue0 1 (-3) 3 (-5) 1 = (-2 : ℂ) := by
  rw [case2Eigenvalue0_def]
  norm_num

/-- Every Case 2a branch root $s_n^\pm = -2 \pm \sqrt{-9 - \frac{9}{25}\pi^2 n^2}$ has nonzero
imaginary part and real part `-2 < 0` (lines 818–820). -/
theorem im_ne_zero_and_re_table1_case2a_branches (n : ℕ) :
    ((case2EigenvaluePlus 1 (-3) 3 (-5) (12 / 10) 2 n).im ≠ 0 ∧
        (case2EigenvaluePlus 1 (-3) 3 (-5) (12 / 10) 2 n).re = -2) ∧
      ((case2EigenvalueMinus 1 (-3) 3 (-5) (12 / 10) 2 n).im ≠ 0 ∧
        (case2EigenvalueMinus 1 (-3) 3 (-5) (12 / 10) 2 n).re = -2) := by
  let r : ℝ := (-3 : ℝ) * 3 - Real.pi ^ 2 * (n : ℝ) ^ 2 * (12 / 10) ^ 2 / 2 ^ 2
  have hr : r < 0 := by dsimp [r]; nlinarith [sq_nonneg (Real.pi * (n : ℝ))]
  obtain ⟨him, hre⟩ := complex_sqrt_ofReal_neg hr
  rw [case2EigenvaluePlus_def, case2EigenvalueMinus_def]
  have hhalf : (((1 + (-5 : ℝ) : ℝ) : ℂ) / 2) = (-2 : ℂ) := by norm_num
  rw [hhalf]
  change (((-2 : ℂ) + Complex.sqrt (r : ℂ)).im ≠ 0 ∧
      ((-2 : ℂ) + Complex.sqrt (r : ℂ)).re = -2) ∧
    (((-2 : ℂ) - Complex.sqrt (r : ℂ)).im ≠ 0 ∧
      ((-2 : ℂ) - Complex.sqrt (r : ℂ)).re = -2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Complex.add_im, show (-2 : ℂ).im = 0 by norm_num, zero_add]; exact him
  · rw [Complex.add_re, show (-2 : ℂ).re = -2 by norm_num, hre, add_zero]
  · rw [Complex.sub_im, show (-2 : ℂ).im = 0 by norm_num, zero_sub, neg_ne_zero]; exact him
  · rw [Complex.sub_re, show (-2 : ℂ).re = -2 by norm_num, hre, sub_zero]

/-- Exact characterization of the Table 1 Case 2a continuous spectrum. -/
theorem isContinuousEigenmode_table1_case2a_iff (s : ℂ) :
    (∃ What, IsContinuousEigenmode (table1A .case2a) (table1B .case2a) (table1C .case2a)
        (table1D .case2a) (table1CBar .case2a) table1Length table1ReflCoeff
        table1ReflCoeff s What) ↔
      s = (-2 : ℂ) ∨ ∃ n : ℕ, 1 ≤ n ∧
        (s = case2EigenvaluePlus 1 (-3) 3 (-5) (12 / 10) 2 n ∨
          s = case2EigenvalueMinus 1 (-3) 3 (-5) (12 / 10) 2 n) := by
  have ha : table1A .case2a = fun _ ↦ (1 : ℝ) := funext table1A_case2a
  have hb : table1B .case2a = fun _ ↦ (-3 : ℝ) := funext table1B_case2a
  have hc : table1C .case2a = fun _ ↦ (3 : ℝ) := funext table1C_case2a
  have hd : table1D .case2a = fun _ ↦ (-5 : ℝ) := funext table1D_case2a
  have hcB : table1CBar .case2a = fun _ ↦ (12 / 10 : ℝ) := funext table1CBar_case2a
  rw [ha, hb, hc, hd, hcB, table1Length_eq, table1ReflCoeff_eq,
    isContinuousEigenmode_case2_refl_iff 1 (-3) 3 (-5) (12 / 10) 2 1 1 (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) rfl (Or.inl rfl),
    table1_case2a_eigenvalue0_eq]

/-- Universal Case 2a discrete eigenvalue bound (`s.re ≤ 1`, line 820) for any FSBP operator
exact on constants (`b + c = -3 + 3 = 0`). -/
theorem re_le_table1_case2a {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case2a (x i))
      (fun i ↦ table1B .case2a (x i)) (fun i ↦ table1C .case2a (x i))
      (fun i ↦ table1D .case2a (x i)) (fun i ↦ table1CBar .case2a (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (x 0))) (-(table1CBar .case2a (x (Fin.last N)))) s) :
    s.re ≤ 1 := by
  have hDc : D *ᵥ (fun i ↦ table1CBar .case2a (x i)) = 0 := by
    simp only [table1CBar_case2a]
    exact mulVec_const_eq_zero hFSBP h1 (12 / 10)
  refine re_le_of_isDiscreteEigenvalue_skew hFSBP (by simp; norm_num) (by simp; norm_num)
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun _ ↦ by simp)
    (fun i ↦ by rw [hDc]; simp; norm_num) hs

/-- Exact discrete eigenpair for Table 1 Case 2a: for EVERY `N` and every FSBP operator exact on
constants, `s = -2` (`= s₀`) is an exact discrete eigenvalue with constant eigenvector `1`. -/
theorem isDiscreteEigenpair_table1_case2a_neg_two {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) :
    IsDiscreteEigenpair p D (fun i ↦ table1A .case2a (x i))
      (fun i ↦ table1B .case2a (x i)) (fun i ↦ table1C .case2a (x i))
      (fun i ↦ table1D .case2a (x i)) (fun i ↦ table1CBar .case2a (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (x 0))) (-(table1CBar .case2a (x (Fin.last N))))
      (-2 : ℂ) (fun _ ↦ 1) := by
  have hW : (fun _ : Fin 2 × Fin (N + 1) ↦ (1 : ℝ)) ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    norm_num at h
  have heig : semiDiscreteOp p D (fun i ↦ table1A .case2a (x i))
      (fun i ↦ table1B .case2a (x i)) (fun i ↦ table1C .case2a (x i))
      (fun i ↦ table1D .case2a (x i)) (fun i ↦ table1CBar .case2a (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (x 0))) (-(table1CBar .case2a (x (Fin.last N)))) *ᵥ
      (fun _ ↦ (1 : ℝ)) = (-2 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    have hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := hFSBP.mulVec_one_eq_zero h1
    have hcB : (fun i ↦ table1CBar .case2a (x i)) = fun _ ↦ (12 / 10 : ℝ) := by
      ext i; simp
    have hsk : skewWaveOp D (fun i ↦ table1CBar .case2a (x i)) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      rw [hcB, skewWaveOp_const D (12 / 10) hD1]
      ext ⟨q, i⟩
      have hmul : (fun _ : Fin 2 × Fin (N + 1) ↦ (1 : ℝ)) =
          fun k ↦ (fun _ : Fin 2 ↦ (1 : ℝ)) k.1 * (fun _ : Fin (N + 1) ↦ (1 : ℝ)) k.2 := by
        ext k; simp
      rw [hmul, Matrix.kronecker_mulVec_mul _ D (fun _ ↦ 1) (fun _ ↦ 1), hD1]
      simp
    rw [semiDiscreteOp_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, hsk,
      neg_zero, zero_add]
    ext ⟨q, i⟩
    rw [Pi.add_apply, satPenaltyMatrix_mulVec_entry]
    have hpen : (if q = 1 ∧ i = 0 then -(table1CBar .case2a (x 0)) * (p 0)⁻¹ *
          ((1 : ℝ) - table1ReflCoeff * 1) else 0) +
        (if q = 0 ∧ i = Fin.last N then -(table1CBar .case2a (x (Fin.last N))) *
          (p (Fin.last N))⁻¹ * ((1 : ℝ) - table1ReflCoeff * 1) else 0) = 0 := by
      simp
    rw [hpen, add_zero]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      couplingBlock_apply, table1A_case2a, table1B_case2a, table1C_case2a, table1D_case2a,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp),
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    · simp; norm_num
    · simp; norm_num
  simpa using isDiscreteEigenpair_ofReal hW heig

/-- Concrete `uniformCenteredDiff 2 N` (`1 ≤ N`) instantiation of the Case 2a bound and exact
`s = -2` eigenvalue. -/
theorem re_le_and_neg_two_table1_case2a_uniformCentered {N : ℕ} (hN : 1 ≤ N) :
    IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1B .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1C .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1D .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case2a (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (uniformGrid table1Length N 0)))
      (-(table1CBar .case2a (uniformGrid table1Length N (Fin.last N)))) (-2 : ℂ) ∧
    ∀ s : ℂ, IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1B .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1C .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1D .case2a (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case2a (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2a (uniformGrid table1Length N 0)))
      (-(table1CBar .case2a (uniformGrid table1Length N (Fin.last N)))) s → s.re ≤ 1 := by
  have hFSBP := isFSBPOperator_uniformCenteredDiff hN table1Length_pos
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
    Submodule.subset_span (Set.mem_insert _ _)
  refine ⟨?_, fun _ hs ↦ re_le_table1_case2a hFSBP h1 hs⟩
  rw [isDiscreteEigenvalue_iff]
  exact ⟨_, isDiscreteEigenpair_table1_case2a_neg_two hFSBP h1⟩

end Case2a

/-! ### 4. Case 2b and Section 6 Line 823 Erratum -/

section Case2b

/-- Exact repaired Case 2b real root `s₀ = 11 / 2` (`5.5`, repairing line 823's `s₀ = 5`). -/
theorem table1_case2b_eigenvalue0_eq : case2Eigenvalue0 2 3 2 4 1 = (11 / 2 : ℂ) := by
  rw [case2Eigenvalue0_def]
  norm_num

/-- Case 2b `n = 1` branches $s_1^\pm = 3 \pm \sqrt{6 - \frac{9}{25}\pi^2}$ are distinct, purely
real, strictly positive, with `9 / 2 < s₁^+ < 23 / 5` (`≈ 4.55`) and `7 / 5 < s₁^- < 3 / 2`
(`≈ 1.44`). -/
theorem table1_case2b_branches_n1 :
    (case2EigenvaluePlus 2 3 2 4 (12 / 10) 2 1).im = 0 ∧
      (case2EigenvalueMinus 2 3 2 4 (12 / 10) 2 1).im = 0 ∧
      9 / 2 < (case2EigenvaluePlus 2 3 2 4 (12 / 10) 2 1).re ∧
      (case2EigenvaluePlus 2 3 2 4 (12 / 10) 2 1).re < 23 / 5 ∧
      7 / 5 < (case2EigenvalueMinus 2 3 2 4 (12 / 10) 2 1).re ∧
      (case2EigenvalueMinus 2 3 2 4 (12 / 10) 2 1).re < 3 / 2 := by
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let r₁ : ℝ := 3 * 2 - Real.pi ^ 2 * (1 : ℕ) ^ 2 * (12 / 10) ^ 2 / 2 ^ 2
  have hr_lb : (9 / 4 : ℝ) < r₁ := by dsimp [r₁]; nlinarith
  have hr_ub : r₁ < (64 / 25 : ℝ) := by dsimp [r₁]; nlinarith
  have hr_nn : 0 ≤ r₁ := by linarith
  have hsq_lb : (3 / 2 : ℝ) < Real.sqrt r₁ := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hsq_ub : Real.sqrt r₁ < (8 / 5 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  obtain ⟨him, hre⟩ := complex_sqrt_ofReal_nonneg hr_nn
  rw [case2EigenvaluePlus_def, case2EigenvalueMinus_def]
  have hthree : (((2 + 4 : ℝ) : ℂ) / 2) = (3 : ℂ) := by norm_num
  rw [hthree]
  change ((3 : ℂ) + Complex.sqrt (r₁ : ℂ)).im = 0 ∧
    ((3 : ℂ) - Complex.sqrt (r₁ : ℂ)).im = 0 ∧
    9 / 2 < ((3 : ℂ) + Complex.sqrt (r₁ : ℂ)).re ∧
    ((3 : ℂ) + Complex.sqrt (r₁ : ℂ)).re < 23 / 5 ∧
    7 / 5 < ((3 : ℂ) - Complex.sqrt (r₁ : ℂ)).re ∧
    ((3 : ℂ) - Complex.sqrt (r₁ : ℂ)).re < 3 / 2
  simp only [Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re,
    Complex.re_ofNat, Complex.im_ofNat, him, hre, add_zero, sub_zero]
  exact ⟨trivial, trivial, by linarith, by linarith, by linarith, by linarith⟩

/-- For every `n ≥ 2`, the Case 2b branch eigenvalues `s_n^±` have nonzero imaginary part and
real part `3 > 0`. -/
theorem im_ne_zero_and_re_table1_case2b_branches {n : ℕ} (hn : 2 ≤ n) :
    ((case2EigenvaluePlus 2 3 2 4 (12 / 10) 2 n).im ≠ 0 ∧
        (case2EigenvaluePlus 2 3 2 4 (12 / 10) 2 n).re = 3) ∧
      ((case2EigenvalueMinus 2 3 2 4 (12 / 10) 2 n).im ≠ 0 ∧
        (case2EigenvalueMinus 2 3 2 4 (12 / 10) 2 n).re = 3) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [hpi]
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hn']
  let r : ℝ := 3 * 2 - Real.pi ^ 2 * (n : ℝ) ^ 2 * (12 / 10) ^ 2 / 2 ^ 2
  have hr : r < 0 := by
    have hpin : (36 : ℝ) < Real.pi ^ 2 * (n : ℝ) ^ 2 := by nlinarith
    dsimp [r]; linarith
  obtain ⟨him, hre⟩ := complex_sqrt_ofReal_neg hr
  rw [case2EigenvaluePlus_def, case2EigenvalueMinus_def]
  have hthree : (((2 + 4 : ℝ) : ℂ) / 2) = (3 : ℂ) := by norm_num
  rw [hthree]
  change (((3 : ℂ) + Complex.sqrt (r : ℂ)).im ≠ 0 ∧
      ((3 : ℂ) + Complex.sqrt (r : ℂ)).re = 3) ∧
    (((3 : ℂ) - Complex.sqrt (r : ℂ)).im ≠ 0 ∧
      ((3 : ℂ) - Complex.sqrt (r : ℂ)).re = 3)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Complex.add_im, show (3 : ℂ).im = 0 by norm_num, zero_add]; exact him
  · rw [Complex.add_re, show (3 : ℂ).re = 3 by norm_num, hre, add_zero]
  · rw [Complex.sub_im, show (3 : ℂ).im = 0 by norm_num, zero_sub, neg_ne_zero]; exact him
  · rw [Complex.sub_re, show (3 : ℂ).re = 3 by norm_num, hre, sub_zero]

/-- Exact characterization of the Table 1 Case 2b continuous spectrum. -/
theorem isContinuousEigenmode_table1_case2b_iff (s : ℂ) :
    (∃ What, IsContinuousEigenmode (table1A .case2b) (table1B .case2b) (table1C .case2b)
        (table1D .case2b) (table1CBar .case2b) table1Length table1ReflCoeff
        table1ReflCoeff s What) ↔
      s = (11 / 2 : ℂ) ∨ ∃ n : ℕ, 1 ≤ n ∧
        (s = case2EigenvaluePlus 2 3 2 4 (12 / 10) 2 n ∨
          s = case2EigenvalueMinus 2 3 2 4 (12 / 10) 2 n) := by
  have ha : table1A .case2b = fun _ ↦ (2 : ℝ) := funext table1A_case2b
  have hb : table1B .case2b = fun _ ↦ (3 : ℝ) := funext table1B_case2b
  have hc : table1C .case2b = fun _ ↦ (2 : ℝ) := funext table1C_case2b
  have hd : table1D .case2b = fun _ ↦ (4 : ℝ) := funext table1D_case2b
  have hcB : table1CBar .case2b = fun _ ↦ (12 / 10 : ℝ) := funext table1CBar_case2b
  rw [ha, hb, hc, hd, hcB, table1Length_eq, table1ReflCoeff_eq,
    isContinuousEigenmode_case2_refl_iff 2 3 2 4 (12 / 10) 2 1 1 (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) rfl (Or.inl rfl),
    table1_case2b_eigenvalue0_eq]

/-- Erratum disproof (Section 6, line 823 of `main.tex`): `s = 5` is NOT in the continuous
spectrum of Case 2b (`(a + R*(b+c) + d)/2 = 11/2 ≠ 5`). -/
theorem disproof_case2b_s0_eq_five :
    ¬ ∃ What, IsContinuousEigenmode (table1A .case2b) (table1B .case2b) (table1C .case2b)
      (table1D .case2b) (table1CBar .case2b) table1Length table1ReflCoeff table1ReflCoeff
      5 What := by
  rw [isContinuousEigenmode_table1_case2b_iff]
  rintro (h0 | ⟨n, hn, hp | hm⟩)
  · have hre := congrArg Complex.re h0
    norm_num at hre
  · by_cases hn1 : n = 1
    · subst hn1
      have hre := congrArg Complex.re hp
      simp only [Complex.re_ofNat] at hre
      linarith [table1_case2b_branches_n1.2.2.2.1]
    · have hn2 : 2 ≤ n := by omega
      have hre := congrArg Complex.re hp
      rw [(im_ne_zero_and_re_table1_case2b_branches hn2).1.2] at hre
      norm_num at hre
  · by_cases hn1 : n = 1
    · subst hn1
      have hre := congrArg Complex.re hm
      simp only [Complex.re_ofNat] at hre
      linarith [table1_case2b_branches_n1.2.2.2.2.2]
    · have hn2 : 2 ≤ n := by omega
      have hre := congrArg Complex.re hm
      rw [(im_ne_zero_and_re_table1_case2b_branches hn2).2.2] at hre
      norm_num at hre

/-- Universal Case 2b discrete eigenvalue bound (`s.re ≤ 23 / 4 = 5.75`) for any FSBP operator
exact on constants (`(23/4 - 2)u^2 - 5 u v + (23/4 - 4)v^2 ≥ 0` since `15/4 * 7/4 = 105/16 > 25/4`).
-/
theorem re_le_table1_case2b {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin (N + 1) → ℝ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hFSBP : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) {s : ℂ}
    (hs : IsDiscreteEigenvalue p D (fun i ↦ table1A .case2b (x i))
      (fun i ↦ table1B .case2b (x i)) (fun i ↦ table1C .case2b (x i))
      (fun i ↦ table1D .case2b (x i)) (fun i ↦ table1CBar .case2b (x i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2b (x 0))) (-(table1CBar .case2b (x (Fin.last N)))) s) :
    s.re ≤ 23 / 4 := by
  have hDc : D *ᵥ (fun i ↦ table1CBar .case2b (x i)) = 0 := by
    simp only [table1CBar_case2b]
    exact mulVec_const_eq_zero hFSBP h1 (12 / 10)
  refine re_le_of_isDiscreteEigenvalue_quad hFSBP (by simp; norm_num) (by simp; norm_num)
    table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc (fun i u v ↦ ?_) hs
  rw [hDc]
  simp only [table1A_case2b, table1B_case2b, table1C_case2b, table1D_case2b, Pi.zero_apply]
  nlinarith [sq_nonneg (7 * v - 10 * u), sq_nonneg u]

/-- Concrete instantiation of the Case 2b discrete bound for `uniformCenteredDiff 2 N` (`1 ≤ N`).
-/
theorem re_le_table1_case2b_uniformCentered {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : IsDiscreteEigenvalue (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N)
      (fun i ↦ table1A .case2b (uniformGrid table1Length N i))
      (fun i ↦ table1B .case2b (uniformGrid table1Length N i))
      (fun i ↦ table1C .case2b (uniformGrid table1Length N i))
      (fun i ↦ table1D .case2b (uniformGrid table1Length N i))
      (fun i ↦ table1CBar .case2b (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar .case2b (uniformGrid table1Length N 0)))
      (-(table1CBar .case2b (uniformGrid table1Length N (Fin.last N)))) s) :
    s.re ≤ 23 / 4 :=
  re_le_table1_case2b (isFSBPOperator_uniformCenteredDiff hN table1Length_pos)
    (Submodule.subset_span (Set.mem_insert _ _)) hs

end Case2b

end Papers.arxiv_2412_05399
