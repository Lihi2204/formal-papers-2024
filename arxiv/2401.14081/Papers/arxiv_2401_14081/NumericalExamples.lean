module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayebeh Taheri, Alireza Afzal Aghaei,
   Kourosh Parand, "Accelerating Fractional PINNs using Operational Matrices of Derivative",
   arXiv:2401.14081 (v1), https://arxiv.org/abs/2401.14081. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Papers.arxiv_2401_14081.OperationalMatrix

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Error Metrics, Analytical Benchmark Verification, and Operational Exactness

Formalizes the numerical evaluation framework and benchmark equations of Taheri, Afzal Aghaei,
and Parand (`arXiv:2401.14081v1`) under standard Lean axioms, reusing the canonical discrete
$L_2$ grid norm `NumericalAnalysis.l2GridNorm` and relative $L_2$ error
`NumericalAnalysis.relativeL2Error`:
1. Discrete error metrics ($L_1$ norm, $L_2$ norm `NumericalAnalysis.l2GridNorm (yhat - y)`,
   $L_\infty$ norm, relative $L_2$ error `NumericalAnalysis.relativeL2Error y yhat`, and mean
   absolute error), together with nonnegativity, identity of indiscernibles, and sharp norm
   comparison inequalities.
2. Exact analytical verification of all eight benchmark delay differential equations, pantograph
   equations, fractional delay differential equations, and fractional differential-algebraic
   systems, plus a counterexample showing that the literal misprint in the first nonlinear delay
   differential equation fails at $x = 0$.
3. End-to-end exactness of the Caputo operational matrix residual on linear fractional differential
   models with affine exact solutions across arbitrary strictly increasing grids.

## Main declarations

- `Papers.arxiv_2401_14081.errorL1Norm`, `Papers.arxiv_2401_14081.errorLinfNorm`,
  `Papers.arxiv_2401_14081.errorMAE`,
  `Papers.arxiv_2401_14081.relativeL2Error_eq_l2GridNorm_div`,
  `Papers.arxiv_2401_14081.errorLinfNorm_le_l2GridNorm`,
  `Papers.arxiv_2401_14081.l2GridNorm_le_errorL1Norm`,
  `Papers.arxiv_2401_14081.errorL1Norm_eq_nat_mul_errorMAE`,
  `Papers.arxiv_2401_14081.l2GridNorm_le_sqrt_nat_mul_errorLinfNorm`.
- `Papers.arxiv_2401_14081.example1_exact_solution`,
  `Papers.arxiv_2401_14081.example1_literal_misprint_fails`,
  `Papers.arxiv_2401_14081.example2_exact_solution`,
  `Papers.arxiv_2401_14081.example3_exact_solution`,
  `Papers.arxiv_2401_14081.example4_exact_solution`,
  `Papers.arxiv_2401_14081.example5_exact_solution`,
  `Papers.arxiv_2401_14081.example6_exact_solution`,
  `Papers.arxiv_2401_14081.example7_exact_solution`,
  `Papers.arxiv_2401_14081.example8_exact_solution`.
- `Papers.arxiv_2401_14081.caputoOpMatrix_mulVec_linear_fdde_exact`.
-/

public section

open Filter MeasureTheory Matrix NumericalAnalysis Set
open scoped Topology

namespace Papers.arxiv_2401_14081

/-! ### Discrete Error Metrics and Sharp Norm Inequalities -/

section ErrorMetrics

/-- Discrete $L_1$ error norm $\sum_{i=1}^n |\hat{y}_i - y_i|$ (Table 1). -/
def errorL1Norm {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |yhat i - y i|

/-- Discrete $L_\infty$ error norm $\max_{1 \le i \le n} |\hat{y}_i - y_i|$ (vanishing when
$n = 0$; Table 1). -/
noncomputable def errorLinfNorm {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |yhat i - y i|)
  else 0

/-- Mean absolute error $\frac{1}{n} \sum_{i=1}^n |\hat{y}_i - y_i|$
(Table 1). -/
noncomputable def errorMAE {n : ℕ} (y yhat : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * errorL1Norm y yhat

/-- Definitional unfolding of `errorL1Norm`. -/
theorem errorL1Norm_def {n : ℕ} (y yhat : Fin n → ℝ) :
    errorL1Norm y yhat = ∑ i : Fin n, |yhat i - y i| := by
  rw [errorL1Norm]

/-- Definitional unfolding of `errorLinfNorm`. -/
theorem errorLinfNorm_def {n : ℕ} (y yhat : Fin n → ℝ) :
    errorLinfNorm y yhat =
      if hn : 0 < n then
        Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |yhat i - y i|)
      else 0 := by
  rw [errorLinfNorm]

/-- Evaluation of `errorLinfNorm` for nonempty grids $0 < n$. -/
@[simp]
theorem errorLinfNorm_of_pos {n : ℕ} (hn : 0 < n) (y yhat : Fin n → ℝ) :
    errorLinfNorm y yhat =
      Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |yhat i - y i|) := by
  rw [errorLinfNorm_def, dite_eq_left hn]

/-- Evaluation of `errorLinfNorm` on an empty grid $n = 0$. -/
@[simp]
theorem errorLinfNorm_zero_dim (y yhat : Fin 0 → ℝ) :
    errorLinfNorm y yhat = 0 := by
  rw [errorLinfNorm_def, dite_eq_right (Nat.not_lt_zero 0)]

/-- Definitional unfolding of `errorMAE`. -/
theorem errorMAE_def {n : ℕ} (y yhat : Fin n → ℝ) :
    errorMAE y yhat = (1 / (n : ℝ)) * errorL1Norm y yhat := by
  rw [errorMAE]

/-- Table 1 relative $L_2$ error formula $\|\hat{y} - y\|_2 / \|y\|_2$ expressed via
`NumericalAnalysis.relativeL2Error` and `NumericalAnalysis.l2GridNorm`. -/
theorem relativeL2Error_eq_l2GridNorm_div {n : ℕ} (y yhat : Fin n → ℝ) :
    NumericalAnalysis.relativeL2Error y yhat =
      NumericalAnalysis.l2GridNorm (yhat - y) / NumericalAnalysis.l2GridNorm y := by
  rw [NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_sub_comm]

/-- Nonnegativity of `errorL1Norm`. -/
theorem errorL1Norm_nonneg {n : ℕ} (y yhat : Fin n → ℝ) :
    0 ≤ errorL1Norm y yhat := by
  rw [errorL1Norm_def]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (yhat i - y i)

/-- Nonnegativity of `errorLinfNorm`. -/
theorem errorLinfNorm_nonneg {n : ℕ} (y yhat : Fin n → ℝ) :
    0 ≤ errorLinfNorm y yhat := by
  by_cases hn : 0 < n
  · rw [errorLinfNorm_of_pos hn]
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ |yhat i - y i|) (Finset.mem_univ ⟨0, hn⟩))
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [errorLinfNorm_zero_dim]

/-- Nonnegativity of `errorMAE`. -/
theorem errorMAE_nonneg {n : ℕ} (y yhat : Fin n → ℝ) :
    0 ≤ errorMAE y yhat := by
  rw [errorMAE_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n)) (errorL1Norm_nonneg y yhat)

/-- Identity of indiscernibles for `errorL1Norm`. -/
theorem errorL1Norm_eq_zero_iff {n : ℕ} (y yhat : Fin n → ℝ) :
    errorL1Norm y yhat = 0 ↔ yhat = y := by
  rw [errorL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (yhat i - y i)]
  simp [sub_eq_zero, funext_iff]

/-- Identity of indiscernibles for `errorLinfNorm`. -/
theorem errorLinfNorm_eq_zero_iff {n : ℕ} (y yhat : Fin n → ℝ) :
    errorLinfNorm y yhat = 0 ↔ yhat = y := by
  by_cases hn : 0 < n
  · rw [errorLinfNorm_of_pos hn]
    constructor
    · intro h
      ext i
      have hle : |yhat i - y i| ≤ 0 := h ▸
        Finset.le_sup' (fun j : Fin n ↦ |yhat j - y j|) (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    · intro h
      subst h
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp) ?_
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun j : Fin n ↦ |yhat j - yhat j|) (Finset.mem_univ ⟨0, hn⟩))
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [errorLinfNorm_zero_dim]
    exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ rfl⟩

/-- Entrywise bound $| \hat{y}_i - y_i | \le \|\hat{y} - y\|_\infty$. -/
theorem abs_sub_le_errorLinfNorm {n : ℕ} (y yhat : Fin n → ℝ) (i : Fin n) :
    |yhat i - y i| ≤ errorLinfNorm y yhat := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  rw [errorLinfNorm_of_pos hn]
  exact Finset.le_sup' (fun j : Fin n ↦ |yhat j - y j|) (Finset.mem_univ i)

/-- Sharp norm comparison $L_\infty \le L_2$ on `NumericalAnalysis.l2GridNorm`. -/
theorem errorLinfNorm_le_l2GridNorm {n : ℕ} (y yhat : Fin n → ℝ) :
    errorLinfNorm y yhat ≤ NumericalAnalysis.l2GridNorm (yhat - y) := by
  by_cases hn : 0 < n
  · rw [errorLinfNorm_of_pos hn, NumericalAnalysis.l2GridNorm_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hsq : |yhat i - y i| ^ 2 ≤ ∑ j : Fin n, ((yhat - y) j) ^ 2 := by
      rw [sq_abs (yhat i - y i)]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ ((yhat - y) j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    calc |yhat i - y i| = Real.sqrt (|yhat i - y i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin n, ((yhat - y) j) ^ 2) := Real.sqrt_le_sqrt hsq
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [errorLinfNorm_zero_dim]
    exact NumericalAnalysis.l2GridNorm_nonneg _

/-- Sharp norm comparison $L_2 \le L_1$ on `NumericalAnalysis.l2GridNorm`. -/
theorem l2GridNorm_le_errorL1Norm {n : ℕ} (y yhat : Fin n → ℝ) :
    NumericalAnalysis.l2GridNorm (yhat - y) ≤ errorL1Norm y yhat := by
  rw [NumericalAnalysis.l2GridNorm_def, Real.sqrt_le_left (errorL1Norm_nonneg y yhat),
    errorL1Norm_def, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply, ← sq_abs, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact Finset.single_le_sum (f := fun j : Fin n ↦ |yhat j - y j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Exact relation $L_1 = n \cdot \mathrm{MAE}$. -/
theorem errorL1Norm_eq_nat_mul_errorMAE {n : ℕ} (y yhat : Fin n → ℝ) :
    errorL1Norm y yhat = (n : ℝ) * errorMAE y yhat := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [errorL1Norm_def]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [errorMAE_def, ← mul_assoc, mul_one_div_cancel hnR, one_mul]

/-- Sharp norm comparison $L_2 \le \sqrt{n}\, L_\infty$ on `NumericalAnalysis.l2GridNorm`. -/
theorem l2GridNorm_le_sqrt_nat_mul_errorLinfNorm {n : ℕ} (y yhat : Fin n → ℝ) :
    NumericalAnalysis.l2GridNorm (yhat - y) ≤ Real.sqrt (n : ℝ) * errorLinfNorm y yhat := by
  rw [NumericalAnalysis.l2GridNorm_def]
  have hsum : ∑ i : Fin n, ((yhat - y) i) ^ 2 ≤ (n : ℝ) * errorLinfNorm y yhat ^ 2 := by
    calc ∑ i : Fin n, ((yhat - y) i) ^ 2
        ≤ ∑ _ : Fin n, errorLinfNorm y yhat ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Pi.sub_apply, ← sq_abs]
          exact sq_le_sq.mpr
            (by rw [abs_abs, abs_of_nonneg (errorLinfNorm_nonneg y yhat)]
                exact abs_sub_le_errorLinfNorm y yhat i)
      _ = (n : ℝ) * errorLinfNorm y yhat ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, ((yhat - y) i) ^ 2)
      ≤ Real.sqrt ((n : ℝ) * errorLinfNorm y yhat ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * Real.sqrt (errorLinfNorm y yhat ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt (n : ℝ) * errorLinfNorm y yhat := by
        rw [Real.sqrt_sq (errorLinfNorm_nonneg y yhat)]

end ErrorMetrics

/-! ### Exact Analytical Verification of Benchmark Examples -/

section AnalyticalBenchmarks

private lemma deriv_exp_neg : deriv (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ -Real.exp (-t) := by
  ext t
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg t).exp
  exact h.deriv.trans (by ring)

private lemma deriv_x_mul_sin :
    deriv (fun t : ℝ ↦ t * Real.sin t) = fun t ↦ Real.sin t + t * Real.cos t := by
  ext t
  have h : HasDerivAt (fun s : ℝ ↦ s * Real.sin s)
      (1 * Real.sin t + t * Real.cos t) t :=
    (hasDerivAt_id' t).mul (Real.hasDerivAt_sin t)
  exact h.deriv.trans (by ring)

private lemma caputoDeriv_rpow_const {α β x : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hx : 0 < x) :
    caputoDeriv α 0 (fun t : ℝ ↦ t ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * x ^ (β - α) := by
  have h := caputoDeriv_sub_rpow (α := α) (β := β) (a := 0) (x := x) hα1 hβ hx
  simpa only [sub_zero] using h

private lemma caputoDeriv_sq_half {x : ℝ} (hx : 0 < x) :
    caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t ^ 2) x =
      (8 / (3 * Real.sqrt Real.pi)) * x ^ (3 / 2 : ℝ) := by
  have hfun : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t ^ (2 : ℝ) := by
    ext t; exact (Real.rpow_natCast t 2).symm
  rw [hfun, caputoDeriv_rpow_const (by norm_num) (by norm_num) hx,
    show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    ring
  have hG52 : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG3, hG52]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]
  ring

private lemma caputoDeriv_id_half {x : ℝ} (hx : 0 < x) :
    caputoDeriv (1 / 2) 0 (fun t : ℝ ↦ t) x = (2 / Real.sqrt Real.pi) * x ^ (1 / 2 : ℝ) := by
  have hfun : (fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ (1 : ℝ) := by
    ext t; exact (Real.rpow_one t).symm
  rw [hfun, caputoDeriv_rpow_const (by norm_num) zero_lt_one hx,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG32 : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hG2, hG32]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

/-- **First nonlinear delay differential equation exact solution**:
$y(x) = e^{-x}$ satisfies $y(0) = 1$ and
$y'(x) + e^x y'(x - \sin(x^2)) + \cos(x) y(x - \sin(x)) =
-e^{-x} - e^{\sin(x^2)} + \cos(x) e^{\sin(x) - x}$ for all $x \in \mathbb{R}$. -/
theorem example1_exact_solution :
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    y 0 = 1 ∧ ∀ x : ℝ,
      deriv y x + Real.exp x * deriv y (x - Real.sin (x ^ 2)) +
          Real.cos x * y (x - Real.sin x) =
        -Real.exp (-x) - Real.exp (Real.sin (x ^ 2)) +
          Real.cos x * Real.exp (Real.sin x - x) := by
  intro y
  refine ⟨by simp [y], fun x ↦ ?_⟩
  have hd : deriv y = fun t ↦ -Real.exp (-t) := deriv_exp_neg
  rw [hd]
  dsimp only [y]
  have hexp1 :
      Real.exp x * -Real.exp (-(x - Real.sin (x ^ 2))) = -Real.exp (Real.sin (x ^ 2)) := by
    rw [mul_neg, ← Real.exp_add]
    congr 2
    ring
  have hexp2 : Real.exp (-(x - Real.sin x)) = Real.exp (Real.sin x - x) := by
    congr 1
    ring
  rw [hexp1, hexp2]
  ring

/-- **Counterexample for the literal misprint in the first delay differential equation**:
replacing the delayed argument $x - \sin(x^2)$ inside $y'(\cdot)$ by $y(x) - \sin(x^2)$ breaks
equality at $x = 0$ for $y(x) = e^{-x}$, giving $-e^{-1} \ne -1$. -/
theorem example1_literal_misprint_fails :
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    deriv y 0 + Real.exp 0 * deriv y (y 0 - Real.sin (0 ^ 2)) +
        Real.cos 0 * y (0 - Real.sin 0) ≠
      -Real.exp (-0) - Real.exp (Real.sin (0 ^ 2)) +
        Real.cos 0 * Real.exp (Real.sin 0 - 0) := by
  intro y
  rw [deriv_exp_neg]
  dsimp only [y]
  simp only [neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sin_zero, sub_zero, Real.cos_zero, one_mul, mul_one]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Second nonlinear delay differential equation exact solution**:
$y(x) = e^x$ satisfies $y(0) = 1$ and
$y'(x) + \sqrt{\cos(x)} y'(\sqrt{x}) + (\sin(\sqrt{x}) + e^x) y(\sin(x)) =
e^x + \sqrt{\cos(x)} e^{\sqrt{x}} + (\sin(\sqrt{x}) + e^x) e^{\sin(x)}$ for all $x \in [0, 1]$. -/
theorem example2_exact_solution :
    let y : ℝ → ℝ := Real.exp
    y 0 = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      deriv y x + Real.sqrt (Real.cos x) * deriv y (Real.sqrt x) +
          (Real.sin (Real.sqrt x) + Real.exp x) * y (Real.sin x) =
        Real.exp x + Real.sqrt (Real.cos x) * Real.exp (Real.sqrt x) +
          (Real.sin (Real.sqrt x) + Real.exp x) * Real.exp (Real.sin x) := by
  intro y
  refine ⟨Real.exp_zero, fun x _ ↦ ?_⟩
  dsimp only [y]
  rw [Real.deriv_exp]

/-- **First pantograph delay differential equation exact solution**:
$y(x) = e^{-x}$ satisfies $y(0) = 1$ and $y'(x) = \frac{1}{2} y(qx) - y(x) - \frac{1}{2} e^{-qx}$
for all $q, x \in \mathbb{R}$. -/
theorem example3_exact_solution (q : ℝ) :
    let y : ℝ → ℝ := fun x ↦ Real.exp (-x)
    y 0 = 1 ∧ ∀ x : ℝ,
      deriv y x = (1 / 2) * y (q * x) - y x - (1 / 2) * Real.exp (-(q * x)) := by
  intro y
  refine ⟨by simp [y], fun x ↦ ?_⟩
  rw [deriv_exp_neg]
  dsimp only [y]
  ring

/-- **Second pantograph delay differential equation exact solution**:
$y(x) = e^x$ satisfies $y(0) = 1$ and $y'(x) = \frac{1}{2} y(x) + \frac{1}{2} e^{x/2} y(x/2)$
for all $x \in \mathbb{R}$. -/
theorem example4_exact_solution :
    let y : ℝ → ℝ := Real.exp
    y 0 = 1 ∧ ∀ x : ℝ,
      deriv y x = (1 / 2) * y x + (1 / 2) * Real.exp (x / 2) * y (x / 2) := by
  intro y
  refine ⟨Real.exp_zero, fun x ↦ ?_⟩
  dsimp only [y]
  rw [Real.deriv_exp, mul_assoc, ← Real.exp_add, add_halves]
  ring

/-- **First fractional delay differential equation exact solution**:
$y(x) = x^3$ satisfies $y(0) = 0$ and
$({}_0^C D_{0^+}^{3/10} y)(x) =
y(x - 1) - y(x) + 1 - 3x + 3x^2 + \frac{2000 x^{27/10}}{1071 \Gamma(7/10)}$
for all $x > 0$. -/
theorem example5_exact_solution :
    let y : ℝ → ℝ := fun x ↦ x ^ 3
    y 0 = 0 ∧ ∀ {x : ℝ}, 0 < x →
      caputoDeriv (3 / 10) 0 y x =
        y (x - 1) - y x + 1 - 3 * x + 3 * x ^ 2 +
          (2000 * x ^ (27 / 10 : ℝ)) / (1071 * Real.Gamma (7 / 10)) := by
  intro y
  refine ⟨by simp [y], fun {x} hx ↦ ?_⟩
  have hcap : caputoDeriv (3 / 10) 0 y x =
      caputoDeriv (3 / 10) 0 (fun t : ℝ ↦ t ^ (3 : ℝ)) x := by
    congr 1
    ext t
    exact (Real.rpow_natCast t 3).symm
  rw [hcap, caputoDeriv_rpow_const (by norm_num) (by norm_num) hx,
    show (3 : ℝ) + 1 = 4 by norm_num, show (4 : ℝ) - 3 / 10 = 37 / 10 by norm_num,
    show (3 : ℝ) - 3 / 10 = 27 / 10 by norm_num]
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    ring
  have hG37 : Real.Gamma (37 / 10) = (3213 / 1000) * Real.Gamma (7 / 10) := by
    rw [show (37 : ℝ) / 10 = 27 / 10 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (27 : ℝ) / 10 = 17 / 10 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (17 : ℝ) / 10 = 7 / 10 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hpoly : y (x - 1) - y x + 1 - 3 * x + 3 * x ^ 2 = 0 := by
    dsimp only [y]
    ring
  rw [hG4, hG37, hpoly, zero_add]
  have hG7 : Real.Gamma (7 / 10) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG7]
  ring

/-- **Second fractional delay differential equation exact solution**:
$y(x) = x^2 - x$ satisfies $y(0) = 0$ and
$({}_0^C D_{0^+}^{1/2} y)(x) = y(x/3) + y(x)^2 +
(\frac{8}{3\sqrt{\pi}} x^{3/2} - \frac{2}{\sqrt{\pi}} x^{1/2} -
x^4 + 2x^3 - \frac{10}{9} x^2 + \frac{1}{3} x)$
for all $x > 0$. -/
theorem example6_exact_solution :
    let y : ℝ → ℝ := fun x ↦ x ^ 2 - x
    y 0 = 0 ∧ ∀ {x : ℝ}, 0 < x →
      caputoDeriv (1 / 2) 0 y x =
        y ((1 / 3) * x) + y x ^ 2 +
          ((8 / (3 * Real.sqrt Real.pi)) * x ^ (3 / 2 : ℝ) -
            (2 / Real.sqrt Real.pi) * x ^ (1 / 2 : ℝ) -
            x ^ 4 + 2 * x ^ 3 - (10 / 9) * x ^ 2 + (1 / 3) * x) := by
  intro y
  refine ⟨by simp [y], fun {x} hx ↦ ?_⟩
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
    ext t
    simp
  have hd2 : deriv (fun t : ℝ ↦ t) = fun _ : ℝ ↦ 1 := by
    ext t
    exact (hasDerivAt_id' t).deriv
  have hd_sub : deriv y = deriv (fun t : ℝ ↦ t ^ 2) - deriv (fun t : ℝ ↦ t) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    rw [Pi.sub_apply, h1.deriv, h2.deriv]
    exact (h1.sub h2).deriv
  have hint1 : RiemannLiouvilleIntegrable (1 - 1 / 2) 0 (deriv (fun t : ℝ ↦ t ^ 2)) x := by
    rw [hd1]
    exact ContinuousOn.riemannLiouvilleIntegrable (by norm_num)
      (continuous_const.mul continuous_id).continuousOn
  have hint2 : RiemannLiouvilleIntegrable (1 - 1 / 2) 0 (deriv (fun t : ℝ ↦ t)) x := by
    rw [hd2]
    exact ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuous_const.continuousOn
  have hcap : caputoDeriv (1 / 2) 0 y x =
      (8 / (3 * Real.sqrt Real.pi)) * x ^ (3 / 2 : ℝ) -
        (2 / Real.sqrt Real.pi) * x ^ (1 / 2 : ℝ) := by
    rw [caputoDeriv_def, hd_sub, riemannLiouvilleIntegral_sub hint1 hint2,
      ← caputoDeriv_def, ← caputoDeriv_def, caputoDeriv_sq_half hx, caputoDeriv_id_half hx]
  have hpoly :
      y ((1 / 3) * x) + y x ^ 2 - x ^ 4 + 2 * x ^ 3 - (10 / 9) * x ^ 2 + (1 / 3) * x = 0 := by
    dsimp only [y]
    ring
  rw [hcap]
  linarith

/-- **Nonlinear differential-algebraic system exact solution**:
$y_1(x) = x \sin(x)$, $y_2(x) = \tan(x)$, and $y_3(x) = x \cos(x)$ satisfy
$y_1(0) = y_2(0) = y_3(0) = 0$ and all three equations of the nonlinear DAE system on $[0, 1]$. -/
theorem example7_exact_solution :
    let y₁ : ℝ → ℝ := fun x ↦ x * Real.sin x
    let y₂ : ℝ → ℝ := Real.tan
    let y₃ : ℝ → ℝ := fun x ↦ x * Real.cos x
    (y₁ 0 = 0 ∧ y₂ 0 = 0 ∧ y₃ 0 = 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        deriv y₁ x = y₁ x - y₃ x * y₂ x + Real.sin x + x * Real.cos x ∧
        deriv y₂ x = x * y₃ x + y₁ x ^ 2 + (Real.cos x ^ 2)⁻¹ -
          x ^ 2 * (Real.cos x + Real.sin x ^ 2) ∧
        (0 : ℝ) = y₁ x - y₃ x + x * (Real.cos x - Real.sin x) := by
  intro y₁ y₂ y₃
  refine ⟨⟨by simp [y₁], by simp [y₂], by simp [y₃]⟩, fun x hx ↦ ?_⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_x_mul_sin]
    dsimp only [y₁, y₂, y₃]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne]
    ring
  · dsimp only [y₁, y₂, y₃]
    rw [(Real.hasDerivAt_tan hcos_ne).deriv]
    ring
  · dsimp only [y₁, y₃]
    ring

/-- **Linear fractional differential-algebraic system exact solution**:
$y_1(x) = x^{5/2}$, $y_2(x) = x^2$, $y_3(x) = \sin(x)$ satisfy $y_1(0) = y_2(0) = y_3(0) = 0$ and
all three equations of the linear fractional DAE system for $x > 0$. -/
theorem example8_exact_solution :
    let y₁ : ℝ → ℝ := fun x ↦ x ^ (5 / 2 : ℝ)
    let y₂ : ℝ → ℝ := fun x ↦ x ^ 2
    let y₃ : ℝ → ℝ := Real.sin
    (y₁ 0 = 0 ∧ y₂ 0 = 0 ∧ y₃ 0 = 0) ∧
      ∀ {x : ℝ}, 0 < x →
        caputoDeriv (1 / 2) 0 y₁ x + 2 * y₁ x -
            (Real.Gamma (7 / 2) / Real.Gamma 3) * y₂ x + y₃ x =
          2 * x ^ (5 / 2 : ℝ) + Real.sin x ∧
        caputoDeriv (1 / 2) 0 y₂ x + y₂ x + y₃ x =
          (Real.Gamma 3 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ) + x ^ 2 + Real.sin x ∧
        2 * y₁ x + y₂ x - y₃ x = 2 * x ^ (5 / 2 : ℝ) + x ^ 2 - Real.sin x := by
  intro y₁ y₂ y₃
  refine ⟨⟨by simp [y₁], by simp [y₂], Real.sin_zero⟩, fun {x} hx ↦ ?_⟩
  have hcap1 : caputoDeriv (1 / 2) 0 y₁ x = (Real.Gamma (7 / 2) / Real.Gamma 3) * x ^ 2 := by
    dsimp only [y₁]
    rw [caputoDeriv_rpow_const (by norm_num) (by norm_num) hx,
      show (5 : ℝ) / 2 + 1 = 7 / 2 by norm_num, show (7 : ℝ) / 2 - 1 / 2 = 3 by norm_num,
      show (5 : ℝ) / 2 - 1 / 2 = 2 by norm_num, Real.rpow_two]
  have hcap2 : caputoDeriv (1 / 2) 0 y₂ x =
      (Real.Gamma 3 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ) := by
    have hfun : y₂ = fun t : ℝ ↦ t ^ (2 : ℝ) := by
      ext t; exact (Real.rpow_natCast t 2).symm
    rw [hfun, caputoDeriv_rpow_const (by norm_num) (by norm_num) hx,
      show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
  refine ⟨?_, ?_, rfl⟩
  · rw [hcap1]
    dsimp only [y₁, y₂, y₃]
    ring
  · rw [hcap2]

end AnalyticalBenchmarks

/-! ### End-to-End Operational Matrix Exactness on Linear Fractional Models -/

section OperationalExactness

/-- **End-to-end exactness of the Caputo operational matrix on linear fractional differential
models with affine solutions**: for $0 < \alpha < 1$, any strictly increasing grid
$0 = t_0 < t_1 < \dots < t_{n-1}$, and the linear Caputo equation
$({}_0^C D_{0^+}^\alpha y)(x) = \lambda y(x) + g(x)$ with affine exact solution $y(x) = c_0 + c_1 x$
and source term $g(x) = \frac{c_1 x^{1-\alpha}}{\Gamma(2-\alpha)} - \lambda(c_0 + c_1 x)$,
the operational matrix residual $\mathcal{A}\mathbf{y} - (\lambda \mathbf{y} + \mathbf{g})$ vanishes
identically at every grid node $i \in \mathrm{Fin}\,n$. -/
theorem caputoOpMatrix_mulVec_linear_fdde_exact {α : ℝ} (hα1 : α < 1) {n : ℕ}
    {t : Fin n → ℝ} (ht : StrictMono t)
    (ht0 : ∀ hn : 0 < n, t ⟨0, hn⟩ = 0) (lam c₀ c₁ : ℝ) :
    let y : ℝ → ℝ := fun x ↦ c₀ + c₁ * x
    let g : ℝ → ℝ := fun x ↦ c₁ * x ^ (1 - α) / Real.Gamma (2 - α) - lam * (c₀ + c₁ * x)
    let yVec : Fin n → ℝ := fun j ↦ y (t j)
    let gVec : Fin n → ℝ := fun j ↦ g (t j)
    ∀ i : Fin n, (caputoOpMatrix α t *ᵥ yVec) i - (lam * yVec i + gVec i) = 0 := by
  intro y g yVec gVec i
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have ht0i : t ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ = 0 :=
    ht0 (lt_of_le_of_lt (Nat.zero_le _) i.2)
  have hti_nn : 0 ≤ t i := ht0i ▸ ht.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have haff := caputoOpMatrix_mulVec_affine_eq_caputoDeriv hα1 ht i ht0i c₀ c₁
  have hd : deriv y = fun _ : ℝ ↦ c₁ := by
    ext x
    exact (((hasDerivAt_id' x).const_mul c₁).const_add c₀).deriv.trans (by ring)
  have hcap : caputoDeriv α 0 y (t i) = c₁ * (t i) ^ (1 - α) / Real.Gamma (2 - α) := by
    rw [caputoDeriv_def, hd, riemannLiouvilleIntegral_const h1α hti_nn c₁, smul_eq_mul,
      sub_zero, show 1 - α + 1 = 2 - α by ring]
    ring
  change (caputoOpMatrix α t *ᵥ (fun j ↦ c₀ + c₁ * t j)) i -
    (lam * (c₀ + c₁ * t i) +
      (c₁ * (t i) ^ (1 - α) / Real.Gamma (2 - α) - lam * (c₀ + c₁ * t i))) = 0
  rw [haff]
  change caputoDeriv α 0 y (t i) -
    (lam * (c₀ + c₁ * t i) +
      (c₁ * (t i) ^ (1 - α) / Real.Gamma (2 - α) - lam * (c₀ + c₁ * t i))) = 0
  rw [hcap]
  ring

end OperationalExactness

end Papers.arxiv_2401_14081
