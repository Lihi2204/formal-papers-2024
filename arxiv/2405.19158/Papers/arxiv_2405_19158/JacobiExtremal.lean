module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "On reverse
   Markov-Nikol'skii inequalities for polynomials with restricted zeros", arXiv:2405.19158,
   https://arxiv.org/abs/2405.19158, DOI: https://doi.org/10.1016/j.jat.2024.106097. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RestrictedZeros.Defs
public import Mathlib.Algebra.Polynomial.Splits
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Extremal Symmetric Jacobi Polynomials $Q_n(x) = (1 - x^2)^n$ (`arXiv:2405.19158v1`)

Formalization of the extremal symmetric Jacobi-type polynomial family $Q_n(x) = (1 - x^2)^n$ over
$\mathbb{R}$ and its complex lift over $\mathbb{C}$, membership in the canonical restricted-zero
classes `Polynomial.unitIntervalZeroClass (2 * n)` ($\Pi_{2n}$) and
`Polynomial.upperHalfDiskZeroClass (2 * n)` ($\Pi_{2n}(D^+)$), explicit first and second derivative
formulas, pointwise split bounds on $[-1/\sqrt{2n - 1}, 1/\sqrt{2n - 1}]$ and its complement,
exact Beta-integral identities and two-sided $L^q$/$L^p$ asymptotics for $Q_n$ and $Q_n'$, and
the strict upper display estimate for $\int_{-1}^1 |Q_n''(x)|^p\,dx$
(`main.tex`, lines 79–85 and lines 162–174).

## Main declarations

- `Papers.«arxiv-2405.19158».jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPoly_def`,
  `Papers.«arxiv-2405.19158».eval_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex_def`,
  `Papers.«arxiv-2405.19158».eval_jacobiSymmetricPolyComplex`,
  `Papers.«arxiv-2405.19158».norm_eval_jacobiSymmetricPolyComplex_ofReal`,
  `Papers.«arxiv-2405.19158».norm_eval_derivative_jacobiSymmetricPolyComplex_ofReal`,
  `Papers.«arxiv-2405.19158».norm_eval_derivative_derivative_jacobiSymmetricPolyComplex_ofReal`.
- `Papers.«arxiv-2405.19158».degree_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPoly_ne_zero`,
  `Papers.«arxiv-2405.19158».degree_jacobiSymmetricPolyComplex`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex_ne_zero`,
  `Papers.«arxiv-2405.19158».splits_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».isRoot_jacobiSymmetricPoly_iff`,
  `Papers.«arxiv-2405.19158».mem_Icc_of_isRoot_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex_mem_unitIntervalZeroClass`,
  `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex_mem_upperHalfDiskZeroClass`.
- `Papers.«arxiv-2405.19158».derivative_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».eval_derivative_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».derivative_derivative_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».eval_derivative_derivative_jacobiSymmetricPoly`,
  `Papers.«arxiv-2405.19158».abs_sq_mul_two_mul_sub_one_sub_one_le_one`,
  `Papers.«arxiv-2405.19158».sq_mul_two_mul_sub_one_sub_one_pos`,
  `Papers.«arxiv-2405.19158».sq_mul_two_mul_sub_one_sub_one_lt`.
- `Papers.«arxiv-2405.19158».integral_rpow_mul_one_sub_sq_rpow`,
  `Papers.«arxiv-2405.19158».integral_abs_eval_jacobiSymmetricPoly_rpow`,
  `Papers.«arxiv-2405.19158».integral_abs_eval_derivative_jacobiSymmetricPoly_rpow`,
  `Papers.«arxiv-2405.19158».integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow_lt`,
  `Papers.«arxiv-2405.19158».isTheta_beta_add_mul_natCast`,
  `Papers.«arxiv-2405.19158».isTheta_integral_abs_eval_jacobiSymmetricPoly_rpow`,
  `Papers.«arxiv-2405.19158».isTheta_integral_abs_eval_derivative_jacobiSymmetricPoly_rpow`,
  `Papers.«arxiv-2405.19158».sSup_abs_eval_jacobiSymmetricPoly`.

## Source correspondence

- `main.tex` (`arXiv:2405.19158v1`, lines 79–85 and lines 162–174):
  - Line 79 & line 162 ($Q_n(x) = (1 - x^2)^n \in \Pi_{2n} \subseteq \Pi_{2n}(D^+)$):
    `Papers.«arxiv-2405.19158».jacobiSymmetricPoly`,
    `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex`,
    `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex_mem_unitIntervalZeroClass`,
    `Papers.«arxiv-2405.19158».jacobiSymmetricPolyComplex_mem_upperHalfDiskZeroClass`,
    `Papers.«arxiv-2405.19158».sSup_abs_eval_jacobiSymmetricPoly`.
  - Lines 82–83 ($\int_{-1}^1 |Q_n'(x)|^p\,dx \asymp n^{(p-1)/2}$ and
    $\int_{-1}^1 |Q_n(x)|^q\,dx \asymp n^{-1/2}$):
    `Papers.«arxiv-2405.19158».integral_abs_eval_jacobiSymmetricPoly_rpow`,
    `Papers.«arxiv-2405.19158».integral_abs_eval_derivative_jacobiSymmetricPoly_rpow`,
    `Papers.«arxiv-2405.19158».isTheta_integral_abs_eval_jacobiSymmetricPoly_rpow`,
    `Papers.«arxiv-2405.19158».isTheta_integral_abs_eval_derivative_jacobiSymmetricPoly_rpow`.
  - Line 167 ($Q_n''(x) = 2n(1 - x^2)^{n - 2}\{x^2(2n - 1) - 1\}$):
    `Papers.«arxiv-2405.19158».derivative_derivative_jacobiSymmetricPoly`,
    `Papers.«arxiv-2405.19158».eval_derivative_derivative_jacobiSymmetricPoly`.
  - Lines 168–169 ($|x^2(2n - 1) - 1| \le 1$ for $|x| \le 1/\sqrt{2n - 1}$ and
    $0 < x^2(2n - 1) - 1 < 2nx^2$ for $|x| > 1/\sqrt{2n - 1}$):
    `Papers.«arxiv-2405.19158».abs_sq_mul_two_mul_sub_one_sub_one_le_one`,
    `Papers.«arxiv-2405.19158».sq_mul_two_mul_sub_one_sub_one_pos`,
    `Papers.«arxiv-2405.19158».sq_mul_two_mul_sub_one_sub_one_lt`.
  - Lines 170–173 (upper display bound for $\int_{-1}^1 |Q_n''(x)|^p\,dx$):
    `Papers.«arxiv-2405.19158».integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow_lt`.
-/

public section

namespace Papers.arxiv_2405_19158

open Polynomial Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Polynomial ENNReal Topology

/-! ### Extremal Polynomial Family, Complex Lift, and Restricted-Zero Membership -/

/-- The extremal symmetric Jacobi-type polynomial $Q_n(x) = (1 - x^2)^n$ over $\mathbb{R}$. -/
noncomputable def jacobiSymmetricPoly (n : ℕ) : ℝ[X] := (1 - X ^ 2) ^ n

/-- Unfolding equation for `jacobiSymmetricPoly`. -/
theorem jacobiSymmetricPoly_def (n : ℕ) : jacobiSymmetricPoly n = (1 - X ^ 2) ^ n := by rfl

/-- Evaluation of `jacobiSymmetricPoly n` at a real point $x$ equals $(1 - x^2)^n$. -/
@[simp, grind =]
theorem eval_jacobiSymmetricPoly (n : ℕ) (x : ℝ) :
    (jacobiSymmetricPoly n).eval x = (1 - x ^ 2) ^ n := by
  simp [jacobiSymmetricPoly_def]

/-- Complex polynomial lift $Q_n \in \mathbb{C}[X]$ of `jacobiSymmetricPoly n`. -/
noncomputable def jacobiSymmetricPolyComplex (n : ℕ) : ℂ[X] :=
  (jacobiSymmetricPoly n).map (algebraMap ℝ ℂ)

/-- Unfolding equation for `jacobiSymmetricPolyComplex`. -/
theorem jacobiSymmetricPolyComplex_def (n : ℕ) :
    jacobiSymmetricPolyComplex n = (jacobiSymmetricPoly n).map (algebraMap ℝ ℂ) := by rfl

/-- Evaluation of `jacobiSymmetricPolyComplex n` at $z \in \mathbb{C}$ equals $(1 - z^2)^n$. -/
@[simp, grind =]
theorem eval_jacobiSymmetricPolyComplex (n : ℕ) (z : ℂ) :
    (jacobiSymmetricPolyComplex n).eval z = (1 - z ^ 2) ^ n := by
  simp [jacobiSymmetricPolyComplex_def, jacobiSymmetricPoly_def]

private lemma one_sub_X_sq_natDegree : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
  have h1 : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
  rw [natDegree_sub_eq_right_of_natDegree_lt h1, natDegree_X_pow]

private lemma one_sub_X_sq_leadingCoeff : (1 - X ^ 2 : ℝ[X]).leadingCoeff = -1 := by
  rw [leadingCoeff, one_sub_X_sq_natDegree]
  simp [coeff_one]

private lemma natDegree_jacobiSymmetricPoly (n : ℕ) :
    (jacobiSymmetricPoly n).natDegree = 2 * n := by
  rw [jacobiSymmetricPoly_def, natDegree_pow' (by
    rw [one_sub_X_sq_leadingCoeff]
    exact pow_ne_zero n (by norm_num)), one_sub_X_sq_natDegree, mul_comm]

/-- `jacobiSymmetricPoly n` is nonzero for every $n \in \mathbb{N}$. -/
theorem jacobiSymmetricPoly_ne_zero (n : ℕ) : jacobiSymmetricPoly n ≠ 0 := by
  intro h0
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0
  simp at hev

/-- The degree of `jacobiSymmetricPoly n` is $2n$. -/
theorem degree_jacobiSymmetricPoly (n : ℕ) :
    (jacobiSymmetricPoly n).degree = ((2 * n : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (jacobiSymmetricPoly_ne_zero n), natDegree_jacobiSymmetricPoly]

/-- `jacobiSymmetricPolyComplex n` is nonzero for every $n \in \mathbb{N}$. -/
theorem jacobiSymmetricPolyComplex_ne_zero (n : ℕ) : jacobiSymmetricPolyComplex n ≠ 0 := by
  rw [jacobiSymmetricPolyComplex_def]
  exact (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr (jacobiSymmetricPoly_ne_zero n)

/-- The degree of `jacobiSymmetricPolyComplex n` is $2n$. -/
theorem degree_jacobiSymmetricPolyComplex (n : ℕ) :
    (jacobiSymmetricPolyComplex n).degree = ((2 * n : ℕ) : WithBot ℕ) := by
  rw [jacobiSymmetricPolyComplex_def, degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    degree_jacobiSymmetricPoly]

/-- Every `jacobiSymmetricPoly n` splits over $\mathbb{R}$. -/
theorem splits_jacobiSymmetricPoly (n : ℕ) : (jacobiSymmetricPoly n).Splits := by
  have hfac : (1 - X ^ 2 : ℝ[X]) = C (-1) * ((X + C (-1)) * (X + C 1)) := by
    rw [C_neg, C_1]; ring
  rw [jacobiSymmetricPoly_def, hfac]
  exact ((Splits.C (-1)).mul ((Splits.X_add_C (-1)).mul (Splits.X_add_C 1))).pow n

/-- For $n \ge 1$, the real roots of `jacobiSymmetricPoly n` are precisely $\pm 1$. -/
theorem isRoot_jacobiSymmetricPoly_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} :
    (jacobiSymmetricPoly n).IsRoot x ↔ x = 1 ∨ x = -1 := by
  rw [IsRoot.def, eval_jacobiSymmetricPoly, pow_eq_zero_iff (by omega), sub_eq_zero,
    eq_comm (a := (1 : ℝ)), sq_eq_one_iff]

/-- For $n \ge 1$, every real root of `jacobiSymmetricPoly n` lies in $[-1, 1]$. -/
theorem mem_Icc_of_isRoot_jacobiSymmetricPoly {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (jacobiSymmetricPoly n).IsRoot x) : x ∈ Icc (-1 : ℝ) 1 := by
  rcases (isRoot_jacobiSymmetricPoly_iff hn).mp hx with rfl | rfl <;> norm_num

/-- Every `jacobiSymmetricPolyComplex n` belongs to `Polynomial.unitIntervalZeroClass (2 * n)`. -/
theorem jacobiSymmetricPolyComplex_mem_unitIntervalZeroClass (n : ℕ) :
    jacobiSymmetricPolyComplex n ∈ unitIntervalZeroClass (2 * n) := by
  rw [jacobiSymmetricPolyComplex_def]
  refine map_mem_unitIntervalZeroClass_of_splits (degree_jacobiSymmetricPoly n)
    (splits_jacobiSymmetricPoly n) fun x hx ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [IsRoot.def] at hx
  · exact mem_Icc_of_isRoot_jacobiSymmetricPoly hn hx

/-- Every `jacobiSymmetricPolyComplex n` belongs to `Polynomial.upperHalfDiskZeroClass (2 * n)`. -/
theorem jacobiSymmetricPolyComplex_mem_upperHalfDiskZeroClass (n : ℕ) :
    jacobiSymmetricPolyComplex n ∈ upperHalfDiskZeroClass (2 * n) :=
  unitIntervalZeroClass_subset_upperHalfDiskZeroClass (2 * n)
    (jacobiSymmetricPolyComplex_mem_unitIntervalZeroClass n)

/-- On $\mathbb{R}$,
`‖(jacobiSymmetricPolyComplex n).eval x‖ = |(jacobiSymmetricPoly n).eval x|`. -/
theorem norm_eval_jacobiSymmetricPolyComplex_ofReal (n : ℕ) (x : ℝ) :
    ‖(jacobiSymmetricPolyComplex n).eval (x : ℂ)‖ = |(jacobiSymmetricPoly n).eval x| := by
  simpa [jacobiSymmetricPolyComplex_def, eval_map, -eval_jacobiSymmetricPoly] using
    congrArg norm (eval₂_hom (algebraMap ℝ ℂ) x (p := jacobiSymmetricPoly n))

/-- On $\mathbb{R}$,
`‖(jacobiSymmetricPolyComplex n).derivative.eval x‖ = |(jacobiSymmetricPoly n).derivative.eval x|`.
-/
@[simp]
theorem norm_eval_derivative_jacobiSymmetricPolyComplex_ofReal (n : ℕ) (x : ℝ) :
    ‖(jacobiSymmetricPolyComplex n).derivative.eval (x : ℂ)‖ =
      |(jacobiSymmetricPoly n).derivative.eval x| := by
  simpa [jacobiSymmetricPolyComplex_def, derivative_map, eval_map] using
    congrArg norm (eval₂_hom (algebraMap ℝ ℂ) x (p := (jacobiSymmetricPoly n).derivative))

/-- On $\mathbb{R}$, the second derivative norm of `jacobiSymmetricPolyComplex n` coincides with
`|(jacobiSymmetricPoly n).derivative.derivative.eval x|`. -/
@[simp]
theorem norm_eval_derivative_derivative_jacobiSymmetricPolyComplex_ofReal (n : ℕ) (x : ℝ) :
    ‖(jacobiSymmetricPolyComplex n).derivative.derivative.eval (x : ℂ)‖ =
      |(jacobiSymmetricPoly n).derivative.derivative.eval x| := by
  simpa [jacobiSymmetricPolyComplex_def, derivative_map, eval_map] using
    congrArg norm (eval₂_hom (algebraMap ℝ ℂ) x
      (p := (jacobiSymmetricPoly n).derivative.derivative))

/-- Exact $L^\infty[-1, 1]$ supremum of `jacobiSymmetricPoly n`: it equals $1$ for every
$n \in \mathbb{N}$. -/
theorem sSup_abs_eval_jacobiSymmetricPoly (n : ℕ) :
    sSup ((fun x : ℝ ↦ |(jacobiSymmetricPoly n).eval x|) '' Icc (-1 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|(jacobiSymmetricPoly n).eval 0|, 0, by norm_num, rfl⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp only; rw [eval_jacobiSymmetricPoly, abs_of_nonneg (pow_nonneg h1x n)]
    exact pow_le_one₀ h1x (by nlinarith)
  · refine le_csSup ⟨1, ?_⟩ ⟨0, by norm_num, by simp⟩
    rintro y ⟨x, hx, rfl⟩
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp only; rw [eval_jacobiSymmetricPoly, abs_of_nonneg (pow_nonneg h1x n)]
    exact pow_le_one₀ h1x (by nlinarith)

/-! ### First and Second Derivatives and Pointwise Split Bounds -/

/-- Explicit first derivative of `jacobiSymmetricPoly n`. -/
theorem derivative_jacobiSymmetricPoly (n : ℕ) :
    (jacobiSymmetricPoly n).derivative = -C (2 * (n : ℝ)) * X * (1 - X ^ 2) ^ (n - 1) := by
  rw [jacobiSymmetricPoly_def, derivative_pow, derivative_sub, derivative_one, zero_sub,
    derivative_X_pow]
  push_cast; rw [map_mul, map_ofNat]; ring

/-- Evaluation formula for the first derivative of `jacobiSymmetricPoly n`. -/
@[simp]
theorem eval_derivative_jacobiSymmetricPoly (n : ℕ) (x : ℝ) :
    (jacobiSymmetricPoly n).derivative.eval x = -(2 * (n : ℝ)) * x * (1 - x ^ 2) ^ (n - 1) := by
  rw [derivative_jacobiSymmetricPoly]; simp [mul_assoc]

/-- Explicit second derivative of `jacobiSymmetricPoly n` for $n \ge 2$. -/
theorem derivative_derivative_jacobiSymmetricPoly {n : ℕ} (hn : 2 ≤ n) :
    (jacobiSymmetricPoly n).derivative.derivative =
      C (2 * (n : ℝ)) * (1 - X ^ 2) ^ (n - 2) * (C (2 * (n : ℝ) - 1) * X ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [derivative_jacobiSymmetricPoly]
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2, show -C (2 * ((m + 2 : ℕ) : ℝ)) * X * (1 - X ^ 2) ^ (m + 1) =
    C (-(2 * ((m + 2 : ℕ) : ℝ))) * (X * (1 - X ^ 2) ^ (m + 1)) by simp [mul_assoc]]
  rw [derivative_C_mul, derivative_mul, derivative_X, one_mul, derivative_pow,
    derivative_sub, derivative_one, zero_sub, derivative_X_pow, pow_succ]
  push_cast; simp only [map_neg, map_mul, map_sub, map_add, map_ofNat, C_1]; ring

/-- Evaluation formula for the second derivative of `jacobiSymmetricPoly n` for $n \ge 2$. -/
@[simp]
theorem eval_derivative_derivative_jacobiSymmetricPoly {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (jacobiSymmetricPoly n).derivative.derivative.eval x =
      2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * (x ^ 2 * (2 * (n : ℝ) - 1) - 1) := by
  rw [derivative_derivative_jacobiSymmetricPoly hn]; simp [mul_comm (x ^ 2)]

/-- Pointwise inner bound $|x^2(2n - 1) - 1| \le 1$ when $|x| \le 1 / \sqrt{2n - 1}$ ($n \ge 2$).
-/
theorem abs_sq_mul_two_mul_sub_one_sub_one_le_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : |x| ≤ 1 / √(2 * (n : ℝ) - 1)) :
    |x ^ 2 * (2 * (n : ℝ) - 1) - 1| ≤ 1 := by
  have hA : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq : x ^ 2 ≤ 1 / (2 * (n : ℝ) - 1) := by
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ (1 / √(2 * (n : ℝ) - 1)) ^ 2 := by gcongr
      _ = 1 / (2 * (n : ℝ) - 1) := by rw [div_pow, one_pow, sq_sqrt hA.le]
  have hprod : x ^ 2 * (2 * (n : ℝ) - 1) ≤ 1 := (le_div_iff₀ hA).mp hsq
  have hnonneg : 0 ≤ x ^ 2 * (2 * (n : ℝ) - 1) := mul_nonneg (sq_nonneg x) hA.le
  rw [abs_le]; constructor <;> linarith

/-- Positivity $0 < x^2(2n - 1) - 1$ for $|x| > 1 / \sqrt{2n - 1}$ ($n \ge 2$). -/
theorem sq_mul_two_mul_sub_one_sub_one_pos {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 1 / √(2 * (n : ℝ) - 1) < |x|) :
    0 < x ^ 2 * (2 * (n : ℝ) - 1) - 1 := by
  have hA : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq : 1 / (2 * (n : ℝ) - 1) < x ^ 2 := by
    calc 1 / (2 * (n : ℝ) - 1) = (1 / √(2 * (n : ℝ) - 1)) ^ 2 := by
          rw [div_pow, one_pow, sq_sqrt hA.le]
      _ < |x| ^ 2 := by gcongr
      _ = x ^ 2 := sq_abs x
  linarith [(div_lt_iff₀ hA).mp hsq]

/-- Outer upper bound $x^2(2n - 1) - 1 < 2n x^2$ for $|x| > 1 / \sqrt{2n - 1}$ ($n \ge 2$). -/
theorem sq_mul_two_mul_sub_one_sub_one_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 1 / √(2 * (n : ℝ) - 1) < |x|) :
    x ^ 2 * (2 * (n : ℝ) - 1) - 1 < 2 * (n : ℝ) * x ^ 2 := by
  have hpos := sq_mul_two_mul_sub_one_sub_one_pos hn hx
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-! ### Exact Beta-Integral Formulas, Asymptotics, and Second-Derivative Upper Estimate -/

private lemma hasDerivWithinAt_sq_Ioo {t : ℝ} :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Ioo 0 1) t := by
  simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt

private lemma injOn_sq_Ioo : InjOn (fun x : ℝ ↦ x ^ 2) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1.le
  have hy0 : 0 ≤ y := hy.1.le
  nlinarith [sq_nonneg (x - y)]

private lemma image_sq_Ioo_zero_one :
    (fun x : ℝ ↦ x ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨sq_pos_of_pos hx.1, by nlinarith [hx.1, hx.2]⟩
  · intro hy
    refine ⟨√y, ⟨sqrt_pos.mpr hy.1, ?_⟩, sq_sqrt hy.1.le⟩
    rw [sqrt_lt' zero_lt_one]; simpa using hy.2

private lemma abs_deriv_sq_smul (r s : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |2 * x| • ((x ^ 2) ^ ((r + 1) / 2 - 1) * (1 - x ^ 2) ^ ((s + 1) - 1)) =
      2 * (x ^ r * (1 - x ^ 2) ^ s) := by
  have hx0 : 0 < x := hx.1
  rw [smul_eq_mul, abs_of_pos (by positivity), add_sub_cancel_right, ← Real.rpow_natCast x 2,
    ← Real.rpow_mul hx0.le, show ((2 : ℕ) : ℝ) * ((r + 1) / 2 - 1) = r - 1 by ring, mul_assoc]
  have hpow : x * x ^ (r - 1) = x ^ r := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; ring_nf
  rw [← mul_assoc x, hpow]

/-- Beta-function evaluation of $\int_0^1 x^r (1 - x^2)^s\,dx$ for $r > -1$ and $s > -1$. -/
theorem integral_rpow_mul_one_sub_sq_rpow {r s : ℝ} (hr : -1 < r) (hs : -1 < s) :
    ∫ x in (0 : ℝ)..1, x ^ r * (1 - x ^ 2) ^ s =
      ProbabilityTheory.beta ((r + 1) / 2) (s + 1) / 2 := by
  have ha : 0 < (r + 1) / 2 := by linarith
  have hb : 0 < s + 1 := by linarith
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ _ ↦ hasDerivWithinAt_sq_Ioo) injOn_sq_Ioo
    (fun u : ℝ ↦ u ^ ((r + 1) / 2 - 1) * (1 - u) ^ ((s + 1) - 1))
  rw [image_sq_Ioo_zero_one,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hx ↦ abs_deriv_sq_smul r s hx),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb] at h
  linarith

/-- Exact Beta formula for the $L^q$ integral of `jacobiSymmetricPoly n` on $[-1, 1]$
for any $q > 0$. -/
theorem integral_abs_eval_jacobiSymmetricPoly_rpow {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).eval x| ^ q =
      ProbabilityTheory.beta (1 / 2) ((n : ℝ) * q + 1) := by
  have hcongr : ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).eval x| ^ q =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ ((n : ℝ) * q + 1 - 1) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hnonneg : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [eval_jacobiSymmetricPoly, abs_of_nonneg (pow_nonneg hnonneg n), ← Real.rpow_natCast,
      ← Real.rpow_mul hnonneg, add_sub_cancel_right]
  rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    TauCeti.integral_Ioo_one_sub_sq_rpow (by positivity : 0 < (n : ℝ) * q + 1)]

/-- Exact Beta formula for the $L^p$ integral of `(jacobiSymmetricPoly n).derivative` on
$[-1, 1]$ for $n \ge 1$ and $p > 0$. -/
theorem integral_abs_eval_derivative_jacobiSymmetricPoly_rpow {p : ℝ} (hp : 0 < p) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.eval x| ^ p =
      (2 * (n : ℝ)) ^ p * ProbabilityTheory.beta ((p + 1) / 2) (((n - 1 : ℕ) : ℝ) * p + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let g : ℝ → ℝ := fun x ↦ |x| ^ p * (1 - x ^ 2) ^ ((m : ℝ) * p)
  have hcongr : ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly (m + 1)).derivative.eval x| ^ p =
      (2 * ((m + 1 : ℕ) : ℝ)) ^ p * ∫ x in (-1 : ℝ)..1, g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hnonneg : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [eval_derivative_jacobiSymmetricPoly, Nat.add_sub_cancel, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ)),
      abs_of_nonneg (pow_nonneg hnonneg m), mul_assoc (2 * ((m + 1 : ℕ) : ℝ)) |x| _,
      Real.mul_rpow (by positivity) (mul_nonneg (abs_nonneg x) (pow_nonneg hnonneg m)),
      Real.mul_rpow (abs_nonneg x) (pow_nonneg hnonneg m), ← Real.rpow_natCast,
      ← Real.rpow_mul hnonneg]
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
        Or.inr (by positivity : 0 ≤ (m : ℝ) * p))).continuousOn
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have hg_left : IntervalIntegrable g volume (-1) 0 :=
    hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [uIcc_of_le]))
  have hg_right : IntervalIntegrable g volume 0 1 :=
    hg_int.mono_set (uIcc_subset_uIcc (by norm_num [uIcc_of_le]) right_mem_uIcc)
  have hsym : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g x := by
    simpa only [neg_zero, g, abs_neg, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  have hpos : ∫ x in (0 : ℝ)..1, g x =
      ∫ x in (0 : ℝ)..1, x ^ p * (1 - x ^ 2) ^ ((m : ℝ) * p) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx; simp [g, abs_of_nonneg hx.1]
  rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hg_left hg_right,
    hsym, hpos, integral_rpow_mul_one_sub_sq_rpow (r := p) (s := (m : ℝ) * p)
      (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg m) hp.le])]
  ring

private lemma exp_neg_two_le_one_sub_inv_rpow {M : ℝ} (hM : 2 ≤ M) :
    Real.exp (-2) ≤ (1 - 1 / M) ^ M := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have h1M : 0 < 1 - 1 / M := sub_pos.mpr ((div_lt_one hM0).mpr (by linarith))
  have hlog : Real.log ((1 - 1 / M)⁻¹) ≤ 2 / M := by
    rw [show (1 - 1 / M)⁻¹ = 1 + 1 / (M - 1) by field_simp; ring]
    calc Real.log (1 + 1 / (M - 1)) ≤ 1 + 1 / (M - 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (M - 1) := by ring
      _ ≤ 2 / M := by rw [div_le_div_iff₀ hM1 hM0]; linarith
  rw [Real.log_inv] at hlog
  have h2 := mul_le_mul_of_nonneg_right hlog hM0.le
  rw [div_mul_cancel₀ _ hM0.ne'] at h2
  rw [Real.rpow_def_of_pos h1M]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma beta_bounds_of_two_le {c M : ℝ} (hc : -1 < c) (hM : 2 ≤ M) :
    Real.exp (-2) / (c + 1) * M ^ (-(c + 1)) ≤ ProbabilityTheory.beta (c + 1) (M + 1) ∧
      ProbabilityTheory.beta (c + 1) (M + 1) ≤ Real.Gamma (c + 1) * M ^ (-(c + 1)) := by
  have hc1 : 0 < c + 1 := by linarith
  have hM_pos : 0 < M := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hsub : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M =
      M ^ (c + 1) * ProbabilityTheory.beta (c + 1) (M + 1) := by
    have hcomp := intervalIntegral.integral_comp_div
      (fun u : ℝ ↦ u ^ c * (1 - u) ^ M) hM_pos.ne' (a := (0 : ℝ)) (b := M)
    rw [zero_div, div_self hM_pos.ne', smul_eq_mul] at hcomp
    have hcongr : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M =
        M ^ c * ∫ t in (0 : ℝ)..M, (t / M) ^ c * (1 - t / M) ^ M := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hM_pos.le] at ht
      rw [Real.div_rpow ht.1 hM_pos.le, ← mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM_pos c).ne']
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow hc1 hM1
    simp only [add_sub_cancel_right] at hbeta
    rw [hcongr, hcomp, hbeta, ← mul_assoc, ← Real.rpow_add_one hM_pos.ne' c, add_comm c 1]
  have hI_eq : ProbabilityTheory.beta (c + 1) (M + 1) =
      M ^ (-(c + 1)) * ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M := by
    rw [hsub, ← mul_assoc, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hf_int_0M : IntervalIntegrable (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) volume 0 M := by
    have h01 := IntervalIntegrable.comp_mul_right
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hc1 hM1
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)) (c := M⁻¹)
    rw [div_inv_eq_mul, zero_mul, div_inv_eq_mul, one_mul] at h01
    have hcongr : IntervalIntegrable (fun t : ℝ ↦ M ^ (-c) * (t ^ c * (1 - t / M) ^ M))
        volume 0 M := by
      refine h01.congr fun t ht ↦ ?_
      rw [uIoc_of_le hM_pos.le] at ht; simp only [add_sub_cancel_right]
      rw [← div_eq_mul_inv, Real.div_rpow ht.1.le hM_pos.le, Real.rpow_neg hM_pos.le,
        div_eq_mul_inv]; ring
    exact (hcongr.const_mul (M ^ c)).congr fun t _ ↦ by
      rw [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hf_int_01 : IntervalIntegrable (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) volume 0 1 :=
    hf_int_0M.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hM_pos.le]; exact Icc_subset_Icc_right (by linarith))
  have h_lower_piece : Real.exp (-2) / (c + 1) ≤ ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M := by
    have h01 : Real.exp (-2) / (c + 1) ≤ ∫ t in (0 : ℝ)..1, t ^ c * (1 - t / M) ^ M := by
      have hval : ∫ t in (0 : ℝ)..1, Real.exp (-2) * t ^ c = Real.exp (-2) / (c + 1) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hc), Real.one_rpow,
          Real.zero_rpow hc1.ne', sub_zero]; ring
      rw [← hval]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegral.intervalIntegrable_rpow' hc).const_mul _) hf_int_01 fun t ht ↦ ?_
      have hpow_le : Real.exp (-2) ≤ (1 - t / M) ^ M :=
        (exp_neg_two_le_one_sub_inv_rpow hM).trans (Real.rpow_le_rpow
          (sub_nonneg.mpr ((div_le_one hM_pos).mpr (by linarith)))
          (sub_le_sub_left (div_le_div_of_nonneg_right ht.2 hM_pos.le) 1) hM_pos.le)
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ht.1 c)).trans_eq (mul_comm _ _)
    have h1M : 0 ≤ ∫ t in (1 : ℝ)..M, t ^ c * (1 - t / M) ^ M :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) c)
          (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hM_pos).mpr ht.2)) M)
    have hf_int_1M : IntervalIntegrable (fun t : ℝ ↦ t ^ c * (1 - t / M) ^ M) volume 1 M :=
      hf_int_0M.mono_set (by
        rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ M), uIcc_of_le hM_pos.le]
        exact Icc_subset_Icc_left zero_le_one)
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_int_01 hf_int_1M]; linarith
  have h_upper_piece : ∫ t in (0 : ℝ)..M, t ^ c * (1 - t / M) ^ M ≤ Real.Gamma (c + 1) := by
    have hgam_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ c) (Ioi 0) := by
      simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent hc1
    rw [intervalIntegral.integral_of_le hM_pos.le, Real.Gamma_eq_integral hc1]
    simp only [add_sub_cancel_right]
    refine (setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).mp hf_int_0M)
      (hgam_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_).trans
      (setIntegral_mono_set hgam_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.exp_pos (-t)).le (Real.rpow_nonneg ht.le c))
        (Eventually.of_forall fun _ hx ↦ hx.1))
    have hpow_exp : (1 - t / M) ^ M ≤ Real.exp (-t) := by
      calc (1 - t / M) ^ M ≤ (Real.exp (-(t / M))) ^ M :=
            Real.rpow_le_rpow (sub_nonneg.mpr ((div_le_one hM_pos).mpr ht.2))
              (Real.one_sub_le_exp_neg (t / M)) hM_pos.le
        _ = Real.exp (-t) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            congr 1; field_simp [hM_pos.ne']
    rw [mul_comm (Real.exp (-t))]
    exact mul_le_mul_of_nonneg_left hpow_exp (Real.rpow_nonneg ht.1.le c)
  rw [hI_eq]
  exact ⟨(mul_le_mul_of_nonneg_right h_lower_piece (Real.rpow_nonneg hM_pos.le _)).trans_eq
      (mul_comm _ _),
    (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right h_upper_piece (Real.rpow_nonneg hM_pos.le _))⟩

/-- Elementary Beta asymptotic: for $a > 0$, $b \in \mathbb{R}$, and $c > -1$,
$\mathrm{B}(c + 1, a n + b) = \Theta(n^{-(c + 1)})$ as $n \to \infty$. -/
theorem isTheta_beta_add_mul_natCast {a : ℝ} (ha : 0 < a) (b : ℝ) {c : ℝ} (hc : -1 < c) :
    (fun n : ℕ ↦ ProbabilityTheory.beta (c + 1) (a * (n : ℝ) + b)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(c + 1))) := by
  let M : ℕ → ℝ := fun n ↦ a * (n : ℝ) + b - 1
  have hM_large : ∀ᶠ n : ℕ in atTop, 2 ≤ M n :=
    (((tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds).atTop_add
      tendsto_const_nhds).eventually_ge_atTop 2
  have hratio : Tendsto (fun n : ℕ ↦ M n / (n : ℝ)) atTop (𝓝 a) := by
    have ht : Tendsto (fun n : ℕ ↦ a + (b - 1) / (n : ℝ)) atTop (𝓝 (a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [M]; field_simp; ring
  have hM_theta :
      (fun n : ℕ ↦ (M n) ^ (-(c + 1))) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(c + 1))) := by
    have hpow : Tendsto (fun n : ℕ ↦ (M n) ^ (-(c + 1)) / (n : ℝ) ^ (-(c + 1))) atTop
        (𝓝 (a ^ (-(c + 1)))) := by
      refine ((Real.continuousAt_rpow_const a (-(c + 1)) (Or.inl ha.ne')).tendsto.comp
        hratio).congr' ?_
      filter_upwards [hM_large, eventually_gt_atTop 0] with n hMn hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hMn_pos : 0 < M n := by linarith
      simp only [Function.comp_apply]
      exact Real.div_rpow hMn_pos.le hn_pos.le (-(c + 1))
    exact (isTheta_of_div_tendsto_nhds_ne_zero hpow (Real.rpow_pos_of_pos ha _).ne').symm
  have hbeta_theta : (fun n : ℕ ↦ ProbabilityTheory.beta (c + 1) (a * (n : ℝ) + b)) =Θ[atTop]
      (fun n : ℕ ↦ (M n) ^ (-(c + 1))) := by
    have hc1 : 0 < c + 1 := by linarith
    have hC1 : 0 < Real.exp (-2) / (c + 1) := by positivity
    refine ⟨IsBigO.of_bound (Real.Gamma (c + 1)) ?_,
      IsBigO.of_bound ((Real.exp (-2) / (c + 1))⁻¹) ?_⟩
    · filter_upwards [hM_large] with n hMn
      have hMn_pos : 0 < M n := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (ProbabilityTheory.beta_pos hc1 (by dsimp [M] at hMn; linarith)),
        abs_of_pos (Real.rpow_pos_of_pos hMn_pos _),
        show a * (n : ℝ) + b = M n + 1 by dsimp [M]; ring]
      exact (beta_bounds_of_two_le hc hMn).2
    · filter_upwards [hM_large] with n hMn
      have hMn_pos : 0 < M n := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (ProbabilityTheory.beta_pos hc1 (by dsimp [M] at hMn; linarith)),
        abs_of_pos (Real.rpow_pos_of_pos hMn_pos _),
        show a * (n : ℝ) + b = M n + 1 by dsimp [M]; ring]
      exact (le_inv_mul_iff₀ hC1).mpr (by simpa [mul_comm] using (beta_bounds_of_two_le hc hMn).1)
  exact hbeta_theta.trans hM_theta

/-- Two-sided $L^q$ integral asymptotic for `jacobiSymmetricPoly n` on $[-1, 1]$: for every
$q > 0$, $\int_{-1}^1 |Q_n(x)|^q\,dx = \Theta(n^{-1/2})$. -/
theorem isTheta_integral_abs_eval_jacobiSymmetricPoly_rpow {q : ℝ} (hq : 0 < q) :
    (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).eval x| ^ q) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hbeta := isTheta_beta_add_mul_natCast hq 1 (c := -1 / 2) (by norm_num)
  have hcongr : (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).eval x| ^ q) =
      fun n : ℕ ↦ ProbabilityTheory.beta (-1 / 2 + 1) (q * (n : ℝ) + 1) := by
    ext n
    rw [integral_abs_eval_jacobiSymmetricPoly_rpow hq n, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      mul_comm (n : ℝ) q]
  rw [hcongr]
  simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hbeta

/-- Two-sided $L^p$ integral asymptotic for `(jacobiSymmetricPoly n).derivative` on $[-1, 1]$:
for every $p > 0$, $\int_{-1}^1 |Q_n'(x)|^p\,dx = \Theta(n^{(p - 1) / 2})$. -/
theorem isTheta_integral_abs_eval_derivative_jacobiSymmetricPoly_rpow {p : ℝ} (hp : 0 < p) :
    (fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.eval x| ^ p) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((p - 1) / 2)) := by
  have hbeta := isTheta_beta_add_mul_natCast hp (1 - p) (c := (p - 1) / 2) (by linarith)
  have hpow : (fun n : ℕ ↦ (2 * (n : ℝ)) ^ p) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ p) := by
    have hcon : (fun n : ℕ ↦ (2 * (n : ℝ)) ^ p) = fun n : ℕ ↦ 2 ^ p * (n : ℝ) ^ p :=
      funext fun n ↦ Real.mul_rpow zero_le_two (Nat.cast_nonneg n)
    rw [hcon]
    exact (isTheta_const_mul_left (Real.rpow_pos_of_pos two_pos p).ne').mpr isTheta_rfl
  refine (EventuallyEq.trans_isTheta ?_ (hpow.mul hbeta)).trans_eventuallyEq ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_abs_eval_derivative_jacobiSymmetricPoly_rpow hp hn, Nat.cast_sub hn, Nat.cast_one]
    congr 2 <;> ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- Strict upper bound for $\int_{-1}^1 |Q_n''(x)|^p\,dx$ when $n \ge 2$ and $p > 0$. -/
theorem integral_abs_eval_derivative_derivative_jacobiSymmetricPoly_rpow_lt {p : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ x in (-1 : ℝ)..1, |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p <
      2 ^ (1 + p) * (n : ℝ) ^ (p - 1 / 2) +
        2 ^ (1 + 2 * p) * (n : ℝ) ^ (2 * p) *
          ∫ x in (0 : ℝ)..1, x ^ (2 * p) * (1 - x ^ 2) ^ (((n - 2 : ℕ) : ℝ) * p) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hA_gt_n : (n : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  set δ : ℝ := 1 / √(2 * (n : ℝ) - 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by
    rw [div_lt_one (sqrt_pos.mpr hA), lt_sqrt zero_le_one]; linarith
  let f : ℝ → ℝ := fun x ↦ |(jacobiSymmetricPoly n).derivative.derivative.eval x| ^ p
  have hf_cont : Continuous f :=
    (continuous_abs.comp (Polynomial.continuous _)).rpow_const fun _ ↦ Or.inr hp.le
  have hsym : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have heven : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
      simp [f, eval_derivative_derivative_jacobiSymmetricPoly hn]
    simpa only [neg_zero, heven] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
  have hsplit : ∫ x in (-1 : ℝ)..1, f x =
      2 * (∫ x in (0 : ℝ)..δ, f x) + 2 * (∫ x in δ..1, f x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-1) 0)
        (hf_cont.intervalIntegrable 0 1), hsym,
      ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 δ)
        (hf_cont.intervalIntegrable δ 1)]
    ring
  have hδ_zero : δ ^ 2 * (2 * (n : ℝ) - 1) - 1 = 0 := by
    simp only [δ, div_pow, one_pow, sq_sqrt hA.le]; field_simp [hA.ne']; ring
  have hfδ : f δ = 0 := by
    simp [f, eval_derivative_derivative_jacobiSymmetricPoly hn, hδ_zero, Real.zero_rpow hp.ne']
  have hinner_lt : ∫ x in (0 : ℝ)..δ, f x < δ * (2 * (n : ℝ)) ^ p := by
    have hle : ∀ x ∈ Ioc (0 : ℝ) δ, f x ≤ (2 * (n : ℝ)) ^ p := fun x hx ↦ by
      have hxδ : |x| ≤ δ := by rw [abs_of_nonneg hx.1.le]; exact hx.2
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hδ_lt_one]
      have hpow1 : (1 - x ^ 2) ^ (n - 2) ≤ 1 := pow_le_one₀ h1x (by nlinarith)
      have hfac := abs_sq_mul_two_mul_sub_one_sub_one_le_one hn hxδ
      have hbase : |(jacobiSymmetricPoly n).derivative.derivative.eval x| ≤ 2 * (n : ℝ) := by
        rw [eval_derivative_derivative_jacobiSymmetricPoly hn, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
          abs_of_nonneg (pow_nonneg h1x (n - 2))]
        calc 2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * |x ^ 2 * (2 * (n : ℝ) - 1) - 1|
              ≤ 2 * (n : ℝ) * 1 * 1 := by gcongr
          _ = 2 * (n : ℝ) := by simp
      exact Real.rpow_le_rpow (abs_nonneg _) hbase hp.le
    have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hδ_pos hf_cont.continuousOn continuousOn_const hle
      ⟨δ, right_mem_Icc.mpr hδ_pos.le, by rw [hfδ]; positivity⟩
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hint_lt
  have hinner_pref : 2 * (δ * (2 * (n : ℝ)) ^ p) < 2 ^ (1 + p) * (n : ℝ) ^ (p - 1 / 2) := by
    have hn_pos : (0 : ℝ) < n := by linarith
    have hinv : δ < 1 / √(n : ℝ) :=
      div_lt_div_of_pos_left zero_lt_one (sqrt_pos.mpr hn_pos) (sqrt_lt_sqrt hn_pos.le hA_gt_n)
    calc 2 * (δ * (2 * (n : ℝ)) ^ p) < 2 * (1 / √(n : ℝ) * (2 * (n : ℝ)) ^ p) := by gcongr
      _ = 2 ^ (1 + p) * (n : ℝ) ^ (p - 1 / 2) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow zero_le_two hn_pos.le, Real.rpow_add two_pos,
            Real.rpow_one, Real.rpow_sub hn_pos]; ring
  let g : ℝ → ℝ := fun x ↦ x ^ (2 * p) * (1 - x ^ 2) ^ (((n - 2 : ℕ) : ℝ) * p)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ 2 * p)).mul
      ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
        Or.inr (by positivity : 0 ≤ ((n - 2 : ℕ) : ℝ) * p))).continuousOn
  have hg_int_01 : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hg_int_0δ : IntervalIntegrable g volume 0 δ :=
    hg_int_01.mono_set (by
      rw [uIcc_of_le hδ_pos.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hδ_lt_one.le)
  have hg_int_δ1 : IntervalIntegrable g volume δ 1 :=
    hg_int_01.mono_set (by
      rw [uIcc_of_le hδ_lt_one.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hδ_pos.le)
  have houter_le : 2 * (∫ x in δ..1, f x) ≤
      2 ^ (1 + 2 * p) * (n : ℝ) ^ (2 * p) * ∫ x in (0 : ℝ)..1, g x := by
    have hpt : ∀ x ∈ Icc δ 1, f x ≤ (2 * (n : ℝ)) ^ (2 * p) * g x := fun x hx ↦ by
      have hx0 : 0 ≤ x := hδ_pos.le.trans hx.1
      have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.2]
      rcases eq_or_lt_of_le hx.1 with rfl | hδx
      · rw [hfδ]
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg h1x _))
      · have habs : δ < |x| := by rwa [abs_of_nonneg hx0]
        have hfac_pos := sq_mul_two_mul_sub_one_sub_one_pos hn habs
        have hfac_lt := sq_mul_two_mul_sub_one_sub_one_lt hn habs
        have hbase : |(jacobiSymmetricPoly n).derivative.derivative.eval x| ≤
            (2 * (n : ℝ)) ^ 2 * (x ^ 2 * (1 - x ^ 2) ^ (n - 2)) := by
          rw [eval_derivative_derivative_jacobiSymmetricPoly hn, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
            abs_of_nonneg (pow_nonneg h1x (n - 2)), abs_of_pos hfac_pos]
          calc 2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * (x ^ 2 * (2 * (n : ℝ) - 1) - 1)
                ≤ 2 * (n : ℝ) * (1 - x ^ 2) ^ (n - 2) * (2 * (n : ℝ) * x ^ 2) := by gcongr
            _ = (2 * (n : ℝ)) ^ 2 * (x ^ 2 * (1 - x ^ 2) ^ (n - 2)) := by ring
        calc f x ≤ ((2 * (n : ℝ)) ^ 2 * (x ^ 2 * (1 - x ^ 2) ^ (n - 2))) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) hbase hp.le
          _ = (2 * (n : ℝ)) ^ (2 * p) * g x := by
              have h1 : ((2 * (n : ℝ)) ^ (2 : ℕ)) ^ p = (2 * (n : ℝ)) ^ (2 * p) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm]
              have h2 : (x ^ (2 : ℕ)) ^ p = x ^ (2 * p) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, Nat.cast_ofNat, mul_comm]
              have h3 : ((1 - x ^ 2) ^ (n - 2)) ^ p =
                  (1 - x ^ 2) ^ (((n - 2 : ℕ) : ℝ) * p) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul h1x, mul_comm]
              rw [Real.mul_rpow (by positivity) (mul_nonneg (sq_nonneg x) (pow_nonneg h1x _)),
                Real.mul_rpow (sq_nonneg x) (pow_nonneg h1x _), h1, h2, h3]
    have hmono1 : ∫ x in δ..1, f x ≤ (2 * (n : ℝ)) ^ (2 * p) * ∫ x in δ..1, g x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hδ_lt_one.le (hf_cont.intervalIntegrable δ 1)
        (hg_int_δ1.const_mul _) hpt
    have hnonneg_0δ : 0 ≤ ∫ x in (0 : ℝ)..δ, g x :=
      intervalIntegral.integral_nonneg hδ_pos.le fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.1 _)
          (Real.rpow_nonneg (by nlinarith [hx.1, hx.2, hδ_lt_one]) _)
    have hmono2 : ∫ x in δ..1, g x ≤ ∫ x in (0 : ℝ)..1, g x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hg_int_0δ hg_int_δ1]
      linarith
    calc 2 * (∫ x in δ..1, f x) ≤ 2 * ((2 * (n : ℝ)) ^ (2 * p) * ∫ x in (0 : ℝ)..1, g x) := by
          gcongr; exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
      _ = 2 ^ (1 + 2 * p) * (n : ℝ) ^ (2 * p) * ∫ x in (0 : ℝ)..1, g x := by
          rw [← mul_assoc, Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ n),
            Real.rpow_add two_pos, Real.rpow_one]; ring
  have h1 : 2 * (∫ x in (0 : ℝ)..δ, f x) < 2 ^ (1 + p) * (n : ℝ) ^ (p - 1 / 2) :=
    (mul_lt_mul_of_pos_left hinner_lt two_pos).trans hinner_pref
  linarith

end Papers.arxiv_2405_19158
