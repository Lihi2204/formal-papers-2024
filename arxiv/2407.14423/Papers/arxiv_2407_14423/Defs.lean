module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drabek, Stephen B Robinson, Shohreh
   Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
   Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423,
   https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel Drábek, Stephen B. Robinson, and
Shohreh Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423 (v1),
https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2407_14423/README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Definitions and Core API for VIM Convergence on a Variable-Coefficient Klein-Gordon Problem

This module defines the canonical mathematical objects and basic API lemmas for the variational
iteration method (VIM) convergence proofs in Drábek, Robinson, and Gholizadeh Siahmazgi
(`arXiv:2407.14423v1`), covering the exact Airy-type solution, the Lagrange multiplier polynomials
and power series, the differential residuals and VIM iteration operators (full and truncated),
the constructive polynomial representation of the truncated iterates, and the discrete Beta
function.

## Main declarations

* `Papers.arxiv_2407_14423.airyCoeff`, `Papers.arxiv_2407_14423.airyProfile`,
  `Papers.arxiv_2407_14423.kleinGordonSol`: Airy recursion coefficients, spatial Airy series,
  and exact separated solution to the Klein-Gordon initial value problem.
* `Papers.arxiv_2407_14423.lagrangePoly`, `Papers.arxiv_2407_14423.lagrangeCoeff`,
  `Papers.arxiv_2407_14423.lagrangePolyCoeff`, `Papers.arxiv_2407_14423.lagrangeMultiplier`,
  `Papers.arxiv_2407_14423.lagrangePartialSum`: polynomial coefficients of the Lagrange multiplier
  expansion in `(s - r)^k`, the full power series `λ(r, s)`, and its `N`-th partial sum `λ_N(r, s)`.
* `Papers.arxiv_2407_14423.kleinGordonResidual`, `Papers.arxiv_2407_14423.airyResidual`,
  `Papers.arxiv_2407_14423.airyAuxOp`, `Papers.arxiv_2407_14423.vimIter`,
  `Papers.arxiv_2407_14423.vimProfileIter`, `Papers.arxiv_2407_14423.vimTruncStepOp`,
  `Papers.arxiv_2407_14423.vimTruncIter`, `Papers.arxiv_2407_14423.vimTruncProfileIter`:
  Klein-Gordon and Airy differential operators and the full/truncated VIM iteration sequences.
* `Papers.arxiv_2407_14423.vimTruncPoly`, `Papers.arxiv_2407_14423.vimTruncCoeff`:
  constructive polynomial lifts and Taylor coefficients of the truncated profile iterates
  `vimTruncProfileIter`.
* `Papers.arxiv_2407_14423.discreteBeta`: discrete Beta function on natural-number arguments.

## Source correspondence

* `arXiv:2407.14423v1`:
  - Section 1 (`\eqref{IVP}`, `\eqref{solution}`, `\eqref{recursionrelation1}`):
    `kleinGordonResidual`, `airyCoeff`, `airyProfile`, `kleinGordonSol`.
  - Sections 1 & 3.1 (`\eqref{lambda}`, `\eqref{recursionrelation2}`, `\eqref{lambdaN}`):
    `lagrangePoly`, `lagrangeCoeff`, `lagrangePolyCoeff`, `lagrangeMultiplier`,
    `lagrangePartialSum`.
  - Sections 1 & 3 (`\eqref{lambdaiteration}`, `\eqref{lambdaNiteration}`):
    `airyResidual`, `airyAuxOp`, `vimIter`, `vimProfileIter`, `vimTruncStepOp`, `vimTruncIter`,
    `vimTruncProfileIter`, `vimTruncPoly`, `vimTruncCoeff`.
  - Section 3.2: `discreteBeta`, `discreteBeta_comm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_14423

/-! ### Airy coefficients and exact Klein-Gordon solution -/

/-- Recursive Airy power-series coefficients `a_k` satisfying `a_0 = 1`, `a_1 = 0`,
`a_2 = -1 / 2`, and `a_k = -(a_{k-3} + a_{k-2}) / (k (k - 1))` for `k ≥ 3`. -/
def airyCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => -(1 / 2)
  | k + 3 => -(airyCoeff k + airyCoeff (k + 1)) / (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))

@[simp, grind =]
theorem airyCoeff_zero : airyCoeff 0 = 1 := by rfl

@[simp, grind =]
theorem airyCoeff_one : airyCoeff 1 = 0 := by rfl

@[simp, grind =]
theorem airyCoeff_two : airyCoeff 2 = -(1 / 2) := by rfl

@[simp, grind =]
theorem airyCoeff_add_three (k : ℕ) :
    airyCoeff (k + 3) =
      -(airyCoeff k + airyCoeff (k + 1)) / (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by rfl

/-- Explicit Airy coefficient `a_3 = -1 / 6`. -/
theorem airyCoeff_three : airyCoeff 3 = -1 / 6 := by
  rw [show (3 : ℕ) = 0 + 3 by rfl, airyCoeff_add_three]
  norm_num

/-- Explicit Airy coefficient `a_4 = 1 / 24`. -/
theorem airyCoeff_four : airyCoeff 4 = 1 / 24 := by
  rw [show (4 : ℕ) = 1 + 3 by rfl, airyCoeff_add_three]
  norm_num

/-- Index-shifted Airy coefficient recurrence for `3 ≤ k`. -/
theorem airyCoeff_of_ge_three {k : ℕ} (hk : 3 ≤ k) :
    airyCoeff k = -(airyCoeff (k - 3) + airyCoeff (k - 2)) / ((k : ℝ) * ((k : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : m + 3 - 3 = m := by omega
  have h2 : m + 3 - 2 = m + 1 := by omega
  rw [h1, h2, airyCoeff_add_three]
  push_cast
  ring

/-- Spatial Airy power series `∑' k, a_k r^k`. -/
def airyProfile (r : ℝ) : ℝ := ∑' k : ℕ, airyCoeff k * r ^ k

/-- Unfolding identity for `airyProfile`. -/
theorem airyProfile_def (r : ℝ) : airyProfile r = ∑' k : ℕ, airyCoeff k * r ^ k := by rfl

@[simp]
theorem airyProfile_zero : airyProfile 0 = 1 := by
  rw [airyProfile_def]
  have hterm : ∀ k : ℕ, airyCoeff k * (0 : ℝ) ^ k = if k = 0 then 1 else 0 := by
    intro k
    cases k with
    | zero => simp
    | succ m => simp
  simp_rw [hterm]
  exact tsum_ite_eq 0 (fun _ ↦ (1 : ℝ))

/-- Exact separated solution `u(r, t) = exp(i t) * airyProfile r` of the Klein-Gordon IVP. -/
def kleinGordonSol (r t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ)) * (airyProfile r : ℂ)

/-- Unfolding identity for `kleinGordonSol`. -/
theorem kleinGordonSol_def (r t : ℝ) :
    kleinGordonSol r t = Complex.exp (Complex.I * (t : ℂ)) * (airyProfile r : ℂ) := by rfl

@[simp]
theorem kleinGordonSol_zero_left (t : ℝ) :
    kleinGordonSol 0 t = Complex.exp (Complex.I * (t : ℂ)) := by
  simp [kleinGordonSol_def]

/-! ### Lagrange multiplier polynomials, power series, and partial sums -/

/-- Polynomial coefficients `α_k(r)` of the Lagrange multiplier in `(s - r)^k`. -/
def lagrangePoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | k + 3 =>
    -Polynomial.C ((((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹) *
      (lagrangePoly k + Polynomial.X * lagrangePoly (k + 1))

@[simp, grind =]
theorem lagrangePoly_zero : lagrangePoly 0 = 0 := by rfl

@[simp, grind =]
theorem lagrangePoly_one : lagrangePoly 1 = 1 := by rfl

@[simp, grind =]
theorem lagrangePoly_two : lagrangePoly 2 = 0 := by rfl

@[simp, grind =]
theorem lagrangePoly_add_three (k : ℕ) :
    lagrangePoly (k + 3) =
      -Polynomial.C ((((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹) *
        (lagrangePoly k + Polynomial.X * lagrangePoly (k + 1)) := by rfl

/-- Value `α_k(r)` of the `k`-th Lagrange multiplier polynomial at `r`. -/
def lagrangeCoeff (k : ℕ) (r : ℝ) : ℝ := (lagrangePoly k).eval r

/-- Unfolding identity for `lagrangeCoeff`. -/
theorem lagrangeCoeff_def (k : ℕ) (r : ℝ) : lagrangeCoeff k r = (lagrangePoly k).eval r := by rfl

@[simp, grind =]
theorem lagrangeCoeff_zero (r : ℝ) : lagrangeCoeff 0 r = 0 := by
  simp [lagrangeCoeff_def]

@[simp, grind =]
theorem lagrangeCoeff_one (r : ℝ) : lagrangeCoeff 1 r = 1 := by
  simp [lagrangeCoeff_def]

@[simp, grind =]
theorem lagrangeCoeff_two (r : ℝ) : lagrangeCoeff 2 r = 0 := by
  simp [lagrangeCoeff_def]

@[simp, grind =]
theorem lagrangeCoeff_add_three (k : ℕ) (r : ℝ) :
    lagrangeCoeff (k + 3) r =
      -(lagrangeCoeff k r + r * lagrangeCoeff (k + 1) r) /
        (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
  simp only [lagrangeCoeff_def, lagrangePoly_add_three, neg_mul, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
  ring

/-- Explicit value `α_3(r) = -r / 6`. -/
theorem lagrangeCoeff_three (r : ℝ) : lagrangeCoeff 3 r = -r / 6 := by
  rw [show (3 : ℕ) = 0 + 3 by rfl, lagrangeCoeff_add_three]
  simp only [lagrangeCoeff_zero, lagrangeCoeff_one, zero_add, mul_one]
  norm_num [neg_div]

/-- Explicit value `α_4(r) = -1 / 12`. -/
theorem lagrangeCoeff_four (r : ℝ) : lagrangeCoeff 4 r = -1 / 12 := by
  rw [show (4 : ℕ) = 1 + 3 by rfl, lagrangeCoeff_add_three, show (1 + 1 : ℕ) = 2 by rfl]
  simp only [lagrangeCoeff_one, lagrangeCoeff_two, mul_zero, add_zero]
  norm_num

/-- Explicit value `α_5(r) = r ^ 2 / 120`. -/
theorem lagrangeCoeff_five (r : ℝ) : lagrangeCoeff 5 r = r ^ 2 / 120 := by
  rw [show (5 : ℕ) = 2 + 3 by rfl, lagrangeCoeff_add_three, lagrangeCoeff_two,
    show (2 + 1 : ℕ) = 3 by rfl, lagrangeCoeff_three]
  ring

/-- Index-shifted recurrence for `lagrangeCoeff k r` when `3 ≤ k`. -/
theorem lagrangeCoeff_of_ge_three {k : ℕ} (hk : 3 ≤ k) (r : ℝ) :
    lagrangeCoeff k r =
      -(lagrangeCoeff (k - 3) r + r * lagrangeCoeff (k - 2) r) /
        ((k : ℝ) * ((k : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : m + 3 - 3 = m := by omega
  have h2 : m + 3 - 2 = m + 1 := by omega
  rw [h1, h2, lagrangeCoeff_add_three]
  push_cast
  ring

/-- The degree of `lagrangePoly k` is at most `k`. -/
theorem natDegree_lagrangePoly_le (k : ℕ) : (lagrangePoly k).natDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      have hm0 : (lagrangePoly m).natDegree ≤ m := ih m (by omega)
      have hm1 : (lagrangePoly (m + 1)).natDegree ≤ m + 1 := ih (m + 1) (by omega)
      rw [lagrangePoly_add_three, neg_mul, Polynomial.natDegree_neg]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      refine max_le (by omega) ?_
      exact le_trans Polynomial.natDegree_mul_le
        (Nat.le_trans (Nat.add_le_add Polynomial.natDegree_X_le hm1) (by omega))

/-- Scalar coefficient `α_{k, j}` of `r^j` in `lagrangePoly k`. -/
def lagrangePolyCoeff (k j : ℕ) : ℝ := (lagrangePoly k).coeff j

/-- Unfolding identity for `lagrangePolyCoeff`. -/
theorem lagrangePolyCoeff_def (k j : ℕ) :
    lagrangePolyCoeff k j = (lagrangePoly k).coeff j := by rfl

@[simp, grind =]
theorem lagrangePolyCoeff_zero (j : ℕ) : lagrangePolyCoeff 0 j = 0 := by
  simp [lagrangePolyCoeff_def]

@[simp, grind =]
theorem lagrangePolyCoeff_one (j : ℕ) :
    lagrangePolyCoeff 1 j = if j = 0 then 1 else 0 := by
  simp [lagrangePolyCoeff_def, Polynomial.coeff_one]

@[simp, grind =]
theorem lagrangePolyCoeff_two (j : ℕ) : lagrangePolyCoeff 2 j = 0 := by
  simp [lagrangePolyCoeff_def]

/-- Coefficients `α_{k, j}` vanish whenever `k < j`. -/
theorem lagrangePolyCoeff_eq_zero_of_gt {k j : ℕ} (hj : k < j) :
    lagrangePolyCoeff k j = 0 := by
  rw [lagrangePolyCoeff_def]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_lagrangePoly_le k) hj)

/-- Finite-sum expansion of `lagrangeCoeff k r` in powers of `r`. -/
theorem lagrangeCoeff_eq_sum_range (k : ℕ) (r : ℝ) :
    lagrangeCoeff k r = ∑ j ∈ Finset.range (k + 1), lagrangePolyCoeff k j * r ^ j := by
  rw [lagrangeCoeff_def,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lagrangePoly_le k))]
  simp only [lagrangePolyCoeff_def]

/-- Full Lagrange multiplier `λ(r, s) = ∑' k, α_k(r) (s - r)^k`. -/
def lagrangeMultiplier (r s : ℝ) : ℝ := ∑' k : ℕ, lagrangeCoeff k r * (s - r) ^ k

/-- Unfolding identity for `lagrangeMultiplier`. -/
theorem lagrangeMultiplier_def (r s : ℝ) :
    lagrangeMultiplier r s = ∑' k : ℕ, lagrangeCoeff k r * (s - r) ^ k := by rfl

@[simp]
theorem lagrangeMultiplier_diag (r : ℝ) : lagrangeMultiplier r r = 0 := by
  rw [lagrangeMultiplier_def]
  have hterm : ∀ k : ℕ, lagrangeCoeff k r * (0 : ℝ) ^ k = 0 := by
    intro k
    cases k with
    | zero => simp
    | succ m => simp
  simp [hterm]

/-- `N`-th partial sum `λ_N(r, s) = ∑_{k=0}^N α_k(r) (s - r)^k` of the Lagrange multiplier. -/
def lagrangePartialSum (N : ℕ) (r s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), lagrangeCoeff k r * (s - r) ^ k

/-- Unfolding identity for `lagrangePartialSum`. -/
theorem lagrangePartialSum_def (N : ℕ) (r s : ℝ) :
    lagrangePartialSum N r s =
      ∑ k ∈ Finset.range (N + 1), lagrangeCoeff k r * (s - r) ^ k := by rfl

@[simp]
theorem lagrangePartialSum_diag (N : ℕ) (r : ℝ) : lagrangePartialSum N r r = 0 := by
  rw [lagrangePartialSum_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ m => simp

@[simp]
theorem lagrangePartialSum_zero (r s : ℝ) : lagrangePartialSum 0 r s = 0 := by
  simp [lagrangePartialSum_def]

/-- Explicit form of the first partial sum `λ_1(r, s) = s - r`. -/
theorem lagrangePartialSum_one (r s : ℝ) : lagrangePartialSum 1 r s = s - r := by
  simp [lagrangePartialSum_def, Finset.sum_range_succ]

/-- Explicit form of the second partial sum `λ_2(r, s) = s - r`. -/
theorem lagrangePartialSum_two (r s : ℝ) : lagrangePartialSum 2 r s = s - r := by
  simp [lagrangePartialSum_def, Finset.sum_range_succ]

/-- Splitting `λ_N(r, s)` for `1 ≤ N` into its linear term `s - r` and terms of
order `3 ≤ k ≤ N`. -/
theorem lagrangePartialSum_eq_sub_add_Icc {N : ℕ} (hN : 1 ≤ N) (r s : ℝ) :
    lagrangePartialSum N r s =
      (s - r) + ∑ k ∈ Finset.Icc 3 N, lagrangeCoeff k r * (s - r) ^ k := by
  rcases le_or_gt N 2 with hN2 | hN3
  · have hIcc : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hIcc, Finset.sum_empty, add_zero]
    interval_cases N
    · exact lagrangePartialSum_one r s
    · exact lagrangePartialSum_two r s
  · rw [lagrangePartialSum_def]
    have hsplit : Finset.range (N + 1) = Finset.range 3 ∪ Finset.Icc 3 N := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      simp only [Finset.mem_Icc] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h012 :
        ∑ k ∈ Finset.range 3, lagrangeCoeff k r * (s - r) ^ k = s - r := by
      simp [Finset.sum_range_succ]
    rw [h012]

/-! ### Differential operators and VIM iteration schemes -/

/-- Klein-Gordon PDE residual `u_{rr} - u_{tt} + r u` evaluated at `(r, t)`. -/
def kleinGordonResidual (u : ℝ → ℝ → ℂ) (r t : ℝ) : ℂ :=
  deriv (fun s ↦ deriv (fun s' ↦ u s' t) s) r -
    deriv (fun τ ↦ deriv (fun τ' ↦ u r τ') τ) t + (r : ℂ) * u r t

/-- Unfolding identity for `kleinGordonResidual`. -/
theorem kleinGordonResidual_def (u : ℝ → ℝ → ℂ) (r t : ℝ) :
    kleinGordonResidual u r t =
      deriv (fun s ↦ deriv (fun s' ↦ u s' t) s) r -
        deriv (fun τ ↦ deriv (fun τ' ↦ u r τ') τ) t + (r : ℂ) * u r t := by rfl

/-- Separated Airy residual operator `φ''(s) + s φ(s) + φ(s)`. -/
def airyResidual (φ : ℝ → ℝ) (s : ℝ) : ℝ := deriv (deriv φ) s + s * φ s + φ s

/-- Unfolding identity for `airyResidual`. -/
theorem airyResidual_def (φ : ℝ → ℝ) (s : ℝ) :
    airyResidual φ s = deriv (deriv φ) s + s * φ s + φ s := by rfl

/-- Evaluation of `airyResidual` on a real polynomial function. -/
theorem airyResidual_eval_poly (p : Polynomial ℝ) (s : ℝ) :
    airyResidual (fun x ↦ p.eval x) s =
      (Polynomial.derivative (Polynomial.derivative p) + Polynomial.X * p + p).eval s := by
  have hd : deriv (fun x ↦ p.eval x) = fun x ↦ (Polynomial.derivative p).eval x := by
    ext x
    exact p.deriv
  rw [airyResidual_def, hd, Polynomial.deriv]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

/-- Linear auxiliary spatial operator `L φ(s) = φ''(s) + s φ(s)`. -/
def airyAuxOp (φ : ℝ → ℝ) (s : ℝ) : ℝ := deriv (deriv φ) s + s * φ s

/-- Unfolding identity for `airyAuxOp`. -/
theorem airyAuxOp_def (φ : ℝ → ℝ) (s : ℝ) :
    airyAuxOp φ s = deriv (deriv φ) s + s * φ s := by rfl

/-- Decomposition of `airyResidual` into `airyAuxOp` plus the zero-order term. -/
theorem airyResidual_eq_airyAuxOp_add (φ : ℝ → ℝ) (s : ℝ) :
    airyResidual φ s = airyAuxOp φ s + φ s := by rfl

private lemma contDiff_two_deriv_continuous {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (deriv (deriv φ)) := by
  have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) φ := by
    simpa [one_add_one_eq_two] using hφ
  exact h1.deriv'.continuous_deriv le_rfl

private lemma airyResidual_continuous {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (airyResidual φ) := by
  unfold airyResidual
  exact ((contDiff_two_deriv_continuous hφ).add (continuous_id.mul hφ.continuous)).add
    hφ.continuous

private lemma lagrangePartialSum_continuous (N : ℕ) (r : ℝ) :
    Continuous (fun s ↦ lagrangePartialSum N r s) := by
  rw [funext (fun s ↦ lagrangePartialSum_def N r s)]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact continuous_const.mul ((continuous_id.sub continuous_const).pow k)

private lemma airyResidual_const_mul (c : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (s : ℝ) :
    airyResidual (fun x ↦ c * φ x) s = c * airyResidual φ s := by
  have hd1 : deriv (fun x ↦ c * φ x) = fun x ↦ c * deriv φ x := by
    ext x
    exact deriv_const_mul c (hφ.differentiable (by simp) x)
  have hd2 : deriv (deriv (fun x ↦ c * φ x)) s = c * deriv (deriv φ) s := by
    rw [hd1]
    exact deriv_const_mul c (hφ.differentiable_deriv_two s)
  rw [airyResidual_def, hd2, airyResidual_def]
  ring

private lemma airyResidual_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : ℝ) :
    airyResidual (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, airyResidual (f i) x := by
  have hd1 : deriv (fun y ↦ ∑ i ∈ s, f i y) = fun y ↦ ∑ i ∈ s, deriv (f i) y := by
    ext y
    exact deriv_fun_sum fun i hi ↦ (hf i hi).differentiable (by simp) y
  have hd2 : deriv (deriv (fun y ↦ ∑ i ∈ s, f i y)) x = ∑ i ∈ s, deriv (deriv (f i)) x := by
    rw [hd1]
    exact deriv_fun_sum fun i hi ↦ (hf i hi).differentiable_deriv_two x
  rw [airyResidual_def, hd2]
  simp only [airyResidual_def, Finset.mul_sum, Finset.sum_add_distrib]

/-- Full VIM iteration sequence `u_n(r, t)` using the full Lagrange multiplier `λ(r, s)`. -/
def vimIter : ℕ → ℝ → ℝ → ℂ
  | 0, _, t => Complex.exp (Complex.I * (t : ℂ))
  | n + 1, r, t =>
    vimIter n r t +
      ∫ s in (0 : ℝ)..r, (lagrangeMultiplier r s : ℂ) * kleinGordonResidual (vimIter n) s t

@[simp, grind =]
theorem vimIter_zero (r t : ℝ) : vimIter 0 r t = Complex.exp (Complex.I * (t : ℂ)) := by rfl

/-- Step recurrence for `vimIter`. -/
theorem vimIter_succ (n : ℕ) (r t : ℝ) :
    vimIter (n + 1) r t =
      vimIter n r t +
        ∫ s in (0 : ℝ)..r, (lagrangeMultiplier r s : ℂ) * kleinGordonResidual (vimIter n) s t :=
  by rfl

/-- Separated spatial VIM iteration sequence `φ_n(r)` using the full Lagrange multiplier. -/
def vimProfileIter : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, r =>
    vimProfileIter n r +
      ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * airyResidual (vimProfileIter n) s

@[simp, grind =]
theorem vimProfileIter_zero (r : ℝ) : vimProfileIter 0 r = 1 := by rfl

/-- Step recurrence for `vimProfileIter`. -/
theorem vimProfileIter_succ (n : ℕ) (r : ℝ) :
    vimProfileIter (n + 1) r =
      vimProfileIter n r +
        ∫ s in (0 : ℝ)..r, lagrangeMultiplier r s * airyResidual (vimProfileIter n) s := by rfl

/-- One step of the truncated spatial VIM operator using the `N`-th partial sum `λ_N(r, s)`. -/
def vimTruncStepOp (N : ℕ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  φ r + ∫ s in (0 : ℝ)..r, lagrangePartialSum N r s * airyResidual φ s

/-- Unfolding identity for `vimTruncStepOp`. -/
theorem vimTruncStepOp_def (N : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    vimTruncStepOp N φ r =
      φ r + ∫ s in (0 : ℝ)..r, lagrangePartialSum N r s * airyResidual φ s := by rfl

/-- Homogeneity of `vimTruncStepOp` under scalar multiplication on `C^2` functions. -/
theorem vimTruncStepOp_const_mul (N : ℕ) (c : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ) :
    vimTruncStepOp N (fun x ↦ c * φ x) r = c * vimTruncStepOp N φ r := by
  simp only [vimTruncStepOp_def]
  have hint :
      (∫ s in (0 : ℝ)..r, lagrangePartialSum N r s * airyResidual (fun x ↦ c * φ x) s) =
        c * ∫ s in (0 : ℝ)..r, lagrangePartialSum N r s * airyResidual φ s := by
    simp_rw [airyResidual_const_mul c hφ, mul_left_comm (lagrangePartialSum N r _) c,
      intervalIntegral.integral_const_mul]
  rw [hint]
  ring

/-- Additivity of `vimTruncStepOp` over finite sums of `C^2` functions. -/
theorem vimTruncStepOp_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (r : ℝ) :
    vimTruncStepOp N (fun x ↦ ∑ i ∈ s, f i x) r = ∑ i ∈ s, vimTruncStepOp N (f i) r := by
  simp only [vimTruncStepOp_def]
  have hcont : ∀ i ∈ s,
      IntervalIntegrable (fun y ↦ lagrangePartialSum N r y * airyResidual (f i) y)
        MeasureTheory.volume 0 r := by
    intro i hi
    have hmul : Continuous (fun y ↦ lagrangePartialSum N r y * airyResidual (f i) y) :=
      (lagrangePartialSum_continuous N r).mul (airyResidual_continuous (hf i hi))
    exact hmul.intervalIntegrable 0 r
  have hint :
      (∫ y in (0 : ℝ)..r, lagrangePartialSum N r y * airyResidual (fun x ↦ ∑ i ∈ s, f i x) y) =
        ∑ i ∈ s, ∫ y in (0 : ℝ)..r, lagrangePartialSum N r y * airyResidual (f i) y := by
    have hcongr :
        (fun y ↦ lagrangePartialSum N r y * airyResidual (fun x ↦ ∑ i ∈ s, f i x) y) =
          fun y ↦ ∑ i ∈ s, lagrangePartialSum N r y * airyResidual (f i) y := by
      ext y
      rw [airyResidual_sum s f hf y, Finset.mul_sum]
    rw [hcongr, intervalIntegral.integral_finsetSum hcont]
  rw [hint, Finset.sum_add_distrib]

/-- Truncated VIM iteration sequence `u_n(r, t)` using the `N`-th partial sum `λ_N(r, s)`. -/
def vimTruncIter (N : ℕ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, t => Complex.exp (Complex.I * (t : ℂ))
  | n + 1, r, t =>
    vimTruncIter N n r t +
      ∫ s in (0 : ℝ)..r,
        (lagrangePartialSum N r s : ℂ) * kleinGordonResidual (vimTruncIter N n) s t

@[simp, grind =]
theorem vimTruncIter_zero (N : ℕ) (r t : ℝ) :
    vimTruncIter N 0 r t = Complex.exp (Complex.I * (t : ℂ)) := by rfl

/-- Step recurrence for `vimTruncIter`. -/
theorem vimTruncIter_succ (N n : ℕ) (r t : ℝ) :
    vimTruncIter N (n + 1) r t =
      vimTruncIter N n r t +
        ∫ s in (0 : ℝ)..r,
          (lagrangePartialSum N r s : ℂ) * kleinGordonResidual (vimTruncIter N n) s t := by rfl

/-- Truncated spatial VIM iteration sequence `φ_n(r)` using `λ_N(r, s)`. -/
def vimTruncProfileIter (N : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, r => vimTruncStepOp N (vimTruncProfileIter N n) r

@[simp, grind =]
theorem vimTruncProfileIter_zero (N : ℕ) (r : ℝ) : vimTruncProfileIter N 0 r = 1 := by rfl

/-- Operator step recurrence for `vimTruncProfileIter`. -/
theorem vimTruncProfileIter_succ (N n : ℕ) (r : ℝ) :
    vimTruncProfileIter N (n + 1) r = vimTruncStepOp N (vimTruncProfileIter N n) r := by rfl

/-- Expanded integral step recurrence for `vimTruncProfileIter`. -/
theorem vimTruncProfileIter_succ_eq (N n : ℕ) (r : ℝ) :
    vimTruncProfileIter N (n + 1) r =
      vimTruncProfileIter N n r +
        ∫ s in (0 : ℝ)..r,
          lagrangePartialSum N r s * airyResidual (vimTruncProfileIter N n) s := by rfl

/-! ### Constructive polynomial lift of truncated iterates -/

private def polyAntideriv (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun m c ↦ Polynomial.monomial (m + 1) (c / ((m + 1 : ℕ) : ℝ))

private lemma polyAntideriv_eval_zero (P : Polynomial ℝ) : (polyAntideriv P).eval 0 = 0 := by
  unfold polyAntideriv
  rw [Polynomial.eval_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp

private lemma polyAntideriv_derivative (P : Polynomial ℝ) :
    Polynomial.derivative (polyAntideriv P) = P := by
  unfold polyAntideriv
  rw [Polynomial.sum_def, Polynomial.derivative_sum]
  have hterm :
      ∀ m ∈ P.support,
        Polynomial.derivative (Polynomial.monomial (m + 1) (P.coeff m / ((m + 1 : ℕ) : ℝ))) =
          Polynomial.monomial m (P.coeff m) := by
    intro m _
    rw [Polynomial.derivative_monomial]
    push_cast
    rw [div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero m)]
  rw [Finset.sum_congr rfl hterm]
  exact P.as_sum_support.symm

private lemma integral_eval_poly (P : Polynomial ℝ) (r : ℝ) :
    (∫ s in (0 : ℝ)..r, P.eval s) = (polyAntideriv P).eval r := by
  have hderiv : ∀ s ∈ Set.uIcc 0 r,
      HasDerivAt (fun x ↦ (polyAntideriv P).eval x) (P.eval s) s := by
    intro s _
    simpa [polyAntideriv_derivative P] using (polyAntideriv P).hasDerivAt s
  have hint : IntervalIntegrable (fun s ↦ P.eval s) MeasureTheory.volume 0 r :=
    (Polynomial.continuous P).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, polyAntideriv_eval_zero, sub_zero]

private def vimTruncStepPoly (N : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  let q := Polynomial.derivative (Polynomial.derivative p) + Polynomial.X * p + p
  p + ∑ k ∈ Finset.range (N + 1),
    lagrangePoly k *
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          Polynomial.X ^ (k - j) * polyAntideriv (Polynomial.X ^ j * q)

private lemma vimTruncStepPoly_eval (N : ℕ) (p : Polynomial ℝ) (r : ℝ) :
    (vimTruncStepPoly N p).eval r = vimTruncStepOp N (fun x ↦ p.eval x) r := by
  let q := Polynomial.derivative (Polynomial.derivative p) + Polynomial.X * p + p
  have hq : ∀ s : ℝ, airyResidual (fun x ↦ p.eval x) s = q.eval s :=
    fun s ↦ airyResidual_eval_poly p s
  rw [vimTruncStepOp_def]
  have hcongr :
      (fun s ↦ lagrangePartialSum N r s * airyResidual (fun x ↦ p.eval x) s) =
        fun s ↦ ∑ k ∈ Finset.range (N + 1), lagrangeCoeff k r * ((s - r) ^ k * q.eval s) := by
    ext s
    rw [hq s, lagrangePartialSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint1 : ∀ k ∈ Finset.range (N + 1),
      IntervalIntegrable (fun s ↦ lagrangeCoeff k r * ((s - r) ^ k * q.eval s))
        MeasureTheory.volume 0 r := by
    intro k _
    have hcont : Continuous (fun s ↦ lagrangeCoeff k r * ((s - r) ^ k * q.eval s)) :=
      continuous_const.mul
        (((continuous_id.sub continuous_const).pow k).mul (Polynomial.continuous q))
    exact hcont.intervalIntegrable 0 r
  rw [hcongr, intervalIntegral.integral_finsetSum hint1]
  have hk_eval : ∀ k : ℕ,
      (∫ s in (0 : ℝ)..r, (s - r) ^ k * q.eval s) =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j) * r ^ (k - j)) *
            (polyAntideriv (Polynomial.X ^ j * q)).eval r := by
    intro k
    have hexp :
        (fun s ↦ (s - r) ^ k * q.eval s) =
          fun s ↦ ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j) * r ^ (k - j)) *
              (Polynomial.X ^ j * q).eval s := by
      ext s
      rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hneg : (-r) ^ (k - j) = (-1 : ℝ) ^ (k - j) * r ^ (k - j) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hneg]
      ring
    have hint2 : ∀ j ∈ Finset.range (k + 1),
        IntervalIntegrable
          (fun s ↦ ((Nat.choose k j : ℝ) * (-1 : ℝ) ^ (k - j) * r ^ (k - j)) *
            (Polynomial.X ^ j * q).eval s)
          MeasureTheory.volume 0 r := by
      intro j _
      exact (continuous_const.mul (Polynomial.continuous (Polynomial.X ^ j * q))).intervalIntegrable
        0 r
    rw [hexp, intervalIntegral.integral_finsetSum hint2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_eval_poly]
  unfold vimTruncStepPoly
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_finsetSum (ι := ℕ) (R := ℝ), ← lagrangeCoeff_def,
    intervalIntegral.integral_const_mul, hk_eval k]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Constructive polynomial representing the `n`-th truncated VIM spatial iterate for
parameter `N`. -/
def vimTruncPoly (N : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => vimTruncStepPoly N (vimTruncPoly N n)

@[simp]
theorem vimTruncPoly_zero (N : ℕ) : vimTruncPoly N 0 = 1 := by rfl

/-- Evaluation of `vimTruncPoly N n` at `r` agrees with `vimTruncProfileIter N n r`. -/
theorem vimTruncProfileIter_eq_eval (N n : ℕ) (r : ℝ) :
    vimTruncProfileIter N n r = (vimTruncPoly N n).eval r := by
  induction n generalizing r with
  | zero => simp [vimTruncProfileIter_zero, vimTruncPoly_zero]
  | succ n ih =>
    have hfun : vimTruncProfileIter N n = fun x ↦ (vimTruncPoly N n).eval x := funext ih
    rw [vimTruncProfileIter_succ, hfun, vimTruncPoly, vimTruncStepPoly_eval]

/-- Every truncated spatial VIM iterate is globally `C^∞`. -/
theorem contDiff_vimTruncProfileIter (N n : ℕ) : ContDiff ℝ ⊤ (vimTruncProfileIter N n) := by
  have hfun : vimTruncProfileIter N n = fun r ↦ (vimTruncPoly N n).aeval r := by
    ext r
    rw [vimTruncProfileIter_eq_eval, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp
  rw [hfun]
  exact (vimTruncPoly N n).contDiff_aeval ⊤

/-- Any polynomial agreeing pointwise with `vimTruncProfileIter N n` equals `vimTruncPoly N n`. -/
theorem vimTruncPoly_eq_of_eval_eq {N n : ℕ} {p : Polynomial ℝ}
    (hp : ∀ r : ℝ, vimTruncProfileIter N n r = p.eval r) : p = vimTruncPoly N n := by
  refine Polynomial.funext fun r ↦ ?_
  rw [← hp r, vimTruncProfileIter_eq_eval]

/-- Coefficient `a^n_m` of `r^m` in the `n`-th truncated VIM iterate for truncation order `N`. -/
def vimTruncCoeff (N n m : ℕ) : ℝ := (vimTruncPoly N n).coeff m

/-- Unfolding identity for `vimTruncCoeff`. -/
theorem vimTruncCoeff_def (N n m : ℕ) :
    vimTruncCoeff N n m = (vimTruncPoly N n).coeff m := by rfl

/-- Identification of `vimTruncCoeff N n m` from any pointwise polynomial formula for the `n`-th
iterate. -/
theorem vimTruncCoeff_eq_of_eval_eq {N n : ℕ} {p : Polynomial ℝ}
    (hp : ∀ r : ℝ, vimTruncProfileIter N n r = p.eval r) (m : ℕ) :
    vimTruncCoeff N n m = p.coeff m := by
  rw [vimTruncCoeff_def, ← vimTruncPoly_eq_of_eval_eq hp]

/-- Finite-sum representation of `vimTruncProfileIter N n r` up to any degree bound `M`. -/
theorem vimTruncProfileIter_eq_sum_range_of_le (N n M : ℕ)
    (hM : (vimTruncPoly N n).natDegree ≤ M) (r : ℝ) :
    vimTruncProfileIter N n r = ∑ m ∈ Finset.range (M + 1), vimTruncCoeff N n m * r ^ m := by
  rw [vimTruncProfileIter_eq_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hM)]
  simp only [vimTruncCoeff_def]

/-- Summability of the Taylor series of `vimTruncProfileIter N n` at `r`. -/
theorem hasSum_vimTruncCoeff (N n : ℕ) (r : ℝ) :
    HasSum (fun m : ℕ ↦ vimTruncCoeff N n m * r ^ m) (vimTruncProfileIter N n r) := by
  rw [vimTruncProfileIter_eq_sum_range_of_le N n (vimTruncPoly N n).natDegree le_rfl r]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [vimTruncCoeff_def, Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]

/-- Infinite-series representation of `vimTruncProfileIter N n r`. -/
theorem vimTruncProfileIter_eq_tsum (N n : ℕ) (r : ℝ) :
    vimTruncProfileIter N n r = ∑' m : ℕ, vimTruncCoeff N n m * r ^ m :=
  (hasSum_vimTruncCoeff N n r).tsum_eq.symm

@[simp]
theorem vimTruncCoeff_zero_zero (N : ℕ) : vimTruncCoeff N 0 0 = 1 := by
  simp [vimTruncCoeff_def]

/-- Positive-degree coefficients of the initial iterate `φ_0 = 1` vanish. -/
theorem vimTruncCoeff_zero_of_pos {m : ℕ} (hm : 0 < m) (N : ℕ) : vimTruncCoeff N 0 m = 0 := by
  simp [vimTruncCoeff_def, Polynomial.coeff_one, hm.ne']

/-- Coefficients strictly above the polynomial degree bound vanish. -/
theorem vimTruncCoeff_eq_zero_of_natDegree_lt {N n m : ℕ}
    (hm : (vimTruncPoly N n).natDegree < m) : vimTruncCoeff N n m = 0 := by
  rw [vimTruncCoeff_def]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hm

/-! ### Discrete Beta function -/

/-- Discrete Beta function `B(m, n) = (m - 1)! (n - 1)! / (m + n - 1)!` on natural numbers. -/
def discreteBeta (m n : ℕ) : ℝ :=
  (((m - 1).factorial * (n - 1).factorial : ℕ) : ℝ) / (((m + n - 1).factorial : ℕ) : ℝ)

/-- Unfolding identity for `discreteBeta`. -/
theorem discreteBeta_def (m n : ℕ) :
    discreteBeta m n =
      (((m - 1).factorial * (n - 1).factorial : ℕ) : ℝ) /
        (((m + n - 1).factorial : ℕ) : ℝ) := by rfl

/-- Symmetry `B(n, m) = B(m, n)` of the discrete Beta function. -/
theorem discreteBeta_comm (m n : ℕ) : discreteBeta n m = discreteBeta m n := by
  simp only [discreteBeta_def, mul_comm, add_comm]

end Papers.arxiv_2407_14423
