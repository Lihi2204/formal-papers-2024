module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kálmán Liptai, László Németh, Tamás
   Szakács, László Szalay, "On certain Fibonacci representations", arXiv:2403.15053,
   https://arxiv.org/abs/2403.15053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fibonacci Representations and Normal Form

This module formalizes Section 1 of Kálmán Liptai, László Németh, Tamás Szakács, and László Szalay,
*"On certain Fibonacci representations"* (`arXiv:2403.15053`), under standard Lean axioms.

We establish the two-sided Fibonacci shift identities over `ℤ` and arbitrary commutative rings,
define general finite polynomial-Fibonacci combinations `fibPolyCombo` and two-term normal forms
`fibNormalForm`, prove that every polynomial-Fibonacci combination reduces to normal form without
increasing the maximal polynomial degree, establish additive closure and the Binet normal form,
prove C-finiteness of normal-form, polynomial-combination, and associated integer sequences via the
Fibonacci shift operator, and verify the introductory OEIS examples A010049 and A129707.

## Main declarations

* `fib_sub_eq`, `not_printed_line108_fib_sub`, `fib_sub_natCast`, `fib_sub_natCast_cast`,
  `three_step_fib_shift`: two-sided Fibonacci index-shift identities and counterexample.
* `fibPolyCombo`, `fibNormalForm`, `normalFormFst`, `normalFormSnd`,
  `fibPolyCombo_eq_fibNormalForm`, `natDegree_normalForm_le`: general polynomial-Fibonacci
  combinations, two-term normal form, reduction without degree growth, and simp/def API.
* `fibNormalForm_add`, `isIntSeq_add`, `isIntSeq_fibNormalForm_add`: additive closure of normal
  forms and integer-valued sequences.
* `fibNormalForm_binet`, `not_printed_line136_binet`: Binet formula for two-term normal forms over
  `ℝ` and counterexample to the `+`-sign display.
* `isCFinite_fibNormalForm`, `isCFinite_fibPolyCombo`, `isCFinite_int_of_fibNormalForm`:
  C-finiteness of normal forms, polynomial-Fibonacci combinations, and integer sequences agreeing
  with rational normal forms on `ℕ`.
* `forall_isInt_example_A010049`, `seqA129707`, `forall_isInt_seqA129707`,
  `seqA129707_sub_three`, `not_printed_oeis2`: integrality and shift identities for the
  introductory OEIS examples A010049 and A129707.

## Source correspondence

* Section 1 (`eq:neg`, `eq:mas`): `fib_sub_eq`, `not_printed_line108_fib_sub`, `fib_sub_natCast`,
  `fib_sub_natCast_cast`, `three_step_fib_shift`
* Section 1 (`eq:basic`, `eq:trafo`, `rem:normal-form`): `fibPolyCombo`, `fibNormalForm`,
  `normalFormFst`, `normalFormSnd`, `fibPolyCombo_eq_fibNormalForm`, `natDegree_normalForm_le`
* Section 1 (Binet normal form, C-finiteness, additive closure): `fibNormalForm_binet`,
  `not_printed_line136_binet`, `isCFinite_fibNormalForm`, `isCFinite_fibPolyCombo`,
  `isCFinite_int_of_fibNormalForm`, `fibNormalForm_add`, `isIntSeq_add`,
  `isIntSeq_fibNormalForm_add`
* Section 1 (`eq:oeis2`, OEIS examples): `forall_isInt_example_A010049`, `seqA129707`,
  `forall_isInt_seqA129707`, `seqA129707_sub_three`, `not_printed_oeis2`

## Formalization Notes

* Section 1 (`eq:oeis2`, line 101 of `main.tex` in `arXiv:2403.15053`): the printed formula for
  `a_{n-3}` in OEIS A129707 swaps the rational polynomial coefficients of `F_n` and `F_{n-1}`.
  `seqA129707_sub_three` establishes the corrected identity, and `not_printed_oeis2` refutes the
  printed formula at `n = 3`.
* Section 1 (prose identity before `eq:mas`, line 108 of `main.tex` in `arXiv:2403.15053`): the
  inline text prints `F_{n - j} = F_n F_{-j} + F_{n - 1} F_{-j + 1}` instead of
  `F_{n - j} = F_{-j + 1} F_n + F_{-j} F_{n - 1}`. `not_printed_line108_fib_sub` refutes the
  printed identity at `n = 3, j = 2`.
* Section 1 (displayed Binet identity on line 136 of `main.tex` in `arXiv:2403.15053`): the second
  term is printed with `+` instead of `-` before `(P_0(n) + P_1(n) / \beta)\beta^n / \sqrt{5}`
  (corrected later in Section 2). `fibNormalForm_binet` formalizes the exact identity with `-`,
  and `not_printed_line136_binet` refutes the `+`-sign display at `P₀ = 1, P₁ = 0, n = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2403_15053

open Finset Polynomial

/-! ### Two-sided Fibonacci shift identities -/

private theorem fib_add_one_eq (n : ℤ) : Int.fib (n + 1) = Int.fib n + Int.fib (n - 1) := by
  have h := Int.fib_add_two (n - 1)
  have h1 : (n - 1) + 2 = n + 1 := by ring
  have h2 : (n - 1) + 1 = n := by ring
  rw [h1, h2] at h
  rw [h, add_comm]

private theorem fib_add_two_eq (n : ℤ) :
    Int.fib (n + 2) = 2 * Int.fib n + Int.fib (n - 1) := by
  have h1 := Int.fib_add_two n
  have h2 := fib_add_one_eq n
  omega

private theorem fib_add_three_eq (n : ℤ) :
    Int.fib (n + 3) = 3 * Int.fib n + 2 * Int.fib (n - 1) := by
  have h1 : n + 3 = (n + 1) + 2 := by ring
  have h2 : Int.fib (n + 3) = Int.fib (n + 1) + Int.fib ((n + 1) + 1) := by
    rw [h1, Int.fib_add_two]
  have h3 : (n + 1) + 1 = n + 2 := by ring
  rw [h3, fib_add_one_eq, fib_add_two_eq] at h2
  omega

/-- Two-sided Fibonacci subtraction identity over `ℤ`: for all `n, j : ℤ`,
`Int.fib (n - j) = Int.fib (-j + 1) * Int.fib n + Int.fib (-j) * Int.fib (n - 1)`. -/
theorem fib_sub_eq (n j : ℤ) :
    Int.fib (n - j) = Int.fib (-j + 1) * Int.fib n + Int.fib (-j) * Int.fib (n - 1) := by
  have h := Int.fib_add (-j + 1) (n - 1)
  have h1 : (-j + 1) + (n - 1) = n - j := by ring
  have h2 : (-j + 1) - 1 = -j := by ring
  have h3 : (n - 1) + 1 = n := by ring
  rw [h1, h2, h3] at h
  rw [h, add_comm]

/-- Counterexample refuting the swapped-subscript identity
`F_{n - j} = F_n F_{-j} + F_{n - 1} F_{-j + 1}` printed in the prose of Section 1: at `n = 3`
and `j = 2`, the left-hand side is `1` whereas the right-hand side is `-1`. -/
theorem not_printed_line108_fib_sub :
    ¬ (∀ n j : ℤ,
      Int.fib (n - j) = Int.fib n * Int.fib (-j) + Int.fib (n - 1) * Int.fib (-j + 1)) := by
  intro h
  have h32 := h 3 2
  have hlhs : Int.fib ((3 : ℤ) - 2) = 1 := by decide
  have hrhs : Int.fib 3 * Int.fib (-(2 : ℤ)) + Int.fib (3 - 1) * Int.fib (-(2 : ℤ) + 1) = -1 := by
    decide
  omega

/-- Nonnegative-shift Fibonacci subtraction identity over `ℤ`: for all `n : ℤ` and `j : ℕ`,
`Int.fib (n - j) = ((-1 : ℤ) ^ j * Int.fib (j - 1)) * Int.fib n +
((-1 : ℤ) ^ (j + 1) * Int.fib j) * Int.fib (n - 1)`. -/
theorem fib_sub_natCast (n : ℤ) (j : ℕ) :
    Int.fib (n - j) =
      ((-1 : ℤ) ^ j * Int.fib ((j : ℤ) - 1)) * Int.fib n +
        ((-1 : ℤ) ^ (j + 1) * Int.fib j) * Int.fib (n - 1) := by
  rw [fib_sub_eq n j]
  have hj0 : Int.fib (-(j : ℤ)) = (-1 : ℤ) ^ (j + 1) * Int.fib j := by
    rw [Int.fib_neg_natCast, Int.fib_natCast]
  have hj1 : Int.fib (-(j : ℤ) + 1) = (-1 : ℤ) ^ j * Int.fib ((j : ℤ) - 1) := by
    cases j with
    | zero => simp
    | succ k =>
      have hsub1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by
        push_cast
        ring
      have hsub2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by
        push_cast
        ring
      rw [hsub1, hsub2, Int.fib_neg_natCast, Int.fib_natCast]
  rw [hj0, hj1]

/-- Ring-cast version of `fib_sub_natCast` over any commutative ring `R`. -/
theorem fib_sub_natCast_cast {R : Type*} [CommRing R] (n : ℤ) (j : ℕ) :
    (Int.fib (n - j) : R) =
      ((-1 : R) ^ j * Int.fib ((j : ℤ) - 1)) * Int.fib n +
        ((-1 : R) ^ (j + 1) * Int.fib j) * Int.fib (n - 1) := by
  have h := congrArg (Int.cast : ℤ → R) (fib_sub_natCast n j)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-- Three-step Fibonacci shift identity over any commutative ring `R`:
`z₃ * Int.fib (n + 3) + z₂ * Int.fib (n + 2) =
(3 * z₃ + 2 * z₂) * Int.fib n + (2 * z₃ + z₂) * Int.fib (n - 1)`. -/
theorem three_step_fib_shift {R : Type*} [CommRing R] (z₃ z₂ : R) (n : ℤ) :
    z₃ * Int.fib (n + 3) + z₂ * Int.fib (n + 2) =
      (3 * z₃ + 2 * z₂) * Int.fib n + (2 * z₃ + z₂) * Int.fib (n - 1) := by
  have hf3 : (Int.fib (n + 3) : R) = 3 * Int.fib n + 2 * Int.fib (n - 1) := by
    have h := congrArg (Int.cast : ℤ → R) (fib_add_three_eq n)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
  have hf2 : (Int.fib (n + 2) : R) = 2 * Int.fib n + Int.fib (n - 1) := by
    have h := congrArg (Int.cast : ℤ → R) (fib_add_two_eq n)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
  rw [hf3, hf2]
  ring

/-! ### General polynomial-Fibonacci combinations and normal form -/

/-- General finite polynomial-Fibonacci linear combination
`∑ i : Fin s, (p i).eval n * Int.fib (n - j i)` over a commutative ring `R`. -/
noncomputable def fibPolyCombo {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) (n : ℤ) : R :=
  ∑ i : Fin s, (p i).eval (n : R) * Int.fib (n - j i)

/-- Function-level defining equation for `fibPolyCombo`. -/
theorem fibPolyCombo_def {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) :
    fibPolyCombo j p = fun n : ℤ ↦ ∑ i : Fin s, (p i).eval (n : R) * Int.fib (n - j i) :=
  rfl

/-- Pointwise evaluation formula for `fibPolyCombo`. -/
@[simp, grind =]
theorem fibPolyCombo_apply {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) (n : ℤ) :
    fibPolyCombo j p n = ∑ i : Fin s, (p i).eval (n : R) * Int.fib (n - j i) :=
  rfl

/-- Two-term Fibonacci normal form `P₀.eval n * Int.fib n + P₁.eval n * Int.fib (n - 1)` over a
commutative ring `R`. -/
noncomputable def fibNormalForm {R : Type*} [CommRing R] (P₀ P₁ : R[X]) (n : ℤ) : R :=
  P₀.eval (n : R) * Int.fib n + P₁.eval (n : R) * Int.fib (n - 1)

/-- Function-level defining equation for `fibNormalForm`. -/
theorem fibNormalForm_def {R : Type*} [CommRing R] (P₀ P₁ : R[X]) :
    fibNormalForm P₀ P₁ =
      fun n : ℤ ↦ P₀.eval (n : R) * Int.fib n + P₁.eval (n : R) * Int.fib (n - 1) :=
  rfl

/-- Pointwise evaluation formula for `fibNormalForm`. -/
@[simp, grind =]
theorem fibNormalForm_apply {R : Type*} [CommRing R] (P₀ P₁ : R[X]) (n : ℤ) :
    fibNormalForm P₀ P₁ n = P₀.eval (n : R) * Int.fib n + P₁.eval (n : R) * Int.fib (n - 1) :=
  rfl

/-- First normal-form coefficient polynomial associated to shifts `j` and polynomials `p`. -/
noncomputable def normalFormFst {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) : R[X] :=
  ∑ i : Fin s, Polynomial.C ((-1 : R) ^ j i * Int.fib ((j i : ℤ) - 1)) * p i

/-- Function-level defining equation for `normalFormFst`. -/
theorem normalFormFst_def {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) :
    normalFormFst j p =
      ∑ i : Fin s, Polynomial.C ((-1 : R) ^ j i * Int.fib ((j i : ℤ) - 1)) * p i :=
  rfl

/-- Second normal-form coefficient polynomial associated to shifts `j` and polynomials `p`. -/
noncomputable def normalFormSnd {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) : R[X] :=
  ∑ i : Fin s, Polynomial.C ((-1 : R) ^ (j i + 1) * Int.fib (j i)) * p i

/-- Function-level defining equation for `normalFormSnd`. -/
theorem normalFormSnd_def {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) :
    normalFormSnd j p =
      ∑ i : Fin s, Polynomial.C ((-1 : R) ^ (j i + 1) * Int.fib (j i)) * p i :=
  rfl

/-- Every finite polynomial-Fibonacci combination `fibPolyCombo j p` equals the two-term normal
form `fibNormalForm (normalFormFst j p) (normalFormSnd j p)` on all of `ℤ`. -/
theorem fibPolyCombo_eq_fibNormalForm {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) (n : ℤ) :
    fibPolyCombo j p n = fibNormalForm (normalFormFst j p) (normalFormSnd j p) n := by
  simp only [fibPolyCombo_apply, fibNormalForm_apply, normalFormFst, normalFormSnd,
    eval_finsetSum, eval_mul, eval_C, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fib_sub_natCast_cast n (j i)]
  ring

private theorem natDegree_sum_C_mul_le {R : Type*} [CommRing R] {s : ℕ}
    (c : Fin s → R) (p : Fin s → R[X]) :
    (∑ i : Fin s, Polynomial.C (c i) * p i).natDegree ≤
      Finset.univ.sup (fun i ↦ (p i).natDegree) := by
  rw [Polynomial.natDegree_le_iff_degree_le]
  refine (Polynomial.degree_sum_le Finset.univ _).trans (Finset.sup_le fun i _ ↦ ?_)
  calc
    (Polynomial.C (c i) * p i).degree
      ≤ (Polynomial.C (c i)).degree + (p i).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + ((p i).natDegree : WithBot ℕ) :=
      add_le_add Polynomial.degree_C_le Polynomial.degree_le_natDegree
    _ = ((p i).natDegree : WithBot ℕ) := zero_add _
    _ ≤ ((Finset.univ.sup (fun k ↦ (p k).natDegree) : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ (p k).natDegree) (Finset.mem_univ i))

/-- Reduction to normal form does not increase the maximal polynomial degree:
`max (normalFormFst j p).natDegree (normalFormSnd j p).natDegree ≤
Finset.univ.sup (fun i ↦ (p i).natDegree)`. -/
theorem natDegree_normalForm_le {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) :
    max (normalFormFst j p).natDegree (normalFormSnd j p).natDegree ≤
      Finset.univ.sup (fun i ↦ (p i).natDegree) :=
  max_le (natDegree_sum_C_mul_le _ p) (natDegree_sum_C_mul_le _ p)

/-! ### Additive closure and Binet representation -/

/-- Pointwise sum of two Fibonacci normal forms equals the normal form of the summed coefficient
polynomials. -/
theorem fibNormalForm_add {R : Type*} [CommRing R] (P₀ P₁ Q₀ Q₁ : R[X]) (n : ℤ) :
    fibNormalForm P₀ P₁ n + fibNormalForm Q₀ Q₁ n =
      fibNormalForm (P₀ + Q₀) (P₁ + Q₁) n := by
  simp only [fibNormalForm_apply, eval_add]
  ring

/-- The sum of two integer-valued sequences in any ring `R` is again integer-valued. -/
theorem isIntSeq_add {R : Type*} [Ring R] {u v : ℤ → R}
    (hu : ∀ n : ℤ, ∃ m : ℤ, u n = m) (hv : ∀ n : ℤ, ∃ m : ℤ, v n = m) :
    ∀ n : ℤ, ∃ m : ℤ, u n + v n = m := by
  intro n
  obtain ⟨a, ha⟩ := hu n
  obtain ⟨b, hb⟩ := hv n
  exact ⟨a + b, by rw [ha, hb, Int.cast_add]⟩

/-- The sum of two integer-valued Fibonacci normal-form sequences is again an integer-valued
Fibonacci normal-form sequence. -/
theorem isIntSeq_fibNormalForm_add {R : Type*} [CommRing R] {P₀ P₁ Q₀ Q₁ : R[X]}
    (hP : ∀ n : ℤ, ∃ m : ℤ, fibNormalForm P₀ P₁ n = m)
    (hQ : ∀ n : ℤ, ∃ m : ℤ, fibNormalForm Q₀ Q₁ n = m) :
    ∀ n : ℤ, ∃ m : ℤ, fibNormalForm (P₀ + Q₀) (P₁ + Q₁) n = m := by
  simpa only [← fibNormalForm_add] using isIntSeq_add hP hQ

/-- Binet representation of a two-term Fibonacci normal form over `ℝ` in terms of
`Real.goldenRatio` (`\varphi`) and `Real.goldenConj` (`\psi`). -/
theorem fibNormalForm_binet (P₀ P₁ : ℝ[X]) (n : ℤ) :
    fibNormalForm P₀ P₁ n =
      (P₀.eval (n : ℝ) + P₁.eval (n : ℝ) / Real.goldenRatio) * Real.goldenRatio ^ n / √5 -
        (P₀.eval (n : ℝ) + P₁.eval (n : ℝ) / Real.goldenConj) * Real.goldenConj ^ n / √5 := by
  rw [fibNormalForm_apply, Real.coe_intFib_eq n, Real.coe_intFib_eq (n - 1),
    zpow_sub₀ Real.goldenRatio_ne_zero n 1, zpow_sub₀ Real.goldenConj_ne_zero n 1,
    zpow_one, zpow_one]
  ring

/-- Counterexample refuting the `+`-sign Binet display on line 136 of Section 1: for `P₀ = 1`,
`P₁ = 0`, and `n = 1`, `fibNormalForm P₀ P₁ 1 = 1` whereas the `+`-sign expression equals
`1 / √5`. -/
theorem not_printed_line136_binet :
    ¬ (∀ (P₀ P₁ : ℝ[X]) (n : ℤ),
      fibNormalForm P₀ P₁ n =
        (P₀.eval (n : ℝ) + P₁.eval (n : ℝ) / Real.goldenRatio) * Real.goldenRatio ^ n / √5 +
          (P₀.eval (n : ℝ) + P₁.eval (n : ℝ) / Real.goldenConj) * Real.goldenConj ^ n / √5) := by
  intro h
  have h1 := h 1 0 1
  simp only [fibNormalForm_apply, eval_one, eval_zero, zero_div, add_zero, one_mul,
    zero_mul, Int.fib_one, Int.cast_one, zpow_one] at h1
  have hsum : Real.goldenRatio / √5 + Real.goldenConj / √5 = 1 / √5 := by
    rw [← add_div, Real.goldenRatio_add_goldenConj]
  rw [hsum] at h1
  have hne : √5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt5 : √5 = 1 := by
    field_simp at h1
    exact h1
  have hsq : √5 ^ 2 = 1 ^ 2 := by rw [hsqrt5]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### C-finiteness via the Fibonacci shift operator -/

private def intFibShift {R : Type*} [Ring R] (u : ℤ → R) (n : ℤ) : R :=
  u (n + 2) - u (n + 1) - u n

private noncomputable def shiftNormalFst {R : Type*} [CommRing R] (P₀ P₁ : R[X]) : R[X] :=
  (taylor 2 P₀ - taylor 1 P₀) + (taylor 2 P₀ - P₀) + (taylor 2 P₁ - taylor 1 P₁)

private noncomputable def shiftNormalSnd {R : Type*} [CommRing R] (P₀ P₁ : R[X]) : R[X] :=
  (taylor 2 P₀ - taylor 1 P₀) + (taylor 2 P₁ - P₁)

private theorem intFibShift_fibNormalForm {R : Type*} [CommRing R] (P₀ P₁ : R[X]) :
    intFibShift (fibNormalForm P₀ P₁) =
      fibNormalForm (shiftNormalFst P₀ P₁) (shiftNormalSnd P₀ P₁) := by
  ext n
  have hf2 : (Int.fib (n + 2) : R) = 2 * Int.fib n + Int.fib (n - 1) := by
    have h := congrArg (Int.cast : ℤ → R) (fib_add_two_eq n)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using h
  have hf1 : (Int.fib (n + 1) : R) = Int.fib n + Int.fib (n - 1) := by
    have h := congrArg (Int.cast : ℤ → R) (fib_add_one_eq n)
    simpa only [Int.cast_add] using h
  have hn2 : ((n + 2 : ℤ) : R) = (n : R) + 2 := by
    push_cast
    ring
  have hn1 : ((n + 1 : ℤ) : R) = (n : R) + 1 := by
    push_cast
    ring
  have hsub21 : (n + 2 : ℤ) - 1 = n + 1 := by ring
  have hsub11 : (n + 1 : ℤ) - 1 = n := by ring
  simp only [intFibShift, fibNormalForm_apply, shiftNormalFst, shiftNormalSnd,
    eval_add, eval_sub, taylor_apply, eval_comp, eval_X, eval_C]
  rw [hsub21, hsub11, hf2, hf1, hn2, hn1]
  ring

private theorem natDegree_taylor_sub_taylor_le {R : Type*} [CommRing R] {P : R[X]} {d : ℕ}
    (hP : P.natDegree ≤ d + 1) (a b : R) :
    (taylor a P - taylor b P).natDegree ≤ d := by
  by_cases hP0 : P.natDegree = 0
  · obtain ⟨c, rfl⟩ : ∃ c : R, P = Polynomial.C c :=
      ⟨P.coeff 0, Polynomial.eq_C_of_degree_le_zero
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hP0)⟩
    simp
  · have hPne : P ≠ 0 := fun h ↦ hP0 (by simp [h])
    have hlt : (taylor a P - taylor b P).degree < (taylor a P).degree :=
      Polynomial.degree_sub_lt_left (by simp only [degree_taylor])
        ((taylor_eq_zero a P).not.mpr hPne) (by simp only [leadingCoeff_taylor])
    rw [degree_taylor, Polynomial.degree_eq_natDegree hPne] at hlt
    rw [Polynomial.natDegree_le_iff_degree_le]
    rcases hx : (taylor a P - taylor b P).degree with _ | m
    · exact bot_le
    · rw [hx] at hlt
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp ((WithBot.coe_lt_coe.mp hlt).trans_le hP))

private theorem natDegree_shiftNormal_le {R : Type*} [CommRing R] {P₀ P₁ : R[X]} {d : ℕ}
    (h0 : P₀.natDegree ≤ d + 1) (h1 : P₁.natDegree ≤ d + 1) :
    max (shiftNormalFst P₀ P₁).natDegree (shiftNormalSnd P₀ P₁).natDegree ≤ d := by
  have h21_0 : (taylor 2 P₀ - taylor 1 P₀).natDegree ≤ d :=
    natDegree_taylor_sub_taylor_le h0 2 1
  have h20_0 : (taylor 2 P₀ - P₀).natDegree ≤ d := by
    simpa only [taylor_zero] using natDegree_taylor_sub_taylor_le h0 2 0
  have h21_1 : (taylor 2 P₁ - taylor 1 P₁).natDegree ≤ d :=
    natDegree_taylor_sub_taylor_le h1 2 1
  have h20_1 : (taylor 2 P₁ - P₁).natDegree ≤ d := by
    simpa only [taylor_zero] using natDegree_taylor_sub_taylor_le h1 2 0
  refine max_le ?_ (Polynomial.natDegree_add_le_of_degree_le h21_0 h20_1)
  exact Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le h21_0 h20_0) h21_1

private theorem shiftNormal_eq_zero_of_natDegree_eq_zero {R : Type*} [CommRing R]
    {P₀ P₁ : R[X]} (h0 : P₀.natDegree = 0) (h1 : P₁.natDegree = 0) :
    shiftNormalFst P₀ P₁ = 0 ∧ shiftNormalSnd P₀ P₁ = 0 := by
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : R, P₀ = Polynomial.C c₀ :=
    ⟨P₀.coeff 0, Polynomial.eq_C_of_degree_le_zero
      (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp h0)⟩
  obtain ⟨c₁, rfl⟩ : ∃ c₁ : R, P₁ = Polynomial.C c₁ :=
    ⟨P₁.coeff 0, Polynomial.eq_C_of_degree_le_zero
      (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp h1)⟩
  simp [shiftNormalFst, shiftNormalSnd]

private theorem intFibShift_iterate_fibNormalForm {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (P₀ P₁ : R[X]),
      max P₀.natDegree P₁.natDegree ≤ d →
      (intFibShift^[d + 1] (fibNormalForm P₀ P₁)) = 0
  | 0, P₀, P₁, hd => by
    have h0 : P₀.natDegree = 0 := Nat.le_zero.mp ((le_max_left _ _).trans hd)
    have h1 : P₁.natDegree = 0 := Nat.le_zero.mp ((le_max_right _ _).trans hd)
    obtain ⟨hfst, hsnd⟩ := shiftNormal_eq_zero_of_natDegree_eq_zero h0 h1
    ext n
    simp [intFibShift_fibNormalForm, hfst, hsnd]
  | d + 1, P₀, P₁, hd => by
    have hQ : max (shiftNormalFst P₀ P₁).natDegree (shiftNormalSnd P₀ P₁).natDegree ≤ d :=
      natDegree_shiftNormal_le ((le_max_left _ _).trans hd) ((le_max_right _ _).trans hd)
    rw [Function.iterate_succ_apply, intFibShift_fibNormalForm]
    exact intFibShift_iterate_fibNormalForm d (shiftNormalFst P₀ P₁) (shiftNormalSnd P₀ P₁) hQ

private theorem fibShift_pow_apply_nat {R : Type*} [CommRing R] (k : ℕ) (u : ℤ → R) (n : ℕ) :
    (((LinearMap.funLeft R R Nat.succ ^ 2 - LinearMap.funLeft R R Nat.succ - 1 :
        Module.End R (ℕ → R)) ^ k)
      (fun m : ℕ ↦ u m)) n = (intFibShift^[k] u) n := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    conv_rhs => rw [Function.iterate_succ_apply]
    have hstep :
        (LinearMap.funLeft R R Nat.succ ^ 2 - LinearMap.funLeft R R Nat.succ - 1 :
          Module.End R (ℕ → R))
          (fun m : ℕ ↦ u m) = fun m : ℕ ↦ (intFibShift u) m := by
      ext m
      simp only [LinearMap.sub_apply, LinearRecurrence.funLeft_succ_pow_apply,
        LinearMap.funLeft_apply, one_apply_eq_self, Pi.sub_apply, intFibShift]
      push_cast
      ring_nf
    rw [hstep, ih (intFibShift u)]

private theorem monic_fibCharPoly_pow {R : Type*} [CommRing R] (k : ℕ) :
    ((X ^ 2 - X - 1 : R[X]) ^ k).Monic := by
  refine Polynomial.Monic.pow ?_ k
  nontriviality R
  have hdeg : (-X - 1 : R[X]).degree < (2 : ℕ) := by
    refine (Polynomial.degree_sub_le (-X) 1).trans_lt (max_lt ?_ ?_)
    · rw [Polynomial.degree_neg, Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr (by omega)
    · exact Polynomial.degree_one_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  have heq : (X ^ 2 - X - 1 : R[X]) = X ^ 2 + (-X - 1) := by ring
  rw [heq]
  exact Polynomial.monic_X_pow_add hdeg

private theorem aeval_fibCharPoly_pow_fibNormalForm {R : Type*} [CommRing R] (P₀ P₁ : R[X]) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ)
      ((X ^ 2 - X - 1 : R[X]) ^ (max P₀.natDegree P₁.natDegree + 1))
      (fun n : ℕ ↦ fibNormalForm P₀ P₁ n) = 0 := by
  have haeval :
      Polynomial.aeval (LinearMap.funLeft R R Nat.succ)
        ((X ^ 2 - X - 1 : R[X]) ^ (max P₀.natDegree P₁.natDegree + 1)) =
      (LinearMap.funLeft R R Nat.succ ^ 2 - LinearMap.funLeft R R Nat.succ - 1 :
        Module.End R (ℕ → R)) ^
        (max P₀.natDegree P₁.natDegree + 1) := by
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one]
  rw [haeval]
  ext n
  rw [fibShift_pow_apply_nat,
    intFibShift_iterate_fibNormalForm (max P₀.natDegree P₁.natDegree) P₀ P₁ le_rfl]
  rfl

/-- Every sequence in Fibonacci normal form over a commutative ring `R` is C-finite on `ℕ`. -/
theorem isCFinite_fibNormalForm {R : Type*} [CommRing R] (P₀ P₁ : R[X]) :
    LinearRecurrence.IsCFinite (fun n : ℕ ↦ fibNormalForm P₀ P₁ n) := by
  refine LinearRecurrence.IsSolution.isCFinite
    (E := LinearRecurrence.ofMonic
      ((X ^ 2 - X - 1 : R[X]) ^ (max P₀.natDegree P₁.natDegree + 1))) ?_
  rw [LinearRecurrence.isSolution_ofMonic_iff (monic_fibCharPoly_pow _)]
  exact aeval_fibCharPoly_pow_fibNormalForm P₀ P₁

/-- Every finite polynomial-Fibonacci combination over a commutative ring `R` is C-finite on
`ℕ`. -/
theorem isCFinite_fibPolyCombo {R : Type*} [CommRing R] {s : ℕ} (j : Fin s → ℕ)
    (p : Fin s → R[X]) :
    LinearRecurrence.IsCFinite (fun n : ℕ ↦ fibPolyCombo j p n) := by
  simpa only [fibPolyCombo_eq_fibNormalForm] using
    isCFinite_fibNormalForm (normalFormFst j p) (normalFormSnd j p)

/-- If an integer sequence `w : ℕ → ℤ` agrees on `ℕ` with a rational Fibonacci normal form
`fibNormalForm P₀ P₁`, then `w` is C-finite over `ℤ`. -/
theorem isCFinite_int_of_fibNormalForm (P₀ P₁ : ℚ[X]) (w : ℕ → ℤ)
    (hw : ∀ n : ℕ, (w n : ℚ) = fibNormalForm P₀ P₁ n) :
    LinearRecurrence.IsCFinite w := by
  set d := max P₀.natDegree P₁.natDegree
  let P : ℤ[X] := (X ^ 2 - X - 1 : ℤ[X]) ^ (d + 1)
  let E : LinearRecurrence ℤ := LinearRecurrence.ofMonic P
  have hPmonic : P.Monic := monic_fibCharPoly_pow (d + 1)
  have hmap : (E.map (Int.castRingHom ℚ)).IsSolution (fun n : ℕ ↦ (w n : ℚ)) := by
    rw [LinearRecurrence.isSolution_iff_aeval_charPoly_apply, LinearRecurrence.charPoly_map,
      LinearRecurrence.charPoly_ofMonic hPmonic]
    have hPmap : P.map (Int.castRingHom ℚ) = (X ^ 2 - X - 1 : ℚ[X]) ^ (d + 1) := by
      simp only [P, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    have hwfun : (fun n : ℕ ↦ (w n : ℚ)) = (fun n : ℕ ↦ fibNormalForm P₀ P₁ n) :=
      funext hw
    rw [hPmap, hwfun]
    exact aeval_fibCharPoly_pow_fibNormalForm P₀ P₁
  refine LinearRecurrence.IsSolution.isCFinite (E := E) fun n ↦ Int.cast_injective (α := ℚ) ?_
  have hn := hmap n
  change (w (n + E.order) : ℚ) =
    ∑ i : Fin E.order, ((E.coeffs i : ℤ) : ℚ) * (w (n + i) : ℚ) at hn
  simpa only [Int.cast_sum, Int.cast_mul] using hn

/-! ### Introductory OEIS examples A010049 and A129707 -/

private theorem isIntSeq_of_fibShift_step {u : ℤ → ℚ}
    (hv : ∀ n : ℤ, ∃ m : ℤ, intFibShift u n = m)
    (h0 : ∃ m : ℤ, u 0 = m) (h1 : ∃ m : ℤ, u 1 = m) :
    ∀ n : ℤ, ∃ m : ℤ, u n = m := by
  have hpos : ∀ k : ℕ, (∃ m : ℤ, u k = m) ∧ (∃ m : ℤ, u (k + 1) = m) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by
        push_cast
        ring
      refine ⟨by rw [hk1]; exact ih.2, ?_⟩
      obtain ⟨a, ha⟩ := ih.1
      obtain ⟨b, hb⟩ := ih.2
      obtain ⟨c, hc⟩ := hv k
      refine ⟨c + b + a, ?_⟩
      have hk2 : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by
        push_cast
        ring
      have hsub : u ((k : ℤ) + 2) = intFibShift u k + u ((k : ℤ) + 1) + u k := by
        simp only [intFibShift]
        ring
      rw [hk2, hsub, hc, hb, ha]
      push_cast
      ring
  have hneg : ∀ k : ℕ, (∃ m : ℤ, u (-k) = m) ∧ (∃ m : ℤ, u (-k + 1) = m) := by
    intro k
    induction k with
    | zero => simpa using And.intro h0 h1
    | succ k ih =>
      have hsucc1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by
        push_cast
        ring
      refine ⟨?_, by rw [hsucc1]; exact ih.1⟩
      obtain ⟨a, ha⟩ := ih.1
      obtain ⟨b, hb⟩ := ih.2
      obtain ⟨c, hc⟩ := hv (-((k + 1 : ℕ) : ℤ))
      refine ⟨b - a - c, ?_⟩
      have hsub : u (-((k + 1 : ℕ) : ℤ)) =
          u (-((k + 1 : ℕ) : ℤ) + 2) - u (-((k + 1 : ℕ) : ℤ) + 1) -
            intFibShift u (-((k + 1 : ℕ) : ℤ)) := by
        simp only [intFibShift]
        ring
      have hsucc2 : -((k + 1 : ℕ) : ℤ) + 2 = -(k : ℤ) + 1 := by
        push_cast
        ring
      rw [hsub, hsucc2, hsucc1, hb, ha, hc]
      push_cast
      ring
  intro n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact (hpos k).1
  · exact (hneg k).1

private theorem isIntSeq_of_fibShift_iterate_eq_zero :
    ∀ (k : ℕ) (u : ℤ → ℚ),
      (intFibShift^[k] u) = 0 →
      (∀ i : Fin (2 * k), ∃ m : ℤ, u i = m) →
      ∀ n : ℤ, ∃ m : ℤ, u n = m
  | 0, u, hu0, _ => fun n ↦ ⟨0, by
      have h := congrFun hu0 n
      simp only [Function.iterate_zero, id_eq, Pi.zero_apply] at h
      simp [h]⟩
  | k + 1, u, hu0, hinit => by
    have hv0 : (intFibShift^[k] (intFibShift u)) = 0 := by
      rwa [← Function.iterate_succ_apply]
    have hv_init : ∀ i : Fin (2 * k), ∃ m : ℤ, intFibShift u i = m := by
      intro i
      obtain ⟨a, ha⟩ := hinit ⟨i.1, by omega⟩
      obtain ⟨b, hb⟩ := hinit ⟨i.1 + 1, by omega⟩
      obtain ⟨c, hc⟩ := hinit ⟨i.1 + 2, by omega⟩
      dsimp only at ha hb hc
      have hi1 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := by
        push_cast
        ring
      have hi2 : ((i.1 + 2 : ℕ) : ℤ) = (i.1 : ℤ) + 2 := by
        push_cast
        ring
      refine ⟨c - b - a, ?_⟩
      simp only [intFibShift]
      rw [← hi2, ← hi1, hc, hb, ha]
      push_cast
      ring
    have hv := isIntSeq_of_fibShift_iterate_eq_zero k (intFibShift u) hv0 hv_init
    exact isIntSeq_of_fibShift_step hv (hinit ⟨0, by omega⟩) (hinit ⟨1, by omega⟩)

/-- Integrality of OEIS A010049 for all `n : ℤ`:
`((2 * n + 3 : ℚ) / 5) * Int.fib n - (n / 5 : ℚ) * Int.fib (n - 1)` is always an integer. -/
theorem forall_isInt_example_A010049 (n : ℤ) :
    ∃ m : ℤ, ((2 * n + 3 : ℚ) / 5) * Int.fib n - (n / 5 : ℚ) * Int.fib (n - 1) = m := by
  let P₀ : ℚ[X] := Polynomial.C (2 / 5 : ℚ) * Polynomial.X + Polynomial.C (3 / 5 : ℚ)
  let P₁ : ℚ[X] := Polynomial.C (-1 / 5 : ℚ) * Polynomial.X
  have heq : ∀ m : ℤ, fibNormalForm P₀ P₁ m =
      ((2 * m + 3 : ℚ) / 5) * Int.fib m - (m / 5 : ℚ) * Int.fib (m - 1) := by
    intro m
    simp only [fibNormalForm_apply, P₀, P₁, eval_add, eval_mul, eval_C, eval_X]
    ring
  rw [← heq n]
  have hdeg : max P₀.natDegree P₁.natDegree ≤ 1 := by
    refine max_le ?_ ?_
    · refine Polynomial.natDegree_add_le_of_degree_le ?_ (by simp)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  refine isIntSeq_of_fibShift_iterate_eq_zero 2 (fibNormalForm P₀ P₁)
    (intFibShift_iterate_fibNormalForm 1 P₀ P₁ hdeg) (fun i ↦ ?_) n
  rw [heq]
  have hf3 : Int.fib 3 = 2 := by decide
  fin_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num [hf3]⟩

/-- Rational normal-form formula for OEIS A129707 (the number of inversions in all Fibonacci
binary words of length `n`), extended to `n : ℤ`. -/
def seqA129707 (n : ℤ) : ℚ :=
  ((5 * n ^ 2 - n - 4 : ℚ) / 25) * Int.fib n +
    ((5 * n ^ 2 + n : ℚ) / 50) * Int.fib (n - 1)

/-- Function-level defining equation for `seqA129707`. -/
theorem seqA129707_def :
    seqA129707 = fun n : ℤ ↦
      ((5 * n ^ 2 - n - 4 : ℚ) / 25) * Int.fib n +
        ((5 * n ^ 2 + n : ℚ) / 50) * Int.fib (n - 1) :=
  rfl

/-- Pointwise evaluation formula for `seqA129707`. -/
@[simp, grind =]
theorem seqA129707_apply (n : ℤ) :
    seqA129707 n =
      ((5 * n ^ 2 - n - 4 : ℚ) / 25) * Int.fib n +
        ((5 * n ^ 2 + n : ℚ) / 50) * Int.fib (n - 1) :=
  rfl

/-- Integrality of OEIS A129707 for all `n : ℤ`: `seqA129707 n` is always an integer. -/
theorem forall_isInt_seqA129707 (n : ℤ) : ∃ m : ℤ, seqA129707 n = m := by
  let P₀ : ℚ[X] :=
    Polynomial.C (1 / 5 : ℚ) * Polynomial.X ^ 2 -
      Polynomial.C (1 / 25 : ℚ) * Polynomial.X - Polynomial.C (4 / 25 : ℚ)
  let P₁ : ℚ[X] :=
    Polynomial.C (1 / 10 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (1 / 50 : ℚ) * Polynomial.X
  have heq : ∀ m : ℤ, fibNormalForm P₀ P₁ m = seqA129707 m := by
    intro m
    simp only [fibNormalForm_apply, seqA129707_apply, P₀, P₁, eval_sub, eval_add,
      eval_mul, eval_pow, eval_C, eval_X]
    ring
  rw [← heq n]
  have hdeg : max P₀.natDegree P₁.natDegree ≤ 2 := by
    refine max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
      ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_))
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  refine isIntSeq_of_fibShift_iterate_eq_zero 3 (fibNormalForm P₀ P₁)
    (intFibShift_iterate_fibNormalForm 2 P₀ P₁ hdeg) (fun i ↦ ?_) n
  rw [heq, seqA129707_apply]
  have hf3 : Int.fib 3 = 2 := by decide
  have hf4 : Int.fib 4 = 3 := by decide
  have hf5 : Int.fib 5 = 5 := by decide
  fin_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num [hf3]⟩
  · exact ⟨12, by norm_num [hf4, hf3]⟩
  · exact ⟨31, by norm_num [hf5, hf4]⟩

private theorem fib_sub_rat_of_val (n : ℤ) (j : ℕ) (k : ℤ) (hk : (j : ℤ) = k) (a b : ℤ)
    (ha : Int.fib (k - 1) = a) (hb : Int.fib k = b) :
    (Int.fib (n - k) : ℚ) =
      ((-1 : ℚ) ^ j * a) * Int.fib n + ((-1 : ℚ) ^ (j + 1) * b) * Int.fib (n - 1) := by
  have h := fib_sub_natCast_cast (R := ℚ) n j
  rw [hk, ha, hb] at h
  exact h

/-- Shifted normal-form identity for OEIS A129707:
`seqA129707 (n - 3) = ((4 * n - 4 : ℚ) / 50) * Int.fib n +
((5 * n ^ 2 - 37 * n + 50 : ℚ) / 50) * Int.fib (n - 1)`. -/
theorem seqA129707_sub_three (n : ℤ) :
    seqA129707 (n - 3) =
      ((4 * n - 4 : ℚ) / 50) * Int.fib n +
        ((5 * n ^ 2 - 37 * n + 50 : ℚ) / 50) * Int.fib (n - 1) := by
  have hf3_val : Int.fib 3 = 2 := by decide
  have hf4_val : Int.fib 4 = 3 := by decide
  have hf3 : (Int.fib (n - 3) : ℚ) = -(Int.fib n : ℚ) + 2 * Int.fib (n - 1) := by
    rw [fib_sub_rat_of_val n 3 3 rfl 1 2 Int.fib_two hf3_val]
    norm_num
  have hf4 : (Int.fib (n - 4) : ℚ) = 2 * Int.fib n - 3 * Int.fib (n - 1) := by
    rw [fib_sub_rat_of_val n 4 4 rfl 2 3 hf3_val hf4_val]
    norm_num
    ring
  have hsub4 : (n - 3 : ℤ) - 1 = n - 4 := by ring
  simp only [seqA129707_apply, hsub4]
  push_cast
  rw [hf3, hf4]
  ring

/-- Counterexample at `n = 3` showing that the printed formula in Section 1 of the source paper
(with swapped polynomial coefficients on `Int.fib n` and `Int.fib (n - 1)`) does not equal
`seqA129707 (n - 3)`. -/
theorem not_printed_oeis2 :
    ¬ ∀ n : ℤ, seqA129707 (n - 3) =
      ((5 * n ^ 2 - 37 * n + 50 : ℚ) / 50) * Int.fib n +
        ((4 * n - 4 : ℚ) / 50) * Int.fib (n - 1) := by
  intro h
  have h3 := h 3
  rw [seqA129707_sub_three 3] at h3
  have hf3 : Int.fib 3 = 2 := by decide
  norm_num [hf3] at h3

end Papers.arxiv_2403_15053
