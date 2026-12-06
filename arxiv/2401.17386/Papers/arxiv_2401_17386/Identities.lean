module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Gawron, Maciej Ulas, "Signs behaviour
   of sums of weighted numbers of compositions", arXiv:2401.17386v1,
   https://arxiv.org/abs/2401.17386v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PaperLib.Algebra.CharP.Derivation
public import Papers.arxiv_2401_17386.Defs

import PaperLib.Combinatorics.Analytic.CompositionalEgf
import Papers.arxiv_2401_17386.EulerOperator
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Functional Identities and Recurrences for Restricted Composition Polynomials

This module establishes the Euler-operator representation of the alternating weighted moment sums
$S_{A,k}(n)$, the structural recurrences and functional identities for the $A$-composition
polynomials $f_{A,n}(t)$ (`compPoly`), the two recurrences for $\delta(f_{A,n})(t)$ and
$S_{A,k+1}(n)$, the concrete rational ratio witness for $A = \{1, 2, 3\}$, the disjoint-union
functional equation for $C_A(t, x)^{-1}$, and the counterexample and repaired forms of the
sign-preservation implication from Section 2.

## Main declarations

- `Combinatorics.altMomentSum_eq_eval_neg_one_iterate_eulerDerivation`:
  `S_{A,k}(n) = δ^[k](f_{A,n})(t)|_{t=-1}` over any commutative ring `R`.
- `Combinatorics.oddPart`, `Combinatorics.evenPart` (with `_def`, `mem_*_iff`, and partition API):
  the odd and even parts $O_A$ and $E_A$ of `A : Set ℕ`.
- `Combinatorics.compPoly_eq_X_mul_sum_cutSet`, `Combinatorics.compPoly_eval_eq_mul_sum_cutSet`,
  `Combinatorics.sum_cutSet_mul_eulerDerivation_compPoly_eq`,
  `Combinatorics.sum_cutSet_mul_eval_eulerDerivation_compPoly_eq`,
  `Combinatorics.compPoly_add_comp_neg_X`, `Combinatorics.compPoly_eval_add_eval_neg`,
  `Combinatorics.sum_compPoly_oddPart_mul_add_eq`,
  `Combinatorics.invOf_two_mul_sum_compPoly_oddPart_mul_add_eq`,
  `Combinatorics.invOf_two_mul_sum_eval_compPoly_oddPart_mul_add_eq`,
  `Combinatorics.compPoly_comp_neg_X_of_evenPart_eq_empty`,
  `Combinatorics.compPoly_eval_neg_of_evenPart_eq_empty`: all four parts of the general
  identity theorem for `compPoly` and its odd-set corollary.
- `Combinatorics.charRatioSeries` (with `_def`),
  `Combinatorics.X_mul_derivative_charSeries_mul_charRatioSeries`,
  `Combinatorics.eulerDerivation_compPoly_eq_sum_charRatio`,
  `Combinatorics.eulerDerivation_compPoly_eq_sum`: the characteristic ratio series
  $f_A(x) / (x f_A'(x))$ and both recurrences for `Polynomial.eulerDerivation R (compPoly R A n)`.
- `Combinatorics.altMomentSum_succ_eq_sum_charRatio`,
  `Combinatorics.altMomentSum_succ_eq_sum_choose`: the two recurrences for
  `altMomentSum A (k + 1) n`.
- `Combinatorics.erratum2_prodrec_single_n_counterexample`,
  `Combinatorics.nonneg_altSign_of_forall_le_zero`,
  `Combinatorics.nonneg_altSign_of_forall_zero`: counterexample to the single-`n` reading of
  the sign-preservation corollary and sharp repaired inductions.
- `Combinatorics.charRatioSeries_one_two_three`, `Combinatorics.charSeries_union_of_disjoint`,
  `Combinatorics.inverse_compBivarSeries`,
  `Combinatorics.inv_compBivarSeries_add_sub_union_of_disjoint`: the `A = {1, 2, 3}` ratio formula
  and the disjoint-union functional identity for $C_A(t, x)^{-1}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2401.17386`),
Section 2 (lines 156–298) and Section 4 (lines 528–536):

- Line 156: `Combinatorics.altMomentSum_eq_eval_neg_one_iterate_eulerDerivation`.
- Theorem 2.2 (lines 168–190): `Combinatorics.oddPart`, `Combinatorics.evenPart`,
  `Combinatorics.compPoly_eq_X_mul_sum_cutSet`,
  `Combinatorics.sum_cutSet_mul_eulerDerivation_compPoly_eq`,
  `Combinatorics.compPoly_add_comp_neg_X`, `Combinatorics.sum_compPoly_oddPart_mul_add_eq`,
  `Combinatorics.invOf_two_mul_sum_compPoly_oddPart_mul_add_eq`,
  `Combinatorics.compPoly_comp_neg_X_of_evenPart_eq_empty`.
- Theorem 2.3 (lines 234–264): `Combinatorics.charRatioSeries`,
  `Combinatorics.X_mul_derivative_charSeries_mul_charRatioSeries`,
  `Combinatorics.eulerDerivation_compPoly_eq_sum_charRatio`,
  `Combinatorics.eulerDerivation_compPoly_eq_sum`.
- Corollary 2.4 (lines 268–289): `Combinatorics.altMomentSum_succ_eq_sum_charRatio`,
  `Combinatorics.altMomentSum_succ_eq_sum_choose`,
  `Combinatorics.erratum2_prodrec_single_n_counterexample`,
  `Combinatorics.nonneg_altSign_of_forall_le_zero`,
  `Combinatorics.nonneg_altSign_of_forall_zero`.
- Line 294: `Combinatorics.charRatioSeries_one_two_three`.
- Line 534: `Combinatorics.charSeries_union_of_disjoint`,
  `Combinatorics.inverse_compBivarSeries`,
  `Combinatorics.inv_compBivarSeries_add_sub_union_of_disjoint`.
-/

public section

open scoped Finset Polynomial PowerSeries

namespace Papers.arxiv_2401_17386.Combinatorics

/-! ### Euler-operator representation of alternating moment sums -/

section EulerOperatorFormula

/-- Expresses `altMomentSum A k n` coerced to any commutative ring `R` as evaluating the `k`-th
iterate of `Polynomial.eulerDerivation R` on `compPoly R A n` at `-1`. -/
theorem altMomentSum_eq_eval_neg_one_iterate_eulerDerivation {R : Type*} [CommRing R]
    (A : Set ℕ) (k n : ℕ) :
    (altMomentSum A k n : R) = ((Polynomial.eulerDerivation R)^[k] (compPoly R A n)).eval (-1) := by
  have hcomp : compPoly R A n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (compLengthCount A i n : R) * Polynomial.X ^ i := by
    rw [compPoly_def]
    exact Finset.sum_congr rfl fun i _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
  rw [hcomp, iterate_eulerDerivation_sum_range, Polynomial.eval_finsetSum,
    altMomentSum_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

end EulerOperatorFormula

/-! ### Odd/even set partition and Theorem 2.2 identities -/

section OddEvenParts

/-- The subset of odd elements of `A : Set ℕ`. -/
@[expose] def oddPart (A : Set ℕ) : Set ℕ := {a ∈ A | a % 2 = 1}

/-- Definitional unfolding of `Combinatorics.oddPart`. -/
theorem oddPart_def (A : Set ℕ) : oddPart A = {a ∈ A | a % 2 = 1} := rfl

/-- Membership characterization for `oddPart A`. -/
@[simp, grind =]
theorem mem_oddPart_iff {A : Set ℕ} {a : ℕ} : a ∈ oddPart A ↔ a ∈ A ∧ a % 2 = 1 := Iff.rfl

/-- The subset of even elements of `A : Set ℕ`. -/
@[expose] def evenPart (A : Set ℕ) : Set ℕ := {a ∈ A | a % 2 = 0}

/-- Definitional unfolding of `Combinatorics.evenPart`. -/
theorem evenPart_def (A : Set ℕ) : evenPart A = {a ∈ A | a % 2 = 0} := rfl

/-- Membership characterization for `evenPart A`. -/
@[simp, grind =]
theorem mem_evenPart_iff {A : Set ℕ} {a : ℕ} : a ∈ evenPart A ↔ a ∈ A ∧ a % 2 = 0 := Iff.rfl

/-- Every element of `oddPart A` belongs to `A`. -/
theorem oddPart_subset (A : Set ℕ) : oddPart A ⊆ A := fun _ ha ↦ (mem_oddPart_iff.mp ha).1

/-- Every element of `evenPart A` belongs to `A`. -/
theorem evenPart_subset (A : Set ℕ) : evenPart A ⊆ A := fun _ ha ↦ (mem_evenPart_iff.mp ha).1

/-- `A` decomposes as the union of `oddPart A` and `evenPart A`. -/
theorem oddPart_union_evenPart (A : Set ℕ) : oddPart A ∪ evenPart A = A := by
  ext a
  simp only [Set.mem_union, mem_oddPart_iff, mem_evenPart_iff]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro ha
    rcases Nat.mod_two_eq_zero_or_one a with hmod | hmod
    · exact Or.inr ⟨ha, hmod⟩
    · exact Or.inl ⟨ha, hmod⟩

/-- `oddPart A` and `evenPart A` are disjoint. -/
theorem disjoint_oddPart_evenPart (A : Set ℕ) : Disjoint (oddPart A) (evenPart A) := by
  refine Set.disjoint_left.mpr fun a haO haE ↦ ?_
  rw [mem_oddPart_iff] at haO
  rw [mem_evenPart_iff] at haE
  omega

/-- If `evenPart A = ∅`, then `oddPart A = A`. -/
theorem oddPart_eq_self_of_evenPart_eq_empty {A : Set ℕ} (hE : evenPart A = ∅) :
    oddPart A = A := by
  conv_rhs => rw [← oddPart_union_evenPart A, hE, Set.union_empty]

@[simp]
theorem oddPart_empty : oddPart ∅ = ∅ := by
  ext a
  simp

@[simp]
theorem evenPart_empty : evenPart ∅ = ∅ := by
  ext a
  simp

end OddEvenParts

section GeneralIdentities

/-- Recurrence for `compPoly R A n` for `1 ≤ n`:
`f_{A,n}(t) = t * ∑ a ∈ A(n), f_{A, n - a}(t)`. -/
theorem compPoly_eq_X_mul_sum_cutSet (R : Type*) [Semiring R] (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    compPoly R A n = Polynomial.X * ∑ a ∈ cutSet A n, compPoly R A (n - a) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_compPoly, compLengthCount_zero_left, ite_eq_right (by omega), Nat.cast_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  | succ j =>
    rw [coeff_compPoly, compLengthCount_succ_eq_sum A j hn, Nat.cast_sum,
      Polynomial.coeff_X_mul, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (coeff_compPoly A (n - a) j).symm

/-- Evaluated recurrence for `(compPoly R A n).eval t` for `1 ≤ n` over a commutative semiring. -/
theorem compPoly_eval_eq_mul_sum_cutSet (R : Type*) [CommSemiring R] (A : Set ℕ) {n : ℕ}
    (hn : 1 ≤ n) (t : R) :
    (compPoly R A n).eval t = t * ∑ a ∈ cutSet A n, (compPoly R A (n - a)).eval t := by
  have h := congrArg (Polynomial.eval t) (compPoly_eq_X_mul_sum_cutSet R A hn)
  simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum] using h

private lemma polyDeriv_charSeries_eq_zero (R : Type*) [CommRing R] (A : Set ℕ) :
    PowerSeries.polyDeriv (charSeries R[X] A) = 0 := by
  classical
  ext n
  rw [PowerSeries.coeff_polyDeriv, coeff_charSeries, map_zero]
  split_ifs <;> simp

private lemma one_sub_C_X_mul_polyDeriv_compBivarSeries (R : Type*) [CommRing R] (A : Set ℕ) :
    (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
        PowerSeries.polyDeriv (compBivarSeries R A) =
      charSeries R[X] A * compBivarSeries R A := by
  have h := congrArg PowerSeries.polyDeriv (one_sub_C_X_mul_compBivarSeries R A)
  rw [Derivation.map_one_eq_zero, PowerSeries.polyDeriv_mul, map_sub,
    Derivation.map_one_eq_zero, zero_sub, PowerSeries.polyDeriv_C_mul, Polynomial.derivative_X,
    map_one, one_mul, polyDeriv_charSeries_eq_zero, mul_zero, add_zero, neg_mul] at h
  exact eq_of_sub_eq_zero (by linear_combination h)

private lemma derivative_mul_eq {S : Type*} [CommSemiring S] (f g : S⟦X⟧) :
    d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]

private lemma derivative_C_eq {S : Type*} [CommSemiring S] (s : S) :
    d⁄dX (PowerSeries.C s) = 0 := PowerSeries.derivative_C

private lemma one_sub_C_X_mul_derivative_compBivarSeries (R : Type*) [CommRing R] (A : Set ℕ) :
    (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) * d⁄dX (compBivarSeries R A) =
      PowerSeries.C Polynomial.X * d⁄dX (charSeries R[X] A) * compBivarSeries R A := by
  have h := congrArg (PowerSeries.derivative (R := R[X])) (one_sub_C_X_mul_compBivarSeries R A)
  rw [PowerSeries.derivative_one, derivative_mul_eq, map_sub, PowerSeries.derivative_one, zero_sub,
    derivative_mul_eq, derivative_C_eq, mul_zero, add_zero] at h
  exact eq_of_sub_eq_zero (by linear_combination h)

private lemma X_mul_derivative_charSeries_mul_C_X_mul_polyDeriv (R : Type*) [CommRing R]
    (A : Set ℕ) :
    (PowerSeries.X * d⁄dX (charSeries R[X] A)) *
        (PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A)) =
      charSeries R[X] A * (PowerSeries.X * d⁄dX (compBivarSeries R A)) := by
  have h1 := one_sub_C_X_mul_polyDeriv_compBivarSeries R A
  have h2 := one_sub_C_X_mul_derivative_compBivarSeries R A
  have hU_eq :
      (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
          ((PowerSeries.X * d⁄dX (charSeries R[X] A)) *
            (PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A))) =
        (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
          (charSeries R[X] A * (PowerSeries.X * d⁄dX (compBivarSeries R A))) := by
    calc
      (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
          ((PowerSeries.X * d⁄dX (charSeries R[X] A)) *
            (PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A)))
        = (PowerSeries.X * d⁄dX (charSeries R[X] A) * PowerSeries.C Polynomial.X) *
            ((1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
              PowerSeries.polyDeriv (compBivarSeries R A)) := by ring
      _ = (PowerSeries.X * d⁄dX (charSeries R[X] A) * PowerSeries.C Polynomial.X) *
            (charSeries R[X] A * compBivarSeries R A) := by rw [h1]
      _ = (PowerSeries.X * charSeries R[X] A) *
            (PowerSeries.C Polynomial.X * d⁄dX (charSeries R[X] A) * compBivarSeries R A) := by
          ring
      _ = (PowerSeries.X * charSeries R[X] A) *
            ((1 - PowerSeries.C Polynomial.X * charSeries R[X] A) * d⁄dX (compBivarSeries R A)) :=
          by rw [h2]
      _ = (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
            (charSeries R[X] A * (PowerSeries.X * d⁄dX (compBivarSeries R A))) := by ring
  have hmul := congrArg (compBivarSeries R A * ·) hU_eq
  simpa only [← mul_assoc, compBivarSeries_mul_one_sub_C_X R A, one_mul] using hmul

private lemma coeff_C_X_mul_polyDeriv_compBivarSeries (R : Type*) [CommRing R] (A : Set ℕ)
    (k : ℕ) :
    PowerSeries.coeff k
        (PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A)) =
      Polynomial.eulerDerivation R (compPoly R A k) := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_polyDeriv, coeff_compBivarSeries,
    Polynomial.eulerDerivation_apply]

private lemma coeff_X_mul_derivative_charSeries (S : Type*) [CommRing S] (A : Set ℕ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * d⁄dX (charSeries S A)) =
      by classical exact if 1 ≤ k ∧ k ∈ A then (k : S) else 0 := by
  classical
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_charSeries]
    split_ifs <;> simp

private lemma coeff_X_mul_derivative_compBivarSeries (R : Type*) [CommRing R] (A : Set ℕ)
    (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * d⁄dX (compBivarSeries R A)) =
      (k : R[X]) * compPoly R A k := by
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_compBivarSeries,
      mul_comm, Nat.cast_succ]

private lemma cutSet_eq_filter_range (A : Set ℕ) (n : ℕ) :
    cutSet A n = by classical exact (Finset.range (n + 1)).filter (fun k ↦ 1 ≤ k ∧ k ∈ A) := by
  classical
  ext a
  simp only [mem_cutSet_iff, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, hle, ha⟩
    exact ⟨Nat.lt_succ_of_le hle, h1, ha⟩
  · rintro ⟨hlt, h1, ha⟩
    exact ⟨h1, Nat.le_of_lt_succ hlt, ha⟩

private lemma coeff_mul_eq_sum_range {S : Type*} [Semiring S] (f g : S⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma coeff_mul_eq_sum_range_swap {S : Type*} [Semiring S] (f g : S⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff (n - i) f * PowerSeries.coeff i g := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
    (f := fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g)]
  simpa only [Prod.fst_swap, Prod.snd_swap] using
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff j f * PowerSeries.coeff i g) n

/-- Differential recurrence on `cutSet A n`:
`∑ a ∈ A(n), a * δ(f_{A, n - a}) = ∑ a ∈ A(n), (n - a) * f_{A, n - a}`. -/
theorem sum_cutSet_mul_eulerDerivation_compPoly_eq (R : Type*) [CommRing R] (A : Set ℕ)
    (n : ℕ) :
    ∑ a ∈ cutSet A n, (a : R[X]) * Polynomial.eulerDerivation R (compPoly R A (n - a)) =
      ∑ a ∈ cutSet A n, ((n - a : ℕ) : R[X]) * compPoly R A (n - a) := by
  classical
  have hcoeff := congrArg (PowerSeries.coeff n)
    (X_mul_derivative_charSeries_mul_C_X_mul_polyDeriv R A)
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range] at hcoeff
  have hL :
      (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.X * d⁄dX (charSeries R[X] A)) *
            PowerSeries.coeff (n - k)
              (PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A))) =
        ∑ a ∈ cutSet A n, (a : R[X]) * Polynomial.eulerDerivation R (compPoly R A (n - a)) := by
    rw [cutSet_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_X_mul_derivative_charSeries, coeff_C_X_mul_polyDeriv_compBivarSeries]
    split_ifs <;> simp
  have hR :
      (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (charSeries R[X] A) *
            PowerSeries.coeff (n - k) (PowerSeries.X * d⁄dX (compBivarSeries R A))) =
        ∑ a ∈ cutSet A n, ((n - a : ℕ) : R[X]) * compPoly R A (n - a) := by
    rw [cutSet_eq_filter_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_charSeries, coeff_X_mul_derivative_compBivarSeries]
    split_ifs <;> simp
  rw [hL, hR] at hcoeff
  exact hcoeff

/-- Evaluated form of `sum_cutSet_mul_eulerDerivation_compPoly_eq` at `t : R`. -/
theorem sum_cutSet_mul_eval_eulerDerivation_compPoly_eq (R : Type*) [CommRing R] (A : Set ℕ)
    (n : ℕ) (t : R) :
    ∑ a ∈ cutSet A n, (a : R) * (Polynomial.eulerDerivation R (compPoly R A (n - a))).eval t =
      ∑ a ∈ cutSet A n, ((n - a : ℕ) : R) * (compPoly R A (n - a)).eval t := by
  have h := congrArg (Polynomial.eval t) (sum_cutSet_mul_eulerDerivation_compPoly_eq R A n)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_natCast] using h

private noncomputable def compNegXHom (R : Type*) [Ring R] : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom' Polynomial.C (-Polynomial.X)
    fun _ ↦ Commute.symm (Polynomial.commute_X _).neg_left

private lemma compNegXHom_apply {R : Type*} [Ring R] (p : R[X]) :
    compNegXHom R p = p.comp (-Polynomial.X) := rfl

private lemma one_add_C_X_mul_map_compNegXHom (R : Type*) [Ring R] (A : Set ℕ) :
    (1 + PowerSeries.C Polynomial.X * charSeries R[X] A) *
        PowerSeries.map (compNegXHom R) (compBivarSeries R A) = 1 := by
  have h := congrArg (PowerSeries.map (compNegXHom R)) (one_sub_C_X_mul_compBivarSeries R A)
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.map_C, map_charSeries,
    compNegXHom_apply, Polynomial.X_comp, map_neg, neg_mul, sub_neg_eq_add] at h
  exact h

private lemma map_compNegXHom_mul_one_add_C_X (R : Type*) [Ring R] (A : Set ℕ) :
    PowerSeries.map (compNegXHom R) (compBivarSeries R A) *
        (1 + PowerSeries.C Polynomial.X * charSeries R[X] A) = 1 := by
  have h := congrArg (PowerSeries.map (compNegXHom R)) (compBivarSeries_mul_one_sub_C_X R A)
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.map_C, map_charSeries,
    compNegXHom_apply, Polynomial.X_comp, map_neg, neg_mul, sub_neg_eq_add] at h
  exact h

/-- Polynomial parity-convolution identity:
`f_{A,n}(t) + f_{A,n}(-t) = 2 * ∑ i ∈ range (n + 1), f_{A,i}(-t) * f_{A, n - i}(t)`. -/
theorem compPoly_add_comp_neg_X (R : Type*) [Ring R] (A : Set ℕ) (n : ℕ) :
    compPoly R A n + (compPoly R A n).comp (-Polynomial.X) =
      2 * ∑ i ∈ Finset.range (n + 1),
        (compPoly R A i).comp (-Polynomial.X) * compPoly R A (n - i) := by
  let Cp : R[X]⟦X⟧ := compBivarSeries R A
  let Cm : R[X]⟦X⟧ := PowerSeries.map (compNegXHom R) (compBivarSeries R A)
  let u : R[X]⟦X⟧ := PowerSeries.C Polynomial.X * charSeries R[X] A
  have h1 : (1 - u) * Cp = 1 := one_sub_C_X_mul_compBivarSeries R A
  have h2 : Cm * (1 + u) = 1 := map_compNegXHom_mul_one_add_C_X R A
  have hseries : Cp + Cm = 2 * (Cm * Cp) := by
    calc
      Cp + Cm = 1 * Cp + Cm * 1 := by rw [one_mul, mul_one]
      _ = (Cm * (1 + u)) * Cp + Cm * ((1 - u) * Cp) := by rw [h2, h1]
      _ = Cm * ((1 + u) + (1 - u)) * Cp := by
          simp only [mul_assoc, mul_add, add_mul]
      _ = Cm * (1 + 1 : R[X]⟦X⟧) * Cp := by rw [add_add_sub_cancel]
      _ = Cm * Cp + Cm * Cp := by rw [mul_add, mul_one, add_mul]
      _ = 2 * (Cm * Cp) := (two_mul _).symm
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [map_add, coeff_compBivarSeries, PowerSeries.coeff_map, compNegXHom_apply,
    show (2 : R[X]⟦X⟧) * (Cm * Cp) = PowerSeries.C (2 : R[X]) * (Cm * Cp) by
      rw [map_ofNat],
    PowerSeries.coeff_C_mul, coeff_mul_eq_sum_range] at hcoeff
  dsimp only [Cm, Cp] at hcoeff
  simp only [PowerSeries.coeff_map, compNegXHom_apply, coeff_compBivarSeries] at hcoeff
  exact hcoeff

/-- Evaluated form of `compPoly_add_comp_neg_X` at `t : R` over a commutative ring. -/
theorem compPoly_eval_add_eval_neg (R : Type*) [CommRing R] (A : Set ℕ) (n : ℕ) (t : R) :
    (compPoly R A n).eval t + (compPoly R A n).eval (-t) =
      2 * ∑ i ∈ Finset.range (n + 1),
        (compPoly R A i).eval (-t) * (compPoly R A (n - i)).eval t := by
  have h := congrArg (Polynomial.eval t) (compPoly_add_comp_neg_X R A n)
  simpa only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_finsetSum] using h

private lemma rescale_C {S : Type*} [CommSemiring S] (a r : S) :
    PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale]

private lemma rescale_neg_one_charSeries (S : Type*) [CommRing S] (A : Set ℕ) :
    PowerSeries.rescale (-1 : S) (charSeries S A) =
      -2 * charSeries S (oddPart A) + charSeries S A := by
  classical
  ext n
  rw [PowerSeries.coeff_rescale, map_add,
    show (-2 : S⟦X⟧) * charSeries S (oddPart A) = PowerSeries.C (-2 : S) * charSeries S (oddPart A)
      by rw [map_neg, map_ofNat],
    PowerSeries.coeff_C_mul]
  simp only [coeff_charSeries]
  by_cases hn : 1 ≤ n ∧ n ∈ A
  · rw [ite_eq_left hn, mul_one]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hev : Even n := Nat.even_iff.mpr hmod
      have hnotO : ¬ (1 ≤ n ∧ n ∈ oddPart A) := fun h ↦ by
        rw [mem_oddPart_iff] at h
        omega
      rw [hev.neg_one_pow, ite_eq_right hnotO, mul_zero, zero_add]
    · have hod : Odd n := Nat.odd_iff.mpr hmod
      have hO : 1 ≤ n ∧ n ∈ oddPart A := ⟨hn.1, mem_oddPart_iff.mpr ⟨hn.2, hmod⟩⟩
      rw [hod.neg_one_pow, ite_eq_left hO, mul_one]
      ring
  · have hnotO : ¬ (1 ≤ n ∧ n ∈ oddPart A) := fun h ↦
      hn ⟨h.1, oddPart_subset A h.2⟩
    rw [ite_eq_right hn, ite_eq_right hnotO, mul_zero, mul_zero, add_zero]

/-- Odd/even decomposition identity for `compPoly` over any commutative ring `R`:
`∑ i ∈ range (n + 1), f_{O_A, i}(-t) * (f_{A, n - i}(-t) + (-1)^{n - i} f_{A, n - i}(t)) =
2 * ∑ i ∈ range (n + 1), (-1)^i f_{A, i}(t) * f_{A, n - i}(-t)`. -/
theorem sum_compPoly_oddPart_mul_add_eq (R : Type*) [CommRing R] (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (compPoly R (oddPart A) i).comp (-Polynomial.X) *
          ((compPoly R A (n - i)).comp (-Polynomial.X) +
            (-1 : R[X]) ^ (n - i) * compPoly R A (n - i)) =
      2 * ∑ i ∈ Finset.range (n + 1),
        (-1 : R[X]) ^ i * compPoly R A i * (compPoly R A (n - i)).comp (-Polynomial.X) := by
  let Cm : R[X]⟦X⟧ := PowerSeries.map (compNegXHom R) (compBivarSeries R A)
  let Cr : R[X]⟦X⟧ := PowerSeries.rescale (-1 : R[X]) (compBivarSeries R A)
  let Co : R[X]⟦X⟧ := PowerSeries.map (compNegXHom R) (compBivarSeries R (oddPart A))
  let Um : R[X]⟦X⟧ := 1 + PowerSeries.C Polynomial.X * charSeries R[X] A
  let Vr : R[X]⟦X⟧ := 1 - PowerSeries.C Polynomial.X *
    PowerSeries.rescale (-1 : R[X]) (charSeries R[X] A)
  let Wo : R[X]⟦X⟧ := 1 + PowerSeries.C Polynomial.X * charSeries R[X] (oddPart A)
  have hCm : Um * Cm = 1 := one_add_C_X_mul_map_compNegXHom R A
  have hCo : Co * Wo = 1 := map_compNegXHom_mul_one_add_C_X R (oddPart A)
  have hVr : Vr * Cr = 1 := by
    have h := congrArg (PowerSeries.rescale (-1 : R[X])) (one_sub_C_X_mul_compBivarSeries R A)
    simpa only [map_mul, map_sub, map_one, rescale_C] using h
  have hsumU : Um + Vr = 2 * Wo := by
    dsimp only [Um, Vr, Wo]
    rw [rescale_neg_one_charSeries]
    ring
  have hseries : Co * (Cm + Cr) = 2 * (Cr * Cm) := by
    calc
      Co * (Cm + Cr) = Co * (1 * Cr + Cm * 1) := by rw [one_mul, mul_one, add_comm]
      _ = Co * ((Um * Cm) * Cr + Cm * (Vr * Cr)) := by rw [hCm, hVr]
      _ = Co * (Um + Vr) * (Cm * Cr) := by ring
      _ = (Co * Wo) * (2 * (Cr * Cm)) := by rw [hsumU]; ring
      _ = 2 * (Cr * Cm) := by rw [hCo, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [coeff_mul_eq_sum_range,
    show (2 : R[X]⟦X⟧) * (Cr * Cm) = PowerSeries.C (2 : R[X]) * (Cr * Cm) by rw [map_ofNat],
    PowerSeries.coeff_C_mul, coeff_mul_eq_sum_range] at hcoeff
  simpa only [Cm, Cr, Co, map_add, PowerSeries.coeff_map, compNegXHom_apply,
    PowerSeries.coeff_rescale, coeff_compBivarSeries] using hcoeff

/-- Divided-by-`2` odd/even decomposition identity for `compPoly` when `2` is invertible in `R`. -/
theorem invOf_two_mul_sum_compPoly_oddPart_mul_add_eq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (A : Set ℕ) (n : ℕ) :
    Polynomial.C (⅟(2 : R)) *
        ∑ i ∈ Finset.range (n + 1),
          (compPoly R (oddPart A) i).comp (-Polynomial.X) *
            ((compPoly R A (n - i)).comp (-Polynomial.X) +
              (-1 : R[X]) ^ (n - i) * compPoly R A (n - i)) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : R[X]) ^ i * compPoly R A i * (compPoly R A (n - i)).comp (-Polynomial.X) := by
  have h := congrArg (Polynomial.C (⅟(2 : R)) * ·) (sum_compPoly_oddPart_mul_add_eq R A n)
  rw [h, ← mul_assoc, show (2 : R[X]) = Polynomial.C (2 : R) by rw [map_ofNat], ← map_mul,
    invOf_mul_self, map_one, one_mul]

/-- Evaluated form of `invOf_two_mul_sum_compPoly_oddPart_mul_add_eq` at `t : R`. -/
theorem invOf_two_mul_sum_eval_compPoly_oddPart_mul_add_eq (R : Type*) [CommRing R]
    [Invertible (2 : R)] (A : Set ℕ) (n : ℕ) (t : R) :
    ⅟(2 : R) *
        ∑ i ∈ Finset.range (n + 1),
          (compPoly R (oddPart A) i).eval (-t) *
            ((compPoly R A (n - i)).eval (-t) +
              (-1 : R) ^ (n - i) * (compPoly R A (n - i)).eval t) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ i * (compPoly R A i).eval t * (compPoly R A (n - i)).eval (-t) := by
  have h := congrArg (Polynomial.eval t) (invOf_two_mul_sum_compPoly_oddPart_mul_add_eq R A n)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one] using h

/-- If `A` contains no even elements (`evenPart A = ∅`), then `f_{A,n}(-t) = (-1)^n f_{A,n}(t)`
for every `n : ℕ`. -/
theorem compPoly_comp_neg_X_of_evenPart_eq_empty (R : Type*) [CommRing R] {A : Set ℕ}
    (hE : evenPart A = ∅) (n : ℕ) :
    (compPoly R A n).comp (-Polynomial.X) = (-1 : R[X]) ^ n * compPoly R A n := by
  have hodd : oddPart A = A := oddPart_eq_self_of_evenPart_eq_empty hE
  have hresc : PowerSeries.rescale (-1 : R[X]) (charSeries R[X] A) = -charSeries R[X] A := by
    rw [rescale_neg_one_charSeries, hodd]
    ring
  let Cm : R[X]⟦X⟧ := PowerSeries.map (compNegXHom R) (compBivarSeries R A)
  let Cr : R[X]⟦X⟧ := PowerSeries.rescale (-1 : R[X]) (compBivarSeries R A)
  have hCm : Cm * (1 + PowerSeries.C Polynomial.X * charSeries R[X] A) = 1 :=
    map_compNegXHom_mul_one_add_C_X R A
  have hCr : (1 + PowerSeries.C Polynomial.X * charSeries R[X] A) * Cr = 1 := by
    have h := congrArg (PowerSeries.rescale (-1 : R[X])) (one_sub_C_X_mul_compBivarSeries R A)
    rw [map_mul, map_sub, map_one, map_mul, rescale_C, hresc, mul_neg, sub_neg_eq_add] at h
    exact h
  have hseries : Cm = Cr := by
    calc
      Cm = Cm * ((1 + PowerSeries.C Polynomial.X * charSeries R[X] A) * Cr) := by
          rw [hCr, mul_one]
      _ = (Cm * (1 + PowerSeries.C Polynomial.X * charSeries R[X] A)) * Cr := by
          rw [mul_assoc]
      _ = Cr := by rw [hCm, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  simpa only [Cm, Cr, PowerSeries.coeff_map, compNegXHom_apply, PowerSeries.coeff_rescale,
    coeff_compBivarSeries] using hcoeff

/-- Evaluated form of `compPoly_comp_neg_X_of_evenPart_eq_empty` at `t : R`. -/
theorem compPoly_eval_neg_of_evenPart_eq_empty (R : Type*) [CommRing R] {A : Set ℕ}
    (hE : evenPart A = ∅) (n : ℕ) (t : R) :
    (compPoly R A n).eval (-t) = (-1 : R) ^ n * (compPoly R A n).eval t := by
  have h := congrArg (Polynomial.eval t) (compPoly_comp_neg_X_of_evenPart_eq_empty R hE n)
  simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one] using h

end GeneralIdentities

/-! ### Theorem 2.3: characteristic ratio series and Euler-derivation recurrences -/

section TwoRecurrences

/-- The formal power series `f_A(x) / (x * f'_A(x))`, formed after dividing both numerator and
denominator by the maximal common power of `X`. -/
@[expose] noncomputable def charRatioSeries (R : Type*) [CommRing R] (A : Set ℕ) : R⟦X⟧ :=
  PowerSeries.divXPowOrder (charSeries R A) *
    Ring.inverse (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A)))

/-- Definitional unfolding of `Combinatorics.charRatioSeries`. -/
theorem charRatioSeries_def (R : Type*) [CommRing R] (A : Set ℕ) :
    charRatioSeries R A =
      PowerSeries.divXPowOrder (charSeries R A) *
        Ring.inverse (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A))) :=
  rfl

/-- `charRatioSeries` vanishes on the empty set. -/
@[simp]
theorem charRatioSeries_empty (R : Type*) [CommRing R] : charRatioSeries R ∅ = 0 := by
  have h0 : charSeries R ∅ = 0 := by
    ext n
    simp
  rw [charRatioSeries_def, h0, PowerSeries.divXPowOrder_zero, zero_mul]

private lemma isUnit_natCast_of_one_le {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ}
    (hm : 1 ≤ m) : IsUnit (m : R) := by
  have hm_rat : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hunit : IsUnit (m : ℚ) := Ne.isUnit hm_rat
  simpa using hunit.map (algebraMap ℚ R)

private lemma charSeries_order_data {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) (hAne : A.Nonempty) :
    ∃ m : ℕ, 1 ≤ m ∧
      (charSeries R A).order.toNat = m ∧
      (PowerSeries.X * d⁄dX (charSeries R A)).order.toNat = m ∧
      IsUnit (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A))) := by
  classical
  rcases hAne with ⟨a₀, ha₀⟩
  have hex : ∃ a, 1 ≤ a ∧ a ∈ A := ⟨a₀, hA a₀ ha₀, ha₀⟩
  let m : ℕ := Nat.find hex
  have hm_spec : 1 ≤ m ∧ m ∈ A := Nat.find_spec hex
  have hm_min : ∀ i < m, ¬ (1 ≤ i ∧ i ∈ A) := fun i hi ↦ Nat.find_min hex hi
  have hm_unit : IsUnit (m : R) := isUnit_natCast_of_one_le hm_spec.1
  have hord_f : (charSeries R A).order = (m : ℕ∞) := by
    refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [coeff_charSeries, ite_eq_left hm_spec]
      exact one_ne_zero
    · rw [coeff_charSeries, ite_eq_right (hm_min i hi)]
  have hord_g : (PowerSeries.X * d⁄dX (charSeries R A)).order = (m : ℕ∞) := by
    refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [coeff_X_mul_derivative_charSeries, ite_eq_left hm_spec]
      exact hm_unit.ne_zero
    · rw [coeff_X_mul_derivative_charSeries, ite_eq_right (hm_min i hi)]
  have htoNat_f : (charSeries R A).order.toNat = m := by rw [hord_f, ENat.toNat_natCast]
  have htoNat_g : (PowerSeries.X * d⁄dX (charSeries R A)).order.toNat = m := by
    rw [hord_g, ENat.toNat_natCast]
  have hconst_unit :
      IsUnit (PowerSeries.constantCoeff
        (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A)))) := by
    rw [PowerSeries.constantCoeff_divXPowOrder, htoNat_g, coeff_X_mul_derivative_charSeries,
      ite_eq_left hm_spec]
    exact hm_unit
  exact ⟨m, hm_spec.1, htoNat_f, htoNat_g, PowerSeries.isUnit_iff_constantCoeff.mpr hconst_unit⟩

/-- Over any commutative `ℚ`-algebra `R`, for `A ⊆ ℕ₊` nonempty,
`(x * f'_A(x)) * charRatioSeries R A = f_A(x)`. -/
theorem X_mul_derivative_charSeries_mul_charRatioSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) (hAne : A.Nonempty) :
    (PowerSeries.X * d⁄dX (charSeries R A)) * charRatioSeries R A = charSeries R A := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact PowerSeries.ext fun _ ↦ Subsingleton.elim _ _
  · rcases charSeries_order_data (R := R) hA hAne with ⟨m, _, hord_f, hord_g, hu⟩
    calc
      (PowerSeries.X * d⁄dX (charSeries R A)) * charRatioSeries R A
        = (PowerSeries.X ^ (PowerSeries.X * d⁄dX (charSeries R A)).order.toNat *
              PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A))) *
            (PowerSeries.divXPowOrder (charSeries R A) *
              Ring.inverse (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A)))) :=
            by rw [charRatioSeries_def, PowerSeries.X_pow_order_mul_divXPowOrder]
      _ = PowerSeries.X ^ (charSeries R A).order.toNat *
            (PowerSeries.divXPowOrder (charSeries R A) *
              (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A)) *
                Ring.inverse
                  (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A))))) := by
            rw [hord_g, hord_f]; ring
      _ = PowerSeries.X ^ (charSeries R A).order.toNat *
            PowerSeries.divXPowOrder (charSeries R A) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = charSeries R A := PowerSeries.X_pow_order_mul_divXPowOrder

private lemma map_C_X_mul_derivative_charSeries (R : Type*) [CommRing R] (A : Set ℕ) :
    PowerSeries.map (Polynomial.C : R →+* R[X]) (PowerSeries.X * d⁄dX (charSeries R A)) =
      PowerSeries.X * d⁄dX (charSeries R[X] A) := by
  classical
  ext k
  rw [PowerSeries.coeff_map, coeff_X_mul_derivative_charSeries, coeff_X_mul_derivative_charSeries]
  split_ifs <;> simp

/-- First recurrence for `Polynomial.eulerDerivation R (compPoly R A n)`:
`δ(f_{A,n})(t) = ∑ i ∈ range (n + 1), i * q_A(n - i) * f_{A,i}(t)`. -/
theorem eulerDerivation_compPoly_eq_sum_charRatio (R : Type*) [CommRing R] [Algebra ℚ R]
    {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) (hAne : A.Nonempty) (n : ℕ) :
    Polynomial.eulerDerivation R (compPoly R A n) =
      ∑ i ∈ Finset.range (n + 1),
        (i : R[X]) * Polynomial.C (PowerSeries.coeff (n - i) (charRatioSeries R A)) *
          compPoly R A i := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rcases charSeries_order_data (R := R) hA hAne with ⟨m, _, _, hord_g, hu⟩
    let uC : R[X]⟦X⟧ :=
      PowerSeries.map Polynomial.C
        (PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A)))
    have huC : IsUnit uC := hu.map (PowerSeries.map Polynomial.C)
    have hg_fac :
        PowerSeries.X * d⁄dX (charSeries R[X] A) = PowerSeries.X ^ m * uC := by
      have hfac : PowerSeries.X * d⁄dX (charSeries R A) =
          PowerSeries.X ^ m * PowerSeries.divXPowOrder (PowerSeries.X * d⁄dX (charSeries R A)) := by
        rw [← hord_g]
        exact (PowerSeries.X_pow_order_mul_divXPowOrder).symm
      have hmap := congrArg (PowerSeries.map (Polynomial.C : R →+* R[X])) hfac
      rw [map_C_X_mul_derivative_charSeries, map_mul, map_pow, PowerSeries.map_X] at hmap
      exact hmap
    have hratio :
        (PowerSeries.X * d⁄dX (charSeries R[X] A)) *
            PowerSeries.map Polynomial.C (charRatioSeries R A) =
          charSeries R[X] A := by
      have h := congrArg (PowerSeries.map (Polynomial.C : R →+* R[X]))
        (X_mul_derivative_charSeries_mul_charRatioSeries R hA hAne)
      rw [map_mul, map_C_X_mul_derivative_charSeries, map_charSeries] at h
      exact h
    have hpde := X_mul_derivative_charSeries_mul_C_X_mul_polyDeriv R A
    nth_rw 2 [← hratio] at hpde
    rw [hg_fac] at hpde
    have hseries :
        PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A) =
          PowerSeries.map Polynomial.C (charRatioSeries R A) *
            (PowerSeries.X * d⁄dX (compBivarSeries R A)) :=
      huC.mul_left_cancel (PowerSeries.X_pow_mul_cancel (by simpa only [mul_assoc] using hpde))
    have hcoeff := congrArg (PowerSeries.coeff n) hseries
    rw [coeff_C_X_mul_polyDeriv_compBivarSeries, coeff_mul_eq_sum_range_swap] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_map, coeff_X_mul_derivative_compBivarSeries]
    ring

/-- Second recurrence for `Polynomial.eulerDerivation R (compPoly R A n)`:
`δ(f_{A,n})(t) = ∑ i ∈ range n, f_{A, n - i}(t) * f_{A, i}(t)`. -/
theorem eulerDerivation_compPoly_eq_sum (R : Type*) [CommRing R] (A : Set ℕ) (n : ℕ) :
    Polynomial.eulerDerivation R (compPoly R A n) =
      ∑ i ∈ Finset.range n, compPoly R A (n - i) * compPoly R A i := by
  have h1 := one_sub_C_X_mul_polyDeriv_compBivarSeries R A
  have hU := one_sub_C_X_mul_compBivarSeries R A
  have hCf :
      PowerSeries.C Polynomial.X * charSeries R[X] A * compBivarSeries R A =
        compBivarSeries R A - 1 := by
    rw [sub_mul, one_mul] at hU
    exact eq_sub_of_add_eq (by linear_combination -hU)
  have hseries :
      PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A) =
        compBivarSeries R A ^ 2 - compBivarSeries R A := by
    calc
      PowerSeries.C Polynomial.X * PowerSeries.polyDeriv (compBivarSeries R A)
        = (PowerSeries.C Polynomial.X * compBivarSeries R A) *
            ((1 - PowerSeries.C Polynomial.X * charSeries R[X] A) *
              PowerSeries.polyDeriv (compBivarSeries R A)) := by
            have hmul := congrArg (fun x ↦
                PowerSeries.C Polynomial.X * x * PowerSeries.polyDeriv (compBivarSeries R A))
              (compBivarSeries_mul_one_sub_C_X R A)
            simpa only [mul_one, mul_assoc] using hmul.symm
      _ = (PowerSeries.C Polynomial.X * charSeries R[X] A * compBivarSeries R A) *
            compBivarSeries R A := by rw [h1]; ring
      _ = (compBivarSeries R A - 1) * compBivarSeries R A := by rw [hCf]
      _ = compBivarSeries R A ^ 2 - compBivarSeries R A := by ring
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [coeff_C_X_mul_polyDeriv_compBivarSeries, map_sub, sq, coeff_mul_eq_sum_range_swap,
    Finset.sum_range_succ, Nat.sub_self] at hcoeff
  simp only [coeff_compBivarSeries, compPoly_zero, one_mul, add_sub_cancel_right] at hcoeff
  exact hcoeff

end TwoRecurrences

/-! ### Corollary 2.4 recurrences, counterexample, and repaired sign induction -/

section ProductRecurrences

private lemma iterate_eulerDerivation_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (Polynomial.eulerDerivation R)^[k] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (Polynomial.eulerDerivation R)^[k] (f i) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [← Function.iterate_succ_apply']

private lemma iterate_eulerDerivation_smul {R : Type*} [CommSemiring R] (c : R) (p : R[X])
    (k : ℕ) :
    (Polynomial.eulerDerivation R)^[k] (c • p) = c • (Polynomial.eulerDerivation R)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul,
      ← Function.iterate_succ_apply' (Polynomial.eulerDerivation R) k p]

/-- First recurrence for `altMomentSum A (k + 1) n` over any commutative `ℚ`-algebra `R` for
nonempty `A ⊆ ℕ₊`:
`S_{A, k + 1}(n) = ∑ i ∈ range (n + 1), i * q_A(n - i) * S_{A, k}(i)`. -/
theorem altMomentSum_succ_eq_sum_charRatio {R : Type*} [CommRing R] [Algebra ℚ R]
    {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) (hAne : A.Nonempty) (k n : ℕ) :
    (altMomentSum A (k + 1) n : R) =
      ∑ i ∈ Finset.range (n + 1),
        (i : R) * PowerSeries.coeff (n - i) (charRatioSeries R A) * (altMomentSum A k i : R) := by
  have h := congrArg (fun p : R[X] ↦ ((Polynomial.eulerDerivation R)^[k] p).eval (-1))
    (eulerDerivation_compPoly_eq_sum_charRatio R hA hAne n)
  rw [← Function.iterate_succ_apply (Polynomial.eulerDerivation R) k (compPoly R A n),
    Nat.succ_eq_add_one, ← altMomentSum_eq_eval_neg_one_iterate_eulerDerivation] at h
  have hrhs :
      ((Polynomial.eulerDerivation R)^[k]
          (∑ i ∈ Finset.range (n + 1),
            (i : R[X]) * Polynomial.C (PowerSeries.coeff (n - i) (charRatioSeries R A)) *
              compPoly R A i)).eval (-1) =
        ∑ i ∈ Finset.range (n + 1),
          (i : R) * PowerSeries.coeff (n - i) (charRatioSeries R A) * (altMomentSum A k i : R) := by
    have hterm : ∀ i : ℕ,
        (i : R[X]) * Polynomial.C (PowerSeries.coeff (n - i) (charRatioSeries R A)) *
            compPoly R A i =
          ((i : R) * PowerSeries.coeff (n - i) (charRatioSeries R A)) • compPoly R A i :=
      fun i ↦ by
        rw [Polynomial.smul_eq_C_mul, map_mul, map_natCast]
    simp_rw [hterm, iterate_eulerDerivation_sum, iterate_eulerDerivation_smul,
      Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← altMomentSum_eq_eval_neg_one_iterate_eulerDerivation]
  exact h.trans hrhs

/-- Second (binomial-convolution) recurrence for `altMomentSum A (k + 1) n`:
`S_{A, k + 1}(n) = ∑ i ∈ range n, ∑ j ∈ range (k + 1),
k.choose j * S_{A, j}(n - i) * S_{A, k - j}(i)`. -/
theorem altMomentSum_succ_eq_sum_choose (A : Set ℕ) (k n : ℕ) :
    altMomentSum A (k + 1) n =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℤ) * altMomentSum A j (n - i) * altMomentSum A (k - j) i := by
  have h := congrArg (fun p : ℤ[X] ↦ ((Polynomial.eulerDerivation ℤ)^[k] p).eval (-1))
    (eulerDerivation_compPoly_eq_sum ℤ A n)
  rw [← Function.iterate_succ_apply (Polynomial.eulerDerivation ℤ) k (compPoly ℤ A n),
    Nat.succ_eq_add_one, ← altMomentSum_eq_eval_neg_one_iterate_eulerDerivation, Int.cast_id] at h
  rw [h, iterate_eulerDerivation_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_eulerDerivation_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_mul,
    ← altMomentSum_eq_eval_neg_one_iterate_eulerDerivation,
    ← altMomentSum_eq_eval_neg_one_iterate_eulerDerivation]
  simp only [Int.cast_id, mul_assoc]

/-- Counterexample showing that for a fixed `n`, `0 ≤ (-1 : ℤ)^n * altMomentSum A 0 n` does not
imply `0 ≤ (-1 : ℤ)^n * altMomentSum A k n`: for `A = {1, 2}` and `n = 5`, we have
`A ⊆ ℕ₊`, `A.Nonempty`, `(-1)^5 * S_{A,0}(5) = 0 ≥ 0`, and `(-1)^5 * S_{A,1}(5) = -2 < 0`. -/
theorem erratum2_prodrec_single_n_counterexample :
    let A : Set ℕ := {1, 2}
    (∀ a ∈ A, 1 ≤ a) ∧ A.Nonempty ∧
      0 ≤ (-1 : ℤ) ^ 5 * altMomentSum A 0 5 ∧
      ¬ (0 ≤ (-1 : ℤ) ^ 5 * altMomentSum A 1 5) := by
  intro A
  have hA : ∀ a ∈ A, 1 ≤ a := by
    intro a ha
    rcases ha with rfl | rfl <;> omega
  have hAne : A.Nonempty := ⟨1, by simp [A]⟩
  have hchar : 1 + charSeries ℤ A = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    ext m
    rcases m with _ | _ | _ | m <;>
      simp [A, coeff_charSeries, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  let S : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ altMomentSum A 0 m
  have hmul : (1 + PowerSeries.X + PowerSeries.X ^ 2) * S = 1 := by
    have h := one_sub_C_mul_charSeries_mul_map_compBivarSeries ℤ A (-1)
    rw [map_evalRingHom_neg_one_compBivarSeries] at h
    dsimp only [S]
    simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, hchar, Int.cast_id] using h
  have hrec_series : (1 - PowerSeries.X ^ 3) * S = 1 - PowerSeries.X := by
    have h := congrArg ((1 - PowerSeries.X) * ·) hmul
    rw [mul_one, ← mul_assoc] at h
    have hpoly : (1 - PowerSeries.X : ℤ⟦X⟧) * (1 + PowerSeries.X + PowerSeries.X ^ 2) =
        1 - PowerSeries.X ^ 3 := by ring
    rwa [hpoly] at h
  have hstep : ∀ m : ℕ,
      altMomentSum A 0 m - (if 3 ≤ m then altMomentSum A 0 (m - 3) else 0) =
        (if m = 0 then 1 else 0) - (if m = 1 then 1 else 0) := fun m ↦ by
    have hc := congrArg (PowerSeries.coeff m) hrec_series
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X] at hc
    simpa only [S, PowerSeries.coeff_mk] using hc
  have hS0 : altMomentSum A 0 0 = 1 := by simp
  have hS1 : altMomentSum A 0 1 = -1 := by simpa using hstep 1
  have hS2 : altMomentSum A 0 2 = 0 := by simpa using hstep 2
  have hS3 : altMomentSum A 0 3 = 1 := by
    have h := hstep 3
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, hS0, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff] at h
    omega
  have hS4 : altMomentSum A 0 4 = -1 := by
    have h := hstep 4
    simp only [show 3 ≤ 4 by omega, ↓reduceIte, show 4 - 3 = 1 by omega, hS1,
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h
    omega
  have hS5 : altMomentSum A 0 5 = 0 := by
    have h := hstep 5
    simp only [show 3 ≤ 5 by omega, ↓reduceIte, show 5 - 3 = 2 by omega, hS2,
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h
    omega
  have hS1_5 : altMomentSum A 1 5 = 2 := by
    rw [altMomentSum_succ_eq_sum_choose A 0 5]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, hS0, hS1, hS2, hS3, hS4,
      hS5]
    norm_num
  refine ⟨hA, hAne, ?_, ?_⟩
  · rw [hS5, mul_zero]
  · rw [hS1_5]
    norm_num

private lemma nonneg_altSign_of_forall_le_zero_aux {A : Set ℕ} {n : ℕ}
    (h0 : ∀ m ≤ n, 0 ≤ (-1 : ℤ) ^ m * altMomentSum A 0 m) :
    ∀ k, ∀ m ≤ n, 0 ≤ (-1 : ℤ) ^ m * altMomentSum A k m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    cases k with
    | zero => exact h0 m hm
    | succ k' =>
      rw [altMomentSum_succ_eq_sum_choose, Finset.mul_sum]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Finset.mul_sum]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - i) * (-1 : ℤ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hterm :
          (-1 : ℤ) ^ m *
              ((k'.choose j : ℤ) * altMomentSum A j (m - i) * altMomentSum A (k' - j) i) =
            (k'.choose j : ℤ) *
              ((-1 : ℤ) ^ (m - i) * altMomentSum A j (m - i)) *
              ((-1 : ℤ) ^ i * altMomentSum A (k' - j) i) := by
        rw [hpow]
        ring
      rw [hterm]
      refine mul_nonneg (mul_nonneg (Int.natCast_nonneg _) ?_) ?_
      · exact ih j (by omega) (m - i) (by omega)
      · exact ih (k' - j) (by omega) i (by omega)

/-- Repaired sign-preservation theorem (prefix form): if `0 ≤ (-1)^m * S_{A,0}(m)` for all
`m ≤ n`, then `0 ≤ (-1)^n * S_{A,k}(n)` for every `k : ℕ`. -/
theorem nonneg_altSign_of_forall_le_zero {A : Set ℕ} {n : ℕ}
    (h0 : ∀ m ≤ n, 0 ≤ (-1 : ℤ) ^ m * altMomentSum A 0 m) :
    ∀ k, 0 ≤ (-1 : ℤ) ^ n * altMomentSum A k n :=
  fun k ↦ nonneg_altSign_of_forall_le_zero_aux h0 k n le_rfl

/-- Repaired sign-preservation theorem (global form): if `0 ≤ (-1)^m * S_{A,0}(m)` for all
`m : ℕ`, then `0 ≤ (-1)^n * S_{A,k}(n)` for every `k : ℕ`. -/
theorem nonneg_altSign_of_forall_zero {A : Set ℕ}
    (h0 : ∀ m, 0 ≤ (-1 : ℤ) ^ m * altMomentSum A 0 m) (n : ℕ) :
    ∀ k, 0 ≤ (-1 : ℤ) ^ n * altMomentSum A k n :=
  nonneg_altSign_of_forall_le_zero fun m _ ↦ h0 m

end ProductRecurrences

/-! ### Remark 2.5 denominator formula and Section 4 disjoint-union identity -/

section RemarkAndSection4

private lemma divXPowOrder_X_mul {R : Type*} [CommRing R] {p : R⟦X⟧}
    (hp : PowerSeries.constantCoeff p ≠ 0) :
    PowerSeries.divXPowOrder (PowerSeries.X * p) = p := by
  have hord : (PowerSeries.X * p).order = 1 := by
    simpa only [pow_one, Nat.cast_one] using
      PowerSeries.order_X_pow_mul_of_constantCoeff_ne_zero hp 1
  ext n
  rw [PowerSeries.coeff_divXPowOrder, hord, ENat.toNat_one]
  simpa only [add_comm] using PowerSeries.coeff_succ_X_mul (φ := p) n

/-- Rational denominator formula for `A = {1, 2, 3}`:
`charRatioSeries R {1, 2, 3} = (1 + X + X^2) * Ring.inverse (1 + 2 * X + 3 * X^2)`. -/
theorem charRatioSeries_one_two_three (R : Type*) [CommRing R] :
    charRatioSeries R ({1, 2, 3} : Set ℕ) =
      (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        Ring.inverse (1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact PowerSeries.ext fun _ ↦ Subsingleton.elim _ _
  · have hchar :
        charSeries R ({1, 2, 3} : Set ℕ) =
          PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
      ext m
      rcases m with _ | _ | _ | _ | m <;>
        simp [coeff_charSeries, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    have hnum_const :
        PowerSeries.constantCoeff (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) ≠ 0 := by
      simp [one_ne_zero]
    have hderiv :
        PowerSeries.X * d⁄dX (charSeries R ({1, 2, 3} : Set ℕ)) =
          PowerSeries.X * (1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2) := by
      rw [hchar]
      have hsum :
          PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) =
            PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by ring
      rw [hsum, map_add, map_add, PowerSeries.derivative_X, PowerSeries.derivative_pow,
        PowerSeries.derivative_pow, PowerSeries.derivative_X]
      ring
    have hden_const :
        PowerSeries.constantCoeff (1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 : R⟦X⟧) ≠ 0 := by
      simp [one_ne_zero]
    rw [charRatioSeries_def, hderiv, hchar, divXPowOrder_X_mul hnum_const,
      divXPowOrder_X_mul hden_const]

/-- Additivity of `charSeries` on disjoint sets:
if `Disjoint A B`, then `f_{A ∪ B}(x) = f_A(x) + f_B(x)`. -/
theorem charSeries_union_of_disjoint (R : Type*) [Semiring R] {A B : Set ℕ}
    (hAB : Disjoint A B) :
    charSeries R (A ∪ B) = charSeries R A + charSeries R B := by
  classical
  ext n
  rw [map_add, coeff_charSeries, coeff_charSeries, coeff_charSeries]
  by_cases hn1 : 1 ≤ n
  · by_cases ha : n ∈ A
    · have hb : n ∉ B := Set.disjoint_left.mp hAB ha
      rw [ite_eq_left ⟨hn1, Set.mem_union_left B ha⟩, ite_eq_left ⟨hn1, ha⟩,
        ite_eq_right (fun h ↦ hb h.2), add_zero]
    · by_cases hb : n ∈ B
      · rw [ite_eq_left ⟨hn1, Set.mem_union_right A hb⟩, ite_eq_right (fun h ↦ ha h.2),
          ite_eq_left ⟨hn1, hb⟩, zero_add]
      · have hab : n ∉ A ∪ B := by simp [ha, hb]
        rw [ite_eq_right (fun h ↦ hab h.2), ite_eq_right (fun h ↦ ha h.2),
          ite_eq_right (fun h ↦ hb h.2), add_zero]
  · rw [ite_eq_right (fun h ↦ hn1 h.1), ite_eq_right (fun h ↦ hn1 h.1),
      ite_eq_right (fun h ↦ hn1 h.1), add_zero]

/-- Explicit multiplicative inverse of `compBivarSeries R A` in `R[X]⟦X⟧`:
`Ring.inverse (compBivarSeries R A) = 1 - PowerSeries.C Polynomial.X * charSeries R[X] A`. -/
theorem inverse_compBivarSeries (R : Type*) [Ring R] (A : Set ℕ) :
    Ring.inverse (compBivarSeries R A) = 1 - PowerSeries.C Polynomial.X * charSeries R[X] A := by
  let u : (R[X]⟦X⟧)ˣ :=
    ⟨compBivarSeries R A, 1 - PowerSeries.C Polynomial.X * charSeries R[X] A,
      compBivarSeries_mul_one_sub_C_X R A, one_sub_C_X_mul_compBivarSeries R A⟩
  exact Ring.inverse_unit u

/-- Disjoint-union functional identity for bivariate composition generating series: if
`Disjoint A B`, then `1 / C_A(t, x) + 1 / C_B(t, x) - 1 / C_{A ∪ B}(t, x) = 1`. -/
theorem inv_compBivarSeries_add_sub_union_of_disjoint (R : Type*) [Ring R] {A B : Set ℕ}
    (hAB : Disjoint A B) :
    Ring.inverse (compBivarSeries R A) + Ring.inverse (compBivarSeries R B) -
        Ring.inverse (compBivarSeries R (A ∪ B)) = 1 := by
  rw [inverse_compBivarSeries, inverse_compBivarSeries, inverse_compBivarSeries,
    charSeries_union_of_disjoint R[X] hAB, mul_add]
  abel

end RemarkAndSection4

end Papers.arxiv_2401_17386.Combinatorics
