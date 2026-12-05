module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Igor Kliakhandler, Alexander
   Kurganov, "On the Gelfand Problem and Viscosity Matrices for Two-Dimensional Hyperbolic
   Systems of Conservation Laws", arXiv:2405.04214 (v1), https://arxiv.org/abs/2405.04214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Characteristic Polynomial Minors and First-Order Eigenvalue Perturbation

This module formalizes under standard Lean axioms the characteristic polynomial principal-minor
expansion, first-order perturbed minor sums $r_{i,1}(A, C)$, the simple-eigenvalue perturbation
formula $\lambda_{\ell,1}$, explicit $2 \times 2$ and $3 \times 3$ perturbation formulas, local
holomorphic eigenvalue branches via the implicit function theorem, and the small-wavenumber
asymptotic expansion of the dispersion operator $\Omega(k) = -i k A - k^2 C$.

## Main declarations

* `Papers.«arxiv-2405.04214».principalMinorSum`: sum $r_i(A)$ of all $i \times i$ principal minors
  of an $N \times N$ matrix $A$, together with `principalMinorSum_zero`, `principalMinorSum_one`,
  `principalMinorSum_self`, `principalMinorSum_eq_zero_of_gt`, `charpoly_eq_sum_principalMinorSum`,
  and `eval_charpoly_eq_sum_principalMinorSum`.
* `Papers.«arxiv-2405.04214».minorEntry`: the $(i, j)$ minor $M_{ij}$ obtained by deleting row $i$
  and column $j$, together with `det_fin_two_eq`, `charpoly_fin_two_eq`,
  `charpoly_fin_two_explicit`, `eval_derivative_charpoly_fin_two`,
  `principalMinorSum_fin_three_two`, `sum_minorEntry_diag_fin_three`, `charpoly_fin_three_eq`, and
  `eval_derivative_charpoly_fin_three`.
* `Papers.«arxiv-2405.04214».firstOrderMinorSum`: first-order perturbed principal minor sum
  $r_{i,1}(A, C)$, with `hasDerivAt_principalMinorSum_zero`, `coeff_one_det_perturbed_submatrix`,
  `firstOrderMinorSum_eq_sum_updateRow`, `firstOrderMinorSumLinearMap`, `firstOrderMinorSum_self`,
  `firstOrderMinorSum_one`, and `firstOrderMinorSum_one_right_one`.
* `Papers.«arxiv-2405.04214».firstOrderEigenvalueShift`: simple-eigenvalue first-order perturbation
  coefficient $\lambda_{\ell,1}(A, C, \mu)$, with `eval_derivative_charpoly_ne_zero_of_separable`,
  `firstOrderEigenvalueShiftLinearMap`, `firstOrderEigenvalueShift_one_right`,
  `firstOrderEigenvalueShift_conj_units`, `firstOrderEigenvalueShift_conj`,
  `firstOrderEigenvalueShift_diagonal`, `firstOrderEigenvalueShift_fin_two`, `r21Fin3`,
  `firstOrderMinorSum_fin_three_two`, `firstOrderMinorSum_fin_three_three`, and
  `firstOrderEigenvalueShift_fin_three`.
* `Papers.«arxiv-2405.04214».firstOrder_charpoly_chain_rule`,
  `Papers.«arxiv-2405.04214».eigenvalue_curve_deriv_eq_firstOrderEigenvalueShift`,
  `Papers.«arxiv-2405.04214».exists_differentiable_eigenvalue_branch`,
  `Papers.«arxiv-2405.04214».dispersion_matrix_factorization`, and
  `Papers.«arxiv-2405.04214».exists_long_wavelength_dispersion_branch`: analytic perturbation
  chain rule, local differentiable eigenvalue branch existence, and small-$k$ long-wavelength
  asymptotic expansion of $\Omega(k) = -i k A - k^2 C$.

## Source correspondence

* Section 5 (`Chu_Kliakhandler_Kurganov_Final.tex`, lines 470--484): principal minor sums $r_i$,
  characteristic polynomial expansion $P_N(\lambda) = \sum_{i=0}^N (-1)^i r_i \lambda^{N-i}$, and
  explicit $N = 2, 3$ polynomials $P_2, P'_2, P_3, P'_3$ -> `principalMinorSum`, `minorEntry`,
  `charpoly_eq_sum_principalMinorSum`, `charpoly_fin_two_eq`, `charpoly_fin_three_eq`.
* Section 5, Equations `(5.1)`--`(5.2)` (`\label{5.1}`, `\label{5.2}`, lines 485--523): perturbed
  minor sums $r_{i,1}$, linear eigenvalue correction $\lambda_{\ell,1}$, and explicit $N = 2, 3$
  formulas -> `firstOrderMinorSum`, `firstOrderEigenvalueShift`, `firstOrder_charpoly_chain_rule`,
  `firstOrderEigenvalueShift_fin_two`, `r21Fin3`, `firstOrderEigenvalueShift_fin_three`.
* Section 5 (lines 531--532): small-$k$ long-wavelength expansion of $\Omega(k) = -i k A - k^2 C$
  -> `exists_differentiable_eigenvalue_branch`, `dispersion_matrix_factorization`,
  `exists_long_wavelength_dispersion_branch`.

## Formalization notes

* Section 5, lines 531--532 of `arXiv:2405.04214v1`: for $\Omega(k) = -i k A - k^2 C =
  (-i k)(A + (-i k) C)$, substituting $\delta = -i k$ into the eigenvalue expansion
  $\lambda_\ell(\delta) = \lambda_\ell + \lambda_{\ell,1} \delta + o(\delta)$ yields
  $\omega_\ell(k) = (-i k)\lambda_\ell(-i k) = -i \lambda_\ell k - \lambda_{\ell,1} k^2 + o(k^2)$
  (because $(-i k)^2 = -k^2$), with real part $-\lambda_{\ell,1} k^2 + o(k^2)$, rather than
  $-i \lambda_\ell k + \lambda_{\ell,1} k^2$. In particular, for $C = I$,
  `firstOrderEigenvalueShift_one_right` gives $\lambda_{\ell,1} = 1 > 0$ while
  $\omega_\ell(k) = -i \lambda_\ell k - k^2$ has real part $-k^2 < 0$ for $k \neq 0$.
-/

public section

noncomputable section

open scoped Polynomial Topology
open Asymptotics Filter Matrix Polynomial

namespace Papers.arxiv_2405_04214

/-! ### 1. Characteristic Polynomial and Principal Minor Sums -/

section PrincipalMinors

variable {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Sum of all `i × i` principal minors of an `N × N` matrix `A`. -/
def principalMinorSum (A : Matrix (Fin N) (Fin N) R) (i : ℕ) : R :=
  ∑ s ∈ Finset.univ.powersetCard i,
    (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det

/-- Unfolding identity for `principalMinorSum`. -/
theorem principalMinorSum_def (A : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    principalMinorSum A i =
      ∑ s ∈ Finset.univ.powersetCard i,
        (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det := by rfl

@[simp, grind =]
theorem principalMinorSum_zero (A : Matrix (Fin N) (Fin N) R) : principalMinorSum A 0 = 1 := by
  simp [principalMinorSum]

@[simp, grind =]
theorem principalMinorSum_one (A : Matrix (Fin N) (Fin N) R) : principalMinorSum A 1 = A.trace := by
  rw [principalMinorSum, ← Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Matrix.coeff_det_one_add_X_smul_one]

/-- The `N`-th principal minor sum of an `N × N` matrix `A` equals `A.det`. -/
theorem principalMinorSum_self (A : Matrix (Fin N) (Fin N) R) : principalMinorSum A N = A.det := by
  have hpow :
      (Finset.univ : Finset (Fin N)).powersetCard N = {(Finset.univ : Finset (Fin N))} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [principalMinorSum, hpow, Finset.sum_singleton]
  exact Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) A

/-- All `i × i` principal minor sums vanish when `N < i`. -/
theorem principalMinorSum_eq_zero_of_gt (A : Matrix (Fin N) (Fin N) R) {i : ℕ} (h : N < i) :
    principalMinorSum A i = 0 := by
  rw [principalMinorSum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

/-- Ring homomorphisms commute with `principalMinorSum`. -/
theorem principalMinorSum_map (f : R →+* S) (A : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    principalMinorSum (A.map f) i = f (principalMinorSum A i) := by
  rw [principalMinorSum, principalMinorSum, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦
    (RingHom.map_det f (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N))).symm

/-- For `i ≤ N`, the `(N - i)`-th coefficient of `A.charpoly` is
`(-1)^i * principalMinorSum A i`. -/
theorem charpoly_coeff_eq_signed_principalMinorSum (A : Matrix (Fin N) (Fin N) R) {i : ℕ}
    (hi : i ≤ N) : A.charpoly.coeff (N - i) = (-1 : R) ^ i * principalMinorSum A i := by
  simpa [principalMinorSum] using Matrix.charpoly_coeff_eq_sum_minors A i (by simpa using hi)

/-- Principal minor sums depend only on the characteristic polynomial. -/
theorem principalMinorSum_eq_of_charpoly_eq {A B : Matrix (Fin N) (Fin N) R}
    (h : A.charpoly = B.charpoly) (i : ℕ) : principalMinorSum A i = principalMinorSum B i := by
  by_cases hi : i ≤ N
  · have hcoeff : A.charpoly.coeff (N - i) = B.charpoly.coeff (N - i) := by rw [h]
    rw [charpoly_coeff_eq_signed_principalMinorSum A hi,
      charpoly_coeff_eq_signed_principalMinorSum B hi] at hcoeff
    have hsign : ∀ x : R, (-1 : R) ^ i * ((-1 : R) ^ i * x) = x := fun x ↦ by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    simpa [hsign] using congr_arg ((-1 : R) ^ i * ·) hcoeff
  · rw [not_le] at hi
    rw [principalMinorSum_eq_zero_of_gt A hi, principalMinorSum_eq_zero_of_gt B hi]

/-- Expansion of the characteristic polynomial of `A` in terms of its principal minor sums. -/
theorem charpoly_eq_sum_principalMinorSum (A : Matrix (Fin N) (Fin N) R) :
    A.charpoly =
      ∑ i ∈ Finset.range (N + 1),
        (-1 : R[X]) ^ i * Polynomial.C (principalMinorSum A i) * Polynomial.X ^ (N - i) := by
  nontriviality R
  have hdeg : A.charpoly.natDegree < N + 1 := by simp [Matrix.charpoly_natDegree_eq_dim]
  rw [Polynomial.as_sum_range_C_mul_X_pow A.charpoly,
    Finset.sum_subset (Finset.range_mono hdeg) (fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, zero_mul]),
    ← Finset.sum_range_reflect (fun k ↦ Polynomial.C (A.charpoly.coeff k) * Polynomial.X ^ k)
      (N + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  change Polynomial.C (A.charpoly.coeff (N - i)) * Polynomial.X ^ (N - i) = _
  rw [charpoly_coeff_eq_signed_principalMinorSum A (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
    map_mul, map_pow, map_neg, map_one]

/-- Evaluation of the characteristic polynomial of `A` at `μ` via principal minor sums. -/
theorem eval_charpoly_eq_sum_principalMinorSum (A : Matrix (Fin N) (Fin N) R) (μ : R) :
    A.charpoly.eval μ =
      ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * principalMinorSum A i * μ ^ (N - i) := by
  rw [charpoly_eq_sum_principalMinorSum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- The `(i, j)` minor `M_{ij}` of an `(N + 1) × (N + 1)` matrix `A`, obtained by deleting row `i`
and column `j`. -/
def minorEntry (A : Matrix (Fin N.succ) (Fin N.succ) R) (i j : Fin N.succ) : R :=
  (A.submatrix i.succAbove j.succAbove).det

/-- Unfolding identity for `minorEntry`. -/
theorem minorEntry_def (A : Matrix (Fin N.succ) (Fin N.succ) R) (i j : Fin N.succ) :
    minorEntry A i j = (A.submatrix i.succAbove j.succAbove).det := by rfl

/-- Ring homomorphisms commute with `minorEntry`. -/
theorem minorEntry_map (f : R →+* S) (A : Matrix (Fin N.succ) (Fin N.succ) R)
    (i j : Fin N.succ) : minorEntry (A.map f) i j = f (minorEntry A i j) :=
  (RingHom.map_det f (A.submatrix i.succAbove j.succAbove)).symm

private def succAboveSubtypeEquiv (i : Fin N.succ) :
    Fin N ≃ ↥((Finset.univ : Finset (Fin N.succ)).erase i) :=
  Equiv.ofBijective
    (fun k ↦ ⟨i.succAbove k, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congr_arg Subtype.val h), by simp⟩)

/-- For an `(N + 1) × (N + 1)` matrix `A`, the `N`-th principal minor sum equals the sum of its
diagonal complementary minors `minorEntry A i i`. -/
theorem principalMinorSum_pred_eq_sum_minorEntry (A : Matrix (Fin N.succ) (Fin N.succ) R) :
    principalMinorSum A N = ∑ i : Fin N.succ, minorEntry A i i := by
  rw [principalMinorSum]; symm
  refine Finset.sum_bij (fun i _ ↦ (Finset.univ : Finset (Fin N.succ)).erase i) ?_ ?_ ?_ ?_
  · exact fun i _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  · intro i _ j _ hij; by_contra hne
    exact (Finset.notMem_erase i Finset.univ)
      (hij ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hcompl : ((Finset.univ : Finset (Fin N.succ)) \ s).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs.1, Finset.card_fin, hs.2]; lia
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext x
    have hxiff : x ∉ s ↔ x = i := by simpa using Finset.ext_iff.mp hi x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hne ↦ by_contra fun hns ↦ hne (hxiff.mp hns), fun hxs hxi ↦ (hxiff.mpr hxi) hxs⟩
  · intro i _
    let e := succAboveSubtypeEquiv i
    have hsub :
        (A.submatrix (Subtype.val : ↥((Finset.univ : Finset (Fin N.succ)).erase i) → Fin N.succ)
            Subtype.val).submatrix e e = A.submatrix i.succAbove i.succAbove := rfl
    rw [minorEntry, ← hsub, Matrix.det_submatrix_equiv_self e]

/-- Entrywise determinant formula for a `2 × 2` matrix. -/
theorem det_fin_two_eq (A : Matrix (Fin 2) (Fin 2) R) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A

/-- Characteristic polynomial of a `2 × 2` matrix over any commutative ring. -/
theorem charpoly_fin_two_eq (A : Matrix (Fin 2) (Fin 2) R) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  nontriviality R; exact Matrix.charpoly_fin_two A

/-- Explicit entrywise characteristic polynomial of a `2 × 2` matrix. -/
theorem charpoly_fin_two_explicit (A : Matrix (Fin 2) (Fin 2) R) :
    A.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (A 0 0 + A 1 1) * Polynomial.X +
        Polynomial.C (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [charpoly_fin_two_eq, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Derivative of the characteristic polynomial of a `2 × 2` matrix evaluated at `μ`. -/
theorem eval_derivative_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) R) (μ : R) :
    (Polynomial.derivative A.charpoly).eval μ = 2 * μ - A.trace := by
  rw [charpoly_fin_two_eq]
  simp only [derivative_add, derivative_sub, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, derivative_C_mul_X, derivative_C, add_zero, eval_sub, eval_mul, eval_X, eval_C]

/-- For a `3 × 3` matrix `A`, `principalMinorSum A 2` equals `∑ i : Fin 3, minorEntry A i i`. -/
theorem principalMinorSum_fin_three_two (A : Matrix (Fin 3) (Fin 3) R) :
    principalMinorSum A 2 = ∑ i : Fin 3, minorEntry A i i :=
  principalMinorSum_pred_eq_sum_minorEntry A

/-- Explicit entrywise sum of the three diagonal `2 × 2` minors of a `3 × 3` matrix. -/
theorem sum_minorEntry_diag_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    ∑ i : Fin 3, minorEntry A i i =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) := by
  rw [Fin.sum_univ_three]
  simp only [minorEntry, Matrix.det_fin_two, Matrix.submatrix_apply, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring

/-- Explicit entrywise formula for `principalMinorSum A 2` of a `3 × 3` matrix. -/
theorem principalMinorSum_fin_three_two_explicit (A : Matrix (Fin 3) (Fin 3) R) :
    principalMinorSum A 2 =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) := by
  rw [principalMinorSum_fin_three_two, sum_minorEntry_diag_fin_three]

/-- Characteristic polynomial of a `3 × 3` matrix in terms of trace, diagonal minors, and `det`. -/
theorem charpoly_fin_three_eq (A : Matrix (Fin 3) (Fin 3) R) :
    A.charpoly =
      Polynomial.X ^ 3 - Polynomial.C A.trace * Polynomial.X ^ 2 +
        Polynomial.C (∑ i : Fin 3, minorEntry A i i) * Polynomial.X - Polynomial.C A.det := by
  rw [charpoly_eq_sum_principalMinorSum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    one_mul, Nat.sub_zero, pow_one, principalMinorSum_zero, map_one, principalMinorSum_one,
    principalMinorSum_fin_three_two, principalMinorSum_self, Nat.reduceSub]
  ring

/-- Derivative of the characteristic polynomial of a `3 × 3` matrix evaluated at `μ`. -/
theorem eval_derivative_charpoly_fin_three (A : Matrix (Fin 3) (Fin 3) R) (μ : R) :
    (Polynomial.derivative A.charpoly).eval μ =
      3 * μ ^ 2 - 2 * A.trace * μ + ∑ i : Fin 3, minorEntry A i i := by
  rw [charpoly_fin_three_eq]
  simp only [derivative_sub, derivative_add, derivative_X_pow, Nat.cast_ofNat, Nat.reduceSub,
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one, sub_zero, eval_add,
    eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

end PrincipalMinors

/-! ### 2. First-Order Perturbed Minor Sums -/

section FirstOrderMinorSums

variable {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- First-order perturbation coefficient `r_{i,1}(A, C)` of the `i`-th principal minor sum of
`A + δ • C`, defined as the linear coefficient of `principalMinorSum (A + X • C) i`. -/
def firstOrderMinorSum (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) : R :=
  (principalMinorSum (A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C) i).coeff 1

/-- Unfolding identity for `firstOrderMinorSum`. -/
theorem firstOrderMinorSum_def (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A C i =
      (principalMinorSum (A.map Polynomial.C +
        (Polynomial.X : R[X]) • C.map Polynomial.C) i).coeff 1 := by rfl

@[simp, grind =]
theorem firstOrderMinorSum_zero (A C : Matrix (Fin N) (Fin N) R) :
    firstOrderMinorSum A C 0 = 0 := by simp [firstOrderMinorSum, Polynomial.coeff_one]

/-- First-order perturbed minor sums vanish for `N < i`. -/
theorem firstOrderMinorSum_eq_zero_of_gt (A C : Matrix (Fin N) (Fin N) R) {i : ℕ} (h : N < i) :
    firstOrderMinorSum A C i = 0 := by
  rw [firstOrderMinorSum, principalMinorSum_eq_zero_of_gt _ h, Polynomial.coeff_zero]

/-- Ring homomorphisms commute with `firstOrderMinorSum`. -/
theorem firstOrderMinorSum_map (f : R →+* S) (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum (A.map f) (C.map f) i = f (firstOrderMinorSum A C i) := by
  have hmat :
      (A.map f).map Polynomial.C + (Polynomial.X : S[X]) • (C.map f).map Polynomial.C =
        (A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C).map
          (Polynomial.mapRingHom f) := by ext j k; simp
  rw [firstOrderMinorSum, hmat, principalMinorSum_map (Polynomial.mapRingHom f),
    Polynomial.coe_mapRingHom, Polynomial.coeff_map, firstOrderMinorSum]

/-- Evaluating the polynomial principal minor sum of `A + X • C` at `δ` yields the principal minor
sum of `A + δ • C`. -/
theorem eval_principalMinorSum_perturbed (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) (δ : R) :
    (principalMinorSum (A.map Polynomial.C +
        (Polynomial.X : R[X]) • C.map Polynomial.C) i).eval δ =
      principalMinorSum (A + δ • C) i := by
  rw [← Polynomial.coe_evalRingHom, ← principalMinorSum_map (Polynomial.evalRingHom δ)]
  congr 1; ext j k
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Polynomial.coe_evalRingHom,
    eval_add, eval_C, smul_eq_mul, eval_mul, eval_X]

/-- Over any nontrivially normed field, `firstOrderMinorSum A C i` is the derivative at `δ = 0` of
`δ ↦ principalMinorSum (A + δ • C) i`. -/
theorem hasDerivAt_principalMinorSum_zero_field {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (A C : Matrix (Fin N) (Fin N) 𝕜) (i : ℕ) :
    HasDerivAt (fun δ : 𝕜 ↦ principalMinorSum (A + δ • C) i) (firstOrderMinorSum A C i) 0 := by
  let p : 𝕜[X] :=
    principalMinorSum (A.map Polynomial.C + (Polynomial.X : 𝕜[X]) • C.map Polynomial.C) i
  have hfun : (fun δ : 𝕜 ↦ principalMinorSum (A + δ • C) i) = fun δ : 𝕜 ↦ p.eval δ :=
    funext fun δ ↦ (eval_principalMinorSum_perturbed A C i δ).symm
  have hd : (Polynomial.derivative p).eval 0 = firstOrderMinorSum A C i := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
      Nat.cast_zero, zero_add, mul_one]; rfl
  rw [hfun, ← hd]; exact p.hasDerivAt 0

/-- Over `ℝ`, `firstOrderMinorSum A C i` is the derivative at `δ = 0` of
`δ ↦ principalMinorSum (A + δ • C) i`. -/
theorem hasDerivAt_principalMinorSum_zero (A C : Matrix (Fin N) (Fin N) ℝ) (i : ℕ) :
    HasDerivAt (fun δ : ℝ ↦ principalMinorSum (A + δ • C) i) (firstOrderMinorSum A C i) 0 :=
  hasDerivAt_principalMinorSum_zero_field A C i

private lemma coeff_one_det_add_X_smul {m : Type*} [Fintype m] [DecidableEq m]
    (M₁ M₂ : Matrix m m R) :
    (Matrix.det (M₁.map Polynomial.C + (Polynomial.X : R[X]) • M₂.map Polynomial.C)).coeff 1 =
      ∑ r : m, (M₁.updateRow r (M₂ r)).det := by
  let D := (Matrix.detRowAlternating : (m → R[X]) [⋀^m]→ₗ[R[X]] R[X])
  rw [add_comm]
  change (D ((fun r ↦ ((Polynomial.X : R[X]) • M₂.map Polynomial.C) r) +
    fun r ↦ (M₁.map Polynomial.C) r)).coeff 1 = _
  rw [D.map_add_univ, Polynomial.finsetSum_coeff]
  have hterm : ∀ t : Finset m,
      (D (t.piecewise (fun r ↦ ((Polynomial.X : R[X]) • M₂.map Polynomial.C) r)
          (fun r ↦ (M₁.map Polynomial.C) r))).coeff 1 =
        if t.card = 1 then (Matrix.of (t.piecewise M₂.row M₁.row)).det else 0 := by
    intro t
    let P : Matrix m m R := Matrix.of (t.piecewise M₂.row M₁.row)
    let Q : m → (m → R[X]) := (P.map Polynomial.C).row
    have hsmul :
        t.piecewise (fun r ↦ ((Polynomial.X : R[X]) • M₂.map Polynomial.C) r)
          (fun r ↦ (M₁.map Polynomial.C) r) =
          fun r ↦ (if r ∈ t then (Polynomial.X : R[X]) else 1) • Q r := by
      funext r c
      simp only [Q, P, Matrix.row, Finset.piecewise, Matrix.map_apply, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, ite_mul, one_mul]
      split_ifs <;> rfl
    have hdet : D Q = Polynomial.C P.det := (RingHom.map_det Polynomial.C P).symm
    rw [hsmul, D.map_smul_univ, hdet]
    simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, smul_eq_mul,
      mul_comm (Polynomial.X ^ _) (Polynomial.C _), Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs <;> rfl
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilter :
      (Finset.univ : Finset (Finset m)).filter (fun t : Finset m ↦ t.card = 1) =
        (Finset.univ : Finset m).powersetCard 1 := by ext t; simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ ↦ congr_arg Matrix.det ?_
  ext j k; by_cases hj : j = r <;> simp [hj, Finset.piecewise]

/-- For each subset `s : Finset (Fin N)`, the linear coefficient of the `s × s` principal minor of
`A + X • C` equals the sum over `r : s` of the minor with row `r` replaced by that of `C`. -/
theorem coeff_one_det_perturbed_submatrix (A C : Matrix (Fin N) (Fin N) R) (s : Finset (Fin N)) :
    (((A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C).submatrix
        (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det).coeff 1 =
      ∑ r : s,
        ((A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).updateRow r
          ((C.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)) r)).det := by
  have hsub :
      (A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C).submatrix
          (Subtype.val : s → Fin N) (Subtype.val : s → Fin N) =
        (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).map Polynomial.C +
          (Polynomial.X : R[X]) •
            (C.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).map Polynomial.C := by
    ext j k; simp
  rw [hsub, coeff_one_det_add_X_smul]

/-- Combinatorial characterization of `firstOrderMinorSum A C i` as the sum over all `i × i`
principal submatrices and row indices `r` of the determinant with row `r` replaced by `C`. -/
theorem firstOrderMinorSum_eq_sum_updateRow (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A C i =
      ∑ s ∈ Finset.univ.powersetCard i, ∑ r : s,
        ((A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).updateRow r
          ((C.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)) r)).det := by
  rw [firstOrderMinorSum, principalMinorSum_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ ↦ coeff_one_det_perturbed_submatrix A C s

@[simp, grind =]
theorem firstOrderMinorSum_zero_right (A : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A 0 i = 0 := by
  rw [firstOrderMinorSum_eq_sum_updateRow]
  exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦
    Matrix.det_eq_zero_of_row_eq_zero r fun k ↦ by simp

/-- `firstOrderMinorSum A C i` is additive in the perturbation matrix `C`. -/
theorem firstOrderMinorSum_add_right (A C₁ C₂ : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A (C₁ + C₂) i =
      firstOrderMinorSum A C₁ i + firstOrderMinorSum A C₂ i := by
  simp only [firstOrderMinorSum_eq_sum_updateRow, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
    Matrix.det_updateRow_add _ r _ _

/-- `firstOrderMinorSum A C i` is `R`-homogeneous in the perturbation matrix `C`. -/
theorem firstOrderMinorSum_smul_right (A C : Matrix (Fin N) (Fin N) R) (α : R) (i : ℕ) :
    firstOrderMinorSum A (α • C) i = α * firstOrderMinorSum A C i := by
  simp only [firstOrderMinorSum_eq_sum_updateRow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
    Matrix.det_updateRow_smul _ r α _

/-- `firstOrderMinorSum A C i` commutes with negation in `C`. -/
theorem firstOrderMinorSum_neg_right (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A (-C) i = -firstOrderMinorSum A C i := by
  simpa using firstOrderMinorSum_smul_right A C (-1 : R) i

/-- `firstOrderMinorSum A C i` preserves subtraction in `C`. -/
theorem firstOrderMinorSum_sub_right (A C₁ C₂ : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A (C₁ - C₂) i =
      firstOrderMinorSum A C₁ i - firstOrderMinorSum A C₂ i := by
  rw [sub_eq_add_neg, firstOrderMinorSum_add_right, firstOrderMinorSum_neg_right, sub_eq_add_neg]

/-- `C ↦ firstOrderMinorSum A C i` bundled as an `R`-linear map. -/
def firstOrderMinorSumLinearMap (A : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    Matrix (Fin N) (Fin N) R →ₗ[R] R where
  toFun C := firstOrderMinorSum A C i
  map_add' C₁ C₂ := firstOrderMinorSum_add_right A C₁ C₂ i
  map_smul' α C := by simp [firstOrderMinorSum_smul_right]

@[simp, grind =]
theorem firstOrderMinorSumLinearMap_apply (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSumLinearMap A i C = firstOrderMinorSum A C i := by rfl

/-- Perturbing `A` in direction `A` scales the `i`-th principal minor sum by `i`. -/
theorem firstOrderMinorSum_self (A : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum A A i = (i : R) * principalMinorSum A i := by
  rw [firstOrderMinorSum_eq_sum_updateRow, principalMinorSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by
    simp [Matrix.updateRow_eq_self, (Finset.mem_powersetCard.mp hs).2]

@[simp, grind =]
theorem firstOrderMinorSum_one (A C : Matrix (Fin N) (Fin N) R) :
    firstOrderMinorSum A C 1 = C.trace := by
  rw [firstOrderMinorSum, principalMinorSum_one]
  have htr :
      (A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C).trace =
        Polynomial.C A.trace + Polynomial.X * Polynomial.C C.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, map_sum]
  rw [htr]; simp

/-- The first-order trace perturbation in direction `1` equals the matrix dimension `N`. -/
theorem firstOrderMinorSum_one_right_one (A : Matrix (Fin N) (Fin N) R) :
    firstOrderMinorSum A 1 1 = (N : R) := by simp

/-- Cofactor expansion of the top-degree first-order perturbed minor sum `firstOrderMinorSum A C`
for an `(N + 1) × (N + 1)` matrix. -/
theorem firstOrderMinorSum_self_dim (A C : Matrix (Fin N.succ) (Fin N.succ) R) :
    firstOrderMinorSum A C N.succ =
      ∑ i : Fin N.succ, ∑ j : Fin N.succ,
        (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * C i j * minorEntry A i j := by
  rw [firstOrderMinorSum, principalMinorSum_self, coeff_one_det_add_X_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.det_succ_row _ i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.updateRow_self, Matrix.submatrix_updateRow_succAbove, minorEntry]

/-- Similarity invariance of `firstOrderMinorSum` under conjugation by a matrix unit. -/
theorem firstOrderMinorSum_conj_units (P : (Matrix (Fin N) (Fin N) R)ˣ)
    (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum (P.val⁻¹ * A * P.val) (P.val⁻¹ * C * P.val) i =
      firstOrderMinorSum A C i := by
  let PX : (Matrix (Fin N) (Fin N) R[X])ˣ := Units.map Polynomial.C.mapMatrix.toMonoidHom P
  have hP_inv : (P⁻¹).val = P.val⁻¹ := Matrix.coe_units_inv P
  have hPX_inv : PX.val⁻¹ = (P⁻¹).val.map Polynomial.C := (Matrix.coe_units_inv PX).symm
  have hmat :
      (P.val⁻¹ * A * P.val).map Polynomial.C +
          (Polynomial.X : R[X]) • (P.val⁻¹ * C * P.val).map Polynomial.C =
        PX.val⁻¹ * (A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C) * PX.val := by
    rw [← hP_inv, hPX_inv, show PX.val = P.val.map Polynomial.C from rfl,
      Matrix.mul_add, Matrix.add_mul]
    simp only [← RingHom.mapMatrix_apply, map_mul]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hchar :
      ((P.val⁻¹ * A * P.val).map Polynomial.C +
          (Polynomial.X : R[X]) • (P.val⁻¹ * C * P.val).map Polynomial.C).charpoly =
        (A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C).charpoly := by
    rw [hmat, Matrix.charpoly_units_conj']
  rw [firstOrderMinorSum, firstOrderMinorSum, principalMinorSum_eq_of_charpoly_eq hchar]

/-- Similarity invariance of `firstOrderMinorSum` under conjugation by any nonsingular matrix. -/
theorem firstOrderMinorSum_conj {P : Matrix (Fin N) (Fin N) R} (hP : IsUnit P.det)
    (A C : Matrix (Fin N) (Fin N) R) (i : ℕ) :
    firstOrderMinorSum (P⁻¹ * A * P) (P⁻¹ * C * P) i = firstOrderMinorSum A C i := by
  let u : (Matrix (Fin N) (Fin N) R)ˣ := Matrix.nonsingInvUnit P hP
  simpa [show u.val = P from rfl] using firstOrderMinorSum_conj_units u A C i

end FirstOrderMinorSums

/-! ### 3. First-Order Eigenvalue Perturbation Formula -/

section FirstOrderEigenvalueShift

variable {N : ℕ} {K L : Type*} [Field K] [Field L]

/-- First-order eigenvalue perturbation coefficient `λ_{ℓ,1}` of a simple eigenvalue `μ` of `A`
under perturbation by `C`. -/
def firstOrderEigenvalueShift (A C : Matrix (Fin N) (Fin N) K) (μ : K) : K :=
  -(1 / (Polynomial.derivative A.charpoly).eval μ) *
    ∑ i ∈ Finset.Icc 1 N, (-1 : K) ^ i * firstOrderMinorSum A C i * μ ^ (N - i)

/-- Unfolding identity for `firstOrderEigenvalueShift`. -/
theorem firstOrderEigenvalueShift_def (A C : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift A C μ =
      -(1 / (Polynomial.derivative A.charpoly).eval μ) *
        ∑ i ∈ Finset.Icc 1 N, (-1 : K) ^ i * firstOrderMinorSum A C i * μ ^ (N - i) := by rfl

/-- If `A.charpoly` is separable (distinct eigenvalues in an algebraic closure) and `μ` is a root
of `A.charpoly`, then the denominator `(derivative A.charpoly).eval μ` is nonzero. -/
theorem eval_derivative_charpoly_ne_zero_of_separable {A : Matrix (Fin N) (Fin N) K} {μ : K}
    (hsep : A.charpoly.Separable) (hroot : A.charpoly.IsRoot μ) :
    (Polynomial.derivative A.charpoly).eval μ ≠ 0 :=
  hsep.eval₂_derivative_ne_zero (RingHom.id K) hroot

/-- Field homomorphisms commute with `firstOrderEigenvalueShift`. -/
theorem firstOrderEigenvalueShift_map (f : K →+* L) (A C : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift (A.map f) (C.map f) (f μ) =
      f (firstOrderEigenvalueShift A C μ) := by
  rw [firstOrderEigenvalueShift, firstOrderEigenvalueShift, Matrix.charpoly_map,
    Polynomial.derivative_map, Polynomial.eval_map_apply]
  simp only [map_mul, map_neg, map_div₀, map_one, map_sum, map_pow, firstOrderMinorSum_map]

@[simp, grind =]
theorem firstOrderEigenvalueShift_zero_right (A : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift A 0 μ = 0 := by simp [firstOrderEigenvalueShift]

/-- `firstOrderEigenvalueShift A C μ` is additive in `C`. -/
theorem firstOrderEigenvalueShift_add_right (A C₁ C₂ : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift A (C₁ + C₂) μ =
      firstOrderEigenvalueShift A C₁ μ + firstOrderEigenvalueShift A C₂ μ := by
  simp only [firstOrderEigenvalueShift, firstOrderMinorSum_add_right]
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- `firstOrderEigenvalueShift A C μ` is `K`-homogeneous in `C`. -/
theorem firstOrderEigenvalueShift_smul_right (A C : Matrix (Fin N) (Fin N) K) (α μ : K) :
    firstOrderEigenvalueShift A (α • C) μ = α * firstOrderEigenvalueShift A C μ := by
  simp only [firstOrderEigenvalueShift, firstOrderMinorSum_smul_right]
  have hsum :
      (∑ i ∈ Finset.Icc 1 N, (-1 : K) ^ i * (α * firstOrderMinorSum A C i) * μ ^ (N - i)) =
        α * ∑ i ∈ Finset.Icc 1 N, (-1 : K) ^ i * firstOrderMinorSum A C i * μ ^ (N - i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- `firstOrderEigenvalueShift A C μ` commutes with negation in `C`. -/
theorem firstOrderEigenvalueShift_neg_right (A C : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift A (-C) μ = -firstOrderEigenvalueShift A C μ := by
  simpa using firstOrderEigenvalueShift_smul_right A C (-1 : K) μ

/-- `firstOrderEigenvalueShift A C μ` preserves subtraction in `C`. -/
theorem firstOrderEigenvalueShift_sub_right (A C₁ C₂ : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift A (C₁ - C₂) μ =
      firstOrderEigenvalueShift A C₁ μ - firstOrderEigenvalueShift A C₂ μ := by
  rw [sub_eq_add_neg, firstOrderEigenvalueShift_add_right, firstOrderEigenvalueShift_neg_right,
    sub_eq_add_neg]

/-- `C ↦ firstOrderEigenvalueShift A C μ` bundled as a `K`-linear map. -/
def firstOrderEigenvalueShiftLinearMap (A : Matrix (Fin N) (Fin N) K) (μ : K) :
    Matrix (Fin N) (Fin N) K →ₗ[K] K where
  toFun C := firstOrderEigenvalueShift A C μ
  map_add' C₁ C₂ := firstOrderEigenvalueShift_add_right A C₁ C₂ μ
  map_smul' α C := by simp [firstOrderEigenvalueShift_smul_right]

@[simp, grind =]
theorem firstOrderEigenvalueShiftLinearMap_apply (A C : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShiftLinearMap A μ C = firstOrderEigenvalueShift A C μ := by rfl

private lemma sum_range_firstOrderMinorSum_eq_sum_Icc {R : Type*} [CommRing R]
    (A C : Matrix (Fin N) (Fin N) R) (μ : R) :
    (∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i * firstOrderMinorSum A C i * μ ^ (N - i)) =
      ∑ i ∈ Finset.Icc 1 N, (-1 : R) ^ i * firstOrderMinorSum A C i * μ ^ (N - i) := by
  have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
  rw [hrange, Finset.sum_insert (by simp)]; simp

private lemma coeff_one_eval_perturbed_charpoly {R : Type*} [CommRing R]
    (A C : Matrix (Fin N) (Fin N) R) (q : R[X]) :
    (((A.map Polynomial.C +
        (Polynomial.X : R[X]) • C.map Polynomial.C).charpoly).eval q).coeff 1 =
      q.coeff 1 * (Polynomial.derivative A.charpoly).eval (q.eval 0) +
        ∑ i ∈ Finset.Icc 1 N,
          (-1 : R) ^ i * firstOrderMinorSum A C i * (q.eval 0) ^ (N - i) := by
  let MX : Matrix (Fin N) (Fin N) R[X] :=
    A.map Polynomial.C + (Polynomial.X : R[X]) • C.map Polynomial.C
  let p : ℕ → R[X] := fun i ↦ principalMinorSum MX i
  have hp0 : ∀ i, (p i).eval 0 = principalMinorSum A i := fun i ↦ by
    simpa [p, MX] using eval_principalMinorSum_perturbed A C i 0
  have hcoeff1 : ∀ f : R[X], f.coeff 1 = (Polynomial.derivative f).eval 0 := fun f ↦ by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
      Nat.cast_zero, zero_add, mul_one]
  have hdecomp :
      (MX.charpoly).eval q =
        A.charpoly.comp q +
          ∑ i ∈ Finset.range (N + 1),
            (-1 : R[X]) ^ i * (p i - Polynomial.C (principalMinorSum A i)) * q ^ (N - i) := by
    rw [eval_charpoly_eq_sum_principalMinorSum, charpoly_eq_sum_principalMinorSum A,
      Polynomial.sum_comp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp,
      Polynomial.C_comp, Polynomial.X_comp]; ring
  rw [hcoeff1, hdecomp, derivative_add, map_sum, eval_add, Polynomial.eval_finsetSum,
    Polynomial.derivative_comp, eval_mul, Polynomial.eval_comp, hcoeff1 q,
    ← sum_range_firstOrderMinorSum_eq_sum_Icc]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub0 : (p i - Polynomial.C (principalMinorSum A i)).eval 0 = 0 := by simp [hp0 i]
  have hdneg : Polynomial.derivative ((-1 : R[X]) ^ i) = 0 := by
    rw [Polynomial.derivative_pow, derivative_neg, derivative_one, neg_zero, mul_zero]
  rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_mul, hsub0, mul_zero, zero_mul, add_zero,
    derivative_mul, hdneg, zero_mul, zero_add, derivative_sub, derivative_C, sub_zero, eval_mul,
    eval_pow, eval_neg, eval_one, ← hcoeff1 (p i), eval_pow]; rfl

/-- Perturbing `A` in direction `1` shifts every simple root `μ` of `A.charpoly` at unit rate:
`firstOrderEigenvalueShift A 1 μ = 1`. -/
theorem firstOrderEigenvalueShift_one_right {A : Matrix (Fin N) (Fin N) K} {μ : K}
    (hsep : (Polynomial.derivative A.charpoly).eval μ ≠ 0) (hroot : A.charpoly.IsRoot μ) :
    firstOrderEigenvalueShift A 1 μ = 1 := by
  let MX : Matrix (Fin N) (Fin N) K[X] :=
    A.map Polynomial.C + (Polynomial.X : K[X]) • (1 : Matrix (Fin N) (Fin N) K).map Polynomial.C
  have heval : MX.charpoly.eval (Polynomial.C μ + Polynomial.X) = 0 := by
    rw [Matrix.eval_charpoly]
    have hmat :
        Matrix.scalar (Fin N) (Polynomial.C μ + Polynomial.X) - MX =
          (Matrix.scalar (Fin N) μ - A).map Polynomial.C := by
      ext j k; by_cases hjk : j = k <;> simp [MX, hjk]
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.eval_charpoly, hroot.eq_zero,
      map_zero]
  have hlin := coeff_one_eval_perturbed_charpoly A (1 : Matrix (Fin N) (Fin N) K)
    (Polynomial.C μ + Polynomial.X)
  have hq0 : (Polynomial.C μ + (Polynomial.X : K[X])).eval 0 = μ := by simp
  have hq1 : (Polynomial.C μ + (Polynomial.X : K[X])).coeff 1 = 1 := by simp
  rw [heval, Polynomial.coeff_zero, hq0, hq1, one_mul] at hlin
  have hsum :
      ∑ i ∈ Finset.Icc 1 N, (-1 : K) ^ i * firstOrderMinorSum A 1 i * μ ^ (N - i) =
        -(Polynomial.derivative A.charpoly).eval μ := by linear_combination -hlin
  rw [firstOrderEigenvalueShift, hsum]; field_simp [hsep]

/-- Similarity invariance of `firstOrderEigenvalueShift` under conjugation by a matrix unit. -/
theorem firstOrderEigenvalueShift_conj_units (P : (Matrix (Fin N) (Fin N) K)ˣ)
    (A C : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift (P.val⁻¹ * A * P.val) (P.val⁻¹ * C * P.val) μ =
      firstOrderEigenvalueShift A C μ := by
  simp only [firstOrderEigenvalueShift, Matrix.charpoly_units_conj',
    firstOrderMinorSum_conj_units]

/-- Similarity invariance of `firstOrderEigenvalueShift` under conjugation by any nonsingular
matrix `P`. -/
theorem firstOrderEigenvalueShift_conj {P : Matrix (Fin N) (Fin N) K} (hP : IsUnit P.det)
    (A C : Matrix (Fin N) (Fin N) K) (μ : K) :
    firstOrderEigenvalueShift (P⁻¹ * A * P) (P⁻¹ * C * P) μ =
      firstOrderEigenvalueShift A C μ := by
  let u : (Matrix (Fin N) (Fin N) K)ˣ := Matrix.nonsingInvUnit P hP
  simpa [show u.val = P from rfl] using firstOrderEigenvalueShift_conj_units u A C μ

private lemma eval_derivative_charpoly_diagonal (d : Fin N → K) (ℓ : Fin N) :
    (Polynomial.derivative (Matrix.diagonal d).charpoly).eval (d ℓ) =
      ∏ j ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (d ℓ - d j) := by
  rw [Matrix.charpoly_diagonal, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single ℓ]
  · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
      Polynomial.eval_prod, eval_sub, eval_X, eval_C]
  · intro i _ hi
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    suffices ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i, (d ℓ - d j) = 0 by simp [this]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ ℓ⟩) (by simp)
  · exact fun h ↦ (h (Finset.mem_univ ℓ)).elim

private lemma det_diagonal_updateRow_self (v w : Fin N → K) (ℓ : Fin N) :
    ((Matrix.diagonal v).updateRow ℓ w).det =
      w ℓ * ∏ j ∈ (Finset.univ : Finset (Fin N)).erase ℓ, v j := by
  let M : Matrix (Fin N) (Fin N) K := ((Matrix.diagonal v).updateRow ℓ w)ᵀ
  change Mᵀ.det = _
  rw [Matrix.det_transpose, Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M i i) (Finset.mem_univ ℓ)]
    refine congr_arg₂ _ (by simp [M]) (Finset.prod_congr rfl fun j hj ↦ ?_)
    simp [M, (Finset.mem_erase.mp hj).1]
  · intro σ _ hσ
    suffices ∃ i : Fin N, M (σ i) i = 0 by
      obtain ⟨i, hi⟩ := this
      have hprod : (∏ j : Fin N, M (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod, smul_zero]
    have hex : ∃ i : Fin N, i ≠ ℓ ∧ σ i ≠ i := by
      by_contra! hall; apply hσ; ext i; simp only [Equiv.Perm.coe_one, id_eq]
      by_cases hi : i = ℓ
      · subst hi; by_contra hne
        have hne' : σ i ≠ i := fun h ↦ hne (congr_arg Fin.val h)
        exact hne' (σ.injective (hall (σ i) hne'))
      · exact congr_arg Fin.val (hall i hi)
    obtain ⟨i, hiℓ, hσi⟩ := hex; exact ⟨i, by simp [M, hiℓ, hσi.symm]⟩
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- For a diagonal matrix `Matrix.diagonal d` with distinct diagonal entries (`Function.Injective`),
the first-order eigenvalue shift of `d ℓ` in direction `C` equals the diagonal entry `C ℓ ℓ`. -/
theorem firstOrderEigenvalueShift_diagonal {d : Fin N → K} (hd : Function.Injective d)
    (C : Matrix (Fin N) (Fin N) K) (ℓ : Fin N) :
    firstOrderEigenvalueShift (Matrix.diagonal d) C (d ℓ) = C ℓ ℓ := by
  have hprod_ne : ∏ j ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (d ℓ - d j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hd.ne (Finset.mem_erase.mp hj).1.symm)
  have hlin := coeff_one_eval_perturbed_charpoly (Matrix.diagonal d) C (Polynomial.C (d ℓ))
  have hq0 : (Polynomial.C (d ℓ) : K[X]).eval 0 = d ℓ := by simp
  have hq1 : (Polynomial.C (d ℓ) : K[X]).coeff 1 = 0 := by simp
  rw [hq0, hq1, zero_mul, zero_add] at hlin
  have hlhs :
      ((((Matrix.diagonal d).map Polynomial.C +
          (Polynomial.X : K[X]) • C.map Polynomial.C).charpoly).eval
            (Polynomial.C (d ℓ))).coeff 1 =
        -C ℓ ℓ * ∏ j ∈ (Finset.univ : Finset (Fin N)).erase ℓ, (d ℓ - d j) := by
    rw [Matrix.eval_charpoly]
    have hmat :
        Matrix.scalar (Fin N) (Polynomial.C (d ℓ)) -
            ((Matrix.diagonal d).map Polynomial.C + (Polynomial.X : K[X]) • C.map Polynomial.C) =
          (Matrix.diagonal fun j ↦ d ℓ - d j).map Polynomial.C +
            (Polynomial.X : K[X]) • (-C).map Polynomial.C := by
      ext j k; by_cases hjk : j = k <;> simp [hjk]; ring
    rw [hmat, coeff_one_det_add_X_smul, Finset.sum_eq_single ℓ]
    · simpa using det_diagonal_updateRow_self (fun j ↦ d ℓ - d j) ((-C) ℓ) ℓ
    · intro r _ hr
      refine Matrix.det_eq_zero_of_row_eq_zero ℓ fun k ↦ ?_
      rw [Matrix.updateRow_ne hr.symm]; by_cases hℓk : ℓ = k <;> simp [hℓk]
    · exact fun h ↦ (h (Finset.mem_univ ℓ)).elim
  rw [hlhs] at hlin
  rw [firstOrderEigenvalueShift, eval_derivative_charpoly_diagonal, ← hlin]
  field_simp [hprod_ne]

/-- If `P⁻¹ * A * P = Matrix.diagonal d` with `Function.Injective d`, then the first-order
eigenvalue shift of `d ℓ` in direction `C` equals `(P⁻¹ * C * P) ℓ ℓ`. -/
theorem firstOrderEigenvalueShift_eq_conj_diag_of_diagonalizable
    {A C P : Matrix (Fin N) (Fin N) K} {d : Fin N → K}
    (hP : IsUnit P.det) (hdiag : P⁻¹ * A * P = Matrix.diagonal d) (hd : Function.Injective d)
    (ℓ : Fin N) : firstOrderEigenvalueShift A C (d ℓ) = (P⁻¹ * C * P) ℓ ℓ := by
  rw [← firstOrderEigenvalueShift_conj hP A C (d ℓ), hdiag,
    firstOrderEigenvalueShift_diagonal hd (P⁻¹ * C * P) ℓ]

/-- Explicit `N = 2` formula for `firstOrderEigenvalueShift A C μ`. -/
theorem firstOrderEigenvalueShift_fin_two (A C : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    firstOrderEigenvalueShift A C μ =
      ((C 0 0 + C 1 1) * μ + A 0 1 * C 1 0 - A 1 1 * C 0 0 + A 1 0 * C 0 1 - A 0 0 * C 1 1) /
        (2 * μ - (A 0 0 + A 1 1)) := by
  have hr2 : firstOrderMinorSum A C 2 =
      A 0 0 * C 1 1 + A 1 1 * C 0 0 - A 0 1 * C 1 0 - A 1 0 * C 0 1 := by
    rw [firstOrderMinorSum_self_dim, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, minorEntry, Matrix.det_unique, Fin.default_eq_zero,
      Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succAbove,
      Fin.castSucc_zero, Fin.lt_def, Fin.val_zero, Fin.val_one]
    norm_num; ring
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [firstOrderEigenvalueShift, eval_derivative_charpoly_fin_two, Matrix.trace_fin_two, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    firstOrderMinorSum_one, Matrix.trace_fin_two, hr2, Nat.reduceSub, pow_one, pow_zero]
  ring

/-- Explicit 12-term expression for the second perturbed minor sum `r_{2,1}` of `3 × 3` matrices. -/
def r21Fin3 {R : Type*} [CommRing R] (A C : Matrix (Fin 3) (Fin 3) R) : R :=
  A 1 1 * C 2 2 + A 2 2 * C 1 1 - A 1 2 * C 2 1 - A 2 1 * C 1 2 +
    A 0 0 * C 2 2 + A 2 2 * C 0 0 - A 0 2 * C 2 0 - A 2 0 * C 0 2 +
    A 0 0 * C 1 1 + A 1 1 * C 0 0 - A 0 1 * C 1 0 - A 1 0 * C 0 1

/-- Unfolding identity for `r21Fin3`. -/
theorem r21Fin3_def {R : Type*} [CommRing R] (A C : Matrix (Fin 3) (Fin 3) R) :
    r21Fin3 A C =
      A 1 1 * C 2 2 + A 2 2 * C 1 1 - A 1 2 * C 2 1 - A 2 1 * C 1 2 +
        A 0 0 * C 2 2 + A 2 2 * C 0 0 - A 0 2 * C 2 0 - A 2 0 * C 0 2 +
        A 0 0 * C 1 1 + A 1 1 * C 0 0 - A 0 1 * C 1 0 - A 1 0 * C 0 1 := by rfl

/-- For `3 × 3` matrices `A, C`, `firstOrderMinorSum A C 2` equals `r21Fin3 A C`. -/
theorem firstOrderMinorSum_fin_three_two {R : Type*} [CommRing R]
    (A C : Matrix (Fin 3) (Fin 3) R) : firstOrderMinorSum A C 2 = r21Fin3 A C := by
  rw [firstOrderMinorSum, principalMinorSum_fin_three_two, sum_minorEntry_diag_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, r21Fin3]
  have hexpand : ∀ a₁ b₁ a₂ b₂ : R,
      ((Polynomial.C a₁ + Polynomial.X * Polynomial.C b₁) *
          (Polynomial.C a₂ + Polynomial.X * Polynomial.C b₂)).coeff 1 =
        a₁ * b₂ + a₂ * b₁ := fun a₁ b₁ a₂ b₂ ↦ by
    have hpoly :
        (Polynomial.C a₁ + Polynomial.X * Polynomial.C b₁) *
            (Polynomial.C a₂ + Polynomial.X * Polynomial.C b₂) =
          Polynomial.C (a₁ * a₂) + Polynomial.C (a₁ * b₂ + a₂ * b₁) * Polynomial.X +
            Polynomial.C (b₁ * b₂) * Polynomial.X ^ 2 := by simp only [map_add, map_mul]; ring
    rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
      Polynomial.coeff_C_mul_X, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]; simp
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, hexpand]; ring

/-- For `3 × 3` matrices `A, C`, `firstOrderMinorSum A C 3` equals the signed cofactor sum against
`minorEntry A i j`. -/
theorem firstOrderMinorSum_fin_three_three {R : Type*} [CommRing R]
    (A C : Matrix (Fin 3) (Fin 3) R) :
    firstOrderMinorSum A C 3 =
      ∑ i : Fin 3, ∑ j : Fin 3, (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * C i j * minorEntry A i j :=
  firstOrderMinorSum_self_dim A C

/-- Explicit `N = 3` formula for `firstOrderEigenvalueShift A C μ`. -/
theorem firstOrderEigenvalueShift_fin_three (A C : Matrix (Fin 3) (Fin 3) K) (μ : K) :
    firstOrderEigenvalueShift A C μ =
      (C.trace * μ ^ 2 - r21Fin3 A C * μ +
          ∑ i : Fin 3, ∑ j : Fin 3, (-1 : K) ^ ((i : ℕ) + (j : ℕ)) * C i j * minorEntry A i j) /
        (3 * μ ^ 2 - 2 * A.trace * μ + ∑ i : Fin 3, minorEntry A i i) := by
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [firstOrderEigenvalueShift, eval_derivative_charpoly_fin_three, hIcc]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    firstOrderMinorSum_one, firstOrderMinorSum_fin_three_two, firstOrderMinorSum_fin_three_three,
    Nat.reduceSub, pow_one, pow_zero]
  ring

end FirstOrderEigenvalueShift

/-! ### 4. Analytic Perturbation and Long-Wavelength Asymptotic Expansion -/

section AnalyticPerturbation

variable {N : ℕ}

/-- Chain-rule differentiation identity for a differentiable root curve `μ_curve : 𝕜 → 𝕜` of the
perturbed characteristic polynomial `(A + δ • C).charpoly` at `δ = 0`. -/
theorem firstOrder_charpoly_chain_rule {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (A C : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ} {μ_curve : 𝕜 → 𝕜} {μ₁ : 𝕜}
    (hμ0 : μ_curve 0 = algebraMap ℝ 𝕜 μ) (hderiv : HasDerivAt μ_curve μ₁ 0)
    (hroot : ∀ᶠ δ in nhds (0 : 𝕜),
      ((A.map (algebraMap ℝ 𝕜) + δ • C.map (algebraMap ℝ 𝕜)).charpoly).eval (μ_curve δ) = 0) :
    μ₁ * (Polynomial.derivative (A.map (algebraMap ℝ 𝕜)).charpoly).eval (algebraMap ℝ 𝕜 μ) +
        ∑ i ∈ Finset.Icc 1 N,
          (-1 : 𝕜) ^ i * algebraMap ℝ 𝕜 (firstOrderMinorSum A C i) *
            (algebraMap ℝ 𝕜 μ) ^ (N - i) = 0 := by
  let A𝕜 : Matrix (Fin N) (Fin N) 𝕜 := A.map (algebraMap ℝ 𝕜)
  let C𝕜 : Matrix (Fin N) (Fin N) 𝕜 := C.map (algebraMap ℝ 𝕜)
  let g : 𝕜 → 𝕜 := fun δ ↦ ((A𝕜 + δ • C𝕜).charpoly).eval (μ_curve δ)
  have hg_zero : HasDerivAt g 0 0 :=
    (hasDerivAt_const (0 : 𝕜) (0 : 𝕜)).congr_of_eventuallyEq hroot
  have hg_decomp :
      g = fun δ ↦
        A𝕜.charpoly.eval (μ_curve δ) +
          ∑ i ∈ Finset.range (N + 1),
            (-1 : 𝕜) ^ i * (principalMinorSum (A𝕜 + δ • C𝕜) i - principalMinorSum A𝕜 i) *
              (μ_curve δ) ^ (N - i) := by
    ext δ; simp only [g, eval_charpoly_eq_sum_principalMinorSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_main :
      HasDerivAt (fun δ ↦ A𝕜.charpoly.eval (μ_curve δ))
        (μ₁ * (Polynomial.derivative A𝕜.charpoly).eval (algebraMap ℝ 𝕜 μ)) 0 := by
    have hcomp := HasDerivAt.comp (0 : 𝕜) (A𝕜.charpoly.hasDerivAt (μ_curve 0)) hderiv
    rwa [hμ0, mul_comm] at hcomp
  have hd_sum :
      HasDerivAt
        (fun δ : 𝕜 ↦ ∑ i ∈ Finset.range (N + 1),
          (-1 : 𝕜) ^ i * (principalMinorSum (A𝕜 + δ • C𝕜) i - principalMinorSum A𝕜 i) *
            (μ_curve δ) ^ (N - i))
        (∑ i ∈ Finset.range (N + 1),
          (-1 : 𝕜) ^ i * firstOrderMinorSum A𝕜 C𝕜 i * (algebraMap ℝ 𝕜 μ) ^ (N - i))
        (0 : 𝕜) := by
    refine HasDerivAt.fun_sum (𝕜 := 𝕜) (u := Finset.range (N + 1)) fun i _ ↦ ?_
    have hf₁ :
        HasDerivAt (fun δ : 𝕜 ↦ (-1 : 𝕜) ^ i * (principalMinorSum (A𝕜 + δ • C𝕜) i -
            principalMinorSum A𝕜 i))
          ((-1 : 𝕜) ^ i * firstOrderMinorSum A𝕜 C𝕜 i) (0 : 𝕜) :=
      ((hasDerivAt_principalMinorSum_zero_field A𝕜 C𝕜 i).sub_const
        (principalMinorSum A𝕜 i)).const_mul ((-1 : 𝕜) ^ i)
    have hf₂ : HasDerivAt (fun δ : 𝕜 ↦ (μ_curve δ) ^ (N - i))
        (((N - i : ℕ) : 𝕜) * (μ_curve 0) ^ (N - i - 1) * μ₁) (0 : 𝕜) := hderiv.pow (N - i)
    have hmul := hf₁.fun_mul hf₂
    rw [show (-1 : 𝕜) ^ i * (principalMinorSum (A𝕜 + (0 : 𝕜) • C𝕜) i -
        principalMinorSum A𝕜 i) = 0 by simp, zero_mul, add_zero, hμ0] at hmul
    exact hmul
  have hg_deriv :
      HasDerivAt g
        (μ₁ * (Polynomial.derivative A𝕜.charpoly).eval (algebraMap ℝ 𝕜 μ) +
          ∑ i ∈ Finset.Icc 1 N,
            (-1 : 𝕜) ^ i * algebraMap ℝ 𝕜 (firstOrderMinorSum A C i) *
              (algebraMap ℝ 𝕜 μ) ^ (N - i)) 0 := by
    rw [hg_decomp]
    convert hd_main.add hd_sum using 1
    rw [sum_range_firstOrderMinorSum_eq_sum_Icc A𝕜 C𝕜 (algebraMap ℝ 𝕜 μ)]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by simp [A𝕜, C𝕜, firstOrderMinorSum_map])
  exact hg_deriv.unique hg_zero

/-- Any differentiable eigenvalue curve `μ_curve : 𝕜 → 𝕜` of `A + δ • C` through a simple real
root `μ` of `A.charpoly` has derivative `algebraMap ℝ 𝕜 (firstOrderEigenvalueShift A C μ)` at `0`.
-/
theorem eigenvalue_curve_deriv_eq_firstOrderEigenvalueShift {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (A C : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ} {μ_curve : 𝕜 → 𝕜} {μ₁ : 𝕜}
    (hμ0 : μ_curve 0 = algebraMap ℝ 𝕜 μ) (hderiv : HasDerivAt μ_curve μ₁ 0)
    (hroot : ∀ᶠ δ in nhds (0 : 𝕜),
      ((A.map (algebraMap ℝ 𝕜) + δ • C.map (algebraMap ℝ 𝕜)).charpoly).eval (μ_curve δ) = 0)
    (hsep : (Polynomial.derivative A.charpoly).eval μ ≠ 0) :
    μ₁ = algebraMap ℝ 𝕜 (firstOrderEigenvalueShift A C μ) := by
  have hchain := firstOrder_charpoly_chain_rule A C hμ0 hderiv hroot
  have hderiv_map :
      (Polynomial.derivative (A.map (algebraMap ℝ 𝕜)).charpoly).eval (algebraMap ℝ 𝕜 μ) =
        algebraMap ℝ 𝕜 ((Polynomial.derivative A.charpoly).eval μ) := by
    rw [Matrix.charpoly_map, Polynomial.derivative_map, Polynomial.eval_map_apply]
  have hsep_𝕜 : algebraMap ℝ 𝕜 ((Polynomial.derivative A.charpoly).eval μ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℝ 𝕜) (algebraMap ℝ 𝕜).injective).mpr hsep
  rw [hderiv_map] at hchain
  rw [firstOrderEigenvalueShift, map_mul, map_neg, map_div₀, map_one, map_sum]
  simp only [map_mul, map_pow, map_neg, map_one]
  apply mul_right_cancel₀ hsep_𝕜
  calc
    μ₁ * algebraMap ℝ 𝕜 ((Polynomial.derivative A.charpoly).eval μ) =
        -(∑ i ∈ Finset.Icc 1 N,
          (-1 : 𝕜) ^ i * algebraMap ℝ 𝕜 (firstOrderMinorSum A C i) *
            (algebraMap ℝ 𝕜 μ) ^ (N - i)) := by linear_combination hchain
    _ = _ := by field_simp [hsep_𝕜]

private lemma hasStrictFDerivAt_perturbed_charpoly_eval
    (Aℂ Cℂ : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    ∃ L : (ℂ × ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun q : ℂ × ℂ ↦ ((Aℂ + q.1 • Cℂ).charpoly).eval q.2) L (0, μ) ∧
      ∀ z : ℂ, L (0, z) = z * (Polynomial.derivative Aℂ.charpoly).eval μ := by
  let p : ℕ → ℂ[X] := fun i ↦
    principalMinorSum (Aℂ.map Polynomial.C + (Polynomial.X : ℂ[X]) • Cℂ.map Polynomial.C) i
  have hF_eq :
      (fun q : ℂ × ℂ ↦ ((Aℂ + q.1 • Cℂ).charpoly).eval q.2) =
        fun q : ℂ × ℂ ↦
          Aℂ.charpoly.eval q.2 +
            ∑ i ∈ Finset.range (N + 1),
              (-1 : ℂ) ^ i * ((p i).eval q.1 - principalMinorSum Aℂ i) * q.2 ^ (N - i) := by
    ext q; simp only [p, eval_principalMinorSum_perturbed, eval_charpoly_eq_sum_principalMinorSum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let dP : ℂ := (Polynomial.derivative Aℂ.charpoly).eval μ
  let L_main : (ℂ × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ dP).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hF_main : HasStrictFDerivAt (fun q : ℂ × ℂ ↦ Aℂ.charpoly.eval q.2) L_main (0, μ) :=
    HasStrictFDerivAt.comp ((0 : ℂ), μ) (Aℂ.charpoly.hasStrictDerivAt μ).hasStrictFDerivAt
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
  let L_term : ℕ → (ℂ × ℂ) →L[ℂ] ℂ := fun i ↦
    (μ ^ (N - i)) •
      ((ContinuousLinearMap.toSpanSingleton ℂ
        ((-1 : ℂ) ^ i * (Polynomial.derivative (p i)).eval 0)).comp
        (ContinuousLinearMap.fst ℂ ℂ ℂ))
  have hF_sum :
      HasStrictFDerivAt
        (fun q : ℂ × ℂ ↦ ∑ i ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ i * ((p i).eval q.1 - principalMinorSum Aℂ i) * q.2 ^ (N - i))
        (∑ i ∈ Finset.range (N + 1), L_term i) (0, μ) := by
    refine HasStrictFDerivAt.fun_sum (𝕜 := ℂ) (u := Finset.range (N + 1)) fun i _ ↦ ?_
    have h1d :
        HasStrictDerivAt (fun δ : ℂ ↦ (-1 : ℂ) ^ i * ((p i).eval δ - principalMinorSum Aℂ i))
          ((-1 : ℂ) ^ i * (Polynomial.derivative (p i)).eval 0) 0 :=
      HasStrictDerivAt.const_mul ((-1 : ℂ) ^ i)
        (((p i).hasStrictDerivAt 0).sub_const (principalMinorSum Aℂ i))
    have hg₁ :
        HasStrictFDerivAt
          (fun q : ℂ × ℂ ↦ (-1 : ℂ) ^ i * ((p i).eval q.1 - principalMinorSum Aℂ i))
          ((ContinuousLinearMap.toSpanSingleton ℂ
              ((-1 : ℂ) ^ i * (Polynomial.derivative (p i)).eval 0)).comp
            (ContinuousLinearMap.fst ℂ ℂ ℂ))
          (0, μ) :=
      HasStrictFDerivAt.comp ((0 : ℂ), μ)
        (g := fun δ : ℂ ↦ (-1 : ℂ) ^ i * ((p i).eval δ - principalMinorSum Aℂ i))
        h1d.hasStrictFDerivAt (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt
    have hg₂ :
        HasStrictFDerivAt (fun q : ℂ × ℂ ↦ q.2 ^ (N - i))
          ((ContinuousLinearMap.toSpanSingleton ℂ
              (((N - i : ℕ) : ℂ) * μ ^ (N - i - 1))).comp
            (ContinuousLinearMap.snd ℂ ℂ ℂ))
          (0, μ) :=
      HasStrictFDerivAt.comp ((0 : ℂ), μ)
        (hasStrictDerivAt_pow (N - i) μ).hasStrictFDerivAt
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
    have hmul := HasStrictFDerivAt.fun_mul (𝕜 := ℂ) (𝔸' := ℂ) hg₁ hg₂
    rw [show (-1 : ℂ) ^ i * ((p i).eval (0 : ℂ) - principalMinorSum Aℂ i) = 0 by
      simp [p, eval_principalMinorSum_perturbed], zero_smul, zero_add] at hmul
    exact hmul
  refine ⟨L_main + ∑ i ∈ Finset.range (N + 1), L_term i, ?_, fun z ↦ ?_⟩
  · rw [hF_eq]; exact hF_main.add hF_sum
  · simp [dP, L_main, L_term, ContinuousLinearMap.toSpanSingleton_apply]

/-- Existence of a local differentiable complex eigenvalue branch `branch : ℂ → ℂ` of
`A + δ • C` through a simple real eigenvalue `μ` of `A`, with derivative
`firstOrderEigenvalueShift A C μ` at `δ = 0`. -/
theorem exists_differentiable_eigenvalue_branch (A C : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ}
    (hroot : A.charpoly.IsRoot μ)
    (hsep : (Polynomial.derivative A.charpoly).eval μ ≠ 0) :
    ∃ (branch : ℂ → ℂ) (r : ℝ),
      0 < r ∧
      branch 0 = (μ : ℂ) ∧
      (∀ δ : ℂ, ‖δ‖ < r →
        branch δ ∈ spectrum ℂ (A.map Complex.ofReal + δ • C.map Complex.ofReal)) ∧
      HasDerivAt branch ((firstOrderEigenvalueShift A C μ : ℝ) : ℂ) 0 := by
  let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map (algebraMap ℝ ℂ)
  let Cℂ : Matrix (Fin N) (Fin N) ℂ := C.map (algebraMap ℝ ℂ)
  have hAℂ : A.map Complex.ofReal = Aℂ := by ext j k; rfl
  have hCℂ : C.map Complex.ofReal = Cℂ := by ext j k; rfl
  let F : ℂ × ℂ → ℂ := fun q ↦ ((Aℂ + q.1 • Cℂ).charpoly).eval q.2
  let dP : ℂ := (Polynomial.derivative Aℂ.charpoly).eval (μ : ℂ)
  have hdP_ne : dP ≠ 0 := by
    have hdP_eq : dP = algebraMap ℝ ℂ ((Polynomial.derivative A.charpoly).eval μ) := by
      change (Polynomial.derivative Aℂ.charpoly).eval (algebraMap ℝ ℂ μ) = _
      simp only [Aℂ, Matrix.charpoly_map, Polynomial.derivative_map, Polynomial.eval_map_apply]
    rw [hdP_eq]
    exact (map_ne_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mpr hsep
  obtain ⟨L, hF_strict, hL_snd⟩ := hasStrictFDerivAt_perturbed_charpoly_eval Aℂ Cℂ (μ : ℂ)
  have hL_range : L.range = ⊤ := LinearMap.range_eq_top.mpr fun w ↦
    ⟨(0, w / dP), by change L (0, w / dP) = w; rw [hL_snd, div_mul_cancel₀ w hdP_ne]⟩
  let R_proj : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
  have hR_range : R_proj.range = ⊤ := LinearMap.range_eq_top.mpr fun w ↦ ⟨(w, 0), rfl⟩
  have hcompl : IsCompl L.ker R_proj.ker := by
    refine IsCompl.of_eq ?_ ?_
    · rw [Submodule.eq_bot_iff]
      rintro ⟨dδ, dz⟩ ⟨hL0, hR0⟩
      change R_proj (dδ, dz) = 0 at hR0
      simp only [R_proj, ContinuousLinearMap.coe_fst'] at hR0; subst hR0
      change L (0, dz) = 0 at hL0
      rw [hL_snd, mul_eq_zero] at hL0
      exact Prod.ext rfl (hL0.resolve_right hdP_ne)
    · rw [Submodule.eq_top_iff']
      rintro ⟨dδ, dz⟩
      refine Submodule.mem_sup.mpr
        ⟨(dδ, -(L (dδ, 0) / dP)), ?_, (0, dz + L (dδ, 0) / dP), rfl, by ext <;> simp⟩
      change L (dδ, -(L (dδ, 0) / dP)) = 0
      have hsplit : ((dδ, -(L (dδ, 0) / dP)) : ℂ × ℂ) = (dδ, 0) + (0, -(L (dδ, 0) / dP)) := by
        ext <;> simp
      rw [hsplit, map_add, hL_snd, neg_mul, div_mul_cancel₀ _ hdP_ne, add_neg_cancel]
  let φ : ImplicitFunctionData ℂ (ℂ × ℂ) ℂ ℂ :=
    { leftFun := F, leftDeriv := L, rightFun := R_proj, rightDeriv := R_proj, pt := (0, (μ : ℂ)),
      hasStrictFDerivAt_leftFun := hF_strict,
      hasStrictFDerivAt_rightFun := R_proj.hasStrictFDerivAt,
      range_leftDeriv := hL_range, range_rightDeriv := hR_range, isCompl_ker := hcompl }
  have hF_pt : φ.leftFun φ.pt = 0 := by
    change ((Aℂ + (0 : ℂ) • Cℂ).charpoly).eval (algebraMap ℝ ℂ μ) = 0
    rw [zero_smul, add_zero]
    simp only [Aℂ, Matrix.charpoly_map, Polynomial.eval_map_apply, hroot.eq_zero, map_zero]
  have hR_pt : φ.rightFun φ.pt = 0 := rfl
  let branch : ℂ → ℂ := fun δ ↦ (φ.implicitFunction 0 δ).2
  have hbranch0 : branch 0 = (μ : ℂ) := by
    have hpt : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt := by
      simpa [ImplicitFunctionData.implicitFunction_apply,
        ImplicitFunctionData.toOpenPartialHomeomorph_apply] using
        φ.toOpenPartialHomeomorph.left_inv φ.pt_mem_toOpenPartialHomeomorph_source
    rw [hF_pt, hR_pt] at hpt; exact congr_arg Prod.snd hpt
  have hev_prod : ∀ᶠ δ : ℂ in nhds 0, φ.prodFun (φ.implicitFunction 0 δ) = (0, δ) := by
    have h0 : φ.prodFun φ.pt = (0, 0) := by
      rw [ImplicitFunctionData.prodFun_apply, hF_pt, hR_pt]
    have htend : Tendsto (fun δ : ℂ ↦ ((0 : ℂ), δ)) (nhds 0) (nhds (φ.prodFun φ.pt)) := by
      rw [h0]; exact (continuous_const.prodMk continuous_id).tendsto 0
    exact htend.eventually φ.prodFun_implicitFunction
  have hev_root : ∀ᶠ δ : ℂ in nhds 0, ((Aℂ + δ • Cℂ).charpoly).eval (branch δ) = 0 := by
    refine hev_prod.mono fun δ hδ ↦ ?_
    rw [ImplicitFunctionData.prodFun_apply] at hδ
    have hfst : F (φ.implicitFunction 0 δ) = 0 := congr_arg Prod.fst hδ
    have hpair : φ.implicitFunction 0 δ = (δ, branch δ) := Prod.ext (congr_arg Prod.snd hδ) rfl
    rwa [hpair] at hfst
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev_root
  have hdiff_imp : DifferentiableAt ℂ (φ.implicitFunction 0) 0 := by
    simpa [hF_pt, hR_pt] using φ.differentiableAt_implicitFunction
  have hderiv_raw : HasDerivAt branch (deriv branch 0) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).differentiableAt.comp 0 hdiff_imp).hasDerivAt
  have hderiv_val : deriv branch 0 = ((firstOrderEigenvalueShift A C μ : ℝ) : ℂ) :=
    eigenvalue_curve_deriv_eq_firstOrderEigenvalueShift A C hbranch0 hderiv_raw hev_root hsep
  refine ⟨branch, r, hr_pos, hbranch0, fun δ hδ ↦ ?_, hderiv_val ▸ hderiv_raw⟩
  rw [hAℂ, hCℂ, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
  exact hr_ball (by simpa [dist_zero_right] using hδ)

/-- Factorization of the dispersion matrix `-i k A - k^2 C = (-i k) • (A + (-i k) • C)`. -/
theorem dispersion_matrix_factorization (A C : Matrix (Fin N) (Fin N) ℝ) (k : ℝ) :
    -((Complex.I * (k : ℂ)) • A.map Complex.ofReal) - ((k : ℂ) ^ 2) • C.map Complex.ofReal =
      (-Complex.I * (k : ℂ)) •
        (A.map Complex.ofReal + (-Complex.I * (k : ℂ)) • C.map Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : (-Complex.I * (k : ℂ)) * (-Complex.I * (k : ℂ)) = -((k : ℂ) ^ 2) := by
    calc
      (-Complex.I * (k : ℂ)) * (-Complex.I * (k : ℂ)) = Complex.I ^ 2 * (k : ℂ) ^ 2 := by ring
      _ = -((k : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  calc
    -(Complex.I * (k : ℂ) * A.map Complex.ofReal i j) - (k : ℂ) ^ 2 * C.map Complex.ofReal i j
        = (-Complex.I * (k : ℂ)) * A.map Complex.ofReal i j +
            ((-Complex.I * (k : ℂ)) * (-Complex.I * (k : ℂ))) * C.map Complex.ofReal i j := by
          rw [hI]; ring
    _ = (-Complex.I * (k : ℂ)) *
          (A.map Complex.ofReal i j + (-Complex.I * (k : ℂ)) * C.map Complex.ofReal i j) := by
        ring

private lemma smul_mem_spectrum_matrix {M : Matrix (Fin N) (Fin N) ℂ}
    {z : ℂ} (hz : z ∈ spectrum ℂ M) (c : ℂ) : c * z ∈ spectrum ℂ (c • M) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hz ⊢
  have hmat :
      Matrix.scalar (Fin N) (c * z) - c • M = c • (Matrix.scalar (Fin N) z - M) := by
    ext i j; by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, hz, mul_zero]

/-- Small-wavenumber long-wavelength asymptotic expansion of an eigenvalue branch `ω_branch` of
`Ω(k) = -i k A - k^2 C` near `k = 0`:
`ω_branch k = -i μ k - firstOrderEigenvalueShift A C μ * k^2 + o(k^2)`, and
`((ω_branch k).re) / k^2 → -firstOrderEigenvalueShift A C μ` as `k → 0` (`k ≠ 0`). -/
theorem exists_long_wavelength_dispersion_branch (A C : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ}
    (hroot : A.charpoly.IsRoot μ)
    (hsep : (Polynomial.derivative A.charpoly).eval μ ≠ 0) :
    ∃ (ω_branch : ℝ → ℂ) (k₀ : ℝ),
      0 < k₀ ∧
      ω_branch 0 = 0 ∧
      (∀ k : ℝ, |k| < k₀ →
        ω_branch k ∈ spectrum ℂ
          (-((Complex.I * (k : ℂ)) • A.map Complex.ofReal) -
            ((k : ℂ) ^ 2) • C.map Complex.ofReal)) ∧
      ((fun k : ℝ ↦
          ω_branch k -
            (-Complex.I * (μ : ℂ) * (k : ℂ) -
              ((firstOrderEigenvalueShift A C μ : ℝ) : ℂ) * (k : ℂ) ^ 2)) =o[nhds 0]
        (fun k : ℝ ↦ k ^ 2)) ∧
      Tendsto (fun k : ℝ ↦ (ω_branch k).re / k ^ 2) (nhdsWithin 0 {0}ᶜ)
        (nhds (-firstOrderEigenvalueShift A C μ)) := by
  obtain ⟨branch, r, hr_pos, hbranch0, hspec, hderiv⟩ :=
    exists_differentiable_eigenvalue_branch A C hroot hsep
  let δ_of : ℝ → ℂ := fun k ↦ -Complex.I * (k : ℂ)
  let ω_branch : ℝ → ℂ := fun k ↦ δ_of k * branch (δ_of k)
  have hω_spec : ∀ k : ℝ, |k| < r →
      ω_branch k ∈ spectrum ℂ
        (-((Complex.I * (k : ℂ)) • A.map Complex.ofReal) -
          ((k : ℂ) ^ 2) • C.map Complex.ofReal) := fun k hk ↦ by
    rw [dispersion_matrix_factorization]
    exact smul_mem_spectrum_matrix (hspec (δ_of k) (by simpa [δ_of, norm_mul] using hk)) (δ_of k)
  let μ₁ : ℝ := firstOrderEigenvalueShift A C μ
  have ho_branch :
      (fun δ : ℂ ↦ branch δ - (μ : ℂ) - δ * (μ₁ : ℂ)) =o[nhds (0 : ℂ)] (fun δ : ℂ ↦ δ) := by
    simpa [hbranch0, sub_zero, smul_eq_mul, sub_sub] using hderiv.isLittleO
  have htend_δ : Tendsto δ_of (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
    have hcont : Continuous δ_of := continuous_const.mul Complex.continuous_ofReal
    simpa [δ_of] using hcont.tendsto 0
  have ho_mul :
      (fun k : ℝ ↦ δ_of k * (branch (δ_of k) - (μ : ℂ) - δ_of k * (μ₁ : ℂ))) =o[nhds (0 : ℝ)]
        (fun k : ℝ ↦ δ_of k * δ_of k) :=
    (isBigO_refl δ_of (nhds 0)).mul_isLittleO (ho_branch.comp_tendsto htend_δ)
  have hlhs_eq :
      (fun k : ℝ ↦ δ_of k * (branch (δ_of k) - (μ : ℂ) - δ_of k * (μ₁ : ℂ))) =
        fun k : ℝ ↦
          ω_branch k - (-Complex.I * (μ : ℂ) * (k : ℂ) - (μ₁ : ℂ) * (k : ℂ) ^ 2) := by
    ext k; simp only [ω_branch, δ_of]
    have hI : (-Complex.I * (k : ℂ)) * (-Complex.I * (k : ℂ)) = -((k : ℂ) ^ 2) := by
      calc
        (-Complex.I * (k : ℂ)) * (-Complex.I * (k : ℂ)) = Complex.I ^ 2 * (k : ℂ) ^ 2 := by ring
        _ = -((k : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    calc
      (-Complex.I * (k : ℂ)) * (branch (-Complex.I * (k : ℂ)) - (μ : ℂ) -
          (-Complex.I * (k : ℂ)) * (μ₁ : ℂ))
          = (-Complex.I * (k : ℂ)) * branch (-Complex.I * (k : ℂ)) -
              (-Complex.I * (μ : ℂ) * (k : ℂ)) -
              ((-Complex.I * (k : ℂ)) * (-Complex.I * (k : ℂ))) * (μ₁ : ℂ) := by ring
      _ = (-Complex.I * (k : ℂ)) * branch (-Complex.I * (k : ℂ)) -
            (-Complex.I * (μ : ℂ) * (k : ℂ) - (μ₁ : ℂ) * (k : ℂ) ^ 2) := by rw [hI]; ring
  have ho_k2 :
      (fun k : ℝ ↦
          ω_branch k - (-Complex.I * (μ : ℂ) * (k : ℂ) - (μ₁ : ℂ) * (k : ℂ) ^ 2)) =o[nhds 0]
        (fun k : ℝ ↦ k ^ 2) := by
    rw [← hlhs_eq]
    refine ho_mul.trans_isBigO (isBigO_iff.mpr ⟨1, Eventually.of_forall fun k ↦ ?_⟩)
    simp [δ_of, norm_mul, sq]
  have ho_re :
      (fun k : ℝ ↦ (ω_branch k).re - (-μ₁ * k ^ 2)) =o[nhds 0] (fun k : ℝ ↦ k ^ 2) := by
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [ho_k2.bound hε] with k hk
    have hre_eq :
        (ω_branch k).re - (-μ₁ * k ^ 2) =
          (ω_branch k - (-Complex.I * (μ : ℂ) * (k : ℂ) - (μ₁ : ℂ) * (k : ℂ) ^ 2)).re := by
      simp [sq]
    rw [hre_eq, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hk
  have htend_re :
      Tendsto (fun k : ℝ ↦ (ω_branch k).re / k ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (-μ₁)) := by
    have htend_div0 :
        Tendsto (fun k : ℝ ↦ ((ω_branch k).re - (-μ₁ * k ^ 2)) / k ^ 2) (nhdsWithin 0 {0}ᶜ)
          (nhds 0) := ho_re.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
    have hadd := htend_div0.add (tendsto_const_nhds (x := -μ₁))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [sub_div, mul_div_cancel_right₀ (-μ₁) (pow_ne_zero 2 hk), sub_add_cancel]
  exact ⟨ω_branch, r, hr_pos, by simp [ω_branch, δ_of], hω_spec, ho_k2, htend_re⟩

end AnalyticPerturbation

end Papers.arxiv_2405_04214
