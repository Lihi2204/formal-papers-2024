module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Anguas, D. Barrios Rolanía, "New
   tools for the study of Bochner differential operators", arXiv:2410.07449 (v1),
   https://arxiv.org/abs/2410.07449. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2410_07449.Auxiliary

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bochner Differential Operators, Delta Sequences, and the Direct Spectral Problem

This module develops under standard Lean axioms the theory of Bochner differential operators,
their associated triangular $\delta_n^{(k)}$ sequences, and the direct spectral problem for monic
eigenpolynomial sequences.

Given an order-$N$ polynomial differential operator
$L = \sum_{i=0}^N a_i(x) \partial_x^i$ with $\deg(a_i) \le i$ over a commutative ring $R$,
the array $\delta_n^{(k)} = \sum_{i=k}^n \binom{n}{i} i!\, a_{i,i-k}$ converts
$L P_n = \lambda_n P_n$ into an upper-triangular coefficient system, forces
$\lambda_n = \delta_n^{(0)}$, expresses the coefficients of $P_n$ as upper-Hessenberg
determinants, yields finite-order recurrences for $\delta_n^{(k)}$ ($n > N$), and gives the
order-$2$ eigenvalue formula $\mu_n = -n(n-2)\mu_1 + \frac{n(n-1)}{2}\mu_2$.

## Main declarations

* `Papers.arxiv_2410_07449.BochnerOperator`, `BochnerOperator.toLinearMap`,
  `BochnerOperator.IsNormalized`, `BochnerOperator.shiftConst`.
* `Papers.arxiv_2410_07449.IsMonicDegSeq`, `BochnerOperator.IsEigenpolynomialSeq`,
  `Papers.arxiv_2410_07449.diffOpApply`, `Papers.arxiv_2410_07449.SatisfiesRecurrence`,
  `BochnerOperator.IsBispectralSeq`.
* `BochnerOperator.delta`, `BochnerOperator.factorial_mul_coeff_coeffPoly_eq_delta`.
* `BochnerOperator.coeff_toLinearMap`, `BochnerOperator.eigenEq_iff_delta_sum`,
  `BochnerOperator.eigenvalue_eq_delta_zero`, `BochnerOperator.canonicalEigenpoly`,
  `BochnerOperator.exists_unique_isEigenpolynomialSeq`.
* `BochnerOperator.coeffHessenbergMatrix`, `BochnerOperator.eigenpoly_coeff_eq_det_hessenberg`.
* `BochnerOperator.delta_eq_sum_of_gt`, `BochnerOperator.coroHessenbergMatrix`,
  `BochnerOperator.eigenpoly_coeff_eq_coro_det`.
* `BochnerOperator.eigenvalue_eq_sum_of_gt`, `BochnerOperator.eigenvalue_order_two_eq`.

## Source correspondence

* Section 1: `BochnerOperator`,
  `toLinearMap`, `IsMonicDegSeq`, `IsEigenpolynomialSeq`, `diffOpApply`, `SatisfiesRecurrence`,
  `IsBispectralSeq`.
* Section 3: `IsNormalized`,
  `shiftConst`, `delta`.
* Theorem 2: `coeff_toLinearMap`,
  `eigenEq_iff_delta_sum`, `eigenvalue_eq_delta_zero`.
* Theorem 3: `coeffHessenbergMatrix`,
  `eigenpoly_coeff_eq_det_hessenberg`.
* Theorem 4: `delta_eq_sum_of_gt`,
  `delta_eq_zero_of_gt_order`.
* Corollary 1: `coroHessenbergMatrix`, `eigenpoly_coeff_eq_coro_det`.
* Remark 1: `eigenvalue_eq_sum_of_gt`, `eigenvalue_order_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07449

open scoped Nat Polynomial

/-! ### Bochner Differential Operators and Monic Eigenpolynomials -/

private lemma iterate_derivative_add {R : Type*} [CommRing R] (P Q : R[X]) :
    ∀ i : ℕ, Polynomial.derivative^[i] (P + Q) =
      Polynomial.derivative^[i] P + Polynomial.derivative^[i] Q
  | 0 => rfl
  | i + 1 => by
    simp only [Function.iterate_succ_apply', Polynomial.derivative_add, iterate_derivative_add]

private lemma sum_Icc_zero_eq_add_sum_Icc_one {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → M) : (∑ i ∈ Finset.Icc 0 n, f i) = f 0 + ∑ i ∈ Finset.Icc 1 n, f i := by
  have hIcc : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp)]

/-- An order-`N` Bochner differential operator $L = \sum_{i=0}^N a_i(X) \partial_X^i$ on
`R[X]`, encoded by coefficient polynomials `coeffPoly i` satisfying `natDegree ≤ i` and
vanishing for `i > N`. -/
@[ext]
structure BochnerOperator (R : Type*) [CommRing R] (N : ℕ) where
  /-- Polynomial coefficient $a_i(X)$ of $\partial_X^i$. -/
  coeffPoly : ℕ → R[X]
  /-- Degree condition $\deg(a_i) \le i$. -/
  degree_coeffPoly_le : ∀ i : ℕ, (coeffPoly i).natDegree ≤ i
  /-- Order truncation $a_i = 0$ for $i > N$. -/
  coeffPoly_eq_zero_of_gt : ∀ i : ℕ, N < i → coeffPoly i = 0

namespace BochnerOperator

section Basic

variable {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)

/-- Coefficients of `L.coeffPoly i` vanish strictly above index `i`. -/
theorem coeff_coeffPoly_eq_zero_of_lt {i j : ℕ} (hij : i < j) : (L.coeffPoly i).coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((L.degree_coeffPoly_le i).trans_lt hij)

/-- Coefficients of `L.coeffPoly i` vanish for `i > N`. -/
theorem coeff_coeffPoly_eq_zero_of_gt {i j : ℕ} (hiN : N < i) : (L.coeffPoly i).coeff j = 0 := by
  rw [L.coeffPoly_eq_zero_of_gt i hiN, Polynomial.coeff_zero]

/-- The order-zero coefficient polynomial `L.coeffPoly 0` is a constant polynomial. -/
theorem coeffPoly_zero_eq_C : L.coeffPoly 0 = Polynomial.C ((L.coeffPoly 0).coeff 0) :=
  Polynomial.eq_C_of_natDegree_le_zero (L.degree_coeffPoly_le 0)

/-- The `R`-linear action of $L = \sum_{i=0}^N a_i(X) \partial_X^i$ on `R[X]`. -/
noncomputable def toLinearMap : R[X] →ₗ[R] R[X] where
  toFun Q := ∑ i ∈ Finset.range (N + 1), L.coeffPoly i * Polynomial.derivative^[i] Q
  map_add' Q₁ Q₂ := by simp only [iterate_derivative_add, mul_add, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [Polynomial.iterate_derivative_smul, Algebra.mul_smul_comm, Finset.smul_sum,
      RingHom.id_apply]

/-- Definitional expansion of `BochnerOperator.toLinearMap`. -/
theorem toLinearMap_def (Q : R[X]) :
    L.toLinearMap Q = ∑ i ∈ Finset.range (N + 1), L.coeffPoly i * Polynomial.derivative^[i] Q :=
  rfl

/-- Evaluation of `L.toLinearMap` at a polynomial `Q`. -/
@[simp, grind =]
theorem toLinearMap_apply (Q : R[X]) :
    L.toLinearMap Q = ∑ i ∈ Finset.range (N + 1), L.coeffPoly i * Polynomial.derivative^[i] Q :=
  rfl

/-- A Bochner operator preserves degree bounds: `natDegree (L.toLinearMap Q) ≤ natDegree Q`. -/
theorem natDegree_toLinearMap_le (Q : R[X]) : (L.toLinearMap Q).natDegree ≤ Q.natDegree := by
  rw [L.toLinearMap_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hi : Q.natDegree < i
  · rw [Polynomial.iterate_derivative_eq_zero hi, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := L.degree_coeffPoly_le i; have h2 := Polynomial.natDegree_iterate_derivative Q i
    omega

/-- Coefficients of `L.toLinearMap Q` vanish strictly above `Q.natDegree`. -/
theorem coeff_toLinearMap_eq_zero_of_natDegree_lt {Q : R[X]} {m : ℕ} (hm : Q.natDegree < m) :
    (L.toLinearMap Q).coeff m = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((L.natDegree_toLinearMap_le Q).trans_lt hm)

/-- A Bochner operator is normalized when its zeroth-order term vanishes: $a_0 = 0$. -/
def IsNormalized : Prop := L.coeffPoly 0 = 0

/-- Definitional characterization of `BochnerOperator.IsNormalized`. -/
theorem isNormalized_def : L.IsNormalized ↔ L.coeffPoly 0 = 0 := Iff.rfl

/-- Unfolding equivalence for `BochnerOperator.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff : L.IsNormalized ↔ L.coeffPoly 0 = 0 := Iff.rfl

/-- When `L` is normalized ($a_0 = 0$), its action reduces to $\sum_{i=1}^N a_i \partial_X^i$. -/
theorem toLinearMap_eq_sum_Icc_of_isNormalized (hL : L.IsNormalized) (Q : R[X]) :
    L.toLinearMap Q = ∑ i ∈ Finset.Icc 1 N, L.coeffPoly i * Polynomial.derivative^[i] Q := by
  rw [L.toLinearMap_apply, Nat.range_succ_eq_Icc_zero, sum_Icc_zero_eq_add_sum_Icc_one,
    L.isNormalized_iff.mp hL, zero_mul, zero_add]

/-- Constant-term shift $L - c \cdot \mathrm{id}$, subtracting `C c` from `coeffPoly 0`. -/
noncomputable def shiftConst (c : R) : BochnerOperator R N where
  coeffPoly i := if i = 0 then L.coeffPoly 0 - Polynomial.C c else L.coeffPoly i
  degree_coeffPoly_le i := by
    split_ifs with hi
    · subst hi; exact (Polynomial.natDegree_sub_le _ _).trans (by simp [L.degree_coeffPoly_le 0])
    · exact L.degree_coeffPoly_le i
  coeffPoly_eq_zero_of_gt i hi := by
    split_ifs with hi0
    · omega
    · exact L.coeffPoly_eq_zero_of_gt i hi

/-- Coefficient polynomials of `BochnerOperator.shiftConst`. -/
@[simp, grind =]
theorem shiftConst_coeffPoly (c : R) (i : ℕ) :
    (L.shiftConst c).coeffPoly i =
      if i = 0 then L.coeffPoly 0 - Polynomial.C c else L.coeffPoly i := rfl

/-- Shifting a Bochner operator by `c` subtracts `C c * Q` from its action. -/
theorem toLinearMap_shiftConst (c : R) (Q : R[X]) :
    (L.shiftConst c).toLinearMap Q = L.toLinearMap Q - Polynomial.C c * Q := by
  rw [toLinearMap_apply, toLinearMap_apply, Nat.range_succ_eq_Icc_zero,
    sum_Icc_zero_eq_add_sum_Icc_one, sum_Icc_zero_eq_add_sum_Icc_one]
  have hrest :
      ∑ i ∈ Finset.Icc 1 N, (L.shiftConst c).coeffPoly i * Polynomial.derivative^[i] Q =
        ∑ i ∈ Finset.Icc 1 N, L.coeffPoly i * Polynomial.derivative^[i] Q :=
    Finset.sum_congr rfl fun i hi => by
      have hi0 : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
      simp [hi0]
  rw [hrest]
  simp only [shiftConst_coeffPoly, ↓reduceIte, Function.iterate_zero, id_eq, sub_mul]; ring

/-- Shifting by `(L.coeffPoly 0).coeff 0` normalizes `L`. -/
theorem isNormalized_shiftConst : (L.shiftConst ((L.coeffPoly 0).coeff 0)).IsNormalized := by
  simp [isNormalized_iff, ← L.coeffPoly_zero_eq_C]

end Basic

end BochnerOperator

/-- A sequence `P : ℕ → R[X]` is monic degree-graded if each `P n` is monic of `natDegree = n`.
-/
def IsMonicDegSeq {R : Type*} [CommRing R] (P : ℕ → R[X]) : Prop :=
  ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n

section MonicSeq

variable {R : Type*} [CommRing R] {P : ℕ → R[X]}

/-- Definitional characterization of `IsMonicDegSeq`. -/
theorem isMonicDegSeq_def :
    IsMonicDegSeq P ↔ ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n := Iff.rfl

/-- Unfolding equivalence for `IsMonicDegSeq`. -/
@[simp, grind =]
theorem isMonicDegSeq_iff :
    IsMonicDegSeq P ↔ ∀ n : ℕ, (P n).Monic ∧ (P n).natDegree = n := Iff.rfl

/-- Every term in a monic degree-graded sequence is monic. -/
theorem IsMonicDegSeq.monic (hP : IsMonicDegSeq P) (n : ℕ) : (P n).Monic := (hP n).1

/-- Every term `P n` in a monic degree-graded sequence has `natDegree = n`. -/
theorem IsMonicDegSeq.natDegree (hP : IsMonicDegSeq P) (n : ℕ) : (P n).natDegree = n := (hP n).2

/-- The degree-`n` coefficient of `P n` in a monic degree-graded sequence is `1`. -/
theorem IsMonicDegSeq.coeff_self (hP : IsMonicDegSeq P) (n : ℕ) : (P n).coeff n = 1 := by
  have h1 : (P n).leadingCoeff = 1 := (hP.monic n).leadingCoeff
  rwa [Polynomial.leadingCoeff, hP.natDegree n] at h1

/-- Coefficients of `P n` vanish strictly above degree `n`. -/
theorem IsMonicDegSeq.coeff_of_lt (hP : IsMonicDegSeq P) {n s : ℕ} (hns : n < s) :
    (P n).coeff s = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((hP.natDegree n).symm ▸ hns)

/-- The zeroth polynomial `P 0` of a monic degree-graded sequence is `1`. -/
theorem IsMonicDegSeq.zero_eq_one (hP : IsMonicDegSeq P) : P 0 = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero (hP.natDegree 0), hP.coeff_self 0, map_one]

end MonicSeq

namespace BochnerOperator

section EigenAndBispectral

variable {R : Type*} [CommRing R] {N : ℕ}

/-- `P : ℕ → R[X]` is an eigenpolynomial sequence of `L` with eigenvalues `μ : ℕ → R` if `P` is
monic degree-graded and `L.toLinearMap (P n) = C (μ n) * P n` for all `n`. -/
def IsEigenpolynomialSeq (L : BochnerOperator R N) (P : ℕ → R[X]) (μ : ℕ → R) : Prop :=
  IsMonicDegSeq P ∧ ∀ n : ℕ, L.toLinearMap (P n) = Polynomial.C (μ n) * P n

/-- Definitional characterization of `BochnerOperator.IsEigenpolynomialSeq`. -/
theorem isEigenpolynomialSeq_def (L : BochnerOperator R N) (P : ℕ → R[X]) (μ : ℕ → R) :
    L.IsEigenpolynomialSeq P μ ↔
      IsMonicDegSeq P ∧ ∀ n : ℕ, L.toLinearMap (P n) = Polynomial.C (μ n) * P n := Iff.rfl

/-- Unfolding equivalence for `BochnerOperator.IsEigenpolynomialSeq`. -/
@[simp, grind =]
theorem isEigenpolynomialSeq_iff (L : BochnerOperator R N) (P : ℕ → R[X]) (μ : ℕ → R) :
    L.IsEigenpolynomialSeq P μ ↔
      IsMonicDegSeq P ∧ ∀ n : ℕ, L.toLinearMap (P n) = Polynomial.C (μ n) * P n := Iff.rfl

/-- Monic degree-graded property from `BochnerOperator.IsEigenpolynomialSeq`. -/
theorem IsEigenpolynomialSeq.isMonicDegSeq {L : BochnerOperator R N} {P : ℕ → R[X]} {μ : ℕ → R}
    (hP : L.IsEigenpolynomialSeq P μ) : IsMonicDegSeq P := hP.1

/-- Eigenvalue equation from `BochnerOperator.IsEigenpolynomialSeq`. -/
theorem IsEigenpolynomialSeq.eigenEq {L : BochnerOperator R N} {P : ℕ → R[X]} {μ : ℕ → R}
    (hP : L.IsEigenpolynomialSeq P μ) (n : ℕ) :
    L.toLinearMap (P n) = Polynomial.C (μ n) * P n := hP.2 n

/-- Shifting `L` by `c` shifts all eigenvalues by `-c`. -/
theorem isEigenpolynomialSeq_shiftConst {L : BochnerOperator R N} {P : ℕ → R[X]} {μ : ℕ → R}
    (c : R) (hP : L.IsEigenpolynomialSeq P μ) :
    (L.shiftConst c).IsEigenpolynomialSeq P (fun n => μ n - c) :=
  ⟨hP.1, fun n => by rw [toLinearMap_shiftConst, hP.2 n, map_sub]; ring⟩

/-- Normalized ($a_0 = 0$) equivalence of `IsEigenpolynomialSeq` with $\sum_{i=1}^N a_i
\partial_X^i P_n = \mu_n P_n$. -/
theorem isEigenpolynomialSeq_iff_sum_Icc_of_isNormalized {L : BochnerOperator R N}
    (hL : L.IsNormalized) (P : ℕ → R[X]) (μ : ℕ → R) :
    L.IsEigenpolynomialSeq P μ ↔
      IsMonicDegSeq P ∧
        ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 N, L.coeffPoly i * Polynomial.derivative^[i] (P n) =
          Polynomial.C (μ n) * P n := by
  simp only [isEigenpolynomialSeq_iff, L.toLinearMap_eq_sum_Icc_of_isNormalized hL]

end EigenAndBispectral

end BochnerOperator

/-- Action of the `(p + 2)`-term difference operator `J(n)` on `P`:
`J(n) P_n = ∑_{k = max(0, n - p)}^n α_{n,k} P_k + P_{n+1}` with zero-padded $P_{-j} = 0$. -/
noncomputable def diffOpApply {R : Type*} [CommRing R] (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X])
    (n : ℕ) : R[X] :=
  (∑ k ∈ Finset.Icc (n - p) n, Polynomial.C (α n k) * P k) + P (n + 1)

/-- The `(p + 2)`-term recurrence relation on `P : ℕ → R[X]` with `P 0 = 1` and zero-padded
negative-index terms $P_{-1} = \cdots = P_{-p} = 0$. -/
def SatisfiesRecurrence {R : Type*} [CommRing R] (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) : Prop :=
  P 0 = 1 ∧
    ∀ n : ℕ, (∑ k ∈ Finset.Ico (n - p) n, Polynomial.C (α n k) * P k) +
      (Polynomial.C (α n n) - Polynomial.X) * P n + P (n + 1) = 0

section Recurrence

variable {R : Type*} [CommRing R]

/-- Definitional equation for `diffOpApply`. -/
theorem diffOpApply_def (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) (n : ℕ) :
    diffOpApply p α P n =
      (∑ k ∈ Finset.Icc (n - p) n, Polynomial.C (α n k) * P k) + P (n + 1) := rfl

/-- Unfolding evaluation of `diffOpApply`. -/
@[simp, grind =]
theorem diffOpApply_apply (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) (n : ℕ) :
    diffOpApply p α P n =
      (∑ k ∈ Finset.Icc (n - p) n, Polynomial.C (α n k) * P k) + P (n + 1) := rfl

/-- Equivalence between `diffOpApply` and the integer-indexed sum from `(n : ℤ) - p` to `n` for
any `ℤ`-extension `P_int` vanishing on negative indices. -/
theorem diffOpApply_eq_sum_int (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X])
    (α_int : ℤ → ℤ → R) (P_int : ℤ → R[X])
    (hα : ∀ n k : ℕ, α_int (n : ℤ) (k : ℤ) = α n k)
    (hP_nonneg : ∀ k : ℕ, P_int (k : ℤ) = P k)
    (hP_neg : ∀ k : ℤ, k < 0 → P_int k = 0) (n : ℕ) :
    diffOpApply p α P n =
      (∑ k ∈ Finset.Icc ((n : ℤ) - (p : ℤ)) (n : ℤ),
        Polynomial.C (α_int (n : ℤ) k) * P_int k) + P (n + 1) := by
  rw [diffOpApply_apply]; congr 1
  refine Finset.sum_of_injOn (Nat.cast : ℕ → ℤ) (fun _ _ _ _ h => Nat.cast_injective h)
    (fun k hk => by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega) ?_
    (fun k _ => by rw [hα n k, hP_nonneg k])
  intro z hz hnz; simp only [Finset.mem_Icc] at hz
  have hzneg : z < 0 := by
    by_contra hnonneg
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp hnonneg)
    exact hnz ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  rw [hP_neg z hzneg, mul_zero]

/-- Definitional characterization of `SatisfiesRecurrence`. -/
theorem satisfiesRecurrence_def (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) :
    SatisfiesRecurrence p α P ↔
      P 0 = 1 ∧
        ∀ n : ℕ, (∑ k ∈ Finset.Ico (n - p) n, Polynomial.C (α n k) * P k) +
          (Polynomial.C (α n n) - Polynomial.X) * P n + P (n + 1) = 0 := Iff.rfl

/-- Unfolding equivalence for `SatisfiesRecurrence`. -/
@[simp, grind =]
theorem satisfiesRecurrence_iff (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) :
    SatisfiesRecurrence p α P ↔
      P 0 = 1 ∧
        ∀ n : ℕ, (∑ k ∈ Finset.Ico (n - p) n, Polynomial.C (α n k) * P k) +
          (Polynomial.C (α n n) - Polynomial.X) * P n + P (n + 1) = 0 := Iff.rfl

/-- Equivalence between `SatisfiesRecurrence` and `diffOpApply p α P n = X * P n`. -/
theorem satisfiesRecurrence_iff_diffOpApply (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) :
    SatisfiesRecurrence p α P ↔
      P 0 = 1 ∧ ∀ n : ℕ, diffOpApply p α P n = Polynomial.X * P n := by
  rw [satisfiesRecurrence_iff]
  refine and_congr_right fun _ => forall_congr' fun n => ?_
  rw [diffOpApply_apply, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_succ_top (Nat.sub_le n p)]
  constructor <;> intro h <;> linear_combination h

end Recurrence

/-- `P` solves the bispectral problem for Bochner operator `L` and `(p + 2)`-term difference
operator `(p, α)` if `L.IsEigenpolynomialSeq P μ ∧ SatisfiesRecurrence p α P`. -/
def BochnerOperator.IsBispectralSeq {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)
    (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) (μ : ℕ → R) : Prop :=
  L.IsEigenpolynomialSeq P μ ∧ SatisfiesRecurrence p α P

namespace BochnerOperator

/-- Definitional characterization of `BochnerOperator.IsBispectralSeq`. -/
theorem isBispectralSeq_def {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)
    (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) (μ : ℕ → R) :
    L.IsBispectralSeq p α P μ ↔ L.IsEigenpolynomialSeq P μ ∧ SatisfiesRecurrence p α P := Iff.rfl

/-- Unfolding equivalence for `BochnerOperator.IsBispectralSeq`. -/
@[simp, grind =]
theorem isBispectralSeq_iff {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)
    (p : ℕ) (α : ℕ → ℕ → R) (P : ℕ → R[X]) (μ : ℕ → R) :
    L.IsBispectralSeq p α P μ ↔ L.IsEigenpolynomialSeq P μ ∧ SatisfiesRecurrence p α P := Iff.rfl

/-! ### Associated Delta Sequence and Theorem 1 Bridge -/

section Delta

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Associated sequence $\delta_n^{(k)} = \sum_{i=k}^n \binom{n}{i} i!\, a_{i,i-k}$ for $k \le n$
(and $0$ for $k > n$) attached to `L`. -/
def delta (L : BochnerOperator R N) (n k : ℕ) : R :=
  if k ≤ n then
    ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (i.factorial : R) * (L.coeffPoly i).coeff (i - k)
  else 0

/-- Definitional equation for `BochnerOperator.delta`. -/
theorem delta_def (L : BochnerOperator R N) (n k : ℕ) :
    L.delta n k =
      if k ≤ n then
        ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (i.factorial : R) * (L.coeffPoly i).coeff (i - k)
      else 0 := rfl

/-- Explicit expansion of `L.delta n k` when `k ≤ n`. -/
theorem delta_of_le (L : BochnerOperator R N) {n k : ℕ} (hkn : k ≤ n) :
    L.delta n k =
      ∑ i ∈ Finset.Icc k n,
        (n.choose i : R) * (i.factorial : R) * (L.coeffPoly i).coeff (i - k) := by
  rw [delta_def]; split_ifs; rfl

/-- Vanishing of `L.delta n k` when `n < k`. -/
@[simp, grind =]
theorem delta_of_gt (L : BochnerOperator R N) {n k : ℕ} (hnk : n < k) : L.delta n k = 0 := by
  rw [delta_def]
  split_ifs with h
  · exact absurd h (Nat.not_le.mpr hnk)
  · rfl

/-- Vanishing of `L.delta n k` when `N < k`. -/
@[simp, grind =]
theorem delta_eq_zero_of_order_lt (L : BochnerOperator R N) {k : ℕ} (hN : N < k) (n : ℕ) :
    L.delta n k = 0 := by
  by_cases hkn : k ≤ n
  · rw [L.delta_of_le hkn]
    exact Finset.sum_eq_zero fun i hi => by
      rw [L.coeff_coeffPoly_eq_zero_of_gt (lt_of_lt_of_le hN (Finset.mem_Icc.mp hi).1), mul_zero]
  · exact L.delta_of_gt (Nat.lt_of_not_ge hkn)

/-- Truncated sum representation of `L.delta n k` with upper bound `min n N`. -/
theorem delta_eq_sum_Icc_min (L : BochnerOperator R N) {n k : ℕ} (hkn : k ≤ n) :
    L.delta n k =
      ∑ i ∈ Finset.Icc k (min n N),
        (n.choose i : R) * (i.factorial : R) * (L.coeffPoly i).coeff (i - k) := by
  rw [L.delta_of_le hkn]
  exact (Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n N)) fun i hi hni => by
    rw [Finset.mem_Icc] at hi hni; rw [L.coeff_coeffPoly_eq_zero_of_gt (by omega), mul_zero]).symm

/-- Value of `L.delta 0 0` is `(L.coeffPoly 0).coeff 0`. -/
theorem delta_zero_zero (L : BochnerOperator R N) :
    L.delta 0 0 = (L.coeffPoly 0).coeff 0 := by simp [L.delta_of_le le_rfl]

/-- Diagonal value `L.delta n n = n! * (L.coeffPoly n).coeff 0`. -/
@[simp, grind =]
theorem delta_self (L : BochnerOperator R N) (n : ℕ) :
    L.delta n n = (n.factorial : R) * (L.coeffPoly n).coeff 0 := by simp [L.delta_of_le le_rfl]

/-- For a normalized operator (`coeffPoly 0 = 0`), `L.delta 0 0 = 0`. -/
theorem delta_zero_of_isNormalized {L : BochnerOperator R N} (hL : L.IsNormalized) :
    L.delta 0 0 = 0 := by rw [delta_zero_zero, L.isNormalized_iff.mp hL, Polynomial.coeff_zero]

/-- For a normalized operator, `L.delta n 0` starts summation at `i = 1`. -/
theorem delta_zero_eq_sum_Icc_one_of_isNormalized {L : BochnerOperator R N} (hL : L.IsNormalized)
    (n : ℕ) :
    L.delta n 0 =
      ∑ i ∈ Finset.Icc 1 n, (n.choose i : R) * (i.factorial : R) * (L.coeffPoly i).coeff i := by
  rw [L.delta_of_le (Nat.zero_le n), sum_Icc_zero_eq_add_sum_Icc_one]
  simp [L.isNormalized_iff.mp hL]

/-- Shifting `L` by `c` shifts `L.delta n 0` by `-c` and preserves `L.delta n k` for `k ≥ 1`. -/
@[simp, grind =]
theorem delta_shiftConst (L : BochnerOperator R N) (c : R) (n k : ℕ) :
    (L.shiftConst c).delta n k = if k = 0 then L.delta n 0 - c else L.delta n k := by
  split_ifs with hk0
  · subst hk0
    rw [delta_of_le _ (Nat.zero_le n), delta_of_le _ (Nat.zero_le n),
      sum_Icc_zero_eq_add_sum_Icc_one, sum_Icc_zero_eq_add_sum_Icc_one]
    have hrest :
        ∑ i ∈ Finset.Icc 1 n,
            (n.choose i : R) * (i.factorial : R) *
              ((L.shiftConst c).coeffPoly i).coeff (i - 0) =
          ∑ i ∈ Finset.Icc 1 n,
            (n.choose i : R) * (i.factorial : R) * (L.coeffPoly i).coeff (i - 0) :=
      Finset.sum_congr rfl fun i hi => by
        have hi0 : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
        simp [hi0]
    rw [hrest]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, mul_one, Nat.sub_self,
      shiftConst_coeffPoly, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Nat.sub_zero]
    ring
  · by_cases hkn : k ≤ n
    · rw [delta_of_le _ hkn, delta_of_le _ hkn]
      exact Finset.sum_congr rfl fun i hi => by
        have hi0 : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
        simp [hi0]
    · rw [delta_of_gt _ (Nat.lt_of_not_ge hkn), delta_of_gt _ (Nat.lt_of_not_ge hkn)]

/-- Triangular inversion relating `(L.coeffPoly n).coeff (n - k)` and `L.delta i k` for `k ≤ n`.
-/
theorem factorial_mul_coeff_coeffPoly_eq_delta (L : BochnerOperator R N) {n k : ℕ}
    (hkn : k ≤ n) :
    (n.factorial : R) * (L.coeffPoly n).coeff (n - k) =
      ∑ i ∈ Finset.Icc k n, (n.choose i : R) * (-1 : R) ^ (n - i) * L.delta i k :=
  ((delta_eq_iff_factorial_mul_coeff_eq (fun i j => (L.coeffPoly i).coeff j) L.delta).mp
    (fun _ _ hjm => L.delta_of_le hjm)) n k hkn

end Delta

/-! ### Theorem 2: Action Coefficients, Eigenvalue Identity, and Canonical Eigenpolynomials -/

section Theorem2

variable {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)

private lemma sum_delta_mul_coeff_eq_min {n : ℕ} {P_n : R[X]} (hdeg : P_n.natDegree ≤ n)
    (j : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), L.delta (n - (j + 1) + k) k * P_n.coeff (n - (j + 1) + k) =
      ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
        L.delta (n - (j + 1) + k) k * P_n.coeff (n - (j + 1) + k) := by
  have h1 :
      ∑ k ∈ Finset.Ico 1 (N + 1), L.delta (n - (j + 1) + k) k * P_n.coeff (n - (j + 1) + k) =
        ∑ k ∈ Finset.Ico 1 (min N (j + 1) + 1),
          L.delta (n - (j + 1) + k) k * P_n.coeff (n - (j + 1) + k) :=
    (Finset.sum_subset (Finset.Ico_subset_Ico_right
      (Nat.add_le_add_right (min_le_left N (j + 1)) 1)) fun k hk hnk => by
        rw [Finset.mem_Ico] at hk hnk
        have hlt : P_n.natDegree < n - (j + 1) + k := lt_of_le_of_lt hdeg (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]).symm
  rw [h1, Finset.Ico_add_one_right_eq_Icc]

/-- Exact coefficient formula for `(L.toLinearMap Q).coeff m` in terms of `L.delta`. -/
theorem coeff_toLinearMap (Q : R[X]) (m : ℕ) :
    (L.toLinearMap Q).coeff m =
      ∑ k ∈ Finset.range (N + 1), L.delta (m + k) k * Q.coeff (m + k) := by
  have hL :
      (L.toLinearMap Q).coeff m =
        ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if k ≤ i ∧ i ≤ m + k then
            ((m + k).choose i : R) * (i.factorial : R) *
              (L.coeffPoly i).coeff (i - k) * Q.coeff (m + k)
          else 0 := by
    rw [L.toLinearMap_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrewrite :
        (∑ r ∈ Finset.range (m + 1),
            (L.coeffPoly i).coeff r * (Polynomial.derivative^[i] Q).coeff (m - r)) =
          ∑ r ∈ Finset.filter (fun r => r ≤ i) (Finset.range (m + 1)),
            ((m - r + i).choose i : R) * (i.factorial : R) *
              (L.coeffPoly i).coeff r * Q.coeff (m - r + i) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun r => r ≤ i)]
      have hzero :
          (∑ r ∈ Finset.filter (fun r => ¬r ≤ i) (Finset.range (m + 1)),
              (L.coeffPoly i).coeff r * (Polynomial.derivative^[i] Q).coeff (m - r)) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [L.coeff_coeffPoly_eq_zero_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2),
            zero_mul]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun r _ => by
        rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul,
          Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; ring
    rw [hrewrite, ← Finset.sum_filter (fun k => k ≤ i ∧ i ≤ m + k)]
    refine Finset.sum_nbij' (fun r => i - r) (fun k => i - k)
      (fun r hr => by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
      (fun k hk => by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun r hr => by simp only [Finset.mem_filter] at hr; omega)
      (fun k hk => by simp only [Finset.mem_filter] at hk; omega)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        rw [show i - (i - r) = r by omega, show m + (i - r) = m - r + i by omega])
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter (fun i => k ≤ i ∧ i ≤ m + k)]
  have hflt :
      Finset.filter (fun i => k ≤ i ∧ i ≤ m + k) (Finset.range (N + 1)) =
        Finset.Icc k (min (m + k) N) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hflt, ← Finset.sum_mul, ← L.delta_eq_sum_Icc_min (Nat.le_add_left k m)]

/-- Equivalence of `L.toLinearMap P_n = C (μ_n) * P_n` with the upper-triangular `delta`
system when `P_n.natDegree ≤ n`. -/
theorem eigenEq_iff_delta_sum {n : ℕ} {P_n : R[X]} (hdeg : P_n.natDegree ≤ n) (μ_n : R) :
    L.toLinearMap P_n = Polynomial.C μ_n * P_n ↔
      ∀ m ≤ n, ∑ k ∈ Finset.range (N + 1), L.delta (m + k) k * P_n.coeff (m + k) =
        μ_n * P_n.coeff m := by
  rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  refine ⟨fun h m _ => by have hm := h m; rwa [L.coeff_toLinearMap, Polynomial.coeff_C_mul] at hm,
    fun h m => ?_⟩
  rw [L.coeff_toLinearMap, Polynomial.coeff_C_mul]
  by_cases hm : m ≤ n
  · exact h m hm
  · have hnm : P_n.natDegree < m := lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hm)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnm, mul_zero]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hnm (Nat.le_add_right m k)),
        mul_zero]

/-- Normalized ($a_0 = 0$) equivalence of `IsEigenpolynomialSeq` with the `delta` system. -/
theorem isEigenpolynomialSeq_iff_delta_sum_of_isNormalized (_hL : L.IsNormalized)
    (P : ℕ → R[X]) (μ : ℕ → R) :
    L.IsEigenpolynomialSeq P μ ↔
      IsMonicDegSeq P ∧
        ∀ n : ℕ, ∀ m ≤ n,
          ∑ k ∈ Finset.range (N + 1), L.delta (m + k) k * (P n).coeff (m + k) =
            μ n * (P n).coeff m := by
  rw [isEigenpolynomialSeq_iff]
  exact and_congr_right fun hP => forall_congr' fun n =>
    L.eigenEq_iff_delta_sum (hP.natDegree n).le (μ n)

/-- Eigenvalue identification $\mu_n = \delta_n^{(0)}$ for any eigenpolynomial sequence of `L`.
-/
theorem eigenvalue_eq_delta_zero {P : ℕ → R[X]} {μ : ℕ → R}
    (hP : L.IsEigenpolynomialSeq P μ) (n : ℕ) : μ n = L.delta n 0 := by
  have heq := congrArg (fun Q : R[X] => Q.coeff n) (hP.eigenEq n)
  rw [L.coeff_toLinearMap, Polynomial.coeff_C_mul, hP.isMonicDegSeq.coeff_self n, mul_one,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)] at heq
  have htail : ∑ k ∈ Finset.Ico 1 (N + 1), L.delta (n + k) k * (P n).coeff (n + k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [hP.isMonicDegSeq.coeff_of_lt (by have := (Finset.mem_Ico.mp hk).1; omega), mul_zero]
  rw [htail, add_zero, add_zero, hP.isMonicDegSeq.coeff_self n, mul_one] at heq
  exact heq.symm

/-- For an operator with an eigenpolynomial sequence, normalization ($a_0 = 0$) iff $\mu_0 = 0$.
-/
theorem isNormalized_iff_eigenvalue_zero {P : ℕ → R[X]} {μ : ℕ → R}
    (hP : L.IsEigenpolynomialSeq P μ) : L.IsNormalized ↔ μ 0 = 0 := by
  rw [L.eigenvalue_eq_delta_zero hP 0, delta_zero_zero, isNormalized_iff]
  exact ⟨fun h => by rw [h, Polynomial.coeff_zero],
    fun h => by rw [L.coeffPoly_zero_eq_C, h, map_zero]⟩

/-- If `L` is normalized and $\delta_n^{(0)} \neq 0$ for some $n \ge 1$, then $a_{i,i} \neq 0$
for some $1 \le i \le N$. -/
theorem exists_coeff_coeffPoly_diag_ne_zero_of_isNormalized (hL : L.IsNormalized)
    (hδ : ∃ n : ℕ, 1 ≤ n ∧ L.delta n 0 ≠ 0) :
    ∃ i ∈ Finset.Icc 1 N, (L.coeffPoly i).coeff i ≠ 0 := by
  by_contra hnone; push Not at hnone; rcases hδ with ⟨n, _, hn⟩; apply hn
  rw [L.delta_zero_eq_sum_Icc_one_of_isNormalized hL n]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi1 := (Finset.mem_Icc.mp hi).1
  by_cases hiN : i ≤ N
  · rw [hnone i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩), mul_zero]
  · rw [L.coeff_coeffPoly_eq_zero_of_gt (Nat.lt_of_not_ge hiN), mul_zero]

end Theorem2

section CanonicalEigen

variable {K : Type*} [Field K] {N : ℕ} (L : BochnerOperator K N)

/-- Reverse-indexed coefficients `b_{n, n - i}` defined recursively from the upper-triangular
`delta` system (with `b_{n, n} = 1`). -/
noncomputable def canonicalEigenRevCoeff (n : ℕ) : ℕ → K
  | 0 => 1
  | i + 1 =>
    (∑ k ∈ (Finset.Icc 1 (min N (i + 1))).attach,
        L.delta (n - (i + 1) + k.1) k.1 * canonicalEigenRevCoeff n (i + 1 - k.1)) /
      (L.delta n 0 - L.delta (n - (i + 1)) 0)
termination_by i => i
decreasing_by have hk := (Finset.mem_Icc.mp k.2).1; omega

/-- Base value `canonicalEigenRevCoeff L n 0 = 1`. -/
@[simp, grind =]
theorem canonicalEigenRevCoeff_zero (n : ℕ) : L.canonicalEigenRevCoeff n 0 = 1 := by
  rw [canonicalEigenRevCoeff]

/-- Recursive step for `canonicalEigenRevCoeff L n (i + 1)`. -/
theorem canonicalEigenRevCoeff_succ (n i : ℕ) :
    L.canonicalEigenRevCoeff n (i + 1) =
      (∑ k ∈ Finset.Icc 1 (min N (i + 1)),
          L.delta (n - (i + 1) + k) k * L.canonicalEigenRevCoeff n (i + 1 - k)) /
        (L.delta n 0 - L.delta (n - (i + 1)) 0) := by
  rw [canonicalEigenRevCoeff, Finset.sum_attach
    (f := fun k => L.delta (n - (i + 1) + k) k * L.canonicalEigenRevCoeff n (i + 1 - k))]

/-- Canonical monic degree-`n` candidate eigenpolynomial built from `canonicalEigenRevCoeff`. -/
noncomputable def canonicalEigenpoly (n : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (L.canonicalEigenRevCoeff n (n - j)) * Polynomial.X ^ j

/-- Definitional expansion of `BochnerOperator.canonicalEigenpoly`. -/
theorem canonicalEigenpoly_def (n : ℕ) :
    L.canonicalEigenpoly n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (L.canonicalEigenRevCoeff n (n - j)) * Polynomial.X ^ j := rfl

/-- Coefficient evaluation for `canonicalEigenpoly L n`. -/
@[simp, grind =]
theorem coeff_canonicalEigenpoly (n m : ℕ) :
    (L.canonicalEigenpoly n).coeff m =
      if m ≤ n then L.canonicalEigenRevCoeff n (n - m) else 0 := by
  rw [canonicalEigenpoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hmn
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; simp [hjm.symm]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm
  · exact Finset.sum_eq_zero fun j hj => by
      have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); simp [show m ≠ j by omega]

/-- `canonicalEigenpoly` forms a monic degree-graded polynomial sequence. -/
theorem isMonicDegSeq_canonicalEigenpoly : IsMonicDegSeq L.canonicalEigenpoly := by
  intro n
  have hdeg : (L.canonicalEigenpoly n).natDegree ≤ n := by
    rw [canonicalEigenpoly_def]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hcn : (L.canonicalEigenpoly n).coeff n = 1 := by simp
  have hnat : (L.canonicalEigenpoly n).natDegree = n :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
  exact ⟨by simp only [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcn], hnat⟩

/-- Uniqueness of reverse-indexed coefficients for any eigenpolynomial sequence with distinct
eigenvalues up to `n`. -/
theorem eigenpoly_coeff_eq_canonicalEigenRevCoeff {P : ℕ → K[X]} {μ : ℕ → K}
    (hP : L.IsEigenpolynomialSeq P μ) {n : ℕ} (hμ : ∀ m < n, μ n ≠ μ m) :
    ∀ i ≤ n, (P n).coeff (n - i) = L.canonicalEigenRevCoeff n i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [hP.isMonicDegSeq.coeff_self n]
    | succ j =>
      have heig := (L.eigenEq_iff_delta_sum (hP.isMonicDegSeq.natDegree n).le (μ n)).mp
        (hP.eigenEq n) (n - (j + 1)) (Nat.sub_le n (j + 1))
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), add_zero,
        L.sum_delta_mul_coeff_eq_min (hP.isMonicDegSeq.natDegree n).le j] at heig
      have hμ_eq := L.eigenvalue_eq_delta_zero hP (n - (j + 1))
      have hμn_eq := L.eigenvalue_eq_delta_zero hP n
      have hsum :
          ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
              L.delta (n - (j + 1) + k) k * (P n).coeff (n - (j + 1) + k) =
            ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
              L.delta (n - (j + 1) + k) k * L.canonicalEigenRevCoeff n (j + 1 - k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [Finset.mem_Icc] at hk
          rw [show n - (j + 1) + k = n - (j + 1 - k) by omega, ih (j + 1 - k) (by omega) (by omega)]
      have hne : L.delta n 0 - L.delta (n - (j + 1)) 0 ≠ 0 := by
        rw [← hμn_eq, ← hμ_eq]; exact sub_ne_zero.mpr (hμ (n - (j + 1)) (by omega))
      rw [canonicalEigenRevCoeff_succ, eq_div_iff hne]
      rw [hsum, hμn_eq] at heig; linear_combination -heig

/-- Under $\delta_m^{(0)} \neq \delta_n^{(0)}$ for $m < n$, `canonicalEigenpoly` is the unique
monic degree-graded eigenpolynomial sequence of `L`. -/
theorem exists_unique_isEigenpolynomialSeq
    (hδ : ∀ n m : ℕ, m < n → L.delta n 0 ≠ L.delta m 0) :
    ∃! P : ℕ → K[X], ∃ μ : ℕ → K, L.IsEigenpolynomialSeq P μ := by
  refine ⟨L.canonicalEigenpoly, ⟨fun n => L.delta n 0, L.isMonicDegSeq_canonicalEigenpoly, ?_⟩, ?_⟩
  · intro n
    rw [L.eigenEq_iff_delta_sum (L.isMonicDegSeq_canonicalEigenpoly.natDegree n).le (L.delta n 0)]
    intro m hmn
    obtain ⟨i, hi, rfl⟩ : ∃ i ≤ n, m = n - i := ⟨n - m, Nat.sub_le n m, by omega⟩
    cases i with
    | zero =>
      rw [Nat.sub_zero, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), add_zero]
      have htail : ∑ k ∈ Finset.Ico 1 (N + 1),
          L.delta (n + k) k * (L.canonicalEigenpoly n).coeff (n + k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [L.isMonicDegSeq_canonicalEigenpoly.coeff_of_lt
            (by have := (Finset.mem_Ico.mp hk).1; omega), mul_zero]
      rw [htail, add_zero, L.isMonicDegSeq_canonicalEigenpoly.coeff_self n, mul_one]
    | succ j =>
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), add_zero,
        L.sum_delta_mul_coeff_eq_min (L.isMonicDegSeq_canonicalEigenpoly.natDegree n).le j]
      have hsub :
          ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
              L.delta (n - (j + 1) + k) k * (L.canonicalEigenpoly n).coeff (n - (j + 1) + k) =
            ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
              L.delta (n - (j + 1) + k) k * L.canonicalEigenRevCoeff n (j + 1 - k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [Finset.mem_Icc] at hk
          have hle : n - (j + 1) + k ≤ n := by omega
          simp [hle, show n - (n - (j + 1) + k) = j + 1 - k by omega]
      have hne : L.delta n 0 - L.delta (n - (j + 1)) 0 ≠ 0 :=
        sub_ne_zero.mpr (hδ n (n - (j + 1)) (by omega))
      have hmul := (eq_div_iff hne).mp (L.canonicalEigenRevCoeff_succ n j)
      rw [hsub]
      simp only [coeff_canonicalEigenpoly, Nat.sub_le, ↓reduceIte,
        show n - (n - (j + 1)) = j + 1 by omega]
      linear_combination -hmul
  · rintro P ⟨μ, hP⟩; funext n; ext m
    by_cases hmn : m ≤ n
    · simp only [coeff_canonicalEigenpoly, hmn, ↓reduceIte]
      have hrev := L.eigenpoly_coeff_eq_canonicalEigenRevCoeff hP
        (fun k hk => by
          rw [L.eigenvalue_eq_delta_zero hP n, L.eigenvalue_eq_delta_zero hP k]; exact hδ n k hk)
        (n - m) (Nat.sub_le n m)
      rwa [show n - (n - m) = m by omega] at hrev
    · simp only [coeff_canonicalEigenpoly, hmn, ↓reduceIte]
      exact hP.isMonicDegSeq.coeff_of_lt (Nat.lt_of_not_ge hmn)

end CanonicalEigen

/-! ### Theorem 3: Upper-Hessenberg Determinant Formula for Eigenpolynomial Coefficients -/

section Theorem3

variable {K : Type*} [Field K] {N : ℕ} (L : BochnerOperator K N)

/-- The `i × i` unit-subdiagonal upper-Hessenberg matrix for eigenpolynomial coefficient
$b_{n,n-i}$, with `(r, c)` entry $\delta_{n-r}^{(c-r+1)} / (\mu_n - \mu_{n-1-c})$ for $r \le c$
and $-1$ on the subdiagonal $r = c + 1$. -/
noncomputable def coeffHessenbergMatrix (μ : ℕ → K) (n i : ℕ) : Matrix (Fin i) (Fin i) K :=
  Matrix.unitHessenbergColMatrix
    (fun c r => L.delta (n - r) (c - r + 1) / (μ n - μ (n - 1 - c))) i

/-- Definitional equation for `BochnerOperator.coeffHessenbergMatrix`. -/
theorem coeffHessenbergMatrix_def (μ : ℕ → K) (n i : ℕ) :
    L.coeffHessenbergMatrix μ n i =
      Matrix.unitHessenbergColMatrix
        (fun c r => L.delta (n - r) (c - r + 1) / (μ n - μ (n - 1 - c))) i := rfl

/-- Entrywise evaluation of `BochnerOperator.coeffHessenbergMatrix`. -/
@[simp, grind =]
theorem coeffHessenbergMatrix_apply (μ : ℕ → K) (n : ℕ) {i : ℕ} (r c : Fin i) :
    L.coeffHessenbergMatrix μ n i r c =
      if (r : ℕ) ≤ c then L.delta (n - r) (c - r + 1) / (μ n - μ (n - 1 - c))
      else if (r : ℕ) = (c : ℕ) + 1 then -1 else 0 := by
  rw [coeffHessenbergMatrix_def, Matrix.unitHessenbergColMatrix_apply]

/-- `BochnerOperator.coeffHessenbergMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_coeffHessenbergMatrix (μ : ℕ → K) (n i : ℕ) :
    (L.coeffHessenbergMatrix μ n i).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_unitHessenbergColMatrix _ i

/-- Leading principal submatrix stability for `BochnerOperator.coeffHessenbergMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_coeffHessenbergMatrix (μ : ℕ → K) (n : ℕ) {k i : ℕ} (h : k ≤ i) :
    (L.coeffHessenbergMatrix μ n i).submatrix (Fin.castLE h) (Fin.castLE h) =
      L.coeffHessenbergMatrix μ n k :=
  Matrix.submatrix_castLE_unitHessenbergColMatrix _ h

/-- Determinant formula for eigenpolynomial coefficients when $\mu_n \neq \mu_m$ ($m < n$):
`(P n).coeff (n - i) = (L.coeffHessenbergMatrix μ n i).det` for `i ≤ n`. -/
theorem eigenpoly_coeff_eq_det_hessenberg {P : ℕ → K[X]} {μ : ℕ → K}
    (hP : L.IsEigenpolynomialSeq P μ) {n i : ℕ} (hin : i ≤ n) (hμ : ∀ m < n, μ n ≠ μ m) :
    (P n).coeff (n - i) = (L.coeffHessenbergMatrix μ n i).det := by
  rw [coeffHessenbergMatrix_def]; symm
  refine Matrix.det_unitHessenbergColMatrix_eq_of_rec_one
    (u := fun j => (P n).coeff (n - j)) (by simp [hP.isMonicDegSeq.coeff_self n]) ?_
  intro j hj
  have heig := (L.eigenEq_iff_delta_sum (hP.isMonicDegSeq.natDegree n).le (μ n)).mp
    (hP.eigenEq n) (n - (j + 1)) (Nat.sub_le n (j + 1))
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), add_zero,
    L.sum_delta_mul_coeff_eq_min (hP.isMonicDegSeq.natDegree n).le j] at heig
  have hμ_eq := L.eigenvalue_eq_delta_zero hP (n - (j + 1))
  have hsum :
      ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
          L.delta (n - (j + 1) + k) k * (P n).coeff (n - (j + 1) + k) =
        ∑ r ∈ Finset.range (j + 1), L.delta (n - r) (j - r + 1) * (P n).coeff (n - r) := by
    have hcut :
        ∑ k ∈ Finset.Icc 1 (min N (j + 1)),
            L.delta (n - (j + 1) + k) k * (P n).coeff (n - (j + 1) + k) =
          ∑ k ∈ Finset.Icc 1 (j + 1),
            L.delta (n - (j + 1) + k) k * (P n).coeff (n - (j + 1) + k) :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right N (j + 1))) fun k hk hnk => by
        rw [Finset.mem_Icc] at hk hnk; rw [L.delta_eq_zero_of_order_lt (by omega), zero_mul]
    rw [hcut]
    refine Finset.sum_nbij' (fun k => j + 1 - k) (fun r => j - r + 1)
      (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun r hr => by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
      (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
      (fun r hr => by rw [Finset.mem_range] at hr; omega)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk
        rw [show n - (j + 1) + k = n - (j + 1 - k) by omega, show j - (j + 1 - k) + 1 = k by omega])
  have hne : μ n - μ (n - (j + 1)) ≠ 0 := sub_ne_zero.mpr (hμ (n - (j + 1)) (by omega))
  rw [← hμ_eq, hsum] at heig
  have hdiv :
      (P n).coeff (n - (j + 1)) =
        (∑ r ∈ Finset.range (j + 1), L.delta (n - r) (j - r + 1) * (P n).coeff (n - r)) /
          (μ n - μ (n - (j + 1))) :=
    (eq_div_iff hne).mpr (by linear_combination -heig)
  rw [hdiv, div_eq_mul_inv, Finset.sum_mul, show n - (j + 1) = n - 1 - j by omega]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Global-injectivity form of the upper-Hessenberg coefficient determinant formula. -/
theorem eigenpoly_coeff_eq_det_hessenberg_of_injective {P : ℕ → K[X]} {μ : ℕ → K}
    (hP : L.IsEigenpolynomialSeq P μ) (hμ : Function.Injective μ) {n i : ℕ} (hin : i ≤ n) :
    (P n).coeff (n - i) = (L.coeffHessenbergMatrix μ n i).det :=
  L.eigenpoly_coeff_eq_det_hessenberg hP hin fun _ hm => hμ.ne hm.ne'

end Theorem3

/-! ### Theorem 4 and Corollary 1: Finite-Order Delta Recurrence and Reduced Determinants -/

section Theorem4

variable {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)

/-- Finite-order recurrence for $\delta_n^{(k)}$ ($n \ge N + 1$):
$\delta_n^{(k)} = \sum_{i=k}^N (-1)^{N-i} \binom{n}{i} \binom{n-i-1}{N-i} \delta_i^{(k)}$. -/
theorem delta_eq_sum_of_gt {n : ℕ} (hn : N + 1 ≤ n) (k : ℕ) :
    L.delta n k =
      ∑ i ∈ Finset.Icc k N,
        (-1 : R) ^ (N - i) * (n.choose i : R) * ((n - i - 1).choose (N - i) : R) *
          L.delta i k := by
  by_cases hkN : N < k
  · rw [L.delta_eq_zero_of_order_lt hkN, Finset.Icc_eq_empty_of_lt hkN, Finset.sum_empty]
  · have hkN' : k ≤ N := Nat.le_of_not_gt hkN
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hinv := L.factorial_mul_coeff_coeffPoly_eq_delta (n := m + 1) (k := k) (by omega)
      rw [L.coeffPoly_eq_zero_of_gt (m + 1) (by omega), Polynomial.coeff_zero, mul_zero,
        Finset.sum_Icc_succ_top (by omega), Nat.choose_self, Nat.cast_one, Nat.sub_self,
        pow_zero, one_mul, one_mul] at hinv
      have hdm : L.delta (m + 1) k =
          ∑ i ∈ Finset.Icc k m, ((m + 1).choose i : R) * (-1 : R) ^ (m - i) * L.delta i k := by
        have hneg :
            ∑ i ∈ Finset.Icc k m, ((m + 1).choose i : R) * (-1 : R) ^ (m + 1 - i) * L.delta i k =
              -∑ i ∈ Finset.Icc k m, ((m + 1).choose i : R) * (-1 : R) ^ (m - i) * L.delta i k := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i hi => by
            have him := (Finset.mem_Icc.mp hi).2
            rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
        rw [hneg] at hinv; linear_combination -hinv
      rcases eq_or_lt_of_le (show N ≤ m by omega) with rfl | hm
      · rw [hdm]
        exact Finset.sum_congr rfl fun i hi => by
          have hiN := (Finset.mem_Icc.mp hi).2
          rw [show N + 1 - i - 1 = N - i by omega, Nat.choose_self, Nat.cast_one]; ring
      · have hIcc : Finset.Icc k m = Finset.Icc k N ∪ Finset.Icc (N + 1) m := by
          ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc k N) (Finset.Icc (N + 1) m) :=
          Finset.disjoint_left.mpr fun i hi1 hi2 => by
            rw [Finset.mem_Icc] at hi1 hi2; omega
        rw [hdm, hIcc, Finset.sum_union hdisj]
        have htail :
            ∑ i ∈ Finset.Icc (N + 1) m,
                ((m + 1).choose i : R) * (-1 : R) ^ (m - i) * L.delta i k =
              ∑ ℓ ∈ Finset.Icc k N,
                (∑ i ∈ Finset.Icc (N + 1) m,
                  ((m + 1).choose i : R) * (-1 : R) ^ (N - ℓ + m - i) *
                    (i.choose ℓ : R) * ((i - ℓ - 1).choose (N - ℓ) : R)) * L.delta ℓ k := by
          have hsub :
              ∑ i ∈ Finset.Icc (N + 1) m,
                  ((m + 1).choose i : R) * (-1 : R) ^ (m - i) * L.delta i k =
                ∑ i ∈ Finset.Icc (N + 1) m, ∑ ℓ ∈ Finset.Icc k N,
                  ((m + 1).choose i : R) * (-1 : R) ^ (N - ℓ + m - i) *
                    (i.choose ℓ : R) * ((i - ℓ - 1).choose (N - ℓ) : R) * L.delta ℓ k :=
            Finset.sum_congr rfl fun i hi => by
              have hi_mem := Finset.mem_Icc.mp hi
              rw [ih i (by omega) hi_mem.1, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ℓ hℓ => by
                have hℓN := (Finset.mem_Icc.mp hℓ).2
                rw [show N - ℓ + m - i = (m - i) + (N - ℓ) by omega, pow_add]; ring
          rw [hsub, Finset.sum_comm]
          exact Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_mul]
        rw [htail, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hstep := order_bound_step_coeff (R := R) N m ℓ (Finset.mem_Icc.mp hℓ).2 hm
        rw [show m + 1 - ℓ - 1 = m - ℓ by omega]
        linear_combination hstep * L.delta ℓ k

/-- Vanishing of $\delta_n^{(k)}$ for $n \ge k > N$. -/
theorem delta_eq_zero_of_gt_order {n k : ℕ} (hN : N < k) (_hkn : k ≤ n) : L.delta n k = 0 :=
  L.delta_eq_zero_of_order_lt hN n

end Theorem4

section Corollary1

private lemma prod_range_sub_mul_factorial (r k : ℕ) (hk : k ≤ r) :
    (∏ j ∈ Finset.range k, (r - j)) * (r - k)! = r ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hfac : (r - k) * (r - (k + 1))! = (r - k)! := by
      have h := Nat.mul_factorial_pred (show r - k ≠ 0 by omega)
      rwa [show r - k - 1 = r - (k + 1) by omega] at h
    rw [hfac, ih (by omega)]

private lemma factorial_mul_choose_mul_choose_eq_choose_mul_prod
    {N r m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hNr : N + 1 ≤ r) :
    N ! * r.choose m * (r - m - 1).choose (N - m) =
      N.choose m * ∏ j ∈ (Finset.Icc 0 N).erase m, (r - j) := by
  have hden : 0 < m ! * (N - m)! * (r - N - 1)! * (r - m) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _)) (Nat.factorial_pos _)) (by omega)
  have hprod_all : (∏ j ∈ Finset.Icc 0 N, (r - j)) * (r - N - 1)! = r ! := by
    rw [← Nat.range_succ_eq_Icc_zero]
    simpa [Nat.sub_sub] using prod_range_sub_mul_factorial r (N + 1) hNr
  have herase := Finset.mul_prod_erase (Finset.Icc 0 N) (fun j => r - j)
    (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)
  have hN := Nat.choose_mul_factorial_mul_factorial hmN
  have hr := Nat.choose_mul_factorial_mul_factorial (show m ≤ r by omega)
  have hsub := Nat.choose_mul_factorial_mul_factorial (n := r - m - 1) (k := N - m) (by omega)
  rw [show r - m - 1 - (N - m) = r - N - 1 by omega] at hsub
  have hrm := Nat.mul_factorial_pred (show r - m ≠ 0 by omega)
  refine Nat.eq_of_mul_eq_mul_right hden ?_
  calc
    (N ! * r.choose m * (r - m - 1).choose (N - m)) * (m ! * (N - m)! * (r - N - 1)! * (r - m))
      = N ! * (r.choose m * m ! * ((r - m) * ((r - m - 1).choose (N - m) *
          (N - m)! * (r - N - 1)!))) := by ring
    _ = N ! * (r.choose m * m ! * (r - m)!) := by rw [hsub, hrm]
    _ = N ! * r ! := by rw [hr]
    _ = (N.choose m * m ! * (N - m)!) *
          ((∏ j ∈ Finset.Icc 0 N, (r - j)) * (r - N - 1)!) := by rw [hN, hprod_all]
    _ = (N.choose m * ∏ j ∈ (Finset.Icc 0 N).erase m, (r - j)) *
          (m ! * (N - m)! * (r - N - 1)! * (r - m)) := by rw [← herase]; ring

private lemma prod_Ico_sub_eq_factorial {R : Type*} [CommRing R] (r : ℕ) :
    ∏ j ∈ Finset.Ico 0 r, ((r : R) - (j : R)) = (r ! : R) := by
  have hnat : ∏ j ∈ Finset.Ico 0 r, (r - j) = r ! := by
    rw [Nat.Ico_zero_eq_range]; simpa using prod_range_sub_mul_factorial r r le_rfl
  have hcast :
      ∏ j ∈ Finset.Ico 0 r, ((r : R) - (j : R)) = ((∏ j ∈ Finset.Ico 0 r, (r - j) : ℕ) : R) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj => (Nat.cast_sub (Finset.mem_Ico.mp hj).2.le).symm
  rw [hcast, hnat]

private lemma prod_Ioc_sub_eq_neg_one_pow_mul_factorial {R : Type*} [CommRing R]
    {N r : ℕ} (hrN : r ≤ N) :
    ∏ j ∈ Finset.Ioc r N, ((r : R) - (j : R)) = (-1 : R) ^ (N - r) * ((N - r)! : R) := by
  have hrew :
      ∏ j ∈ Finset.Ioc r N, ((r : R) - (j : R)) =
        ∏ j ∈ Finset.Ioc r N, ((-1 : R) * ((j - r : ℕ) : R)) :=
    Finset.prod_congr rfl fun j hj => by rw [Nat.cast_sub (Finset.mem_Ioc.mp hj).1.le]; ring
  rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ioc]
  congr 1
  have hbij : ∏ j ∈ Finset.Ioc r N, ((j - r : ℕ) : R) = ∏ t ∈ Finset.Icc 1 (N - r), (t : R) :=
    Finset.prod_nbij' (fun j => j - r) (fun t => r + t)
      (fun j hj => by rw [Finset.mem_Ioc] at hj; rw [Finset.mem_Icc]; omega)
      (fun t ht => by rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ioc]; omega)
      (fun j hj => by rw [Finset.mem_Ioc] at hj; omega)
      (fun _ _ => by omega) (fun _ _ => rfl)
  rw [hbij, ← Nat.cast_prod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

private lemma factorial_mul_choose_prod_cast {R : Type*} [CommRing R]
    {N r m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) (hNr : N + 1 ≤ r) :
    (N ! : R) * (r.choose m : R) * ((r - m - 1).choose (N - m) : R) =
      (N.choose m : R) * ∏ j ∈ (Finset.Icc 0 N).erase m, ((r : R) - (j : R)) := by
  have hcast0 :
      (N ! : R) * (r.choose m : R) * ((r - m - 1).choose (N - m) : R) =
        (N.choose m : R) * ((∏ j ∈ (Finset.Icc 0 N).erase m, (r - j) : ℕ) : R) := by
    simpa [Nat.cast_mul] using
      congrArg (Nat.cast (R := R)) (factorial_mul_choose_mul_choose_eq_choose_mul_prod hm1 hmN hNr)
  rw [hcast0, Nat.cast_prod]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    have hjN := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2
    rw [Nat.cast_sub (by omega)]

private lemma factorial_mul_lagrange_delta {R : Type*} [CommRing R] {N : ℕ}
    (L : BochnerOperator R N) (hL : L.IsNormalized) (_hN : 1 ≤ N) (r : ℕ) :
    (N ! : R) * L.delta r 0 =
      ∑ m ∈ Finset.Icc 1 N,
        (-1 : R) ^ (N - m) * (N.choose m : R) *
          (∏ j ∈ (Finset.Icc 0 N).erase m, ((r : R) - (j : R))) * L.delta m 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [L.delta_zero_of_isNormalized hL, mul_zero]
    exact (Finset.sum_eq_zero fun m hm => by
      have hm1 := (Finset.mem_Icc.mp hm).1
      have h0mem : 0 ∈ (Finset.Icc 0 N).erase m :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩
      rw [Nat.cast_zero, Finset.prod_eq_zero h0mem (by simp), mul_zero, zero_mul]).symm
  · by_cases hrN : r ≤ N
    · symm
      rw [Finset.sum_eq_single r]
      · have hsplit : (Finset.Icc 0 N).erase r = Finset.Ico 0 r ∪ Finset.Ioc r N := by
          ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
            Finset.mem_Ico, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Ico 0 r) (Finset.Ioc r N) :=
          Finset.disjoint_left.mpr fun j hj1 hj2 => by
            rw [Finset.mem_Ico] at hj1; rw [Finset.mem_Ioc] at hj2; omega
        rw [hsplit, Finset.prod_union hdisj, prod_Ico_sub_eq_factorial r,
          prod_Ioc_sub_eq_neg_one_pow_mul_factorial hrN]
        have hsign : (-1 : R) ^ (N - r) * (-1 : R) ^ (N - r) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have hch : (N.choose r : R) * (r ! : R) * ((N - r)! : R) = (N ! : R) := by
          simpa [Nat.cast_mul] using
            congrArg (Nat.cast (R := R)) (Nat.choose_mul_factorial_mul_factorial hrN)
        calc
          (-1 : R) ^ (N - r) * (N.choose r : R) *
              ((r ! : R) * ((-1 : R) ^ (N - r) * ((N - r)! : R))) * L.delta r 0
            = ((-1 : R) ^ (N - r) * (-1 : R) ^ (N - r)) *
                ((N.choose r : R) * (r ! : R) * ((N - r)! : R)) * L.delta r 0 := by ring
          _ = (N ! : R) * L.delta r 0 := by rw [hsign, one_mul, hch]
      · intro m _ hmr
        have hrmem' : r ∈ (Finset.Icc 0 N).erase m :=
          Finset.mem_erase.mpr ⟨hmr.symm, Finset.mem_Icc.mpr ⟨Nat.zero_le r, hrN⟩⟩
        rw [Finset.prod_eq_zero hrmem' (sub_self (r : R)), mul_zero, zero_mul]
      · exact fun hr => absurd (Finset.mem_Icc.mpr ⟨by omega, hrN⟩) hr
    · have hNr : N + 1 ≤ r := by omega
      rw [L.delta_eq_sum_of_gt hNr 0, sum_Icc_zero_eq_add_sum_Icc_one,
        L.delta_zero_of_isNormalized hL, mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_mem := Finset.mem_Icc.mp hm
      have hcast := factorial_mul_choose_prod_cast (R := R) hm_mem.1 hm_mem.2 hNr
      calc
        (N ! : R) * ((-1 : R) ^ (N - m) * (r.choose m : R) *
            ((r - m - 1).choose (N - m) : R) * L.delta m 0)
          = (-1 : R) ^ (N - m) * ((N ! : R) * (r.choose m : R) *
              ((r - m - 1).choose (N - m) : R)) * L.delta m 0 := by ring
        _ = (-1 : R) ^ (N - m) * (N.choose m : R) *
              (∏ j ∈ (Finset.Icc 0 N).erase m, ((r : R) - (j : R))) * L.delta m 0 := by
            rw [hcast]; ring

variable {K : Type*} [Field K] {N : ℕ} (L : BochnerOperator K N)

/-- The reduced `i × i` upper-Hessenberg matrix appearing in the $n - i \ge N$ determinantal
formula for eigenpolynomial coefficients. -/
noncomputable def coroHessenbergMatrix (μ : ℕ → K) (n i : ℕ) : Matrix (Fin i) (Fin i) K :=
  Matrix.hessenbergColMatrix
    (fun c r =>
      ∑ m ∈ Finset.Icc (c - r + 1) N,
        (-1 : K) ^ (N - m) * (N.choose m : K) *
          (∏ j ∈ (Finset.Icc 1 N).erase m, ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K))) *
          L.delta m (c - r + 1))
    (fun c =>
      -(1 / ((n : K) - ((c + 1 : ℕ) : K)) *
        ∑ m ∈ Finset.Icc 1 N,
          (-1 : K) ^ (N - m) * (N.choose m : K) *
            ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - ((c + 1 : ℕ) : K) - (j : K))) -
              (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K)))) * μ m))
    i

/-- Definitional equation for `BochnerOperator.coroHessenbergMatrix`. -/
theorem coroHessenbergMatrix_def (μ : ℕ → K) (n i : ℕ) :
    L.coroHessenbergMatrix μ n i =
      Matrix.hessenbergColMatrix
        (fun c r =>
          ∑ m ∈ Finset.Icc (c - r + 1) N,
            (-1 : K) ^ (N - m) * (N.choose m : K) *
              (∏ j ∈ (Finset.Icc 1 N).erase m, ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K))) *
              L.delta m (c - r + 1))
        (fun c =>
          -(1 / ((n : K) - ((c + 1 : ℕ) : K)) *
            ∑ m ∈ Finset.Icc 1 N,
              (-1 : K) ^ (N - m) * (N.choose m : K) *
                ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - ((c + 1 : ℕ) : K) - (j : K))) -
                  (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K)))) * μ m))
        i := rfl

/-- Entrywise evaluation of `BochnerOperator.coroHessenbergMatrix`. -/
@[simp, grind =]
theorem coroHessenbergMatrix_apply (μ : ℕ → K) (n : ℕ) {i : ℕ} (r c : Fin i) :
    L.coroHessenbergMatrix μ n i r c =
      if (r : ℕ) ≤ c then
        ∑ m ∈ Finset.Icc ((c : ℕ) - r + 1) N,
          (-1 : K) ^ (N - m) * (N.choose m : K) *
            (∏ j ∈ (Finset.Icc 1 N).erase m, ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K))) *
            L.delta m (c - r + 1)
      else if (r : ℕ) = (c : ℕ) + 1 then
        1 / ((n : K) - ((c + 1 : ℕ) : K)) *
          ∑ m ∈ Finset.Icc 1 N,
            (-1 : K) ^ (N - m) * (N.choose m : K) *
              ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - ((c + 1 : ℕ) : K) - (j : K))) -
                (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K)))) * μ m
      else 0 := by
  rw [coroHessenbergMatrix_def, Matrix.hessenbergColMatrix_apply]
  split_ifs <;> simp only [neg_neg]

/-- `BochnerOperator.coroHessenbergMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_coroHessenbergMatrix (μ : ℕ → K) (n i : ℕ) :
    (L.coroHessenbergMatrix μ n i).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_hessenbergColMatrix _ _ i

/-- Top superdiagonal simplification (`(c : ℕ) = r + (N - 1)`) of `coroHessenbergMatrix`. -/
theorem coroHessenbergMatrix_apply_superdiag_top (_hN : 1 ≤ N) (μ : ℕ → K) (n : ℕ) {i : ℕ}
    {r c : Fin i} (hrc : (c : ℕ) = (r : ℕ) + (N - 1)) :
    L.coroHessenbergMatrix μ n i r c =
      (∏ j ∈ Finset.Icc 1 (N - 1), ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K))) *
        L.delta N N := by
  have hle : (r : ℕ) ≤ c := by omega
  have hk : (c : ℕ) - r + 1 = N := by omega
  simp only [coroHessenbergMatrix_apply, hle, ↓reduceIte, hk, Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
  congr 2; ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

/-- Vanishing of superdiagonals at distance `≥ N` in `coroHessenbergMatrix`. -/
theorem coroHessenbergMatrix_apply_superdiag_zero (μ : ℕ → K) (n : ℕ) {i : ℕ}
    {r c : Fin i} (hrc : (r : ℕ) + N ≤ c) : L.coroHessenbergMatrix μ n i r c = 0 := by
  have hle : (r : ℕ) ≤ c := by omega
  simp only [coroHessenbergMatrix_apply, hle, ↓reduceIte,
    Finset.Icc_eq_empty_of_lt (by omega : N < (c : ℕ) - r + 1), Finset.sum_empty]

private lemma order_pos_of_distinct_eigenvalues {P : ℕ → K[X]} {μ : ℕ → K}
    (hL : L.IsNormalized) (hP : L.IsEigenpolynomialSeq P μ) {n : ℕ}
    (hμ : ∀ m < n, μ n ≠ μ m) (hn : 1 ≤ n) : 1 ≤ N := by
  by_contra hN0
  have hN_eq : N = 0 := by omega
  subst hN_eq
  have h0 : L.delta n 0 = 0 := by
    rw [L.delta_zero_eq_sum_Icc_one_of_isNormalized hL n]
    exact Finset.sum_eq_zero fun j hj => by
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [L.coeff_coeffPoly_eq_zero_of_gt (by omega), mul_zero]
  have hne := hμ 0 hn
  rw [L.eigenvalue_eq_delta_zero hP n, L.eigenvalue_eq_delta_zero hP 0,
    L.delta_zero_of_isNormalized hL, h0] at hne
  exact hne rfl

private lemma coro_denom_factor_eq_factorial_mul_sub {P : ℕ → K[X]} {μ : ℕ → K}
    (hL : L.IsNormalized) (hP : L.IsEigenpolynomialSeq P μ) (hN : 1 ≤ N) {n ℓ : ℕ}
    (hℓn : ℓ ≤ n) :
    (∑ m ∈ Finset.Icc 1 N,
        (-1 : K) ^ (N - m) * (N.choose m : K) *
          ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K))) -
            (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (ℓ : K) - (j : K)))) * μ m) =
      (N ! : K) * (μ n - μ (n - ℓ)) := by
  have h1 := factorial_mul_lagrange_delta L hL hN n
  have h2 := factorial_mul_lagrange_delta L hL hN (n - ℓ)
  rw [Nat.cast_sub hℓn] at h2
  have hdiff :
      (N ! : K) * (L.delta n 0 - L.delta (n - ℓ) 0) =
        ∑ m ∈ Finset.Icc 1 N,
          (-1 : K) ^ (N - m) * (N.choose m : K) *
            ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K))) -
              (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (ℓ : K) - (j : K)))) * L.delta m 0 := by
    rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [L.eigenvalue_eq_delta_zero hP n, L.eigenvalue_eq_delta_zero hP (n - ℓ), hdiff]
  exact Finset.sum_congr rfl fun m _ => by rw [L.eigenvalue_eq_delta_zero hP m]

private lemma coro_upper_entry_scaled {n r k : ℕ} (hk1 : 1 ≤ k)
    (hnr : N + 1 ≤ n - r) :
    (N ! : K) * L.delta (n - r) k =
      ((n - r : ℕ) : K) *
        ∑ m ∈ Finset.Icc k N,
          (-1 : K) ^ (N - m) * (N.choose m : K) *
            (∏ j ∈ (Finset.Icc 1 N).erase m, ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K))) *
            L.delta m k := by
  rw [L.delta_eq_sum_of_gt hnr k, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_mem := Finset.mem_Icc.mp hm
  have hcast := factorial_mul_choose_prod_cast (R := K) (by omega) hm_mem.2 hnr
  have hzero_erase : (Finset.Icc 0 N).erase m = insert 0 ((Finset.Icc 1 N).erase m) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hzero_erase, Finset.prod_insert (by simp), Nat.cast_zero, sub_zero] at hcast
  have hprod_eq :
      ∏ j ∈ (Finset.Icc 1 N).erase m, (((n - r : ℕ) : K) - (j : K)) =
        ∏ j ∈ (Finset.Icc 1 N).erase m, ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K)) :=
    Finset.prod_congr rfl fun j hj => by
      have hjN := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2
      rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hprod_eq] at hcast
  calc
    (N ! : K) * ((-1 : K) ^ (N - m) * ((n - r).choose m : K) *
        ((n - r - m - 1).choose (N - m) : K) * L.delta m k)
      = (-1 : K) ^ (N - m) * ((N ! : K) * ((n - r).choose m : K) *
          ((n - r - m - 1).choose (N - m) : K)) * L.delta m k := by ring
    _ = ((n - r : ℕ) : K) * ((-1 : K) ^ (N - m) * (N.choose m : K) *
          (∏ j ∈ (Finset.Icc 1 N).erase m,
            ((n : K) - ((r + 1 : ℕ) : K) + 1 - (j : K))) * L.delta m k) := by rw [hcast]; ring

/-- Nonvanishing of the reduced determinant denominator in `eigenpoly_coeff_eq_coro_det`. -/
theorem coroHessenbergMatrix_denom_ne_zero [CharZero K] {P : ℕ → K[X]} {μ : ℕ → K}
    (hL : L.IsNormalized) (hP : L.IsEigenpolynomialSeq P μ) {n i : ℕ}
    (hμ : ∀ m < n, μ n ≠ μ m) (hNi : N + i ≤ n) :
    (∏ ℓ ∈ Finset.Icc 1 i,
      ∑ m ∈ Finset.Icc 1 N,
        (-1 : K) ^ (N - m) * (N.choose m : K) *
          ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K))) -
            (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (ℓ : K) - (j : K)))) * μ m) ≠ 0 := by
  cases i with
  | zero => simp
  | succ i' =>
    have hN := L.order_pos_of_distinct_eigenvalues hL hP hμ (by omega)
    rw [Finset.prod_ne_zero_iff]
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    rw [L.coro_denom_factor_eq_factorial_mul_sub hL hP hN (by omega)]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
      (sub_ne_zero.mpr (hμ (n - ℓ) (by omega)))

/-- Reduced determinantal formula (`n - i ≥ N`) for `(P n).coeff (n - i)` in terms of
`L.coroHessenbergMatrix μ n i` and the first `N` eigenvalues and `delta` entries. -/
theorem eigenpoly_coeff_eq_coro_det [CharZero K] {P : ℕ → K[X]} {μ : ℕ → K}
    (hL : L.IsNormalized) (hP : L.IsEigenpolynomialSeq P μ) {n i : ℕ}
    (hμ : ∀ m < n, μ n ≠ μ m) (hNi : N + i ≤ n) :
    (P n).coeff (n - i) =
      ((∏ m ∈ Finset.Icc 1 i, ((n - m + 1 : ℕ) : K)) /
        ∏ ℓ ∈ Finset.Icc 1 i,
          ∑ m ∈ Finset.Icc 1 N,
            (-1 : K) ^ (N - m) * (N.choose m : K) *
              ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K))) -
                (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (ℓ : K) - (j : K)))) * μ m) *
        (L.coroHessenbergMatrix μ n i).det := by
  cases i with
  | zero => simp [hP.isMonicDegSeq.coeff_self n]
  | succ i' =>
    set i := i' + 1
    have hN := L.order_pos_of_distinct_eigenvalues hL hP hμ (by omega)
    let rowScale : Fin i → K := fun r => ((n - (r : ℕ) : ℕ) : K)⁻¹
    let colScale : Fin i → K := fun c => (N ! : K) * (μ n - μ (n - 1 - (c : ℕ)))
    have hmat :
        L.coroHessenbergMatrix μ n i =
          Matrix.diagonal rowScale * L.coeffHessenbergMatrix μ n i * Matrix.diagonal colScale := by
      ext r c
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
        coroHessenbergMatrix_apply, coeffHessenbergMatrix_apply]
      have hr_pos : ((n - (r : ℕ) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc_ne : μ n - μ (n - 1 - (c : ℕ)) ≠ 0 :=
        sub_ne_zero.mpr (hμ (n - 1 - (c : ℕ)) (by omega))
      split_ifs with hrc hsub
      · have hnr : N + 1 ≤ n - (r : ℕ) := by omega
        have hmul_del := L.coro_upper_entry_scaled (n := n) (r := r) (k := (c : ℕ) - r + 1)
          (by omega) hnr
        dsimp only [rowScale, colScale]
        calc
          ∑ m ∈ Finset.Icc ((c : ℕ) - r + 1) N, _
            = ((n - (r : ℕ) : ℕ) : K)⁻¹ * ((n - (r : ℕ) : ℕ) : K) *
                ∑ m ∈ Finset.Icc ((c : ℕ) - r + 1) N, _ := by
                rw [inv_mul_cancel₀ hr_pos, one_mul]
          _ = ((n - (r : ℕ) : ℕ) : K)⁻¹ *
                ((N ! : K) * L.delta (n - (r : ℕ)) ((c : ℕ) - r + 1)) := by
                rw [mul_assoc, hmul_del]
          _ = ((n - (r : ℕ) : ℕ) : K)⁻¹ *
                (L.delta (n - (r : ℕ)) ((c : ℕ) - r + 1) / (μ n - μ (n - 1 - (c : ℕ)))) *
                ((N ! : K) * (μ n - μ (n - 1 - (c : ℕ)))) := by field_simp [hc_ne]
      · have hfac := L.coro_denom_factor_eq_factorial_mul_sub hL hP hN
          (n := n) (ℓ := (c : ℕ) + 1) (by omega)
        have hfac' :
            ∑ m ∈ Finset.Icc 1 N,
                (-1 : K) ^ (N - m) * (N.choose m : K) *
                  ((∏ j ∈ (Finset.Icc 0 N).erase m,
                      ((n : K) - (((c : ℕ) + 1 : ℕ) : K) - (j : K))) -
                    (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K)))) * μ m =
              -((N ! : K) * (μ n - μ (n - ((c : ℕ) + 1)))) := by
          rw [← hfac, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        dsimp only [rowScale, colScale]
        have hden_ne : (n : K) - (((c : ℕ) + 1 : ℕ) : K) ≠ 0 := by
          rw [← Nat.cast_sub (by omega)]; exact Nat.cast_ne_zero.mpr (by omega)
        rw [hfac', hsub, Nat.cast_sub (by omega), show n - 1 - (c : ℕ) = n - ((c : ℕ) + 1) by omega]
        field_simp [hden_ne]
      · simp
    have hdet :
        (L.coroHessenbergMatrix μ n i).det =
          (∏ r : Fin i, rowScale r) * (L.coeffHessenbergMatrix μ n i).det *
            (∏ c : Fin i, colScale c) := by
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hrow :
        (∏ r : Fin i, rowScale r)⁻¹ = ∏ m ∈ Finset.Icc 1 i, ((n - m + 1 : ℕ) : K) := by
      rw [← Finset.prod_inv_distrib]; dsimp only [rowScale]; simp_rw [inv_inv]
      refine Finset.prod_bij (fun r _ => (r : ℕ) + 1)
        (fun r _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun a _ b _ hab => Fin.ext (by omega))
        (fun m hm => ⟨⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩,
          Finset.mem_univ _, by rw [Finset.mem_Icc] at hm; simp; omega⟩)
        (fun r _ => by rw [show n - ((r : ℕ) + 1) + 1 = n - (r : ℕ) by omega])
    have hcol :
        (∏ c : Fin i, colScale c) =
          ∏ ℓ ∈ Finset.Icc 1 i,
            ∑ m ∈ Finset.Icc 1 N,
              (-1 : K) ^ (N - m) * (N.choose m : K) *
                ((∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (j : K))) -
                  (∏ j ∈ (Finset.Icc 0 N).erase m, ((n : K) - (ℓ : K) - (j : K)))) * μ m :=
      Finset.prod_bij (fun c _ => (c : ℕ) + 1)
        (fun c _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun a _ b _ hab => Fin.ext (by omega))
        (fun ℓ hℓ => ⟨⟨ℓ - 1, by rw [Finset.mem_Icc] at hℓ; omega⟩,
          Finset.mem_univ _, by rw [Finset.mem_Icc] at hℓ; simp; omega⟩)
        (fun c _ => by
          dsimp only [colScale]; rw [show n - 1 - (c : ℕ) = n - ((c : ℕ) + 1) by omega]
          exact (L.coro_denom_factor_eq_factorial_mul_sub hL hP hN (n := n)
            (ℓ := (c : ℕ) + 1) (by omega)).symm)
    have hrow_ne : ∏ r : Fin i, rowScale r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => by
      dsimp only [rowScale]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hcol_ne : ∏ c : Fin i, colScale c ≠ 0 := by
      rw [hcol]; exact L.coroHessenbergMatrix_denom_ne_zero hL hP hμ hNi
    rw [L.eigenpoly_coeff_eq_det_hessenberg hP (by omega) hμ, hdet, ← hcol, ← hrow]
    field_simp [hrow_ne, hcol_ne]

end Corollary1

/-! ### Remark 1 and Classical Orthogonal Polynomial Instantiations -/

section Remark1

variable {R : Type*} [CommRing R] {N : ℕ} (L : BochnerOperator R N)

/-- General eigenvalue recurrence for normalized Bochner operators of order `N`:
for $n \ge N + 1$, $\mu_n = \sum_{i=1}^N (-1)^{N-i} \binom{n}{i} \binom{n-i-1}{N-i} \mu_i$. -/
theorem eigenvalue_eq_sum_of_gt {P : ℕ → R[X]} {μ : ℕ → R}
    (hL : L.IsNormalized) (hP : L.IsEigenpolynomialSeq P μ) {n : ℕ} (hn : N + 1 ≤ n) :
    μ n =
      ∑ i ∈ Finset.Icc 1 N,
        (-1 : R) ^ (N - i) * (n.choose i : R) * ((n - i - 1).choose (N - i) : R) * μ i := by
  rw [L.eigenvalue_eq_delta_zero hP n, L.delta_eq_sum_of_gt hn 0, sum_Icc_zero_eq_add_sum_Icc_one,
    L.delta_zero_of_isNormalized hL, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [L.eigenvalue_eq_delta_zero hP i]

/-- Explicit order-$2$ eigenvalue formula: for any normalized operator $L$ of order $2$,
$\mu_n = -n(n - 2)\mu_1 + \frac{n(n - 1)}{2} \mu_2$ for every $n \in \mathbb{N}$. -/
theorem eigenvalue_order_two_eq {K : Type*} [Field K] [CharZero K] (L : BochnerOperator K 2)
    {P : ℕ → K[X]} {μ : ℕ → K} (hL : L.IsNormalized) (hP : L.IsEigenpolynomialSeq P μ)
    (n : ℕ) :
    μ n = -(n : K) * ((n : K) - 2) * μ 1 + ((n : K) * ((n : K) - 1) / 2) * μ 2 := by
  have h1 : μ 1 = (L.coeffPoly 1).coeff 1 := by
    rw [L.eigenvalue_eq_delta_zero hP 1, L.delta_zero_eq_sum_Icc_one_of_isNormalized hL 1]; simp
  have h2 : μ 2 = 2 * (L.coeffPoly 1).coeff 1 + 2 * (L.coeffPoly 2).coeff 2 := by
    rw [L.eigenvalue_eq_delta_zero hP 2, L.delta_zero_eq_sum_Icc_one_of_isNormalized hL 2,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp only [Nat.choose_one_right, Nat.factorial_one, Nat.choose_self, Nat.factorial_two,
      Nat.cast_ofNat, Nat.cast_one]; ring
  rw [L.eigenvalue_eq_delta_zero hP n, L.delta_zero_eq_sum_Icc_one_of_isNormalized hL n]
  have hsum :
      ∑ i ∈ Finset.Icc 1 n, (n.choose i : K) * (i ! : K) * (L.coeffPoly i).coeff i =
        (n : K) * (L.coeffPoly 1).coeff 1 +
          ((n : K) * ((n : K) - 1)) * (L.coeffPoly 2).coeff 2 := by
    rcases n with _ | _ | m
    · simp
    · simp
    · have hsub : Finset.Icc 1 (m + 2) = {1, 2} ∪ Finset.Icc 3 (m + 2) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 (m + 2)) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
          rw [Finset.mem_Icc] at hi2; omega
      have hzero :
          ∑ i ∈ Finset.Icc 3 (m + 2),
              ((m + 2).choose i : K) * (i ! : K) * (L.coeffPoly i).coeff i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [L.coeff_coeffPoly_eq_zero_of_gt (by rw [Finset.mem_Icc] at hi; omega), mul_zero]
      have hdesc : (m + 2).descFactorial 2 = (m + 2) * (m + 1) := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one, show m + 2 - 1 = m + 1 by omega]; ring
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
      have hch2 :
          (2 : K) * ((m + 2).choose 2 : K) = ((m + 2 : ℕ) : K) * (((m + 2 : ℕ) : K) - 1) := by
        have hcast : (2 : K) * ((m + 2).choose 2 : K) = ((m + 2 : ℕ) : K) * ((m + 1 : ℕ) : K) := by
          simpa [Nat.factorial_two, Nat.cast_mul] using congrArg (Nat.cast (R := K)) hdesc
        rwa [show ((m + 1 : ℕ) : K) = ((m + 2 : ℕ) : K) - 1 by push_cast; ring] at hcast
      rw [hsub, Finset.sum_union hdisj, Finset.sum_pair (by decide), hzero, add_zero,
        Nat.choose_one_right, Nat.factorial_one, Nat.factorial_two]
      push_cast at hch2 ⊢; linear_combination (L.coeffPoly 2).coeff 2 * hch2
  rw [hsum, h1, h2]; field_simp; ring

end Remark1

end BochnerOperator

end Papers.arxiv_2410_07449
