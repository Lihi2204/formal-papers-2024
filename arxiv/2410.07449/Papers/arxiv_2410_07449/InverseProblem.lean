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
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2410_07449.Auxiliary
public import Papers.arxiv_2410_07449.DirectProblem

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Inverse Spectral Problem for Bochner Differential Operators

This module develops under standard Lean axioms the inverse spectral theory for Bochner
differential operators, constructing the triangular array $\delta_n^{(k)}$, the candidate
differential coefficients $a_n(x)$, and the infinite-order differential operator
$L = \sum_{i=0}^{+\infty} a_i(x) \partial_x^i$ from a prescribed eigenvalue sequence $\{\mu_n\}$
and monic degree-graded polynomial sequence $\{P_n\}$, and establishing the finite-order
characterization theorem.

Given $\mu : \mathbb{N} \to K$ and a monic degree-graded sequence $P : \mathbb{N} \to K[X]$
with $b_{m,j} = (P_m).\mathrm{coeff}\,j$, the inverse array $\delta_n^{(k)}$ defined via
$\delta_n^{(0)} = \mu_n$ and upper-Hessenberg determinants for $1 \le k \le n$ unconditionally
satisfies $\sum_{k=0}^{n-m} \delta_{m+k}^{(k)} b_{n,m+k} = \mu_n b_{n,m}$. Consequently, over
any field of characteristic zero, the formal infinite differential operator constructed by
triangular binomial-factorial inversion satisfies $L P_n = \mu_n P_n$ for every $n \in \mathbb{N}$,
and reduces to an order-$N$ Bochner operator if and only if $\delta_n^{(k)}$ satisfies the
order-$N$ binomial recurrence and vanishing conditions; moreover, any order-$N$ Bochner operator
realizing $(P, \mu)$ is uniquely determined and coincides with this construction.

## Main declarations

* `Papers.arxiv_2410_07449.inverseDeltaMatrix`, `Papers.arxiv_2410_07449.inverseDelta`,
  `Papers.arxiv_2410_07449.inverseDelta_succ_succ`,
  `Papers.arxiv_2410_07449.inverseDelta_sum_mul_coeff`.
* `BochnerOperator.delta_eq_inverseDelta`: round-trip uniqueness showing `L.delta = inverseDelta`
  for any Bochner operator `L` with eigenpolynomials `P` and eigenvalues `μ`.
* `Papers.arxiv_2410_07449.inverseCoeff`, `Papers.arxiv_2410_07449.inverseCoeffPoly`,
  `Papers.arxiv_2410_07449.infDiffOp`, `Papers.arxiv_2410_07449.inverseInfOp`,
  `Papers.arxiv_2410_07449.inverseInfOp_apply_eigenpoly`.
* `Papers.arxiv_2410_07449.SatisfiesOrderBound`,
  `BochnerOperator.satisfiesOrderBound_delta`,
  `Papers.arxiv_2410_07449.inverse_problem_iff`,
  `Papers.arxiv_2410_07449.inverse_problem_normalized_iff`.
* `BochnerOperator.coeffPoly_eq_inverseCoeffPoly_of_isEigenpolynomialSeq`,
  `Papers.arxiv_2410_07449.exists_bochnerOperator_isEigenpolynomialSeq_iff`,
  `Papers.arxiv_2410_07449.existsUnique_bochnerOperator_isEigenpolynomialSeq`,
  `Papers.arxiv_2410_07449.exists_normalized_bochnerOperator_isEigenpolynomialSeq_iff`.
* `Papers.arxiv_2410_07449.benchmark_inverseCoeffPoly_order_two`,
  `Papers.arxiv_2410_07449.benchmark_not_satisfiesOrderBound_one`: non-degenerate order-$2$
  benchmark on $P_n(x) = (x + 1)^n$ with $\mu_n = n^2 + 2n$ and sharpness at $N = 1$.

## Source correspondence

* Section 5:
  - Eq. `\label{delta0}` and `\label{1*}`: `inverseDeltaMatrix`, `inverseDelta`.
  - Eq. `\label{def_an}`: `inverseCoeff`, `inverseCoeffPoly`.
  - Eq. `\label{def_infop}`: `infDiffOp`, `inverseInfOp`.
  - Eq. `\label{eq-inv}`, and last-column determinant
    expansion: `inverseDelta_succ_succ`, `inverseDelta_sum_mul_coeff`,
    `inverseInfOp_apply_eigenpoly`.
  - Theorem 6 (and Eq. `\label{eq-2}` / `\label{11}`): `SatisfiesOrderBound`,
    `inverse_problem_iff`, `inverse_problem_normalized_iff`,
    `exists_bochnerOperator_isEigenpolynomialSeq_iff`,
    `existsUnique_bochnerOperator_isEigenpolynomialSeq`.
  Note on Eq. `\label{11}` vs. Eq. `\label{def_infop}`: Section 3 adopts the standing convention
  $a_0 \equiv 0, \lambda_0 = 0$, under which Eq. `\label{1}` and Eq. `\label{def_infop}`
  ($i \ge 0$) agree with Eq. `\label{11}` ($i \ge 1$). Here `inverse_problem_iff` formalizes the
  general $i \ge 0$ operator `inverseInfOp` for arbitrary $\mu_0$, and
  `inverse_problem_normalized_iff` formalizes the normalized $\mu_0 = 0$ ($i \ge 1$) version.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07449

open scoped Nat Polynomial

/-! ### Private Algebraic Helpers -/

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private lemma neg_one_pow_succ_mul_sub {R : Type*} [CommRing R] {s k : ℕ} (hks : k ≤ s) :
    (-1 : R) ^ (s + 1) * (-1 : R) ^ (s - k) * (-1 : R) ^ k = -1 := by
  rw [← pow_add, ← pow_add]
  have hexp : s + 1 + (s - k) + k = 2 * s + 1 := by omega
  rw [hexp, pow_succ, pow_mul]
  simp

private lemma iterate_derivative_add_priv {R : Type*} [CommRing R] (P Q : R[X]) :
    ∀ i : ℕ, Polynomial.derivative^[i] (P + Q) =
      Polynomial.derivative^[i] P + Polynomial.derivative^[i] Q
  | 0 => rfl
  | i + 1 => by
    simp only [Function.iterate_succ_apply', Polynomial.derivative_add, iterate_derivative_add_priv]

/-! ### Inverse-Problem Upper-Hessenberg Matrix and Delta Array -/

section InverseDelta

variable {R : Type*} [CommRing R]

/-- The `k × k` upper-Hessenberg matrix defining the inverse-problem entry
$\delta_n^{(k)} = (-1)^k \det(M_{n,k})$ for `1 ≤ k ≤ n`. Row `0` has entries
$(\mu_{n-k} - \mu_{n-k+c+1}) (P_{n-k+c+1}).\mathrm{coeff}\,(n-k)$, rows `1 ≤ r ≤ c` have
$(P_{n-k+c+1}).\mathrm{coeff}\,(n-k+r)$, and the subdiagonal `r = c + 1` is `1`. -/
@[expose] noncomputable def inverseDeltaMatrix (μ : ℕ → R) (P : ℕ → R[X]) (n k : ℕ) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.hessenbergColMatrix
    (fun c r =>
      if r = 0 then (μ (n - k) - μ (n - k + c + 1)) * (P (n - k + c + 1)).coeff (n - k)
      else (P (n - k + c + 1)).coeff (n - k + r))
    (fun _ => -1) k

/-- Definitional equation for `inverseDeltaMatrix`. -/
theorem inverseDeltaMatrix_def (μ : ℕ → R) (P : ℕ → R[X]) (n k : ℕ) :
    inverseDeltaMatrix μ P n k =
      Matrix.hessenbergColMatrix
        (fun c r =>
          if r = 0 then (μ (n - k) - μ (n - k + c + 1)) * (P (n - k + c + 1)).coeff (n - k)
          else (P (n - k + c + 1)).coeff (n - k + r))
        (fun _ => -1) k := rfl

/-- Entrywise evaluation of `inverseDeltaMatrix`. -/
@[simp, grind =]
theorem inverseDeltaMatrix_apply (μ : ℕ → R) (P : ℕ → R[X]) (n : ℕ) {k : ℕ} (r c : Fin k) :
    inverseDeltaMatrix μ P n k r c =
      if (r : ℕ) ≤ c then
        if (r : ℕ) = 0 then
          (μ (n - k) - μ (n - k + c + 1)) * (P (n - k + c + 1)).coeff (n - k)
        else (P (n - k + c + 1)).coeff (n - k + r)
      else if (r : ℕ) = (c : ℕ) + 1 then 1 else 0 := by
  rw [inverseDeltaMatrix_def, Matrix.hessenbergColMatrix_apply]
  split_ifs <;> simp

/-- Every `inverseDeltaMatrix` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_inverseDeltaMatrix (μ : ℕ → R) (P : ℕ → R[X]) (n k : ℕ) :
    (inverseDeltaMatrix μ P n k).IsUpperHessenberg :=
  Matrix.isUpperHessenberg_hessenbergColMatrix _ _ k

/-- Leading `r × r` principal submatrix stability for `inverseDeltaMatrix`: the leading `r × r`
submatrix of `inverseDeltaMatrix μ P n k` (`r ≤ k`) equals `inverseDeltaMatrix μ P (n - k + r) r`.
-/
@[simp, grind =]
theorem submatrix_castLE_inverseDeltaMatrix (μ : ℕ → R) (P : ℕ → R[X]) (n : ℕ) {r k : ℕ}
    (h : r ≤ k) :
    (inverseDeltaMatrix μ P n k).submatrix (Fin.castLE h) (Fin.castLE h) =
      inverseDeltaMatrix μ P (n - k + r) r := by
  rw [inverseDeltaMatrix_def, Matrix.submatrix_castLE_hessenbergColMatrix, inverseDeltaMatrix_def]
  congr 1
  funext c i
  simp

/-- The inverse-problem array $\delta_n^{(k)}$ constructed from eigenvalue sequence `μ` and
polynomial sequence `P`: $\delta_n^{(0)} = \mu_n$, $\delta_n^{(k)} = (-1)^k \det(M_{n,k})$ for
$1 \le k \le n$, and $0$ for $k > n$. -/
@[expose] noncomputable def inverseDelta (μ : ℕ → R) (P : ℕ → R[X]) (n k : ℕ) : R :=
  if k = 0 then μ n
  else if k ≤ n then (-1 : R) ^ k * (inverseDeltaMatrix μ P n k).det
  else 0

/-- Definitional equation for `inverseDelta`. -/
theorem inverseDelta_def (μ : ℕ → R) (P : ℕ → R[X]) (n k : ℕ) :
    inverseDelta μ P n k =
      if k = 0 then μ n
      else if k ≤ n then (-1 : R) ^ k * (inverseDeltaMatrix μ P n k).det
      else 0 := rfl

/-- Base case `inverseDelta μ P n 0 = μ n`. -/
@[simp, grind =]
theorem inverseDelta_zero (μ : ℕ → R) (P : ℕ → R[X]) (n : ℕ) :
    inverseDelta μ P n 0 = μ n := by
  rw [inverseDelta_def]; simp

/-- Determinant expression for `inverseDelta μ P n k` when `1 ≤ k ≤ n`. -/
theorem inverseDelta_of_pos_le (μ : ℕ → R) (P : ℕ → R[X]) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    inverseDelta μ P n k = (-1 : R) ^ k * (inverseDeltaMatrix μ P n k).det := by
  rw [inverseDelta_def]
  have hk0 : k ≠ 0 := by omega
  simp [hk0, hkn]

/-- Vanishing of `inverseDelta μ P n k` when `n < k`. -/
@[simp, grind =]
theorem inverseDelta_of_gt (μ : ℕ → R) (P : ℕ → R[X]) {n k : ℕ} (hnk : n < k) :
    inverseDelta μ P n k = 0 := by
  rw [inverseDelta_def]
  have hk0 : k ≠ 0 := by omega
  have hkn : ¬k ≤ n := Nat.not_le.mpr hnk
  simp [hk0, hkn]

/-- Last-column determinant expansion identity for `inverseDelta μ P (n + 1) (s + 1)` over any
commutative ring `R` when `s ≤ n`:
$\delta_{n+1}^{(s+1)} = (\mu_{n+1} - \mu_{n-s}) b_{n+1, n-s} -
\sum_{k=1}^s \delta_{n-s+k}^{(k)} b_{n+1, n-s+k}$. -/
theorem inverseDelta_succ_succ (μ : ℕ → R) (P : ℕ → R[X]) {n s : ℕ} (hsn : s ≤ n) :
    inverseDelta μ P (n + 1) (s + 1) =
      (μ (n + 1) - μ (n - s)) * (P (n + 1)).coeff (n - s) -
        ∑ k ∈ Finset.Icc 1 s, inverseDelta μ P (n - s + k) k * (P (n + 1)).coeff (n - s + k) := by
  let p : ℕ → ℕ → R := fun c r =>
    if r = 0 then (μ (n - s) - μ (n - s + c + 1)) * (P (n - s + c + 1)).coeff (n - s)
    else (P (n - s + c + 1)).coeff (n - s + r)
  have hmat_eq : ∀ i : ℕ,
      inverseDeltaMatrix μ P (n - s + i) i = Matrix.hessenbergColMatrix p (fun _ => -1) i := by
    intro i
    rw [inverseDeltaMatrix_def]
    congr 1
    funext c r
    simp [p]
  have hmat_top :
      inverseDeltaMatrix μ P (n + 1) (s + 1) =
        Matrix.hessenbergColMatrix p (fun _ => -1) (s + 1) := by
    rw [inverseDeltaMatrix_def]
    congr 1
    funext c r
    have hsub : n + 1 - (s + 1) = n - s := by omega
    simp [p, hsub]
  rw [inverseDelta_of_pos_le μ P (by omega) (by omega), hmat_top,
    Matrix.det_hessenbergColMatrix_succ, Finset.mul_sum]
  rw [Finset.sum_range_succ']
  have h0 :
      (-1 : R) ^ (s + 1) *
          ((∏ r ∈ Finset.Ico 0 s, (-1 : R)) * p s 0 *
            (Matrix.hessenbergColMatrix p (fun _ => -1) 0).det) =
        (μ (n + 1) - μ (n - s)) * (P (n + 1)).coeff (n - s) := by
    have hprod : ∏ r ∈ Finset.Ico 0 s, (-1 : R) = (-1 : R) ^ s := by
      simp [Finset.prod_const]
    have hp0 : p s 0 = (μ (n - s) - μ (n + 1)) * (P (n + 1)).coeff (n - s) := by
      simp [p, show n - s + s + 1 = n + 1 by omega]
    have hdet0 : (Matrix.hessenbergColMatrix p (fun _ => -1) 0).det = 1 :=
      Matrix.det_hessenbergColMatrix_zero p (fun _ => -1)
    have hpow : (-1 : R) ^ (s + 1) * (-1 : R) ^ s = -1 := by
      rw [← pow_add, show s + 1 + s = 2 * s + 1 by omega, pow_succ, pow_mul]
      simp
    rw [hprod, hp0, hdet0]
    calc
      (-1 : R) ^ (s + 1) * ((-1 : R) ^ s * ((μ (n - s) - μ (n + 1)) * (P (n + 1)).coeff (n - s)) *
          1) =
          ((-1 : R) ^ (s + 1) * (-1 : R) ^ s) *
            ((μ (n - s) - μ (n + 1)) * (P (n + 1)).coeff (n - s)) := by ring
      _ = (μ (n + 1) - μ (n - s)) * (P (n + 1)).coeff (n - s) := by rw [hpow]; ring
  have htail :
      (∑ k ∈ Finset.range s,
          (-1 : R) ^ (s + 1) *
            ((∏ r ∈ Finset.Ico (k + 1) s, (-1 : R)) * p s (k + 1) *
              (Matrix.hessenbergColMatrix p (fun _ => -1) (k + 1)).det)) =
        -∑ k ∈ Finset.Icc 1 s,
          inverseDelta μ P (n - s + k) k * (P (n + 1)).coeff (n - s + k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1)
      (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun j hj => by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun k _ => by omega)
      (fun j hj => by rw [Finset.mem_Icc] at hj; omega)
      (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    have hprod : ∏ r ∈ Finset.Ico (k + 1) s, (-1 : R) = (-1 : R) ^ (s - (k + 1)) := by
      simp [Finset.prod_const]
    have hpk : p s (k + 1) = (P (n + 1)).coeff (n - s + (k + 1)) := by
      simp [p, show n - s + s + 1 = n + 1 by omega]
    have hdetk :
        (Matrix.hessenbergColMatrix p (fun _ => -1) (k + 1)).det =
          (-1 : R) ^ (k + 1) * inverseDelta μ P (n - s + (k + 1)) (k + 1) := by
      rw [← hmat_eq (k + 1), inverseDelta_of_pos_le μ P (by omega) (by omega), ← mul_assoc,
        neg_one_pow_sq, one_mul]
    have hpow := neg_one_pow_succ_mul_sub (R := R) (s := s) (k := k + 1) (by omega)
    rw [hprod, hpk, hdetk]
    calc
      (-1 : R) ^ (s + 1) *
          ((-1 : R) ^ (s - (k + 1)) * (P (n + 1)).coeff (n - s + (k + 1)) *
            ((-1 : R) ^ (k + 1) * inverseDelta μ P (n - s + (k + 1)) (k + 1))) =
          ((-1 : R) ^ (s + 1) * (-1 : R) ^ (s - (k + 1)) * (-1 : R) ^ (k + 1)) *
            (inverseDelta μ P (n - s + (k + 1)) (k + 1) *
              (P (n + 1)).coeff (n - s + (k + 1))) := by ring
      _ = -(inverseDelta μ P (n - s + (k + 1)) (k + 1) *
            (P (n + 1)).coeff (n - s + (k + 1))) := by rw [hpow]; ring
  rw [h0, htail]
  ring

/-- Over any commutative ring `R`, for any eigenvalue sequence `μ` and monic degree-graded
polynomial sequence `P`, the inverse-problem array satisfies the triangular system
$\sum_{k=0}^{n-m} \delta_{m+k}^{(k)} b_{n, m+k} = \mu_n b_{n, m}$ for all `m ≤ n`. -/
theorem inverseDelta_sum_mul_coeff (μ : ℕ → R) {P : ℕ → R[X]} (hP : IsMonicDegSeq P)
    {n m : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.range (n - m + 1), inverseDelta μ P (m + k) k * (P n).coeff (m + k) =
      μ n * (P n).coeff m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  cases r with
  | zero =>
    simp
  | succ s =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hsplit :
        (∑ x ∈ Finset.range s,
            inverseDelta μ P (m + (x + 1)) (x + 1) * (P (m + (s + 1))).coeff (m + (x + 1))) =
          ∑ k ∈ Finset.Icc 1 s,
            inverseDelta μ P (m + k) k * (P (m + (s + 1))).coeff (m + k) :=
      Finset.sum_nbij' (fun x => x + 1) (fun k => k - 1)
        (fun x hx => by rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun _ _ => by omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
        (fun _ _ => rfl)
    have hexp := inverseDelta_succ_succ μ P (n := m + s) (s := s) (by omega)
    have hadd : m + s + 1 = m + (s + 1) := by omega
    have hsub : m + s - s = m := by omega
    have hself : (P (m + (s + 1))).coeff (m + (s + 1)) = 1 := hP.coeff_self (m + (s + 1))
    rw [hadd, hsub] at hexp
    rw [hsplit, add_zero, inverseDelta_zero, ← hadd, hadd, hself, mul_one, hexp]
    ring

end InverseDelta

namespace BochnerOperator

/-- Round-trip uniqueness: if `L : BochnerOperator R N` admits `P` as a monic degree-graded
eigenpolynomial sequence with eigenvalues `μ`, then `L.delta` agrees identically with
`inverseDelta μ P`. -/
theorem delta_eq_inverseDelta {R : Type*} [CommRing R] {N : ℕ} {L : BochnerOperator R N}
    {P : ℕ → R[X]} {μ : ℕ → R} (hP : L.IsEigenpolynomialSeq P μ) (n k : ℕ) :
    L.delta n k = inverseDelta μ P n k := by
  by_cases hkn : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    clear hkn
    rw [Nat.add_comm k m]
    induction k using Nat.strong_induction_on generalizing m with
    | ind k ih =>
      cases k with
      | zero =>
        rw [add_zero, inverseDelta_zero, ← L.eigenvalue_eq_delta_zero hP m]
      | succ s =>
        have hdeg : (P (m + (s + 1))).natDegree ≤ m + (s + 1) :=
          (hP.isMonicDegSeq.natDegree (m + (s + 1))).le
        have heig := (L.eigenEq_iff_delta_sum hdeg (μ (m + (s + 1)))).mp
          (hP.eigenEq (m + (s + 1))) m (Nat.le_add_right m (s + 1))
        have hcut :
            ∑ j ∈ Finset.range (N + 1),
                L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) =
              ∑ j ∈ Finset.range (s + 2),
                L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) := by
          have h1 :
              ∑ j ∈ Finset.range (N + 1),
                  L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) =
                ∑ j ∈ Finset.range (min N (s + 1) + 1),
                  L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) :=
            (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left N (s + 1)) 1))
              fun j hj hnj => by
                rw [Finset.mem_range] at hj hnj
                rw [hP.isMonicDegSeq.coeff_of_lt (by omega), mul_zero]).symm
          have h2 :
              ∑ j ∈ Finset.range (s + 2),
                  L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) =
                ∑ j ∈ Finset.range (min N (s + 1) + 1),
                  L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) :=
            (Finset.sum_subset (Finset.range_mono
                (Nat.add_le_add_right (min_le_right N (s + 1)) 1))
              fun j hj hnj => by
                rw [Finset.mem_range] at hj hnj
                rw [L.delta_eq_zero_of_order_lt (by omega), zero_mul]).symm
          exact h1.trans h2.symm
        have hinv := inverseDelta_sum_mul_coeff μ hP.isMonicDegSeq
          (n := m + (s + 1)) (m := m) (Nat.le_add_right m (s + 1))
        rw [Nat.add_sub_cancel_left] at hinv
        rw [hcut, ← hinv] at heig
        rw [show s + 2 = s + 1 + 1 by omega] at heig
        conv_lhs at heig => rw [Finset.sum_range_succ]
        conv_rhs at heig => rw [Finset.sum_range_succ]
        have hpref :
            ∑ j ∈ Finset.range (s + 1), L.delta (m + j) j * (P (m + (s + 1))).coeff (m + j) =
              ∑ j ∈ Finset.range (s + 1),
                inverseDelta μ P (m + j) j * (P (m + (s + 1))).coeff (m + j) :=
          Finset.sum_congr rfl fun j hj => by
            rw [ih j (Finset.mem_range.mp hj) m]
        rw [hpref, hP.isMonicDegSeq.coeff_self (m + (s + 1)), mul_one, mul_one] at heig
        exact add_left_cancel heig
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [L.delta_of_gt hlt, inverseDelta_of_gt μ P hlt]

end BochnerOperator

/-! ### Reconstructed Operator Coefficients and Infinite-Order Differential Operator -/

section InverseOp

/-- Reconstructed coefficient $a_{n, j}$ of the candidate operator $L$, defined for $j \le n$ by
$a_{n, n-k} = \frac{1}{n!} \sum_{i=k}^n \binom{n}{i} (-1)^{n-i} \delta_i^{(k)}$ (with $k = n - j$)
and $0$ for $j > n$. -/
@[expose] noncomputable def inverseCoeff {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X])
    (n j : ℕ) : K :=
  if j ≤ n then
    (1 / (n.factorial : K)) *
      ∑ i ∈ Finset.Icc (n - j) n,
        (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i (n - j)
  else 0

/-- Definitional equation for `inverseCoeff`. -/
theorem inverseCoeff_def {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) (n j : ℕ) :
    inverseCoeff μ P n j =
      if j ≤ n then
        (1 / (n.factorial : K)) *
          ∑ i ∈ Finset.Icc (n - j) n,
            (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i (n - j)
      else 0 := rfl

/-- Explicit reverse-indexed formula for `inverseCoeff μ P n (n - k)` when `k ≤ n`:
$a_{n, n-k} = \frac{1}{n!} \sum_{i=k}^n \binom{n}{i} (-1)^{n-i} \delta_i^{(k)}$. -/
theorem inverseCoeff_sub {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) {n k : ℕ}
    (hkn : k ≤ n) :
    inverseCoeff μ P n (n - k) =
      (1 / (n.factorial : K)) *
        ∑ i ∈ Finset.Icc k n,
          (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i k := by
  rw [inverseCoeff_def, ite_eq_left_iff.mpr (fun h => absurd (Nat.sub_le n k) h),
    show n - (n - k) = k by omega]

/-- Vanishing of `inverseCoeff μ P n j` for `n < j`. -/
@[simp, grind =]
theorem inverseCoeff_of_gt {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) {n j : ℕ}
    (hnj : n < j) : inverseCoeff μ P n j = 0 := by
  rw [inverseCoeff_def, ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_le.mpr hnj))]

/-- Zeroth reconstructed coefficient `inverseCoeff μ P 0 0 = μ 0`. -/
theorem inverseCoeff_zero_zero {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) :
    inverseCoeff μ P 0 0 = μ 0 := by
  rw [inverseCoeff_def]
  simp

/-- Reconstructed coefficient polynomial $a_n(X) = \sum_{j=0}^n a_{n,j} X^j$ of degree `≤ n`. -/
@[expose] noncomputable def inverseCoeffPoly {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X])
    (n : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (inverseCoeff μ P n j) * Polynomial.X ^ j

/-- Definitional equation for `inverseCoeffPoly`. -/
theorem inverseCoeffPoly_def {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) (n : ℕ) :
    inverseCoeffPoly μ P n =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (inverseCoeff μ P n j) * Polynomial.X ^ j := rfl

/-- Coefficient evaluation for `inverseCoeffPoly`. -/
@[simp, grind =]
theorem coeff_inverseCoeffPoly {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) (n j : ℕ) :
    (inverseCoeffPoly μ P n).coeff j = inverseCoeff μ P n j := by
  rw [inverseCoeffPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hjn : j ≤ n
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj.symm]
    · intro hj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hj
  · have hnj : n < j := Nat.lt_of_not_ge hjn
    rw [inverseCoeff_of_gt μ P hnj]
    exact Finset.sum_eq_zero fun r hr => by
      have hrn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp [show j ≠ r by omega]

/-- Degree bound `(inverseCoeffPoly μ P n).natDegree ≤ n`. -/
theorem natDegree_inverseCoeffPoly_le {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X])
    (n : ℕ) : (inverseCoeffPoly μ P n).natDegree ≤ n := by
  rw [inverseCoeffPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Zeroth reconstructed coefficient polynomial `inverseCoeffPoly μ P 0 = C (μ 0)`. -/
theorem inverseCoeffPoly_zero {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) :
    inverseCoeffPoly μ P 0 = Polynomial.C (μ 0) := by
  rw [inverseCoeffPoly_def]
  simp [inverseCoeff_zero_zero]

/-- Triangular binomial-factorial reconstruction relating `inverseDelta` and the coefficients of
`inverseCoeffPoly` over any field of characteristic zero. -/
theorem inverseDelta_eq_sum_coeff_inverseCoeffPoly {K : Type*} [Field K] [CharZero K]
    (μ : ℕ → K) (P : ℕ → K[X]) {n k : ℕ} (hkn : k ≤ n) :
    inverseDelta μ P n k =
      ∑ i ∈ Finset.Icc k n,
        (n.choose i : K) * (i.factorial : K) * (inverseCoeffPoly μ P i).coeff (i - k) := by
  refine (delta_eq_iff_coeff_eq_div_factorial
    (fun i j => (inverseCoeffPoly μ P i).coeff j) (inverseDelta μ P)).mpr ?_ n k hkn
  intro m s hsm
  rw [coeff_inverseCoeffPoly, inverseCoeff_sub μ P hsm]

private lemma support_diffOpTerm_subset {R : Type*} [CommRing R] (a : ℕ → R[X]) (Q : R[X])
    {M : ℕ} (hQM : Q.natDegree ≤ M) :
    Function.support (fun i : ℕ => a i * Polynomial.derivative^[i] Q) ⊆
      (Finset.range (M + 1) : Set ℕ) := by
  intro i hi
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  apply hi
  have hQlt : Q.natDegree < i := by omega
  dsimp only
  rw [Polynomial.iterate_derivative_eq_zero hQlt, mul_zero]

/-- The infinite-order formal differential operator $L = \sum_{i=0}^{+\infty} a_i(X) \partial_X^i$
acting `R`-linearly on `R[X]`, encoded canonically via `finsum` since `∂_X^i Q = 0` for
`i > Q.natDegree`. -/
@[expose] noncomputable def infDiffOp {R : Type*} [CommRing R] (a : ℕ → R[X]) :
    R[X] →ₗ[R] R[X] where
  toFun Q := ∑ᶠ i : ℕ, a i * Polynomial.derivative^[i] Q
  map_add' Q₁ Q₂ := by
    let M := max Q₁.natDegree Q₂.natDegree
    have hadd : (Q₁ + Q₂).natDegree ≤ M :=
      (Polynomial.natDegree_add_le Q₁ Q₂).trans le_rfl
    rw [finsum_eq_sum_of_support_subset _ (support_diffOpTerm_subset a (Q₁ + Q₂) hadd),
      finsum_eq_sum_of_support_subset _ (support_diffOpTerm_subset a Q₁ (le_max_left _ _)),
      finsum_eq_sum_of_support_subset _ (support_diffOpTerm_subset a Q₂ (le_max_right _ _)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterate_derivative_add_priv, mul_add]
  map_smul' c Q := by
    have hsmul : (c • Q).natDegree ≤ Q.natDegree := by
      rw [Polynomial.smul_eq_C_mul]
      exact Polynomial.natDegree_C_mul_le c Q
    rw [finsum_eq_sum_of_support_subset _ (support_diffOpTerm_subset a (c • Q) hsmul),
      finsum_eq_sum_of_support_subset _ (support_diffOpTerm_subset a Q le_rfl),
      RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.iterate_derivative_smul, Algebra.mul_smul_comm]

/-- Definitional equation for `infDiffOp`. -/
theorem infDiffOp_def {R : Type*} [CommRing R] (a : ℕ → R[X]) (Q : R[X]) :
    infDiffOp a Q = ∑ᶠ i : ℕ, a i * Polynomial.derivative^[i] Q := rfl

/-- Evaluation of `infDiffOp` as a `finsum`. -/
@[simp, grind =]
theorem infDiffOp_apply_eq_finsum {R : Type*} [CommRing R] (a : ℕ → R[X]) (Q : R[X]) :
    infDiffOp a Q = ∑ᶠ i : ℕ, a i * Polynomial.derivative^[i] Q := rfl

/-- Finite-range evaluation of `infDiffOp a Q` for any bound `M ≥ Q.natDegree`. -/
theorem infDiffOp_apply_eq_sum_range {R : Type*} [CommRing R] (a : ℕ → R[X]) {Q : R[X]}
    {M : ℕ} (hQM : Q.natDegree ≤ M) :
    infDiffOp a Q = ∑ i ∈ Finset.range (M + 1), a i * Polynomial.derivative^[i] Q := by
  rw [infDiffOp_def]
  exact finsum_eq_sum_of_support_subset _ (support_diffOpTerm_subset a Q hQM)

/-- For any finite-order `L : BochnerOperator R N`, `L.toLinearMap` equals
`infDiffOp L.coeffPoly`. -/
theorem BochnerOperator.toLinearMap_eq_infDiffOp {R : Type*} [CommRing R] {N : ℕ}
    (L : BochnerOperator R N) (Q : R[X]) :
    L.toLinearMap Q = infDiffOp L.coeffPoly Q := by
  rw [infDiffOp_apply_eq_sum_range L.coeffPoly (le_max_right N Q.natDegree), L.toLinearMap_apply]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_left N Q.natDegree) 1))
    fun i hi hni => ?_
  rw [Finset.mem_range] at hi hni
  rw [L.coeffPoly_eq_zero_of_gt i (by omega), zero_mul]

/-- The infinite-order differential operator associated with the inverse-problem coefficients
`inverseCoeffPoly μ P`. -/
@[expose] noncomputable def inverseInfOp {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) :
    K[X] →ₗ[K] K[X] :=
  infDiffOp (inverseCoeffPoly μ P)

/-- Definitional equation for `inverseInfOp`. -/
theorem inverseInfOp_def {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) :
    inverseInfOp μ P = infDiffOp (inverseCoeffPoly μ P) := rfl

/-- Evaluation of `inverseInfOp` as a `finsum`. -/
@[simp, grind =]
theorem inverseInfOp_apply {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X]) (Q : K[X]) :
    inverseInfOp μ P Q =
      ∑ᶠ i : ℕ, inverseCoeffPoly μ P i * Polynomial.derivative^[i] Q := rfl

/-- Finite-range evaluation of `inverseInfOp μ P Q` for any bound `M ≥ Q.natDegree`. -/
theorem inverseInfOp_apply_eq_sum_range {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X])
    {Q : K[X]} {M : ℕ} (hQM : Q.natDegree ≤ M) :
    inverseInfOp μ P Q =
      ∑ i ∈ Finset.range (M + 1), inverseCoeffPoly μ P i * Polynomial.derivative^[i] Q :=
  infDiffOp_apply_eq_sum_range (inverseCoeffPoly μ P) hQM

private noncomputable def truncBochnerOp {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X])
    (n : ℕ) : BochnerOperator K n where
  coeffPoly i := if i ≤ n then inverseCoeffPoly μ P i else 0
  degree_coeffPoly_le i := by
    split_ifs with hin
    · exact natDegree_inverseCoeffPoly_le μ P i
    · simp
  coeffPoly_eq_zero_of_gt i hin := by
    split_ifs with h
    · omega
    · rfl

private lemma truncBochnerOp_toLinearMap_eq {K : Type*} [Field K] (μ : ℕ → K) (P : ℕ → K[X])
    {Q : K[X]} {n : ℕ} (hQn : Q.natDegree ≤ n) :
    (truncBochnerOp μ P n).toLinearMap Q = inverseInfOp μ P Q := by
  rw [BochnerOperator.toLinearMap_apply, inverseInfOp_apply_eq_sum_range μ P hQn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [truncBochnerOp, hin]

private lemma truncBochnerOp_delta_eq {K : Type*} [Field K] [CharZero K]
    (μ : ℕ → K) (P : ℕ → K[X]) {n m k : ℕ} (hmn : m ≤ n) :
    (truncBochnerOp μ P n).delta m k = inverseDelta μ P m k := by
  by_cases hkm : k ≤ m
  · rw [BochnerOperator.delta_of_le _ hkm, inverseDelta_eq_sum_coeff_inverseCoeffPoly μ P hkm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hin : i ≤ n := him.trans hmn
    simp [truncBochnerOp, hin]
  · have hlt : m < k := Nat.lt_of_not_ge hkm
    rw [BochnerOperator.delta_of_gt _ hlt, inverseDelta_of_gt μ P hlt]

/-- Over any field `K` of characteristic zero, the reconstructed infinite-order differential
operator `inverseInfOp μ P` unconditionally maps every term `P n` of any monic degree-graded
sequence `P` to `C (μ n) * P n`. -/
theorem inverseInfOp_apply_eigenpoly {K : Type*} [Field K] [CharZero K] (μ : ℕ → K)
    {P : ℕ → K[X]} (hP : IsMonicDegSeq P) (n : ℕ) :
    inverseInfOp μ P (P n) = Polynomial.C (μ n) * P n := by
  have hdeg : (P n).natDegree ≤ n := (hP.natDegree n).le
  rw [← truncBochnerOp_toLinearMap_eq μ P hdeg,
    (truncBochnerOp μ P n).eigenEq_iff_delta_sum hdeg (μ n)]
  intro m hmn
  have hcut :
      ∑ k ∈ Finset.range (n + 1),
          (truncBochnerOp μ P n).delta (m + k) k * (P n).coeff (m + k) =
        ∑ k ∈ Finset.range (n - m + 1),
          inverseDelta μ P (m + k) k * (P n).coeff (m + k) := by
    have hsub :
        ∑ k ∈ Finset.range (n + 1),
            (truncBochnerOp μ P n).delta (m + k) k * (P n).coeff (m + k) =
          ∑ k ∈ Finset.range (n - m + 1),
            (truncBochnerOp μ P n).delta (m + k) k * (P n).coeff (m + k) :=
      (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le n m) 1))
        fun k hk hnk => by
          rw [Finset.mem_range] at hk hnk
          rw [hP.coeff_of_lt (by omega), mul_zero]).symm
    rw [hsub]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [truncBochnerOp_delta_eq μ P (by omega)]
  rw [hcut]
  exact inverseDelta_sum_mul_coeff μ hP hmn

end InverseOp

/-! ### Theorem 6: Finite-Order Characterization and Uniqueness -/

section Theorem6

/-- Finite-order condition on an array `δ : ℕ → ℕ → R` at order `N`: for `n ≥ N + 1` and `k ≤ N`,
$\delta_n^{(k)} = \sum_{i=k}^N (-1)^{N-i} \binom{n}{i} \binom{n-i-1}{N-i} \delta_i^{(k)}$, and
$\delta_n^{(k)} = 0$ whenever $n \ge k > N$. -/
@[expose] def SatisfiesOrderBound {R : Type*} [CommRing R] (δ : ℕ → ℕ → R) (N : ℕ) : Prop :=
  (∀ n : ℕ, N + 1 ≤ n → ∀ k ≤ N,
    δ n k =
      ∑ i ∈ Finset.Icc k N,
        (-1 : R) ^ (N - i) * (n.choose i : R) * ((n - i - 1).choose (N - i) : R) * δ i k) ∧
    (∀ n k : ℕ, N < k → k ≤ n → δ n k = 0)

/-- Definitional characterization of `SatisfiesOrderBound`. -/
theorem satisfiesOrderBound_def {R : Type*} [CommRing R] (δ : ℕ → ℕ → R) (N : ℕ) :
    SatisfiesOrderBound δ N ↔
      (∀ n : ℕ, N + 1 ≤ n → ∀ k ≤ N,
        δ n k =
          ∑ i ∈ Finset.Icc k N,
            (-1 : R) ^ (N - i) * (n.choose i : R) *
              ((n - i - 1).choose (N - i) : R) * δ i k) ∧
        (∀ n k : ℕ, N < k → k ≤ n → δ n k = 0) := Iff.rfl

/-- Unfolding equivalence for `SatisfiesOrderBound`. -/
@[simp, grind =]
theorem satisfiesOrderBound_iff {R : Type*} [CommRing R] (δ : ℕ → ℕ → R) (N : ℕ) :
    SatisfiesOrderBound δ N ↔
      (∀ n : ℕ, N + 1 ≤ n → ∀ k ≤ N,
        δ n k =
          ∑ i ∈ Finset.Icc k N,
            (-1 : R) ^ (N - i) * (n.choose i : R) *
              ((n - i - 1).choose (N - i) : R) * δ i k) ∧
        (∀ n k : ℕ, N < k → k ≤ n → δ n k = 0) := Iff.rfl

/-- Every `L : BochnerOperator R N` has its `L.delta` satisfying `SatisfiesOrderBound L.delta N`.
-/
theorem BochnerOperator.satisfiesOrderBound_delta {R : Type*} [CommRing R] {N : ℕ}
    (L : BochnerOperator R N) : SatisfiesOrderBound L.delta N :=
  ⟨fun _ hn k _ => L.delta_eq_sum_of_gt hn k,
    fun _ _ hkN hkn => L.delta_eq_zero_of_gt_order hkN hkn⟩

private lemma inverseCoeffPoly_eq_zero_of_satisfiesOrderBound {K : Type*} [Field K]
    (μ : ℕ → K) (P : ℕ → K[X]) {N : ℕ} (hord : SatisfiesOrderBound (inverseDelta μ P) N) :
    ∀ n : ℕ, N < n → inverseCoeffPoly μ P n = 0 := by
  intro n hnN
  have hn : N + 1 ≤ n := hnN
  ext j
  rw [coeff_inverseCoeffPoly, Polynomial.coeff_zero]
  by_cases hjn : j ≤ n
  · obtain ⟨k, hkn, rfl⟩ : ∃ k ≤ n, j = n - k := ⟨n - j, Nat.sub_le n j, by omega⟩
    rw [inverseCoeff_sub μ P hkn]
    by_cases hkN : k ≤ N
    · have hIcc : Finset.Icc k n = Finset.Icc k N ∪ Finset.Icc (N + 1) n := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc k N) (Finset.Icc (N + 1) n) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 => by
          rw [Finset.mem_Icc] at hi1 hi2; omega
      have htail :
          ∑ i ∈ Finset.Icc (N + 1) n,
              (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i k =
            ∑ ℓ ∈ Finset.Icc k N,
              (∑ i ∈ Finset.Icc (N + 1) n,
                (n.choose i : K) * (-1 : K) ^ (n - i) * (-1 : K) ^ (N - ℓ) *
                  (i.choose ℓ : K) * ((i - ℓ - 1).choose (N - ℓ) : K)) *
                inverseDelta μ P ℓ k := by
        have hsub :
            ∑ i ∈ Finset.Icc (N + 1) n,
                (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i k =
              ∑ i ∈ Finset.Icc (N + 1) n, ∑ ℓ ∈ Finset.Icc k N,
                (n.choose i : K) * (-1 : K) ^ (n - i) * (-1 : K) ^ (N - ℓ) *
                  (i.choose ℓ : K) * ((i - ℓ - 1).choose (N - ℓ) : K) *
                  inverseDelta μ P ℓ k :=
          Finset.sum_congr rfl fun i hi => by
            rw [hord.1 i (Finset.mem_Icc.mp hi).1 k hkN, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            ring
        rw [hsub, Finset.sum_comm]
        exact Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_mul]
      have hsum0 :
          ∑ i ∈ Finset.Icc k n,
              (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i k = 0 := by
        rw [hIcc, Finset.sum_union hdisj, htail, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun ℓ hℓ => ?_
        have hvan := order_bound_vanish_coeff (R := K) N n ℓ (Finset.mem_Icc.mp hℓ).2 hn
        linear_combination hvan * inverseDelta μ P ℓ k
      rw [hsum0, mul_zero]
    · have hNk : N < k := Nat.lt_of_not_ge hkN
      have hsum0 :
          ∑ i ∈ Finset.Icc k n,
              (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i k = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [hord.2 i k hNk (Finset.mem_Icc.mp hi).1, mul_zero]
      rw [hsum0, mul_zero]
  · exact inverseCoeff_of_gt μ P (Nat.lt_of_not_ge hjn)

/-- Over any field `K` of characteristic zero, given `μ : ℕ → K`, a monic degree-graded sequence
`P : ℕ → K[X]`, and `N : ℕ`, the reconstructed operator `inverseInfOp μ P` truncates to order `N`
and realizes `(P, μ)` if and only if `SatisfiesOrderBound (inverseDelta μ P) N`. -/
theorem inverse_problem_iff {K : Type*} [Field K] [CharZero K] (μ : ℕ → K) {P : ℕ → K[X]}
    (hP : IsMonicDegSeq P) (N : ℕ) :
    ((∀ i : ℕ, N < i → inverseCoeffPoly μ P i = 0) ∧
        (∀ n : ℕ, inverseInfOp μ P (P n) = Polynomial.C (μ n) * P n)) ↔
      SatisfiesOrderBound (inverseDelta μ P) N := by
  constructor
  · rintro ⟨hvan, _⟩
    let L : BochnerOperator K N :=
      { coeffPoly := inverseCoeffPoly μ P
        degree_coeffPoly_le := natDegree_inverseCoeffPoly_le μ P
        coeffPoly_eq_zero_of_gt := hvan }
    have hδ : ∀ n k : ℕ, L.delta n k = inverseDelta μ P n k := by
      intro n k
      by_cases hkn : k ≤ n
      · rw [L.delta_of_le hkn, inverseDelta_eq_sum_coeff_inverseCoeffPoly μ P hkn]
      · have hlt : n < k := Nat.lt_of_not_ge hkn
        rw [L.delta_of_gt hlt, inverseDelta_of_gt μ P hlt]
    have hord := L.satisfiesOrderBound_delta
    simpa only [satisfiesOrderBound_iff, hδ] using hord
  · intro hord
    exact ⟨inverseCoeffPoly_eq_zero_of_satisfiesOrderBound μ P hord,
      inverseInfOp_apply_eigenpoly μ hP⟩

/-- Normalized (`μ 0 = 0`) version of the inverse-problem characterization over any field of
characteristic zero, expressing the eigenvalue equation using the $i = 1, \dots, N$ sum
$\sum_{i=1}^N a_i(X) \partial_X^i P_n = \mu_n P_n$. -/
theorem inverse_problem_normalized_iff {K : Type*} [Field K] [CharZero K] {μ : ℕ → K}
    (hμ0 : μ 0 = 0) {P : ℕ → K[X]} (hP : IsMonicDegSeq P) (N : ℕ) :
    ((∀ i : ℕ, N < i → inverseCoeffPoly μ P i = 0) ∧
        (∀ n : ℕ,
          ∑ i ∈ Finset.Icc 1 N,
              inverseCoeffPoly μ P i * Polynomial.derivative^[i] (P n) =
            Polynomial.C (μ n) * P n)) ↔
      SatisfiesOrderBound (inverseDelta μ P) N := by
  constructor
  · rintro ⟨hvan, _⟩
    exact (inverse_problem_iff μ hP N).mp ⟨hvan, inverseInfOp_apply_eigenpoly μ hP⟩
  · intro hord
    obtain ⟨hvan, heig⟩ := (inverse_problem_iff μ hP N).mpr hord
    refine ⟨hvan, fun n => ?_⟩
    have h0 : inverseCoeffPoly μ P 0 = 0 := by
      rw [inverseCoeffPoly_zero, hμ0, map_zero]
    have hsum_eq :
        inverseInfOp μ P (P n) =
          ∑ i ∈ Finset.Icc 1 N, inverseCoeffPoly μ P i * Polynomial.derivative^[i] (P n) := by
      rw [inverseInfOp_apply_eq_sum_range μ P (le_max_right N (P n).natDegree)]
      have h1 :
          ∑ i ∈ Finset.range (max N (P n).natDegree + 1),
              inverseCoeffPoly μ P i * Polynomial.derivative^[i] (P n) =
            ∑ i ∈ Finset.range (N + 1),
              inverseCoeffPoly μ P i * Polynomial.derivative^[i] (P n) :=
        (Finset.sum_subset (Finset.range_mono
            (Nat.add_le_add_right (le_max_left N (P n).natDegree) 1))
          fun i hi hni => by
            rw [Finset.mem_range] at hi hni
            rw [hvan i (by omega), zero_mul]).symm
      rw [h1, Finset.sum_range_succ']
      have hsub :
          ∑ k ∈ Finset.range N,
              inverseCoeffPoly μ P (k + 1) * Polynomial.derivative^[k + 1] (P n) =
            ∑ i ∈ Finset.Icc 1 N,
              inverseCoeffPoly μ P i * Polynomial.derivative^[i] (P n) :=
        Finset.sum_nbij' (fun k => k + 1) (fun i => i - 1)
          (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
          (fun i hi => by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
          (fun _ _ => by omega)
          (fun i hi => by rw [Finset.mem_Icc] at hi; omega)
          (fun _ _ => rfl)
      rw [hsub, h0, zero_mul, add_zero]
    rw [← hsum_eq]
    exact heig n

/-- Coefficient-uniqueness theorem: over any field `K` of characteristic zero, every order-`N`
Bochner operator `L` realizing `(P, μ)` has `L.coeffPoly = inverseCoeffPoly μ P`. -/
theorem BochnerOperator.coeffPoly_eq_inverseCoeffPoly_of_isEigenpolynomialSeq
    {K : Type*} [Field K] [CharZero K] {N : ℕ} {L : BochnerOperator K N} {P : ℕ → K[X]}
    {μ : ℕ → K} (hL : L.IsEigenpolynomialSeq P μ) :
    L.coeffPoly = inverseCoeffPoly μ P := by
  funext n
  ext j
  rw [coeff_inverseCoeffPoly]
  by_cases hjn : j ≤ n
  · obtain ⟨k, hkn, rfl⟩ : ∃ k ≤ n, j = n - k := ⟨n - j, Nat.sub_le n j, by omega⟩
    have hfac := L.factorial_mul_coeff_coeffPoly_eq_delta (n := n) (k := k) hkn
    have hne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hδ :
        ∑ i ∈ Finset.Icc k n, (n.choose i : K) * (-1 : K) ^ (n - i) * L.delta i k =
          ∑ i ∈ Finset.Icc k n,
            (n.choose i : K) * (-1 : K) ^ (n - i) * inverseDelta μ P i k :=
      Finset.sum_congr rfl fun i _ => by rw [BochnerOperator.delta_eq_inverseDelta hL i k]
    rw [hδ] at hfac
    rw [inverseCoeff_sub μ P hkn]
    field_simp [hne]
    rw [mul_comm]
    exact hfac
  · have hnj : n < j := Nat.lt_of_not_ge hjn
    rw [L.coeff_coeffPoly_eq_zero_of_lt hnj, inverseCoeff_of_gt μ P hnj]

/-- Necessary and sufficient condition for existence of an order-`N` Bochner operator realizing
`(P, μ)` over any field `K` of characteristic zero. -/
theorem exists_bochnerOperator_isEigenpolynomialSeq_iff {K : Type*} [Field K] [CharZero K]
    (μ : ℕ → K) {P : ℕ → K[X]} (hP : IsMonicDegSeq P) (N : ℕ) :
    (∃ L : BochnerOperator K N, L.IsEigenpolynomialSeq P μ) ↔
      SatisfiesOrderBound (inverseDelta μ P) N := by
  constructor
  · rintro ⟨L, hL⟩
    have hδ : ∀ n k : ℕ, L.delta n k = inverseDelta μ P n k :=
      BochnerOperator.delta_eq_inverseDelta hL
    have hord := L.satisfiesOrderBound_delta
    simpa only [satisfiesOrderBound_iff, hδ] using hord
  · intro hord
    obtain ⟨hvan, heig⟩ := (inverse_problem_iff μ hP N).mpr hord
    let L : BochnerOperator K N :=
      { coeffPoly := inverseCoeffPoly μ P
        degree_coeffPoly_le := natDegree_inverseCoeffPoly_le μ P
        coeffPoly_eq_zero_of_gt := hvan }
    refine ⟨L, hP, fun n => ?_⟩
    rw [L.toLinearMap_eq_infDiffOp]
    exact heig n

/-- Existence and uniqueness of the order-`N` Bochner operator realizing `(P, μ)` whenever
`SatisfiesOrderBound (inverseDelta μ P) N` holds over a field of characteristic zero. -/
theorem existsUnique_bochnerOperator_isEigenpolynomialSeq {K : Type*} [Field K] [CharZero K]
    {μ : ℕ → K} {P : ℕ → K[X]} (hP : IsMonicDegSeq P) {N : ℕ}
    (hord : SatisfiesOrderBound (inverseDelta μ P) N) :
    ∃! L : BochnerOperator K N, L.IsEigenpolynomialSeq P μ := by
  obtain ⟨L, hL⟩ := (exists_bochnerOperator_isEigenpolynomialSeq_iff μ hP N).mpr hord
  refine ⟨L, hL, fun L' hL' => BochnerOperator.ext ?_⟩
  rw [BochnerOperator.coeffPoly_eq_inverseCoeffPoly_of_isEigenpolynomialSeq hL',
    BochnerOperator.coeffPoly_eq_inverseCoeffPoly_of_isEigenpolynomialSeq hL]

/-- Normalized (`IsNormalized`) existence characterization over any field of characteristic zero:
an order-`N` normalized Bochner operator realizes `(P, μ)` iff `μ 0 = 0` and
`SatisfiesOrderBound (inverseDelta μ P) N`. -/
theorem exists_normalized_bochnerOperator_isEigenpolynomialSeq_iff
    {K : Type*} [Field K] [CharZero K] (μ : ℕ → K) {P : ℕ → K[X]} (hP : IsMonicDegSeq P)
    (N : ℕ) :
    (∃ L : BochnerOperator K N, L.IsNormalized ∧ L.IsEigenpolynomialSeq P μ) ↔
      μ 0 = 0 ∧ SatisfiesOrderBound (inverseDelta μ P) N := by
  constructor
  · rintro ⟨L, hLnorm, hL⟩
    exact ⟨(L.isNormalized_iff_eigenvalue_zero hL).mp hLnorm,
      (exists_bochnerOperator_isEigenpolynomialSeq_iff μ hP N).mp ⟨L, hL⟩⟩
  · rintro ⟨hμ0, hord⟩
    obtain ⟨L, hL⟩ := (exists_bochnerOperator_isEigenpolynomialSeq_iff μ hP N).mpr hord
    exact ⟨L, (L.isNormalized_iff_eigenvalue_zero hL).mpr hμ0, hL⟩

end Theorem6

/-! ### Non-Degenerate Intended-Domain Benchmark and Sharpness Witness -/

section Benchmark

private noncomputable def shiftMonicBochnerOp : BochnerOperator ℚ 2 where
  coeffPoly i :=
    if i = 1 then 3 * (Polynomial.X + 1)
    else if i = 2 then (Polynomial.X + 1) ^ 2
    else 0
  degree_coeffPoly_le i := by
    split_ifs with h1 h2
    · subst h1
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · subst h2
      exact (Polynomial.natDegree_pow_le).trans (by norm_num)
    · simp
  coeffPoly_eq_zero_of_gt i hi := by
    split_ifs with h1 h2 <;> first | omega | rfl

private lemma iterate_derivative_X_add_one (n : ℕ) :
    Polynomial.derivative ((Polynomial.X + 1 : ℚ[X]) ^ n) =
      (n : ℚ) • (Polynomial.X + 1 : ℚ[X]) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, mul_one, Nat.succ_sub_one, Polynomial.smul_eq_C_mul]

private lemma shiftMonicBochnerOp_isEigen :
    shiftMonicBochnerOp.IsEigenpolynomialSeq
      (fun n : ℕ => (Polynomial.X + 1 : ℚ[X]) ^ n)
      (fun n : ℕ => (n : ℚ) ^ 2 + 2 * (n : ℚ)) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have hmon : (Polynomial.X + 1 : ℚ[X]).Monic := Polynomial.monic_X_add_C 1
    have hdeg1 : (Polynomial.X + 1 : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    exact ⟨hmon.pow n, by rw [hmon.natDegree_pow, hdeg1, mul_one]⟩
  · rw [shiftMonicBochnerOp.toLinearMap_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [shiftMonicBochnerOp, OfNat.zero_ne_ofNat, ↓reduceIte,
      Nat.reduceEqDiff, zero_mul, zero_add]
    rw [Function.iterate_one, Function.iterate_succ_apply', Function.iterate_one,
      iterate_derivative_X_add_one n, Polynomial.derivative_smul,
      iterate_derivative_X_add_one (n - 1)]
    rcases n with _ | _ | m
    · simp
    · simp only [zero_add, Nat.cast_one, tsub_self, pow_zero, one_smul, mul_one,
        CharP.cast_eq_zero, zero_tsub, zero_smul, smul_zero, mul_zero, add_zero, one_pow, map_add,
        map_one, pow_one, mul_eq_mul_right_iff]
      left
      rw [map_ofNat]
      norm_num
    · simp only [Polynomial.smul_eq_C_mul, Nat.add_sub_cancel, map_add, map_mul, map_pow,
        map_natCast, map_ofNat]
      push_cast
      rw [pow_succ _ (m + 1), pow_succ _ m]
      ring

/-- Intended-domain order-`2` benchmark over `ℚ`: for the non-monomial sequence
$P_n(X) = (X + 1)^n$ and eigenvalues $\mu_n = n^2 + 2n$, `inverseCoeffPoly` recovers the
non-diagonal order-`2` Bochner operator $a_0 = 0$, $a_1(X) = 3(X + 1)$, $a_2(X) = (X + 1)^2$,
$a_i = 0$ ($i > 2$), and `SatisfiesOrderBound (inverseDelta μ P) 2` holds. -/
theorem benchmark_inverseCoeffPoly_order_two :
    let μ : ℕ → ℚ := fun n => (n : ℚ) ^ 2 + 2 * (n : ℚ)
    let P : ℕ → ℚ[X] := fun n => (Polynomial.X + 1 : ℚ[X]) ^ n
    inverseCoeffPoly μ P 0 = 0 ∧
      inverseCoeffPoly μ P 1 = 3 * (Polynomial.X + 1) ∧
      inverseCoeffPoly μ P 2 = (Polynomial.X + 1) ^ 2 ∧
      (∀ i : ℕ, 2 < i → inverseCoeffPoly μ P i = 0) ∧
      SatisfiesOrderBound (inverseDelta μ P) 2 := by
  intro μ P
  have hcoeff :=
    BochnerOperator.coeffPoly_eq_inverseCoeffPoly_of_isEigenpolynomialSeq
      shiftMonicBochnerOp_isEigen
  have h0 : inverseCoeffPoly μ P 0 = 0 := by
    rw [← hcoeff]
    simp [shiftMonicBochnerOp]
  have h1 : inverseCoeffPoly μ P 1 = 3 * (Polynomial.X + 1) := by
    rw [← hcoeff]
    simp [shiftMonicBochnerOp]
  have h2 : inverseCoeffPoly μ P 2 = (Polynomial.X + 1) ^ 2 := by
    rw [← hcoeff]
    simp [shiftMonicBochnerOp]
  have hgt : ∀ i : ℕ, 2 < i → inverseCoeffPoly μ P i = 0 := by
    intro i hi
    rw [← hcoeff]
    exact shiftMonicBochnerOp.coeffPoly_eq_zero_of_gt i hi
  have hord : SatisfiesOrderBound (inverseDelta μ P) 2 :=
    (exists_bochnerOperator_isEigenpolynomialSeq_iff μ
      shiftMonicBochnerOp_isEigen.isMonicDegSeq 2).mp ⟨shiftMonicBochnerOp,
      shiftMonicBochnerOp_isEigen⟩
  exact ⟨h0, h1, h2, hgt, hord⟩

/-- Sharpness witness over `ℚ`: for $P_n(X) = (X + 1)^n$ and $\mu_n = n^2 + 2n$, the
order-`1` bound `SatisfiesOrderBound (inverseDelta μ P) 1` fails (`N = 2` is sharp). -/
theorem benchmark_not_satisfiesOrderBound_one :
    ¬ SatisfiesOrderBound
      (inverseDelta (fun n : ℕ => (n : ℚ) ^ 2 + 2 * (n : ℚ))
        (fun n : ℕ => (Polynomial.X + 1 : ℚ[X]) ^ n)) 1 := by
  intro hord
  have h22 :
      inverseDelta (fun n : ℕ => (n : ℚ) ^ 2 + 2 * (n : ℚ))
        (fun n : ℕ => (Polynomial.X + 1 : ℚ[X]) ^ n) 2 2 = 0 :=
    hord.2 2 2 (by omega) le_rfl
  have hδ :
      shiftMonicBochnerOp.delta 2 2 =
        inverseDelta (fun n : ℕ => (n : ℚ) ^ 2 + 2 * (n : ℚ))
          (fun n : ℕ => (Polynomial.X + 1 : ℚ[X]) ^ n) 2 2 :=
    BochnerOperator.delta_eq_inverseDelta shiftMonicBochnerOp_isEigen 2 2
  rw [h22, shiftMonicBochnerOp.delta_self 2] at hδ
  have hc0 : (shiftMonicBochnerOp.coeffPoly 2).coeff 0 = 1 := by
    simp [shiftMonicBochnerOp, add_sq]
  rw [hc0] at hδ
  norm_num at hδ

end Benchmark

end Papers.arxiv_2410_07449
