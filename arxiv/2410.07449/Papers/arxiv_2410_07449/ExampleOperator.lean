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

public import Mathlib.Data.Rat.Cast.Defs
public import Papers.arxiv_2410_07449.DirectProblem

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_07449.Auxiliary

/-!
# Bispectrality of the Shapiro–Horozov–Tater Bochner Differential Operator

This module formalizes under standard Lean axioms Section 4 of Anguas and Barrios Rolanía,
analyzing the order-$N$ Bochner differential operator
$$L = \sum_{i=1}^N c_i x^{i-1} \partial_x^i + x \partial_x$$
introduced in connection with Conjecture 1.10 of Shapiro, Horozov, and Tater.

Using the triangular array $\delta_n^{(k)}$ developed in `DirectProblem`, we compute:
* $\delta_n^{(0)} = n$ (hence eigenvalues $\lambda_n = n$),
* $\delta_n^{(1)} = \sum_{s=1}^{\min(n,N)} \binom{n}{s} s!\, c_s$, and
* $\delta_n^{(k)} = 0$ for all $k > 1$.

Over any field $K$ of characteristic zero (with $1 \le N$), these identities collapse the
upper-triangular eigenpolynomial system to a two-term recursion, yielding the unique monic
eigenpolynomial sequence
$$P_n(x) = x^n + \sum_{i=1}^n \frac{\delta_n^{(1)} \delta_{n-1}^{(1)} \cdots
  \delta_{n-i+1}^{(1)}}{i!}\, x^{n-i},$$
and proving Theorem 5: $\{P_n\}$ satisfies an explicit $(N + 1)$-term recurrence relation, solving
the bispectral problem. A concrete order-$3$ ($4$-term recurrence) benchmark over $\mathbb{Q}$
verifies non-degeneracy of the operator and recurrence.

## Main declarations

* `Papers.arxiv_2410_07449.shapiroOperator`: the Bochner differential operator
  $\sum_{i=1}^N c_i X^{i-1} \partial_X^i + X \partial_X$ of order $N$.
* `Papers.arxiv_2410_07449.shapiroOperator_delta_zero`,
  `Papers.arxiv_2410_07449.shapiroOperator_delta_one`,
  `Papers.arxiv_2410_07449.shapiroOperator_delta_of_one_lt`: explicit $\delta_n^{(k)}$ formulas.
* `Papers.arxiv_2410_07449.shapiroEigenpoly`,
  `Papers.arxiv_2410_07449.shapiroOperator_eigenpoly_coeff`,
  `Papers.arxiv_2410_07449.isEigenpolynomialSeq_shapiroEigenpoly`,
  `Papers.arxiv_2410_07449.exists_unique_isEigenpolynomialSeq_shapiroOperator`: explicit
  eigenpolynomial formula and uniqueness.
* `Papers.arxiv_2410_07449.shapiroAlphaStep`,
  `Papers.arxiv_2410_07449.shapiroRecCoeff`: explicit $(N + 1)$-term recurrence coefficients.
* `Papers.arxiv_2410_07449.shapiroOperator_eigenpoly_recurrence`,
  `Papers.arxiv_2410_07449.isBispectralSeq_shapiroOperator`: $(N + 1)$-term recurrence and
  bispectrality for `shapiroOperator`.
* `Papers.arxiv_2410_07449.shapiroOperator_order_three_bispectral_rat`: non-degenerate order-$3$
  ($4$-term recurrence) benchmark over $\mathbb{Q}$.

## Source correspondence

* Section 4, Eq. `\label{Delta}`: `shapiroOperator`,
  `shapiroOperator_toLinearMap_eq`, `isNormalized_shapiroOperator`.
* Eq. `\label{deltas}`: `shapiroOperator_delta_zero`, `shapiroOperator_delta_one`,
  `shapiroOperator_delta_one_of_eq_zero`, `shapiroOperator_delta_of_one_lt`.
* Eq. `\label{0}`: `shapiroEigenpoly`, `shapiroOperator_eigenpoly_coeff`,
  `shapiroOperator_eigenpoly_eq_sum`, `isEigenpolynomialSeq_shapiroEigenpoly`,
  `exists_unique_isEigenpolynomialSeq_shapiroOperator`.
* Theorem 5 (`\label{recu}`, Eq. `\label{*}`): `shapiroAlphaStep`, `shapiroRecCoeff`,
  `shapiroOperator_eigenpoly_recurrence`, `isBispectralSeq_shapiroOperator`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07449

open scoped Nat Polynomial

/-! ### The Shapiro–Horozov–Tater Operator and Its Delta Sequence -/

section ShapiroOperator

variable {R : Type*} [CommRing R]

/-- The order-`N` Bochner differential operator
$\sum_{i=1}^N c_i X^{i-1} \partial_X^i + X \partial_X$ (with coefficient polynomials $a_0 = 0$,
$a_1(X) = X + c_1$ when $1 \le N$, and $a_i(X) = c_i X^{i-1}$ for $2 \le i \le N$). -/
noncomputable def shapiroOperator (N : ℕ) (c : ℕ → R) : BochnerOperator R N where
  coeffPoly i :=
    if i ≤ N then
      if i = 0 then 0
      else if i = 1 then Polynomial.X + Polynomial.C (c 1)
      else Polynomial.C (c i) * Polynomial.X ^ (i - 1)
    else 0
  degree_coeffPoly_le i := by
    by_cases hiN : i ≤ N
    · by_cases hi0 : i = 0
      · simp [hi0]
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [hiN, hi0, ↓reduceIte]
          exact (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
        · simp only [hiN, hi0, hi1, ↓reduceIte]
          exact (Polynomial.natDegree_C_mul_X_pow_le (c i) (i - 1)).trans (Nat.sub_le i 1)
    · simp [hiN]
  coeffPoly_eq_zero_of_gt i hi := by
    simp [Nat.not_le.mpr hi]

/-- Definitional expansion of the polynomial coefficients of `shapiroOperator`. -/
theorem shapiroOperator_coeffPoly_def (N : ℕ) (c : ℕ → R) (i : ℕ) :
    (shapiroOperator N c).coeffPoly i =
      if i ≤ N then
        if i = 0 then 0
        else if i = 1 then Polynomial.X + Polynomial.C (c 1)
        else Polynomial.C (c i) * Polynomial.X ^ (i - 1)
      else 0 := rfl

/-- Simplifying evaluation of the polynomial coefficients of `shapiroOperator`. -/
@[simp, grind =]
theorem shapiroOperator_coeffPoly (N : ℕ) (c : ℕ → R) (i : ℕ) :
    (shapiroOperator N c).coeffPoly i =
      if i ≤ N then
        if i = 0 then 0
        else if i = 1 then Polynomial.X + Polynomial.C (c 1)
        else Polynomial.C (c i) * Polynomial.X ^ (i - 1)
      else 0 := rfl

/-- The zeroth coefficient polynomial of `shapiroOperator` vanishes. -/
theorem shapiroOperator_coeffPoly_zero (N : ℕ) (c : ℕ → R) :
    (shapiroOperator N c).coeffPoly 0 = 0 := by simp

/-- For `1 ≤ N`, the first coefficient polynomial of `shapiroOperator` is `X + C (c 1)`. -/
theorem shapiroOperator_coeffPoly_one {N : ℕ} (hN : 1 ≤ N) (c : ℕ → R) :
    (shapiroOperator N c).coeffPoly 1 = Polynomial.X + Polynomial.C (c 1) := by
  simp [hN]

/-- For `2 ≤ i ≤ N`, the `i`-th coefficient polynomial of `shapiroOperator` is
`C (c i) * X ^ (i - 1)`. -/
theorem shapiroOperator_coeffPoly_of_two_le {N : ℕ} (c : ℕ → R) {i : ℕ}
    (hi : 2 ≤ i) (hiN : i ≤ N) :
    (shapiroOperator N c).coeffPoly i = Polynomial.C (c i) * Polynomial.X ^ (i - 1) := by
  have hi0 : i ≠ 0 := by omega
  have hi1 : i ≠ 1 := by omega
  simp [hiN, hi0, hi1]

/-- For `N < i`, the `i`-th coefficient polynomial of `shapiroOperator` vanishes. -/
theorem shapiroOperator_coeffPoly_of_gt {N : ℕ} (c : ℕ → R) {i : ℕ} (hiN : N < i) :
    (shapiroOperator N c).coeffPoly i = 0 := by
  simp [Nat.not_le.mpr hiN]

/-- `shapiroOperator` is normalized ($a_0 = 0$). -/
theorem isNormalized_shapiroOperator (N : ℕ) (c : ℕ → R) :
    (shapiroOperator N c).IsNormalized := by
  rw [BochnerOperator.isNormalized_iff]
  exact shapiroOperator_coeffPoly_zero N c

/-- For `1 ≤ N`, `shapiroOperator` acts on `Q : R[X]` as
$\sum_{i=1}^N c_i X^{i-1} \partial_X^i Q + X \partial_X Q$. -/
theorem shapiroOperator_toLinearMap_eq {N : ℕ} (hN : 1 ≤ N) (c : ℕ → R) (Q : R[X]) :
    (shapiroOperator N c).toLinearMap Q =
      (∑ i ∈ Finset.Icc 1 N,
          Polynomial.C (c i) * Polynomial.X ^ (i - 1) * Polynomial.derivative^[i] Q) +
        Polynomial.X * Polynomial.derivative Q := by
  rw [(shapiroOperator N c).toLinearMap_eq_sum_Icc_of_isNormalized
    (isNormalized_shapiroOperator N c)]
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    shapiroOperator_coeffPoly_one hN c]
  have hrestL :
      ∑ i ∈ Finset.Icc 2 N, (shapiroOperator N c).coeffPoly i * Polynomial.derivative^[i] Q =
        ∑ i ∈ Finset.Icc 2 N,
          Polynomial.C (c i) * Polynomial.X ^ (i - 1) * Polynomial.derivative^[i] Q :=
    Finset.sum_congr rfl fun i hi => by
      have him := Finset.mem_Icc.mp hi
      rw [shapiroOperator_coeffPoly_of_two_le c him.1 him.2]
  rw [hrestL]
  simp only [Nat.sub_self, pow_zero, mul_one, Function.iterate_one]
  ring

/-- For `1 ≤ N`, the order-zero delta sequence of `shapiroOperator` is $\delta_n^{(0)} = n$. -/
theorem shapiroOperator_delta_zero {N : ℕ} (hN : 1 ≤ N) (c : ℕ → R) (n : ℕ) :
    (shapiroOperator N c).delta n 0 = (n : R) := by
  rw [(shapiroOperator N c).delta_zero_eq_sum_Icc_one_of_isNormalized
    (isNormalized_shapiroOperator N c) n]
  rcases n with _ | m
  · simp
  · have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.choose_one_right, Nat.factorial_one, Nat.cast_one,
      mul_one, shapiroOperator_coeffPoly_one hN c, Polynomial.coeff_add, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ, add_zero, mul_one]
    have htail :
        ∑ i ∈ Finset.Icc 2 (m + 1),
            ((m + 1).choose i : R) * (i.factorial : R) *
              ((shapiroOperator N c).coeffPoly i).coeff i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi2 := (Finset.mem_Icc.mp hi).1
      by_cases hiN : i ≤ N
      · rw [shapiroOperator_coeffPoly_of_two_le c hi2 hiN, Polynomial.coeff_C_mul_X_pow]
        simp [show i ≠ i - 1 by omega]
      · rw [shapiroOperator_coeffPoly_of_gt c (Nat.lt_of_not_ge hiN), Polynomial.coeff_zero,
          mul_zero]
    rw [htail, add_zero]

/-- Explicit formula for the order-one delta sequence of `shapiroOperator`:
$\delta_n^{(1)} = \sum_{s=1}^{\min(n,N)} \binom{n}{s} s!\, c_s$. -/
theorem shapiroOperator_delta_one (N : ℕ) (c : ℕ → R) (n : ℕ) :
    (shapiroOperator N c).delta n 1 =
      ∑ s ∈ Finset.Icc 1 (min n N), (n.choose s : R) * (s.factorial : R) * c s := by
  by_cases hn : 1 ≤ n
  · rw [(shapiroOperator N c).delta_eq_sum_Icc_min hn]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_mem := Finset.mem_Icc.mp hs
    have hsN : s ≤ N := hs_mem.2.trans (min_le_right n N)
    rcases eq_or_lt_of_le hs_mem.1 with rfl | hs2
    · rw [shapiroOperator_coeffPoly_one hsN c, Nat.sub_self, Polynomial.coeff_add,
        Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
    · rw [shapiroOperator_coeffPoly_of_two_le c hs2 hsN, Polynomial.coeff_C_mul_X_pow]
      simp
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [(shapiroOperator N c).delta_of_gt (by decide : (0 : ℕ) < 1)]
    simp

/-- Order-bounded sum form $\delta_n^{(1)} = \sum_{s=1}^N \binom{n}{s} s!\, c_s$ valid for all
$n \in \mathbb{N}$ (since $\binom{n}{s} = 0$ for $s > n$). -/
theorem shapiroOperator_delta_one_Icc_order (N : ℕ) (c : ℕ → R) (n : ℕ) :
    (shapiroOperator N c).delta n 1 =
      ∑ s ∈ Finset.Icc 1 N, (n.choose s : R) * (s.factorial : R) * c s := by
  rw [shapiroOperator_delta_one]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right n N)) fun s hs hns => ?_
  rw [Finset.mem_Icc] at hs hns
  have hlt : n < s := by omega
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]

/-- When `c s = 0` for `s > N`, $\delta_n^{(1)} = \sum_{s=1}^n \binom{n}{s} s!\, c_s$ for every
`n`. -/
theorem shapiroOperator_delta_one_of_eq_zero {N : ℕ} (c : ℕ → R) (hc : ∀ s, N < s → c s = 0)
    (n : ℕ) :
    (shapiroOperator N c).delta n 1 =
      ∑ s ∈ Finset.Icc 1 n, (n.choose s : R) * (s.factorial : R) * c s := by
  rw [shapiroOperator_delta_one]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n N)) fun s hs hns => ?_
  rw [Finset.mem_Icc] at hs hns
  rw [hc s (by omega), mul_zero]

/-- For all `k > 1`, the order-`k` delta sequence of `shapiroOperator` vanishes identically. -/
theorem shapiroOperator_delta_of_one_lt (N : ℕ) (c : ℕ → R) {k : ℕ} (hk : 1 < k) (n : ℕ) :
    (shapiroOperator N c).delta n k = 0 := by
  by_cases hkn : k ≤ n
  · rw [(shapiroOperator N c).delta_eq_sum_Icc_min hkn]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_mem := Finset.mem_Icc.mp hi
    have hi2 : 2 ≤ i := by omega
    have hiN : i ≤ N := hi_mem.2.trans (min_le_right n N)
    rw [shapiroOperator_coeffPoly_of_two_le c hi2 hiN, Polynomial.coeff_C_mul_X_pow]
    simp [show i - k ≠ i - 1 by omega]
  · exact (shapiroOperator N c).delta_of_gt (Nat.lt_of_not_ge hkn)

end ShapiroOperator

/-! ### Explicit Eigenpolynomials and Uniqueness -/

section Eigenpolynomials

variable {K : Type*} [Field K]

/-- Product-shift identity equating $\prod_{r=1}^i \delta_{n+1-r}^{(1)}$ with
$\prod_{j=0}^{i-1} \delta_{n-j}^{(1)}$. -/
private lemma prod_Icc_delta_one_eq_prod_range {N : ℕ} (c : ℕ → K) (n i : ℕ) :
    (∏ r ∈ Finset.Icc 1 i, (shapiroOperator N c).delta (n + 1 - r) 1) =
      ∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1 := by
  refine Finset.prod_nbij' (fun r => r - 1) (fun j => j + 1)
    (fun r hr => by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
    (fun j hj => by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun r hr => by rw [Finset.mem_Icc] at hr; omega)
    (fun j _ => by omega)
    (fun r hr => by rw [Finset.mem_Icc] at hr; rw [show n + 1 - r = n - (r - 1) by omega])

/-- Explicit candidate monic eigenpolynomial sequence
$P_n(X) = X^n + \sum_{i=1}^n \frac{\delta_n^{(1)} \cdots \delta_{n-i+1}^{(1)}}{i!} X^{n-i}$
for `shapiroOperator N c`. -/
noncomputable def shapiroEigenpoly (N : ℕ) (c : ℕ → K) (n : ℕ) : K[X] :=
  Polynomial.X ^ n +
    ∑ i ∈ Finset.Icc 1 n,
      Polynomial.C ((∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1) /
          (i.factorial : K)) * Polynomial.X ^ (n - i)

/-- Definitional expansion of `shapiroEigenpoly`. -/
theorem shapiroEigenpoly_def (N : ℕ) (c : ℕ → K) (n : ℕ) :
    shapiroEigenpoly N c n =
      Polynomial.X ^ n +
        ∑ i ∈ Finset.Icc 1 n,
          Polynomial.C ((∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1) /
              (i.factorial : K)) * Polynomial.X ^ (n - i) := rfl

/-- Explicit coefficient evaluation of `shapiroEigenpoly`. -/
@[simp, grind =]
theorem coeff_shapiroEigenpoly (N : ℕ) (c : ℕ → K) (n m : ℕ) :
    (shapiroEigenpoly N c n).coeff m =
      if m ≤ n then
        (∏ j ∈ Finset.range (n - m), (shapiroOperator N c).delta (n - j) 1) /
          ((n - m).factorial : K)
      else 0 := by
  rw [shapiroEigenpoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hmn : m ≤ n
  · simp only [hmn, ↓reduceIte]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · have hzero :
          ∑ i ∈ Finset.Icc 1 m,
              (if m = m - i then
                (∏ j ∈ Finset.range i, (shapiroOperator N c).delta (m - j) 1) /
                  (i.factorial : K)
              else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_Icc] at hi
          simp [show m ≠ m - i by omega]
      simp [hzero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt.ne), zero_add, Finset.sum_eq_single (n - m)]
      · split_ifs with heq
        · rfl
        · omega
      · intro i hi hne
        rw [Finset.mem_Icc] at hi
        split_ifs with heq
        · omega
        · rfl
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n m⟩) hnot
  · have hzero :
        ∑ i ∈ Finset.Icc 1 n,
            (if m = n - i then
              (∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1) /
                (i.factorial : K)
            else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        split_ifs with heq
        · omega
        · rfl
    simp only [hmn, show m ≠ n by omega, ↓reduceIte, hzero, add_zero]

/-- Zeroth eigenpolynomial `shapiroEigenpoly N c 0 = 1`. -/
theorem shapiroEigenpoly_zero (N : ℕ) (c : ℕ → K) : shapiroEigenpoly N c 0 = 1 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simp [hm0, Polynomial.coeff_one]

/-- `shapiroEigenpoly N c` is a monic degree-graded sequence. -/
theorem isMonicDegSeq_shapiroEigenpoly (N : ℕ) (c : ℕ → K) :
    IsMonicDegSeq (shapiroEigenpoly N c) := by
  rw [isMonicDegSeq_iff]
  intro n
  have hdeg : (shapiroEigenpoly N c n).natDegree ≤ n := by
    rw [shapiroEigenpoly_def]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le n i)
  have hcn : (shapiroEigenpoly N c n).coeff n = 1 := by simp
  have hnat : (shapiroEigenpoly N c n).natDegree = n :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
  exact ⟨by simp only [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcn], hnat⟩

/-- Product-over-`Icc` polynomial expansion of `shapiroEigenpoly N c n`. -/
theorem shapiroEigenpoly_eq_sum_Icc (N : ℕ) (c : ℕ → K) (n : ℕ) :
    shapiroEigenpoly N c n =
      Polynomial.X ^ n +
        ∑ i ∈ Finset.Icc 1 n,
          Polynomial.C ((∏ r ∈ Finset.Icc 1 i, (shapiroOperator N c).delta (n + 1 - r) 1) /
              (i.factorial : K)) * Polynomial.X ^ (n - i) := by
  rw [shapiroEigenpoly_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_Icc_delta_one_eq_prod_range]

/-- Over a characteristic-zero field and `1 ≤ N`, any eigenpolynomial sequence of
`shapiroOperator N c` has reverse-indexed coefficients
$b_{n, n-i} = \frac{\delta_n^{(1)} \delta_{n-1}^{(1)} \cdots \delta_{n-i+1}^{(1)}}{i!}$. -/
theorem shapiroOperator_eigenpoly_coeff [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ)
    {n i : ℕ} (hi : i ≤ n) :
    (P n).coeff (n - i) =
      (∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1) / (i.factorial : K) := by
  induction i with
  | zero =>
    simp only [Nat.sub_zero, hP.isMonicDegSeq.coeff_self n, Finset.range_zero, Finset.prod_empty,
      Nat.factorial_zero, Nat.cast_one, div_one]
  | succ i ih =>
    have heig := ((shapiroOperator N c).eigenEq_iff_delta_sum
      (hP.isMonicDegSeq.natDegree n).le (μ n)).mp (hP.eigenEq n)
      (n - (i + 1)) (Nat.sub_le n (i + 1))
    have hIco : Finset.Ico 1 (N + 1) = insert 1 (Finset.Ico 2 (N + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), hIco, Finset.sum_insert (by simp)] at heig
    have htail :
        ∑ k ∈ Finset.Ico 2 (N + 1),
            (shapiroOperator N c).delta (n - (i + 1) + k) k *
              (P n).coeff (n - (i + 1) + k) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk2 := (Finset.mem_Ico.mp hk).1
        rw [shapiroOperator_delta_of_one_lt N c (by omega), zero_mul]
    rw [htail, add_zero, Nat.add_zero] at heig
    have hμ_eq := (shapiroOperator N c).eigenvalue_eq_delta_zero hP n
    rw [hμ_eq, shapiroOperator_delta_zero hN c n, shapiroOperator_delta_zero hN c (n - (i + 1)),
      Nat.cast_sub hi] at heig
    have hi_ne : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hstep :
        ((i + 1 : ℕ) : K) * (P n).coeff (n - (i + 1)) =
          (shapiroOperator N c).delta (n - i) 1 * (P n).coeff (n - i) := by
      rw [show n - (i + 1) + 1 = n - i by omega] at heig
      push_cast at heig ⊢
      linear_combination -heig
    rw [ih (by omega)] at hstep
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    have hifac : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [eq_div_iff (mul_ne_zero hi_ne hifac)]
    calc
      (P n).coeff (n - (i + 1)) * (((i + 1 : ℕ) : K) * (i.factorial : K))
        = (((i + 1 : ℕ) : K) * (P n).coeff (n - (i + 1))) * (i.factorial : K) := by ring
      _ = ((shapiroOperator N c).delta (n - i) 1 *
            ((∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1) /
              (i.factorial : K))) * (i.factorial : K) := by rw [hstep]
      _ = (shapiroOperator N c).delta (n - i) 1 *
            ∏ j ∈ Finset.range i, (shapiroOperator N c).delta (n - j) 1 := by
          rw [mul_assoc, div_mul_cancel₀ _ hifac]
      _ = (∏ x ∈ Finset.range i, (shapiroOperator N c).delta (n - x) 1) *
            (shapiroOperator N c).delta (n - i) 1 := mul_comm _ _

/-- `Finset.Icc 1 i` variant of `shapiroOperator_eigenpoly_coeff`. -/
theorem shapiroOperator_eigenpoly_coeff_Icc [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ)
    {n i : ℕ} (hi : i ≤ n) :
    (P n).coeff (n - i) =
      (∏ r ∈ Finset.Icc 1 i, (shapiroOperator N c).delta (n + 1 - r) 1) / (i.factorial : K) := by
  rw [prod_Icc_delta_one_eq_prod_range]
  exact shapiroOperator_eigenpoly_coeff hN c hP hi

/-- Explicit expansion for every eigenpolynomial `P n` of `shapiroOperator N c`. -/
theorem shapiroOperator_eigenpoly_eq_sum [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ)
    (n : ℕ) :
    P n =
      Polynomial.X ^ n +
        ∑ i ∈ Finset.Icc 1 n,
          Polynomial.C ((∏ r ∈ Finset.Icc 1 i, (shapiroOperator N c).delta (n + 1 - r) 1) /
              (i.factorial : K)) * Polynomial.X ^ (n - i) := by
  rw [← shapiroEigenpoly_eq_sum_Icc]
  ext m
  by_cases hmn : m ≤ n
  · simp only [coeff_shapiroEigenpoly, hmn, ↓reduceIte]
    have hcoeff := shapiroOperator_eigenpoly_coeff hN c hP (n := n) (i := n - m) (Nat.sub_le n m)
    rwa [show n - (n - m) = m by omega] at hcoeff
  · simp only [coeff_shapiroEigenpoly, hmn, ↓reduceIte]
    exact hP.isMonicDegSeq.coeff_of_lt (Nat.lt_of_not_ge hmn)

/-- Over a characteristic-zero field and `1 ≤ N`, `shapiroEigenpoly N c` is an eigenpolynomial
sequence of `shapiroOperator N c` with eigenvalues `λ_n = n`. -/
theorem isEigenpolynomialSeq_shapiroEigenpoly [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K) :
    (shapiroOperator N c).IsEigenpolynomialSeq (shapiroEigenpoly N c) (fun n => (n : K)) := by
  rw [BochnerOperator.isEigenpolynomialSeq_iff]
  refine ⟨isMonicDegSeq_shapiroEigenpoly N c, fun n => ?_⟩
  rw [(shapiroOperator N c).eigenEq_iff_delta_sum
    ((isMonicDegSeq_shapiroEigenpoly N c).natDegree n).le (n : K)]
  intro m hmn
  have hIco : Finset.Ico 1 (N + 1) = insert 1 (Finset.Ico 2 (N + 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), hIco, Finset.sum_insert (by simp)]
  have htail :
      ∑ k ∈ Finset.Ico 2 (N + 1),
          (shapiroOperator N c).delta (m + k) k * (shapiroEigenpoly N c n).coeff (m + k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hk2 := (Finset.mem_Ico.mp hk).1
      rw [shapiroOperator_delta_of_one_lt N c (by omega), zero_mul]
  rw [htail, add_zero, Nat.add_zero, shapiroOperator_delta_zero hN c m]
  rcases eq_or_lt_of_le hmn with rfl | hmlt
  · simp [Nat.not_le.mpr (Nat.lt_succ_self m)]
  · have hm1 : m + 1 ≤ n := hmlt
    simp only [coeff_shapiroEigenpoly, hmn, hm1, ↓reduceIte]
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, Finset.prod_range_succ, show n - (n - (m + 1)) = m + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hcast : ((n : K) - (m : K)) = ((n - (m + 1) : ℕ) : K) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    set Pprod := ∏ j ∈ Finset.range (n - (m + 1)), (shapiroOperator N c).delta (n - j) 1
    set d1 := (shapiroOperator N c).delta (m + 1) 1
    set D : K := ((n - (m + 1) : ℕ) : K) + 1
    set F : K := ((n - (m + 1)).factorial : K)
    have hD : D ≠ 0 := by
      dsimp [D]
      exact_mod_cast Nat.succ_ne_zero (n - (m + 1))
    have hF : F ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [add_zero]
    have hD_sub : D = (n : K) - (m : K) := hcast.symm
    calc
      (m : K) * (Pprod * d1 / (D * F)) + d1 * (Pprod / F)
        = ((m : K) + D) * (Pprod * d1 / (D * F)) := by
            field_simp [hD, hF]
      _ = (n : K) * (Pprod * d1 / (D * F)) := by
            rw [hD_sub]
            ring

/-- Characterization of all eigenpolynomial sequences and eigenvalues of `shapiroOperator N c`
over a characteristic-zero field for `1 ≤ N`. -/
theorem isEigenpolynomialSeq_shapiroOperator_iff [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    (P : ℕ → K[X]) (μ : ℕ → K) :
    (shapiroOperator N c).IsEigenpolynomialSeq P μ ↔
      P = shapiroEigenpoly N c ∧ μ = (fun n : ℕ => (n : K)) := by
  constructor
  · intro hP
    refine ⟨funext fun n => ?_, funext fun n => ?_⟩
    · rw [shapiroOperator_eigenpoly_eq_sum hN c hP n, ← shapiroEigenpoly_eq_sum_Icc]
    · rw [(shapiroOperator N c).eigenvalue_eq_delta_zero hP n]
      exact shapiroOperator_delta_zero hN c n
  · rintro ⟨rfl, rfl⟩
    exact isEigenpolynomialSeq_shapiroEigenpoly hN c

/-- Existence and uniqueness of the monic eigenpolynomial sequence of `shapiroOperator N c` over
a characteristic-zero field for `1 ≤ N`. -/
theorem exists_unique_isEigenpolynomialSeq_shapiroOperator [CharZero K] {N : ℕ} (hN : 1 ≤ N)
    (c : ℕ → K) :
    ∃! P : ℕ → K[X], ∃ μ : ℕ → K, (shapiroOperator N c).IsEigenpolynomialSeq P μ := by
  refine ⟨shapiroEigenpoly N c, ⟨fun n => (n : K), isEigenpolynomialSeq_shapiroEigenpoly hN c⟩,
    ?_⟩
  rintro P ⟨μ, hP⟩
  exact ((isEigenpolynomialSeq_shapiroOperator_iff hN c P μ).mp hP).1

end Eigenpolynomials

/-! ### Theorem 5: `(N + 1)`-Term Recurrence Relation and Bispectrality -/

section Recurrence

variable {K : Type*} [Field K]

/-- Zero-padded integer-indexed sequence extending `P : ℕ → R` by `0` on negative indices. -/
def zeroExtendPoly {R : Type*} [Zero R] (P : ℕ → R) (z : ℤ) : R :=
  if 0 ≤ z then P z.toNat else 0

/-- Definitional equation for `zeroExtendPoly`. -/
theorem zeroExtendPoly_def {R : Type*} [Zero R] (P : ℕ → R) (z : ℤ) :
    zeroExtendPoly P z = if 0 ≤ z then P z.toNat else 0 := rfl

/-- Evaluation of `zeroExtendPoly`. -/
@[simp, grind =]
theorem zeroExtendPoly_apply {R : Type*} [Zero R] (P : ℕ → R) (z : ℤ) :
    zeroExtendPoly P z = if 0 ≤ z then P z.toNat else 0 := rfl

/-- Explicit step-`s` recurrence coefficient $\alpha_{n, n-s}$ in Theorem 5:
$$\alpha_{n,n-s} = \frac{\delta_n^{(1)} \cdots \delta_{n-s+1}^{(1)}}{(s+1)!}
  \sum_{j=0}^{s+1} \binom{s+1}{j} (-1)^j \delta_{n-s+j}^{(1)}$$
for $s \le n$, and $0$ for $s > n$. -/
noncomputable def shapiroAlphaStep (N : ℕ) (c : ℕ → K) (n s : ℕ) : K :=
  if s ≤ n then
    ((∏ r ∈ Finset.range s, (shapiroOperator N c).delta (n - r) 1) / ((s + 1).factorial : K)) *
      ∑ j ∈ Finset.range (s + 2),
        ((s + 1).choose j : K) * (-1 : K) ^ j * (shapiroOperator N c).delta (n - s + j) 1
  else 0

/-- Definitional equation for `shapiroAlphaStep`. -/
theorem shapiroAlphaStep_def (N : ℕ) (c : ℕ → K) (n s : ℕ) :
    shapiroAlphaStep N c n s =
      if s ≤ n then
        ((∏ r ∈ Finset.range s, (shapiroOperator N c).delta (n - r) 1) /
            ((s + 1).factorial : K)) *
          ∑ j ∈ Finset.range (s + 2),
            ((s + 1).choose j : K) * (-1 : K) ^ j * (shapiroOperator N c).delta (n - s + j) 1
      else 0 := rfl

/-- Evaluation of `shapiroAlphaStep`. -/
@[simp, grind =]
theorem shapiroAlphaStep_apply (N : ℕ) (c : ℕ → K) (n s : ℕ) :
    shapiroAlphaStep N c n s =
      if s ≤ n then
        ((∏ r ∈ Finset.range s, (shapiroOperator N c).delta (n - r) 1) /
            ((s + 1).factorial : K)) *
          ∑ j ∈ Finset.range (s + 2),
            ((s + 1).choose j : K) * (-1 : K) ^ j * (shapiroOperator N c).delta (n - s + j) 1
      else 0 := rfl

/-- Expansion of `shapiroAlphaStep` for `s ≤ n`. -/
theorem shapiroAlphaStep_of_le (N : ℕ) (c : ℕ → K) {n s : ℕ} (hsn : s ≤ n) :
    shapiroAlphaStep N c n s =
      ((∏ r ∈ Finset.range s, (shapiroOperator N c).delta (n - r) 1) / ((s + 1).factorial : K)) *
        ∑ j ∈ Finset.range (s + 2),
          ((s + 1).choose j : K) * (-1 : K) ^ j * (shapiroOperator N c).delta (n - s + j) 1 := by
  simp [hsn]

/-- `Finset.Icc 0 (s + 1)` form of `shapiroAlphaStep` for `s ≤ n`. -/
theorem shapiroAlphaStep_of_le_Icc (N : ℕ) (c : ℕ → K) {n s : ℕ} (hsn : s ≤ n) :
    shapiroAlphaStep N c n s =
      ((∏ r ∈ Finset.range s, (shapiroOperator N c).delta (n - r) 1) / ((s + 1).factorial : K)) *
        ∑ j ∈ Finset.Icc 0 (s + 1),
          ((s + 1).choose j : K) * (-1 : K) ^ j * (shapiroOperator N c).delta (n - s + j) 1 := by
  rw [shapiroAlphaStep_of_le N c hsn, ← Nat.range_succ_eq_Icc_zero]

/-- Vanishing of `shapiroAlphaStep` for `n < s`. -/
theorem shapiroAlphaStep_of_gt (N : ℕ) (c : ℕ → K) {n s : ℕ} (hns : n < s) :
    shapiroAlphaStep N c n s = 0 := by
  simp [Nat.not_le.mpr hns]

/-- Diagonal value `shapiroAlphaStep N c n 0 = δ_n^{(1)} - δ_{n+1}^{(1)}`. -/
theorem shapiroAlphaStep_zero (N : ℕ) (c : ℕ → K) (n : ℕ) :
    shapiroAlphaStep N c n 0 =
      (shapiroOperator N c).delta n 1 - (shapiroOperator N c).delta (n + 1) 1 := by
  rw [shapiroAlphaStep_of_le N c (Nat.zero_le n), Finset.sum_range_succ, Finset.sum_range_one]
  simp
  ring

/-- Recurrence coefficient matrix entry $\alpha_{n, k}$ for `shapiroOperator N c`, matching
`SatisfiesRecurrence (N - 1)`. -/
noncomputable def shapiroRecCoeff (N : ℕ) (c : ℕ → K) (n k : ℕ) : K :=
  if k ≤ n then shapiroAlphaStep N c n (n - k) else 0

/-- Definitional equation for `shapiroRecCoeff`. -/
theorem shapiroRecCoeff_def (N : ℕ) (c : ℕ → K) (n k : ℕ) :
    shapiroRecCoeff N c n k = if k ≤ n then shapiroAlphaStep N c n (n - k) else 0 := rfl

/-- Evaluation of `shapiroRecCoeff`. -/
@[simp, grind =]
theorem shapiroRecCoeff_apply (N : ℕ) (c : ℕ → K) (n k : ℕ) :
    shapiroRecCoeff N c n k = if k ≤ n then shapiroAlphaStep N c n (n - k) else 0 := rfl

/-- Evaluation of `shapiroRecCoeff` for `k ≤ n`. -/
theorem shapiroRecCoeff_of_le (N : ℕ) (c : ℕ → K) {n k : ℕ} (hkn : k ≤ n) :
    shapiroRecCoeff N c n k = shapiroAlphaStep N c n (n - k) := by
  simp [hkn]

/-- Vanishing of `shapiroRecCoeff` for `n < k`. -/
theorem shapiroRecCoeff_of_gt (N : ℕ) (c : ℕ → K) {n k : ℕ} (hnk : n < k) :
    shapiroRecCoeff N c n k = 0 := by
  simp [Nat.not_le.mpr hnk]

/-- Diagonal recurrence coefficient `shapiroRecCoeff N c n n`. -/
theorem shapiroRecCoeff_self (N : ℕ) (c : ℕ → K) (n : ℕ) :
    shapiroRecCoeff N c n n = shapiroAlphaStep N c n 0 := by
  simp

private lemma shapiro_inner_sum_reindex {R : Type*} [CommRing R] (δ : ℕ → R) (n s : ℕ)
    (hsn : s ≤ n) :
    ∑ j ∈ Finset.range (s + 2), ((s + 1).choose j : R) * (-1 : R) ^ j * δ (n - s + j) =
      ∑ u ∈ Finset.range (s + 2),
        ((s + 1).choose u : R) * (-1 : R) ^ (s + 1 - u) * δ (n + 1 - u) := by
  refine Finset.sum_nbij' (fun j => s + 1 - j) (fun u => s + 1 - u)
    (fun j hj => by rw [Finset.mem_range] at hj ⊢; omega)
    (fun u hu => by rw [Finset.mem_range] at hu ⊢; omega)
    (fun j hj => by rw [Finset.mem_range] at hj; omega)
    (fun u hu => by rw [Finset.mem_range] at hu; omega)
    (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [Nat.choose_symm (by omega), show s + 1 - (s + 1 - j) = j by omega,
    show n - s + j = n + 1 - (s + 1 - j) by omega]

private lemma shapiro_step_sum_eq [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ)
    {n i Kmax : ℕ} (hin : i ≤ n) (hKM : Kmax ≤ n - i) :
    (∑ s ∈ Finset.range (Kmax + 1), shapiroAlphaStep N c n s * (P (n - s)).coeff i) +
        (P (n + 1)).coeff i =
      ((∏ r ∈ Finset.range (n - i), (shapiroOperator N c).delta (n - r) 1) /
          (((n - i + 1).factorial : K))) *
        ∑ u ∈ Finset.range (Kmax + 2),
          (∑ r ∈ Finset.Icc u (Kmax + 1),
              (-1 : K) ^ (r - u) * (r.choose u : K) * (((n - i + 1).choose r : K))) *
            (shapiroOperator N c).delta (n + 1 - u) 1 := by
  set M := n - i
  set δ : ℕ → K := fun m => (shapiroOperator N c).delta m 1
  have hterm :
      ∀ s ∈ Finset.range (Kmax + 1),
        shapiroAlphaStep N c n s * (P (n - s)).coeff i =
          ((∏ r ∈ Finset.range M, δ (n - r)) / ((M + 1).factorial : K)) *
            (((M + 1).choose (s + 1) : K) *
              ∑ u ∈ Finset.range (s + 2),
                ((s + 1).choose u : K) * (-1 : K) ^ (s + 1 - u) * δ (n + 1 - u)) := by
    intro s hs
    have hsK : s ≤ Kmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsn : s ≤ n := by omega
    have his : i ≤ n - s := by omega
    have hcoeff := shapiroOperator_eigenpoly_coeff hN c hP (n := n - s) (i := M - s) (by omega)
    rw [show n - s - (M - s) = i by omega] at hcoeff
    rw [shapiroAlphaStep_of_le N c hsn, hcoeff, shapiro_inner_sum_reindex δ n s hsn]
    have hprod :
        (∏ r ∈ Finset.range s, δ (n - r)) * (∏ r ∈ Finset.range (M - s), δ (n - s - r)) =
          ∏ r ∈ Finset.range M, δ (n - r) := by
      have hM : s + (M - s) = M := by omega
      conv_rhs => rw [← hM, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Nat.sub_add_eq]
    have hfac :
        (M + 1).factorial = (M + 1).choose (s + 1) * (s + 1).factorial * (M - s).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show s + 1 ≤ M + 1 by omega)
      rw [show M + 1 - (s + 1) = M - s by omega] at h
      exact h.symm
    have hfacK :
        ((M + 1).factorial : K) =
          ((M + 1).choose (s + 1) : K) * ((s + 1).factorial : K) * ((M - s).factorial : K) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hfac
    have h1 : ((s + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((M - s).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ((M + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      ((∏ r ∈ Finset.range s, δ (n - r)) / ((s + 1).factorial : K) *
          ∑ u ∈ Finset.range (s + 2),
            ((s + 1).choose u : K) * (-1 : K) ^ (s + 1 - u) * δ (n + 1 - u)) *
          ((∏ r ∈ Finset.range (M - s), δ (n - s - r)) / ((M - s).factorial : K))
        = (((∏ r ∈ Finset.range s, δ (n - r)) * (∏ r ∈ Finset.range (M - s), δ (n - s - r))) /
            (((s + 1).factorial : K) * ((M - s).factorial : K))) *
            ∑ u ∈ Finset.range (s + 2),
              ((s + 1).choose u : K) * (-1 : K) ^ (s + 1 - u) * δ (n + 1 - u) := by ring
      _ = ((∏ r ∈ Finset.range M, δ (n - r)) / ((M + 1).factorial : K)) *
            (((M + 1).choose (s + 1) : K) *
              ∑ u ∈ Finset.range (s + 2),
                ((s + 1).choose u : K) * (-1 : K) ^ (s + 1 - u) * δ (n + 1 - u)) := by
          rw [hprod]
          field_simp [h1, h2, h3]
          rw [hfacK]
          ring
  have htop :
      (P (n + 1)).coeff i =
        ((∏ r ∈ Finset.range M, δ (n - r)) / ((M + 1).factorial : K)) * δ (n + 1) := by
    have hcoeff := shapiroOperator_eigenpoly_coeff hN c hP (n := n + 1) (i := M + 1) (by omega)
    rw [show n + 1 - (M + 1) = i by omega, Finset.prod_range_succ'] at hcoeff
    have hshift :
        (∏ r ∈ Finset.range M, δ (n + 1 - (r + 1))) = ∏ r ∈ Finset.range M, δ (n - r) :=
      Finset.prod_congr rfl fun r _ => by rw [show n + 1 - (r + 1) = n - r by omega]
    rw [hcoeff, hshift, Nat.sub_zero]
    ring
  rw [Finset.sum_congr rfl hterm, htop, ← Finset.mul_sum, ← mul_add]
  congr 1
  have hadd0 :
      (∑ s ∈ Finset.range (Kmax + 1),
          ((M + 1).choose (s + 1) : K) *
            ∑ u ∈ Finset.range (s + 2),
              ((s + 1).choose u : K) * (-1 : K) ^ (s + 1 - u) * δ (n + 1 - u)) +
        δ (n + 1) =
      ∑ r ∈ Finset.range (Kmax + 2),
        ∑ u ∈ Finset.range (r + 1),
          ((M + 1).choose r : K) * (r.choose u : K) * (-1 : K) ^ (r - u) * δ (n + 1 - u) := by
    conv_rhs =>
      rw [Finset.sum_range_succ', Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
        Nat.sub_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hadd0, Finset.sum_sigma']
  have hswap :
      (∑ p ∈ (Finset.range (Kmax + 2)).sigma (fun r => Finset.range (r + 1)),
          ((M + 1).choose p.1 : K) * (p.1.choose p.2 : K) * (-1 : K) ^ (p.1 - p.2) *
            δ (n + 1 - p.2)) =
      ∑ q ∈ (Finset.range (Kmax + 2)).sigma (fun u => Finset.Icc u (Kmax + 1)),
        (-1 : K) ^ (q.2 - q.1) * (q.2.choose q.1 : K) * ((M + 1).choose q.2 : K) *
          δ (n + 1 - q.1) := by
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun q => ⟨q.2, q.1⟩)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega)
      (fun q hq => by
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢
        omega)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun p _ => by dsimp only; ring)
  rw [hswap]
  change
    (∑ q ∈ (Finset.range (Kmax + 2)).sigma (fun u => Finset.Icc u (Kmax + 1)),
      (-1 : K) ^ (q.2 - q.1) * (q.2.choose q.1 : K) * ((M + 1).choose q.2 : K) *
        δ (n + 1 - q.1)) =
    ∑ u ∈ Finset.range (Kmax + 2),
      (∑ r ∈ Finset.Icc u (Kmax + 1),
        (-1 : K) ^ (r - u) * (r.choose u : K) * ((M + 1).choose r : K)) * δ (n + 1 - u)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']

private lemma choose_mul_choose_add_eq_choose_mul_choose (N k s : ℕ) (hs1 : 1 ≤ s)
    (hsN : s ≤ N + 1) :
    (N + k + 1).choose (N + 1 - s) * (N + k - (N + 1 - s)).choose k * (s + k) =
      (N + k + 1).choose k * s * (N + 1).choose s := by
  have hden :
      0 < (s + k - 1)! * k ! * (s - 1)! * (N + 1 - s)! * (N + 1)! :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hc1 := Nat.choose_mul_factorial_mul_factorial (n := N + k + 1) (k := N + 1 - s) (by omega)
  rw [show N + k + 1 - (N + 1 - s) = s + k by omega] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (n := N + k - (N + 1 - s)) (k := k) (by omega)
  rw [show N + k - (N + 1 - s) - k = s - 1 by omega] at hc2
  have hc3 := Nat.choose_mul_factorial_mul_factorial (n := N + k + 1) (k := k) (by omega)
  rw [show N + k + 1 - k = N + 1 by omega] at hc3
  have hc4 := Nat.choose_mul_factorial_mul_factorial (n := N + 1) (k := s) hsN
  have hfsk : (s + k) * (s + k - 1)! = (s + k)! := Nat.mul_factorial_pred (by omega)
  have hfs : s * (s - 1)! = s ! := Nat.mul_factorial_pred (by omega)
  refine Nat.eq_of_mul_eq_mul_right hden ?_
  calc
    ((N + k + 1).choose (N + 1 - s) * (N + k - (N + 1 - s)).choose k * (s + k)) *
        ((s + k - 1)! * k ! * (s - 1)! * (N + 1 - s)! * (N + 1)!)
      = ((N + k + 1).choose (N + 1 - s) * (N + 1 - s)! * ((s + k) * (s + k - 1)!)) *
          ((N + k - (N + 1 - s)).choose k * k ! * (s - 1)!) * (N + 1)! := by ring
    _ = (N + k + 1)! * (N + k - (N + 1 - s))! * (N + 1)! := by rw [hfsk, hc1, hc2]
    _ = ((N + k + 1).choose k * k ! * (N + 1)!) *
          ((N + 1).choose s * (s * (s - 1)!) * (N + 1 - s)!) * (s + k - 1)! := by
          rw [hc3, hfs, hc4, show N + k - (N + 1 - s) = s + k - 1 by omega]; ring
    _ = ((N + k + 1).choose k * s * (N + 1).choose s) *
          ((s + k - 1)! * k ! * (s - 1)! * (N + 1 - s)! * (N + 1)!) := by ring

private lemma shapiro_outer_sum_large [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {n i : ℕ} (hiN : N ≤ n - i) :
    ∑ u ∈ Finset.range (N + 1),
        (∑ r ∈ Finset.Icc u N,
            (-1 : K) ^ (r - u) * (r.choose u : K) * (((n - i + 1).choose r : K))) *
          (shapiroOperator N c).delta (n + 1 - u) 1 =
      (shapiroOperator N c).delta i 1 := by
  set k := n - i - N
  have hni : n - i = N + k := by omega
  have hin : i ≤ n := by omega
  have hNn : N ≤ n := by omega
  have hinner :
      ∀ u ∈ Finset.range (N + 1),
        ∑ r ∈ Finset.Icc u N,
            (-1 : K) ^ (r - u) * (r.choose u : K) * ((n - i + 1).choose r : K) =
          (-1 : K) ^ (N - u) * ((N + k + 1).choose u : K) * ((N + k - u).choose k : K) := by
    intro u hu
    have huN : u ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hbij :
        ∑ r ∈ Finset.Icc u N,
            (-1 : K) ^ (r - u) * (r.choose u : K) * ((n - i + 1).choose r : K) =
          ((N + k + 1).choose u : K) *
            ∑ t ∈ Finset.Icc 0 (N - u), ((((N - u) + k + 1).choose t : K)) * (-1 : K) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun r => r - u) (fun t => u + t)
        (fun r hr => by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun t ht => by rw [Finset.mem_Icc] at ht ⊢; omega)
        (fun r hr => by rw [Finset.mem_Icc] at hr; omega)
        (fun t _ => by omega)
        (fun r hr => ?_)
      rw [Finset.mem_Icc] at hr
      have hmul := Nat.choose_mul (n := N + k + 1) (k := r) hr.1
      have hmulK :
          ((N + k + 1).choose r : K) * (r.choose u : K) =
            ((N + k + 1).choose u : K) * ((N + k + 1 - u).choose (r - u) : K) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hmul
      rw [show N + k + 1 - u = (N - u) + k + 1 by omega] at hmulK
      rw [hni]
      calc
        (-1 : K) ^ (r - u) * (r.choose u : K) * ((N + k + 1).choose r : K) =
            (-1 : K) ^ (r - u) * (((N + k + 1).choose r : K) * (r.choose u : K)) := by ring
        _ = (-1 : K) ^ (r - u) *
              (((N + k + 1).choose u : K) * (((N - u) + k + 1).choose (r - u) : K)) := by
            rw [hmulK]
        _ = ((N + k + 1).choose u : K) *
              ((((N - u) + k + 1).choose (r - u) : K) * (-1 : K) ^ (r - u)) := by ring
    rw [hbij, alt_sum_choose_add_succ (N - u) k, show N - u + k = N + k - u by omega]
    ring
  have hsum1 :
      ∑ u ∈ Finset.range (N + 1),
          (∑ r ∈ Finset.Icc u N,
              (-1 : K) ^ (r - u) * (r.choose u : K) * ((n - i + 1).choose r : K)) *
            (shapiroOperator N c).delta (n + 1 - u) 1 =
        ((N + k + 1).choose k : K) *
          (-∑ s ∈ Finset.Icc 1 (N + 1),
            ((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s * ((N + 1).choose s : K) *
              (shapiroOperator N c).delta (n - N + s) 1) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun u => N + 1 - u) (fun s => N + 1 - s)
      (fun u hu => by rw [Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega)
      (fun s hs => by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
      (fun u hu => by rw [Finset.mem_range] at hu; omega)
      (fun s hs => by rw [Finset.mem_Icc] at hs; omega)
      (fun u hu => ?_)
    have huN : u ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [hinner u hu]
    set s := N + 1 - u
    have hs1 : 1 ≤ s := by omega
    have hsN : s ≤ N + 1 := by omega
    have hu_eq : u = N + 1 - s := by omega
    have hneg : (-1 : K) ^ (N - u) = -((-1 : K) ^ s) := by
      rw [show s = (N - u) + 1 by omega, pow_succ]
      ring
    have hdelta_idx : n + 1 - u = n - N + s := by omega
    have hnatK :
        ((N + k + 1).choose (N + 1 - s) : K) * ((N + k - (N + 1 - s)).choose k : K) *
            ((s : K) + (k : K)) =
          ((N + k + 1).choose k : K) * (s : K) * ((N + 1).choose s : K) := by
      have h := choose_mul_choose_add_eq_choose_mul_choose N k s hs1 hsN
      simpa [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast (R := K)) h
    have hsk : (s : K) + (k : K) ≠ 0 := by
      have : ((s + k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add] using this
    rw [hneg, hdelta_idx, hu_eq]
    field_simp [hsk]
    linear_combination -(shapiroOperator N c).delta (n - N + s) 1 * hnatK
  rw [hsum1]
  have hdelta_expand :
      ∑ s ∈ Finset.Icc 1 (N + 1),
          ((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s * ((N + 1).choose s : K) *
            (shapiroOperator N c).delta (n - N + s) 1 =
        ∑ j ∈ Finset.Icc 1 N,
          ((j.factorial : K) * c j) *
            ∑ s ∈ Finset.Icc 1 (N + 1),
              ((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s * ((N + 1).choose s : K) *
                ((n - N + s).choose j : K) := by
    have h1 :
        ∑ s ∈ Finset.Icc 1 (N + 1),
            ((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s * ((N + 1).choose s : K) *
              (shapiroOperator N c).delta (n - N + s) 1 =
          ∑ s ∈ Finset.Icc 1 (N + 1), ∑ j ∈ Finset.Icc 1 N,
            ((j.factorial : K) * c j) *
              (((s : K) / ((s : K) + (k : K))) * (-1 : K) ^ s * ((N + 1).choose s : K) *
                ((n - N + s).choose j : K)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [shapiroOperator_delta_one_Icc_order, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hdelta_expand, shapiroOperator_delta_one_Icc_order, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_mem := Finset.mem_Icc.mp hj
  rw [weighted_alt_sum_choose_mul_choose k n N j hj_mem.2 hNn (by omega)]
  have hch_ne : ((N + k + 1).choose k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  rw [show n - N - k = i by omega]
  field_simp [hch_ne]

private lemma shapiro_recurrence_coeff_zero [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ)
    (n i : ℕ) :
    ((∑ k ∈ Finset.Ico (n - (N - 1)) n, Polynomial.C (shapiroRecCoeff N c n k) * P k) +
      (Polynomial.C (shapiroRecCoeff N c n n) - Polynomial.X) * P n + P (n + 1)).coeff i =
      0 := by
  have hcoeff :
      ((∑ k ∈ Finset.Ico (n - (N - 1)) n, Polynomial.C (shapiroRecCoeff N c n k) * P k) +
          (Polynomial.C (shapiroRecCoeff N c n n) - Polynomial.X) * P n + P (n + 1)).coeff i =
        (∑ k ∈ Finset.Icc (n - (N - 1)) n, shapiroRecCoeff N c n k * (P k).coeff i) +
          (P (n + 1)).coeff i - (if i = 0 then 0 else (P n).coeff (i - 1)) := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, sub_mul]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (Nat.sub_le n (N - 1))]
    rcases i with _ | i'
    · simp only [↓reduceIte, Polynomial.coeff_X_mul_zero, sub_zero]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Polynomial.coeff_X_mul, Nat.add_sub_cancel]
      ring
  rw [hcoeff]
  rcases lt_trichotomy i (n + 1) with hi_lt | rfl | hi_gt
  · have hin : i ≤ n := Nat.lt_succ_iff.mp hi_lt
    have hbij :
        ∑ k ∈ Finset.Icc (n - (N - 1)) n, shapiroRecCoeff N c n k * (P k).coeff i =
          ∑ s ∈ Finset.range (min n (N - 1) + 1), shapiroAlphaStep N c n s * (P (n - s)).coeff i :=
      Finset.sum_nbij' (fun k => n - k) (fun s => n - s)
        (fun k hk => by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun s hs => by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
        (fun k hk => by rw [Finset.mem_Icc] at hk; omega)
        (fun s hs => by rw [Finset.mem_range] at hs; omega)
        (fun k hk => by
          rw [Finset.mem_Icc] at hk
          rw [shapiroRecCoeff_of_le N c hk.2, show n - (n - k) = k by omega])
    set Kmax := min (n - i) (N - 1)
    have hK_le_full : Kmax + 1 ≤ min n (N - 1) + 1 := by omega
    have htrunc :
        ∑ s ∈ Finset.range (min n (N - 1) + 1), shapiroAlphaStep N c n s * (P (n - s)).coeff i =
          ∑ s ∈ Finset.range (Kmax + 1), shapiroAlphaStep N c n s * (P (n - s)).coeff i := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun s => shapiroAlphaStep N c n s * (P (n - s)).coeff i) hK_le_full
      have hzero :
          ∑ s ∈ Finset.Ico (Kmax + 1) (min n (N - 1) + 1),
              shapiroAlphaStep N c n s * (P (n - s)).coeff i = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have hs_mem := Finset.mem_Ico.mp hs
          have hns_lt : n - s < i := by omega
          rw [hP.isMonicDegSeq.coeff_of_lt hns_lt, mul_zero]
      rw [hzero, add_zero] at hsplit
      exact hsplit.symm
    rw [hbij, htrunc, shapiro_step_sum_eq hN c hP hin (min_le_left _ _)]
    have houter :
        ∑ u ∈ Finset.range (Kmax + 2),
            (∑ r ∈ Finset.Icc u (Kmax + 1),
                (-1 : K) ^ (r - u) * (r.choose u : K) * (((n - i + 1).choose r : K))) *
              (shapiroOperator N c).delta (n + 1 - u) 1 =
          (shapiroOperator N c).delta i 1 := by
      by_cases hMN : n - i ≤ N - 1
      · have hKe : Kmax = n - i := min_eq_left hMN
        rw [hKe, Finset.sum_range_succ]
        have hzero :
            ∑ u ∈ Finset.range (n - i + 1),
                (∑ r ∈ Finset.Icc u (n - i + 1),
                    (-1 : K) ^ (r - u) * (r.choose u : K) * ((n - i + 1).choose r : K)) *
                  (shapiroOperator N c).delta (n + 1 - u) 1 = 0 :=
          Finset.sum_eq_zero fun u hu => by
            have huM : u ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            rw [alt_sum_choose_mul_choose_eq_zero (n - i) u huM, zero_mul]
        rw [hzero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
          one_mul, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
          show n + 1 - (n - i + 1) = i by omega]
      · have hKe : Kmax = N - 1 := min_eq_right (by omega)
        have hK1 : Kmax + 1 = N := by omega
        have hK2 : Kmax + 2 = N + 1 := by omega
        rw [hK1, hK2]
        exact shapiro_outer_sum_large hN c (by omega)
    rw [houter]
    rcases i with _ | i'
    · rw [shapiroOperator_delta_one N c 0]
      simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hcoeff := shapiroOperator_eigenpoly_coeff hN c hP (n := n) (i := n - i') (by omega)
      rw [show n - (n - i') = i' by omega,
        show n - i' = (n - (i' + 1)) + 1 by omega] at hcoeff
      rw [Finset.prod_range_succ, show n - (n - (i' + 1)) = i' + 1 by omega] at hcoeff
      rw [hcoeff]
      ring
  · have hsum_zero :
        ∑ k ∈ Finset.Icc (n - (N - 1)) n, shapiroRecCoeff N c n k * (P k).coeff (n + 1) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hP.isMonicDegSeq.coeff_of_lt (by have := (Finset.mem_Icc.mp hk).2; omega), mul_zero]
    rw [hsum_zero, zero_add, hP.isMonicDegSeq.coeff_self (n + 1)]
    simp [hP.isMonicDegSeq.coeff_self n]
  · have hsum_zero :
        ∑ k ∈ Finset.Icc (n - (N - 1)) n, shapiroRecCoeff N c n k * (P k).coeff i = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hP.isMonicDegSeq.coeff_of_lt (by have := (Finset.mem_Icc.mp hk).2; omega), mul_zero]
    rw [hsum_zero, zero_add, hP.isMonicDegSeq.coeff_of_lt hi_gt, zero_sub]
    split_ifs with hi0
    · simp
    · rw [hP.isMonicDegSeq.coeff_of_lt (by omega), neg_zero]

/-- `SatisfiesRecurrence (N - 1)` for any eigenpolynomial sequence of `shapiroOperator N c`
over a characteristic-zero field when `1 ≤ N`. -/
theorem satisfiesRecurrence_of_isEigenpolynomialSeq [CharZero K] {N : ℕ} (hN : 1 ≤ N)
    (c : ℕ → K) {P : ℕ → K[X]} {μ : ℕ → K}
    (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ) :
    SatisfiesRecurrence (N - 1) (shapiroRecCoeff N c) P := by
  rw [satisfiesRecurrence_iff]
  refine ⟨hP.isMonicDegSeq.zero_eq_one, fun n => ?_⟩
  ext i
  rw [Polynomial.coeff_zero]
  exact shapiro_recurrence_coeff_zero hN c hP n i

/-- Theorem 5 (direct zero-padded $(N + 1)$-term recurrence relation and `SatisfiesRecurrence`):
for `1 ≤ N` over a characteristic-zero field, every eigenpolynomial sequence of
`shapiroOperator N c` satisfies $P_0 = 1$ and the $(N + 1)$-term recurrence with coefficients
`shapiroAlphaStep N c`. -/
theorem shapiroOperator_eigenpoly_recurrence [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ) :
    P 0 = 1 ∧
      (∀ n : ℕ,
        (∑ s ∈ Finset.Icc 1 (N - 1),
            Polynomial.C (shapiroAlphaStep N c n s) *
              zeroExtendPoly P ((n : ℤ) - (s : ℤ))) +
          (Polynomial.C (shapiroAlphaStep N c n 0) - Polynomial.X) * P n + P (n + 1) = 0) ∧
      SatisfiesRecurrence (N - 1) (shapiroRecCoeff N c) P := by
  have hrec := satisfiesRecurrence_of_isEigenpolynomialSeq hN c hP
  have hrec' := (satisfiesRecurrence_iff (N - 1) (shapiroRecCoeff N c) P).mp hrec
  refine ⟨hrec'.1, fun n => ?_, hrec⟩
  have heq := hrec'.2 n
  rw [shapiroRecCoeff_self] at heq
  have hsum :
      ∑ s ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (shapiroAlphaStep N c n s) * zeroExtendPoly P ((n : ℤ) - (s : ℤ)) =
        ∑ k ∈ Finset.Ico (n - (N - 1)) n, Polynomial.C (shapiroRecCoeff N c n k) * P k := by
    have hsplit :
        Finset.Icc 1 (N - 1) =
          Finset.Icc 1 (min n (N - 1)) ∪ Finset.Icc (min n (N - 1) + 1) (N - 1) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj :
        Disjoint (Finset.Icc 1 (min n (N - 1))) (Finset.Icc (min n (N - 1) + 1) (N - 1)) :=
      Finset.disjoint_left.mpr fun s hs1 hs2 => by
        rw [Finset.mem_Icc] at hs1 hs2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero :
        ∑ s ∈ Finset.Icc (min n (N - 1) + 1) (N - 1),
            Polynomial.C (shapiroAlphaStep N c n s) * zeroExtendPoly P ((n : ℤ) - (s : ℤ)) = 0 :=
      Finset.sum_eq_zero fun s hs => by
        have hns : n < s := by rw [Finset.mem_Icc] at hs; omega
        rw [shapiroAlphaStep_of_gt N c hns, Polynomial.C_0, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_nbij' (fun s => n - s) (fun k => n - k)
      (fun s hs => by rw [Finset.mem_Icc] at hs; rw [Finset.mem_Ico]; omega)
      (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
      (fun s hs => by rw [Finset.mem_Icc] at hs; omega)
      (fun k hk => by rw [Finset.mem_Ico] at hk; omega)
      (fun s hs => ?_)
    have hs_mem := Finset.mem_Icc.mp hs
    have hsn : s ≤ n := hs_mem.2.trans (min_le_left _ _)
    simp only [zeroExtendPoly_apply, shapiroRecCoeff_of_le N c (Nat.sub_le n s),
      show (0 : ℤ) ≤ (n : ℤ) - (s : ℤ) by omega, ↓reduceIte,
      show ((n : ℤ) - (s : ℤ)).toNat = n - s by omega, show n - (n - s) = s by omega]
  rw [hsum]
  exact heq

/-- Variant of `shapiroOperator_eigenpoly_recurrence` for any arbitrary zero-padded integer
extension `P_int : ℤ → K[X]` of `P`. -/
theorem shapiroOperator_eigenpoly_recurrence_int [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K)
    {P : ℕ → K[X]} {μ : ℕ → K} (hP : (shapiroOperator N c).IsEigenpolynomialSeq P μ)
    (P_int : ℤ → K[X]) (hP_nonneg : ∀ m : ℕ, P_int (m : ℤ) = P m)
    (hP_neg : ∀ z : ℤ, z < 0 → P_int z = 0) (n : ℕ) :
    (∑ s ∈ Finset.Icc 1 (N - 1),
        Polynomial.C (shapiroAlphaStep N c n s) * P_int ((n : ℤ) - (s : ℤ))) +
      (Polynomial.C (shapiroAlphaStep N c n 0) - Polynomial.X) * P n + P (n + 1) = 0 := by
  have hmain := (shapiroOperator_eigenpoly_recurrence hN c hP).2.1 n
  have hsub :
      ∑ s ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (shapiroAlphaStep N c n s) * P_int ((n : ℤ) - (s : ℤ)) =
        ∑ s ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (shapiroAlphaStep N c n s) * zeroExtendPoly P ((n : ℤ) - (s : ℤ)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [zeroExtendPoly_apply]
    split_ifs with h0
    · conv_lhs =>
        rw [show ((n : ℤ) - (s : ℤ)) = ((((n : ℤ) - (s : ℤ)).toNat : ℕ) : ℤ) by omega]
      rw [hP_nonneg]
    · rw [hP_neg _ (by omega)]
  rwa [hsub]

/-- Bispectrality of `shapiroOperator N c` for `1 ≤ N` over any characteristic-zero field:
`shapiroEigenpoly N c` simultaneously solves the eigenvalue equation with $\lambda_n = n$ and
the $(N + 1)$-term recurrence relation with coefficients `shapiroRecCoeff N c`. -/
theorem isBispectralSeq_shapiroOperator [CharZero K] {N : ℕ} (hN : 1 ≤ N) (c : ℕ → K) :
    (shapiroOperator N c).IsBispectralSeq (N - 1) (shapiroRecCoeff N c)
      (shapiroEigenpoly N c) (fun n => (n : K)) := by
  rw [BochnerOperator.isBispectralSeq_iff]
  have heig := isEigenpolynomialSeq_shapiroEigenpoly hN c
  exact ⟨heig, satisfiesRecurrence_of_isEigenpolynomialSeq hN c heig⟩

end Recurrence

/-! ### Higher-Order Non-Degenerate Benchmark (`N = 3`) over `ℚ` -/

section Benchmark

/-- Canonical higher-order (`N = 3`) witness coefficients $(c_1, c_2, c_3) = (1, 0, 1)$ over `ℚ`.
-/
def shapiroBenchCoeff (i : ℕ) : ℚ :=
  if i = 1 ∨ i = 3 then 1 else 0

/-- Definitional equation for `shapiroBenchCoeff`. -/
theorem shapiroBenchCoeff_def (i : ℕ) :
    shapiroBenchCoeff i = if i = 1 ∨ i = 3 then 1 else 0 := rfl

/-- Evaluation of `shapiroBenchCoeff`. -/
@[simp, grind =]
theorem shapiroBenchCoeff_apply (i : ℕ) :
    shapiroBenchCoeff i = if i = 1 ∨ i = 3 then 1 else 0 := rfl

/-- Non-degenerate order-`3` benchmark over `ℚ`: `shapiroOperator 3 shapiroBenchCoeff` has
nonzero leading differential coefficient `X^2`, solves the `4`-term bispectral problem
`(N - 1 = 2)`, and has genuine nonzero `P_{n-2}` recurrence coupling (`α_{3,1} = -18 ≠ 0`). -/
theorem shapiroOperator_order_three_bispectral_rat :
    (shapiroOperator 3 shapiroBenchCoeff).coeffPoly 3 = Polynomial.X ^ 2 ∧
      (shapiroOperator 3 shapiroBenchCoeff).coeffPoly 3 ≠ 0 ∧
      (shapiroOperator 3 shapiroBenchCoeff).IsBispectralSeq 2
        (shapiroRecCoeff 3 shapiroBenchCoeff)
        (shapiroEigenpoly 3 shapiroBenchCoeff) (fun n => (n : ℚ)) ∧
      shapiroRecCoeff 3 shapiroBenchCoeff 3 1 = -18 ∧
      shapiroRecCoeff 3 shapiroBenchCoeff 3 1 ≠ 0 := by
  have hc3 : (shapiroOperator 3 shapiroBenchCoeff).coeffPoly 3 = Polynomial.X ^ 2 := by
    rw [shapiroOperator_coeffPoly_of_two_le shapiroBenchCoeff (by decide) le_rfl]
    simp
  have hc3_ne : (shapiroOperator 3 shapiroBenchCoeff).coeffPoly 3 ≠ 0 := by
    rw [hc3]
    exact pow_ne_zero 2 Polynomial.X_ne_zero
  have hdelta1 : (shapiroOperator 3 shapiroBenchCoeff).delta 1 1 = 1 := by
    rw [shapiroOperator_delta_one, show min 1 3 = 1 by decide, Finset.Icc_self,
      Finset.sum_singleton]
    norm_num [Nat.choose, Nat.factorial]
  have hdelta2 : (shapiroOperator 3 shapiroBenchCoeff).delta 2 1 = 2 := by
    rw [shapiroOperator_delta_one, show min 2 3 = 2 by decide,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [Nat.choose, Nat.factorial]
  have hdelta3 : (shapiroOperator 3 shapiroBenchCoeff).delta 3 1 = 9 := by
    rw [shapiroOperator_delta_one, show min 3 3 = 3 by decide,
      show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    norm_num [Nat.choose, Nat.factorial]
  have hdelta4 : (shapiroOperator 3 shapiroBenchCoeff).delta 4 1 = 28 := by
    rw [shapiroOperator_delta_one, show min 4 3 = 3 by decide,
      show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    norm_num [Nat.choose, Nat.factorial]
  have hrec31 : shapiroRecCoeff 3 shapiroBenchCoeff 3 1 = -18 := by
    rw [shapiroRecCoeff_of_le 3 shapiroBenchCoeff (by decide),
      show (3 - 1 : ℕ) = 2 by rfl, shapiroAlphaStep_of_le 3 shapiroBenchCoeff (by decide),
      Finset.prod_range_succ, Finset.prod_range_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show 3 - 0 = 3 by decide, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
      show 1 + 1 = 2 by decide, show 1 + 2 = 3 by decide, hdelta3, hdelta2, hdelta1, hdelta4]
    norm_num [Nat.choose, Nat.factorial]
  refine ⟨hc3, hc3_ne, isBispectralSeq_shapiroOperator (by decide) shapiroBenchCoeff,
    hrec31, by rw [hrec31]; norm_num⟩

end Benchmark

end Papers.arxiv_2410_07449
