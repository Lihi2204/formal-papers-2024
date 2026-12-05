module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim and Taekyun Kim,
   "Degenerate Eulerian polynomials and numbers", arXiv:2412.03119 (v1),
   https://arxiv.org/abs/2412.03119v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import Papers.arxiv_2412_03119.GeneratingSeries

/-!
# Degenerate Eulerian Recurrences, Worpitzky's Identity, and Stirling–Bernoulli Relations

This module formalizes the remaining main results of Section 2 (and their classical Section 1
counterparts) from Dae San Kim and Taekyun Kim, *Degenerate Eulerian polynomials and numbers*
(`arXiv:2412.03119v1`), under standard Lean axioms.

Specifically, we prove:
* **Theorem 2.6** (`degenerateEulerian_succ_succ`, `degenerateEulerian_rec`, and the classical
  $\lambda = 0$ case `eulerianNumber_rec`): the triangular recurrence
  $A_\lambda(n, k) = ((n - k) + (n - 1)\lambda)\, A_\lambda(n - 1, k - 1)
  + (k + 1 - (n - 1)\lambda)\, A_\lambda(n - 1, k)$ over arbitrary commutative rings.
* **Theorem 2.7** (`sum_choose_add_mul_degenerateEulerian_succ`,
  `sum_choose_add_mul_degenerateEulerian`, `sum_nat_choose_add_mul_degenerateEulerian`, and the
  classical $\lambda = 0$ case `sum_choose_add_mul_eulerianNumber`): the degenerate Worpitzky
  identity $\sum_{k = 0}^n \binom{x + k}{n} A_{-\lambda}(n, k) = (x)_{n, \lambda}$ over arbitrary
  commutative binomial rings.
* **Theorem 2.8** (`factorial_mul_degenerateStirlingSecond_eq_sum_degenerateEulerian`,
  `degenerateStirlingSecond_eq_div_factorial_mul_sum_degenerateEulerian`, and
  `degenerateStirlingSecond_eq_sum_degenerateEulerian_field`): expressing degenerate Stirling
  numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$ in terms of
  $A_{-\lambda}(n, j)$ for $0 \le k \le n$.
* **Theorem 2.9** (`sum_Icc_degenerateDescFactorial_eq_sum_degenerateEulerian`): expressing
  $\sum_{k = 1}^m (k)_{n, \lambda}$ as $\sum_{j = 0}^n A_{-\lambda}(n, j) \binom{m + j + 1}{n + 1}$.
* **Eqs. `\eqref{42}`–`\eqref{43}` & Theorem 2.10** (`degenerateBernoulli_eq_sum_choose_mul`,
  `sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli`,
  `sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli_field`,
  `sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli`, and field form): expressing
  $\sum_{k = 0}^m (k)_{n, \lambda}$ and $\sum_{j = 0}^n A_{-\lambda}(n, j) \binom{m + j + 1}{n + 1}$
  in terms of $\frac{\beta_{n + 1, \lambda}(m + 1) - \beta_{n + 1, \lambda}}{n + 1}$.
* **Eqs. `\eqref{20}`, `\eqref{44}`–`\eqref{48}` & Theorem 2.11**
  (`iteratedDegEulerDeriv_inv_one_sub_eq_double_sum`,
  `tsum_degenerateDescFactorial_eq_inv_mul_deriv`, `tsum_succ_pow_eq_inv_mul_deriv`,
  `tsum_pos_pow_degenerateDescFactorial_eq_sum_degenerateEulerian`,
  `X_mul_degenerateEulerianPoly_eq_sum_degenerateStirlingSecond`,
  `degenerateEulerian_pred_eq_sum_degenerateStirlingSecond`, and integer-indexed form): normal
  ordering of the degenerate Euler operator $(x \frac{d}{dx})_{n, \lambda}$ on $(1 - x)^{-1}$ and
  inversion expressing $A_\lambda(n, k - 1)$ in terms of $\genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda$.

## Main declarations

* `Papers.arxiv_2412_03119.degenerateEulerian_succ_succ`,
  `Papers.arxiv_2412_03119.degenerateEulerian_rec`,
  `Papers.arxiv_2412_03119.eulerianNumber_rec`: triangular recurrences for degenerate and
  classical Eulerian numbers (Theorem 2.6 and Eq. `\eqref{6}`).
* `Papers.arxiv_2412_03119.sum_choose_add_mul_degenerateEulerian_succ`,
  `Papers.arxiv_2412_03119.sum_choose_add_mul_degenerateEulerian`,
  `Papers.arxiv_2412_03119.sum_nat_choose_add_mul_degenerateEulerian`,
  `Papers.arxiv_2412_03119.sum_choose_add_mul_eulerianNumber`: degenerate and classical Worpitzky
  identities (Theorem 2.7 and Eq. `\eqref{7}`).
* `Papers.arxiv_2412_03119.factorial_mul_degenerateStirlingSecond_eq_sum_degenerateEulerian`,
  `Papers.arxiv_2412_03119.degenerateStirlingSecond_eq_div_factorial_mul_sum_degenerateEulerian`,
  `Papers.arxiv_2412_03119.degenerateStirlingSecond_eq_sum_degenerateEulerian_field`: degenerate
  Stirling numbers of the second kind via degenerate Eulerian numbers (Theorem 2.8).
* `Papers.arxiv_2412_03119.sum_Icc_degenerateDescFactorial_eq_sum_degenerateEulerian`: finite
  power-sum identity $\sum_{k = 1}^m (k)_{n, \lambda}$ via degenerate Eulerian numbers
  (Theorem 2.9).
* `Papers.arxiv_2412_03119.degenerateBernoulli_eq_sum_choose_mul`,
  `Papers.arxiv_2412_03119.sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli`
  (and field form): Appell expansion and degenerate Bernoulli power-sum formula
  (Eqs. `\eqref{42}`–`\eqref{43}`).
* `Papers.arxiv_2412_03119.sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli`
  (and field form): Eulerian–Bernoulli summation identity (Theorem 2.10).
* `Papers.arxiv_2412_03119.iteratedDegEulerDeriv_inv_one_sub_eq_double_sum`,
  `Papers.arxiv_2412_03119.tsum_degenerateDescFactorial_eq_inv_mul_deriv`,
  `Papers.arxiv_2412_03119.tsum_succ_pow_eq_inv_mul_deriv`,
  `Papers.arxiv_2412_03119.tsum_pos_pow_degenerateDescFactorial_eq_sum_degenerateEulerian`,
  `Papers.arxiv_2412_03119.X_mul_degenerateEulerianPoly_eq_sum_degenerateStirlingSecond`,
  `Papers.arxiv_2412_03119.degenerateEulerian_pred_eq_sum_degenerateStirlingSecond`,
  `Papers.arxiv_2412_03119.degenerateEulerianInt_sub_one_eq_sum_degenerateStirlingSecond`:
  degenerate Euler operator identities and Theorem 2.11.
* `Papers.arxiv_2412_03119.exists_worpitzky_and_stirling_witness`: concrete non-vacuity and
  parameter-separation witness for Theorems 2.6–2.11.

## Source correspondence

Source file: `main.tex` (`arXiv:2412.03119v1`):

* Section 1, Eq. `\eqref{2}` (`lines 111–113`): `tsum_succ_pow_eq_inv_mul_deriv`.
* Section 1, Eq. `\eqref{6}` (`lines 132–134`): `eulerianNumber_rec`.
* Section 1, Eq. `\eqref{7}` (`lines 137–139`): `sum_choose_add_mul_eulerianNumber`.
* Section 2, Eq. `\eqref{20}` (`lines 198–200`): `tsum_degenerateDescFactorial_eq_inv_mul_deriv`.
* Section 2, Eqs. `\eqref{29}`–`\eqref{30}` and Theorem 2.6 (`lines 289–313`):
  `degenerateEulerian_succ_succ`, `degenerateEulerian_rec`.
* Section 2, Eqs. `\eqref{31}`–`\eqref{37}` and Theorem 2.7 (`lines 314–361`):
  `sum_choose_add_mul_degenerateEulerian_succ`, `sum_choose_add_mul_degenerateEulerian`,
  `sum_nat_choose_add_mul_degenerateEulerian`.
* Section 2, Eqs. `\eqref{38}`–`\eqref{40}` and Theorem 2.8 (`lines 362–382`):
  `factorial_mul_degenerateStirlingSecond_eq_sum_degenerateEulerian`,
  `degenerateStirlingSecond_eq_div_factorial_mul_sum_degenerateEulerian`,
  `degenerateStirlingSecond_eq_sum_degenerateEulerian_field`.
* Section 2, Eq. `\eqref{41}` and Theorem 2.9 (`lines 383–396`):
  `sum_Icc_degenerateDescFactorial_eq_sum_degenerateEulerian`.
* Section 2, Eqs. `\eqref{42}`–`\eqref{43}` and Theorem 2.10 (`lines 397–419`):
  `degenerateBernoulli_eq_sum_choose_mul`,
  `sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli`,
  `sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli_field`,
  `sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli`,
  `sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli_field`.
* Section 2, Eqs. `\eqref{44}`–`\eqref{49}` and Theorem 2.11 (`lines 420–457`):
  `iteratedDegEulerDeriv_inv_one_sub_eq_double_sum`,
  `tsum_pos_pow_degenerateDescFactorial_eq_sum_degenerateEulerian`,
  `X_mul_degenerateEulerianPoly_eq_sum_degenerateStirlingSecond`,
  `degenerateEulerian_pred_eq_sum_degenerateStirlingSecond`,
  `degenerateEulerianInt_sub_one_eq_sum_degenerateStirlingSecond`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03119

open Combinatorics
open scoped Polynomial PowerSeries

/-! ### Theorem 2.6: Triangular recurrence for degenerate Eulerian numbers -/

section TriangularRecurrence

variable {R : Type*} [CommRing R]

/-- Step-index triangular recurrence for degenerate Eulerian numbers over any commutative ring $R$:
for all $m, r \in \mathbb{N}$ and $\lambda \in R$,
$A_\lambda(m + 1, r + 1) = ((m - r) + m\lambda) A_\lambda(m, r)
+ (r + 2 - m\lambda) A_\lambda(m, r + 1)$. -/
theorem degenerateEulerian_succ_succ (lam : R) (m r : ℕ) :
    degenerateEulerian lam (m + 1) (r + 1) =
      (((m : R) - (r : R)) + (m : R) * lam) * degenerateEulerian lam m r +
        ((r : R) + 2 - (m : R) * lam) * degenerateEulerian lam m (r + 1) := by
  rw [degenerateEulerian_eq_sum_choose]
  let c : R := (r : R) + 2 - (m : R) * lam
  let term1 : ℕ → R := fun i ↦
    ((m + 2).choose i : R) * (-1 : R) ^ i *
      degenerateDescFactorial lam ((r + 1 - i + 1 : ℕ) : R) m
  let term2 : ℕ → R := fun i ↦
    (i : R) * ((m + 2).choose i : R) * (-1 : R) ^ i *
      degenerateDescFactorial lam ((r + 1 - i + 1 : ℕ) : R) m
  have hsplit :
      ∑ i ∈ Finset.range (r + 1 + 1),
          ((m + 1 + 1).choose i : R) * (-1 : R) ^ i *
            degenerateDescFactorial lam ((r + 1 - i + 1 : ℕ) : R) (m + 1) =
        c * ∑ i ∈ Finset.range (r + 2), term1 i - ∑ i ∈ Finset.range (r + 2), term2 i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [degenerateDescFactorial_succ]
    have hfac : ((r + 1 - i + 1 : ℕ) : R) - (m : R) * lam = c - (i : R) := by
      dsimp only [c]
      rw [Nat.cast_add, Nat.cast_sub hir, Nat.cast_add, Nat.cast_one]
      ring
    rw [hfac]
    dsimp only [term1, term2]
    ring
  have hsum1 :
      ∑ i ∈ Finset.range (r + 2), term1 i =
        degenerateEulerian lam m (r + 1) - degenerateEulerian lam m r := by
    rw [Finset.sum_range_succ']
    have h0 : term1 0 =
        ((m + 1).choose 0 : R) * (-1 : R) ^ 0 *
          degenerateDescFactorial lam ((r + 1 - 0 + 1 : ℕ) : R) m := by
      simp [term1]
    have hsucc :
        ∑ j ∈ Finset.range (r + 1), term1 (j + 1) =
          (∑ j ∈ Finset.range (r + 1),
            ((m + 1).choose (j + 1) : R) * (-1 : R) ^ (j + 1) *
              degenerateDescFactorial lam ((r + 1 - (j + 1) + 1 : ℕ) : R) m) -
          degenerateEulerian lam m r := by
      rw [degenerateEulerian_eq_sum_choose, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term1]
      have hch : ((m + 2).choose (j + 1) : R) =
          ((m + 1).choose j : R) + ((m + 1).choose (j + 1) : R) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ (m + 1) j)
      have hidx : r + 1 - (j + 1) + 1 = r - j + 1 := by omega
      rw [hch, hidx, pow_succ]
      ring
    rw [h0, hsucc, add_comm, ← add_sub_assoc]
    congr 1
    rw [degenerateEulerian_eq_sum_choose, Finset.sum_range_succ' _ (r + 1)]
    simp only [Nat.sub_zero, add_comm]
  have hsum2 :
      ∑ i ∈ Finset.range (r + 2), term2 i = -(((m : R) + 2) * degenerateEulerian lam m r) := by
    rw [Finset.sum_range_succ']
    have h0 : term2 0 = 0 := by simp [term2]
    rw [h0, add_zero, degenerateEulerian_eq_sum_choose, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term2]
    have hch : ((j + 1 : ℕ) : R) * ((m + 2).choose (j + 1) : R) =
        ((m + 2 : ℕ) : R) * ((m + 1).choose j : R) := by
      have hnat : (j + 1) * (m + 2).choose (j + 1) = (m + 2) * (m + 1).choose j := by
        linarith [Nat.add_one_mul_choose_eq (m + 1) j]
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hnat
    have hidx : r + 1 - (j + 1) + 1 = r - j + 1 := by omega
    rw [hch, hidx, pow_succ]
    push_cast
    ring
  rw [hsplit, hsum1, hsum2]
  dsimp only [c]
  ring

/-- Triangular recurrence for degenerate Eulerian numbers (Theorem 2.6): for every $n \ge 1$,
$0 \le k \le n$, and $\lambda \in R$,
$A_\lambda(n, k) = ((n - k) + (n - 1)\lambda)\, A_\lambda(n - 1, k - 1)
+ (k + 1 - (n - 1)\lambda)\, A_\lambda(n - 1, k)$,
where $A_\lambda(n - 1, -1) = 0$ is realized by `degenerateEulerianInt`. -/
theorem degenerateEulerian_rec (lam : R) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    degenerateEulerian lam n k =
      (((n - k : ℕ) : R) + ((n - 1 : ℕ) : R) * lam) *
          degenerateEulerianInt lam (n - 1) ((k : ℤ) - 1) +
        ((k : R) + 1 - ((n - 1 : ℕ) : R) * lam) * degenerateEulerian lam (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  cases k with
  | zero =>
    rw [degenerateEulerian_zero_right, degenerateEulerian_zero_right, degenerateDescFactorial_succ,
      (Nat.cast_zero : ((0 : ℕ) : ℤ) = 0), zero_sub, degenerateEulerianInt_neg_one, mul_zero,
      zero_add]
    ring
  | succ r =>
    have hmr : r ≤ m := Nat.succ_le_succ_iff.mp hk
    have hcast : ((m + 1 - (r + 1) : ℕ) : R) = (m : R) - (r : R) := by
      rw [Nat.succ_sub_succ_eq_sub, Nat.cast_sub hmr]
    have hint : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rw [hint, degenerateEulerianInt_natCast, degenerateEulerian_succ_succ, hcast, Nat.cast_succ]
    ring

end TriangularRecurrence

/-- Classical Eulerian recurrence (Eq. `\eqref{6}`, $\lambda = 0$): for $n \ge 1$ and $k \le n$,
$E(n, k) = (n - k)\, E_{\mathbb{Z}}(n - 1, k - 1) + (k + 1)\, E(n - 1, k)$. -/
theorem eulerianNumber_rec (R : Type*) [CommRing R] {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (n.eulerianNumber k : R) =
      ((n - k : ℕ) : R) * degenerateEulerianInt (0 : R) (n - 1) ((k : ℤ) - 1) +
        ((k : R) + 1) * ((n - 1).eulerianNumber k : R) := by
  simpa using degenerateEulerian_rec (0 : R) hn hk

/-! ### Theorem 2.7: Degenerate version of Worpitzky's identity -/

section WorpitzkyIdentity

variable {R : Type*} [CommRing R] [BinomialRing R]

private lemma choose_add_absorption (x : R) {n k : ℕ} (hkn : k ≤ n) :
    ((n - k : ℕ) : R) * Ring.choose (x + (k : R) + 1) (n + 1) +
        ((k : R) + 1) * Ring.choose (x + (k : R)) (n + 1) =
      x * Ring.choose (x + (k : R)) n := by
  have : HasUniqueDiv R := BinomialRing.toHasUniqueDiv
  apply nsmul_right_injective (Nat.factorial_ne_zero (n + 1))
  dsimp only
  have h1 : ((n + 1).factorial : R) * Ring.choose (x + (k : R) + 1) (n + 1) =
      (x + (k : R) + 1) * ((n.factorial : R) * Ring.choose (x + (k : R)) n) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_left,
      Polynomial.smeval_mul, Polynomial.smeval_comp, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_one]
    simp [add_sub_cancel_right]
  have h2 : ((n + 1).factorial : R) * Ring.choose (x + (k : R)) (n + 1) =
      (x + (k : R) - (n : R)) * ((n.factorial : R) * Ring.choose (x + (k : R)) n) := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_right, mul_comm,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp
  simp only [nsmul_eq_mul]
  calc
    ((n + 1).factorial : R) *
        (((n - k : ℕ) : R) * Ring.choose (x + (k : R) + 1) (n + 1) +
          ((k : R) + 1) * Ring.choose (x + (k : R)) (n + 1))
      = ((n - k : ℕ) : R) * (((n + 1).factorial : R) * Ring.choose (x + (k : R) + 1) (n + 1)) +
          ((k : R) + 1) * (((n + 1).factorial : R) * Ring.choose (x + (k : R)) (n + 1)) := by
          ring
    _ = (((n - k : ℕ) : R) * (x + (k : R) + 1) + ((k : R) + 1) * (x + (k : R) - (n : R))) *
          ((n.factorial : R) * Ring.choose (x + (k : R)) n) := by
          rw [h1, h2]; ring
    _ = (((n + 1 : ℕ) : R) * x) * ((n.factorial : R) * Ring.choose (x + (k : R)) n) := by
          congr 1
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn]
          ring
    _ = ((n + 1).factorial : R) * (x * Ring.choose (x + (k : R)) n) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring

/-- Inductive step (Eq. `\eqref{36}`) for the degenerate Worpitzky identity over any commutative
binomial ring $R$: for all $n \in \mathbb{N}$ and $\lambda, x \in R$,
$\sum_{k = 0}^{n + 1} \binom{x + k}{n + 1} A_\lambda(n + 1, k)
= (x + n\lambda) \sum_{k = 0}^n \binom{x + k}{n} A_\lambda(n, k)$. -/
theorem sum_choose_add_mul_degenerateEulerian_succ (lam x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), Ring.choose (x + (k : R)) (n + 1) *
        degenerateEulerian lam (n + 1) k =
      (x + (n : R) * lam) *
        ∑ k ∈ Finset.range (n + 1), Ring.choose (x + (k : R)) n * degenerateEulerian lam n k := by
  have hrec : ∀ k ∈ Finset.range (n + 2),
      Ring.choose (x + (k : R)) (n + 1) * degenerateEulerian lam (n + 1) k =
        (Ring.choose (x + (k : R)) (n + 1) *
            (((n + 1 - k : ℕ) : R) * degenerateEulerianInt lam n ((k : ℤ) - 1) +
              ((k : R) + 1) * degenerateEulerian lam n k)) +
          ((n : R) * lam) *
            (Ring.choose (x + (k : R)) (n + 1) *
              (degenerateEulerianInt lam n ((k : ℤ) - 1) - degenerateEulerian lam n k)) :=
    fun k hk ↦ by
      have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [degenerateEulerian_rec lam (Nat.succ_pos n) hkn]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
  rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
  have hdiff :
      ∑ k ∈ Finset.range (n + 2),
          Ring.choose (x + (k : R)) (n + 1) *
            (degenerateEulerianInt lam n ((k : ℤ) - 1) - degenerateEulerian lam n k) =
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose (x + (k : R)) n * degenerateEulerian lam n k := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ _ (n + 1)]
    have h0 : Ring.choose (x + ((0 : ℕ) : R)) (n + 1) *
        degenerateEulerianInt lam n (((0 : ℕ) : ℤ) - 1) = 0 := by
      simp
    have htop : Ring.choose (x + ((n + 1 : ℕ) : R)) (n + 1) *
        degenerateEulerian lam n (n + 1) = 0 := by
      rw [degenerateEulerian_eq_zero_of_gt lam n.lt_succ_self, mul_zero]
    rw [h0, add_zero, htop, add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hint : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hint, degenerateEulerianInt_natCast, ← sub_mul, Nat.cast_succ, ← add_assoc,
      Ring.choose_succ_succ (x + (k : R)) n, add_sub_cancel_right]
  have hmain :
      ∑ k ∈ Finset.range (n + 2),
          Ring.choose (x + (k : R)) (n + 1) *
            (((n + 1 - k : ℕ) : R) * degenerateEulerianInt lam n ((k : ℤ) - 1) +
              ((k : R) + 1) * degenerateEulerian lam n k) =
        x * ∑ k ∈ Finset.range (n + 1),
          Ring.choose (x + (k : R)) n * degenerateEulerian lam n k := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1),
      Finset.sum_range_succ _ (n + 1)]
    have h0 : Ring.choose (x + ((0 : ℕ) : R)) (n + 1) *
        (((n + 1 - 0 : ℕ) : R) * degenerateEulerianInt lam n (((0 : ℕ) : ℤ) - 1)) = 0 := by
      simp
    have htop' : Ring.choose (x + ((n + 1 : ℕ) : R)) (n + 1) *
        ((((n + 1 : ℕ) : R) + 1) * degenerateEulerian lam n (n + 1)) = 0 := by
      rw [degenerateEulerian_eq_zero_of_gt lam n.lt_succ_self, mul_zero, mul_zero]
    rw [h0, add_zero, htop', add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hint : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hint, degenerateEulerianInt_natCast, Nat.succ_sub_succ_eq_sub, Nat.cast_succ, ← add_assoc]
    calc
      Ring.choose (x + (k : R) + 1) (n + 1) * (((n - k : ℕ) : R) * degenerateEulerian lam n k) +
          Ring.choose (x + (k : R)) (n + 1) * (((k : R) + 1) * degenerateEulerian lam n k)
        = (((n - k : ℕ) : R) * Ring.choose (x + (k : R) + 1) (n + 1) +
            ((k : R) + 1) * Ring.choose (x + (k : R)) (n + 1)) *
            degenerateEulerian lam n k := by ring
      _ = (x * Ring.choose (x + (k : R)) n) * degenerateEulerian lam n k := by
            rw [choose_add_absorption x hkn]
      _ = x * (Ring.choose (x + (k : R)) n * degenerateEulerian lam n k) := by ring
  rw [← Finset.mul_sum, hdiff, hmain]
  ring

/-- Degenerate version of Worpitzky's identity (Theorem 2.7): over any commutative binomial ring
$R$, for all $n \in \mathbb{N}$ and $\lambda, x \in R$,
$\sum_{k = 0}^n \binom{x + k}{n} A_{-\lambda}(n, k) = (x)_{n, \lambda}$. -/
theorem sum_choose_add_mul_degenerateEulerian (lam x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Ring.choose (x + (k : R)) n * degenerateEulerian (-lam) n k =
      degenerateDescFactorial lam x n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    simp
  | succ n ih =>
    rw [sum_choose_add_mul_degenerateEulerian_succ (-lam) x n, ih, degenerateDescFactorial_succ]
    ring

/-- Classical Worpitzky identity (Eq. `\eqref{7}`, $\lambda = 0$): over any commutative binomial
ring $R$, for all $n \in \mathbb{N}$ and $x \in R$,
$\sum_{k = 0}^n \binom{x + k}{n} E(n, k) = x^n$. -/
theorem sum_choose_add_mul_eulerianNumber (x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Ring.choose (x + (k : R)) n * (n.eulerianNumber k : R) =
      x ^ n := by
  simpa using sum_choose_add_mul_degenerateEulerian (0 : R) x n

end WorpitzkyIdentity

private lemma nat_choose_add_absorption (m : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    (n - k) * (m + k + 1).choose (n + 1) + (k + 1) * (m + k).choose (n + 1) =
      m * (m + k).choose n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  have h1 : (n + 1) * (m + k + 1).choose (n + 1) = (m + k + 1) * (m + k).choose n := by
    linarith [Nat.add_one_mul_choose_eq (m + k) n]
  by_cases hmk : n ≤ m + k
  · have h2 : (n + 1) * (m + k).choose (n + 1) = (m + k - n) * (m + k).choose n := by
      linarith [Nat.choose_succ_right_eq (m + k) n]
    calc
      (n + 1) * ((n - k) * (m + k + 1).choose (n + 1) + (k + 1) * (m + k).choose (n + 1))
        = (n - k) * ((n + 1) * (m + k + 1).choose (n + 1)) +
            (k + 1) * ((n + 1) * (m + k).choose (n + 1)) := by ring
      _ = ((n - k) * (m + k + 1) + (k + 1) * (m + k - n)) * (m + k).choose n := by
            rw [h1, h2]; ring
      _ = ((n + 1) * m) * (m + k).choose n := by
            congr 1; zify [hkn, hmk]; ring
      _ = (n + 1) * (m * (m + k).choose n) := by ring
  · have hlt : m + k < n := not_le.mp hmk
    rw [Nat.choose_eq_zero_of_lt (by omega : m + k + 1 < n + 1),
      Nat.choose_eq_zero_of_lt (by omega : m + k < n + 1),
      Nat.choose_eq_zero_of_lt hlt]
    ring

/-- Integer-argument specialization of the degenerate Worpitzky identity over any commutative ring
$R$: for all $m, n \in \mathbb{N}$ and $\lambda \in R$,
$\sum_{k = 0}^n \binom{m + k}{n} A_{-\lambda}(n, k) = (m)_{n, \lambda}$. -/
theorem sum_nat_choose_add_mul_degenerateEulerian {R : Type*} [CommRing R] (lam : R) (m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((m + k).choose n : R) * degenerateEulerian (-lam) n k =
      degenerateDescFactorial lam (m : R) n := by
  suffices hgen : ∀ (μ : R) (r : ℕ),
      ∑ k ∈ Finset.range (r + 1), ((m + k).choose r : R) * degenerateEulerian μ r k =
        degenerateDescFactorial (-μ) (m : R) r by
    simpa using hgen (-lam) n
  intro μ r
  induction r with
  | zero =>
    rw [Finset.sum_range_one]
    simp
  | succ r ih =>
    have hrec : ∀ k ∈ Finset.range (r + 2),
        ((m + k).choose (r + 1) : R) * degenerateEulerian μ (r + 1) k =
          (((m + k).choose (r + 1) : R) *
              (((r + 1 - k : ℕ) : R) * degenerateEulerianInt μ r ((k : ℤ) - 1) +
                ((k : R) + 1) * degenerateEulerian μ r k)) +
            ((r : R) * μ) *
              (((m + k).choose (r + 1) : R) *
                (degenerateEulerianInt μ r ((k : ℤ) - 1) - degenerateEulerian μ r k)) :=
      fun k hk ↦ by
        have hkr : k ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [degenerateEulerian_rec μ (Nat.succ_pos r) hkr]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        ring
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
    have hdiff :
        ∑ k ∈ Finset.range (r + 2),
            ((m + k).choose (r + 1) : R) *
              (degenerateEulerianInt μ r ((k : ℤ) - 1) - degenerateEulerian μ r k) =
          ∑ k ∈ Finset.range (r + 1), ((m + k).choose r : R) * degenerateEulerian μ r k := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ' _ (r + 1),
        Finset.sum_range_succ _ (r + 1)]
      have h0 : ((m + 0).choose (r + 1) : R) *
          degenerateEulerianInt μ r (((0 : ℕ) : ℤ) - 1) = 0 := by simp
      have htop : ((m + (r + 1)).choose (r + 1) : R) * degenerateEulerian μ r (r + 1) = 0 := by
        rw [degenerateEulerian_eq_zero_of_gt μ r.lt_succ_self, mul_zero]
      rw [h0, add_zero, htop, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hint : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hch : ((m + (k + 1)).choose (r + 1) : R) =
          ((m + k).choose r : R) + ((m + k).choose (r + 1) : R) := by
        have hnat : (m + k + 1).choose (r + 1) = (m + k).choose r + (m + k).choose (r + 1) :=
          Nat.choose_succ_succ (m + k) r
        simpa [Nat.add_assoc] using congrArg (Nat.cast (R := R)) hnat
      rw [hint, degenerateEulerianInt_natCast, ← sub_mul, hch, add_sub_cancel_right]
    have hmain :
        ∑ k ∈ Finset.range (r + 2),
            ((m + k).choose (r + 1) : R) *
              (((r + 1 - k : ℕ) : R) * degenerateEulerianInt μ r ((k : ℤ) - 1) +
                ((k : R) + 1) * degenerateEulerian μ r k) =
          (m : R) * ∑ k ∈ Finset.range (r + 1),
            ((m + k).choose r : R) * degenerateEulerian μ r k := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ (r + 1),
        Finset.sum_range_succ _ (r + 1)]
      have h0 : ((m + 0).choose (r + 1) : R) *
          (((r + 1 - 0 : ℕ) : R) * degenerateEulerianInt μ r (((0 : ℕ) : ℤ) - 1)) = 0 := by simp
      have htop : ((m + (r + 1)).choose (r + 1) : R) *
          ((((r + 1 : ℕ) : R) + 1) * degenerateEulerian μ r (r + 1)) = 0 := by
        rw [degenerateEulerian_eq_zero_of_gt μ r.lt_succ_self, mul_zero, mul_zero]
      rw [h0, add_zero, htop, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hint : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have habs : ((r - k : ℕ) : R) * ((m + (k + 1)).choose (r + 1) : R) +
          ((k : R) + 1) * ((m + k).choose (r + 1) : R) = (m : R) * ((m + k).choose r : R) := by
        have hnat := nat_choose_add_absorption m hkr
        simpa [Nat.add_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
          congrArg (Nat.cast (R := R)) hnat
      rw [hint, degenerateEulerianInt_natCast, Nat.succ_sub_succ_eq_sub]
      calc
        ((m + (k + 1)).choose (r + 1) : R) * (((r - k : ℕ) : R) * degenerateEulerian μ r k) +
            ((m + k).choose (r + 1) : R) * (((k : R) + 1) * degenerateEulerian μ r k)
          = (((r - k : ℕ) : R) * ((m + (k + 1)).choose (r + 1) : R) +
              ((k : R) + 1) * ((m + k).choose (r + 1) : R)) * degenerateEulerian μ r k := by ring
        _ = ((m : R) * ((m + k).choose r : R)) * degenerateEulerian μ r k := by rw [habs]
        _ = (m : R) * (((m + k).choose r : R) * degenerateEulerian μ r k) := by ring
    rw [← Finset.mul_sum, hdiff, hmain, ih, degenerateDescFactorial_succ]
    ring

/-! ### Theorems 2.8, 2.9, and 2.10: Stirling–Eulerian and Bernoulli–Eulerian identities -/

section StirlingAndBernoulli

private lemma sum_choose_mul_choose_eq_choose_add {R : Type*} [CommRing R] (m j n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (m.choose k : R) * (j.choose (n - k) : R) =
      ((m + j).choose n : R) := by
  have hnat : ∑ k ∈ Finset.range (n + 1), m.choose k * j.choose (n - k) = (m + j).choose n := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦ m.choose a * j.choose b]
    exact (Nat.add_choose_eq m j n).symm
  simpa [map_sum] using congrArg (Nat.cast (R := R)) hnat

private lemma eval_descPochhammer_natCast_ring {R : Type*} [CommRing R] (m r : ℕ) :
    (descPochhammer R r).eval (m : R) = (r.factorial : R) * (m.choose r : R) := by
  have heval : (descPochhammer R r).eval (m : R) = (m.descFactorial r : R) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, Nat.descFactorial_succ, mul_comm, Nat.cast_mul]
      by_cases hmr : m < r
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hmr]
      · rw [Nat.cast_sub (not_lt.mp hmr)]
  rw [heval, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Integral form of Theorem 2.8 over any commutative ring $R$: for all $0 \le k \le n$ and
$\lambda \in R$,
$k!\, \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\sum_{j = 0}^n A_{-\lambda}(n, j) \binom{j}{n - k}$. -/
theorem factorial_mul_degenerateStirlingSecond_eq_sum_degenerateEulerian
    {R : Type*} [CommRing R] (lam : R) {n k : ℕ} (hkn : k ≤ n) :
    (k.factorial : R) * degenerateStirlingSecond lam n k =
      ∑ j ∈ Finset.range (n + 1), degenerateEulerian (-lam) n j * (j.choose (n - k) : R) := by
  let a : ℕ → R := fun r ↦ (r.factorial : R) * degenerateStirlingSecond lam n r
  let b : ℕ → R := fun r ↦
    ∑ j ∈ Finset.range (n + 1), degenerateEulerian (-lam) n j * (j.choose (n - r) : R)
  have heval : ∀ m : ℕ, ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * a r =
      ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * b r := fun m ↦ by
    have hlhs : ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * a r =
        degenerateDescFactorial lam (m : R) n := by
      rw [degenerateDescFactorial_eq_sum_degenerateStirlingSecond]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [a]
      rw [eval_descPochhammer_natCast_ring]
      ring
    have hrhs : ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * b r =
        degenerateDescFactorial lam (m : R) n := by
      calc
        ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * b r
          = ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              degenerateEulerian (-lam) n j * ((m.choose r : R) * (j.choose (n - r) : R)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [b]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j ∈ Finset.range (n + 1), degenerateEulerian (-lam) n j *
              ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * (j.choose (n - r) : R) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j ∈ Finset.range (n + 1),
              ((m + j).choose n : R) * degenerateEulerian (-lam) n j := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [sum_choose_mul_choose_eq_choose_add, mul_comm]
        _ = degenerateDescFactorial lam (m : R) n :=
            sum_nat_choose_add_mul_degenerateEulerian lam m n
    exact hlhs.trans hrhs.symm
  have hrec : ∀ m ≤ n, a m = b m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm_eq := heval m
      have hsplit : ∀ f : ℕ → R,
          ∑ r ∈ Finset.range (n + 1), (m.choose r : R) * f r =
            (∑ r ∈ Finset.range m, (m.choose r : R) * f r) + f m := fun f ↦ by
        have h1 := Finset.sum_range_add
          (fun r ↦ (m.choose r : R) * f r) (m + 1) (n - m)
        have hhi : ∑ i ∈ Finset.range (n - m),
            (m.choose (m + 1 + i) : R) * f (m + 1 + i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            simp [Nat.choose_eq_zero_of_lt (by omega : m < m + 1 + i)]
        rw [hhi, add_zero, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
          show m + 1 + (n - m) = n + 1 by omega] at h1
        exact h1
      rw [hsplit a, hsplit b] at hm_eq
      have hlow : ∑ r ∈ Finset.range m, (m.choose r : R) * a r =
          ∑ r ∈ Finset.range m, (m.choose r : R) * b r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : r < m := Finset.mem_range.mp hr
        rw [ih r hrm (by omega)]
      rw [hlow] at hm_eq
      exact add_left_cancel hm_eq
  exact hrec k hkn

/-- Divided form of Theorem 2.8 over any commutative $\mathbb{Q}$-algebra $R$: for all
$0 \le k \le n$ and $\lambda \in R$,
$\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\frac{1}{k!} \sum_{j = 0}^n A_{-\lambda}(n, j) \binom{j}{n - k}$. -/
theorem degenerateStirlingSecond_eq_div_factorial_mul_sum_degenerateEulerian
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) {n k : ℕ} (hkn : k ≤ n) :
    degenerateStirlingSecond lam n k =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        ∑ j ∈ Finset.range (n + 1), degenerateEulerian (-lam) n j * (j.choose (n - k) : R) := by
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← factorial_mul_degenerateStirlingSecond_eq_sum_degenerateEulerian lam hkn, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hk0, map_one, one_mul]

/-- Field-division form of Theorem 2.8 over any characteristic-zero field $K$: for all
$0 \le k \le n$ and $\lambda \in K$,
$\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\frac{1}{k!} \sum_{j = 0}^n A_{-\lambda}(n, j) \binom{j}{n - k}$. -/
theorem degenerateStirlingSecond_eq_sum_degenerateEulerian_field
    {K : Type*} [Field K] [CharZero K] (lam : K) {n k : ℕ} (hkn : k ≤ n) :
    degenerateStirlingSecond lam n k =
      (k.factorial : K)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), degenerateEulerian (-lam) n j * (j.choose (n - k) : K) := by
  rw [degenerateStirlingSecond_eq_div_factorial_mul_sum_degenerateEulerian lam hkn, eq_ratCast]
  push_cast; rfl

private lemma sum_Icc_choose_add (m j n : ℕ) (hjn : j < n) :
    ∑ k ∈ Finset.Icc 1 m, (k + j).choose n = (m + j + 1).choose (n + 1) := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    have hlt : 0 + j + 1 < n + 1 := by omega
    exact (Nat.choose_eq_zero_of_lt hlt).symm
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have hch : (m + 1 + j + 1).choose (n + 1) =
        (m + 1 + j).choose n + (m + 1 + j).choose (n + 1) :=
      Nat.choose_succ_succ (m + 1 + j) n
    have h1 : m + j + 1 = m + 1 + j := by omega
    rw [h1, hch, Nat.add_comm]

/-- Finite power-sum identity (Theorem 2.9): over any commutative ring $R$, for all
$m \in \mathbb{N}$, $n \ge 1$, and $\lambda \in R$,
$\sum_{k = 1}^m (k)_{n, \lambda} = \sum_{j = 0}^n A_{-\lambda}(n, j) \binom{m + j + 1}{n + 1}$. -/
theorem sum_Icc_degenerateDescFactorial_eq_sum_degenerateEulerian
    {R : Type*} [CommRing R] (lam : R) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : R) n =
      ∑ j ∈ Finset.range (n + 1),
        degenerateEulerian (-lam) n j * ((m + j + 1).choose (n + 1) : R) := by
  calc
    ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : R) n
      = ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (n + 1),
          ((k + j).choose n : R) * degenerateEulerian (-lam) n j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (sum_nat_choose_add_mul_degenerateEulerian lam k n).symm
    _ = ∑ j ∈ Finset.range (n + 1), degenerateEulerian (-lam) n j *
          ∑ k ∈ Finset.Icc 1 m, ((k + j).choose n : R) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j ∈ Finset.range (n + 1),
          degenerateEulerian (-lam) n j * ((m + j + 1).choose (n + 1) : R) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          degenerateEulerian_self_of_pos (-lam) hn, zero_mul, zero_mul, add_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcast : ∑ k ∈ Finset.Icc 1 m, ((k + j).choose n : R) =
            ((m + j + 1).choose (n + 1) : R) := by
          simpa [map_sum] using congrArg (Nat.cast (R := R))
            (sum_Icc_choose_add m j n (Finset.mem_range.mp hj))
        rw [hcast]

/-- Appell binomial expansion of Carlitz degenerate Bernoulli polynomials (Eq. on line 399):
$\beta_{n, \lambda}(x) = \sum_{k = 0}^n \binom{n}{k} \beta_{k, \lambda} (x)_{n - k, \lambda}$. -/
theorem degenerateBernoulli_eq_sum_choose_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    Bernoulli.degenerateBernoulli lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * Bernoulli.degenerateBernoulliNum lam k *
          degenerateDescFactorial lam x (n - k) := by
  rw [Bernoulli.degenerateBernoulli_eq_sum_choose]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma degenerateBernoulli_add_one_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    Bernoulli.degenerateBernoulli lam (x + 1) (n + 1) -
        Bernoulli.degenerateBernoulli lam x (n + 1) =
      (n + 1 : R) * degenerateDescFactorial lam x n := by
  rw [Bernoulli.degenerateBernoulli_add lam x 1 (n + 1), Finset.sum_range_succ,
    Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, degenerateDescFactorial_zero,
    one_mul, add_sub_cancel_right]
  exact Bernoulli.sum_choose_degenerateDescFactorial_mul_degenerateBernoulli lam x n

/-- Degenerate Bernoulli power-sum formula (Eq. `\eqref{43}`): over any commutative
$\mathbb{Q}$-algebra $R$, for all $m, n \in \mathbb{N}$ and $\lambda \in R$,
$\sum_{k = 0}^m (k)_{n, \lambda} =
(n + 1)^{-1} \bigl(\beta_{n + 1, \lambda}(m + 1) - \beta_{n + 1, \lambda}\bigr)$. -/
theorem sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (m n : ℕ) :
    ∑ k ∈ Finset.range (m + 1), degenerateDescFactorial lam (k : R) n =
      algebraMap ℚ R ((n + 1 : ℚ)⁻¹) *
        (Bernoulli.degenerateBernoulli lam ((m + 1 : ℕ) : R) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1)) := by
  have hn0 : (n + 1 : ℚ) ≠ 0 := by positivity
  have hinv : algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * (n + 1 : R) = 1 := by
    rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) n, ← map_add, ← map_mul,
      inv_mul_cancel₀ hn0, map_one]
  suffices hmul :
      (n + 1 : R) * ∑ k ∈ Finset.range (m + 1), degenerateDescFactorial lam (k : R) n =
        Bernoulli.degenerateBernoulli lam ((m + 1 : ℕ) : R) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1) by
    rw [← hmul, ← mul_assoc, hinv, one_mul]
  induction m with
  | zero =>
    rw [Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, Bernoulli.degenerateBernoulliNum_def]
    simpa using (degenerateBernoulli_add_one_sub lam (0 : R) n).symm
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ,
      ← degenerateBernoulli_add_one_sub lam ((m : R) + 1) n]
    push_cast
    ring

/-- Field-division form of Eq. `\eqref{43}` over any characteristic-zero field $K$. -/
theorem sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli_field
    {K : Type*} [Field K] [CharZero K] (lam : K) (m n : ℕ) :
    ∑ k ∈ Finset.range (m + 1), degenerateDescFactorial lam (k : K) n =
      (Bernoulli.degenerateBernoulli lam ((m + 1 : ℕ) : K) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1)) / (n + 1 : K) := by
  rw [sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli, eq_ratCast, div_eq_mul_inv]
  push_cast; ring

/-- Eulerian–Bernoulli summation identity (Theorem 2.10): over any commutative
$\mathbb{Q}$-algebra $R$, for all $m \in \mathbb{N}$, $n \ge 1$, and $\lambda \in R$,
$\sum_{j = 0}^n A_{-\lambda}(n, j) \binom{m + j + 1}{n + 1} =
(n + 1)^{-1} \bigl(\beta_{n + 1, \lambda}(m + 1) - \beta_{n + 1, \lambda}\bigr)$. -/
theorem sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli
    {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        degenerateEulerian (-lam) n j * ((m + j + 1).choose (n + 1) : R) =
      algebraMap ℚ R ((n + 1 : ℚ)⁻¹) *
        (Bernoulli.degenerateBernoulli lam ((m + 1 : ℕ) : R) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1)) := by
  rw [← sum_Icc_degenerateDescFactorial_eq_sum_degenerateEulerian lam m hn,
    ← sum_range_degenerateDescFactorial_eq_div_sub_degenerateBernoulli]
  have hsplit : ∑ k ∈ Finset.range (m + 1), degenerateDescFactorial lam (k : R) n =
      degenerateDescFactorial lam (0 : R) n +
        ∑ k ∈ Finset.Icc 1 m, degenerateDescFactorial lam (k : R) n := by
    rw [Finset.sum_range_succ', ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      add_comm]
    simp [Nat.add_comm]
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  rw [hsplit, degenerateDescFactorial_zero_arg_succ lam r, zero_add]

/-- Field-division form of Theorem 2.10 over any characteristic-zero field $K$. -/
theorem sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli_field
    {K : Type*} [Field K] [CharZero K] (lam : K) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        degenerateEulerian (-lam) n j * ((m + j + 1).choose (n + 1) : K) =
      (Bernoulli.degenerateBernoulli lam ((m + 1 : ℕ) : K) (n + 1) -
          Bernoulli.degenerateBernoulliNum lam (n + 1)) / (n + 1 : K) := by
  rw [sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli lam m hn, eq_ratCast,
    div_eq_mul_inv]
  push_cast; ring

end StirlingAndBernoulli

/-! ### Equations (20), (44)–(48) and Theorem 2.11: Euler operator and Stirling inversion -/

section OperatorAndStirlingInversion

private lemma sum_choose_sub_mul_choose_add (a d r : ℕ) :
    ∑ s ∈ Finset.range (d + 1), (a + d - s).choose a * (r + s).choose r =
      (a + d + r + 1).choose d := by
  induction a generalizing d with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, one_mul]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have heq : r + (d + 1) = d + r + 1 := by omega
      have hsym : (r + (d + 1)).choose r = (d + r + 1).choose (d + 1) := by
        rw [heq]
        exact Nat.choose_symm_of_eq_add (by omega : d + r + 1 = r + (d + 1))
      have hch : (d + 1 + r + 1).choose (d + 1) =
          (d + r + 1).choose d + (d + r + 1).choose (d + 1) := by
        rw [show d + 1 + r + 1 = (d + r + 1) + 1 by omega]
        exact Nat.choose_succ_succ (d + r + 1) d
      rw [hsym, hch]
  | succ a iha =>
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.choose_self, one_mul]
      have hsplit :
          ∑ s ∈ Finset.range (d + 1), ((a + 1) + (d + 1) - s).choose (a + 1) * (r + s).choose r =
            (∑ s ∈ Finset.range (d + 1), (a + (d + 1) - s).choose a * (r + s).choose r) +
              ∑ s ∈ Finset.range (d + 1), ((a + 1) + d - s).choose (a + 1) * (r + s).choose r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hsub : (a + 1) + (d + 1) - s = ((a + (d + 1) - s)) + 1 := by omega
        have hsub' : a + (d + 1) - s = (a + 1) + d - s := by omega
        rw [hsub, Nat.choose_succ_succ, hsub']
        ring
      have hfull :
          (∑ s ∈ Finset.range (d + 1), (a + (d + 1) - s).choose a * (r + s).choose r) +
              (r + (d + 1)).choose r =
            ∑ s ∈ Finset.range (d + 1 + 1), (a + (d + 1) - s).choose a * (r + s).choose r := by
        rw [Finset.sum_range_succ _ (d + 1), Nat.add_sub_cancel, Nat.choose_self, one_mul]
      rw [hsplit, add_right_comm, hfull, iha (d + 1), ihd]
      have hch : (a + 1 + (d + 1) + r + 1).choose (d + 1) =
          (a + 1 + d + r + 1).choose d + (a + 1 + d + r + 1).choose (d + 1) := by
        rw [show a + 1 + (d + 1) + r + 1 = (a + 1 + d + r + 1) + 1 by omega]
        exact Nat.choose_succ_succ (a + 1 + d + r + 1) d
      have h1 : a + (d + 1) + r + 1 = a + 1 + d + r + 1 := by omega
      rw [h1, hch, Nat.add_comm]

/-- Degenerate Eulerian numbers in terms of degenerate Stirling numbers of the second kind
(Theorem 2.11): over any commutative ring $R$, for all $1 \le k \le n$ and $\lambda \in R$,
$A_\lambda(n, k - 1) =
(-1)^k \sum_{j = 0}^k (-1)^j \binom{n - j}{n - k} j!\, \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda$. -/
theorem degenerateEulerian_pred_eq_sum_degenerateStirlingSecond
    {R : Type*} [CommRing R] (lam : R) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    degenerateEulerian lam n (k - 1) =
      (-1 : R) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * ((n - j).choose (n - k) : R) *
            ((j.factorial : R) * degenerateStirlingSecond lam n j) := by
  have hswap :
      ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * ((n - j).choose (n - k) : R) *
            ((j.factorial : R) * degenerateStirlingSecond lam n j) =
        ∑ r ∈ Finset.range (k + 1),
          (-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
            (∑ j ∈ Finset.Icc r k, ((n - j).choose (n - k) : R) * (j.choose r : R)) := by
    have hexp :
        ∑ j ∈ Finset.range (k + 1),
            (-1 : R) ^ j * ((n - j).choose (n - k) : R) *
              ((j.factorial : R) * degenerateStirlingSecond lam n j) =
          ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k + 1),
            if r ≤ j then
              (-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
                (((n - j).choose (n - k) : R) * (j.choose r : R))
            else (0 : R) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [factorial_mul_degenerateStirlingSecond_eq_sum]
      simp only [Finset.mul_sum]
      have hsub :
          ∑ r ∈ Finset.range (j + 1),
              (if r ≤ j then
                (-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
                  (((n - j).choose (n - k) : R) * (j.choose r : R))
              else (0 : R)) =
            ∑ r ∈ Finset.range (k + 1),
              if r ≤ j then
                (-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
                  (((n - j).choose (n - k) : R) * (j.choose r : R))
              else (0 : R) := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjk)) fun r _ hrj ↦ ?_
        have hjr : j < r := by simp only [Finset.mem_range, not_lt] at hrj; omega
        split_ifs with h
        · exact absurd h (not_le.mpr hjr)
        · rfl
      rw [← hsub]
      apply Finset.sum_congr rfl
      intro r hr
      have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [ite_eq_left hrj]
      have hsign : (-1 : R) ^ j * (-1 : R) ^ (j - r) = (-1 : R) ^ r := by
        have hj_eq : j = r + (j - r) := (Nat.add_sub_cancel' hrj).symm
        have hjr2 : (-1 : R) ^ (j - r) * (-1 : R) ^ (j - r) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        conv_lhs => rw [hj_eq, pow_add, mul_assoc, Nat.add_sub_cancel_left, hjr2, mul_one]
      calc
        (-1 : R) ^ j * ((n - j).choose (n - k) : R) *
            ((j.choose r : R) * (-1 : R) ^ (j - r) * degenerateDescFactorial lam (r : R) n)
          = ((-1 : R) ^ j * (-1 : R) ^ (j - r)) * degenerateDescFactorial lam (r : R) n *
              (((n - j).choose (n - k) : R) * (j.choose r : R)) := by ring
        _ = (-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
              (((n - j).choose (n - k) : R) * (j.choose r : R)) := by rw [hsign]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (k + 1)).filter (fun j ↦ r ≤ j) = Finset.Icc r k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
  have hvand : ∀ r ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.Icc r k, ((n - j).choose (n - k) : R) * (j.choose r : R)) =
        ((n + 1).choose (k - r) : R) := fun r hr ↦ by
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hnat : ∑ j ∈ Finset.Icc r k, (n - j).choose (n - k) * j.choose r =
        (n + 1).choose (k - r) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Order.succ_eq_add_one]
      have hterm :
          (fun s : ℕ ↦ (n - (r + s)).choose (n - k) * (r + s).choose r) =
            fun s : ℕ ↦ ((n - k) + (k - r) - s).choose (n - k) * (r + s).choose r := by
        ext s; congr 2; omega
      rw [show k + 1 - r = (k - r) + 1 by omega, hterm, sum_choose_sub_mul_choose_add]
      congr 1; omega
    simpa [map_sum] using congrArg (Nat.cast (R := R)) hnat
  rw [hswap]
  have hsum :
      (-1 : R) ^ k *
          ∑ r ∈ Finset.range (k + 1),
            (-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
              (∑ j ∈ Finset.Icc r k, ((n - j).choose (n - k) : R) * (j.choose r : R)) =
        ∑ r ∈ Finset.range (k + 1),
          ((n + 1).choose (k - r) : R) * (-1 : R) ^ (k - r) *
            degenerateDescFactorial lam (r : R) n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [hvand r hr]
    have hsign : (-1 : R) ^ k * (-1 : R) ^ r = (-1 : R) ^ (k - r) := by
      have hk_eq : k = (k - r) + r := (Nat.sub_add_cancel hrk).symm
      have hr2 : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      conv_lhs => rw [hk_eq, pow_add, mul_assoc, hr2, mul_one]
    calc
      (-1 : R) ^ k * ((-1 : R) ^ r * degenerateDescFactorial lam (r : R) n *
          ((n + 1).choose (k - r) : R))
        = ((n + 1).choose (k - r) : R) * ((-1 : R) ^ k * (-1 : R) ^ r) *
            degenerateDescFactorial lam (r : R) n := by ring
      _ = ((n + 1).choose (k - r) : R) * (-1 : R) ^ (k - r) *
            degenerateDescFactorial lam (r : R) n := by rw [hsign]
  have hrefl := Finset.sum_range_reflect (fun r ↦
    ((n + 1).choose (k - r) : R) * (-1 : R) ^ (k - r) * degenerateDescFactorial lam (r : R) n)
    (k + 1)
  rw [hsum, ← hrefl, Finset.sum_range_succ]
  have hlast0 : k + 1 - 1 - k = 0 := by omega
  have hlastk : k - 0 = k := Nat.sub_zero k
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hlast0, hlastk, hm, Nat.cast_zero, degenerateDescFactorial_zero_arg_succ lam m,
    mul_zero, add_zero, ← hm, degenerateEulerian_eq_sum_choose]
  have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk1
  rw [hkm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
  have hidx : k - (k + 1 - 1 - i) = i := by omega
  have hidx2 : k + 1 - 1 - i = k - 1 - i + 1 := by omega
  rw [hidx, hidx2]

/-- Integer-indexed form of Theorem 2.11 over any commutative ring $R$: for all $1 \le n$ and
$0 \le k \le n$,
$A_\lambda(n, k - 1) =
(-1)^k \sum_{j = 0}^k (-1)^j \binom{n - j}{n - k} j!\, \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda$. -/
theorem degenerateEulerianInt_sub_one_eq_sum_degenerateStirlingSecond
    {R : Type*} [CommRing R] (lam : R) {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    degenerateEulerianInt lam n ((k : ℤ) - 1) =
      (-1 : R) ^ k *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * ((n - j).choose (n - k) : R) *
            ((j.factorial : R) * degenerateStirlingSecond lam n j) := by
  cases k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.cast_zero, zero_sub, degenerateEulerianInt_neg_one, Finset.sum_range_one]
    simp
  | succ r =>
    have hint : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rw [hint, degenerateEulerianInt_natCast]
    exact degenerateEulerian_pred_eq_sum_degenerateStirlingSecond lam (Nat.succ_pos r) hkn

/-- Polynomial Stirling-of-the-second-kind expansion (Eq. `\eqref{48}`): over any commutative ring
$R$ and for every $n \ge 1$,
$X \cdot A_{n, \lambda}(X) = \sum_{j = 0}^n j!\, \genfrac{\{}{\}}{0pt}{}{n}{j}_\lambda
X^j (1 - X)^{n - j}$. -/
theorem X_mul_degenerateEulerianPoly_eq_sum_degenerateStirlingSecond
    {R : Type*} [CommRing R] (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X * degenerateEulerianPoly R lam n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((j.factorial : R) * degenerateStirlingSecond lam n j) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
  ext k
  by_cases hkn : k ≤ n
  · cases k with
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Polynomial.coeff_X_mul_zero, Polynomial.finsetSum_coeff, Finset.sum_range_succ']
      simp
    | succ r =>
      rw [Polynomial.coeff_X_mul, coeff_degenerateEulerianPoly]
      have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
      have hpred := degenerateEulerian_pred_eq_sum_degenerateStirlingSecond lam hr1 hkn
      rw [Nat.add_sub_cancel] at hpred
      rw [hpred, Polynomial.finsetSum_coeff,
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j _ hjr ↦ by
          have hjgt : r + 1 < j := by simp only [Finset.mem_range, not_lt] at hjr; omega
          rw [mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          simp [not_le.mpr hjgt],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_left hjr]
      have hbin : ((1 - Polynomial.X : R[X]) ^ (n - j)).coeff (r + 1 - j) =
          ((n - j).choose (r + 1 - j) : R) * (-1 : R) ^ (r + 1 - j) := by
        have hcoe : ((1 - Polynomial.X : R[X]) ^ (n - j)).coeff (r + 1 - j) =
            PowerSeries.coeff (r + 1 - j) ((1 - PowerSeries.X : R⟦X⟧) ^ (n - j)) := by
          rw [← Polynomial.coeff_coe]; simp
        rw [hcoe]
        have hpow : (1 - PowerSeries.X : R⟦X⟧) ^ (n - j) =
            ∑ m ∈ Finset.range (n - j + 1),
              PowerSeries.C (((n - j).choose m : R) * (-1 : R) ^ m) * PowerSeries.X ^ m := by
          rw [sub_eq_add_neg, add_comm, add_pow]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← map_natCast PowerSeries.C,
            ← map_one PowerSeries.C, ← map_neg PowerSeries.C, ← map_pow PowerSeries.C,
            map_mul PowerSeries.C]
          ring
        rw [hpow, map_sum]
        simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
      rw [hbin, Nat.choose_symm_of_eq_add (by omega : n - j = (r + 1 - j) + (n - (r + 1)))]
      have hsign : (-1 : R) ^ (r + 1) * (-1 : R) ^ j = (-1 : R) ^ (r + 1 - j) := by
        have h1 : r + 1 = (r + 1 - j) + j := (Nat.sub_add_cancel hjr).symm
        have h2 : (-1 : R) ^ j * (-1 : R) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        conv_lhs => rw [h1, pow_add, mul_assoc, h2, mul_one]
      calc
        (-1 : R) ^ (r + 1) * ((-1 : R) ^ j * ((n - j).choose (n - (r + 1)) : R) *
            ((j.factorial : R) * degenerateStirlingSecond lam n j))
          = (j.factorial : R) * degenerateStirlingSecond lam n j *
              (((n - j).choose (n - (r + 1)) : R) * ((-1 : R) ^ (r + 1) * (-1 : R) ^ j)) := by
            ring
        _ = (j.factorial : R) * degenerateStirlingSecond lam n j *
              (((n - j).choose (n - (r + 1)) : R) * (-1 : R) ^ (r + 1 - j)) := by rw [hsign]
  · have hnk : n < k := not_le.mp hkn
    have hdegL : (Polynomial.X * degenerateEulerianPoly R lam n).natDegree ≤ n := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hx1 : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      have hp := natDegree_degenerateEulerianPoly_le_pred lam hn
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegL.trans_lt hnk),
      Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdegR : (Polynomial.C ((j.factorial : R) * degenerateStirlingSecond lam n j) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).natDegree ≤ n := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (Polynomial.C ((j.factorial : R) * degenerateStirlingSecond lam n j) *
          Polynomial.X ^ j).natDegree ≤ j := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left j Polynomial.natDegree_X_le).trans (by omega))
      have h2 : ((1 - Polynomial.X : R[X]) ^ (n - j)).natDegree ≤ n - j := by
        refine Polynomial.natDegree_pow_le.trans ?_
        have hsub : (1 - Polynomial.X : R[X]).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_sub_le 1 Polynomial.X).trans ?_
          rw [Polynomial.natDegree_one, max_eq_right (Nat.zero_le _)]
          exact Polynomial.natDegree_X_le
        exact (Nat.mul_le_mul_left (n - j) hsub).trans (by omega)
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdegR.trans_lt hnk)

/-- Double-sum normal ordering of the real degenerate Euler operator on $(1 - y)^{-1}$
(Eq. `\eqref{44}`): for all $n \in \mathbb{N}$, $\lambda \in \mathbb{R}$, and $x \neq 1$,
$\bigl(\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} \frac{1}{1 - x}\bigr) =
\sum_{j = 0}^n (-1)^j \sum_{k = 0}^j (-1)^k \binom{j}{k} (k)_{n, \lambda}
\frac{x^j}{(1 - x)^{j + 1}}$. -/
theorem iteratedDegEulerDeriv_inv_one_sub_eq_double_sum (lam : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    Real.iteratedDegEulerDeriv lam n (fun y : ℝ ↦ (1 - y)⁻¹) x =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j *
        (∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ k * (j.choose k : ℝ) * degenerateDescFactorial lam (k : ℝ) n) *
        (x ^ j / (1 - x) ^ (j + 1)) := by
  rw [Real.iteratedDegEulerDeriv_inv_one_sub lam n hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degenerateStirlingSecond_eq_div_factorial_field lam n j]
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj0]

/-- Degenerate Euler differential operator series identity (Eqs. `\eqref{20}` and `\eqref{45}`):
for $|x| < 1$, $x \neq 0$, $\lambda \in \mathbb{R}$, and $n \ge 1$,
$\sum_{j = 0}^\infty (j + 1)_{n, \lambda} x^j =
\frac{1}{x} \bigl(\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} \frac{1}{1 - x}\bigr)$. -/
theorem tsum_degenerateDescFactorial_eq_inv_mul_deriv (lam : ℝ) {x : ℝ} (hx : |x| < 1)
    (hx0 : x ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (∑' j : ℕ, degenerateDescFactorial lam ((j : ℝ) + 1) n * x ^ j) =
      x⁻¹ * Real.iteratedDegEulerDeriv lam n (fun y : ℝ ↦ (1 - y)⁻¹) x := by
  have hx1 : x ≠ 1 := by
    intro h1; rw [h1, abs_one] at hx; linarith
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have heval := congrArg (Polynomial.eval x)
    (X_mul_degenerateEulerianPoly_eq_sum_degenerateStirlingSecond (R := ℝ) lam hn)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one] at heval
  have hderiv :
      Real.iteratedDegEulerDeriv lam n (fun y : ℝ ↦ (1 - y)⁻¹) x =
        x * (degenerateEulerianPoly ℝ lam n).eval x / (1 - x) ^ (n + 1) := by
    rw [Real.iteratedDegEulerDeriv_inv_one_sub lam n hx1, heval, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : (1 - x) ^ (n + 1) = (1 - x) ^ (j + 1) * (1 - x) ^ (n - j) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp]
    field_simp [h1x]
  rw [tsum_degenerateDescFactorial_succ_mul_pow lam hx n, hderiv]
  field_simp [hx0, h1x]

/-- Classical Euler differential operator series identity (Eq. `\eqref{2}`, $\lambda = 0$):
for $|x| < 1$, $x \neq 0$, and $n \ge 1$,
$\sum_{j = 0}^\infty (j + 1)^n x^j =
\frac{1}{x} \bigl(\bigl(x \frac{d}{dx}\bigr)_{n, 0} \frac{1}{1 - x}\bigr)$. -/
theorem tsum_succ_pow_eq_inv_mul_deriv {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    (∑' j : ℕ, ((j : ℝ) + 1) ^ n * x ^ j) =
      x⁻¹ * Real.iteratedDegEulerDeriv 0 n (fun y : ℝ ↦ (1 - y)⁻¹) x := by
  simpa using tsum_degenerateDescFactorial_eq_inv_mul_deriv 0 hx hx0 hn

/-- Shifted degenerate Eulerian series identity (Eq. `\eqref{46}`): for $|x| < 1$,
$\lambda \in \mathbb{R}$, and $n \ge 1$,
$\sum_{k = 1}^\infty (k)_{n, \lambda} x^k =
\frac{1}{(1 - x)^{n + 1}} \sum_{k = 1}^n A_\lambda(n, k - 1) x^k$. -/
theorem tsum_pos_pow_degenerateDescFactorial_eq_sum_degenerateEulerian (lam : ℝ) {x : ℝ}
    (hx : |x| < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑' j : ℕ, degenerateDescFactorial lam ((j + 1 : ℕ) : ℝ) n * x ^ (j + 1)) =
      (∑ k ∈ Finset.Icc 1 n, degenerateEulerian lam n (k - 1) * x ^ k) / (1 - x) ^ (n + 1) := by
  have hser := (hasSum_degenerateDescFactorial_succ_mul_pow lam hx n).mul_left x
  rw [← mul_div_assoc] at hser
  have hterm : (fun j : ℕ ↦ x * (degenerateDescFactorial lam ((j : ℝ) + 1) n * x ^ j)) =
      fun j : ℕ ↦ degenerateDescFactorial lam ((j + 1 : ℕ) : ℝ) n * x ^ (j + 1) := by
    ext j; rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  rw [hterm] at hser
  rw [hser.tsum_eq, eval_degenerateEulerianPoly_eq_sum, Finset.mul_sum]
  congr 1
  have hshift :
      ∑ k ∈ Finset.range n, x * (degenerateEulerian lam n k * x ^ k) =
        ∑ k ∈ Finset.Icc 1 n, degenerateEulerian lam n (k - 1) * x ^ k := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel_left, add_comm 1 k, pow_succ']
    ring
  rw [Finset.sum_range_succ, degenerateEulerian_self_of_pos lam hn, zero_mul, mul_zero, add_zero]
  exact hshift

end OperatorAndStirlingInversion

/-! ### Concrete non-vacuity and parameter-separation witness -/

/-- Non-vacuity and parameter-separation witness on `ℚ` and `ℝ`: verifies Theorems 2.6–2.11 at
non-classical parameter $\lambda = 2$, confirming strict separation from classical $\lambda = 0$
values and guarding against vacuous hypotheses. -/
theorem exists_worpitzky_and_stirling_witness :
    degenerateEulerian (2 : ℚ) 2 1 = 3 ∧
      (∑ k ∈ Finset.range 3, Ring.choose ((5 : ℚ) + (k : ℚ)) 2 *
        degenerateEulerian (-(2 : ℚ)) 2 k) = degenerateDescFactorial (2 : ℚ) 5 2 ∧
      degenerateStirlingSecond (2 : ℚ) 3 2 = -3 ∧
      (∑ k ∈ Finset.Icc (1 : ℕ) 3, degenerateDescFactorial (2 : ℚ) (k : ℚ) 2) = 2 ∧
      (∑ j ∈ Finset.range 3,
        degenerateEulerian (-(2 : ℚ)) 2 j * ((3 + j + 1).choose 3 : ℚ)) =
        (Bernoulli.degenerateBernoulli (2 : ℚ) 4 3 -
          Bernoulli.degenerateBernoulliNum (2 : ℚ) 3) / 3 ∧
      degenerateEulerian (2 : ℚ) 3 1 = -12 ∧
      degenerateEulerian (2 : ℚ) 3 1 ≠ degenerateEulerian (0 : ℚ) 3 1 := by
  have hd20 : degenerateEulerian (2 : ℚ) 2 0 = -1 := by
    rw [degenerateEulerian_zero_right, degenerateDescFactorial_two]; norm_num
  have hd21 : degenerateEulerian (2 : ℚ) 2 1 = 3 := by
    have hrec := degenerateEulerian_rec (2 : ℚ) (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
    have h10 : ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) := rfl
    rw [h10, degenerateEulerianInt_natCast, degenerateEulerian_zero_right,
      degenerateEulerian_self_of_pos (2 : ℚ) (by omega), degenerateDescFactorial_one] at hrec
    norm_num at hrec
    linarith
  have hw := sum_choose_add_mul_degenerateEulerian (2 : ℚ) (5 : ℚ) 2
  have hs32 : degenerateStirlingSecond (2 : ℚ) 3 2 = -3 := by
    rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_two_one,
      degenerateStirlingSecond_self]
    norm_num
  have hs31 : degenerateStirlingSecond (2 : ℚ) 3 1 = 3 := by
    rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_succ_zero,
      degenerateStirlingSecond_two_one]
    norm_num
  have hpow : (∑ k ∈ Finset.Icc (1 : ℕ) 3, degenerateDescFactorial (2 : ℚ) (k : ℚ) 2) = 2 := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton]
    norm_num [degenerateDescFactorial_two]
  have hb := sum_degenerateEulerian_mul_choose_eq_div_sub_degenerateBernoulli_field
    (2 : ℚ) 3 (by omega : 1 ≤ 2)
  norm_num at hb
  have hd31 : degenerateEulerian (2 : ℚ) 3 1 = -12 := by
    rw [show (1 : ℕ) = 2 - 1 by rfl,
      degenerateEulerian_pred_eq_sum_degenerateStirlingSecond (2 : ℚ) (by omega) (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [degenerateStirlingSecond_succ_zero, hs31, hs32]
    norm_num
  have hd01 : degenerateEulerian (0 : ℚ) 3 1 = 4 := by
    rw [degenerateEulerian_zero_left]; decide
  exact ⟨hd21, hw, hs32, hpow, hb, hd31, by linarith⟩

end Papers.arxiv_2412_03119
