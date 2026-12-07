module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.QStirlingSecond
public import Papers.arxiv_2401_08365.ShiftedFinv
public import Papers.arxiv_2401_08365.SymmetricPolyIdentities

/-!
# Type B $q$-Stirling Orthogonality and Power-Sum Identities

This module formalizes Section 6 of Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues
of Stirling numbers of type $B$* (`arXiv:2401.08365v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08365.oddQInt`: the odd $q$-integer evaluation tuple
  $([1]_q, [3]_q, \dots, [2n - 1]_q)$, with `oddQInt_apply`, `oddQInt_def`, `init_oddQInt`,
  `oddQInt_last`, and `oddQInt_one`.
- `Papers.arxiv_2401_08365.qShiftedStirlingFirstB_self`: diagonal value $ss_q^B(n, n) = 1$.
- `Papers.arxiv_2401_08365.eval_esymm_oddQInt_eq`,
  `Papers.arxiv_2401_08365.eval_esymm_oddQInt_eq_ite`,
  `Papers.arxiv_2401_08365.eval_esymm_oddNat_eq`,
  `Papers.arxiv_2401_08365.eval_esymm_oddNat_eq_typeBStirlingFirst`: specialization of $e_k$
  at `oddQInt q n` to $ss_q^B(n, n - k)$ and at $q = 1$ to Sagan--Swanson's odd-integer identity.
- `Papers.arxiv_2401_08365.eval_hsymm_oddQInt_eq_succ`,
  `Papers.arxiv_2401_08365.eval_hsymm_oddQInt_eq`,
  `Papers.arxiv_2401_08365.eval_hsymm_oddNat_eq`,
  `Papers.arxiv_2401_08365.eval_hsymm_oddNat_eq_typeBStirlingSecond`: repaired specialization of
  $h_k$ at `oddQInt q n` to $S_q^B(n - 1 + k, n - 1)$ for $n \ge 1$ and its $q = 1$ reduction.
- `Papers.arxiv_2401_08365.literal_specialization_in_h_false_at_one_one`,
  `Papers.arxiv_2401_08365.literal_specialization_in_h_false_poly`: counterexamples refuting
  the literal index $S_q^B(n + k, n)$ in Lemma `\ref{specialization in h}`.
- `Papers.arxiv_2401_08365.eval_psum_oddQInt_eq`,
  `Papers.arxiv_2401_08365.qr_orthogonality_part1`,
  `Papers.arxiv_2401_08365.qr_orthogonality_part1_min`,
  `Papers.arxiv_2401_08365.qr_orthogonality_part2`,
  `Papers.arxiv_2401_08365.qr_orthogonality_part2_min`,
  `Papers.arxiv_2401_08365.orthogonality_part1_one`,
  `Papers.arxiv_2401_08365.orthogonality_part2_one`: repaired $q$-Stirling orthogonality and
  odd $q$-integer power-sum identities (plus $q = 1$ specializations).
- `Papers.arxiv_2401_08365.literal_orthogonality_part1_false_at_one_one`,
  `Papers.arxiv_2401_08365.literal_orthogonality_part2_false_at_two_two`,
  `Papers.arxiv_2401_08365.literal_orthogonality_part2_truncation_false_at_one_two`:
  counterexamples to the unshifted and untruncated forms of Theorem `\ref{orthogonality}`.

## Source correspondence

- `main.tex`, lines 1281–1405 (Section 6: Theorem
  `\ref{orthogonality}`, Lemmas `\ref{specialization in e}` and `\ref{specialization in h}`,
  Remark on Sagan--Swanson Theorem 2.1(a)--(b), and proof of Theorem `\ref{orthogonality}`). The
  `\begin{comment}` block at lines 1407–1419 is outside the compiled text and excluded.

## Formalization Notes

- Lemma `\ref{specialization in h}` (`main.tex`, lines 1357–1396)
  states $h_k([1]_q, [3]_q, \dots, [2n-1]_q) = S_q^B(n + k, n)$, whereas the recurrence yields
  $S_q^B(n - 1 + k, n - 1)$ for $n \ge 1$. Refuted literally at $(n, k) = (1, 1)$ over
  $\mathbb{N}$ (`literal_specialization_in_h_false_at_one_one`, $1 \neq 4$) and over
  $\mathbb{Z}[X]$ (`literal_specialization_in_h_false_poly`, $1 \neq 2 + X + X^2$); repaired in
  `eval_hsymm_oddQInt_eq_succ` and `eval_hsymm_oddQInt_eq`.
- Theorem `\ref{orthogonality}` (`main.tex`, lines 1283–1296)
  inherits the shift from $S_q^B(n + m - j, n)$ to $S_q^B(n - 1 + m - j, n - 1)$ and also
  requires the guard $j \le n$ (equivalently truncating sums at $\min(m, n)$) on
  $ss_q^B(n, n - j)$, because under $\mathbb{N}$ subtraction $n - j = 0$ when $j > n$ gives the
  nonzero value $ss_q^B(n, 0)$ instead of $e_j([1]_q, \dots, [2n-1]_q) = 0$. Refuted literally in
  `literal_orthogonality_part1_false_at_one_one` ($3 \neq 0$),
  `literal_orthogonality_part2_false_at_two_two` ($10 \neq 30$), and
  `literal_orthogonality_part2_truncation_false_at_one_two` ($1 \neq -1$); repaired in
  `qr_orthogonality_part1`, `qr_orthogonality_part1_min`, `qr_orthogonality_part2`, and
  `qr_orthogonality_part2_min`.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset Polynomial

/-! ### Odd $q$-integer evaluation tuple and diagonal value $ss_q^B(n, n)$ -/

/-- The odd $q$-integer evaluation tuple $([1]_q, [3]_q, \dots, [2n - 1]_q)$ indexed by
`Fin n`. -/
def oddQInt {A : Type*} [Semiring A] (q : A) (n : ℕ) : Fin n → A :=
  fun i ↦ QAnalogue.qInt q (2 * i.1 + 1)

/-- Pointwise evaluation of `oddQInt`. -/
@[simp]
theorem oddQInt_apply {A : Type*} [Semiring A] (q : A) {n : ℕ} (i : Fin n) :
    oddQInt q n i = QAnalogue.qInt q (2 * i.1 + 1) := by rfl

/-- Definitional unfolding of `oddQInt`. -/
theorem oddQInt_def {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    oddQInt q n = fun i ↦ QAnalogue.qInt q (2 * i.1 + 1) := by rfl

/-- Dropping the last entry of `oddQInt q (n + 1)` recovers `oddQInt q n`. -/
theorem init_oddQInt {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    Fin.init (oddQInt q (n + 1)) = oddQInt q n := by
  ext i
  rfl

/-- The last entry of `oddQInt q (n + 1)` is `[2n + 1]_q`. -/
theorem oddQInt_last {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    oddQInt q (n + 1) (Fin.last n) = QAnalogue.qInt q (2 * n + 1) := by
  rw [oddQInt_apply]
  rfl

/-- At `q = 1`, `oddQInt (1 : A) n i` evaluates to the odd integer `2 * i + 1`. -/
theorem oddQInt_one {A : Type*} [Semiring A] (n : ℕ) (i : Fin n) :
    oddQInt (1 : A) n i = ((2 * i.1 + 1 : ℕ) : A) := by
  simp

/-- Diagonal evaluation $ss_q^B(n, n) = 1$ over any semiring `A`. -/
@[simp]
theorem qShiftedStirlingFirstB_self {A : Type*} [Semiring A] (q : A) (n : ℕ) :
    qShiftedStirlingFirstB q n n = 1 := by
  induction n with
  | zero => simp [qShiftedStirlingFirstB_zero]
  | succ n ih =>
    rw [qShiftedStirlingFirstB_succ_succ, ih,
      qShiftedStirlingFirstB_eq_zero_of_lt q n.lt_succ_self, mul_zero, add_zero]

/-! ### Specialization of $e_k$ at odd $q$-integers -/

/-- Specialization of the elementary symmetric polynomial $e_k$ at
$([1]_q, [3]_q, \dots, [2n - 1]_q)$ equals $ss_q^B(n, n - k)$ for $k \le n$. -/
theorem eval_esymm_oddQInt_eq {A : Type*} [CommSemiring A] (q : A) {n k : ℕ} (hkn : k ≤ n) :
    MvPolynomial.eval (oddQInt q n) (MvPolynomial.esymm (Fin n) A k) =
      qShiftedStirlingFirstB q n (n - k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    cases k with
    | zero =>
      simp
    | succ k =>
      rw [eval_esymm_fin_succ, init_oddQInt, oddQInt_last]
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hkn) with rfl | hlt
      · have hzero : MvPolynomial.eval (oddQInt q k) (MvPolynomial.esymm (Fin k) A (k + 1)) =
            0 := by
          rw [eval_esymm_eq_multiset_esymm, Multiset.esymm_of_card_lt (by simp)]
        rw [hzero, zero_add, ih le_rfl, Nat.sub_self, Nat.sub_self,
          qShiftedStirlingFirstB_succ_zero_rec]
      · rw [ih hlt, ih hlt.le]
        have h1 : n - k = (n - (k + 1)) + 1 := by omega
        have h2 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [h1, h2, qShiftedStirlingFirstB_succ_succ]

/-- Unbounded specialization of $e_k$ at $([1]_q, [3]_q, \dots, [2n - 1]_q)$ across all
$k \in \mathbb{N}$: equals $ss_q^B(n, n - k)$ for $k \le n$ and $0$ for $n < k$. -/
theorem eval_esymm_oddQInt_eq_ite {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    MvPolynomial.eval (oddQInt q n) (MvPolynomial.esymm (Fin n) A k) =
      if k ≤ n then qShiftedStirlingFirstB q n (n - k) else 0 := by
  split_ifs with hkn
  · exact eval_esymm_oddQInt_eq q hkn
  · rw [eval_esymm_eq_multiset_esymm, Multiset.esymm_of_card_lt (by simp; omega)]

/-- Specialization at $q = 1$: $e_k(1, 3, \dots, 2n - 1) = c_B(n, n - k)$ for $k \le n$,
expressed with `Nat.stirlingFirstB`. -/
theorem eval_esymm_oddNat_eq {A : Type*} [CommSemiring A] {n k : ℕ} (hkn : k ≤ n) :
    MvPolynomial.eval (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A))
        (MvPolynomial.esymm (Fin n) A k) =
      (Nat.stirlingFirstB n (n - k) : A) := by
  have hfun : (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A)) = oddQInt (1 : A) n := by
    ext i
    exact (oddQInt_one n i).symm
  rw [hfun, eval_esymm_oddQInt_eq (1 : A) hkn, qShiftedStirlingFirstB_one_eq_stirlingFirstB]

/-- Specialization at $q = 1$: $e_k(1, 3, \dots, 2n - 1) = s^B(n, n - k)$ for $k \le n$,
expressed with `typeBStirlingFirst`. -/
theorem eval_esymm_oddNat_eq_typeBStirlingFirst {A : Type*} [CommSemiring A] {n k : ℕ}
    (hkn : k ≤ n) :
    MvPolynomial.eval (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A))
        (MvPolynomial.esymm (Fin n) A k) =
      (typeBStirlingFirst n (n - k) : A) := by
  have hfun : (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A)) = oddQInt (1 : A) n := by
    ext i
    exact (oddQInt_one n i).symm
  rw [hfun, eval_esymm_oddQInt_eq (1 : A) hkn, qShiftedStirlingFirstB_one]

/-! ### Specialization of $h_k$ at odd $q$-integers and Case 1 erratum witnesses -/

/-- Repaired specialization of $h_k$ at $([1]_q, [3]_q, \dots, [2n + 1]_q)$:
$h_k([1]_q, [3]_q, \dots, [2n + 1]_q) = S_q^B(n + k, n)$ for all $n, k \in \mathbb{N}$. -/
theorem eval_hsymm_oddQInt_eq_succ {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    MvPolynomial.eval (oddQInt q (n + 1)) (MvPolynomial.hsymm (Fin (n + 1)) A k) =
      qStirlingSecondB q (n + k) n := by
  induction n generalizing k with
  | zero =>
    have hmap : Finset.univ.val.map (oddQInt q 1) = {(1 : A)} := by
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext i
        simp [Fin.eq_zero i]
      rw [hu, Finset.singleton_val]
      simp [oddQInt_apply, QAnalogue.qInt_one_right]
    rw [MvPolynomial.eval_hsymm_eq_multiset_hsymm, hmap, Multiset.hsymm_singleton, one_pow,
      zero_add, qStirlingSecondB_zero_right]
  | succ n ihn =>
    induction k with
    | zero =>
      simp
    | succ k ihk =>
      rw [eval_hsymm_fin_succ, init_oddQInt, oddQInt_last, ihn (k + 1), ihk]
      have h1 : n + (k + 1) = n + k + 1 := by omega
      have h2 : n + 1 + k = n + k + 1 := by omega
      have h3 : n + 1 + (k + 1) = n + k + 1 + 1 := by omega
      rw [h1, h2, h3]
      exact (qStirlingSecondB_succ_succ q (n + k + 1) n).symm

/-- Repaired specialization of $h_k$ at $([1]_q, [3]_q, \dots, [2n - 1]_q)$ for $1 \le n$:
$h_k([1]_q, [3]_q, \dots, [2n - 1]_q) = S_q^B(n - 1 + k, n - 1)$. -/
theorem eval_hsymm_oddQInt_eq {A : Type*} [CommSemiring A] (q : A) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    MvPolynomial.eval (oddQInt q n) (MvPolynomial.hsymm (Fin n) A k) =
      qStirlingSecondB q (n - 1 + k) (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using eval_hsymm_oddQInt_eq_succ q m k

/-- Specialization at $q = 1$: $h_k(1, 3, \dots, 2n - 1) = S_B(n - 1 + k, n - 1)$ for $1 \le n$,
expressed with `Nat.stirlingSecondB`. -/
theorem eval_hsymm_oddNat_eq {A : Type*} [CommSemiring A] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MvPolynomial.eval (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A))
        (MvPolynomial.hsymm (Fin n) A k) =
      (Nat.stirlingSecondB (n - 1 + k) (n - 1) : A) := by
  have hfun : (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A)) = oddQInt (1 : A) n := by
    ext i
    exact (oddQInt_one n i).symm
  rw [hfun, eval_hsymm_oddQInt_eq (1 : A) hn k, qStirlingSecondB_one,
    typeBStirlingSecond_eq_stirlingSecondB]

/-- Specialization at $q = 1$: $h_k(1, 3, \dots, 2n - 1) = S^B(n - 1 + k, n - 1)$ for $1 \le n$,
expressed with `typeBStirlingSecond`. -/
theorem eval_hsymm_oddNat_eq_typeBStirlingSecond {A : Type*} [CommSemiring A] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    MvPolynomial.eval (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A))
        (MvPolynomial.hsymm (Fin n) A k) =
      (typeBStirlingSecond (n - 1 + k) (n - 1) : A) := by
  have hfun : (fun i : Fin n ↦ ((2 * i.1 + 1 : ℕ) : A)) = oddQInt (1 : A) n := by
    ext i
    exact (oddQInt_one n i).symm
  rw [hfun, eval_hsymm_oddQInt_eq (1 : A) hn k, qStirlingSecondB_one]

/-- Counterexample over $\mathbb{N}$ at $(n, k, q) = (1, 1, 1)$ refuting the literal claim
$h_k([1]_q, \dots, [2n - 1]_q) = S_q^B(n + k, n)$ (`1 ≠ 4`). -/
theorem literal_specialization_in_h_false_at_one_one :
    MvPolynomial.eval (oddQInt (1 : ℕ) 1) (MvPolynomial.hsymm (Fin 1) ℕ 1) ≠
      qStirlingSecondB (1 : ℕ) (1 + 1) 1 := by
  rw [eval_hsymm_oddQInt_eq (1 : ℕ) le_rfl 1, qStirlingSecondB_zero_right,
    qStirlingSecondB_succ_succ, qStirlingSecondB_zero_right, qStirlingSecondB_self,
    QAnalogue.qInt_one_left]
  omega

/-- Counterexample over $\mathbb{Z}[X]$ at $(n, k) = (1, 1)$ refuting the polynomial identity
$h_k([1]_q, \dots, [2n - 1]_q) = S_q^B(n + k, n)$ (`1 ≠ 2 + X + X^2`). -/
theorem literal_specialization_in_h_false_poly :
    MvPolynomial.eval (oddQInt (Polynomial.X : ℤ[X]) 1) (MvPolynomial.hsymm (Fin 1) ℤ[X] 1) ≠
      qStirlingSecondB (Polynomial.X : ℤ[X]) (1 + 1) 1 := by
  rw [eval_hsymm_oddQInt_eq (Polynomial.X : ℤ[X]) le_rfl 1, qStirlingSecondB_zero_right,
    qStirlingSecondB_succ_succ, qStirlingSecondB_zero_right, qStirlingSecondB_self]
  intro h
  have hev := congrArg (Polynomial.eval (1 : ℤ)) h
  simp [QAnalogue.qInt_def] at hev

/-! ### Repaired type B $q$-Stirling orthogonality and odd $q$-integer power sums -/

/-- Evaluation of the power-sum symmetric polynomial $p_m$ at `oddQInt q n` gives
$\sum_{i=0}^{n-1} [2i + 1]_q^m$. -/
theorem eval_psum_oddQInt_eq {A : Type*} [CommSemiring A] (q : A) (n m : ℕ) :
    MvPolynomial.eval (oddQInt q n) (MvPolynomial.psum (Fin n) A m) =
      ∑ i ∈ Finset.range n, (QAnalogue.qInt q (2 * i + 1)) ^ m := by
  rw [MvPolynomial.psum, map_sum]
  simp only [map_pow, MvPolynomial.eval_X, oddQInt_apply]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (QAnalogue.qInt q (2 * i + 1)) ^ m) n

/-- Repaired orthogonality identity over any commutative ring `A` (with explicit $j \le n$ guard):
for $1 \le n$ and $1 \le m$,
$\sum_{j=0}^{m} (-1)^j \mathbf{1}_{j \le n}\, ss_q^B(n, n - j)\, S_q^B(n - 1 + m - j, n - 1)
= 0$. -/
theorem qr_orthogonality_part1 {A : Type*} [CommRing A] (q : A) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : A) ^ j * (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
        qStirlingSecondB q (n - 1 + (m - j)) (n - 1) = 0 := by
  have hconv := sum_range_neg_one_pow_eval_esymm_mul_eval_hsymm_fin n (oddQInt q n) hm
  simp only [eval_esymm_oddQInt_eq_ite, eval_hsymm_oddQInt_eq q hn] at hconv
  exact hconv

/-- Repaired orthogonality identity over any commutative ring `A` (truncated at $\min(m, n)$):
for $1 \le n$ and $1 \le m$,
$\sum_{j=0}^{\min(m, n)} (-1)^j ss_q^B(n, n - j)\, S_q^B(n - 1 + m - j, n - 1) = 0$. -/
theorem qr_orthogonality_part1_min {A : Type*} [CommRing A] (q : A) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (min m n + 1),
      (-1 : A) ^ j * qShiftedStirlingFirstB q n (n - j) *
        qStirlingSecondB q (n - 1 + (m - j)) (n - 1) = 0 := by
  have hsub : Finset.range (min m n + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_left m n))
  have h1 :
      ∑ j ∈ Finset.range (min m n + 1),
          (-1 : A) ^ j * qShiftedStirlingFirstB q n (n - j) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) =
        ∑ j ∈ Finset.range (min m n + 1),
          (-1 : A) ^ j * (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (min_le_right m n)
    simp only [hjn, ↓reduceIte]
  have h2 :
      ∑ j ∈ Finset.range (min m n + 1),
          (-1 : A) ^ j * (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) =
        ∑ j ∈ Finset.range (m + 1),
          (-1 : A) ^ j * (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) := by
    refine Finset.sum_subset hsub fun j hj hm_not ↦ ?_
    have hgt : min m n < j := Nat.lt_of_not_le (fun hle ↦ hm_not (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hle)))
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjn : ¬ j ≤ n := by omega
    simp only [hjn, ↓reduceIte, mul_zero, zero_mul]
  rw [h1, h2, qr_orthogonality_part1 q hn hm]

/-- Repaired odd $q$-integer power-sum identity over any commutative ring `A` (with explicit
$j \le n$ guard): for $1 \le n$ and $1 \le m$,
$\sum_{i=0}^{n-1} [2i + 1]_q^m = \sum_{j=1}^{m} (-1)^{j-1} j\, \mathbf{1}_{j \le n}\,
ss_q^B(n, n - j)\, S_q^B(n - 1 + m - j, n - 1)$. -/
theorem qr_orthogonality_part2 {A : Type*} [CommRing A] (q : A) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range n, (QAnalogue.qInt q (2 * i + 1)) ^ m =
      ∑ j ∈ Finset.Icc 1 m,
        (-1 : A) ^ (j - 1) * (j : A) *
          (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
          qStirlingSecondB q (n - 1 + (m - j)) (n - 1) := by
  have hpsum := eval_psum_eq_sum_Icc_neg_one_pow_mul_eval_esymm_eval_hsymm_fin n (oddQInt q n) hm
  rw [eval_psum_oddQInt_eq] at hpsum
  simp only [eval_esymm_oddQInt_eq_ite, eval_hsymm_oddQInt_eq q hn] at hpsum
  exact hpsum

/-- Repaired odd $q$-integer power-sum identity over any commutative ring `A` (truncated at
$\min(m, n)$): for $1 \le n$ and $1 \le m$,
$\sum_{i=0}^{n-1} [2i + 1]_q^m = \sum_{j=1}^{\min(m, n)} (-1)^{j-1} j\,
ss_q^B(n, n - j)\, S_q^B(n - 1 + m - j, n - 1)$. -/
theorem qr_orthogonality_part2_min {A : Type*} [CommRing A] (q : A) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range n, (QAnalogue.qInt q (2 * i + 1)) ^ m =
      ∑ j ∈ Finset.Icc 1 (min m n),
        (-1 : A) ^ (j - 1) * (j : A) * qShiftedStirlingFirstB q n (n - j) *
          qStirlingSecondB q (n - 1 + (m - j)) (n - 1) := by
  have hsub : Finset.Icc 1 (min m n) ⊆ Finset.Icc 1 m :=
    Finset.Icc_subset_Icc_right (min_le_left m n)
  have h1 :
      ∑ j ∈ Finset.Icc 1 (min m n),
          (-1 : A) ^ (j - 1) * (j : A) * qShiftedStirlingFirstB q n (n - j) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) =
        ∑ j ∈ Finset.Icc 1 (min m n),
          (-1 : A) ^ (j - 1) * (j : A) *
            (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right m n)
    simp only [hjn, ↓reduceIte]
  have h2 :
      ∑ j ∈ Finset.Icc 1 (min m n),
          (-1 : A) ^ (j - 1) * (j : A) *
            (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) =
        ∑ j ∈ Finset.Icc 1 m,
          (-1 : A) ^ (j - 1) * (j : A) *
            (if j ≤ n then qShiftedStirlingFirstB q n (n - j) else 0) *
            qStirlingSecondB q (n - 1 + (m - j)) (n - 1) := by
    refine Finset.sum_subset hsub fun j hj hm_not ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    have hgt : min m n < j := by
      by_contra! hle
      exact hm_not (Finset.mem_Icc.mpr ⟨hj1, hle⟩)
    have hjn : ¬ j ≤ n := by omega
    simp only [hjn, ↓reduceIte, mul_zero, zero_mul]
  rw [qr_orthogonality_part2 q hn hm, h1, h2]

/-- Specialization at $q = 1$ of the repaired type-$B$ Stirling orthogonality identity: for
$1 \le n$ and $1 \le m$,
$\sum_{j=0}^{\min(m, n)} (-1)^j c_B(n, n - j)\, S_B(n - 1 + m - j, n - 1) = 0$. -/
theorem orthogonality_part1_one {A : Type*} [CommRing A] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (min m n + 1),
      (-1 : A) ^ j * (Nat.stirlingFirstB n (n - j) : A) *
        (Nat.stirlingSecondB (n - 1 + (m - j)) (n - 1) : A) = 0 := by
  have h := qr_orthogonality_part1_min (1 : A) hn hm
  simpa only [qShiftedStirlingFirstB_one_eq_stirlingFirstB, qStirlingSecondB_one,
    typeBStirlingSecond_eq_stirlingSecondB] using h

/-- Specialization at $q = 1$ of the repaired odd-integer power-sum identity: for $1 \le n$ and
$1 \le m$,
$\sum_{i=0}^{n-1} (2i + 1)^m = \sum_{j=1}^{\min(m, n)} (-1)^{j-1} j\, c_B(n, n - j)\,
S_B(n - 1 + m - j, n - 1)$. -/
theorem orthogonality_part2_one {A : Type*} [CommRing A] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range n, ((2 * i + 1 : ℕ) : A) ^ m =
      ∑ j ∈ Finset.Icc 1 (min m n),
        (-1 : A) ^ (j - 1) * (j : A) * (Nat.stirlingFirstB n (n - j) : A) *
          (Nat.stirlingSecondB (n - 1 + (m - j)) (n - 1) : A) := by
  have h := qr_orthogonality_part2_min (1 : A) hn hm
  simpa only [QAnalogue.qInt_one_left, qShiftedStirlingFirstB_one_eq_stirlingFirstB,
    qStirlingSecondB_one, typeBStirlingSecond_eq_stirlingSecondB] using h

/-! ### Counterexamples to literal `Theorem \ref{orthogonality}` -/

/-- Counterexample at $(n, m, q) = (1, 1, 1)$ refuting the unshifted literal form of the
first identity in `\ref{orthogonality}` (`4 - 1 = 3 ≠ 0`). -/
theorem literal_orthogonality_part1_false_at_one_one :
    ∑ j ∈ Finset.range 2,
      (-1 : ℤ) ^ j * qShiftedStirlingFirstB (1 : ℤ) 1 (1 - j) *
        qStirlingSecondB (1 : ℤ) (1 + 1 - j) 1 ≠ 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_mul, neg_one_mul,
    qShiftedStirlingFirstB_self, qStirlingSecondB_self]
  rw [qStirlingSecondB_succ_succ, qStirlingSecondB_zero_right, qStirlingSecondB_self,
    QAnalogue.qInt_one_left, qShiftedStirlingFirstB_succ_zero_rec, QAnalogue.qInt_one_left,
    qShiftedStirlingFirstB_zero]
  norm_num

/-- Counterexample at $(n, m, q) = (2, 2, 1)$ (where $m \le n$, isolating the index shift in
$S_q^B$) refuting the unshifted literal form of the second identity in `\ref{orthogonality}`
(`10 ≠ 30`). -/
theorem literal_orthogonality_part2_false_at_two_two :
    ∑ i ∈ Finset.range 2, (QAnalogue.qInt (1 : ℤ) (2 * i + 1)) ^ 2 ≠
      ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (-1 : ℤ) ^ (j - 1) * (j : ℤ) * qShiftedStirlingFirstB (1 : ℤ) 2 (2 - j) *
          qStirlingSecondB (1 : ℤ) (2 + 2 - j) 2 := by
  have hlhs : ∑ i ∈ Finset.range 2, (QAnalogue.qInt (1 : ℤ) (2 * i + 1)) ^ 2 = 10 := by
    simp [Finset.sum_range_succ, QAnalogue.qInt_one_left]
  have hrhs :
      ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (-1 : ℤ) ^ (j - 1) * (j : ℤ) * qShiftedStirlingFirstB (1 : ℤ) 2 (2 - j) *
          qStirlingSecondB (1 : ℤ) (2 + 2 - j) 2 = 30 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
    simp only [qShiftedStirlingFirstB_one_eq_stirlingFirstB, qStirlingSecondB_one,
      typeBStirlingSecond_eq_stirlingSecondB]
    decide
  rw [hlhs, hrhs]
  decide

/-- Counterexample at $(n, m, q) = (1, 2, 1)$ showing that even with the shifted index $n - 1$,
omitting the $j \le n$ truncation guard under $\mathbb{N}$ subtraction fails (`1 ≠ -1`). -/
theorem literal_orthogonality_part2_truncation_false_at_one_two :
    ∑ i ∈ Finset.range 1, (QAnalogue.qInt (1 : ℤ) (2 * i + 1)) ^ 2 ≠
      ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (-1 : ℤ) ^ (j - 1) * (j : ℤ) * qShiftedStirlingFirstB (1 : ℤ) 1 (1 - j) *
          qStirlingSecondB (1 : ℤ) (1 - 1 + (2 - j)) (1 - 1) := by
  have hlhs : ∑ i ∈ Finset.range 1, (QAnalogue.qInt (1 : ℤ) (2 * i + 1)) ^ 2 = 1 := by
    simp [QAnalogue.qInt_one_left]
  have hrhs :
      ∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (-1 : ℤ) ^ (j - 1) * (j : ℤ) * qShiftedStirlingFirstB (1 : ℤ) 1 (1 - j) *
          qStirlingSecondB (1 : ℤ) (1 - 1 + (2 - j)) (1 - 1) = -1 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
    simp only [qShiftedStirlingFirstB_one_eq_stirlingFirstB, qStirlingSecondB_one,
      typeBStirlingSecond_eq_stirlingSecondB]
    decide
  rw [hlhs, hrhs]
  decide

end Papers.arxiv_2401_08365
