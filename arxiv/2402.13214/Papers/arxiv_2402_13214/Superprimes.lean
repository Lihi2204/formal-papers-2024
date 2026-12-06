module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. May, "Application of the
   Inclusion-Exclusion Principle to Prime Number Subsequences", arXiv:2402.13214 (v1),
   https://arxiv.org/abs/2402.13214, DOI: https://doi.org/10.29020/nybg.ejpam.v17i1.4979.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Higher-Order Prime Subsequences $\mathbb{P}'$ and $\mathbb{P}''$

This module formalizes Section 1 and Section 3 of Michael P. May, *Application of the
Inclusion-Exclusion Principle to Prime Number Subsequences* (`arXiv:2402.13214v1`).

## Main declarations

- `Papers.«arxiv-2402.13214».nthPrimeOne`: the 1-indexed $n$-th prime
  $p_n = \mathrm{nth\ Prime}(n-1)$ for $n \ge 1$.
- `Papers.«arxiv-2402.13214».superprimeSeq`, `Papers.«arxiv-2402.13214».superprimeSet`:
  higher-order superprime sequences $p^{(k)}_n$ and sets $\{p^{(k)}\}$ ($k \ge 1$).
- `Papers.«arxiv-2402.13214».primeOrder`: iterative prime-indexing depth of a natural number.
- `Papers.«arxiv-2402.13214».primeSubseq1`, `Papers.«arxiv-2402.13214».primeSubseq2`: the
  complementary prime subsequences $\mathbb{P}'$ (OEIS A333242) and $\mathbb{P}''$ (OEIS A262275).
- `Papers.«arxiv-2402.13214».primeSubseq1_eq_setOf_altSum`,
  `Papers.«arxiv-2402.13214».primeSubseq2_eq_setOf_altSum`: alternating inclusion-exclusion
  characterizations of $\mathbb{P}'$ and $\mathbb{P}''$.
- `Papers.«arxiv-2402.13214».sieveStep`,
  `Papers.«arxiv-2402.13214».range_sievePrime_eq_primeSubseq1`: inductive sieving generation of
  $\mathbb{P}'$ on $\mathbb{N}_{\ge 1}$ and equivalence with the alternating-sum definition.
- `Papers.«arxiv-2402.13214».primeSubseq1_union_primeSubseq2`,
  `Papers.«arxiv-2402.13214».primeSubseq2_eq_image_primeSubseq1`: partition
  $\mathbb{P} = \mathbb{P}' \sqcup \mathbb{P}''$ and prime-subscripting identity
  $\mathbb{P}'' = \{p_k \mid k \in \mathbb{P}'\}$.
- `Papers.«arxiv-2402.13214».primeSubseq1Counting`,
  `Papers.«arxiv-2402.13214».primeSubseq2Counting`: prime counting functions $\pi'(n)$ and
  $\pi''(n)$ up to $n$, with $\pi'(n) + \pi''(n) = \pi(n)$ and $\pi''(n) \le \pi'(n)$.

## Source correspondence

- `EJPAM_4979.tex` (`arXiv:2402.13214v1`):
  - Section 1 (`lines 31–200`), Eq. (1), Eq. (2), Table 1, Table 2, Eq. (3), Eq. (5).
  - Section 3 (`lines 300–315`): counting functions $\pi'(x)$ and $\pi''(x)$.
-/

public section

open Finset Set

namespace Papers.arxiv_2402_13214

/-! ### 1. 1-Indexed Primes and Higher-Order Superprimes -/

/-- The 1-indexed $n$-th prime $p_n = \mathrm{Nat.nth\ Nat.Prime}\ (n - 1)$ for $n \ge 1$
(with $p_0 = 2$ by totalization). -/
@[nolint defsWithUnderscore]
noncomputable def nthPrimeOne (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Definitional unfolding of `nthPrimeOne`. -/
lemma nthPrimeOne_def (n : ℕ) : nthPrimeOne n = Nat.nth Nat.Prime (n - 1) := by
  rfl

/-- `nthPrimeOne n` is always prime. -/
@[simp]
theorem prime_nthPrimeOne (n : ℕ) : (nthPrimeOne n).Prime :=
  Nat.prime_nth_prime (n - 1)

/-- `nthPrimeOne 1 = 2`. -/
@[simp]
theorem nthPrimeOne_one : nthPrimeOne 1 = 2 := by
  simp [nthPrimeOne_def]

/-- Strict monotonicity of `nthPrimeOne` on `{n | 1 ≤ n}`. -/
theorem nthPrimeOne_strictMonoOn : StrictMonoOn nthPrimeOne {n : ℕ | 1 ≤ n} := by
  intro a ha b hb hab
  simp only [mem_ofPred_eq] at ha hb
  rw [nthPrimeOne_def, nthPrimeOne_def]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Every 1-indexed prime satisfies `n < nthPrimeOne n` for `1 ≤ n`. -/
theorem lt_nthPrimeOne {n : ℕ} (hn : 1 ≤ n) : n < nthPrimeOne n :=
  calc n < n - 1 + 2 := by omega
    _ ≤ nthPrimeOne n := Nat.add_two_le_nth_prime (n - 1)

/-- Inverse relation between `nthPrimeOne` and `Nat.primeCounting` for primes `p`. -/
@[simp]
theorem nthPrimeOne_primeCounting {p : ℕ} (hp : p.Prime) :
    nthPrimeOne (Nat.primeCounting p) = p := by
  rw [nthPrimeOne_def, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_succ]
  simp only [hp, ↓reduceIte, Nat.add_sub_cancel]
  exact Nat.nth_count hp

/-- `Nat.primeCounting (nthPrimeOne n) = n` for every `1 ≤ n`. -/
@[simp]
theorem primeCounting_nthPrimeOne {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (nthPrimeOne n) = n := by
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  rw [nthPrimeOne_def, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_succ]
  simp only [hp, ↓reduceIte]
  have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) = n - 1 :=
    Nat.primeCounting'_nth_eq (n - 1)
  omega

/-- `nthPrimeOne 2 = 3`. -/
@[simp]
theorem nthPrimeOne_two : nthPrimeOne 2 = 3 := by
  have h := nthPrimeOne_primeCounting (p := 3) (by decide)
  rwa [show Nat.primeCounting 3 = 2 by decide] at h

/-- `nthPrimeOne 3 = 5`. -/
@[simp]
theorem nthPrimeOne_three : nthPrimeOne 3 = 5 := by
  have h := nthPrimeOne_primeCounting (p := 5) (by decide)
  rwa [show Nat.primeCounting 5 = 3 by decide] at h

/-- `nthPrimeOne 4 = 7`. -/
@[simp]
theorem nthPrimeOne_four : nthPrimeOne 4 = 7 := by
  have h := nthPrimeOne_primeCounting (p := 7) (by decide)
  rwa [show Nat.primeCounting 7 = 4 by decide] at h

/-- `nthPrimeOne 5 = 11`. -/
@[simp]
theorem nthPrimeOne_five : nthPrimeOne 5 = 11 := by
  have h := nthPrimeOne_primeCounting (p := 11) (by decide)
  rwa [show Nat.primeCounting 11 = 5 by decide] at h

/-- `nthPrimeOne (Nat.primeCounting m) ≤ m` whenever `1 ≤ Nat.primeCounting m`. -/
theorem nthPrimeOne_primeCounting_le {m : ℕ} (hm1 : 1 ≤ Nat.primeCounting m) :
    nthPrimeOne (Nat.primeCounting m) ≤ m := by
  by_contra hgt
  push Not at hgt
  set q := nthPrimeOne (Nat.primeCounting m)
  have hq_prime : q.Prime := prime_nthPrimeOne _
  have hsub : Nat.primesLE m ⊂ Nat.primesLE q := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Nat.primesLE_mono hgt.le, fun heq ↦ ?_⟩
    have hq_in : q ∈ Nat.primesLE q := Nat.mem_primesLE.mpr ⟨le_rfl, hq_prime⟩
    rw [← heq, Nat.mem_primesLE] at hq_in
    omega
  have hcard := Finset.card_lt_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
    primeCounting_nthPrimeOne hm1] at hcard
  omega

/-- For `1 ≤ n`, `nthPrimeOne n ≤ m` holds if and only if `n ≤ Nat.primeCounting m`. -/
theorem nthPrimeOne_le_iff_le_primeCounting {n m : ℕ} (hn : 1 ≤ n) :
    nthPrimeOne n ≤ m ↔ n ≤ Nat.primeCounting m := by
  constructor
  · intro hle
    calc n = Nat.primeCounting (nthPrimeOne n) := (primeCounting_nthPrimeOne hn).symm
      _ ≤ Nat.primeCounting m := Nat.monotone_primeCounting hle
  · intro hle
    have hm1 : 1 ≤ Nat.primeCounting m := hn.trans hle
    have h1 : nthPrimeOne n ≤ nthPrimeOne (Nat.primeCounting m) := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (nthPrimeOne_strictMonoOn hn hm1 hlt).le
    exact h1.trans (nthPrimeOne_primeCounting_le hm1)

/-- The $k$-th order superprime sequence $p^{(k)}_n$ ($k \ge 1, n \ge 1$), defined by $k$-fold
iteration of `nthPrimeOne`. -/
@[nolint defsWithUnderscore]
noncomputable def superprimeSeq (k n : ℕ) : ℕ :=
  nthPrimeOne^[k] n

/-- Definitional unfolding of `superprimeSeq`. -/
lemma superprimeSeq_def (k n : ℕ) : superprimeSeq k n = nthPrimeOne^[k] n := by
  rfl

/-- At order `0`, `superprimeSeq 0 n = n`. -/
@[simp]
theorem superprimeSeq_zero (n : ℕ) : superprimeSeq 0 n = n := by
  rfl

/-- At order `1`, `superprimeSeq 1 n = nthPrimeOne n`. -/
theorem superprimeSeq_one (n : ℕ) : superprimeSeq 1 n = nthPrimeOne n :=
  congrFun (Function.iterate_one nthPrimeOne) n

/-- Recurrence `superprimeSeq (k + 1) n = nthPrimeOne (superprimeSeq k n)`. -/
@[simp]
theorem superprimeSeq_succ (k n : ℕ) :
    superprimeSeq (k + 1) n = nthPrimeOne (superprimeSeq k n) :=
  Function.iterate_succ_apply' nthPrimeOne k n

/-- Every `superprimeSeq k n` with `1 ≤ k` is prime. -/
theorem prime_superprimeSeq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : (superprimeSeq k n).Prime := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [superprimeSeq_succ]
  exact prime_nthPrimeOne _

/-- Lower bound `n + k ≤ superprimeSeq k n` for `1 ≤ n`. -/
theorem add_le_superprimeSeq : ∀ (k : ℕ) {n : ℕ}, 1 ≤ n → n + k ≤ superprimeSeq k n
  | 0, n, _ => by simp [superprimeSeq_def]
  | k + 1, n, hn => by
    rw [superprimeSeq_succ]
    have ih := add_le_superprimeSeq k hn
    have hlt := lt_nthPrimeOne (n := superprimeSeq k n) (by omega)
    omega

/-- The set $\{p^{(k)}\}$ of all $k$-th order superprimes ($k \ge 1$). -/
@[nolint defsWithUnderscore]
def superprimeSet (k : ℕ) : Set ℕ :=
  {p : ℕ | ∃ n : ℕ, 1 ≤ n ∧ superprimeSeq k n = p}

/-- Definitional unfolding of `superprimeSet`. -/
lemma superprimeSet_def (k : ℕ) :
    superprimeSet k = {p : ℕ | ∃ n : ℕ, 1 ≤ n ∧ superprimeSeq k n = p} := by
  rfl

/-- Membership characterization for `superprimeSet`. -/
@[simp]
theorem mem_superprimeSet_iff {k p : ℕ} :
    p ∈ superprimeSet k ↔ ∃ n : ℕ, 1 ≤ n ∧ superprimeSeq k n = p := by
  exact Iff.rfl

/-- `superprimeSet 1` is the set of all prime numbers. -/
theorem superprimeSet_one_eq_prime : superprimeSet 1 = {p : ℕ | p.Prime} := by
  ext p
  simp only [mem_superprimeSet_iff, superprimeSeq_one, mem_ofPred_eq]
  refine ⟨?_, fun hp ↦ ⟨Nat.primeCounting p, ?_, nthPrimeOne_primeCounting hp⟩⟩
  · rintro ⟨n, _, rfl⟩
    exact prime_nthPrimeOne n
  · rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
    simp only [hp, ↓reduceIte]
    omega

/-- `superprimeSet (k + 1) = nthPrimeOne '' superprimeSet k`. -/
theorem superprimeSet_succ (k : ℕ) :
    superprimeSet (k + 1) = nthPrimeOne '' superprimeSet k := by
  ext p
  simp only [mem_superprimeSet_iff, superprimeSeq_succ, mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨superprimeSeq k n, ⟨n, hn, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, rfl⟩

/-- `superprimeSet (k + 1) ⊆ superprimeSet k`. -/
theorem superprimeSet_succ_subset (k : ℕ) :
    superprimeSet (k + 1) ⊆ superprimeSet k := by
  intro p ⟨n, hn, hnp⟩
  refine ⟨nthPrimeOne n, hn.trans (lt_nthPrimeOne hn).le, ?_⟩
  rw [superprimeSeq_def, ← Function.iterate_succ_apply nthPrimeOne k n, ← superprimeSeq_def]
  exact hnp

/-- Monotonicity: `superprimeSet k₂ ⊆ superprimeSet k₁` whenever `k₁ ≤ k₂`. -/
theorem superprimeSet_antitone {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    superprimeSet k₂ ⊆ superprimeSet k₁ := by
  induction hk with
  | refl => exact Subset.rfl
  | @step m _ ih => exact (superprimeSet_succ_subset m).trans ih

/-- Every element of `superprimeSet k` satisfies `k + 1 ≤ p`. -/
theorem add_one_le_of_mem_superprimeSet {k p : ℕ} (hp : p ∈ superprimeSet k) :
    k + 1 ≤ p := by
  obtain ⟨n, hn, rfl⟩ := hp
  have h := add_le_superprimeSeq k hn
  omega

/-! ### 2. Prime-Indexing Order and Alternating Inclusion-Exclusion -/

/-- The prime-indexing depth `primeOrder m` of `m : ℕ`: `0` if `m` is not prime, and
`primeOrder (Nat.primeCounting m) + 1` if `m` is prime. -/
@[nolint defsWithUnderscore]
noncomputable def primeOrder : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if hm : (m + 1).Prime then
      have : Nat.primeCounting (m + 1) < m + 1 := by
        have hcnt1 : 1 ≤ Nat.primeCounting (m + 1) := by
          rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
          simp only [hm, ↓reduceIte]
          omega
        have hlt := lt_nthPrimeOne hcnt1
        rwa [nthPrimeOne_primeCounting hm] at hlt
      primeOrder (Nat.primeCounting (m + 1)) + 1
    else 0
termination_by m => m

/-- `primeOrder 0 = 0`. -/
@[simp]
theorem primeOrder_zero : primeOrder 0 = 0 := by
  simp [primeOrder]

/-- For a non-prime `m`, `primeOrder m = 0`. -/
theorem primeOrder_eq_zero_of_not_prime {m : ℕ} (hm : ¬ m.Prime) : primeOrder m = 0 := by
  cases m with
  | zero => exact primeOrder_zero
  | succ n => simp [primeOrder, hm]

/-- For a prime `p`, `primeOrder p = primeOrder (Nat.primeCounting p) + 1`. -/
theorem primeOrder_of_prime {p : ℕ} (hp : p.Prime) :
    primeOrder p = primeOrder (Nat.primeCounting p) + 1 := by
  cases p with
  | zero => exact absurd hp Nat.not_prime_zero
  | succ n => simp [primeOrder, hp]

/-- For every `1 ≤ n`, `primeOrder (nthPrimeOne n) = primeOrder n + 1`. -/
@[simp]
theorem primeOrder_nthPrimeOne {n : ℕ} (hn : 1 ≤ n) :
    primeOrder (nthPrimeOne n) = primeOrder n + 1 := by
  rw [primeOrder_of_prime (prime_nthPrimeOne n), primeCounting_nthPrimeOne hn]

/-- `1 ≤ primeOrder m ↔ m.Prime`. -/
theorem one_le_primeOrder_iff {m : ℕ} : 1 ≤ primeOrder m ↔ m.Prime := by
  constructor
  · intro h
    by_contra hm
    rw [primeOrder_eq_zero_of_not_prime hm] at h
    omega
  · intro hm
    rw [primeOrder_of_prime hm]
    omega

/-- `primeOrder m < m` for every `1 ≤ m`. -/
theorem primeOrder_lt_self : ∀ {m : ℕ}, 1 ≤ m → primeOrder m < m
  | 0, hm => by omega
  | n + 1, _ => by
    by_cases hp : (n + 1).Prime
    · rw [primeOrder_of_prime hp]
      have hcnt1 : 1 ≤ Nat.primeCounting (n + 1) := by
        rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
        simp only [hp, ↓reduceIte]
        omega
      have hlt : Nat.primeCounting (n + 1) < n + 1 := by
        have h := lt_nthPrimeOne hcnt1
        rwa [nthPrimeOne_primeCounting hp] at h
      have ih := primeOrder_lt_self hcnt1
      omega
    · rw [primeOrder_eq_zero_of_not_prime hp]
      omega
termination_by m => m

/-- Fundamental characterization: for `1 ≤ k`, `m ∈ superprimeSet k ↔ k ≤ primeOrder m`. -/
theorem mem_superprimeSet_iff_le_primeOrder :
    ∀ {k m : ℕ}, 1 ≤ k → (m ∈ superprimeSet k ↔ k ≤ primeOrder m)
  | 0, _, hk => by omega
  | 1, m, _ => by
    rw [superprimeSet_one_eq_prime, mem_ofPred_eq, one_le_primeOrder_iff]
  | k + 2, m, _ => by
    rw [superprimeSet_succ (k + 1)]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqp : q.Prime := by
        have := superprimeSet_antitone (by omega : 1 ≤ k + 1) hq
        rwa [superprimeSet_one_eq_prime] at this
      rw [primeOrder_nthPrimeOne hqp.one_le]
      have ih := (mem_superprimeSet_iff_le_primeOrder (k := k + 1) (m := q) (by omega)).mp hq
      omega
    · intro hle
      have hm1 : 1 ≤ primeOrder m := by omega
      have hmp : m.Prime := one_le_primeOrder_iff.mp hm1
      rw [primeOrder_of_prime hmp] at hle
      refine ⟨Nat.primeCounting m, ?_, nthPrimeOne_primeCounting hmp⟩
      exact (mem_superprimeSet_iff_le_primeOrder (k := k + 1) (m := Nat.primeCounting m)
        (by omega)).mpr (by omega)

/-- The complementary higher-order prime subsequence $\mathbb{P}'$ (OEIS A333242), consisting of
all integers (equivalently primes) of odd prime-indexing order. -/
@[nolint defsWithUnderscore]
def primeSubseq1 : Set ℕ :=
  {p : ℕ | Odd (primeOrder p)}

/-- Definitional unfolding of `primeSubseq1`. -/
lemma primeSubseq1_def : primeSubseq1 = {p : ℕ | Odd (primeOrder p)} := by
  rfl

/-- Membership characterization for `primeSubseq1`. -/
@[simp]
theorem mem_primeSubseq1_iff {p : ℕ} : p ∈ primeSubseq1 ↔ Odd (primeOrder p) := by
  exact Iff.rfl

/-- The complementary higher-order prime subsequence $\mathbb{P}''$ (OEIS A262275), consisting of
all primes of even prime-indexing order. -/
@[nolint defsWithUnderscore]
def primeSubseq2 : Set ℕ :=
  {p : ℕ | p.Prime ∧ Even (primeOrder p)}

/-- Definitional unfolding of `primeSubseq2`. -/
lemma primeSubseq2_def : primeSubseq2 = {p : ℕ | p.Prime ∧ Even (primeOrder p)} := by
  rfl

/-- Membership characterization for `primeSubseq2`. -/
@[simp]
theorem mem_primeSubseq2_iff {p : ℕ} : p ∈ primeSubseq2 ↔ p.Prime ∧ Even (primeOrder p) := by
  exact Iff.rfl

/-- Every element of `primeSubseq1` is prime. -/
theorem prime_of_mem_primeSubseq1 {p : ℕ} (hp : p ∈ primeSubseq1) : p.Prime := by
  rw [mem_primeSubseq1_iff] at hp
  rw [← one_le_primeOrder_iff]
  obtain ⟨r, hr⟩ := hp
  omega

/-- Every element of `primeSubseq2` is prime. -/
theorem prime_of_mem_primeSubseq2 {p : ℕ} (hp : p ∈ primeSubseq2) : p.Prime :=
  hp.1

/-- Alternating sum helper: `∑ k ∈ Icc 1 d, (-1 : ℤ) ^ (k - 1) = if Odd d then 1 else 0`. -/
private lemma sum_Icc_neg_one_pow (d : ℕ) :
    (∑ k ∈ Finset.Icc 1 d, (-1 : ℤ) ^ (k - 1)) = if Odd d then 1 else 0 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have hnot : ¬ Odd (r + r) := by grind
      have hodd : Odd (r + r + 1) := ⟨r, by omega⟩
      have heven_pow : (-1 : ℤ) ^ (r + r) = 1 :=
        Even.neg_one_pow ⟨r, by omega⟩
      simp [hnot, hodd, heven_pow]
    · subst hr
      have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
      have hnot : ¬ Odd (2 * r + 1 + 1) := by grind
      have hodd_pow : (-1 : ℤ) ^ (2 * r + 1) = -1 :=
        Odd.neg_one_pow hodd
      simp [hodd, hnot, hodd_pow]

/-- Helper evaluating the finite alternating superprime indicator sum for any `m : ℕ`. -/
private lemma altSum_superprimeSet_eq_ite (m : ℕ) [DecidablePred (fun k ↦ m ∈ superprimeSet k)] :
    (∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (if m ∈ superprimeSet k then 1 else 0)) =
      if Odd (primeOrder m) then 1 else 0 := by
  have hrewrite :
      (∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (if m ∈ superprimeSet k then 1 else 0)) =
        ∑ k ∈ Finset.Icc 1 m, if m ∈ superprimeSet k then (-1 : ℤ) ^ (k - 1) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hrewrite, ← Finset.sum_filter]
  have hfilter :
      Finset.filter (fun k ↦ m ∈ superprimeSet k) (Finset.Icc 1 m) =
        Finset.Icc 1 (primeOrder m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hmk⟩
      exact ⟨hk1, (mem_superprimeSet_iff_le_primeOrder hk1).mp hmk⟩
    · rintro ⟨hk1, hkd⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        subst hm0'
        rw [primeOrder_zero] at hkd
        omega
      have hdm : primeOrder m < m := primeOrder_lt_self hm1
      exact ⟨⟨hk1, by omega⟩, (mem_superprimeSet_iff_le_primeOrder hk1).mpr hkd⟩
  rw [hfilter, sum_Icc_neg_one_pow]

/-- Equation (1)–(2) & Table 1: `m ∈ primeSubseq1` if and only if the finite alternating sum of
superprime indicators $\sum_{k=1}^m (-1)^{k-1} \mathbf{1}_{P^{(k)}}(m)$ equals `1`. -/
theorem primeSubseq1_eq_setOf_altSum :
    primeSubseq1 = {m : ℕ |
      (∑ k ∈ Finset.Icc 1 m,
        (-1 : ℤ) ^ (k - 1) * (Classical.propDecidable (m ∈ superprimeSet k)).decide.toNat) =
        1} := by
  ext m
  classical
  simp only [mem_primeSubseq1_iff, mem_ofPred_eq]
  have hconv :
      (∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) *
            ((Classical.propDecidable (m ∈ superprimeSet k)).decide.toNat : ℤ)) =
        ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (if m ∈ superprimeSet k then 1 else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases h : m ∈ superprimeSet k <;> simp [h]
  rw [hconv, altSum_superprimeSet_eq_ite]
  split_ifs with hodd <;> simp [hodd]

/-- Equation (3)–(4): `m ∈ primeSubseq2` if and only if the finite alternating sum
$\sum_{k=2}^{m+1} (-1)^k \mathbf{1}_{P^{(k)}}(m)$ equals `1`. -/
theorem primeSubseq2_eq_setOf_altSum :
    primeSubseq2 = {m : ℕ |
      (∑ k ∈ Finset.Icc 2 (m + 1),
        (-1 : ℤ) ^ k * (Classical.propDecidable (m ∈ superprimeSet k)).decide.toNat) = 1} := by
  ext m
  classical
  simp only [mem_primeSubseq2_iff, mem_ofPred_eq]
  have hconv :
      (∑ k ∈ Finset.Icc 2 (m + 1),
          (-1 : ℤ) ^ k *
            ((Classical.propDecidable (m ∈ superprimeSet k)).decide.toNat : ℤ)) =
        ∑ k ∈ Finset.Icc 2 (m + 1), (-1 : ℤ) ^ k * (if m ∈ superprimeSet k then 1 else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    by_cases h : m ∈ superprimeSet k <;> simp [h]
  rw [hconv]
  by_cases hp : m.Prime
  · have hm1 : 1 ≤ m := hp.one_le
    have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_mem : m ∈ superprimeSet 1 := by
      rw [superprimeSet_one_eq_prime]
      exact hp
    have hm1_not : m ∉ superprimeSet (m + 1) := by
      intro hmem
      have hle := add_one_le_of_mem_superprimeSet hmem
      omega
    have hIcc_succ : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hrel :
        (∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (if m ∈ superprimeSet k then 1 else 0)) +
          (∑ k ∈ Finset.Icc 2 (m + 1),
            (-1 : ℤ) ^ k * (if m ∈ superprimeSet k then 1 else 0)) = 1 := by
      rw [hsplit, Finset.sum_insert (by simp), hIcc_succ, Finset.sum_insert (by simp)]
      simp only [h1_mem, hm1_not, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, mul_zero,
        zero_add]
      have hneg :
          (∑ k ∈ Finset.Icc 2 m, (-1 : ℤ) ^ k * (if m ∈ superprimeSet k then 1 else 0)) =
            -(∑ k ∈ Finset.Icc 2 m,
              (-1 : ℤ) ^ (k - 1) * (if m ∈ superprimeSet k then 1 else 0)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp only [Nat.succ_sub_one, pow_succ]
        ring
      rw [hneg]
      ring
    rw [altSum_superprimeSet_eq_ite] at hrel
    constructor
    · rintro ⟨_, heven⟩
      have hnot_odd : ¬ Odd (primeOrder m) := Nat.not_odd_iff_even.mpr heven
      simp only [hnot_odd, ↓reduceIte, zero_add] at hrel
      exact hrel
    · intro hsum
      refine ⟨hp, ?_⟩
      rw [← Nat.not_odd_iff_even]
      intro hodd
      simp only [hodd, ↓reduceIte] at hrel
      omega
  · have hzero :
        (∑ k ∈ Finset.Icc 2 (m + 1),
          (-1 : ℤ) ^ k * (if m ∈ superprimeSet k then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : m ∉ superprimeSet k := by
        intro hmem
        have := superprimeSet_antitone (by omega : 1 ≤ k) hmem
        rw [superprimeSet_one_eq_prime] at this
        exact hp this
      simp [hnot]
    rw [hzero]
    simp [hp]

/-! ### 3. Partition $\mathbb{P} = \mathbb{P}' \sqcup \mathbb{P}''$ and Prime Subscripting -/

/-- `primeSubseq1` and `primeSubseq2` are disjoint. -/
theorem disjoint_primeSubseq1_primeSubseq2 : Disjoint primeSubseq1 primeSubseq2 := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact Nat.not_odd_iff_even.mpr hp2.2 hp1

/-- Equation (5): $\mathbb{P} = \mathbb{P}' \sqcup \mathbb{P}''$. -/
theorem primeSubseq1_union_primeSubseq2 :
    primeSubseq1 ∪ primeSubseq2 = {p : ℕ | p.Prime} := by
  ext p
  simp only [mem_union, mem_primeSubseq1_iff, mem_primeSubseq2_iff, mem_ofPred_eq]
  constructor
  · rintro (hp1 | hp2)
    · exact prime_of_mem_primeSubseq1 hp1
    · exact hp2.1
  · intro hp
    rcases Nat.even_or_odd (primeOrder p) with heven | hodd
    · exact Or.inr ⟨hp, heven⟩
    · exact Or.inl hodd

/-- Prime-subscripting identity (Section 1, Eq. 5 corollary):
$\mathbb{P}'' = \{p_k \mid k \in \mathbb{P}'\}$. -/
theorem primeSubseq2_eq_image_primeSubseq1 :
    primeSubseq2 = nthPrimeOne '' primeSubseq1 := by
  ext p
  simp only [mem_primeSubseq2_iff, mem_image, mem_primeSubseq1_iff]
  constructor
  · rintro ⟨hp, heven⟩
    have hord1 : 1 ≤ primeOrder p := one_le_primeOrder_iff.mpr hp
    rw [primeOrder_of_prime hp] at heven
    have hcnt_odd : Odd (primeOrder (Nat.primeCounting p)) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨r - 1, by omega⟩
    exact ⟨Nat.primeCounting p, hcnt_odd, nthPrimeOne_primeCounting hp⟩
  · rintro ⟨k, hk_odd, rfl⟩
    have hk1 : 1 ≤ k := (prime_of_mem_primeSubseq1 hk_odd).one_le
    refine ⟨prime_nthPrimeOne k, ?_⟩
    rw [primeOrder_nthPrimeOne hk1]
    exact hk_odd.add_one

/-! ### 4. Inductive Sieving Construction on $\mathbb{N}_{\ge 1}$ -/

/-- State of the inductive sieving operation on $\mathbb{N}_{\ge 1}$ (Table 2):
`(cursor, eliminatedSet)`. -/
structure SieveState where
  /-- Last natural number used as a prime subscript. -/
  cursor : ℕ
  /-- Set of primes already selected and eliminated from $\mathbb{N}_{\ge 1}$. -/
  eliminated : Finset ℕ

attribute [nolint defsWithUnderscore] SieveState.cursor SieveState.eliminated

/-- Existence of a natural number strictly greater than `c` outside any finite set `E`. -/
theorem exists_gt_notMem (c : ℕ) (E : Finset ℕ) : ∃ n : ℕ, c < n ∧ n ∉ E := by
  have hcard : E.card < (Finset.Icc (c + 1) (c + 1 + E.card)).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨n, hnI, hnE⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_Icc] at hnI
  exact ⟨n, by omega, hnE⟩

/-- Next available natural number strictly greater than `s.cursor` and not in `s.eliminated`. -/
@[expose, nolint defsWithUnderscore] noncomputable def nextAvailable (s : SieveState) : ℕ :=
  Nat.find (exists_gt_notMem s.cursor s.eliminated)

/-- Definitional unfolding of `nextAvailable`. -/
lemma nextAvailable_def (s : SieveState) :
    nextAvailable s = Nat.find (exists_gt_notMem s.cursor s.eliminated) :=
  rfl

/-- `nextAvailable s` is strictly greater than `s.cursor` and not in `s.eliminated`. -/
theorem nextAvailable_spec (s : SieveState) :
    s.cursor < nextAvailable s ∧ nextAvailable s ∉ s.eliminated :=
  Nat.find_spec (exists_gt_notMem s.cursor s.eliminated)

/-- Minimality of `nextAvailable s`: every `m` with `s.cursor < m < nextAvailable s` lies in
`s.eliminated`. -/
theorem mem_eliminated_of_lt_nextAvailable {s : SieveState} {m : ℕ}
    (hcm : s.cursor < m) (hm : m < nextAvailable s) : m ∈ s.eliminated := by
  by_contra hnot
  exact Nat.find_min (exists_gt_notMem s.cursor s.eliminated) hm ⟨hcm, hnot⟩

/-- Inductive sieving sequence on $\mathbb{N}_{\ge 1}$ (Table 2): at step `0`, `cursor = 0` and
`eliminated = ∅`; at step `k + 1`, let `a = nextAvailable (sieveStep k)`, advance `cursor` to
`a`, and eliminate `nthPrimeOne a` from $\mathbb{N}_{\ge 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def sieveStep : ℕ → SieveState
  | 0 => ⟨0, ∅⟩
  | k + 1 =>
    let prev := sieveStep k
    let a := nextAvailable prev
    ⟨a, insert (nthPrimeOne a) prev.eliminated⟩

/-- The `(k + 1)`-st prime generated by the inductive sieve on $\mathbb{N}_{\ge 1}$ ($k \ge 0$). -/
@[nolint defsWithUnderscore]
noncomputable def sievePrime (k : ℕ) : ℕ :=
  nthPrimeOne (sieveStep (k + 1)).cursor

/-- Definitional unfolding of `sievePrime`. -/
lemma sievePrime_def (k : ℕ) : sievePrime k = nthPrimeOne (sieveStep (k + 1)).cursor := by
  rfl

/-- Helper: `1 ≤ (sieveStep (m + 1)).cursor`. -/
private lemma one_le_sieveStep_cursor_succ (m : ℕ) : 1 ≤ (sieveStep (m + 1)).cursor := by
  have := (nextAvailable_spec (sieveStep m)).1
  simp only [sieveStep]
  omega

/-- Key structural invariant of the inductive sieve: at every step `k`, `(sieveStep k).eliminated`
equals `{p ∈ (Icc 1 (sieveStep k).cursor).image nthPrimeOne | p ∈ primeSubseq1}`. -/
theorem sieveStep_eliminated_eq (k : ℕ) [DecidablePred (· ∈ primeSubseq1)] :
    (sieveStep k).eliminated =
      ((Finset.Icc 1 (sieveStep k).cursor).image nthPrimeOne).filter (· ∈ primeSubseq1) := by
  induction k with
  | zero =>
    ext p
    simp [sieveStep]
  | succ k ih =>
    set prev := sieveStep k
    set a := nextAvailable prev
    have ha_gt : prev.cursor < a := (nextAvailable_spec prev).1
    have ha_not_elim : a ∉ prev.eliminated := (nextAvailable_spec prev).2
    have ha1 : 1 ≤ a := by omega
    have ha_not_sub1 : a ∉ primeSubseq1 := by
      intro ha_sub1
      have ha_prime : a.Prime := prime_of_mem_primeSubseq1 ha_sub1
      set c := Nat.primeCounting a
      have hc1 : 1 ≤ c := by
        dsimp only [c]
        rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
        simp only [ha_prime, ↓reduceIte]
        omega
      have hc_lt_a : c < a := by
        have h := lt_nthPrimeOne hc1
        rwa [nthPrimeOne_primeCounting ha_prime] at h
      have hc_not_sub1 : c ∉ primeSubseq1 := by
        intro hc_sub
        rw [mem_primeSubseq1_iff] at ha_sub1 hc_sub
        rw [primeOrder_of_prime ha_prime] at ha_sub1
        exact Nat.not_odd_iff_even.mpr hc_sub.add_one ha_sub1
      by_cases hcc : c ≤ prev.cursor
      · have ha_elim : a ∈ prev.eliminated := by
          rw [ih, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨c, Finset.mem_Icc.mpr ⟨hc1, hcc⟩, nthPrimeOne_primeCounting ha_prime⟩, ha_sub1⟩
        exact ha_not_elim ha_elim
      · have hc_elim : c ∈ prev.eliminated :=
          mem_eliminated_of_lt_nextAvailable (by omega) hc_lt_a
        rw [ih, Finset.mem_filter] at hc_elim
        exact hc_not_sub1 hc_elim.2
    have hpa_sub1 : nthPrimeOne a ∈ primeSubseq1 := by
      rw [mem_primeSubseq1_iff, primeOrder_nthPrimeOne ha1]
      rw [mem_primeSubseq1_iff, Nat.not_odd_iff_even] at ha_not_sub1
      exact ha_not_sub1.add_one
    simp only [sieveStep]
    change insert (nthPrimeOne a) prev.eliminated =
      ((Finset.Icc 1 a).image nthPrimeOne).filter (· ∈ primeSubseq1)
    ext p
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (rfl | hp_prev)
      · exact ⟨⟨a, Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩, rfl⟩, hpa_sub1⟩
      · rw [ih, Finset.mem_filter, Finset.mem_image] at hp_prev
        rcases hp_prev with ⟨⟨i, hi_icc, rfl⟩, hp_sub1⟩
        simp only [Finset.mem_Icc] at hi_icc
        exact ⟨⟨i, Finset.mem_Icc.mpr ⟨hi_icc.1, hi_icc.2.trans ha_gt.le⟩, rfl⟩, hp_sub1⟩
    · rintro ⟨⟨i, hi_icc, rfl⟩, hp_sub1⟩
      simp only [Finset.mem_Icc] at hi_icc
      rcases eq_or_lt_of_le hi_icc.2 with rfl | hlt
      · exact Or.inl rfl
      · right
        rw [ih, Finset.mem_filter, Finset.mem_image]
        have hic : i ≤ prev.cursor := by
          by_contra hgt
          push Not at hgt
          have hi_elim : i ∈ prev.eliminated := mem_eliminated_of_lt_nextAvailable hgt hlt
          rw [ih, Finset.mem_filter] at hi_elim
          have hi_not_sub1 : i ∉ primeSubseq1 := by
            intro hi1_sub
            rw [mem_primeSubseq1_iff, primeOrder_nthPrimeOne hi_icc.1] at hp_sub1
            rw [mem_primeSubseq1_iff] at hi1_sub
            exact Nat.not_odd_iff_even.mpr hi1_sub.add_one hp_sub1
          exact hi_not_sub1 hi_elim.2
        exact ⟨⟨i, Finset.mem_Icc.mpr ⟨hi_icc.1, hic⟩, rfl⟩, hp_sub1⟩

/-- Strict monotonicity of the inductive sieve cursor `(sieveStep k).cursor`. -/
theorem strictMono_sieveStep_cursor : StrictMono (fun k ↦ (sieveStep k).cursor) :=
  strictMono_nat_of_lt_succ fun k ↦ (nextAvailable_spec (sieveStep k)).1

/-- Strict monotonicity of `sievePrime`. -/
theorem strictMono_sievePrime : StrictMono sievePrime := by
  intro a b hab
  exact nthPrimeOne_strictMonoOn (one_le_sieveStep_cursor_succ a)
    (one_le_sieveStep_cursor_succ b) (strictMono_sieveStep_cursor (Nat.succ_lt_succ hab))

/-- Helper: any element of `(sieveStep r).eliminated` was inserted at some step `k + 1 ≤ r`. -/
private lemma exists_sievePrime_of_mem_eliminated :
    ∀ (r p : ℕ), p ∈ (sieveStep r).eliminated →
      ∃ k < r, p = nthPrimeOne (sieveStep (k + 1)).cursor
  | 0, p, hp => by simp [sieveStep] at hp
  | m + 1, p, hp => by
    simp only [sieveStep, Finset.mem_insert] at hp
    rcases hp with rfl | hm
    · exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · obtain ⟨k, hkm, rfl⟩ := exists_sievePrime_of_mem_eliminated m p hm
      exact ⟨k, hkm.trans (Nat.lt_succ_self m), rfl⟩

/-- Equivalence of the inductive sieving construction on $\mathbb{N}_{\ge 1}$ (Table 2) with the
alternating-sum prime subsequence $\mathbb{P}'$: `Set.range sievePrime = primeSubseq1`. -/
theorem range_sievePrime_eq_primeSubseq1 : Set.range sievePrime = primeSubseq1 := by
  ext p
  classical
  simp only [Set.mem_range, sievePrime_def]
  constructor
  · rintro ⟨k, rfl⟩
    have helim := sieveStep_eliminated_eq (k + 1)
    have hin : nthPrimeOne (sieveStep (k + 1)).cursor ∈ (sieveStep (k + 1)).eliminated := by
      simp only [sieveStep, Finset.mem_insert, true_or]
    rw [helim, Finset.mem_filter] at hin
    exact hin.2
  · intro hp_sub1
    have hp_prime : p.Prime := prime_of_mem_primeSubseq1 hp_sub1
    set c := Nat.primeCounting p
    have hc1 : 1 ≤ c := by
      dsimp only [c]
      rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
      simp only [hp_prime, ↓reduceIte]
      omega
    have hc_le : c ≤ (sieveStep c).cursor := strictMono_sieveStep_cursor.id_le c
    have hp_in_elim : p ∈ (sieveStep c).eliminated := by
      rw [sieveStep_eliminated_eq c, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨c, Finset.mem_Icc.mpr ⟨hc1, hc_le⟩, nthPrimeOne_primeCounting hp_prime⟩, hp_sub1⟩
    obtain ⟨k, _, rfl⟩ := exists_sievePrime_of_mem_eliminated c p hp_in_elim
    exact ⟨k, rfl⟩

/-- `primeSubseq1` ($\mathbb{P}'$) is infinite. -/
theorem primeSubseq1_infinite : primeSubseq1.Infinite := by
  rw [← range_sievePrime_eq_primeSubseq1]
  exact Set.infinite_range_of_injective strictMono_sievePrime.injective

/-- `primeSubseq2` ($\mathbb{P}''$) is infinite. -/
theorem primeSubseq2_infinite : primeSubseq2.Infinite := by
  rw [primeSubseq2_eq_image_primeSubseq1]
  refine primeSubseq1_infinite.image fun a ha b hb hab ↦ ?_
  have ha1 : 1 ≤ a := (prime_of_mem_primeSubseq1 ha).one_le
  have hb1 : 1 ≤ b := (prime_of_mem_primeSubseq1 hb).one_le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (nthPrimeOne_strictMonoOn ha1 hb1 hlt).ne
  · rfl
  · exact absurd hab.symm (nthPrimeOne_strictMonoOn hb1 ha1 hgt).ne

/-! ### 5. Prime Counting Functions $\pi'(n)$ and $\pi''(n)$ (Section 3) -/

/-- Prime counting function $\pi'(n) = \#\{p \le n \mid p \in \mathbb{P}'\}$ (Section 3). -/
@[nolint defsWithUnderscore]
noncomputable def primeSubseq1Counting (n : ℕ) : ℕ :=
  @Nat.count (· ∈ primeSubseq1) (Classical.decPred _) (n + 1)

/-- Definitional unfolding of `primeSubseq1Counting`. -/
lemma primeSubseq1Counting_def (n : ℕ) :
    primeSubseq1Counting n = @Nat.count (· ∈ primeSubseq1) (Classical.decPred _) (n + 1) := by
  rfl

/-- Prime counting function $\pi''(n) = \#\{p \le n \mid p \in \mathbb{P}''\}$ (Section 3). -/
@[nolint defsWithUnderscore]
noncomputable def primeSubseq2Counting (n : ℕ) : ℕ :=
  @Nat.count (· ∈ primeSubseq2) (Classical.decPred _) (n + 1)

/-- Definitional unfolding of `primeSubseq2Counting`. -/
lemma primeSubseq2Counting_def (n : ℕ) :
    primeSubseq2Counting n = @Nat.count (· ∈ primeSubseq2) (Classical.decPred _) (n + 1) := by
  rfl

/-- Characterization of `primeSubseq1Counting n` as a filtered `Finset.Icc 1 n` cardinality. -/
theorem primeSubseq1Counting_eq_card (n : ℕ) [DecidablePred (· ∈ primeSubseq1)] :
    primeSubseq1Counting n = ((Finset.Icc 1 n).filter (· ∈ primeSubseq1)).card := by
  rw [primeSubseq1Counting_def, Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨hpn, hp⟩ ↦ ⟨⟨(prime_of_mem_primeSubseq1 hp).one_le, by omega⟩, hp⟩,
    fun ⟨⟨_, hpn⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩

/-- Characterization of `primeSubseq2Counting n` as a filtered `Finset.Icc 1 n` cardinality. -/
theorem primeSubseq2Counting_eq_card (n : ℕ) [DecidablePred (· ∈ primeSubseq2)] :
    primeSubseq2Counting n = ((Finset.Icc 1 n).filter (· ∈ primeSubseq2)).card := by
  rw [primeSubseq2Counting_def, Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨hpn, hp⟩ ↦ ⟨⟨hp.1.one_le, by omega⟩, hp⟩,
    fun ⟨⟨_, hpn⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩

/-- Monotonicity of `primeSubseq1Counting`. -/
theorem monotone_primeSubseq1Counting : Monotone primeSubseq1Counting := by
  classical
  intro m n hmn
  rw [primeSubseq1Counting_def, primeSubseq1Counting_def]
  exact Nat.count_monotone _ (by omega)

/-- Monotonicity of `primeSubseq2Counting`. -/
theorem monotone_primeSubseq2Counting : Monotone primeSubseq2Counting := by
  classical
  intro m n hmn
  rw [primeSubseq2Counting_def, primeSubseq2Counting_def]
  exact Nat.count_monotone _ (by omega)

/-- Partition identity for counting functions: $\pi'(n) + \pi''(n) = \pi(n)$. -/
theorem primeSubseq1Counting_add_primeSubseq2Counting (n : ℕ) :
    primeSubseq1Counting n + primeSubseq2Counting n = Nat.primeCounting n := by
  classical
  rw [primeSubseq1Counting_eq_card, primeSubseq2Counting_eq_card,
    ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_one,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    have hpart := Set.ext_iff.mp primeSubseq1_union_primeSubseq2 p
    simp only [mem_union, mem_ofPred_eq] at hpart
    grind
  · rw [Finset.disjoint_filter]
    intro p _ hp1 hp2
    exact Set.disjoint_left.mp disjoint_primeSubseq1_primeSubseq2 hp1 hp2

/-- `primeSubseq1Counting n ≤ Nat.primeCounting n`. -/
theorem primeSubseq1Counting_le_primeCounting (n : ℕ) :
    primeSubseq1Counting n ≤ Nat.primeCounting n := by
  have := primeSubseq1Counting_add_primeSubseq2Counting n
  omega

/-- `primeSubseq2Counting n ≤ primeSubseq1Counting n` for all `n : ℕ`. -/
theorem primeSubseq2Counting_le_primeSubseq1Counting (n : ℕ) :
    primeSubseq2Counting n ≤ primeSubseq1Counting n := by
  classical
  rw [primeSubseq1Counting_eq_card, primeSubseq2Counting_eq_card]
  refine Finset.card_le_card_of_injOn Nat.primeCounting ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq, mem_primeSubseq2_iff] at hp ⊢
    rcases hp with ⟨⟨_, hpn⟩, hp_prime, heven⟩
    rw [primeOrder_of_prime hp_prime] at heven
    have hcnt_odd : Odd (primeOrder (Nat.primeCounting p)) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨r - 1, by omega⟩
    have hcnt1 : 1 ≤ Nat.primeCounting p := (prime_of_mem_primeSubseq1 hcnt_odd).one_le
    have hcnt_lt : Nat.primeCounting p < p := by
      have h := lt_nthPrimeOne hcnt1
      rwa [nthPrimeOne_primeCounting hp_prime] at h
    exact ⟨⟨hcnt1, by omega⟩, hcnt_odd⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, mem_ofPred_eq, mem_primeSubseq2_iff] at hp hq
    rw [← nthPrimeOne_primeCounting hp.2.1, ← nthPrimeOne_primeCounting hq.2.1, hpq]

/-- Section 5 bound $r'' \le \lfloor r / 2 \rfloor$:
`2 * primeSubseq2Counting n ≤ Nat.primeCounting n`. -/
theorem two_mul_primeSubseq2Counting_le_primeCounting (n : ℕ) :
    2 * primeSubseq2Counting n ≤ Nat.primeCounting n := by
  have h1 := primeSubseq1Counting_add_primeSubseq2Counting n
  have h2 := primeSubseq2Counting_le_primeSubseq1Counting n
  omega

end Papers.arxiv_2402_13214
