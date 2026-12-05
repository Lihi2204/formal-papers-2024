module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Bračič, Bojan Kuzma, "On the diameter
   of a super-order-commuting graph", arXiv:2401.14335, https://arxiv.org/abs/2401.14335v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114385. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14335.GeneratingPolys
public import PaperLib.NumberTheory.Analytic.PrimesModFour
public import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime Numbers Congruent to `1` and `3` Modulo `4` and `d`-Completeness

This module formalizes Subsection 2.2 (*Prime numbers congruent `1`, respectively `3`,
modulo `4`*) of Janko Bračič and Bojan Kuzma, *"On the diameter of a super-order-commuting graph"*
(`arXiv:2401.14335v1`), proved under standard Lean axioms.

## Main declarations

- `primesMod`, `primeModSeq`, `primeModPartialSum`: the residue-class prime sets
  $\mathscr{P}(d, r)$, their strictly increasing `0`-indexed enumerations $q_{d, r}$, and their
  partial sums $S_{d, r}(n) = \sum_{i < n} q_{d, r}(i + 1)$.
- `exists_prime_mod_four_in_Ioc`, `exists_prime_mod_four_nat_in_Ioc`,
  `primeModSeq_four_one_succ_lt_two_mul`, `primeModSeq_four_three_succ_lt_two_mul`: simultaneous
  existence of primes congruent to `1` and `3` modulo `4` in `(x, 2x]` for `x ≥ 7` and the
  resulting sub-doubling growth bounds on `primeModSeq 4 1` and `primeModSeq 4 3` for `n ≥ 1`.
- `q41Table`, `s41Table`, `q43Table`, `s43Table`, `primeModSeq_four_one_eq_table`,
  `primeModPartialSum_four_one_eq_table`, `primeModSeq_four_three_eq_table`,
  `primeModPartialSum_four_three_eq_table`, `primeModPartialSum_four_three_fourteen`: certified
  values of the first `15` primes congruent to `1` and `3` modulo `4` and their partial sums.
- `two_hundred_forty_four_add_le_primeModPartialSum_four_one`,
  `primeModPartialSum_four_one_sub_ge`,
  `one_hundred_twelve_add_le_primeModPartialSum_four_three`,
  `primeModPartialSum_four_three_sub_ge`: inductive lower bounds on
  $S_{4, 1}(n) - q_{4, 1}(n + 1)$ for `n ≥ 10` and $S_{4, 3}(n) - q_{4, 3}(n + 1)$ for `n ≥ 8`.
- `exists_finset_primes_mod_four_eq_one_sum`, `exists_finset_primes_mod_four_eq_three_sum`,
  `isCompleteSeq_primeModSeq_four_one`, `isDCompleteSeq_primeModSeq_four_one`,
  `isCompleteSeq_primeModSeq_four_three`, `isDCompleteSeq_primeModSeq_four_three`: distinct-prime
  subset-sum representations for all `m ≥ 122` in $\mathscr{P}(4, 1)$ and all `m ≥ 56` in
  $\mathscr{P}(4, 3)$, completeness, Erdős–Lewin `d`-completeness, and sharp omitted-sum bounds at
  `121` and `55`.
- `exists_primes_mod_four_one_and_three_sum`,
  `exists_disjoint_odd_prime_finsets_sum_of_ge_122`: simultaneous representations of every integer
  `m ≥ 122` as sums of nonempty disjoint finite sets of odd primes in $\mathscr{P}(4, 1)$ and
  $\mathscr{P}(4, 3)$.

## Source correspondence

`main.tex` (Subsection 2.2, lines 245–336):
- Lines 247–252 ($\mathscr{P}(d, r)$, $q_{d, r}$, $S_{d, r}$): `primesMod`, `primeModSeq`,
  `primeModPartialSum`, `strictMono_primeModSeq_four_one`, `range_primeModSeq_four_one`,
  `strictMono_primeModSeq_four_three`, `range_primeModSeq_four_three`.
- `\label{lem01}` (lines 258–261): `exists_prime_mod_four_in_Ioc`,
  `exists_prime_mod_four_nat_in_Ioc`, `primeModSeq_four_one_succ_lt_two_mul`,
  `primeModSeq_four_three_succ_lt_two_mul`.
- `\label{Tab:1}` (lines 266–283): `q41Table`, `s41Table`, `q43Table`, `s43Table`,
  `primeModSeq_four_one_eq_table`, `primeModPartialSum_four_one_eq_table`,
  `primeModSeq_four_three_eq_table`, `primeModPartialSum_four_three_eq_table`,
  `primeModPartialSum_four_three_fourteen`.
- `\label{lem02}` (lines 285–304): `two_hundred_forty_four_add_le_primeModPartialSum_four_one`,
  `primeModPartialSum_four_one_sub_ge`,
  `one_hundred_twelve_add_le_primeModPartialSum_four_three`,
  `primeModPartialSum_four_three_sub_ge`.
- `\label{theo01}` (lines 306–329, 144–145): `exists_finset_primes_mod_four_eq_one_sum`,
  `exists_finset_primes_mod_four_eq_three_sum`, `isCompleteSeq_primeModSeq_four_one`,
  `isDCompleteSeq_primeModSeq_four_one`, `isCompleteSeq_primeModSeq_four_three`,
  `isDCompleteSeq_primeModSeq_four_three`, `genCoeff_primeModSeq_four_one_thirteen_pos`,
  `genCoeff_primeModSeq_four_three_twelve_pos`.
- `\label{cor01}` (lines 331–335): `exists_primes_mod_four_one_and_three_sum`,
  `exists_disjoint_odd_prime_finsets_sum_of_ge_122`.

## Formalization Notes

Table 1 (`\label{Tab:1}`, `main.tex:278`, `arXiv:2401.14335v1`) prints $S_{4, 3}(14) = 656$ for
$543 + 103 = 646$ (unused in proofs). `s43Table` records `646` and
`primeModPartialSum_four_three_fourteen` certifies `646 ≠ 656`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14335

open Finset PaperLib

/-! ### 1. Residue-Class Prime Sets, Sequences, and Partial Sums -/

/-- The set `𝒫(d, r)` of prime numbers `p` satisfying `p % d = r`. -/
def primesMod (d r : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ p % d = r}

/-- Definitional equality for `primesMod`. -/
theorem primesMod_def (d r : ℕ) :
    primesMod d r = {p : ℕ | p.Prime ∧ p % d = r} :=
  rfl

@[simp, grind =]
theorem mem_primesMod_iff {d r p : ℕ} :
    p ∈ primesMod d r ↔ p.Prime ∧ p % d = r :=
  Iff.rfl

/-- Decidability of membership in `primesMod d r`. -/
instance instDecidablePredMemPrimesMod (d r : ℕ) : DecidablePred (· ∈ primesMod d r) :=
  fun p ↦ inferInstanceAs (Decidable (p.Prime ∧ p % d = r))

/-- The `0`-indexed enumeration `q_{d, r}` of `primesMod d r` via `Nat.nth`, so that
`primeModSeq d r i` represents the `(i + 1)`-th prime congruent to `r` modulo `d`. -/
noncomputable def primeModSeq (d r : ℕ) : ℕ → ℕ :=
  Nat.nth (· ∈ primesMod d r)

/-- Definitional equality for `primeModSeq`. -/
theorem primeModSeq_def (d r : ℕ) :
    primeModSeq d r = Nat.nth (· ∈ primesMod d r) :=
  rfl

/-- The sum `S_{d, r}(n)` of the first `n` terms of `primeModSeq d r`. -/
noncomputable def primeModPartialSum (d r : ℕ) (n : ℕ) : ℕ :=
  partialSum (primeModSeq d r) n

/-- Definitional equality for `primeModPartialSum`. -/
theorem primeModPartialSum_def (d r n : ℕ) :
    primeModPartialSum d r n = partialSum (primeModSeq d r) n :=
  rfl

@[simp]
theorem primeModPartialSum_zero (d r : ℕ) :
    primeModPartialSum d r 0 = 0 :=
  partialSum_zero (primeModSeq d r)

/-- Stepwise recurrence `S_{d, r}(n + 1) = S_{d, r}(n) + q_{d, r}(n + 1)`. -/
theorem primeModPartialSum_succ (d r n : ℕ) :
    primeModPartialSum d r (n + 1) = primeModPartialSum d r n + primeModSeq d r n :=
  partialSum_succ (primeModSeq d r) n

/-- Infinitude of `primesMod 4 1`. -/
theorem infinite_primesMod_four_one : (primesMod 4 1).Infinite :=
  Nat.infinite_prime_mod_four_eq_one

/-- Infinitude of `primesMod 4 3`. -/
theorem infinite_primesMod_four_three : (primesMod 4 3).Infinite :=
  Nat.infinite_prime_mod_four_eq_three

/-- Every term of `primeModSeq 4 1` belongs to `primesMod 4 1`. -/
theorem primeModSeq_four_one_mem (i : ℕ) :
    primeModSeq 4 1 i ∈ primesMod 4 1 :=
  Nat.nth_mem_of_infinite infinite_primesMod_four_one i

/-- Every term of `primeModSeq 4 1` is prime. -/
theorem primeModSeq_four_one_prime (i : ℕ) :
    (primeModSeq 4 1 i).Prime :=
  (primeModSeq_four_one_mem i).1

/-- Every term of `primeModSeq 4 1` is congruent to `1` modulo `4`. -/
theorem primeModSeq_four_one_mod_four (i : ℕ) :
    primeModSeq 4 1 i % 4 = 1 :=
  (primeModSeq_four_one_mem i).2

/-- The sequence `primeModSeq 4 1` is strictly increasing. -/
theorem strictMono_primeModSeq_four_one :
    StrictMono (primeModSeq 4 1) :=
  Nat.nth_strictMono infinite_primesMod_four_one

/-- The range of `primeModSeq 4 1` is `primesMod 4 1`. -/
theorem range_primeModSeq_four_one :
    Set.range (primeModSeq 4 1) = primesMod 4 1 :=
  Nat.range_nth_of_infinite infinite_primesMod_four_one

/-- Every term of `primeModSeq 4 3` belongs to `primesMod 4 3`. -/
theorem primeModSeq_four_three_mem (i : ℕ) :
    primeModSeq 4 3 i ∈ primesMod 4 3 :=
  Nat.nth_mem_of_infinite infinite_primesMod_four_three i

/-- Every term of `primeModSeq 4 3` is prime. -/
theorem primeModSeq_four_three_prime (i : ℕ) :
    (primeModSeq 4 3 i).Prime :=
  (primeModSeq_four_three_mem i).1

/-- Every term of `primeModSeq 4 3` is congruent to `3` modulo `4`. -/
theorem primeModSeq_four_three_mod_four (i : ℕ) :
    primeModSeq 4 3 i % 4 = 3 :=
  (primeModSeq_four_three_mem i).2

/-- The sequence `primeModSeq 4 3` is strictly increasing. -/
theorem strictMono_primeModSeq_four_three :
    StrictMono (primeModSeq 4 3) :=
  Nat.nth_strictMono infinite_primesMod_four_three

/-- The range of `primeModSeq 4 3` is `primesMod 4 3`. -/
theorem range_primeModSeq_four_three :
    Set.range (primeModSeq 4 3) = primesMod 4 3 :=
  Nat.range_nth_of_infinite infinite_primesMod_four_three

/-- The prime residue classes `primesMod 4 1` and `primesMod 4 3` are disjoint. -/
theorem disjoint_primesMod_four_one_three :
    Disjoint (primesMod 4 1) (primesMod 4 3) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₃
  have h1 := hp₁.2
  have h3 := hp₃.2
  omega

/-- The even prime `2` does not belong to `primesMod 4 1`. -/
theorem two_notMem_primesMod_four_one : 2 ∉ primesMod 4 1 := by
  simp

/-- The even prime `2` does not belong to `primesMod 4 3`. -/
theorem two_notMem_primesMod_four_three : 2 ∉ primesMod 4 3 := by
  simp

/-! ### 2. Primes Modulo `4` in Doubling Intervals and Sub-Doubling Growth -/

/-- For every real number `x ≥ 7`, the interval `(x, 2x]` contains both a prime congruent to `1`
modulo `4` and a prime congruent to `3` modulo `4`. -/
theorem exists_prime_mod_four_in_Ioc {x : ℝ} (hx : 7 ≤ x) :
    (∃ p ∈ primesMod 4 1, x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x) ∧
      (∃ q ∈ primesMod 4 3, x < (q : ℝ) ∧ (q : ℝ) ≤ 2 * x) := by
  constructor
  · obtain ⟨p, hgt, hle, hp, hmod⟩ := Real.exists_prime_mod_four_eq_one_in_double hx
    exact ⟨p, ⟨hp, hmod⟩, hgt, hle⟩
  · obtain ⟨q, hgt, hle, hq, hmod⟩ := Real.exists_prime_mod_four_eq_three_in_double hx
    exact ⟨q, ⟨hq, hmod⟩, hgt, hle⟩

/-- Natural-number formulation of `exists_prime_mod_four_in_Ioc`: for every `n ≥ 7`, the interval
`(n, 2n]` contains both a prime in `primesMod 4 1` and a prime in `primesMod 4 3`. -/
theorem exists_prime_mod_four_nat_in_Ioc {n : ℕ} (hn : 7 ≤ n) :
    (∃ p ∈ primesMod 4 1, n < p ∧ p ≤ 2 * n) ∧
      (∃ q ∈ primesMod 4 3, n < q ∧ q ≤ 2 * n) := by
  constructor
  · obtain ⟨p, hgt, hle, hp, hmod⟩ := Nat.exists_prime_mod_four_eq_one_in_double hn
    exact ⟨p, ⟨hp, hmod⟩, hgt, hle⟩
  · obtain ⟨q, hgt, hle, hq, hmod⟩ := Nat.exists_prime_mod_four_eq_three_in_double hn
    exact ⟨q, ⟨hq, hmod⟩, hgt, hle⟩

/-- Whenever `7 ≤ primeModSeq 4 1 n`, the next prime congruent to `1` modulo `4` satisfies
`primeModSeq 4 1 (n + 1) < 2 * primeModSeq 4 1 n`. -/
theorem primeModSeq_four_one_succ_lt_two_mul_of_seven_le {n : ℕ}
    (h7 : 7 ≤ primeModSeq 4 1 n) :
    primeModSeq 4 1 (n + 1) < 2 * primeModSeq 4 1 n := by
  obtain ⟨p, hp, hgt, hle⟩ := (exists_prime_mod_four_nat_in_Ioc h7).1
  have hle_p : primeModSeq 4 1 (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff infinite_primesMod_four_one hp).mpr hgt
  have hp_ne : p ≠ 2 * primeModSeq 4 1 n := by
    have hmod := hp.2
    omega
  omega

/-- Whenever `7 ≤ primeModSeq 4 3 n`, the next prime congruent to `3` modulo `4` satisfies
`primeModSeq 4 3 (n + 1) < 2 * primeModSeq 4 3 n`. -/
theorem primeModSeq_four_three_succ_lt_two_mul_of_seven_le {n : ℕ}
    (h7 : 7 ≤ primeModSeq 4 3 n) :
    primeModSeq 4 3 (n + 1) < 2 * primeModSeq 4 3 n := by
  obtain ⟨q, hq, hgt, hle⟩ := (exists_prime_mod_four_nat_in_Ioc h7).2
  have hle_q : primeModSeq 4 3 (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff infinite_primesMod_four_three hq).mpr hgt
  have hq_ne : q ≠ 2 * primeModSeq 4 3 n := by
    have hmod := hq.2
    omega
  omega

/-! ### 3. Table of the First `15` Primes Modulo `4` and Their Partial Sums -/

/-- The first `15` prime numbers congruent to `1` modulo `4`. -/
def q41Table : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137]

/-- The first `15` non-empty partial sums `S_{4, 1}(1), …, S_{4, 1}(15)`. -/
def s41Table : List ℕ :=
  [5, 18, 35, 64, 101, 142, 195, 256, 329, 418, 515, 616, 725, 838, 975]

/-- The first `15` prime numbers congruent to `3` modulo `4`. -/
def q43Table : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107]

-- Note: `Tab:1` in `main.tex:278` prints `656` at `n = 14` (`i = 13`) for `543 + 103 = 646`.
/-- The first `15` non-empty partial sums `S_{4, 3}(1), …, S_{4, 3}(15)`. -/
def s43Table : List ℕ :=
  [3, 10, 21, 40, 63, 94, 137, 184, 243, 310, 381, 460, 543, 646, 753]

private def isPrime150 (k : ℕ) : Bool :=
  (2 ≤ k) &&
    (k == 2 || !(k % 2 == 0)) &&
    (k == 3 || !(k % 3 == 0)) &&
    (k == 5 || !(k % 5 == 0)) &&
    (k == 7 || !(k % 7 == 0)) &&
    (k == 11 || !(k % 11 == 0))

private lemma prime_iff_isPrime150 {k : ℕ} (hk : k < 150) :
    k.Prime ↔ isPrime150 k = true := by
  unfold isPrime150
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · intro hp
    have hnd : ∀ q : ℕ, q.Prime → k ≠ q → k % q ≠ 0 := fun q hq hne hmod ↦ by
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
      · exact hq.ne_one h1
      · exact hne heq.symm
    refine ⟨⟨⟨⟨⟨hp.two_le, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact or_iff_not_imp_left.mpr (hnd 2 (by norm_num))
    · exact or_iff_not_imp_left.mpr (hnd 3 (by norm_num))
    · exact or_iff_not_imp_left.mpr (hnd 5 (by norm_num))
    · exact or_iff_not_imp_left.mpr (hnd 7 (by norm_num))
    · exact or_iff_not_imp_left.mpr (hnd 11 (by norm_num))
  · rintro ⟨⟨⟨⟨⟨hk2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩
    by_contra hnp
    have hm_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hm_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hm_lt13 : k.minFac < 13 := by
      by_contra hge
      have h169 : 13 ^ 2 ≤ k.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_ne : k.minFac ≠ k := fun heq ↦ hnp (heq ▸ hm_prime)
    have hm_mod : k % k.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    have hm_ge2 : 2 ≤ k.minFac := hm_prime.two_le
    generalize hmf : k.minFac = q at hm_prime hm_lt13 hm_ge2 hm_ne hm_mod
    interval_cases q
    · exact h2.elim (fun h ↦ absurd h.symm hm_ne) (fun h ↦ h hm_mod)
    · exact h3.elim (fun h ↦ absurd h.symm hm_ne) (fun h ↦ h hm_mod)
    · exact absurd hm_prime (by norm_num)
    · exact h5.elim (fun h ↦ absurd h.symm hm_ne) (fun h ↦ h hm_mod)
    · exact absurd hm_prime (by norm_num)
    · exact h7.elim (fun h ↦ absurd h.symm hm_ne) (fun h ↦ h hm_mod)
    · exact absurd hm_prime (by norm_num)
    · exact absurd hm_prime (by norm_num)
    · exact absurd hm_prime (by norm_num)
    · exact h11.elim (fun h ↦ absurd h.symm hm_ne) (fun h ↦ h hm_mod)
    · exact absurd hm_prime (by norm_num)

private lemma filter_primesMod_eq_of_isPrime150 {r B : ℕ} (hB : B ≤ 150) {qs : List ℕ}
    (hflt : (List.range B).filter (fun p ↦ isPrime150 p && (p % 4 == r)) = qs) :
    (List.range B).filter (fun p ↦ decide (p ∈ primesMod 4 r)) = qs := by
  rw [← hflt]
  refine List.filter_congr fun p hp ↦ ?_
  have hp_lt : p < 150 := (List.mem_range.mp hp).trans_le hB
  have hbeq : decide (p % 4 = r) = (p % 4 == r) := by
    by_cases h : p % 4 = r <;> simp [h]
  simp [prime_iff_isPrime150 hp_lt, hbeq]

private lemma filter_lt_range {k B : ℕ} (hk : k ≤ B) :
    (List.range B).filter (fun x ↦ decide (x < k)) = List.range k := by
  have hadd : B = k + (B - k) := by omega
  rw [hadd, List.range_add, List.filter_append,
    List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (List.mem_range.mp hx)),
    List.filter_eq_nil_iff.mpr (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      simp),
    List.append_nil]

private lemma primeModSeq_eq_table_of_filter {r B : ℕ} {qs : List ℕ}
    (hB : B ≤ 150)
    (hchain : qs.Pairwise (· < ·))
    (hflt : (List.range B).filter (fun p ↦ isPrime150 p && (p % 4 == r)) = qs)
    {i : ℕ} (hi : i < qs.length) :
    primeModSeq 4 r i = qs[i] := by
  set k := qs[i] with hk_def
  have hflt' := filter_primesMod_eq_of_isPrime150 hB hflt
  have hmem_flt : k ∈ (List.range B).filter (fun p ↦ decide (p ∈ primesMod 4 r)) := by
    rw [hflt', hk_def]
    exact List.getElem_mem hi
  have hk_mem : k ∈ primesMod 4 r := by
    simpa using (List.mem_filter.mp hmem_flt).2
  have hk_lt_B : k < B := List.mem_range.mp (List.mem_filter.mp hmem_flt).1
  have hcount : Nat.count (· ∈ primesMod 4 r) k = i := by
    rw [Nat.count, List.countP_eq_length_filter]
    have htake : (List.range k).filter (fun p ↦ decide (p ∈ primesMod 4 r)) = qs.take i := by
      have h1 := congrArg (List.filter (fun x ↦ decide (x < k))) hflt'
      rw [List.filter_filter] at h1
      have h2 : (List.range B).filter
          (fun a ↦ decide (a < k) && decide (a ∈ primesMod 4 r)) =
            (List.range k).filter (fun p ↦ decide (p ∈ primesMod 4 r)) := by
        rw [← filter_lt_range hk_lt_B.le, List.filter_filter]
        refine List.filter_congr fun a _ ↦ Bool.and_comm _ _
      rw [← h2, h1]
      have hsplit_qs : qs = qs.take i ++ qs.drop i := (List.take_append_drop i qs).symm
      have hpair_take : (qs.take i ++ qs.drop i).Pairwise (· < ·) := hsplit_qs ▸ hchain
      rcases List.pairwise_append.mp hpair_take with ⟨_, hp_drop, hp_cross⟩
      have hdrop_cons : qs.drop i = k :: qs.drop (i + 1) := by
        rw [hk_def]
        exact List.drop_eq_getElem_cons hi
      conv_lhs => rw [hsplit_qs]
      rw [List.filter_append,
        List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true
          (hp_cross x hx k (by rw [hdrop_cons]; exact List.mem_cons_self))),
        List.filter_eq_nil_iff.mpr (fun x hx ↦ by
          rw [hdrop_cons] at hx hp_drop
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp
          · have hlt_xi : k < x := (List.pairwise_cons.mp hp_drop).1 x hx'
            simp [Nat.not_lt.mpr hlt_xi.le]),
        List.append_nil]
    rw [htake, List.length_take_of_le hi.le]
  rw [primeModSeq_def, ← hcount]
  exact Nat.nth_count hk_mem

private lemma q41Table_pairwise : q41Table.Pairwise (· < ·) := by decide

private lemma q41Table_filter :
    (List.range 138).filter (fun p ↦ isPrime150 p && (p % 4 == 1)) = q41Table := by decide

private lemma q43Table_pairwise : q43Table.Pairwise (· < ·) := by decide

private lemma q43Table_filter :
    (List.range 108).filter (fun p ↦ isPrime150 p && (p % 4 == 3)) = q43Table := by decide

/-- Agreement of `primeModSeq 4 1 i` with `q41Table[i]` for `0 ≤ i < 15`. -/
theorem primeModSeq_four_one_eq_table {i : ℕ} (hi : i < 15) :
    primeModSeq 4 1 i = q41Table[i]'(by simpa [q41Table] using hi) :=
  primeModSeq_eq_table_of_filter (by omega) q41Table_pairwise q41Table_filter
    (by simpa [q41Table] using hi)

/-- Agreement of `primeModSeq 4 3 i` with `q43Table[i]` for `0 ≤ i < 15`. -/
theorem primeModSeq_four_three_eq_table {i : ℕ} (hi : i < 15) :
    primeModSeq 4 3 i = q43Table[i]'(by simpa [q43Table] using hi) :=
  primeModSeq_eq_table_of_filter (by omega) q43Table_pairwise q43Table_filter
    (by simpa [q43Table] using hi)

private lemma partialSum_eq_list_sum_take {q : ℕ → ℕ} {qs : List ℕ} {n : ℕ}
    (hn : n ≤ qs.length) (hq : ∀ i (hi : i < n), q i = qs[i]'(hi.trans_le hn)) :
    partialSum q n = (qs.take n).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ qs.length := Nat.le_of_succ_le hn
    rw [partialSum_succ, ih hn' (fun i hi ↦ hq i (Nat.lt_succ_of_lt hi)),
      hq n (Nat.lt_succ_self n), List.take_succ_eq_append_getElem hn, List.sum_append,
      List.sum_singleton]

private lemma q41_partialSums_check :
    (List.range 15).map (fun i ↦ (q41Table.take (i + 1)).sum) = s41Table := by decide

private lemma q43_partialSums_check :
    (List.range 15).map (fun i ↦ (q43Table.take (i + 1)).sum) = s43Table := by decide

/-- Agreement of `primeModPartialSum 4 1 (i + 1)` with `s41Table[i]` for `0 ≤ i < 15`. -/
theorem primeModPartialSum_four_one_eq_table {i : ℕ} (hi : i < 15) :
    primeModPartialSum 4 1 (i + 1) = s41Table[i]'(by simpa [s41Table] using hi) := by
  have hsum : primeModPartialSum 4 1 (i + 1) = (q41Table.take (i + 1)).sum :=
    partialSum_eq_list_sum_take (by simp [q41Table]; omega)
      (fun j hj ↦ primeModSeq_four_one_eq_table (by omega))
  have hget := congrArg (fun l ↦ l[i]?.getD 0) q41_partialSums_check
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem (by simpa [s41Table] using hi), Option.getD_some] at hget
  exact hsum.trans hget

/-- Agreement of `primeModPartialSum 4 3 (i + 1)` with `s43Table[i]` for `0 ≤ i < 15`. -/
theorem primeModPartialSum_four_three_eq_table {i : ℕ} (hi : i < 15) :
    primeModPartialSum 4 3 (i + 1) = s43Table[i]'(by simpa [s43Table] using hi) := by
  have hsum : primeModPartialSum 4 3 (i + 1) = (q43Table.take (i + 1)).sum :=
    partialSum_eq_list_sum_take (by simp [q43Table]; omega)
      (fun j hj ↦ primeModSeq_four_three_eq_table (by omega))
  have hget := congrArg (fun l ↦ l[i]?.getD 0) q43_partialSums_check
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem (by simpa [s43Table] using hi), Option.getD_some] at hget
  exact hsum.trans hget

/-- Disproof of the printed cell `S_{4, 3}(14) = 656` in Table 1 (`main.tex:278`) and
certified corrected partial sum `646` (`543 + 103`). -/
theorem primeModPartialSum_four_three_fourteen :
    primeModPartialSum 4 3 14 = 646 ∧ primeModPartialSum 4 3 14 ≠ 656 := by
  have h14 : primeModPartialSum 4 3 14 = 646 :=
    primeModPartialSum_four_three_eq_table (i := 13) (by omega)
  exact ⟨h14, by omega⟩

@[simp]
theorem primeModSeq_four_one_zero : primeModSeq 4 1 0 = 5 :=
  primeModSeq_four_one_eq_table (by omega)

@[simp]
theorem primeModSeq_four_one_one : primeModSeq 4 1 1 = 13 :=
  primeModSeq_four_one_eq_table (by omega)

@[simp]
theorem primeModSeq_four_three_zero : primeModSeq 4 3 0 = 3 :=
  primeModSeq_four_three_eq_table (by omega)

@[simp]
theorem primeModSeq_four_three_one : primeModSeq 4 3 1 = 7 :=
  primeModSeq_four_three_eq_table (by omega)

/-- Sub-doubling growth of `primeModSeq 4 1` from `n = 1` (`q_{4, 1}(2) = 13`) onward. -/
theorem primeModSeq_four_one_succ_lt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    primeModSeq 4 1 (n + 1) < 2 * primeModSeq 4 1 n := by
  refine primeModSeq_four_one_succ_lt_two_mul_of_seven_le ?_
  have h1 : 13 ≤ primeModSeq 4 1 n := by
    simpa using strictMono_primeModSeq_four_one.monotone hn
  omega

/-- Sub-doubling growth of `primeModSeq 4 3` from `n = 1` (`q_{4, 3}(2) = 7`) onward. -/
theorem primeModSeq_four_three_succ_lt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    primeModSeq 4 3 (n + 1) < 2 * primeModSeq 4 3 n := by
  refine primeModSeq_four_three_succ_lt_two_mul_of_seven_le ?_
  simpa using strictMono_primeModSeq_four_three.monotone hn

/-! ### 4. Inductive Partial-Sum Gap Bounds -/

/-- For every `n ≥ 10`, `244 + primeModSeq 4 1 n ≤ primeModPartialSum 4 1 n`. -/
theorem two_hundred_forty_four_add_le_primeModPartialSum_four_one {n : ℕ} (hn : 10 ≤ n) :
    244 + primeModSeq 4 1 n ≤ primeModPartialSum 4 1 n := by
  have hS10 : partialSum (primeModSeq 4 1) 10 = 418 :=
    primeModPartialSum_four_one_eq_table (i := 9) (by omega)
  have hq10 : primeModSeq 4 1 10 = 97 :=
    primeModSeq_four_one_eq_table (i := 10) (by omega)
  rw [primeModPartialSum_def]
  exact add_le_partialSum_of_le_two_mul_from (by omega)
    (fun i hi ↦ (primeModSeq_four_one_succ_lt_two_mul (by omega)).le) hn

/-- Integer subtraction form of `two_hundred_forty_four_add_le_primeModPartialSum_four_one`: for
every `n ≥ 10`, `S_{4, 1}(n) - q_{4, 1}(n + 1) ≥ 244`. -/
theorem primeModPartialSum_four_one_sub_ge {n : ℕ} (hn : 10 ≤ n) :
    (244 : ℤ) ≤ (primeModPartialSum 4 1 n : ℤ) - (primeModSeq 4 1 n : ℤ) := by
  have := two_hundred_forty_four_add_le_primeModPartialSum_four_one hn
  omega

/-- For every `n ≥ 8`, `112 + primeModSeq 4 3 n ≤ primeModPartialSum 4 3 n`. -/
theorem one_hundred_twelve_add_le_primeModPartialSum_four_three {n : ℕ} (hn : 8 ≤ n) :
    112 + primeModSeq 4 3 n ≤ primeModPartialSum 4 3 n := by
  have hS8 : partialSum (primeModSeq 4 3) 8 = 184 :=
    primeModPartialSum_four_three_eq_table (i := 7) (by omega)
  have hq8 : primeModSeq 4 3 8 = 59 :=
    primeModSeq_four_three_eq_table (i := 8) (by omega)
  rw [primeModPartialSum_def]
  exact add_le_partialSum_of_le_two_mul_from (by omega)
    (fun i hi ↦ (primeModSeq_four_three_succ_lt_two_mul (by omega)).le) hn

/-- Integer subtraction form of `one_hundred_twelve_add_le_primeModPartialSum_four_three`: for
every `n ≥ 8`, `S_{4, 3}(n) - q_{4, 3}(n + 1) ≥ 112`. -/
theorem primeModPartialSum_four_three_sub_ge {n : ℕ} (hn : 8 ≤ n) :
    (112 : ℤ) ≤ (primeModPartialSum 4 3 n : ℤ) - (primeModSeq 4 3 n : ℤ) := by
  have := one_hundred_twelve_add_le_primeModPartialSum_four_three hn
  omega

/-! ### 5. Generating-Polynomial Positivity and Distinct-Prime Representations -/

private def subsetSumBits : List ℕ → ℕ :=
  List.foldl (fun b a ↦ b ||| (b <<< a)) 1

private lemma subsetSumBits_take_testBit_iff_one_le_genCoeff {q : ℕ → ℕ} {qs : List ℕ} :
    ∀ {n : ℕ} (hn : n ≤ qs.length),
      (∀ i (hi : i < n), q i = qs[i]'(hi.trans_le hn)) →
      ∀ m : ℕ, (subsetSumBits (qs.take n)).testBit m = true ↔ 1 ≤ genCoeff q n m
  | 0, _, _, m => by
    unfold subsetSumBits
    cases m <;> simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | n + 1, hn, hq, m => by
    have hn' : n ≤ qs.length := Nat.le_of_succ_le hn
    have ih := subsetSumBits_take_testBit_iff_one_le_genCoeff hn'
      (fun i hi ↦ hq i (Nat.lt_succ_of_lt hi))
    have htake : qs.take (n + 1) = qs.take n ++ [qs[n]'hn] := List.take_succ_eq_append_getElem hn
    have hqn : q n = qs[n]'hn := hq n (Nat.lt_succ_self n)
    unfold subsetSumBits at ih ⊢
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hqn, Nat.testBit_or,
      Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih m,
      ih (m - q n), genCoeff_succ]
    by_cases hle : q n ≤ m
    · simp only [hle, ↓reduceIte, true_and]; omega
    · simp only [hle, ↓reduceIte, false_and, or_false, add_zero]

private lemma testBit_true_of_shiftRight_and_eq {b lo len m : ℕ}
    (h : ((b >>> lo) &&& ((1 <<< len) - 1)) = (1 <<< len) - 1)
    (hlo : lo ≤ m) (hhi : m < lo + len) :
    b.testBit m = true := by
  have hk : m - lo < len := by omega
  have hmask : ((1 <<< len) - 1).testBit (m - lo) = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hk
  have hand := congrArg (fun x ↦ x.testBit (m - lo)) h
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true,
    show lo + (m - lo) = m by omega] at hand
  exact hand

private lemma bits_q41_13_c0 :
    (((subsetSumBits (q41Table.take 13)) >>> 122) &&& ((1 <<< 128) - 1)) =
      (1 <<< 128) - 1 := by decide
private lemma bits_q41_13_c1 :
    (((subsetSumBits (q41Table.take 13)) >>> 250) &&& ((1 <<< 128) - 1)) =
      (1 <<< 128) - 1 := by decide
private lemma bits_q41_13_c2 :
    (((subsetSumBits (q41Table.take 13)) >>> 378) &&& ((1 <<< 128) - 1)) =
      (1 <<< 128) - 1 := by decide
private lemma bits_q41_13_c3 :
    (((subsetSumBits (q41Table.take 13)) >>> 506) &&& ((1 <<< 98) - 1)) =
      (1 <<< 98) - 1 := by decide
private lemma bits_q41_13_121 :
    (subsetSumBits (q41Table.take 13)).testBit 121 = false := by decide
private lemma bits_q41_13_604 :
    (subsetSumBits (q41Table.take 13)).testBit 604 = false := by decide
private lemma bits_q41_15_121 :
    (subsetSumBits (q41Table.take 15)).testBit 121 = false := by decide

private lemma bits_q43_12_c0 :
    (((subsetSumBits (q43Table.take 12)) >>> 56) &&& ((1 <<< 128) - 1)) =
      (1 <<< 128) - 1 := by decide
private lemma bits_q43_12_c1 :
    (((subsetSumBits (q43Table.take 12)) >>> 184) &&& ((1 <<< 128) - 1)) =
      (1 <<< 128) - 1 := by decide
private lemma bits_q43_12_c2 :
    (((subsetSumBits (q43Table.take 12)) >>> 312) &&& ((1 <<< 93) - 1)) =
      (1 <<< 93) - 1 := by decide
private lemma bits_q43_12_55 :
    (subsetSumBits (q43Table.take 12)).testBit 55 = false := by decide
private lemma bits_q43_12_405 :
    (subsetSumBits (q43Table.take 12)).testBit 405 = false := by decide

/-- Positivity of `genCoeff (primeModSeq 4 1) 13 m` across the entire interval `[122, 603]`. -/
theorem genCoeff_primeModSeq_four_one_thirteen_pos {m : ℕ} (hm₁ : 122 ≤ m) (hm₂ : m ≤ 603) :
    1 ≤ genCoeff (primeModSeq 4 1) 13 m := by
  rw [← subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q41Table)
    (by simp [q41Table]) (fun i hi ↦ primeModSeq_four_one_eq_table (by omega))]
  by_cases h1 : m < 250
  · exact testBit_true_of_shiftRight_and_eq bits_q41_13_c0 hm₁ (by omega)
  · by_cases h2 : m < 378
    · exact testBit_true_of_shiftRight_and_eq bits_q41_13_c1 (by omega) (by omega)
    · by_cases h3 : m < 506
      · exact testBit_true_of_shiftRight_and_eq bits_q41_13_c2 (by omega) (by omega)
      · exact testBit_true_of_shiftRight_and_eq bits_q41_13_c3 (by omega) (by omega)

/-- Boundary vanishing `γ_{121}(13) = 0` for `primeModSeq 4 1`. -/
theorem genCoeff_primeModSeq_four_one_thirteen_121 :
    genCoeff (primeModSeq 4 1) 13 121 = 0 := by
  by_contra hne
  have h1 : 1 ≤ genCoeff (primeModSeq 4 1) 13 121 := by omega
  have htrue := (subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q41Table)
    (by simp [q41Table]) (fun i hi ↦ primeModSeq_four_one_eq_table (by omega)) 121).mpr h1
  rw [bits_q41_13_121] at htrue
  exact Bool.false_ne_true htrue

/-- Boundary vanishing `γ_{604}(13) = 0` for `primeModSeq 4 1`. -/
theorem genCoeff_primeModSeq_four_one_thirteen_604 :
    genCoeff (primeModSeq 4 1) 13 604 = 0 := by
  by_contra hne
  have h1 : 1 ≤ genCoeff (primeModSeq 4 1) 13 604 := by omega
  have htrue := (subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q41Table)
    (by simp [q41Table]) (fun i hi ↦ primeModSeq_four_one_eq_table (by omega)) 604).mpr h1
  rw [bits_q41_13_604] at htrue
  exact Bool.false_ne_true htrue

/-- Sharpness of the threshold `122`: `121` is not a subset sum of primes congruent to `1` modulo
`4`. -/
theorem notMem_subsetSums_primeModSeq_four_one_121 :
    121 ∉ Nat.subsetSums (primeModSeq 4 1) := by
  intro hmem
  have hpos : 0 < maxGenCoeff (primeModSeq 4 1) 121 :=
    (maxGenCoeff_pos_iff_mem_subsetSums strictMono_primeModSeq_four_one).mpr hmem
  have hlt : 121 < primeModSeq 4 1 14 := by
    rw [primeModSeq_four_one_eq_table (by omega : 14 < 15)]; decide
  rw [maxGenCoeff_eq_of_lt strictMono_primeModSeq_four_one hlt] at hpos
  have hle : genCoeff (primeModSeq 4 1) 14 121 ≤ genCoeff (primeModSeq 4 1) 15 121 :=
    genCoeff_le_of_le (by omega)
  have h1 : 1 ≤ genCoeff (primeModSeq 4 1) 15 121 := by omega
  have htrue := (subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q41Table)
    (by simp [q41Table]) (fun i hi ↦ primeModSeq_four_one_eq_table hi) 121).mpr h1
  rw [bits_q41_15_121] at htrue
  exact Bool.false_ne_true htrue

/-- Positivity of `genCoeff (primeModSeq 4 3) 12 m` across the entire interval `[56, 404]`. -/
theorem genCoeff_primeModSeq_four_three_twelve_pos {m : ℕ} (hm₁ : 56 ≤ m) (hm₂ : m ≤ 404) :
    1 ≤ genCoeff (primeModSeq 4 3) 12 m := by
  rw [← subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q43Table)
    (by simp [q43Table]) (fun i hi ↦ primeModSeq_four_three_eq_table (by omega))]
  by_cases h1 : m < 184
  · exact testBit_true_of_shiftRight_and_eq bits_q43_12_c0 hm₁ (by omega)
  · by_cases h2 : m < 312
    · exact testBit_true_of_shiftRight_and_eq bits_q43_12_c1 (by omega) (by omega)
    · exact testBit_true_of_shiftRight_and_eq bits_q43_12_c2 (by omega) (by omega)

/-- Boundary vanishing `γ_{55}(12) = 0` for `primeModSeq 4 3`. -/
theorem genCoeff_primeModSeq_four_three_twelve_55 :
    genCoeff (primeModSeq 4 3) 12 55 = 0 := by
  by_contra hne
  have h1 : 1 ≤ genCoeff (primeModSeq 4 3) 12 55 := by omega
  have htrue := (subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q43Table)
    (by simp [q43Table]) (fun i hi ↦ primeModSeq_four_three_eq_table (by omega)) 55).mpr h1
  rw [bits_q43_12_55] at htrue
  exact Bool.false_ne_true htrue

/-- Boundary vanishing `γ_{405}(12) = 0` for `primeModSeq 4 3`. -/
theorem genCoeff_primeModSeq_four_three_twelve_405 :
    genCoeff (primeModSeq 4 3) 12 405 = 0 := by
  by_contra hne
  have h1 : 1 ≤ genCoeff (primeModSeq 4 3) 12 405 := by omega
  have htrue := (subsetSumBits_take_testBit_iff_one_le_genCoeff (qs := q43Table)
    (by simp [q43Table]) (fun i hi ↦ primeModSeq_four_three_eq_table (by omega)) 405).mpr h1
  rw [bits_q43_12_405] at htrue
  exact Bool.false_ne_true htrue

/-- Sharpness of the threshold `56`: `55` is not a subset sum of primes congruent to `3` modulo
`4`. -/
theorem notMem_subsetSums_primeModSeq_four_three_55 :
    55 ∉ Nat.subsetSums (primeModSeq 4 3) := by
  intro hmem
  have hpos : 0 < maxGenCoeff (primeModSeq 4 3) 55 :=
    (maxGenCoeff_pos_iff_mem_subsetSums strictMono_primeModSeq_four_three).mpr hmem
  have hlt : 55 < primeModSeq 4 3 8 := by
    rw [primeModSeq_four_three_eq_table (by omega : 8 < 15)]; decide
  rw [maxGenCoeff_eq_of_lt strictMono_primeModSeq_four_three hlt] at hpos
  have hle : genCoeff (primeModSeq 4 3) 8 55 ≤ genCoeff (primeModSeq 4 3) 12 55 :=
    genCoeff_le_of_le (by omega)
  have h0 := genCoeff_primeModSeq_four_three_twelve_55
  omega

/-- Every integer `m ≥ 122` is a sum of a nonempty finite set of distinct prime numbers congruent
to `1` modulo `4`. -/
theorem exists_finset_primes_mod_four_eq_one_sum {m : ℕ} (hm : 122 ≤ m) :
    ∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime ∧ p % 4 = 1) ∧ ∑ p ∈ P, p = m := by
  have hS13 : partialSum (primeModSeq 4 1) 13 = 725 :=
    primeModPartialSum_four_one_eq_table (i := 12) (by omega)
  obtain ⟨P, hPne, hPrange, hPsum⟩ :=
    exists_finset_sum_eq_of_genCoeff_pos (q := primeModSeq 4 1) (k₀ := 122) (n₀ := 13)
      (by simp) strictMono_primeModSeq_four_one (by omega)
      (fun n hn ↦ two_hundred_forty_four_add_le_primeModPartialSum_four_one (by omega))
      (fun r hr₁ hr₂ ↦ genCoeff_primeModSeq_four_one_thirteen_pos hr₁ (by omega)) hm
  refine ⟨P, hPne, fun p hp ↦ ?_, hPsum⟩
  exact mem_primesMod_iff.mp (range_primeModSeq_four_one ▸ hPrange hp)

/-- Every integer `m ≥ 56` is a sum of a nonempty finite set of distinct prime numbers congruent
to `3` modulo `4`. -/
theorem exists_finset_primes_mod_four_eq_three_sum {m : ℕ} (hm : 56 ≤ m) :
    ∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ q % 4 = 3) ∧ ∑ q ∈ Q, q = m := by
  have hS12 : partialSum (primeModSeq 4 3) 12 = 460 :=
    primeModPartialSum_four_three_eq_table (i := 11) (by omega)
  obtain ⟨Q, hQne, hQrange, hQsum⟩ :=
    exists_finset_sum_eq_of_genCoeff_pos (q := primeModSeq 4 3) (k₀ := 56) (n₀ := 12)
      (by simp) strictMono_primeModSeq_four_three (by omega)
      (fun n hn ↦ one_hundred_twelve_add_le_primeModPartialSum_four_three (by omega))
      (fun r hr₁ hr₂ ↦ genCoeff_primeModSeq_four_three_twelve_pos hr₁ (by omega)) hm
  refine ⟨Q, hQne, fun q hq ↦ ?_, hQsum⟩
  exact mem_primesMod_iff.mp (range_primeModSeq_four_three ▸ hQrange hq)

/-- The sequence `primeModSeq 4 1` of primes congruent to `1` modulo `4` is complete. -/
theorem isCompleteSeq_primeModSeq_four_one :
    Nat.IsCompleteSeq (primeModSeq 4 1) := by
  have hS13 : partialSum (primeModSeq 4 1) 13 = 725 :=
    primeModPartialSum_four_one_eq_table (i := 12) (by omega)
  exact isCompleteSeq_of_genCoeff_pos (q := primeModSeq 4 1) (k₀ := 122) (n₀ := 13)
    (by simp) strictMono_primeModSeq_four_one
    (fun n hn ↦ two_hundred_forty_four_add_le_primeModPartialSum_four_one (by omega))
    (fun r hr₁ hr₂ ↦ genCoeff_primeModSeq_four_one_thirteen_pos hr₁ (by omega))

/-- The sequence `primeModSeq 4 1` of primes congruent to `1` modulo `4` is Erdős–Lewin
`d`-complete. -/
theorem isDCompleteSeq_primeModSeq_four_one :
    IsDCompleteSeq (primeModSeq 4 1) :=
  IsDCompleteSeq.of_isCompleteSeq_of_prime isCompleteSeq_primeModSeq_four_one
    strictMono_primeModSeq_four_one.injective primeModSeq_four_one_prime

/-- The sequence `primeModSeq 4 3` of primes congruent to `3` modulo `4` is complete. -/
theorem isCompleteSeq_primeModSeq_four_three :
    Nat.IsCompleteSeq (primeModSeq 4 3) := by
  have hS12 : partialSum (primeModSeq 4 3) 12 = 460 :=
    primeModPartialSum_four_three_eq_table (i := 11) (by omega)
  exact isCompleteSeq_of_genCoeff_pos (q := primeModSeq 4 3) (k₀ := 56) (n₀ := 12)
    (by simp) strictMono_primeModSeq_four_three
    (fun n hn ↦ one_hundred_twelve_add_le_primeModPartialSum_four_three (by omega))
    (fun r hr₁ hr₂ ↦ genCoeff_primeModSeq_four_three_twelve_pos hr₁ (by omega))

/-- The sequence `primeModSeq 4 3` of primes congruent to `3` modulo `4` is Erdős–Lewin
`d`-complete. -/
theorem isDCompleteSeq_primeModSeq_four_three :
    IsDCompleteSeq (primeModSeq 4 3) :=
  IsDCompleteSeq.of_isCompleteSeq_of_prime isCompleteSeq_primeModSeq_four_three
    strictMono_primeModSeq_four_three.injective primeModSeq_four_three_prime

/-! ### 6. Simultaneous Disjoint Odd-Prime Representations -/

/-- Every integer `m ≥ 122` can be written both as a sum of one or more distinct primes congruent
to `1` modulo `4` and as a sum of one or more distinct primes congruent to `3` modulo `4`. -/
theorem exists_primes_mod_four_one_and_three_sum {m : ℕ} (hm : 122 ≤ m) :
    (∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime ∧ p % 4 = 1) ∧ ∑ p ∈ P, p = m) ∧
      (∃ Q : Finset ℕ, Q.Nonempty ∧ (∀ q ∈ Q, q.Prime ∧ q % 4 = 3) ∧ ∑ q ∈ Q, q = m) :=
  ⟨exists_finset_primes_mod_four_eq_one_sum hm,
    exists_finset_primes_mod_four_eq_three_sum (by omega)⟩

/-- Every integer `m ≥ 122` admits two disjoint nonempty finite sets `P` and `Q` of odd prime
numbers (`2 ∉ P`, `2 ∉ Q`) summing to `m`, drawn from `primesMod 4 1` and `primesMod 4 3`
respectively. -/
theorem exists_disjoint_odd_prime_finsets_sum_of_ge_122 {m : ℕ} (hm : 122 ≤ m) :
    ∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      2 ∉ P ∧ 2 ∉ Q ∧ (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
      ∑ p ∈ P, p = m ∧ ∑ q ∈ Q, q = m := by
  obtain ⟨⟨P, hPne, hP, hPsum⟩, ⟨Q, hQne, hQ, hQsum⟩⟩ :=
    exists_primes_mod_four_one_and_three_sum hm
  refine ⟨P, Q, hPne, hQne, Finset.disjoint_left.mpr fun x hxP hxQ ↦ ?_,
    fun h2P ↦ two_notMem_primesMod_four_one (hP 2 h2P),
    fun h2Q ↦ two_notMem_primesMod_four_three (hQ 2 h2Q),
    fun p hp ↦ (hP p hp).1, fun q hq ↦ (hQ q hq).1, hPsum, hQsum⟩
  have h1 := (hP x hxP).2
  have h3 := (hQ x hxQ).2
  omega

end Papers.arxiv_2401_14335
