module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Two classes of
   Hadamard matrices of Goethals-Seidel type", arXiv:2404.14375,
   https://arxiv.org/abs/2404.14375v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.SophieGermain
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Setoid.Partition

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime Chains, Safe-Prime Observations, and Asymptotic Triviality

This module formalizes Section 5 ("Appendix: Prime chains") of Dragomir Ž. Đoković,
*"Two classes of Hadamard matrices of Goethals-Seidel type"* (`arXiv:2404.14375v3`).

Motivated by small prime parameters `v ≡ 3 (mod 4)` for which Hadamard matrices of order `4v`
were historically hard or remain unknown (`v ∈ {23, 107, 167, 179, 223}`), the appendix studies
the dynamical system `σ : Π → Π` on the set `Π` of all prime numbers mapping `p` to `2p + 1`
when `2p + 1` is prime and fixing `p` otherwise:

1. **Safe-prime observations**: A prime `v` satisfies `v ≡ 3 (mod 4)` with `(v - 1) / 2` prime
   if and only if `v` is a safe prime distinct from `5`. Concrete arithmetic certifications are
   proved for `v = 23` (`4 · 23 = 92`), `v = 107` (`4 · 107 = 428`), and `v ∈ {167, 179, 223}`
   (where `167` and `179` are safe primes while `(223 - 1) / 2 = 111 = 3 · 37` is composite).
2. **Prime chains and partition of the primes**: Defining `Π' = {p ∈ Π : (p - 1) / 2 ∉ Π}`,
   `Π'' = {p ∈ Π' : 2p + 1 ∉ Π}`, and the prime chain `Σ_p = {σ^i(p) : i ≥ 0}`, every prime
   `p ≡ 1 (mod 4)` with `p ≠ 5` belongs to `Π'` (since `(p - 1) / 2` is even and composite),
   whence `Π'` is infinite; `Π' ∩ Σ_p = {p}` for every `p ∈ Π'`; the chains `{Σ_p : p ∈ Π'}`
   form a pairwise-disjoint partition of `Π` into finite sets (coinciding with complete
   Cunningham chains of the first kind); and `Σ_p` is trivial (`Σ_p = {p}`) for `p ∈ Π'` if and
   only if `p ∈ Π''`.
3. **Sophie Germain conjecture equivalence**: `Nat.SophieGermainConjecture` holds if and only if
   infinitely many prime chains `Σ_p` (`p ∈ Π'`) are nontrivial.
4. **Counting functions, table values, and unconditional asymptotic triviality**: Defining
   `π_N`, `π'_N`, and `π''_N` directly as the cardinalities of the set of primes `≤ N`, the set
   of prime chains `Σ_p` (`p ∈ Π'`) with head `p ≤ N`, and the subset of trivial prime chains
   among them, we establish their exact equality with `Nat.primeCounting`,
   `Nat.cunninghamHeadCount`, and `Nat.cunninghamTrivialCount`, certify the table rows `e = 1`
   (`N = 11`) and `e = 2` (`N = 101`), and prove unconditionally that
   `lim_{N → ∞} π''_N / π'_N = 1`.

Every declaration in this module is proved under standard Lean axioms.

## Source correspondence

- `main.tex`, Section 5 ("Appendix: Prime chains", lines 641–717):
  - Lines 643–655: `prime_and_mod_four_eq_three_and_div_two_prime_iff`,
    `safePrime_observation_23`, `safePrime_observation_107`, `safePrime_observation_167`,
    `safePrime_observation_179`, `nonSafePrime_observation_223`, `observations_167_179_223`.
  - Lines 657–685: `PrimeSubtype`, `primeSetPi`, `primeChainStep`, `primeHeadSetPiPrime`,
    `trivialHeadSetPiDoublePrime`, `primeChainSigma`, `IsTrivialPrimeChain`,
    `even_div_two_of_mod_four_eq_one`, `div_two_prime_iff_eq_five_of_prime_of_mod_four_eq_one`,
    `mem_primeHeadSetPiPrime_of_prime_of_mod_four_eq_one`, `infinite_primeHeadSetPiPrime`,
    `inter_primeChainSigma_eq_singleton`, `pairwiseDisjoint_primeChainSigma`,
    `biUnion_primeChainSigma_eq_primeSetPi`, `isPartition_primeChainStep_orbits`,
    `isTrivialPrimeChain_iff_mem_trivialHeadSetPiDoublePrime`, `finite_primeChainSigma`.
  - Lines 686–690: `sophieGermainConjecture_iff_infinite_nontrivial_heads`,
    `sophieGermainConjecture_iff_infinite_nontrivial_primeChains`.
  - Lines 693–716: `piCount`, `piPrimeCount`, `piDoublePrimeCount`, `table_row_e_eq_one`,
    `table_row_e_eq_two`, `tendsto_piDoublePrimeCount_div_piPrimeCount`,
    `tendsto_piDoublePrimeCount_div_piPrimeCount_along_gt_ten_pow`.
-/

public section

namespace Papers.arxiv_2404_14375

open Filter PaperLib

/-! ### 1. Safe-Prime Observations for `v ≡ 3 (mod 4)` -/

/-- A natural number `v` is a prime congruent to `3` modulo `4` with `(v - 1) / 2` prime if and
only if `v` is a safe prime distinct from `5`. -/
theorem prime_and_mod_four_eq_three_and_div_two_prime_iff {v : ℕ} :
    (v.Prime ∧ v % 4 = 3 ∧ ((v - 1) / 2).Prime) ↔ Nat.IsSafePrime v ∧ v ≠ 5 := by
  rw [Nat.isSafePrime_iff_odd_and_div_two_prime, Nat.odd_iff]
  refine ⟨fun ⟨hv, hmod, hdiv⟩ ↦ ⟨⟨hv, by omega, hdiv⟩, by omega⟩,
    fun ⟨⟨hv, hodd, hdiv⟩, hne5⟩ ↦ ⟨hv, ?_, hdiv⟩⟩
  rcases ((v - 1) / 2).even_or_odd with heven | hodd_q
  · rcases hdiv.eq_two_or_odd' with h2 | hq_odd
    · omega
    · exact ((Nat.not_even_iff_odd.mpr hq_odd) heven).elim
  · rw [Nat.odd_iff] at hodd_q
    omega

/-- Every prime `v ≡ 3 (mod 4)` such that `(v - 1) / 2` is prime is a safe prime. -/
theorem isSafePrime_of_prime_of_mod_four_eq_three_of_div_two_prime {v : ℕ}
    (hv : v.Prime) (hmod : v % 4 = 3) (hdiv : ((v - 1) / 2).Prime) :
    Nat.IsSafePrime v :=
  (prime_and_mod_four_eq_three_and_div_two_prime_iff.mp ⟨hv, hmod, hdiv⟩).1

/-- `23` is a safe prime (`(23 - 1) / 2 = 11`). -/
theorem isSafePrime_23 : Nat.IsSafePrime 23 := Nat.isSafePrime_twentyThree

/-- `107` is a safe prime (`(107 - 1) / 2 = 53`). -/
theorem isSafePrime_107 : Nat.IsSafePrime 107 := by
  rw [Nat.isSafePrime_iff_odd_and_div_two_prime, Nat.odd_iff]
  norm_num

/-- `167` is a safe prime (`(167 - 1) / 2 = 83`). -/
theorem isSafePrime_167 : Nat.IsSafePrime 167 := by
  rw [Nat.isSafePrime_iff_odd_and_div_two_prime, Nat.odd_iff]
  norm_num

/-- `179` is a safe prime (`(179 - 1) / 2 = 89`). -/
theorem isSafePrime_179 : Nat.IsSafePrime 179 := by
  rw [Nat.isSafePrime_iff_odd_and_div_two_prime, Nat.odd_iff]
  norm_num

/-- `223` is not a safe prime (`(223 - 1) / 2 = 111 = 3 * 37` is composite). -/
theorem not_isSafePrime_223 : ¬ Nat.IsSafePrime 223 := by
  rw [Nat.isSafePrime_iff_odd_and_div_two_prime]
  norm_num

/-- Arithmetic verification for `v = 23` (`4 * 23 = 92`, `23 ≡ 3 (mod 4)`, `(23 - 1) / 2 = 11`
prime). -/
theorem safePrime_observation_23 :
    Nat.Prime 23 ∧ 23 % 4 = 3 ∧ ((23 - 1) / 2).Prime ∧ Nat.IsSafePrime 23 ∧ 4 * 23 = 92 :=
  ⟨by norm_num, by norm_num, by norm_num, isSafePrime_23, by norm_num⟩

/-- Arithmetic verification for `v = 107` (`4 * 107 = 428`, `107 ≡ 3 (mod 4)`,
`(107 - 1) / 2 = 53` prime). -/
theorem safePrime_observation_107 :
    Nat.Prime 107 ∧ 107 % 4 = 3 ∧ ((107 - 1) / 2).Prime ∧ Nat.IsSafePrime 107 ∧ 4 * 107 = 428 :=
  ⟨by norm_num, by norm_num, by norm_num, isSafePrime_107, by norm_num⟩

/-- Arithmetic verification for `v = 167` (`167 ≡ 3 (mod 4)` and `(167 - 1) / 2 = 83` prime). -/
theorem safePrime_observation_167 :
    Nat.Prime 167 ∧ 167 % 4 = 3 ∧ (167 - 1) / 2 = 83 ∧ ((167 - 1) / 2).Prime ∧
      Nat.IsSafePrime 167 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, isSafePrime_167⟩

/-- Arithmetic verification for `v = 179` (`179 ≡ 3 (mod 4)` and `(179 - 1) / 2 = 89` prime). -/
theorem safePrime_observation_179 :
    Nat.Prime 179 ∧ 179 % 4 = 3 ∧ (179 - 1) / 2 = 89 ∧ ((179 - 1) / 2).Prime ∧
      Nat.IsSafePrime 179 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, isSafePrime_179⟩

/-- Arithmetic verification for `v = 223` (`223 ≡ 3 (mod 4)`, while `(223 - 1) / 2 = 3 * 37` is
composite). -/
theorem nonSafePrime_observation_223 :
    Nat.Prime 223 ∧ 223 % 4 = 3 ∧ (223 - 1) / 2 = 3 * 37 ∧ ¬ ((223 - 1) / 2).Prime ∧
      ¬ Nat.IsSafePrime 223 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, not_isSafePrime_223⟩

/-- Combined verification for `{167, 179, 223}`: all three satisfy `v < 250`, `v.Prime`, and
`v ≡ 3 (mod 4)`, with `167` and `179` safe primes and `223` not a safe prime. -/
theorem observations_167_179_223 :
    (∀ v ∈ ({167, 179, 223} : Set ℕ), v < 250 ∧ v.Prime ∧ v % 4 = 3) ∧
      Nat.IsSafePrime 167 ∧ Nat.IsSafePrime 179 ∧ ¬ Nat.IsSafePrime 223 := by
  refine ⟨?_, isSafePrime_167, isSafePrime_179, not_isSafePrime_223⟩
  rintro v (rfl | rfl | rfl) <;> norm_num

/-! ### 2. The Prime Map `σ : Π → Π`, Sets `Π'` and `Π''`, and Prime Chains `Σ_p` -/

/-- Subtype carrier `Π = {p : ℕ // p.Prime}` of all prime natural numbers. -/
abbrev PrimeSubtype : Type := {p : ℕ // p.Prime}

/-- Set `Π` of all prime natural numbers. -/
def primeSetPi : Set ℕ := {p : ℕ | p.Prime}

/-- Definitional expansion of `primeSetPi`. -/
theorem primeSetPi_def : primeSetPi = {p : ℕ | p.Prime} := (rfl)

/-- Membership characterization for `primeSetPi`. -/
@[simp, grind =] theorem mem_primeSetPi_iff {p : ℕ} : p ∈ primeSetPi ↔ p.Prime := Iff.rfl

/-- The prime-chain step map `σ : Π → Π` sending `p` to `2 * p + 1` when `2 * p + 1` is prime
and fixing `p` otherwise. -/
def primeChainStep (p : PrimeSubtype) : PrimeSubtype :=
  if h : (2 * p.val + 1).Prime then ⟨2 * p.val + 1, h⟩ else p

/-- Definitional expansion of `primeChainStep`. -/
theorem primeChainStep_def (p : PrimeSubtype) :
    primeChainStep p = if h : (2 * p.val + 1).Prime then ⟨2 * p.val + 1, h⟩ else p := (rfl)

/-- The underlying natural number of `primeChainStep p` agrees with `Nat.cunninghamStep p.val`. -/
@[simp, grind =] theorem val_primeChainStep (p : PrimeSubtype) :
    (primeChainStep p).val = Nat.cunninghamStep p.val := by
  rw [primeChainStep_def, Nat.cunninghamStep_def]
  split_ifs <;> rfl

/-- When `2 * p + 1` is prime, `primeChainStep` advances `p` to `2 * p + 1`. -/
theorem primeChainStep_of_prime {p : PrimeSubtype} (h : (2 * p.val + 1).Prime) :
    primeChainStep p = ⟨2 * p.val + 1, h⟩ := by
  ext
  rw [val_primeChainStep, Nat.cunninghamStep_of_prime h]

/-- When `2 * p + 1` is composite, `primeChainStep` fixes `p`. -/
theorem primeChainStep_of_not_prime {p : PrimeSubtype} (h : ¬ (2 * p.val + 1).Prime) :
    primeChainStep p = p := by
  ext
  rw [val_primeChainStep, Nat.cunninghamStep_of_not_prime h]

/-- Iterating `primeChainStep` on `PrimeSubtype` commutes with `Nat.cunninghamStep` on `ℕ`. -/
theorem val_iterate_primeChainStep (p : PrimeSubtype) :
    ∀ i : ℕ, (primeChainStep^[i] p).val = Nat.cunninghamStep^[i] p.val
  | 0 => rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', val_primeChainStep,
        val_iterate_primeChainStep p i]

/-- Set `Π' = {p ∈ Π : (p - 1) / 2 ∉ Π}` of prime-chain heads (Cunningham heads). -/
def primeHeadSetPiPrime : Set ℕ := {p : ℕ | Nat.IsCunninghamHead p}

/-- Definitional expansion of `primeHeadSetPiPrime`. -/
theorem primeHeadSetPiPrime_def : primeHeadSetPiPrime = {p : ℕ | Nat.IsCunninghamHead p} := (rfl)

/-- Membership characterization for `primeHeadSetPiPrime`. -/
@[simp, grind =] theorem mem_primeHeadSetPiPrime_iff {p : ℕ} :
    p ∈ primeHeadSetPiPrime ↔ Nat.IsCunninghamHead p := Iff.rfl

/-- Every element of `primeHeadSetPiPrime` belongs to `primeSetPi`. -/
theorem primeHeadSetPiPrime_subset_primeSetPi : primeHeadSetPiPrime ⊆ primeSetPi :=
  fun _ hp ↦ (mem_primeHeadSetPiPrime_iff.mp hp).prime

/-- Exact rational-quotient characterization `Π' = {p ∈ Π : (p - 1) / 2 ∉ Π}`. -/
theorem primeHeadSetPiPrime_eq_rat_div :
    primeHeadSetPiPrime =
      {p ∈ primeSetPi | ¬ ∃ q ∈ primeSetPi, ((p : ℚ) - 1) / 2 = (q : ℚ)} := by
  ext p
  simp only [mem_primeHeadSetPiPrime_iff, Nat.isCunninghamHead_def, Nat.isSafePrime_def,
    Set.mem_ofPred_eq, mem_primeSetPi_iff]
  refine ⟨fun ⟨hp, hns⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hnq⟩ ↦ ⟨hp, ?_⟩⟩
  · rintro ⟨q, hq, hrat⟩
    refine hns ⟨hp, q, hq, ?_⟩
    have hmul : (p : ℚ) - 1 = (q : ℚ) * 2 := (div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)).mp hrat
    have hpq : (p : ℚ) = (2 * q + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast hpq
  · rintro ⟨_, q, hq, rfl⟩
    refine hnq ⟨q, hq, ?_⟩
    push_cast
    ring

/-- Natural-division characterization `Π' = {p ∈ Π : ¬ ((p - 1) / 2).Prime}`. -/
theorem primeHeadSetPiPrime_eq_not_div_two_prime :
    primeHeadSetPiPrime = {p ∈ primeSetPi | ¬ ((p - 1) / 2).Prime} := by
  ext p
  simp only [mem_primeHeadSetPiPrime_iff, Nat.isCunninghamHead_def,
    Nat.isSafePrime_iff_odd_and_div_two_prime, Set.mem_ofPred_eq, mem_primeSetPi_iff]
  refine ⟨fun ⟨hp, hns⟩ ↦ ⟨hp, fun hdiv ↦ hns ⟨hp, ?_, hdiv⟩⟩,
    fun ⟨hp, hndiv⟩ ↦ ⟨hp, fun ⟨_, _, hdiv⟩ ↦ hndiv hdiv⟩⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · norm_num at hdiv
  · exact hodd

/-- Set `Π'' = {p ∈ Π' : 2p + 1 ∉ Π}` of trivial prime-chain heads. -/
def trivialHeadSetPiDoublePrime : Set ℕ :=
  {p : ℕ | Nat.IsCunninghamHead p ∧ ¬ Nat.IsSophieGermainPrime p}

/-- Definitional expansion of `trivialHeadSetPiDoublePrime`. -/
theorem trivialHeadSetPiDoublePrime_def :
    trivialHeadSetPiDoublePrime =
      {p : ℕ | Nat.IsCunninghamHead p ∧ ¬ Nat.IsSophieGermainPrime p} := (rfl)

/-- Membership characterization for `trivialHeadSetPiDoublePrime`. -/
@[simp, grind =] theorem mem_trivialHeadSetPiDoublePrime_iff {p : ℕ} :
    p ∈ trivialHeadSetPiDoublePrime ↔
      Nat.IsCunninghamHead p ∧ ¬ Nat.IsSophieGermainPrime p := Iff.rfl

/-- Exact characterization `Π'' = {p ∈ Π' : 2 * p + 1 ∉ Π}`. -/
theorem trivialHeadSetPiDoublePrime_eq :
    trivialHeadSetPiDoublePrime = {p ∈ primeHeadSetPiPrime | 2 * p + 1 ∉ primeSetPi} := by
  ext p
  simp only [mem_trivialHeadSetPiDoublePrime_iff, Set.mem_ofPred_eq, mem_primeHeadSetPiPrime_iff,
    mem_primeSetPi_iff, Nat.isSophieGermainPrime_def]
  exact ⟨fun ⟨hp, hnsg⟩ ↦ ⟨hp, fun h2 ↦ hnsg ⟨hp.prime, h2⟩⟩,
    fun ⟨hp, hn2⟩ ↦ ⟨hp, fun ⟨_, h2⟩ ↦ hn2 h2⟩⟩

/-- Every element of `trivialHeadSetPiDoublePrime` belongs to `primeHeadSetPiPrime`. -/
theorem trivialHeadSetPiDoublePrime_subset_primeHeadSetPiPrime :
    trivialHeadSetPiDoublePrime ⊆ primeHeadSetPiPrime :=
  fun _ hp ↦ (mem_trivialHeadSetPiDoublePrime_iff.mp hp).1

/-- The prime chain `Σ_p = {σ^i(p) : i ≥ 0}` starting at `p`. -/
def primeChainSigma (p : ℕ) : Set ℕ := Nat.cunninghamChain p

/-- Definitional expansion of `primeChainSigma` as `Nat.cunninghamChain`. -/
theorem primeChainSigma_def (p : ℕ) : primeChainSigma p = Nat.cunninghamChain p := (rfl)

/-- Membership in `primeChainSigma p` holds iff `q` is an iterate `Nat.cunninghamStep^[i] p`. -/
@[simp, grind =] theorem mem_primeChainSigma_iff {p q : ℕ} :
    q ∈ primeChainSigma p ↔ ∃ i : ℕ, Nat.cunninghamStep^[i] p = q := by
  rw [primeChainSigma_def, Nat.cunninghamChain_def, Set.mem_range]

/-- For every prime `p : PrimeSubtype`, `primeChainSigma p.val` is the orbit
`{(primeChainStep^[i] p).val : i ≥ 0}`. -/
theorem primeChainSigma_eq_range_primeChainStep (p : PrimeSubtype) :
    primeChainSigma p.val = Set.range (fun i : ℕ ↦ (primeChainStep^[i] p).val) := by
  ext q
  simp only [mem_primeChainSigma_iff, Set.mem_range, val_iterate_primeChainStep]

/-- Every `p` belongs to `primeChainSigma p`. -/
theorem self_mem_primeChainSigma (p : ℕ) : p ∈ primeChainSigma p :=
  mem_primeChainSigma_iff.mpr ⟨0, rfl⟩

/-- Every prime chain `primeChainSigma p` is nonempty. -/
theorem primeChainSigma_nonempty (p : ℕ) : (primeChainSigma p).Nonempty :=
  ⟨p, self_mem_primeChainSigma p⟩

/-- Explicit evaluation `Σ_2 = {2, 5, 11, 23, 47}`. -/
theorem primeChainSigma_two_eq : primeChainSigma 2 = {2, 5, 11, 23, 47} := by
  rw [primeChainSigma_def]
  exact Nat.cunninghamChain_two_eq

/-- Explicit evaluation `Σ_3 = {3, 7}`. -/
theorem primeChainSigma_three_eq : primeChainSigma 3 = {3, 7} := by
  have hs0 : Nat.cunninghamStep^[0] 3 = 3 := rfl
  have hs1 : Nat.cunninghamStep^[1] 3 = 7 := by
    rw [Function.iterate_one]
    exact Nat.cunninghamStep_of_prime (by norm_num)
  have hge1 : ∀ k : ℕ, Nat.cunninghamStep^[1 + k] 3 = 7 := by
    intro k
    induction k with
    | zero => exact hs1
    | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih]
      exact Nat.cunninghamStep_of_not_prime (by norm_num)
  ext q
  simp only [mem_primeChainSigma_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inl hs0
    | succ k => rw [add_comm]; exact Or.inr (hge1 k)
  · rintro (rfl | rfl)
    · exact ⟨0, hs0⟩
    · exact ⟨1, hs1⟩

/-- A prime chain `Σ_p` is *trivial* if `Σ_p = {p}`. -/
def IsTrivialPrimeChain (p : ℕ) : Prop := primeChainSigma p = {p}

/-- Definitional expansion of `IsTrivialPrimeChain`. -/
theorem isTrivialPrimeChain_def (p : ℕ) :
    IsTrivialPrimeChain p = (primeChainSigma p = {p}) := (rfl)

/-- Characterization of `IsTrivialPrimeChain p` as `primeChainSigma p = {p}`. -/
@[simp, grind =] theorem isTrivialPrimeChain_iff {p : ℕ} :
    IsTrivialPrimeChain p ↔ primeChainSigma p = {p} := Iff.rfl

/-- If `p ≡ 1 (mod 4)`, then `(p - 1) / 2` is even. -/
theorem even_div_two_of_mod_four_eq_one {p : ℕ} (hmod : p % 4 = 1) :
    Even ((p - 1) / 2) := by
  refine ⟨(p - 1) / 4, ?_⟩
  omega

/-- For a prime `p ≡ 1 (mod 4)`, `(p - 1) / 2` is prime if and only if `p = 5`. -/
theorem div_two_prime_iff_eq_five_of_prime_of_mod_four_eq_one {p : ℕ}
    (hp : p.Prime) (hmod : p % 4 = 1) :
    ((p - 1) / 2).Prime ↔ p = 5 := by
  refine ⟨fun hdiv ↦ ?_, fun hp5 ↦ by subst hp5; norm_num⟩
  have heven : Even ((p - 1) / 2) := even_div_two_of_mod_four_eq_one hmod
  rcases hdiv.eq_two_or_odd' with h2 | hodd
  · omega
  · exact ((Nat.not_even_iff_odd.mpr hodd) heven).elim

/-- Every prime `p ≡ 1 (mod 4)` with `p ≠ 5` belongs to `Π'`. -/
theorem mem_primeHeadSetPiPrime_of_prime_of_mod_four_eq_one {p : ℕ}
    (hp : p ∈ primeSetPi) (hmod : p % 4 = 1) (hne : p ≠ 5) :
    p ∈ primeHeadSetPiPrime := by
  rw [primeHeadSetPiPrime_eq_not_div_two_prime]
  exact ⟨hp, fun hdiv ↦ hne
    ((div_two_prime_iff_eq_five_of_prime_of_mod_four_eq_one hp hmod).mp hdiv)⟩

/-- The set `Π'` of prime-chain heads is infinite. -/
theorem infinite_primeHeadSetPiPrime : primeHeadSetPiPrime.Infinite := by
  rw [primeHeadSetPiPrime_def]
  exact Nat.infinite_setOf_isCunninghamHead

/-- For every head `p ∈ Π'`, `Π' ∩ Σ_p = {p}`. -/
theorem inter_primeChainSigma_eq_singleton {p : ℕ} (hp : p ∈ primeHeadSetPiPrime) :
    primeHeadSetPiPrime ∩ primeChainSigma p = {p} := by
  rw [primeHeadSetPiPrime_def, primeChainSigma_def]
  exact (mem_primeHeadSetPiPrime_iff.mp hp).inter_cunninghamChain_eq_singleton

/-- The map `p ↦ Σ_p` is injective on `Π'`. -/
theorem injOn_primeChainSigma_primeHeadSetPiPrime :
    Set.InjOn primeChainSigma primeHeadSetPiPrime := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hsing : ({p₁} : Set ℕ) = {p₂} := by
    rw [← inter_primeChainSigma_eq_singleton hp₁, ← inter_primeChainSigma_eq_singleton hp₂, heq]
  exact Set.singleton_eq_singleton_iff.mp hsing

/-- For every prime `p ∈ Π`, `Σ_p ⊆ Π`. -/
theorem primeChainSigma_subset_primeSetPi {p : ℕ} (hp : p ∈ primeSetPi) :
    primeChainSigma p ⊆ primeSetPi := by
  rw [primeChainSigma_def, primeSetPi_def]
  exact Nat.cunninghamChain_subset_primes hp

/-- Prime chains `Σ_p` indexed by distinct heads `p ∈ Π'` are pairwise disjoint. -/
theorem pairwiseDisjoint_primeChainSigma :
    primeHeadSetPiPrime.PairwiseDisjoint primeChainSigma := by
  intro p₁ hp₁ p₂ hp₂ hne
  change Disjoint (primeChainSigma p₁) (primeChainSigma p₂)
  by_contra hnd
  rw [primeChainSigma_def, primeChainSigma_def] at hnd
  exact hne (Nat.eq_of_isCunninghamHead_of_not_disjoint hp₁ hp₂ hnd)

/-- The union of all prime chains `Σ_p` over `p ∈ Π'` equals the set `Π` of all primes. -/
theorem biUnion_primeChainSigma_eq_primeSetPi :
    (⋃ p ∈ primeHeadSetPiPrime, primeChainSigma p) = primeSetPi := by
  simpa only [primeHeadSetPiPrime_def, primeChainSigma_def, primeSetPi_def] using
    Nat.biUnion_cunninghamChain_eq_primes

/-- Set-partition formulation on `Π`: the `primeChainStep`-orbits generated by heads in `Π'`
form a `Setoid.IsPartition` of `PrimeSubtype`. -/
theorem isPartition_primeChainStep_orbits :
    Setoid.IsPartition
      {S : Set PrimeSubtype |
        ∃ p : PrimeSubtype, p.val ∈ primeHeadSetPiPrime ∧
          Set.range (fun i : ℕ ↦ primeChainStep^[i] p) = S} := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro S₁ ⟨p₁, hp₁, rfl⟩ S₂ ⟨p₂, hp₂, rfl⟩ hne
    change Disjoint (Set.range fun i : ℕ ↦ primeChainStep^[i] p₁)
      (Set.range fun i : ℕ ↦ primeChainStep^[i] p₂)
    rw [Set.disjoint_left]
    rintro q ⟨i, rfl⟩ ⟨j, hj⟩
    apply hne
    have hnd : ¬ Disjoint (primeChainSigma p₁.val) (primeChainSigma p₂.val) :=
      Set.not_disjoint_iff.mpr ⟨(primeChainStep^[i] p₁).val,
        (primeChainSigma_eq_range_primeChainStep p₁).symm ▸ ⟨i, rfl⟩,
        (primeChainSigma_eq_range_primeChainStep p₂).symm ▸ ⟨j, congrArg Subtype.val hj⟩⟩
    have hp_eq : p₁ = p₂ := Subtype.ext (by
      by_contra hval
      exact hnd (pairwiseDisjoint_primeChainSigma hp₁ hp₂ hval))
    rw [hp_eq]
  · intro q
    obtain ⟨p, hp, hmem⟩ := Nat.exists_isCunninghamHead_mem_cunninghamChain q.2
    let p' : PrimeSubtype := ⟨p, hp.prime⟩
    rw [Nat.cunninghamChain_def, Set.mem_range] at hmem
    rcases hmem with ⟨i, hi⟩
    refine ⟨Set.range (fun k : ℕ ↦ primeChainStep^[k] p'), ⟨p', hp, rfl⟩, i, ?_⟩
    ext
    rw [val_iterate_primeChainStep]
    exact hi
  · rintro ⟨p, _, hemp⟩
    have h0 : p ∈ (∅ : Set PrimeSubtype) := hemp ▸ ⟨0, rfl⟩
    exact h0

/-- For every head `p ∈ Π'`, `Σ_p` is trivial if and only if `p` is not a Sophie Germain prime. -/
theorem isTrivialPrimeChain_iff_not_isSophieGermainPrime {p : ℕ}
    (hp : p ∈ primeHeadSetPiPrime) :
    IsTrivialPrimeChain p ↔ ¬ Nat.IsSophieGermainPrime p := by
  rw [isTrivialPrimeChain_iff, primeChainSigma_def]
  exact (mem_primeHeadSetPiPrime_iff.mp hp).cunninghamChain_eq_singleton_iff

/-- For every head `p ∈ Π'`, `Σ_p` is trivial if and only if `p ∈ Π''`. -/
theorem isTrivialPrimeChain_iff_mem_trivialHeadSetPiDoublePrime {p : ℕ}
    (hp : p ∈ primeHeadSetPiPrime) :
    IsTrivialPrimeChain p ↔ p ∈ trivialHeadSetPiDoublePrime := by
  rw [isTrivialPrimeChain_iff_not_isSophieGermainPrime hp, mem_trivialHeadSetPiDoublePrime_iff]
  exact ⟨fun hnsg ↦ ⟨hp, hnsg⟩, fun ⟨_, hnsg⟩ ↦ hnsg⟩

/-- Every prime `p ∈ Π` generates a finite prime chain `Σ_p`. -/
theorem finite_primeChainSigma_of_mem_primeSetPi {p : ℕ} (hp : p ∈ primeSetPi) :
    (primeChainSigma p).Finite := by
  rw [primeChainSigma_def]
  exact hp.finite_cunninghamChain

/-- Every prime chain `Σ_p` (`p ∈ Π'`) is a finite set. -/
theorem finite_primeChainSigma {p : ℕ} (hp : p ∈ primeHeadSetPiPrime) :
    (primeChainSigma p).Finite :=
  finite_primeChainSigma_of_mem_primeSetPi (primeHeadSetPiPrime_subset_primeSetPi hp)

/-! ### 3. Sophie Germain Primes and Infinitely Many Nontrivial Prime Chains -/

/-- `Nat.SophieGermainConjecture` holds if and only if infinitely many heads `p ∈ Π'` generate
nontrivial prime chains. -/
theorem sophieGermainConjecture_iff_infinite_nontrivial_heads :
    Nat.SophieGermainConjecture ↔
      {p : ℕ | p ∈ primeHeadSetPiPrime ∧ ¬ IsTrivialPrimeChain p}.Infinite := by
  simpa only [mem_primeHeadSetPiPrime_iff, isTrivialPrimeChain_iff, primeChainSigma_def] using
    Nat.sophieGermainConjecture_iff_infinite_nontrivial_cunninghamChain

/-- `Nat.SophieGermainConjecture` holds if and only if the family of nontrivial prime chains
`{Σ_p : p ∈ Π' ∧ Σ_p ≠ {p}}` is infinite. -/
theorem sophieGermainConjecture_iff_infinite_nontrivial_primeChains :
    Nat.SophieGermainConjecture ↔
      {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, ¬ IsTrivialPrimeChain p ∧
        primeChainSigma p = S}.Infinite := by
  rw [sophieGermainConjecture_iff_infinite_nontrivial_heads]
  have himg : primeChainSigma '' {p : ℕ | p ∈ primeHeadSetPiPrime ∧ ¬ IsTrivialPrimeChain p} =
      {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, ¬ IsTrivialPrimeChain p ∧
        primeChainSigma p = S} := by
    ext S
    simp only [Set.mem_image, Set.mem_ofPred_eq, and_assoc]
  have hinj : Set.InjOn primeChainSigma
      {p : ℕ | p ∈ primeHeadSetPiPrime ∧ ¬ IsTrivialPrimeChain p} :=
    injOn_primeChainSigma_primeHeadSetPiPrime.mono fun _ hp ↦ hp.1
  rw [← himg]
  exact (Set.infinite_image_iff hinj).symm

/-- Dickson's conjecture implies the infinitude of nontrivial prime chains. -/
theorem infinite_nontrivial_primeChains_of_dicksonConjecture
    (h : PrimeTuples.DicksonConjecture) :
    {p : ℕ | p ∈ primeHeadSetPiPrime ∧ ¬ IsTrivialPrimeChain p}.Infinite :=
  sophieGermainConjecture_iff_infinite_nontrivial_heads.mp h.sophieGermainConjecture

/-! ### 4. Counting Functions `π_N`, `π'_N`, `π''_N`, Table Certification, and Asymptotic Limit -/

/-- Number `π_N` of primes `≤ N`. -/
noncomputable def piCount (N : ℕ) : ℕ :=
  {p : ℕ | p ∈ primeSetPi ∧ p ≤ N}.ncard

/-- Definitional expansion of `piCount`. -/
theorem piCount_def (N : ℕ) :
    piCount N = {p : ℕ | p ∈ primeSetPi ∧ p ≤ N}.ncard := (rfl)

/-- Number `π'_N` of prime chains `Σ_p` (`p ∈ Π'`) with head `p ≤ N`. -/
noncomputable def piPrimeCount (N : ℕ) : ℕ :=
  {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ primeChainSigma p = S}.ncard

/-- Definitional expansion of `piPrimeCount`. -/
theorem piPrimeCount_def (N : ℕ) :
    piPrimeCount N =
      {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ primeChainSigma p = S}.ncard := (rfl)

/-- Number `π''_N` of prime chains `Σ_p` (`p ∈ Π'`) with head `p ≤ N` that are also trivial. -/
noncomputable def piDoublePrimeCount (N : ℕ) : ℕ :=
  {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ IsTrivialPrimeChain p ∧
    primeChainSigma p = S}.ncard

/-- Definitional expansion of `piDoublePrimeCount`. -/
theorem piDoublePrimeCount_def (N : ℕ) :
    piDoublePrimeCount N =
      {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ IsTrivialPrimeChain p ∧
        primeChainSigma p = S}.ncard := (rfl)

/-- Finiteness of the set of prime chains `Σ_p` with `p ∈ Π'` and `p ≤ N`. -/
theorem finite_primeChains_head_le (N : ℕ) :
    {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ primeChainSigma p = S}.Finite := by
  refine ((Set.finite_le_nat N).image primeChainSigma).subset ?_
  rintro S ⟨p, _, hpN, rfl⟩
  exact ⟨p, hpN, rfl⟩

/-- Finiteness of the set of trivial prime chains `Σ_p` with `p ∈ Π'` and `p ≤ N`. -/
theorem finite_trivialPrimeChains_head_le (N : ℕ) :
    {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ IsTrivialPrimeChain p ∧
      primeChainSigma p = S}.Finite :=
  (finite_primeChains_head_le N).subset fun _ ⟨p, hp, hpN, _, hS⟩ ↦ ⟨p, hp, hpN, hS⟩

/-- Exact agreement of `piCount N` with `Nat.primeCounting N`. -/
@[simp, grind =] theorem piCount_eq_primeCounting (N : ℕ) :
    piCount N = Nat.primeCounting N := by
  rw [piCount_def, ← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, mem_primeSetPi_iff, Finset.mem_coe, Nat.mem_primesLE, and_comm]

/-- Exact agreement of `piPrimeCount N` (counting chains `Σ_p` with head `p ≤ N`) with
`Nat.cunninghamHeadCount N`. -/
@[simp, grind =] theorem piPrimeCount_eq_cunninghamHeadCount (N : ℕ) :
    piPrimeCount N = Nat.cunninghamHeadCount N := by
  rw [piPrimeCount_def, ← Nat.card_coe_set_eq]
  have himg : {S : Set ℕ | ∃ p ∈ primeHeadSetPiPrime, p ≤ N ∧ primeChainSigma p = S} =
      primeChainSigma '' (((Finset.Icc 1 N).filter Nat.IsCunninghamHead : Finset ℕ) : Set ℕ) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, mem_primeHeadSetPiPrime_iff]
    refine ⟨fun ⟨p, hp, hpN, hS⟩ ↦ ⟨p, ⟨⟨hp.prime.pos, hpN⟩, hp⟩, hS⟩,
      fun ⟨p, ⟨⟨_, hpN⟩, hp⟩, hS⟩ ↦ ⟨p, hp, hpN, hS⟩⟩
  rw [himg, Nat.card_image_of_injOn, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.cunninghamHeadCount_def]
  refine injOn_primeChainSigma_primeHeadSetPiPrime.mono fun p hp ↦ ?_
  exact (Finset.mem_filter.mp hp).2

/-- Chain-count formulation of `piDoublePrimeCount N` indexed directly by `Π''`. -/
theorem piDoublePrimeCount_eq_ncard_trivialHeadSet (N : ℕ) :
    piDoublePrimeCount N =
      {S : Set ℕ | ∃ p ∈ trivialHeadSetPiDoublePrime, p ≤ N ∧ primeChainSigma p = S}.ncard := by
  rw [piDoublePrimeCount_def]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp, hpN, htriv, hS⟩ ↦
      ⟨p, (isTrivialPrimeChain_iff_mem_trivialHeadSetPiDoublePrime hp).mp htriv, hpN, hS⟩,
    fun ⟨p, hp2, hpN, hS⟩ ↦
      ⟨p, trivialHeadSetPiDoublePrime_subset_primeHeadSetPiPrime hp2, hpN,
        (isTrivialPrimeChain_iff_mem_trivialHeadSetPiDoublePrime
          (trivialHeadSetPiDoublePrime_subset_primeHeadSetPiPrime hp2)).mpr hp2, hS⟩⟩

/-- Exact agreement of `piDoublePrimeCount N` with `Nat.cunninghamTrivialCount N`. -/
@[simp, grind =] theorem piDoublePrimeCount_eq_cunninghamTrivialCount (N : ℕ) :
    piDoublePrimeCount N = Nat.cunninghamTrivialCount N := by
  rw [piDoublePrimeCount_eq_ncard_trivialHeadSet, ← Nat.card_coe_set_eq]
  let F : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun p ↦ Nat.IsCunninghamHead p ∧ ¬ Nat.IsSophieGermainPrime p)
  have himg : {S : Set ℕ | ∃ p ∈ trivialHeadSetPiDoublePrime, p ≤ N ∧ primeChainSigma p = S} =
      primeChainSigma '' (F : Set ℕ) := by
    ext S
    simp only [F, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, mem_trivialHeadSetPiDoublePrime_iff]
    refine ⟨fun ⟨p, hp, hpN, hS⟩ ↦ ⟨p, ⟨⟨hp.1.prime.pos, hpN⟩, hp⟩, hS⟩,
      fun ⟨p, ⟨⟨_, hpN⟩, hp⟩, hS⟩ ↦ ⟨p, hp, hpN, hS⟩⟩
  rw [himg, Nat.card_image_of_injOn, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.cunninghamTrivialCount_def]
  refine injOn_primeChainSigma_primeHeadSetPiPrime.mono fun p hp ↦ ?_
  exact (Finset.mem_filter.mp hp).2.1

/-- For every `N ≥ 2`, `0 < piPrimeCount N` (non-vanishing denominator guard). -/
theorem pos_piPrimeCount {N : ℕ} (hN : 2 ≤ N) : 0 < piPrimeCount N := by
  rw [piPrimeCount_eq_cunninghamHeadCount]
  exact Nat.pos_cunninghamHeadCount hN

/-- Every trivial prime chain with head `≤ N` is a prime chain with head `≤ N`:
`π''_N ≤ π'_N`. -/
theorem piDoublePrimeCount_le_piPrimeCount (N : ℕ) :
    piDoublePrimeCount N ≤ piPrimeCount N := by
  rw [piDoublePrimeCount_eq_cunninghamTrivialCount, piPrimeCount_eq_cunninghamHeadCount]
  exact Nat.cunninghamTrivialCount_le_cunninghamHeadCount N

/-- Every prime-chain head `≤ N` is a prime `≤ N`: `π'_N ≤ π_N`. -/
theorem piPrimeCount_le_piCount (N : ℕ) :
    piPrimeCount N ≤ piCount N := by
  rw [piPrimeCount_eq_cunninghamHeadCount, piCount_eq_primeCounting,
    Nat.cunninghamHeadCount_def, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hhead⟩
  exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hIcc).2, hhead.prime⟩

/-- Every nontrivial prime-chain head `≤ N` is a Sophie Germain prime `≤ N`. -/
theorem piPrimeCount_sub_piDoublePrimeCount_le_sophieGermainCount (N : ℕ) :
    piPrimeCount N - piDoublePrimeCount N ≤ Nat.sophieGermainCount N := by
  rw [piPrimeCount_eq_cunninghamHeadCount, piDoublePrimeCount_eq_cunninghamTrivialCount]
  exact Nat.cunninghamHeadCount_sub_cunninghamTrivialCount_le N

/-- For every exponent `e : ℕ`, there exists a smallest prime strictly larger than `10 ^ e`. -/
theorem exists_isLeast_prime_gt_ten_pow (e : ℕ) :
    ∃ N : ℕ, IsLeast {p : ℕ | p ∈ primeSetPi ∧ 10 ^ e < p} N := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ 10 ^ e < p := by
    obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (10 ^ e + 1)
    exact ⟨p, hp, by omega⟩
  exact ⟨Nat.find hex, Nat.isLeast_find hex⟩

/-- At `e = 1`, `N = 11` is the smallest prime larger than `10 ^ 1`. -/
theorem isLeast_prime_gt_ten_pow_one :
    IsLeast {p : ℕ | p ∈ primeSetPi ∧ 10 ^ 1 < p} 11 :=
  ⟨⟨by norm_num, by norm_num⟩, fun _ ⟨_, hlt⟩ ↦ by omega⟩

/-- Table evaluations at `e = 1` (`N = 11`): `π_11 = 5`, `π'_11 = 2`, `π''_11 = 0`, and
`π''_11 / π'_11 = 0`. -/
theorem table_row_e_eq_one :
    IsLeast {p : ℕ | p ∈ primeSetPi ∧ 10 ^ 1 < p} 11 ∧
      piCount 11 = 5 ∧ piPrimeCount 11 = 2 ∧ piDoublePrimeCount 11 = 0 ∧
      (piDoublePrimeCount 11 : ℚ) / (piPrimeCount 11 : ℚ) = 0 := by
  refine ⟨isLeast_prime_gt_ten_pow_one, ?_, ?_, ?_, ?_⟩
  · rw [piCount_eq_primeCounting]; exact Nat.primeCounting_eleven
  · rw [piPrimeCount_eq_cunninghamHeadCount]; exact Nat.cunninghamHeadCount_eleven
  · rw [piDoublePrimeCount_eq_cunninghamTrivialCount]; exact Nat.cunninghamTrivialCount_eleven
  · rw [piDoublePrimeCount_eq_cunninghamTrivialCount, piPrimeCount_eq_cunninghamHeadCount,
      Nat.cunninghamTrivialCount_eleven, Nat.cunninghamHeadCount_eleven]
    norm_num

/-- At `e = 2`, `N = 101` is the smallest prime larger than `10 ^ 2`. -/
theorem isLeast_prime_gt_ten_pow_two :
    IsLeast {p : ℕ | p ∈ primeSetPi ∧ 10 ^ 2 < p} 101 :=
  ⟨⟨by norm_num, by norm_num⟩, fun _ ⟨_, hlt⟩ ↦ by omega⟩

/-- Table evaluations at `e = 2` (`N = 101`): `π_101 = 26`, `π'_101 = 19`, `π''_101 = 13`,
exact ratio `π''_101 / π'_101 = 13 / 19`, and `10`-decimal rounding `0.6842105263`. -/
theorem table_row_e_eq_two :
    IsLeast {p : ℕ | p ∈ primeSetPi ∧ 10 ^ 2 < p} 101 ∧
      piCount 101 = 26 ∧ piPrimeCount 101 = 19 ∧ piDoublePrimeCount 101 = 13 ∧
      (piDoublePrimeCount 101 : ℚ) / (piPrimeCount 101 : ℚ) = 13 / 19 ∧
      |(piDoublePrimeCount 101 : ℚ) / (piPrimeCount 101 : ℚ) -
        6842105263 / 10000000000| < 1 / 20000000000 := by
  have hc : piCount 101 = 26 := by
    rw [piCount_eq_primeCounting]; exact Nat.primeCounting_101
  have hp : piPrimeCount 101 = 19 := by
    rw [piPrimeCount_eq_cunninghamHeadCount]; exact Nat.cunninghamHeadCount_101
  have hpp : piDoublePrimeCount 101 = 13 := by
    rw [piDoublePrimeCount_eq_cunninghamTrivialCount]; exact Nat.cunninghamTrivialCount_101
  have hrat : (piDoublePrimeCount 101 : ℚ) / (piPrimeCount 101 : ℚ) = 13 / 19 := by
    rw [hpp, hp]; norm_num
  refine ⟨isLeast_prime_gt_ten_pow_two, hc, hp, hpp, hrat, ?_⟩
  rw [hrat]
  norm_num

/-- Unconditional proof of the prime-chain asymptotic triviality conjecture: almost all prime
chains `Σ_p` are trivial, i.e., `lim_{N → ∞} π''_N / π'_N = 1`. -/
theorem tendsto_piDoublePrimeCount_div_piPrimeCount :
    Tendsto (fun N : ℕ ↦ (piDoublePrimeCount N : ℝ) / (piPrimeCount N : ℝ))
      atTop (nhds 1) := by
  simpa only [piDoublePrimeCount_eq_cunninghamTrivialCount,
    piPrimeCount_eq_cunninghamHeadCount] using
    Nat.tendsto_cunninghamTrivialCount_div_cunninghamHeadCount

/-- Along any sequence `N_e` indexed by `e : ℕ` satisfying `10 ^ e < N_e` (in particular, when
`N_e` is the smallest prime larger than `10 ^ e`), the ratio `π''_{N_e} / π'_{N_e}` tends to
`1` as `e → ∞`. -/
theorem tendsto_piDoublePrimeCount_div_piPrimeCount_along_gt_ten_pow
    {N : ℕ → ℕ} (hN : ∀ e : ℕ, 10 ^ e < N e) :
    Tendsto (fun e : ℕ ↦ (piDoublePrimeCount (N e) : ℝ) / (piPrimeCount (N e) : ℝ))
      atTop (nhds 1) := by
  refine tendsto_piDoublePrimeCount_div_piPrimeCount.comp ?_
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun e he ↦ ?_⟩
  have hpow : e < 10 ^ e := Nat.lt_pow_self (by norm_num : 1 < 10)
  have hgt := hN e
  omega

end Papers.arxiv_2404_14375
