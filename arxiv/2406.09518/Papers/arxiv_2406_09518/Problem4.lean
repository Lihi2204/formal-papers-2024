module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 50th Annual USA
   Mathematical Olympiad", arXiv:2406.09518 (v1), https://arxiv.org/abs/2406.09518. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Problem 4: Finite Sets of Positive Integers with Unique Divisor GCDs

This module formalizes Problem 4 (proposed by Carl Schildkraut) from Bela Bajnok's *Report on the
50th Annual USA Mathematical Olympiad* (`arXiv:2406.09518v1`).

## Main Results

- `HasUniqueDivisorGcd`: the property that a finite set `S` of positive integers has, for every
  `s ∈ S` and every positive divisor `d` of `s`, a unique `t ∈ S` with `Nat.gcd s t = d`.
- `hasUniqueDivisorGcd_empty` and `hasUniqueDivisorGcd_powerTwoGcdSet`: constructive existence of
  sets satisfying `HasUniqueDivisorGcd` of cardinality `0` and `2 ^ k` for every `k : ℕ`, using
  `2 * k` distinct primes `p_0, q_0, ..., p_{k-1}, q_{k-1}`.
- `card_eq_two_pow_card_primeFactors`: if `HasUniqueDivisorGcd S` and `2 ≤ S.card`, then every
  `s ∈ S` is squarefree and `S.card = 2 ^ s.primeFactors.card`.
- `usamo2021_problem4`: complete characterization
  `(∃ S : Finset ℕ, HasUniqueDivisorGcd S ∧ S.card = n) ↔ n = 0 ∨ ∃ k : ℕ, n = 2 ^ k`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09518

open Finset

/-! ### Section 1: Problem Property Definition -/

/-- A finite set `S` of natural numbers consists of positive integers and has the unique divisor
greatest common divisor property if for every `s ∈ S` and every positive divisor `d` of `s`, there
exists a unique `t ∈ S` such that `Nat.gcd s t = d`. -/
def HasUniqueDivisorGcd (S : Finset ℕ) : Prop :=
  (∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d ∈ s.divisors, ∃! t ∈ S, Nat.gcd s t = d

/-- Unapplied definitional equation for `HasUniqueDivisorGcd`. -/
theorem hasUniqueDivisorGcd_def :
    HasUniqueDivisorGcd = fun S ↦
      (∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d ∈ s.divisors, ∃! t ∈ S, Nat.gcd s t = d :=
  rfl

/-- Characterization of `HasUniqueDivisorGcd S`. -/
@[simp]
theorem hasUniqueDivisorGcd_iff (S : Finset ℕ) :
    HasUniqueDivisorGcd S ↔
      (∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d ∈ s.divisors, ∃! t ∈ S, Nat.gcd s t = d :=
  Iff.rfl

/-- Every element of a set satisfying `HasUniqueDivisorGcd` is positive. -/
theorem HasUniqueDivisorGcd.pos {S : Finset ℕ} (hS : HasUniqueDivisorGcd S) {s : ℕ}
    (hs : s ∈ S) : 0 < s :=
  hS.1 s hs

/-- For `s ∈ S` and `d ∈ s.divisors`, there is a unique `t ∈ S` with `Nat.gcd s t = d`. -/
theorem HasUniqueDivisorGcd.existsUnique {S : Finset ℕ} (hS : HasUniqueDivisorGcd S) {s d : ℕ}
    (hs : s ∈ S) (hd : d ∈ s.divisors) : ∃! t ∈ S, Nat.gcd s t = d :=
  hS.2 s hs d hd

/-! ### Section 2: Sufficiency for `0` and `2 ^ k` -/

/-- The empty set trivially satisfies `HasUniqueDivisorGcd`. -/
theorem hasUniqueDivisorGcd_empty : HasUniqueDivisorGcd ∅ :=
  ⟨by simp, by simp⟩

/-- The singleton `{1}` satisfies `HasUniqueDivisorGcd`. -/
theorem hasUniqueDivisorGcd_singleton_one : HasUniqueDivisorGcd {1} := by
  refine ⟨by simp, ?_⟩
  intro s hs d hd
  simp only [mem_singleton] at hs
  subst hs
  simp only [Nat.divisors_one, mem_singleton] at hd
  subst hd
  exact ⟨1, ⟨mem_singleton_self 1, Nat.gcd_self 1⟩, fun t ht ↦ mem_singleton.mp ht.1⟩

/-- The `(2 * i)`-th prime number, serving as `p_i` in the `2 ^ k` construction. -/
noncomputable def evenNthPrime (k : ℕ) (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime (2 * i.val)

/-- The `(2 * i + 1)`-th prime number, serving as `q_i` in the `2 ^ k` construction. -/
noncomputable def oddNthPrime (k : ℕ) (i : Fin k) : ℕ :=
  Nat.nth Nat.Prime (2 * i.val + 1)

/-- Each `evenNthPrime k i` is prime. -/
theorem prime_evenNthPrime (k : ℕ) (i : Fin k) : (evenNthPrime k i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * i.val)

/-- Each `oddNthPrime k i` is prime. -/
theorem prime_oddNthPrime (k : ℕ) (i : Fin k) : (oddNthPrime k i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * i.val + 1)

/-- The map `i ↦ evenNthPrime k i` is injective. -/
theorem evenNthPrime_injective (k : ℕ) : Function.Injective (evenNthPrime k) := by
  intro i j h
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime h
  exact Fin.ext (by omega)

/-- The map `i ↦ oddNthPrime k i` is injective. -/
theorem oddNthPrime_injective (k : ℕ) : Function.Injective (oddNthPrime k) := by
  intro i j h
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime h
  exact Fin.ext (by omega)

/-- Every `evenNthPrime k i` is distinct from every `oddNthPrime k j`. -/
theorem evenNthPrime_ne_oddNthPrime (k : ℕ) (i j : Fin k) :
    evenNthPrime k i ≠ oddNthPrime k j := by
  intro h
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

/-- Product `(∏ i ∈ I, p i) * (∏ j ∈ J, q j)` over a pair of index subsets `(I, J)`. -/
def pairProd {k : ℕ} (p q : Fin k → ℕ) (I J : Finset (Fin k)) : ℕ :=
  (∏ i ∈ I, p i) * (∏ j ∈ J, q j)

/-- Unapplied definitional equation for `pairProd`. -/
theorem pairProd_def {k : ℕ} (p q : Fin k → ℕ) :
    pairProd p q = fun I J ↦ (∏ i ∈ I, p i) * (∏ j ∈ J, q j) :=
  rfl

/-- Evaluation of `pairProd` on `(I, J)`. -/
@[simp]
theorem pairProd_apply {k : ℕ} (p q : Fin k → ℕ) (I J : Finset (Fin k)) :
    pairProd p q I J = (∏ i ∈ I, p i) * (∏ j ∈ J, q j) :=
  rfl

/-- Product `(∏ i ∈ I, p i) * (∏ j ∈ Finset.univ \ I, q j)` associated to a subset `I ⊆ Fin k`. -/
def subsetPairProd {k : ℕ} (p q : Fin k → ℕ) (I : Finset (Fin k)) : ℕ :=
  (∏ i ∈ I, p i) * (∏ j ∈ Finset.univ \ I, q j)

/-- Unapplied definitional equation for `subsetPairProd`. -/
theorem subsetPairProd_def {k : ℕ} (p q : Fin k → ℕ) :
    subsetPairProd p q = fun I ↦ (∏ i ∈ I, p i) * (∏ j ∈ Finset.univ \ I, q j) :=
  rfl

/-- Evaluation of `subsetPairProd` on `I`. -/
@[simp]
theorem subsetPairProd_apply {k : ℕ} (p q : Fin k → ℕ) (I : Finset (Fin k)) :
    subsetPairProd p q I = (∏ i ∈ I, p i) * (∏ j ∈ Finset.univ \ I, q j) :=
  rfl

/-- `subsetPairProd p q I` coincides with `pairProd p q I (Finset.univ \ I)`. -/
theorem subsetPairProd_eq_pairProd {k : ℕ} (p q : Fin k → ℕ) (I : Finset (Fin k)) :
    subsetPairProd p q I = pairProd p q I (Finset.univ \ I) :=
  rfl

/-- The explicit set of `2 ^ k` integers constructed from `2 * k` distinct primes. -/
noncomputable def powerTwoGcdSet (k : ℕ) : Finset ℕ :=
  Finset.univ.image (subsetPairProd (evenNthPrime k) (oddNthPrime k))

/-- Unapplied definitional equation for `powerTwoGcdSet`. -/
theorem powerTwoGcdSet_def :
    powerTwoGcdSet = fun k ↦
      Finset.univ.image (subsetPairProd (evenNthPrime k) (oddNthPrime k)) :=
  rfl

/-- Membership characterization for `powerTwoGcdSet k`. -/
@[simp]
theorem mem_powerTwoGcdSet {k x : ℕ} :
    x ∈ powerTwoGcdSet k ↔
      ∃ I : Finset (Fin k), subsetPairProd (evenNthPrime k) (oddNthPrime k) I = x := by
  simp [powerTwoGcdSet]

section DistinctPrimes

variable {k : ℕ} {p q : Fin k → ℕ}

private theorem prime_dvd_finset_prod_iff {r : ℕ} (hr : r.Prime) {f : Fin k → ℕ}
    (I : Finset (Fin k)) :
    r ∣ ∏ i ∈ I, f i ↔ ∃ i ∈ I, r ∣ f i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [hr.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    constructor
    · rintro (h | ⟨i, hi, hdiv⟩)
      · exact ⟨a, mem_insert_self a s, h⟩
      · exact ⟨i, mem_insert_of_mem hi, hdiv⟩
    · rintro ⟨i, hi, hdiv⟩
      rcases mem_insert.mp hi with rfl | his
      · exact Or.inl hdiv
      · exact Or.inr ⟨i, his, hdiv⟩

private theorem pairProd_pos (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (I J : Finset (Fin k)) : 0 < pairProd p q I J :=
  Nat.mul_pos (Finset.prod_pos fun i _ ↦ (hp i).pos) (Finset.prod_pos fun j _ ↦ (hq j).pos)

private theorem dvd_pairProd_left_iff (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp_inj : Function.Injective p) (hpq : ∀ i j, p i ≠ q j)
    (I J : Finset (Fin k)) (i : Fin k) :
    p i ∣ pairProd p q I J ↔ i ∈ I := by
  constructor
  · intro h
    rcases (hp i).dvd_mul.mp h with h1 | h2
    · obtain ⟨i', hi', hdiv⟩ := (prime_dvd_finset_prod_iff (hp i) I).mp h1
      have heq := (Nat.prime_dvd_prime_iff_eq (hp i) (hp i')).mp hdiv
      exact hp_inj heq ▸ hi'
    · obtain ⟨j, _, hdiv⟩ := (prime_dvd_finset_prod_iff (hp i) J).mp h2
      exact absurd ((Nat.prime_dvd_prime_iff_eq (hp i) (hq j)).mp hdiv) (hpq i j)
  · intro hi
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p hi) _

private theorem dvd_pairProd_right_iff (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (I J : Finset (Fin k)) (j : Fin k) :
    q j ∣ pairProd p q I J ↔ j ∈ J := by
  constructor
  · intro h
    rcases (hq j).dvd_mul.mp h with h1 | h2
    · obtain ⟨i, _, hdiv⟩ := (prime_dvd_finset_prod_iff (hq j) I).mp h1
      exact absurd ((Nat.prime_dvd_prime_iff_eq (hq j) (hp i)).mp hdiv).symm (hpq i j)
    · obtain ⟨j', hj', hdiv⟩ := (prime_dvd_finset_prod_iff (hq j) J).mp h2
      have heq := (Nat.prime_dvd_prime_iff_eq (hq j) (hq j')).mp hdiv
      exact hq_inj heq ▸ hj'
  · intro hj
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hj) _

private theorem prime_dvd_pairProd_iff (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    {I J : Finset (Fin k)} {r : ℕ} (hr : r.Prime) :
    r ∣ pairProd p q I J ↔ (∃ i ∈ I, r = p i) ∨ (∃ j ∈ J, r = q j) := by
  constructor
  · intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · obtain ⟨i, hi, hdiv⟩ := (prime_dvd_finset_prod_iff hr I).mp h1
      exact Or.inl ⟨i, hi, (Nat.prime_dvd_prime_iff_eq hr (hp i)).mp hdiv⟩
    · obtain ⟨j, hj, hdiv⟩ := (prime_dvd_finset_prod_iff hr J).mp h2
      exact Or.inr ⟨j, hj, (Nat.prime_dvd_prime_iff_eq hr (hq j)).mp hdiv⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p hi) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hj) _

private theorem squarefree_prod_distinct_primes {f : Fin k → ℕ}
    (hf : ∀ i, (f i).Prime) (hf_inj : Function.Injective f) (I : Finset (Fin k)) :
    Squarefree (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.squarefree_mul_iff.mpr ⟨?_, (hf a).squarefree, ih⟩
    refine Nat.Coprime.prod_right fun b hb ↦ ?_
    refine (Nat.coprime_primes (hf a) (hf b)).mpr ?_
    intro h
    exact ha (hf_inj h ▸ hb)

private theorem squarefree_pairProd (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (I J : Finset (Fin k)) : Squarefree (pairProd p q I J) := by
  refine Nat.squarefree_mul_iff.mpr ⟨?_, squarefree_prod_distinct_primes hp hp_inj I,
    squarefree_prod_distinct_primes hq hq_inj J⟩
  refine Nat.Coprime.prod_left fun i _ ↦ Nat.Coprime.prod_right fun j _ ↦ ?_
  exact (Nat.coprime_primes (hp i) (hq j)).mpr (hpq i j)

private theorem eq_of_squarefree_of_prime_dvd_iff {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (h : ∀ r : ℕ, r.Prime → (r ∣ a ↔ r ∣ b)) :
    a = b := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  refine Nat.factorization_inj ha0 hb0 (Finsupp.ext fun r ↦ ?_)
  by_cases hr : r.Prime
  · have hfa : a.factorization r ≤ 1 := (Nat.squarefree_iff_factorization_le_one ha0).mp ha r
    have hfb : b.factorization r ≤ 1 := (Nat.squarefree_iff_factorization_le_one hb0).mp hb r
    by_cases hra : r ∣ a
    · have hrb : r ∣ b := (h r hr).mp hra
      have h1 : 1 ≤ a.factorization r := hr.factorization_pos_of_dvd ha0 hra
      have h2 : 1 ≤ b.factorization r := hr.factorization_pos_of_dvd hb0 hrb
      omega
    · have hrb : ¬ r ∣ b := fun hrb ↦ hra ((h r hr).mpr hrb)
      rw [Nat.factorization_eq_zero_of_not_dvd hra, Nat.factorization_eq_zero_of_not_dvd hrb]
  · rw [Nat.factorization_eq_zero_of_not_prime a hr, Nat.factorization_eq_zero_of_not_prime b hr]

private theorem pairProd_inj (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    {I₁ J₁ I₂ J₂ : Finset (Fin k)} (h : pairProd p q I₁ J₁ = pairProd p q I₂ J₂) :
    I₁ = I₂ ∧ J₁ = J₂ := by
  refine ⟨Finset.ext fun i ↦ ?_, Finset.ext fun j ↦ ?_⟩
  · rw [← dvd_pairProd_left_iff hp hq hp_inj hpq I₁ J₁ i, h,
      dvd_pairProd_left_iff hp hq hp_inj hpq I₂ J₂ i]
  · rw [← dvd_pairProd_right_iff hp hq hq_inj hpq I₁ J₁ j, h,
      dvd_pairProd_right_iff hp hq hq_inj hpq I₂ J₂ j]

private theorem subsetPairProd_injective (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j) :
    Function.Injective (subsetPairProd p q) := by
  intro I₁ I₂ h
  exact (pairProd_inj hp hq hp_inj hq_inj hpq h).1

private theorem exists_subset_pairProd_of_dvd (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    {I J : Finset (Fin k)} {d : ℕ} (hd : d ∣ pairProd p q I J) :
    ∃ I₀ ⊆ I, ∃ J₀ ⊆ J, d = pairProd p q I₀ J₀ := by
  classical
  let I₀ := I.filter (fun i ↦ p i ∣ d)
  let J₀ := J.filter (fun j ↦ q j ∣ d)
  refine ⟨I₀, filter_subset _ _, J₀, filter_subset _ _, ?_⟩
  have hsq_prod : Squarefree (pairProd p q I J) :=
    squarefree_pairProd hp hq hp_inj hq_inj hpq I J
  have hsq_d : Squarefree d := hsq_prod.squarefree_of_dvd hd
  have hsq_sub : Squarefree (pairProd p q I₀ J₀) :=
    squarefree_pairProd hp hq hp_inj hq_inj hpq I₀ J₀
  refine eq_of_squarefree_of_prime_dvd_iff hsq_d hsq_sub fun r hr ↦ ?_
  constructor
  · intro hrd
    have hrp : r ∣ pairProd p q I J := dvd_trans hrd hd
    rcases (prime_dvd_pairProd_iff hp hq hr).mp hrp with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · have hi₀ : i ∈ I₀ := mem_filter.mpr ⟨hi, hrd⟩
      exact (dvd_pairProd_left_iff hp hq hp_inj hpq I₀ J₀ i).mpr hi₀
    · have hj₀ : j ∈ J₀ := mem_filter.mpr ⟨hj, hrd⟩
      exact (dvd_pairProd_right_iff hp hq hq_inj hpq I₀ J₀ j).mpr hj₀
  · intro hrsub
    rcases (prime_dvd_pairProd_iff hp hq hr).mp hrsub with ⟨i, hi₀, rfl⟩ | ⟨j, hj₀, rfl⟩
    · exact (mem_filter.mp hi₀).2
    · exact (mem_filter.mp hj₀).2

private theorem gcd_subsetPairProd_eq (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    (I I' : Finset (Fin k)) :
    Nat.gcd (subsetPairProd p q I) (subsetPairProd p q I') =
      pairProd p q (I ∩ I') ((Finset.univ \ I) ∩ (Finset.univ \ I')) := by
  have hsq1 : Squarefree (subsetPairProd p q I) :=
    squarefree_pairProd hp hq hp_inj hq_inj hpq I (Finset.univ \ I)
  have hsq_gcd : Squarefree (Nat.gcd (subsetPairProd p q I) (subsetPairProd p q I')) :=
    hsq1.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hsq_rhs :
      Squarefree (pairProd p q (I ∩ I') ((Finset.univ \ I) ∩ (Finset.univ \ I'))) :=
    squarefree_pairProd hp hq hp_inj hq_inj hpq _ _
  refine eq_of_squarefree_of_prime_dvd_iff hsq_gcd hsq_rhs fun r hr ↦ ?_
  rw [Nat.dvd_gcd_iff, subsetPairProd_eq_pairProd, subsetPairProd_eq_pairProd]
  constructor
  · rintro ⟨hr1, hr2⟩
    rcases (prime_dvd_pairProd_iff hp hq hr).mp hr1 with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · have hi' : i ∈ I' := (dvd_pairProd_left_iff hp hq hp_inj hpq I' (Finset.univ \ I') i).mp hr2
      exact (dvd_pairProd_left_iff hp hq hp_inj hpq _ _ i).mpr (mem_inter.mpr ⟨hi, hi'⟩)
    · have hj' : j ∈ Finset.univ \ I' :=
        (dvd_pairProd_right_iff hp hq hq_inj hpq I' (Finset.univ \ I') j).mp hr2
      exact (dvd_pairProd_right_iff hp hq hq_inj hpq _ _ j).mpr (mem_inter.mpr ⟨hj, hj'⟩)
  · intro hr_rhs
    rcases (prime_dvd_pairProd_iff hp hq hr).mp hr_rhs with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨hi1, hi2⟩ := mem_inter.mp hi
      exact ⟨(dvd_pairProd_left_iff hp hq hp_inj hpq _ _ i).mpr hi1,
        (dvd_pairProd_left_iff hp hq hp_inj hpq _ _ i).mpr hi2⟩
    · obtain ⟨hj1, hj2⟩ := mem_inter.mp hj
      exact ⟨(dvd_pairProd_right_iff hp hq hq_inj hpq _ _ j).mpr hj1,
        (dvd_pairProd_right_iff hp hq hq_inj hpq _ _ j).mpr hj2⟩

end DistinctPrimes

/-- The constructed set `powerTwoGcdSet k` has cardinality `2 ^ k`. -/
theorem card_powerTwoGcdSet (k : ℕ) : (powerTwoGcdSet k).card = 2 ^ k := by
  rw [powerTwoGcdSet, Finset.card_image_of_injective _
    (subsetPairProd_injective (prime_evenNthPrime k) (prime_oddNthPrime k)
      (evenNthPrime_injective k) (oddNthPrime_injective k) (evenNthPrime_ne_oddNthPrime k))]
  simp

/-- For every `k : ℕ`, `powerTwoGcdSet k` satisfies `HasUniqueDivisorGcd`. -/
theorem hasUniqueDivisorGcd_powerTwoGcdSet (k : ℕ) : HasUniqueDivisorGcd (powerTwoGcdSet k) := by
  classical
  set p := evenNthPrime k
  set q := oddNthPrime k
  have hp : ∀ i, (p i).Prime := prime_evenNthPrime k
  have hq : ∀ i, (q i).Prime := prime_oddNthPrime k
  have hp_inj : Function.Injective p := evenNthPrime_injective k
  have hq_inj : Function.Injective q := oddNthPrime_injective k
  have hpq : ∀ i j, p i ≠ q j := evenNthPrime_ne_oddNthPrime k
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨I, rfl⟩ := mem_powerTwoGcdSet.mp hs
    exact pairProd_pos hp hq I (Finset.univ \ I)
  · intro s hs d hd
    obtain ⟨I, rfl⟩ := mem_powerTwoGcdSet.mp hs
    have hd_dvd : d ∣ pairProd p q I (Finset.univ \ I) := (Nat.mem_divisors.mp hd).1
    obtain ⟨I₀, hI₀, J₀, hJ₀, rfl⟩ :=
      exists_subset_pairProd_of_dvd hp hq hp_inj hq_inj hpq hd_dvd
    let I' : Finset (Fin k) := I₀ ∪ ((Finset.univ \ I) \ J₀)
    have h_inter_left : I ∩ I' = I₀ := by
      ext x
      simp only [I', mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hxI, hxI₀ | ⟨hx_notI, _⟩⟩
        · exact hxI₀
        · exact absurd hxI hx_notI
      · intro hxI₀
        exact ⟨hI₀ hxI₀, Or.inl hxI₀⟩
    have h_inter_right : (Finset.univ \ I) ∩ (Finset.univ \ I') = J₀ := by
      ext x
      simp only [I', mem_inter, mem_sdiff, mem_univ, true_and, mem_union, not_or, not_and,
        Classical.not_not]
      constructor
      · rintro ⟨hx_notI, _, hx_imp⟩
        exact hx_imp hx_notI
      · intro hxJ₀
        have hx_notI : x ∉ I := (mem_sdiff.mp (hJ₀ hxJ₀)).2
        exact ⟨hx_notI, fun hxI₀ ↦ hx_notI (hI₀ hxI₀), fun _ ↦ hxJ₀⟩
    refine ⟨subsetPairProd p q I', ⟨mem_powerTwoGcdSet.mpr ⟨I', rfl⟩, ?_⟩, ?_⟩
    · rw [gcd_subsetPairProd_eq hp hq hp_inj hq_inj hpq I I', h_inter_left, h_inter_right]
    · rintro t ⟨ht, hgcd⟩
      obtain ⟨I'', rfl⟩ := mem_powerTwoGcdSet.mp ht
      rw [gcd_subsetPairProd_eq hp hq hp_inj hq_inj hpq I I''] at hgcd
      obtain ⟨hL, hR⟩ := pairProd_inj hp hq hp_inj hq_inj hpq hgcd
      congr 1
      ext x
      by_cases hxI : x ∈ I
      · have h1 : x ∈ I ∩ I'' ↔ x ∈ I₀ := by rw [hL]
        simp only [I', mem_inter, hxI, true_and, mem_union, mem_sdiff, mem_univ] at h1 ⊢
        tauto
      · have h2 : x ∈ (Finset.univ \ I) ∩ (Finset.univ \ I'') ↔ x ∈ J₀ := by rw [hR]
        simp only [I', mem_inter, mem_sdiff, mem_univ, true_and, hxI, not_false_eq_true,
          mem_union] at h2 ⊢
        tauto

/-! ### Section 3: Necessity (`|S| = 2 ^ k` when `|S| ≥ 2`) -/

/-- For any `s ∈ S`, the map `t ↦ Nat.gcd s t` is a bijection from `S` onto `s.divisors`. -/
theorem bijOn_gcd_left {S : Finset ℕ} (hS : HasUniqueDivisorGcd S) {s : ℕ} (hs : s ∈ S) :
    Set.BijOn (Nat.gcd s) (S : Set ℕ) (s.divisors : Set ℕ) := by
  have hs0 : s ≠ 0 := (hS.pos hs).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left s t, hs0⟩)
  · intro t₁ ht₁ t₂ ht₂ h_eq
    have hd : Nat.gcd s t₁ ∈ s.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left s t₁, hs0⟩
    obtain ⟨t₀, _, ht₀_uniq⟩ := hS.existsUnique hs hd
    have h1 : t₁ = t₀ := ht₀_uniq t₁ ⟨Finset.mem_coe.mp ht₁, rfl⟩
    have h2 : t₂ = t₀ := ht₀_uniq t₂ ⟨Finset.mem_coe.mp ht₂, h_eq.symm⟩
    exact h1.trans h2.symm
  · intro d hd
    obtain ⟨t, ⟨htS, hgcd⟩, _⟩ := hS.existsUnique hs (Finset.mem_coe.mp hd)
    exact ⟨t, Finset.mem_coe.mpr htS, hgcd⟩

/-- Consequently, `S.card = s.divisors.card` for every `s ∈ S`. -/
theorem card_eq_card_divisors {S : Finset ℕ} (hS : HasUniqueDivisorGcd S) {s : ℕ} (hs : s ∈ S) :
    S.card = s.divisors.card :=
  (bijOn_gcd_left hS hs).finsetCard_eq _

private theorem filter_not_dvd_divisors_prime_pow_mul {p e u : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hu0 : u ≠ 0) :
    ((p ^ e * u).divisors.filter (fun d ↦ ¬ p ∣ d)) = u.divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, ne_eq, mul_eq_zero, pow_eq_zero_iff', hp.ne_zero,
    false_and, false_or, hu0, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hd_mul, hpd⟩
    have hcop : Nat.Coprime d (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right e
    exact hcop.dvd_of_dvd_mul_left hd_mul
  · intro hdu
    refine ⟨dvd_mul_of_dvd_right hdu (p ^ e), ?_⟩
    intro hpd
    exact hpu (dvd_trans hpd hdu)

private theorem card_divisors_prime_pow_mul_filter_not_dvd {p e u : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hu0 : u ≠ 0) :
    ((p ^ e * u).divisors.filter (fun d ↦ ¬ p ∣ d)).card = u.divisors.card := by
  rw [filter_not_dvd_divisors_prime_pow_mul hp hpu hu0]

private theorem card_divisors_prime_pow_mul_filter_dvd {p e u : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hu0 : u ≠ 0) :
    ((p ^ e * u).divisors.filter (fun d ↦ p ∣ d)).card = e * u.divisors.card := by
  have hcop : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left e
  have htot : (p ^ e * u).divisors.card = (e + 1) * u.divisors.card := by
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hp e, Finset.card_map, Finset.card_range]
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := (p ^ e * u).divisors) (fun d ↦ p ∣ d)
  rw [card_divisors_prime_pow_mul_filter_not_dvd hp hpu hu0, htot] at hsplit
  have hmul : (e + 1) * u.divisors.card = e * u.divisors.card + u.divisors.card := by ring
  omega

private theorem dvd_iff_dvd_gcd_of_dvd {s p a : ℕ} (hps : p ∣ s) :
    p ∣ a ↔ p ∣ Nat.gcd s a :=
  ⟨fun hpa ↦ Nat.dvd_gcd hps hpa, fun hpg ↦ dvd_trans hpg (Nat.gcd_dvd_right s a)⟩

private theorem card_filter_dvd_eq_divisors_filter_dvd {S : Finset ℕ}
    (hS : HasUniqueDivisorGcd S) {s p : ℕ} (hs : s ∈ S) (hps : p ∣ s) :
    (S.filter (fun a ↦ p ∣ a)).card = (s.divisors.filter (fun d ↦ p ∣ d)).card := by
  have hbij := bijOn_gcd_left hS hs
  refine Set.BijOn.finsetCard_eq (Nat.gcd s) ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr ha.1)),
      (dvd_iff_dvd_gcd_of_dvd hps).mp ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ h_eq
    exact hbij.injOn (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1) h_eq
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    obtain ⟨a, haS, hgcd⟩ := hbij.surjOn (Finset.mem_coe.mpr hd.1)
    have haS' : a ∈ S := Finset.mem_coe.mp haS
    have hpa : p ∣ a := (dvd_iff_dvd_gcd_of_dvd hps).mpr (hgcd ▸ hd.2)
    exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨haS', hpa⟩), hgcd⟩

private theorem card_filter_not_dvd_eq_divisors_filter_not_dvd {S : Finset ℕ}
    (hS : HasUniqueDivisorGcd S) {s p : ℕ} (hs : s ∈ S) (hps : p ∣ s) :
    (S.filter (fun a ↦ ¬ p ∣ a)).card = (s.divisors.filter (fun d ↦ ¬ p ∣ d)).card := by
  have hbij := bijOn_gcd_left hS hs
  refine Set.BijOn.finsetCard_eq (Nat.gcd s) ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr ha.1)),
      fun hpg ↦ ha.2 ((dvd_iff_dvd_gcd_of_dvd hps).mpr hpg)⟩
  · intro a₁ ha₁ a₂ ha₂ h_eq
    exact hbij.injOn (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1) h_eq
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd
    obtain ⟨a, haS, hgcd⟩ := hbij.surjOn (Finset.mem_coe.mpr hd.1)
    have haS' : a ∈ S := Finset.mem_coe.mp haS
    have hpa : ¬ p ∣ a := fun hpa ↦ hd.2 (hgcd ▸ (dvd_iff_dvd_gcd_of_dvd hps).mp hpa)
    exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨haS', hpa⟩), hgcd⟩

/-- For any `s ∈ S` and prime `p ∈ s.primeFactors`, the exponent `s.factorization p` is `1`. -/
theorem factorization_eq_one_of_mem_primeFactors {S : Finset ℕ}
    (hS : HasUniqueDivisorGcd S) {s p : ℕ} (hs : s ∈ S) (hp_mem : p ∈ s.primeFactors) :
    s.factorization p = 1 := by
  have hs0 : s ≠ 0 := (hS.pos hs).ne'
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hp_mem
  set e := s.factorization p
  set u := s / p ^ s.factorization p
  have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd hs0 hps
  have hs_eq : p ^ e * u = s := Nat.ordProj_mul_ordCompl_eq_self s p
  have hpu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hs0
  have hu0 : u ≠ 0 := by
    intro hu0
    rw [hu0, mul_zero] at hs_eq
    exact hs0 hs_eq.symm
  by_contra he_ne
  have he2 : 2 ≤ e := by omega
  have hp_div_s : p ∈ s.divisors := Nat.mem_divisors.mpr ⟨hps, hs0⟩
  obtain ⟨t, ⟨htS, hgcd_st⟩, _⟩ := hS.existsUnique hs hp_div_s
  have ht0 : t ≠ 0 := (hS.pos htS).ne'
  have hpt : p ∣ t := hgcd_st ▸ Nat.gcd_dvd_right s t
  have hnot_p2_t : ¬ p ^ 2 ∣ t := by
    intro hp2_t
    have hp2_pe : p ^ 2 ∣ p ^ e := pow_dvd_pow p he2
    have hp2_s : p ^ 2 ∣ s := dvd_trans hp2_pe (hs_eq ▸ dvd_mul_right (p ^ e) u)
    have hp2_p : p ^ 2 ∣ p := by
      have h := Nat.dvd_gcd hp2_s hp2_t
      rwa [hgcd_st] at h
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2_p
    have hp2_gt : p < p ^ 2 := by nlinarith [hp.one_lt]
    omega
  have htf_ge : 1 ≤ t.factorization p := hp.factorization_pos_of_dvd ht0 hpt
  have htf_le : t.factorization p ≤ 1 := by
    by_contra htf2
    have hpow : p ^ 2 ∣ p ^ t.factorization p := pow_dvd_pow p (by omega)
    exact hnot_p2_t (dvd_trans hpow (Nat.ordProj_dvd t p))
  have htf1 : t.factorization p = 1 := by omega
  set v := t / p ^ t.factorization p
  have ht_eq : p ^ 1 * v = t := by
    have h := Nat.ordProj_mul_ordCompl_eq_self t p
    simpa [htf1, v] using h
  have hpv : ¬ p ∣ v := Nat.not_dvd_ordCompl hp ht0
  have hv0 : v ≠ 0 := by
    intro hv0
    rw [hv0, mul_zero] at ht_eq
    exact ht0 ht_eq.symm
  have h_dvd_s : (S.filter (fun a ↦ p ∣ a)).card = e * u.divisors.card := by
    rw [card_filter_dvd_eq_divisors_filter_dvd hS hs hps, ← hs_eq,
      card_divisors_prime_pow_mul_filter_dvd hp hpu hu0]
  have h_ndvd_s : (S.filter (fun a ↦ ¬ p ∣ a)).card = u.divisors.card := by
    rw [card_filter_not_dvd_eq_divisors_filter_not_dvd hS hs hps, ← hs_eq,
      card_divisors_prime_pow_mul_filter_not_dvd hp hpu hu0]
  have h_dvd_t : (S.filter (fun a ↦ p ∣ a)).card = 1 * v.divisors.card := by
    rw [card_filter_dvd_eq_divisors_filter_dvd hS htS hpt, ← ht_eq,
      card_divisors_prime_pow_mul_filter_dvd hp hpv hv0]
  have h_ndvd_t : (S.filter (fun a ↦ ¬ p ∣ a)).card = v.divisors.card := by
    rw [card_filter_not_dvd_eq_divisors_filter_not_dvd hS htS hpt, ← ht_eq,
      card_divisors_prime_pow_mul_filter_not_dvd hp hpv hv0]
  have huv : u.divisors.card = v.divisors.card := h_ndvd_s.symm.trans h_ndvd_t
  have he_mul : e * u.divisors.card = 1 * u.divisors.card := by
    rw [← h_dvd_s, h_dvd_t, huv]
  have hu_pos : 0 < u.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have he1 : e = 1 := Nat.eq_of_mul_eq_mul_right hu_pos he_mul
  exact he_ne he1

/-- Every element of a set `S` satisfying `HasUniqueDivisorGcd` is squarefree. -/
theorem squarefree_of_hasUniqueDivisorGcd {S : Finset ℕ}
    (hS : HasUniqueDivisorGcd S) {s : ℕ} (hs : s ∈ S) : Squarefree s := by
  have hs0 : s ≠ 0 := (hS.pos hs).ne'
  refine (Nat.squarefree_iff_factorization_le_one hs0).mpr fun p ↦ ?_
  by_cases hp : p ∈ s.primeFactors
  · exact (factorization_eq_one_of_mem_primeFactors hS hs hp).le
  · have hzero : s.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    omega

/-- For any `s ∈ S`, `S.card = 2 ^ s.primeFactors.card`. -/
theorem card_eq_two_pow_card_primeFactors {S : Finset ℕ}
    (hS : HasUniqueDivisorGcd S) {s : ℕ} (hs : s ∈ S) :
    S.card = 2 ^ s.primeFactors.card := by
  have hs0 : s ≠ 0 := (hS.pos hs).ne'
  rw [card_eq_card_divisors hS hs, Nat.card_divisors hs0]
  have hcongr :
      ∏ p ∈ s.primeFactors, (s.factorization p + 1) = ∏ _p ∈ s.primeFactors, 2 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [factorization_eq_one_of_mem_primeFactors hS hs hp]
  rw [hcongr, Finset.prod_const]

/-! ### Section 4: Main Characterization Theorem -/

/-- A finite set `S` of positive integers satisfying `HasUniqueDivisorGcd` of cardinality `n`
exists if and only if `n = 0` or `n = 2 ^ k` for some `k : ℕ`. -/
theorem usamo2021_problem4 (n : ℕ) :
    (∃ S : Finset ℕ, HasUniqueDivisorGcd S ∧ S.card = n) ↔
      n = 0 ∨ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases h_empty : S = ∅
    · subst h_empty
      exact Or.inl rfl
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_empty
      exact Or.inr
        ⟨s.primeFactors.card, card_eq_two_pow_card_primeFactors hS hs⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨∅, hasUniqueDivisorGcd_empty, Finset.card_empty⟩
    · exact ⟨powerTwoGcdSet k, hasUniqueDivisorGcd_powerTwoGcdSet k,
        card_powerTwoGcdSet k⟩

end Papers.arxiv_2406_09518
