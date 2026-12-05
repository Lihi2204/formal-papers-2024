module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Evan Chen, "Report on the 12th
   Annual USA Junior Mathematical Olympiad", arXiv:2406.11094 (v1),
   https://arxiv.org/abs/2406.11094v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.PNat.Prime
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Finite Positive Integer Sets with Unique Divisor GCDs

Formalization of the fifth problem (proposed by Carl Schildkraut) and its official solution from
Bela Bajnok and Evan Chen, *Report on the 12th Annual USA Junior Mathematical Olympiad*
(`arXiv:2406.11094v1`).

A finite set `S` of positive integers has the unique-gcd property (`IsValidGcdSet S`) if for every
`s ∈ S` and every positive divisor `d ∣ s`, there exists a unique `t ∈ S` such that `gcd s t = d`.
The possible cardinalities of `S` are `0` and `2 ^ k` for `k : ℕ`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2406_11094.IsValidGcdSet`: unique-gcd property on `Finset ℕ` of positive
  integers.
- `Papers.arxiv_2406_11094.IsValidGcdSetPNat`: equivalent formulation on `Finset ℕ+`.
- `Papers.arxiv_2406_11094.prodSubset` and `Papers.arxiv_2406_11094.gcdWitnessSet`:
  explicit construction of a `2 ^ k`-element valid set using `2 * k` pairwise distinct primes.
- `Papers.arxiv_2406_11094.gcdWitnessSet_card` and
  `Papers.arxiv_2406_11094.isValidGcdSet_gcdWitnessSet`: proof that `gcdWitnessSet k` has
  cardinality `2 ^ k` and satisfies `IsValidGcdSet`.
- `Papers.arxiv_2406_11094.card_eq_card_divisors_of_isValidGcdSet`: bijection between `S` and
  `s.divisors` via `a ↦ Nat.gcd a s`.
- `Papers.arxiv_2406_11094.squarefree_of_mem_isValidGcdSet`: every element of a valid set `S` is
  squarefree.
- `Papers.arxiv_2406_11094.card_primeFactors_eq_of_mem_isValidGcdSet`: all elements of `S` share
  the same number of distinct prime factors.
- `Papers.arxiv_2406_11094.problem5_iff` and `Papers.arxiv_2406_11094.problem5_pnat_iff`:
  classification `S.card = 0 ∨ ∃ k : ℕ, S.card = 2 ^ k`.

## Source correspondence

- `JMO_CMJ_09_10.tex`, lines 226–254 (Problem 5 and Solution).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11094

/-! ### Problem Predicate and Base Cases -/

/-- A finite set `S : Finset ℕ` of positive integers satisfies `IsValidGcdSet` if for every
`s ∈ S` and every divisor `d ∣ s` (automatically positive since `0 < s`), there exists a unique
`t ∈ S` such that `Nat.gcd s t = d`. -/
def IsValidGcdSet (S : Finset ℕ) : Prop :=
  (∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d : ℕ, d ∣ s → ∃! t ∈ S, Nat.gcd s t = d

/-- Definitional expansion of `IsValidGcdSet`. -/
theorem isValidGcdSet_def (S : Finset ℕ) :
    IsValidGcdSet S =
      ((∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d : ℕ, d ∣ s → ∃! t ∈ S, Nat.gcd s t = d) := by rfl

/-- Characterization of `IsValidGcdSet`. -/
@[simp] theorem isValidGcdSet_iff (S : Finset ℕ) :
    IsValidGcdSet S ↔
      (∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d : ℕ, d ∣ s → ∃! t ∈ S, Nat.gcd s t = d := by rfl

/-- Equivalence between `IsValidGcdSet` and explicitly requiring `0 < d` for divisors `d ∣ s`. -/
theorem isValidGcdSet_iff_pos_divisor (S : Finset ℕ) :
    IsValidGcdSet S ↔
      (∀ s ∈ S, 0 < s) ∧ ∀ s ∈ S, ∀ d : ℕ, 0 < d → d ∣ s → ∃! t ∈ S, Nat.gcd s t = d := by
  rw [isValidGcdSet_iff]
  constructor
  · rintro ⟨hpos, h⟩
    exact ⟨hpos, fun s hs d _ hd ↦ h s hs d hd⟩
  · rintro ⟨hpos, h⟩
    exact ⟨hpos, fun s hs d hd ↦ h s hs d (Nat.pos_of_dvd_of_pos hd (hpos s hs)) hd⟩

/-- Equivalent predicate on `Finset ℕ+`, matching positive integer sets and positive divisors
directly. -/
def IsValidGcdSetPNat (S : Finset ℕ+) : Prop :=
  ∀ s ∈ S, ∀ d : ℕ+, d ∣ s → ∃! t ∈ S, PNat.gcd s t = d

/-- Definitional expansion of `IsValidGcdSetPNat`. -/
theorem isValidGcdSetPNat_def (S : Finset ℕ+) :
    IsValidGcdSetPNat S =
      (∀ s ∈ S, ∀ d : ℕ+, d ∣ s → ∃! t ∈ S, PNat.gcd s t = d) := by rfl

/-- Characterization of `IsValidGcdSetPNat`. -/
@[simp] theorem isValidGcdSetPNat_iff (S : Finset ℕ+) :
    IsValidGcdSetPNat S ↔
      ∀ s ∈ S, ∀ d : ℕ+, d ∣ s → ∃! t ∈ S, PNat.gcd s t = d := by rfl

/-- Base case `S = ∅` (size `0`) satisfies `IsValidGcdSet`. -/
theorem isValidGcdSet_empty : IsValidGcdSet ∅ := by
  simp

/-- Base case `S = {1}` (size `1 = 2 ^ 0`) satisfies `IsValidGcdSet`. -/
theorem isValidGcdSet_singleton_one : IsValidGcdSet {1} := by
  refine ⟨fun s hs ↦ ?_, fun s hs d hd ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hs]
    exact Nat.one_pos
  · rw [Finset.mem_singleton.mp hs] at hd ⊢
    obtain rfl : d = 1 := Nat.dvd_one.mp hd
    refine ⟨1, ⟨Finset.mem_singleton_self 1, rfl⟩, fun t ⟨ht, _⟩ ↦ Finset.mem_singleton.mp ht⟩

/-! ### Achievability Construction for `2 ^ k` -/

/-- Product `∏ i ∈ I, p i * ∏ j ∈ J, q j` indexed by subsets `I, J ⊆ Fin k`. -/
def prodSubset {k : ℕ} (p q : Fin k → ℕ) (I J : Finset (Fin k)) : ℕ :=
  (∏ i ∈ I, p i) * (∏ j ∈ J, q j)

/-- Definitional expansion of `prodSubset`. -/
theorem prodSubset_def {k : ℕ} (p q : Fin k → ℕ) (I J : Finset (Fin k)) :
    prodSubset p q I J = (∏ i ∈ I, p i) * (∏ j ∈ J, q j) := by rfl

private noncomputable def witnessPrimeP (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (2 * i)

private noncomputable def witnessPrimeQ (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime (2 * j + 1)

private lemma witnessPrimeP_prime (i : ℕ) : (witnessPrimeP i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * i)

private lemma witnessPrimeQ_prime (j : ℕ) : (witnessPrimeQ j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2 * j + 1)

private lemma witnessPrimeP_injective : Function.Injective witnessPrimeP := by
  intro i₁ i₂ h
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have heq : 2 * i₁ = 2 * i₂ := hinj h
  omega

private lemma witnessPrimeQ_injective : Function.Injective witnessPrimeQ := by
  intro j₁ j₂ h
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have heq : 2 * j₁ + 1 = 2 * j₂ + 1 := hinj h
  omega

private lemma witnessPrimeP_ne_witnessPrimeQ (i j : ℕ) :
    witnessPrimeP i ≠ witnessPrimeQ j := by
  intro h
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have heq : 2 * i = 2 * j + 1 := hinj h
  omega

/-- Witness set of cardinality `2 ^ k` constructed from `2 * k` pairwise distinct primes via
`I ↦ prodSubset p q I (Finset.univ \ I)`. -/
noncomputable def gcdWitnessSet (k : ℕ) : Finset ℕ :=
  Finset.univ.image
    (fun I : Finset (Fin k) ↦
      prodSubset (fun i ↦ Nat.nth Nat.Prime (2 * i.1))
        (fun j ↦ Nat.nth Nat.Prime (2 * j.1 + 1)) I (Finset.univ \ I))

/-- Definitional expansion of `gcdWitnessSet`. -/
theorem gcdWitnessSet_def (k : ℕ) :
    gcdWitnessSet k =
      Finset.univ.image
        (fun I : Finset (Fin k) ↦
          prodSubset (fun i ↦ Nat.nth Nat.Prime (2 * i.1))
            (fun j ↦ Nat.nth Nat.Prime (2 * j.1 + 1)) I (Finset.univ \ I)) := by rfl

private lemma prodSubset_pos {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime) (I J : Finset (Fin k)) :
    0 < prodSubset p q I J := by
  rw [prodSubset_def]
  exact Nat.mul_pos (Finset.prod_pos fun i _ ↦ (hp i).pos)
    (Finset.prod_pos fun j _ ↦ (hq j).pos)

private lemma dvd_prodSubset_p_iff {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hp_inj : Function.Injective p) (hpq : ∀ i j, p i ≠ q j)
    {I J : Finset (Fin k)} {i : Fin k} :
    p i ∣ prodSubset p q I J ↔ i ∈ I := by
  rw [prodSubset_def]
  constructor
  · intro hdvd
    rcases (hp i).dvd_mul.mp hdvd with hleft | hright
    · obtain ⟨x, hx, hpx⟩ := ((hp i).prime.dvd_finsetProd_iff p).mp hleft
      have heq : p i = p x := (Nat.prime_dvd_prime_iff_eq (hp i) (hp x)).mp hpx
      exact hp_inj heq ▸ hx
    · obtain ⟨y, _, hqy⟩ := ((hp i).prime.dvd_finsetProd_iff q).mp hright
      exact absurd ((Nat.prime_dvd_prime_iff_eq (hp i) (hq y)).mp hqy) (hpq i y)
  · intro hi
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p hi) _

private lemma dvd_prodSubset_q_iff {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hq_inj : Function.Injective q) (hpq : ∀ i j, p i ≠ q j)
    {I J : Finset (Fin k)} {j : Fin k} :
    q j ∣ prodSubset p q I J ↔ j ∈ J := by
  rw [prodSubset_def]
  constructor
  · intro hdvd
    rcases (hq j).dvd_mul.mp hdvd with hleft | hright
    · obtain ⟨x, _, hpx⟩ := ((hq j).prime.dvd_finsetProd_iff p).mp hleft
      exact absurd ((Nat.prime_dvd_prime_iff_eq (hq j) (hp x)).mp hpx).symm (hpq x j)
    · obtain ⟨y, hy, hqy⟩ := ((hq j).prime.dvd_finsetProd_iff q).mp hright
      have heq : q j = q y := (Nat.prime_dvd_prime_iff_eq (hq j) (hq y)).mp hqy
      exact hq_inj heq ▸ hy
  · intro hj
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hj) _

private lemma prime_dvd_prodSubset_iff {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    {I J : Finset (Fin k)} {r : ℕ} (hr : r.Prime) :
    r ∣ prodSubset p q I J ↔ (∃ i ∈ I, r = p i) ∨ (∃ j ∈ J, r = q j) := by
  rw [prodSubset_def]
  constructor
  · intro hdvd
    rcases hr.dvd_mul.mp hdvd with hleft | hright
    · obtain ⟨i, hi, hri⟩ := (hr.prime.dvd_finsetProd_iff p).mp hleft
      exact Or.inl ⟨i, hi, (Nat.prime_dvd_prime_iff_eq hr (hp i)).mp hri⟩
    · obtain ⟨j, hj, hrj⟩ := (hr.prime.dvd_finsetProd_iff q).mp hright
      exact Or.inr ⟨j, hj, (Nat.prime_dvd_prime_iff_eq hr (hq j)).mp hrj⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p hi) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q hj) _

private lemma prodSubset_inj {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) {I₁ J₁ I₂ J₂ : Finset (Fin k)}
    (h : prodSubset p q I₁ J₁ = prodSubset p q I₂ J₂) :
    I₁ = I₂ ∧ J₁ = J₂ := by
  constructor
  · ext i
    rw [← dvd_prodSubset_p_iff hp hq hp_inj hpq (I := I₁) (J := J₁),
      ← dvd_prodSubset_p_iff hp hq hp_inj hpq (I := I₂) (J := J₂), h]
  · ext j
    rw [← dvd_prodSubset_q_iff hp hq hq_inj hpq (I := I₁) (J := J₁),
      ← dvd_prodSubset_q_iff hp hq hq_inj hpq (I := I₂) (J := J₂), h]

private lemma squarefree_finset_prod {k : ℕ} {f : Fin k → ℕ}
    (hf : ∀ i, (f i).Prime) (hf_inj : Function.Injective f) (I : Finset (Fin k)) :
    Squarefree (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨?_, (hf a).prime.squarefree, ih⟩
    refine (hf a).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    obtain ⟨x, hx, hax⟩ := ((hf a).prime.dvd_finsetProd_iff f).mp hdvd
    have heq : f a = f x := (Nat.prime_dvd_prime_iff_eq (hf a) (hf x)).mp hax
    exact ha (hf_inj heq ▸ hx)

private lemma squarefree_prodSubset {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (I J : Finset (Fin k)) :
    Squarefree (prodSubset p q I J) := by
  rw [prodSubset_def, Nat.squarefree_mul_iff]
  refine ⟨?_, squarefree_finset_prod hp hp_inj I, squarefree_finset_prod hq hq_inj J⟩
  refine Nat.Coprime.prod_left fun i _ ↦ Nat.Coprime.prod_right fun j _ ↦ ?_
  refine (hp i).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  exact hpq i j ((Nat.prime_dvd_prime_iff_eq (hp i) (hq j)).mp hdvd)

private lemma gcd_prodSubset {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (I₁ J₁ I₂ J₂ : Finset (Fin k)) :
    Nat.gcd (prodSubset p q I₁ J₁) (prodSubset p q I₂ J₂) =
      prodSubset p q (I₁ ∩ I₂) (J₁ ∩ J₂) := by
  have hsq₁ : Squarefree (Nat.gcd (prodSubset p q I₁ J₁) (prodSubset p q I₂ J₂)) :=
    (squarefree_prodSubset hp hq hp_inj hq_inj hpq I₁ J₁).squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hsq₂ : Squarefree (prodSubset p q (I₁ ∩ I₂) (J₁ ∩ J₂)) :=
    squarefree_prodSubset hp hq hp_inj hq_inj hpq (I₁ ∩ I₂) (J₁ ∩ J₂)
  rw [Nat.Squarefree.ext_iff hsq₁ hsq₂]
  intro r hr
  rw [Nat.dvd_gcd_iff, prime_dvd_prodSubset_iff hp hq hr, prime_dvd_prodSubset_iff hp hq hr,
    prime_dvd_prodSubset_iff hp hq hr]
  constructor
  · rintro ⟨⟨i, hi₁, rfl⟩ | ⟨j, hj₁, rfl⟩, ⟨i₂, hi₂, heq⟩ | ⟨j₂, hj₂, heq⟩⟩
    · exact Or.inl ⟨i, Finset.mem_inter.mpr ⟨hi₁, hp_inj heq ▸ hi₂⟩, rfl⟩
    · exact absurd heq (hpq i j₂)
    · exact absurd heq.symm (hpq i₂ j)
    · exact Or.inr ⟨j, Finset.mem_inter.mpr ⟨hj₁, hq_inj heq ▸ hj₂⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
      exact ⟨Or.inl ⟨i, hi₁, rfl⟩, Or.inl ⟨i, hi₂, rfl⟩⟩
    · obtain ⟨hj₁, hj₂⟩ := Finset.mem_inter.mp hj
      exact ⟨Or.inr ⟨j, hj₁, rfl⟩, Or.inr ⟨j, hj₂, rfl⟩⟩

private lemma exists_subset_eq_of_dvd_prodSubset {k : ℕ} {p q : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) {I J : Finset (Fin k)} {d : ℕ}
    (hd : d ∣ prodSubset p q I J) :
    ∃ I₀ ⊆ I, ∃ J₀ ⊆ J, d = prodSubset p q I₀ J₀ := by
  classical
  let I₀ : Finset (Fin k) := I.filter (fun i ↦ p i ∣ d)
  let J₀ : Finset (Fin k) := J.filter (fun j ↦ q j ∣ d)
  refine ⟨I₀, Finset.filter_subset _ I, J₀, Finset.filter_subset _ J, ?_⟩
  have hsq_d : Squarefree d :=
    (squarefree_prodSubset hp hq hp_inj hq_inj hpq I J).squarefree_of_dvd hd
  have hsq_rhs : Squarefree (prodSubset p q I₀ J₀) :=
    squarefree_prodSubset hp hq hp_inj hq_inj hpq I₀ J₀
  rw [Nat.Squarefree.ext_iff hsq_d hsq_rhs]
  intro r hr
  rw [prime_dvd_prodSubset_iff hp hq hr]
  constructor
  · intro hrd
    rcases (prime_dvd_prodSubset_iff hp hq hr).mp (dvd_trans hrd hd) with
      ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl ⟨i, Finset.mem_filter.mpr ⟨hi, hrd⟩, rfl⟩
    · exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hj, hrd⟩, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2

/-- The witness set `gcdWitnessSet k` has cardinality `2 ^ k`. -/
theorem gcdWitnessSet_card (k : ℕ) : (gcdWitnessSet k).card = 2 ^ k := by
  let p : Fin k → ℕ := fun i ↦ witnessPrimeP i.1
  let q : Fin k → ℕ := fun j ↦ witnessPrimeQ j.1
  have hp : ∀ i, (p i).Prime := fun i ↦ witnessPrimeP_prime i.1
  have hq : ∀ j, (q j).Prime := fun j ↦ witnessPrimeQ_prime j.1
  have hp_inj : Function.Injective p := fun i₁ i₂ h ↦ Fin.ext (witnessPrimeP_injective h)
  have hq_inj : Function.Injective q := fun j₁ j₂ h ↦ Fin.ext (witnessPrimeQ_injective h)
  have hpq : ∀ i j, p i ≠ q j := fun i j ↦ witnessPrimeP_ne_witnessPrimeQ i.1 j.1
  have hinj : Function.Injective (fun I : Finset (Fin k) ↦ prodSubset p q I (Finset.univ \ I)) :=
    fun I₁ I₂ h ↦ (prodSubset_inj hp hq hp_inj hq_inj hpq h).1
  rw [gcdWitnessSet_def]
  change (Finset.univ.image (fun I : Finset (Fin k) ↦ prodSubset p q I (Finset.univ \ I))).card =
    2 ^ k
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- The witness set `gcdWitnessSet k` satisfies `IsValidGcdSet`. -/
theorem isValidGcdSet_gcdWitnessSet (k : ℕ) : IsValidGcdSet (gcdWitnessSet k) := by
  let p : Fin k → ℕ := fun i ↦ witnessPrimeP i.1
  let q : Fin k → ℕ := fun j ↦ witnessPrimeQ j.1
  have hp : ∀ i, (p i).Prime := fun i ↦ witnessPrimeP_prime i.1
  have hq : ∀ j, (q j).Prime := fun j ↦ witnessPrimeQ_prime j.1
  have hp_inj : Function.Injective p := fun i₁ i₂ h ↦ Fin.ext (witnessPrimeP_injective h)
  have hq_inj : Function.Injective q := fun j₁ j₂ h ↦ Fin.ext (witnessPrimeQ_injective h)
  have hpq : ∀ i j, p i ≠ q j := fun i j ↦ witnessPrimeP_ne_witnessPrimeQ i.1 j.1
  have hmem : ∀ s, s ∈ gcdWitnessSet k ↔
      ∃ I : Finset (Fin k), prodSubset p q I (Finset.univ \ I) = s := by
    intro s
    rw [gcdWitnessSet_def]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  refine ⟨fun s hs ↦ ?_, fun s hs d hd ↦ ?_⟩
  · obtain ⟨I, rfl⟩ := (hmem s).mp hs
    exact prodSubset_pos hp hq I (Finset.univ \ I)
  · obtain ⟨I, rfl⟩ := (hmem s).mp hs
    let J := Finset.univ \ I
    obtain ⟨I₀, hI₀, J₀, hJ₀, rfl⟩ :=
      exists_subset_eq_of_dvd_prodSubset hp hq hp_inj hq_inj hpq hd
    let I' := I₀ ∪ (J \ J₀)
    let J' := J₀ ∪ (I \ I₀)
    have hcomp : Finset.univ \ I' = J' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, I', J', J]
      have hxI : x ∈ I₀ → x ∈ I := fun h ↦ hI₀ h
      have hxJ : x ∈ J₀ → x ∉ I := fun h ↦ (Finset.mem_sdiff.mp (hJ₀ h)).2
      by_cases h1 : x ∈ I <;> by_cases h2 : x ∈ I₀ <;> by_cases h3 : x ∈ J₀ <;>
        simp_all
    have hI_inter : I ∩ I' = I₀ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, I', J]
      constructor
      · rintro ⟨hxI, hx₀ | ⟨hxnI, _⟩⟩
        · exact hx₀
        · exact absurd hxI hxnI
      · intro hx₀
        exact ⟨hI₀ hx₀, Or.inl hx₀⟩
    have hJ_inter : J ∩ J' = J₀ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        true_and, J', J]
      constructor
      · rintro ⟨hxJ, hx₀ | ⟨hxI, _⟩⟩
        · exact hx₀
        · exact absurd hxI hxJ
      · intro hx₀
        exact ⟨(Finset.mem_sdiff.mp (hJ₀ hx₀)).2, Or.inl hx₀⟩
    refine ⟨prodSubset p q I' J', ⟨(hmem _).mpr ⟨I', by rw [hcomp]⟩, ?_⟩, ?_⟩
    · rw [gcd_prodSubset hp hq hp_inj hq_inj hpq, hI_inter, hJ_inter]
    · rintro t₂ ⟨ht₂_mem, hgcd₂⟩
      obtain ⟨I₂, rfl⟩ := (hmem t₂).mp ht₂_mem
      rw [gcd_prodSubset hp hq hp_inj hq_inj hpq] at hgcd₂
      obtain ⟨hleft, hright⟩ := prodSubset_inj hp hq hp_inj hq_inj hpq hgcd₂
      have hI₂ : I₂ = I' := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, I', J]
        by_cases hxI : x ∈ I
        · have hx₁ : x ∈ I₀ ↔ x ∈ I₂ := by
            have := Finset.ext_iff.mp hleft x
            simpa only [Finset.mem_inter, hxI, true_and, eq_iff_iff] using this.symm
          constructor
          · intro hx₂
            exact Or.inl (hx₁.mpr hx₂)
          · rintro (hx₀ | ⟨hxJ, _⟩)
            · exact hx₁.mp hx₀
            · exact absurd hxI hxJ
        · have hxJ : x ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI⟩
          have hxnI₀ : x ∉ I₀ := fun h ↦ hxI (hI₀ h)
          have hx₂ : x ∈ J₀ ↔ x ∉ I₂ := by
            have := Finset.ext_iff.mp hright x
            simpa only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              hxI, not_false_eq_true, eq_iff_iff] using this.symm
          constructor
          · intro hx_in
            refine Or.inr ⟨hxI, fun hxJ₀ ↦ hx₂.mp hxJ₀ hx_in⟩
          · rintro (hx₀ | ⟨_, hxnJ₀⟩)
            · exact absurd hx₀ hxnI₀
            · exact not_not.mp (mt hx₂.mpr hxnJ₀)
      rw [hI₂, hcomp]

/-! ### Necessity: Squarefreeness and Divisor Counting -/

/-- For every `s ∈ S` in a valid set `S`, the map `a ↦ Nat.gcd a s` is a bijection from `S` onto
`s.divisors`, so `S.card = s.divisors.card`. -/
theorem card_eq_card_divisors_of_isValidGcdSet {S : Finset ℕ} (hS : IsValidGcdSet S)
    {s : ℕ} (hs : s ∈ S) : S.card = s.divisors.card := by
  refine Finset.card_bij (fun a _ ↦ Nat.gcd a s) (fun a _ ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    (fun d hd ↦ ?_)
  · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a s, (hS.1 s hs).ne'⟩
  · have hdvd : Nat.gcd a₁ s ∣ s := Nat.gcd_dvd_right a₁ s
    obtain ⟨t, _, ht_uniq⟩ := hS.2 s hs (Nat.gcd a₁ s) hdvd
    have ha₁t : a₁ = t := ht_uniq a₁ ⟨ha₁, Nat.gcd_comm s a₁⟩
    have ha₂t : a₂ = t := ht_uniq a₂ ⟨ha₂, by rw [Nat.gcd_comm, ← heq]⟩
    exact ha₁t.trans ha₂t.symm
  · have hdvd : d ∣ s := Nat.dvd_of_mem_divisors hd
    obtain ⟨t, ⟨htS, hst⟩, _⟩ := hS.2 s hs d hdvd
    exact ⟨t, htS, by rw [Nat.gcd_comm, hst]⟩

private lemma filter_not_dvd_divisors_eq {m p f w : ℕ} (hp : p.Prime)
    (hpw : ¬ p ∣ w) (hw : w ≠ 0) (hm : m = p ^ f * w) :
    {d ∈ m.divisors | ¬ p ∣ d} = w.divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
  constructor
  · rintro ⟨⟨hd_dvd, _⟩, hpd⟩
    rw [hm] at hd_dvd
    have hcop : Nat.Coprime d (p ^ f) := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right f
    exact ⟨hcop.dvd_of_dvd_mul_left hd_dvd, hw⟩
  · rintro ⟨hdw, _⟩
    refine ⟨⟨?_, ?_⟩, fun hpd ↦ hpw (dvd_trans hpd hdw)⟩
    · rw [hm]
      exact dvd_mul_of_dvd_right hdw (p ^ f)
    · rw [hm]
      exact mul_ne_zero (pow_ne_zero f hp.ne_zero) hw

private lemma card_filter_dvd_divisors {m p f w : ℕ} (hp : p.Prime)
    (hpw : ¬ p ∣ w) (hw : w ≠ 0) (hm : m = p ^ f * w) :
    ({d ∈ m.divisors | p ∣ d}).card = f * w.divisors.card ∧
      ({d ∈ m.divisors | ¬ p ∣ d}).card = w.divisors.card := by
  have hnot : ({d ∈ m.divisors | ¬ p ∣ d}).card = w.divisors.card := by
    rw [filter_not_dvd_divisors_eq hp hpw hw hm]
  have hcop : Nat.Coprime (p ^ f) w := (hp.coprime_iff_not_dvd.mpr hpw).pow_left f
  have hcard : m.divisors.card = (f + 1) * w.divisors.card := by
    rw [hm, hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have hsplit :
      ({d ∈ m.divisors | p ∣ d}).card + ({d ∈ m.divisors | ¬ p ∣ d}).card = m.divisors.card :=
    Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d ↦ p ∣ d)
  rw [hnot, hcard] at hsplit
  have hdvd : ({d ∈ m.divisors | p ∣ d}).card = f * w.divisors.card := by
    have hmul : (f + 1) * w.divisors.card = f * w.divisors.card + w.divisors.card := by ring
    omega
  exact ⟨hdvd, hnot⟩

private lemma card_filter_dvd_set {S : Finset ℕ} (hS : IsValidGcdSet S)
    {m p f w : ℕ} (hm : m ∈ S) (hp : p.Prime) (hpm : p ∣ m)
    (hpw : ¬ p ∣ w) (hm_eq : m = p ^ f * w) :
    ({a ∈ S | p ∣ a}).card = f * w.divisors.card ∧
      ({a ∈ S | ¬ p ∣ a}).card = w.divisors.card := by
  have hm_ne : m ≠ 0 := (hS.1 m hm).ne'
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hm_eq, hw0, mul_zero] at hm_ne
    exact hm_ne rfl
  obtain ⟨hdvd_div, hnot_div⟩ := card_filter_dvd_divisors hp hpw hw_ne hm_eq
  have hdvd_eq : ({a ∈ S | p ∣ a}).card = ({d ∈ m.divisors | p ∣ d}).card := by
    refine Finset.card_bij (fun a _ ↦ Nat.gcd a m) (fun a ha ↦ ?_)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun d hd ↦ ?_)
    · have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a m, hm_ne⟩, Nat.dvd_gcd hpa hpm⟩
    · have ha₁S : a₁ ∈ S := (Finset.mem_filter.mp ha₁).1
      have ha₂S : a₂ ∈ S := (Finset.mem_filter.mp ha₂).1
      obtain ⟨t, _, ht_uniq⟩ := hS.2 m hm (Nat.gcd a₁ m) (Nat.gcd_dvd_right a₁ m)
      have ha₁t : a₁ = t := ht_uniq a₁ ⟨ha₁S, Nat.gcd_comm m a₁⟩
      have ha₂t : a₂ = t := ht_uniq a₂ ⟨ha₂S, by rw [Nat.gcd_comm, ← heq]⟩
      exact ha₁t.trans ha₂t.symm
    · obtain ⟨hd_div, hpd⟩ := Finset.mem_filter.mp hd
      obtain ⟨t, ⟨htS, hmt⟩, _⟩ := hS.2 m hm d (Nat.dvd_of_mem_divisors hd_div)
      have hpt : p ∣ t := dvd_trans hpd (by rw [← hmt]; exact Nat.gcd_dvd_right m t)
      exact ⟨t, Finset.mem_filter.mpr ⟨htS, hpt⟩, by rw [Nat.gcd_comm, hmt]⟩
  have hsplit_S : ({a ∈ S | p ∣ a}).card + ({a ∈ S | ¬ p ∣ a}).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun a ↦ p ∣ a)
  have hsplit_div :
      ({d ∈ m.divisors | p ∣ d}).card + ({d ∈ m.divisors | ¬ p ∣ d}).card = m.divisors.card :=
    Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d ↦ p ∣ d)
  have hcard_S : S.card = m.divisors.card := card_eq_card_divisors_of_isValidGcdSet hS hm
  have hnot_eq : ({a ∈ S | ¬ p ∣ a}).card = ({d ∈ m.divisors | ¬ p ∣ d}).card := by omega
  exact ⟨hdvd_eq.trans hdvd_div, hnot_eq.trans hnot_div⟩

/-- Every element of a valid set `S` is squarefree. -/
theorem squarefree_of_mem_isValidGcdSet {S : Finset ℕ} (hS : IsValidGcdSet S)
    {s : ℕ} (hs : s ∈ S) : Squarefree s := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hps : p ∣ s := dvd_trans (dvd_mul_left p p) hpp
  have hs_ne : s ≠ 0 := (hS.1 s hs).ne'
  obtain ⟨e, u, hpu, hs_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs_ne p hp.ne_one
  have he_ge2 : 2 ≤ e := by
    by_contra hlt
    have he_cases : e = 0 ∨ e = 1 := by omega
    rcases he_cases with rfl | rfl
    · rw [pow_zero, one_mul] at hs_eq
      exact hpu (hs_eq ▸ hps)
    · rw [hs_eq, pow_one] at hpp
      exact hpu ((Nat.mul_dvd_mul_iff_left hp.pos).mp hpp)
  obtain ⟨t, ⟨htS, hst⟩, _⟩ := hS.2 s hs p hps
  have hpt : p ∣ t := by rw [← hst]; exact Nat.gcd_dvd_right s t
  have hnppt : ¬ p * p ∣ t := by
    intro hppt
    have hdvd_p : p * p ∣ Nat.gcd s t := Nat.dvd_gcd hpp hppt
    rw [hst] at hdvd_p
    have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hdvd_p
    nlinarith [hp.two_le]
  let v := t / p
  have ht_eq : t = p ^ 1 * v := by
    rw [pow_one, Nat.mul_div_cancel' hpt]
  have hpv : ¬ p ∣ v := by
    intro hdv
    apply hnppt
    rw [ht_eq, pow_one]
    exact Nat.mul_dvd_mul_left p hdv
  obtain ⟨hS_dvd_s, hS_not_s⟩ := card_filter_dvd_set hS hs hp hps hpu hs_eq
  obtain ⟨hS_dvd_t, hS_not_t⟩ := card_filter_dvd_set hS htS hp hpt hpv ht_eq
  have huv : u.divisors.card = v.divisors.card := hS_not_s.symm.trans hS_not_t
  have he_eq : e * u.divisors.card = 1 * u.divisors.card := by
    rw [← hS_dvd_s, hS_dvd_t, huv]
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hs_eq, hu0, mul_zero] at hs_ne
    exact hs_ne rfl
  have hu_pos : 0 < u.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu_ne⟩
  have he1 : e = 1 := Nat.eq_of_mul_eq_mul_right hu_pos he_eq
  omega

private lemma card_eq_two_pow_primeFactors_of_mem {S : Finset ℕ} (hS : IsValidGcdSet S)
    {s : ℕ} (hs : s ∈ S) : S.card = 2 ^ s.primeFactors.card := by
  rw [card_eq_card_divisors_of_isValidGcdSet hS hs, Nat.card_divisors (hS.1 s hs).ne']
  have hsq : Squarefree s := squarefree_of_mem_isValidGcdSet hS hs
  have hprod :
      s.primeFactors.prod (fun p ↦ s.factorization p + 1) = s.primeFactors.prod (fun _ ↦ 2) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [hprod, Finset.prod_const]

/-- All elements of a valid set `S` have the same number of distinct prime factors. -/
theorem card_primeFactors_eq_of_mem_isValidGcdSet {S : Finset ℕ} (hS : IsValidGcdSet S)
    {s t : ℕ} (hs : s ∈ S) (ht : t ∈ S) : s.primeFactors.card = t.primeFactors.card := by
  have hpow : 2 ^ s.primeFactors.card = 2 ^ t.primeFactors.card := by
    rw [← card_eq_two_pow_primeFactors_of_mem hS hs, ← card_eq_two_pow_primeFactors_of_mem hS ht]
  exact Nat.pow_right_injective (by norm_num) hpow

/-- Every valid set `S` has cardinality `0` or `2 ^ k` for some `k : ℕ`. -/
theorem card_eq_zero_or_two_pow_of_isValidGcdSet {S : Finset ℕ} (hS : IsValidGcdSet S) :
    S.card = 0 ∨ ∃ k : ℕ, S.card = 2 ^ k := by
  by_cases hne : S.Nonempty
  · obtain ⟨s, hs⟩ := hne
    exact Or.inr ⟨s.primeFactors.card, card_eq_two_pow_primeFactors_of_mem hS hs⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Or.inl Finset.card_empty

/-! ### Main Classification Theorems -/

/-- Classification of all possible cardinalities of a finite set `S : Finset ℕ` of positive
integers satisfying `IsValidGcdSet S`: the attainable sizes are `0` and `2 ^ k` for `k : ℕ`. -/
theorem problem5_iff (n : ℕ) :
    (∃ S : Finset ℕ, IsValidGcdSet S ∧ S.card = n) ↔ n = 0 ∨ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact card_eq_zero_or_two_pow_of_isValidGcdSet hS
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨∅, isValidGcdSet_empty, Finset.card_empty⟩
    · exact ⟨gcdWitnessSet k, isValidGcdSet_gcdWitnessSet k, gcdWitnessSet_card k⟩

private lemma isValidGcdSetPNat_iff_map_coe (S : Finset ℕ+) :
    IsValidGcdSetPNat S ↔ IsValidGcdSet (S.map ⟨PNat.val, PNat.coe_injective⟩) := by
  rw [isValidGcdSetPNat_iff, isValidGcdSet_iff]
  constructor
  · intro hS
    refine ⟨fun n hn ↦ ?_, fun s' hs' d hd ↦ ?_⟩
    · obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hn
      exact s.pos
    · obtain ⟨s, hs, hss'⟩ := Finset.mem_map.mp hs'
      change s.1 = s' at hss'
      subst hss'
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd s.pos
      let d' : ℕ+ := ⟨d, hd_pos⟩
      have hd' : d' ∣ s := PNat.dvd_iff.mpr hd
      obtain ⟨t, ⟨htS, hgcd⟩, ht_uniq⟩ := hS s hs d' hd'
      refine ⟨t.1, ⟨Finset.mem_map.mpr ⟨t, htS, rfl⟩, ?_⟩, ?_⟩
      · exact (PNat.gcd_coe s t).symm.trans (congrArg PNat.val hgcd)
      · rintro u ⟨hu_mem, hu_gcd⟩
        obtain ⟨u', hu'S, hu'u⟩ := Finset.mem_map.mp hu_mem
        change u'.1 = u at hu'u
        subst hu'u
        have hu'_gcd : PNat.gcd s u' = d' := PNat.eq ((PNat.gcd_coe s u').trans hu_gcd)
        exact congrArg PNat.val (ht_uniq u' ⟨hu'S, hu'_gcd⟩)
  · rintro ⟨_, hmap⟩ s hs d hd
    have hs' : (s : ℕ) ∈ S.map ⟨PNat.val, PNat.coe_injective⟩ :=
      Finset.mem_map.mpr ⟨s, hs, rfl⟩
    obtain ⟨t', ⟨ht'_mem, hgcd⟩, ht'_uniq⟩ := hmap s.1 hs' d.1 (PNat.dvd_iff.mp hd)
    obtain ⟨t, htS, htt'⟩ := Finset.mem_map.mp ht'_mem
    change t.1 = t' at htt'
    subst htt'
    refine ⟨t, ⟨htS, PNat.eq ((PNat.gcd_coe s t).trans hgcd)⟩, ?_⟩
    rintro u ⟨huS, hu_gcd⟩
    have hu_mem : (u : ℕ) ∈ S.map ⟨PNat.val, PNat.coe_injective⟩ :=
      Finset.mem_map.mpr ⟨u, huS, rfl⟩
    have hu'_gcd : Nat.gcd s.1 u.1 = d.1 :=
      (PNat.gcd_coe s u).symm.trans (congrArg PNat.val hu_gcd)
    exact PNat.coe_injective (ht'_uniq u.1 ⟨hu_mem, hu'_gcd⟩)

/-- Equivalent classification on `Finset ℕ+`: a finite set `S : Finset ℕ+` satisfying
`IsValidGcdSetPNat S` of cardinality `n` exists if and only if `n = 0` or `n = 2 ^ k`. -/
theorem problem5_pnat_iff (n : ℕ) :
    (∃ S : Finset ℕ+, IsValidGcdSetPNat S ∧ S.card = n) ↔ n = 0 ∨ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hmap : IsValidGcdSet (S.map ⟨PNat.val, PNat.coe_injective⟩) :=
      (isValidGcdSetPNat_iff_map_coe S).mp hS
    have hcard : (S.map ⟨PNat.val, PNat.coe_injective⟩).card = S.card := Finset.card_map _
    rw [← hcard]
    exact card_eq_zero_or_two_pow_of_isValidGcdSet hmap
  · intro hn
    obtain ⟨S, hS, hcard⟩ := (problem5_iff n).mpr hn
    classical
    let S' : Finset ℕ+ := S.attach.map
      ⟨fun x : {x : ℕ // x ∈ S} ↦ (⟨x.1, hS.1 x.1 x.2⟩ : ℕ+),
        fun a b h ↦ Subtype.ext (congrArg PNat.val h)⟩
    have hmap_eq : S'.map ⟨PNat.val, PNat.coe_injective⟩ = S := by
      ext m
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, S']
      constructor
      · rintro ⟨u, ⟨w, hw, _, hwu⟩, hum⟩
        rw [← hum, ← hwu]
        exact hw
      · intro hm
        exact ⟨⟨m, hS.1 m hm⟩, ⟨m, hm, Finset.mem_attach S ⟨m, hm⟩, rfl⟩, rfl⟩
    refine ⟨S', (isValidGcdSetPNat_iff_map_coe S').mpr (by rw [hmap_eq]; exact hS), ?_⟩
    rw [← hcard, ← hmap_eq]
    exact (Finset.card_map _).symm

end Papers.arxiv_2406_11094
