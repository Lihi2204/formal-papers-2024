module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2407_17692.Endomorphisms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Prime-Tree Counting and Divisor Recurrence in the Cyclic Free Magma

This module formalizes the Euclid property for irreducibles, shifted Catalan numbers
$c_n = C_{n-1}$, the prime-tree counting sequence $\Pi_n$, and the proper-divisor recurrence in
Section 3 of Carles Cardó, *Arithmetic and $k$-maximality of the
cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.irreducible_dvd_mul_iff`,
  `Papers.arxiv_2407_17692.FreeAddMagma.magmaCatalan`,
  `Papers.arxiv_2407_17692.FreeAddMagma.primeLengthFinset`,
  `Papers.arxiv_2407_17692.FreeAddMagma.primeCount`,
  `FreeAddMagma.primeCount_eq_magmaCatalan_of_prime`,
  `FreeAddMagma.primeCount_eq_sub_sum`,
  `Papers.arxiv_2407_17692.FreeAddMagma.primeCountComp`,
  `FreeAddMagma.primeCount_eq_primeCountComp`

## Source correspondence

- `\label{CountingPrimes}`: `FreeAddMagma.magmaCatalan`, `FreeAddMagma.primeCount`,
  `FreeAddMagma.primeCount_eq_magmaCatalan_of_prime`, `FreeAddMagma.primeCount_eq_sub_sum`,
  `FreeAddMagma.primeCountComp`, `FreeAddMagma.primeCount_eq_primeCountComp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 1: Euclid property, shifted Catalan numbers, $\Pi_n$, and divisor recurrence -/

section PrimeLengthAndRecurrence

/-- Euclid-type left-divisibility characterization for an irreducible element `p` of
`FreeAddMagma Unit`: `p` left-divides `a * b` if and only if `p` left-divides `a`, or `a = 1` and
`p` left-divides `b`. -/
theorem irreducible_dvd_mul_iff {p a b : FreeAddMagma Unit} (hp : Irreducible p) :
    p ∣ a * b ↔ p ∣ a ∨ a = 1 ∧ p ∣ b := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · rcases equidivisible hc.symm with ⟨u, ha_eq, _⟩ | ⟨v, hp_eq, hb_eq⟩
    · exact Or.inl ⟨u, ha_eq⟩
    · rcases (irreducible_iff.mp hp).2 a v hp_eq with rfl | rfl
      · rw [one_mul] at hp_eq
        exact Or.inr ⟨rfl, c, by rw [hb_eq, ← hp_eq]⟩
      · rw [mul_one] at hp_eq
        exact Or.inl ⟨1, by rw [hp_eq, mul_one]⟩
  · rintro (⟨u, rfl⟩ | ⟨rfl, u, rfl⟩)
    · exact ⟨u * b, mul_assoc p u b⟩
    · exact ⟨u, one_mul (p * u)⟩

/-- If an irreducible element `p` of `FreeAddMagma Unit` left-divides `a * b`, then `p`
left-divides `a` or `p` left-divides `b`. -/
theorem irreducible_dvd_or_dvd {p a b : FreeAddMagma Unit} (hp : Irreducible p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  ((irreducible_dvd_mul_iff hp).mp h).imp id And.right

/-- Number $c_n = |(\mathbb{M})_n|$ of elements of `FreeAddMagma Unit` of length `n`, equal to `0`
at `n = 0` and the shifted Catalan number `catalan (n - 1)` for `1 ≤ n`. -/
def magmaCatalan (n : ℕ) : ℕ :=
  (univLengthFinset n).card

theorem magmaCatalan_def (n : ℕ) : magmaCatalan n = (univLengthFinset n).card := rfl

@[simp]
theorem magmaCatalan_zero : magmaCatalan 0 = 0 := by simp [magmaCatalan_def]

/-- For `1 ≤ n`, `magmaCatalan n` equals the Catalan number `catalan (n - 1)`. -/
theorem magmaCatalan_eq_catalan {n : ℕ} (hn : 1 ≤ n) : magmaCatalan n = catalan (n - 1) :=
  card_univLengthFinset hn

/-- Index-shift identity $c_{n+1} = C_n$ relating `magmaCatalan` and `catalan`. -/
theorem magmaCatalan_succ (n : ℕ) : magmaCatalan (n + 1) = catalan n :=
  magmaCatalan_eq_catalan (Nat.succ_pos n)

/-- Every positive homogeneous slice of `FreeAddMagma Unit` has strictly positive cardinality
`0 < magmaCatalan n`. -/
theorem magmaCatalan_pos {n : ℕ} (hn : 1 ≤ n) : 0 < magmaCatalan n := by
  rw [magmaCatalan_eq_catalan hn]
  have hpos : 0 < (n - 1).centralBinom := Nat.centralBinom_pos (n - 1)
  rw [← succ_mul_catalan_eq_centralBinom (n - 1)] at hpos
  exact Nat.pos_of_mul_pos_left hpos

@[simp] theorem magmaCatalan_one : magmaCatalan 1 = 1 := card_univLengthFinset_one
@[simp] theorem magmaCatalan_two : magmaCatalan 2 = 1 := card_univLengthFinset_two
@[simp] theorem magmaCatalan_three : magmaCatalan 3 = 2 := card_univLengthFinset_three
@[simp] theorem magmaCatalan_four : magmaCatalan 4 = 5 := card_univLengthFinset_four
@[simp] theorem magmaCatalan_five : magmaCatalan 5 = 14 := card_univLengthFinset_five

/-- Finite set $(\mathscr{P})_n$ of irreducible (prime) elements of `FreeAddMagma Unit` of length
`n`. -/
noncomputable def primeLengthFinset (n : ℕ) : Finset (FreeAddMagma Unit) :=
  @Finset.filter (FreeAddMagma Unit) Irreducible (Classical.decPred Irreducible)
    (univLengthFinset n)

theorem primeLengthFinset_def (n : ℕ) :
    primeLengthFinset n =
      @Finset.filter (FreeAddMagma Unit) Irreducible (Classical.decPred Irreducible)
        (univLengthFinset n) := rfl

@[simp, grind =]
theorem mem_primeLengthFinset {n : ℕ} {x : FreeAddMagma Unit} :
    x ∈ primeLengthFinset n ↔ x.length = n ∧ Irreducible x := by
  simp [primeLengthFinset_def]

@[simp, norm_cast]
theorem coe_primeLengthFinset (n : ℕ) :
    (primeLengthFinset n : Set (FreeAddMagma Unit)) =
      {x : FreeAddMagma Unit | x.length = n ∧ Irreducible x} := by
  ext x; simp

/-- Set coercion of `primeLengthFinset n` coincides with `lengthSlice {x | Irreducible x} n`. -/
theorem coe_primeLengthFinset_eq_lengthSlice (n : ℕ) :
    (primeLengthFinset n : Set (FreeAddMagma Unit)) =
      lengthSlice {x : FreeAddMagma Unit | Irreducible x} n := by
  ext x; simp [and_comm]

@[simp]
theorem primeLengthFinset_zero : primeLengthFinset 0 = ∅ := by
  ext x; simp [primeLengthFinset_def]

@[simp]
theorem primeLengthFinset_one : primeLengthFinset 1 = ∅ := by
  ext x
  simp only [mem_primeLengthFinset, Finset.notMem_empty, length_eq_one_iff, iff_false]
  rintro ⟨rfl, hirr⟩
  exact not_irreducible_one hirr

/-- Every prime element of length `n` lies in `univLengthFinset n`. -/
theorem primeLengthFinset_subset_univLengthFinset (n : ℕ) :
    primeLengthFinset n ⊆ univLengthFinset n :=
  fun _ hx ↦ mem_univLengthFinset.mpr (mem_primeLengthFinset.mp hx).1

/-- When `p` is a prime natural number, every element of `FreeAddMagma Unit` of length `p` is
irreducible, so `primeLengthFinset p = univLengthFinset p`. -/
theorem primeLengthFinset_of_prime {p : ℕ} (hp : Nat.Prime p) :
    primeLengthFinset p = univLengthFinset p := by
  ext x
  simp only [mem_primeLengthFinset, mem_univLengthFinset, and_iff_left_iff_imp]
  exact fun hlen ↦ irreducible_of_prime_length (hlen ▸ hp)

/-- Number $\Pi_n = |(\mathscr{P})_n|$ of irreducible (prime) elements of `FreeAddMagma Unit` of
length `n`. -/
noncomputable def primeCount (n : ℕ) : ℕ :=
  (primeLengthFinset n).card

theorem primeCount_def (n : ℕ) : primeCount n = (primeLengthFinset n).card := rfl

@[simp] theorem primeCount_zero : primeCount 0 = 0 := by simp [primeCount_def]
@[simp] theorem primeCount_one : primeCount 1 = 0 := by simp [primeCount_def]

/-- The number of prime trees of length `n` is at most `(univLengthFinset n).card`. -/
theorem primeCount_le_card_univLengthFinset (n : ℕ) :
    primeCount n ≤ (univLengthFinset n).card :=
  Finset.card_le_card (primeLengthFinset_subset_univLengthFinset n)

/-- The number of prime trees of length `n` is bounded above by `magmaCatalan n`. -/
theorem primeCount_le_magmaCatalan (n : ℕ) : primeCount n ≤ magmaCatalan n :=
  primeCount_le_card_univLengthFinset n

/-- For every prime natural number `p`, $\Pi_p = c_p$. -/
theorem primeCount_eq_magmaCatalan_of_prime {p : ℕ} (hp : Nat.Prime p) :
    primeCount p = magmaCatalan p := by
  rw [primeCount_def, primeLengthFinset_of_prime hp, magmaCatalan_def]

/-- For every prime natural number `p`, $\Pi_p = C_{p-1}$. -/
theorem primeCount_of_prime {p : ℕ} (hp : Nat.Prime p) :
    primeCount p = catalan (p - 1) := by
  rw [primeCount_eq_magmaCatalan_of_prime hp, magmaCatalan_eq_catalan hp.one_lt.le]

/-- Decomposition of `(univLengthFinset n).card` for `1 < n` into prime elements of length `n` and
composite elements factored uniquely by their leftmost prime divisor of proper length `1 < d < n`.
-/
theorem card_univLengthFinset_eq_primeCount_add_sum {n : ℕ} (hn : 1 < n) :
    (univLengthFinset n).card =
      primeCount n +
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCount d * (univLengthFinset (n / d)).card := by
  classical
  let compSet : Finset (FreeAddMagma Unit) :=
    (univLengthFinset n).filter fun x ↦ ¬ Irreducible x
  have hpart : (univLengthFinset n).card = primeCount n + compSet.card := by
    have h := Finset.card_filter_add_card_filter_not (s := univLengthFinset n) Irreducible
    have hfilter : (univLengthFinset n).filter Irreducible = primeLengthFinset n := by
      ext x; simp
    rw [hfilter, ← primeCount_def] at h
    exact h.symm
  rw [hpart]
  congr 1
  let divs : Finset ℕ := (Nat.divisors n).filter fun d ↦ 1 < d ∧ d < n
  let sig : Finset (Σ _ : ℕ, FreeAddMagma Unit × FreeAddMagma Unit) :=
    divs.sigma fun d ↦ primeLengthFinset d ×ˢ univLengthFinset (n / d)
  have hsig_card :
      sig.card = ∑ d ∈ divs, primeCount d * (univLengthFinset (n / d)).card := by
    simp [sig, Finset.card_sigma, Finset.card_product, primeCount_def]
  rw [← hsig_card]
  symm
  refine Finset.card_bij (fun s _ ↦ s.2.1 * s.2.2) ?_ ?_ ?_
  · rintro ⟨d, p, y⟩ hs
    simp only [sig, divs, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_product, mem_primeLengthFinset, mem_univLengthFinset] at hs
    rcases hs with ⟨⟨⟨hdvd, _⟩, hd1, hdn⟩, ⟨hp_len, hp_irr⟩, hy_len⟩
    have hmul_len : (p * y).length = n := by
      rw [length_mul, hp_len, hy_len, Nat.mul_div_cancel' hdvd]
    have hy_gt : 1 < y.length := by
      rcases hdvd with ⟨k, rfl⟩
      rw [hy_len, Nat.mul_div_cancel_left k (by omega)]
      nlinarith
    have hy_ne : y ≠ 1 := ne_one_iff_two_le_length.mpr (by omega)
    have hpy_not_irr : ¬ Irreducible (p * y) := fun hirr ↦
      ((irreducible_iff.mp hirr).2 p y rfl).elim hp_irr.ne_one hy_ne
    exact Finset.mem_filter.mpr ⟨mem_univLengthFinset.mpr hmul_len, hpy_not_irr⟩
  · rintro ⟨d₁, p₁, y₁⟩ hs₁ ⟨d₂, p₂, y₂⟩ hs₂ heq
    simp only [sig, Finset.mem_sigma, Finset.mem_product, mem_primeLengthFinset] at hs₁ hs₂
    obtain ⟨hp_eq, hy_eq⟩ := eq_and_eq_of_irreducible_mul_eq_mul hs₁.2.1.2 hs₂.2.1.2 heq
    have hd_eq : d₁ = d₂ := by rw [← hs₁.2.1.1, hp_eq, hs₂.2.1.1]
    subst hd_eq hp_eq hy_eq
    rfl
  · intro x hx
    simp only [compSet, Finset.mem_filter, mem_univLengthFinset] at hx
    rcases hx with ⟨hx_len, hx_not_irr⟩
    have hx_ne : x ≠ 1 := ne_one_iff_two_le_length.mpr (by omega)
    obtain ⟨⟨p, hp_irr⟩, y, hy_ne, rfl⟩ :=
      (not_irreducible_iff_exists_irreducible_mul hx_ne).mp hx_not_irr
    change (p * y).length = n at hx_len
    rw [length_mul] at hx_len
    have hp_ge : 2 ≤ p.length := ne_one_iff_two_le_length.mp hp_irr.ne_one
    have hy_ge : 2 ≤ y.length := ne_one_iff_two_le_length.mp hy_ne
    have hdvd : p.length ∣ n := ⟨y.length, hx_len.symm⟩
    have hp_lt : p.length < n := by nlinarith
    have hy_div : y.length = n / p.length := by
      rw [← hx_len, Nat.mul_div_cancel_left y.length (by omega)]
    refine ⟨⟨p.length, p, y⟩, ?_, rfl⟩
    simp only [sig, divs, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_product, mem_primeLengthFinset, mem_univLengthFinset]
    exact ⟨⟨⟨hdvd, by omega⟩, by omega, hp_lt⟩, ⟨trivial, hp_irr⟩, hy_div⟩

/-- Proper-divisor additive decomposition $c_n = \Pi_n + \sum_{1 < d < n, d \mid n} \Pi_d c_{n/d}$
for `1 < n`. -/
theorem magmaCatalan_eq_primeCount_add_sum {n : ℕ} (hn : 1 < n) :
    magmaCatalan n =
      primeCount n +
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCount d * magmaCatalan (n / d) :=
  card_univLengthFinset_eq_primeCount_add_sum hn

/-- Natural-number divisor recurrence $\Pi_n = c_n - \sum_{1 < d < n, d \mid n} \Pi_d c_{n/d}$ for
`1 < n`. -/
theorem primeCount_eq_sub_sum {n : ℕ} (hn : 1 < n) :
    primeCount n =
      magmaCatalan n -
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCount d * magmaCatalan (n / d) := by
  have h := magmaCatalan_eq_primeCount_add_sum hn
  omega

/-- Integer-valued divisor recurrence $\Pi_n = c_n - \sum_{1 < d < n, d \mid n} \Pi_d c_{n/d}$ for
`1 < n`. -/
theorem natCast_primeCount_eq_sub_sum {n : ℕ} (hn : 1 < n) :
    (primeCount n : ℤ) =
      (magmaCatalan n : ℤ) -
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          (primeCount d : ℤ) * (magmaCatalan (n / d) : ℤ) := by
  have h : (magmaCatalan n : ℤ) =
      (primeCount n : ℤ) +
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          (primeCount d : ℤ) * (magmaCatalan (n / d) : ℤ) := by
    exact_mod_cast magmaCatalan_eq_primeCount_add_sum hn
  linarith

/-- Computable recursive mirror of `FreeAddMagma.primeCount` defined via the proper-divisor
recurrence from `magmaCatalan`. -/
def primeCountComp : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    magmaCatalan (n + 2) -
      ∑ d ∈ ((Nat.divisors (n + 2)).filter (fun d ↦ 1 < d ∧ d < n + 2)).attach,
        primeCountComp d.1 * magmaCatalan ((n + 2) / d.1)
termination_by n => n
decreasing_by
  exact (Finset.mem_filter.mp d.2).2.2

@[simp] theorem primeCountComp_zero : primeCountComp 0 = 0 := by rw [primeCountComp]
@[simp] theorem primeCountComp_one : primeCountComp 1 = 0 := by rw [primeCountComp]

/-- Unfolding lemma for `primeCountComp` at `1 < n`. -/
theorem primeCountComp_of_one_lt {n : ℕ} (hn : 1 < n) :
    primeCountComp n =
      magmaCatalan n -
        ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCountComp d * magmaCatalan (n / d) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [primeCountComp]
  exact congrArg (magmaCatalan (m + 2) - ·)
    (Finset.sum_attach _ fun x ↦ primeCountComp x * magmaCatalan ((m + 2) / x))

/-- `FreeAddMagma.primeCount` agrees everywhere with its computable recursive mirror
`FreeAddMagma.primeCountComp`. -/
theorem primeCount_eq_primeCountComp (n : ℕ) : primeCount n = primeCountComp n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [primeCount_eq_sub_sum (by omega), primeCountComp_of_one_lt (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun d hd ↦ by rw [ih d (Finset.mem_filter.mp hd).2.2]

end PrimeLengthAndRecurrence


end FreeAddMagma

end Papers.arxiv_2407_17692
