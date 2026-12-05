module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_10331.CyclotomicIdentities
public import Papers.arxiv_2408_10331.Solutions

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Heterogeneous Two-Dice Relabeling, `(6, 5)` Counterexample, and Prime-Power Families

This module formalizes Section 7 of Yikai Chao, Josh Gabel, Carlye
Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials*
(`arXiv:2408.10331v2`), in Lean with standard axioms.

For two prime-sized dice `(p, q)`, the standard pair `s(standardDie p, standardDie q)` is the
unique heterogeneous two-dice relabeling. By contrast, as noted in the Section 7 Remark (replacing
`v1`'s Conjecture 7.2), uniqueness fails for coprime sizes `r, s`: factoring the `(5, 6)`
frequency polynomial into `X Φ_5 Φ_6` and `X Φ_2 Φ_3` yields the nonnegative generating polynomials
of `heteroFiveCounterDie` (`{1, 3, 4, 5, 7}`) and `sichermanDie1` (`{1, 2, 2, 3, 3, 4}`), giving
the `(5, 6)` counterexample `s(heteroFiveCounterDie, sichermanDie1)`. Finally, for prime `p` and
`1 ≤ k`, there are precisely `k` heterogeneous two-dice pairs of sizes `p` and `p^k`, indexed by
`i ∈ {1, ..., k}`.

## Main declarations

* `Papers.arxiv_2408_10331.heteroTwoDicePair_primes_iff`,
  `Papers.arxiv_2408_10331.set_heteroTwoDicePair_primes`,
  `Papers.arxiv_2408_10331.ncard_heteroTwoDicePair_primes`: uniqueness for prime sizes `p, q`.
* `Papers.arxiv_2408_10331.HeteroCoprimeUniqueConjecture`,
  `Papers.arxiv_2408_10331.heteroFiveCounterDie`,
  `Papers.arxiv_2408_10331.sichermanDie1_genPoly_eq_X_mul_cyclotomic`,
  `Papers.arxiv_2408_10331.genPoly_heteroFiveCounterDie_eq_X_mul_cyclotomic`,
  `Papers.arxiv_2408_10331.remark_five_six_cyclotomic_factorization`,
  `Papers.arxiv_2408_10331.isHeteroTwoDicePair_six_five_counterexample`,
  `Papers.arxiv_2408_10331.not_heteroCoprimeUniqueConjecture`: formalization of the Section 7
  Remark (`v2`, replacing `v1`'s Conjecture 7.2) and `(5, 6)` counterexample.
* `Papers.arxiv_2408_10331.heteroPrimePowerDie1`,
  `Papers.arxiv_2408_10331.heteroPrimePowerDie2`,
  `Papers.arxiv_2408_10331.isHeteroTwoDicePair_prime_prime_pow_iff`,
  `Papers.arxiv_2408_10331.injOn_heteroPrimePowerPair`,
  `Papers.arxiv_2408_10331.ncard_heteroTwoDicePair_prime_prime_pow`,
  `Papers.arxiv_2408_10331.two_pow_two_hetero_pairs`: classification and count `k` of `(p, p^k)`
  relabelings, plus the `p = 2, k = 2` example.

## Source correspondence

* Section 1 (`customprop`) & Section 7 Proposition 7.1:
  `heteroTwoDicePair_primes_iff`, `set_heteroTwoDicePair_primes`,
  `ncard_heteroTwoDicePair_primes`.
* Section 7 Remark (`Revisiting_Dice_Cyclotomic.tex:1374-1376`, replacing `v1`'s Conjecture 7.2):
  `HeteroCoprimeUniqueConjecture`, `heteroFiveCounterDie`,
  `sichermanDie1_genPoly_eq_X_mul_cyclotomic`,
  `genPoly_heteroFiveCounterDie_eq_X_mul_cyclotomic`,
  `remark_five_six_cyclotomic_factorization`, `isHeteroTwoDicePair_six_five_counterexample`,
  `not_heteroCoprimeUniqueConjecture`, `not_heteroCoprimeUniqueConjecture_two_le`.
* Section 7 Lemma 7.3 (`\label{lem:prime_power}`, `Revisiting_Dice_Cyclotomic.tex:1393`):
  `heteroPrimePowerDie1`, `heteroPrimePowerDie2`, `isHeteroTwoDicePair_prime_prime_pow_iff`,
  `injOn_heteroPrimePowerPair`, `ncard_heteroTwoDicePair_prime_prime_pow`,
  `two_pow_two_hetero_pairs`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Prime-Sized Heterogeneous Two-Dice Pairs (Proposition 7.1) -/

private lemma genPoly_standardDie_prime {p : ℕ} (hp : p.Prime) :
    (standardDie p).genPoly = Polynomial.X * Polynomial.cyclotomic p ℤ := by
  rw [genPoly_standardDie_eq_X_mul_prod_cyclotomic hp.pos, hp.divisors,
    Finset.erase_insert (by simp [hp.ne_one.symm]), Finset.prod_singleton]

private lemma prime_dvd_mul_pow_eq_zero {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : p = p ^ a * q ^ b) : b = 0 := by
  by_contra hb0
  have hqdvd : q ∣ p := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self q hb0) (p ^ a)
  exact hpq ((hp.eq_one_or_self_of_dvd q hqdvd).resolve_left hq.ne_one).symm

/-- Proposition 7.1: For any primes `p` and `q` (distinct or equal), the only heterogeneous
two-dice pair of sizes `p` and `q` is `s(standardDie p, standardDie q)`. -/
theorem heteroTwoDicePair_primes_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {P : Sym2 Die} :
    IsHeteroTwoDicePair p q P ↔ P = s(standardDie p, standardDie q) := by
  refine ⟨fun h ↦ ?_, fun hP ↦ ?_⟩
  · rw [isHeteroTwoDicePair_def] at h
    rcases h with ⟨D₁, D₂, hP, hD₁, hD₂, hfreq⟩
    subst hP
    rw [samePairSumFreq_iff_mul_genPoly_eq, genPoly_standardDie_prime hp,
      genPoly_standardDie_prime hq] at hfreq
    let S : Finset ℕ := {p, q}
    let e : ℕ → ℕ := fun d ↦ (if d = p then 1 else 0) + (if d = q then 1 else 0)
    have hS : ∀ d ∈ S, 1 < d := by
      intro d hd
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hp.one_lt
      · exact hq.one_lt
    have hprod : D₁.genPoly * D₂.genPoly =
        Polynomial.X ^ 2 * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := by
      rw [hfreq]
      by_cases hpq : p = q
      · subst hpq
        have hS1 : S = {p} := by simp [S]
        rw [hS1, Finset.prod_singleton]
        simp [e]; ring
      · have hprodS : (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) =
            Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ := by
          simp only [S, Finset.prod_pair hpq, e, hpq, Ne.symm hpq, ↓reduceIte, add_zero, zero_add,
            pow_one]
        rw [hprodS]; ring
    obtain ⟨c₁, c₂, hc₁, _, _⟩ := genPoly_mul_eq_cyclotomic_factorization hS hprod
    have hD1_eq : D₁ = standardDie p := by
      apply genPoly_injective
      rw [genPoly_standardDie_prime hp, hc₁]
      by_cases hpq : p = q
      · subst hpq
        have hS1 : S = {p} := by simp [S]
        have hc1_eq : D₁.genPoly = Polynomial.X * Polynomial.cyclotomic p ℤ ^ c₁ p := by
          rw [hc₁, hS1, Finset.prod_singleton]
        have hev := congrArg (Polynomial.eval 1) hc1_eq
        simp only [eval_one_genPoly, hD₁, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
          Polynomial.eval_pow, eval_one_cyclotomic_prime_int hp] at hev
        have hpow : p ^ 1 = p ^ c₁ p := Int.ofNat.inj (by simpa using hev)
        have hc1p : c₁ p = 1 := (Nat.pow_right_injective hp.two_le hpow).symm
        rw [hS1, Finset.prod_singleton, hc1p, pow_one]
      · have hev := congrArg (Polynomial.eval 1) hc₁
        simp only [S, Finset.prod_pair hpq, eval_one_genPoly, hD₁, Polynomial.eval_mul,
          Polynomial.eval_X, one_mul, Polynomial.eval_pow, eval_one_cyclotomic_prime_int hp,
          eval_one_cyclotomic_prime_int hq] at hev
        have hnat : p = p ^ c₁ p * q ^ c₁ q := Int.ofNat.inj (by simpa using hev)
        have hc1q : c₁ q = 0 := prime_dvd_mul_pow_eq_zero hp hq hpq hnat
        have hpow : p ^ 1 = p ^ c₁ p := by simpa [hc1q] using hnat
        have hc1p : c₁ p = 1 := (Nat.pow_right_injective hp.two_le hpow).symm
        simp [S, Finset.prod_pair hpq, hc1p, hc1q]
    have hD1_ne : D₁.genPoly ≠ 0 := genPoly_ne_zero_of_size_pos (hD₁ ▸ hp.pos)
    have hD2_eq : D₂ = standardDie q := by
      apply genPoly_injective
      apply mul_left_cancel₀ hD1_ne
      rw [hfreq, hD1_eq, genPoly_standardDie_prime hp, genPoly_standardDie_prime hq]
    rw [hD1_eq, hD2_eq]
  · rw [hP, isHeteroTwoDicePair_mk_iff]
    exact ⟨Or.inl ⟨size_standardDie p, size_standardDie q⟩, SamePairSumFreq.refl _ _⟩

/-- The set of heterogeneous two-dice pairs of prime sizes `p` and `q` is the singleton
`{s(standardDie p, standardDie q)}`. -/
theorem set_heteroTwoDicePair_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    {P : Sym2 Die | IsHeteroTwoDicePair p q P} = {s(standardDie p, standardDie q)} := by
  ext P; exact heteroTwoDicePair_primes_iff hp hq

/-- The set of heterogeneous two-dice pairs of prime sizes `p` and `q` is finite. -/
theorem set_finite_heteroTwoDicePair_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    {P : Sym2 Die | IsHeteroTwoDicePair p q P}.Finite := by
  rw [set_heteroTwoDicePair_primes hp hq]; exact Set.finite_singleton _

/-- There is a unique heterogeneous two-dice pair of prime sizes `p` and `q` (`Set.ncard`). -/
theorem ncard_heteroTwoDicePair_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ({P : Sym2 Die | IsHeteroTwoDicePair p q P}).ncard = 1 := by
  rw [set_heteroTwoDicePair_primes hp hq, Set.ncard_singleton]

/-! ### 2. Section 7 Remark (`v2`, Replacing `v1` Conjecture 7.2) and `(5, 6)` Counterexample -/

/-- Uniqueness claim discussed in the `v2` Section 7 Remark (formerly Conjecture 7.2 in `v1`):
for all coprime sizes `r, s ≥ 1`, `s(standardDie r, standardDie s)` is the unique heterogeneous
two-dice pair of sizes `r` and `s`. (Disproved in the `v2` Section 7 Remark via `(5, 6)`.) -/
def HeteroCoprimeUniqueConjecture : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
    ∀ P : Sym2 Die, IsHeteroTwoDicePair r s P → P = s(standardDie r, standardDie s)

theorem heteroCoprimeUniqueConjecture_def :
    HeteroCoprimeUniqueConjecture =
      (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
        ∀ P : Sym2 Die, IsHeteroTwoDicePair r s P → P = s(standardDie r, standardDie s)) := by
  rfl

/-- The `5`-sided companion die `{1, 3, 4, 5, 7}` with generating polynomial `X Φ_5 Φ_6`,
paired with `sichermanDie1` in the `v2` Section 7 Remark at sizes `(5, 6)`. -/
def heteroFiveCounterDie : Die where
  faces := {1, 3, 4, 5, 7}
  faces_pos l hl := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> decide

@[simp] theorem faces_heteroFiveCounterDie :
    heteroFiveCounterDie.faces = {1, 3, 4, 5, 7} := by rfl

@[simp] theorem size_heteroFiveCounterDie : heteroFiveCounterDie.size = 5 := by
  rw [← Die.card_faces]; decide

/-- Generating polynomial of `heteroFiveCounterDie`: `X + X^3 + X^4 + X^5 + X^7`. -/
theorem genPoly_heteroFiveCounterDie :
    heteroFiveCounterDie.genPoly =
      Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 7 := by
  simp [Die.genPoly_def, heteroFiveCounterDie, Multiset.insert_eq_cons]; ring

/-- Generating polynomial of `heteroFiveCounterDie` factored as `X Φ_5 Φ_6` (`v2` Section 7
Remark). -/
theorem genPoly_heteroFiveCounterDie_eq_X_mul_cyclotomic :
    heteroFiveCounterDie.genPoly =
      Polynomial.X * Polynomial.cyclotomic 5 ℤ * Polynomial.cyclotomic 6 ℤ := by
  have h5 : Polynomial.cyclotomic 5 ℤ =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [cyclotomic_prime_eq_geom_sum (by decide)]; simp [Finset.sum_range_succ]
  rw [genPoly_heteroFiveCounterDie, h5, Polynomial.cyclotomic_six]; ring

/-- Generating polynomial of `sichermanDie1` factored as `X Φ_2 Φ_3` (`v2` Section 7
Remark). -/
theorem sichermanDie1_genPoly_eq_X_mul_cyclotomic :
    sichermanDie1.genPoly =
      Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ := by
  have h1 : sichermanDie1.genPoly =
      Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [Die.genPoly_def, faces_sichermanDie1]; simp [Multiset.insert_eq_cons]; ring
  rw [h1, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three]
  ring

/-- Explicit `(6, 5)` counterexample from the `v2` Section 7 Remark (replacing `v1`
Conjecture 7.2): `Nat.Coprime 6 5`, yet `s(sichermanDie1, heteroFiveCounterDie)` is a
nonstandard `(6, 5)` two-dice relabeling. -/
theorem isHeteroTwoDicePair_six_five_counterexample :
    Nat.Coprime 6 5 ∧ IsHeteroTwoDicePair 6 5 s(sichermanDie1, heteroFiveCounterDie) ∧
      s(sichermanDie1, heteroFiveCounterDie) ≠ s(standardDie 6, standardDie 5) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [isHeteroTwoDicePair_mk_iff]
    refine ⟨Or.inl ⟨size_sichermanDie1, size_heteroFiveCounterDie⟩, ?_⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq]
    have h1 : sichermanDie1.genPoly =
        Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
      rw [Die.genPoly_def, faces_sichermanDie1]; simp [Multiset.insert_eq_cons]; ring
    have h6 : (standardDie 6).genPoly =
        Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
          Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
      rw [genPoly_standardDie_eq_X_mul_geom_sum]; simp [Finset.sum_range_succ]; ring
    have h5 : (standardDie 5).genPoly =
        Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
          Polynomial.X ^ 5 := by
      rw [genPoly_standardDie_eq_X_mul_geom_sum]; simp [Finset.sum_range_succ]; ring
    rw [h1, genPoly_heteroFiveCounterDie, h6, h5]; ring
  · intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact sichermanDie1_ne_standardDie h1
    · have hsz := congrArg Die.size h1
      rw [size_sichermanDie1, size_standardDie] at hsz
      omega

/-- Refutation of `HeteroCoprimeUniqueConjecture` via the `(6, 5)` counterexample from the
`v2` Section 7 Remark (replacing `v1` Conjecture 7.2). -/
theorem not_heteroCoprimeUniqueConjecture : ¬ HeteroCoprimeUniqueConjecture := by
  intro h
  rcases isHeteroTwoDicePair_six_five_counterexample with ⟨hcop, hpair, hne⟩
  exact hne (h 6 5 (by decide) (by decide) hcop _ hpair)

/-- The coprime uniqueness claim from the `v2` Section 7 Remark (formerly `v1` Conjecture 7.2)
remains false even when restricted to nontrivial dice sizes `2 ≤ r` and `2 ≤ s`. -/
theorem not_heteroCoprimeUniqueConjecture_two_le :
    ¬ (∀ r s : ℕ, 2 ≤ r → 2 ≤ s → Nat.Coprime r s →
      ∀ P : Sym2 Die, IsHeteroTwoDicePair r s P → P = s(standardDie r, standardDie s)) := by
  intro h
  rcases isHeteroTwoDicePair_six_five_counterexample with ⟨hcop, hpair, hne⟩
  exact hne (h 6 5 (by decide) (by decide) hcop _ hpair)

/-- Formalization of the `v2` Section 7 Remark (`Revisiting_Dice_Cyclotomic.tex:1374-1376`):
the `(5, 6)` frequency polynomial factors into `X Φ_5 Φ_6` and `X Φ_2 Φ_3`, both with
nonnegative coefficients, giving the `(5, 6)` relabeling `s(heteroFiveCounterDie, sichermanDie1)`
and refuting `HeteroCoprimeUniqueConjecture`. -/
theorem remark_five_six_cyclotomic_factorization :
    (standardDie 5).genPoly * (standardDie 6).genPoly =
        (Polynomial.X * Polynomial.cyclotomic 5 ℤ * Polynomial.cyclotomic 6 ℤ) *
          (Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ) ∧
      IsNonnegPoly (Polynomial.X * Polynomial.cyclotomic 5 ℤ * Polynomial.cyclotomic 6 ℤ) ∧
      IsNonnegPoly (Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ) ∧
      IsHeteroTwoDicePair 5 6 s(heteroFiveCounterDie, sichermanDie1) ∧
      ¬ HeteroCoprimeUniqueConjecture := by
  have hpair56 : IsHeteroTwoDicePair 5 6 s(heteroFiveCounterDie, sichermanDie1) := by
    rw [isHeteroTwoDicePair_mk_iff]
    have h65 := (isHeteroTwoDicePair_mk_iff.mp
      isHeteroTwoDicePair_six_five_counterexample.2.1).2
    rw [samePairSumFreq_comm_left, samePairSumFreq_comm_right] at h65
    exact ⟨Or.inl ⟨size_heteroFiveCounterDie, size_sichermanDie1⟩, h65⟩
  have hprod : (standardDie 5).genPoly * (standardDie 6).genPoly =
      (Polynomial.X * Polynomial.cyclotomic 5 ℤ * Polynomial.cyclotomic 6 ℤ) *
        (Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ) := by
    have hfreq := (isHeteroTwoDicePair_mk_iff.mp hpair56).2
    rw [samePairSumFreq_iff_mul_genPoly_eq, genPoly_heteroFiveCounterDie_eq_X_mul_cyclotomic,
      sichermanDie1_genPoly_eq_X_mul_cyclotomic] at hfreq
    exact hfreq.symm
  have hnonneg1 :
      IsNonnegPoly (Polynomial.X * Polynomial.cyclotomic 5 ℤ * Polynomial.cyclotomic 6 ℤ) := by
    rw [← genPoly_heteroFiveCounterDie_eq_X_mul_cyclotomic]
    exact isNonnegPoly_genPoly heteroFiveCounterDie
  have hnonneg2 :
      IsNonnegPoly (Polynomial.X * Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ) := by
    rw [← sichermanDie1_genPoly_eq_X_mul_cyclotomic]
    exact isNonnegPoly_genPoly sichermanDie1
  exact ⟨hprod, hnonneg1, hnonneg2, hpair56, not_heteroCoprimeUniqueConjecture⟩

/-! ### 3. Prime-Power Heterogeneous Pairs `(p, p^k)` (Lemma 7.3) -/

/-- The `p`-sided die `D₁(p, i)` with generating polynomial `X Φ_{p^i}` for prime `p` and `1 ≤ i`,
having face labels `1 + m * p^(i - 1)` for `0 ≤ m < p`. -/
def heteroPrimePowerDie1 (p i : ℕ) : Die where
  faces := (Finset.range p).val.map fun m ↦ 1 + m * p ^ (i - 1)
  faces_pos _ hl := by
    rcases Multiset.mem_map.mp hl with ⟨m, _, rfl⟩
    exact Nat.le_add_right 1 _

@[simp] theorem faces_heteroPrimePowerDie1 (p i : ℕ) :
    (heteroPrimePowerDie1 p i).faces = (Finset.range p).val.map fun m ↦ 1 + m * p ^ (i - 1) := by
  rfl

@[simp] theorem size_heteroPrimePowerDie1 (p i : ℕ) :
    (heteroPrimePowerDie1 p i).size = p := by
  rw [Die.size_def, heteroPrimePowerDie1, Multiset.card_map, Finset.card_val, Finset.card_range]

/-- At `i = 1`, `heteroPrimePowerDie1 p 1` is the standard `p`-sided die. -/
theorem heteroPrimePowerDie1_one (p : ℕ) : heteroPrimePowerDie1 p 1 = standardDie p := by
  apply genPoly_injective
  rw [genPoly_standardDie_eq_X_mul_geom_sum]
  simp only [Die.genPoly_def, heteroPrimePowerDie1, Nat.sub_self, pow_zero, mul_one,
    Multiset.map_map, Function.comp_def, Finset.sum_map_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [add_comm 1 m, pow_succ']

/-- Generating polynomial of `heteroPrimePowerDie1 p i` equals `X Φ_{p^i}` for prime `p` and
`1 ≤ i`. -/
theorem genPoly_heteroPrimePowerDie1 {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    (heteroPrimePowerDie1 p i).genPoly = Polynomial.X * Polynomial.cyclotomic (p ^ i) ℤ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 1 j, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [Die.genPoly_def, heteroPrimePowerDie1, Nat.add_sub_cancel, Multiset.map_map,
    Function.comp_def, Finset.sum_map_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← pow_mul, mul_comm (p ^ j) m, add_comm 1 (m * p ^ j), pow_succ']

private noncomputable def heteroPrimePowerPoly2 (p k i : ℕ) : Polynomial ℤ :=
  Polynomial.X * (∑ m ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ m) *
    ∏ j ∈ (Finset.Icc 1 k).erase i,
      ∑ m ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ (m * p ^ (j - 1))

private lemma isDiePoly_heteroPrimePowerPoly2 (p k i : ℕ) :
    IsDiePoly (heteroPrimePowerPoly2 p k i) := by
  dsimp only [heteroPrimePowerPoly2]
  rw [mul_assoc, isDiePoly_X_mul_iff]
  refine (isNonnegPoly_sum _ fun m _ ↦ isNonnegPoly_X_pow m).mul ?_
  refine isNonnegPoly_prod _ fun j _ ↦ ?_
  exact isNonnegPoly_sum _ fun m _ ↦ isNonnegPoly_X_pow _

/-- The `p^k`-sided partner die `D₂(p, k, i)` with generating polynomial
`X Φ_p ∏_{j ∈ Icc 1 k \ {i}} Φ_{p^j}` for prime `p` and `1 ≤ i ≤ k`. -/
noncomputable def heteroPrimePowerDie2 (p k i : ℕ) : Die :=
  dieOfPoly (heteroPrimePowerPoly2 p k i) (isDiePoly_heteroPrimePowerPoly2 p k i)

/-- Generating polynomial of `heteroPrimePowerDie2 p k i` for prime `p`. -/
theorem genPoly_heteroPrimePowerDie2 {p : ℕ} (hp : p.Prime) (k i : ℕ) :
    (heteroPrimePowerDie2 p k i).genPoly =
      Polynomial.X * Polynomial.cyclotomic p ℤ *
        ∏ j ∈ (Finset.Icc 1 k).erase i, Polynomial.cyclotomic (p ^ j) ℤ := by
  rw [heteroPrimePowerDie2, genPoly_dieOfPoly]
  dsimp only [heteroPrimePowerPoly2]
  rw [cyclotomic_prime_eq_geom_sum hp]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj1
  rw [add_comm 1 r, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← pow_mul, mul_comm (p ^ r) m]

/-- Generating polynomial of `heteroPrimePowerDie2 p k i` in exponent-vector form over
`Finset.Icc 1 k`. -/
theorem genPoly_heteroPrimePowerDie2_eq_prod_pow {p k i : ℕ} (hp : p.Prime)
    (hi : i ∈ Finset.Icc 1 k) :
    (heteroPrimePowerDie2 p k i).genPoly =
      Polynomial.X *
        ∏ j ∈ Finset.Icc 1 k,
          Polynomial.cyclotomic (p ^ j) ℤ ^
            (if j = 1 then 2 - (if i = 1 then 1 else 0)
             else 1 - (if j = i then 1 else 0)) := by
  rw [genPoly_heteroPrimePowerDie2 hp k i, mul_assoc]
  congr 1
  have hk : 1 ≤ k := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  by_cases hi1 : i = 1
  · subst hi1
    have hrhs : (∏ j ∈ Finset.Icc 1 k,
        Polynomial.cyclotomic (p ^ j) ℤ ^
          (if j = 1 then 2 - (if (1 : ℕ) = 1 then 1 else 0)
           else 1 - (if j = 1 then 1 else 0))) =
        ∏ j ∈ Finset.Icc 1 k, Polynomial.cyclotomic (p ^ j) ℤ := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj1 : j = 1 <;> simp [hj1]
    rw [hrhs, ← pow_one p]
    simpa only [pow_one] using
      Finset.mul_prod_erase (Finset.Icc 1 k) (fun j ↦ Polynomial.cyclotomic (p ^ j) ℤ) h1
  · rw [← Finset.mul_prod_erase (Finset.Icc 1 k) _ h1]
    have h1_rhs : Polynomial.cyclotomic (p ^ 1) ℤ ^
        (if (1 : ℕ) = 1 then 2 - (if i = 1 then 1 else 0)
         else 1 - (if (1 : ℕ) = i then 1 else 0)) =
        Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic p ℤ := by
      simp [hi1, sq]
    rw [h1_rhs]
    have herase1 : (Finset.Icc 1 k).erase 1 =
        insert i (((Finset.Icc 1 k).erase i).erase 1) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hi1, hi⟩⟩
      · simp [hji]
    have hnot1 : i ∉ ((Finset.Icc 1 k).erase i).erase 1 := by simp
    rw [herase1, Finset.prod_insert hnot1]
    have hi_rhs : Polynomial.cyclotomic (p ^ i) ℤ ^
        (if i = 1 then 2 - (if i = 1 then 1 else 0)
         else 1 - (if i = i then 1 else 0)) = 1 := by
      simp [hi1]
    rw [hi_rhs, one_mul]
    have hrest : (∏ j ∈ ((Finset.Icc 1 k).erase i).erase 1,
        Polynomial.cyclotomic (p ^ j) ℤ ^
          (if j = 1 then 2 - (if i = 1 then 1 else 0)
           else 1 - (if j = i then 1 else 0))) =
        ∏ j ∈ ((Finset.Icc 1 k).erase i).erase 1, Polynomial.cyclotomic (p ^ j) ℤ := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hj1, hji]
    rw [hrest, ← Finset.mul_prod_erase ((Finset.Icc 1 k).erase i)
      (fun j ↦ Polynomial.cyclotomic (p ^ j) ℤ) (Finset.mem_erase.mpr ⟨Ne.symm hi1, h1⟩)]
    ring

@[simp] theorem size_heteroPrimePowerDie2 (p : ℕ) {k i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    (heteroPrimePowerDie2 p k i).size = p ^ k := by
  have hraw : (heteroPrimePowerDie2 p k i).genPoly = heteroPrimePowerPoly2 p k i :=
    genPoly_dieOfPoly _ _
  have hev := eval_one_genPoly (heteroPrimePowerDie2 p k i)
  rw [hraw] at hev
  dsimp only [heteroPrimePowerPoly2] at hev
  rw [← Polynomial.coe_evalRingHom, map_mul, map_mul, map_prod, map_sum] at hev
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, one_mul, map_pow, map_sum,
    one_pow, Finset.sum_const, Finset.card_range, Finset.prod_const, nsmul_eq_mul,
    mul_one] at hev
  have hk : 1 ≤ k := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have hcard : ((Finset.Icc 1 k).erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem hi, Nat.card_Icc]; omega
  rw [hcard, ← pow_succ'] at hev
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hsub] at hev
  exact Int.ofNat.inj (by simpa using hev.symm)

private lemma genPoly_standardDie_prime_pow {p k : ℕ} (hp : p.Prime) :
    (standardDie (p ^ k)).genPoly =
      Polynomial.X * ∏ j ∈ Finset.Icc 1 k, Polynomial.cyclotomic (p ^ j) ℤ := by
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  rw [genPoly_standardDie_eq_X_mul_prod_cyclotomic hpos]
  congr 1
  have hdiv : (p ^ k).divisors.erase 1 =
      (Finset.Icc 1 k).map ⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ := by
    rw [Nat.divisors_prime_pow hp k]
    ext d
    simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_range, Finset.mem_Icc,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hd1, j, hj, rfl⟩
      refine ⟨j, ⟨?_, Nat.lt_succ_iff.mp hj⟩, rfl⟩
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz; exact hd1 (pow_zero p)
    · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
      exact ⟨ne_of_gt (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)), j,
        Nat.lt_succ_of_le hjk, rfl⟩
  rw [hdiv, Finset.prod_map]; rfl

/-- At `i = 1`, `heteroPrimePowerDie2 p k 1` is the standard `p^k`-sided die whenever `1 ≤ k`. -/
theorem heteroPrimePowerDie2_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    heteroPrimePowerDie2 p k 1 = standardDie (p ^ k) := by
  apply genPoly_injective
  rw [genPoly_heteroPrimePowerDie2 hp k 1, genPoly_standardDie_prime_pow hp]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  rw [mul_assoc, ← pow_one p]
  congr 1
  simpa only [pow_one] using Finset.mul_prod_erase (Finset.Icc 1 k)
    (fun j ↦ Polynomial.cyclotomic (p ^ j) ℤ) h1

/-- Every index `i ∈ Finset.Icc 1 k` yields a valid `(p, p^k)` heterogeneous two-dice pair. -/
theorem isHeteroTwoDicePair_heteroPrimePowerDie {p k i : ℕ} (hp : p.Prime)
    (hi : i ∈ Finset.Icc 1 k) :
    IsHeteroTwoDicePair p (p ^ k) s(heteroPrimePowerDie1 p i, heteroPrimePowerDie2 p k i) := by
  rw [isHeteroTwoDicePair_mk_iff]
  refine ⟨Or.inl ⟨size_heteroPrimePowerDie1 p i, size_heteroPrimePowerDie2 p hi⟩, ?_⟩
  rw [samePairSumFreq_iff_mul_genPoly_eq,
    genPoly_heteroPrimePowerDie1 hp (Finset.mem_Icc.mp hi).1,
    genPoly_heteroPrimePowerDie2 hp k i, genPoly_standardDie_prime hp,
    genPoly_standardDie_prime_pow hp]
  have hmul : Polynomial.cyclotomic (p ^ i) ℤ *
      ∏ j ∈ (Finset.Icc 1 k).erase i, Polynomial.cyclotomic (p ^ j) ℤ =
      ∏ j ∈ Finset.Icc 1 k, Polynomial.cyclotomic (p ^ j) ℤ :=
    Finset.mul_prod_erase (Finset.Icc 1 k) (fun j ↦ Polynomial.cyclotomic (p ^ j) ℤ) hi
  calc
    Polynomial.X * Polynomial.cyclotomic (p ^ i) ℤ *
        (Polynomial.X * Polynomial.cyclotomic p ℤ *
          ∏ j ∈ (Finset.Icc 1 k).erase i, Polynomial.cyclotomic (p ^ j) ℤ)
        = (Polynomial.X * Polynomial.cyclotomic p ℤ) *
            (Polynomial.X * (Polynomial.cyclotomic (p ^ i) ℤ *
              ∏ j ∈ (Finset.Icc 1 k).erase i, Polynomial.cyclotomic (p ^ j) ℤ)) := by ring
    _ = (Polynomial.X * Polynomial.cyclotomic p ℤ) *
          (Polynomial.X * ∏ j ∈ Finset.Icc 1 k, Polynomial.cyclotomic (p ^ j) ℤ) := by rw [hmul]

private lemma exists_unique_of_sum_eq_one {s : Finset ℕ} {f : ℕ → ℕ} (h : ∑ d ∈ s, f d = 1) :
    ∃ d₀ ∈ s, f d₀ = 1 ∧ ∀ d ∈ s, d ≠ d₀ → f d = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases Nat.eq_zero_or_pos (f a) with ha0 | hapos
    · rw [ha0, zero_add] at h
      obtain ⟨d₀, hd₀, hfd₀, hother⟩ := ih h
      refine ⟨d₀, Finset.mem_insert_of_mem hd₀, hfd₀, fun d hd hne ↦ ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact ha0
      · exact hother d hds hne
    · have ha1 : f a = 1 := by omega
      have hs0 : ∑ d ∈ s, f d = 0 := by omega
      have hs_all : ∀ d ∈ s, f d = 0 := fun d hd ↦
        Nat.eq_zero_of_le_zero (hs0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hd)
      refine ⟨a, Finset.mem_insert_self a s, ha1, fun d hd hne ↦ ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact absurd rfl hne
      · exact hs_all d hds

/-- Lemma 7.3 (classification): For prime `p` and `1 ≤ k`, the heterogeneous two-dice pairs of
sizes `p` and `p^k` are precisely `s(heteroPrimePowerDie1 p i, heteroPrimePowerDie2 p k i)` for
`i ∈ Finset.Icc 1 k`. -/
theorem isHeteroTwoDicePair_prime_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {P : Sym2 Die} :
    IsHeteroTwoDicePair p (p ^ k) P ↔
      ∃ i ∈ Finset.Icc 1 k, P = s(heteroPrimePowerDie1 p i, heteroPrimePowerDie2 p k i) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hP⟩ ↦ ?_⟩
  · rw [isHeteroTwoDicePair_def] at h
    rcases h with ⟨D₁, D₂, hP, hD₁, hD₂, hfreq⟩
    subst hP
    rw [samePairSumFreq_iff_mul_genPoly_eq, genPoly_standardDie_prime hp,
      genPoly_standardDie_prime_pow hp] at hfreq
    let S : Finset ℕ := (Finset.Icc 1 k).image (p ^ ·)
    let e : ℕ → ℕ := fun d ↦ if d = p then 2 else 1
    have hS : ∀ d ∈ S, 1 < d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by linarith [(Finset.mem_Icc.mp hj).1]) p)
    have hprod_eq : (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d) =
        Polynomial.cyclotomic p ℤ *
          ∏ j ∈ Finset.Icc 1 k, Polynomial.cyclotomic (p ^ j) ℤ := by
      rw [Finset.prod_image (fun j₁ _ j₂ _ hj ↦ Nat.pow_right_injective hp.two_le hj)]
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      rw [← Finset.mul_prod_erase (Finset.Icc 1 k) _ h1,
        ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun j ↦ Polynomial.cyclotomic (p ^ j) ℤ) h1]
      have herase : (∏ j ∈ (Finset.Icc 1 k).erase 1,
          Polynomial.cyclotomic (p ^ j) ℤ ^ e (p ^ j)) =
          ∏ j ∈ (Finset.Icc 1 k).erase 1, Polynomial.cyclotomic (p ^ j) ℤ := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        have hnep : p ^ j ≠ p := fun hpow ↦
          hne1 (Nat.pow_right_injective hp.two_le (hpow.trans (pow_one p).symm))
        simp [e, hnep]
      rw [herase]; simp [e]; ring
    have hprod : D₁.genPoly * D₂.genPoly =
        Polynomial.X ^ 2 * ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ e d := by
      rw [hfreq, hprod_eq]; ring
    obtain ⟨c₁, c₂, hc₁, _, _⟩ := genPoly_mul_eq_cyclotomic_factorization hS hprod
    have heval_S : ∀ d ∈ S, (Polynomial.cyclotomic d ℤ).eval 1 = (p : ℤ) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      exact eval_one_cyclotomic_prime_pow_int (Finset.mem_Icc.mp hj).1 hp
    have hev := congrArg (Polynomial.eval 1) hc₁
    simp only [eval_one_genPoly, hD₁, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
      Polynomial.eval_prod, Polynomial.eval_pow] at hev
    have hev' : (p : ℤ) = (p : ℤ) ^ (∑ d ∈ S, c₁ d) := by
      calc
        (p : ℤ) = ∏ d ∈ S, (Polynomial.cyclotomic d ℤ).eval 1 ^ c₁ d := hev
        _ = ∏ d ∈ S, (p : ℤ) ^ c₁ d :=
          Finset.prod_congr rfl fun d hd ↦ by rw [heval_S d hd]
        _ = (p : ℤ) ^ (∑ d ∈ S, c₁ d) := Finset.prod_pow_eq_pow_sum S c₁ (p : ℤ)
    have hpow : p ^ 1 = p ^ (∑ d ∈ S, c₁ d) := Int.ofNat.inj (by simpa using hev')
    have hsum1 : ∑ d ∈ S, c₁ d = 1 := (Nat.pow_right_injective hp.two_le hpow).symm
    obtain ⟨d₀, hd₀, hc₁_d₀, hc₁_zero⟩ := exists_unique_of_sum_eq_one hsum1
    rcases Finset.mem_image.mp hd₀ with ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    have hD1_eq : D₁ = heteroPrimePowerDie1 p i := by
      apply genPoly_injective
      rw [genPoly_heteroPrimePowerDie1 hp (Finset.mem_Icc.mp hi).1, hc₁]
      congr 1
      rw [← Finset.mul_prod_erase S _ hd₀, hc₁_d₀, pow_one]
      have hrest : (∏ d ∈ S.erase (p ^ i), Polynomial.cyclotomic d ℤ ^ c₁ d) = 1 :=
        Finset.prod_eq_one fun d hd ↦ by
          rw [hc₁_zero d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd), pow_zero]
      rw [hrest, mul_one]
    have hD1_ne : D₁.genPoly ≠ 0 := genPoly_ne_zero_of_size_pos (hD₁ ▸ hp.pos)
    have hpair_eq : (heteroPrimePowerDie1 p i).genPoly * (heteroPrimePowerDie2 p k i).genPoly =
        (standardDie p).genPoly * (standardDie (p ^ k)).genPoly := by
      rw [← samePairSumFreq_iff_mul_genPoly_eq]
      exact (isHeteroTwoDicePair_mk_iff.mp (isHeteroTwoDicePair_heteroPrimePowerDie hp hi)).2
    have hD2_eq : D₂ = heteroPrimePowerDie2 p k i := by
      apply genPoly_injective
      apply mul_left_cancel₀ hD1_ne
      rw [hD1_eq] at hfreq ⊢
      rw [hfreq, ← genPoly_standardDie_prime hp, ← genPoly_standardDie_prime_pow hp, hpair_eq]
    rw [hD1_eq, hD2_eq]
  · rw [hP]; exact isHeteroTwoDicePair_heteroPrimePowerDie hp hi

/-- Distinct indices `i₁ ≠ i₂` in `Finset.Icc 1 k` yield distinct `(p, p^k)` two-dice pairs. -/
theorem injOn_heteroPrimePowerPair {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Set.InjOn (fun i ↦ s(heteroPrimePowerDie1 p i, heteroPrimePowerDie2 p k i))
      (Finset.Icc 1 k : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
  rcases eq_or_lt_of_le hk with rfl | hk2
  · omega
  · have hlt : p < p ^ k := lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right hp.one_lt hk2)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hgen := congrArg Die.genPoly h1
      rw [genPoly_heteroPrimePowerDie1 hp hi₁.1, genPoly_heteroPrimePowerDie1 hp hi₂.1] at hgen
      have hcyc := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ)) hgen
      have hpow := cyclotomic_int_injective
        (pow_pos hp.pos i₁) (pow_pos hp.pos i₂) hcyc
      exact Nat.pow_right_injective hp.two_le hpow
    · have hsz := congrArg Die.size h1
      rw [size_heteroPrimePowerDie1, size_heteroPrimePowerDie2 p (Finset.mem_Icc.mpr hi₂)] at hsz
      omega

/-- The set of heterogeneous two-dice pairs of sizes `p` and `p^k` (`p` prime, `1 ≤ k`) equals
the image of `Finset.Icc 1 k` under `i ↦ s(heteroPrimePowerDie1 p i,
heteroPrimePowerDie2 p k i)`. -/
theorem set_heteroTwoDicePair_prime_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    {P : Sym2 Die | IsHeteroTwoDicePair p (p ^ k) P} =
      (((Finset.Icc 1 k).image
        fun i ↦ s(heteroPrimePowerDie1 p i, heteroPrimePowerDie2 p k i) : Finset (Sym2 Die)) :
          Set (Sym2 Die)) := by
  ext P
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    isHeteroTwoDicePair_prime_prime_pow_iff hp hk]
  exact ⟨fun ⟨i, hi, hP⟩ ↦ ⟨i, hi, hP.symm⟩, fun ⟨i, hi, hP⟩ ↦ ⟨i, hi, hP.symm⟩⟩

/-- The set of heterogeneous two-dice pairs of sizes `p` and `p^k` (`p` prime, `1 ≤ k`) is
finite. -/
theorem set_finite_heteroTwoDicePair_prime_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    {P : Sym2 Die | IsHeteroTwoDicePair p (p ^ k) P}.Finite := by
  rw [set_heteroTwoDicePair_prime_prime_pow hp hk]
  exact Finset.finite_toSet _

private lemma card_image_heteroPrimePowerPair {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((Finset.Icc 1 k).image
      fun i ↦ s(heteroPrimePowerDie1 p i, heteroPrimePowerDie2 p k i)).card = k := by
  rw [Finset.card_image_of_injOn (injOn_heteroPrimePowerPair hp hk), Nat.card_Icc]
  omega

/-- Lemma 7.3 (`Set.ncard`): For prime `p` and `1 ≤ k`, the set of heterogeneous two-dice pairs of
sizes `p` and `p^k` has cardinality `k`. -/
theorem ncard_heteroTwoDicePair_prime_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ({P : Sym2 Die | IsHeteroTwoDicePair p (p ^ k) P}).ncard = k := by
  rw [set_heteroTwoDicePair_prime_prime_pow hp hk, Set.ncard_coe_finset]
  exact card_image_heteroPrimePowerPair hp hk

/-- Explicit `p = 2, k = 2` instance of Lemma 7.3: there are `2` pairs of sizes `2` and `4`,
namely the standard pair `({1, 2}, {1, 2, 3, 4})` and `({1, 3}, {1, 2, 2, 3})`. -/
theorem two_pow_two_hetero_pairs :
    ({P : Sym2 Die | IsHeteroTwoDicePair 2 (2 ^ 2) P}).ncard = 2 ∧
      {P : Sym2 Die | IsHeteroTwoDicePair 2 (2 ^ 2) P} =
        {s(standardDie 2, standardDie 4),
          s(heteroPrimePowerDie1 2 2, heteroPrimePowerDie2 2 2 2)} ∧
      s(heteroPrimePowerDie1 2 2, heteroPrimePowerDie2 2 2 2) ≠
        s(standardDie 2, standardDie 4) ∧
      (heteroPrimePowerDie1 2 2).faces = {1, 3} ∧
      (heteroPrimePowerDie2 2 2 2).faces = {1, 2, 2, 3} := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 2 := by decide
  have h2 : (2 : ℕ) ∈ Finset.Icc 1 2 := by decide
  have hncard := ncard_heteroTwoDicePair_prime_prime_pow Nat.prime_two (k := 2) (by decide)
  have hset : {P : Sym2 Die | IsHeteroTwoDicePair 2 (2 ^ 2) P} =
      {s(standardDie 2, standardDie 4),
        s(heteroPrimePowerDie1 2 2, heteroPrimePowerDie2 2 2 2)} := by
    rw [set_heteroTwoDicePair_prime_prime_pow Nat.prime_two (k := 2) (by decide)]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.image_pair,
      heteroPrimePowerDie1_one, heteroPrimePowerDie2_one Nat.prime_two (by decide)]
    rfl
  have hne : s(heteroPrimePowerDie1 2 2, heteroPrimePowerDie2 2 2 2) ≠
      s(standardDie 2, standardDie 4) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← heteroPrimePowerDie1_one 2,
      ← heteroPrimePowerDie2_one Nat.prime_two (by decide)]
    exact (injOn_heteroPrimePowerPair Nat.prime_two (k := 2) (by decide)).ne h2 h1 (by decide)
  have hfaces1 : (heteroPrimePowerDie1 2 2).faces = {1, 3} := by
    change ((Finset.range 2).val.map fun m ↦ 1 + m * 2 ^ (2 - 1)) = {1, 3}
    decide
  have hfaces2 : (heteroPrimePowerDie2 2 2 2).faces = {1, 2, 2, 3} := by
    let D2 : Die := ⟨{1, 2, 2, 3}, fun l hl ↦ by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> decide⟩
    suffices h : heteroPrimePowerDie2 2 2 2 = D2 from congrArg Die.faces h
    apply genPoly_injective
    rw [genPoly_heteroPrimePowerDie2 Nat.prime_two 2 2]
    have hIcc : (Finset.Icc 1 2).erase 2 = {1} := by decide
    have hD2 : D2.genPoly =
        Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
      simp [D2, Die.genPoly_def, Multiset.insert_eq_cons]; ring
    rw [hIcc, Finset.prod_singleton, pow_one, Polynomial.cyclotomic_two, hD2]
    ring
  exact ⟨hncard, hset, hne, hfaces1, hfaces2⟩

end Papers.arxiv_2408_10331
