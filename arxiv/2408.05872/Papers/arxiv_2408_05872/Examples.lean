module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Polynomials with factors
   of the form $(x^q-a)$ with roots modulo every integer", arXiv:2408.05872,
   https://arxiv.org/abs/2408.05872, DOI: https://doi.org/10.1080/00927872.2024.2362332.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum.Prime
public import Papers.arxiv_2408_05872.Corollaries

/-!
# Concrete Cubic and Quintic Intersective Families ($q = 3$ and $q = 5$)

This module formalizes Section 4.1 (*Examples*) of Bhawesh Mishra, *"Polynomials with factors of
the form $(x^q - a)$ with roots modulo every integer"* (`main.tex`,
lines 197–243), stated on the canonical `PaperLib` carrier `Polynomial.IsIntersective`:

1. **Corollary 3 (`\label{cor1}`, `corollary3_cubic_two_primes_isIntersective_iff`)**:
   explicit criterion at $q = 3$ for $(x^3 - p_1)(x^3 - p_2)(x^3 - p_1 p_2)(x^3 - p_1^2 p_2)$.
2. **Concrete cubic examples (`example_cubic_7_251_isIntersective`,
   `example_cubic_7_2141_isIntersective`)**: intersectivity for $(p_1, p_2) = (7, 251)$ and
   $(7, 2141)$, together with their $16$-element exponentiation orbits
   (`card_zmod_three_units_tuple_four`, `example_cubic_7_251_exponentiated_isIntersective`,
   `example_cubic_7_2141_exponentiated_isIntersective`).
3. **Corollary 4 (`\label{cor2}`, `corollary4_quintic_two_primes_isIntersective_iff`)**:
   explicit criterion at $q = 5$ for
   $(x^5 - p_1)(x^5 - p_2)(x^5 - p_1 p_2)(x^5 - p_1^2 p_2)(x^5 - p_1 p_2^2)(x^5 - p_1^4 p_2)$.

## Main declarations

* `Papers.arxiv_2408_05872.cubicTwoPrimesTuple`: the $4$-tuple
  $(p_1, p_2, p_1 p_2, p_1^2 p_2)$.
* `Papers.arxiv_2408_05872.corollary3_cubic_two_primes_isIntersective_iff`: Corollary 3.
* `Papers.arxiv_2408_05872.example_cubic_7_251_isIntersective`,
  `Papers.arxiv_2408_05872.example_cubic_7_2141_isIntersective`: concrete cubic examples.
* `Papers.arxiv_2408_05872.quinticTwoPrimesTuple`: the $6$-tuple
  $(p_1, p_2, p_1 p_2, p_1^2 p_2, p_1 p_2^2, p_1^4 p_2)$.
* `Papers.arxiv_2408_05872.corollary4_quintic_two_primes_isIntersective_iff`: Corollary 4.

## Source correspondence

* `main.tex`:
  - Corollary 3 (`\label{cor1}`, lines 200–215):
    `cubicTwoPrimesTuple`, `corollary3_cubic_two_primes_isIntersective_iff`.
  - Section 4.1 $q = 3$ examples (lines 217–222):
    `example_cubic_7_251_isIntersective`, `example_cubic_7_2141_isIntersective`,
    `example_cubic_7_251_exponentiated_isIntersective`,
    `example_cubic_7_2141_exponentiated_isIntersective`, `card_zmod_three_units_tuple_four`.
  - Corollary 4 (`\label{cor2}`, lines 227–242):
    `quinticTwoPrimesTuple`, `corollary4_quintic_two_primes_isIntersective_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib Polynomial
open scoped BigOperators

namespace Papers.arxiv_2408_05872

/-- The $4$-tuple $(p_1, p_2, p_1 p_2, p_1^2 p_2)$ of cube-free integers appearing in Corollary
3. -/
def cubicTwoPrimesTuple (p₁ p₂ : ℕ) : Fin 4 → ℤ :=
  ![(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) ^ 2 * p₂]

private lemma prime_dvd_pow_mul_pow_iff {r p₁ p₂ e₁ e₂ : ℕ} (hr : r.Prime) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) :
    (r : ℤ) ∣ (p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂ ↔ (1 ≤ e₁ ∧ r = p₁) ∨ (1 ≤ e₂ ∧ r = p₂) := by
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  rw [hr_int.dvd_mul]
  constructor
  · rintro (h1 | h2)
    · have hp1 : (r : ℤ) ∣ (p₁ : ℤ) := hr_int.dvd_of_dvd_pow h1
      have hrp₁ : r = p₁ := (Nat.prime_dvd_prime_iff_eq hr hp₁).mp (Int.natCast_dvd.mp hp1)
      left
      refine ⟨?_, hrp₁⟩
      by_contra he0
      have hez : e₁ = 0 := by omega
      subst hez
      rw [pow_zero, Int.ofNat_dvd_left] at h1
      exact hr.not_dvd_one h1
    · have hp2 : (r : ℤ) ∣ (p₂ : ℤ) := hr_int.dvd_of_dvd_pow h2
      have hrp₂ : r = p₂ := (Nat.prime_dvd_prime_iff_eq hr hp₂).mp (Int.natCast_dvd.mp hp2)
      right
      refine ⟨?_, hrp₂⟩
      by_contra he0
      have hez : e₂ = 0 := by omega
      subst hez
      rw [pow_zero, Int.ofNat_dvd_left] at h2
      exact hr.not_dvd_one h2
  · rintro (⟨he1, rfl⟩ | ⟨he2, rfl⟩)
    · left
      exact dvd_pow_self (r : ℤ) (by omega)
    · right
      exact dvd_pow_self (r : ℤ) (by omega)

private lemma exactPrimePowDvd_pow_mul_pow {q p₁ p₂ e₁ e₂ : ℕ} (hq : q.Prime) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (he₁ : e₁ < q) (he₂ : e₂ < q) :
    Int.IsPowerFree q ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂) ∧
      Int.ExactPrimePowDvd p₁ e₁ ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂) ∧
      Int.ExactPrimePowDvd p₂ e₂ ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂) := by
  have hnat_eq : ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂).natAbs = p₁ ^ e₁ * p₂ ^ e₂ := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
  have hne0 : ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp₁.ne_zero))
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp₂.ne_zero))
  have hfac : ∀ r : ℕ, ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂).natAbs.factorization r =
      (if r = p₁ then e₁ else 0) + (if r = p₂ then e₂ else 0) := by
    intro r
    rw [hnat_eq, Nat.factorization_mul (pow_ne_zero _ hp₁.ne_zero) (pow_ne_zero _ hp₂.ne_zero),
      Finsupp.add_apply, hp₁.factorization_pow, hp₂.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply]
    simp [eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.isPowerFree_iff_factorization_lt]
    refine ⟨hne0, fun r _ ↦ ?_⟩
    rw [hfac r]
    by_cases hr1 : r = p₁
    · subst hr1
      simp [hne, he₁]
    · by_cases hr2 : r = p₂
      · subst hr2
        simp [Ne.symm hne, he₂]
      · simp [hr1, hr2, hq.pos]
  · rw [Int.exactPrimePowDvd_iff_factorization_eq hp₁ hne0, hfac p₁]
    simp [hne]
  · rw [Int.exactPrimePowDvd_iff_factorization_eq hp₂ hne0, hfac p₂]
    simp [Ne.symm hne]

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  rcases z with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

private lemma zmod5_cases (z : ZMod 5) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
  rcases z with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 5 k))

/-- **Corollary 3**: Let $p_1, p_2$ be two distinct primes different from $3$.
Then the polynomial
$$f_1(x) = (x^3 - p_1)(x^3 - p_2)(x^3 - p_1 p_2)(x^3 - p_1^2 p_2)$$
is intersective if and only if:
- Some element of $\{p_1, p_2, p_1 p_2, p_1^2 p_2\}$ is a cube modulo $27$.
- $p_1$ is a cube modulo $p_2$ and $p_2$ is a cube modulo $p_1$. -/
theorem corollary3_cubic_two_primes_isIntersective_iff {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (_hp₁3 : p₁ ≠ 3) (_hp₂3 : p₂ ≠ 3) :
    Polynomial.IsIntersective (powSubProd 3 (cubicTwoPrimesTuple p₁ p₂)) ↔
      (∃ a ∈ ({(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) ^ 2 * p₂} : Set ℤ),
        ∃ x : ℤ, (27 : ℤ) ∣ x ^ 3 - a) ∧
      (∃ x : ℤ, (p₂ : ℤ) ∣ x ^ 3 - (p₁ : ℤ)) ∧
      (∃ x : ℤ, (p₁ : ℤ) ∣ x ^ 3 - (p₂ : ℤ)) := by
  have h3_prime : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3_odd : Odd 3 := by decide
  let a := cubicTwoPrimesTuple p₁ p₂
  let p : Fin 2 → ℕ := ![p₁, p₂]
  let ν : Fin 2 → Fin 4 → ℕ := ![![1, 0, 1, 2], ![0, 1, 1, 1]]
  have ha_repr : ∀ j : Fin 4, a j = (p₁ : ℤ) ^ (ν 0 j) * (p₂ : ℤ) ^ (ν 1 j) := by
    intro j
    fin_cases j <;> simp [a, cubicTwoPrimesTuple, ν]
  have ha_ne : ∀ j : Fin 4, a j ∉ ({-1, 0, 1} : Set ℤ) := by
    intro j hmem
    have hp1_gt : (1 : ℤ) < (p₁ : ℤ) := by exact_mod_cast hp₁.one_lt
    have hp2_gt : (1 : ℤ) < (p₂ : ℤ) := by exact_mod_cast hp₂.one_lt
    have hgt : (1 : ℤ) < a j := by
      fin_cases j
      · exact hp1_gt
      · exact hp2_gt
      · change (1 : ℤ) < (p₁ : ℤ) * p₂
        nlinarith
      · change (1 : ℤ) < (p₁ : ℤ) ^ 2 * p₂
        nlinarith [sq_nonneg ((p₁ : ℤ) - 1)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  have ha_pf : ∀ j : Fin 4, Int.IsPowerFree 3 (a j) := by
    intro j
    rw [ha_repr j]
    have hν0 : ν 0 j < 3 := by fin_cases j <;> decide
    have hν1 : ν 1 j < 3 := by fin_cases j <;> decide
    exact (exactPrimePowDvd_pow_mul_pow h3_prime.out hp₁ hp₂ hne hν0 hν1).1
  have hp_prime : ∀ i : Fin 2, (p i).Prime := by
    intro i
    fin_cases i <;> assumption
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [p]
  have hp_supp : ∀ r : ℕ, r.Prime → (((r : ℤ) ∣ ∏ j : Fin 4, a j) ↔ r ∈ Set.range p) := by
    intro r hr
    have hprod : (∏ j : Fin 4, a j) = (p₁ : ℤ) ^ 4 * (p₂ : ℤ) ^ 3 := by
      simp [a, cubicTwoPrimesTuple, Fin.prod_univ_four]
      ring
    rw [hprod, prime_dvd_pow_mul_pow_iff hr hp₁ hp₂]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl ⟨by decide, rfl⟩
      · exact Or.inr ⟨by decide, rfl⟩
  have hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (a j) := by
    intro i j
    rw [ha_repr j]
    have hν0 : ν 0 j < 3 := by fin_cases j <;> decide
    have hν1 : ν 1 j < 3 := by fin_cases j <;> decide
    have hboth := (exactPrimePowDvd_pow_mul_pow h3_prime.out hp₁ hp₂ hne hν0 hν1).2
    fin_cases i
    · exact hboth.1
    · exact hboth.2
  have hcov : Submodule.IsLinearCovering
      (Set.range (fun j : Fin 4 ↦ ZMod.coordHyperplane (fun i : Fin 2 ↦ (ν i j : ZMod 3)))) := by
    rw [Submodule.isLinearCovering_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro _ ⟨j, rfl⟩
      rw [ZMod.coordHyperplane_ne_top_iff]
      fin_cases j
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨1, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
    · rcases zmod3_cases (x 0) with h0 | h0 | h0 <;>
        rcases zmod3_cases (x 1) with h1 | h1 | h1
      · exact ⟨_, ⟨0, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]⟩
      · exact ⟨_, ⟨0, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]⟩
      · exact ⟨_, ⟨0, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]⟩
      · exact ⟨_, ⟨1, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]⟩
      · exact ⟨_, ⟨3, rfl⟩, by
          simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
      · exact ⟨_, ⟨2, rfl⟩, by
          simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
      · exact ⟨_, ⟨1, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]⟩
      · exact ⟨_, ⟨2, rfl⟩, by
          simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
      · exact ⟨_, ⟨3, rfl⟩, by
          simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
  rw [theorem1_powSubProd_isIntersective_iff h3_odd ha_ne ha_pf (by decide) hp_prime hp_inj
    hp_supp hν, and_iff_right hcov]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨j, x, hx⟩
      refine ⟨a j, ?_, x, by simpa using hx⟩
      fin_cases j <;> simp [a, cubicTwoPrimesTuple]
    · rintro ⟨b, hb, x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨0, x, by simpa [a, cubicTwoPrimesTuple] using hx⟩
      · exact ⟨1, x, by simpa [a, cubicTwoPrimesTuple] using hx⟩
      · exact ⟨2, x, by simpa [a, cubicTwoPrimesTuple] using hx⟩
      · exact ⟨3, x, by simpa [a, cubicTwoPrimesTuple] using hx⟩
  · have hp1_dvd_0 : (p₁ : ℤ) ∣ a 0 := ⟨1, by simp [a, cubicTwoPrimesTuple]⟩
    have hp1_dvd_2 : (p₁ : ℤ) ∣ a 2 := ⟨(p₂ : ℤ), by simp [a, cubicTwoPrimesTuple]⟩
    have hp1_dvd_3 : (p₁ : ℤ) ∣ a 3 := ⟨(p₁ : ℤ) * p₂, by simp [a, cubicTwoPrimesTuple]; ring⟩
    have hp1_ndvd_1 : ¬ ((p₁ : ℤ) ∣ a 1) := by
      simp only [a, cubicTwoPrimesTuple, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.natCast_dvd]
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd)
    have hp2_dvd_1 : (p₂ : ℤ) ∣ a 1 := ⟨1, by simp [a, cubicTwoPrimesTuple]⟩
    have hp2_dvd_2 : (p₂ : ℤ) ∣ a 2 := ⟨(p₁ : ℤ), by simp [a, cubicTwoPrimesTuple, mul_comm]⟩
    have hp2_dvd_3 : (p₂ : ℤ) ∣ a 3 := ⟨(p₁ : ℤ) ^ 2, by simp [a, cubicTwoPrimesTuple, mul_comm]⟩
    have hp2_ndvd_0 : ¬ ((p₂ : ℤ) ∣ a 0) := by
      simp only [a, cubicTwoPrimesTuple, Matrix.cons_val_zero, Int.natCast_dvd]
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hdvd).symm
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hndvd, x, hx⟩ := hall 1
        fin_cases j
        · exact ⟨x, by simpa [p, a, cubicTwoPrimesTuple] using hx⟩
        · exact absurd hp2_dvd_1 hndvd
        · exact absurd hp2_dvd_2 hndvd
        · exact absurd hp2_dvd_3 hndvd
      · obtain ⟨j, hndvd, x, hx⟩ := hall 0
        fin_cases j
        · exact absurd hp1_dvd_0 hndvd
        · exact ⟨x, by simpa [p, a, cubicTwoPrimesTuple] using hx⟩
        · exact absurd hp1_dvd_2 hndvd
        · exact absurd hp1_dvd_3 hndvd
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ i
      fin_cases i
      · exact ⟨1, hp1_ndvd_1, x₂, by simpa [p, a, cubicTwoPrimesTuple] using hx₂⟩
      · exact ⟨0, hp2_ndvd_0, x₁, by simpa [p, a, cubicTwoPrimesTuple] using hx₁⟩

private lemma exists_cube_sub_dvd_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (a : ℤ) : ∃ x : ℤ, (p : ℤ) ∣ x ^ 3 - a := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpa : (p : ℤ) ∣ a
  · refine ⟨0, ?_⟩
    simpa using dvd_neg.mpr hpa
  · let z : ZMod p := (a : ZMod p)
    have hz0 : z ≠ 0 := fun h0 ↦ hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    have hp2 := hp.two_le
    let m : ℕ := (2 * p - 1) / 3
    have hm_eq : 3 * m + 1 = 2 * p := by omega
    have hpow_eq : (z ^ m) ^ 3 = z := by
      apply mul_right_cancel₀ hz0
      calc
        (z ^ m) ^ 3 * z = z ^ (3 * m + 1) := by rw [← pow_mul, ← pow_succ, mul_comm m 3]
        _ = z ^ (2 * p) := by rw [hm_eq]
        _ = (z ^ p) ^ 2 := by rw [mul_comm, pow_mul]
        _ = z ^ 2 := by rw [ZMod.pow_card]
        _ = z * z := sq z
    refine ⟨((z ^ m).val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val, hpow_eq, sub_self]

/-- **Section 4.1 Example 1 ($q = 3$)**: the polynomial
$(x^3 - 7)(x^3 - 251)(x^3 - 7 \cdot 251)(x^3 - 7^2 \cdot 251)$ is intersective. -/
theorem example_cubic_7_251_isIntersective :
    Polynomial.IsIntersective (powSubProd 3 (cubicTwoPrimesTuple 7 251)) := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp251 : Nat.Prime 251 := by norm_num
  refine (corollary3_cubic_two_primes_isIntersective_iff hp7 hp251 (by norm_num)
    (by norm_num) (by norm_num)).mpr ?_
  refine ⟨⟨251, by simp, ⟨2, ⟨-9, by norm_num⟩⟩⟩, ?_, ⟨3, ⟨-32, by norm_num⟩⟩⟩
  exact exists_cube_sub_dvd_of_mod_three_eq_two hp251 (by norm_num) 7

/-- **Section 4.1 Example 2 ($q = 3$)**: the polynomial
$(x^3 - 7)(x^3 - 2141)(x^3 - 7 \cdot 2141)(x^3 - 7^2 \cdot 2141)$ is intersective. -/
theorem example_cubic_7_2141_isIntersective :
    Polynomial.IsIntersective (powSubProd 3 (cubicTwoPrimesTuple 7 2141)) := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp2141 : Nat.Prime 2141 := by norm_num
  refine (corollary3_cubic_two_primes_isIntersective_iff hp7 hp2141 (by norm_num)
    (by norm_num) (by norm_num)).mpr ?_
  refine ⟨⟨2141, by simp, ⟨2, ⟨-79, by norm_num⟩⟩⟩, ?_, ⟨3, ⟨-302, by norm_num⟩⟩⟩
  exact exists_cube_sub_dvd_of_mod_three_eq_two hp2141 (by norm_num) 7

/-- Cardinality of $(\mathbb{F}_3 \setminus \{0\})^4$ equals $16$ (Section 4.1, line 222). -/
theorem card_zmod_three_units_tuple_four : Fintype.card (Fin 4 → (ZMod 3)ˣ) = 16 := by
  decide

/-- All $16$ exponentiated polynomials obtained from Example 1 via Corollary 2 are intersective. -/
theorem example_cubic_7_251_exponentiated_isIntersective (c : Fin 4 → (ZMod 3)ˣ) :
    Polynomial.IsIntersective (powSubProd 3 (fun j : Fin 4 ↦
      Int.powerFreePart 3 (cubicTwoPrimesTuple 7 251 j ^ (c j).val.val))) := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp251 : Nat.Prime 251 := by norm_num
  have h3 : Fact (Nat.Prime 3) := ⟨hp3⟩
  have ha_ne : ∀ j : Fin 4, cubicTwoPrimesTuple 7 251 j ∉ ({-1, 0, 1} : Set ℤ) := by
    intro j
    fin_cases j <;> norm_num [cubicTwoPrimesTuple]
  have ha_pf : ∀ j : Fin 4, Int.IsPowerFree 3 (cubicTwoPrimesTuple 7 251 j) := by
    intro j
    fin_cases j
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp251 (e₁ := 1) (e₂ := 0)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp251 (e₁ := 0) (e₂ := 1)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp251 (e₁ := 1) (e₂ := 1)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp251 (e₁ := 2) (e₂ := 1)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
  exact (corollary2_isIntersective_iff_powerFreePart_pow (by decide) ha_ne ha_pf c).mp
    example_cubic_7_251_isIntersective

/-- All $16$ exponentiated polynomials obtained from Example 2 via Corollary 2 are intersective. -/
theorem example_cubic_7_2141_exponentiated_isIntersective (c : Fin 4 → (ZMod 3)ˣ) :
    Polynomial.IsIntersective (powSubProd 3 (fun j : Fin 4 ↦
      Int.powerFreePart 3 (cubicTwoPrimesTuple 7 2141 j ^ (c j).val.val))) := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp2141 : Nat.Prime 2141 := by norm_num
  have h3 : Fact (Nat.Prime 3) := ⟨hp3⟩
  have ha_ne : ∀ j : Fin 4, cubicTwoPrimesTuple 7 2141 j ∉ ({-1, 0, 1} : Set ℤ) := by
    intro j
    fin_cases j <;> norm_num [cubicTwoPrimesTuple]
  have ha_pf : ∀ j : Fin 4, Int.IsPowerFree 3 (cubicTwoPrimesTuple 7 2141 j) := by
    intro j
    fin_cases j
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp2141 (e₁ := 1) (e₂ := 0)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp2141 (e₁ := 0) (e₂ := 1)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp2141 (e₁ := 1) (e₂ := 1)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
    · convert (exactPrimePowDvd_pow_mul_pow hp3 hp7 hp2141 (e₁ := 2) (e₂ := 1)
        (by norm_num) (by norm_num) (by norm_num)).1 using 1
      norm_num [cubicTwoPrimesTuple]
  exact (corollary2_isIntersective_iff_powerFreePart_pow (by decide) ha_ne ha_pf c).mp
    example_cubic_7_2141_isIntersective

/-- The $6$-tuple $(p_1, p_2, p_1 p_2, p_1^2 p_2, p_1 p_2^2, p_1^4 p_2)$ of $5$-free integers
appearing in Corollary 4. -/
def quinticTwoPrimesTuple (p₁ p₂ : ℕ) : Fin 6 → ℤ :=
  ![(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) ^ 2 * p₂, (p₁ : ℤ) * p₂ ^ 2, (p₁ : ℤ) ^ 4 * p₂]

/-- **Corollary 4**: Let $p_1, p_2$ be two distinct primes different from $5$.
Then the polynomial
$$f(x) = (x^5 - p_1)(x^5 - p_2)(x^5 - p_1 p_2)(x^5 - p_1^2 p_2)(x^5 - p_1 p_2^2)(x^5 - p_1^4 p_2)$$
is intersective if and only if:
- Some element of $\{p_1, p_2, p_1 p_2, p_1^2 p_2, p_1 p_2^2, p_1^4 p_2\}$ is a fifth power
  modulo $3125$.
- $p_1$ is a fifth power modulo $p_2$, and $p_2$ is a fifth power modulo $p_1$. -/
theorem corollary4_quintic_two_primes_isIntersective_iff {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (_hp₁5 : p₁ ≠ 5) (_hp₂5 : p₂ ≠ 5) :
    Polynomial.IsIntersective (powSubProd 5 (quinticTwoPrimesTuple p₁ p₂)) ↔
      (∃ a ∈ ({(p₁ : ℤ), (p₂ : ℤ), (p₁ : ℤ) * p₂, (p₁ : ℤ) ^ 2 * p₂,
          (p₁ : ℤ) * p₂ ^ 2, (p₁ : ℤ) ^ 4 * p₂} : Set ℤ),
        ∃ x : ℤ, (3125 : ℤ) ∣ x ^ 5 - a) ∧
      (∃ x : ℤ, (p₂ : ℤ) ∣ x ^ 5 - (p₁ : ℤ)) ∧
      (∃ x : ℤ, (p₁ : ℤ) ∣ x ^ 5 - (p₂ : ℤ)) := by
  have h5_prime : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5_odd : Odd 5 := by decide
  let a := quinticTwoPrimesTuple p₁ p₂
  let p : Fin 2 → ℕ := ![p₁, p₂]
  let ν : Fin 2 → Fin 6 → ℕ := ![![1, 0, 1, 2, 1, 4], ![0, 1, 1, 1, 2, 1]]
  have ha_repr : ∀ j : Fin 6, a j = (p₁ : ℤ) ^ (ν 0 j) * (p₂ : ℤ) ^ (ν 1 j) := by
    intro j
    fin_cases j <;> simp [a, quinticTwoPrimesTuple, ν]
  have ha_ne : ∀ j : Fin 6, a j ∉ ({-1, 0, 1} : Set ℤ) := by
    intro j hmem
    have hp1_gt : (1 : ℤ) < (p₁ : ℤ) := by exact_mod_cast hp₁.one_lt
    have hp2_gt : (1 : ℤ) < (p₂ : ℤ) := by exact_mod_cast hp₂.one_lt
    have hgt : (1 : ℤ) < a j := by
      fin_cases j
      · exact hp1_gt
      · exact hp2_gt
      · change (1 : ℤ) < (p₁ : ℤ) * p₂
        nlinarith
      · change (1 : ℤ) < (p₁ : ℤ) ^ 2 * p₂
        nlinarith [sq_nonneg ((p₁ : ℤ) - 1)]
      · change (1 : ℤ) < (p₁ : ℤ) * p₂ ^ 2
        nlinarith [sq_nonneg ((p₂ : ℤ) - 1)]
      · change (1 : ℤ) < (p₁ : ℤ) ^ 4 * p₂
        have hsq1 : (1 : ℤ) < (p₁ : ℤ) ^ 2 := by nlinarith
        have hpow4 : (1 : ℤ) < (p₁ : ℤ) ^ 4 := by
          have : (p₁ : ℤ) ^ 4 = ((p₁ : ℤ) ^ 2) ^ 2 := by ring
          nlinarith
        nlinarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  have ha_pf : ∀ j : Fin 6, Int.IsPowerFree 5 (a j) := by
    intro j
    rw [ha_repr j]
    have hν0 : ν 0 j < 5 := by fin_cases j <;> decide
    have hν1 : ν 1 j < 5 := by fin_cases j <;> decide
    exact (exactPrimePowDvd_pow_mul_pow h5_prime.out hp₁ hp₂ hne hν0 hν1).1
  have hp_prime : ∀ i : Fin 2, (p i).Prime := by
    intro i
    fin_cases i <;> assumption
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ h
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [p]
  have hp_supp : ∀ r : ℕ, r.Prime → (((r : ℤ) ∣ ∏ j : Fin 6, a j) ↔ r ∈ Set.range p) := by
    intro r hr
    have hprod : (∏ j : Fin 6, a j) = (p₁ : ℤ) ^ 9 * (p₂ : ℤ) ^ 6 := by
      simp [a, quinticTwoPrimesTuple, Fin.prod_univ_six]
      ring
    rw [hprod, prime_dvd_pow_mul_pow_iff hr hp₁ hp₂]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl ⟨by decide, rfl⟩
      · exact Or.inr ⟨by decide, rfl⟩
  have hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (a j) := by
    intro i j
    rw [ha_repr j]
    have hν0 : ν 0 j < 5 := by fin_cases j <;> decide
    have hν1 : ν 1 j < 5 := by fin_cases j <;> decide
    have hboth := (exactPrimePowDvd_pow_mul_pow h5_prime.out hp₁ hp₂ hne hν0 hν1).2
    fin_cases i
    · exact hboth.1
    · exact hboth.2
  have hcov : Submodule.IsLinearCovering
      (Set.range (fun j : Fin 6 ↦ ZMod.coordHyperplane (fun i : Fin 2 ↦ (ν i j : ZMod 5)))) := by
    rw [Submodule.isLinearCovering_iff]
    refine ⟨?_, fun x ↦ ?_⟩
    · rintro _ ⟨j, rfl⟩
      rw [ZMod.coordHyperplane_ne_top_iff]
      fin_cases j
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨1, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
      · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
    · rcases zmod5_cases (x 0) with h0 | h0 | h0 | h0 | h0
      · exact ⟨_, ⟨0, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0]⟩
      · rcases zmod5_cases (x 1) with h1 | h1 | h1 | h1 | h1
        · exact ⟨_, ⟨1, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h1]⟩
        · exact ⟨_, ⟨5, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨4, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨3, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨2, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
      · rcases zmod5_cases (x 1) with h1 | h1 | h1 | h1 | h1
        · exact ⟨_, ⟨1, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h1]⟩
        · exact ⟨_, ⟨3, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨5, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨2, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨4, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
      · rcases zmod5_cases (x 1) with h1 | h1 | h1 | h1 | h1
        · exact ⟨_, ⟨1, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h1]⟩
        · exact ⟨_, ⟨4, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨2, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨5, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨3, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
      · rcases zmod5_cases (x 1) with h1 | h1 | h1 | h1 | h1
        · exact ⟨_, ⟨1, rfl⟩, by simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h1]⟩
        · exact ⟨_, ⟨2, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨3, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨4, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
        · exact ⟨_, ⟨5, rfl⟩, by
            simp [ZMod.mem_coordHyperplane_iff, ν, Fin.sum_univ_two, h0, h1]; rfl⟩
  rw [theorem1_powSubProd_isIntersective_iff h5_odd ha_ne ha_pf (by decide) hp_prime hp_inj
    hp_supp hν, and_iff_right hcov]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨j, x, hx⟩
      refine ⟨a j, ?_, x, by simpa using hx⟩
      fin_cases j <;> simp [a, quinticTwoPrimesTuple]
    · rintro ⟨b, hb, x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, x, by simpa [a, quinticTwoPrimesTuple] using hx⟩
      · exact ⟨1, x, by simpa [a, quinticTwoPrimesTuple] using hx⟩
      · exact ⟨2, x, by simpa [a, quinticTwoPrimesTuple] using hx⟩
      · exact ⟨3, x, by simpa [a, quinticTwoPrimesTuple] using hx⟩
      · exact ⟨4, x, by simpa [a, quinticTwoPrimesTuple] using hx⟩
      · exact ⟨5, x, by simpa [a, quinticTwoPrimesTuple] using hx⟩
  · have hp1_dvd_0 : (p₁ : ℤ) ∣ a 0 := ⟨1, by simp [a, quinticTwoPrimesTuple]⟩
    have hp1_dvd_2 : (p₁ : ℤ) ∣ a 2 := ⟨(p₂ : ℤ), by simp [a, quinticTwoPrimesTuple]⟩
    have hp1_dvd_3 : (p₁ : ℤ) ∣ a 3 := ⟨(p₁ : ℤ) * p₂, by simp [a, quinticTwoPrimesTuple]; ring⟩
    have hp1_dvd_4 : (p₁ : ℤ) ∣ a 4 := ⟨(p₂ : ℤ) ^ 2, by simp [a, quinticTwoPrimesTuple]⟩
    have hp1_dvd_5 : (p₁ : ℤ) ∣ a 5 :=
      ⟨(p₁ : ℤ) ^ 3 * p₂, by simp [a, quinticTwoPrimesTuple]; ring⟩
    have hp1_ndvd_1 : ¬ ((p₁ : ℤ) ∣ a 1) := by
      simp only [a, quinticTwoPrimesTuple, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.natCast_dvd]
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd)
    have hp2_dvd_1 : (p₂ : ℤ) ∣ a 1 := ⟨1, by simp [a, quinticTwoPrimesTuple]⟩
    have hp2_dvd_2 : (p₂ : ℤ) ∣ a 2 := ⟨(p₁ : ℤ), by simp [a, quinticTwoPrimesTuple, mul_comm]⟩
    have hp2_dvd_3 : (p₂ : ℤ) ∣ a 3 :=
      ⟨(p₁ : ℤ) ^ 2, by simp [a, quinticTwoPrimesTuple, mul_comm]⟩
    have hp2_dvd_4 : (p₂ : ℤ) ∣ a 4 :=
      ⟨(p₁ : ℤ) * p₂, by simp [a, quinticTwoPrimesTuple]; ring⟩
    have hp2_dvd_5 : (p₂ : ℤ) ∣ a 5 :=
      ⟨(p₁ : ℤ) ^ 4, by simp [a, quinticTwoPrimesTuple, mul_comm]⟩
    have hp2_ndvd_0 : ¬ ((p₂ : ℤ) ∣ a 0) := by
      simp only [a, quinticTwoPrimesTuple, Matrix.cons_val_zero, Int.natCast_dvd]
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hdvd).symm
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hndvd, x, hx⟩ := hall 1
        fin_cases j
        · exact ⟨x, by simpa [p, a, quinticTwoPrimesTuple] using hx⟩
        · exact absurd hp2_dvd_1 hndvd
        · exact absurd hp2_dvd_2 hndvd
        · exact absurd hp2_dvd_3 hndvd
        · exact absurd hp2_dvd_4 hndvd
        · exact absurd hp2_dvd_5 hndvd
      · obtain ⟨j, hndvd, x, hx⟩ := hall 0
        fin_cases j
        · exact absurd hp1_dvd_0 hndvd
        · exact ⟨x, by simpa [p, a, quinticTwoPrimesTuple] using hx⟩
        · exact absurd hp1_dvd_2 hndvd
        · exact absurd hp1_dvd_3 hndvd
        · exact absurd hp1_dvd_4 hndvd
        · exact absurd hp1_dvd_5 hndvd
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ i
      fin_cases i
      · exact ⟨1, hp1_ndvd_1, x₂, by simpa [p, a, quinticTwoPrimesTuple] using hx₂⟩
      · exact ⟨0, hp2_ndvd_0, x₁, by simpa [p, a, quinticTwoPrimesTuple] using hx₁⟩

end Papers.arxiv_2408_05872

end
