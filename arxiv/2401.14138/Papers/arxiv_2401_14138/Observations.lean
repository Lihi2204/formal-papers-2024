module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Examples
public import Papers.arxiv_2401_14138.Section5Certificates
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 5 Observations and Numerical Witnesses

This module formalizes Section 5's concluding observations and numerical examples (Items 1–4) from
`arXiv:2401.14138v1` under standard Lean axioms, building on the PRS resultant certificates in
`Papers.«arxiv-2401.14138».Section5Certificates` and the prime certifications in
`Papers.«arxiv-2401.14138».Primes`.

## Main declarations

* **Remaining `n ≡ 1 (mod 4)` dichotomy and product corollary**:
  `Papers.«arxiv-2401.14138».mod_four_eq_one_remaining_cases`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_of_prod_prime_last`,
  `Papers.«arxiv-2401.14138».eventually_not_isSquare_discr_of_prod_prime_last`.
* **Section 5 Item 1 (`n = 21`)**:
  `Papers.«arxiv-2401.14138».padicValInt_three_P_twentyOne`,
  `Papers.«arxiv-2401.14138».padicValRat_three_discr_twentyOne`.
* **Section 5 Item 2 (`m = 9`, `n = 45, 333`)**:
  `Papers.«arxiv-2401.14138».smallest_composite_mul_mod_four_eq_one`,
  `Papers.«arxiv-2401.14138».Y_nine_eq`, `Papers.«arxiv-2401.14138».exceptionalPrimes_nine`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_45`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_nine_mul_prime`,
  `Papers.«arxiv-2401.14138».dvd_P_333_37`,
  `Papers.«arxiv-2401.14138».padicValInt_37_P_333` (`Valuation333.lean`),
  `Papers.«arxiv-2401.14138».padicValRat_37_discr_333` (`Valuation333.lean`),
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_333`.
* **Section 5 Item 3 (`n = 15, p = 4019`)**:
  `Papers.«arxiv-2401.14138».padicValInt_4019_P_fifteen`,
  `Papers.«arxiv-2401.14138».padicValRat_4019_discr_fifteen`,
  `Papers.«arxiv-2401.14138».even_padicValRat_4019_discr_fifteen`.
* **Section 5 Item 4 (odd squares `1 < n ≤ 1000`)**:
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_81` through
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_961`, and
  `Papers.«arxiv-2401.14138».not_isSquare_discr_of_odd_sq_le_thousand`.

## Source correspondence

* Section 5 dichotomy & product formula (`main.tex:466-475`):
  `Papers.«arxiv-2401.14138».mod_four_eq_one_remaining_cases`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_of_prod_prime_last`,
  `Papers.«arxiv-2401.14138».eventually_not_isSquare_discr_of_prod_prime_last`.
* Section 5 Item 1 (`main.tex:481-500`):
  `Papers.«arxiv-2401.14138».padicValInt_three_P_twentyOne`,
  `Papers.«arxiv-2401.14138».padicValRat_three_discr_twentyOne`.
* Section 5 Item 2 (`main.tex:502-515`):
  `Papers.«arxiv-2401.14138».smallest_composite_mul_mod_four_eq_one`,
  `Papers.«arxiv-2401.14138».Y_nine_eq`, `Papers.«arxiv-2401.14138».exceptionalPrimes_nine`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_45`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_nine_mul_prime`,
  `Papers.«arxiv-2401.14138».dvd_P_333_37`,
  `Papers.«arxiv-2401.14138».padicValInt_37_P_333` (`Valuation333.lean`),
  `Papers.«arxiv-2401.14138».padicValRat_37_discr_333` (`Valuation333.lean`),
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_333`.
* Section 5 Item 3 (`main.tex:517`):
  `Papers.«arxiv-2401.14138».padicValInt_4019_P_fifteen`,
  `Papers.«arxiv-2401.14138».padicValRat_4019_discr_fifteen`,
  `Papers.«arxiv-2401.14138».even_padicValRat_4019_discr_fifteen`.
* Section 5 Item 4 (`main.tex:519`):
  `Papers.«arxiv-2401.14138».not_isSquare_discr_of_odd_sq_le_thousand`.

## Formalization notes

* Section 5 Item 4 (`main.tex:519`) states that `(truncLogPoly n).discr` is not a rational square
  for odd squares `n` from `1` to `1000`, whereas `(truncLogPoly 1).discr = 1` is a square;
  `not_isSquare_discr_of_odd_sq_le_thousand` restricts the lower endpoint to `1 < n ≤ 1000`.
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Part 1: Section 5 Remaining Cases and Product Corollary -/

/-- Any positive integer `n ≡ 1 (mod 4)` not covered by Theorem `mainthm1` (i.e., not an odd
prime power) is either an odd square or has at least two distinct prime divisors and at least one
prime divisor at which `n` has odd `p`-adic valuation. -/
theorem mod_four_eq_one_remaining_cases {n : ℕ} (hn4 : n % 4 = 1)
    (hnot : ¬ ∃ p e : ℕ, p.Prime ∧ Odd e ∧ n = p ^ e) :
    (Odd n ∧ IsSquare n) ∨
      (2 ≤ n.primeFactors.card ∧ ∃ p ∈ n.primeFactors, Odd (padicValNat p n)) := by
  have hn0 : n ≠ 0 := by omega
  have hodd_n : Odd n := Nat.odd_iff.mpr (by omega)
  by_cases hsq : IsSquare n
  · exact Or.inl ⟨hodd_n, hsq⟩
  · right
    have hex : ∃ p ∈ n.primeFactors, Odd (padicValNat p n) := by
      by_contra hnone
      push Not at hnone
      have heven : ∀ p ∈ n.primeFactors, Even (n.factorization p) := fun p hp ↦ by
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have heq : n.factorization p = padicValNat p n := by
          rw [Nat.factorization_def n hp', ← Nat.padicValNat_def]
        rw [heq]
        exact hnone p hp
      let k : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
      apply hsq
      refine ⟨k, ?_⟩
      dsimp only [k]
      rw [← Finset.prod_mul_distrib]
      have hsq_prod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2) *
          p ^ (n.factorization p / 2) = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [← pow_add]
        congr 1
        obtain ⟨t, ht⟩ := heven p hp
        omega
      rw [hsq_prod, ← Nat.prod_primeFactors_pow_factorization hn0]
    obtain ⟨p, hp_mem, hp_odd⟩ := hex
    have hcard_pos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨p, hp_mem⟩
    have hcard_ge2 : 2 ≤ n.primeFactors.card := by
      by_contra hlt
      have hcard1 : n.primeFactors.card = 1 := by omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
      have hqp : p = q := Finset.mem_singleton.mp (hq ▸ hp_mem)
      subst hqp
      have hpow : n = p ^ padicValNat p n := by
        have hfac := Nat.prod_primeFactors_pow_factorization hn0
        rw [hq, Finset.prod_singleton, Nat.factorization_def n
          (Nat.prime_of_mem_primeFactors hp_mem), ← Nat.padicValNat_def] at hfac
        exact hfac
      exact hnot ⟨p, padicValNat p n, Nat.prime_of_mem_primeFactors hp_mem, hp_odd, hpow⟩
    exact ⟨hcard_ge2, p, hp_mem, hp_odd⟩

/-- Product-case corollary of Section 5: for `n = (∏_{i < r - 1} q_i^{e_i}) * q_{r - 1}` with
primes `q_0 < ⋯ < q_{r - 1}`, `m < q_{r - 1}`, `q_{r - 1} ∉ E_m`, and `n ≡ 1 (mod 4)`,
`(truncLogPoly n).discr` is not a rational square. -/
theorem not_isSquare_discr_of_prod_prime_last {r : ℕ} (hr : 2 ≤ r) (q e : ℕ → ℕ)
    (hq_prime : ∀ i, i < r → (q i).Prime)
    (hq_mono : ∀ i j, i < j → j < r → q i < q j)
    (hmq : (∏ i ∈ Finset.range (r - 1), q i ^ e i) < q (r - 1))
    (hqE : q (r - 1) ∉ exceptionalPrimes (∏ i ∈ Finset.range (r - 1), q i ^ e i))
    (hmod : ((∏ i ∈ Finset.range (r - 1), q i ^ e i) * q (r - 1)) % 4 = 1) :
    ¬ IsSquare (truncLogPoly ((∏ i ∈ Finset.range (r - 1), q i ^ e i) * q (r - 1))).discr := by
  let m : ℕ := ∏ i ∈ Finset.range (r - 1), q i ^ e i
  have hm : 1 ≤ m := Finset.one_le_prod fun i hi ↦
    one_le_pow₀ (hq_prime i (by have := Finset.mem_range.mp hi; omega)).one_lt.le
  have hqlast : (q (r - 1)).Prime := hq_prime (r - 1) (by omega)
  have hndvd : ¬ q (r - 1) ∣ m := by
    intro hdvd
    have hdvd_mem : ∀ s : Finset ℕ, q (r - 1) ∣ ∏ i ∈ s, q i ^ e i →
        ∃ i ∈ s, q (r - 1) ∣ q i ^ e i := by
      intro s
      induction s using Finset.induction with
      | empty => intro h; exact absurd h hqlast.not_dvd_one
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, hqlast.dvd_mul]
        rintro (ha' | hs')
        · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
        · obtain ⟨i, hi, hid⟩ := ih hs'
          exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    obtain ⟨i, hi, hidvd⟩ := hdvd_mem (Finset.range (r - 1)) hdvd
    have hi_lt : i < r - 1 := Finset.mem_range.mp hi
    have hqi : q (r - 1) ∣ q i := hqlast.dvd_of_dvd_pow hidvd
    have heq : q (r - 1) = q i :=
      ((Nat.dvd_prime (hq_prime i (by omega))).mp hqi).resolve_left hqlast.ne_one
    have hlt := hq_mono i (r - 1) hi_lt (by omega)
    omega
  have hcop : Nat.Coprime (q (r - 1)) m := hqlast.coprime_iff_not_dvd.mpr hndvd
  exact not_isSquare_discr_mul_prime hm hqlast hmq hqE hcop hmod

/-- Asymptotic form of the Section 5 product corollary: fixing primes `q_0, ..., q_{s-1}` and
exponents `e_0, ..., e_{s-1}`, for all sufficiently large primes `q_last` with
`(∏_{i < s} q_i^{e_i}) * q_last ≡ 1 (mod 4)`, `(truncLogPoly n).discr` is not a rational square. -/
theorem eventually_not_isSquare_discr_of_prod_prime_last {s : ℕ} (q e : ℕ → ℕ)
    (hq_prime : ∀ i, i < s → (q i).Prime) :
    ∀ᶠ q_last in Filter.atTop, q_last.Prime →
      ((∏ i ∈ Finset.range s, q i ^ e i) * q_last) % 4 = 1 →
      ¬ IsSquare (truncLogPoly ((∏ i ∈ Finset.range s, q i ^ e i) * q_last)).discr := by
  have hm : 1 ≤ ∏ i ∈ Finset.range s, q i ^ e i :=
    Finset.one_le_prod fun i hi ↦
      one_le_pow₀ (hq_prime i (Finset.mem_range.mp hi)).one_lt.le
  exact eventually_not_isSquare_discr_mul_prime hm

/-! ### Part 2: Section 5 Item 1 (`n = 21`) -/

private theorem padicValInt_eq_of_pos_eq_pow_mul {p k m : ℕ} {z : ℤ} (hp : p.Prime)
    (hz : z = ((p ^ k * m : ℕ) : ℤ)) (hm0 : m ≠ 0) (hndvd : ¬ p ∣ m) :
    padicValInt p z = k := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hnat : z.natAbs = p ^ k * m := by rw [hz, Int.natAbs_natCast]
  rw [padicValInt, hnat, Nat.multiplicity_mul (pow_ne_zero k hp.ne_zero) hm0,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hndvd, add_zero]

/-- `3`-adic valuation of `P 21` is `5`. -/
theorem padicValInt_three_P_twentyOne : padicValInt 3 (P 21) = 5 := by
  refine padicValInt_eq_of_pos_eq_pow_mul Nat.prime_three
    (m := 31 * 41 ^ 2 * 335642497 * 1236257387 * 11513876767 * 1381773062083 *
      3484835094151 * 2204197718654031818404984907 *
      90049891376102126355272132265856263101732032218747905873236753813403920291816681)
    ?_ (by decide) (by decide)
  rw [P_twentyOne_eq]; norm_cast

/-- `3`-adic valuation of `(truncLogPoly 21).discr` is `-34`. -/
theorem padicValRat_three_discr_twentyOne :
    padicValRat 3 (truncLogPoly 21).discr = -34 := by
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3_21 : padicValNat 3 21 = 1 := by
    rw [show (21 : ℕ) = 3 * 7 by decide, Nat.padicValNat_def,
      Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_self Nat.prime_three.one_lt,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  rw [padicValRat_discr_truncLogPoly Nat.prime_three (by decide : 1 ≤ 21),
    padicValNat_lcmUpto Nat.prime_three, padicValInt_three_P_twentyOne, h3_21,
    show Nat.log 3 21 = 2 by exact Nat.log_eq_iff (by decide) |>.mpr ⟨by decide, by decide⟩]
  norm_num

/-! ### Part 3: Section 5 Item 2 (`m = 9`, `n = 45, 333`) -/

/-- `m = 9` is the smallest composite `m` admitting a positive `q` with `m * q ≡ 1 (mod 4)`. -/
theorem smallest_composite_mul_mod_four_eq_one {m q : ℕ} (hm1 : 1 < m) (hcomp : ¬ m.Prime)
    (hmod : (m * q) % 4 = 1) : 9 ≤ m := by
  by_contra hlt
  have hle8 : m ≤ 8 := by omega
  interval_cases m
  · exact absurd (by decide : Nat.Prime 2) hcomp
  · exact absurd (by decide : Nat.Prime 3) hcomp
  · omega
  · exact absurd Nat.prime_five hcomp
  · omega
  · exact absurd (by decide : Nat.Prime 7) hcomp
  · omega

/-- Exact value `Y 9 = 7129 / (2 ^ 3 * 3 ^ 2 * 5 * 7)`. -/
theorem Y_nine_eq : Y 9 = 7129 / (2 ^ 3 * 3 ^ 2 * 5 * 7) := by
  have hIcc : Finset.Icc 1 9 = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by decide
  rw [Y_def, harmonic_eq_sum_Icc, hIcc]
  norm_num

/-- Exact exceptional set `exceptionalPrimes 9 = {37, 229, 7129, 98481394090065580021}`. -/
theorem exceptionalPrimes_nine :
    exceptionalPrimes 9 = {37, 229, 7129, 98481394090065580021} := by
  rw [exceptionalPrimes_def, X_nine_eq,
    show harmonic 9 = 7129 / (2 ^ 3 * 3 ^ 2 * 5 * 7) from Y_nine_eq]
  have hXnum : (((37 * 229 * 367 * 98481394090065580021 : ℚ) /
      (2 ^ 24 * 3 ^ 16 * 5 ^ 8 * 7 ^ 8)).num.natAbs) =
      37 * 229 * 367 * 98481394090065580021 := by norm_num
  have hYnum : ((7129 / (2 ^ 3 * 3 ^ 2 * 5 * 7) : ℚ).num.natAbs) = 7129 := by norm_num
  rw [hXnum, hYnum, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    prime_37.primeFactors, prime_229.primeFactors, prime_367.primeFactors,
    prime_98481394090065580021.primeFactors, prime_7129.primeFactors]
  decide

private def zm45_0 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([33, 47, 37, 24, 22, 4, 34, 7,
  43, 28, 50, 39, 45, 5, 12, 23, 11, 36, 2, 51, 17, 42, 30, 41, 48, 8, 14, 3, 25, 10, 46, 19, 49,
  31, 29, 16, 6, 20, 38, 9, 32, 40, 18, 27, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1)
private def zm45_8 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([15, 42, 8, 51, 50, 30, 9, 10,
  21, 46, 23, 6, 13, 16, 37, 44, 38, 15, 47, 40, 45, 49, 19, 24, 9, 8, 26, 39, 30, 36, 16, 52, 15,
  0, 10, 10, 4, 25], [18, 19, 25, 3, 14, 45, 24, 13, 46, 18, 36, 32, 14, 38, 32, 13, 5, 32, 52,
  51, 43, 38, 25, 31, 5, 41, 24, 26, 51, 18, 24, 23, 44, 34, 30, 16, 12], 40)
private def zm45_16 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([50, 52, 51, 26, 51, 33, 43,
  27, 49, 51, 33, 26, 33, 13, 22, 12, 0, 44, 21, 2, 16, 37, 35, 23, 49, 52, 44, 12, 47, 42], [14,
  43, 20, 29, 20, 40, 15, 52, 51, 37, 51, 4, 35, 15, 12, 49, 6, 30, 2, 12, 2, 39, 24, 52, 49, 18,
  25, 38, 37], 25)
private def zm45_24 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([15, 21, 31, 38, 47, 27, 1,
  10, 41, 40, 51, 31, 41, 25, 13, 2, 32, 30, 15, 42, 17, 50], [25, 13, 50, 23, 3, 33, 30, 31, 24,
  20, 52, 16, 16, 0, 24, 43, 8, 12, 10, 35, 21], 16)
private def zm45_32 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([8, 41, 2, 30, 30, 43, 15, 38,
  35, 34, 4, 19, 12, 0], [5, 26, 27, 19, 19, 17, 15, 12, 22, 31, 7, 36, 37], 29)
private def zm45_40 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([44, 11, 51, 15, 21, 30], [43,
  17, 52, 21, 5], 1)
private def zm45_46 : List (ZMod 53) × List (ZMod 53) × ZMod 53 := ([], [], 36)
private theorem zm45_init : (zmodTruncList 53 45).reverse = zm45_0.1 := by decide
private theorem zm45_s8 : (resStepBy (zmodInv 53))^[8] zm45_0 = zm45_8 := by decide
private theorem zm45_s16 : (resStepBy (zmodInv 53))^[8] zm45_8 = zm45_16 := by decide
private theorem zm45_s24 : (resStepBy (zmodInv 53))^[8] zm45_16 = zm45_24 := by decide
private theorem zm45_s32 : (resStepBy (zmodInv 53))^[8] zm45_24 = zm45_32 := by decide
private theorem zm45_s40 : (resStepBy (zmodInv 53))^[8] zm45_32 = zm45_40 := by decide
private theorem zm45_s46 : (resStepBy (zmodInv 53))^[6] zm45_40 = zm45_46 := by decide
private theorem zm45_all : (resStepBy (zmodInv 53))^[46] zm45_0 = zm45_46 :=
  have h1 := resStepBy_chain (zmodInv 53) (by decide : 8 + 8 = 16) zm45_s8 zm45_s16
  have h2 := resStepBy_chain (zmodInv 53) (by decide : 16 + 8 = 24) h1 zm45_s24
  have h3 := resStepBy_chain (zmodInv 53) (by decide : 24 + 8 = 32) h2 zm45_s32
  have h4 := resStepBy_chain (zmodInv 53) (by decide : 32 + 8 = 40) h3 zm45_s40
  resStepBy_chain (zmodInv 53) (by decide : 40 + 6 = 46) h4 zm45_s46

/-- `(truncLogPoly 45).discr` is not a rational square (certified modulo `53`). -/
theorem not_isSquare_discr_truncLogPoly_45 : ¬ IsSquare (truncLogPoly 45).discr :=
  not_isSquare_discr_of_zmodTruncList (expected := 30) prime_53 (by decide) (by decide)
    (by decide)
    (by rw [listDiscrBy_zmodTruncList_eq prime_53 (by decide) (by decide) zm45_init _ zm45_all]
        decide)
    (by decide)

/-- For every prime `q ∉ {37, 229, 7129, 98481394090065580021}` with `(9 * q) % 4 = 1`,
`(truncLogPoly (9 * q)).discr` is not a rational square. -/
theorem not_isSquare_discr_nine_mul_prime {q : ℕ} (hq : q.Prime)
    (hqE : q ∉ ({37, 229, 7129, 98481394090065580021} : Finset ℕ)) (hmod : (9 * q) % 4 = 1) :
    ¬ IsSquare (truncLogPoly (9 * q)).discr := by
  rcases le_or_gt q 9 with hle | hlt
  · (interval_cases q <;> first
      | exact absurd hq (by decide)
      | omega
      | exact not_isSquare_discr_truncLogPoly_45)
  · have hqE' : q ∉ exceptionalPrimes 9 := by rwa [exceptionalPrimes_nine]
    have hcop : Nat.Coprime q 9 :=
      hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
    exact not_isSquare_discr_mul_prime (by decide : 1 ≤ 9) hq hlt hqE' hcop hmod

/-- `37 ∣ P 333` (following from `P (9 * 37) mod 37` and `37 ∣ (X 9).num`). -/
theorem dvd_P_333_37 : (37 : ℤ) ∣ P 333 := by
  have hfact : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have hcong := P_mul_prime_zmod_eq (m := 9) (q := 37) (by decide) prime_37 (by decide)
  have hXnum : ((X 9).num : ZMod 37) = 0 := by
    rw [X_nine_eq, show (37 * 229 * 367 * 98481394090065580021 : ℚ) /
        (2 ^ 24 * 3 ^ 16 * 5 ^ 8 * 7 ^ 8) =
        ((37 * 229 * 367 * 98481394090065580021 : ℤ) : ℚ) /
        ((2 ^ 24 * 3 ^ 16 * 5 ^ 8 * 7 ^ 8 : ℕ) : ℚ) by norm_num]
    have hnum_eq : (((37 * 229 * 367 * 98481394090065580021 : ℤ) : ℚ) /
        ((2 ^ 24 * 3 ^ 16 * 5 ^ 8 * 7 ^ 8 : ℕ) : ℚ)).num =
        37 * 229 * 367 * 98481394090065580021 := by norm_num
    rw [hnum_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 37 229) 367) _
  rw [hXnum, zero_mul, zero_pow (by decide), mul_zero, zero_mul] at hcong
  rw [show (333 : ℕ) = 9 * 37 by decide]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P (9 * 37)) 37).mp hcong

/-- `(truncLogPoly 333).discr` is not a rational square (witnessed modulo `127`). -/
theorem not_isSquare_discr_truncLogPoly_333 : ¬ IsSquare (truncLogPoly 333).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 333) (p := 127) (e := 1) (by decide)
    prime_127 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-! ### Part 4: Section 5 Item 3 (`n = 15, p = 4019`) -/

/-- `4019`-adic valuation of `P 15` is `2`. -/
theorem padicValInt_4019_P_fifteen : padicValInt 4019 (P 15) = 2 := by
  refine padicValInt_eq_of_pos_eq_pow_mul prime_4019
    (m := 11139598368976156327252959244996177062917638216194271779876889100168077)
    ?_ (by decide) (by decide)
  rw [P_fifteen_eq]; decide

/-- `4019`-adic valuation of `(truncLogPoly 15).discr` is `2`. -/
theorem padicValRat_4019_discr_fifteen :
    padicValRat 4019 (truncLogPoly 15).discr = 2 := by
  have hfact : Fact (Nat.Prime 4019) := ⟨prime_4019⟩
  have h15 : padicValNat 4019 15 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
  rw [padicValRat_discr_truncLogPoly prime_4019 (by decide : 1 ≤ 15),
    padicValNat_lcmUpto prime_4019, padicValInt_4019_P_fifteen, h15,
    show Nat.log 4019 15 = 0 by exact Nat.log_eq_zero_iff.mpr (Or.inl (by decide))]
  norm_num

/-- `4019`-adic valuation of `(truncLogPoly 15).discr` is even (with `15 < 4019`). -/
theorem even_padicValRat_4019_discr_fifteen :
    Even (padicValRat 4019 (truncLogPoly 15).discr) := by
  rw [padicValRat_4019_discr_fifteen]
  exact ⟨1, by ring⟩

/-! ### Part 5: Section 5 Item 4 (Odd Squares `1 < n ≤ 1000`) -/

/-- `(truncLogPoly 81).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_81 : ¬ IsSquare (truncLogPoly 81).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 81) (p := 37) (e := 1) (by decide) prime_37
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 121).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_121 : ¬ IsSquare (truncLogPoly 121).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 121) (p := 43) (e := 1) (by decide) prime_43
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 169).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_169 : ¬ IsSquare (truncLogPoly 169).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 169) (p := 61) (e := 1) (by decide) prime_61
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 225).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_225 : ¬ IsSquare (truncLogPoly 225).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 225) (p := 83) (e := 1) (by decide) prime_83
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 289).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_289 : ¬ IsSquare (truncLogPoly 289).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 289) (p := 101) (e := 1) (by decide)
    prime_101 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 361).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_361 : ¬ IsSquare (truncLogPoly 361).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 361) (p := 127) (e := 1) (by decide)
    prime_127 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 441).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_441 : ¬ IsSquare (truncLogPoly 441).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 441) (p := 167) (e := 1) (by decide)
    prime_167 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 529).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_529 : ¬ IsSquare (truncLogPoly 529).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 529) (p := 191) (e := 1) (by decide)
    prime_191 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 625).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_625 : ¬ IsSquare (truncLogPoly 625).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 625) (p := 211) (e := 1) (by decide)
    prime_211 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 729).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_729 : ¬ IsSquare (truncLogPoly 729).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 729) (p := 263) (e := 1) (by decide)
    prime_263 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 841).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_841 : ¬ IsSquare (truncLogPoly 841).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 841) (p := 349) (e := 1) (by decide)
    prime_349 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- `(truncLogPoly 961).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_961 : ¬ IsSquare (truncLogPoly 961).discr :=
  not_isSquare_discr_of_two_mul_prime_witness (n := 961) (p := 337) (e := 1) (by decide)
    prime_337 (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)

/-- **Section 5 Item 4 (repaired with `1 < n`)**: for every odd square `n` with `1 < n ≤ 1000`,
`(truncLogPoly n).discr` is not a rational square. -/
theorem not_isSquare_discr_of_odd_sq_le_thousand {n : ℕ} (hn1 : 1 < n) (hn1000 : n ≤ 1000)
    (hodd : Odd n) (hsq : IsSquare n) : ¬ IsSquare (truncLogPoly n).discr := by
  obtain ⟨k, rfl⟩ := hsq
  have hk_odd : Odd k := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    exact Nat.not_odd_iff_even.mpr (h.mul_left k) hodd
  obtain ⟨m, rfl⟩ := hk_odd
  have hm_lo : 1 ≤ m := by nlinarith
  have hm_hi : m ≤ 15 := by nlinarith
  interval_cases m
  · exact not_isSquare_discr_truncLogPoly_nine
  · exact not_isSquare_discr_truncLogPoly_25
  · exact not_isSquare_discr_truncLogPoly_49
  · exact not_isSquare_discr_truncLogPoly_81
  · exact not_isSquare_discr_truncLogPoly_121
  · exact not_isSquare_discr_truncLogPoly_169
  · exact not_isSquare_discr_truncLogPoly_225
  · exact not_isSquare_discr_truncLogPoly_289
  · exact not_isSquare_discr_truncLogPoly_361
  · exact not_isSquare_discr_truncLogPoly_441
  · exact not_isSquare_discr_truncLogPoly_529
  · exact not_isSquare_discr_truncLogPoly_625
  · exact not_isSquare_discr_truncLogPoly_729
  · exact not_isSquare_discr_truncLogPoly_841
  · exact not_isSquare_discr_truncLogPoly_961

end Papers.arxiv_2401_14138
