module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ChebyshevDyadic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Dyadic Prime-Interval Sums, Products, and Prime Number Theorem Asymptotics

This module develops the Section 3.1 half-open real prime intervals `primesInRealIoc` together
with the dyadic Mertens, Chebyshev, and Prime Number Theorem estimates used in `arXiv:2404.13559`
(`main.tex:332-352`), proved strictly under standard Lean axioms:

1. **Half-open real prime intervals (`primesInRealIoc`)**: finite sets of primes in
   `(⌊a⌋₊, ⌊b⌋₊]`, unconditional membership characterization `a < p ≤ b ∧ p.Prime`, bridges to
   canonical `Nat.primesInRealIcc` (`PaperLib.NumberTheory.Analytic.ChebyshevDyadic`),
   `Nat.primeCounting`, and `Chebyshev.theta`, and prime-product logarithm identity.
2. **Dyadic Mertens reciprocal sum and Euler product bounds**: explicit bound
   `∑_{z < p ≤ 2z} p⁻¹ ≤ 4` for `z > 1` and
   `∏_{z < p ≤ 2z} (1 + ω(p)⁻¹) ≤ exp(4 C)` when `ω(p) ≥ p / C`.
3. **Dyadic Prime Number Theorem asymptotics**:
   `#(primesInRealIoc z (2z)) / (z / log z) → 1` and
   `(∑_{z < p ≤ 2z} log p) / z → 1` proved from `TauCeti.primeIdealTheorem` and
   `Nat.tendsto_primeCounting_floor_div_div_log`.
4. **Dyadic convergent Euler-product tail bounds**: Chebyshev
   upper bound `#(primesInRealIoc z (2z)) ≤ 2 (log 4) z / log z` and uniform bound on
   `∏_{z < p ≤ 2z} (1 + C p^(-α)) - 1` for `z ≥ 2` and `α ≥ 1`.

## Main declarations

* `Papers.arxiv_2404_13559.primesInRealIoc`,
  `Papers.arxiv_2404_13559.mem_primesInRealIoc`,
  `Papers.arxiv_2404_13559.prime_of_mem_primesInRealIoc`,
  `Papers.arxiv_2404_13559.primesInRealIoc_subset_primesInRealIcc`,
  `Papers.arxiv_2404_13559.card_primesInRealIoc_eq_primeCounting_sub`,
  `Papers.arxiv_2404_13559.sum_log_primesInRealIoc_eq_theta_sub`,
  `Papers.arxiv_2404_13559.log_prod_primesInRealIoc_eq_sum_log`.
* `Papers.arxiv_2404_13559.card_primesInRealIoc_dyadic_le`,
  `Papers.arxiv_2404_13559.sum_inv_primesInRealIoc_dyadic_le`,
  `Papers.arxiv_2404_13559.prod_one_add_inv_le_exp_mul_sum_inv`,
  `Papers.arxiv_2404_13559.prod_one_add_inv_le_exp_of_dyadic`.
* `Papers.arxiv_2404_13559.tendsto_card_primesInRealIoc_dyadic`,
  `Papers.arxiv_2404_13559.tendsto_sum_log_primesInRealIoc_dyadic`.
* `Papers.arxiv_2404_13559.prod_one_add_mul_rpow_neg_le_exp`,
  `Papers.arxiv_2404_13559.prod_one_add_mul_rpow_neg_dyadic_le_exp`,
  `Papers.arxiv_2404_13559.prod_one_add_rpow_sub_one_le`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 3.1: `sum_inv_primesInRealIoc_dyadic_le`,
  `prod_one_add_inv_le_exp_mul_sum_inv`, `prod_one_add_inv_le_exp_of_dyadic`.
* Section 3.1:
  `tendsto_card_primesInRealIoc_dyadic`, `tendsto_sum_log_primesInRealIoc_dyadic`.
* Section 3.1: `card_primesInRealIoc_dyadic_le`,
  `prod_one_add_mul_rpow_neg_le_exp`, `prod_one_add_mul_rpow_neg_dyadic_le_exp`,
  `prod_one_add_rpow_sub_one_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped NumberField Topology

namespace Papers.arxiv_2404_13559

/-! ### 1. Half-Open Real Prime Intervals -/

section PrimeIntervals

/-- The finite set of prime numbers in the half-open real interval `(a, b]`, defined as the primes
in `Finset.Ioc ⌊a⌋₊ ⌊b⌋₊`. -/
noncomputable def primesInRealIoc (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

/-- Definitional equality for `primesInRealIoc`. -/
theorem primesInRealIoc_def (a b : ℝ) :
    primesInRealIoc a b = (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
  unfold primesInRealIoc; rfl

/-- Unconditional membership characterization for `primesInRealIoc`: a natural number `p`
belongs to `primesInRealIoc a b` if and only if `a < p`, `p ≤ b`, and `p` is prime. -/
@[simp, grind =]
theorem mem_primesInRealIoc {a b : ℝ} {p : ℕ} :
    p ∈ primesInRealIoc a b ↔ a < (p : ℝ) ∧ (p : ℝ) ≤ b ∧ p.Prime := by
  rw [primesInRealIoc_def, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨?_, (Nat.le_floor_iff' hp.ne_zero).mp h2, hp⟩
    rcases le_or_gt 0 a with ha | ha
    · exact (Nat.floor_lt ha).mp h1
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      linarith
  · rintro ⟨h1, h2, hp⟩
    refine ⟨⟨?_, (Nat.le_floor_iff' hp.ne_zero).mpr h2⟩, hp⟩
    rcases le_or_gt 0 a with ha | ha
    · exact (Nat.floor_lt ha).mpr h1
    · rw [Nat.floor_of_nonpos ha.le]
      exact hp.pos

/-- Every element of `primesInRealIoc a b` is prime. -/
theorem prime_of_mem_primesInRealIoc {a b : ℝ} {p : ℕ} (hp : p ∈ primesInRealIoc a b) :
    p.Prime :=
  (mem_primesInRealIoc.mp hp).2.2

/-- Every element of `primesInRealIoc a b` is at least `2`. -/
theorem two_le_of_mem_primesInRealIoc {a b : ℝ} {p : ℕ} (hp : p ∈ primesInRealIoc a b) :
    2 ≤ p :=
  (prime_of_mem_primesInRealIoc hp).two_le

/-- When `b ≤ a`, the half-open prime interval `primesInRealIoc a b` is empty. -/
@[simp, grind =]
theorem primesInRealIoc_eq_empty_of_le {a b : ℝ} (h : b ≤ a) :
    primesInRealIoc a b = ∅ := by
  ext p
  simp only [mem_primesInRealIoc, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2 _
  linarith

/-- Interval monotonicity for `primesInRealIoc`. -/
theorem primesInRealIoc_subset_primesInRealIoc {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    primesInRealIoc a₁ b₁ ⊆ primesInRealIoc a₂ b₂ := by
  intro p hp
  obtain ⟨h1, h2, hpr⟩ := mem_primesInRealIoc.mp hp
  exact mem_primesInRealIoc.mpr ⟨lt_of_le_of_lt ha h1, h2.trans hb, hpr⟩

/-- Bridge to canonical `Nat.primesInRealIcc` (`PaperLib.NumberTheory.Analytic.ChebyshevDyadic`):
every prime in `(a, b]` lies in `[a, b]`. -/
theorem primesInRealIoc_subset_primesInRealIcc (a b : ℝ) :
    primesInRealIoc a b ⊆ Nat.primesInRealIcc a b := by
  intro p hp
  obtain ⟨h1, h2, hpr⟩ := mem_primesInRealIoc.mp hp
  exact Nat.mem_primesInRealIcc.mpr ⟨h1.le, h2, hpr⟩

/-- For `a ≤ b`, the cardinality of `primesInRealIoc a b` equals
`Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting ⌊a⌋₊`. -/
theorem card_primesInRealIoc_eq_primeCounting_sub {a b : ℝ} (hab : a ≤ b) :
    (primesInRealIoc a b).card = Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting ⌊a⌋₊ := by
  rw [primesInRealIoc_def]
  exact Nat.card_primes_Ioc_eq_primeCounting_sub (Nat.floor_le_floor hab)

/-- Real-cast cardinality identity for `primesInRealIoc a b` when `a ≤ b`. -/
theorem cast_card_primesInRealIoc_eq_primeCounting_sub {a b : ℝ} (hab : a ≤ b) :
    ((primesInRealIoc a b).card : ℝ) =
      (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) := by
  have hle : Nat.primeCounting ⌊a⌋₊ ≤ Nat.primeCounting ⌊b⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_le_floor hab)
  rw [card_primesInRealIoc_eq_primeCounting_sub hab, Nat.cast_sub hle]

/-- For `a ≤ b`, the sum of `Real.log p` over `primesInRealIoc a b` equals
`Chebyshev.theta b - Chebyshev.theta a`. -/
theorem sum_log_primesInRealIoc_eq_theta_sub {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ primesInRealIoc a b, Real.log (p : ℝ) = Chebyshev.theta b - Chebyshev.theta a := by
  have h := Nat.sum_log_primes_Ioc_floor_eq_theta_sub a (sub_nonneg.mpr hab)
  simpa only [primesInRealIoc_def, add_sub_cancel] using h

/-- The logarithm of the product of primes in `primesInRealIoc a b` equals the sum of their
logarithms. -/
theorem log_prod_primesInRealIoc_eq_sum_log (a b : ℝ) :
    Real.log ((∏ p ∈ primesInRealIoc a b, p : ℕ) : ℝ) =
      ∑ p ∈ primesInRealIoc a b, Real.log (p : ℝ) :=
  Nat.log_prod_primes_Ioc_eq_sum_log ⌊a⌋₊ ⌊b⌋₊

/-- Concrete prime-interval witness: the only prime in `(2, 4]` is `3`. -/
theorem primesInRealIoc_two_four : primesInRealIoc 2 4 = {3} := by
  ext p
  simp only [mem_primesInRealIoc, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, hp⟩
    have h1' : 2 < p := by exact_mod_cast h1
    have h2' : p ≤ 4 := by exact_mod_cast h2
    have : p = 3 ∨ p = 4 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact absurd hp (by norm_num)
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- Concrete prime-interval witness: the only prime in `(3, 6]` is `5`. -/
theorem primesInRealIoc_three_six : primesInRealIoc 3 6 = {5} := by
  ext p
  simp only [mem_primesInRealIoc, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, hp⟩
    have h1' : 3 < p := by exact_mod_cast h1
    have h2' : p ≤ 6 := by exact_mod_cast h2
    have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd hp (by norm_num)
    · rfl
    · exact absurd hp (by norm_num)
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by norm_num⟩

end PrimeIntervals

/-! ### 2. Elementary Dyadic Chebyshev and Mertens Bounds -/

section DyadicMertens

private lemma sum_log_primesInRealIoc_le_log4_mul {a b : ℝ} (hb : 0 ≤ b) :
    ∑ p ∈ primesInRealIoc a b, Real.log (p : ℝ) ≤ Real.log 4 * b := by
  have hsub : primesInRealIoc a b ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨_, hpb, hpr⟩ := mem_primesInRealIoc.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hpb, hpr⟩
  calc ∑ p ∈ primesInRealIoc a b, Real.log (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE ⌊b⌋₊, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
    _ = Chebyshev.theta b := (Chebyshev.theta_eq_sum_primesLE b).symm
    _ ≤ Real.log 4 * b := Chebyshev.theta_le_log4_mul_x hb

/-- Elementary dyadic Chebyshev prime-counting upper bound: for every real `z > 1`,
`#(primesInRealIoc z (2 * z)) ≤ 2 * Real.log 4 * z / Real.log z`. -/
theorem card_primesInRealIoc_dyadic_le {z : ℝ} (hz : 1 < z) :
    ((primesInRealIoc z (2 * z)).card : ℝ) ≤ 2 * Real.log 4 * z / Real.log z := by
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz
  have hz_pos : 0 < z := zero_lt_one.trans hz
  rw [le_div_iff₀ hlogz_pos]
  calc ((primesInRealIoc z (2 * z)).card : ℝ) * Real.log z
      = ∑ _ ∈ primesInRealIoc z (2 * z), Real.log z := by simp
    _ ≤ ∑ p ∈ primesInRealIoc z (2 * z), Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        exact Real.log_le_log hz_pos (mem_primesInRealIoc.mp hp).1.le
    _ ≤ Real.log 4 * (2 * z) := sum_log_primesInRealIoc_le_log4_mul (by linarith)
    _ = 2 * Real.log 4 * z := by ring

/-- Explicit dyadic Mertens reciprocal-sum upper bound: for every `z > 1`,
`∑ p ∈ primesInRealIoc z (2 * z), (p : ℝ)⁻¹ ≤ 4`. -/
theorem sum_inv_primesInRealIoc_dyadic_le {z : ℝ} (hz : 1 < z) :
    ∑ p ∈ primesInRealIoc z (2 * z), (p : ℝ)⁻¹ ≤ 4 := by
  rcases lt_or_ge z 2 with hz2 | hz2
  · have hsub : primesInRealIoc z (2 * z) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      obtain ⟨_, hp_le, hpr⟩ := mem_primesInRealIoc.mp hp
      have hp_lt4 : p < 4 := by exact_mod_cast (show (p : ℝ) < (4 : ℕ) by push_cast; linarith)
      have hp2 : 2 ≤ p := hpr.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc ∑ p ∈ primesInRealIoc z (2 * z), (p : ℝ)⁻¹
        ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (p : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by positivity
      _ ≤ 4 := by norm_num
  · have hz_pos : 0 < z := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ Real.log z := Real.log_le_log two_pos hz2
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlog2_pos hlog2_le
    have hdenom_pos : 0 < z * Real.log z := mul_pos hz_pos hlogz_pos
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    calc ∑ p ∈ primesInRealIoc z (2 * z), (p : ℝ)⁻¹
        ≤ ∑ p ∈ primesInRealIoc z (2 * z), Real.log (p : ℝ) / (z * Real.log z) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hzp : z < (p : ℝ) := (mem_primesInRealIoc.mp hp).1
          have hp_pos : (0 : ℝ) < (p : ℝ) := hz_pos.trans hzp
          have hlog_le : Real.log z ≤ Real.log (p : ℝ) := Real.log_le_log hz_pos hzp.le
          rw [inv_eq_one_div, div_le_div_iff₀ hp_pos hdenom_pos, one_mul,
            mul_comm (Real.log (p : ℝ))]
          exact mul_le_mul hzp.le hlog_le hlogz_pos.le hp_pos.le
      _ = (∑ p ∈ primesInRealIoc z (2 * z), Real.log (p : ℝ)) / (z * Real.log z) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (Real.log 4 * (2 * z)) / (z * Real.log z) :=
          div_le_div_of_nonneg_right (sum_log_primesInRealIoc_le_log4_mul (by linarith))
            hdenom_pos.le
      _ = 4 * Real.log 2 / Real.log z := by
          rw [hlog4]
          field_simp [hz_pos.ne', hlogz_pos.ne']
          ring
      _ ≤ 4 * Real.log 2 / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog2_le
      _ = 4 := by field_simp [hlog2_pos.ne']

/-- General Euler-product exponential upper bound over any prime interval `primesInRealIoc a b`:
if `C > 0` and `p / C ≤ ω p` for every prime `p ∈ primesInRealIoc a b`, then
`∏ p ∈ primesInRealIoc a b, (1 + (ω p)⁻¹) ≤ Real.exp (C * ∑ p ∈ primesInRealIoc a b, (p : ℝ)⁻¹)`.
-/
theorem prod_one_add_inv_le_exp_mul_sum_inv {C a b : ℝ} {ω : ℕ → ℝ} (hC : 0 < C)
    (hω : ∀ p ∈ primesInRealIoc a b, (p : ℝ) / C ≤ ω p) :
    ∏ p ∈ primesInRealIoc a b, (1 + (ω p)⁻¹) ≤
      Real.exp (C * ∑ p ∈ primesInRealIoc a b, (p : ℝ)⁻¹) := by
  calc ∏ p ∈ primesInRealIoc a b, (1 + (ω p)⁻¹)
      ≤ ∏ p ∈ primesInRealIoc a b, Real.exp (C * (p : ℝ)⁻¹) := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (prime_of_mem_primesInRealIoc hp).pos
          have hω_pos : 0 < ω p := lt_of_lt_of_le (_root_.div_pos hp_pos hC) (hω p hp)
          positivity
        · have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (prime_of_mem_primesInRealIoc hp).pos
          have hdiv_pos : 0 < (p : ℝ) / C := _root_.div_pos hp_pos hC
          have hinv : (ω p)⁻¹ ≤ C * (p : ℝ)⁻¹ := by
            calc (ω p)⁻¹ ≤ ((p : ℝ) / C)⁻¹ := inv_anti₀ hdiv_pos (hω p hp)
              _ = C * (p : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
          calc 1 + (ω p)⁻¹ = (ω p)⁻¹ + 1 := add_comm _ _
            _ ≤ Real.exp (ω p)⁻¹ := Real.add_one_le_exp _
            _ ≤ Real.exp (C * (p : ℝ)⁻¹) := Real.exp_le_exp.mpr hinv
    _ = Real.exp (∑ p ∈ primesInRealIoc a b, C * (p : ℝ)⁻¹) := (Real.exp_sum _ _).symm
    _ = Real.exp (C * ∑ p ∈ primesInRealIoc a b, (p : ℝ)⁻¹) := by rw [← Finset.mul_sum]

/-- Uniform dyadic Mertens Euler-product bound: if `C > 0`, `z > 1`, and
`p / C ≤ ω p` for every prime `p ∈ primesInRealIoc z (2 * z)`, then
`∏ p ∈ primesInRealIoc z (2 * z), (1 + (ω p)⁻¹) ≤ Real.exp (4 * C)`. -/
theorem prod_one_add_inv_le_exp_of_dyadic {C z : ℝ} {ω : ℕ → ℝ} (hC : 0 < C) (hz : 1 < z)
    (hω : ∀ p ∈ primesInRealIoc z (2 * z), (p : ℝ) / C ≤ ω p) :
    ∏ p ∈ primesInRealIoc z (2 * z), (1 + (ω p)⁻¹) ≤ Real.exp (4 * C) := by
  calc ∏ p ∈ primesInRealIoc z (2 * z), (1 + (ω p)⁻¹)
      ≤ Real.exp (C * ∑ p ∈ primesInRealIoc z (2 * z), (p : ℝ)⁻¹) :=
        prod_one_add_inv_le_exp_mul_sum_inv hC hω
    _ ≤ Real.exp (4 * C) := by
        refine Real.exp_le_exp.mpr ?_
        have hsum := sum_inv_primesInRealIoc_dyadic_le hz
        nlinarith

end DyadicMertens

/-! ### 3. Dyadic Prime Number Theorem Asymptotics -/

section DyadicPNT

private lemma tendsto_log_div_log_two_mul_self :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (2 * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log 2 * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log 2 * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log 2)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul two_ne_zero hx0.ne']
  field_simp [hlogx]

/-- Dyadic prime-counting asymptotic from the Prime Number Theorem:
`#(primesInRealIoc z (2 * z)) / (z / Real.log z) → 1` as `z → ∞`. -/
theorem tendsto_card_primesInRealIoc_dyadic :
    Tendsto (fun z : ℝ ↦ ((primesInRealIoc z (2 * z)).card : ℝ) / (z / Real.log z))
      atTop (𝓝 1) := by
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNT2 :
      Tendsto (fun z : ℝ ↦ (Nat.primeCounting ⌊2 * z⌋₊ : ℝ) / ((2 * z) / Real.log (2 * z)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 :
      Tendsto (fun z : ℝ ↦ (Nat.primeCounting ⌊2 * z⌋₊ : ℝ) / (z / Real.log z)) atTop (𝓝 2) := by
    have hprod := (hPNT2.mul tendsto_log_div_log_two_mul_self).const_mul (2 : ℝ)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
    have hz0 : z ≠ 0 := by linarith
    have hlogz : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog2z : Real.log (2 * z) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hz0, hlogz, hlog2z]
  have hdiff : Tendsto
      (fun z : ℝ ↦ ((Nat.primeCounting ⌊2 * z⌋₊ : ℝ) - (Nat.primeCounting ⌊z⌋₊ : ℝ)) /
        (z / Real.log z)) atTop (𝓝 1) := by
    have hsub := h2.sub hPNT
    norm_num at hsub
    exact hsub.congr fun z ↦ (sub_div _ _ _).symm
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  rw [cast_card_primesInRealIoc_eq_primeCounting_sub (by linarith)]

private lemma image_natGenerator_primesLE_rat (u : ℝ) :
    (TauCeti.primesLE ℚ u).image Rat.HeightOneSpectrum.natGenerator = Nat.primesLE ⌊u⌋₊ := by
  ext p
  simp only [mem_image, TauCeti.mem_normLE, Nat.mem_primesLE]
  refine ⟨fun ⟨v, hv, hgen⟩ ↦ ?_, fun ⟨hp_le, hp⟩ ↦ ?_⟩
  · subst hgen
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    exact ⟨Nat.le_floor hv, Rat.HeightOneSpectrum.prime_natGenerator v⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hu0 : 0 ≤ u := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hp_le
      omega
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    exact ⟨v, hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hu0),
      Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ hv⟩

private lemma primeTheta_rat_univ_eq_theta (u : ℝ) :
    TauCeti.primeTheta ℚ Set.univ u = Chebyshev.theta u := by
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) :=
    fun v w h ↦ IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  rw [TauCeti.primeTheta_apply, Set.indicator_univ, Chebyshev.theta_eq_sum_primesLE,
    ← image_natGenerator_primesLE_rat u, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]

private lemma tendsto_theta_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have heq : TauCeti.primeTheta ℚ Set.univ = Chebyshev.theta :=
    funext primeTheta_rat_univ_eq_theta
  have hne : ∀ᶠ x : ℝ in atTop, x ≠ 0 :=
    (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by linarith
  have hequiv := (TauCeti.primeIdealTheorem ℚ).2.1
  rw [heq, Asymptotics.isEquivalent_iff_tendsto_one hne] at hequiv
  exact hequiv

/-- Dyadic Chebyshev prime-logarithm asymptotic:
`(∑ p ∈ primesInRealIoc z (2 * z), Real.log p) / z → 1` as `z → ∞`. -/
theorem tendsto_sum_log_primesInRealIoc_dyadic :
    Tendsto (fun z : ℝ ↦ (∑ p ∈ primesInRealIoc z (2 * z), Real.log (p : ℝ)) / z)
      atTop (𝓝 1) := by
  have h1 := tendsto_theta_div_self_atTop
  have h2 : Tendsto (fun z : ℝ ↦ Chebyshev.theta (2 * z) / z) atTop (𝓝 2) := by
    have hcomp := (h1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2
    simp only [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    dsimp only [Function.comp_apply, id_eq]
    have hz0 : z ≠ 0 := by linarith
    field_simp [hz0]
  have hdiff : Tendsto (fun z : ℝ ↦ (Chebyshev.theta (2 * z) - Chebyshev.theta z) / z)
      atTop (𝓝 1) := by
    have hsub := h2.sub h1
    norm_num at hsub
    exact hsub.congr fun z ↦ (sub_div _ _ _).symm
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  rw [sum_log_primesInRealIoc_eq_theta_sub (by linarith)]

end DyadicPNT

/-! ### 4. Dyadic Convergent Euler-Product Tail Bounds -/

section ConvergentProduct

private lemma exp_sub_one_le_exp_mul {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    Real.exp u - 1 ≤ Real.exp M * u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  · have hcont : ContinuousOn Real.exp (Set.Icc 0 u) := Real.continuous_exp.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 0 u, HasDerivAt Real.exp (Real.exp x) x :=
      fun x _ ↦ Real.hasDerivAt_exp x
    obtain ⟨c, ⟨_, hcu⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hu_pos hcont hderiv
    rw [Real.exp_zero, sub_zero] at hc_eq
    have hle : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (hcu.le.trans huM)
    have heq : Real.exp u - 1 = Real.exp c * u := by
      have := (eq_div_iff hu_pos.ne').mp hc_eq
      linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle hu_pos.le

/-- Elementary exponential upper bound on `∏ p ∈ primesInRealIoc z b, (1 + C * p ^ (-α))` for
`C ≥ 0`, `z > 0`, and `α ≥ 0`. -/
theorem prod_one_add_mul_rpow_neg_le_exp {C z b α : ℝ}
    (hC : 0 ≤ C) (hz : 0 < z) (hα : 0 ≤ α) :
    ∏ p ∈ primesInRealIoc z b, (1 + C * (p : ℝ) ^ (-α)) ≤
      Real.exp (C * ((primesInRealIoc z b).card : ℝ) * z ^ (-α)) := by
  calc ∏ p ∈ primesInRealIoc z b, (1 + C * (p : ℝ) ^ (-α))
      ≤ ∏ _ ∈ primesInRealIoc z b, Real.exp (C * z ^ (-α)) := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          have hpow_nonneg : 0 ≤ (p : ℝ) ^ (-α) := Real.rpow_nonneg hp_nonneg _
          positivity
        · have hzp : z < (p : ℝ) := (mem_primesInRealIoc.mp hp).1
          have hpow : (p : ℝ) ^ (-α) ≤ z ^ (-α) := by
            rw [Real.rpow_neg (hz.trans hzp).le, Real.rpow_neg hz.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hz α) (Real.rpow_le_rpow hz.le hzp.le hα)
          calc 1 + C * (p : ℝ) ^ (-α) = C * (p : ℝ) ^ (-α) + 1 := add_comm _ _
            _ ≤ Real.exp (C * (p : ℝ) ^ (-α)) := Real.add_one_le_exp _
            _ ≤ Real.exp (C * z ^ (-α)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hC)
    _ = Real.exp (∑ _ ∈ primesInRealIoc z b, C * z ^ (-α)) := (Real.exp_sum _ _).symm
    _ = Real.exp (C * ((primesInRealIoc z b).card : ℝ) * z ^ (-α)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        ring

/-- Dyadic exponential bound for convergent prime products: for `C ≥ 0`, `z > 1`, and `α ≥ 0`,
`∏ p ∈ primesInRealIoc z (2 * z), (1 + C * p ^ (-α))` is at most
`exp (C * (2 * log 4) * (z / (z ^ α * log z)))`. -/
theorem prod_one_add_mul_rpow_neg_dyadic_le_exp {C z α : ℝ}
    (hC : 0 ≤ C) (hz : 1 < z) (hα : 0 ≤ α) :
    ∏ p ∈ primesInRealIoc z (2 * z), (1 + C * (p : ℝ) ^ (-α)) ≤
      Real.exp (C * (2 * Real.log 4) * (z / (z ^ α * Real.log z))) := by
  have hz_pos : 0 < z := zero_lt_one.trans hz
  calc ∏ p ∈ primesInRealIoc z (2 * z), (1 + C * (p : ℝ) ^ (-α))
      ≤ Real.exp (C * ((primesInRealIoc z (2 * z)).card : ℝ) * z ^ (-α)) :=
        prod_one_add_mul_rpow_neg_le_exp hC hz_pos hα
    _ ≤ Real.exp (C * (2 * Real.log 4) * (z / (z ^ α * Real.log z))) := by
        refine Real.exp_le_exp.mpr ?_
        have hcard := card_primesInRealIoc_dyadic_le hz
        have hpow_nonneg : 0 ≤ z ^ (-α) := Real.rpow_nonneg hz_pos.le _
        have hmul : C * ((primesInRealIoc z (2 * z)).card : ℝ) * z ^ (-α) ≤
            C * (2 * Real.log 4 * z / Real.log z) * z ^ (-α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC) hpow_nonneg
        calc C * ((primesInRealIoc z (2 * z)).card : ℝ) * z ^ (-α)
            ≤ C * (2 * Real.log 4 * z / Real.log z) * z ^ (-α) := hmul
          _ = C * (2 * Real.log 4 * z / Real.log z) * (z ^ α)⁻¹ := by rw [Real.rpow_neg hz_pos.le]
          _ = C * (2 * Real.log 4) * (z / (z ^ α * Real.log z)) := by ring

/-- Uniform dyadic convergent Euler-product tail bound:
for every `C ≥ 0`, `z ≥ 2`, and `α ≥ 1`,
`∏ p ∈ primesInRealIoc z (2 * z), (1 + C * p ^ (-α)) - 1` is at most
`exp (4 * C) * (C * (2 * log 4)) * (z / (z ^ α * log z))`. -/
theorem prod_one_add_rpow_sub_one_le {C z α : ℝ}
    (hC : 0 ≤ C) (hz : 2 ≤ z) (hα : 1 ≤ α) :
    ∏ p ∈ primesInRealIoc z (2 * z), (1 + C * (p : ℝ) ^ (-α)) - 1 ≤
      Real.exp (4 * C) * (C * (2 * Real.log 4)) * (z / (z ^ α * Real.log z)) := by
  have hz1 : 1 < z := by linarith
  have hz_pos : 0 < z := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log z := Real.log_le_log two_pos hz
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlog2_pos hlog2_le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hz_le_pow : z ≤ z ^ α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1.le hα
  have hpow_pos : 0 < z ^ α := Real.rpow_pos_of_pos hz_pos α
  set u : ℝ := C * (2 * Real.log 4) * (z / (z ^ α * Real.log z))
  have hu_nonneg : 0 ≤ u := by
    dsimp only [u]
    rw [hlog4]
    positivity
  have hu_le : u ≤ 4 * C := by
    have hz_div_le : z / z ^ α ≤ 1 := (div_le_one hpow_pos).mpr hz_le_pow
    have hlog_div_le : 2 * Real.log 4 / Real.log z ≤ 4 := by
      rw [hlog4]
      calc 2 * (2 * Real.log 2) / Real.log z
          = 4 * Real.log 2 / Real.log z := by ring
        _ ≤ 4 * Real.log 2 / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog2_le
        _ = 4 := by field_simp [hlog2_pos.ne']
    have hu_eq : u = C * ((2 * Real.log 4 / Real.log z) * (z / z ^ α)) := by
      dsimp only [u]
      ring
    rw [hu_eq]
    have hprod_le : (2 * Real.log 4 / Real.log z) * (z / z ^ α) ≤ 4 := by
      calc (2 * Real.log 4 / Real.log z) * (z / z ^ α)
          ≤ 4 * 1 := mul_le_mul hlog_div_le hz_div_le (by positivity) (by norm_num)
        _ = 4 := mul_one 4
    calc C * ((2 * Real.log 4 / Real.log z) * (z / z ^ α))
        ≤ C * 4 := mul_le_mul_of_nonneg_left hprod_le hC
      _ = 4 * C := mul_comm C 4
  calc ∏ p ∈ primesInRealIoc z (2 * z), (1 + C * (p : ℝ) ^ (-α)) - 1
      ≤ Real.exp u - 1 :=
        sub_le_sub_right (prod_one_add_mul_rpow_neg_dyadic_le_exp hC hz1 (by linarith)) 1
    _ ≤ Real.exp (4 * C) * u := exp_sub_one_le_exp_mul hu_nonneg hu_le
    _ = Real.exp (4 * C) * (C * (2 * Real.log 4)) * (z / (z ^ α * Real.log z)) := by
        dsimp only [u]
        ring

end ConvergentProduct

end Papers.arxiv_2404_13559
