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

public import Papers.arxiv_2404_13559.DyadicPrimes
public import Papers.arxiv_2404_13559.FourierHolderBounds
public import Papers.arxiv_2404_13559.UniformPrelims

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Section 4.3 Uniform-Measure Parameter Verification and Analytic Tail Bounds

This module formalizes the Section 4.3 deduction (`main.tex:648-679`) of Lior Bary-Soroker and
Noam Goldgraber, *Full Galois groups of polynomials with slowly growing coefficients*
(`arXiv:2404.13559`), verifying all three hypotheses `(2.1.1)`–`(2.1.3)` and bounding both analytic
terms of `\label{eq:bounddisc}` uniformly in `n > 8` under standard Lean axioms:

1. **Logarithmic-scale dyadic prime asymptotics**:
   for `0 < δ < 1` and `z = ((1 - δ) / 2) * log L`, proves `P^2 ≤ L`, `P(P - 1) ≤ L`, and the
   lower bound `#(primesInRealIoc z (2z)) ≥ (1/2 - δ) log L / log log L` for all sufficiently
   large `L` (`eventually_prod_primesInRealIoc_sq_le`,
   `eventually_prod_primesInRealIoc_mul_pred_le`, `eventually_card_primesInRealIoc_ge`), together
   with `prod_one_add_half_rpow_sub_one_le`.
2. **Section 4.3 prime set `uniformPrimeSet` and weight `uniformWeight`**:
   `P = primesInRealIoc (((1 - δ) / 2) * log L) ((1 - δ) * log L)` as a `Finset Nat.Primes`,
   and `ω(p) = (p - 4) / 4 = h(p)^2 / p - 1` with `h(p) = p / 2`.
3. **Hypothesis verification `(2.1.1)`–`(2.1.3)`**:
   - `section43_cond1_eventually`: `min P ≥ C` and `p > 20`, `ω(p) ≥ p / 5 > 0`.
   - `section43_cond2_eventually`: `L¹` Fourier norm `≤ 2^n` via
     `sum_norm_multiMonicFourier_le_of_isUniformIntIoc`.
   - `section43_cond3_eventually`: congruence hypothesis `ℙ(ζ_k ≡ u [ZMOD d]) ≤ ∏_{p ∣ d} (p/2)⁻¹`
     (treating `d = 1` separately and `1 < d` via `1/d + 1/L ≤ 2/d ≤ 2^r / d`) and alternating
     square-divisor bound via `abs_nonSqFreeAlternatingSum_le_of_modEq_bound`.
4. **Uniform analytic tail bounds (`\label{eq:bounddisc}`, `main.tex:669-679`)**:
   - `section43_term2_bound_eventually`:
     `2^{-#P} ∏_{p ∈ P} (1 + ω(p)⁻¹) ≤ exp(20) · 2^{-(1/2 - δ) log L / log log L}`.
   - `section43_term1_bound_eventually`: uniformly over all `n > 8`,
     `∏_{p ∈ P} (1 + 2⁻¹ p^{-(1/4 - ε) n}) - 1 ≤`
     `(2 exp(2) log 4) · (log L / log log L) · (2 / ((1 - δ) log L))^((1/4 - ε) n)`.
   - `section43_eq_bounddisc_rhs_eventually`: combined uniform bound on the RHS of
     `\label{eq:bounddisc}`.

## Main declarations

* `Papers.arxiv_2404_13559.eventually_prod_primesInRealIoc_sq_le`,
  `Papers.arxiv_2404_13559.eventually_prod_primesInRealIoc_mul_pred_le`,
  `Papers.arxiv_2404_13559.eventually_card_primesInRealIoc_ge_sub`,
  `Papers.arxiv_2404_13559.eventually_card_primesInRealIoc_ge`,
  `Papers.arxiv_2404_13559.prod_one_add_half_rpow_sub_one_le`.
* `Papers.arxiv_2404_13559.uniformPrimeSet`, `Papers.arxiv_2404_13559.prod_uniformPrimeSet`,
  `Papers.arxiv_2404_13559.prod_uniformPrimeSet_apply`,
  `Papers.arxiv_2404_13559.uniformWeight`.
* `Papers.arxiv_2404_13559.section43_cond1_eventually`,
  `Papers.arxiv_2404_13559.section43_cond2_eventually`,
  `Papers.arxiv_2404_13559.section43_cond3_eventually`,
  `Papers.arxiv_2404_13559.section43_term2_bound_eventually`,
  `Papers.arxiv_2404_13559.section43_term1_bound_eventually`,
  `Papers.arxiv_2404_13559.section43_eq_bounddisc_rhs_eventually`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 4.3 (`main.tex:648-679`): `uniformPrimeSet`, `uniformWeight`,
  `section43_cond1_eventually`, `section43_cond2_eventually`, `section43_cond3_eventually`,
  `section43_term2_bound_eventually`, `section43_term1_bound_eventually`,
  `section43_eq_bounddisc_rhs_eventually`.

## Formalization Notes

None. (In `section43_cond3_eventually`, the `d = 1` case of
`ℙ(ζ_k ≡ u [ZMOD d]) ≤ ∏_{p ∣ d} (p/2)⁻¹` holds directly from `μ.real ≤ 1 = ∏ ∅` rather than
`1/1 + 1/L ≤ 1`.)
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Polynomial
open scoped Topology

namespace Papers.arxiv_2404_13559

/-! ### 1. Logarithmic-Scale Dyadic Prime Corollaries -/

section LogarithmicScale

/-- Logarithmic-scale dyadic prime-product square bound: for any `δ ∈ (0, 1)`, eventually as
`L → ∞` with `z = ((1 - δ) / 2) * Real.log L`, the product `P` of primes in `(z, 2 * z]`
satisfies `P ^ 2 ≤ L`. -/
theorem eventually_prod_primesInRealIoc_sq_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℝ in atTop,
      let z := (1 - δ) / 2 * Real.log L
      let P : ℕ := ∏ p ∈ primesInRealIoc z (2 * z), p
      (P : ℝ) ^ 2 ≤ L := by
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have h1m_pos : 0 < 1 - δ := by linarith
  have hlt : (1 : ℝ) < 1 / (1 - δ) := (one_lt_div h1m_pos).mpr (by linarith)
  have hz_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) / 2 * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc_pos
  have hlim := tendsto_sum_log_primesInRealIoc_dyadic.comp hz_atTop
  have hev_ratio : ∀ᶠ L : ℝ in atTop,
      (∑ p ∈ primesInRealIoc ((1 - δ) / 2 * Real.log L) (2 * ((1 - δ) / 2 * Real.log L)),
        Real.log (p : ℝ)) / ((1 - δ) / 2 * Real.log L) < 1 / (1 - δ) :=
    hlim.eventually (gt_mem_nhds hlt)
  filter_upwards [hev_ratio, eventually_gt_atTop (1 : ℝ)] with L hratio hL1
  dsimp only
  set z : ℝ := (1 - δ) / 2 * Real.log L
  set P : ℕ := ∏ p ∈ primesInRealIoc z (2 * z), p
  have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hz_pos : 0 < z := mul_pos hc_pos (Real.log_pos hL1)
  have hP_pos : (0 : ℝ) < (P : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (prime_of_mem_primesInRealIoc hp).pos)
  have hsum_le : ∑ p ∈ primesInRealIoc z (2 * z), Real.log (p : ℝ) ≤ (1 / 2) * Real.log L := by
    have hmul := ((div_lt_iff₀ hz_pos).mp hratio).le
    have heq : 1 / (1 - δ) * z = (1 / 2) * Real.log L := by
      dsimp only [z]
      field_simp [h1m_pos.ne']
    linarith
  have hlog_sq : Real.log ((P : ℝ) ^ 2) ≤ Real.log L := by
    rw [Real.log_pow, Nat.cast_ofNat, log_prod_primesInRealIoc_eq_sum_log]
    linarith
  exact (Real.log_le_log_iff (sq_pos_of_pos hP_pos) hL_pos).mp hlog_sq

/-- Logarithmic-scale dyadic prime-product corollary: for any `δ ∈ (0, 1)`, eventually as `L → ∞`
with `z = ((1 - δ) / 2) * Real.log L`, the product `P` of primes in `(z, 2 * z]` satisfies
`P * (P - 1) ≤ L` and `P ≤ L`. -/
theorem eventually_prod_primesInRealIoc_mul_pred_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℝ in atTop,
      let z := (1 - δ) / 2 * Real.log L
      let P : ℕ := ∏ p ∈ primesInRealIoc z (2 * z), p
      (P : ℝ) * ((P : ℝ) - 1) ≤ L ∧ (P : ℝ) ≤ L := by
  filter_upwards [eventually_prod_primesInRealIoc_sq_le hδ0 hδ1] with L hsq
  dsimp only at hsq ⊢
  set z : ℝ := (1 - δ) / 2 * Real.log L
  set P : ℕ := ∏ p ∈ primesInRealIoc z (2 * z), p
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) :=
    Nat.one_le_cast.mpr (Finset.prod_pos fun p hp ↦ (prime_of_mem_primesInRealIoc hp).pos)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Logarithmic-scale dyadic prime-count lower bound: for any `δ ∈ (0, 1)` and `η > 0`,
eventually as `L → ∞` with `z = ((1 - δ) / 2) * Real.log L`,
`((1 - δ) / 2 - η) * (Real.log L / Real.log (Real.log L)) ≤ #(primesInRealIoc z (2 * z))`. -/
theorem eventually_card_primesInRealIoc_ge_sub {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop,
      let z := (1 - δ) / 2 * Real.log L
      ((1 - δ) / 2 - η) * (Real.log L / Real.log (Real.log L)) ≤
        ((primesInRealIoc z (2 * z)).card : ℝ) := by
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have hratio_lt : ((1 - δ) / 2 - η) / ((1 - δ) / 2) < 1 :=
    (div_lt_one hc_pos).mpr (by linarith)
  have hz_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) / 2 * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc_pos
  have hlim := tendsto_card_primesInRealIoc_dyadic.comp hz_atTop
  have hev_card : ∀ᶠ L : ℝ in atTop,
      ((1 - δ) / 2 - η) / ((1 - δ) / 2) <
        ((primesInRealIoc ((1 - δ) / 2 * Real.log L)
          (2 * ((1 - δ) / 2 * Real.log L))).card : ℝ) /
          (((1 - δ) / 2 * Real.log L) / Real.log ((1 - δ) / 2 * Real.log L)) :=
    hlim.eventually (lt_mem_nhds hratio_lt)
  have hev_zgt1 : ∀ᶠ L : ℝ in atTop, (1 : ℝ) < (1 - δ) / 2 * Real.log L :=
    hz_atTop.eventually (eventually_gt_atTop (1 : ℝ))
  filter_upwards [hev_card, hev_zgt1, eventually_gt_atTop (Real.exp 1)] with L hcard hz1 hLexp
  dsimp only
  set z : ℝ := (1 - δ) / 2 * Real.log L
  have hlogL1 : 1 < Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hLexp
  have hlogL_pos : 0 < Real.log L := zero_lt_one.trans hlogL1
  have hloglogL_pos : 0 < Real.log (Real.log L) := Real.log_pos hlogL1
  have hz_pos : 0 < z := zero_lt_one.trans hz1
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz1
  have hlogz_le : Real.log z ≤ Real.log (Real.log L) := by
    refine Real.log_le_log hz_pos ?_
    dsimp only [z]
    nlinarith
  have hquot_pos : 0 < z / Real.log z := _root_.div_pos hz_pos hlogz_pos
  have h1 : ((1 - δ) / 2 - η) / ((1 - δ) / 2) * (z / Real.log z) ≤
      ((primesInRealIoc z (2 * z)).card : ℝ) :=
    ((lt_div_iff₀ hquot_pos).mp hcard).le
  have hsimp : ((1 - δ) / 2 - η) / ((1 - δ) / 2) * (z / Real.log z) =
      ((1 - δ) / 2 - η) * (Real.log L / Real.log z) := by
    dsimp only [z]
    field_simp [hc_pos.ne']
  rw [hsimp] at h1
  rcases le_or_gt ((1 - δ) / 2 - η) 0 with hcoef_nonpos | hcoef_pos
  · have hlhs_nonpos : ((1 - δ) / 2 - η) * (Real.log L / Real.log (Real.log L)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef_nonpos (div_nonneg hlogL_pos.le hloglogL_pos.le)
    exact hlhs_nonpos.trans (Nat.cast_nonneg _)
  · have hdiv_le : Real.log L / Real.log (Real.log L) ≤ Real.log L / Real.log z :=
      div_le_div_of_nonneg_left hlogL_pos.le hlogz_pos hlogz_le
    exact (mul_le_mul_of_nonneg_left hdiv_le hcoef_pos.le).trans h1

/-- Logarithmic-scale dyadic prime-count lower bound with exponent `1 / 2 - δ`: for any
`δ ∈ (0, 1)`, eventually as `L → ∞` with `z = ((1 - δ) / 2) * Real.log L`,
`(1 / 2 - δ) * (Real.log L / Real.log (Real.log L)) ≤ #(primesInRealIoc z (2 * z))`. -/
theorem eventually_card_primesInRealIoc_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℝ in atTop,
      let z := (1 - δ) / 2 * Real.log L
      (1 / 2 - δ) * (Real.log L / Real.log (Real.log L)) ≤
        ((primesInRealIoc z (2 * z)).card : ℝ) := by
  have h := eventually_card_primesInRealIoc_ge_sub hδ0 hδ1 (half_pos hδ0)
  filter_upwards [h] with L hL
  dsimp only at hL ⊢
  have heq : (1 - δ) / 2 - δ / 2 = 1 / 2 - δ := by ring
  rwa [heq] at hL

/-- Specialized uniform dyadic convergent Euler-product tail bound at `C = 1 / 2`
(`\label{eq:bounddisc}` first product): for every `z ≥ 2` and `α ≥ 1`,
`∏ p ∈ primesInRealIoc z (2 * z), (1 + (1 / 2) * p ^ (-α)) - 1` is at most
`exp 2 * log 4 * (z / (z ^ α * log z))`. -/
theorem prod_one_add_half_rpow_sub_one_le {z α : ℝ} (hz : 2 ≤ z) (hα : 1 ≤ α) :
    ∏ p ∈ primesInRealIoc z (2 * z), (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-α)) - 1 ≤
      Real.exp 2 * Real.log 4 * (z / (z ^ α * Real.log z)) := by
  have h := prod_one_add_rpow_sub_one_le (C := (1 / 2 : ℝ)) (by norm_num) hz hα
  have heq : Real.exp (4 * (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * (2 * Real.log 4)) *
      (z / (z ^ α * Real.log z)) = Real.exp 2 * Real.log 4 * (z / (z ^ α * Real.log z)) := by
    rw [show (4 : ℝ) * (1 / 2 : ℝ) = 2 by norm_num]
    ring
  linarith

end LogarithmicScale

/-! ### 2. Section 4.3 Prime Set and Weight Function -/

section UniformPrimeSet

/-- The Section 4.3 prime set `P = {p prime | ((1 - δ) / 2) * log L < p ≤ (1 - δ) * log L}`,
packaged as a `Finset Nat.Primes`. -/
noncomputable def uniformPrimeSet (δ : ℝ) (L : ℕ) : Finset Nat.Primes :=
  (primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L)).attach.map
    ⟨fun (p : ↥(primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L))) ↦
        (⟨p.1, prime_of_mem_primesInRealIoc p.2⟩ : Nat.Primes),
      fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩

/-- The Section 4.3 divisor-condition weight `ω(p) = (p - 4) / 4 = (p / 2)^2 / p - 1`. -/
noncomputable def uniformWeight (p : Nat.Primes) : ℝ :=
  ((p : ℝ) - 4) / 4

/-- Definitional unfolding of `uniformPrimeSet`. -/
theorem uniformPrimeSet_def (δ : ℝ) (L : ℕ) :
    uniformPrimeSet δ L =
      (primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L)).attach.map
        ⟨fun (p : ↥(primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L))) ↦
            (⟨p.1, prime_of_mem_primesInRealIoc p.2⟩ : Nat.Primes),
          fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩ := by
  unfold uniformPrimeSet; rfl

/-- Definitional unfolding of `uniformWeight`. -/
theorem uniformWeight_def (p : Nat.Primes) :
    uniformWeight p = ((p : ℝ) - 4) / 4 := by
  unfold uniformWeight; rfl

/-- Membership characterization for `uniformPrimeSet`. -/
@[simp, grind =]
theorem mem_uniformPrimeSet {δ : ℝ} {L : ℕ} {p : Nat.Primes} :
    p ∈ uniformPrimeSet δ L ↔
      (p : ℕ) ∈ primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L) := by
  simp only [uniformPrimeSet, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨q, hq, hEq⟩
    have hval : q = p.1 := congrArg (fun x : Nat.Primes ↦ (x : ℕ)) hEq
    exact hval ▸ hq
  · intro hp
    exact ⟨p.1, hp, Subtype.ext rfl⟩

/-- Cardinality of `uniformPrimeSet δ L` equals `#(primesInRealIoc z (2 * z))`. -/
theorem card_uniformPrimeSet (δ : ℝ) (L : ℕ) :
    (uniformPrimeSet δ L).card =
      (primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L)).card := by
  rw [uniformPrimeSet, Finset.card_map, Finset.card_attach]

/-- Product of primes in `uniformPrimeSet δ L` equals the product over `primesInRealIoc`. -/
theorem prod_uniformPrimeSet (δ : ℝ) (L : ℕ) :
    ∏ p ∈ uniformPrimeSet δ L, (p : ℕ) =
      ∏ p ∈ primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L), p := by
  rw [uniformPrimeSet, Finset.prod_map]
  exact Finset.prod_attach _ (fun p : ℕ ↦ p)

/-- Product of an arbitrary function over `uniformPrimeSet δ L` equals the corresponding
product over `primesInRealIoc`. -/
theorem prod_uniformPrimeSet_apply {M : Type*} [CommMonoid M] (δ : ℝ) (L : ℕ) (f : ℕ → M) :
    ∏ p ∈ uniformPrimeSet δ L, f (p : ℕ) =
      ∏ p ∈ primesInRealIoc ((1 - δ) / 2 * Real.log L) ((1 - δ) * Real.log L), f p := by
  rw [uniformPrimeSet, Finset.prod_map]
  exact Finset.prod_attach _ f

/-- Equivalence between `h(p) = p / 2` in Lemma 4.3 (`(p/2)^2 / p - 1`) and
`uniformWeight p = (p - 4) / 4`. -/
theorem uniformWeight_eq_half_sq_div_sub_one (p : Nat.Primes) :
    ((p : ℝ) / 2) ^ 2 / (p : ℝ) - 1 = uniformWeight p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  rw [uniformWeight]
  field_simp [hp]
  ring

end UniformPrimeSet

/-! ### 3. Section 4.3 Verification of Conditions `(2.1.1)`–`(2.1.3)` -/

section HypothesisVerification

private lemma eventually_nat_of_real {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) :
    ∀ᶠ L : ℕ in atTop, P (L : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

private lemma prod_filter_primes_dvd_eq {P : Finset Nat.Primes} {d : ℕ}
    (hdvd : d ∣ ∏ p ∈ P, (p : ℕ)) :
    ∏ p ∈ P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d), (p : ℕ) = d := by
  induction P using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at hdvd
    subst hdvd
    simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq] at hdvd
    by_cases hqd : (q : ℕ) ∣ d
    · obtain ⟨d', rfl⟩ := hqd
      have hdvd_S : d' ∣ ∏ p ∈ S, (p : ℕ) := (mul_dvd_mul_iff_left q.2.ne_zero).mp hdvd
      have hfilt_eq :
          (insert q S).filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ (q : ℕ) * d') =
            insert q (S.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d')) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hpS, hpd⟩
          · exact Or.inl rfl
          · have hqp : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hq (Subtype.ext h ▸ hpS)
            have hcop_pq : Nat.Coprime (p : ℕ) (q : ℕ) := (Nat.coprime_primes p.2 q.2).mpr hqp
            exact Or.inr ⟨hpS, hcop_pq.dvd_of_dvd_mul_left hpd⟩
        · rintro (rfl | ⟨hpS, hpd'⟩)
          · exact ⟨Or.inl rfl, dvd_mul_right _ _⟩
          · exact ⟨Or.inr hpS, dvd_mul_of_dvd_right hpd' _⟩
      rw [hfilt_eq, Finset.prod_insert (by simp [hq]), ih hdvd_S]
    · have hcop_dq : Nat.Coprime d (q : ℕ) := (q.2.coprime_iff_not_dvd.mpr hqd).symm
      have hdvd_S : d ∣ ∏ p ∈ S, (p : ℕ) := hcop_dq.dvd_of_dvd_mul_left hdvd
      have hfilt_eq :
          (insert q S).filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d) =
            S.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hpS, hpd⟩
          · exact absurd hpd hqd
          · exact ⟨hpS, hpd⟩
        · rintro ⟨hpS, hpd⟩
          exact ⟨Or.inr hpS, hpd⟩
      rw [hfilt_eq, ih hdvd_S]

/-- **Section 4.3 Condition `(2.1.1)` (`main.tex:651`)**: for every `C : ℝ` and `0 < δ < 1`,
eventually as `L → ∞`, every prime `p ∈ uniformPrimeSet δ L` satisfies `C ≤ p`, `20 ≤ p`,
`(p : ℕ) ≠ 2`, and `p / 5 ≤ uniformWeight p` (`0 < uniformWeight p`). -/
theorem section43_cond1_eventually (C : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℕ in atTop,
      ∀ p ∈ uniformPrimeSet δ L,
        C ≤ (p : ℝ) ∧ 20 ≤ (p : ℕ) ∧ (p : ℕ) ≠ 2 ∧
          (p : ℝ) / 5 ≤ uniformWeight p ∧ 0 < uniformWeight p := by
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have hz_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) / 2 * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc_pos
  have hev : ∀ᶠ L : ℝ in atTop, max C 20 ≤ (1 - δ) / 2 * Real.log L :=
    hz_atTop.eventually (eventually_ge_atTop (max C 20))
  filter_upwards [eventually_nat_of_real hev] with L hL p hp
  have hp_mem := (mem_primesInRealIoc.mp (mem_uniformPrimeSet.mp hp)).1
  have hpC : C ≤ (p : ℝ) := (le_max_left C 20).trans (hL.trans hp_mem.le)
  have hp20R : (20 : ℝ) ≤ (p : ℝ) := (le_max_right C 20).trans (hL.trans hp_mem.le)
  have hp20 : 20 ≤ (p : ℕ) := by exact_mod_cast hp20R
  have hw_ge : (p : ℝ) / 5 ≤ uniformWeight p := by
    rw [uniformWeight]
    linarith
  have hw_pos : 0 < uniformWeight p := by
    rw [uniformWeight]
    linarith
  exact ⟨hpC, hp20, by omega, hw_ge, hw_pos⟩

/-- **Section 4.3 Condition `(2.1.2)` (`main.tex:652-657`)**: for `0 < δ < 1`, eventually as
`L → ∞` (`P = uniformPrimeSet δ L`, `M = ∏_{p ∈ P} p`), `(M : ℝ) * ((M : ℝ) - 1) ≤ L` and
for every degree `n`, probability space, and independent uniform coefficients `ζ_k` on
`(a, a + L] ∩ ℤ`, the multi-prime `L¹` Fourier norm is at most `2 ^ n` (`α = 2`, `γ = 1`). -/
theorem section43_cond2_eventually {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℕ in atTop,
      0 < L ∧
      (((∏ p ∈ uniformPrimeSet δ L, (p : ℕ) : ℕ) : ℝ) *
        (((∏ p ∈ uniformPrimeSet δ L, (p : ℕ) : ℕ) : ℝ) - 1) ≤ (L : ℝ)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (a : ℤ) (n : ℕ) (ζ : ℕ → Ω → ℤ),
        iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
        ∑ F ∈ multiMonicPolys (uniformPrimeSet δ L) n,
          ‖multiMonicFourier (uniformPrimeSet δ L) n
            (fun G ↦ (pushforwardProb μ
              (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) (uniformPrimeSet δ L) G : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (F p))‖ ≤ (2 : ℝ) ^ n := by
  have hev := eventually_nat_of_real (eventually_prod_primesInRealIoc_mul_pred_le hδ0 hδ1)
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with L hpred hL1
  refine ⟨hL1, ?_, ?_⟩
  · have h2z : 2 * ((1 - δ) / 2 * Real.log L) = (1 - δ) * Real.log L := by ring
    dsimp only at hpred
    rw [prod_uniformPrimeSet, ← h2z]
    exact hpred.1
  · intro Ω _ μ _ a n ζ hindep hunif
    set P := uniformPrimeSet δ L
    set M : ℕ := ∏ p ∈ P, (p : ℕ)
    have hM_eq : M = ∏ p ∈ primesInRealIoc ((1 - δ) / 2 * Real.log L)
        (2 * ((1 - δ) / 2 * Real.log L)), p := by
      have h2z : 2 * ((1 - δ) / 2 * Real.log L) = (1 - δ) * Real.log L := by ring
      rw [h2z]
      exact prod_uniformPrimeSet δ L
    have hpredM : (M : ℝ) * ((M : ℝ) - 1) ≤ (L : ℝ) := hM_eq ▸ hpred.1
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]
      exact Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Finset.prod_pos (s := P) fun p _ ↦ p.2.pos))
    have hfrac_le1 : (M : ℝ) * ((M : ℝ) - 1) / (L : ℝ) ≤ 1 :=
      (div_le_one hL_pos).mpr hpredM
    have hbase_nn : 0 ≤ 1 + (M : ℝ) * ((M : ℝ) - 1) / (L : ℝ) := by
      have : 0 ≤ (M : ℝ) * ((M : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      positivity
    calc ∑ F ∈ multiMonicPolys P n,
            ‖multiMonicFourier P n
              (fun G ↦ (pushforwardProb μ
                (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω)) P G : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (F p))‖
        ≤ (1 + (M : ℝ) * ((M : ℝ) - 1) / (L : ℝ)) ^ n :=
          sum_norm_multiMonicFourier_le_of_isUniformIntIoc hindep hunif P
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hbase_nn (by linarith) n

/-- **Section 4.3 Condition `(2.1.3)` (`main.tex:658-663`)**: for `0 < δ < 1`, eventually as
`L → ∞` (`P = uniformPrimeSet δ L`, `M = ∏_{p ∈ P} p`), `M ≤ L` and `p > 4` for all `p ∈ P`,
every uniform sequence satisfies the congruence condition
`ℙ(ζ_k ≡ u [ZMOD d]) ≤ ∏_{p ∣ d} (p / 2)⁻¹` for all `d ∣ M` (handling `d = 1` directly), and
therefore `|nonSqFreeAlternatingSum| ≤ ∏_{p ∈ Q} (uniformWeight p)⁻¹` via Lemma 4.3. -/
theorem section43_cond3_eventually {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℕ in atTop,
      (∀ p ∈ uniformPrimeSet δ L, 4 < (p : ℕ)) ∧
      (((∏ p ∈ uniformPrimeSet δ L, (p : ℕ) : ℕ) : ℝ) ≤ (L : ℝ)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (a : ℤ) (n : ℕ) (ζ : ℕ → Ω → ℤ),
        iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
        (∀ d : ℕ, d ∣ ∏ p ∈ uniformPrimeSet δ L, (p : ℕ) → ∀ (u : ℤ) (k : ℕ), k < n →
          μ.real {ω | ζ k ω ≡ u [ZMOD (d : ℤ)]} ≤
            ∏ p ∈ (uniformPrimeSet δ L).filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d),
              ((p : ℝ) / 2)⁻¹) ∧
        (∀ Q : Finset (uniformPrimeSet δ L),
          |nonSqFreeAlternatingSum μ (fun ω ↦ monicOfCoeffs n (fun k ↦ ζ k ω))
            (uniformPrimeSet δ L) Q n| ≤ ∏ p ∈ Q, (uniformWeight p.1)⁻¹) := by
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have hz_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) / 2 * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc_pos
  have hev4 : ∀ᶠ L : ℕ in atTop,
      (4 : ℝ) ≤ (1 - δ) / 2 * Real.log L :=
    eventually_nat_of_real (hz_atTop.eventually (eventually_ge_atTop (4 : ℝ)))
  have hevP := eventually_nat_of_real (eventually_prod_primesInRealIoc_mul_pred_le hδ0 hδ1)
  filter_upwards [hev4, hevP] with L h4 hP
  have h2z : 2 * ((1 - δ) / 2 * Real.log L) = (1 - δ) * Real.log L := by ring
  dsimp only at hP
  have hM_le_L : ((∏ p ∈ uniformPrimeSet δ L, (p : ℕ) : ℕ) : ℝ) ≤ (L : ℝ) := by
    rw [prod_uniformPrimeSet, ← h2z]
    exact hP.2
  have hp4 : ∀ p ∈ uniformPrimeSet δ L, 4 < (p : ℕ) := by
    intro p hp
    have hlt := (mem_primesInRealIoc.mp (mem_uniformPrimeSet.mp hp)).1
    exact_mod_cast (h4.trans_lt hlt)
  refine ⟨hp4, hM_le_L, ?_⟩
  intro Ω _ μ _ a n ζ hindep hunif
  set P := uniformPrimeSet δ L
  let hfn : Nat.Primes → ℝ := fun p ↦ (p : ℝ) / 2
  have hh_nn : ∀ p ∈ P, 0 ≤ hfn p := fun p _ ↦ by positivity
  have hh_sq : ∀ p ∈ P, (p : ℝ) < (hfn p) ^ 2 := by
    intro p hp
    have hp4_real : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hp4 p hp
    dsimp only [hfn]
    nlinarith
  have hmod :
      ∀ d : ℕ, d ∣ ∏ p ∈ P, (p : ℕ) → ∀ (u : ℤ) (k : ℕ), k < n →
        μ.real {ω | ζ k ω ≡ u [ZMOD (d : ℤ)]} ≤
          ∏ p ∈ P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d), (hfn p)⁻¹ := by
    intro d hdvd u k hk
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Finset.prod_pos fun p _ ↦ p.2.pos)
    by_cases hd1 : d = 1
    · subst hd1
      have hfilt_empty : P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ 1) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, Nat.dvd_one]
        intro _
        exact p.2.ne_one
      rw [hfilt_empty, Finset.prod_empty]
      exact measureReal_le_one
    · have hd_gt1 : 1 < d := by omega
      set S := P.filter (fun p : Nat.Primes ↦ (p : ℕ) ∣ d)
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have hd_eq : d = 1 := by
          rw [← prod_filter_primes_dvd_eq hdvd]
          change ∏ p ∈ S, (p : ℕ) = 1
          rw [hS_empty, Finset.prod_empty]
        exact hd1 hd_eq
      have hd_eq_prod : d = ∏ p ∈ S, (p : ℕ) := (prod_filter_primes_dvd_eq hdvd).symm
      have hd_le_M : (d : ℝ) ≤ ((∏ p ∈ P, (p : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun p _ ↦ p.2.pos) hdvd
      have hd_le_L : (d : ℝ) ≤ (L : ℝ) := hd_le_M.trans hM_le_L
      have hL_pos : (0 : ℝ) < (L : ℝ) := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        linarith
      have hbound1 := ((hunif k hk).measureReal_modEq_bounds d hd_pos u).2
      have hinvL : 1 / (L : ℝ) ≤ 1 / (d : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast hd_pos) hd_le_L
      have hprod_eq :
          ∏ p ∈ S, (hfn p)⁻¹ = (2 : ℝ) ^ S.card / (d : ℝ) := by
        have hterm : ∀ p ∈ S, (hfn p)⁻¹ = 2 * (p : ℝ)⁻¹ := fun p _ ↦ by
          dsimp only [hfn]; rw [inv_div, div_eq_mul_inv]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_inv_distrib, ← Nat.cast_prod, ← hd_eq_prod, div_eq_mul_inv]
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ S.card := by
        have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ S.card := by gcongr; norm_num
      have h2div : 2 / (d : ℝ) ≤ (2 : ℝ) ^ S.card / (d : ℝ) :=
        div_le_div_of_nonneg_right hpow2 (Nat.cast_nonneg d)
      calc μ.real {ω | ζ k ω ≡ u [ZMOD (d : ℤ)]}
          ≤ 1 / (d : ℝ) + 1 / (L : ℝ) := hbound1
        _ ≤ 1 / (d : ℝ) + 1 / (d : ℝ) := add_le_add le_rfl hinvL
        _ = 2 / (d : ℝ) := by ring
        _ ≤ ∏ p ∈ S, (hfn p)⁻¹ := by rw [hprod_eq]; exact h2div
  refine ⟨hmod, fun Q ↦ ?_⟩
  have hcond := abs_nonSqFreeAlternatingSum_le_of_modEq_bound hindep
    (fun k hk ↦ (hunif k hk).measurable) P hfn hh_nn hh_sq hmod Q
  refine hcond.trans_eq (Finset.prod_congr rfl fun p _ ↦ ?_)
  dsimp only [hfn]
  rw [uniformWeight_eq_half_sq_div_sub_one p.1]

end HypothesisVerification

/-! ### 4. Section 4.3 Analytic Tail Bounds -/

section AnalyticBounds

/-- **Section 4.3 second-term bound (`main.tex:669-673`)**:
for `0 < δ < 1`, eventually as `L → ∞`,
`2^{-#(uniformPrimeSet δ L)} ∏_{p ∈ uniformPrimeSet δ L} (1 + (uniformWeight p)⁻¹) ≤`
`Real.exp 20 * 2^{-(1/2 - δ) * (Real.log L / Real.log (Real.log L))}`. -/
theorem section43_term2_bound_eventually {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℕ in atTop,
      ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ *
          ∏ p ∈ uniformPrimeSet δ L, (1 + (uniformWeight p)⁻¹) ≤
        Real.exp 20 * (2 : ℝ) ^ (-((1 / 2 - δ) * (Real.log L / Real.log (Real.log L)))) := by
  have hev1 := section43_cond1_eventually 20 hδ0 hδ1
  have hev_card := eventually_nat_of_real (eventually_card_primesInRealIoc_ge hδ0 hδ1)
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have hev_zgt1 : ∀ᶠ L : ℕ in atTop, (1 : ℝ) < (1 - δ) / 2 * Real.log L :=
    eventually_nat_of_real
      ((Real.tendsto_log_atTop.const_mul_atTop hc_pos).eventually (eventually_gt_atTop 1))
  filter_upwards [hev1, hev_card, hev_zgt1] with L h1 hcard hz1
  have h2z : 2 * ((1 - δ) / 2 * Real.log L) = (1 - δ) * Real.log L := by ring
  dsimp only at hcard
  have hprod_le :
      ∏ p ∈ uniformPrimeSet δ L, (1 + (uniformWeight p)⁻¹) ≤ Real.exp 20 := by
    have hprod_eq :
        ∏ p ∈ uniformPrimeSet δ L, (1 + (uniformWeight p)⁻¹) =
          ∏ p ∈ primesInRealIoc ((1 - δ) / 2 * Real.log L) (2 * ((1 - δ) / 2 * Real.log L)),
            (1 + (if hp : p.Prime then uniformWeight ⟨p, hp⟩ else (p : ℝ) / 5)⁻¹) := by
      rw [h2z, uniformPrimeSet, Finset.prod_map]
      rw [← Finset.prod_attach _ fun p : ℕ ↦
        (1 + (if hp : p.Prime then uniformWeight ⟨p, hp⟩ else (p : ℝ) / 5)⁻¹)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      split_ifs with hp
      · rfl
      · exact absurd (prime_of_mem_primesInRealIoc p.2) hp
    rw [hprod_eq]
    have hdyadic := prod_one_add_inv_le_exp_of_dyadic (C := (5 : ℝ))
      (ω := fun p ↦ if hp : p.Prime then uniformWeight ⟨p, hp⟩ else (p : ℝ) / 5)
      (by norm_num) hz1 fun p hp ↦ by
        have hpr : p.Prime := prime_of_mem_primesInRealIoc hp
        split_ifs
        rw [h2z] at hp
        exact (h1 ⟨p, hpr⟩ (mem_uniformPrimeSet.mpr hp)).2.2.2.1
    simpa only [show (4 : ℝ) * 5 = 20 by norm_num] using hdyadic
  have hcard_ge :
      (1 / 2 - δ) * (Real.log L / Real.log (Real.log L)) ≤
        ((uniformPrimeSet δ L).card : ℝ) := by
    rw [card_uniformPrimeSet, ← h2z]
    exact hcard
  have hpow2_le :
      ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ ≤
        (2 : ℝ) ^ (-((1 / 2 - δ) * (Real.log L / Real.log (Real.log L)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact neg_le_neg hcard_ge
  have h2pow_nonneg : 0 ≤ ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ := by positivity
  calc ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ *
          ∏ p ∈ uniformPrimeSet δ L, (1 + (uniformWeight p)⁻¹)
      ≤ ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ * Real.exp 20 :=
        mul_le_mul_of_nonneg_left hprod_le h2pow_nonneg
    _ = Real.exp 20 * ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ := mul_comm _ _
    _ ≤ Real.exp 20 *
          (2 : ℝ) ^ (-((1 / 2 - δ) * (Real.log L / Real.log (Real.log L)))) :=
        mul_le_mul_of_nonneg_left hpow2_le (Real.exp_pos 20).le

/-- **Section 4.3 first-term bound (`main.tex:675-679`)**:
for `0 < δ < 1` and `0 < ε < 1 / 8`, eventually as `L → ∞`, uniformly for **all** `n > 8`,
`∏_{p ∈ uniformPrimeSet δ L} (1 + 2⁻¹ p^{-(1/4 - ε) n}) - 1 ≤`
`(Real.exp 2 * Real.log 4) * (Real.log L / Real.log (Real.log L)) *`
`(2 / ((1 - δ) * Real.log L)) ^ ((1 / 4 - ε) * n)`. -/
theorem section43_term1_bound_eventually {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∀ᶠ L : ℕ in atTop, ∀ (n : ℕ), 8 < n →
      ∏ p ∈ uniformPrimeSet δ L,
          (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-(((1 : ℝ) / 4 - ε) * (n : ℝ)))) - 1 ≤
        (Real.exp 2 * Real.log 4) * (Real.log L / Real.log (Real.log L)) *
          (2 / ((1 - δ) * Real.log L)) ^ (((1 : ℝ) / 4 - ε) * (n : ℝ)) := by
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have hz_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) / 2 * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc_pos
  have hev_z2 : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ (1 - δ) / 2 * Real.log L :=
    hz_atTop.eventually (eventually_ge_atTop (2 : ℝ))
  have hev_log_half : ∀ᶠ L : ℝ in atTop,
      (1 - δ) / 2 * Real.log (Real.log L) ≤ Real.log ((1 - δ) / 2 * Real.log L) := by
    have hsub : Tendsto (fun L : ℝ ↦
        Real.log ((1 - δ) / 2 * Real.log L) - (1 - δ) / 2 * Real.log (Real.log L))
        atTop atTop := by
      have hloglog : Tendsto (fun L : ℝ ↦ Real.log (Real.log L)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      have h1 : ∀ᶠ L : ℝ in atTop,
          Real.log ((1 - δ) / 2 * Real.log L) - (1 - δ) / 2 * Real.log (Real.log L) =
            Real.log ((1 - δ) / 2) + (1 - (1 - δ) / 2) * Real.log (Real.log L) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL1
        have hlogL_pos : 0 < Real.log L := Real.log_pos hL1
        rw [Real.log_mul hc_pos.ne' hlogL_pos.ne']
        ring
      have hc2_pos : 0 < 1 - (1 - δ) / 2 := by linarith
      have ht :=
        (tendsto_const_nhds (x := Real.log ((1 - δ) / 2))).add_atTop
          (hloglog.const_mul_atTop hc2_pos)
      exact ht.congr' (by filter_upwards [h1] with L hL; exact hL.symm)
    filter_upwards [hsub.eventually (eventually_ge_atTop (0 : ℝ))] with L hL
    linarith
  have hev_Lexp : ∀ᶠ L : ℝ in atTop, Real.exp 1 < L := eventually_gt_atTop (Real.exp 1)
  filter_upwards [eventually_nat_of_real hev_z2, eventually_nat_of_real hev_log_half,
    eventually_nat_of_real hev_Lexp] with L hz2 hlog_half hLexp n hn8
  set z : ℝ := (1 - δ) / 2 * Real.log L
  set α : ℝ := ((1 : ℝ) / 4 - ε) * (n : ℝ)
  have h2z : 2 * z = (1 - δ) * Real.log L := by
    dsimp only [z]; ring
  have hlogL1 : 1 < Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hLexp
  have hlogL_pos : 0 < Real.log L := zero_lt_one.trans hlogL1
  have hloglogL_pos : 0 < Real.log (Real.log L) := Real.log_pos hlogL1
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hα_ge1 : 1 ≤ α := by
    have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 9 ≤ n)
    have hdiff : (1 : ℝ) / 8 < (1 : ℝ) / 4 - ε := by linarith
    dsimp only [α]
    nlinarith
  have hprod_eq :
      ∏ p ∈ uniformPrimeSet δ L, (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-α)) =
        ∏ p ∈ primesInRealIoc z (2 * z), (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-α)) := by
    rw [h2z, uniformPrimeSet, Finset.prod_map]
    exact Finset.prod_attach _ (fun p : ℕ ↦ 1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-α))
  have hbound := prod_one_add_half_rpow_sub_one_le hz2 hα_ge1
  rw [← hprod_eq] at hbound
  have hquot_le :
      z / (z ^ α * Real.log z) ≤
        (Real.log L / Real.log (Real.log L)) * (2 / ((1 - δ) * Real.log L)) ^ α := by
    have hz_pos : 0 < z := by linarith
    have hzα_pos : 0 < z ^ α := Real.rpow_pos_of_pos hz_pos α
    have hinv_zα : (z ^ α)⁻¹ = (2 / ((1 - δ) * Real.log L)) ^ α := by
      have hz_inv : z⁻¹ = 2 / ((1 - δ) * Real.log L) := by
        dsimp only [z]
        field_simp [hc_pos.ne', hlogL_pos.ne']
      rw [← Real.inv_rpow hz_pos.le, hz_inv]
    have hlog_div_le :
        z / Real.log z ≤ Real.log L / Real.log (Real.log L) := by
      rw [div_le_div_iff₀ hlogz_pos hloglogL_pos]
      calc z * Real.log (Real.log L)
          = Real.log L * ((1 - δ) / 2 * Real.log (Real.log L)) := by dsimp only [z]; ring
        _ ≤ Real.log L * Real.log z :=
            mul_le_mul_of_nonneg_left hlog_half hlogL_pos.le
    calc z / (z ^ α * Real.log z)
        = (z / Real.log z) * (z ^ α)⁻¹ := by ring
      _ ≤ (Real.log L / Real.log (Real.log L)) * (z ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right hlog_div_le (inv_nonneg.mpr hzα_pos.le)
      _ = (Real.log L / Real.log (Real.log L)) * (2 / ((1 - δ) * Real.log L)) ^ α := by
          rw [hinv_zα]
  have hconst_nn : 0 ≤ Real.exp 2 * Real.log 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  simpa only [mul_assoc] using hbound.trans (mul_le_mul_of_nonneg_left hquot_le hconst_nn)

/-- **Combined Section 4.3 uniform analytic bound on `\label{eq:bounddisc}` (`main.tex:667-679`)**:
for `0 < δ < 1 / 2` and `0 < ε < 1 / 8`, eventually as `L → ∞`, uniformly for all `n > 8`, the
right-hand side of `\label{eq:bounddisc}` is bounded by
`exp 20 · 2^{-(1/2 - δ) log L / log log L} +`
`(exp 2 · log 4) · (log L / log log L) · (2 / ((1 - δ) log L))^((1/4 - ε) n)`. -/
theorem section43_eq_bounddisc_rhs_eventually {δ ε : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∀ᶠ L : ℕ in atTop, ∀ (n : ℕ), 8 < n →
      (∏ p ∈ uniformPrimeSet δ L,
          (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-(((1 : ℝ) / 4 - ε) * (n : ℝ)))) - 1) +
        ((2 : ℝ) ^ (uniformPrimeSet δ L).card)⁻¹ *
          ∏ p ∈ uniformPrimeSet δ L, (1 + (uniformWeight p)⁻¹) ≤
        Real.exp 20 * (2 : ℝ) ^ (-((1 / 2 - δ) * (Real.log L / Real.log (Real.log L)))) +
          (Real.exp 2 * Real.log 4) * (Real.log L / Real.log (Real.log L)) *
            (2 / ((1 - δ) * Real.log L)) ^ (((1 : ℝ) / 4 - ε) * (n : ℝ)) := by
  have hδ1 : δ < 1 := by linarith
  have hev1 := section43_term1_bound_eventually hδ0 hδ1 hε0 hε8
  have hev2 := section43_term2_bound_eventually hδ0 hδ1
  filter_upwards [hev1, hev2] with L h1 h2 n hn8
  linarith [h1 n hn8]

end AnalyticBounds

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete witness for Section 4.3's prime-set and weight setup at `δ = 1 / 4`, `L = 1200`:
`uniformPrimeSet (1 / 4) 1200` contains `5`, with `uniformWeight 5 = 1 / 4 > 0`. -/
theorem uniformPrimeSet_witness_L1200 :
    let p5 : Nat.Primes := ⟨5, by decide⟩
    (1 - (1 / 4 : ℝ)) / 2 * Real.log 1200 < 5 ∧
      (5 : ℝ) ≤ (1 - (1 / 4 : ℝ)) * Real.log 1200 ∧
      uniformWeight p5 = 1 / 4 := by
  have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have he68 : Real.exp 1 < 68 / 25 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog1200_lo : 7 < Real.log (1200 : ℝ) := by
    have hexp7 : Real.exp 7 < (1200 : ℝ) := by
      have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h7_lt : Real.exp 1 ^ 7 < (68 / 25 : ℝ) ^ 7 :=
        pow_lt_pow_left₀ he68 (Real.exp_pos 1).le (by norm_num)
      have hnum : (68 / 25 : ℝ) ^ 7 < (1200 : ℝ) := by norm_num
      linarith
    have hl := Real.log_lt_log (Real.exp_pos 7) hexp7
    rwa [Real.log_exp] at hl
  have hlog1200_hi : Real.log (1200 : ℝ) < 8 := by
    have hlexp : (1200 : ℝ) < Real.exp 8 := by
      have h8 : Real.exp 8 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h8_le : (5 / 2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
        pow_le_pow_left₀ (by norm_num) he25 8
      have hnum : (1200 : ℝ) < (5 / 2 : ℝ) ^ 8 := by norm_num
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlexp
  refine ⟨by linarith, by linarith, ?_⟩
  simp [uniformWeight]
  norm_num

end Witness

end Papers.arxiv_2404_13559
