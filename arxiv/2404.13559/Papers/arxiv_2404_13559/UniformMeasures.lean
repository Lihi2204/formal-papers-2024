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

public import Papers.arxiv_2404_13559.GeneralMeasures
public import Papers.arxiv_2404_13559.UniformBoxGalois

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Papers.arxiv_2404_13559.UniformSection43

/-!
# Square-Discriminant Bound for Uniform Integer Coefficients (Theorem 1.2)

This module formalizes Section 4.3 and Theorem 1.2 of Lior Bary-Soroker and Noam Goldgraber,
*Full Galois groups of polynomials with slowly growing coefficients* (`arXiv:2404.13559`),
bounding `ℙ(disc(f) = □)` for random monic polynomials `f(X) = X^n + ∑_{k < n} ζ_k X^k` with
independent coefficients uniformly distributed on `(a, a + L] ∩ ℤ`:

1. **Section 4.3 fixed-`c` and `(δ, ε)` bounds**
   (`prob_isSquare_discr_le_of_isUniformIntIoc_of_c`,
   `prob_isSquare_discr_le_of_isUniformIntIoc_of_eps`):
   combines Proposition 2.1 (`prob_isSquare_discr_le_of_fourier_and_sqDivisor`) with the
   Section 4.3 parameter verifications (`section43_cond1_eventually`, `section43_cond2_eventually`,
   `section43_cond3_eventually`) and dyadic Euler-product tail estimates
   (`section43_term2_bound_eventually`, `prod_one_add_half_rpow_sub_one_le`) over
   `uniformPrimeSet δ L`.
2. **Theorem 1.2**
   (`prob_isSquare_discr_le_of_isUniformIntIoc`):
   establishes the exact quantifier order `∃ K > 0, ∀ δ ∈ (0, 1/2), ∃ N > 0, ∀ ε ∈ (0, 1/8), ...`
   with an absolute constant `K` and threshold `N(δ)` independent of `ε`, by splitting at
   `n ≤ L^(1/12)` (via Gallagher's large-sieve bound
   `measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher` and
   `Polynomial.not_isSquare_discr_of_hasFullSymmetricGaloisGroup`) and `n > L^(1/12)` (via the
   Section 4.3 fixed-`c = 1/8` bound).

## Main declarations

* `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc_of_c`: Section 4.3 deduction
  for any fixed `0 < c < 1 / 4` when `1 ≤ c * n`.
* `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc_of_eps`: Section 4.3
  deduction with `c = 1 / 4 - ε` (`N` depending on `δ, ε`).
* `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc`: Theorem 1.2 with `N`
  depending only on `δ` and an absolute constant `K`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 4.3:
  `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc_of_c`,
  `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc_of_eps`.
* Section 1, Theorem 1.2:
  `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Polynomial
open scoped Polynomial Topology

namespace Papers.arxiv_2404_13559

/-! ### 1. Logarithmic Asymptotic Helpers -/

section Helpers

private lemma eventually_dyadic_log_bounds {δ C : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ L : ℝ in atTop,
      let z := (1 - δ) / 2 * Real.log L
      2 ≤ z ∧ max C 20 ≤ z ∧ 27 ≤ L ∧ 1 < Real.log (Real.log L) ∧
        0 < Real.log L ∧ 0 < (1 - δ) * Real.log L ∧
        2 * Real.exp 1 ≤ (1 - δ) * Real.log L ∧
        (1 / 2 : ℝ) * Real.log (Real.log L) ≤ Real.log z := by
  have hc_pos : 0 < (1 - δ) / 2 := by linarith
  have h1m_pos : 0 < 1 - δ := by linarith
  have hz_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) / 2 * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc_pos
  have h1m_atTop : Tendsto (fun L : ℝ ↦ (1 - δ) * Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop h1m_pos
  have hll_atTop : Tendsto (fun L : ℝ ↦ Real.log (Real.log L)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards
    [hz_atTop.eventually_ge_atTop 2,
     hz_atTop.eventually_ge_atTop (max C 20),
     eventually_ge_atTop (27 : ℝ),
     hll_atTop.eventually_gt_atTop 1,
     Real.tendsto_log_atTop.eventually_gt_atTop 0,
     h1m_atTop.eventually_gt_atTop 0,
     h1m_atTop.eventually_ge_atTop (2 * Real.exp 1),
     hll_atTop.eventually_ge_atTop (-2 * Real.log ((1 - δ) / 2))]
    with L h2 hC h27 hll1 hlog0 h1m0 hexp hlogz
  dsimp only
  refine ⟨h2, hC, h27, hll1, hlog0, h1m0, hexp, ?_⟩
  rw [Real.log_mul hc_pos.ne' hlog0.ne']
  linarith

private lemma eventually_mul_rpow_neg_quarter_log_le {δ A : ℝ}
    (_hδ0 : 0 < δ) (_hδ2 : δ < 1 / 2) :
    ∀ᶠ L : ℝ in atTop,
      A * L ^ (-(1 / 4 : ℝ)) * Real.log L ≤
        (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log L / Real.log (Real.log L))) := by
  have hll_atTop : Tendsto (fun L : ℝ ↦ Real.log (Real.log L)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdecay : Tendsto (fun L : ℝ ↦ Real.log L * Real.exp (-(1 / 8 : ℝ) * Real.log L))
      atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 8)
      (by norm_num)).comp Real.tendsto_log_atTop
    refine h0.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with L hL
    simp [Real.rpow_one]
  have hboundA : ∀ᶠ L : ℝ in atTop,
      max A 0 * (Real.log L * Real.exp (-(1 / 8 : ℝ) * Real.log L)) ≤ 1 := by
    have ht : Tendsto (fun L : ℝ ↦ max A 0 * (Real.log L * Real.exp (-(1 / 8 : ℝ) * Real.log L)))
        atTop (𝓝 0) := by
      simpa using hdecay.const_mul (max A 0)
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards
    [eventually_gt_atTop (1 : ℝ),
     hll_atTop.eventually_gt_atTop 0,
     hll_atTop.eventually_ge_atTop (8 * ((1 / 2 - δ) * Real.log 2)),
     hboundA]
    with L hL1 hll_pos hll_big hAL
  have hLpos : 0 < L := zero_lt_one.trans hL1
  have hlog_pos : 0 < Real.log L := Real.log_pos hL1
  have hpow : L ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 8 : ℝ) * Real.log L) *
      Real.exp (-(1 / 8 : ℝ) * Real.log L) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hLpos]
    congr 1; ring
  have h1 : A * L ^ (-(1 / 4 : ℝ)) * Real.log L ≤ Real.exp (-(1 / 8 : ℝ) * Real.log L) := by
    calc A * L ^ (-(1 / 4 : ℝ)) * Real.log L
        ≤ max A 0 * L ^ (-(1 / 4 : ℝ)) * Real.log L := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.rpow_nonneg hLpos.le _))
            hlog_pos.le
      _ = (max A 0 * (Real.log L * Real.exp (-(1 / 8 : ℝ) * Real.log L))) *
            Real.exp (-(1 / 8 : ℝ) * Real.log L) := by
          rw [hpow]; ring
      _ ≤ 1 * Real.exp (-(1 / 8 : ℝ) * Real.log L) :=
          mul_le_mul_of_nonneg_right hAL (Real.exp_pos _).le
      _ = Real.exp (-(1 / 8 : ℝ) * Real.log L) := one_mul _
  have h2 : Real.exp (-(1 / 8 : ℝ) * Real.log L) ≤
      (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log L / Real.log (Real.log L))) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (1 / 2 - δ) * Real.log 2 / Real.log (Real.log L) ≤ 1 / 8 := by
      rw [div_le_iff₀ hll_pos]
      linarith
    have hmul : (1 / 2 - δ) * Real.log 2 / Real.log (Real.log L) * Real.log L ≤
        (1 / 8 : ℝ) * Real.log L :=
      mul_le_mul_of_nonneg_right hdiv hlog_pos.le
    calc -(1 / 8 : ℝ) * Real.log L
        = -((1 / 8 : ℝ) * Real.log L) := by ring
      _ ≤ -((1 / 2 - δ) * Real.log 2 / Real.log (Real.log L) * Real.log L) := neg_le_neg hmul
      _ = Real.log 2 * (-((1 / 2 : ℝ) - δ) * (Real.log L / Real.log (Real.log L))) := by ring
  exact h1.trans h2

end Helpers

/-! ### 2. Section 4.3 Fixed-`c` and `(δ, ε)` Bounds and Theorem 1.2 -/

section UniformBounds

universe u

/-- **Fixed-`c` square-discriminant bound for uniform integer boxes**: for any fixed
`0 < c < 1 / 4`, there exists an absolute constant `K > 0` such that for every `0 < δ < 1 / 2`,
there exists `N > 0` depending on `c` and `δ` so that whenever `1 ≤ c * n`, `N ≤ L`, and
`ζ_0, ..., ζ_{n-1}` are independent and uniform on `(a, a + L] ∩ ℤ`,
`ℙ(disc(f) = □) ≤ K * (2^{-(1/2 - δ) log L / log log L} +`
`(log L / log log L) * (2 / ((1 - δ) log L))^{c n})`. -/
theorem prob_isSquare_discr_le_of_isUniformIntIoc_of_c {c : ℝ}
    (hc0 : 0 < c) (hc4 : c < 1 / 4) :
    ∃ K : ℝ, 0 < K ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ N : ℕ, 0 < N ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (a : ℤ) (L n : ℕ), 1 ≤ c * (n : ℝ) → N ≤ L →
            ∀ (ζ : ℕ → Ω → ℤ),
              iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
              μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤
                K * ((2 : ℝ) ^
                      (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
                  (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                    ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ))) := by
  have hc_lt : c < (4 - 3 * (1 : ℝ)) / (4 * 1) := by linarith
  obtain ⟨C, _, hprop⟩ :=
    prob_isSquare_discr_le_of_fourier_and_sqDivisor (α := 2) (γ := 1) (c := c)
      (by norm_num) le_rfl (by norm_num) hc0 hc_lt
  let K : ℝ := max (Real.exp 20) (Real.exp 2 * Real.log 4)
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos 20) (le_max_left _ _)
  refine ⟨K, hKpos, fun δ hδ0 hδ2 ↦ ?_⟩
  have hδ1 : δ < 1 := by linarith
  have hev_log :
      ∀ᶠ L : ℕ in atTop,
        let z := (1 - δ) / 2 * Real.log (L : ℝ)
        2 ≤ z ∧ max C 20 ≤ z ∧ 27 ≤ (L : ℝ) ∧ 1 < Real.log (Real.log (L : ℝ)) ∧
          0 < Real.log (L : ℝ) ∧ 0 < (1 - δ) * Real.log (L : ℝ) ∧
          2 * Real.exp 1 ≤ (1 - δ) * Real.log (L : ℝ) ∧
          (1 / 2 : ℝ) * Real.log (Real.log (L : ℝ)) ≤ Real.log z :=
    tendsto_natCast_atTop_atTop.eventually (eventually_dyadic_log_bounds (C := C) hδ0 hδ1)
  have hev :=
    hev_log.and
      ((section43_cond1_eventually C hδ0 hδ1).and
        ((section43_cond2_eventually hδ0 hδ1).and
          ((section43_cond3_eventually hδ0 hδ1).and
            (section43_term2_bound_eventually hδ0 hδ1))))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let N : ℕ := max N₀ 27
  refine ⟨N, by omega, fun {Ω} _ μ _ a L n hcn hNL ζ hind hunif ↦ ?_⟩
  have hLN₀ : N₀ ≤ L := (le_max_left N₀ 27).trans hNL
  obtain ⟨⟨hz2, _, _, hll1, hlog_pos, h1m_pos, _, hlogz_half⟩, hcond1, hcond2, hcond3, hterm2⟩ :=
    hN₀ L hLN₀
  set z : ℝ := (1 - δ) / 2 * Real.log (L : ℝ)
  set P : Finset Nat.Primes := uniformPrimeSet δ L
  have hn1 : n ≠ 1 := by
    intro hn_eq
    rw [hn_eq, Nat.cast_one, mul_one] at hcn
    linarith
  have hmeas_ζ : ∀ k < n, Measurable (ζ k) := fun k hk ↦ (hunif k hk).measurable
  have hω_pos : ∀ p ∈ P, 0 < uniformWeight p := fun p hp ↦ (hcond1 p hp).2.2.2.2
  have hP_geC : ∀ p ∈ P, C ≤ (p : ℝ) := fun p hp ↦ (hcond1 p hp).1
  have hfourier :
      ∑ G ∈ multiMonicPolys P n,
        ‖multiMonicFourier P n
          (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ (1 : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℝ) * (n : ℕ)) := by
    have hL1 := hcond2.2.2 μ a n ζ hind hunif
    have hsum_eq :
        ∑ G ∈ multiMonicPolys P n,
          ‖multiMonicFourier P n
            (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ (1 : ℝ) =
        ∑ G ∈ multiMonicPolys P n,
          ‖multiMonicFourier P n
            (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ :=
      Finset.sum_congr rfl fun _ _ ↦ Real.rpow_one _
    rw [hsum_eq, one_mul, Real.rpow_natCast]
    exact hL1
  have hsqdiv := (hcond3.2.2 μ a n ζ hind hunif).2
  have hmain := hprop μ n hn1 ζ hmeas_ζ P uniformWeight hω_pos hP_geC hfourier hsqdiv
  have hz_pos : 0 < z := by linarith
  have hterm1 :
      ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * (n : ℝ)))) - 1 ≤
        (Real.exp 2 * Real.log 4) *
          ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
            ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ))) := by
    have h2z : 2 * z = (1 - δ) * Real.log (L : ℝ) := by dsimp only [z]; ring
    have hprod_eq :
        ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * (n : ℝ)))) =
          ∏ p ∈ primesInRealIoc z (2 * z), (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-(c * (n : ℝ)))) := by
      have hrew :
          ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (c * (n : ℝ)))) =
            ∏ p ∈ P, (1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-(c * (n : ℝ)))) := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.2.pos
        rw [Real.rpow_neg hp_pos.le]
        ring
      rw [hrew, h2z]
      dsimp only [P]
      exact prod_uniformPrimeSet_apply δ L
        (fun p : ℕ ↦ 1 + (1 / 2 : ℝ) * (p : ℝ) ^ (-(c * (n : ℝ))))
    rw [hprod_eq]
    have hdyadic := prod_one_add_half_rpow_sub_one_le hz2 hcn
    refine hdyadic.trans ?_
    have hlog_ll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hdiv_log : z / (z ^ (c * (n : ℝ)) * Real.log z) ≤
        (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
          ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ)) := by
      have hz_inv : z ^ (-(c * (n : ℝ))) =
          ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ)) := by
        rw [Real.rpow_neg hz_pos.le, ← Real.inv_rpow hz_pos.le]
        congr 1
        dsimp only [z]
        field_simp
      have hfrac_le : z / Real.log z ≤ Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by
        have hz_eq : z = (1 - δ) / 2 * Real.log (L : ℝ) := rfl
        calc z / Real.log z
            ≤ z / ((1 / 2 : ℝ) * Real.log (Real.log (L : ℝ))) :=
              div_le_div_of_nonneg_left hz_pos.le (by positivity) hlogz_half
          _ = (1 - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
              rw [hz_eq]; ring
          _ ≤ 1 * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
              refine mul_le_mul_of_nonneg_right (by linarith)
                (div_nonneg hlog_pos.le hlog_ll_pos.le)
          _ = Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := one_mul _
      calc z / (z ^ (c * (n : ℝ)) * Real.log z)
          = (z / Real.log z) * (z ^ (c * (n : ℝ)))⁻¹ := by ring
        _ = (z / Real.log z) * z ^ (-(c * (n : ℝ))) := by rw [Real.rpow_neg hz_pos.le]
        _ = (z / Real.log z) *
              ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ)) := by rw [hz_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right hfrac_le
              (Real.rpow_nonneg (div_nonneg (by norm_num) h1m_pos.le) _)
    exact mul_le_mul_of_nonneg_left hdiv_log
      (mul_nonneg (Real.exp_pos 2).le (Real.log_pos (by norm_num)).le)
  have hterm2' :
      (1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (uniformWeight p)⁻¹) ≤
        Real.exp 20 *
          (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) := by
    have hexp_eq :
        -((1 / 2 - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) =
        -((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
    rw [one_div, ← hexp_eq]
    exact hterm2
  have h1_nn :
      0 ≤ (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
        ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ)) :=
    mul_nonneg (div_nonneg hlog_pos.le (by linarith))
      (Real.rpow_nonneg (div_nonneg (by norm_num) h1m_pos.le) _)
  have h2_nn :
      0 ≤ (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
    Real.rpow_nonneg zero_le_two _
  have hK1 : Real.exp 2 * Real.log 4 ≤ K := le_max_right _ _
  have hK2 : Real.exp 20 ≤ K := le_max_left _ _
  have hcomb :
      (Real.exp 2 * Real.log 4) *
            ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
              ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ))) +
          Real.exp 20 *
            (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤
        K * ((2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
          (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
            ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ))) := by
    have hmul :
        (Real.exp 2 * Real.log 4) *
              ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ))) +
            Real.exp 20 *
              (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ≤
          K * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (c * (n : ℝ))) +
            K * (2 : ℝ) ^
              (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) :=
      add_le_add (mul_le_mul_of_nonneg_right hK1 h1_nn) (mul_le_mul_of_nonneg_right hK2 h2_nn)
    rw [mul_add, add_comm (K * _)]
    exact hmul
  exact (hmain.trans (add_le_add hterm1 hterm2')).trans hcomb

/-- **`(δ, ε)` square-discriminant bound for uniform integer boxes**: direct deduction at
`c = 1 / 4 - ε` for `n > 8` and `0 < ε < 1 / 8` from the fixed-`c` bound, with threshold `N`
depending on `δ` and `ε`. -/
theorem prob_isSquare_discr_le_of_isUniformIntIoc_of_eps
    (δ : ℝ) (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2)
    (ε : ℝ) (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 0 < N ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (a : ℤ) (L n : ℕ), 8 < n → N ≤ L →
        ∀ (ζ : ℕ → Ω → ℤ),
          iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
          μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤
            K * ((2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
              (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (((1 / 4 : ℝ) - ε) * (n : ℝ))) := by
  obtain ⟨K', hK'pos, hK'⟩ := prob_isSquare_discr_le_of_isUniformIntIoc_of_c.{u} (c := 1 / 4 - ε)
    (by linarith) (by linarith)
  obtain ⟨N, hNpos, hN⟩ := hK' δ hδ0 hδ2
  refine ⟨K', hK'pos, N, hNpos, fun {Ω} _ μ _ a L n hn8 hNL ζ hind hunif ↦ ?_⟩
  have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 9 ≤ n)
  have hc_ge : (1 / 8 : ℝ) ≤ 1 / 4 - ε := by linarith
  have h1cn : 1 ≤ (1 / 4 - ε) * (n : ℝ) := by nlinarith
  exact hN μ a L n h1cn hNL ζ hind hunif

/-- **Theorem 1.2: uniform square-discriminant bound on integer
boxes (`N` independent of `ε`).**
There exists an absolute constant `K > 0` such that for every `0 < δ < 1 / 2`, there exists
`N > 0` (independent of `ε`, `a`, `L`, `n`) such that for every `0 < ε < 1 / 8`, all integers
`a : ℤ`, `L n : ℕ` with `n > 8` and `L ≥ N`, and any independent random variables
`ζ_0, ..., ζ_{n-1}` uniformly distributed on `(a, a + L] ∩ ℤ`,
`ℙ(disc(f) = □) ≤ K * (2^{-(1/2 - δ) log L / log log L} +`
`(log L / log log L) * (2 / ((1 - δ) log L))^{(1/4 - ε) n})`. -/
theorem prob_isSquare_discr_le_of_isUniformIntIoc :
    ∃ K : ℝ, 0 < K ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ N : ℕ, 0 < N ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
            ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
              (a : ℤ) (L n : ℕ), 8 < n → N ≤ L →
              ∀ (ζ : ℕ → Ω → ℤ),
                iIndepFun ζ μ → (∀ k < n, IsUniformIntIoc μ (ζ k) a L) →
                μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤
                  K * ((2 : ℝ) ^
                        (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) +
                    (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
                      ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^
                        (((1 / 4 : ℝ) - ε) * (n : ℝ))) := by
  obtain ⟨K₀, hK₀, hUnif8⟩ :=
    prob_isSquare_discr_le_of_isUniformIntIoc_of_c.{u} (c := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C_G, _, hGal⟩ := measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher.{u}
  let K : ℝ := K₀ + 1
  refine ⟨K, by linarith, fun δ hδ0 hδ2 ↦ ?_⟩
  obtain ⟨N₀, _, hN₀⟩ := hUnif8 δ hδ0 hδ2
  have hδ1 : δ < 1 := by linarith
  have hev :
      ∀ᶠ L : ℝ in atTop,
        let z := (1 - δ) / 2 * Real.log L
        (2 ≤ z ∧ max (0 : ℝ) 20 ≤ z ∧ 27 ≤ L ∧ 1 < Real.log (Real.log L) ∧
          0 < Real.log L ∧ 0 < (1 - δ) * Real.log L ∧
          2 * Real.exp 1 ≤ (1 - δ) * Real.log L ∧
          (1 / 2 : ℝ) * Real.log (Real.log L) ≤ Real.log z) ∧
        (max C_G (K₀ * 3072) * L ^ (-(1 / 4 : ℝ)) * Real.log L ≤
          (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log L / Real.log (Real.log L)))) :=
    (eventually_dyadic_log_bounds (C := 0) hδ0 hδ1).and
      (eventually_mul_rpow_neg_quarter_log_le (A := max C_G (K₀ * 3072)) hδ0 hδ2)
  rw [eventually_atTop] at hev
  obtain ⟨L₁, hL₁⟩ := hev
  let N : ℕ := max N₀ (Nat.ceil (max L₁ 27))
  have hNpos : 0 < N := by
    have h1 : 0 < Nat.ceil (max L₁ 27) :=
      Nat.ceil_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right L₁ 27))
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  refine ⟨N, hNpos, fun ε hε0 hε8 {Ω} _ μ _ a L n hn8 hNL ζ hind hunif ↦ ?_⟩
  have hLN₀ : N₀ ≤ L := (le_max_left _ _).trans hNL
  have hLL₁ : L₁ ≤ (L : ℝ) :=
    (le_max_left L₁ 27).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hNL))
  obtain ⟨⟨_, _, hL27, hll1, hlog_pos, h1m_pos, hexp_log, _⟩, hbound⟩ := hL₁ (L : ℝ) hLL₁
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_ll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith
  let term1 : ℝ := (2 : ℝ) ^ (-((1 / 2 : ℝ) - δ) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))))
  let term2 : ℝ := (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
    ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ (((1 / 4 : ℝ) - ε) * (n : ℝ))
  have hterm1_nn : 0 ≤ term1 := Real.rpow_nonneg zero_le_two _
  have hterm2_nn : 0 ≤ term2 := mul_nonneg (div_nonneg hlog_pos.le (zero_le_one.trans hll1.le))
    (Real.rpow_nonneg (div_nonneg (by norm_num) h1m_pos.le) _)
  have hgoal_of_le_term1 :
      μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤ K * term1 →
        μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤ K * (term1 + term2) := by
    intro hle
    exact hle.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hterm2_nn) (by linarith))
  by_cases hn_small : (n : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 12)
  · refine hgoal_of_le_term1 ?_
    have hsub :
        {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ⊆
          {ω | ¬ HasFullSymmetricGaloisGroup
            ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ))} := by
      intro ω hsq hfull
      have hsqQ : IsSquare ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ)).discr :=
        (isSquare_discr_map_rat_iff _).mpr hsq
      have hdeg : 2 ≤ ((monicOfCoeffs n (fun k ↦ ζ k ω)).map (Int.castRingHom ℚ)).natDegree := by
        rw [monicOfCoeffs_map, natDegree_monicOfCoeffs]; omega
      exact not_isSquare_discr_of_hasFullSymmetricGaloisGroup (by simp) hdeg hfull hsqQ
    have hL2 : 2 ≤ L := by
      have : (2 : ℝ) ≤ (L : ℝ) := by linarith
      exact_mod_cast this
    have hG := (measureReal_mono hsub).trans (hGal (by omega) hL2 hind hunif)
    have hn_cube : (n : ℝ) ^ 3 ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (n : ℝ) ^ 3
          ≤ ((L : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) hn_small 3
        _ = (L : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    have hsqrt_eq : Real.sqrt (L : ℝ) = (L : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hCG_le : C_G * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ) ≤
        max C_G (K₀ * 3072) * (L : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (L : ℝ) := by
      have hrpow_id : (L : ℝ) ^ ((1 : ℝ) / 4) / (L : ℝ) ^ ((1 : ℝ) / 2) =
          (L : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_sub hLpos]; norm_num
      calc C_G * (n : ℝ) ^ 3 * Real.log (L : ℝ) / Real.sqrt (L : ℝ)
          ≤ max C_G (K₀ * 3072) * (L : ℝ) ^ ((1 : ℝ) / 4) * Real.log (L : ℝ) /
              (L : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [hsqrt_eq]
            gcongr
            exact le_max_left _ _
        _ = max C_G (K₀ * 3072) * ((L : ℝ) ^ ((1 : ℝ) / 4) / (L : ℝ) ^ ((1 : ℝ) / 2)) *
              Real.log (L : ℝ) := by ring
        _ = max C_G (K₀ * 3072) * (L : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (L : ℝ) := by
            rw [hrpow_id]
    calc μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr}
        ≤ term1 := (hG.trans hCG_le).trans hbound
      _ = 1 * term1 := (one_mul _).symm
      _ ≤ K * term1 := mul_le_mul_of_nonneg_right (by linarith) hterm1_nn
  · push Not at hn_small
    refine hgoal_of_le_term1 ?_
    have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 9 ≤ n)
    have h1n8 : 1 ≤ (1 / 8 : ℝ) * (n : ℝ) := by linarith
    have hU := hN₀ μ a L n h1n8 hLN₀ ζ hind hunif
    have hlog_div_le : Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤ Real.log (L : ℝ) :=
      div_le_self hlog_pos.le hll1.le
    have hbase_le : (2 : ℝ) / ((1 - δ) * Real.log (L : ℝ)) ≤ (Real.exp 1)⁻¹ := by
      rw [div_le_iff₀ h1m_pos, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
      linarith [hexp_log]
    have hrpow_le_exp :
        ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ ((1 / 8 : ℝ) * (n : ℝ)) ≤
          Real.exp (-((L : ℝ) ^ ((1 : ℝ) / 12) / 8)) := by
      calc ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ ((1 / 8 : ℝ) * (n : ℝ))
          ≤ ((Real.exp 1)⁻¹) ^ ((1 / 8 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow (div_nonneg (by norm_num) h1m_pos.le) hbase_le (by positivity)
        _ = Real.exp (-((n : ℝ) / 8)) := by
            rw [← Real.exp_neg, ← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (-((L : ℝ) ^ ((1 : ℝ) / 12) / 8)) :=
            Real.exp_le_exp.mpr (by linarith)
    have hexp_neg_le :
        Real.exp (-((L : ℝ) ^ ((1 : ℝ) / 12) / 8)) ≤ 3072 * (L : ℝ) ^ (-(1 / 4 : ℝ)) := by
      set x : ℝ := (L : ℝ) ^ ((1 : ℝ) / 12) / 8
      have hx_pos : 0 < x := by positivity
      have hpow_fac := Real.pow_div_factorial_le_exp x hx_pos.le 3
      have hx3 : x ^ 3 = (L : ℝ) ^ ((1 : ℝ) / 4) / 512 := by
        dsimp only [x]
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        norm_num
      have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hx3, hfac3] at hpow_fac
      have hL14_pos : 0 < (L : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
      rw [Real.exp_neg, Real.rpow_neg hLpos.le]
      calc (Real.exp x)⁻¹
          ≤ ((L : ℝ) ^ ((1 : ℝ) / 4) / 3072)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
        _ = 3072 * ((L : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
            rw [inv_div, div_eq_mul_inv]
    have hK₀_term :
        K₀ * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
          ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ ((1 / 8 : ℝ) * (n : ℝ))) ≤ term1 := by
      calc K₀ * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
              ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ ((1 / 8 : ℝ) * (n : ℝ)))
          ≤ K₀ * (Real.log (L : ℝ) * (3072 * (L : ℝ) ^ (-(1 / 4 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀.le
            exact mul_le_mul hlog_div_le (hrpow_le_exp.trans hexp_neg_le)
              (Real.rpow_nonneg (div_nonneg (by norm_num) h1m_pos.le) _) hlog_pos.le
        _ = (K₀ * 3072) * (L : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (L : ℝ) := by ring
        _ ≤ max C_G (K₀ * 3072) * (L : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (L : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hLpos.le _))
              hlog_pos.le
        _ ≤ term1 := hbound
    have hU' :
        μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr} ≤
          K₀ * term1 +
            K₀ * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
              ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ ((1 / 8 : ℝ) * (n : ℝ))) := by
      dsimp only [term1]
      rw [← mul_add]
      exact hU
    calc μ.real {ω | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω)).discr}
        ≤ K₀ * term1 +
            K₀ * ((Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) *
              ((2 : ℝ) / ((1 - δ) * Real.log (L : ℝ))) ^ ((1 / 8 : ℝ) * (n : ℝ))) := hU'
      _ ≤ K₀ * term1 + term1 := add_le_add_right hK₀_term (K₀ * term1)
      _ = K * term1 := by dsimp only [K]; ring

end UniformBounds

end Papers.arxiv_2404_13559
