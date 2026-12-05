module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LogarithmicSingularity
public import Papers.arxiv_2405_08133.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Univariate Hankel / Circle Integral Asymptotics (`lem:uInt`)

Formalizes Step 4 of `arXiv:2405.08133` under standard Lean axioms:
binomial reindexing for `errCoeff` and `errCoeffDivGamma`, holomorphic factoring of the
`u`-integrand `(H_x(p, q) (u - p))^{-α} log^β (H_x(p, q) (u - p))` on `Metric.ball 0 p`,
Cauchy circle integral representation, quantitative `O(p^{-r} r^{Re(α) - 2 + δ})` bounds, and the
asymptotic equivalences for `α ∉ -ℕ` and `α = 0` (`β ≥ 1`).

## Main declarations

- `errCoeff_eq_zero_of_lt`, `errCoeffDivGamma_eq_zero_of_lt`, `errCoeffDivGamma_alpha_zero_one`:
  vanishing and `α = 0` boundary values of the logarithmic expansion coefficients.
- `errCoeffDivGammaFromL`, `sum_choose_errCoeffDivGammaFromL`, `sum_choose_errCoeffDivGamma`:
  binomial reindexing identity matching the Flajolet–Odlyzko expansion to `errCoeffDivGamma`.
- `uHankelIntegrand`, `analyticOnNhd_uHankelIntegrand`, `uHankelIntegrand_eq_sum`,
  `uHankelIntegral_eq_iteratedDeriv`: analyticity, branch expansion, and circle integral formula.
- `uHankelIntegral_sub_errCoeffDivGamma_isBigO`: quantitative `O(p^{-r} r^{Re(α) - 2 + δ})`
  asymptotic bound against the finite `errCoeffDivGamma` series.
- `lem_uInt_isEquivalent`, `lem_uInt_tsum_isEquivalent`, `lem_uInt_leading_isEquivalent`,
  `lem_uInt_alpha_zero_isEquivalent`: asymptotic equivalences from `\label{lem:uInt}`.

## Source correspondence

- `\label{lem:uInt}` (`FPSAC-Logarithmic-arXiv.tex`, lines 316–347): `lem_uInt_isEquivalent`,
  `lem_uInt_tsum_isEquivalent`, `uHankelIntegral_sub_errCoeffDivGamma_isBigO`,
  `sum_choose_errCoeffDivGamma`.

## Formalization Notes

- In `\label{lem:uInt}` (`FPSAC-Logarithmic-arXiv.tex`, line 316), the display for `\mathcal{E}_j`
  omits the exponent `^k` on `\log(-1 / (p H_x(p, q)))`; `errCoeff` and `errCoeffDivGamma`
  include the `^ k` exponent matching `\label{thm:logH}` and the proof on lines 331–345.
-/

public section

namespace Papers.arxiv_2405_08133

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped Nat

/-! ### Logarithmic expansion coefficients and binomial reindexing -/

/-- If `β < j`, then `errCoeff H p q α β j = 0`. -/
theorem errCoeff_eq_zero_of_lt (H : ℂ → ℂ → ℂ) (p q α : ℂ) {β j : ℕ} (h : β < j) :
    errCoeff H p q α β j = 0 := by simp [errCoeff_apply, Nat.choose_eq_zero_of_lt h]

/-- If `β < j`, then `errCoeffDivGamma H p q α β j = 0`. -/
theorem errCoeffDivGamma_eq_zero_of_lt (H : ℂ → ℂ → ℂ) (p q α : ℂ) {β j : ℕ} (h : β < j) :
    errCoeffDivGamma H p q α β j = 0 := by simp [errCoeffDivGamma_apply, Nat.choose_eq_zero_of_lt h]

/-- At `α = 0` and `j = 1`, `errCoeffDivGamma H p q 0 β 1 = β`. -/
theorem errCoeffDivGamma_alpha_zero_one (H : ℂ → ℂ → ℂ) (p q : ℂ) (β : ℕ) :
    errCoeffDivGamma H p q 0 β 1 = (β : ℂ) := by
  rw [errCoeffDivGamma_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Complex.deriv_inv_gamma_zero, Complex.Gamma_zero]

/-- Auxiliary normalized logarithmic expansion coefficient parametrized by the base log `L`. -/
noncomputable def errCoeffDivGammaFromL (L α : ℂ) (β j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    (β.choose j : ℂ) * (j.choose k : ℂ) * L ^ k *
      iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α

/-- Unfolding formula for `errCoeffDivGammaFromL`. -/
theorem errCoeffDivGammaFromL_def :
    errCoeffDivGammaFromL = fun (L α : ℂ) (β j : ℕ) ↦
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) * L ^ k *
          iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by rfl

@[simp]
theorem errCoeffDivGammaFromL_apply (L α : ℂ) (β j : ℕ) :
    errCoeffDivGammaFromL L α β j =
      ∑ k ∈ Finset.range (j + 1),
        (β.choose j : ℂ) * (j.choose k : ℂ) * L ^ k *
          iteratedDeriv (j - k) (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α := by rfl

/-- Specialization of `errCoeffDivGammaFromL` to `L = log (-1 / (p * partialX H p q))`. -/
theorem errCoeffDivGammaFromL_eq_errCoeffDivGamma
    (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β j : ℕ) :
    errCoeffDivGammaFromL (Complex.log (-1 / (p * partialX H p q))) α β j =
      errCoeffDivGamma H p q α β j := by rw [errCoeffDivGammaFromL_apply, errCoeffDivGamma_apply]

private lemma log_natCast_ne_zero {r : ℕ} (hr : 2 ≤ r) : (Real.log (r : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < r))).ne'

/-- Binomial reindexing equating the logarithmic derivative sum to `errCoeffDivGammaFromL`. -/
theorem sum_choose_errCoeffDivGammaFromL (L α : ℂ) (β : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∑ m ∈ Finset.range (β + 1),
        (β.choose m : ℂ) * L ^ (β - m) *
          iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α =
      (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGammaFromL L α β j / (Real.log r : ℂ) ^ j := by
  have hr1 : 1 ≤ r := by omega
  have hlog_ne : (Real.log (r : ℝ) : ℂ) ≠ 0 := log_natCast_ne_zero hr
  let invΓ := fun k : ℕ ↦ iteratedDeriv k (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α
  have hLHS :
      (∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * L ^ (β - m) *
          iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α) =
        (r : ℂ) ^ (α - 1) *
          ∑ p ∈ (Finset.range (β + 1)).sigma (fun m ↦ Finset.range (m + 1)),
            (β.choose p.1 : ℂ) * (p.1.choose p.2 : ℂ) *
              L ^ (β - p.1) * (Real.log r : ℂ) ^ (p.1 - p.2) * invΓ p.2 := by
    calc ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * L ^ (β - m) *
            iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α
        = ∑ m ∈ Finset.range (β + 1), ∑ k ∈ Finset.range (m + 1), (r : ℂ) ^ (α - 1) *
            ((β.choose m : ℂ) * (m.choose k : ℂ) *
              L ^ (β - m) * (Real.log r : ℂ) ^ (m - k) * invΓ k) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Complex.iteratedDeriv_cpow_mul_inv_gamma α m hr1, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [invΓ]; ring
      _ = _ := by simp_rw [← Finset.mul_sum, Finset.sum_sigma']
  have hRHS :
      ((r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
          ∑ j ∈ Finset.range (β + 1), errCoeffDivGammaFromL L α β j / (Real.log r : ℂ) ^ j) =
        (r : ℂ) ^ (α - 1) *
          ∑ q ∈ (Finset.range (β + 1)).sigma (fun j ↦ Finset.range (j + 1)),
            (β.choose q.1 : ℂ) * (q.1.choose q.2 : ℂ) *
              L ^ q.2 * (Real.log r : ℂ) ^ (β - q.1) * invΓ (q.1 - q.2) := by
    calc (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
            ∑ j ∈ Finset.range (β + 1), errCoeffDivGammaFromL L α β j / (Real.log r : ℂ) ^ j
        = (r : ℂ) ^ (α - 1) * ∑ j ∈ Finset.range (β + 1), ∑ k ∈ Finset.range (j + 1),
            (β.choose j : ℂ) * (j.choose k : ℂ) *
              L ^ k * (Real.log r : ℂ) ^ (β - j) * invΓ (j - k) := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjβ : j ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hlog_pow :
              (Real.log r : ℂ) ^ β = (Real.log r : ℂ) ^ (β - j) * (Real.log r : ℂ) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hjβ]
          rw [errCoeffDivGammaFromL_apply, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hlog_j : (Real.log r : ℂ) ^ j ≠ 0 := pow_ne_zero j hlog_ne
          dsimp only [invΓ]; rw [hlog_pow]; field_simp [hlog_j]
      _ = _ := by rw [Finset.sum_sigma']
  rw [hLHS, hRHS]
  congr 1
  refine Finset.sum_nbij' (fun p : Σ m : ℕ, ℕ ↦ ⟨(β - p.1) + p.2, β - p.1⟩)
    (fun q : Σ j : ℕ, ℕ ↦ ⟨β - q.2, q.1 - q.2⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega)))
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))) fun p hp ↦ ?_
  simp only [Finset.mem_sigma, Finset.mem_range] at hp
  have hp1 : p.1 ≤ β := Nat.lt_succ_iff.mp hp.1
  have hchC : (β.choose ((β - p.1) + p.2) : ℂ) * (((β - p.1) + p.2).choose (β - p.1) : ℂ) =
      (β.choose p.1 : ℂ) * (p.1.choose p.2 : ℂ) := by
    exact_mod_cast (by rw [Nat.choose_mul (Nat.le_add_right (β - p.1) p.2), Nat.choose_symm hp1,
      Nat.sub_sub_self hp1, Nat.add_sub_cancel_left] :
      β.choose ((β - p.1) + p.2) * ((β - p.1) + p.2).choose (β - p.1) =
        β.choose p.1 * p.1.choose p.2)
  have hexp1 : β - ((β - p.1) + p.2) = p.1 - p.2 := by omega
  have hexp2 : (β - p.1) + p.2 - (β - p.1) = p.2 := by omega
  dsimp
  rw [hexp1, hexp2, show (β.choose ((β - p.1) + p.2) : ℂ) *
      (((β - p.1) + p.2).choose (β - p.1) : ℂ) * L ^ (β - p.1) *
      (Real.log r : ℂ) ^ (p.1 - p.2) * invΓ p.2 =
      ((β.choose ((β - p.1) + p.2) : ℂ) * (((β - p.1) + p.2).choose (β - p.1) : ℂ)) *
        (L ^ (β - p.1) * (Real.log r : ℂ) ^ (p.1 - p.2) * invΓ p.2) by ring, hchC]
  ring

/-- Binomial reindexing equating the logarithmic derivative sum to `errCoeffDivGamma`. -/
theorem sum_choose_errCoeffDivGamma
    (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∑ m ∈ Finset.range (β + 1),
        (β.choose m : ℂ) * (Complex.log (-1 / (p * partialX H p q))) ^ (β - m) *
          iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α =
      (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j := by
  simpa only [errCoeffDivGammaFromL_eq_errCoeffDivGamma] using
    sum_choose_errCoeffDivGammaFromL (Complex.log (-1 / (p * partialX H p q))) α β hr

/-! ### Hankel integrand, analyticity, branch expansion, and circle integral -/

/-- Univariate integrand `(H_x(p, q) * (u - p)) ^ (-α) * log^β (H_x(p, q) * (u - p))`. -/
noncomputable def uHankelIntegrand
    (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β : ℕ) (u : ℂ) : ℂ :=
  (partialX H p q * (u - p)) ^ (-α) * (Complex.log (partialX H p q * (u - p))) ^ β

/-- Unfolding formula for `uHankelIntegrand`. -/
theorem uHankelIntegrand_def :
    uHankelIntegrand = fun (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β : ℕ) (u : ℂ) ↦
      (partialX H p q * (u - p)) ^ (-α) * (Complex.log (partialX H p q * (u - p))) ^ β := by rfl

@[simp]
theorem uHankelIntegrand_apply (H : ℂ → ℂ → ℂ) (p q α : ℂ) (β : ℕ) (u : ℂ) :
    uHankelIntegrand H p q α β u =
      (partialX H p q * (u - p)) ^ (-α) * (Complex.log (partialX H p q * (u - p))) ^ β := by rfl

private lemma one_sub_div_re_pos {p : ℝ} (hp : 0 < p) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) p) :
    0 < (1 - u / (p : ℂ)).re := by
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hnorm : ‖u / (p : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_lt_one hp]; exact hu
  simpa [Complex.sub_re] using sub_pos.mpr ((Complex.re_le_norm (u / (p : ℂ))).trans_lt hnorm)

private lemma partialX_mul_sub_eq {H : ℂ → ℂ → ℂ} {p q : ℝ} (hp : 0 < p) (u : ℂ) :
    partialX H p q * (u - (p : ℂ)) = (-(p : ℂ) * partialX H p q) * (1 - u / (p : ℂ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp [hp_ne]; ring

private lemma partialX_mul_sub_mem_slitPlane {H : ℂ → ℂ → ℂ} {p q : ℝ} (hp : 0 < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) p) :
    partialX H p q * (u - (p : ℂ)) ∈ Complex.slitPlane := by
  have hA_eq : -(p : ℂ) * partialX H p q = ((-(p : ℂ) * partialX H p q).re : ℂ) :=
    Complex.ext rfl hpos.2
  rw [partialX_mul_sub_eq hp u, hA_eq]
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.re_ofReal_mul]
  exact mul_pos hpos.1 (one_sub_div_re_pos hp hu)

/-- `uHankelIntegrand H p q α β` is complex-analytic on `Metric.ball 0 p`. -/
theorem analyticOnNhd_uHankelIntegrand
    {H : ℂ → ℂ → ℂ} {p q : ℝ} (α : ℂ) (β : ℕ) (hp : 0 < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0) :
    AnalyticOnNhd ℂ (uHankelIntegrand H p q α β) (Metric.ball 0 p) := fun u hu ↦ by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ partialX H p q * (z - (p : ℂ))) u :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hslit := partialX_mul_sub_mem_slitPlane hp hpos hu
  exact (hf.cpow analyticAt_const hslit).mul ((hf.clog hslit).pow β)

/-- Expansion of `uHankelIntegrand` on `Metric.ball 0 p` in powers of `1 - u / p` and
`-Complex.log (1 - u / p)`. -/
theorem uHankelIntegrand_eq_sum
    {H : ℂ → ℂ → ℂ} {p q : ℝ} (α : ℂ) (β : ℕ) (hp : 0 < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0)
    {u : ℂ} (hu : u ∈ Metric.ball 0 p) :
    uHankelIntegrand H p q α β u =
      (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
        ∑ m ∈ Finset.range (β + 1),
          (β.choose m : ℂ) *
            (Complex.log (-1 / ((p : ℂ) * partialX H p q))) ^ (β - m) *
            ((1 - u / (p : ℂ)) ^ (-α) * (-Complex.log (1 - u / (p : ℂ))) ^ m) := by
  let A : ℝ := (-(p : ℂ) * partialX H p q).re
  let w : ℂ := 1 - u / (p : ℂ)
  let L : ℂ := Complex.log (-1 / ((p : ℂ) * partialX H p q))
  have hA : 0 < A := hpos.1
  have hA_eq : -(p : ℂ) * partialX H p q = (A : ℂ) := Complex.ext rfl hpos.2
  have hAc_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hw_re : 0 < w.re := one_sub_div_re_pos hp hu
  have hw_ne : w ≠ 0 := fun hw0 ↦ by simp [hw0] at hw_re
  have hlogA : Complex.log (A : ℂ) = (Real.log A : ℂ) := (Complex.ofReal_log hA.le).symm
  have hlog_mul : Complex.log ((A : ℂ) * w) = Complex.log (A : ℂ) + Complex.log w := by
    have hexp : Complex.exp (Complex.log (A : ℂ) + Complex.log w) = (A : ℂ) * w := by
      rw [Complex.exp_add, Complex.exp_log hAc_ne, Complex.exp_log hw_ne]
    have him : (Complex.log (A : ℂ) + Complex.log w).im = (Complex.log w).im := by simp [hlogA]
    rw [← hexp, Complex.log_exp (him ▸ Complex.neg_pi_lt_log_im w) (him ▸ Complex.log_im_le_pi w)]
  have hcpow_mul : ((A : ℂ) * w) ^ (-α) = (A : ℂ) ^ (-α) * w ^ (-α) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hAc_ne hw_ne),
      Complex.cpow_def_of_ne_zero hAc_ne, Complex.cpow_def_of_ne_zero hw_ne,
      hlog_mul, add_mul, Complex.exp_add]
  have hL_eq : L = -Complex.log (A : ℂ) := by
    have hinv : (-1 : ℂ) / ((p : ℂ) * partialX H p q) = ((A⁻¹ : ℝ) : ℂ) := by
      rw [neg_div, one_div, ← inv_neg,
        show -((p : ℂ) * partialX H p q) = -(p : ℂ) * partialX H p q by ring,
        hA_eq, Complex.ofReal_inv]
    rw [show L = Complex.log (-1 / ((p : ℂ) * partialX H p q)) from rfl, hinv,
      ← Complex.ofReal_log (inv_pos.mpr hA).le, Real.log_inv, Complex.ofReal_neg, hlogA]
  have hlog_pow :
      (Complex.log ((A : ℂ) * w)) ^ β =
        (-1 : ℂ) ^ β * ∑ m ∈ Finset.range (β + 1),
          (β.choose m : ℂ) * L ^ (β - m) * (-Complex.log w) ^ m := by
    rw [show Complex.log ((A : ℂ) * w) = -((-Complex.log w) + L) by rw [hlog_mul, hL_eq]; ring,
      neg_eq_neg_one_mul, mul_pow, add_pow]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [uHankelIntegrand_apply, partialX_mul_sub_eq hp u, hA_eq, hcpow_mul, hlog_pow]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [w, L]; ring

/-- Cauchy circle integral formula for `uHankelIntegrand` along `C(0, r₁)` (`0 < r₁ < p`). -/
theorem uHankelIntegral_eq_iteratedDeriv
    {H : ℂ → ℂ → ℂ} {p q r₁ : ℝ} (α : ℂ) (β r : ℕ)
    (hp : 0 < p) (hr₁ : 0 < r₁) (hr₁p : r₁ < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1)) =
      iteratedDeriv r (uHankelIntegrand H p q α β) 0 / (r ! : ℂ) := by
  have hdiff : DifferentiableOn ℂ (uHankelIntegrand H p q α β) (Metric.closedBall 0 r₁) :=
    (analyticOnNhd_uHankelIntegrand α β hp hpos).differentiableOn.mono
      (Metric.closedBall_subset_ball hr₁p)
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr₁ r
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hcongr :
      (∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) =
        ∮ u in C(0, r₁), (1 / u ^ (r + 1)) * uHankelIntegrand H p q α β u := by
    refine circleIntegral.integral_congr hr₁.le fun u _ ↦ ?_
    rw [one_div, ← zpow_natCast, ← zpow_neg]; push_cast; ring
  rw [hcongr, hcauchy]
  have hpi := Complex.two_pi_I_ne_zero
  have hfac : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  field_simp

private lemma analyticAt_one_sub_cpow_mul_neg_log_pow (α : ℂ) (m : ℕ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) 0 := by
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z : ℂ)) 0 := analyticAt_const.sub analyticAt_id
  have h1 : (1 - (0 : ℂ)) ∈ Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
  exact (hf.cpow analyticAt_const h1).mul ((hf.clog h1).neg.pow m)

private lemma iteratedDeriv_comp_const_mul_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (c : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ f (c * z)) 0 = c ^ j * iteratedDeriv j f 0 := by
  suffices ∀ k : ℕ,
      (fun z ↦ iteratedDeriv k (fun w : ℂ ↦ f (c * w)) z) =ᶠ[𝓝 (0 : ℂ)]
        (fun z ↦ c ^ k * iteratedDeriv k f (c * z)) from (this j).eq_of_nhds.trans (by simp)
  intro k
  induction k with
  | zero => exact Filter.Eventually.of_forall fun z ↦ by simp
  | succ k ih =>
    have hlim : Tendsto (fun z : ℂ ↦ c * z) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using ((continuous_const_mul c).continuousAt (x := (0 : ℂ))).tendsto
    have hev_an : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (iteratedDeriv k f) (c * z) :=
      hlim.eventually <| hf.eventually_analyticAt.mono fun (x : ℂ) hy ↦ by
        rw [iteratedDeriv_eq_iterate]; exact hy.iterated_deriv k
    filter_upwards [ih.deriv, hev_an] with z hz hfz
    rw [iteratedDeriv_succ, hz, iteratedDeriv_succ]
    have hcomp : HasDerivAt (fun w : ℂ ↦ c ^ k * iteratedDeriv k f (c * w))
        (c ^ k * (deriv (iteratedDeriv k f) (c * z) * c)) z :=
      (hfz.differentiableAt.hasDerivAt.comp z
        (by simpa using (hasDerivAt_id z).const_mul c)).const_mul (c ^ k)
    rw [hcomp.deriv, pow_succ]; ring

private lemma iteratedDeriv_fun_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (r : ℕ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    iteratedDeriv r (fun z ↦ ∑ i ∈ s, f i z) 0 = ∑ i ∈ s, iteratedDeriv r (f i) 0 := by
  classical
  have hsum_an : ∀ t : Finset ι, (∀ i ∈ t, AnalyticAt ℂ (f i) 0) →
      AnalyticAt ℂ (fun z ↦ ∑ i ∈ t, f i z) 0 := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert a t ha iht =>
      rw [show (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z by
        ext z; exact Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z by
      ext z; exact Finset.sum_insert ha, Finset.sum_insert ha, iteratedDeriv_fun_add
      (hf a (Finset.mem_insert_self a s)).contDiffAt
      (hsum_an s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).contDiffAt,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Iterated derivative expansion of `uHankelIntegrand` at `0` in terms of standard univariate
logarithmic-power Taylor coefficients. -/
theorem iteratedDeriv_uHankelIntegrand_zero
    {H : ℂ → ℂ → ℂ} {p q : ℝ} (α : ℂ) (β r : ℕ) (hp : 0 < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0) :
    iteratedDeriv r (uHankelIntegrand H p q α β) 0 / (r ! : ℂ) =
      (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) * (p : ℂ) ^ (-(r : ℤ)) *
        ∑ m ∈ Finset.range (β + 1),
          (β.choose m : ℂ) * (Complex.log (-1 / ((p : ℂ) * partialX H p q))) ^ (β - m) *
            (iteratedDeriv r
              (fun z : ℂ ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) 0 / (r ! : ℂ)) := by
  let C : ℂ := (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α)
  let L : ℂ := Complex.log (-1 / ((p : ℂ) * partialX H p q))
  let g : ℕ → ℂ → ℂ := fun m u ↦
    (β.choose m : ℂ) * L ^ (β - m) *
      ((1 - (p : ℂ)⁻¹ * u) ^ (-α) * (-Complex.log (1 - (p : ℂ)⁻¹ * u)) ^ m)
  have hev :
      uHankelIntegrand H p q α β =ᶠ[𝓝 (0 : ℂ)] fun u ↦ C * ∑ m ∈ Finset.range (β + 1), g m u := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hp] with u hu
    rw [uHankelIntegrand_eq_sum α β hp hpos hu]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by simp [g, L, div_eq_inv_mul]
  have hg_an : ∀ m : ℕ, AnalyticAt ℂ (g m) 0 := fun m ↦ analyticAt_const.mul <|
    (analyticAt_one_sub_cpow_mul_neg_log_pow α m).comp_of_eq
      (analyticAt_const.mul analyticAt_id) (by simp)
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum_zero _ g r fun m _ ↦ hg_an m, mul_div_assoc, Finset.sum_div,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpz : ((p : ℂ)⁻¹) ^ r = (p : ℂ) ^ (-(r : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  have h1 : g m = fun u ↦ ((β.choose m : ℂ) * L ^ (β - m)) *
      ((fun z : ℂ ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) ((p : ℂ)⁻¹ * u)) := rfl
  rw [h1, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul_analytic (analyticAt_one_sub_cpow_mul_neg_log_pow α m)
      (p : ℂ)⁻¹ r, hpz]
  ring

/-! ### Quantitative asymptotic and `lem:uInt` equivalences -/

private lemma exists_finset_sum_mul_sub_bound {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f g : ι → ℕ → ℂ) (e : ℝ)
    (hfg : ∀ i ∈ s, ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ‖f i n - g i n‖ ≤ C * (n : ℝ) ^ e) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ‖∑ i ∈ s, a i * (f i n - g i n)‖ ≤ C * (n : ℝ) ^ e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, 0, fun _ _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨C₁, _, N₁, h1⟩ := hfg i (Finset.mem_insert_self i s)
    obtain ⟨C₂, _, N₂, h2⟩ := ih fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)
    refine ⟨‖a i‖ * C₁ + C₂, by positivity, max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Finset.sum_insert hi]
    calc ‖a i * (f i n - g i n) + ∑ j ∈ s, a j * (f j n - g j n)‖
        ≤ ‖a i * (f i n - g i n)‖ + ‖∑ j ∈ s, a j * (f j n - g j n)‖ := norm_add_le _ _
      _ ≤ ‖a i‖ * (C₁ * (n : ℝ) ^ e) + C₂ * (n : ℝ) ^ e := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (h1 n ((le_max_left _ _).trans hn))
            (norm_nonneg _)) (h2 n ((le_max_right _ _).trans hn))
      _ = (‖a i‖ * C₁ + C₂) * (n : ℝ) ^ e := by ring

/-- Quantitative `O(p^{-r} r^{Re(α) - 2 + δ})` error bound for the `u`-circle integral against the
finite `errCoeffDivGamma` asymptotic series. -/
theorem uHankelIntegral_sub_errCoeffDivGamma_isBigO
    {H : ℂ → ℂ → ℂ} {p q r₁ : ℝ} (α : ℂ) (β : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hp : 0 < p) (hr₁ : 0 < r₁) (hr₁p : r₁ < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0) :
    (fun r : ℕ ↦ ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) -
      (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) * (p : ℂ) ^ (-(r : ℤ)) *
        (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j)
      =O[atTop] (fun r : ℕ ↦ (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ)) := by
  let L : ℂ := Complex.log (-1 / ((p : ℂ) * partialX H p q))
  let a : ℕ → ℂ := fun m ↦ (β.choose m : ℂ) * L ^ (β - m)
  let f : ℕ → ℕ → ℂ := fun m r ↦
    iteratedDeriv r (fun z : ℂ ↦ (1 - z) ^ (-α) * (-Complex.log (1 - z)) ^ m) 0 / (r ! : ℂ)
  let g : ℕ → ℕ → ℂ := fun m r ↦
    iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α
  obtain ⟨C₀, hC₀, N₀, hbd⟩ := exists_finset_sum_mul_sub_bound (Finset.range (β + 1)) a f g
    (α.re - 2 + δ) fun m _ ↦
      Combinatorics.Analytic.norm_iteratedDeriv_one_sub_cpow_mul_neg_log_pow_sub_le α m hδ
  let C_pref : ℂ := (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α)
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖C_pref‖ * C₀, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with r hr
  have hLHS : ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) =
      C_pref * (p : ℂ) ^ (-(r : ℤ)) * ∑ m ∈ Finset.range (β + 1), a m * f m r := by
    rw [uHankelIntegral_eq_iteratedDeriv α β r hp hr₁ hr₁p hpos,
      iteratedDeriv_uHankelIntegrand_zero α β r hp hpos]
  have hRHS : (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) * (p : ℂ) ^ (-(r : ℤ)) *
        (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j =
      C_pref * (p : ℂ) ^ (-(r : ℤ)) * ∑ m ∈ Finset.range (β + 1), a m * g m r := by
    calc _ = C_pref * (p : ℂ) ^ (-(r : ℤ)) * ((r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
            ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j) := by
          dsimp only [C_pref]; ring
      _ = _ := by rw [← sum_choose_errCoeffDivGamma H p q α β ((le_max_left _ _).trans hr)]
  have hsub : ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) -
      (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) * (p : ℂ) ^ (-(r : ℤ)) *
        (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j =
      C_pref * (p : ℂ) ^ (-(r : ℤ)) * ∑ m ∈ Finset.range (β + 1), a m * (f m r - g m r) := by
    rw [hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hnorm_p : ‖(p : ℂ) ^ (-(r : ℤ))‖ = (p : ℝ) ^ (-(r : ℤ)) := by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hnorm_rhs : ‖(p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ)‖ =
      (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ) :=
    Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hp.le _) (Real.rpow_nonneg (by positivity) _))
  rw [hsub, norm_mul, norm_mul, hnorm_p, hnorm_rhs]
  calc ‖C_pref‖ * (p : ℝ) ^ (-(r : ℤ)) * ‖∑ m ∈ Finset.range (β + 1), a m * (f m r - g m r)‖
      ≤ ‖C_pref‖ * (p : ℝ) ^ (-(r : ℤ)) * (C₀ * (r : ℝ) ^ (α.re - 2 + δ)) :=
        mul_le_mul_of_nonneg_left (hbd r ((le_max_right _ _).trans hr)) (by positivity)
    _ = ‖C_pref‖ * C₀ * ((p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ)) := by ring

private lemma one_le_log_natCast_of_three_le {r : ℕ} (hr : 3 ≤ r) : 1 ≤ Real.log (r : ℝ) :=
  (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1)
    (Real.exp_one_lt_d9.trans (by linarith [show (3 : ℝ) ≤ r by exact_mod_cast hr])).le

private lemma tendsto_finset_sum_inv_log_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (e : ι → ℕ) (he : ∀ i ∈ s, 1 ≤ e i) :
    Tendsto (fun r : ℕ ↦ ∑ i ∈ s, c i / (Real.log (r : ℝ) : ℂ) ^ e i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hinv : Tendsto (fun r : ℕ ↦ ((Real.log (r : ℝ)) ^ e a)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by have := he a (Finset.mem_insert_self a s); omega)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
    have h1 : Tendsto (fun r : ℕ ↦ c a * (((Real.log (r : ℝ) ^ e a)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 (c a * ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)
    rw [Complex.ofReal_zero, mul_zero] at h1
    have ha_lim : Tendsto (fun r : ℕ ↦ c a / (Real.log (r : ℝ) : ℂ) ^ e a) atTop (𝓝 0) :=
      h1.congr fun r ↦ by push_cast [div_eq_mul_inv]; rfl
    simpa only [add_zero] using ha_lim.add (ih fun i hi ↦ he i (Finset.mem_insert_of_mem hi))

private lemma isLittleO_p_zpow_rpow_half {p : ℝ} (hp : 0 < p) (r₀ : ℝ) (k : ℕ)
    {c : ℝ} (hc : 0 < c) (scale : ℕ → ℂ)
    (hsc_norm : ∀ r ≥ 3,
      ‖scale r‖ = c * (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ r₀ * (Real.log (r : ℝ)) ^ k) :
    (fun r : ℕ ↦ (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (r₀ - 1 / 2)) =o[atTop] scale := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ r : ℕ in atTop, (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε * c :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds (mul_pos hε hc))
  filter_upwards [eventually_ge_atTop 3, hev] with r hr hre
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog_k : 1 ≤ (Real.log (r : ℝ)) ^ k := one_le_pow₀ (one_le_log_natCast_of_three_le hr)
  have hsplit : (r : ℝ) ^ (r₀ - 1 / 2) = (r : ℝ) ^ r₀ * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
  have hnorm_lhs : ‖(p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (r₀ - 1 / 2)‖ =
      (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (r₀ - 1 / 2) :=
    Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hp.le _) (Real.rpow_nonneg hr_pos.le _))
  rw [hnorm_lhs, hsc_norm r hr, hsplit]
  calc (p : ℝ) ^ (-(r : ℤ)) * ((r : ℝ) ^ r₀ * (r : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ (p : ℝ) ^ (-(r : ℤ)) * ((r : ℝ) ^ r₀ * (ε * c)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hre (Real.rpow_nonneg hr_pos.le _)) (zpow_nonneg hp.le _)
    _ = ε * (c * (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ r₀ * 1) := by ring
    _ ≤ ε * (c * (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ r₀ * (Real.log (r : ℝ)) ^ k) := by gcongr

private lemma lem_uInt_series_isEquivalent_leading
    {H : ℂ → ℂ → ℂ} {p q : ℝ} {α : ℂ} (β : ℕ)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun r : ℕ ↦ (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
        (r : ℂ) ^ (α - 1) / Complex.Gamma α * (p : ℂ) ^ (-(r : ℤ)) * (Real.log r : ℂ) ^ β *
        (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log r : ℂ) ^ j)) ~[atTop]
      (fun r : ℕ ↦ (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
        (r : ℂ) ^ (α - 1) / Complex.Gamma α * (p : ℂ) ^ (-(r : ℤ)) *
        (Real.log r : ℂ) ^ β) := by
  have h1_lim : Tendsto (fun r : ℕ ↦ (1 : ℂ) +
      ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log r : ℂ) ^ j) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_finset_sum_inv_log_zero _ _ _ fun j hj ↦ (Finset.mem_Ico.mp hj).1)
  refine Asymptotics.isEquivalent_of_tendsto_one (h1_lim.congr' ?_)
  filter_upwards [eventually_ge_atTop 3] with r hr
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hA : (-(p : ℂ) * partialX H p q) ^ (-α) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl fun h0 ↦ by rw [h0] at hpos; exact hpos.1.false
  have hA' : (-((p : ℂ) * partialX H p q)) ^ (-α) ≠ 0 := by
    rw [show -((p : ℂ) * partialX H p q) = -(p : ℂ) * partialX H p q by ring]; exact hA
  have hlog : (Real.log (r : ℝ) : ℂ) ≠ 0 := log_natCast_ne_zero (by omega)
  have hpow_r : (r : ℂ) ^ (α - 1) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; exact Or.inl (Nat.cast_ne_zero.mpr (by omega))
  have hp_ne : (p : ℂ) ^ (-(r : ℤ)) ≠ 0 := zpow_ne_zero _ fun hp0 ↦ by
    have hp0' : p = 0 := Complex.ofReal_eq_zero.mp hp0
    rw [hp0', Complex.ofReal_zero, neg_zero, zero_mul] at hpos; exact hpos.1.false
  rw [Pi.div_apply]; field_simp [hΓ, hA, hA', hlog, hpow_r, hp_ne]

/-- **Lemma `lem:uInt` (`arXiv:2405.08133`, lines 316–322)**: leading asymptotic equivalence of the
`u`-circle integral for `α ∉ -ℕ`. -/
theorem lem_uInt_leading_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q r₁ : ℝ} {α : ℂ} (β : ℕ)
    (hp : 0 < p) (hr₁ : 0 < r₁) (hr₁p : r₁ < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun r : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) ~[atTop]
      (fun r : ℕ ↦ (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
        (r : ℂ) ^ (α - 1) / Complex.Gamma α * (p : ℂ) ^ (-(r : ℤ)) *
        (Real.log r : ℂ) ^ β) := by
  let L0 : ℕ → ℂ := fun r ↦ (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
    (r : ℂ) ^ (α - 1) / Complex.Gamma α * (p : ℂ) ^ (-(r : ℤ)) * (Real.log r : ℂ) ^ β
  let S : ℕ → ℂ := fun r ↦ L0 r *
    (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log r : ℂ) ^ j)
  let lhs : ℕ → ℂ := fun r ↦ (2 * Real.pi * Complex.I)⁻¹ *
    ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hA : (-(p : ℂ) * partialX H p q) ^ (-α) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl fun h0 ↦ by rw [h0] at hpos; exact hpos.1.false
  have hc_pos : 0 < ‖(-(p : ℂ) * partialX H p q) ^ (-α) / Complex.Gamma α‖ :=
    norm_pos_iff.mpr (div_ne_zero hA hΓ)
  have hS_eq : ∀ r : ℕ, S r = (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
      (p : ℂ) ^ (-(r : ℤ)) * (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β *
      ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j := by
    intro r
    have herr_div : ∀ j : ℕ,
        errCoeffDivGamma H p q α β j = (Complex.Gamma α)⁻¹ * errCoeff H p q α β j := fun j ↦ by
      rw [errCoeff_eq_gamma_mul_errCoeffDivGamma, inv_mul_cancel_left₀ hΓ]
    have hsum_split :
        ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log r : ℂ) ^ j =
          (Complex.Gamma α)⁻¹ *
            (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log r : ℂ) ^ j) := by
      simp_rw [herr_div, div_eq_mul_inv, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos β),
        errCoeff_zero H p q hΓ β, pow_zero, inv_one, mul_one]
    rw [hsum_split]; dsimp only [S, L0]; ring
  have hbigO : (fun r : ℕ ↦ lhs r - S r) =O[atTop]
      (fun r : ℕ ↦ (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (α.re - 2 + 1 / 2)) :=
    (uHankelIntegral_sub_errCoeffDivGamma_isBigO α β (by norm_num : (0 : ℝ) < 1 / 2)
      hp hr₁ hr₁p hpos).congr_left fun r ↦ by dsimp only [lhs]; rw [hS_eq r]
  have hlittleO := isLittleO_p_zpow_rpow_half hp (α.re - 1) β hc_pos L0 fun r hr ↦ by
    have hlog_nn : 0 ≤ Real.log (r : ℝ) := by linarith [one_le_log_natCast_of_three_le hr]
    have hnorm_r : ‖(r : ℂ) ^ (α - 1)‖ = (r : ℝ) ^ (α.re - 1) := by
      simpa only [Complex.ofReal_natCast, Complex.sub_re, Complex.one_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (by omega : 0 < r)) (α - 1)
    have hL0_norm : L0 r = (-1 : ℂ) ^ β * ((-(p : ℂ) * partialX H p q) ^ (-α) / Complex.Gamma α) *
        (p : ℂ) ^ (-(r : ℤ)) * (r : ℂ) ^ (α - 1) * (Real.log r : ℂ) ^ β := by
      dsimp only [L0]; ring
    rw [hL0_norm, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hp.le, hnorm_r, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  have hexp : α.re - 1 - 1 / 2 = α.re - 2 + 1 / 2 := by ring
  have herr_o : (fun r ↦ lhs r - S r) =o[atTop] L0 :=
    hbigO.trans_isLittleO (hlittleO.congr_left fun r ↦ by simp only [hexp])
  exact (Asymptotics.IsEquivalent.add_isLittleO (lem_uInt_series_isEquivalent_leading β hpos hα)
    herr_o).congr_left (Filter.Eventually.of_forall fun r ↦ by simp [lhs, S, L0])

/-- **Lemma `lem:uInt` (`arXiv:2405.08133`, lines 316–322)**: verbatim asymptotic equivalence
with the finite logarithmic correction `1 + ∑_{j=1}^β \mathcal{E}_j / log^j r` for `α ∉ -ℕ`. -/
theorem lem_uInt_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q r₁ : ℝ} {α : ℂ} (β : ℕ)
    (hp : 0 < p) (hr₁ : 0 < r₁) (hr₁p : r₁ < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun r : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) ~[atTop]
      (fun r : ℕ ↦ (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
        (r : ℂ) ^ (α - 1) / Complex.Gamma α * (p : ℂ) ^ (-(r : ℤ)) * (Real.log r : ℂ) ^ β *
        (1 + ∑ j ∈ Finset.Ico 1 (β + 1), errCoeff H p q α β j / (Real.log r : ℂ) ^ j)) :=
  (lem_uInt_leading_isEquivalent β hp hr₁ hr₁p hpos hα).trans
    (lem_uInt_series_isEquivalent_leading β hpos hα).symm

/-- **Lemma `lem:uInt` (`arXiv:2405.08133`, lines 316–322)**: `tsum` form matching
`1 + ∑_{j ≥ 1} \mathcal{E}_j / log^j r` for `α ∉ -ℕ`. -/
theorem lem_uInt_tsum_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q r₁ : ℝ} {α : ℂ} (β : ℕ)
    (hp : 0 < p) (hr₁ : 0 < r₁) (hr₁p : r₁ < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0)
    (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun r : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q α β u * u ^ (-((r : ℤ) + 1))) ~[atTop]
      (fun r : ℕ ↦ (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
        (r : ℂ) ^ (α - 1) / Complex.Gamma α * (p : ℂ) ^ (-(r : ℤ)) * (Real.log r : ℂ) ^ β *
        (1 + ∑' j : ℕ, errCoeff H p q α β (j + 1) / (Real.log r : ℂ) ^ (j + 1))) := by
  refine (lem_uInt_isEquivalent β hp hr₁ hr₁p hpos hα).congr_right
    (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only; congr 2
  have hsupp : ∀ j ∉ Finset.range β,
      errCoeff H p q α β (j + 1) / (Real.log r : ℂ) ^ (j + 1) = 0 := fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    rw [errCoeff_eq_zero_of_lt H p q α (by omega), zero_div]
  rw [tsum_eq_sum hsupp, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]

/-- **Lemma `lem:uInt` at `α = 0` (`β ≥ 1`)**: leading asymptotic equivalence when `1 / Γ(0) = 0`
cancels the `j = 0` term and `d/dt (1 / Γ(t))|_{t = 0} = 1` gives the `j = 1` leading term. -/
theorem lem_uInt_alpha_zero_isEquivalent
    {H : ℂ → ℂ → ℂ} {p q r₁ : ℝ} {β : ℕ} (hβ : 1 ≤ β)
    (hp : 0 < p) (hr₁ : 0 < r₁) (hr₁p : r₁ < p)
    (hpos : 0 < (-(p : ℂ) * partialX H p q).re ∧ (-(p : ℂ) * partialX H p q).im = 0) :
    (fun r : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∮ u in C(0, r₁), uHankelIntegrand H p q 0 β u * u ^ (-((r : ℤ) + 1))) ~[atTop]
      (fun r : ℕ ↦ (-1 : ℂ) ^ β * (β : ℂ) * (p : ℂ) ^ (-(r : ℤ)) *
        (Real.log r : ℂ) ^ (β - 1) / (r : ℂ)) := by
  let L₀ : ℕ → ℂ := fun r ↦
    (-1 : ℂ) ^ β * (β : ℂ) * (p : ℂ) ^ (-(r : ℤ)) * (Real.log r : ℂ) ^ (β - 1) / (r : ℂ)
  let S₀ : ℕ → ℂ := fun r ↦
    (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-(0 : ℂ)) * (p : ℂ) ^ (-(r : ℤ)) *
      (r : ℂ) ^ ((0 : ℂ) - 1) * (Real.log r : ℂ) ^ β *
      ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q 0 β j / (Real.log r : ℂ) ^ j
  have hbigO := uHankelIntegral_sub_errCoeffDivGamma_isBigO (H := H) (p := p) (q := q) (r₁ := r₁)
    0 β (by norm_num : (0 : ℝ) < 1 / 2) hp hr₁ hr₁p hpos
  have hlittleO := isLittleO_p_zpow_rpow_half hp (-1) (β - 1) (Nat.cast_pos.mpr hβ) L₀
    fun r hr ↦ by
      have hlog_nn : 0 ≤ Real.log (r : ℝ) := by linarith [one_le_log_natCast_of_three_le hr]
      dsimp only [L₀]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_natCast, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hp.le, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        div_eq_mul_inv, ← Real.rpow_neg_one]; ring
  have hexp : (-1 : ℝ) - 1 / 2 = (0 : ℂ).re - 2 + 1 / 2 := by simp; norm_num
  have herr_o :
      (fun r : ℕ ↦ ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ u in C(0, r₁), uHankelIntegrand H p q 0 β u * u ^ (-((r : ℤ) + 1))) - S₀ r)
        =o[atTop] L₀ := hbigO.trans_isLittleO (hlittleO.congr_left fun r ↦ by simp only [hexp])
  have h1_lim : Tendsto (fun r : ℕ ↦ (1 : ℂ) + ∑ j ∈ Finset.Ico 2 (β + 1),
      (errCoeffDivGamma H p q 0 β j / (β : ℂ)) / (Real.log r : ℂ) ^ (j - 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add
      (tendsto_finset_sum_inv_log_zero _ _ _ fun j hj ↦ by
        have := (Finset.mem_Ico.mp hj).1; omega)
  have hS₀_equiv : S₀ ~[atTop] L₀ := by
    refine Asymptotics.isEquivalent_of_tendsto_one (h1_lim.congr' ?_)
    filter_upwards [eventually_ge_atTop 3] with r hr
    have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_ne : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : (Real.log (r : ℝ) : ℂ) ≠ 0 := log_natCast_ne_zero (by omega)
    have hp_ne : (p : ℂ) ^ (-(r : ℤ)) ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')
    have hS_split : S₀ r =
        (-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ)) * (r : ℂ)⁻¹ * (Real.log r : ℂ) ^ β *
          ((β : ℂ) / (Real.log r : ℂ) + ∑ j ∈ Finset.Ico 2 (β + 1),
            errCoeffDivGamma H p q 0 β j / (Real.log r : ℂ) ^ j) := by
      dsimp only [S₀]
      rw [neg_zero, Complex.cpow_zero, mul_one, zero_sub, Complex.cpow_neg_one,
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos β),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < β + 1),
        errCoeffDivGamma_zero, Complex.Gamma_zero, inv_zero, zero_div, zero_add,
        errCoeffDivGamma_alpha_zero_one, pow_one]
    have hlog_β : (Real.log (r : ℝ) : ℂ) ^ β =
        (Real.log (r : ℝ) : ℂ) ^ (β - 1) * (Real.log (r : ℝ) : ℂ) := by
      conv_lhs => rw [show β = (β - 1) + 1 by omega, pow_add, pow_one]
    have hterm1 : ((-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ)) * (r : ℂ)⁻¹ * (Real.log r : ℂ) ^ β *
        ((β : ℂ) / (Real.log r : ℂ))) / L₀ r = 1 := by
      dsimp only [L₀]; rw [hlog_β]; field_simp [hr_ne, hβ_ne, hlog_ne, hp_ne]
    rw [Pi.div_apply, hS_split, mul_add, add_div, hterm1, Finset.mul_sum, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hlog_pow : (Real.log (r : ℝ) : ℂ) ^ j =
        (Real.log (r : ℝ) : ℂ) ^ (j - 1) * (Real.log (r : ℝ) : ℂ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_add, pow_one]
    dsimp only [L₀]; rw [hlog_β, hlog_pow]
    field_simp [hr_ne, hβ_ne, hlog_ne, hp_ne, pow_ne_zero (j - 1) hlog_ne]
  exact (Asymptotics.IsEquivalent.add_isLittleO hS₀_equiv herr_o).congr_left
    (Filter.Eventually.of_forall fun r ↦ by simp only [Pi.add_apply]; ring)

end Papers.arxiv_2405_08133
