module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyuan Zhou, Roland R. Netz, Benjamin A.
   Dalton, "Rapid state-recrossing kinetics in non-Markovian systems", arXiv:2403.06604 (v1),
   https://arxiv.org/abs/2403.06604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06604.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Multi-Exponential Series Decomposition and Grote–Hynes Reaction-Time Analysis

This module formalizes the multi-exponential passage-time series decomposition, mode-weight
amplification, mean passage-time ordering, and Grote–Hynes barrier-crossing frequency analysis
for Zhou, Netz, and Dalton, *"Rapid state-recrossing kinetics in non-Markovian systems"*
(`arXiv:2403.06604v1`).

## Main declarations

* `Papers.«arxiv-2403.06604».setIntegral_expSeriesFfp_Ioi`,
  `Papers.«arxiv-2403.06604».setIntegral_expSeriesAfp_Ioi`: unit normalization on `(0, \infty)` of
  the `N`-component first-to-first and all-to-first passage-time densities.
* `Papers.«arxiv-2403.06604».setIntegral_Ioi_expSeriesFfp_eq`,
  `Papers.«arxiv-2403.06604».setIntegral_mul_expSeriesFfp_Ioi`,
  `Papers.«arxiv-2403.06604».expSeriesAfp_eq_tail_ratio`: exact derivation of
  `P_{\mathrm{afp}}(\tau)` as the normalized survival-function tail ratio of `P_{\mathrm{ffp}}`.
* `Papers.«arxiv-2403.06604».mean_expSeriesFfp`, `Papers.«arxiv-2403.06604».mean_expSeriesAfp`:
  first moments `\tau_{\mathrm{ffp}}` and `\tau_{\mathrm{afp}}` in terms of exponential mode
  weights and timescales.
* `Papers.«arxiv-2403.06604».expSeriesAfp_eq_expSeriesFfp_of_one`,
  `Papers.«arxiv-2403.06604».modeWeightRatio_afp_eq`,
  `Papers.«arxiv-2403.06604».meanFfp_lt_meanAfp_of_strictAnti`: Markovian collapse for `N = 1`,
  slow-mode weight amplification by `\tau^{\mathrm{exp}}_i / \tau^{\mathrm{exp}}_j`, and strict
  inequality `\tau_{\mathrm{ffp}} < \tau_{\mathrm{afp}} < \tau^{\mathrm{exp}}_0` for `N \ge 2`.
* `Papers.«arxiv-2403.06604».groteHynesPoly_eq_zero_iff_freq_eq`,
  `Papers.«arxiv-2403.06604».existsUnique_groteHynesFreq`,
  `Papers.«arxiv-2403.06604».groteHynesTime_gt_tst`: unique positive Grote–Hynes reactive
  frequency `\lambda_{\mathrm{GH}} \in (0, \omega_{\mathrm{b}})` and slowdown
  `\tau_{\mathrm{TST}} < \tau_{\mathrm{GH}}`.

## Source correspondence

* Section *Results* (`Article.tex:97, 107-135`):
  Eqs. `Dist_Rel_main`, `Exp_ffp`, `Exp_afp`, mode-weight amplification, mean passage-time
  ordering, and Grote–Hynes reaction-time comparison (`Fig_3`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2403_06604

/-! ### Auxiliary Exponential Moment Integrals and Normalization Positivity -/

private lemma integrableOn_exp_neg_div_Ioi {τExp : ℝ} (hτ : 0 < τExp) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / τExp)) (Ioi c) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-t / τExp)) = fun t : ℝ ↦ Real.exp (-τExp⁻¹ * t) := by
    ext t
    congr 1
    ring
  rw [hfun, TauCeti.integrableOn_exp_mul_Ioi_iff]
  exact neg_lt_zero.mpr (inv_pos.mpr hτ)

private lemma integral_exp_neg_div_Ioi {τExp : ℝ} (hτ : 0 < τExp) (c : ℝ) :
    ∫ t in Ioi c, Real.exp (-t / τExp) = τExp * Real.exp (-c / τExp) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-t / τExp)) = fun t : ℝ ↦ Real.exp (-τExp⁻¹ * t) := by
    ext t
    congr 1
    ring
  have ha : -τExp⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hτ)
  rw [hfun, integral_exp_mul_Ioi ha c]
  have hexp : -τExp⁻¹ * c = -c / τExp := by ring
  rw [hexp]
  field_simp [hτ.ne']

private lemma integrableOn_mul_exp_neg_div_Ioi {τExp : ℝ} (hτ : 0 < τExp) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t / τExp)) (Ioi (0 : ℝ)) := by
  have hfun : (fun t : ℝ ↦ t * Real.exp (-t / τExp)) =
      fun t : ℝ ↦ t ^ (1 : ℕ) * Real.exp (-(τExp⁻¹ * t)) := by
    ext t
    rw [pow_one]
    congr 2
    ring
  rw [hfun]
  exact TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (inv_pos.mpr hτ)

private lemma integral_mul_exp_neg_div_Ioi {τExp : ℝ} (hτ : 0 < τExp) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t / τExp) = τExp ^ 2 := by
  have hfun : (fun t : ℝ ↦ t * Real.exp (-t / τExp)) =
      fun t : ℝ ↦ t ^ (1 : ℕ) * Real.exp (-(τExp⁻¹ * t)) := by
    ext t
    rw [pow_one]
    congr 2
    ring
  rw [hfun, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (inv_pos.mpr hτ)]
  simp only [Nat.factorial_one, Nat.cast_one, Nat.reduceAdd, one_div, inv_pow, inv_inv]

private lemma sum_mul_pos {N : ℕ} (hN : 0 < N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) :
    0 < ∑ n : Fin N, α n * τExp n := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun n _ ↦ mul_pos (hα n) (hτ n)) Finset.univ_nonempty

private lemma sum_mul_sq_pos {N : ℕ} (hN : 0 < N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) :
    0 < ∑ n : Fin N, α n * τExp n ^ 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun n _ ↦ mul_pos (hα n) (sq_pos_of_pos (hτ n))) Finset.univ_nonempty

/-! ### Normalization, Tail Ratio, and First Moments of Multi-Exponential Series -/

/-- The survival integral `\int_\tau^\infty P_{\mathrm{ffp}}(\tau')\,d\tau'` of the
`N`-component exponential series equals
`(\sum_n \alpha_n \tau^{\mathrm{exp}}_n e^{-\tau / \tau^{\mathrm{exp}}_n}) /
(\sum_n \alpha_n \tau^{\mathrm{exp}}_n)` for every `\tau \ge 0`. -/
theorem setIntegral_Ioi_expSeriesFfp_eq {N : ℕ} {α τExp : Fin N → ℝ}
    (hτ : ∀ n, 0 < τExp n) {τ : ℝ} (_hτ0 : 0 ≤ τ) :
    ∫ τ' in Ioi τ, expSeriesFfp α τExp τ' =
      (∑ n : Fin N, α n * τExp n * Real.exp (-τ / τExp n)) /
        (∑ n : Fin N, α n * τExp n) := by
  have hfun : (fun τ' ↦ expSeriesFfp α τExp τ') =
      fun τ' ↦ (∑ n : Fin N, α n * Real.exp (-τ' / τExp n)) *
        (∑ n : Fin N, α n * τExp n)⁻¹ := by
    ext τ'
    rw [expSeriesFfp_apply, div_eq_mul_inv]
  rw [hfun, integral_mul_const, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm : ∀ n : Fin N,
        α n * ∫ τ' in Ioi τ, Real.exp (-τ' / τExp n) =
          α n * τExp n * Real.exp (-τ / τExp n) := by
      intro n
      rw [integral_exp_neg_div_Ioi (hτ n) τ]
      ring
    simp_rw [hterm, div_eq_mul_inv]
  · intro n _
    exact (integrableOn_exp_neg_div_Ioi (hτ n) τ).const_mul (α n)

/-- Unit normalization `\int_0^\infty P_{\mathrm{ffp}}(\tau)\,d\tau = 1` of the `N`-component
first-to-first passage-time density when `0 < N`, `0 < \alpha_n`, and
`0 < \tau^{\mathrm{exp}}_n`. -/
theorem setIntegral_expSeriesFfp_Ioi {N : ℕ} (hN : 0 < N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) :
    ∫ τ in Ioi (0 : ℝ), expSeriesFfp α τExp τ = 1 := by
  rw [setIntegral_Ioi_expSeriesFfp_eq hτ le_rfl]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  exact div_self (sum_mul_pos hN hα hτ).ne'

/-- Unit normalization `\int_0^\infty P_{\mathrm{afp}}(\tau)\,d\tau = 1` of the `N`-component
all-to-first passage-time density when `0 < N`, `0 < \alpha_n`, and
`0 < \tau^{\mathrm{exp}}_n`. -/
theorem setIntegral_expSeriesAfp_Ioi {N : ℕ} (hN : 0 < N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) :
    ∫ τ in Ioi (0 : ℝ), expSeriesAfp α τExp τ = 1 := by
  have hfun : (fun τ ↦ expSeriesAfp α τExp τ) =
      fun τ ↦ (∑ n : Fin N, α n * τExp n * Real.exp (-τ / τExp n)) *
        (∑ n : Fin N, α n * τExp n ^ 2)⁻¹ := by
    ext τ
    rw [expSeriesAfp_apply, div_eq_mul_inv]
  rw [hfun, integral_mul_const, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm : ∀ n : Fin N,
        α n * τExp n * ∫ τ in Ioi (0 : ℝ), Real.exp (-τ / τExp n) =
          α n * τExp n ^ 2 := by
      intro n
      rw [integral_exp_neg_div_Ioi (hτ n) 0]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      ring
    simp_rw [hterm, ← div_eq_mul_inv]
    exact div_self (sum_mul_sq_pos hN hα hτ).ne'
  · intro n _
    exact (integrableOn_exp_neg_div_Ioi (hτ n) 0).const_mul (α n * τExp n)

/-- First moment `\int_0^\infty P_{\mathrm{ffp}}(\tau')\,\tau'\,d\tau'` written with `\tau'` on
the right, equal to `(\sum_n \alpha_n (\tau^{\mathrm{exp}}_n)^2) /
(\sum_n \alpha_n \tau^{\mathrm{exp}}_n)`. -/
theorem setIntegral_mul_expSeriesFfp_Ioi {N : ℕ} {α τExp : Fin N → ℝ}
    (hτ : ∀ n, 0 < τExp n) :
    ∫ τ' in Ioi (0 : ℝ), expSeriesFfp α τExp τ' * τ' =
      (∑ n : Fin N, α n * τExp n ^ 2) / (∑ n : Fin N, α n * τExp n) := by
  have hfun : (fun τ' ↦ expSeriesFfp α τExp τ' * τ') =
      fun τ' ↦ (∑ n : Fin N, α n * (τ' * Real.exp (-τ' / τExp n))) *
        (∑ n : Fin N, α n * τExp n)⁻¹ := by
    ext τ'
    rw [expSeriesFfp_apply, div_mul_eq_mul_div, Finset.sum_mul, div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hfun, integral_mul_const, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm : ∀ n : Fin N,
        α n * ∫ τ' in Ioi (0 : ℝ), τ' * Real.exp (-τ' / τExp n) =
          α n * τExp n ^ 2 := by
      intro n
      rw [integral_mul_exp_neg_div_Ioi (hτ n)]
    simp_rw [hterm, div_eq_mul_inv]
  · intro n _
    exact (integrableOn_mul_exp_neg_div_Ioi (hτ n)).const_mul (α n)

/-- Exact derivation of the multi-exponential all-to-first passage-time density `P_{\mathrm{afp}}`
from `P_{\mathrm{ffp}}` via the tail-integral relation
`P_{\mathrm{afp}}(\tau) = (\int_\tau^\infty P_{\mathrm{ffp}}(\tau')\,d\tau') /
(\int_0^\infty P_{\mathrm{ffp}}(\tau')\,\tau'\,d\tau')` for all `\tau \ge 0`. -/
theorem expSeriesAfp_eq_tail_ratio {N : ℕ} (hN : 0 < N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    expSeriesAfp α τExp τ =
      (∫ τ' in Ioi τ, expSeriesFfp α τExp τ') /
        (∫ τ' in Ioi (0 : ℝ), expSeriesFfp α τExp τ' * τ') := by
  rw [setIntegral_Ioi_expSeriesFfp_eq hτ hτ0, setIntegral_mul_expSeriesFfp_Ioi hτ,
    expSeriesAfp_apply, div_div_div_cancel_right₀ (sum_mul_pos hN hα hτ).ne']

/-- Mean first-to-first passage time
`\tau_{\mathrm{ffp}} = \int_0^\infty \tau\,P_{\mathrm{ffp}}(\tau)\,d\tau =
(\sum_n \alpha_n (\tau^{\mathrm{exp}}_n)^2) / (\sum_n \alpha_n \tau^{\mathrm{exp}}_n)`. -/
theorem mean_expSeriesFfp {N : ℕ} {α τExp : Fin N → ℝ} (hτ : ∀ n, 0 < τExp n) :
    ∫ τ in Ioi (0 : ℝ), τ * expSeriesFfp α τExp τ =
      (∑ n : Fin N, α n * τExp n ^ 2) / (∑ n : Fin N, α n * τExp n) := by
  have hcomm : (fun τ ↦ τ * expSeriesFfp α τExp τ) =
      fun τ ↦ expSeriesFfp α τExp τ * τ := by
    ext τ
    ring
  rw [hcomm, setIntegral_mul_expSeriesFfp_Ioi hτ]

/-- Mean all-to-first passage time
`\tau_{\mathrm{afp}} = \int_0^\infty \tau\,P_{\mathrm{afp}}(\tau)\,d\tau =
(\sum_n \alpha_n (\tau^{\mathrm{exp}}_n)^3) / (\sum_n \alpha_n (\tau^{\mathrm{exp}}_n)^2)`. -/
theorem mean_expSeriesAfp {N : ℕ} {α τExp : Fin N → ℝ} (hτ : ∀ n, 0 < τExp n) :
    ∫ τ in Ioi (0 : ℝ), τ * expSeriesAfp α τExp τ =
      (∑ n : Fin N, α n * τExp n ^ 3) / (∑ n : Fin N, α n * τExp n ^ 2) := by
  have hfun : (fun τ ↦ τ * expSeriesAfp α τExp τ) =
      fun τ ↦ (∑ n : Fin N, (α n * τExp n) * (τ * Real.exp (-τ / τExp n))) *
        (∑ n : Fin N, α n * τExp n ^ 2)⁻¹ := by
    ext τ
    rw [expSeriesAfp_apply, mul_div_assoc', Finset.mul_sum, div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hfun, integral_mul_const, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm : ∀ n : Fin N,
        (α n * τExp n) * ∫ τ in Ioi (0 : ℝ), τ * Real.exp (-τ / τExp n) =
          α n * τExp n ^ 3 := by
      intro n
      rw [integral_mul_exp_neg_div_Ioi (hτ n)]
      ring
    simp_rw [hterm, div_eq_mul_inv]
  · intro n _
    exact (integrableOn_mul_exp_neg_div_Ioi (hτ n)).const_mul (α n * τExp n)

/-! ### Markovian Limit (`N = 1`) and Slow-Mode Amplification (`N \ge 2`) -/

/-- In the single-exponential Markovian limit `N = 1`, `P_{\mathrm{afp}}(\tau) =
P_{\mathrm{ffp}}(\tau)` for all `\tau \in \mathbb{R}`, and both mean passage times equal
`\tau^{\mathrm{exp}}_0`. -/
theorem expSeriesAfp_eq_expSeriesFfp_of_one {α τExp : Fin 1 → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) :
    (∀ τ : ℝ, expSeriesAfp α τExp τ = expSeriesFfp α τExp τ) ∧
      (∫ τ in Ioi (0 : ℝ), τ * expSeriesAfp α τExp τ = τExp 0) ∧
      (∫ τ in Ioi (0 : ℝ), τ * expSeriesFfp α τExp τ = τExp 0) := by
  have hα0 : α 0 ≠ 0 := (hα 0).ne'
  have hτ0 : τExp 0 ≠ 0 := (hτ 0).ne'
  refine ⟨fun τ ↦ ?_, ?_, ?_⟩
  · simp only [expSeriesAfp_apply, expSeriesFfp_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    field_simp [hα0, hτ0]
  · rw [mean_expSeriesAfp hτ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    field_simp [hα0, hτ0]
  · rw [mean_expSeriesFfp hτ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    field_simp [hα0, hτ0]

/-- Normalized probability weight `w^{\mathrm{ffp}}_n = (\alpha_n \tau^{\mathrm{exp}}_n) /
(\sum_k \alpha_k \tau^{\mathrm{exp}}_k)` of exponential mode `n` in `P_{\mathrm{ffp}}`. -/
noncomputable def ffpModeWeight {N : ℕ} (α τExp : Fin N → ℝ) (n : Fin N) : ℝ :=
  (α n * τExp n) / (∑ k : Fin N, α k * τExp k)

/-- Function-level unfolding of `ffpModeWeight`. -/
theorem ffpModeWeight_def {N : ℕ} (α τExp : Fin N → ℝ) :
    ffpModeWeight α τExp =
      fun n ↦ (α n * τExp n) / (∑ k : Fin N, α k * τExp k) := by rfl

/-- Pointwise evaluation of `ffpModeWeight`. -/
@[simp, grind =]
theorem ffpModeWeight_apply {N : ℕ} (α τExp : Fin N → ℝ) (n : Fin N) :
    ffpModeWeight α τExp n =
      (α n * τExp n) / (∑ k : Fin N, α k * τExp k) := by rfl

/-- Normalized probability weight `w^{\mathrm{afp}}_n = (\alpha_n (\tau^{\mathrm{exp}}_n)^2) /
(\sum_k \alpha_k (\tau^{\mathrm{exp}}_k)^2)` of exponential mode `n` in `P_{\mathrm{afp}}`. -/
noncomputable def afpModeWeight {N : ℕ} (α τExp : Fin N → ℝ) (n : Fin N) : ℝ :=
  (α n * τExp n ^ 2) / (∑ k : Fin N, α k * τExp k ^ 2)

/-- Function-level unfolding of `afpModeWeight`. -/
theorem afpModeWeight_def {N : ℕ} (α τExp : Fin N → ℝ) :
    afpModeWeight α τExp =
      fun n ↦ (α n * τExp n ^ 2) / (∑ k : Fin N, α k * τExp k ^ 2) := by rfl

/-- Pointwise evaluation of `afpModeWeight`. -/
@[simp, grind =]
theorem afpModeWeight_apply {N : ℕ} (α τExp : Fin N → ℝ) (n : Fin N) :
    afpModeWeight α τExp n =
      (α n * τExp n ^ 2) / (∑ k : Fin N, α k * τExp k ^ 2) := by rfl

/-- Relative to mode `j`, the weight of mode `i` in `P_{\mathrm{afp}}` is amplified by the
timescale ratio `\tau^{\mathrm{exp}}_i / \tau^{\mathrm{exp}}_j` compared to `P_{\mathrm{ffp}}`. -/
theorem modeWeightRatio_afp_eq {N : ℕ} (hN : 0 < N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) (i j : Fin N) :
    afpModeWeight α τExp i / afpModeWeight α τExp j =
      (τExp i / τExp j) * (ffpModeWeight α τExp i / ffpModeWeight α τExp j) := by
  have hZ1 : (∑ k : Fin N, α k * τExp k) ≠ 0 := (sum_mul_pos hN hα hτ).ne'
  have hZ2 : (∑ k : Fin N, α k * τExp k ^ 2) ≠ 0 := (sum_mul_sq_pos hN hα hτ).ne'
  have hαj : α j ≠ 0 := (hα j).ne'
  have hτj : τExp j ≠ 0 := (hτ j).ne'
  simp only [afpModeWeight_apply, ffpModeWeight_apply]
  rw [div_div_div_cancel_right₀ hZ2, div_div_div_cancel_right₀ hZ1]
  field_simp [hαj, hτj]

private lemma lagrange_weighted_sq_identity {N : ℕ} (w x : Fin N → ℝ) :
    2 * ((∑ i : Fin N, w i) * (∑ i : Fin N, w i * x i ^ 2) -
      (∑ i : Fin N, w i * x i) ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * (x i - x j) ^ 2 := by
  have hterm : ∀ i j : Fin N,
      w i * w j * (x i - x j) ^ 2 =
        (w i * x i ^ 2) * w j - 2 * ((w i * x i) * (w j * x j)) + w i * (w j * x j ^ 2) := by
    intro i j
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sq]
  ring

/-- When `2 \le N` and the exponential timescales are strictly ordered (`\tau^{\mathrm{exp}}_0 >
\tau^{\mathrm{exp}}_1 > \cdots`), the mean first-to-first passage time is strictly smaller than
the mean all-to-first passage time, which in turn is strictly bounded above by the slowest
exponential timescale `\tau^{\mathrm{exp}}_0`. -/
theorem meanFfp_lt_meanAfp_of_strictAnti {N : ℕ} (hN : 2 ≤ N) {α τExp : Fin N → ℝ}
    (hα : ∀ n, 0 < α n) (hτ : ∀ n, 0 < τExp n) (hAnti : StrictAnti τExp) :
    (∫ τ in Ioi (0 : ℝ), τ * expSeriesFfp α τExp τ) <
        (∫ τ in Ioi (0 : ℝ), τ * expSeriesAfp α τExp τ) ∧
      (∫ τ in Ioi (0 : ℝ), τ * expSeriesAfp α τExp τ) <
        τExp ⟨0, Nat.lt_of_lt_of_le (by omega) hN⟩ := by
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (by omega) hN
  have : NeZero N := ⟨hNpos.ne'⟩
  rw [mean_expSeriesFfp hτ, mean_expSeriesAfp hτ]
  set S₁ : ℝ := ∑ n : Fin N, α n * τExp n
  set S₂ : ℝ := ∑ n : Fin N, α n * τExp n ^ 2
  set S₃ : ℝ := ∑ n : Fin N, α n * τExp n ^ 3
  have hS₁ : 0 < S₁ := sum_mul_pos hNpos hα hτ
  have hS₂ : 0 < S₂ := sum_mul_sq_pos hNpos hα hτ
  let i₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le (by omega) hN⟩
  let i₁ : Fin N := ⟨1, Nat.lt_of_lt_of_le (by omega) hN⟩
  have hi₀₁ : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hS₁ hS₂]
    let w : Fin N → ℝ := fun n ↦ α n * τExp n
    have hw : ∀ n, 0 < w n := fun n ↦ mul_pos (hα n) (hτ n)
    have hS₂_eq : S₂ = ∑ n : Fin N, w n * τExp n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [w]
      ring
    have hS₃_eq : S₃ = ∑ n : Fin N, w n * τExp n ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [w]
      ring
    have hsum_pos : 0 < ∑ i : Fin N, ∑ j : Fin N, w i * w j * (τExp i - τExp j) ^ 2 := by
      refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩⟩
      · exact mul_nonneg (mul_nonneg (hw i).le (hw j).le) (sq_nonneg _)
      · exact mul_nonneg (mul_nonneg (hw i₀).le (hw j).le) (sq_nonneg _)
      · have hne : τExp i₀ - τExp i₁ ≠ 0 := sub_ne_zero.mpr (hAnti hi₀₁).ne'
        exact mul_pos (mul_pos (hw i₀) (hw i₁)) (sq_pos_of_ne_zero hne)
    have hid := lagrange_weighted_sq_identity w τExp
    have hS₁_eq : S₁ = ∑ n : Fin N, w n := rfl
    rw [hS₁_eq, hS₂_eq, hS₃_eq]
    linarith
  · rw [div_lt_iff₀ hS₂]
    have hdiff_pos : 0 < ∑ n : Fin N, α n * τExp n ^ 2 * (τExp i₀ - τExp n) := by
      refine Finset.sum_pos' (fun n _ ↦ ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
      · have hle : τExp n ≤ τExp i₀ := hAnti.antitone (Fin.zero_le n)
        exact mul_nonneg (mul_nonneg (hα n).le (sq_nonneg _)) (sub_nonneg.mpr hle)
      · have hlt : τExp i₁ < τExp i₀ := hAnti hi₀₁
        exact mul_pos (mul_pos (hα i₁) (sq_pos_of_pos (hτ i₁))) (sub_pos.mpr hlt)
    have hexpand : ∑ n : Fin N, α n * τExp n ^ 2 * (τExp i₀ - τExp n) =
        τExp i₀ * S₂ - S₃ := by
      have hterm : ∀ n : Fin N,
          α n * τExp n ^ 2 * (τExp i₀ - τExp n) =
            τExp i₀ * (α n * τExp n ^ 2) - α n * τExp n ^ 3 := by
        intro n
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, S₂, S₃]
    linarith

/-! ### Grote–Hynes Reactive Frequency and Reaction Time -/

/-- For `0 < \tau_\Gamma`, `0 < \tau_{\mathrm{m}}`, and `0 < \lambda`, vanishing of the
Grote–Hynes characteristic cubic `P_{\mathrm{GH}}(\lambda) = 0` is equivalent to the Laplace
barrier-frequency equation
`\lambda^2 + \lambda / (\tau_{\mathrm{m}} (1 + \lambda \tau_\Gamma)) = \omega_{\mathrm{b}}^2`. -/
theorem groteHynesPoly_eq_zero_iff_freq_eq {τΓ τm ωb lam : ℝ}
    (hτΓ : 0 < τΓ) (hτm : 0 < τm) (hlam : 0 < lam) :
    groteHynesPoly τΓ τm ωb lam = 0 ↔
      lam ^ 2 + lam / (τm * (1 + lam * τΓ)) = ωb ^ 2 := by
  have hden : τm * (1 + lam * τΓ) ≠ 0 := by positivity
  rw [groteHynesPoly_apply]
  have hfac : τΓ * τm * lam ^ 3 + τm * lam ^ 2 + (1 - τΓ * τm * ωb ^ 2) * lam - τm * ωb ^ 2 =
      τm * (1 + lam * τΓ) * (lam ^ 2 + lam / (τm * (1 + lam * τΓ)) - ωb ^ 2) := by
    field_simp [hden]
    ring
  rw [hfac, mul_eq_zero, or_iff_right hden, sub_eq_zero]

/-- Every positive root `\lambda > 0` of `P_{\mathrm{GH}}(\lambda) = 0` satisfies
`\lambda < \omega_{\mathrm{b}}`. -/
theorem groteHynesFreq_lt_of_pos {τΓ τm ωb lam : ℝ}
    (hτΓ : 0 < τΓ) (hτm : 0 < τm) (hωb : 0 < ωb) (hlam : 0 < lam)
    (hroot : groteHynesPoly τΓ τm ωb lam = 0) :
    lam < ωb := by
  rw [groteHynesPoly_eq_zero_iff_freq_eq hτΓ hτm hlam] at hroot
  have hfric : 0 < lam / (τm * (1 + lam * τΓ)) := by positivity
  have hsq : lam ^ 2 < ωb ^ 2 := by linarith
  nlinarith

private lemma groteHynesFreq_strictMonoOn {τΓ τm : ℝ} (hτΓ : 0 < τΓ) (hτm : 0 < τm) :
    StrictMonoOn (fun lam ↦ lam ^ 2 + lam / (τm * (1 + lam * τΓ))) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  have hd1 : 0 < τm * (1 + x * τΓ) := by positivity
  have hd2 : 0 < τm * (1 + y * τΓ) := by positivity
  have hfrac : x / (τm * (1 + x * τΓ)) < y / (τm * (1 + y * τΓ)) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  linarith

/-- For `0 < \tau_\Gamma`, `0 < \tau_{\mathrm{m}}`, and `0 < \omega_{\mathrm{b}}`, there exists a
unique positive root `\lambda_{\mathrm{GH}} > 0` of `P_{\mathrm{GH}}(\lambda) = 0`, and it
lies strictly in `(0, \omega_{\mathrm{b}})`. -/
theorem existsUnique_groteHynesFreq {τΓ τm ωb : ℝ}
    (hτΓ : 0 < τΓ) (hτm : 0 < τm) (hωb : 0 < ωb) :
    ∃! lam : ℝ, 0 < lam ∧ lam < ωb ∧ groteHynesPoly τΓ τm ωb lam = 0 := by
  have h0 : groteHynesPoly τΓ τm ωb 0 < 0 := by
    rw [groteHynesPoly_apply]
    have : 0 < τm * ωb ^ 2 := mul_pos hτm (sq_pos_of_pos hωb)
    linarith
  have hω : 0 < groteHynesPoly τΓ τm ωb ωb := by
    have heq : groteHynesPoly τΓ τm ωb ωb = ωb := by
      rw [groteHynesPoly_apply]
      ring
    linarith
  have hcont : ContinuousOn (groteHynesPoly τΓ τm ωb) (Icc 0 ωb) := by
    rw [groteHynesPoly_def]
    fun_prop
  obtain ⟨lam, ⟨hlam0, hlamω⟩, hroot⟩ :=
    intermediate_value_Icc hωb.le hcont ⟨h0.le, hω.le⟩
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam0 ?_
    rintro rfl
    linarith
  have hlam_lt : lam < ωb := by
    refine lt_of_le_of_ne hlamω ?_
    rintro rfl
    linarith
  refine ⟨lam, ⟨hlam_pos, hlam_lt, hroot⟩, ?_⟩
  intro lam' ⟨hlam'_pos, _, hroot'⟩
  have h1 := (groteHynesPoly_eq_zero_iff_freq_eq hτΓ hτm hlam_pos).mp hroot
  have h2 := (groteHynesPoly_eq_zero_iff_freq_eq hτΓ hτm hlam'_pos).mp hroot'
  exact (groteHynesFreq_strictMonoOn hτΓ hτm).injOn hlam'_pos hlam_pos (h2.trans h1.symm)

/-- Because memory friction reduces the reactive frequency below the bare barrier frequency
(`0 < \lambda_{\mathrm{GH}} < \omega_{\mathrm{b}}`), the Grote–Hynes reaction time
`\tau_{\mathrm{GH}}` strictly exceeds the transition-state-theory prediction
`\tau_{\mathrm{TST}} = (2\pi / \omega_0) \exp(U_0 / (k_{\mathrm{B}} T))`. -/
theorem groteHynesTime_gt_tst {ω₀ ωb lam : ℝ}
    (hω₀ : 0 < ω₀) (hlam : 0 < lam) (hlamωb : lam < ωb) (U₀ kBT : ℝ) :
    groteHynesTime ω₀ ωb ωb U₀ kBT < groteHynesTime ω₀ ωb lam U₀ kBT := by
  have hωb : 0 < ωb := lt_trans hlam hlamωb
  simp only [groteHynesTime_apply]
  have hpre : 0 < 2 * Real.pi / ω₀ := div_pos (mul_pos two_pos Real.pi_pos) hω₀
  have hexp : 0 < Real.exp (U₀ / kBT) := Real.exp_pos _
  have hratio : ωb / ωb < ωb / lam := div_lt_div_of_pos_left hωb hlam hlamωb
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hratio hpre) hexp

end Papers.arxiv_2403_06604
