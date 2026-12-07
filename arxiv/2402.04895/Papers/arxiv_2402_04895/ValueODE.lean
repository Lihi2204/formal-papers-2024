module

public import Papers.arxiv_2402_04895.Model

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Epstein–Zin Backward Value ODE (`Proposition 2.1`, eq. (2.6))

This module formalizes the backward ordinary differential equation eq. (2.6)
and Appendix A of Hanxiao Wang and Chao Zhou, *Dynamic Coalition Portfolio Selection with
Recursive Utility* (`arXiv:2402.04895v1`):

1. **Backward value ODE coefficients and solution predicate**: definitions of `valueOdeDrift`,
   `valueOdeConsCoeff`, `valueOdeExponent`, `valueOdeRhs`, and the positive Carathéodory
   solution predicate `IsValueOdeSol`.
2. **Global well-posedness and uniform a priori bounds (`Proposition 2.1`, Appendix A)**:
   via Lipschitz truncation `(max y δ)^q`, the linear lower barrier `θ_bar`, and backward
   Grönwall comparison (`ODE.IsCaratheodoryLipschitzOn`,
   `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right`),
   `exists_unique_isValueOdeSol` establishes global existence, uniqueness, and uniform positive
   bounds `0 < δ ≤ θ_i(s) ≤ κ` independent of the initial time `t₀ ∈ [0, T]`.

## Main declarations

* `Papers.«arxiv-2402.04895».valueOdeDrift`, `Papers.«arxiv-2402.04895».valueOdeConsCoeff`,
  `Papers.«arxiv-2402.04895».valueOdeExponent`, `Papers.«arxiv-2402.04895».valueOdeRhs`,
  `Papers.«arxiv-2402.04895».IsValueOdeSol`.
* `Papers.«arxiv-2402.04895».valueOdeExponent_eq_one_sub`,
  `Papers.«arxiv-2402.04895».valueOdeExponent_lt_one`,
  `Papers.«arxiv-2402.04895».valueOdeConsCoeff_nonneg`,
  `Papers.«arxiv-2402.04895».measurable_valueOdeDrift`,
  `Papers.«arxiv-2402.04895».measurable_valueOdeConsCoeff`,
  `Papers.«arxiv-2402.04895».exists_bound_valueOdeCoeffs`,
  `Papers.«arxiv-2402.04895».exists_unique_isValueOdeSol`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 2 and Appendix A):
  * `Proposition 2.1`, eq. (2.6), Appendix A:
    `IsValueOdeSol`, `exists_unique_isValueOdeSol`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-! ### 1. Value ODE Coefficients, Lipschitz Truncation, and A Priori Bounds -/

/-- Linear coefficient in the backward value ODE eq. (2.6) for agent `i`:
`(1 - γ) [b_π(s) - (γ / 2) σ_π(s)^2 - ρ_i / α]`. -/
@[expose, nolint defsWithUnderscore] def valueOdeDrift {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (π c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (s : ℝ≥0) : ℝ :=
  (1 - pref.gamma) *
    (portfolioDrift mkt π c s - (pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2 -
      pref.rho i / pref.alpha)

/-- Function-level unfolding of `valueOdeDrift`. -/
theorem valueOdeDrift_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (s : ℝ≥0) :
    valueOdeDrift mkt pref π c i s =
      (1 - pref.gamma) *
        (portfolioDrift mkt π c s - (pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2 -
          pref.rho i / pref.alpha) := rfl

/-- Nonlinear consumption coefficient `α⁻¹ (1 - γ) c_i(s)^α` in eq. (2.6). -/
@[expose, nolint defsWithUnderscore] def valueOdeConsCoeff {N : ℕ} (pref : CoalitionParams N)
    (c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (s : ℝ≥0) : ℝ :=
  pref.alpha⁻¹ * (1 - pref.gamma) * (c i s) ^ pref.alpha

/-- Function-level unfolding of `valueOdeConsCoeff`. -/
theorem valueOdeConsCoeff_def {N : ℕ} (pref : CoalitionParams N)
    (c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (s : ℝ≥0) :
    valueOdeConsCoeff pref c i s =
      pref.alpha⁻¹ * (1 - pref.gamma) * (c i s) ^ pref.alpha := rfl

/-- Nonlinear exponent `(1 - γ - α) / (1 - γ)` in eq. (2.6). -/
@[expose, nolint defsWithUnderscore] def valueOdeExponent {N : ℕ} (pref : CoalitionParams N) : ℝ :=
  (1 - pref.gamma - pref.alpha) / (1 - pref.gamma)

/-- Function-level unfolding of `valueOdeExponent`. -/
theorem valueOdeExponent_def {N : ℕ} (pref : CoalitionParams N) :
    valueOdeExponent pref = (1 - pref.gamma - pref.alpha) / (1 - pref.gamma) := rfl

/-- Right-hand side `f_i(s, y)` of `θ_i'(s) = f_i(s, θ_i(s))` in eq. (2.6). -/
@[expose, nolint defsWithUnderscore] def valueOdeRhs {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (π c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (s y : ℝ) : ℝ :=
  -(valueOdeDrift mkt pref π c i s.toNNReal * y +
    valueOdeConsCoeff pref c i s.toNNReal * y ^ valueOdeExponent pref)

/-- Function-level unfolding of `valueOdeRhs`. -/
theorem valueOdeRhs_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (s y : ℝ) :
    valueOdeRhs mkt pref π c i s y =
      -(valueOdeDrift mkt pref π c i s.toNNReal * y +
        valueOdeConsCoeff pref c i s.toNNReal * y ^ valueOdeExponent pref) := rfl

/-- Predicate characterizing a positive Carathéodory solution `θ : ℝ → ℝ` on `[t₀, T]` of the
backward value ODE eq. (2.6) with terminal condition `θ(T) = 1`. -/
@[expose, nolint defsWithUnderscore] def IsValueOdeSol {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (π c : Fin N → ℝ≥0 → ℝ) (i : Fin N) (t₀ : ℝ≥0)
    (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc (t₀ : ℝ) (mkt.T : ℝ)) ∧
    θ (mkt.T : ℝ) = 1 ∧
    (∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), 0 < θ s) ∧
    ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      θ s = 1 - ∫ r in s..(mkt.T : ℝ), valueOdeRhs mkt pref π c i r (θ r)

/-- Decomposition `valueOdeExponent pref = 1 - α / (1 - γ)`. -/
theorem valueOdeExponent_eq_one_sub {N : ℕ} (pref : CoalitionParams N) :
    valueOdeExponent pref = 1 - pref.alpha / (1 - pref.gamma) := by
  have h1γ : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
  unfold valueOdeExponent
  field_simp

/-- Strict upper bound `valueOdeExponent pref < 1` for `α > 0` and `γ < 1`. -/
theorem valueOdeExponent_lt_one {N : ℕ} (pref : CoalitionParams N) :
    valueOdeExponent pref < 1 := by
  rw [valueOdeExponent_eq_one_sub]
  linarith [div_pos pref.alpha_pos pref.one_sub_gamma_pos]

/-- Nonnegativity of `valueOdeConsCoeff` on `[0, T]` for admissible controls. -/
theorem valueOdeConsCoeff_nonneg {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (i : Fin N)
    {s : ℝ≥0} (hs : s ≤ mkt.T) :
    0 ≤ valueOdeConsCoeff pref c i s := by
  unfold valueOdeConsCoeff
  have hsT : s ≤ mkt.T := hs
  have hα : 0 ≤ pref.alpha⁻¹ := inv_nonneg.mpr pref.alpha_pos.le
  have h1γ : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
  have hc : 0 ≤ (c i s) ^ pref.alpha := Real.rpow_nonneg ((hadm.2 i).2.1 s hsT) _
  positivity

/-- Measurability of `valueOdeDrift` for admissible controls. -/
theorem measurable_valueOdeDrift {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    Measurable (valueOdeDrift mkt pref π c i) := by
  unfold valueOdeDrift
  exact (measurable_const (a := 1 - pref.gamma)).mul
    (((measurable_portfolioDrift mkt hadm).sub
      ((measurable_const (a := pref.gamma / 2)).mul
        ((measurable_portfolioVolatility mkt hadm).pow_const 2))).sub
      (measurable_const (a := pref.rho i / pref.alpha)))

/-- Measurability of `valueOdeConsCoeff` for admissible controls. -/
theorem measurable_valueOdeConsCoeff {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    Measurable (valueOdeConsCoeff pref c i) :=
  measurable_const.mul ((hadm.2 i).1.pow_const pref.alpha)

/-- Essential uniform bounds on `|valueOdeDrift|` and `valueOdeConsCoeff` on `[0, T]`. -/
theorem exists_bound_valueOdeCoeffs {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    ∃ K_d K_c : ℝ, 0 ≤ K_d ∧ 0 ≤ K_c ∧
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (mkt.T : ℝ))),
        |valueOdeDrift mkt pref π c i s.toNNReal| ≤ K_d ∧
        0 ≤ valueOdeConsCoeff pref c i s.toNNReal ∧
        valueOdeConsCoeff pref c i s.toNNReal ≤ K_c := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  obtain ⟨B, hB0, hB⟩ := hadm.exists_uniform_bound
  let K_d : ℝ := (1 - pref.gamma) * (K₀ + (pref.gamma / 2) * K₀ ^ 2 + |pref.rho i / pref.alpha|)
  let K_c : ℝ := pref.alpha⁻¹ * (1 - pref.gamma) * B ^ pref.alpha
  have h1γ : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
  have hγ : 0 ≤ pref.gamma := pref.gamma_pos.le
  have hαinv : 0 ≤ pref.alpha⁻¹ := inv_nonneg.mpr pref.alpha_pos.le
  have hKd0 : 0 ≤ K_d := by positivity
  have hKc0 : 0 ≤ K_c := mul_nonneg (mul_nonneg hαinv h1γ) (Real.rpow_nonneg hB0 _)
  refine ⟨K_d, K_c, hKd0, hKc0, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hK₀, hB] with s hs hKs hBs
  have hsT : s.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  refine ⟨?_, valueOdeConsCoeff_nonneg mkt pref hadm i hsT, ?_⟩
  · unfold valueOdeDrift
    rw [abs_mul, abs_of_nonneg h1γ]
    refine mul_le_mul_of_nonneg_left ?_ h1γ
    calc |portfolioDrift mkt π c s.toNNReal -
            (pref.gamma / 2) * (portfolioVolatility mkt π s.toNNReal) ^ 2 -
            pref.rho i / pref.alpha|
        ≤ |portfolioDrift mkt π c s.toNNReal -
            (pref.gamma / 2) * (portfolioVolatility mkt π s.toNNReal) ^ 2| +
            |pref.rho i / pref.alpha| := abs_sub _ _
      _ ≤ |portfolioDrift mkt π c s.toNNReal| +
            |(pref.gamma / 2) * (portfolioVolatility mkt π s.toNNReal) ^ 2| +
            |pref.rho i / pref.alpha| := by gcongr; exact abs_sub _ _
      _ = |portfolioDrift mkt π c s.toNNReal| +
            (pref.gamma / 2) * (portfolioVolatility mkt π s.toNNReal) ^ 2 +
            |pref.rho i / pref.alpha| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg pref.gamma_pos.le zero_le_two),
            abs_of_nonneg (sq_nonneg (portfolioVolatility mkt π s.toNNReal))]
      _ ≤ K₀ + (pref.gamma / 2) * K₀ ^ 2 + |pref.rho i / pref.alpha| := by
          have hσ2 : (portfolioVolatility mkt π s.toNNReal) ^ 2 ≤ K₀ ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact hKs.2)
          nlinarith [hKs.1]
  · unfold valueOdeConsCoeff
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hαinv h1γ)
    exact Real.rpow_le_rpow (hBs i).2.2.1 (hBs i).2.2.2 pref.alpha_pos.le

/-- Pointwise uniform bounds on `|valueOdeDrift|` and `valueOdeConsCoeff` on `[0, T]` when
`(π, c)` is pointwise uniformly bounded by `B` on `[0, T]`. -/
private lemma exists_bound_valueOdeCoeffs_of_bdd {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hbdd : ∀ i : Fin N, ∀ s ≤ mkt.T, 0 ≤ π i s ∧ π i s ≤ B ∧ 0 ≤ c i s ∧ c i s ≤ B)
    (i : Fin N) :
    ∃ K_d K_c : ℝ, 0 ≤ K_d ∧ 0 ≤ K_c ∧
      ∀ s ≤ mkt.T, |valueOdeDrift mkt pref π c i s| ≤ K_d ∧
        0 ≤ valueOdeConsCoeff pref c i s ∧ valueOdeConsCoeff pref c i s ≤ K_c := by
  let K₀ : ℝ := |mkt.nu| + (mkt.mu - mkt.nu) * ((N : ℝ) * B) + (N : ℝ) * B +
    mkt.sigma * ((N : ℝ) * B)
  have hK₀0 : 0 ≤ K₀ := by
    have := mkt.excessReturn_pos.le
    have := mkt.sigma_pos.le
    positivity
  have hK₀ : ∀ s ≤ mkt.T, |portfolioDrift mkt π c s| ≤ K₀ ∧ |portfolioVolatility mkt π s| ≤ K₀ := by
    intro s hs
    have hsumπ : |∑ j : Fin N, π j s| ≤ (N : ℝ) * B := by
      calc |∑ j : Fin N, π j s| ≤ ∑ j : Fin N, |π j s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_of_nonneg (hbdd j s hs).1]; exact (hbdd j s hs).2.1
        _ = (N : ℝ) * B := by simp
    have hsumc : |∑ j : Fin N, c j s| ≤ (N : ℝ) * B := by
      calc |∑ j : Fin N, c j s| ≤ ∑ j : Fin N, |c j s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_of_nonneg (hbdd j s hs).2.2.1]; exact (hbdd j s hs).2.2.2
        _ = (N : ℝ) * B := by simp
    refine ⟨?_, ?_⟩
    · rw [portfolioDrift_def]
      calc |mkt.nu + (mkt.mu - mkt.nu) * (∑ j : Fin N, π j s) - ∑ j : Fin N, c j s|
          ≤ |mkt.nu + (mkt.mu - mkt.nu) * (∑ j : Fin N, π j s)| + |∑ j : Fin N, c j s| :=
            abs_sub _ _
        _ ≤ |mkt.nu| + |(mkt.mu - mkt.nu) * (∑ j : Fin N, π j s)| + |∑ j : Fin N, c j s| := by
            gcongr; exact abs_add_le _ _
        _ = |mkt.nu| + (mkt.mu - mkt.nu) * |∑ j : Fin N, π j s| + |∑ j : Fin N, c j s| := by
            rw [abs_mul, abs_of_pos mkt.excessReturn_pos]
        _ ≤ K₀ := by
            dsimp only [K₀]
            nlinarith [mkt.excessReturn_pos, mkt.sigma_pos, mul_nonneg (Nat.cast_nonneg N) hB0]
    · rw [portfolioVolatility_def, abs_mul, abs_of_pos mkt.sigma_pos]
      dsimp only [K₀]
      nlinarith [abs_nonneg mkt.nu, mkt.excessReturn_pos, mkt.sigma_pos,
        mul_nonneg (Nat.cast_nonneg N) hB0]
  let K_d : ℝ := (1 - pref.gamma) * (K₀ + (pref.gamma / 2) * K₀ ^ 2 + |pref.rho i / pref.alpha|)
  let K_c : ℝ := pref.alpha⁻¹ * (1 - pref.gamma) * B ^ pref.alpha
  have h1γ : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
  have hγ : 0 ≤ pref.gamma := pref.gamma_pos.le
  have hαinv : 0 ≤ pref.alpha⁻¹ := inv_nonneg.mpr pref.alpha_pos.le
  have hKd0 : 0 ≤ K_d := by positivity
  have hKc0 : 0 ≤ K_c := mul_nonneg (mul_nonneg hαinv h1γ) (Real.rpow_nonneg hB0 _)
  refine ⟨K_d, K_c, hKd0, hKc0, fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
  · unfold valueOdeDrift
    rw [abs_mul, abs_of_nonneg h1γ]
    refine mul_le_mul_of_nonneg_left ?_ h1γ
    calc |portfolioDrift mkt π c s - (pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2 -
            pref.rho i / pref.alpha|
        ≤ |portfolioDrift mkt π c s - (pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2| +
            |pref.rho i / pref.alpha| := abs_sub _ _
      _ ≤ |portfolioDrift mkt π c s| + |(pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2| +
            |pref.rho i / pref.alpha| := by gcongr; exact abs_sub _ _
      _ = |portfolioDrift mkt π c s| + (pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2 +
            |pref.rho i / pref.alpha| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg pref.gamma_pos.le zero_le_two),
            abs_of_nonneg (sq_nonneg (portfolioVolatility mkt π s))]
      _ ≤ K₀ + (pref.gamma / 2) * K₀ ^ 2 + |pref.rho i / pref.alpha| := by
          have hσ2 : (portfolioVolatility mkt π s) ^ 2 ≤ K₀ ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact (hK₀ s hs).2)
          nlinarith [(hK₀ s hs).1]
  · unfold valueOdeConsCoeff
    exact mul_nonneg (mul_nonneg hαinv h1γ) (Real.rpow_nonneg (hbdd i s hs).2.2.1 _)
  · unfold valueOdeConsCoeff
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hαinv h1γ)
    exact Real.rpow_le_rpow (hbdd i s hs).2.2.1 (hbdd i s hs).2.2.2 pref.alpha_pos.le

/-- Global Lipschitz bound for `y ↦ (max y δ) ^ q` on `ℝ` when `δ > 0` and `q ≤ 1`. -/
private lemma max_rpow_lipschitz {δ q : ℝ} (hδ : 0 < δ) (hq : q ≤ 1) (x y : ℝ) :
    |(max x δ) ^ q - (max y δ) ^ q| ≤ (|q| * δ ^ (q - 1)) * |x - y| := by
  have hmvt : |(max x δ) ^ q - (max y δ) ^ q| ≤
      (|q| * δ ^ (q - 1)) * |max x δ - max y δ| := by
    have hconv : Convex ℝ (Ici δ) := convex_Ici δ
    have hderiv : ∀ z ∈ Ici δ, HasDerivWithinAt (fun u : ℝ ↦ u ^ q) (q * z ^ (q - 1)) (Ici δ) z :=
      fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (hδ.trans_le hz).ne')).hasDerivWithinAt
    have hbound : ∀ z ∈ Ici δ, ‖q * z ^ (q - 1)‖ ≤ |q| * δ ^ (q - 1) := by
      intro z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hδ.trans_le hz).le _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ hz (sub_nonpos.mpr hq)) (abs_nonneg q)
    simpa only [Real.norm_eq_abs] using
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
        (le_max_right y δ) (le_max_right x δ)
  have hmax_lip : |max x δ - max y δ| ≤ |x - y| := by
    rcases le_total x δ with hx | hx <;> rcases le_total y δ with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hy), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (hx.trans hy)), neg_sub]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  exact hmvt.trans (mul_le_mul_of_nonneg_left hmax_lip
    (mul_nonneg (abs_nonneg q) (Real.rpow_nonneg hδ.le _)))

/-- Linear lower barrier `θ_bar(s) = exp (∫ r in s..T, valueOdeDrift_i(r))` and uniform lower
constant `δ = exp (-K_d * T) > 0` independent of `t₀` (eq. (6.1)). -/
private lemma exists_valueOde_lower_barrier {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) {B : ℝ} (hB0 : 0 ≤ B)
    (hbdd : ∀ j : Fin N, ∀ s ≤ mkt.T, 0 ≤ π j s ∧ π j s ≤ B ∧ 0 ≤ c j s ∧ c j s ≤ B)
    (i : Fin N) :
    ∃ (θ_bar : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧
      ContinuousOn θ_bar (Icc (0 : ℝ) (mkt.T : ℝ)) ∧
      θ_bar (mkt.T : ℝ) = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) (mkt.T : ℝ), δ ≤ θ_bar s) ∧
      ∀ s ∈ Icc (0 : ℝ) (mkt.T : ℝ),
        θ_bar s = 1 + ∫ r in s..(mkt.T : ℝ), valueOdeDrift mkt pref π c i r.toNNReal * θ_bar r := by
  obtain ⟨K_d, _, hKd0, _, hcoeff⟩ := exists_bound_valueOdeCoeffs_of_bdd mkt pref hB0 hbdd i
  let a : ℝ → ℝ := fun r ↦ valueOdeDrift mkt pref π c i r.toNNReal
  have ha_meas : Measurable a :=
    (measurable_valueOdeDrift mkt pref hadm i).comp continuous_real_toNNReal.measurable
  have ha_bdd : ∀ r ∈ Icc (0 : ℝ) (mkt.T : ℝ), |a r| ≤ K_d := fun r hr ↦
    (hcoeff r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1
  have ha_int : IntegrableOn a (Icc (0 : ℝ) (mkt.T : ℝ)) volume := by
    refine (integrableOn_const (C := K_d) (by simp)).mono' ha_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact ha_bdd r hr
  let θ_bar : ℝ → ℝ := fun s ↦ Real.exp (∫ r in s..(mkt.T : ℝ), a r)
  let δ : ℝ := Real.exp (-K_d * (mkt.T : ℝ))
  have hT0 : (0 : ℝ) ≤ (mkt.T : ℝ) := mkt.T.coe_nonneg
  have ha_ivl0 : IntervalIntegrable a volume (0 : ℝ) (mkt.T : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).mpr ha_int
  have hprim : ContinuousOn (fun s ↦ ∫ r in s..(mkt.T : ℝ), a r) (Icc (0 : ℝ) (mkt.T : ℝ)) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT0 ▸ ha_int)
    rw [uIcc_of_le hT0] at h0
    refine ((continuousOn_const (c := ∫ r in (0 : ℝ)..(mkt.T : ℝ), a r)).sub h0).congr
      fun s hs ↦ ?_
    have h1 : IntervalIntegrable a volume (0 : ℝ) s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (ha_int.mono_set (Icc_subset_Icc_right hs.2))
    have h2 : IntervalIntegrable a volume s (mkt.T : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        (ha_int.mono_set (Icc_subset_Icc_left hs.1))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp only [Pi.sub_apply]
    linarith
  refine ⟨θ_bar, δ, Real.exp_pos _, Real.continuous_exp.comp_continuousOn hprim,
    by simp [θ_bar], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only [θ_bar, δ]
    refine Real.exp_le_exp.mpr ?_
    have h_ivl : IntervalIntegrable a volume s (mkt.T : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        (ha_int.mono_set (Icc_subset_Icc_left hs.1))
    have hneg : -K_d * ((mkt.T : ℝ) - s) ≤ ∫ r in s..(mkt.T : ℝ), a r := by
      have habs := intervalIntegral.abs_integral_le_integral_abs (f := a) (μ := volume) hs.2
      have hle_const : (∫ r in s..(mkt.T : ℝ), |a r|) ≤ ∫ _ in s..(mkt.T : ℝ), K_d := by
        refine intervalIntegral.integral_mono_ae_restrict hs.2 h_ivl.abs intervalIntegrable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact ha_bdd r ⟨hs.1.trans hr.1, hr.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
      linarith [(abs_le.mp (habs.trans hle_const)).1]
    nlinarith [hs.1]
  · let Φ : ℝ → ℝ := fun r ↦ (∫ u in (0 : ℝ)..(mkt.T : ℝ), a u) - ∫ u in (0 : ℝ)..r, a u
    let ψ : ℝ → ℝ := fun r ↦ Real.exp (Φ r)
    have hψ_eq : ∀ r ∈ Icc (0 : ℝ) (mkt.T : ℝ), ψ r = θ_bar r := by
      intro r hr
      dsimp only [ψ, Φ, θ_bar]
      congr 1
      have h1 : IntervalIntegrable a volume (0 : ℝ) r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (ha_int.mono_set (Icc_subset_Icc_right hr.2))
      have h2 : IntervalIntegrable a volume r (mkt.T : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (ha_int.mono_set (Icc_subset_Icc_left hr.1))
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ s (mkt.T : ℝ) :=
      ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
          ha_ivl0 left_mem_uIcc)).mono
        (by rw [uIcc_of_le hs.2, uIcc_of_le hT0]; exact Icc_subset_Icc_left hs.1)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ s (mkt.T : ℝ) :=
      hΦ_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
    have hd_ae : ∀ᵐ r ∂volume.restrict (Icc s (mkt.T : ℝ)),
        HasDerivAt ψ (-a r * ψ r) r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha_ivl0] with r hdr hr
      have hr0 : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨hs.1.trans hr.1, hr.2⟩
      have hd1 := hdr (uIcc_of_le hT0 ▸ hr0) (0 : ℝ) left_mem_uIcc
      have hdΦ : HasDerivAt Φ (-a r) r := by
        dsimp only [Φ]
        exact ((hasDerivAt_const r (∫ u in (0 : ℝ)..(mkt.T : ℝ), a u)).sub hd1).congr_deriv
          (by ring)
      exact (hdΦ.exp).congr_deriv (by dsimp [ψ]; ring)
    have hsub := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hψ_ac
    have hcongr : (∫ r in s..(mkt.T : ℝ), deriv ψ r) =
        ∫ r in s..(mkt.T : ℝ), -(a r * θ_bar r) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hd_ae
      refine hd_ae.mono fun r hd hr ↦ ?_
      rw [uIoc_of_le hs.2] at hr
      have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨hs.1.trans hr.1.le, hr.2⟩
      rw [(hd ⟨hr.1.le, hr.2⟩).deriv, hψ_eq r hrI]
      ring
    rw [hcongr, intervalIntegral.integral_neg,
      hψ_eq (mkt.T : ℝ) ⟨hT0, le_rfl⟩, hψ_eq s hs,
      show θ_bar (mkt.T : ℝ) = 1 by simp [θ_bar]] at hsub
    linarith

/-- Helper: integrating-factor comparison showing `θ_bar s ≤ φ s` on `[t₀, T]` whenever
`θ_bar(s) = 1 + ∫_s^T a(r) θ_bar(r) dr` and `φ(s) = 1 + ∫_s^T (a(r) φ(r) + g(r)) dr`
with `g ≥ 0`. -/
private lemma lower_barrier_le_of_integral_ge {a g : ℝ → ℝ} {θ_bar φ : ℝ → ℝ} {t₀ T : ℝ}
    (ht₀ : t₀ ≤ T)
    (ha_int : IntervalIntegrable a volume t₀ T)
    (haθ_int : IntervalIntegrable (fun r ↦ a r * θ_bar r) volume t₀ T)
    (hφ_int : IntervalIntegrable (fun r ↦ a r * φ r + g r) volume t₀ T)
    (hg_nonneg : ∀ r ∈ Icc t₀ T, 0 ≤ g r)
    (hθ_bar_eq : ∀ s ∈ Icc t₀ T, θ_bar s = 1 + ∫ r in s..T, a r * θ_bar r)
    (hφ_eq : ∀ s ∈ Icc t₀ T, φ s = 1 + ∫ r in s..T, (a r * φ r + g r)) :
    ∀ s ∈ Icc t₀ T, θ_bar s ≤ φ s := by
  let F : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a u
  let E : ℝ → ℝ := fun r ↦ Real.exp (F r)
  have hF_ac : AbsolutelyContinuousOnInterval F t₀ T :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral ha_int left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ T :=
    hF_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hE_deriv : ∀ᵐ r ∂volume.restrict (Icc t₀ T), HasDerivAt E (a r * E r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha_int] with r hdr hr
    have hd1 := hdr (uIcc_of_le ht₀ ▸ hr) t₀ left_mem_uIcc
    exact (hd1.exp).congr_deriv (by dsimp [E]; ring)
  let θ_w : ℝ → ℝ := fun r ↦ (1 + ∫ u in t₀..T, a u * θ_bar u) - ∫ u in t₀..r, a u * θ_bar u
  have hθ_w_eq : ∀ r ∈ Icc t₀ T, θ_w r = θ_bar r := by
    intro r hr
    dsimp only [θ_w]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := t₀) (b := r) (c := T)
      (haθ_int.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le ht₀]; exact Icc_subset_Icc_right hr.2))
      (haθ_int.mono_set (by rw [uIcc_of_le hr.2, uIcc_of_le ht₀]; exact Icc_subset_Icc_left hr.1))
    linarith [hθ_bar_eq r hr]
  have hθ_ac : AbsolutelyContinuousOnInterval θ_w t₀ T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral haθ_int left_mem_uIcc)
  have hθ_deriv : ∀ᵐ r ∂volume.restrict (Icc t₀ T), HasDerivAt θ_w (-a r * θ_w r) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral haθ_int] with r hdr hr
    have hd1 := hdr (uIcc_of_le ht₀ ▸ hr) t₀ left_mem_uIcc
    have hd2 : HasDerivAt θ_w (-(a r * θ_bar r)) r := by
      dsimp only [θ_w]
      exact ((hasDerivAt_const r ((1 : ℝ) + ∫ u in t₀..T, a u * θ_bar u)).sub hd1).congr_deriv
        (by ring)
    exact hd2.congr_deriv (by rw [← hθ_w_eq r hr]; ring)
  let φ_w : ℝ → ℝ :=
    fun r ↦ (1 + ∫ u in t₀..T, (a u * φ u + g u)) - ∫ u in t₀..r, (a u * φ u + g u)
  have hφ_w_eq : ∀ r ∈ Icc t₀ T, φ_w r = φ r := by
    intro r hr
    dsimp only [φ_w]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := t₀) (b := r) (c := T)
      (hφ_int.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le ht₀]; exact Icc_subset_Icc_right hr.2))
      (hφ_int.mono_set (by rw [uIcc_of_le hr.2, uIcc_of_le ht₀]; exact Icc_subset_Icc_left hr.1))
    linarith [hφ_eq r hr]
  have hφ_ac : AbsolutelyContinuousOnInterval φ_w t₀ T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hφ_int left_mem_uIcc)
  have hφ_deriv : ∀ᵐ r ∂volume.restrict (Icc t₀ T),
      HasDerivAt φ_w (-(a r * φ_w r + g r)) r := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hφ_int] with r hdr hr
    have hd1 := hdr (uIcc_of_le ht₀ ▸ hr) t₀ left_mem_uIcc
    have hd2 : HasDerivAt φ_w (-(a r * φ r + g r)) r := by
      dsimp only [φ_w]
      exact ((hasDerivAt_const r ((1 : ℝ) + ∫ u in t₀..T, (a u * φ u + g u))).sub hd1).congr_deriv
        (by ring)
    exact hd2.congr_deriv (by rw [← hφ_w_eq r hr])
  let U : ℝ → ℝ := fun r ↦ E r * (θ_w r - φ_w r)
  have hU_ac : AbsolutelyContinuousOnInterval U t₀ T :=
    hE_ac.mul (hθ_ac.sub hφ_ac)
  have hU_deriv : ∀ᵐ r ∂volume.restrict (Icc t₀ T), HasDerivAt U (E r * g r) r := by
    filter_upwards [hE_deriv, hθ_deriv, hφ_deriv] with r hdE hdθ hdφ
    exact (hdE.mul (hdθ.sub hdφ)).congr_deriv (by simp only [Pi.sub_apply]; ring)
  intro s hs
  have hU_sub := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
    (hU_ac.mono (by rw [uIcc_of_le hs.2, uIcc_of_le ht₀]; exact Icc_subset_Icc_left hs.1))
  have hU_int_nonneg : 0 ≤ ∫ r in s..T, deriv U r := by
    have hcongr : (∫ r in s..T, deriv U r) = ∫ r in s..T, E r * g r := by
      refine intervalIntegral.integral_congr_ae ?_
      have hU_ae : ∀ᵐ r, r ∈ Icc t₀ T → HasDerivAt U (E r * g r) r :=
        (ae_restrict_iff' measurableSet_Icc).mp hU_deriv
      refine hU_ae.mono fun r hd hr ↦ ?_
      rw [uIoc_of_le hs.2] at hr
      exact (hd ⟨hs.1.trans hr.1.le, hr.2⟩).deriv
    rw [hcongr]
    refine intervalIntegral.integral_nonneg hs.2 fun r hr ↦ ?_
    exact mul_nonneg (Real.exp_pos _).le (hg_nonneg r ⟨hs.1.trans hr.1, hr.2⟩)
  have hUT : U T = 0 := by
    dsimp only [U]
    rw [hθ_w_eq T ⟨ht₀, le_rfl⟩, hφ_w_eq T ⟨ht₀, le_rfl⟩,
      hθ_bar_eq T ⟨ht₀, le_rfl⟩, hφ_eq T ⟨ht₀, le_rfl⟩]
    simp
  have hUs_le : U s ≤ 0 := by linarith
  have hdiff_le : θ_w s - φ_w s ≤ 0 :=
    nonpos_of_mul_nonpos_right hUs_le (Real.exp_pos _)
  rw [← hθ_w_eq s hs, ← hφ_w_eq s hs]
  linarith

/-- Pointwise-bounded core of `exists_unique_isValueOdeSol`. -/
private lemma exists_unique_isValueOdeSol_of_bdd {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbdd : ∀ j : Fin N, ∀ s ≤ mkt.T, 0 ≤ π j s ∧ π j s ≤ B ∧ 0 ≤ c j s ∧ c j s ≤ B)
    (i : Fin N) :
    ∃ δ κ : ℝ, 0 < δ ∧ δ ≤ κ ∧ ∀ {t₀ : ℝ≥0}, t₀ ≤ mkt.T →
      ∃ θ : ℝ → ℝ, IsValueOdeSol mkt pref π c i t₀ θ ∧
        (∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), δ ≤ θ s ∧ θ s ≤ κ) ∧
        ∀ θ' : ℝ → ℝ, IsValueOdeSol mkt pref π c i t₀ θ' →
          EqOn θ' θ (Icc (t₀ : ℝ) (mkt.T : ℝ)) := by
  obtain ⟨θ_bar, δ, hδ0, hθ_bar_cont, _, hθ_bar_ge, hθ_bar_int⟩ :=
    exists_valueOde_lower_barrier mkt pref hadm hB0 hbdd i
  obtain ⟨K_d, K_c, hKd0, hKc0, hcoeff⟩ := exists_bound_valueOdeCoeffs_of_bdd mkt pref hB0 hbdd i
  let q : ℝ := valueOdeExponent pref
  have hq_lt : q < 1 := valueOdeExponent_lt_one pref
  let a : ℝ → ℝ := fun r ↦ valueOdeDrift mkt pref π c i r.toNNReal
  let b : ℝ → ℝ := fun r ↦ valueOdeConsCoeff pref c i r.toNNReal
  have ha_meas : Measurable a :=
    (measurable_valueOdeDrift mkt pref hadm i).comp continuous_real_toNNReal.measurable
  have hb_meas : Measurable b :=
    (measurable_valueOdeConsCoeff mkt pref hadm i).comp continuous_real_toNNReal.measurable
  let L : ℝ := K_d + K_c * (|q| * δ ^ (q - 1))
  have hL0 : 0 ≤ L := by
    have : 0 ≤ |q| * δ ^ (q - 1) := mul_nonneg (abs_nonneg q) (Real.rpow_nonneg hδ0.le _)
    positivity
  let truncRhs : ℝ → ℝ → ℝ := fun r y ↦ -(a r * y + b r * (max y δ) ^ q)
  have hcarath (t₀ : ℝ≥0) (ht₀ : t₀ ≤ mkt.T) :
      ODE.IsCaratheodoryLipschitzOn truncRhs (t₀ : ℝ) (mkt.T : ℝ) (fun _ ↦ L) := by
    refine ⟨NNReal.coe_le_coe.mpr ht₀, integrableOn_const (by simp),
      .of_forall fun _ ↦ hL0, fun y ↦ ?_, ?_, ?_⟩
    · exact ((ha_meas.mul measurable_const).add (hb_meas.mul measurable_const)).neg
        |>.aestronglyMeasurable.restrict
    · refine (integrableOn_const (C := K_c * δ ^ q) (by simp)).mono'
        (((ha_meas.mul measurable_const).add (hb_meas.mul measurable_const)).neg
          |>.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hmax0 : max (0 : ℝ) δ = δ := max_eq_right hδ0.le
      dsimp only [truncRhs]
      rw [mul_zero, zero_add, hmax0, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (hcoeff r.toNNReal hrT).2.1 (Real.rpow_nonneg hδ0.le _))]
      exact mul_le_mul_of_nonneg_right (hcoeff r.toNNReal hrT).2.2 (Real.rpow_nonneg hδ0.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr x y
      have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      dsimp only [truncRhs]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, neg_sub_neg]
      have hsplit : (a r * y + b r * (max y δ) ^ q) - (a r * x + b r * (max x δ) ^ q) =
          a r * (y - x) + b r * ((max y δ) ^ q - (max x δ) ^ q) := by ring
      rw [hsplit]
      calc |a r * (y - x) + b r * ((max y δ) ^ q - (max x δ) ^ q)|
          ≤ |a r * (y - x)| + |b r * ((max y δ) ^ q - (max x δ) ^ q)| := abs_add_le _ _
        _ = |a r| * |y - x| + b r * |(max y δ) ^ q - (max x δ) ^ q| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hcoeff r.toNNReal hrT).2.1]
        _ ≤ K_d * |y - x| + K_c * ((|q| * δ ^ (q - 1)) * |y - x|) := by
            gcongr
            · exact (hcoeff r.toNNReal hrT).1
            · exact (hcoeff r.toNNReal hrT).2.2
            · exact max_rpow_lipschitz hδ0 hq_lt.le y x
        _ = L * |x - y| := by rw [abs_sub_comm y x]; dsimp [L]; ring
  let κ : ℝ := max δ
    (if pref.gamma ≤ 1 - pref.alpha then
      (1 + K_c * (mkt.T : ℝ)) * Real.exp ((K_d + K_c) * (mkt.T : ℝ))
    else
      (1 + K_c * δ ^ q * (mkt.T : ℝ)) * Real.exp (K_d * (mkt.T : ℝ)))
  refine ⟨δ, κ, hδ0, le_max_left _ _, fun {t₀} ht₀ ↦ ?_⟩
  let hf := hcarath t₀ ht₀
  let θ : ℝ → ℝ := hf.backwardSol 1
  have hθ_cont : ContinuousOn θ (Icc (t₀ : ℝ) (mkt.T : ℝ)) := hf.continuousOn_backwardSol 1
  have hθ_T : θ (mkt.T : ℝ) = 1 := hf.backwardSol_terminal 1
  have hθ_int : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), θ s = 1 - ∫ r in s..(mkt.T : ℝ), truncRhs r (θ r) :=
    hf.backwardSol_eq_sub_intervalIntegral 1
  have hsub0 : Icc (t₀ : ℝ) (mkt.T : ℝ) ⊆ Icc (0 : ℝ) (mkt.T : ℝ) :=
    Icc_subset_Icc_left t₀.coe_nonneg
  have hsub_uIoc : uIoc (t₀ : ℝ) (mkt.T : ℝ) ⊆ Icc (t₀ : ℝ) (mkt.T : ℝ) :=
    uIoc_subset_uIcc.trans (uIcc_of_le (NNReal.coe_le_coe.mpr ht₀)).subset
  have ha_ivl : IntervalIntegrable a volume (t₀ : ℝ) (mkt.T : ℝ) :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K_d))
      ha_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ by
        rw [uIoc_of_le (NNReal.coe_le_coe.mpr ht₀)] at hr
        exact (hcoeff r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1)
  have haθ_bar_int : IntervalIntegrable (fun r ↦ a r * θ_bar r) volume (t₀ : ℝ) (mkt.T : ℝ) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_bar_cont
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K_d * max M 0))
      (ha_meas.aestronglyMeasurable.mul
        ((hθ_bar_cont.mono (hsub_uIoc.trans hsub0)).aestronglyMeasurable measurableSet_uIoc))
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr ht₀)] at hr
    have hr0 : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := hsub0 ⟨hr.1.le, hr.2⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hcoeff r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).1
      ((hM r hr0).trans (le_max_left M 0)) (abs_nonneg _) hKd0
  have hθ_lower : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), δ ≤ θ s := by
    obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont
    have hmax_pow_cont : ContinuousOn (fun r ↦ (max (θ r) δ) ^ q) (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
      (ContinuousOn.sup hθ_cont continuousOn_const).rpow_const fun _ _ ↦
        Or.inl (hδ0.trans_le (le_max_right _ _)).ne'
    have hφ_int' : IntervalIntegrable (fun r ↦ a r * θ r + b r * (max (θ r) δ) ^ q)
        volume (t₀ : ℝ) (mkt.T : ℝ) := by
      refine IntervalIntegrable.mono_fun'
        (intervalIntegrable_const (c := K_d * max Mθ 0 + K_c * max ((max Mθ 0) ^ q) (δ ^ q)))
        ((ha_meas.aestronglyMeasurable.mul
          ((hθ_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
          (hb_meas.aestronglyMeasurable.mul
            ((hmax_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)))
        ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
      rw [uIoc_of_le (NNReal.coe_le_coe.mpr ht₀)] at hr
      have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨hr.1.le, hr.2⟩
      have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hmax_pos : 0 < max (θ r) δ := hδ0.trans_le (le_max_right _ _)
      have hpow_le : (max (θ r) δ) ^ q ≤ max ((max Mθ 0) ^ q) (δ ^ q) := by
        by_cases hq0 : 0 ≤ q
        · have hθ_le_M : θ r ≤ max Mθ 0 :=
            (le_abs_self (θ r)).trans
              ((Real.norm_eq_abs (θ r)).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0))
          have hstep1 : (max (θ r) δ) ^ q ≤ (max (max Mθ 0) δ) ^ q :=
            Real.rpow_le_rpow hmax_pos.le (max_le_max hθ_le_M le_rfl) hq0
          rcases max_cases (max Mθ 0) δ with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm] at hstep1; exact hstep1.trans (le_max_left ((max Mθ 0) ^ q) (δ ^ q))
          · rw [hm] at hstep1; exact hstep1.trans (le_max_right ((max Mθ 0) ^ q) (δ ^ q))
        · push Not at hq0
          exact (Real.rpow_le_rpow_of_nonpos hδ0 (le_max_right _ _) hq0.le).trans
            (le_max_right ((max Mθ 0) ^ q) (δ ^ q))
      dsimp only
      rw [Real.norm_eq_abs]
      calc |a r * θ r + b r * (max (θ r) δ) ^ q|
          ≤ |a r * θ r| + |b r * (max (θ r) δ) ^ q| := abs_add_le _ _
        _ = |a r| * |θ r| + b r * (max (θ r) δ) ^ q := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hcoeff r.toNNReal hrT).2.1,
              abs_of_nonneg (Real.rpow_nonneg hmax_pos.le _)]
        _ ≤ K_d * max Mθ 0 + K_c * max ((max Mθ 0) ^ q) (δ ^ q) := by
            gcongr
            · exact (hcoeff r.toNNReal hrT).1
            · exact (hMθ r hrI).trans (le_max_left Mθ 0)
            · exact (hcoeff r.toNNReal hrT).2.2
    have hφ_pos_eq : ∀ u ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
        θ u = 1 + ∫ r in u..(mkt.T : ℝ), (a r * θ r + b r * (max (θ r) δ) ^ q) := by
      intro u hu
      have h1 := hθ_int u hu
      have hneg_ivl : (∫ r in u..(mkt.T : ℝ), truncRhs r (θ r)) =
          -∫ r in u..(mkt.T : ℝ), (a r * θ r + b r * (max (θ r) δ) ^ q) := by
        rw [← intervalIntegral.integral_neg]
      linarith
    have hle_bar := lower_barrier_le_of_integral_ge (NNReal.coe_le_coe.mpr ht₀)
      ha_ivl haθ_bar_int hφ_int'
      (fun r hr ↦ mul_nonneg (hcoeff r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).2.1
        (Real.rpow_nonneg ((le_max_right (θ r) δ).trans' hδ0.le) _))
      (fun u hu ↦ hθ_bar_int u (hsub0 hu)) hφ_pos_eq
    intro s hs
    exact (hθ_bar_ge s (hsub0 hs)).trans (hle_bar s hs)
  have hθ_sol : IsValueOdeSol mkt pref π c i t₀ θ := by
    refine ⟨hθ_cont, hθ_T, fun s hs ↦ hδ0.trans_le (hθ_lower s hs), fun s hs ↦ ?_⟩
    rw [hθ_int s hs]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hs.2] at hr
    have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨hs.1.trans hr.1.le, hr.2⟩
    have hmax_eq : max (θ r) δ = θ r := max_eq_left (hθ_lower r hrI)
    dsimp only [valueOdeRhs, truncRhs, a, b, q]
    rw [hmax_eq]
  have hθ_upper : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), θ s ≤ κ := by
    obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont
    have hθ_pow_cont : ContinuousOn (fun r ↦ (θ r) ^ q) (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
      hθ_cont.rpow_const fun r hr ↦ Or.inl (hδ0.trans_le (hθ_lower r hr)).ne'
    have h_ivl_all : IntervalIntegrable (fun r ↦ a r * θ r + b r * (θ r) ^ q)
        volume (t₀ : ℝ) (mkt.T : ℝ) := by
      refine IntervalIntegrable.mono_fun'
        (intervalIntegrable_const (c := K_d * max Mθ 0 + K_c * max ((max Mθ 0) ^ q) (δ ^ q)))
        ((ha_meas.aestronglyMeasurable.mul
          ((hθ_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
          (hb_meas.aestronglyMeasurable.mul
            ((hθ_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)))
        ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
      rw [uIoc_of_le (NNReal.coe_le_coe.mpr ht₀)] at hr
      have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨hr.1.le, hr.2⟩
      have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hθpos : 0 < θ r := hδ0.trans_le (hθ_lower r hrI)
      have hpow_le : (θ r) ^ q ≤ max ((max Mθ 0) ^ q) (δ ^ q) := by
        by_cases hq0 : 0 ≤ q
        · have hθ_le_M : θ r ≤ max Mθ 0 :=
            (le_abs_self (θ r)).trans
              ((Real.norm_eq_abs (θ r)).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0))
          exact (Real.rpow_le_rpow hθpos.le hθ_le_M hq0).trans
            (le_max_left ((max Mθ 0) ^ q) (δ ^ q))
        · push Not at hq0
          exact (Real.rpow_le_rpow_of_nonpos hδ0 (hθ_lower r hrI) hq0.le).trans
            (le_max_right ((max Mθ 0) ^ q) (δ ^ q))
      dsimp only
      rw [Real.norm_eq_abs]
      calc |a r * θ r + b r * (θ r) ^ q|
          ≤ |a r * θ r| + |b r * (θ r) ^ q| := abs_add_le _ _
        _ = |a r| * |θ r| + b r * (θ r) ^ q := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hcoeff r.toNNReal hrT).2.1,
              abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
        _ ≤ K_d * max Mθ 0 + K_c * max ((max Mθ 0) ^ q) (δ ^ q) := by
            gcongr
            · exact (hcoeff r.toNNReal hrT).1
            · exact (hMθ r hrI).trans (le_max_left Mθ 0)
            · exact (hcoeff r.toNNReal hrT).2.2
    by_cases hcase : pref.gamma ≤ 1 - pref.alpha
    · have hq0 : 0 ≤ q := div_nonneg (by linarith) pref.one_sub_gamma_pos.le
      have hgr : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
          θ s ≤ (1 + K_c * (mkt.T : ℝ)) + ∫ r in s..(mkt.T : ℝ), (K_d + K_c) * θ r := by
        intro s hs
        have hsub : Icc s (mkt.T : ℝ) ⊆ Icc (t₀ : ℝ) (mkt.T : ℝ) := Icc_subset_Icc_left hs.1
        have h_ivl : IntervalIntegrable (fun r ↦ a r * θ r + b r * (θ r) ^ q)
            volume s (mkt.T : ℝ) :=
          h_ivl_all.mono_set (by
            rw [uIcc_of_le hs.2, uIcc_of_le (NNReal.coe_le_coe.mpr ht₀)]; exact hsub)
        have hrhs_int : IntervalIntegrable (fun r ↦ (K_d + K_c) * θ r) volume s (mkt.T : ℝ) :=
          (continuousOn_const.mul (hθ_cont.mono hsub)).intervalIntegrable_of_Icc hs.2
        have hθs : θ s = 1 + ∫ r in s..(mkt.T : ℝ), (a r * θ r + b r * (θ r) ^ q) := by
          have h1 := hθ_sol.2.2.2 s hs
          have hneg : (∫ r in s..(mkt.T : ℝ), valueOdeRhs mkt pref π c i r (θ r)) =
              -∫ r in s..(mkt.T : ℝ), (a r * θ r + b r * (θ r) ^ q) := by
            rw [← intervalIntegral.integral_neg]; rfl
          linarith
        have hmono : (∫ r in s..(mkt.T : ℝ), (a r * θ r + b r * (θ r) ^ q)) ≤
            ∫ r in s..(mkt.T : ℝ), (K_c + (K_d + K_c) * θ r) := by
          refine intervalIntegral.integral_mono_ae_restrict hs.2 h_ivl
            (intervalIntegrable_const.add hrhs_int) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := hsub hr
          have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
          have hθpos : 0 < θ r := hδ0.trans_le (hθ_lower r hrI)
          have hpow : (θ r) ^ q ≤ 1 + θ r := by
            rcases le_total (θ r) 1 with hle1 | hge1
            · have : (θ r) ^ q ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow hθpos.le hle1 hq0
              rw [Real.one_rpow] at this; linarith
            · have : (θ r) ^ q ≤ (θ r) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hq_lt.le
              rw [Real.rpow_one] at this; linarith
          have ha_le : a r * θ r ≤ K_d * θ r := by
            calc a r * θ r ≤ |a r * θ r| := le_abs_self _
              _ = |a r| * θ r := by rw [abs_mul, abs_of_pos hθpos]
              _ ≤ K_d * θ r := mul_le_mul_of_nonneg_right (hcoeff r.toNNReal hrT).1 hθpos.le
          have hb_le : b r * (θ r) ^ q ≤ K_c * (1 + θ r) :=
            mul_le_mul (hcoeff r.toNNReal hrT).2.2 hpow (Real.rpow_nonneg hθpos.le _) hKc0
          nlinarith
        have hconst_le : (∫ _ in s..(mkt.T : ℝ), K_c) ≤ K_c * (mkt.T : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          nlinarith [t₀.coe_nonneg.trans hs.1]
        rw [intervalIntegral.integral_add intervalIntegrable_const hrhs_int] at hmono
        linarith
      have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hθ_cont
        (integrableOn_const (by simp)) (.of_forall fun _ ↦ by positivity) hgr
      intro s hs
      have h0 := hres s hs
      rw [intervalIntegral.integral_const, smul_eq_mul] at h0
      have hexp_le : Real.exp (((mkt.T : ℝ) - s) * (K_d + K_c)) ≤
          Real.exp ((K_d + K_c) * (mkt.T : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [t₀.coe_nonneg.trans hs.1]
      have hC0 : 0 ≤ 1 + K_c * (mkt.T : ℝ) := by positivity
      calc θ s ≤ (1 + K_c * (mkt.T : ℝ)) * Real.exp (((mkt.T : ℝ) - s) * (K_d + K_c)) := h0
        _ ≤ (1 + K_c * (mkt.T : ℝ)) * Real.exp ((K_d + K_c) * (mkt.T : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le hC0
        _ ≤ κ := by
            dsimp only [κ]
            split_ifs
            exact le_max_right _ _
    · have hq_neg : q < 0 := div_neg_of_neg_of_pos (by linarith) pref.one_sub_gamma_pos
      have hgr : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
          θ s ≤ (1 + K_c * δ ^ q * (mkt.T : ℝ)) + ∫ r in s..(mkt.T : ℝ), K_d * θ r := by
        intro s hs
        have hsub : Icc s (mkt.T : ℝ) ⊆ Icc (t₀ : ℝ) (mkt.T : ℝ) := Icc_subset_Icc_left hs.1
        have h_ivl : IntervalIntegrable (fun r ↦ a r * θ r + b r * (θ r) ^ q)
            volume s (mkt.T : ℝ) :=
          h_ivl_all.mono_set (by
            rw [uIcc_of_le hs.2, uIcc_of_le (NNReal.coe_le_coe.mpr ht₀)]; exact hsub)
        have hrhs_int : IntervalIntegrable (fun r ↦ K_d * θ r) volume s (mkt.T : ℝ) :=
          (continuousOn_const.mul (hθ_cont.mono hsub)).intervalIntegrable_of_Icc hs.2
        have hθs : θ s = 1 + ∫ r in s..(mkt.T : ℝ), (a r * θ r + b r * (θ r) ^ q) := by
          have h1 := hθ_sol.2.2.2 s hs
          have hneg : (∫ r in s..(mkt.T : ℝ), valueOdeRhs mkt pref π c i r (θ r)) =
              -∫ r in s..(mkt.T : ℝ), (a r * θ r + b r * (θ r) ^ q) := by
            rw [← intervalIntegral.integral_neg]; rfl
          linarith
        have hmono : (∫ r in s..(mkt.T : ℝ), (a r * θ r + b r * (θ r) ^ q)) ≤
            ∫ r in s..(mkt.T : ℝ), (K_c * δ ^ q + K_d * θ r) := by
          refine intervalIntegral.integral_mono_ae_restrict hs.2 h_ivl
            (intervalIntegrable_const.add hrhs_int) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := hsub hr
          have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
          have hθpos : 0 < θ r := hδ0.trans_le (hθ_lower r hrI)
          have hpow : (θ r) ^ q ≤ δ ^ q :=
            Real.rpow_le_rpow_of_nonpos hδ0 (hθ_lower r hrI) hq_neg.le
          have ha_le : a r * θ r ≤ K_d * θ r := by
            calc a r * θ r ≤ |a r * θ r| := le_abs_self _
              _ = |a r| * θ r := by rw [abs_mul, abs_of_pos hθpos]
              _ ≤ K_d * θ r := mul_le_mul_of_nonneg_right (hcoeff r.toNNReal hrT).1 hθpos.le
          have hb_le : b r * (θ r) ^ q ≤ K_c * δ ^ q :=
            mul_le_mul (hcoeff r.toNNReal hrT).2.2 hpow (Real.rpow_nonneg hθpos.le _) hKc0
          nlinarith
        have hconst_le : (∫ _ in s..(mkt.T : ℝ), K_c * δ ^ q) ≤ K_c * δ ^ q * (mkt.T : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : 0 ≤ K_c * δ ^ q := mul_nonneg hKc0 (Real.rpow_nonneg hδ0.le _)
          nlinarith [t₀.coe_nonneg.trans hs.1]
        rw [intervalIntegral.integral_add intervalIntegrable_const hrhs_int] at hmono
        linarith
      have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hθ_cont
        (integrableOn_const (by simp)) (.of_forall fun _ ↦ hKd0) hgr
      intro s hs
      have h0 := hres s hs
      rw [intervalIntegral.integral_const, smul_eq_mul] at h0
      have hexp_le : Real.exp (((mkt.T : ℝ) - s) * K_d) ≤ Real.exp (K_d * (mkt.T : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [t₀.coe_nonneg.trans hs.1]
      have hC0 : 0 ≤ 1 + K_c * δ ^ q * (mkt.T : ℝ) :=
        add_nonneg zero_le_one (mul_nonneg (mul_nonneg hKc0 (Real.rpow_nonneg hδ0.le _))
          mkt.T.coe_nonneg)
      calc θ s ≤ (1 + K_c * δ ^ q * (mkt.T : ℝ)) * Real.exp (((mkt.T : ℝ) - s) * K_d) := h0
        _ ≤ (1 + K_c * δ ^ q * (mkt.T : ℝ)) * Real.exp (K_d * (mkt.T : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le hC0
        _ ≤ κ := by
            dsimp only [κ]
            split_ifs
            exact le_max_right _ _
  refine ⟨θ, hθ_sol, fun s hs ↦ ⟨hθ_lower s hs, hθ_upper s hs⟩, fun θ' hθ' ↦ ?_⟩
  have hθ'_lower : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), δ ≤ θ' s := by
    obtain ⟨Mθ', hMθ'⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ'.1
    obtain ⟨r_min', hr_min'_mem, hr_min'⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(t₀ : ℝ), left_mem_Icc.mpr (NNReal.coe_le_coe.mpr ht₀)⟩ hθ'.1
    have hδ' : 0 < θ' r_min' := hθ'.2.2.1 r_min' hr_min'_mem
    have hθ'_pow_cont : ContinuousOn (fun r ↦ (θ' r) ^ q) (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
      hθ'.1.rpow_const fun r hr ↦ Or.inl (hθ'.2.2.1 r hr).ne'
    have hφ_int' : IntervalIntegrable (fun r ↦ a r * θ' r + b r * (θ' r) ^ q)
        volume (t₀ : ℝ) (mkt.T : ℝ) := by
      refine IntervalIntegrable.mono_fun'
        (intervalIntegrable_const
          (c := K_d * max Mθ' 0 + K_c * max ((max Mθ' 0) ^ q) ((θ' r_min') ^ q)))
        ((ha_meas.aestronglyMeasurable.mul
          ((hθ'.1.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
          (hb_meas.aestronglyMeasurable.mul
            ((hθ'_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)))
        ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
      rw [uIoc_of_le (NNReal.coe_le_coe.mpr ht₀)] at hr
      have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨hr.1.le, hr.2⟩
      have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hθpos : 0 < θ' r := hθ'.2.2.1 r hrI
      have hpow_le : (θ' r) ^ q ≤ max ((max Mθ' 0) ^ q) ((θ' r_min') ^ q) := by
        by_cases hq0 : 0 ≤ q
        · exact (Real.rpow_le_rpow hθpos.le
            ((le_abs_self (θ' r)).trans ((hMθ' r hrI).trans (le_max_left Mθ' 0))) hq0).trans
            (le_max_left _ _)
        · push Not at hq0
          exact (Real.rpow_le_rpow_of_nonpos hδ' (hr_min' hrI) hq0.le).trans (le_max_right _ _)
      dsimp only
      rw [Real.norm_eq_abs]
      calc |a r * θ' r + b r * (θ' r) ^ q|
          ≤ |a r * θ' r| + |b r * (θ' r) ^ q| := abs_add_le _ _
        _ = |a r| * |θ' r| + b r * (θ' r) ^ q := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hcoeff r.toNNReal hrT).2.1,
              abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
        _ ≤ K_d * max Mθ' 0 + K_c * max ((max Mθ' 0) ^ q) ((θ' r_min') ^ q) := by
            gcongr
            · exact (hcoeff r.toNNReal hrT).1
            · exact (hMθ' r hrI).trans (le_max_left Mθ' 0)
            · exact (hcoeff r.toNNReal hrT).2.2
    have hφ_pos_eq : ∀ u ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
        θ' u = 1 + ∫ r in u..(mkt.T : ℝ), (a r * θ' r + b r * (θ' r) ^ q) := by
      intro u hu
      have h1 := hθ'.2.2.2 u hu
      have hneg_ivl : (∫ r in u..(mkt.T : ℝ), valueOdeRhs mkt pref π c i r (θ' r)) =
          -∫ r in u..(mkt.T : ℝ), (a r * θ' r + b r * (θ' r) ^ q) := by
        rw [← intervalIntegral.integral_neg]; rfl
      linarith
    have hle_bar := lower_barrier_le_of_integral_ge (NNReal.coe_le_coe.mpr ht₀)
      ha_ivl haθ_bar_int hφ_int'
      (fun r hr ↦ mul_nonneg (hcoeff r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)).2.1
        (Real.rpow_nonneg (hθ'.2.2.1 r hr).le _))
      (fun u hu ↦ hθ_bar_int u (hsub0 hu)) hφ_pos_eq
    intro s hs
    exact (hθ_bar_ge s (hsub0 hs)).trans (hle_bar s hs)
  have hθ'_int_trunc : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      θ' s = 1 - ∫ r in s..(mkt.T : ℝ), truncRhs r (θ' r) := by
    intro s hs
    rw [hθ'.2.2.2 s hs]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hs.2] at hr
    have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := ⟨hs.1.trans hr.1.le, hr.2⟩
    have hmax_eq : max (θ' r) δ = θ' r := max_eq_left (hθ'_lower r hrI)
    dsimp only [valueOdeRhs, truncRhs, a, b, q]
    rw [hmax_eq]
  exact hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hθ'.1 hθ'_int_trunc

/-- `IsValueOdeSol` is invariant under changing `(π, c)` on a Lebesgue-null subset of `[0, T]`. -/
theorem isValueOdeSol_congr_ae {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c π' c' : Fin N → ℝ≥0 → ℝ}
    (hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (mkt.T : ℝ))), ∀ j : Fin N,
      π j s.toNNReal = π' j s.toNNReal ∧ c j s.toNNReal = c' j s.toNNReal)
    {i : Fin N} {t₀ : ℝ≥0} {θ : ℝ → ℝ} :
    IsValueOdeSol mkt pref π c i t₀ θ ↔ IsValueOdeSol mkt pref π' c' i t₀ θ := by
  have hae_vol : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) → ∀ j : Fin N,
      π j r.toNNReal = π' j r.toNNReal ∧ c j r.toNNReal = c' j r.toNNReal :=
    (ae_restrict_iff' measurableSet_Icc).mp hae
  have hrhs_eq : ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      (∫ r in s..(mkt.T : ℝ), valueOdeRhs mkt pref π c i r (θ r)) =
        ∫ r in s..(mkt.T : ℝ), valueOdeRhs mkt pref π' c' i r (θ r) := by
    intro s hs
    refine intervalIntegral.integral_congr_ae (hae_vol.mono fun r hr hru ↦ ?_)
    rw [uIoc_of_le hs.2] at hru
    have hri := hr ⟨t₀.coe_nonneg.trans (hs.1.trans hru.1.le), hru.2⟩
    simp only [valueOdeRhs, valueOdeDrift, valueOdeConsCoeff, portfolioDrift_def,
      portfolioVolatility_def]
    rw [Finset.sum_congr rfl fun j _ ↦ (hri j).1,
      Finset.sum_congr rfl fun j _ ↦ (hri j).2, (hri i).2]
  constructor
  · rintro ⟨hc, hT, hpos, hint⟩
    exact ⟨hc, hT, hpos, fun s hs ↦ by rw [← hrhs_eq s hs]; exact hint s hs⟩
  · rintro ⟨hc, hT, hpos, hint⟩
    exact ⟨hc, hT, hpos, fun s hs ↦ by rw [hrhs_eq s hs]; exact hint s hs⟩

/-- **Existence, uniqueness, and uniform positive a priori bounds for the value ODE**
(Proposition 2.1, eq. (2.6), and Appendix A):
for any `t₀ ≤ T`, admissible `(π, c)`, and agent `i`, there exists a unique positive Carathéodory
solution `θ_i` of eq. (2.6) on `[t₀, T]`, and there exist constants `0 < δ ≤ κ`
independent of `t₀` such that `δ ≤ θ_i(s) ≤ κ` for all `s ∈ [t₀, T]`. -/
theorem exists_unique_isValueOdeSol {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    ∃ δ κ : ℝ, 0 < δ ∧ δ ≤ κ ∧ ∀ {t₀ : ℝ≥0}, t₀ ≤ mkt.T →
      ∃ θ : ℝ → ℝ, IsValueOdeSol mkt pref π c i t₀ θ ∧
        (∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), δ ≤ θ s ∧ θ s ≤ κ) ∧
        ∀ θ' : ℝ → ℝ, IsValueOdeSol mkt pref π c i t₀ θ' →
          EqOn θ' θ (Icc (t₀ : ℝ) (mkt.T : ℝ)) := by
  obtain ⟨π', c', B, hB0, hadm', hbdd', hae⟩ :=
    exists_pointwise_bdd_rep_of_isAdmissibleStrategy hadm
  obtain ⟨δ, κ, hδ, hδκ, hex⟩ := exists_unique_isValueOdeSol_of_bdd mkt pref hadm' hB0 hbdd' i
  have hiff : ∀ {t₀ : ℝ≥0} {θ : ℝ → ℝ},
      IsValueOdeSol mkt pref π c i t₀ θ ↔ IsValueOdeSol mkt pref π' c' i t₀ θ :=
    isValueOdeSol_congr_ae mkt pref (hae.mono fun _ h j ↦ ⟨(h j).1.symm, (h j).2.symm⟩)
  refine ⟨δ, κ, hδ, hδκ, fun ht₀ ↦ ?_⟩
  obtain ⟨θ, hθ, hbnd, huniq⟩ := hex ht₀
  exact ⟨θ, hiff.mpr hθ, hbnd, fun θ' hθ' ↦ huniq θ' (hiff.mp hθ')⟩

end Papers.arxiv_2402_04895
