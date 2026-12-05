module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, Foad Shokrollahi,
   Tommi Sottinen, "Hedging in Jump Diffusion Model with Transaction Costs", arXiv:2408.10785
   (v1), https://arxiv.org/abs/2408.10785. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10785.ConditionalLeastSquares
public import Papers.arxiv_2408_10785.GaussianIntegrals
public import TauCeti.Probability.Finance.BlackScholes.Basic

/-!
# Conditional Least-Squares Hedging for a European Call Option

This module formalizes Corollary 5.1 (`cor: EU_Call`, equations `eq: ell_Call` and `eq: LS_Call`)
from Section 5 (European Vanilla Call Option) of Almani, Shokrollahi, and Sottinen, *Hedging in
Jump Diffusion Model with Transaction Costs* (`arXiv:2408.10785v1`), proved under standard Lean
axioms on canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

* `Papers.«arxiv-2408.10785».bsCallZeroRate`, `Papers.«arxiv-2408.10785».bsCallZeroRate_eq`, and
  `Papers.«arxiv-2408.10785».measurable_bsCallZeroRate` — the zero-interest-rate Black--Scholes
  European call pricing function `g_{Call}(t, s) = s Φ(d^+_t) - K Φ(d^-_t)` built on
  `TauCeti.BlackScholes.callPrice`.
* `Papers.«arxiv-2408.10785».callCoeffA`, `Papers.«arxiv-2408.10785».callCoeffC`,
  `Papers.«arxiv-2408.10785».callCoeffBPlus`, `Papers.«arxiv-2408.10785».callCoeffBMinus`, and
  `Papers.«arxiv-2408.10785».callTheoreticalEllFormula` — the step coefficients `a_i`, `c_i`,
  `b_i^+`, `b_i^-` and closed-form theoretical threshold `ℓ^{Call}_{t_i}` (`eq: ell_Call`).
* `Papers.«arxiv-2408.10785».bsCall_gaussian_expectation` — exact evaluation of the exponentially
  tilted Gaussian expectation `E^{0, Δt_{i+1}}_z[exp(σ z) g_{Call}(t_{i+1}, S^{BS}_{t_{i+1}})]`.
* `Papers.«arxiv-2408.10785».cor_EU_Call_ell`, `Papers.«arxiv-2408.10785».cor_EU_Call_no_trade`,
  `Papers.«arxiv-2408.10785».cor_EU_Call_trade`, and
  `Papers.«arxiv-2408.10785».cor_EU_Call_strategy` — Corollary 5.1 (`cor: EU_Call`), establishing
  the closed-form threshold `ℓ^{Call}_{t_i}` (`eq: ell_Call`) and explicit no-trade and long/short
  CLH updates (`eq: LS_Call`).

## Source correspondence

* `HedgingWJ.tex` lines 599--651 (Section 5): Corollary 5.1 (`cor: EU_Call`), `eq: ell_Call`,
  `eq: LS_Call`, and `eq: call_1`.

## Formalization notes

* In `HedgingWJ.tex` line 647 (inside the proof of `cor: EU_Call`), the intermediate display
  contains a harmless typographical `+ y` in the exponent `(μ + 3 σ^2 / 2) Δt_{i+1} + y`; this
  typographical symbol does not appear in the resulting equation `eq: ell_Call` on line 649,
  where `(μ - σ^2 / 2) + (μ + 3 σ^2 / 2) = 2 μ + σ^2 = μ + (μ + σ^2)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2408_10785

/-! ### 1. Zero-Interest-Rate Black--Scholes European Call Value -/

section BlackScholesCall

/-- Zero-interest-rate Black--Scholes European call option price `g_{Call}(t, s)` with volatility
`σ`, strike `K`, and maturity `T`, defined via `TauCeti.BlackScholes.callPrice s 0 σ K (T - t)`. -/
def bsCallZeroRate (σ K T t s : ℝ) : ℝ :=
  TauCeti.BlackScholes.callPrice s 0 σ K (T - t)

/-- Unfolding lemma for `bsCallZeroRate`. -/
theorem bsCallZeroRate_def (σ K T t s : ℝ) :
    bsCallZeroRate σ K T t s = TauCeti.BlackScholes.callPrice s 0 σ K (T - t) := by
  rfl

/-- Pointwise evaluation lemma for `bsCallZeroRate`. -/
@[simp]
theorem bsCallZeroRate_apply (σ K T t s : ℝ) :
    bsCallZeroRate σ K T t s = TauCeti.BlackScholes.callPrice s 0 σ K (T - t) := by
  rfl

/-- Closed-form Black--Scholes call formula at zero interest rate (`HedgingWJ.tex` line 625):
`g_{Call}(t, s) = s Φ(d^+(s, 0, σ, K, T - t)) - K Φ(d^-(s, 0, σ, K, T - t))`. -/
theorem bsCallZeroRate_eq (σ K T t s : ℝ) :
    bsCallZeroRate σ K T t s =
      s * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus s 0 σ K (T - t)) -
        K * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dMinus s 0 σ K (T - t)) := by
  rw [bsCallZeroRate_def, TauCeti.BlackScholes.callPrice_def]
  simp

/-- Borel measurability of the spot-price map `s ↦ bsCallZeroRate σ K T t s`. -/
theorem measurable_bsCallZeroRate (σ K T t : ℝ) :
    Measurable (bsCallZeroRate σ K T t) := by
  have heq : bsCallZeroRate σ K T t =
      fun s : ℝ ↦
        s * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dPlus s 0 σ K (T - t)) -
          K * cdf (gaussianReal 0 1) (TauCeti.BlackScholes.dMinus s 0 σ K (T - t)) :=
    funext (bsCallZeroRate_eq σ K T t)
  rw [heq]
  have hpair : Measurable (fun s : ℝ ↦ (s, T - t)) := measurable_id.prodMk measurable_const
  have hdPlus : Measurable (fun s : ℝ ↦ TauCeti.BlackScholes.dPlus s 0 σ K (T - t)) :=
    (TauCeti.BlackScholes.measurable_dPlus 0 σ K).comp hpair
  have hdMinus : Measurable (fun s : ℝ ↦ TauCeti.BlackScholes.dMinus s 0 σ K (T - t)) :=
    (TauCeti.BlackScholes.measurable_dMinus 0 σ K).comp hpair
  have hcdf : Measurable (cdf (gaussianReal 0 1)) := (monotone_cdf (gaussianReal 0 1)).measurable
  exact (measurable_id.mul (hcdf.comp hdPlus)).sub (measurable_const.mul (hcdf.comp hdMinus))

end BlackScholesCall

/-! ### 2. European Call CLH Coefficients (`cor: EU_Call`, `eq: ell_Call`) -/

section CallCoefficients

/-- Step coefficient `a_i = (σ * Δt_{i+1}) / √(T - t_{i+1})` in Corollary 5.1 (`cor: EU_Call`). -/
def callCoeffA (σ dt remT : ℝ) : ℝ :=
  (σ * dt) / Real.sqrt remT

/-- Unfolding lemma for `callCoeffA`. -/
theorem callCoeffA_def (σ dt remT : ℝ) :
    callCoeffA σ dt remT = (σ * dt) / Real.sqrt remT := by
  rfl

/-- Pointwise evaluation lemma for `callCoeffA`. -/
@[simp]
theorem callCoeffA_apply (σ dt remT : ℝ) :
    callCoeffA σ dt remT = (σ * dt) / Real.sqrt remT := by
  rfl

/-- Step coefficient `c_i = √(Δt_{i+1} / (T - t_{i+1}))` in Corollary 5.1 (`cor: EU_Call`). -/
def callCoeffC (dt remT : ℝ) : ℝ :=
  Real.sqrt (dt / remT)

/-- Unfolding lemma for `callCoeffC`. -/
theorem callCoeffC_def (dt remT : ℝ) :
    callCoeffC dt remT = Real.sqrt (dt / remT) := by
  rfl

/-- Pointwise evaluation lemma for `callCoeffC`. -/
@[simp]
theorem callCoeffC_apply (dt remT : ℝ) :
    callCoeffC dt remT = Real.sqrt (dt / remT) := by
  rfl

/-- Upper moneyness shift `b_i^+` in Corollary 5.1 (`cor: EU_Call`):
`b_i^+ = (log(S^{BS}_{t_i} / K) + (μ - σ^2 / 2) Δt_{i+1} + (σ^2 / 2)(T - t_{i+1}))`
`/ (σ √(T - t_{i+1}))`. -/
def callCoeffBPlus (μ σ K dt remT s_bs : ℝ) : ℝ :=
  (Real.log (s_bs / K) + (μ - σ ^ 2 / 2) * dt + σ ^ 2 / 2 * remT) / (σ * Real.sqrt remT)

/-- Unfolding lemma for `callCoeffBPlus`. -/
theorem callCoeffBPlus_def (μ σ K dt remT s_bs : ℝ) :
    callCoeffBPlus μ σ K dt remT s_bs =
      (Real.log (s_bs / K) + (μ - σ ^ 2 / 2) * dt + σ ^ 2 / 2 * remT) /
        (σ * Real.sqrt remT) := by
  rfl

/-- Pointwise evaluation lemma for `callCoeffBPlus`. -/
@[simp]
theorem callCoeffBPlus_apply (μ σ K dt remT s_bs : ℝ) :
    callCoeffBPlus μ σ K dt remT s_bs =
      (Real.log (s_bs / K) + (μ - σ ^ 2 / 2) * dt + σ ^ 2 / 2 * remT) /
        (σ * Real.sqrt remT) := by
  rfl

/-- Lower moneyness shift `b_i^- = b_i^+ - σ √(T - t_{i+1})` in Corollary 5.1 (`cor: EU_Call`). -/
def callCoeffBMinus (μ σ K dt remT s_bs : ℝ) : ℝ :=
  callCoeffBPlus μ σ K dt remT s_bs - σ * Real.sqrt remT

/-- Unfolding lemma for `callCoeffBMinus`. -/
theorem callCoeffBMinus_def (μ σ K dt remT s_bs : ℝ) :
    callCoeffBMinus μ σ K dt remT s_bs =
      callCoeffBPlus μ σ K dt remT s_bs - σ * Real.sqrt remT := by
  rfl

/-- Pointwise evaluation lemma for `callCoeffBMinus`. -/
@[simp]
theorem callCoeffBMinus_apply (μ σ K dt remT s_bs : ℝ) :
    callCoeffBMinus μ σ K dt remT s_bs =
      callCoeffBPlus μ σ K dt remT s_bs - σ * Real.sqrt remT := by
  rfl

/-- Closed-form theoretical CLH threshold `ℓ^{Call}_{t_i}` (`eq: ell_Call`, Corollary 5.1):
`S_{t_i} exp((μ + λ ε_1) Δt_{i+1}) [S^{BS}_{t_i} exp((μ + σ^2) Δt_{i+1})`
`Φ((2 a_i + b_i^+) / √(1 + c_i^2)) - K Φ((a_i + b_i^-) / √(1 + c_i^2))]`. -/
def callTheoreticalEllFormula (μ σ lam eps1 K dt remT s_jd s_bs : ℝ) : ℝ :=
  s_jd * Real.exp ((μ + lam * eps1) * dt) *
    (s_bs * Real.exp ((μ + σ ^ 2) * dt) *
      cdf (gaussianReal 0 1)
        ((2 * callCoeffA σ dt remT + callCoeffBPlus μ σ K dt remT s_bs) /
          Real.sqrt (1 + (callCoeffC dt remT) ^ 2)) -
    K * cdf (gaussianReal 0 1)
      ((callCoeffA σ dt remT + callCoeffBMinus μ σ K dt remT s_bs) /
        Real.sqrt (1 + (callCoeffC dt remT) ^ 2)))

/-- Unfolding lemma for `callTheoreticalEllFormula`. -/
theorem callTheoreticalEllFormula_def (μ σ lam eps1 K dt remT s_jd s_bs : ℝ) :
    callTheoreticalEllFormula μ σ lam eps1 K dt remT s_jd s_bs =
      s_jd * Real.exp ((μ + lam * eps1) * dt) *
        (s_bs * Real.exp ((μ + σ ^ 2) * dt) *
          cdf (gaussianReal 0 1)
            ((2 * callCoeffA σ dt remT + callCoeffBPlus μ σ K dt remT s_bs) /
              Real.sqrt (1 + (callCoeffC dt remT) ^ 2)) -
        K * cdf (gaussianReal 0 1)
          ((callCoeffA σ dt remT + callCoeffBMinus μ σ K dt remT s_bs) /
            Real.sqrt (1 + (callCoeffC dt remT) ^ 2))) := by
  rfl

/-- Pointwise evaluation lemma for `callTheoreticalEllFormula`. -/
@[simp]
theorem callTheoreticalEllFormula_apply (μ σ lam eps1 K dt remT s_jd s_bs : ℝ) :
    callTheoreticalEllFormula μ σ lam eps1 K dt remT s_jd s_bs =
      s_jd * Real.exp ((μ + lam * eps1) * dt) *
        (s_bs * Real.exp ((μ + σ ^ 2) * dt) *
          cdf (gaussianReal 0 1)
            ((2 * callCoeffA σ dt remT + callCoeffBPlus μ σ K dt remT s_bs) /
              Real.sqrt (1 + (callCoeffC dt remT) ^ 2)) -
        K * cdf (gaussianReal 0 1)
          ((callCoeffA σ dt remT + callCoeffBMinus μ σ K dt remT s_bs) /
            Real.sqrt (1 + (callCoeffC dt remT) ^ 2))) := by
  rfl

end CallCoefficients

/-! ### 3. Gaussian Expectation of Exponentially Tilted Call Payoff -/

section GaussianExpectation

private lemma dPlus_bsStep_eq {μ σ K dt remT s_bs : ℝ}
    (hs_bs : 0 < s_bs) (hK : 0 < K) (hσ : 0 < σ) (hremT : 0 < remT) (z : ℝ) :
    TauCeti.BlackScholes.dPlus
        (s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z)) 0 σ K remT =
      (1 / Real.sqrt remT) * z + callCoeffBPlus μ σ K dt remT s_bs := by
  have hsqrt_ne : Real.sqrt remT ≠ 0 := (Real.sqrt_pos.mpr hremT).ne'
  have hden_ne : σ * Real.sqrt remT ≠ 0 := mul_ne_zero hσ.ne' hsqrt_ne
  have hdiv : s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z) / K =
      (s_bs / K) * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z) :=
    mul_div_right_comm s_bs _ K
  rw [TauCeti.BlackScholes.dPlus_def, callCoeffBPlus_def, hdiv,
    Real.log_mul (div_pos hs_bs hK).ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hσ.ne', hsqrt_ne, hden_ne]
  ring

private lemma dMinus_bsStep_eq {μ σ K dt remT s_bs : ℝ}
    (hs_bs : 0 < s_bs) (hK : 0 < K) (hσ : 0 < σ) (hremT : 0 < remT) (z : ℝ) :
    TauCeti.BlackScholes.dMinus
        (s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z)) 0 σ K remT =
      (1 / Real.sqrt remT) * z + callCoeffBMinus μ σ K dt remT s_bs := by
  rw [TauCeti.BlackScholes.dMinus_def, dPlus_bsStep_eq hs_bs hK hσ hremT z, callCoeffBMinus_def]
  ring

private lemma one_add_sq_inv_sqrt_mul_eq {dt remT : ℝ} (hdt : 0 < dt) (hremT : 0 < remT) :
    1 + (1 / Real.sqrt remT) ^ 2 * dt = 1 + (callCoeffC dt remT) ^ 2 := by
  rw [callCoeffC_def, div_pow, one_pow, Real.sq_sqrt hremT.le,
    Real.sq_sqrt (div_nonneg hdt.le hremT.le)]
  ring

/-- **Gaussian expectation step in Corollary 5.1 (`HedgingWJ.tex` lines 638--648)**:
for `s_bs > 0`, `K > 0`, `σ > 0`, `dt > 0`, and `T - t₁ > 0`,
`∫ z, exp(σ z) g_{Call}(t₁, s_bs exp((μ - σ^2 / 2) dt + σ z)) dN(0, dt)(z)` equals
`s_bs exp((μ + 3 σ^2 / 2) dt) Φ((2 a_i + b_i^+) / √(1 + c_i^2))`
`- K exp((σ^2 / 2) dt) Φ((a_i + b_i^-) / √(1 + c_i^2))`. -/
theorem bsCall_gaussian_expectation (μ σ K T t₁ s_bs : ℝ) {dt : ℝ}
    (hs_bs : 0 < s_bs) (hK : 0 < K) (hσ : 0 < σ) (hdt : 0 < dt) (ht₁ : t₁ < T) :
    ∫ z, Real.exp (σ * z) *
        bsCallZeroRate σ K T t₁ (s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z))
      ∂gaussianReal 0 ⟨dt, hdt.le⟩ =
      s_bs * Real.exp ((μ + 3 / 2 * σ ^ 2) * dt) *
        cdf (gaussianReal 0 1)
          ((2 * callCoeffA σ dt (T - t₁) + callCoeffBPlus μ σ K dt (T - t₁) s_bs) /
            Real.sqrt (1 + (callCoeffC dt (T - t₁)) ^ 2)) -
      K * Real.exp (σ ^ 2 / 2 * dt) *
        cdf (gaussianReal 0 1)
          ((callCoeffA σ dt (T - t₁) + callCoeffBMinus μ σ K dt (T - t₁) s_bs) /
            Real.sqrt (1 + (callCoeffC dt (T - t₁)) ^ 2)) := by
  have hremT : 0 < T - t₁ := sub_pos.mpr ht₁
  have hsqrt_ne : Real.sqrt (T - t₁) ≠ 0 := (Real.sqrt_pos.mpr hremT).ne'
  let v : ℝ≥0 := ⟨dt, hdt.le⟩
  let a : ℝ := 1 / Real.sqrt (T - t₁)
  let bPlus : ℝ := callCoeffBPlus μ σ K dt (T - t₁) s_bs
  let bMinus : ℝ := callCoeffBMinus μ σ K dt (T - t₁) s_bs
  let c₀ : ℝ := s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt)
  change ∫ z, Real.exp (σ * z) *
      bsCallZeroRate σ K T t₁ (s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z))
    ∂gaussianReal 0 v = _
  have hsplit : (fun z : ℝ ↦ Real.exp (σ * z) *
        bsCallZeroRate σ K T t₁ (s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z))) =
      fun z : ℝ ↦
        c₀ * (Real.exp ((2 * σ) * z) * cdf (gaussianReal 0 1) (a * z + bPlus)) -
          K * (Real.exp (σ * z) * cdf (gaussianReal 0 1) (a * z + bMinus)) := by
    ext z
    simp only [bsCallZeroRate_eq,
      dPlus_bsStep_eq hs_bs hK hσ hremT z, dMinus_bsStep_eq hs_bs hK hσ hremT z, a, bPlus, bMinus,
      c₀]
    have hexp2 : Real.exp (σ * z) * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z) =
        Real.exp ((μ - σ ^ 2 / 2) * dt) * Real.exp ((2 * σ) * z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (σ * z) *
          (s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z) *
              cdf (gaussianReal 0 1)
                (1 / Real.sqrt (T - t₁) * z + callCoeffBPlus μ σ K dt (T - t₁) s_bs) -
            K * cdf (gaussianReal 0 1)
              (1 / Real.sqrt (T - t₁) * z + callCoeffBMinus μ σ K dt (T - t₁) s_bs))
        = s_bs * (Real.exp (σ * z) * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z)) *
            cdf (gaussianReal 0 1)
              (1 / Real.sqrt (T - t₁) * z + callCoeffBPlus μ σ K dt (T - t₁) s_bs) -
          K * (Real.exp (σ * z) *
            cdf (gaussianReal 0 1)
              (1 / Real.sqrt (T - t₁) * z + callCoeffBMinus μ σ K dt (T - t₁) s_bs)) := by ring
      _ = s_bs * Real.exp ((μ - σ ^ 2 / 2) * dt) *
            (Real.exp ((2 * σ) * z) *
              cdf (gaussianReal 0 1)
                (1 / Real.sqrt (T - t₁) * z + callCoeffBPlus μ σ K dt (T - t₁) s_bs)) -
          K * (Real.exp (σ * z) *
            cdf (gaussianReal 0 1)
              (1 / Real.sqrt (T - t₁) * z + callCoeffBMinus μ σ K dt (T - t₁) s_bs)) := by
          rw [hexp2]
          ring
  have hint1 := (integrable_exp_mul_cdf_gaussianReal 0 (2 * σ) a bPlus v).const_mul c₀
  have hint2 := (integrable_exp_mul_cdf_gaussianReal 0 σ a bMinus v).const_mul K
  rw [hsplit, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_exp_mul_cdf_gaussianReal 0 (2 * σ) a bPlus v,
    integral_exp_mul_cdf_gaussianReal 0 σ a bMinus v]
  have hv_coe : (v : ℝ) = dt := rfl
  rw [hv_coe]
  have hden : 1 + a ^ 2 * dt = 1 + (callCoeffC dt (T - t₁)) ^ 2 :=
    one_add_sq_inv_sqrt_mul_eq hdt hremT
  have hnumPlus : a * (0 + 2 * σ * dt) + bPlus =
      2 * callCoeffA σ dt (T - t₁) + callCoeffBPlus μ σ K dt (T - t₁) s_bs := by
    dsimp only [a, bPlus]
    rw [callCoeffA_def]
    field_simp [hsqrt_ne]
    ring
  have hnumMinus : a * (0 + σ * dt) + bMinus =
      callCoeffA σ dt (T - t₁) + callCoeffBMinus μ σ K dt (T - t₁) s_bs := by
    dsimp only [a, bMinus]
    rw [callCoeffA_def]
    field_simp [hsqrt_ne]
    ring
  have hexpPlus : c₀ * Real.exp (2 * σ * 0 + (2 * σ) ^ 2 * dt / 2) =
      s_bs * Real.exp ((μ + 3 / 2 * σ ^ 2) * dt) := by
    dsimp only [c₀]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hexpMinus : K * Real.exp (σ * 0 + σ ^ 2 * dt / 2) =
      K * Real.exp (σ ^ 2 / 2 * dt) := by
    congr 2
    ring
  rw [hden, hnumPlus, hnumMinus, ← mul_assoc, hexpPlus, ← mul_assoc, hexpMinus]

end GaussianExpectation

/-! ### 4. Corollary 5.1 (`cor: EU_Call`, `eq: ell_Call`, `eq: LS_Call`) -/

section EuropeanCallCLH

/-- **Corollary 5.1 (`cor: EU_Call`, Equation `eq: ell_Call`)**: for a European call option with
strike `K > 0`, volatility `σ > 0`, initial spot `S₀ > 0`, and trading step `t_i < t_{i+1} < T`,
the theoretical CLH threshold `ℓ^{Call}_{t_i}(ω) = \widehat{S.V^{Call}}_{t_{i+1}}(t_i)(ω)` equals
`callTheoreticalEllFormula` evaluated at `S_{t_i}(ω)` and `S^{BS}_{t_i}(ω)`. -/
theorem cor_EU_Call_ell {n : ℕ} {Ω : Type*} {S₀ μ σ K T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    (lam : ℝ≥0) (F : Measure ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℝ)
    (grid : TradingGrid n) (i : Fin n)
    (hstep : grid.times i.castSucc < grid.times i.succ)
    (hT : (grid.times i.succ : ℝ) < T) (ω : Ω) :
    clhTheoreticalEll S₀ μ σ lam F W N ξ (bsCallZeroRate σ K T) grid i ω =
      callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
        ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
        (T - (grid.times i.succ : ℝ))
        (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
        (bsPrice S₀ μ σ W (grid.times i.castSucc) ω) := by
  let t₀ : ℝ≥0 := grid.times i.castSucc
  let t₁ : ℝ≥0 := grid.times i.succ
  let dt : ℝ := (t₁ : ℝ) - (t₀ : ℝ)
  have hdt : 0 < dt := sub_pos.mpr (NNReal.coe_lt_coe.mpr hstep)
  have hv : t₁ - t₀ = ⟨dt, hdt.le⟩ := Subtype.ext (NNReal.coe_sub hstep.le)
  have hs_bs : 0 < bsPrice S₀ μ σ W t₀ ω := by
    rw [bsPrice_apply]
    positivity
  rw [clhTheoreticalEll_def, condSpotMulBSValue_def]
  change jdPrice S₀ μ σ W N ξ t₀ ω *
      Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * dt) *
      ∫ z, Real.exp (σ * z) *
        bsCallZeroRate σ K T (t₁ : ℝ)
          (bsPrice S₀ μ σ W t₀ ω * Real.exp ((μ - σ ^ 2 / 2) * dt + σ * z))
      ∂gaussianReal 0 (t₁ - t₀) = _
  rw [hv, bsCall_gaussian_expectation μ σ K T (t₁ : ℝ) (bsPrice S₀ μ σ W t₀ ω)
    hs_bs hK hσ hdt hT, callTheoreticalEllFormula_def]
  set Phi1 : ℝ := cdf (gaussianReal 0 1)
    ((2 * callCoeffA σ dt (T - (t₁ : ℝ)) +
        callCoeffBPlus μ σ K dt (T - (t₁ : ℝ)) (bsPrice S₀ μ σ W t₀ ω)) /
      Real.sqrt (1 + (callCoeffC dt (T - (t₁ : ℝ))) ^ 2))
  set Phi2 : ℝ := cdf (gaussianReal 0 1)
    ((callCoeffA σ dt (T - (t₁ : ℝ)) +
        callCoeffBMinus μ σ K dt (T - (t₁ : ℝ)) (bsPrice S₀ μ σ W t₀ ω)) /
      Real.sqrt (1 + (callCoeffC dt (T - (t₁ : ℝ))) ^ 2))
  have hexp1 : Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * dt) *
      Real.exp ((μ + 3 / 2 * σ ^ 2) * dt) =
      Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * dt) * Real.exp ((μ + σ ^ 2) * dt) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * dt) *
      Real.exp (σ ^ 2 / 2 * dt) =
      Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * dt) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc jdPrice S₀ μ σ W N ξ t₀ ω *
        Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * dt) *
        (bsPrice S₀ μ σ W t₀ ω * Real.exp ((μ + 3 / 2 * σ ^ 2) * dt) * Phi1 -
          K * Real.exp (σ ^ 2 / 2 * dt) * Phi2)
      = jdPrice S₀ μ σ W N ξ t₀ ω *
          (bsPrice S₀ μ σ W t₀ ω *
            (Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * dt) *
              Real.exp ((μ + 3 / 2 * σ ^ 2) * dt)) * Phi1 -
            K * (Real.exp ((μ + (lam : ℝ) * jumpMoment F 1 - σ ^ 2 / 2) * dt) *
              Real.exp (σ ^ 2 / 2 * dt)) * Phi2) := by ring
    _ = jdPrice S₀ μ σ W N ξ t₀ ω *
          (bsPrice S₀ μ σ W t₀ ω *
            (Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * dt) * Real.exp ((μ + σ ^ 2) * dt)) *
              Phi1 -
            K * Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * dt) * Phi2) := by
          rw [hexp1, hexp2]
    _ = jdPrice S₀ μ σ W N ξ t₀ ω * Real.exp ((μ + (lam : ℝ) * jumpMoment F 1) * dt) *
          (bsPrice S₀ μ σ W t₀ ω * Real.exp ((μ + σ ^ 2) * dt) * Phi1 - K * Phi2) := by ring

/-- **Corollary 5.1 (`cor: EU_Call`, no-trade branch)**: at a trading step `i` with
`t_i < t_{i+1} < T`, if `ℓ^N_{t_i}(ω) ≤ ℓ^{Call}_{t_i}(ω)`, any CLH-optimal strategy satisfies
`^*π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω)`. -/
theorem cor_EU_Call_no_trade {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ K T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    {lam : ℝ≥0} {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} {i : Fin n}
    (hstep : grid.times i.castSucc < grid.times i.succ)
    (hT : (grid.times i.succ : ℝ) < T) {ω : Ω}
    (hopt : clhTestU S₀ μ σ κ V₀ lam F W N ξ (bsCallZeroRate σ K T) grid πN i ω ≤ 0 →
      strategyAt πN i.succ ω = πN.holdings i ω)
    (hle : clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω ≤
      callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
        ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
        (T - (grid.times i.succ : ℝ))
        (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
        (bsPrice S₀ μ σ W (grid.times i.castSucc) ω)) :
    strategyAt πN i.succ ω = πN.holdings i ω := by
  refine clh_no_trade_of_ell_le hopt ?_
  rwa [cor_EU_Call_ell hS₀ hK hσ lam F W N ξ grid i hstep hT ω]

/-- **Corollary 5.1 (`cor: EU_Call`, Equation `eq: LS_Call`)**: at a trading step `i` with
`t_i < t_{i+1} < T`, if `ℓ^N_{t_i}(ω) > ℓ^{Call}_{t_i}(ω)`, any CLH-optimal strategy satisfies
`^*π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω) ± (ℓ^N_{t_i}(ω) - ℓ^{Call}_{t_i}(ω))`
`/ (κ \widehat{S^2}_{t_{i+1}}(t_i)(ω))`. -/
theorem cor_EU_Call_trade {n : ℕ} {Ω : Type*} {S₀ μ σ κ V₀ K T : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ)
    {lam : ℝ≥0} {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    {grid : TradingGrid n} {πN : DiscreteStrategy n Ω} {i : Fin n}
    (hstep : grid.times i.castSucc < grid.times i.succ)
    (hT : (grid.times i.succ : ℝ) < T) {ω : Ω}
    (hopt : 0 < clhTestU S₀ μ σ κ V₀ lam F W N ξ (bsCallZeroRate σ K T) grid πN i ω →
      strategyAt πN i.succ ω =
        πN.holdings i ω +
          clhTestU S₀ μ σ κ V₀ lam F W N ξ (bsCallZeroRate σ K T) grid πN i ω /
            (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
              (grid.times i.castSucc) (grid.times i.succ) ω) ∨
      strategyAt πN i.succ ω =
        πN.holdings i ω -
          clhTestU S₀ μ σ κ V₀ lam F W N ξ (bsCallZeroRate σ K T) grid πN i ω /
            (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
              (grid.times i.castSucc) (grid.times i.succ) ω))
    (hgt : callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
        ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
        (T - (grid.times i.succ : ℝ))
        (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
        (bsPrice S₀ μ σ W (grid.times i.castSucc) ω) <
      clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω) :
    strategyAt πN i.succ ω =
      πN.holdings i ω +
        (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
          callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
            ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
            (T - (grid.times i.succ : ℝ))
            (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
            (bsPrice S₀ μ σ W (grid.times i.castSucc) ω)) /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) ∨
    strategyAt πN i.succ ω =
      πN.holdings i ω -
        (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
          callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
            ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
            (T - (grid.times i.succ : ℝ))
            (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
            (bsPrice S₀ μ σ W (grid.times i.castSucc) ω)) /
          (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
            (grid.times i.castSucc) (grid.times i.succ) ω) := by
  have h := clh_trade_of_ell_gt hopt ?_
  · rwa [cor_EU_Call_ell hS₀ hK hσ lam F W N ξ grid i hstep hT ω] at h
  · rwa [cor_EU_Call_ell hS₀ hK hσ lam F W N ξ grid i hstep hT ω]

/-- **Corollary 5.1 (`cor: EU_Call`, full strategy characterization)**: for a predictable
discrete strategy `π^N` hedging a European call option of strike `K > 0` and maturity
`T > grid.maturity` (`S₀ > 0`, `σ > 0`, `κ > 0`), if `π^N` is a CLH strategy for
`g = bsCallZeroRate σ K T`, then at every trading step `i : Fin n`, almost surely:
* if `ℓ^N_{t_i}(ω) ≤ ℓ^{Call}_{t_i}(ω)`, then `^*π^N_{t_{i+1}}(ω) = π^N_{t_i}(ω)`;
* if `ℓ^N_{t_i}(ω) > ℓ^{Call}_{t_i}(ω)`, then `^*π^N_{t_{i+1}}(ω)` equals either the long or
  short update in `eq: LS_Call`. -/
theorem cor_EU_Call_strategy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ≥0}
    {F : Measure ℝ} {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℝ}
    (hJD : IsJumpDiffusion P lam F W N ξ)
    {S₀ μ σ κ V₀ K T : ℝ} (hS₀ : 0 < S₀) (hκ : 0 < κ) (hK : 0 < K) (hσ : 0 < σ)
    {n : ℕ} (grid : TradingGrid n) (hT : (grid.maturity : ℝ) < T)
    (πN : DiscreteStrategy n Ω)
    (hpred : IsPredictableDiscreteStrategy
      (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
        hJD.measurable_xi) grid πN)
    (hmom1 : Integrable (fun x : ℝ ↦ x) F) (hmom2 : Integrable (fun x : ℝ ↦ x ^ 2) F)
    (hIntBase : ∀ i : Fin n, Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        πN.holdings i ω * jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω) *
        jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) P)
    (hIntCrossBS : ∀ i : Fin n, Integrable (fun ω ↦
      jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
        bsCallZeroRate σ K T (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω)) P)
    (hIntHoldSq : ∀ i : Fin n, Integrable (fun ω ↦
      πN.holdings i ω * (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntResSq : ∀ i : Fin n, Integrable (fun ω ↦
      (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
        bsCallZeroRate σ K T (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
        πN.holdings i ω *
          (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
            jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)) ^ 2) P)
    (hIntStepSq : ∀ i : Fin n, Integrable (fun ω ↦
      (strategyAt πN i.succ ω - πN.holdings i ω) ^ 2 *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω) ^ 2) P)
    (hIntStepCross : ∀ i : Fin n, Integrable (fun ω ↦
      |strategyAt πN i.succ ω - πN.holdings i ω| *
        (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω *
          (portfolioValue (jdPrice S₀ μ σ W N ξ) κ V₀ grid πN i.castSucc ω -
            bsCallZeroRate σ K T (grid.times i.succ) (bsPrice S₀ μ σ W (grid.times i.succ) ω) +
            πN.holdings i ω *
              (jdPrice S₀ μ σ W N ξ (grid.times i.succ) ω -
                jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)))) P)
    (hclh : IsCLHStrategy P
      (jumpDiffusionFiltration W N ξ hJD.measurable_W hJD.isPoisson.measurable
        hJD.measurable_xi)
      (jdPrice S₀ μ σ W N ξ) W S₀ μ σ κ V₀ (bsCallZeroRate σ K T) grid πN) :
    ∀ i : Fin n, ∀ᵐ ω ∂P,
      (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω ≤
          callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
            ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
            (T - (grid.times i.succ : ℝ))
            (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
            (bsPrice S₀ μ σ W (grid.times i.castSucc) ω) →
        strategyAt πN i.succ ω = πN.holdings i ω) ∧
      (callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
          ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
          (T - (grid.times i.succ : ℝ))
          (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
          (bsPrice S₀ μ σ W (grid.times i.castSucc) ω) <
        clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω →
        strategyAt πN i.succ ω =
          πN.holdings i ω +
            (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
              callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
                ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
                (T - (grid.times i.succ : ℝ))
                (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
                (bsPrice S₀ μ σ W (grid.times i.castSucc) ω)) /
              (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                (grid.times i.castSucc) (grid.times i.succ) ω) ∨
        strategyAt πN i.succ ω =
          πN.holdings i ω -
            (clhEmpiricalEll S₀ μ σ κ V₀ lam F W N ξ grid πN i ω -
              callTheoreticalEllFormula μ σ lam (jumpMoment F 1) K
                ((grid.times i.succ : ℝ) - (grid.times i.castSucc : ℝ))
                (T - (grid.times i.succ : ℝ))
                (jdPrice S₀ μ σ W N ξ (grid.times i.castSucc) ω)
                (bsPrice S₀ μ σ W (grid.times i.castSucc) ω)) /
              (κ * condSecondMomentSpot S₀ μ σ lam F W N ξ
                (grid.times i.castSucc) (grid.times i.succ) ω)) := by
  have hchar := (thm_CLH hJD hS₀ hκ grid πN hpred
    (fun i ↦ measurable_bsCallZeroRate σ K T (grid.times i.succ))
    hmom1 hmom2 hIntBase hIntCrossBS hIntHoldSq hIntResSq hIntStepSq hIntStepCross).mp hclh
  intro i
  have hstep : grid.times i.castSucc < grid.times i.succ := grid.times_lt_succ i
  have hTi : (grid.times i.succ : ℝ) < T := by
    have hle : (grid.times i.succ : ℝ) ≤ (grid.maturity : ℝ) := by
      rw [TradingGrid.maturity_def]
      exact NNReal.coe_le_coe.mpr (grid.strictMono.monotone (Fin.le_last i.succ))
    exact hle.trans_lt hT
  filter_upwards [hchar i] with ω ⟨h_le, h_gt⟩
  exact ⟨cor_EU_Call_no_trade hS₀ hK hσ hstep hTi h_le, cor_EU_Call_trade hS₀ hK hσ hstep hTi h_gt⟩

end EuropeanCallCLH

end Papers.arxiv_2408_10785

end
