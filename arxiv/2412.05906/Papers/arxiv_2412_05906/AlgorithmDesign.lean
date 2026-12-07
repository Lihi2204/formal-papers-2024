module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v2),
   https://arxiv.org/abs/2412.05906v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_05906.Defs
public import Papers.arxiv_2412_05906.MeanVarianceALM
public import Papers.arxiv_2412_05906.OptimalLQ
public import Papers.arxiv_2412_05906.PolicyConvergence
public import Papers.arxiv_2412_05906.PolicyEvaluation

/-!
# Actor--Critic Parameterization, Bellman TD Identity, and Algorithm Design

This module formalizes the actor--critic parameterization, the rearranged Bellman zero-expectation
identity, the parameterized Bellman temporal-difference loss, the stochastic
gradient descent update, and the Lagrange multiplier stochastic approximation rule of Section 4.2
(`Algorithm Design`) and Section 5 (`Numerical Result`) in
`LQMVL20250202.tex` (`arXiv:2412.05906v2`):

1. **Actor--critic parameterization**: both the
   paper's printed parameterization (`paperParamValueMatrix`, `paperParamValueFunction`,
   `paperParamPolicy`) and the sign/exponent-repaired parameterization (`repairedParamValueMatrix`,
   `repairedParamValueFunction`, `repairedParamPolicy`), together with exact realization of
   Proposition `\ref{prop:Q}` (`repairedParam_realizes_prop_Q`) and a counterexample showing
   sign/exponent mismatches in the printed equations (`paperParam_sign_counterexample`).
2. **Rearranged Bellman identity and model-wired Bellman TD error**:
   `mvBellmanTDError`, proving that the conditional expectation of
   `J^\pi(t + 1, x_{t+1}, l_{t+1}) - J^\pi(t, x_t, l_t) + \lambda \int \pi_t(u) \ln \pi_t(u) du`
   vanishes for any square-integrable policy with finite differential entropy and quadratic
   continuation value (`mvBellmanTDError_condExp_eq_zero`), specialized to exploratory Gaussian
   schedules (`mvBellmanTDError_initialKLNPolicy_eq_zero`) and to the optimal parameterized
   actor--critic pair (`mvBellmanTDError_optimal_eq_zero`).
3. **Parameterized Bellman TD loss, SGD update, and Lagrange multiplier update**:
   `paramBellmanTDError`, `paramBellmanTDError_eq_mvBellmanTDError`, `paramBellmanSampleLoss`,
   `paramBellmanExpectedLoss`, `sgdParamUpdate`, `lagrangeMultiplierStep`, and
   `lagrangeMultiplierStep_fixed_point` (with closed-form gradients proved in
   `Papers.arxiv_2412_05906.BellmanGradients`).

## Main declarations

* `Papers.arxiv_2412_05906.paperParamValueMatrix`,
  `Papers.arxiv_2412_05906.paperParamValueFunction`,
  `Papers.arxiv_2412_05906.paperParamPolicy`,
  `Papers.arxiv_2412_05906.repairedParamValueMatrix`,
  `Papers.arxiv_2412_05906.repairedParamValueFunction`,
  `Papers.arxiv_2412_05906.repairedParamPolicy`: printed and repaired actor--critic value and
  policy parameterizations.
* `Papers.arxiv_2412_05906.repairedParam_realizes_prop_Q`,
  `Papers.arxiv_2412_05906.paperParam_sign_counterexample`: exact realization of Proposition
  `\ref{prop:Q}` by `repairedParam*` and sign/exponent counterexample for `paperParam*`.
* `Papers.arxiv_2412_05906.mvBellmanTDError`,
  `Papers.arxiv_2412_05906.mvBellmanTDError_condExp_eq_zero`,
  `Papers.arxiv_2412_05906.mvBellmanTDError_initialKLNPolicy_eq_zero`,
  `Papers.arxiv_2412_05906.mvBellmanTDError_optimal_eq_zero`: model-wired Bellman TD error and
  vanishing conditional expectation identities.
* `Papers.arxiv_2412_05906.paramBellmanTDError`,
  `Papers.arxiv_2412_05906.paramBellmanTDError_eq_mvBellmanTDError`,
  `Papers.arxiv_2412_05906.paramBellmanSampleLoss`,
  `Papers.arxiv_2412_05906.paramBellmanExpectedLoss`,
  `Papers.arxiv_2412_05906.sgdParamUpdate`,
  `Papers.arxiv_2412_05906.lagrangeMultiplierStep`,
  `Papers.arxiv_2412_05906.lagrangeMultiplierStep_fixed_point`: parameterized Bellman TD loss,
  SGD update, and Lagrange multiplier update.

## Source correspondence

* Section 4.2 of `LQMVL20250202.tex`
  (`arXiv:2412.05906v2`).

## Formalization Notes

* In Section 4.2 of `arXiv:2412.05906v2`: (i) `\label{eq:j_theta}` writes `+\sum` instead of
  `-\sum` in `P_{t,22}`; (ii) `\label{eq:pi_theta}` writes `+\sqrt{(A^2 - \theta_1)\theta_4} x_t`
  (wrong sign when `A B > 0`), `-(\theta_1/\theta_2)^{T-t-1}` instead of
  `+(\theta_2/\theta_1)^{T-t-1}`, and variance exponent `1 - t - T` instead of
  `1 + t - T = -(T - t - 1)`. See `paperParam_sign_counterexample` (and
  `Papers.arxiv_2412_05906.BellmanGradients` for gradient errata).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_05906

/-! ### 1. Actor--Critic Parameterization -/

/-- Printed parameterized value matrix `P_t^\theta` with `+` before the geometric-power sum in
entry `(1, 1)`. -/
def paperParamValueMatrix (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p00 := θ1 ^ (T - t)
  let p01 := -(θ2 ^ (T - t))
  let p11 :=
    (∑ j ∈ Finset.Ico t T, (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t)) +
      θ5 ^ (T - t)
  mat2 p00 p01 p01 p11

/-- Repaired parameterized value matrix `P_t^\theta` with `-` before the geometric-power sum in
entry `(1, 1)`. -/
def repairedParamValueMatrix (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p00 := θ1 ^ (T - t)
  let p01 := -(θ2 ^ (T - t))
  let p11 :=
    -(∑ j ∈ Finset.Ico t T, (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t)) +
      θ5 ^ (T - t)
  mat2 p00 p01 p01 p11

@[simp] theorem repairedParamValueMatrix_00 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5 0 0 = θ1 ^ (T - t) := rfl

@[simp] theorem repairedParamValueMatrix_01 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5 0 1 = -(θ2 ^ (T - t)) := rfl

@[simp] theorem repairedParamValueMatrix_10 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5 1 0 = -(θ2 ^ (T - t)) := rfl

@[simp] theorem repairedParamValueMatrix_11 (T t : ℕ) (θ1 θ2 θ3 θ4 θ5 : ℝ) :
    repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5 1 1 =
      -(∑ j ∈ Finset.Ico t T, (θ2 ^ 2 / θ1) ^ (T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t)) +
        θ5 ^ (T - t) := rfl

/-- Logarithmic constant offset in the parameterized value function `J^\theta(t, x_t, l_t)`. -/
def paramValueConst (T t : ℕ) (lam θ1 θ4 : ℝ) : ℝ :=
  -(lam / 2) * Real.log θ4 * (T - t) +
    (lam / 4) * Real.log θ1 * (T - t - 1) * (T - t) +
    (lam / 2) * Real.log (1 / (Real.pi * lam)) * (T - t)

theorem paramValueConst_def (T t : ℕ) (lam θ1 θ4 : ℝ) :
    paramValueConst T t lam θ1 θ4 =
      -(lam / 2) * Real.log θ4 * (T - t) +
        (lam / 4) * Real.log θ1 * (T - t - 1) * (T - t) +
        (lam / 2) * Real.log (1 / (Real.pi * lam)) * (T - t) := rfl

/-- Printed parameterized value function `J^\theta(t, x_t, l_t)`. -/
def paperParamValueFunction (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 x l : ℝ) : ℝ :=
  ⟪stateVec x l, (paperParamValueMatrix T t θ1 θ2 θ3 θ4 θ5).toEuclideanLin (stateVec x l)⟫ +
    paramValueConst T t lam θ1 θ4

/-- Repaired parameterized value function `J^\theta(t, x_t, l_t)`. -/
def repairedParamValueFunction (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 x l : ℝ) : ℝ :=
  ⟪stateVec x l, (repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5).toEuclideanLin (stateVec x l)⟫ +
    paramValueConst T t lam θ1 θ4

theorem repairedParamValueFunction_def (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 x l : ℝ) :
    repairedParamValueFunction T t lam θ1 θ2 θ3 θ4 θ5 x l =
      ⟪stateVec x l,
          (repairedParamValueMatrix T t θ1 θ2 θ3 θ4 θ5).toEuclideanLin (stateVec x l)⟫ +
        paramValueConst T t lam θ1 θ4 := rfl

/-- Printed parameterized Gaussian policy `\pi_t^\theta`. -/
def paperParamPolicy (A : ℝ) (T t : ℕ) (lam θ1 θ2 θ3 θ4 x y : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal
    (Real.sqrt ((A ^ 2 - θ1) * θ4) * x - (θ1 / θ2) ^ (T - t - 1) * θ3 * θ4 * y)
    ((lam / 2) * θ4 * θ1 ^ (1 - (t : ℤ) - T)).toNNReal

/-- Repaired parameterized Gaussian policy `\pi_t^\theta`, carrying `-sgn(AB)` on the `x` feedback
term, `(θ_2 / θ_1)^{T - t - 1}` on `y`, and variance exponent `1 + t - T = -(T - t - 1)` rather
than `1 - t - T`. -/
def repairedParamPolicy (A B : ℝ) (T t : ℕ) (lam θ1 θ2 θ3 θ4 x y : ℝ) : Measure ℝ :=
  let sgnAB : ℝ := if 0 ≤ A * B then 1 else -1
  ProbabilityTheory.gaussianReal
    (-(sgnAB * Real.sqrt ((A ^ 2 - θ1) * θ4)) * x + (θ2 / θ1) ^ (T - t - 1) * θ3 * θ4 * y)
    ((lam / 2) * θ4 * θ1 ^ (1 + (t : ℤ) - T)).toNNReal

theorem repairedParamPolicy_def (A B : ℝ) (T t : ℕ) (lam θ1 θ2 θ3 θ4 x y : ℝ) :
    repairedParamPolicy A B T t lam θ1 θ2 θ3 θ4 x y =
      let sgnAB : ℝ := if 0 ≤ A * B then 1 else -1
      ProbabilityTheory.gaussianReal
        (-(sgnAB * Real.sqrt ((A ^ 2 - θ1) * θ4)) * x + (θ2 / θ1) ^ (T - t - 1) * θ3 * θ4 * y)
        ((lam / 2) * θ4 * θ1 ^ (1 + (t : ℤ) - T)).toNNReal := rfl

/-- **Exact realization of the optimal MV-ALM value and policy by `repairedParamValueFunction` and
`repairedParamPolicy`**: setting
`θ_1* = A² D² / (B² + D²)`, `θ_2* = A (\bar A D² - \rho B \bar C D) / (B² + D²)`,
`θ_3* = \bar A B + \rho \bar C D`, `θ_4* = 1 / (B² + D²)`, `θ_5* = \bar A² + \bar C²`
recovers `optimalValueFunction` for all `t ≤ T` and `mvOptimalPolicy` for all `t < T`. -/
theorem repairedParam_realizes_prop_Q (p : MVALMParameters) :
    let s := p.B ^ 2 + p.D ^ 2
    let θ1 := p.A ^ 2 * p.D ^ 2 / s
    let θ2 := p.A * (p.aBar * p.D ^ 2 - p.rho * p.B * p.cBar * p.D) / s
    let θ3 := p.aBar * p.B + p.rho * p.cBar * p.D
    let θ4 := s⁻¹
    let θ5 := p.aBar ^ 2 + p.cBar ^ 2
    (∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      (noise : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho)
      {t : ℕ}, t ≤ p.T → ∀ (x l : ℝ),
      repairedParamValueFunction p.T t p.lam θ1 θ2 θ3 θ4 θ5 x l =
        optimalValueFunction (toLQControlParameters p) noise t x l) ∧
    (∀ {t : ℕ}, t < p.T → ∀ (x l : ℝ),
      repairedParamPolicy p.A p.B p.T t p.lam θ1 θ2 θ3 θ4 x l = mvOptimalPolicy p t x l) := by
  intro s θ1 θ2 θ3 θ4 θ5
  have hbd_ne : s ≠ 0 := p.bd_ne_zero
  have hA_ne : p.A ≠ 0 := p.A_ne_zero
  have hD_ne : p.D ≠ 0 := p.D_ne_zero
  obtain ⟨hmat, _⟩ := prop_Q p
  refine ⟨?_, ?_⟩
  · intro Ω _ _ noise t ht x l
    obtain ⟨h00, h01, _, h10, h11, hval⟩ := hmat t ht
    rw [hval noise x l, repairedParamValueFunction_def, paramValueConst_def]
    have hP_eq : repairedParamValueMatrix p.T t θ1 θ2 θ3 θ4 θ5 =
        repairedRiccatiMatrix (toLQControlParameters p) t := by
      have hr2_eq : (p.A * p.aBar * p.D ^ 2 - p.rho * p.A * p.B * p.cBar * p.D) / s = θ2 := by
        dsimp only [θ2, s]; ring
      have hterm_eq : ∀ j : ℕ,
          (θ2 ^ 2 / θ1) ^ (p.T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - t) =
            ((p.aBar * p.D - p.rho * p.B * p.cBar) ^ 2 / s) ^ (p.T - j - 1) *
              ((p.aBar * p.B + p.rho * p.cBar * p.D) ^ 2 / s) *
              (p.aBar ^ 2 + p.cBar ^ 2) ^ (j - t) := fun j ↦ by
        have hq : θ2 ^ 2 / θ1 = (p.aBar * p.D - p.rho * p.B * p.cBar) ^ 2 / s := by
          dsimp only [θ1, θ2, s]; field_simp
        rw [hq]; dsimp only [θ3, θ4, θ5, s]; ring
      refine Matrix.ext fun i j ↦ ?_
      revert i j
      simp only [Fin.forall_fin_two]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [repairedParamValueMatrix_00, h00]
      · rw [repairedParamValueMatrix_01, h01, hr2_eq]
      · rw [repairedParamValueMatrix_10, h10, h01, hr2_eq]
      · rw [repairedParamValueMatrix_11, h11]
        simp_rw [hterm_eq]; rfl
    have hlog4 : Real.log θ4 = -Real.log (p.B ^ 2 + p.D ^ 2) := by
      dsimp only [θ4, s]; exact Real.log_inv _
    rw [hP_eq, hlog4]
    dsimp only [θ1, s]
    ring
  · intro t ht x l
    obtain ⟨h00, h01, _, h10, _, _⟩ := hmat (t + 1) ht
    have hexp : p.T - (t + 1) = p.T - t - 1 := by omega
    have hr2_eq : (p.A * p.aBar * p.D ^ 2 - p.rho * p.A * p.B * p.cBar * p.D) / s = θ2 := by
      dsimp only [θ2, s]; ring
    have hsqrt : (if 0 ≤ p.A * p.B then (1 : ℝ) else -1) * Real.sqrt ((p.A ^ 2 - θ1) * θ4) =
        p.A * p.B / s := by
      have hsq_id : (p.A ^ 2 - θ1) * θ4 = (p.A * p.B / s) ^ 2 := by
        dsimp only [θ1, θ4, s]; field_simp; ring
      rw [hsq_id, Real.sqrt_sq_eq_abs]
      split_ifs with hAB
      · rw [one_mul, abs_of_nonneg (div_nonneg hAB p.bd_pos.le)]
      · push Not at hAB
        rw [abs_of_neg (div_neg_of_neg_of_pos hAB p.bd_pos)]; ring
    have hpow_zpow : (p.lam / 2) * θ4 * θ1 ^ (1 + (t : ℤ) - p.T) =
        p.lam / (2 * (p.B ^ 2 + p.D ^ 2) *
          (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) ^ (p.T - t - 1)) := by
      have hexpz : (1 + (t : ℤ) - p.T) = -(((p.T - t - 1 : ℕ) : ℤ)) := by
        rw [Nat.sub_sub, Int.ofNat_sub ht]; push_cast; ring
      rw [hexpz, zpow_neg, zpow_natCast]
      dsimp only [θ1, θ4, s]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hmean_eq :
        -((if 0 ≤ p.A * p.B then (1 : ℝ) else -1) * Real.sqrt ((p.A ^ 2 - θ1) * θ4)) * x +
            (θ2 / θ1) ^ (p.T - t - 1) * θ3 * θ4 * l =
          -((p.B ^ 2 + p.D ^ 2)⁻¹ * (p.A * p.B)) * x +
            -((p.aBar * p.B + p.rho * p.cBar * p.D) / (p.B ^ 2 + p.D ^ 2) *
              (-((p.A * p.aBar * p.D ^ 2 - p.rho * p.A * p.B * p.cBar * p.D) /
                  (p.B ^ 2 + p.D ^ 2)) ^ (p.T - t - 1) /
                (p.A ^ 2 * p.D ^ 2 / (p.B ^ 2 + p.D ^ 2)) ^ (p.T - t - 1))) * l := by
      rw [hsqrt]
      change -(p.A * p.B / s) * x + (θ2 / θ1) ^ (p.T - t - 1) * θ3 * θ4 * l =
        -(s⁻¹ * (p.A * p.B)) * x +
          -(θ3 / s * (-(((p.A * p.aBar * p.D ^ 2 - p.rho * p.A * p.B * p.cBar * p.D) / s) ^
            (p.T - t - 1)) / θ1 ^ (p.T - t - 1))) * l
      rw [hr2_eq, neg_div, div_pow]
      dsimp only [θ4]
      ring
    rw [mvOptimalPolicy_def, mvGreedyPolicy_def, mvGreedyGainX_def, mvGreedyGainL_def,
      mvGreedyVar_def, mvOptimalMatrix_eq_repairedRiccatiMatrix p (t + 1), h10, h00, h01,
      hexp, repairedParamPolicy_def]
    dsimp only
    rw [hmean_eq, hpow_zpow]

/-- **Counterexample refuting the signs and exponents in the printed actor--critic
parameterization**: on `section5MarketMVALM` (`T = 12`), at `(x, l) = (1, 0)` and `t = 0`,
`paperParamPolicy` has strictly positive mean whereas `mvOptimalPolicy` has strictly negative mean,
`paperParamValueMatrix` differs from `repairedParamValueMatrix` at entry `(1, 1)`, and at `t = 1`
the variance of `paperParamPolicy` (with exponent `1 - t - T = -12`) differs from the variance of
`mvOptimalPolicy` (with exponent `1 + t - T = -10`). -/
theorem paperParam_sign_counterexample :
    let p := section5MarketMVALM
    let s := p.B ^ 2 + p.D ^ 2
    let θ1 := p.A ^ 2 * p.D ^ 2 / s
    let θ2 := p.A * (p.aBar * p.D ^ 2 - p.rho * p.B * p.cBar * p.D) / s
    let θ3 := p.aBar * p.B + p.rho * p.cBar * p.D
    let θ4 := s⁻¹
    let θ5 := p.aBar ^ 2 + p.cBar ^ 2
    ∃ hρ : (toLQControlParameters p).rho ^ 2 ≤ 1,
      repairedParamValueFunction p.T 0 p.lam θ1 θ2 θ3 θ4 θ5 1 0 =
        optimalValueFunction (toLQControlParameters p)
          (correlatedWhiteNoiseStd (toLQControlParameters p).rho hρ) 0 1 0 ∧
      (∫ u, u ∂mvOptimalPolicy p 0 1 0) < 0 ∧
      0 < (∫ u, u ∂paperParamPolicy p.A p.T 0 p.lam θ1 θ2 θ3 θ4 1 0) ∧
      paperParamValueMatrix p.T 0 θ1 θ2 θ3 θ4 θ5 1 1 ≠
        repairedParamValueMatrix p.T 0 θ1 θ2 θ3 θ4 θ5 1 1 ∧
      ProbabilityTheory.variance id (paperParamPolicy p.A p.T 1 p.lam θ1 θ2 θ3 θ4 1 0) ≠
        ProbabilityTheory.variance id (mvOptimalPolicy p 1 1 0) := by
  intro p s θ1 θ2 θ3 θ4 θ5
  have hρ : (toLQControlParameters p).rho ^ 2 ≤ 1 := by simp [p]; norm_num
  obtain ⟨hval_eq, hpol_all⟩ := repairedParam_realizes_prop_Q p
  have hpol_eq0 := hpol_all (t := 0) (by simp [p]) 1 0
  have hpol_eq1 := hpol_all (t := 1) (by simp [p]) 1 0
  rw [← hpol_eq0, ← hpol_eq1, repairedParamPolicy_def, integral_id_gaussianReal]
  rw [paperParamPolicy, integral_id_gaussianReal]
  have hpos_prod : 0 < (p.A ^ 2 - θ1) * θ4 := by
    have hid : (p.A ^ 2 - θ1) * θ4 = (p.A * p.B / s) ^ 2 := by
      dsimp only [θ1, θ4, s]; field_simp [p.bd_ne_zero]; ring
    rw [hid]
    dsimp only [p, s]; simp; norm_num
  have hsqrt_pos : 0 < Real.sqrt ((p.A ^ 2 - θ1) * θ4) := Real.sqrt_pos.mpr hpos_prod
  have hAB_nonneg : 0 ≤ p.A * p.B := by dsimp only [p]; simp; norm_num
  refine ⟨hρ, hval_eq (correlatedWhiteNoiseStd _ hρ) (Nat.zero_le _) 1 0, ?_, ?_, ?_, ?_⟩
  · simp only [hAB_nonneg, ↓reduceIte, one_mul, mul_one, mul_zero, add_zero, neg_lt_zero]
    exact hsqrt_pos
  · simpa using hsqrt_pos
  · simp only [paperParamValueMatrix, repairedParamValueMatrix_11, mat2_11, ne_eq]
    intro heq
    have hsum_zero :
        (∑ j ∈ Finset.Ico 0 p.T,
          (θ2 ^ 2 / θ1) ^ (p.T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - 0)) = 0 := by linarith
    have hterm_nonneg : ∀ j ∈ Finset.Ico 0 p.T,
        0 ≤ (θ2 ^ 2 / θ1) ^ (p.T - j - 1) * θ3 ^ 2 * θ4 * θ5 ^ (j - 0) := fun j _ ↦ by
      have h1 : 0 ≤ θ2 ^ 2 / θ1 := div_nonneg (sq_nonneg _) (div_pos p.ad_sq_pos p.bd_pos).le
      have h4 : 0 ≤ θ4 := (inv_pos.mpr p.bd_pos).le
      have h5 : 0 ≤ θ5 := by dsimp only [θ5]; positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) (sq_nonneg _)) h4)
        (pow_nonneg h5 _)
    have h0_mem : 0 ∈ Finset.Ico 0 p.T := by dsimp only [p]; simp
    have h0_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero 0 h0_mem
    dsimp only [p, s, θ1, θ2, θ3, θ4, θ5] at h0_zero
    simp only [section5MarketMVALM_T, section5MarketMVALM_A, section5MarketMVALM_B,
      section5MarketMVALM_D, section5MarketMVALM_aBar, section5MarketMVALM_cBar,
      section5MarketMVALM_rho] at h0_zero
    norm_num at h0_zero
  · rw [paperParamPolicy, repairedParamPolicy_def,
      ProbabilityTheory.variance_id_gaussianReal, ProbabilityTheory.variance_id_gaussianReal]
    dsimp only [p, s, θ1, θ4]
    simp only [section5MarketMVALM_T, section5MarketMVALM_lam, section5MarketMVALM_A,
      section5MarketMVALM_B, section5MarketMVALM_D]
    norm_num

/-! ### 2. Rearranged Bellman Equation and Model-Wired Bellman TD Error -/

/-- One-step Bellman temporal-difference error
`\delta_t = J(t + 1, x_{t+1}, l_{t+1}) - J(t, x_t, l_t) + \lambda \int \pi_t(u) \ln \pi_t(u) du`
along an MV-ALM state transition `(x, l) ↦ (A x + B u + D u wX, \bar A l + \bar C l wL)`, where
`\int \pi_t(u) \ln \pi_t(u) du = (-InformationTheory.diffEntropy (pol t x l)).toReal`. -/
def mvBellmanTDError (p : MVALMParameters) (J : ℕ → ℝ → ℝ → ℝ)
    (pol : ℕ → ℝ → ℝ → Measure ℝ) (t : ℕ) (x l u wX wL : ℝ) : ℝ :=
  J (t + 1) (p.A * x + p.B * u + p.D * u * wX) (p.aBar * l + p.cBar * l * wL) -
    J t x l + p.lam * (-InformationTheory.diffEntropy (pol t x l)).toReal

theorem mvBellmanTDError_def (p : MVALMParameters) (J : ℕ → ℝ → ℝ → ℝ)
    (pol : ℕ → ℝ → ℝ → Measure ℝ) (t : ℕ) (x l u wX wL : ℝ) :
    mvBellmanTDError p J pol t x l u wX wL =
      J (t + 1) (p.A * x + p.B * u + p.D * u * wX) (p.aBar * l + p.cBar * l * wL) -
        J t x l + p.lam * (-InformationTheory.diffEntropy (pol t x l)).toReal := rfl

private lemma integral_mvNextQuad_eq (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) (c x l u : ℝ) :
    Integrable (fun ω : Ω ↦
      ⟪stateVec (p.A * x + p.B * u + p.D * u * noise.wX ω)
          (p.aBar * l + p.cBar * l * noise.wY ω),
        M.toEuclideanLin (stateVec (p.A * x + p.B * u + p.D * u * noise.wX ω)
          (p.aBar * l + p.cBar * l * noise.wY ω))⟫ + c) volume ∧
    (∫ ω : Ω,
      (⟪stateVec (p.A * x + p.B * u + p.D * u * noise.wX ω)
          (p.aBar * l + p.cBar * l * noise.wY ω),
        M.toEuclideanLin (stateVec (p.A * x + p.B * u + p.D * u * noise.wX ω)
          (p.aBar * l + p.cBar * l * noise.wY ω))⟫ + c) ∂volume) =
      mvQuadExpectation p M x l u + c := by
  let noise' : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho :=
    { wX := noise.wX, wY := noise.wY, memLp_wX := noise.memLp_wX, memLp_wY := noise.memLp_wY,
      mean_wX := noise.mean_wX, mean_wY := noise.mean_wY,
      secondMoment_wX := noise.secondMoment_wX, secondMoment_wY := noise.secondMoment_wY,
      corr_wX_wY := noise.corr_wX_wY }
  let nx := fun ω : Ω ↦
    nextX (toLQControlParameters p) x (WithLp.toLp 2 fun _ ↦ u) (noise'.wX ω)
  let ny := fun ω : Ω ↦ nextY (toLQControlParameters p) l (noise'.wY ω)
  have hnx : ∀ ω, p.A * x + p.B * u + p.D * u * noise.wX ω = nx ω := fun ω ↦ by
    simp [nx, noise', nextX_def]
  have hny : ∀ ω, p.aBar * l + p.cBar * l * noise.wY ω = ny ω := fun ω ↦ by
    simp [ny, noise', nextY_def]
  have hint_quad : Integrable (fun ω : Ω ↦
      ⟪stateVec (nx ω) (ny ω), M.toEuclideanLin (stateVec (nx ω) (ny ω))⟫) volume := by
    have hpt2 : (fun ω : Ω ↦
        ⟪stateVec (nx ω) (ny ω), M.toEuclideanLin (stateVec (nx ω) (ny ω))⟫) =
        fun ω ↦
          ((((M 0 0 * (p.A * x + p.B * u) ^ 2 +
              (M 0 1 + M 1 0) * (p.A * x + p.B * u) * (p.aBar * l) +
              M 1 1 * (p.aBar * l) ^ 2 : ℝ) +
            (2 * M 0 0 * (p.A * x + p.B * u) * (p.D * u) +
              (M 0 1 + M 1 0) * (p.D * u) * (p.aBar * l)) * noise'.wX ω) +
            ((M 0 1 + M 1 0) * (p.A * x + p.B * u) * (p.cBar * l) +
              2 * M 1 1 * (p.aBar * l) * (p.cBar * l)) * noise'.wY ω) +
            (M 0 0 * (p.D * u) ^ 2) * (noise'.wX ω) ^ 2 +
            ((M 0 1 + M 1 0) * (p.D * u) * (p.cBar * l)) * (noise'.wX ω * noise'.wY ω)) +
            (M 1 1 * (p.cBar * l) ^ 2) * (noise'.wY ω) ^ 2 := funext fun ω ↦ by
      rw [inner_matrix_stateVec, ← hnx ω, ← hny ω]; ring
    rw [hpt2]
    exact (((((integrable_const _).add
      ((noise'.memLp_wX.integrable one_le_two).const_mul _)).add
      ((noise'.memLp_wY.integrable one_le_two).const_mul _)).add
      (noise'.memLp_wX.integrable_sq.const_mul _)).add
      ((noise'.memLp_wX.integrable_mul noise'.memLp_wY).const_mul _)).add
      (noise'.memLp_wY.integrable_sq.const_mul _)
  simp_rw [hnx, hny]
  refine ⟨hint_quad.add (integrable_const c), ?_⟩
  rw [integral_add hint_quad (integrable_const c), integral_const, probReal_univ, one_smul]
  change condQuadExpectation (toLQControlParameters p) noise' M x l
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u) + c = mvQuadExpectation p M x l u + c
  rw [condQuadExpectation_eq, mvQuadExpectation_def]
  simp only [toLQControlParameters_A, inner_toLQControlParameters_B, toLQControlParameters_C,
    inner_toLQControlParameters_D, toLQControlParameters_aBar, toLQControlParameters_cBar,
    toLQControlParameters_rho]
  rw [(hM.apply 1 0).symm]
  ring

/-- **Rearranged Bellman zero-conditional-expectation identity**: for any Markov feedback policy
`pol` whose continuation value `mvStochasticValue p noise pol (t + 1)` is quadratic-plus-constant
and whose current law `pol t x l` is square-integrable with `diffEntropy (pol t x l) ≠ ⊥`, the
conditional expectation of `mvBellmanTDError` vanishes identically. -/
theorem mvBellmanTDError_condExp_eq_zero (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (pol : ℕ → ℝ → ℝ → Measure ℝ) {t : ℕ} (ht : t < p.T)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) (c : ℝ)
    (hnext : ∀ x' l' : ℝ,
      mvStochasticValue p noise pol (t + 1) x' l' =
        ((⟪stateVec x' l', M.toEuclideanLin (stateVec x' l')⟫ + c : ℝ) : EReal))
    (x l : ℝ) [IsProbabilityMeasure (pol t x l)] (h2 : MemLp id 2 (pol t x l))
    (hEnt : InformationTheory.diffEntropy (pol t x l) ≠ ⊥) :
    (∫ u, (∫ ω : Ω,
        mvBellmanTDError p (fun s x' l' ↦ (mvStochasticValue p noise pol s x' l').toReal)
          pol t x l u (noise.wX ω) (noise.wY ω) ∂volume) ∂pol t x l) = 0 := by
  have hEntTop : InformationTheory.diffEntropy (pol t x l) ≠ ⊤ :=
    InformationTheory.diffEntropy_ne_top_of_memLp_two h2
  have hEnt_coe :
      (p.lam : EReal) * (-InformationTheory.diffEntropy (pol t x l)) =
        ((p.lam * (-InformationTheory.diffEntropy (pol t x l)).toReal : ℝ) : EReal) := by
    generalize hE : InformationTheory.diffEntropy (pol t x l) = E at hEnt hEntTop ⊢
    induction E using EReal.rec with
    | bot => exact absurd rfl hEnt
    | coe e => simp [← EReal.coe_neg, ← EReal.coe_mul]
    | top => exact absurd rfl hEntTop
  have hJt : (mvStochasticValue p noise pol t x l).toReal =
      (∫ u, mvQuadExpectation p M x l u ∂pol t x l) +
        p.lam * (-InformationTheory.diffEntropy (pol t x l)).toReal + c := by
    rw [mvStochasticValue_step_of_quad p noise pol ht hM c hnext x l h2, mvBellmanEval_def,
      hEnt_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]
  have hinner : ∀ u : ℝ,
      (∫ ω : Ω,
        mvBellmanTDError p (fun s x' l' ↦ (mvStochasticValue p noise pol s x' l').toReal)
          pol t x l u (noise.wX ω) (noise.wY ω) ∂volume) =
        mvQuadExpectation p M x l u +
          (c - (mvStochasticValue p noise pol t x l).toReal +
            p.lam * (-InformationTheory.diffEntropy (pol t x l)).toReal) := fun u ↦ by
    obtain ⟨hint, hquad_int⟩ := integral_mvNextQuad_eq p noise hM c x l u
    have hpt : (fun ω : Ω ↦
        mvBellmanTDError p (fun s x' l' ↦ (mvStochasticValue p noise pol s x' l').toReal)
          pol t x l u (noise.wX ω) (noise.wY ω)) =
        fun ω ↦
          (⟪stateVec (p.A * x + p.B * u + p.D * u * noise.wX ω)
              (p.aBar * l + p.cBar * l * noise.wY ω),
            M.toEuclideanLin (stateVec (p.A * x + p.B * u + p.D * u * noise.wX ω)
              (p.aBar * l + p.cBar * l * noise.wY ω))⟫ + c) +
          (-(mvStochasticValue p noise pol t x l).toReal +
            p.lam * (-InformationTheory.diffEntropy (pol t x l)).toReal) := funext fun ω ↦ by
      rw [mvBellmanTDError_def, hnext, EReal.toReal_coe]; ring
    rw [hpt, integral_add hint (integrable_const _), hquad_int, integral_const, probReal_univ,
      one_smul]
    ring
  have hint_u : Integrable (fun u : ℝ ↦ mvQuadExpectation p M x l u) (pol t x l) := by
    have hpt : (fun u : ℝ ↦ mvQuadExpectation p M x l u) = fun u ↦
        mvQuadStateTerm p M x l + (mvQuadQuadCoeff p M * u ^ 2 + 2 * mvQuadLinCoeff p M x l * u) :=
      funext fun u ↦ by
        rw [mvQuadExpectation_def, mvQuadStateTerm_def, mvQuadQuadCoeff_def, mvQuadLinCoeff_def]
        ring
    rw [hpt]
    exact (integrable_const _).add
      ((h2.integrable_sq.const_mul _).add ((h2.integrable one_le_two).const_mul _))
  simp_rw [hinner]
  rw [integral_add hint_u (integrable_const _), integral_const, probReal_univ, one_smul, hJt]
  ring

/-- Vanishing conditional expectation of `mvBellmanTDError` for every exploratory Gaussian schedule
`initialKLNPolicy p K1 K2 L N` (`0 < L`, `0 < N`, `t < p.T`). -/
theorem mvBellmanTDError_initialKLNPolicy_eq_zero (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho)
    (K1 K2 L N : ℝ) (hL : 0 < L) (hN : 0 < N) {t : ℕ} (ht : t < p.T) (x l : ℝ) :
    (∫ u, (∫ ω : Ω,
        mvBellmanTDError p
          (fun s x' l' ↦
            ⟪stateVec x' l', (repairedKLNMatrix p K1 K2 s).toEuclideanLin (stateVec x' l')⟫ +
              repairedKLNConst p K1 L N s)
          (initialKLNPolicy p K1 K2 L N) t x l u (noise.wX ω) (noise.wY ω) ∂volume)
        ∂initialKLNPolicy p K1 K2 L N t x l) = 0 := by
  have hprob : IsProbabilityMeasure (initialKLNPolicy p K1 K2 L N t x l) := by
    rw [initialKLNPolicy_def]; infer_instance
  have h2 : MemLp id 2 (initialKLNPolicy p K1 K2 L N t x l) := by
    rw [initialKLNPolicy_def]; exact memLp_id_gaussianReal 2
  have hv_pos : 0 < p.lam * L * N ^ (p.T - t - 1) :=
    mul_pos (mul_pos p.hlam hL) (pow_pos hN _)
  have hEnt : InformationTheory.diffEntropy (initialKLNPolicy p K1 K2 L N t x l) ≠ ⊥ := by
    rw [initialKLNPolicy_def,
      InformationTheory.diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr hv_pos).ne']
    exact EReal.coe_ne_bot _
  have hJ_eq : (fun s x' l' ↦
      ⟪stateVec x' l', (repairedKLNMatrix p K1 K2 s).toEuclideanLin (stateVec x' l')⟫ +
        repairedKLNConst p K1 L N s) =
      fun s x' l' ↦
        (mvStochasticValue p noise (initialKLNPolicy p K1 K2 L N) s x' l').toReal := by
    ext s x' l'
    rw [lem_KLN_repaired p noise K1 K2 L N hL hN s x' l', EReal.toReal_coe]
  rw [hJ_eq]
  exact mvBellmanTDError_condExp_eq_zero p noise (initialKLNPolicy p K1 K2 L N) ht
    (repairedKLNMatrix_isSymm p K1 K2 (t + 1)) (repairedKLNConst p K1 L N (t + 1))
    (fun x' l' ↦ lem_KLN_repaired p noise K1 K2 L N hL hN (t + 1) x' l') x l h2 hEnt

/-- Vanishing conditional expectation of `mvBellmanTDError` at the optimal parameter vector
`(θ_1*, ..., θ_5*)` for both `mvOptimalPolicy` and `repairedParamPolicy`. -/
theorem mvBellmanTDError_optimal_eq_zero (p : MVALMParameters) {Ω : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (noise : CorrelatedWhiteNoise Ω p.rho) {t : ℕ} (ht : t < p.T) (x l : ℝ) :
    let bd := p.B ^ 2 + p.D ^ 2
    let θ1 := p.A ^ 2 * p.D ^ 2 / bd
    let θ2 := p.A * (p.aBar * p.D ^ 2 - p.rho * p.B * p.cBar * p.D) / bd
    let θ3 := p.aBar * p.B + p.rho * p.cBar * p.D
    let θ4 := bd⁻¹
    let θ5 := p.aBar ^ 2 + p.cBar ^ 2
    (∫ u, (∫ ω : Ω,
        mvBellmanTDError p
          (fun r x' l' ↦ repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l')
          (mvOptimalPolicy p) t x l u (noise.wX ω) (noise.wY ω) ∂volume)
        ∂mvOptimalPolicy p t x l) = 0 ∧
    (∫ u, (∫ ω : Ω,
        mvBellmanTDError p
          (fun r x' l' ↦ repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l')
          (fun r x' l' ↦ repairedParamPolicy p.A p.B p.T r p.lam θ1 θ2 θ3 θ4 x' l')
          t x l u (noise.wX ω) (noise.wY ω) ∂volume)
        ∂repairedParamPolicy p.A p.B p.T t p.lam θ1 θ2 θ3 θ4 x l) = 0 := by
  intro bd θ1 θ2 θ3 θ4 θ5
  let noise' : CorrelatedWhiteNoise Ω (toLQControlParameters p).rho :=
    { wX := noise.wX, wY := noise.wY, memLp_wX := noise.memLp_wX, memLp_wY := noise.memLp_wY,
      mean_wX := noise.mean_wX, mean_wY := noise.mean_wY,
      secondMoment_wX := noise.secondMoment_wX, secondMoment_wY := noise.secondMoment_wY,
      corr_wX_wY := noise.corr_wX_wY }
  obtain ⟨hval, hpol⟩ := repairedParam_realizes_prop_Q p
  have hprob : IsProbabilityMeasure (mvOptimalPolicy p t x l) := by
    rw [mvOptimalPolicy_def, mvGreedyPolicy_def]; infer_instance
  have h2 : MemLp id 2 (mvOptimalPolicy p t x l) := by
    rw [mvOptimalPolicy_def, mvGreedyPolicy_def]; exact memLp_id_gaussianReal 2
  have hv_pos : 0 < mvGreedyVar p (mvOptimalMatrix p (t + 1)) :=
    div_pos p.hlam (mul_pos (mul_pos (by norm_num) p.bd_pos) (mvOptimalMatrix_00_pos p (t + 1)))
  have hEnt : InformationTheory.diffEntropy (mvOptimalPolicy p t x l) ≠ ⊥ := by
    rw [mvOptimalPolicy_def, mvGreedyPolicy_def,
      InformationTheory.diffEntropy_gaussianReal _ (Real.toNNReal_pos.mpr hv_pos).ne']
    exact EReal.coe_ne_bot _
  have hnext : ∀ x' l' : ℝ,
      mvStochasticValue p noise (mvOptimalPolicy p) (t + 1) x' l' =
        ((⟪stateVec x' l', (mvOptimalMatrix p (t + 1)).toEuclideanLin (stateVec x' l')⟫ +
          mvOptimalConst p (t + 1) : ℝ) : EReal) :=
    fun x' l' ↦ (mvOptimalValue_eq_mvStochasticValue p noise (t + 1) x' l').symm.trans
      (mvOptimalValue_eq_quad p (t + 1) x' l')
  have hzero := mvBellmanTDError_condExp_eq_zero p noise (mvOptimalPolicy p) ht
    (mvOptimalMatrix_isSymm p (t + 1)) (mvOptimalConst p (t + 1)) hnext x l h2 hEnt
  have hJ_at : ∀ r ≤ p.T, ∀ x' l' : ℝ,
      repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l' =
        (mvStochasticValue p noise (mvOptimalPolicy p) r x' l').toReal := fun r hr x' l' ↦ by
    rw [hval noise' hr x' l', ← mvOptimalValue_eq_mvStochasticValue p noise r x' l',
      mvOptimalValue_eq_optimalValueFunction p noise' hr x' l', EReal.toReal_coe]
  have hfirst :
      (∫ u, (∫ ω : Ω,
          mvBellmanTDError p
            (fun r x' l' ↦ repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l')
            (mvOptimalPolicy p) t x l u (noise.wX ω) (noise.wY ω) ∂volume)
          ∂mvOptimalPolicy p t x l) = 0 := by
    have hpt : ∀ u ω,
        mvBellmanTDError p
          (fun r x' l' ↦ repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l')
          (mvOptimalPolicy p) t x l u (noise.wX ω) (noise.wY ω) =
        mvBellmanTDError p
          (fun r x' l' ↦ (mvStochasticValue p noise (mvOptimalPolicy p) r x' l').toReal)
          (mvOptimalPolicy p) t x l u (noise.wX ω) (noise.wY ω) := fun u ω ↦ by
      simp only [mvBellmanTDError_def]
      rw [hJ_at (t + 1) ht, hJ_at t ht.le]
    simp_rw [hpt]
    exact hzero
  refine ⟨hfirst, ?_⟩
  have hpol_t : repairedParamPolicy p.A p.B p.T t p.lam θ1 θ2 θ3 θ4 x l =
      mvOptimalPolicy p t x l := hpol ht x l
  have hpt2 : ∀ u ω,
      mvBellmanTDError p
        (fun r x' l' ↦ repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l')
        (fun r x' l' ↦ repairedParamPolicy p.A p.B p.T r p.lam θ1 θ2 θ3 θ4 x' l')
        t x l u (noise.wX ω) (noise.wY ω) =
      mvBellmanTDError p
        (fun r x' l' ↦ repairedParamValueFunction p.T r p.lam θ1 θ2 θ3 θ4 θ5 x' l')
        (mvOptimalPolicy p) t x l u (noise.wX ω) (noise.wY ω) := fun u ω ↦ by
    simp only [mvBellmanTDError_def, hpol_t]
  simp_rw [hpt2, hpol_t]
  exact hfirst

/-! ### 3. Parameterized Bellman TD Objective, SGD Step, and Lagrange Update -/

/-- Parameterized Bellman temporal-difference error along a trajectory `(xPath, lPath)` with
per-period negative differential entropy `negEnt t = \int \pi_t(u) \ln \pi_t(u) du`:
`\delta_t(\theta) = J^\theta(t + 1, x_{t+1}, l_{t+1}) - J^\theta(t, x_t, l_t) +
\lambda negEnt_t`. -/
def paramBellmanTDError (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) : ℝ :=
  repairedParamValueFunction T (t + 1) lam θ1 θ2 θ3 θ4 θ5 (xPath (t + 1)) (lPath (t + 1)) -
    repairedParamValueFunction T t lam θ1 θ2 θ3 θ4 θ5 (xPath t) (lPath t) +
    lam * negEnt t

theorem paramBellmanTDError_def (T t : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) :
    paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt =
      repairedParamValueFunction T (t + 1) lam θ1 θ2 θ3 θ4 θ5 (xPath (t + 1)) (lPath (t + 1)) -
        repairedParamValueFunction T t lam θ1 θ2 θ3 θ4 θ5 (xPath t) (lPath t) +
        lam * negEnt t := rfl

/-- Exact agreement between `paramBellmanTDError` along a sampled trajectory and the model-wired
`mvBellmanTDError` when `(xPath (t + 1), lPath (t + 1))` evolves under the MV-ALM dynamics and
`negEnt t = (-InformationTheory.diffEntropy (pol t (xPath t) (lPath t))).toReal`. -/
theorem paramBellmanTDError_eq_mvBellmanTDError (p : MVALMParameters)
    (pol : ℕ → ℝ → ℝ → Measure ℝ) (t : ℕ) (θ1 θ2 θ3 θ4 θ5 u wX wL : ℝ)
    (xPath lPath negEnt : ℕ → ℝ)
    (hx : xPath (t + 1) = p.A * xPath t + p.B * u + p.D * u * wX)
    (hl : lPath (t + 1) = p.aBar * lPath t + p.cBar * lPath t * wL)
    (hEnt : negEnt t = (-InformationTheory.diffEntropy (pol t (xPath t) (lPath t))).toReal) :
    paramBellmanTDError p.T t p.lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt =
      mvBellmanTDError p
        (fun s x l ↦ repairedParamValueFunction p.T s p.lam θ1 θ2 θ3 θ4 θ5 x l)
        pol t (xPath t) (lPath t) u wX wL := by
  rw [paramBellmanTDError_def, mvBellmanTDError_def, hx, hl, hEnt]

/-- Sample squared Bellman TD loss
`L_{\mathrm{sample}}(\theta) = \frac{1}{2} \sum_{t=0}^{T-1} \delta_t(\theta)^2`
evaluated on `repairedParamValueFunction`. -/
def paramBellmanSampleLoss (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
    (paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt) ^ 2

theorem paramBellmanSampleLoss_def (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) :
    paramBellmanSampleLoss T lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt =
      (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
        (paramBellmanTDError T t lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt) ^ 2 := rfl

theorem paramBellmanSampleLoss_nonneg (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ)
    (xPath lPath negEnt : ℕ → ℝ) :
    0 ≤ paramBellmanSampleLoss T lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt := by
  rw [paramBellmanSampleLoss_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Expected squared Bellman TD loss
`L(\theta) = \mathbb{E}\left[\frac{1}{2} \sum_{t=0}^{T-1} \delta_t(\theta)^2\right]`
over a probability space `(Ω, P)` of sampled trajectories. -/
def paramBellmanExpectedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : Ω → ℕ → ℝ) : ℝ :=
  ∫ ω, paramBellmanSampleLoss T lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) ∂P

theorem paramBellmanExpectedLoss_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : Ω → ℕ → ℝ) :
    paramBellmanExpectedLoss P T lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt =
      ∫ ω, paramBellmanSampleLoss T lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω) ∂P := rfl

theorem paramBellmanExpectedLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ) (lam θ1 θ2 θ3 θ4 θ5 : ℝ) (xPath lPath negEnt : Ω → ℕ → ℝ) :
    0 ≤ paramBellmanExpectedLoss P T lam θ1 θ2 θ3 θ4 θ5 xPath lPath negEnt := by
  rw [paramBellmanExpectedLoss_def]
  exact integral_nonneg fun ω ↦
    paramBellmanSampleLoss_nonneg T lam θ1 θ2 θ3 θ4 θ5 (xPath ω) (lPath ω) (negEnt ω)

/-- Stochastic gradient descent update `\theta_i \leftarrow \theta_i - \eta g_i` for the five
actor--critic parameters. -/
def sgdParamUpdate (θ grad : Fin 5 → ℝ) (η : ℝ) : Fin 5 → ℝ :=
  fun i ↦ θ i - η * grad i

theorem sgdParamUpdate_def (θ grad : Fin 5 → ℝ) (η : ℝ) (i : Fin 5) :
    sgdParamUpdate θ grad η i = θ i - η * grad i := rfl

/-- Sample-average Lagrange multiplier stochastic approximation update
`\gamma_{n+1} = \gamma_n - \eta_\gamma (\bar x_T + \gamma_n - \bar l_T - d)`, where `\bar x_T`
and `\bar l_T` are the sample averages of shifted terminal wealth and liability. -/
def lagrangeMultiplierStep (gamma etaGamma xBarT lBarT d : ℝ) : ℝ :=
  gamma - etaGamma * (xBarT + gamma - lBarT - d)

theorem lagrangeMultiplierStep_def (gamma etaGamma xBarT lBarT d : ℝ) :
    lagrangeMultiplierStep gamma etaGamma xBarT lBarT d =
      gamma - etaGamma * (xBarT + gamma - lBarT - d) := rfl

/-- Fixed-point characterization of `lagrangeMultiplierStep`: for `etaGamma ≠ 0`, `γ` is invariant
under the update if and only if the sample mean terminal net wealth `xBarT + γ - lBarT` equals the
target surplus `d`. -/
theorem lagrangeMultiplierStep_fixed_point {etaGamma : ℝ} (heta : etaGamma ≠ 0)
    (gamma xBarT lBarT d : ℝ) :
    lagrangeMultiplierStep gamma etaGamma xBarT lBarT d = gamma ↔
      xBarT + gamma - lBarT = d := by
  rw [lagrangeMultiplierStep_def, sub_eq_self, mul_eq_zero, or_iff_right heta, sub_eq_zero]

end Papers.arxiv_2412_05906
