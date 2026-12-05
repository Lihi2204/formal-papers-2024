module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.MatchedPairsConsistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exponential Matched Pairs: Gamma Mixture, Ratio Law, and Symmetric Action

This module formalizes the fitted gamma-mixture exponential matched-pairs density and
log-likelihood (§1.1), the nuisance-free fixed-effects ratio law (`expRatioCDF`), the positive-rate
group symmetry (`PosRate`, `gExpRate`, `exRunningEx2`), and the raw-coordinate derivative erratum
witness from Heather Battey and Nancy Reid's paper *"On the role of parametrization in models with a
misspecified nuisance component"* (`arXiv:2402.05708`), under standard Lean axioms.

## Main declarations

- `expGammaFittedDensity`, `expGammaFittedLogLik`, `eqFitted_marginalPairDensity`: fitted marginal
  pair density and log-likelihood under a gamma random-effects model, and exact integral derivation
  from `ProbabilityTheory.gammaMeasure` and `ProbabilityTheory.exponentialPDFReal`.
- `expRatioCDF`, `expRatioDensity`, `hasDerivAt_expRatioCDF`, `expRatio_prob_le`,
  `expRatio_nuisance_invariant`: nuisance-free cumulative distribution and density of the outcome
  ratio `Z = Y₁ / Y₀` when pair effects are treated as fixed constants.
- `PosRate`, `gExpRate`, `expPosPDF`, `J₁ExpRate`, `J₁ExpRate_def`, `J₀ExpRate`, `J₀ExpRate_def`,
  `exRunningEx2_isPsiSymmetricParam`, `exRunningEx2_standardized_joint_density`,
  `expCondPairLogLik`, `deriv_expCondPairLogLik`, `deriv_expCondPairLogLik_standardized`,
  `exRunningEx2_antisymmetricScore`, `exRunningEx2_raw_deriv_erratum`: positive-rate multiplicative
  group action, `ψ`-symmetric parametrization, conditional score antisymmetry, and the
  raw-coordinate derivative counterexample.

## Source correspondence

- `main.tex:144-152`: `expGammaFittedDensity`,
  `expGammaFittedLogLik`, `eqFitted_marginalPairDensity`.
- `main.tex:154-156`, `616-623`: `expRatioCDF`, `expRatioDensity`,
  `hasDerivAt_expRatioCDF`, `expRatio_prob_le`, `expRatio_nuisance_invariant`.
- `main.tex:339-350`: `PosRate`, `gExpRate`,
  `exRunningEx2_isPsiSymmetricParam`, `exRunningEx2_standardized_joint_density`,
  `expCondPairLogLik`, `deriv_expCondPairLogLik`, `deriv_expCondPairLogLik_standardized`,
  `exRunningEx2_antisymmetricScore`, `exRunningEx2_raw_deriv_erratum`.

## Source notes

In `main.tex:347`, the intermediate raw-coordinate expression for the
conditional `ψ`-score writes `-γ (y₁ - y₀ / ψ)` instead of `-γ (y₁ - y₀ / ψ²)`, while the
standardized expression `-γ (u₁ / ψ - u₀ / ψ)` is exact; see `exRunningEx2_raw_deriv_erratum`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

public section

section FittedGammaMixture

private lemma exponentialPDFReal_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
  change gammaPDFReal 1 r x = r * Real.exp (-(r * x))
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx]; simp [Real.Gamma_one]

private lemma exponentialPDFReal_of_neg {r x : ℝ} (hx : x < 0) : exponentialPDFReal r x = 0 :=
  ite_eq_right_iff.mpr fun h0 ↦ (not_le.mpr hx h0).elim

/-- Marginal joint pair density under the assumed exponential matched-pairs model with `Gamma(κ, ρ)`
random effects: `Γ(κ + 2) ρ^κ / (Γ(κ) (y₁ ψ + y₀ / ψ + ρ)^(κ + 2))`. -/
noncomputable def expGammaFittedDensity (ψ κ ρ y₁ y₀ : ℝ) : ℝ :=
  Real.Gamma (κ + 2) * ρ ^ κ / (Real.Gamma κ * (y₁ * ψ + y₀ / ψ + ρ) ^ (κ + 2))

/-- Definition lemma for `expGammaFittedDensity`. -/
theorem expGammaFittedDensity_def (ψ κ ρ y₁ y₀ : ℝ) :
    expGammaFittedDensity ψ κ ρ y₁ y₀ =
      Real.Gamma (κ + 2) * ρ ^ κ / (Real.Gamma κ * (y₁ * ψ + y₀ / ψ + ρ) ^ (κ + 2)) := by rfl

/-- Assumed single-pair log-likelihood for the fitted gamma-mixture exponential matched-pairs model,
with interest parameter `ψ` and nuisance vector `lam = (κ, ρ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def expGammaFittedLogLik (ψ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) : ℝ :=
  Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
    lam 0 * Real.log (lam 1) - (lam 0 + 2) * Real.log (y.1 * ψ + y.2 / ψ + lam 1)

/-- Unapplied definition lemma for `expGammaFittedLogLik`. -/
theorem expGammaFittedLogLik_def :
    expGammaFittedLogLik = fun ψ lam y ↦
      Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
        lam 0 * Real.log (lam 1) - (lam 0 + 2) * Real.log (y.1 * ψ + y.2 / ψ + lam 1) := by rfl

/-- Pointwise evaluation of `expGammaFittedLogLik`. -/
@[simp]
theorem expGammaFittedLogLik_apply (ψ : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) (y : ℝ × ℝ) :
    expGammaFittedLogLik ψ lam y =
      Real.log (Real.Gamma (lam 0 + 2)) - Real.log (Real.Gamma (lam 0)) +
        lam 0 * Real.log (lam 1) - (lam 0 + 2) * Real.log (y.1 * ψ + y.2 / ψ + lam 1) := by rfl

/-- On the positive parameter and nonnegative outcome domain, `expGammaFittedLogLik` equals the
logarithm of `expGammaFittedDensity`. -/
theorem expGammaFittedLogLik_eq_log_density {ψ : ℝ} {lam : EuclideanSpace ℝ (Fin 2)} {y : ℝ × ℝ}
    (hψ : 0 < ψ) (hκ : 0 < lam 0) (hρ : 0 < lam 1) (hy₁ : 0 ≤ y.1) (hy₀ : 0 ≤ y.2) :
    expGammaFittedLogLik ψ lam y =
      Real.log (expGammaFittedDensity ψ (lam 0) (lam 1) y.1 y.2) := by
  have hs : 0 < y.1 * ψ + y.2 / ψ + lam 1 := by positivity
  have hG2 := Real.Gamma_pos_of_pos (show 0 < lam 0 + 2 by linarith)
  have hG0 := Real.Gamma_pos_of_pos hκ
  have hr := Real.rpow_pos_of_pos hρ (lam 0); have hS := Real.rpow_pos_of_pos hs (lam 0 + 2)
  rw [expGammaFittedDensity_def, Real.log_div (mul_pos hG2 hr).ne' (mul_pos hG0 hS).ne',
    Real.log_mul hG2.ne' hr.ne', Real.log_mul hG0.ne' hS.ne',
    Real.log_rpow hρ, Real.log_rpow hs, expGammaFittedLogLik_apply]; ring

/-- Exact gamma-mixture integral derivation: integrating the conditional exponential pair product
`Exp(γ * ψ) × Exp(γ / ψ)` against `gammaMeasure κ ρ` yields `expGammaFittedDensity ψ κ ρ y₁ y₀`. -/
theorem eqFitted_marginalPairDensity {ψ κ ρ y₁ y₀ : ℝ}
    (hψ : 0 < ψ) (hκ : 0 < κ) (hρ : 0 < ρ) (hy₁ : 0 ≤ y₁) (hy₀ : 0 ≤ y₀) :
    marginalPairDensity (gammaMeasure κ ρ)
      (fun ψ' γ y₁' ↦ exponentialPDFReal (γ * ψ') y₁')
      (fun ψ' γ y₀' ↦ exponentialPDFReal (γ / ψ') y₀')
      ψ y₁ y₀ = expGammaFittedDensity ψ κ ρ y₁ y₀ := by
  let s := y₁ * ψ + y₀ / ψ + ρ; have hs : 0 < s := by dsimp [s]; positivity
  have hκ2 : 0 < κ + 2 := by linarith
  have : IsProbabilityMeasure (gammaMeasure (κ + 2) s) := isProbabilityMeasure_gammaMeasure hκ2 hs
  have hone : ∫ γ in Ioi (0 : ℝ),
      s ^ (κ + 2) / Real.Gamma (κ + 2) * γ ^ (κ + 2 - 1) * Real.exp (-(s * γ)) = 1 := by
    have h1 : ∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure (κ + 2) s = 1 := by simp
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hκ2 hs] at h1
    simpa [smul_eq_mul] using h1
  have hcongr : EqOn
      (fun γ : ℝ ↦ (ρ ^ κ / Real.Gamma κ * γ ^ (κ - 1) * Real.exp (-(ρ * γ))) •
        (exponentialPDFReal (γ * ψ) y₁ * exponentialPDFReal (γ / ψ) y₀))
      (fun γ : ℝ ↦ expGammaFittedDensity ψ κ ρ y₁ y₀ *
        (s ^ (κ + 2) / Real.Gamma (κ + 2) * γ ^ (κ + 2 - 1) * Real.exp (-(s * γ)))) (Ioi 0) := by
    intro γ (hγ : 0 < γ)
    dsimp only
    rw [smul_eq_mul, exponentialPDFReal_of_nonneg hy₁, exponentialPDFReal_of_nonneg hy₀,
      expGammaFittedDensity_def, show ρ ^ κ / Real.Gamma κ * γ ^ (κ - 1) * Real.exp (-(ρ * γ)) *
        (γ * ψ * Real.exp (-(γ * ψ * y₁)) * (γ / ψ * Real.exp (-(γ / ψ * y₀)))) =
        (ρ ^ κ / Real.Gamma κ) * (γ ^ (κ - 1) * ((γ * ψ) * (γ / ψ))) *
          (Real.exp (-(ρ * γ)) * (Real.exp (-(γ * ψ * y₁)) * Real.exp (-(γ / ψ * y₀)))) by
        ring,
      show (γ * ψ) * (γ / ψ) = γ ^ (2 : ℝ) by rw [Real.rpow_two]; field_simp [hψ.ne'],
      ← Real.rpow_add hγ, ← Real.exp_add, ← Real.exp_add, show κ - 1 + 2 = κ + 2 - 1 by ring,
      show -(ρ * γ) + (-(γ * ψ * y₁) + -(γ / ψ * y₀)) = -(s * γ) by dsimp [s]; ring]
    rw [show y₁ * ψ + y₀ / ψ + ρ = s from rfl]
    field_simp [(Real.Gamma_pos_of_pos hκ2).ne', (Real.rpow_pos_of_pos hs _).ne']
  rw [marginalPairDensity_def, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hκ hρ,
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hone, mul_one]

end FittedGammaMixture

section FixedEffectsRatio

/-- Cumulative distribution function `ψ² z / (ψ² z + 1)` (for `z > 0`) of the matched-pair ratio
`Z = Y₁ / Y₀` under `Y₁ ~ Exp(γ * ψ)` and `Y₀ ~ Exp(γ / ψ)`, which is free of `γ`. -/
noncomputable def expRatioCDF (ψ z : ℝ) : ℝ :=
  if 0 < z then ψ ^ 2 * z / (ψ ^ 2 * z + 1) else 0

/-- Definition lemma for `expRatioCDF`. -/
theorem expRatioCDF_def (ψ z : ℝ) :
    expRatioCDF ψ z = if 0 < z then ψ ^ 2 * z / (ψ ^ 2 * z + 1) else 0 := by rfl

/-- Probability density `ψ² / (ψ² z + 1)²` (for `z > 0`) of the matched-pair ratio `Z = Y₁ / Y₀`. -/
noncomputable def expRatioDensity (ψ z : ℝ) : ℝ :=
  if 0 < z then ψ ^ 2 / (ψ ^ 2 * z + 1) ^ 2 else 0

/-- Definition lemma for `expRatioDensity`. -/
theorem expRatioDensity_def (ψ z : ℝ) :
    expRatioDensity ψ z = if 0 < z then ψ ^ 2 / (ψ ^ 2 * z + 1) ^ 2 else 0 := by rfl

/-- For `z > 0`, `expRatioCDF ψ` has derivative `expRatioDensity ψ z = ψ² / (ψ² z + 1)²` at `z`. -/
theorem hasDerivAt_expRatioCDF (ψ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (expRatioCDF ψ) (ψ ^ 2 / (ψ ^ 2 * z + 1) ^ 2) z := by
  have hnum : HasDerivAt (fun z' : ℝ ↦ ψ ^ 2 * z') (ψ ^ 2) z := by
    simpa using (hasDerivAt_id z).const_mul (ψ ^ 2)
  refine (by convert hnum.div (hnum.add_const 1) (by positivity) using 1; ring :
    HasDerivAt (fun z' : ℝ ↦ ψ ^ 2 * z' / (ψ ^ 2 * z' + 1)) _ z).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hz] with z' (hz' : 0 < z')
  rw [expRatioCDF_def, ite_eq_left_iff.mpr fun h ↦ (h hz').elim]

/-- Exact cumulative probability of `{p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / p.2 ≤ z}` under independent
`Y₁ ~ expMeasure (γ * ψ)` and `Y₀ ~ expMeasure (γ / ψ)`: the pair nuisance `γ > 0` cancels, giving
`ENNReal.ofReal (ψ ^ 2 * z / (ψ ^ 2 * z + 1))`. -/
theorem expRatio_prob_le {γ ψ z : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ) (hz : 0 < z) :
    ((expMeasure (γ * ψ)).prod (expMeasure (γ / ψ)))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / p.2 ≤ z} =
      ENNReal.ofReal (ψ ^ 2 * z / (ψ ^ 2 * z + 1)) := by
  let r₁ := γ * ψ; let r₀ := γ / ψ
  have hr₁ : 0 < r₁ := mul_pos hγ hψ; have hr₀ : 0 < r₀ := div_pos hγ hψ
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have : IsProbabilityMeasure (expMeasure r₀) := isProbabilityMeasure_expMeasure hr₀
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / p.2 ≤ z}
  have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.div measurable_snd) measurable_const))
  have hslice : ∀ᵐ y₀ ∂expMeasure r₀, expMeasure r₁ ((fun y₁ : ℝ ↦ (y₁, y₀)) ⁻¹' S) =
      ENNReal.ofReal (1 - Real.exp (-(r₁ * z) * y₀)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₀] with y₀ hy₀
    have hzy₀ : 0 ≤ z * y₀ := (mul_pos hz hy₀).le
    have hsum : expMeasure r₁ (Ioc 0 (z * y₀)) + expMeasure r₁ (Ioi (z * y₀)) =
        expMeasure r₁ (Ioi 0) := by
      rw [← measure_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hzy₀]
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr₁,
      TauCeti.Probability.measure_Ioi_expMeasure hr₁,
      ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hzy₀).elim, mul_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, show (1 : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-(r₁ * (z * y₀)))) +
          ENNReal.ofReal (Real.exp (-(r₁ * (z * y₀)))) by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
          (Real.exp_nonneg _), sub_add_cancel, ENNReal.ofReal_one]] at hsum
    rw [show ((fun y₁ : ℝ ↦ (y₁, y₀)) ⁻¹' S) = Ioc 0 (z * y₀) by
      ext y₁; change (0 < y₁ ∧ 0 < y₀ ∧ y₁ / y₀ ≤ z) ↔ (0 < y₁ ∧ y₁ ≤ z * y₀)
      simp [hy₀, div_le_iff₀ hy₀]]
    simpa [mul_assoc] using (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum
  have ht_lt : -(r₁ * z) < r₀ := by linarith [mul_pos hr₁ hz]
  have hint_exp := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr₀).mpr ht_lt
  have hmgf : ∫ y₀ : ℝ, Real.exp (-(r₁ * z) * y₀) ∂expMeasure r₀ = r₀ / (r₀ - -(r₁ * z)) :=
    TauCeti.Probability.mgf_id_expMeasure hr₀ ht_lt
  have hsub : Integrable (fun y₀ : ℝ ↦ 1 - Real.exp (-(r₁ * z) * y₀)) (expMeasure r₀) :=
    (integrable_const 1).sub hint_exp
  have hof : ∫⁻ y₀, ENNReal.ofReal (1 - Real.exp (-(r₁ * z) * y₀)) ∂expMeasure r₀ =
      ENNReal.ofReal (∫ y₀ : ℝ, 1 - Real.exp (-(r₁ * z) * y₀) ∂expMeasure r₀) :=
    (ofReal_integral_eq_lintegral_ofReal hsub (by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₀] with y₀ hy₀
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hr₁ hz])))).symm
  rw [Measure.prod_apply_symm hS_meas, lintegral_congr_ae hslice, hof,
    show ∫ y₀ : ℝ, (1 - Real.exp (-(r₁ * z) * y₀)) ∂expMeasure r₀ =
      (∫ _ : ℝ, (1 : ℝ) ∂expMeasure r₀) - ∫ y₀ : ℝ, Real.exp (-(r₁ * z) * y₀) ∂expMeasure r₀
      from integral_sub (integrable_const 1) hint_exp,
    show ∫ _ : ℝ, (1 : ℝ) ∂expMeasure r₀ = 1 by simp, hmgf]
  congr 1; dsimp [r₁, r₀]
  field_simp [hγ.ne', hψ.ne', (by linarith [show 0 < γ / ψ + γ * ψ * z by positivity] :
    γ / ψ - -(γ * ψ * z) ≠ 0), (by positivity : ψ ^ 2 * z + 1 ≠ 0),
    (by positivity : 1 + ψ ^ 2 * z ≠ 0)]; ring

/-- Nuisance invariance of the ratio law: any two positive pair effects `γ₁, γ₂ > 0` induce the
exact same cumulative ratio probability `ENNReal.ofReal (expRatioCDF ψ z)` for every `z > 0`. -/
theorem expRatio_nuisance_invariant {γ₁ γ₂ ψ z : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hψ : 0 < ψ) (hz : 0 < z) :
    ((expMeasure (γ₁ * ψ)).prod (expMeasure (γ₁ / ψ)))
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / p.2 ≤ z} =
      ((expMeasure (γ₂ * ψ)).prod (expMeasure (γ₂ / ψ)))
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / p.2 ≤ z} := by
  rw [expRatio_prob_le hγ₁ hψ hz, expRatio_prob_le hγ₂ hψ hz]

end FixedEffectsRatio

section SymmetricExponentialPairs

/-- Strictly positive rate parameter space `(0, ∞)` for the exponential matched-pairs model. -/
abbrev PosRate : Type := {γ : ℝ // 0 < γ}

/-- Multiplicative scaling action of `ℝ≥0ˣ` on outcomes `ℝ`: `s • y = (s : ℝ) * y`. -/
scoped instance instMulActionNNRealUnitsReal : MulAction ℝ≥0ˣ ℝ := Units.instMulAction

/-- Measurability of constant scaling on `ℝ` by `ℝ≥0ˣ`. -/
scoped instance instMeasurableConstSMulNNRealUnitsReal : MeasurableConstSMul ℝ≥0ˣ ℝ where
  measurable_const_smul _ := measurable_const.mul measurable_id

/-- Inverse-scale action of `ℝ≥0ˣ` on positive rates `PosRate`: scaling outcomes by `s` multiplies
rates by `s⁻¹`, i.e. `s • γ = ⟨(s⁻¹).val.1 * γ.1, _⟩`. -/
noncomputable scoped instance instMulActionNNRealUnitsPosRate : MulAction ℝ≥0ˣ PosRate where
  smul s γ := ⟨(s⁻¹).val.1 * γ.1, mul_pos (NNReal.coe_pos.mpr (zero_lt_iff.mpr (s⁻¹).ne_zero)) γ.2⟩
  one_smul γ := by ext; change (1 : ℝ≥0ˣ)⁻¹.val.1 * γ.1 = γ.1; simp
  mul_smul s₁ s₂ γ := by
    ext; change ((s₁ * s₂)⁻¹).val.1 * γ.1 = (s₁⁻¹).val.1 * ((s₂⁻¹).val.1 * γ.1)
    rw [mul_inv_rev, Units.val_mul, NNReal.val_eq_coe, NNReal.coe_mul]; ac_rfl

/-- Group path `gExpRate : ℝ → ℝ≥0ˣ` mapping `ψ > 0` to division by `ψ` (`ψ⁻¹` in `ℝ≥0ˣ`), and
defaulting to `1` when `ψ ≤ 0`. -/
noncomputable def gExpRate (ψ : ℝ) : ℝ≥0ˣ :=
  if h : 0 < ψ then
    Units.mk0 (Real.toNNReal ψ⁻¹) (ne_of_gt (Real.toNNReal_pos.mpr (inv_pos.mpr h))) else 1

/-- Definition lemma for `gExpRate`. -/
theorem gExpRate_def (ψ : ℝ) :
    gExpRate ψ = if h : 0 < ψ then
      Units.mk0 (Real.toNNReal ψ⁻¹) (ne_of_gt (Real.toNNReal_pos.mpr (inv_pos.mpr h))) else 1 := by
  rfl

private lemma gExpRate_coe_real {ψ : ℝ} (hψ : 0 < ψ) : (gExpRate ψ).val.1 = ψ⁻¹ := by
  have hg : gExpRate ψ =
      Units.mk0 (Real.toNNReal ψ⁻¹) (ne_of_gt (Real.toNNReal_pos.mpr (inv_pos.mpr hψ))) := by
    rw [gExpRate_def]; split_ifs; rfl
  rw [hg, Units.val_mk0, NNReal.val_eq_coe, Real.coe_toNNReal _ (inv_nonneg.mpr hψ.le)]

private lemma gExpRate_inv_coe_real {ψ : ℝ} (hψ : 0 < ψ) : ((gExpRate ψ)⁻¹).val.1 = ψ := by
  rw [Units.val_inv_eq_inv_val, NNReal.val_eq_coe, NNReal.coe_inv, ← NNReal.val_eq_coe,
    gExpRate_coe_real hψ, inv_inv]

/-- For `ψ > 0`, `gExpRate ψ` acts on outcomes `y₀ : ℝ` by division `y₀ / ψ`. -/
@[simp] theorem gExpRate_smul_real {ψ : ℝ} (hψ : 0 < ψ) (y₀ : ℝ) : gExpRate ψ • y₀ = y₀ / ψ := by
  change (gExpRate ψ).val.1 * y₀ = y₀ / ψ; rw [gExpRate_coe_real hψ, inv_mul_eq_div]

/-- For `ψ > 0`, `(gExpRate ψ)⁻¹` acts on outcomes `y₁ : ℝ` by multiplication `ψ * y₁`. -/
@[simp]
theorem gExpRate_inv_smul_real {ψ : ℝ} (hψ : 0 < ψ) (y₁ : ℝ) : (gExpRate ψ)⁻¹ • y₁ = ψ * y₁ := by
  change ((gExpRate ψ)⁻¹).val.1 * y₁ = ψ * y₁; rw [gExpRate_inv_coe_real hψ]

/-- For `ψ > 0`, `gExpRate ψ` acts on `γ : PosRate` by multiplying the rate by `ψ`. -/
@[simp] theorem gExpRate_smul_posRate_coe {ψ : ℝ} (hψ : 0 < ψ) (γ : PosRate) :
    (gExpRate ψ • γ).1 = ψ * γ.1 := by
  change ((gExpRate ψ)⁻¹).val.1 * γ.1 = ψ * γ.1; rw [gExpRate_inv_coe_real hψ]

/-- For `ψ > 0`, `(gExpRate ψ)⁻¹` acts on `γ : PosRate` by dividing the rate by `ψ`. -/
@[simp] theorem gExpRate_inv_smul_posRate_coe {ψ : ℝ} (hψ : 0 < ψ) (γ : PosRate) :
    ((gExpRate ψ)⁻¹ • γ).1 = γ.1 / ψ := by
  change (((gExpRate ψ)⁻¹)⁻¹).val.1 * γ.1 = γ.1 / ψ
  rw [inv_inv, gExpRate_coe_real hψ, inv_mul_eq_div]

/-- Baseline exponential density `(γ, u) ↦ exponentialPDFReal γ.1 u` on `PosRate × ℝ`. -/
noncomputable def expPosPDF (γ : PosRate) (u : ℝ) : ℝ := exponentialPDFReal γ.1 u

/-- Definition lemma for `expPosPDF`. -/
theorem expPosPDF_def (γ : PosRate) (u : ℝ) : expPosPDF γ u = exponentialPDFReal γ.1 u := by rfl

/-- First-component Jacobian `J₁(ψ, y₁) = |∂(g⁻¹ y₁)/∂y₁|` (`= ψ` for `ψ > 0`, `1` otherwise). -/
noncomputable def J₁ExpRate (ψ _ : ℝ) : ℝ := if 0 < ψ then ψ else 1

/-- Definition lemma for `J₁ExpRate`. -/
theorem J₁ExpRate_def (ψ y₁ : ℝ) : J₁ExpRate ψ y₁ = if 0 < ψ then ψ else 1 := by rfl

/-- Second-component Jacobian `J₀(ψ, y₀) = |∂(g y₀)/∂y₀|` (`= ψ⁻¹` for `ψ > 0`, `1` otherwise). -/
noncomputable def J₀ExpRate (ψ _ : ℝ) : ℝ := if 0 < ψ then ψ⁻¹ else 1

/-- Definition lemma for `J₀ExpRate`. -/
theorem J₀ExpRate_def (ψ y₀ : ℝ) : J₀ExpRate ψ y₀ = if 0 < ψ then ψ⁻¹ else 1 := by rfl

/-- The exponential matched-pairs rates `(γ * ψ, γ / ψ)` form a `ψ`-symmetric parametrization
under `gExpRate` with baseline density `expPosPDF` and Jacobians `J₁ExpRate`, `J₀ExpRate`. -/
theorem exRunningEx2_isPsiSymmetricParam :
    IsPsiSymmetricParam gExpRate expPosPDF expPosPDF expPosPDF J₁ExpRate J₀ExpRate := by
  rw [isPsiSymmetricParam_iff]
  refine ⟨fun ψ _ ↦ by rw [J₁ExpRate_def]; split_ifs <;> positivity,
    fun ψ _ ↦ by rw [J₀ExpRate_def]; split_ifs with hψ; exacts [inv_pos.mpr hψ, zero_lt_one],
    fun ψ _ _ ↦ by
      rw [J₁ExpRate_def, J₀ExpRate_def]; split_ifs with hψ
      exacts [mul_inv_cancel₀ hψ.ne', mul_one 1],
    fun ψ γ y₁ ↦ ?_, fun ψ γ y₀ ↦ ?_⟩
  · by_cases hψ : 0 < ψ
    · rw [J₁ExpRate_def, ite_eq_left_iff.mpr fun h ↦ (h hψ).elim, expPosPDF_def, expPosPDF_def,
        gExpRate_smul_posRate_coe hψ, gExpRate_inv_smul_real hψ]
      by_cases hy₁ : 0 ≤ y₁
      · rw [exponentialPDFReal_of_nonneg hy₁, exponentialPDFReal_of_nonneg (mul_nonneg hψ.le hy₁)]
        ring_nf
      · rw [exponentialPDFReal_of_neg (not_le.mp hy₁),
          exponentialPDFReal_of_neg (mul_neg_of_pos_of_neg hψ (not_le.mp hy₁)), zero_mul]
    · have hg : gExpRate ψ = 1 := by simp [gExpRate, hψ]
      rw [J₁ExpRate_def, ite_eq_right_iff.mpr fun h ↦ (hψ h).elim, hg, one_smul, inv_one,
        one_smul, mul_one]
  · by_cases hψ : 0 < ψ
    · rw [J₀ExpRate_def, ite_eq_left_iff.mpr fun h ↦ (h hψ).elim, expPosPDF_def, expPosPDF_def,
        gExpRate_inv_smul_posRate_coe hψ, gExpRate_smul_real hψ]
      by_cases hy₀ : 0 ≤ y₀
      · rw [exponentialPDFReal_of_nonneg hy₀, exponentialPDFReal_of_nonneg (div_nonneg hy₀ hψ.le),
          show -((γ.1 / ψ) * y₀) = -(γ.1 * (y₀ / ψ)) by field_simp [hψ.ne']]; field_simp [hψ.ne']
      · rw [exponentialPDFReal_of_neg (not_le.mp hy₀),
          exponentialPDFReal_of_neg (div_neg_of_neg_of_pos (not_le.mp hy₀) hψ), zero_mul]
    · have hg : gExpRate ψ = 1 := by simp [gExpRate, hψ]
      rw [J₀ExpRate_def, ite_eq_right_iff.mpr fun h ↦ (hψ h).elim, hg, inv_one, one_smul,
        one_smul, mul_one]

/-- Standardized joint density identity: in standardized coordinates `u₁ = ψ y₁`, `u₀ = y₀ / ψ`
(`y₁ = u₁ / ψ`, `y₀ = ψ u₀`), the conditional joint density equals `γ² exp(-γ (u₁ + u₀))`, which is
symmetric in `(u₁, u₀)`. -/
theorem exRunningEx2_standardized_joint_density {ψ : ℝ} (hψ : 0 < ψ) (γ : PosRate)
    {u₁ u₀ : ℝ} (hu₁ : 0 ≤ u₁) (hu₀ : 0 ≤ u₀) :
    let y₁ := gExpRate ψ • u₁
    let y₀ := (gExpRate ψ)⁻¹ • u₀
    expPosPDF (gExpRate ψ • γ) y₁ * expPosPDF ((gExpRate ψ)⁻¹ • γ) y₀ *
        (J₁ExpRate ψ y₁)⁻¹ * (J₀ExpRate ψ y₀)⁻¹ =
      γ.1 ^ 2 * Real.exp (-γ.1 * (u₁ + u₀)) ∧
    expPosPDF (gExpRate ψ • γ) (u₁ / ψ) * expPosPDF ((gExpRate ψ)⁻¹ • γ) (ψ * u₀) =
      γ.1 ^ 2 * Real.exp (-γ.1 * (u₁ + u₀)) := by
  have hprod : expPosPDF (gExpRate ψ • γ) (u₁ / ψ) * expPosPDF ((gExpRate ψ)⁻¹ • γ) (ψ * u₀) =
      γ.1 ^ 2 * Real.exp (-γ.1 * (u₁ + u₀)) := by
    rw [expPosPDF_def, expPosPDF_def, gExpRate_smul_posRate_coe hψ,
      gExpRate_inv_smul_posRate_coe hψ, exponentialPDFReal_of_nonneg (div_nonneg hu₁ hψ.le),
      exponentialPDFReal_of_nonneg (mul_nonneg hψ.le hu₀),
      show ψ * γ.1 * Real.exp (-(ψ * γ.1 * (u₁ / ψ))) *
          (γ.1 / ψ * Real.exp (-(γ.1 / ψ * (ψ * u₀)))) = (ψ * γ.1 * (γ.1 / ψ)) *
          (Real.exp (-(ψ * γ.1 * (u₁ / ψ))) * Real.exp (-(γ.1 / ψ * (ψ * u₀)))) by ring,
      ← Real.exp_add, show -(ψ * γ.1 * (u₁ / ψ)) + -(γ.1 / ψ * (ψ * u₀)) = -γ.1 * (u₁ + u₀) by
        field_simp [hψ.ne']; ring]
    field_simp [hψ.ne']
  refine ⟨?_, hprod⟩
  rw [gExpRate_smul_real hψ, gExpRate_inv_smul_real hψ, hprod, J₁ExpRate_def, J₀ExpRate_def,
    ite_eq_left_iff.mpr fun h ↦ (h hψ).elim, ite_eq_left_iff.mpr fun h ↦ (h hψ).elim, inv_inv]
  field_simp [hψ.ne']

/-- Conditional single-pair log-likelihood `2 log γ - γ (ψ y₁ + y₀ / ψ)` given pair effect `γ`. -/
noncomputable def expCondPairLogLik (ψ γ y₁ y₀ : ℝ) : ℝ := 2 * Real.log γ - γ * (ψ * y₁ + y₀ / ψ)

/-- Definition lemma for `expCondPairLogLik`. -/
theorem expCondPairLogLik_def (ψ γ y₁ y₀ : ℝ) :
    expCondPairLogLik ψ γ y₁ y₀ = 2 * Real.log γ - γ * (ψ * y₁ + y₀ / ψ) := by rfl

/-- For `ψ > 0`, `γ > 0`, and nonnegative outcomes `y₁, y₀ ≥ 0`, `expCondPairLogLik` coincides with
the logarithm of the conditional exponential pair density product. -/
theorem expCondPairLogLik_eq_log_pdf {ψ γ y₁ y₀ : ℝ}
    (hψ : 0 < ψ) (hγ : 0 < γ) (hy₁ : 0 ≤ y₁) (hy₀ : 0 ≤ y₀) :
    expCondPairLogLik ψ γ y₁ y₀ =
      Real.log (exponentialPDFReal (γ * ψ) y₁ * exponentialPDFReal (γ / ψ) y₀) := by
  rw [exponentialPDFReal_of_nonneg hy₁, exponentialPDFReal_of_nonneg hy₀,
    show γ * ψ * Real.exp (-(γ * ψ * y₁)) * (γ / ψ * Real.exp (-(γ / ψ * y₀))) =
        γ ^ 2 * Real.exp (-γ * (ψ * y₁ + y₀ / ψ)) by
      rw [show γ * ψ * Real.exp (-(γ * ψ * y₁)) * (γ / ψ * Real.exp (-(γ / ψ * y₀))) =
          (γ * ψ * (γ / ψ)) * (Real.exp (-(γ * ψ * y₁)) * Real.exp (-(γ / ψ * y₀))) by ring,
        ← Real.exp_add]
      congr 1
      · field_simp [hψ.ne']
      · exact congrArg Real.exp (by field_simp [hψ.ne']; ring),
    Real.log_mul (pow_pos hγ 2).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
    expCondPairLogLik_def]; ring

/-- Exact raw-coordinate derivative of `expCondPairLogLik` with respect to `ψ` for `ψ ≠ 0`:
`∂_ψ ℓ(ψ; γ, y₁, y₀) = -γ * (y₁ - y₀ / ψ²)`. -/
theorem hasDerivAt_expCondPairLogLik {ψ : ℝ} (hψ : ψ ≠ 0) (γ y₁ y₀ : ℝ) :
    HasDerivAt (fun ψ' ↦ expCondPairLogLik ψ' γ y₁ y₀) (-γ * (y₁ - y₀ / ψ ^ 2)) ψ := by
  have hdiv : HasDerivAt (fun ψ' : ℝ ↦ y₀ / ψ') (-y₀ / ψ ^ 2) ψ := by
    convert (hasDerivAt_inv hψ).const_mul y₀ using 1; · ext ψ'; exact div_eq_mul_inv y₀ ψ'
    · ring
  convert (hasDerivAt_const ψ (2 * Real.log γ)).sub
    ((((hasDerivAt_id ψ).mul_const y₁).add hdiv).const_mul γ) using 1
  · ext ψ'; simp [expCondPairLogLik_def]
  · ring

/-- Raw-coordinate `deriv` formula `∂_ψ expCondPairLogLik = -γ * (y₁ - y₀ / ψ²)` for `ψ > 0`. -/
theorem deriv_expCondPairLogLik {ψ : ℝ} (hψ : 0 < ψ) (γ y₁ y₀ : ℝ) :
    deriv (fun ψ' ↦ expCondPairLogLik ψ' γ y₁ y₀) ψ = -γ * (y₁ - y₀ / ψ ^ 2) :=
  (hasDerivAt_expCondPairLogLik hψ.ne' γ y₁ y₀).deriv

/-- Standardized-coordinate evaluation of the conditional `ψ`-score (`y₁ = u₁ / ψ`, `y₀ = ψ u₀`):
`∂_ψ ℓ(ψ; γ, u₁ / ψ, ψ u₀) = -γ * (u₁ / ψ - u₀ / ψ)`. -/
theorem deriv_expCondPairLogLik_standardized {ψ : ℝ} (hψ : 0 < ψ) (γ u₁ u₀ : ℝ) :
    deriv (fun ψ' ↦ expCondPairLogLik ψ' γ (u₁ / ψ) (ψ * u₀)) ψ = -γ * (u₁ / ψ - u₀ / ψ) := by
  rw [deriv_expCondPairLogLik hψ]; field_simp [hψ.ne']

/-- Induced antisymmetry (`IsAntisymmetricScore`) of the conditional `ψ`-score on the positive
parameter domain `{ψ : ℝ // 0 < ψ}` under `gExpRate`. -/
theorem exRunningEx2_antisymmetricScore :
    IsAntisymmetricScore (fun ψ : {ψ : ℝ // 0 < ψ} ↦ gExpRate ψ.1)
      (fun ψ (γ : PosRate) y₁ y₀ ↦ deriv (fun ψ' ↦ expCondPairLogLik ψ' γ.1 y₁ y₀) ψ.1) := by
  rw [isAntisymmetricScore_iff]; intro ψ γ u₁ u₀
  rw [gExpRate_smul_real ψ.2, gExpRate_inv_smul_real ψ.2, gExpRate_smul_real ψ.2,
    gExpRate_inv_smul_real ψ.2, deriv_expCondPairLogLik_standardized ψ.2,
    deriv_expCondPairLogLik_standardized ψ.2]; ring

/-- Strict-domain counterexample to the intermediate raw-coordinate expression `-γ (y₁ - y₀ / ψ)`:
at strictly positive values `γ = 1`, `ψ = 2`, `y₁ = 1`, `y₀ = 4`, the true derivative is `0` while
`-γ (y₁ - y₀ / ψ)` evaluates to `1`. -/
theorem exRunningEx2_raw_deriv_erratum :
    0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (4 : ℝ) ∧
    deriv (fun ψ' ↦ expCondPairLogLik ψ' 1 1 4) 2 = 0 ∧
    -(1 : ℝ) * (1 - 4 / (2 : ℝ)) = 1 ∧
    deriv (fun ψ' ↦ expCondPairLogLik ψ' 1 1 4) 2 ≠ -(1 : ℝ) * (1 - 4 / (2 : ℝ)) := by
  have hd : deriv (fun ψ' ↦ expCondPairLogLik ψ' 1 1 4) 2 = 0 := by
    rw [deriv_expCondPairLogLik two_pos]; norm_num
  refine ⟨one_pos, two_pos, one_pos, by norm_num, hd, by norm_num, by rw [hd]; norm_num⟩

end SymmetricExponentialPairs

end

end Papers.arxiv_2402_05708
