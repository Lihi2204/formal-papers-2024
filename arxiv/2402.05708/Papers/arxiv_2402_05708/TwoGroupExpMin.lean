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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.ExponentialMatchedPairs
public import Papers.arxiv_2402_05708.ExponentialRatioAndSymmetry
public import Papers.arxiv_2402_05708.GroupExamples
public import Papers.arxiv_2402_05708.MatchedPairsConsistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Unbalanced Two-Group Exponential First-Event Times

This module formalizes the unbalanced two-group exponential minimum problem from Battey and Reid
(`arXiv:2402.05708`, §2.2, `exCWV2`) under standard Lean axioms.

## Main declarations

- `twoGroupExpMin_tail_pi`, `twoGroupExpMin_hasLaw`: exact survival probability and exponential
  law `expMeasure (r * rate)` for the minimum of `r ≥ 1` independent `expMeasure rate` failure
  times.
- `cwExpRateGroup`, `cwExpMinMeasure`, `cwExpMinLogLik`: scale-group path, marginal pair measure,
  and fitted Gamma-mixture marginal log-likelihood for unbalanced two-group exponential minima.
- `exCWV2_prophsymmetric`, `exCWV2_prophsymmetric_strictConcave_witness`: local `m`-orthogonality,
  score unbiasedness, and `ψ₀ = ψStar` via rescaled `ψ`-symmetry restricted to `ψ > 0`, together
  with a non-vacuous strictly concave log-likelihood witness.
- `not_isAntisymmetricScore_cwExpMinLogLik_all`, `not_concaveOn_cwExpMinLogLik_pointwise`,
  `not_strictConcaveOn_cwExpMinLogLik`: counterexamples showing `cwExpMinLogLik` fails score
  antisymmetry for `ψ ≤ 0` and fails concavity both pointwise and in expectation.
- `cwExpMinLogLik_isLocalMOrthogonalPsi`, `cwExpMinLogLik_unbiased_and_orthog`,
  `exCWV2_gammaFitted_consistent`: unconditional local `m`-orthogonality, score unbiasedness, and
  score-limit consistency `ψ₀ = ψStar` for the Gamma-mixture model without concavity assumptions.

## Source correspondence

- `main.tex:529-533`: `twoGroupExpMin_tail_pi`, `twoGroupExpMin_hasLaw`,
  `cwExpRateGroup`, `cwExpMinMeasure`, `cwExpMinLogLik`, `exCWV2_prophsymmetric`,
  `exCWV2_prophsymmetric_strictConcave_witness`, `cwExpMinLogLik_unbiased_and_orthog`,
  `exCWV2_gammaFitted_consistent`.

## Source notes

In `main.tex:529-533`, consistency of `ψ_hat` in the unbalanced two-group
exponential minimum model is deduced by invoking Proposition 2.2 (`\label{prophsymmetric}`,
`main.tex:506-513`), whose hypotheses assume strict concavity of the log-likelihood `ℓ(ψ, λ)`
(and whose scale-group `ψ`-symmetry requires `ψ > 0`). Because `cwExpMinLogLik` differs from
`expGammaFittedLogLik` at `(r₁ s₁, r₀ s₀)` only by `log(r₁ r₀)`, it is neither pointwise concave
nor strictly concave in expectation (`not_concaveOn_cwExpMinLogLik_pointwise`,
`not_strictConcaveOn_cwExpMinLogLik`), and fails `cwExpRateGroup`-antisymmetry on `ψ ≤ 0`
(`not_isAntisymmetricScore_cwExpMinLogLik_all`). Local `m`-orthogonality, unbiasedness, and
consistency nevertheless hold unconditionally (`cwExpMinLogLik_unbiased_and_orthog`,
`exCWV2_gammaFitted_consistent`).
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Nat

public section

/-! ### Unbalanced two-group exponential first-event times -/

section UnbalancedExpMin

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

private lemma fderiv_scalar_eq_smul_one {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    fderiv ℝ f x = f' • (1 : ℝ →L[ℝ] ℝ) := by
  rw [hf.hasFDerivAt.fderiv]; apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul, mul_comm]

/-- Under the product measure of `r` independent `expMeasure rate` components (`0 < rate`), the
joint survival event `{x : Fin r → ℝ | ∀ i, t < x i}` for `t ≥ 0` has probability
`ENNReal.ofReal (Real.exp (-((r : ℝ) * rate * t)))`. -/
theorem twoGroupExpMin_tail_pi {r : ℕ} {rate t : ℝ} (hrate : 0 < rate) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin r ↦ expMeasure rate) {x : Fin r → ℝ | ∀ i, t < x i} =
      ENNReal.ofReal (Real.exp (-((r : ℝ) * rate * t))) := by
  have : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  rw [show ({x : Fin r → ℝ | ∀ i, t < x i} : Set (Fin r → ℝ)) = Set.univ.pi fun _ ↦ Ioi t by
    ext x; simp, Measure.pi_pi]
  simp only [TauCeti.Probability.measure_Ioi_expMeasure hrate t,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
  congr 1; congr 1; ring

/-- The minimum of `r ≥ 1` independent `expMeasure rate` (`0 < rate`) failure times has law
`expMeasure (r * rate)`. -/
theorem twoGroupExpMin_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ} (hr : 0 < r)
    {rate : ℝ} (hrate : 0 < rate) {X : Fin r → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) :
    HasLaw (fun ω ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
      fun i ↦ X i ω) (expMeasure ((r : ℝ) * rate)) P := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  simpa [Fintype.card_fin] using TauCeti.Probability.hasLaw_min_iid_expMeasure hrate hindep hlaw

/-- Scale-group path `ψ ↦ (gScale ψ)⁻¹` for `ψ > 0` (and `1` for `ψ ≤ 0`) in `ℝˣ`. -/
noncomputable def cwExpRateGroup (ψ : ℝ) : ℝˣ := if 0 < ψ then (gScale ψ)⁻¹ else 1

/-- Definition lemma for `cwExpRateGroup`. -/
theorem cwExpRateGroup_def (ψ : ℝ) :
    cwExpRateGroup ψ = if 0 < ψ then (gScale ψ)⁻¹ else 1 := by rfl

/-- Marginal pair measure on `ℝ × ℝ` for the unbalanced two-group exponential minima `(S₁, S₀)`
with conditional rates `(r₁ * ψStar * γ, r₀ * γ / ψStar)` mixed over `ν_true`. -/
noncomputable def cwExpMinMeasure (ν_true : Measure {γ : ℝ // 0 < γ}) (r₀ r₁ ψStar : ℝ) :
    Measure (ℝ × ℝ) :=
  marginalPairMeasure ν_true (fun ψ γ s₁ ↦ exponentialPDFReal (r₁ * ψ * γ.1) s₁)
    (fun ψ γ s₀ ↦ exponentialPDFReal (r₀ * γ.1 / ψ) s₀) ψStar

/-- Definition lemma for `cwExpMinMeasure`. -/
theorem cwExpMinMeasure_def (ν_true : Measure {γ : ℝ // 0 < γ}) (r₀ r₁ ψStar : ℝ) :
    cwExpMinMeasure ν_true r₀ r₁ ψStar =
      marginalPairMeasure ν_true (fun ψ γ s₁ ↦ exponentialPDFReal (r₁ * ψ * γ.1) s₁)
        (fun ψ γ s₀ ↦ exponentialPDFReal (r₀ * γ.1 / ψ) s₀) ψStar := by rfl

/-- Fitted Gamma-mixture marginal log-likelihood for the unbalanced two-group exponential minimum
pair `(s₁, s₀)` with group risk counts `(r₁, r₀)` and assumed `Gamma(κ, ρ)` random effects. -/
noncomputable def cwExpMinLogLik (r₀ r₁ ψ : ℝ) (lam s : ℝ × ℝ) : ℝ :=
  Real.log (Real.Gamma (lam.1 + 2)) - Real.log (Real.Gamma lam.1) + lam.1 * Real.log lam.2 +
    Real.log (r₁ * r₀) - (lam.1 + 2) * Real.log (r₁ * s.1 * ψ + r₀ * s.2 / ψ + lam.2)

/-- Definition lemma for `cwExpMinLogLik`. -/
theorem cwExpMinLogLik_def (r₀ r₁ : ℝ) : cwExpMinLogLik r₀ r₁ = fun ψ lam s ↦
    Real.log (Real.Gamma (lam.1 + 2)) - Real.log (Real.Gamma lam.1) + lam.1 * Real.log lam.2 +
      Real.log (r₁ * r₀) - (lam.1 + 2) * Real.log (r₁ * s.1 * ψ + r₀ * s.2 / ψ + lam.2) := by
  rfl

/-- Evaluation of `cwExpMinLogLik`. -/
@[simp] theorem cwExpMinLogLik_apply (r₀ r₁ ψ : ℝ) (lam s : ℝ × ℝ) :
    cwExpMinLogLik r₀ r₁ ψ lam s = Real.log (Real.Gamma (lam.1 + 2)) - Real.log (Real.Gamma lam.1) +
      lam.1 * Real.log lam.2 + Real.log (r₁ * r₀) -
      (lam.1 + 2) * Real.log (r₁ * s.1 * ψ + r₀ * s.2 / ψ + lam.2) := by rfl

private noncomputable instance instMulActionUnitsPosRealCW : MulAction ℝˣ {γ : ℝ // 0 < γ} where
  smul u γ := ⟨γ.1 / |(u : ℝ)|, div_pos γ.2 (abs_pos.mpr u.ne_zero)⟩
  one_smul γ := Subtype.ext (show γ.1 / |(1 : ℝ)| = γ.1 by simp)
  mul_smul u₁ u₂ γ := Subtype.ext (show γ.1 / |((u₁ * u₂ : ℝˣ) : ℝ)| =
    (γ.1 / |(u₂ : ℝ)|) / |(u₁ : ℝ)| by rw [Units.val_mul, abs_mul, div_div, mul_comm])

private lemma unitsPosRealCW_smul_val (u : ℝˣ) (γ : {γ : ℝ // 0 < γ}) :
    (u • γ).1 = γ.1 / |(u : ℝ)| := rfl

private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (c * ·) c x :=
  ((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)

private lemma exponentialPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  change (if 0 ≤ x then r ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) * Real.exp (-(r * x))
    else 0) = _; simp

private lemma exponentialPDFReal_scale {a c : ℝ} (hc : 0 < c) (x : ℝ) :
    c * exponentialPDFReal a (c * x) = exponentialPDFReal (c * a) x := by
  rw [exponentialPDFReal_eq_ite, exponentialPDFReal_eq_ite]; by_cases hx : 0 ≤ x
  · simp only [hx, mul_nonneg hc.le hx, ↓reduceIte]
    rw [show -(a * (c * x)) = -(c * a * x) by ring]; ring
  · simp [hx, show ¬ 0 ≤ c * x from fun h ↦ hx (nonneg_of_mul_nonneg_right h hc)]

/-- Unbalanced two-group exponential minimum consistency via rescaled `ψ`-symmetry: for risk
counts `r₁ > 0`, `r₀ > 0`, true `ψStar > 0`, and a log-likelihood `ℓT` whose `ψ`-score is
antisymmetric under `cwExpRateGroup` on `{ψ : ℝ // 0 < ψ}` and strictly concave in expectation,
rescaling `(S₁, S₀)` by `(gScale r₁, gScale r₀)` yields local `m`-orthogonality `ψStar ⊥_m Λ`,
uniform score unbiasedness, and `ψ₀ = ψStar`. -/
theorem exCWV2_prophsymmetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (ν_true : Measure {γ : ℝ // 0 < γ}) [SFinite ν_true]
    {ℓT : ℝ → F → (ℝ × ℝ) → ℝ} {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hψStar_pos : 0 < ψStar) (hΛ_open : IsOpen Λ)
    (hantisymT : IsAntisymmetricScore (fun ψ : {ψ : ℝ // 0 < ψ} ↦ cwExpRateGroup ψ.1)
      (fun ψ lam t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT ψ' lam (t₁, t₀)) ψ.1))
    (hintT : ∀ lam ∈ Λ, Integrable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦
      deriv (fun ψ' ↦ ℓT ψ' lam q.1) ψStar *
        (exponentialPDFReal (ψStar * q.2.1) q.1.1 * exponentialPDFReal (q.2.1 / ψStar) q.1.2))
      ((volume.prod volume).prod ν_true))
    (hderiv_lam : ∀ lam ∈ Λ, HasFDerivAt
      (fun lam' ↦ expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (fun ψ lam'' s ↦ ℓT ψ lam'' (r₁ * s.1, r₀ * s.2)) ψStar lam')
      (expectedCrossDeriv (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (fun ψ lam'' s ↦ ℓT ψ lam'' (r₁ * s.1, r₀ * s.2)) ψStar lam) lam)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦ ∫ s, ℓT p.1 p.2 (r₁ * s.1, r₀ * s.2)
      ∂cwExpMinMeasure ν_true r₀ r₁ ψStar))
    (hlim : IsScoreLimit (cwExpMinMeasure ν_true r₀ r₁ ψStar)
      (fun ψ lam s ↦ ℓT ψ lam (r₁ * s.1, r₀ * s.2)) Ψ Λ ψ₀ lam₀) (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt (fun ψ' ↦ ∫ s, ℓT ψ' lam₀ (r₁ * s.1, r₀ * s.2)
      ∂cwExpMinMeasure ν_true r₀ r₁ ψStar) (expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (fun ψ lam s ↦ ℓT ψ lam (r₁ * s.1, r₀ * s.2)) ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt (fun ψ' ↦ ∫ s, ℓT ψ' lam₀ (r₁ * s.1, r₀ * s.2)
      ∂cwExpMinMeasure ν_true r₀ r₁ ψStar) (expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (fun ψ lam s ↦ ℓT ψ lam (r₁ * s.1, r₀ * s.2)) ψStar lam₀) ψStar) :
    let μ_S := cwExpMinMeasure ν_true r₀ r₁ ψStar
    let ℓS : ℝ → F → (ℝ × ℝ) → ℝ := fun ψ lam s ↦ ℓT ψ lam (r₁ * s.1, r₀ * s.2)
    IsLocalMOrthogonalPsi μ_S ℓS ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_S ℓS ψStar lam = 0) ∧ ψ₀ = ψStar := by
  have : MeasurableConstSMul ℝˣ ℝ := ⟨fun u ↦ measurable_const_mul (u : ℝ)⟩
  let g_lin : ℝ → ℝˣ := fun _ ↦ cwExpRateGroup ψStar
  let ℓT_lin : ℝ → F → (ℝ × ℝ) → ℝ := fun ψ lam t ↦
    (ψ - ψStar) * deriv (fun ψ' ↦ ℓT ψ' lam t) ψStar
  have hg_eq : cwExpRateGroup ψStar = (gScale ψStar)⁻¹ := by
    rw [cwExpRateGroup_def, ite_eq_left_iff.mpr fun h ↦ absurd hψStar_pos h]
  have hg_gam₁ : ∀ γ : {γ : ℝ // 0 < γ}, (cwExpRateGroup ψStar • γ).1 = ψStar * γ.1 := fun γ ↦ by
    rw [hg_eq, unitsPosRealCW_smul_val, Units.val_inv_eq_inv_val, gScale_coe hψStar_pos.ne',
      abs_inv, abs_of_pos hψStar_pos, div_inv_eq_mul, mul_comm]
  have hg_gam₀ : ∀ γ : {γ : ℝ // 0 < γ}, ((cwExpRateGroup ψStar)⁻¹ • γ).1 = γ.1 / ψStar :=
    fun γ ↦ by rw [hg_eq, inv_inv, unitsPosRealCW_smul_val, gScale_coe hψStar_pos.ne',
      abs_of_pos hψStar_pos]
  have hsymT : IsPsiSymmetricParam g_lin
      (fun (γ : {γ : ℝ // 0 < γ}) t ↦ exponentialPDFReal γ.1 t)
      (fun γ t ↦ exponentialPDFReal γ.1 t) (fun γ u ↦ exponentialPDFReal γ.1 u)
      (fun _ _ ↦ ψStar) (fun _ _ ↦ ψStar⁻¹) := by
    rw [isPsiSymmetricParam_iff]
    refine ⟨fun _ _ ↦ hψStar_pos, fun _ _ ↦ inv_pos.mpr hψStar_pos,
      fun _ _ _ ↦ mul_inv_cancel₀ hψStar_pos.ne', fun _ γ t₁ ↦ ?_, fun _ γ t₀ ↦ ?_⟩
    · dsimp only [g_lin]
      rw [hg_gam₁, hg_eq, inv_inv, gScale_smul hψStar_pos.ne', mul_comm _ ψStar,
        exponentialPDFReal_scale hψStar_pos]
    · dsimp only [g_lin]
      rw [hg_gam₀, hg_eq, gScale_inv_smul hψStar_pos.ne', mul_comm _ ψStar⁻¹,
        exponentialPDFReal_scale (inv_pos.mpr hψStar_pos), div_eq_inv_mul]
  have hfT_meas : StronglyMeasurable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦
      exponentialPDFReal (g_lin ψStar • q.2).1 q.1.1 *
        exponentialPDFReal ((g_lin ψStar)⁻¹ • q.2).1 q.1.2) := by
    dsimp only [g_lin]
    simp_rw [hg_gam₁, hg_gam₀, exponentialPDFReal_eq_ite]
    exact ((Measurable.ite (measurableSet_Ici.preimage measurable_fst.fst) (by fun_prop)
      measurable_const).mul (Measurable.ite (measurableSet_Ici.preimage measurable_fst.snd)
        (by fun_prop) measurable_const)).stronglyMeasurable
  have hlin_deriv : ∀ (ψ : ℝ) (lam : F) (t : ℝ × ℝ),
      HasDerivAt (fun ψ' ↦ ℓT_lin ψ' lam t) (deriv (fun ψ' ↦ ℓT ψ' lam t) ψStar) ψ :=
    fun ψ lam t ↦ by
      dsimp only [ℓT_lin]
      simpa using ((hasDerivAt_id ψ).sub_const ψStar).mul_const (deriv (fun ψ' ↦ ℓT ψ' lam t) ψStar)
  have hscore_eq : ∀ lam ∈ Λ, ∀ s : ℝ × ℝ,
      fderiv ℝ (fun ψ' ↦ ℓT ψ' lam (r₁ * s.1, r₀ * s.2)) ψStar =
        fderiv ℝ (fun ψ' ↦ ℓT_lin ψ' lam (gScale r₁ • s.1, gScale r₀ • s.2)) ψStar := by
    intro lam _ s
    simp_rw [gScale_smul hr₁.ne', gScale_smul hr₀.ne']
    rw [fderiv_scalar_eq_smul_one (hlin_deriv ψStar lam (r₁ * s.1, r₀ * s.2))]
    by_cases hd : DifferentiableAt ℝ (fun ψ' ↦ ℓT ψ' lam (r₁ * s.1, r₀ * s.2)) ψStar
    · rw [fderiv_scalar_eq_smul_one hd.hasDerivAt]
    · rw [fderiv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd,
        zero_smul]
  have hantisymT_lin : IsAntisymmetricScore g_lin
      (fun ψ lam' t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT_lin ψ' lam' (t₁, t₀)) ψ) := by
    rw [isAntisymmetricScore_iff]
    intro ψ lam' u₁ u₀
    dsimp only [g_lin]
    rw [(hlin_deriv ψ lam' _).deriv, (hlin_deriv ψ lam' _).deriv]
    exact (isAntisymmetricScore_iff _ _).mp hantisymT ⟨ψStar, hψStar_pos⟩ lam' u₁ u₀
  have hintT_lin : ∀ lam ∈ Λ, Integrable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦
      deriv (fun ψ' ↦ ℓT_lin ψ' lam q.1) ψStar *
        (exponentialPDFReal (g_lin ψStar • q.2).1 q.1.1 *
          exponentialPDFReal ((g_lin ψStar)⁻¹ • q.2).1 q.1.2))
      ((volume.prod volume).prod ν_true) := by
    intro lam hlam
    dsimp only [g_lin]
    simp_rw [fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦ (hlin_deriv ψStar lam q.1).deriv,
      hg_gam₁, hg_gam₀]
    exact hintT lam hlam
  rw [cwExpMinMeasure_def] at hderiv_lam hstrict hlim hderiv₀ hderivStar ⊢
  exact prophsymmetric_real ν_true (h₁ := gScale r₁) (h₀ := gScale r₀) (g := g_lin)
    (dh₁ := fun _ ↦ r₁) (dh₀ := fun _ ↦ r₀) (d₁ := fun _ ↦ ψStar) (d₀ := fun _ ↦ ψStar⁻¹)
    measurable_const measurable_const
    (fun s₁ ↦ by simp_rw [gScale_smul hr₁.ne']; exact hasDerivAt_const_mul_id r₁ s₁)
    (fun s₀ ↦ by simp_rw [gScale_smul hr₀.ne']; exact hasDerivAt_const_mul_id r₀ s₀) hΛ_open
    (fun γ s₁ ↦ by rw [abs_of_pos hr₁, hg_gam₁, gScale_smul hr₁.ne',
      exponentialPDFReal_scale hr₁, mul_assoc])
    (fun γ s₀ ↦ by rw [abs_of_pos hr₀, hg_gam₀, gScale_smul hr₀.ne',
      exponentialPDFReal_scale hr₀, mul_div_assoc])
    hsymT (fun γ u ↦ exponentialPDFReal_nonneg γ.2 u)
    (fun t₁ ↦ by dsimp only [g_lin]; rw [hg_eq, inv_inv]; simp_rw [gScale_smul hψStar_pos.ne']
                 exact hasDerivAt_const_mul_id ψStar t₁)
    (fun t₀ ↦ by dsimp only [g_lin]; rw [hg_eq]; simp_rw [gScale_inv_smul hψStar_pos.ne']
                 exact hasDerivAt_const_mul_id ψStar⁻¹ t₀)
    (fun _ ↦ abs_of_pos hψStar_pos)
    (fun _ ↦ abs_of_pos (inv_pos.mpr hψStar_pos))
    hscore_eq hantisymT_lin hfT_meas hintT_lin
    hderiv_lam hstrict hlim hψStar hderiv₀ hderivStar

/-- Unconditional consistency of the unbalanced Gamma-mixture fitted log-likelihood `cwExpMinLogLik`
under any true random-effects probability distribution `ν_true` on `{γ : ℝ // 0 < γ}`: for all
`ψ > 0` and `lam ∈ (0, ∞) × (0, ∞)`, `expectedScorePsi` vanishes if and only if `ψ = ψStar`, so
every score limit `(ψ₀, lam₀)` on `Ψ × Λ ⊆ (0, ∞) × ((0, ∞) × (0, ∞))` satisfies `ψ₀ = ψStar`. -/
theorem exCWV2_gammaFitted_consistent {r₀ r₁ ψStar : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hψStar : 0 < ψStar) (ν_true : Measure {γ : ℝ // 0 < γ}) [IsProbabilityMeasure ν_true]
    {Ψ : Set ℝ} {Λ : Set (ℝ × ℝ)} {ψ₀ : ℝ} {lam₀ : ℝ × ℝ}
    (hΨ : Ψ ⊆ Ioi 0) (hΛ : Λ ⊆ Ioi 0 ×ˢ Ioi 0)
    (hlim : IsScoreLimit (cwExpMinMeasure ν_true r₀ r₁ ψStar)
      (cwExpMinLogLik r₀ r₁) Ψ Λ ψ₀ lam₀) :
    (∀ ψ > 0, ∀ lam ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (cwExpMinLogLik r₀ r₁) ψ lam = 0 ↔ ψ = ψStar) ∧ ψ₀ = ψStar := by
  have hiff : ∀ ψ > 0, ∀ lam ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (cwExpMinLogLik r₀ r₁) ψ lam = 0 ↔ ψ = ψStar := by
    intro ψ hψ lam ⟨(hκ : 0 < lam.1), (hρ : 0 < lam.2)⟩
    let fS₁ : ℝ → {γ : ℝ // 0 < γ} → ℝ → ℝ := fun ψ' γ s₁ ↦ exponentialPDFReal (r₁ * ψ' * γ.1) s₁
    let fS₀ : ℝ → {γ : ℝ // 0 < γ} → ℝ → ℝ := fun ψ' γ s₀ ↦ exponentialPDFReal (r₀ * γ.1 / ψ') s₀
    let q : ℝ × ℝ → ℝ := fun s ↦ if 0 ≤ s.1 ∧ 0 ≤ s.2 then
      -(lam.1 + 2) * (r₁ * s.1 - r₀ * s.2 / ψ ^ 2) / (r₁ * s.1 * ψ + r₀ * s.2 / ψ + lam.2) else 0
    let M : ℝ := (lam.1 + 2) / ψ
    have hM_pos : 0 < M := by positivity
    have hq_meas : Measurable q := Measurable.ite ((measurableSet_Ici.preimage measurable_fst).inter
      (measurableSet_Ici.preimage measurable_snd)) (by fun_prop) measurable_const
    have hq_bound : ∀ s, ‖q s‖ ≤ M := fun s ↦ by
      dsimp only [q]; split_ifs with hs
      · rcases hs with ⟨hs₁, hs₂⟩; set D : ℝ := r₁ * s.1 * ψ + r₀ * s.2 / ψ + lam.2
        have hD : 0 < D := by positivity
        rw [Real.norm_eq_abs, neg_mul, neg_div, abs_neg, abs_div, abs_mul,
          abs_of_pos (by positivity : 0 < lam.1 + 2), abs_of_pos hD]
        have heq : (r₁ * s.1 - r₀ * s.2 / ψ ^ 2) * ψ = r₁ * s.1 * ψ - r₀ * s.2 / ψ := by
          field_simp [hψ.ne']
        have hpos₁ : 0 ≤ r₁ * s.1 * ψ := by positivity
        have hpos₀ : 0 ≤ r₀ * s.2 / ψ := by positivity
        have habs : |r₁ * s.1 - r₀ * s.2 / ψ ^ 2| ≤ D / ψ := abs_le.mpr
          ⟨by rw [← neg_div, div_le_iff₀ hψ, heq]; dsimp [D]; linarith,
           by rw [le_div_iff₀ hψ, heq]; dsimp [D]; linarith⟩
        exact ((div_le_div_iff_of_pos_right hD).mpr
          (mul_le_mul_of_nonneg_left habs (by positivity))).trans_eq
          (by dsimp [M]; field_simp [hD.ne'])
      · simp [hM_pos.le]
    have hfd_nonneg : ∀ s : ℝ × ℝ, 0 ≤ s.1 ∧ 0 ≤ s.2 →
        fderiv ℝ (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam s) ψ = q s • (1 : ℝ →L[ℝ] ℝ) := by
      rintro s ⟨hs₁, hs₂⟩; have hD : 0 < r₁ * s.1 * ψ + r₀ * s.2 / ψ + lam.2 := by positivity
      have hdD : HasDerivAt (fun x ↦ r₁ * s.1 * x + r₀ * s.2 / x + lam.2)
          (r₁ * s.1 - r₀ * s.2 / ψ ^ 2) ψ :=
        (((hasDerivAt_const_mul_id (r₁ * s.1) ψ).add ((hasDerivAt_const ψ (r₀ * s.2)).div
          (hasDerivAt_id' ψ) hψ.ne')).add_const lam.2).congr_deriv (by ring)
      refine fderiv_scalar_eq_smul_one ?_; dsimp only [cwExpMinLogLik_apply, q]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs₁, hs₂⟩ h]
      exact ((hasDerivAt_const ψ _).sub ((hdD.log hD.ne').const_mul (lam.1 + 2))).congr_deriv
        (by ring)
    let K : (ℝ × ℝ) × {γ : ℝ // 0 < γ} → ℝ := fun p ↦ fS₁ ψStar p.2 p.1.1 * fS₀ ψStar p.2 p.1.2
    have hK_meas : Measurable K := by
      dsimp only [K, fS₁, fS₀]; simp_rw [exponentialPDFReal_eq_ite]
      exact (Measurable.ite (measurableSet_Ici.preimage measurable_fst.fst) (by fun_prop)
        measurable_const).mul (Measurable.ite (measurableSet_Ici.preimage measurable_fst.snd)
          (by fun_prop) measurable_const)
    have hf_ae : ∀ r, AEMeasurable (exponentialPDF r) volume := fun r ↦ by
      rw [show exponentialPDF r = fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) from
        funext fun x ↦ by rw [exponentialPDF_eq, exponentialPDFReal_eq_ite]]
      exact (measurable_exponentialPDFReal r).ennreal_ofReal.aemeasurable
    have hK_int : Integrable K ((volume.prod volume).prod ν_true) := by
      refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm' _ hK_meas.eNorm]
      have hinner : ∀ γ : {γ : ℝ // 0 < γ},
          ∫⁻ s : ℝ × ℝ, ‖K (s, γ)‖ₑ ∂(volume.prod volume) = 1 := fun γ ↦ by
        have ha₁ := mul_pos (mul_pos hr₁ hψStar) γ.2; have ha₀ := div_pos (mul_pos hr₀ γ.2) hψStar
        rw [show (fun s : ℝ × ℝ ↦ ‖K (s, γ)‖ₑ) = fun s ↦
            exponentialPDF (r₁ * ψStar * γ.1) s.1 * exponentialPDF (r₀ * γ.1 / ψStar) s.2 by
          ext s; dsimp only [K, fS₁, fS₀]
          rw [exponentialPDF_eq, exponentialPDF_eq, ← exponentialPDFReal_eq_ite,
            ← exponentialPDFReal_eq_ite, Real.eNorm_eq_ofReal (mul_nonneg
              (exponentialPDFReal_nonneg ha₁ s.1) (exponentialPDFReal_nonneg ha₀ s.2)),
            ENNReal.ofReal_mul (exponentialPDFReal_nonneg ha₁ s.1)],
          lintegral_prod_mul (hf_ae _) (hf_ae _), lintegral_exponentialPDF_eq_one ha₁,
          lintegral_exponentialPDF_eq_one ha₀, mul_one]
      simp_rw [hinner]; simp
    have hm_meas : Measurable fun s : ℝ × ℝ ↦
        marginalPairDensity ν_true fS₁ fS₀ ψStar s.1 s.2 := by
      simp_rw [marginalPairDensity_def]
      exact hK_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hm_nonneg : ∀ s : ℝ × ℝ, 0 ≤ marginalPairDensity ν_true fS₁ fS₀ ψStar s.1 s.2 := fun s ↦
      marginalPairDensity_nonneg ν_true
        (fun γ ↦ exponentialPDFReal_nonneg (mul_pos (mul_pos hr₁ hψStar) γ.2) s.1)
        (fun γ ↦ exponentialPDFReal_nonneg (div_pos (mul_pos hr₀ γ.2) hψStar) s.2)
    have hKq_int : Integrable (fun p : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦ K p * q p.1)
        ((volume.prod volume).prod ν_true) := by
      refine (hK_int.mul_const M).mono'
        (hK_meas.mul (hq_meas.comp measurable_fst)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      have hKp := mul_nonneg (exponentialPDFReal_nonneg (mul_pos (mul_pos hr₁ hψStar) p.2.2) p.1.1)
        (exponentialPDFReal_nonneg (div_pos (mul_pos hr₀ p.2.2) hψStar) p.1.2)
      rw [norm_mul, Real.norm_of_nonneg hKp]; exact mul_le_mul_of_nonneg_left (hq_bound p.1) hKp
    have hscore_eq : expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (cwExpMinLogLik r₀ r₁) ψ lam =
        (∫ γ, (∫ s, K (s, γ) * q s ∂(volume.prod volume)) ∂ν_true) • (1 : ℝ →L[ℝ] ℝ) := by
      rw [expectedScorePsi_def, cwExpMinMeasure_def, marginalPairMeasure_eq_marginalPairMeasureOf,
        integral_marginalPairMeasureOf volume ν_true hm_meas.aemeasurable
          (Eventually.of_forall hm_nonneg)]
      simp_rw [show ∀ s : ℝ × ℝ, marginalPairDensity ν_true fS₁ fS₀ ψStar s.1 s.2 •
          fderiv ℝ (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam s) ψ =
          (∫ γ, K (s, γ) * q s ∂ν_true) • (1 : ℝ →L[ℝ] ℝ) from fun s ↦ by
        by_cases hs : 0 ≤ s.1 ∧ 0 ≤ s.2
        · rw [hfd_nonneg s hs, smul_smul, marginalPairDensity_def, ← integral_mul_const]
        · have hm0 : marginalPairDensity ν_true fS₁ fS₀ ψStar s.1 s.2 = 0 := by
            rw [marginalPairDensity_def]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun γ ↦ ?_)
            dsimp only [fS₁, fS₀]; rw [exponentialPDFReal_eq_ite, exponentialPDFReal_eq_ite]
            by_cases h1 : 0 ≤ s.1; · simp [h1, show ¬ 0 ≤ s.2 from fun h2 ↦ hs ⟨h1, h2⟩]
            · simp [h1]
          rw [hm0, zero_smul, show q s = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hs]; simp]
      rw [integral_smul_const, integral_integral_swap (f := fun s γ ↦ K (s, γ) * q s) hKq_int]
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    let μ₁ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
    let g : {γ : ℝ // 0 < γ} → ℝ × ℝ → ℝ := fun γ u ↦
      q ((r₁ * ψStar * γ.1)⁻¹ * u.1, (r₀ * γ.1 / ψStar)⁻¹ * u.2)
    have hinner_std : ∀ γ : {γ : ℝ // 0 < γ},
        ∫ s, K (s, γ) * q s ∂(volume.prod volume) = ∫ u, g γ u ∂μ₁ := fun γ ↦ by
      set a₁ : ℝ := r₁ * ψStar * γ.1; set a₀ : ℝ := r₀ * γ.1 / ψStar
      have ha₁ : 0 < a₁ := mul_pos (mul_pos hr₁ hψStar) γ.2
      have ha₀ : 0 < a₀ := div_pos (mul_pos hr₀ γ.2) hψStar
      have : IsProbabilityMeasure (expMeasure a₁) := isProbabilityMeasure_expMeasure ha₁
      have : IsProbabilityMeasure (expMeasure a₀) := isProbabilityMeasure_expMeasure ha₀
      have hq_exp : Integrable q ((expMeasure a₁).prod (expMeasure a₀)) :=
        Integrable.of_bound hq_meas.aestronglyMeasurable M (Eventually.of_forall hq_bound)
      have hKq_vol : Integrable (fun s : ℝ × ℝ ↦ K (s, γ) * q s) (volume.prod volume) := by
        have hi₁ : Integrable (exponentialPDFReal a₁) volume := by
          simpa using
            (TauCeti.Probability.integrable_expMeasure_iff ha₁).mp (integrable_const (1 : ℝ))
        have hi₀ : Integrable (exponentialPDFReal a₀) volume := by
          simpa using
            (TauCeti.Probability.integrable_expMeasure_iff ha₀).mp (integrable_const (1 : ℝ))
        refine ((hi₁.mul_prod hi₀).mul_const M).mono'
          (((measurable_exponentialPDFReal a₁).comp measurable_fst).mul
            ((measurable_exponentialPDFReal a₀).comp measurable_snd) |>.mul
              hq_meas).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
        have hKs := mul_nonneg (exponentialPDFReal_nonneg ha₁ s.1)
          (exponentialPDFReal_nonneg ha₀ s.2)
        dsimp only [K, fS₁, fS₀]; rw [norm_mul, Real.norm_of_nonneg hKs]
        exact mul_le_mul_of_nonneg_left (hq_bound s) hKs
      have hexp_eq : ∫ s, K (s, γ) * q s ∂(volume.prod volume) =
          ∫ s, q s ∂((expMeasure a₁).prod (expMeasure a₀)) := by
        rw [integral_prod _ hKq_vol, integral_prod _ hq_exp,
          TauCeti.Probability.integral_expMeasure_eq ha₁]
        refine integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_); dsimp only
        rw [TauCeti.Probability.integral_expMeasure_eq ha₀]
        simp only [K, fS₁, fS₀, a₁, a₀, smul_eq_mul, mul_assoc, ← integral_const_mul]
      have hmp : MeasurePreserving (Prod.map (a₁⁻¹ * ·) (a₀⁻¹ * ·)) μ₁
          ((expMeasure a₁).prod (expMeasure a₀)) :=
        ⟨(measurable_const_mul _).prodMap (measurable_const_mul _), by
          rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
            TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr ha₁),
            TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr ha₀)]
          simp [div_inv_eq_mul]⟩
      rw [hexp_eq, ← integral_comp_of_measurePreserving hmp hq_meas.aestronglyMeasurable]; rfl
    have hae_pos : ∀ᵐ u ∂μ₁, 0 < u.1 ∧ 0 < u.2 :=
      ((measurePreserving_fst (μ := expMeasure 1) (ν := expMeasure 1)).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1)).and
      ((measurePreserving_snd (μ := expMeasure 1) (ν := expMeasure 1)).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1))
    have hμ₁_pos : 0 < μ₁ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      rw [Measure.prod_prod, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 0]; simp
    set c : ℝ := ψ / ψStar; set ci : ℝ := c⁻¹
    have hc_pos : 0 < c := div_pos hψ hψStar; have hci_pos : 0 < ci := inv_pos.mpr hc_pos
    have hg_val : ∀ (γ : {γ : ℝ // 0 < γ}) (u : ℝ × ℝ), 0 ≤ u.1 ∧ 0 ≤ u.2 →
        g γ u = -M * (c * u.1 - ci * u.2) / (c * u.1 + ci * u.2 + γ.1 * lam.2) := by
      rintro γ u ⟨hu₁, hu₂⟩; have hγ : 0 < γ.1 := γ.2
      have hs : 0 ≤ (r₁ * ψStar * γ.1)⁻¹ * u.1 ∧ 0 ≤ (r₀ * γ.1 / ψStar)⁻¹ * u.2 :=
        ⟨by positivity, by positivity⟩
      dsimp only [g, q]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h,
        show r₁ * ((r₁ * ψStar * γ.1)⁻¹ * u.1) = c * u.1 / (ψ * γ.1) by
          dsimp [c]; field_simp [hr₁.ne', hψ.ne', hψStar.ne', hγ.ne'],
        show r₀ * ((r₀ * γ.1 / ψStar)⁻¹ * u.2) = ci * u.2 * ψ / γ.1 by
          dsimp [ci, c]; field_simp [hr₀.ne', hψ.ne', hψStar.ne', hγ.ne'],
        show -(lam.1 + 2) * (c * u.1 / (ψ * γ.1) - ci * u.2 * ψ / γ.1 / ψ ^ 2) =
          -M * (c * u.1 - ci * u.2) / γ.1 by dsimp [M]; field_simp [hψ.ne', hγ.ne'],
        show c * u.1 / (ψ * γ.1) * ψ + ci * u.2 * ψ / γ.1 / ψ + lam.2 =
          (c * u.1 + ci * u.2 + γ.1 * lam.2) / γ.1 by field_simp [hψ.ne', hγ.ne'],
        div_div_div_cancel_right₀ hγ.ne']
    have hsym_pt : ∀ (γ : {γ : ℝ // 0 < γ}) (u : ℝ × ℝ), 0 < u.1 ∧ 0 < u.2 →
        g γ u + g γ u.swap = -M * (c - ci) * ((2 * (c + ci) * u.1 * u.2 + γ.1 * lam.2 *
          (u.1 + u.2)) / ((c * u.1 + ci * u.2 + γ.1 * lam.2) *
            (c * u.2 + ci * u.1 + γ.1 * lam.2))) := by
      rintro γ u ⟨hu₁, hu₂⟩; have hγ : 0 < γ.1 := γ.2
      rw [hg_val γ u ⟨hu₁.le, hu₂.le⟩, hg_val γ u.swap ⟨hu₂.le, hu₁.le⟩]; dsimp only [Prod.swap]
      field_simp [(by positivity : 0 < c * u.1 + ci * u.2 + γ.1 * lam.2).ne',
        (by positivity : 0 < c * u.2 + ci * u.1 + γ.1 * lam.2).ne']; ring
    have hg_int : ∀ γ : {γ : ℝ // 0 < γ},
        Integrable (g γ) μ₁ ∧ Integrable (fun u : ℝ × ℝ ↦ g γ u.swap) μ₁ := fun γ ↦ by
      have hg_m : Measurable (g γ) := hq_meas.comp (by fun_prop)
      exact ⟨Integrable.of_bound hg_m.aestronglyMeasurable M
          (Eventually.of_forall fun _ ↦ hq_bound _),
        Integrable.of_bound (hg_m.comp measurable_swap).aestronglyMeasurable M
          (Eventually.of_forall fun _ ↦ hq_bound _)⟩
    have hsym_int : ∀ γ : {γ : ℝ // 0 < γ},
        ∫ u, g γ u ∂μ₁ = (1 / 2) * ∫ u, (g γ u + g γ u.swap) ∂μ₁ := fun γ ↦ by
      erw [integral_add (hg_int γ).1 (hg_int γ).2]
      rw [integral_prod_swap (μ := expMeasure 1) (ν := expMeasure 1) (g γ)]; ring
    have hone_ne : (1 : ℝ →L[ℝ] ℝ) ≠ 0 := fun h ↦
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h)
    rw [hscore_eq, smul_eq_zero, or_iff_left hone_ne]; simp_rw [hinner_std]
    have hint_outer : Integrable (fun γ ↦ ∫ u, g γ u ∂μ₁) ν_true := by
      simp_rw [← hinner_std]; exact hKq_int.swap.integral_prod_left
    constructor
    · intro hzero; by_contra hne
      have hdiff_ne : c - ci ≠ 0 := fun hsub ↦ hne (by
        have h1 : c = c⁻¹ := sub_eq_zero.mp hsub
        have hsq : c ^ 2 = 1 := by nlinarith [mul_inv_cancel₀ hc_pos.ne']
        exact (div_eq_one_iff_eq hψStar.ne').mp (by nlinarith : c = 1))
      have hsq_pos : 0 < (c - ci) ^ 2 := sq_pos_of_ne_zero hdiff_ne
      have hpos_γ : ∀ γ : {γ : ℝ // 0 < γ}, 0 < -2 * (c - ci) * ∫ u, g γ u ∂μ₁ := fun γ ↦ by
        rw [hsym_int γ, show -2 * (c - ci) * (1 / 2 * ∫ u, (g γ u + g γ u.swap) ∂μ₁) =
          -(c - ci) * ∫ u, (g γ u + g γ u.swap) ∂μ₁ by ring, ← integral_const_mul]
        have hpos_ae : ∀ u : ℝ × ℝ, 0 < u.1 ∧ 0 < u.2 → 0 < -(c - ci) * (g γ u + g γ u.swap) := by
          rintro u ⟨hu₁, hu₂⟩; rw [hsym_pt γ u ⟨hu₁, hu₂⟩]; have : 0 < γ.1 := γ.2
          have hw : 0 < (2 * (c + ci) * u.1 * u.2 + γ.1 * lam.2 * (u.1 + u.2)) /
              ((c * u.1 + ci * u.2 + γ.1 * lam.2) * (c * u.2 + ci * u.1 + γ.1 * lam.2)) := by
            positivity
          calc (0 : ℝ) < M * (c - ci) ^ 2 * _ := mul_pos (mul_pos hM_pos hsq_pos) hw
            _ = _ := by ring
        exact (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun u hu ↦ (hpos_ae u hu).le)
          (((hg_int γ).1.add (hg_int γ).2).const_mul _)).mpr
          (hμ₁_pos.trans_le (measure_mono fun u hu ↦ (hpos_ae u hu).ne'))
      have hpos_all : 0 < ∫ γ, (-2 * (c - ci) * ∫ u, g γ u ∂μ₁) ∂ν_true :=
        (integral_pos_iff_support_of_nonneg (fun γ ↦ (hpos_γ γ).le) (hint_outer.const_mul _)).mpr
          (by rw [show Function.support (fun γ ↦ -2 * (c - ci) * ∫ u, g γ u ∂μ₁) = Set.univ from
            Set.eq_univ_of_forall fun γ ↦ (hpos_γ γ).ne']; simp)
      rw [integral_const_mul, hzero, mul_zero] at hpos_all; exact lt_irrefl 0 hpos_all
    · rintro rfl
      have hc1 : c - ci = 0 := by dsimp [ci, c]; rw [div_self hψ.ne', inv_one, sub_self]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun γ ↦ ?_)
      change ∫ u, g γ u ∂μ₁ = 0
      have hzero_g : (fun u : ℝ × ℝ ↦ g γ u + g γ u.swap) =ᵐ[μ₁] fun _ ↦ (0 : ℝ) :=
        hae_pos.mono fun u hu ↦ by dsimp only; rw [hsym_pt γ u hu, hc1]; ring
      rw [hsym_int γ, integral_congr_ae hzero_g]
      simp
  rcases (isScoreLimit_iff _ _ _ _ _ _).mp hlim with ⟨hψ₀_mem, hlam₀_mem, hscore₀, _⟩
  exact ⟨hiff, (hiff ψ₀ (hΨ hψ₀_mem) lam₀ (hΛ hlam₀_mem)).mp hscore₀⟩

private lemma cwExpMinMeasure_dirac_one {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) :
    cwExpMinMeasure (Measure.dirac ⟨1, one_pos⟩) r₀ r₁ 1 =
      (expMeasure r₁).prod (expMeasure r₀) := by
  ext S hS
  rw [cwExpMinMeasure_def, marginalPairMeasure_def, withDensity_apply _ hS]
  have hm₁ : Measurable (exponentialPDF r₁) := by
    rw [show exponentialPDF r₁ = fun x ↦ ENNReal.ofReal (exponentialPDFReal r₁ x) from
      funext fun x ↦ by rw [exponentialPDF_eq, exponentialPDFReal_eq_ite]]
    exact (measurable_exponentialPDFReal r₁).ennreal_ofReal
  have hm₀ : Measurable (exponentialPDF r₀) := by
    rw [show exponentialPDF r₀ = fun x ↦ ENNReal.ofReal (exponentialPDFReal r₀ x) from
      funext fun x ↦ by rw [exponentialPDF_eq, exponentialPDFReal_eq_ite]]
    exact (measurable_exponentialPDFReal r₀).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.expMeasure_eq_withDensity, prod_withDensity hm₁ hm₀, withDensity_apply _ hS]
  refine setLIntegral_congr_fun hS fun s _ ↦ ?_
  simp only [marginalPairDensity_def, integral_dirac, mul_one, div_one,
    exponentialPDF_eq, ← exponentialPDFReal_eq_ite,
    ENNReal.ofReal_mul (exponentialPDFReal_nonneg hr₁ s.1)]

private noncomputable def cwScaleEquiv {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  ((Homeomorph.mulLeft₀ r₁ hr₁.ne').prodCongr (Homeomorph.mulLeft₀ r₀ hr₀.ne')).toMeasurableEquiv

private lemma cwScaleEquiv_apply {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (s : ℝ × ℝ) :
    cwScaleEquiv hr₀ hr₁ s = (r₁ * s.1, r₀ * s.2) := rfl

private lemma cwExpMinMeasure_map_scale {r₀ r₁ ψStar : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hψStar : 0 < ψStar) (ν_true : Measure {γ : ℝ // 0 < γ}) [SFinite ν_true] :
    (cwExpMinMeasure ν_true r₀ r₁ ψStar).map (cwScaleEquiv hr₀ hr₁) =
      marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar := by
  have : MeasurableConstSMul ℝˣ ℝ := ⟨fun u ↦ measurable_const_mul (u : ℝ)⟩
  have hmap : ∀ {r : ℝ} (hr : 0 < r),
      (volume.withDensity fun s ↦ ENNReal.ofReal r).map (gScale r • ·) = volume := fun {r} hr ↦ by
    have h := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1) MeasurableSet.univ
      (fun x _ ↦ by
        simp_rw [gScale_smul hr.ne']
        exact (hasDerivAt_const_mul_id r x).hasDerivWithinAt)
      (MulAction.bijective (gScale r)).injective.injOn
    have himg : (fun s : ℝ ↦ gScale r • s) '' Set.univ = Set.univ :=
      Set.image_univ.trans (MulAction.bijective (gScale r)).surjective.range_eq
    simpa only [Measure.restrict_univ, Pi.one_apply, mul_one, himg, withDensity_one,
      abs_of_pos hr] using h
  have hmT_meas : Measurable (fun t : ℝ × ℝ ↦ marginalPairDensity ν_true
      (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
      (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar t.1 t.2) := by
    simp only [marginalPairDensity_def]
    have hm_joint : StronglyMeasurable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦
        expPosPDF (gExpRate ψStar • q.2) q.1.1 *
          expPosPDF ((gExpRate ψStar)⁻¹ • q.2) q.1.2) := by
      simp_rw [expPosPDF_def, gExpRate_smul_posRate_coe hψStar,
        gExpRate_inv_smul_posRate_coe hψStar, exponentialPDFReal_eq_ite]
      exact ((Measurable.ite (measurableSet_Ici.preimage measurable_fst.fst) (by fun_prop)
        measurable_const).mul (Measurable.ite (measurableSet_Ici.preimage measurable_fst.snd)
          (by fun_prop) measurable_const)).stronglyMeasurable
    exact hm_joint.integral_prod_right'.measurable
  have he_coe : (⇑(cwScaleEquiv hr₀ hr₁) : ℝ × ℝ → ℝ × ℝ) =
      Prod.map (gScale r₁ • ·) (gScale r₀ • ·) := by
    ext s <;> simp [cwScaleEquiv, gScale_smul hr₁.ne', gScale_smul hr₀.ne']
  rw [he_coe, cwExpMinMeasure_def, marginalPairMeasure_eq_marginalPairMeasureOf,
    marginalPairMeasure_eq_marginalPairMeasureOf]
  exact marginalPairMeasureOf_map_rescaled volume ν_true (fun _ ↦ hr₁.le) (fun _ ↦ hr₀.le)
    measurable_const measurable_const (hmap hr₁) (hmap hr₀)
    (fun γ s₁ ↦ by
      rw [expPosPDF_def, gExpRate_smul_posRate_coe hψStar, gScale_smul hr₁.ne',
        exponentialPDFReal_scale hr₁, mul_assoc])
    (fun γ s₀ ↦ by
      rw [expPosPDF_def, gExpRate_inv_smul_posRate_coe hψStar, gScale_smul hr₀.ne',
        exponentialPDFReal_scale hr₀, mul_div_assoc])
    hmT_meas

/-- Concrete non-vacuous witness instantiating `exCWV2_prophsymmetric`: under `ν_true = dirac 1`,
`r₀ = 2`, `r₁ = 3`, `ψStar = 1`, `lam₀ = 0`, and `ℓT ψ lam (t₁, t₀) = -(t₁ * ψ + t₀ / ψ) - lam²`,
all hypotheses of `exCWV2_prophsymmetric` (including `{ψ : ℝ // 0 < ψ}` score antisymmetry and
strict concavity on `(0, ∞) × ℝ`) hold jointly and yield `ψ₀ = 1`. -/
theorem exCWV2_prophsymmetric_strictConcave_witness :
    let ν_true : Measure {γ : ℝ // 0 < γ} := Measure.dirac ⟨1, one_pos⟩
    let ℓT : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun ψ lam t ↦ -(t.1 * ψ + t.2 / ψ) - lam ^ 2
    let μ_S := cwExpMinMeasure ν_true 2 3 1
    let ℓS : ℝ → ℝ → (ℝ × ℝ) → ℝ := fun ψ lam s ↦ ℓT ψ lam (3 * s.1, 2 * s.2)
    IsAntisymmetricScore (fun ψ : {ψ : ℝ // 0 < ψ} ↦ cwExpRateGroup ψ.1)
      (fun ψ lam t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT ψ' lam (t₁, t₀)) ψ.1) ∧
    StrictConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ ∫ s, ℓS p.1 p.2 s ∂μ_S) ∧
    IsScoreLimit μ_S ℓS (Ioi 0) Set.univ 1 0 ∧
    IsLocalMOrthogonalPsi μ_S ℓS 1 Set.univ ∧
    (∀ lam ∈ (Set.univ : Set ℝ), expectedScorePsi μ_S ℓS 1 lam = 0) := by
  intro ν_true ℓT μ_S ℓS
  have hhr₀ : (0 : ℝ) < 2 := by norm_num
  have hhr₁ : (0 : ℝ) < 3 := by norm_num
  have : IsProbabilityMeasure (expMeasure (2 : ℝ)) := isProbabilityMeasure_expMeasure hhr₀
  have : IsProbabilityMeasure (expMeasure (3 : ℝ)) := isProbabilityMeasure_expMeasure hhr₁
  have hmp : μ_S = (expMeasure 3).prod (expMeasure 2) := cwExpMinMeasure_dirac_one hhr₁
  have : IsProbabilityMeasure μ_S := by rw [hmp]; infer_instance
  have hderiv_ℓT : ∀ {ψ : ℝ} (hψ : ψ ≠ 0) (lam : ℝ) (t : ℝ × ℝ),
      HasDerivAt (fun ψ' ↦ ℓT ψ' lam t) (-(t.1 - t.2 / ψ ^ 2)) ψ := fun {ψ} hψ lam t ↦ by
    dsimp only [ℓT]
    have h1 : HasDerivAt (fun ψ' ↦ t.1 * ψ') t.1 ψ :=
      ((hasDerivAt_id' ψ).const_mul t.1).congr_deriv (mul_one t.1)
    have h2 : HasDerivAt (fun ψ' ↦ t.2 / ψ') ((0 * ψ - t.2 * 1) / ψ ^ 2) ψ :=
      (hasDerivAt_const ψ t.2).fun_div (hasDerivAt_id' ψ) hψ
    exact ((h1.fun_add h2).fun_neg.fun_sub (hasDerivAt_const ψ (lam ^ 2))).congr_deriv
      (by ring)
  have hantisymT : IsAntisymmetricScore (fun ψ : {ψ : ℝ // 0 < ψ} ↦ cwExpRateGroup ψ.1)
      (fun ψ lam t₁ t₀ ↦ deriv (fun ψ' ↦ ℓT ψ' lam (t₁, t₀)) ψ.1) := by
    rw [isAntisymmetricScore_iff]; intro ψ lam u₁ u₀
    have hg : cwExpRateGroup ψ.1 = (gScale ψ.1)⁻¹ := by
      rw [cwExpRateGroup_def, ite_eq_left_iff.mpr fun h ↦ absurd ψ.2 h]
    simp_rw [hg, inv_inv, gScale_inv_smul ψ.2.ne', gScale_smul ψ.2.ne',
      (hderiv_ℓT ψ.2.ne' lam _).deriv]
    field_simp [ψ.2.ne']; ring
  have hintT : ∀ lam ∈ (Set.univ : Set ℝ), Integrable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦
      deriv (fun ψ' ↦ ℓT ψ' lam q.1) 1 *
        (exponentialPDFReal (1 * q.2.1) q.1.1 * exponentialPDFReal (q.2.1 / 1) q.1.2))
      ((volume.prod volume).prod ν_true) := fun lam _ ↦ by
    have hmeas : Measurable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦
        deriv (fun ψ' ↦ ℓT ψ' lam q.1) 1 *
          (exponentialPDFReal (1 * q.2.1) q.1.1 * exponentialPDFReal (q.2.1 / 1) q.1.2)) := by
      simp_rw [fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦ (hderiv_ℓT one_ne_zero lam q.1).deriv,
        exponentialPDFReal_eq_ite]
      have hq1 : Measurable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦ q.1.1) :=
        measurable_fst.comp measurable_fst
      have hq2 : Measurable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦ q.1.2) :=
        measurable_snd.comp measurable_fst
      have hg : Measurable (fun q : (ℝ × ℝ) × {γ : ℝ // 0 < γ} ↦ q.2.1) :=
        continuous_subtype_val.measurable.comp measurable_snd
      exact ((hq1.sub (hq2.div_const _)).neg).mul
        ((Measurable.ite (measurableSet_Ici.preimage hq1)
            ((hg.const_mul 1).mul (((hg.const_mul 1).mul hq1).neg.exp)) measurable_const).mul
          (Measurable.ite (measurableSet_Ici.preimage hq2)
            ((hg.div_const 1).mul (((hg.div_const 1).mul hq2).neg.exp)) measurable_const))
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun γ ↦ ?_, integrable_dirac eNorm_lt_top⟩
    have : IsProbabilityMeasure (expMeasure (1 * γ.1)) :=
      isProbabilityMeasure_expMeasure (mul_pos one_pos γ.2)
    have : IsProbabilityMeasure (expMeasure (γ.1 / 1)) :=
      isProbabilityMeasure_expMeasure (div_pos γ.2 one_pos)
    have hf1 : Integrable (exponentialPDFReal (1 * γ.1)) volume := by
      simpa using (TauCeti.Probability.integrable_expMeasure_iff (mul_pos one_pos γ.2)).mp
        (integrable_const (1 : ℝ))
    have hf0 : Integrable (exponentialPDFReal (γ.1 / 1)) volume := by
      simpa using (TauCeti.Probability.integrable_expMeasure_iff (div_pos γ.2 one_pos)).mp
        (integrable_const (1 : ℝ))
    have hx1 : Integrable (fun x ↦ x * exponentialPDFReal (1 * γ.1) x) volume := by
      simpa [smul_eq_mul, mul_comm] using (TauCeti.Probability.integrable_expMeasure_iff
        (mul_pos one_pos γ.2)).mp
        ((TauCeti.Probability.memLp_id_expMeasure (mul_pos one_pos γ.2)).integrable one_le_two)
    have hx0 : Integrable (fun x ↦ x * exponentialPDFReal (γ.1 / 1) x) volume := by
      simpa [smul_eq_mul, mul_comm] using (TauCeti.Probability.integrable_expMeasure_iff
        (div_pos γ.2 one_pos)).mp
        ((TauCeti.Probability.memLp_id_expMeasure (div_pos γ.2 one_pos)).integrable one_le_two)
    refine ((hx1.mul_prod hf0).sub (hf1.mul_prod hx0)).neg.congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [(hderiv_ℓT one_ne_zero lam t).deriv]; simp; ring
  have hint_prod_id1 : Integrable (fun s : ℝ × ℝ ↦ s.1) ((expMeasure 3).prod (expMeasure 2)) :=
    ((TauCeti.Probability.memLp_id_expMeasure hhr₁).integrable one_le_two).comp_fst
      (ν := expMeasure 2)
  have hint_prod_id2 : Integrable (fun s : ℝ × ℝ ↦ s.2) ((expMeasure 3).prod (expMeasure 2)) :=
    ((TauCeti.Probability.memLp_id_expMeasure hhr₀).integrable one_le_two).comp_snd
      (μ := expMeasure 3)
  have hint_s1 : Integrable (fun s : ℝ × ℝ ↦ 3 * s.1) μ_S := by
    rw [hmp]; exact hint_prod_id1.const_mul 3
  have hint_s2 : Integrable (fun s : ℝ × ℝ ↦ 2 * s.2) μ_S := by
    rw [hmp]; exact hint_prod_id2.const_mul 2
  have hmean_s1 : ∫ s, (3 * s.1) ∂μ_S = 1 := by
    rw [hmp, integral_const_mul, integral_prod _ hint_prod_id1]
    simp [TauCeti.Probability.integral_id_expMeasure hhr₁, hhr₁.ne']
  have hmean_s2 : ∫ s, (2 * s.2) ∂μ_S = 1 := by
    rw [hmp, integral_const_mul, integral_prod _ hint_prod_id2]
    simp [TauCeti.Probability.integral_id_expMeasure hhr₀, hhr₀.ne']
  have hobj_eq : ∀ ψ lam : ℝ, ∫ s, ℓS ψ lam s ∂μ_S = -(ψ + ψ⁻¹) - lam ^ 2 := fun ψ lam ↦ by
    dsimp only [ℓS, ℓT]
    have hf1 : Integrable (fun s : ℝ × ℝ ↦ 3 * s.1 * ψ + 2 * s.2 / ψ) μ_S :=
      (hint_s1.mul_const ψ).add (hint_s2.div_const ψ)
    calc ∫ s, (-(3 * s.1 * ψ + 2 * s.2 / ψ) - lam ^ 2) ∂μ_S
        = (∫ s, -(3 * s.1 * ψ + 2 * s.2 / ψ) ∂μ_S) - ∫ _ : ℝ × ℝ, lam ^ 2 ∂μ_S :=
          integral_sub hf1.neg (integrable_const (lam ^ 2))
      _ = -(∫ s, (3 * s.1 * ψ + 2 * s.2 / ψ) ∂μ_S) - lam ^ 2 := by
          rw [integral_neg, integral_const]; simp
      _ = -(ψ + ψ⁻¹) - lam ^ 2 := by
          rw [integral_add (hint_s1.mul_const ψ) (hint_s2.div_const ψ),
            integral_mul_const, integral_div, hmean_s1, hmean_s2]; ring
  have hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ ∫ s, ℓS p.1 p.2 s ∂μ_S) := by
    refine ⟨(convex_Ioi 0).prod convex_univ, fun p₁ hp₁ p₂ hp₂ hne a b ha hb hab ↦ ?_⟩
    dsimp only; rw [hobj_eq, hobj_eq, hobj_eq]
    have hψ₁ : 0 < p₁.1 := hp₁.1
    have hψ₂ : 0 < p₂.1 := hp₂.1
    have hhab_sq : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    have hinv_le : (a * p₁.1 + b * p₂.1)⁻¹ ≤ a * p₁.1⁻¹ + b * p₂.1⁻¹ := by
      have hden : 0 < (a * p₁.1 + b * p₂.1) * p₁.1 * p₂.1 := by positivity
      rw [← sub_nonneg, show a * p₁.1⁻¹ + b * p₂.1⁻¹ - (a * p₁.1 + b * p₂.1)⁻¹ =
          a * b * (p₁.1 - p₂.1) ^ 2 / ((a * p₁.1 + b * p₂.1) * p₁.1 * p₂.1) by
        field_simp [hψ₁.ne', hψ₂.ne', (by positivity : a * p₁.1 + b * p₂.1 ≠ 0)]
        rw [← one_mul (p₁.1 * p₂.1), ← hhab_sq]; ring]
      positivity
    have hsq_le : (a * p₁.2 + b * p₂.2) ^ 2 ≤ a * p₁.2 ^ 2 + b * p₂.2 ^ 2 := by
      have heq : a * p₁.2 ^ 2 + b * p₂.2 ^ 2 - (a * p₁.2 + b * p₂.2) ^ 2 =
          a * b * (p₁.2 - p₂.2) ^ 2 := by
        rw [← one_mul (a * p₁.2 ^ 2 + b * p₂.2 ^ 2), ← hab]; ring
      nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (p₁.2 - p₂.2))]
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext h1 h)
      have hsq_lt : (a * p₁.2 + b * p₂.2) ^ 2 < a * p₁.2 ^ 2 + b * p₂.2 ^ 2 := by
        have heq : a * p₁.2 ^ 2 + b * p₂.2 ^ 2 - (a * p₁.2 + b * p₂.2) ^ 2 =
            a * b * (p₁.2 - p₂.2) ^ 2 := by
          rw [← one_mul (a * p₁.2 ^ 2 + b * p₂.2 ^ 2), ← hab]; ring
        have hpos : 0 < a * b * (p₁.2 - p₂.2) ^ 2 :=
          mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))
        linarith
      nlinarith [hab]
    · have hinv_lt : (a * p₁.1 + b * p₂.1)⁻¹ < a * p₁.1⁻¹ + b * p₂.1⁻¹ := by
        have hden : 0 < (a * p₁.1 + b * p₂.1) * p₁.1 * p₂.1 := by positivity
        rw [← sub_pos, show a * p₁.1⁻¹ + b * p₂.1⁻¹ - (a * p₁.1 + b * p₂.1)⁻¹ =
            a * b * (p₁.1 - p₂.1) ^ 2 / ((a * p₁.1 + b * p₂.1) * p₁.1 * p₂.1) by
          field_simp [hψ₁.ne', hψ₂.ne', (by positivity : a * p₁.1 + b * p₂.1 ≠ 0)]
          calc (a * p₂.1 + p₁.1 * b) * (a * p₁.1 + b * p₂.1) - p₁.1 * p₂.1 =
                (a * p₂.1 + p₁.1 * b) * (a * p₁.1 + b * p₂.1) -
                  (a + b) ^ 2 * (p₁.1 * p₂.1) := by rw [hhab_sq, one_mul]
            _ = a * b * (p₁.1 - p₂.1) ^ 2 := by ring]
        exact div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))) hden
      nlinarith [hab]
  have hscore_psi : ∀ ψ lam : ℝ, ψ ≠ 0 →
      expectedScorePsi μ_S ℓS ψ lam = (-(1 - ψ⁻¹ ^ 2)) • (1 : ℝ →L[ℝ] ℝ) := by
    intro ψ lam hψ
    rw [expectedScorePsi_def]; dsimp only [ℓS]
    simp_rw [fun s : ℝ × ℝ ↦ fderiv_scalar_eq_smul_one (hderiv_ℓT hψ lam (3 * s.1, 2 * s.2))]
    rw [integral_smul_const (fun s : ℝ × ℝ ↦ -(3 * s.1 - 2 * s.2 / ψ ^ 2)) (1 : ℝ →L[ℝ] ℝ),
      integral_neg, integral_sub hint_s1 (hint_s2.div_const (ψ ^ 2)), integral_div,
      hmean_s1, hmean_s2, inv_pow, one_div]
  have hscore_lam : ∀ ψ lam : ℝ,
      expectedScoreLambda μ_S ℓS ψ lam = (-2 * lam) • (1 : ℝ →L[ℝ] ℝ) := fun ψ lam ↦ by
    rw [expectedScoreLambda_def]
    have hfd : ∀ s : ℝ × ℝ, fderiv ℝ (fun lam' ↦ ℓS ψ lam' s) lam = (-2 * lam) • (1 : ℝ →L[ℝ] ℝ) :=
      fun s ↦ fderiv_scalar_eq_smul_one
        (((hasDerivAt_const lam _).fun_sub ((hasDerivAt_id' lam).fun_pow 2)).congr_deriv (by ring))
    simp_rw [hfd]; rw [integral_const]; simp
  have hlim : IsScoreLimit μ_S ℓS (Ioi 0) Set.univ 1 0 := by
    rw [isScoreLimit_iff]
    refine ⟨one_pos, mem_univ 0, ?_, ?_⟩
    · rw [hscore_psi 1 0 one_ne_zero]; norm_num
    · rw [hscore_lam 1 0]; norm_num
  have hderiv_psi : ∀ ψ lam : ℝ, ψ ≠ 0 → HasFDerivAt (fun ψ' ↦ ∫ s, ℓS ψ' lam s ∂μ_S)
      (expectedScorePsi μ_S ℓS ψ lam) ψ := fun ψ lam hψ ↦ by
    have hev : (fun ψ' : ℝ ↦ ∫ s, ℓS ψ' lam s ∂μ_S) =ᶠ[𝓝 ψ] fun ψ' ↦ -(ψ' + ψ'⁻¹) - lam ^ 2 :=
      Eventually.of_forall fun ψ' ↦ hobj_eq ψ' lam
    rw [hscore_psi ψ lam hψ]
    have hd : HasDerivAt (fun ψ' : ℝ ↦ -(ψ' + ψ'⁻¹) - lam ^ 2) (-(1 - ψ⁻¹ ^ 2)) ψ :=
      (((hasDerivAt_id' ψ).fun_add (hasDerivAt_inv hψ)).fun_neg.fun_sub
        (hasDerivAt_const ψ (lam ^ 2))).congr_deriv (by ring)
    rw [show (-(1 - ψ⁻¹ ^ 2)) • (1 : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.toSpanSingleton ℝ (-(1 - ψ⁻¹ ^ 2)) from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]]
    exact hd.hasFDerivAt.congr_of_eventuallyEq hev
  have hderiv_lam : ∀ lam ∈ (Set.univ : Set ℝ), HasFDerivAt
      (fun lam' ↦ expectedScorePsi μ_S ℓS 1 lam') (expectedCrossDeriv μ_S ℓS 1 lam) lam := by
    intro lam _
    have hconst : (fun lam' ↦ expectedScorePsi μ_S ℓS 1 lam') = fun _ ↦ (0 : ℝ →L[ℝ] ℝ) := by
      funext lam'; rw [hscore_psi 1 lam' one_ne_zero]; simp
    have hcd : expectedCrossDeriv μ_S ℓS 1 lam = 0 := by
      have hfd2 : ∀ s : ℝ × ℝ,
          fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓS ψ' lam' s) 1) lam = 0 := fun s ↦ by
        dsimp only [ℓS]
        simp_rw [fun lam' : ℝ ↦
          fderiv_scalar_eq_smul_one (hderiv_ℓT one_ne_zero lam' (3 * s.1, 2 * s.2))]
        exact (hasFDerivAt_const _ lam).fderiv
      rw [expectedCrossDeriv_def]; simp_rw [hfd2]; simp
    rw [hconst, hcd]
    exact hasFDerivAt_const _ lam
  have hmain := exCWV2_prophsymmetric hhr₀ hhr₁ ν_true (Ψ := Ioi 0) (Λ := Set.univ)
    (ψ₀ := 1) (lam₀ := 0) one_pos isOpen_univ hantisymT hintT hderiv_lam hstrict hlim one_pos
    (hderiv_psi 1 0 one_ne_zero) (hderiv_psi 1 0 one_ne_zero)
  exact ⟨hantisymT, hstrict, hlim, hmain.1, hmain.2.1⟩

/-- `cwExpMinLogLik 1 1` fails global `cwExpRateGroup`-antisymmetry when quantified over all
`ψ : ℝ` (including `ψ ≤ 0`), e.g. at `ψ = -2`, `lam = (1, 1)`, `u₁ = 1`, `u₀ = 4`. -/
theorem not_isAntisymmetricScore_cwExpMinLogLik_all :
    ¬ IsAntisymmetricScore cwExpRateGroup
      (fun ψ lam t₁ t₀ ↦ deriv (fun ψ' ↦ cwExpMinLogLik 1 1 ψ' lam (t₁, t₀)) ψ) := by
  rw [isAntisymmetricScore_iff]; intro h
  have hsp := h (-2) ((1 : ℝ), (1 : ℝ)) 1 4
  have hg : cwExpRateGroup (-2) = 1 := by
    rw [cwExpRateGroup_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
  simp only [hg, inv_one, one_smul] at hsp
  have hlhs : HasDerivAt (fun ψ' ↦ cwExpMinLogLik 1 1 ψ' (1, 1) (1, 4)) 0 (-2) := by
    have hd : HasDerivAt (fun ψ' : ℝ ↦ 1 * 1 * ψ' + 1 * 4 / ψ' + 1)
        (1 * 1 + (0 * (-2 : ℝ) - 1 * 4 * 1) / (-2 : ℝ) ^ 2 + 0) (-2) :=
      ((((hasDerivAt_id' (-2 : ℝ)).const_mul (1 * 1)).congr_deriv (mul_one _)).fun_add
        ((hasDerivAt_const (-2 : ℝ) (1 * 4 : ℝ)).fun_div (hasDerivAt_id' (-2 : ℝ))
          (by norm_num))).fun_add (hasDerivAt_const (-2 : ℝ) 1)
    have hlog := (hd.log (by norm_num : (1 * 1 * (-2 : ℝ) + 1 * 4 / (-2) + 1) ≠ 0)).const_mul
      ((1 : ℝ) + 2)
    exact ((hasDerivAt_const (-2 : ℝ) _).fun_sub hlog).congr_deriv (by norm_num)
  have hrhs : HasDerivAt (fun ψ' ↦ cwExpMinLogLik 1 1 ψ' (1, 1) (4, 1)) (3 / 2) (-2) := by
    have hd : HasDerivAt (fun ψ' : ℝ ↦ 1 * 4 * ψ' + 1 * 1 / ψ' + 1)
        (1 * 4 + (0 * (-2 : ℝ) - 1 * 1 * 1) / (-2 : ℝ) ^ 2 + 0) (-2) :=
      ((((hasDerivAt_id' (-2 : ℝ)).const_mul (1 * 4)).congr_deriv (mul_one _)).fun_add
        ((hasDerivAt_const (-2 : ℝ) (1 * 1 : ℝ)).fun_div (hasDerivAt_id' (-2 : ℝ))
          (by norm_num))).fun_add (hasDerivAt_const (-2 : ℝ) 1)
    have hlog := (hd.log (by norm_num : (1 * 4 * (-2 : ℝ) + 1 * 1 / (-2) + 1) ≠ 0)).const_mul
      ((1 : ℝ) + 2)
    exact ((hasDerivAt_const (-2 : ℝ) _).fun_sub hlog).congr_deriv (by norm_num)
  rw [hlhs.deriv, hrhs.deriv] at hsp
  norm_num at hsp

/-- Exact reduction of `cwExpMinLogLik` to `expGammaFittedLogLik` under `(r₁ * s.1, r₀ * s.2)`
rescaling, up to the parameter-independent additive constant `Real.log (r₁ * r₀)`. -/
theorem cwExpMinLogLik_eq_expGammaFittedLogLik (r₀ r₁ ψ : ℝ) (lam s : ℝ × ℝ) :
    cwExpMinLogLik r₀ r₁ ψ lam s =
      expGammaFittedLogLik ψ (WithLp.toLp 2 ![lam.1, lam.2]) (r₁ * s.1, r₀ * s.2) +
        Real.log (r₁ * r₀) := by
  simp only [cwExpMinLogLik_apply, expGammaFittedLogLik_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Pointwise non-concavity of `cwExpMinLogLik` on `(0, ∞) × (0, ∞)²` for every `r₀ > 0`,
`r₁ > 0`, and nonnegative sufficient-statistic pair `(s₁, s₀)`. -/
theorem not_concaveOn_cwExpMinLogLik_pointwise {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    {s : ℝ × ℝ} (hs₁ : 0 ≤ s.1) (hs₂ : 0 ≤ s.2) :
    ¬ ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
      (fun p : ℝ × (ℝ × ℝ) ↦ cwExpMinLogLik r₀ r₁ p.1 p.2 s) := by
  intro hconc
  refine not_concaveOn_expGammaFittedLogLik_pointwise (y := (r₁ * s.1, r₀ * s.2))
    (mul_nonneg hr₁.le hs₁) (mul_nonneg hr₀.le hs₂) ?_
  refine ⟨(convex_Ioi 0).prod (fun x hx y hy a b ha hb hab ↦ ⟨?_, ?_⟩),
      fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.1) (mul_nonneg hb hy.1.le)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy.2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)
  have h1 : (p₁.1, (p₁.2 0, p₁.2 1)) ∈ Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ⟨hp₁.1, hp₁.2.1, hp₁.2.2⟩
  have h2 : (p₂.1, (p₂.2 0, p₂.2 1)) ∈ Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ⟨hp₂.1, hp₂.2.1, hp₂.2.2⟩
  have hineq := hconc.2 h1 h2 ha hb hab
  have htoLp : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 ![p.2 0, p.2 1] = p.2 := fun p ↦ by
    ext i; fin_cases i <;> simp
  have heq : (a • (p₁.1, (p₁.2 0, p₁.2 1)) + b • (p₂.1, (p₂.2 0, p₂.2 1))) =
      ((a • p₁ + b • p₂).1, ((a • p₁ + b • p₂).2 0, (a • p₁ + b • p₂).2 1)) := by
    ext <;> simp [smul_eq_mul]
  rw [heq] at hineq
  simp only [cwExpMinLogLik_eq_expGammaFittedLogLik, htoLp, smul_eq_mul] at hineq
  have hlog_sum : a * Real.log (r₁ * r₀) + b * Real.log (r₁ * r₀) = Real.log (r₁ * r₀) := by
    rw [← add_mul, hab, one_mul]
  dsimp only; simp only [smul_eq_mul]; linarith [hlog_sum]

/-- Failure of strict concavity of the expected `cwExpMinLogLik` on `(0, ∞) × (0, ∞)²` under
every true random-effects probability measure `ν_true` on `{γ : ℝ // 0 < γ}`, `r₀ > 0`, `r₁ > 0`,
and `ψStar > 0`. -/
theorem not_strictConcaveOn_cwExpMinLogLik {r₀ r₁ ψStar : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hψStar : 0 < ψStar) (ν_true : Measure {γ : ℝ // 0 < γ}) [IsProbabilityMeasure ν_true] :
    ¬ StrictConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
      (fun p : ℝ × (ℝ × ℝ) ↦
        ∫ s, cwExpMinLogLik r₀ r₁ p.1 p.2 s ∂cwExpMinMeasure ν_true r₀ r₁ ψStar) := by
  have he_map := cwExpMinMeasure_map_scale hr₀ hr₁ hψStar ν_true
  intro hstrict
  refine not_strictConcaveOn_expGammaFittedLogLik_rho_add_const ν_true hψStar
    (Real.log (r₁ * r₀)) ?_
  refine ⟨convex_Ioi 0, fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩
  have hint_eq : ∀ t : ℝ,
      (∫ y, (expGammaFittedLogLik 1 (WithLp.toLp 2 ![1, t]) y + Real.log (r₁ * r₀))
        ∂(marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
          (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar)) =
      ∫ s, cwExpMinLogLik r₀ r₁ 1 (1, t) s ∂cwExpMinMeasure ν_true r₀ r₁ ψStar := fun t ↦ by
    rw [← he_map, integral_map_equiv (cwScaleEquiv hr₀ hr₁)]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [cwScaleEquiv_apply, cwExpMinLogLik_eq_expGammaFittedLogLik]
  dsimp only
  simp_rw [hint_eq]
  have hp₁ : ((1 : ℝ), ((1 : ℝ), t₁)) ∈ Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ⟨one_pos, one_pos, ht₁⟩
  have hp₂ : ((1 : ℝ), ((1 : ℝ), t₂)) ∈ Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ⟨one_pos, one_pos, ht₂⟩
  have hp_ne : ((1 : ℝ), ((1 : ℝ), t₁)) ≠ ((1 : ℝ), ((1 : ℝ), t₂)) := fun heq ↦
    hne (congrArg (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) heq)
  have hmid : a • ((1 : ℝ), ((1 : ℝ), t₁)) + b • ((1 : ℝ), ((1 : ℝ), t₂)) =
      (1, (1, a • t₁ + b • t₂)) := by
    ext
    · simp [smul_eq_mul]; linarith
    · simp [smul_eq_mul]; linarith
    · simp
  have hineq := hstrict.2 hp₁ hp₂ hp_ne ha hb hab
  rwa [hmid] at hineq

/-- Local `m`-orthogonality `ψStar ⊥_m Λ` for `cwExpMinLogLik r₀ r₁` on `Λ = (0, ∞) × (0, ∞)`,
proved unconditionally without strict-concavity hypotheses via reduction to
`isLocalMOrthogonalPsi_expGammaFitted`. -/
theorem cwExpMinLogLik_isLocalMOrthogonalPsi {r₀ r₁ ψStar : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hψStar : 0 < ψStar) (ν_true : Measure {γ : ℝ // 0 < γ}) [IsProbabilityMeasure ν_true] :
    IsLocalMOrthogonalPsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
      (cwExpMinLogLik r₀ r₁) ψStar (Ioi 0 ×ˢ Ioi 0) := by
  rw [isLocalMOrthogonalPsi_iff]; intro lam ⟨hκ, hρ⟩
  rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
  let μ_pair := marginalPairMeasure ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
    (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar
  have he_map : (cwExpMinMeasure ν_true r₀ r₁ ψStar).map (cwScaleEquiv hr₀ hr₁) = μ_pair :=
    cwExpMinMeasure_map_scale hr₀ hr₁ hψStar ν_true
  let e_lin : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  let e_lam : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := e_lin.toContinuousLinearEquiv
  have hae_pair : ∀ᵐ y : ℝ × ℝ ∂μ_pair, 0 < y.1 ∧ 0 < y.2 :=
    ae_pos_marginalPairMeasure_expPosPDF ν_true hψStar
  have hae_S : ∀ᵐ s : ℝ × ℝ ∂cwExpMinMeasure ν_true r₀ r₁ ψStar, 0 < s.1 ∧ 0 < s.2 := by
    have hpre : ∀ᵐ s ∂cwExpMinMeasure ν_true r₀ r₁ ψStar,
        0 < (cwScaleEquiv hr₀ hr₁ s).1 ∧ 0 < (cwScaleEquiv hr₀ hr₁ s).2 := by
      rw [← he_map] at hae_pair
      exact ae_of_ae_map (cwScaleEquiv hr₀ hr₁).measurable.aemeasurable hae_pair
    filter_upwards [hpre] with s ⟨h1, h2⟩
    rw [cwScaleEquiv_apply] at h1 h2
    exact ⟨pos_of_mul_pos_right h1 hr₁.le, pos_of_mul_pos_right h2 hr₀.le⟩
  let G : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) → (ℝ →L[ℝ] ℝ) := fun y lam'' ↦
    fderiv ℝ (fun ψ' ↦ expGammaFittedLogLik ψ' lam'' y) ψStar
  have hG_diff : ∀ y : ℝ × ℝ, 0 < y.1 → 0 < y.2 → ∀ lam'' : EuclideanSpace ℝ (Fin 2),
      0 < lam'' 1 → DifferentiableAt ℝ (G y) lam'' := by
    intro y hy₁ hy₂ lam'' hlam1
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let d := y.1 - y.2 / ψStar ^ 2
    have hden_ne : y.1 * ψStar + y.2 / ψStar + lam'' 1 ≠ 0 := by positivity
    have hev : G y =ᶠ[𝓝 lam'']
        fun l ↦ ((-(p0 l + 2) * d) * (y.1 * ψStar + y.2 / ψStar + p1 l)⁻¹) •
          (1 : ℝ →L[ℝ] ℝ) := by
      filter_upwards [(isOpen_Ioi.preimage p1.continuous).mem_nhds hlam1] with l (hl1 : 0 < l 1)
      have hD : 0 < y.1 * ψStar + y.2 / ψStar + l 1 := by positivity
      have hdψ : HasDerivAt (fun ψ' ↦ expGammaFittedLogLik ψ' l y)
          (-(l 0 + 2) * d / (y.1 * ψStar + y.2 / ψStar + l 1)) ψStar := by
        have hdD : HasDerivAt (fun x ↦ y.1 * x + y.2 / x + l 1) d ψStar :=
          ((((hasDerivAt_id' ψStar).const_mul y.1).congr_deriv (mul_one y.1)).fun_add
            ((hasDerivAt_const ψStar y.2).fun_div (hasDerivAt_id' ψStar) hψStar.ne')).fun_add
              (hasDerivAt_const ψStar (l 1)) |>.congr_deriv (by dsimp [d]; ring)
        have hfn : (fun ψ' ↦ expGammaFittedLogLik ψ' l y) = fun ψ' ↦
            Real.log (Real.Gamma (l 0 + 2)) - Real.log (Real.Gamma (l 0)) +
              l 0 * Real.log (l 1) - (l 0 + 2) * Real.log (y.1 * ψ' + y.2 / ψ' + l 1) :=
          funext fun ψ' ↦ expGammaFittedLogLik_apply ψ' l y
        rw [hfn]
        exact ((hasDerivAt_const ψStar _).fun_sub
          ((hdD.log hD.ne').const_mul (l 0 + 2))).congr_deriv (by dsimp [d]; ring)
      dsimp only [G]; rw [fderiv_scalar_eq_smul_one hdψ]; congr 1
    have hA : DifferentiableAt ℝ (fun l ↦ -(p0 l + 2) * d) lam'' :=
      (((p0.differentiableAt.add_const 2).neg).mul_const d)
    have hB : DifferentiableAt ℝ (fun l ↦ (y.1 * ψStar + y.2 / ψStar + p1 l)⁻¹) lam'' :=
      (p1.differentiableAt.const_add _).inv hden_ne
    exact (((hA.mul hB).smul_const (1 : ℝ →L[ℝ] ℝ)).congr_of_eventuallyEq hev)
  have hchain : ∀ s : ℝ × ℝ, 0 < s.1 → 0 < s.2 →
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam' s) ψStar) lam =
        (fderiv ℝ (G (r₁ * s.1, r₀ * s.2)) (e_lam lam)).comp (e_lam : (ℝ × ℝ) →L[ℝ] _) := by
    intro s hs₁ hs₂
    have heq : (fun lam' ↦ fderiv ℝ (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam' s) ψStar) =
        (G (r₁ * s.1, r₀ * s.2)) ∘ e_lam := by
      funext lam'
      have hfn : (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam' s) = fun ψ' ↦
          expGammaFittedLogLik ψ' (e_lam lam') (r₁ * s.1, r₀ * s.2) + Real.log (r₁ * r₀) := by
        funext ψ'; exact cwExpMinLogLik_eq_expGammaFittedLogLik r₀ r₁ ψ' lam' s
      rw [hfn, fderiv_add_const]; rfl
    rw [heq]
    have hdiff_G := hG_diff (r₁ * s.1, r₀ * s.2) (mul_pos hr₁ hs₁) (mul_pos hr₀ hs₂)
      (e_lam lam) (by simpa [e_lam, e_lin] using hρ)
    exact (hdiff_G.hasFDerivAt.comp lam e_lam.hasFDerivAt).fderiv
  let Pre : (EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ →L[ℝ] ℝ)) ≃L[ℝ]
      ((ℝ × ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ)) :=
    { toFun := fun L ↦ L.comp (e_lam : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      invFun := fun M ↦ M.comp (e_lam.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ))
      map_add' := fun A B ↦ ContinuousLinearMap.add_comp _ _ _
      map_smul' := fun r A ↦ ContinuousLinearMap.smul_comp _ _ _
      left_inv := fun L ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
        simp
      right_inv := fun M ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
        simp
      continuous_toFun := (ContinuousLinearMap.precomp (ℝ →L[ℝ] ℝ)
        (e_lam : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ →L[ℝ] ℝ)) →L[ℝ] _).continuous
      continuous_invFun := (ContinuousLinearMap.precomp (ℝ →L[ℝ] ℝ)
        (e_lam.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) :
          ((ℝ × ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ)) →L[ℝ] _).continuous }
  rw [integral_congr_ae (hae_S.mono fun s ⟨hs₁, hs₂⟩ ↦ hchain s hs₁ hs₂)]
  change ∫ s, Pre (fderiv ℝ (G (cwScaleEquiv hr₀ hr₁ s)) (e_lam lam))
    ∂cwExpMinMeasure ν_true r₀ r₁ ψStar = 0
  rw [ContinuousLinearEquiv.integral_comp_comm Pre,
    ← integral_map_equiv (cwScaleEquiv hr₀ hr₁) (fun y ↦ fderiv ℝ (G y) (e_lam lam)),
    he_map]
  have horth_pair : expectedCrossDeriv μ_pair expGammaFittedLogLik ψStar (e_lam lam) = 0 := by
    have hloc := (isLocalMOrthogonalPsi_iff _ _ _ _).mp
      (isLocalMOrthogonalPsi_expGammaFitted ν_true hψStar) (e_lam lam)
      ⟨by simpa [e_lam, e_lin] using hκ, by simpa [e_lam, e_lin] using hρ⟩
    exact (isMOrthogonalAt_iff _ _ _ _).mp hloc
  rw [show (∫ y : ℝ × ℝ, fderiv ℝ (G y) (e_lam lam) ∂μ_pair) =
      expectedCrossDeriv μ_pair expGammaFittedLogLik ψStar (e_lam lam) from
    (expectedCrossDeriv_def _ _ _ _).symm, horth_pair, map_zero]

/-- Unconditional local `m`-orthogonality `ψStar ⊥_m Λ`, uniform `ψ`-score unbiasedness, and
score-limit consistency `ψ₀ = ψStar` for `cwExpMinLogLik r₀ r₁` on `(0, ∞) × (0, ∞)²`, without
the strict-concavity hypothesis invoked by `exCWV2_prophsymmetric`. -/
theorem cwExpMinLogLik_unbiased_and_orthog {r₀ r₁ ψStar : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hψStar : 0 < ψStar) (ν_true : Measure {γ : ℝ // 0 < γ}) [IsProbabilityMeasure ν_true] :
    IsLocalMOrthogonalPsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
      (cwExpMinLogLik r₀ r₁) ψStar (Ioi 0 ×ˢ Ioi 0) ∧
    (∀ lam ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      expectedScorePsi (cwExpMinMeasure ν_true r₀ r₁ ψStar)
        (cwExpMinLogLik r₀ r₁) ψStar lam = 0) ∧
    (∀ {Ψ : Set ℝ} {Λ : Set (ℝ × ℝ)} {ψ₀ : ℝ} {lam₀ : ℝ × ℝ},
      Ψ ⊆ Ioi 0 → Λ ⊆ Ioi 0 ×ˢ Ioi 0 →
      IsScoreLimit (cwExpMinMeasure ν_true r₀ r₁ ψStar) (cwExpMinLogLik r₀ r₁) Ψ Λ ψ₀ lam₀ →
      ψ₀ = ψStar) := by
  refine ⟨cwExpMinLogLik_isLocalMOrthogonalPsi hr₀ hr₁ hψStar ν_true, fun lam hlam ↦ ?_,
    fun hΨ hΛ hlim ↦ (exCWV2_gammaFitted_consistent hr₀ hr₁ hψStar ν_true hΨ hΛ hlim).2⟩
  have he_map := cwExpMinMeasure_map_scale hr₀ hr₁ hψStar ν_true
  let g : ℝ × ℝ → (ℝ →L[ℝ] ℝ) := fun y ↦
    fderiv ℝ (fun ψ' ↦ expGammaFittedLogLik ψ' (WithLp.toLp 2 ![lam.1, lam.2]) y) ψStar
  have hfd_eq : ∀ s : ℝ × ℝ,
      fderiv ℝ (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam s) ψStar =
        g (cwScaleEquiv hr₀ hr₁ s) := fun s ↦ by
    have hfn : (fun ψ' ↦ cwExpMinLogLik r₀ r₁ ψ' lam s) = fun ψ' ↦
        expGammaFittedLogLik ψ' (WithLp.toLp 2 ![lam.1, lam.2]) (cwScaleEquiv hr₀ hr₁ s) +
          Real.log (r₁ * r₀) := by
      funext ψ'; exact cwExpMinLogLik_eq_expGammaFittedLogLik r₀ r₁ ψ' lam s
    rw [hfn, fderiv_add_const]
  rw [expectedScorePsi_def]; simp_rw [hfd_eq]
  rw [← integral_map_equiv (cwScaleEquiv hr₀ hr₁) g, he_map, ← expectedScorePsi_def]
  exact expectedScorePsi_expGammaFitted_eq_zero ν_true hψStar
    (show 0 < (WithLp.toLp 2 ![lam.1, lam.2]) 0 from hlam.1)
    (show 0 < (WithLp.toLp 2 ![lam.1, lam.2]) 1 from hlam.2)

end UnbalancedExpMin

end

end Papers.arxiv_2402_05708
