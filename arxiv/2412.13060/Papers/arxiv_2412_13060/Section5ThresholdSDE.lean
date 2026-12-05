module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5 (Part I): Adaptive Threshold and Quadratic LIF Lamperti Reduction

This module formalizes the adaptive exponentially declining neuron firing threshold and the
Lamperti logarithmic transformation of the quadratic leaky integrate-and-fire (LIF) SDE in Section 5
of Khurana, Desmettre, and Buckwar (`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».adaptiveThreshold`, `hasDerivAt_adaptiveThreshold`,
  `adaptiveThreshold_ode`, `adaptiveThreshold_pos`, `strictAnti_adaptiveThreshold`,
  `tendsto_adaptiveThreshold_atTop`, `adaptiveThresholdStep`, `firstSpikeThreshold`,
  `secondSpikeThreshold`: adaptive exponentially declining threshold and spike reset updates.
* `Papers.«arxiv-2412.13060».qlifVoltageDrift`, `qlifVoltageDiff`, `qlifTransform`, `qlifDrift`,
  `exp_neg_mul_qlifTransform`, `isItoProcess_qlifTransform`, `qlifTransform_eq_iff`,
  `qlifTransform_le_iff`, `qlifTransform_movingBoundaryPassageTime_eq`,
  `exists_wiener_isItoProcess_qlifTransform_witness`: quadratic LIF Lamperti reduction and global
  strong solution witness on Wiener space.

## Source correspondence

* `arXiv:2412.13060v1`, Section 5, eqs. (10)–(14) (lines 659–703 and 725–730).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Adaptive Exponentially Declining Threshold -/

section AdaptiveThreshold

/-- **Adaptive exponentially declining neuron firing threshold** with asymptotic baseline `θ₀`,
decay time constant `τ₁`, post-spike starting value `θPlus = θ(τ₀⁺)`, and last spike time `τ₀`:
`θ(t) = θ₀ + (θPlus - θ₀) * exp (-(t - τ₀) / τ₁)`. -/
def adaptiveThreshold (θ₀ τ₁ θPlus τ₀ t : ℝ) : ℝ :=
  θ₀ + (θPlus - θ₀) * Real.exp (-(t - τ₀) / τ₁)

/-- Definitional unfolding of `adaptiveThreshold`. -/
theorem adaptiveThreshold_def (θ₀ τ₁ θPlus τ₀ : ℝ) :
    adaptiveThreshold θ₀ τ₁ θPlus τ₀ =
      fun t ↦ θ₀ + (θPlus - θ₀) * Real.exp (-(t - τ₀) / τ₁) := rfl

/-- Pointwise evaluation of `adaptiveThreshold`. -/
@[simp, grind =]
theorem adaptiveThreshold_apply (θ₀ τ₁ θPlus τ₀ t : ℝ) :
    adaptiveThreshold θ₀ τ₁ θPlus τ₀ t = θ₀ + (θPlus - θ₀) * Real.exp (-(t - τ₀) / τ₁) := rfl

/-- At the spike time `t = τ₀`, the adaptive threshold equals its post-spike reset value `θPlus`. -/
theorem adaptiveThreshold_self (θ₀ τ₁ θPlus τ₀ : ℝ) :
    adaptiveThreshold θ₀ τ₁ θPlus τ₀ τ₀ = θPlus := by
  simp [adaptiveThreshold_apply]

/-- Derivative of `adaptiveThreshold θ₀ τ₁ θPlus τ₀` at any `t : ℝ` when `τ₁ ≠ 0`. -/
theorem hasDerivAt_adaptiveThreshold {θ₀ τ₁ θPlus τ₀ : ℝ} (hτ₁ : τ₁ ≠ 0) (t : ℝ) :
    HasDerivAt (adaptiveThreshold θ₀ τ₁ θPlus τ₀)
      (-(adaptiveThreshold θ₀ τ₁ θPlus τ₀ t - θ₀) / τ₁) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s - τ₀) / τ₁) (-1 / τ₁) t :=
    (((hasDerivAt_id t).sub_const τ₀).neg).div_const τ₁
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - τ₀) / τ₁))
      (Real.exp (-(t - τ₀) / τ₁) * (-1 / τ₁)) t := hlin.exp
  have hmul := (hexp.const_mul (θPlus - θ₀)).const_add θ₀
  refine hmul.congr_deriv ?_
  rw [adaptiveThreshold_apply]
  field_simp [hτ₁]
  ring

/-- Differential equation satisfied by `adaptiveThreshold`: for `τ₁ ≠ 0` and all `t : ℝ`,
`τ₁ * deriv (adaptiveThreshold θ₀ τ₁ θPlus τ₀) t = -(adaptiveThreshold θ₀ τ₁ θPlus τ₀ t - θ₀)`. -/
theorem adaptiveThreshold_ode {θ₀ τ₁ θPlus τ₀ : ℝ} (hτ₁ : τ₁ ≠ 0) (t : ℝ) :
    τ₁ * deriv (adaptiveThreshold θ₀ τ₁ θPlus τ₀) t =
      -(adaptiveThreshold θ₀ τ₁ θPlus τ₀ t - θ₀) := by
  rw [(hasDerivAt_adaptiveThreshold hτ₁ t).deriv]
  field_simp [hτ₁]

/-- Positivity of `adaptiveThreshold`: if `0 < θ₀` and `θ₀ ≤ θPlus`, then the threshold is
strictly positive for every `t : ℝ`. -/
theorem adaptiveThreshold_pos {θ₀ τ₁ θPlus τ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θPlus) (t : ℝ) :
    0 < adaptiveThreshold θ₀ τ₁ θPlus τ₀ t := by
  rw [adaptiveThreshold_apply]
  have hnonneg : 0 ≤ (θPlus - θ₀) * Real.exp (-(t - τ₀) / τ₁) :=
    mul_nonneg (sub_nonneg.mpr hθ) (Real.exp_pos _).le
  linarith

/-- Strict antitone decay of `adaptiveThreshold` when `0 < τ₁` and `θ₀ < θPlus`. -/
theorem strictAnti_adaptiveThreshold {θ₀ τ₁ θPlus τ₀ : ℝ} (hτ₁ : 0 < τ₁) (hθ : θ₀ < θPlus) :
    StrictAnti (adaptiveThreshold θ₀ τ₁ θPlus τ₀) := by
  intro s t hst
  rw [adaptiveThreshold_apply, adaptiveThreshold_apply]
  have hexp : Real.exp (-(t - τ₀) / τ₁) < Real.exp (-(s - τ₀) / τ₁) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hτ₁)
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hθ)]

/-- Asymptotic convergence `adaptiveThreshold θ₀ τ₁ θPlus τ₀ t → θ₀` as `t → ∞` when `0 < τ₁`. -/
theorem tendsto_adaptiveThreshold_atTop {θ₀ τ₁ θPlus τ₀ : ℝ} (hτ₁ : 0 < τ₁) :
    Tendsto (adaptiveThreshold θ₀ τ₁ θPlus τ₀) atTop (𝓝 θ₀) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(t - τ₀) / τ₁) atTop atBot := by
    have hsub : Tendsto (fun t : ℝ ↦ t - τ₀) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun t : ℝ ↦ (t - τ₀) / τ₁) atTop atTop :=
      hsub.atTop_div_const hτ₁
    simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hdiv
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - τ₀) / τ₁)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [adaptiveThreshold_def, mul_zero, add_zero] using
    tendsto_const_nhds.add (hexp.const_mul (θPlus - θ₀))

/-- Post-spike threshold adaptation step `θ(τ⁺) = θ(τ⁻) + δ / τ₁`. -/
def adaptiveThresholdStep (θMinus δ τ₁ : ℝ) : ℝ := θMinus + δ / τ₁

/-- Definitional unfolding of `adaptiveThresholdStep`. -/
theorem adaptiveThresholdStep_def (θMinus δ τ₁ : ℝ) :
    adaptiveThresholdStep θMinus δ τ₁ = θMinus + δ / τ₁ := rfl

/-- Pointwise evaluation of `adaptiveThresholdStep`. -/
@[simp, grind =]
theorem adaptiveThresholdStep_apply (θMinus δ τ₁ : ℝ) :
    adaptiveThresholdStep θMinus δ τ₁ = θMinus + δ / τ₁ := rfl

/-- First-spike firing threshold `θ₁(t) = θ₀ + exp (-t / τ₁)`. -/
def firstSpikeThreshold (θ₀ τ₁ t : ℝ) : ℝ := θ₀ + Real.exp (-t / τ₁)

/-- Definitional unfolding of `firstSpikeThreshold`. -/
theorem firstSpikeThreshold_def (θ₀ τ₁ : ℝ) :
    firstSpikeThreshold θ₀ τ₁ = fun t ↦ θ₀ + Real.exp (-t / τ₁) := rfl

/-- Pointwise evaluation of `firstSpikeThreshold`. -/
@[simp, grind =]
theorem firstSpikeThreshold_apply (θ₀ τ₁ t : ℝ) :
    firstSpikeThreshold θ₀ τ₁ t = θ₀ + Real.exp (-t / τ₁) := rfl

/-- `firstSpikeThreshold θ₀ τ₁` is `adaptiveThreshold θ₀ τ₁ (θ₀ + 1) 0`. -/
theorem firstSpikeThreshold_eq_adaptiveThreshold (θ₀ τ₁ t : ℝ) :
    firstSpikeThreshold θ₀ τ₁ t = adaptiveThreshold θ₀ τ₁ (θ₀ + 1) 0 t := by
  simp [firstSpikeThreshold_apply, adaptiveThreshold_apply]

/-- Second-spike firing threshold after a first spike at time `t₁` with adaptation strength `δ`:
`θ₂(t) = θ₀ + (θ₁(t₁) - θ₀ + δ / τ₁) * exp (-(t - t₁) / τ₁)`. -/
def secondSpikeThreshold (θ₀ τ₁ δ t₁ t : ℝ) : ℝ :=
  adaptiveThreshold θ₀ τ₁ (adaptiveThresholdStep (firstSpikeThreshold θ₀ τ₁ t₁) δ τ₁) t₁ t

/-- Definitional unfolding of `secondSpikeThreshold`. -/
theorem secondSpikeThreshold_def (θ₀ τ₁ δ t₁ : ℝ) :
    secondSpikeThreshold θ₀ τ₁ δ t₁ =
      adaptiveThreshold θ₀ τ₁ (adaptiveThresholdStep (firstSpikeThreshold θ₀ τ₁ t₁) δ τ₁) t₁ := rfl

/-- Pointwise evaluation of `secondSpikeThreshold`. -/
@[simp, grind =]
theorem secondSpikeThreshold_apply (θ₀ τ₁ δ t₁ t : ℝ) :
    secondSpikeThreshold θ₀ τ₁ δ t₁ t =
      θ₀ + (firstSpikeThreshold θ₀ τ₁ t₁ - θ₀ + δ / τ₁) * Real.exp (-(t - t₁) / τ₁) := by
  simp only [secondSpikeThreshold, adaptiveThreshold_apply, adaptiveThresholdStep_apply]
  ring

end AdaptiveThreshold

/-! ### 2. Lamperti Transform of the Quadratic LIF SDE -/

section QuadraticLIFLamperti

/-- Drift coefficient of the quadratic leaky integrate-and-fire membrane voltage SDE:
`f(x) + R(x) * I = -(1 / τ) * x * (x - V_r) + x * I`. -/
def qlifVoltageDrift (τ Vr I x : ℝ) : ℝ := -(1 / τ) * x * (x - Vr) + x * I

/-- Definitional unfolding of `qlifVoltageDrift`. -/
theorem qlifVoltageDrift_def (τ Vr I : ℝ) :
    qlifVoltageDrift τ Vr I = fun x ↦ -(1 / τ) * x * (x - Vr) + x * I := rfl

/-- Pointwise evaluation of `qlifVoltageDrift`. -/
@[simp, grind =]
theorem qlifVoltageDrift_apply (τ Vr I x : ℝ) :
    qlifVoltageDrift τ Vr I x = -(1 / τ) * x * (x - Vr) + x * I := rfl

/-- Multiplicative diffusion coefficient `-(σ * x)` of the quadratic LIF voltage SDE. -/
def qlifVoltageDiff (σ x : ℝ) : ℝ := -(σ * x)

/-- Definitional unfolding of `qlifVoltageDiff`. -/
theorem qlifVoltageDiff_def (σ : ℝ) : qlifVoltageDiff σ = fun x ↦ -(σ * x) := rfl

/-- Pointwise evaluation of `qlifVoltageDiff`. -/
@[simp, grind =]
theorem qlifVoltageDiff_apply (σ x : ℝ) : qlifVoltageDiff σ x = -(σ * x) := rfl

/-- Lamperti logarithmic transformation `v ↦ -(1 / σ) * log v` mapping the positive voltage
process `V` to the unit-diffusion process `X`. -/
def qlifTransform (σ v : ℝ) : ℝ := -(1 / σ) * Real.log v

/-- Definitional unfolding of `qlifTransform`. -/
theorem qlifTransform_def (σ : ℝ) : qlifTransform σ = fun v ↦ -(1 / σ) * Real.log v := rfl

/-- Pointwise evaluation of `qlifTransform`. -/
@[simp, grind =]
theorem qlifTransform_apply (σ v : ℝ) : qlifTransform σ v = -(1 / σ) * Real.log v := rfl

/-- Drift coefficient `α(x) = (σ / 2 - I / σ - V_r / (τ * σ)) + (1 / (τ * σ)) * exp (-σ * x)` of
the Lamperti-transformed quadratic LIF SDE with unit diffusion. -/
def qlifDrift (σ τ Vr I x : ℝ) : ℝ :=
  (σ / 2 - I / σ - Vr / (τ * σ)) + (1 / (τ * σ)) * Real.exp (-σ * x)

/-- Definitional unfolding of `qlifDrift`. -/
theorem qlifDrift_def (σ τ Vr I : ℝ) :
    qlifDrift σ τ Vr I =
      fun x ↦ (σ / 2 - I / σ - Vr / (τ * σ)) + (1 / (τ * σ)) * Real.exp (-σ * x) := rfl

/-- Pointwise evaluation of `qlifDrift`. -/
@[simp, grind =]
theorem qlifDrift_apply (σ τ Vr I x : ℝ) :
    qlifDrift σ τ Vr I x =
      (σ / 2 - I / σ - Vr / (τ * σ)) + (1 / (τ * σ)) * Real.exp (-σ * x) := rfl

/-- Inversion identity `exp (-σ * qlifTransform σ v) = v` for `σ ≠ 0` and `0 < v`. -/
theorem exp_neg_mul_qlifTransform {σ v : ℝ} (hσ : σ ≠ 0) (hv : 0 < v) :
    Real.exp (-σ * qlifTransform σ v) = v := by
  rw [qlifTransform_apply]
  have harg : -σ * (-(1 / σ) * Real.log v) = Real.log v := by field_simp [hσ]
  rw [harg, Real.exp_log hv]

private lemma deriv_qlifTransform_of_pos {σ v : ℝ} (hv : 0 < v) :
    deriv (qlifTransform σ) v = -(1 / σ) * v⁻¹ := by
  have h : HasDerivAt (qlifTransform σ) (-(1 / σ) * v⁻¹) v := by
    simpa only [qlifTransform_def] using (Real.hasDerivAt_log hv.ne').const_mul (-(1 / σ))
  exact h.deriv

private lemma deriv_deriv_qlifTransform_of_pos {σ v : ℝ} (hv : 0 < v) :
    deriv (deriv (qlifTransform σ)) v = (1 / σ) * (v ^ 2)⁻¹ := by
  have hev : deriv (qlifTransform σ) =ᶠ[𝓝 v] fun u ↦ -(1 / σ) * u⁻¹ :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hv) fun u hu ↦ deriv_qlifTransform_of_pos hu
  have hinv : HasDerivAt (fun u : ℝ ↦ -(1 / σ) * u⁻¹) (-(1 / σ) * (-(v ^ 2)⁻¹)) v :=
    (hasDerivAt_inv hv.ne').const_mul (-(1 / σ))
  rw [hev.deriv_eq, hinv.deriv]
  ring

/-- **Lamperti reduction of the quadratic LIF SDE**: if `V` is a strictly positive Brownian Itô
process solving `dV_t = qlifVoltageDrift τ Vr I V_t dt + qlifVoltageDiff σ V_t dB_t` with `σ > 0`
and `τ ≠ 0`, then `X_t = qlifTransform σ V_t` is a Brownian Itô process with drift
`qlifDrift σ τ Vr I X_t` and unit diffusion `1`. -/
theorem isItoProcess_qlifTransform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {V : ℝ≥0 → Ω → ℝ}
    {σ τ Vr I : ℝ} (hσ : 0 < σ) (hτ : τ ≠ 0)
    (hV : IsItoProcess ℱ B P V
      (fun t ω ↦ qlifVoltageDrift τ Vr I (V t ω))
      (fun t ω ↦ qlifVoltageDiff σ (V t ω)))
    (hV_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < V t ω) :
    IsItoProcess ℱ B P (fun t ω ↦ qlifTransform σ (V t ω))
      (fun t ω ↦ qlifDrift σ τ Vr I (qlifTransform σ (V t ω))) 1 := by
  have hF_cd : ContDiffOn ℝ 2 (qlifTransform σ) (Ioi (0 : ℝ)) := by
    rw [qlifTransform_def]
    exact contDiffOn_const.mul (fun x hx ↦
      (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt)
  have hF_meas : Measurable (qlifTransform σ) := by
    rw [qlifTransform_def]
    exact measurable_const.mul Real.measurable_log
  have hito := hV.comp_contDiffOn isOpen_Ioi hF_cd hF_meas hV_pos
  have hW := hV.isFilteredPreBrownian
  have hdrift_pred :
      IsStronglyPredictable ℱ (fun t ω ↦ qlifDrift σ τ Vr I (qlifTransform σ (V t ω))) := by
    have hcont : Continuous (qlifDrift σ τ Vr I) := by
      rw [qlifDrift_def]
      exact continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    exact hcont.comp_stronglyMeasurable hito.isStronglyPredictable_X
  have hdrift_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      deriv (qlifTransform σ) (V t ω) * qlifVoltageDrift τ Vr I (V t ω) +
        (1 / 2) * deriv (deriv (qlifTransform σ)) (V t ω) *
          (qlifVoltageDiff σ (V t ω)) ^ 2 =
        qlifDrift σ τ Vr I (qlifTransform σ (V t ω)) := by
    filter_upwards [hV_pos] with ω hpos t
    have hvt : 0 < V t ω := hpos t
    rw [deriv_qlifTransform_of_pos hvt, deriv_deriv_qlifTransform_of_pos hvt,
      qlifVoltageDrift_apply, qlifVoltageDiff_apply, qlifDrift_apply,
      exp_neg_mul_qlifTransform hσ.ne' hvt]
    field_simp [hσ.ne', hτ, hvt.ne']
    ring
  have hdiff_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      deriv (qlifTransform σ) (V t ω) * qlifVoltageDiff σ (V t ω) = 1 := by
    filter_upwards [hV_pos] with ω hpos t
    have hvt : 0 < V t ω := hpos t
    rw [deriv_qlifTransform_of_pos hvt, qlifVoltageDiff_apply]
    field_simp [hσ.ne', hvt.ne']
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ qlifDrift σ τ Vr I (qlifTransform σ (V s ω)))
        (Ioc 0 T) nnvolume := by
    filter_upwards [hito.ae_integrableOn_drift, hdrift_eq] with ω hint heq T
    exact (hint T).congr_fun (fun s _ ↦ heq s) measurableSet_Ioc
  have hdiff_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hloc_eq :
      hW.localItoIntegral (fun s ω ↦ deriv (qlifTransform σ) (V s ω) *
        qlifVoltageDiff σ (V s ω)) ≡ᵐ[P] hW.localItoIntegral 1 :=
    hW.localItoIntegral_congr_indist hV.ae_continuous_W hito.locallyBrownianIntegrable_diff
      hdiff_loc.isStronglyPredictable fun _ ↦ hdiff_eq.mono fun _ hω ↦ .of_forall fun s ↦ hω s
  refine ⟨hW, hV.ae_continuous_W, hito.isStronglyPredictable_X, hito.ae_continuous_X,
    hdrift_pred, hdrift_int, hdiff_loc, ?_⟩
  filter_upwards [hito.eq_indist, hdrift_eq, hloc_eq] with ω heq_ito hde hle t
  have ht := heq_ito t
  have hint_eq : ∫ s in Ioc 0 t, (deriv (qlifTransform σ) (V s ω) *
        qlifVoltageDrift τ Vr I (V s ω) +
      (1 / 2) * deriv (deriv (qlifTransform σ)) (V s ω) *
        (qlifVoltageDiff σ (V s ω)) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, qlifDrift σ τ Vr I (qlifTransform σ (V s ω)) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hde s
  rw [hint_eq, hle t] at ht
  exact ht

/-- Boundary-hitting equivalence under the Lamperti transform: for `σ > 0` and `v, θ > 0`,
`v = θ ↔ qlifTransform σ v = qlifTransform σ θ`. -/
theorem qlifTransform_eq_iff {σ v θ : ℝ} (hσ : 0 < σ) (hv : 0 < v) (hθ : 0 < θ) :
    v = θ ↔ qlifTransform σ v = qlifTransform σ θ := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hexp := congrArg (fun x ↦ Real.exp (-σ * x)) h
  rwa [exp_neg_mul_qlifTransform hσ.ne' hv, exp_neg_mul_qlifTransform hσ.ne' hθ] at hexp

/-- Order-reversing monotonicity of the Lamperti transform: for `σ > 0` and `v, θ > 0`,
`v ≤ θ ↔ qlifTransform σ θ ≤ qlifTransform σ v`. -/
theorem qlifTransform_le_iff {σ v θ : ℝ} (hσ : 0 < σ) (hv : 0 < v) (hθ : 0 < θ) :
    v ≤ θ ↔ qlifTransform σ θ ≤ qlifTransform σ v := by
  rw [qlifTransform_apply, qlifTransform_apply]
  have hpos : 0 < 1 / σ := one_div_pos.mpr hσ
  have hmul : -(1 / σ) * Real.log θ ≤ -(1 / σ) * Real.log v ↔ Real.log v ≤ Real.log θ := by
    constructor <;> intro h <;> nlinarith
  rw [hmul, Real.log_le_log_iff hv hθ]

/-- First-passage time invariance under the order-reversing Lamperti transform: for `σ > 0`, a
strictly positive process `V`, and a strictly positive threshold `θ`, the first time `V_t ≥ θ(t)`
coincides with the `movingBoundaryPassageTime` of `-(qlifTransform σ ∘ V - qlifTransform σ V_0)`
to `-qlifTransform σ ∘ θ` starting from `-qlifTransform σ (V_0)`. -/
theorem qlifTransform_movingBoundaryPassageTime_eq {Ω : Type*} {V : ℝ≥0 → Ω → ℝ} {θ : ℝ → ℝ}
    {σ : ℝ} (hσ : 0 < σ) {ω : Ω} (hV : ∀ t : ℝ≥0, 0 < V t ω) (hθ : ∀ t : ℝ, 0 < θ t) :
    hittingAfter (fun t ω' ↦ V t ω' - θ (t : ℝ)) (Ici 0) 0 ω =
      movingBoundaryPassageTime (-qlifTransform σ (V 0 ω))
        (fun t ↦ -qlifTransform σ (θ t))
        (fun t ω' ↦ qlifTransform σ (V 0 ω') - qlifTransform σ (V t ω')) ω := by
  classical
  rw [movingBoundaryPassageTime_def, hittingAfter_def, hittingAfter_def]
  have hiff : ∀ t : ℝ≥0,
      V t ω - θ (t : ℝ) ∈ Ici (0 : ℝ) ↔
        -qlifTransform σ (V 0 ω) + (qlifTransform σ (V 0 ω) - qlifTransform σ (V t ω)) -
          (-qlifTransform σ (θ (t : ℝ))) ∈ Ici (0 : ℝ) := fun t ↦ by
    simp only [mem_Ici, sub_nonneg]
    have hle := qlifTransform_le_iff hσ (hθ (t : ℝ)) (hV t)
    exact ⟨fun h ↦ by linarith [hle.mp h], fun h ↦ hle.mpr (by linarith)⟩
  simp_rw [hiff]

/-- **Wiener-space global strong solution and Lamperti witness**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `B = gluedWienerProcess` and its natural
filtration `ℱ`, the explicit process
`V t ω = exp (-B t ω + (1 / 2) * t - log (1 + ∫ s in Ioc 0 t, exp (-B s ω + (1 / 2) * s)))`
satisfies `V 0 ω = 1` and `0 < V t ω` everywhere, solves the multiplicative-noise quadratic LIF
SDE with `σ = 1`, `τ = 1`, `Vr = 1`, and `I = 0`, and maps under `qlifTransform 1` to a
unit-diffusion Brownian Itô process with drift `qlifDrift 1 1 1 0`. -/
theorem exists_wiener_isItoProcess_qlifTransform_witness :
    let Ω := ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := stdWienerInfinitePi
    let B : ℝ≥0 → Ω → ℝ := gluedWienerProcess
    let hm : ∀ t, StronglyMeasurable (B t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural B hm
    ∃ V : ℝ≥0 → Ω → ℝ,
      Nontrivial Ω ∧
      (∀ ω, V 0 ω = 1) ∧
      (∀ ω t, 0 < V t ω) ∧
      IsItoProcess ℱ B P V
        (fun t ω ↦ qlifVoltageDrift 1 1 0 (V t ω))
        (fun t ω ↦ qlifVoltageDiff 1 (V t ω)) ∧
      IsItoProcess ℱ B P (fun t ω ↦ qlifTransform 1 (V t ω))
        (fun t ω ↦ qlifDrift 1 1 1 0 (qlifTransform 1 (V t ω))) 1 := by
  intro Ω P B hm ℱ
  have hB : IsFilteredPreBrownianReal ℱ B P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall continuous_gluedWienerProcess
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ -B t ω + (1 / 2 : ℝ) * (t : ℝ)
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z t ω) :=
    (continuous_gluedWienerProcess ω).neg.add (continuous_const.mul NNReal.continuous_coe)
  have hZ_pred : IsStronglyPredictable ℱ Z :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ ((Filtration.stronglyAdapted_natural hm t).neg).add stronglyMeasurable_const) hZ_cont
  have hZ_ito : IsItoProcess ℱ B P Z (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (-1 : ℝ)) := by
    refine ⟨hB, hcB, hZ_pred, .of_forall hZ_cont, stronglyMeasurable_const,
      .of_forall fun _ T ↦ IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        aestronglyMeasurable_const ‖(1 / 2 : ℝ)‖ (.of_forall fun _ ↦ le_rfl),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hB.localItoIntegral_const_indist hcB (ξ := fun _ ↦ (-1 : ℝ))
      stronglyMeasurable_const] with ω hI t
    rw [hI t, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]
    simp only [Z, B, gluedWienerProcess_zero, NNReal.coe_zero, mul_zero, neg_zero, add_zero,
      sub_zero]
    ring
  let g : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (Z t ω)
  have hg_cont (ω : Ω) : Continuous (fun t ↦ g t ω) := Real.continuous_exp.comp (hZ_cont ω)
  have hg_pred : IsStronglyPredictable ℱ g := Real.continuous_exp.comp_stronglyMeasurable hZ_pred
  have hg_int (ω : Ω) (T : ℝ≥0) : IntegrableOn (fun s ↦ g s ω) (Ioc 0 T) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont ω).continuousOn
    exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (hg_cont ω).measurable.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩)
  have hg_loc : LocallyBrownianIntegrable ℱ P g := by
    refine ⟨hg_pred, .of_forall fun ω T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont ω).continuousOn
    exact MemLp.of_bound (hg_cont ω).measurable.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩)
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 + itoCovariation g 1 t ω
  have hA_pos (ω : Ω) (t : ℝ≥0) : 0 < A t ω := by
    dsimp only [A]
    rw [itoCovariation_apply]
    have hnn : 0 ≤ ∫ s in Ioc 0 t, g s ω * (1 : ℝ≥0 → Ω → ℝ) s ω ∂nnvolume :=
      integral_nonneg fun s ↦ mul_nonneg (Real.exp_pos _).le zero_le_one
    linarith
  have hA_ito : IsItoProcess ℱ B P A g 0 := by
    refine ⟨hB, hcB, stronglyMeasurable_const.add
        (isStronglyPredictable_itoCovariation hg_pred h1_loc.isStronglyPredictable),
      (ae_continuous_itoCovariation hg_loc h1_loc).mono fun _ hI ↦ continuous_const.add hI,
      hg_pred, .of_forall hg_int,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hB.localItoIntegral_zero_indist hcB] with ω h0 t
    simp [A, itoCovariation_apply, h0 t]
  let Flog : ℝ → ℝ := fun u ↦ -Real.log u
  have hFlog_cd : ContDiffOn ℝ 2 Flog (Ioi (0 : ℝ)) :=
    fun x hx ↦ ((Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt).neg
  have hlogA_ito : IsItoProcess ℱ B P (fun t ω ↦ Flog (A t ω))
      (fun t ω ↦ -(A t ω)⁻¹ * g t ω) 0 := by
    have hcomp := hA_ito.comp_contDiffOn isOpen_Ioi hFlog_cd Real.measurable_log.neg
      (.of_forall hA_pos)
    have hμ : (fun t ω ↦ deriv Flog (A t ω) * g t ω +
        (1 / 2) * deriv (deriv Flog) (A t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω ^ 2) =
        fun t ω ↦ -(A t ω)⁻¹ * g t ω := by
      ext t ω
      have hd : deriv Flog (A t ω) = -(A t ω)⁻¹ :=
        ((Real.hasDerivAt_log (hA_pos ω t).ne').neg).deriv
      rw [hd]; simp
    have hσ : (fun t ω ↦ deriv Flog (A t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω) = 0 := by ext; simp
    rwa [hμ, hσ] at hcomp
  let L : ℝ≥0 → Ω → ℝ := Z + fun t ω ↦ Flog (A t ω)
  have hL_ito : IsItoProcess ℱ B P L (fun t ω ↦ (1 / 2 : ℝ) - Real.exp (L t ω))
      (fun _ _ ↦ (-1 : ℝ)) := by
    have hsum := hZ_ito.add hlogA_ito
    have hμ : ((fun _ _ ↦ (1 / 2 : ℝ)) + fun t ω ↦ -(A t ω)⁻¹ * g t ω) =
        fun t ω ↦ (1 / 2 : ℝ) - Real.exp (L t ω) := by
      ext t ω
      change (1 / 2 : ℝ) + -(A t ω)⁻¹ * g t ω = (1 / 2 : ℝ) - Real.exp (Z t ω + -Real.log (A t ω))
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (hA_pos ω t)]
      dsimp only [g]; ring
    have hσ : ((fun _ _ ↦ (-1 : ℝ)) + (0 : ℝ≥0 → Ω → ℝ)) = fun _ _ ↦ (-1 : ℝ) := by ext; simp
    rwa [hμ, hσ] at hsum
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (L t ω)
  have hV_ito : IsItoProcess ℱ B P V
      (fun t ω ↦ qlifVoltageDrift 1 1 0 (V t ω))
      (fun t ω ↦ qlifVoltageDiff 1 (V t ω)) := by
    have hcomp := hL_ito.comp_contDiff Real.contDiff_exp
    have hμ : (fun t ω ↦ deriv Real.exp (L t ω) * ((1 / 2 : ℝ) - Real.exp (L t ω)) +
        (1 / 2) * deriv (deriv Real.exp) (L t ω) * (-1 : ℝ) ^ 2) =
        fun t ω ↦ qlifVoltageDrift 1 1 0 (V t ω) := by
      ext t ω
      rw [Real.deriv_exp, Real.deriv_exp, qlifVoltageDrift_apply]
      dsimp only [V]; ring
    have hσ : (fun t ω ↦ deriv Real.exp (L t ω) * (-1 : ℝ)) =
        fun t ω ↦ qlifVoltageDiff 1 (V t ω) := by
      ext t ω
      rw [Real.deriv_exp, qlifVoltageDiff_apply]
      dsimp only [V]; ring
    rwa [hμ, hσ] at hcomp
  have hV0 (ω : Ω) : V 0 ω = 1 := by
    simp [V, L, Z, B, Flog, A, gluedWienerProcess_zero]
  have hV_pos (ω : Ω) (t : ℝ≥0) : 0 < V t ω := Real.exp_pos _
  exact ⟨V, inferInstance, hV0, hV_pos, hV_ito,
    isItoProcess_qlifTransform zero_lt_one one_ne_zero hV_ito (.of_forall hV_pos)⟩

end QuadraticLIFLamperti

end Papers.arxiv_2412_13060

end
