module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Böck, Michael Baur, Nurettin
   Turan, Dominik Semmler, Wolfgang Utschick, "A Statistical Characterization of Wireless
   Channels Conditioned on Side Information", arXiv:2406.04282 (v1),
   https://arxiv.org/abs/2406.04282v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_04282.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Phase Uniformity Assumptions, Trigonometric Expectations, and Inner Conditional Expectations

This module formalizes Assumption 1 (, equation ),
Assumption 2 (, equations  and
), conditional phase uniformity given $(\bm{\Xi}, \bm{z})$
(equation ), and the inner conditional phase expectation lemmas from
Appendix A (, `letter_arxiv.tex:292`) of Benedikt Böck, Michael Baur,
Nurettin Turan, Dominik Semmler, and Wolfgang Utschick, *A Statistical Characterization of Wireless
Channels Conditioned on Side Information* (`arXiv:2406.04282v1`):

- Uniform phase measure $\mathcal{U}([0, 2\pi])$ (`uniformTwoPiMeasure`,
  `integral_exp_neg_I_mul_uniformTwoPiMeasure`, `integral_exp_I_mul_uniformTwoPiMeasure`) and
  product uniform phase law $\mathcal{U}([0, 2\pi]^L)$ (`uniformPhaseVecMeasure`,
  `integral_exp_phase_pair_uniformPhaseVecMeasure`).
- Assumption 1 (`HasUniformPhases`, equation ) and Assumption 2
  (`HasIndependentPhases`, equations –).
- Conditional phase uniformity given $(\bm{\Xi}, \bm{z})$ (`HasMarginalCondUniformPhases`,
  `HasJointCondUniformPhases`, equation ) and its derivation from
  Assumptions 1 and 2 when $\bm{\beta} \perp (\bm{\Xi}, \bm{z})$
  (`hasJointCondUniformPhases_of_indepFun`).
- Conditional-expectation factorization (`condExp_mul_of_hasCondDistrib_const`) and the inner
  conditional phase expectations $\mathbb{E}[\mathrm{e}^{-j\beta_\ell} \mid \bm{\Xi}, \bm{z}] = 0$
  (`condExp_exp_neg_I_phase_ae_eq_zero`) and
  $\mathbb{E}[\mathrm{e}^{-j\beta_\ell}\mathrm{e}^{j\beta_{\ell'}} \mid \bm{\Xi}, \bm{z}] =
  \delta_{\ell,\ell'}$ (`condExp_exp_phase_pair_ae_eq`).

## Main declarations

- `Papers.arxiv_2406_04282.uniformTwoPiMeasure`,
  `Papers.arxiv_2406_04282.uniformPhaseVecMeasure`,
  `Papers.arxiv_2406_04282.integral_exp_neg_I_mul_uniformTwoPiMeasure`,
  `Papers.arxiv_2406_04282.integral_exp_phase_pair_uniformPhaseVecMeasure`
- `Papers.arxiv_2406_04282.HasUniformPhases`,
  `Papers.arxiv_2406_04282.HasIndependentPhases`,
  `Papers.arxiv_2406_04282.HasMarginalCondUniformPhases`,
  `Papers.arxiv_2406_04282.HasJointCondUniformPhases`,
  `Papers.arxiv_2406_04282.hasJointCondUniformPhases_of_indepFun`
- `Papers.arxiv_2406_04282.condExp_mul_of_hasCondDistrib_const`,
  `Papers.arxiv_2406_04282.condExp_exp_neg_I_phase_ae_eq_zero`,
  `Papers.arxiv_2406_04282.condExp_exp_phase_pair_ae_eq`

## Source correspondence

-  &  (`letter_arxiv.tex:156-163`):
  `uniformTwoPiMeasure`, `HasUniformPhases`, `hasUniformPhases_iff`.
- , , &
  (`letter_arxiv.tex:165-173`): `HasIndependentPhases`, `HasIndependentPhases.indepFun_p`,
  `HasIndependentPhases.indepFun_τ`, `HasIndependentPhases.indepFun_ν`,
  `HasIndependentPhases.indepFun_θ_R`, `HasIndependentPhases.indepFun_θ_T`,
  `HasIndependentPhases.indepFun_phase_ne`.
-  &  (`letter_arxiv.tex:206-208, 290-293`):
  `HasMarginalCondUniformPhases`, `HasJointCondUniformPhases`,
  `hasJointCondUniformPhases_of_indepFun`, `condExp_exp_neg_I_phase_ae_eq_zero`,
  `condExp_exp_phase_pair_ae_eq`.

## Formalization Notes

See `Papers/arxiv_2406_04282/MainTheorem.lean` and `README.md#formalization-notes` for the
distinction between `HasMarginalCondUniformPhases` (sufficient for the zero conditional mean) and
`HasJointCondUniformPhases` (preserving inter-path phase independence
conditionally for the Toeplitz conditional covariance).
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open Complex ComplexConjugate Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal Kronecker Matrix MeasureTheory ProbabilityTheory Topology

/-! ### 1. Uniform Phase Measure on $[0, 2\pi]$ and Trigonometric Expectations -/

section UniformPhaseMeasure

/-- The uniform probability measure $\mathcal{U}([0, 2\pi])$ on $[0, 2\pi] \subseteq \mathbb{R}$,
defined as Lebesgue measure conditioned on `Set.Icc 0 (2 * Real.pi)`. -/
noncomputable def uniformTwoPiMeasure : Measure ℝ :=
  volume[|Set.Icc (0 : ℝ) (2 * Real.pi)]

/-- Explicit definition of `uniformTwoPiMeasure`. -/
theorem uniformTwoPiMeasure_def :
    uniformTwoPiMeasure = volume[|Set.Icc (0 : ℝ) (2 * Real.pi)] := rfl

private lemma volume_Icc_zero_two_pi :
    volume (Set.Icc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Icc, sub_zero]

private lemma volume_Icc_zero_two_pi_ne_zero :
    volume (Set.Icc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
  rw [volume_Icc_zero_two_pi]
  exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

private lemma volume_Icc_zero_two_pi_ne_top :
    volume (Set.Icc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
  rw [volume_Icc_zero_two_pi]
  exact ENNReal.ofReal_ne_top

/-- `uniformTwoPiMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUniformTwoPi :
    IsProbabilityMeasure uniformTwoPiMeasure :=
  cond_isProbabilityMeasure_of_finite volume_Icc_zero_two_pi_ne_zero volume_Icc_zero_two_pi_ne_top

/-- The integral of any function $f : \mathbb{R} \to E$ against `uniformTwoPiMeasure` equals
$(2\pi)^{-1} \int_0^{2\pi} f(\theta) \, d\theta$. -/
theorem integral_uniformTwoPiMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ θ, f θ ∂uniformTwoPiMeasure =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [uniformTwoPiMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    volume_Icc_zero_two_pi, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity),
    ← integral_Icc_eq_integral_Ioc]

/-- Fundamental phase expectation identity: $\mathbb{E}_{\beta \sim \mathcal{U}([0, 2\pi])}
[\mathrm{e}^{-j\beta}] = 0$. -/
theorem integral_exp_neg_I_mul_uniformTwoPiMeasure :
    ∫ θ, Complex.exp (-Complex.I * (θ : ℂ)) ∂uniformTwoPiMeasure = 0 := by
  rw [integral_uniformTwoPiMeasure]
  have hc : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc
  have h2pi : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hint, h2pi]
  simp

/-- Variant of `integral_exp_neg_I_mul_uniformTwoPiMeasure` with `-(Complex.I * θ)`. -/
@[simp]
theorem integral_exp_neg_mul_I_uniformTwoPiMeasure :
    ∫ θ, Complex.exp (-(Complex.I * (θ : ℂ))) ∂uniformTwoPiMeasure = 0 := by
  simpa only [neg_mul] using integral_exp_neg_I_mul_uniformTwoPiMeasure

/-- Conjugate phase expectation identity: $\mathbb{E}_{\beta \sim \mathcal{U}([0, 2\pi])}
[\mathrm{e}^{j\beta}] = 0$. -/
@[simp]
theorem integral_exp_I_mul_uniformTwoPiMeasure :
    ∫ θ, Complex.exp (Complex.I * (θ : ℂ)) ∂uniformTwoPiMeasure = 0 := by
  have h := congrArg (starRingEnd ℂ) integral_exp_neg_I_mul_uniformTwoPiMeasure
  rw [← integral_conj, map_zero] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)) h
  simp [← Complex.exp_conj]

/-- Unit-modulus product identity: $\mathrm{e}^{-j\theta}\mathrm{e}^{j\theta} = 1$ for every
real angle $\theta \in \mathbb{R}$. -/
theorem exp_neg_I_mul_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

/-- The $L$-fold product uniform probability measure $\mathcal{U}([0, 2\pi]^L)$ on
$\mathrm{Fin}\ L \to \mathbb{R}$. -/
noncomputable def uniformPhaseVecMeasure (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ : Fin L ↦ uniformTwoPiMeasure

/-- Explicit definition of `uniformPhaseVecMeasure`. -/
theorem uniformPhaseVecMeasure_def (L : ℕ) :
    uniformPhaseVecMeasure L = Measure.pi fun _ : Fin L ↦ uniformTwoPiMeasure := rfl

/-- `uniformPhaseVecMeasure L` is a probability measure on `Fin L → ℝ`. -/
instance instIsProbabilityMeasureUniformPhaseVec (L : ℕ) :
    IsProbabilityMeasure (uniformPhaseVecMeasure L) := by
  rw [uniformPhaseVecMeasure_def]
  infer_instance

/-- Coordinate evaluation `fun b : Fin L → ℝ ↦ b ℓ` is measure-preserving from
`uniformPhaseVecMeasure L` to `uniformTwoPiMeasure`. -/
theorem measurePreserving_eval_uniformPhaseVecMeasure (L : ℕ) (ℓ : Fin L) :
    MeasurePreserving (Function.eval ℓ) (uniformPhaseVecMeasure L) uniformTwoPiMeasure :=
  MeasureTheory.measurePreserving_eval (fun _ : Fin L ↦ uniformTwoPiMeasure) ℓ

private lemma stronglyMeasurable_exp_neg_I_real :
    StronglyMeasurable (fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ))) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).stronglyMeasurable

private lemma stronglyMeasurable_exp_I_real :
    StronglyMeasurable (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).stronglyMeasurable

/-- Under $\bm{\beta} \sim \mathcal{U}([0, 2\pi]^L)$, each single-path complex phase factor
$\mathrm{e}^{-j\beta_\ell}$ has zero expectation. -/
theorem integral_exp_neg_I_eval_uniformPhaseVecMeasure (L : ℕ) (ℓ : Fin L) :
    ∫ b, Complex.exp (-Complex.I * (b ℓ : ℂ)) ∂uniformPhaseVecMeasure L = 0 := by
  have hmp := measurePreserving_eval_uniformPhaseVecMeasure L ℓ
  rw [← integral_map hmp.measurable.aemeasurable
    stronglyMeasurable_exp_neg_I_real.aestronglyMeasurable, hmp.map_eq]
  exact integral_exp_neg_I_mul_uniformTwoPiMeasure

/-- Under $\bm{\beta} \sim \mathcal{U}([0, 2\pi]^L)$, the cross-path phase correlation
$\mathbb{E}[\mathrm{e}^{-j\beta_\ell}\mathrm{e}^{j\beta_{\ell'}}]$ equals $1$ if $\ell = \ell'$ and
$0$ if $\ell \neq \ell'$, matching Appendix A (,
`letter_arxiv.tex:292`). -/
theorem integral_exp_phase_pair_uniformPhaseVecMeasure (L : ℕ) (ℓ ℓ' : Fin L) :
    ∫ b, Complex.exp (-Complex.I * (b ℓ : ℂ)) * Complex.exp (Complex.I * (b ℓ' : ℂ))
      ∂uniformPhaseVecMeasure L = if ℓ = ℓ' then 1 else 0 := by
  by_cases h : ℓ = ℓ'
  · subst h
    have hone : (fun b : Fin L → ℝ ↦
        Complex.exp (-Complex.I * (b ℓ : ℂ)) * Complex.exp (Complex.I * (b ℓ : ℂ))) =
        fun _ ↦ (1 : ℂ) := by
      ext b; exact exp_neg_I_mul_exp_I (b ℓ)
    rw [hone]
    simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    have hind : IndepFun (Function.eval ℓ) (Function.eval ℓ') (uniformPhaseVecMeasure L) :=
      (iIndepFun_pi fun _ : Fin L ↦ aemeasurable_id).indepFun h
    have hind_exp : IndepFun
        (fun b : Fin L → ℝ ↦ Complex.exp (-Complex.I * (b ℓ : ℂ)))
        (fun b : Fin L → ℝ ↦ Complex.exp (Complex.I * (b ℓ' : ℂ)))
        (uniformPhaseVecMeasure L) :=
      hind.comp stronglyMeasurable_exp_neg_I_real.measurable
        stronglyMeasurable_exp_I_real.measurable
    have hm₁ : AEStronglyMeasurable
        (fun b : Fin L → ℝ ↦ Complex.exp (-Complex.I * (b ℓ : ℂ)))
        (uniformPhaseVecMeasure L) :=
      (stronglyMeasurable_exp_neg_I_real.comp_measurable
        (measurable_pi_apply ℓ)).aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable
        (fun b : Fin L → ℝ ↦ Complex.exp (Complex.I * (b ℓ' : ℂ)))
        (uniformPhaseVecMeasure L) :=
      (stronglyMeasurable_exp_I_real.comp_measurable
        (measurable_pi_apply ℓ')).aestronglyMeasurable
    rw [hind_exp.integral_fun_mul_eq_mul_integral hm₁ hm₂,
      integral_exp_neg_I_eval_uniformPhaseVecMeasure, zero_mul]

end UniformPhaseMeasure

/-! ### 2. Assumptions 1 & 2 and Conditional Phase
Uniformity -/

section Assumptions

variable {Ω 𝓩 : Type*} [mΩ : MeasurableSpace Ω] [m𝓩 : MeasurableSpace 𝓩]

/-- **Assumption 1** (, equation ,
`letter_arxiv.tex:156-163`): each path phase $\beta_\ell$ is uniformly distributed on $[0, 2\pi]$
under $P$, stated via Mathlib's `MeasureTheory.pdf.IsUniform`. -/
def HasUniformPhases {L : ℕ} (β : Ω → Fin L → ℝ) (P : Measure Ω) : Prop :=
  ∀ ℓ : Fin L, pdf.IsUniform (fun ω ↦ β ω ℓ) (Set.Icc (0 : ℝ) (2 * Real.pi)) P volume

/-- Definitional expansion of `HasUniformPhases`. -/
theorem hasUniformPhases_def {L : ℕ} (β : Ω → Fin L → ℝ) (P : Measure Ω) :
    HasUniformPhases β P =
      (∀ ℓ : Fin L,
        pdf.IsUniform (fun ω ↦ β ω ℓ) (Set.Icc (0 : ℝ) (2 * Real.pi)) P volume) := rfl

/-- `HasUniformPhases β P` is equivalent to `HasLaw (fun ω ↦ β ω ℓ) uniformTwoPiMeasure P` for
every path $\ell$. -/
@[grind =]
theorem hasUniformPhases_iff {L : ℕ} {β : Ω → Fin L → ℝ} {P : Measure Ω} :
    HasUniformPhases β P ↔
      ∀ ℓ : Fin L, HasLaw (fun ω ↦ β ω ℓ) uniformTwoPiMeasure P := .rfl

/-- Conditioning Lebesgue measure on the open interval $(0, 2\pi)$ agrees with `uniformTwoPiMeasure`
($\mathcal{U}([0, 2\pi])$), since endpoints have Lebesgue measure zero. -/
theorem cond_volume_Ioo_eq_Icc :
    volume[|Set.Ioo (0 : ℝ) (2 * Real.pi)] = uniformTwoPiMeasure := by
  rw [uniformTwoPiMeasure_def, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.restrict_congr_set Ioo_ae_eq_Icc, Real.volume_Ioo, Real.volume_Icc]

/-- Exact equivalence with equation  (`\mathcal{U}(0, 2\pi)` on the open
interval $(0, 2\pi)$). -/
theorem hasUniformPhases_iff_Ioo {L : ℕ} {β : Ω → Fin L → ℝ} {P : Measure Ω} :
    HasUniformPhases β P ↔
      ∀ ℓ : Fin L, pdf.IsUniform (fun ω ↦ β ω ℓ) (Set.Ioo (0 : ℝ) (2 * Real.pi)) P volume := by
  refine forall_congr' fun ℓ ↦ ?_
  change HasLaw (fun ω ↦ β ω ℓ) uniformTwoPiMeasure P ↔
    HasLaw (fun ω ↦ β ω ℓ) (volume[|Set.Ioo (0 : ℝ) (2 * Real.pi)]) P
  rw [cond_volume_Ioo_eq_Icc]

/-- Measurable-space instance on `PathParams` induced by its coordinate equivalence with
$\mathbb{R}^5$. -/
instance instMeasurableSpacePathParams : MeasurableSpace PathParams :=
  MeasurableSpace.comap (fun ξ : PathParams ↦ (ξ.p, ξ.τ, ξ.ν, ξ.θ_R, ξ.θ_T)) inferInstance

/-- Measurability of the path power coordinate `PathParams.p`. -/
theorem measurable_pathParams_p : Measurable PathParams.p :=
  measurable_fst.comp (Measurable.of_comap_le le_rfl)

/-- Measurability of the path delay coordinate `PathParams.τ`. -/
theorem measurable_pathParams_τ : Measurable PathParams.τ :=
  (measurable_fst.comp measurable_snd).comp (Measurable.of_comap_le le_rfl)

/-- Measurability of the path Doppler shift coordinate `PathParams.ν`. -/
theorem measurable_pathParams_ν : Measurable PathParams.ν :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (Measurable.of_comap_le le_rfl)

/-- Measurability of the receive DoA coordinate `PathParams.θ_R`. -/
theorem measurable_pathParams_θ_R : Measurable PathParams.θ_R :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    (Measurable.of_comap_le le_rfl)

/-- Measurability of the transmit DoD coordinate `PathParams.θ_T`. -/
theorem measurable_pathParams_θ_T : Measurable PathParams.θ_T :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    (Measurable.of_comap_le le_rfl)

/-- **Assumption 2** (, equations  and
, `letter_arxiv.tex:165-173`): the phases $\{\beta_\ell\}_{\ell=1}^L$
are mutually independent across paths and independent of the channel parameters $\bm{\Xi}$. -/
def HasIndependentPhases {L : ℕ} (β : Ω → Fin L → ℝ) (Ξ : Ω → ChannelParams L)
    (P : Measure Ω) : Prop :=
  IndepFun β Ξ P ∧ iIndepFun (fun ℓ ω ↦ β ω ℓ) P

/-- Definitional expansion of `HasIndependentPhases`. -/
theorem hasIndependentPhases_def {L : ℕ} (β : Ω → Fin L → ℝ) (Ξ : Ω → ChannelParams L)
    (P : Measure Ω) :
    HasIndependentPhases β Ξ P = (IndepFun β Ξ P ∧ iIndepFun (fun ℓ ω ↦ β ω ℓ) P) := rfl

/-- Unfolding characterization of `HasIndependentPhases`. -/
@[simp, grind =]
theorem hasIndependentPhases_iff {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    {P : Measure Ω} :
    HasIndependentPhases β Ξ P ↔ IndepFun β Ξ P ∧ iIndepFun (fun ℓ ω ↦ β ω ℓ) P := .rfl

/-- Equation  for path power $\kappa = p$: $\beta_\ell \perp p_{\ell'}$
for all $\ell, \ell'$. -/
theorem HasIndependentPhases.indepFun_p {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    {P : Measure Ω} (h : HasIndependentPhases β Ξ P) (ℓ ℓ' : Fin L) :
    IndepFun (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω ℓ').p) P :=
  h.1.comp (measurable_pi_apply ℓ) (measurable_pathParams_p.comp (measurable_pi_apply ℓ'))

/-- Equation  for path delay $\kappa = \tau$:
$\beta_\ell \perp \tau_{\ell'}$ for all $\ell, \ell'$. -/
theorem HasIndependentPhases.indepFun_τ {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    {P : Measure Ω} (h : HasIndependentPhases β Ξ P) (ℓ ℓ' : Fin L) :
    IndepFun (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω ℓ').τ) P :=
  h.1.comp (measurable_pi_apply ℓ) (measurable_pathParams_τ.comp (measurable_pi_apply ℓ'))

/-- Equation  for Doppler shift $\kappa = \nu$:
$\beta_\ell \perp \nu_{\ell'}$ for all $\ell, \ell'$. -/
theorem HasIndependentPhases.indepFun_ν {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    {P : Measure Ω} (h : HasIndependentPhases β Ξ P) (ℓ ℓ' : Fin L) :
    IndepFun (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω ℓ').ν) P :=
  h.1.comp (measurable_pi_apply ℓ) (measurable_pathParams_ν.comp (measurable_pi_apply ℓ'))

/-- Equation  for receive DoA $\kappa = \theta^{(\mathrm{R})}$:
$\beta_\ell \perp \theta_{\ell'}^{(\mathrm{R})}$ for all $\ell, \ell'$. -/
theorem HasIndependentPhases.indepFun_θ_R {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    {P : Measure Ω} (h : HasIndependentPhases β Ξ P) (ℓ ℓ' : Fin L) :
    IndepFun (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω ℓ').θ_R) P :=
  h.1.comp (measurable_pi_apply ℓ) (measurable_pathParams_θ_R.comp (measurable_pi_apply ℓ'))

/-- Equation  for transmit DoD $\kappa = \theta^{(\mathrm{T})}$:
$\beta_\ell \perp \theta_{\ell'}^{(\mathrm{T})}$ for all $\ell, \ell'$. -/
theorem HasIndependentPhases.indepFun_θ_T {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    {P : Measure Ω} (h : HasIndependentPhases β Ξ P) (ℓ ℓ' : Fin L) :
    IndepFun (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω ℓ').θ_T) P :=
  h.1.comp (measurable_pi_apply ℓ) (measurable_pathParams_θ_T.comp (measurable_pi_apply ℓ'))

/-- Equation : $\beta_\ell \perp \beta_{\ell'}$ for all distinct paths
$\ell \neq \ell'$. -/
theorem HasIndependentPhases.indepFun_phase_ne {L : ℕ} {β : Ω → Fin L → ℝ}
    {Ξ : Ω → ChannelParams L} {P : Measure Ω} (h : HasIndependentPhases β Ξ P)
    {ℓ ℓ' : Fin L} (hne : ℓ ≠ ℓ') :
    IndepFun (fun ω ↦ β ω ℓ) (fun ω ↦ β ω ℓ') P :=
  h.2.indepFun hne

/-- Marginal conditional phase uniformity  (`letter_arxiv.tex:206-208`):
$\beta_\ell \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi])$ for all $\ell = 1, \ldots, L$,
stated using Mathlib's `ProbabilityTheory.HasCondDistrib`. -/
def HasMarginalCondUniformPhases {L : ℕ} (β : Ω → Fin L → ℝ) (Ξ : Ω → ChannelParams L)
    (z : Ω → 𝓩) (P : Measure Ω) : Prop :=
  ∀ ℓ : Fin L,
    HasCondDistrib (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω, z ω))
      (Kernel.const _ uniformTwoPiMeasure) P

/-- Definitional expansion of `HasMarginalCondUniformPhases`. -/
theorem hasMarginalCondUniformPhases_def {L : ℕ} (β : Ω → Fin L → ℝ)
    (Ξ : Ω → ChannelParams L) (z : Ω → 𝓩) (P : Measure Ω) :
    HasMarginalCondUniformPhases β Ξ z P =
      (∀ ℓ : Fin L,
        HasCondDistrib (fun ω ↦ β ω ℓ) (fun ω ↦ (Ξ ω, z ω))
          (Kernel.const _ uniformTwoPiMeasure) P) := rfl

/-- Joint conditional phase uniformity given $(\bm{\Xi}, \bm{z})$:
$\bm{\beta} \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi]^L)$, combining marginal conditional
uniformity  with conditional inter-path phase independence
 as required by Appendix A (,
`letter_arxiv.tex:292`). -/
def HasJointCondUniformPhases {L : ℕ} (β : Ω → Fin L → ℝ) (Ξ : Ω → ChannelParams L)
    (z : Ω → 𝓩) (P : Measure Ω) : Prop :=
  HasCondDistrib β (fun ω ↦ (Ξ ω, z ω)) (Kernel.const _ (uniformPhaseVecMeasure L)) P

/-- Definitional expansion of `HasJointCondUniformPhases`. -/
theorem hasJointCondUniformPhases_def {L : ℕ} (β : Ω → Fin L → ℝ)
    (Ξ : Ω → ChannelParams L) (z : Ω → 𝓩) (P : Measure Ω) :
    HasJointCondUniformPhases β Ξ z P =
      HasCondDistrib β (fun ω ↦ (Ξ ω, z ω)) (Kernel.const _ (uniformPhaseVecMeasure L)) P := rfl

/-- Joint conditional phase uniformity $\bm{\beta} \mid (\bm{\Xi}, \bm{z}) \sim
\mathcal{U}([0, 2\pi]^L)$ implies marginal conditional phase uniformity
$\beta_\ell \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi])$ for every path $\ell$. -/
theorem HasJointCondUniformPhases.toMarginal {P : Measure Ω} [SFinite P] {L : ℕ}
    {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L} {z : Ω → 𝓩}
    (h : HasJointCondUniformPhases β Ξ z P) :
    HasMarginalCondUniformPhases β Ξ z P := by
  intro ℓ
  have hcomp := HasCondDistrib.comp_left h (measurable_pi_apply ℓ)
  have hker : (Kernel.const (ChannelParams L × 𝓩) (uniformPhaseVecMeasure L)).map
      (Function.eval ℓ) = Kernel.const (ChannelParams L × 𝓩) uniformTwoPiMeasure := by
    ext x s hs
    rw [Kernel.map_apply _ (measurable_pi_apply ℓ), Kernel.const_apply, Kernel.const_apply,
      (measurePreserving_eval_uniformPhaseVecMeasure L ℓ).map_eq]
  rwa [hker] at hcomp

/-- Marginal conditional phase uniformity implies prior phase uniformity (`HasUniformPhases`). -/
theorem HasMarginalCondUniformPhases.hasUniformPhases {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L} {z : Ω → 𝓩}
    (h : HasMarginalCondUniformPhases β Ξ z P) :
    HasUniformPhases β P :=
  fun ℓ ↦ (h ℓ).hasLaw_of_const

/-- Under Assumptions 1 (`HasUniformPhases`) and 2 (`HasIndependentPhases`), the phase vector
$\bm{\beta}$ has joint product law `uniformPhaseVecMeasure L`. -/
theorem hasLaw_uniformPhaseVecMeasure {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L}
    (hunif : HasUniformPhases β P) (hind : HasIndependentPhases β Ξ P) :
    HasLaw β (uniformPhaseVecMeasure L) P where
  aemeasurable := AEMeasurable.of_eval fun ℓ ↦ (hunif ℓ).aemeasurable
  map_eq := by
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map fun ℓ ↦ (hunif ℓ).aemeasurable).mp hind.2
    rw [uniformPhaseVecMeasure_def]
    refine hmap.trans ?_
    congr 1
    ext ℓ : 1
    exact (hunif ℓ).map_eq

/-- Whenever $\bm{\beta}$ satisfies Assumptions 1 and 2 and is independent of $(\bm{\Xi}, \bm{z})$
(as deduced via $d$-separation in Section III-A, `letter_arxiv.tex:224`), joint conditional phase
uniformity `HasJointCondUniformPhases β Ξ z P` holds. -/
theorem hasJointCondUniformPhases_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L} {z : Ω → 𝓩}
    (hunif : HasUniformPhases β P) (hind : HasIndependentPhases β Ξ P)
    (hΞ : AEMeasurable Ξ P) (hz : AEMeasurable z P)
    (hind_z : IndepFun β (fun ω ↦ (Ξ ω, z ω)) P) :
    HasJointCondUniformPhases β Ξ z P := by
  have hlaw := hasLaw_uniformPhaseVecMeasure hunif hind
  have hprod : AEMeasurable (fun ω ↦ (Ξ ω, z ω)) P := hΞ.prodMk hz
  refine ⟨hprod.prodMk hlaw.aemeasurable, ?_⟩
  rw [Measure.compProd_const, ← hlaw.map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map hprod hlaw.aemeasurable).mp hind_z.symm

end Assumptions

/-! ### 3. Conditional-Expectation Factorization and Inner Phase Expectations -/

section InnerPhaseCondExp

variable {Ω 𝓩 : Type*} [mΩ : MeasurableSpace Ω] [m𝓩 : MeasurableSpace 𝓩]

/-- General conditional-expectation factorization lemma for constant conditional distributions:
if $Y \mid X \sim \nu$ (`HasCondDistrib Y X (Kernel.const _ ν) P`), $g : \mathcal{X} \to \mathbb{C}$
is integrable along $X$, and $h : \mathcal{Y} \to \mathbb{C}$ is bounded measurable with
$\int y, h(y) \, d\nu(y) = c$, then for any measurable projection $\pi : \mathcal{X} \to
\mathcal{W}$,
$P[g(X) h(Y) \mid \sigma(\pi \circ X)] =^{\text{a.e.}}_P c \cdot P[g(X) \mid \sigma(\pi \circ X)]$.
-/
theorem condExp_mul_of_hasCondDistrib_const
    {𝓧 𝓨 𝓦 : Type*} [m𝓧 : MeasurableSpace 𝓧] [m𝓨 : MeasurableSpace 𝓨]
    [m𝓦 : MeasurableSpace 𝓦]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} (hX : Measurable X) (hY : Measurable Y)
    (hcond : HasCondDistrib Y X (Kernel.const 𝓧 ν) P)
    {g : 𝓧 → ℂ} (hg_meas : StronglyMeasurable g) (hg_int : Integrable (fun ω ↦ g (X ω)) P)
    {h : 𝓨 → ℂ} (hh_meas : StronglyMeasurable h) (hh_bdd : ∀ y, ‖h y‖ ≤ 1)
    {π : 𝓧 → 𝓦} (hπ : Measurable π) :
    P[fun ω ↦ g (X ω) * h (Y ω) | m𝓦.comap (fun ω ↦ π (X ω))] =ᵐ[P]
      (∫ y, h y ∂ν) • P[fun ω ↦ g (X ω) | m𝓦.comap (fun ω ↦ π (X ω))] := by
  have hm : m𝓦.comap (fun ω ↦ π (X ω)) ≤ mΩ := (hπ.comp hX).comap_le
  have hprod_int : Integrable (fun ω ↦ g (X ω) * h (Y ω)) P :=
    (Integrable.bdd_mul hg_int (hh_meas.comp_measurable hY).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hh_bdd (Y ω))).congr (ae_of_all _ fun ω ↦ mul_comm _ _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hprod_int
    (fun s _ _ ↦ (integrable_condExp.smul _).integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.const_smul _).aestronglyMeasurable).symm
  obtain ⟨u, hu, rfl⟩ := hs
  let t : Set 𝓧 := π ⁻¹' u
  have ht : MeasurableSet t := hπ hu
  have hpre : (fun ω ↦ π (X ω)) ⁻¹' u = X ⁻¹' t := rfl
  rw [Pi.smul_def, integral_smul, setIntegral_condExp hm hg_int ⟨u, hu, rfl⟩, hpre]
  have lhs_ind : ∫ ω in X ⁻¹' t, g (X ω) ∂P = ∫ x, t.indicator g x ∂P.map X := by
    rw [← integral_indicator (hX ht),
      integral_map hX.aemeasurable (hg_meas.indicator ht).aestronglyMeasurable]
    rfl
  have rhs_ind : ∫ ω in X ⁻¹' t, g (X ω) * h (Y ω) ∂P =
      ∫ p : 𝓧 × 𝓨, t.indicator g p.1 * h p.2 ∂(P.map X).prod ν := by
    rw [← integral_indicator (hX ht)]
    have heq : Set.indicator (X ⁻¹' t) (fun ω ↦ g (X ω) * h (Y ω)) =
        fun ω ↦ (fun p : 𝓧 × 𝓨 ↦ t.indicator g p.1 * h p.2) (X ω, Y ω) := by
      ext ω
      by_cases hω : X ω ∈ t <;> simp [hω]
    rw [heq, ← integral_map (hX.prodMk hY).aemeasurable, hcond.map_eq, Measure.compProd_const]
    exact ((hg_meas.indicator ht).comp_measurable measurable_fst).mul
      (hh_meas.comp_measurable measurable_snd) |>.aestronglyMeasurable
  rw [lhs_ind, rhs_ind, integral_prod_mul, smul_eq_mul, mul_comm]

/-- Under marginal conditional phase uniformity , the inner conditional
expectation $\mathbb{E}[\mathrm{e}^{-j\beta_\ell} \mid \bm{\Xi}, \bm{z}]$ vanishes almost everywhere
(`letter_arxiv.tex:292`). -/
theorem condExp_exp_neg_I_phase_ae_eq_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L} {z : Ω → 𝓩}
    (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hcond : HasMarginalCondUniformPhases β Ξ z P) (ℓ : Fin L) :
    P[fun ω ↦ Complex.exp (-Complex.I * (β ω ℓ : ℂ)) |
      (inferInstance : MeasurableSpace (ChannelParams L × 𝓩)).comap (fun ω ↦ (Ξ ω, z ω))]
        =ᵐ[P] 0 := by
  have h1 := condExp_mul_of_hasCondDistrib_const (hΞ.prodMk hz)
    ((measurable_pi_apply ℓ).comp hβ) (hcond ℓ)
    (g := fun _ ↦ (1 : ℂ)) stronglyMeasurable_const (integrable_const 1)
    stronglyMeasurable_exp_neg_I_real
    (fun θ ↦ by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
    (π := fun x ↦ x) measurable_id
  simp only [one_mul, integral_exp_neg_I_mul_uniformTwoPiMeasure, zero_smul] at h1
  exact h1

/-- Under joint conditional phase uniformity $\bm{\beta} \mid (\bm{\Xi}, \bm{z}) \sim
\mathcal{U}([0, 2\pi]^L)$, the inner conditional expectation
$\mathbb{E}[\mathrm{e}^{-j\beta_\ell}\mathrm{e}^{j\beta_{\ell'}} \mid \bm{\Xi}, \bm{z}]$ equals
$1$ if $\ell = \ell'$ and $0$ if $\ell \neq \ell'$ almost everywhere (`letter_arxiv.tex:292`). -/
theorem condExp_exp_phase_pair_ae_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ}
    {β : Ω → Fin L → ℝ} {Ξ : Ω → ChannelParams L} {z : Ω → 𝓩}
    (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hcond : HasJointCondUniformPhases β Ξ z P) (ℓ ℓ' : Fin L) :
    P[fun ω ↦ Complex.exp (-Complex.I * (β ω ℓ : ℂ)) *
        Complex.exp (Complex.I * (β ω ℓ' : ℂ)) |
      (inferInstance : MeasurableSpace (ChannelParams L × 𝓩)).comap (fun ω ↦ (Ξ ω, z ω))] =ᵐ[P]
        fun _ ↦ if ℓ = ℓ' then (1 : ℂ) else 0 := by
  have h1 := condExp_mul_of_hasCondDistrib_const (hΞ.prodMk hz) hβ hcond
    (g := fun _ ↦ (1 : ℂ)) stronglyMeasurable_const (integrable_const 1)
    (h := fun b : Fin L → ℝ ↦
      Complex.exp (-Complex.I * (b ℓ : ℂ)) * Complex.exp (Complex.I * (b ℓ' : ℂ)))
    ((stronglyMeasurable_exp_neg_I_real.comp_measurable (measurable_pi_apply ℓ)).mul
      (stronglyMeasurable_exp_I_real.comp_measurable (measurable_pi_apply ℓ')))
    (fun b ↦ by
      rw [norm_mul,
        show -Complex.I * (b ℓ : ℂ) = ((-b ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (b ℓ' : ℂ) = ((b ℓ' : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one])
    (π := fun x ↦ x) measurable_id
  simp only [one_mul, integral_exp_phase_pair_uniformPhaseVecMeasure] at h1
  refine h1.trans ?_
  rw [condExp_const (hΞ.prodMk hz).comap_le (1 : ℂ)]
  exact ae_of_all _ fun _ ↦ by simp

end InnerPhaseCondExp

end Papers.arxiv_2406_04282
