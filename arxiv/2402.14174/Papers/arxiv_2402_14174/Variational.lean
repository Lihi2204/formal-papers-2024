module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v1), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import Papers.arxiv_2402_14174.LQGDefs

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# KL-Regularized Variational Principle, Bellman Action-Value Step, and Gaussian Quadratic Tilt

Temperature-scaled Kullback–Leibler variational duality (Donsker–Varadhan / Dupuis–Ellis Gibbs
variational formula), single-stage dynamic-programming Fubini reduction to the Bellman action-value
function, closed-form multivariate Gaussian posteriors under positive-semidefinite quadratic tilts,
and counterexamples for the boundary cases of Lemma 1 in Lidard et al., *Blending Data-Driven Priors
in Dynamic Games* (`arXiv:2402.14174v1`).

## Main declarations

* `Papers.arxiv_2402_14174.scaledGibbsPosterior`,
  `Papers.arxiv_2402_14174.scaledGibbsFreeEnergy`: temperature-scaled Gibbs posterior and free
  energy $-\lambda \log \int e^{-q(u)/\lambda}\,\mathrm{d}\gamma$ built on
  `ProbabilityTheory.gibbsPosterior` and `ProbabilityTheory.gibbsPartition`.
* `Papers.arxiv_2402_14174.integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_add`,
  `Papers.arxiv_2402_14174.scaledGibbsFreeEnergy_le_integral_add_mul_klDiv`,
  `Papers.arxiv_2402_14174.integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff`,
  `Papers.arxiv_2402_14174.isLeast_scaledGibbsFreeEnergy`,
  `Papers.arxiv_2402_14174.existsUnique_scaledGibbsPosterior_minimizer`: real-valued scaled
  KL-regularized variational identity, sharp lower bound, and unique minimizer at $\lambda > 0$.
* `Papers.arxiv_2402_14174.coe_scaledGibbsFreeEnergy_le_integral_add_klPenalty`,
  `Papers.arxiv_2402_14174.integral_add_klPenalty_eq_coe_scaledGibbsFreeEnergy_iff`,
  `Papers.arxiv_2402_14174.integral_scaledGibbsPosterior_add_klPenalty`,
  `Papers.arxiv_2402_14174.stagePolicyStep_eq_integral_bellmanActionValue`,
  `Papers.arxiv_2402_14174.dupuis_variational_kernel`: extended-real `klPenalty` variational
  bounds, single-stage Bellman Fubini identity, and bounded-measurable kernel specialization.
* `Papers.arxiv_2402_14174.gaussianTiltCov`, `Papers.arxiv_2402_14174.gaussianTiltMean`,
  `Papers.arxiv_2402_14174.posDef_gaussianTiltCov`,
  `Papers.arxiv_2402_14174.inv_gaussianTiltCov`,
  `Papers.arxiv_2402_14174.gaussianTiltMean_firstOrder`,
  `Papers.arxiv_2402_14174.bddBelow_quad_of_posDef`,
  `Papers.arxiv_2402_14174.scaledGibbsPosterior_multivariateGaussian_quad`,
  `Papers.arxiv_2402_14174.scaledGibbsFreeEnergy_multivariateGaussian_quad`: closed-form Gaussian
  posterior covariance, mean, first-order optimality equation, measure identity, and free energy.
* `Papers.arxiv_2402_14174.dupuisCounterexampleQ`,
  `Papers.arxiv_2402_14174.dupuis_unrepaired_omitted_div_counterexample`,
  `Papers.arxiv_2402_14174.dupuis_zero_reg_counterexample`: bounded measurable counterexamples on
  `EuclideanSpace ℝ (Fin 1)` for the unscaled exponent and $\lambda = 0$ boundary in Lemma 1.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 200–209: `stagePolicyStep_eq_integral_bellmanActionValue`,
    `coe_scaledGibbsFreeEnergy_le_integral_add_klPenalty`,
    `integral_add_klPenalty_eq_coe_scaledGibbsFreeEnergy_iff`.
  * Lines 225–243: `scaledGibbsPosterior`,
    `scaledGibbsFreeEnergy`, `scaledGibbsPosterior_apply`, `isLeast_scaledGibbsFreeEnergy`,
    `existsUnique_scaledGibbsPosterior_minimizer`, `dupuis_variational_kernel`.
* `subtex/appendix.tex`:
  * Lines 6–47:
    `integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_add`,
    `scaledGibbsFreeEnergy_le_integral_add_mul_klDiv`,
    `integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff`,
    `scaledGibbsPosterior_multivariateGaussian_quad`.

## Formalization Notes

In `arXiv:2402.14174v1`, Lemma 1 (`\label{lem:Dupuis}`, `subtex/formulation.tex` lines 225–240)
contains two statement discrepancies relative to Appendix A (`\label{apdx:proof_lem_Dupuis}`,
`subtex/appendix.tex` lines 6–47):

1. On the left-hand side of `\label{eqn: dupuis_lemma}`, the integrand is printed as
   $e^{-\mathcal{Q}(x, u)}$ without dividing the exponent by $\lambda$, whereas both the closed-form
   minimizer formula in Lemma 1 and lines 24–25 of `\label{apdx:proof_lem_Dupuis}` use
   $e^{-\mathcal{Q}(x, u)/\lambda}$ (`dupuis_unrepaired_omitted_div_counterexample`).
2. Lemma 1 quantifies over $\lambda \ge 0$, whereas at $\lambda = 0$ the left-hand side vanishes
   identically while the right-hand side equals $\inf_{\pi} \mathbb{E}^\pi[\mathcal{Q}(x, u)]$
   (`dupuis_zero_reg_counterexample`). Both items are resolved by requiring `0 < reg` and scaling
   the potential by `reg` in `scaledGibbsFreeEnergy` and `dupuis_variational_kernel`.
-/

public section

open InformationTheory MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_14174

/-! ### 1. Temperature-Scaled KL-Regularized Gibbs Variational Principle -/

section ScaledGibbsVariational

variable {α : Type*} [MeasurableSpace α]

/-- Temperature-scaled Gibbs posterior $\pi^*$ with density proportional to
$\exp(-q(u) / \mathrm{reg})$ relative to reference measure `γ`. -/
noncomputable def scaledGibbsPosterior (γ : Measure α) (reg : ℝ) (q : α → ℝ) : Measure α :=
  gibbsPosterior γ (fun u ↦ q u / reg)

lemma scaledGibbsPosterior_def (γ : Measure α) (reg : ℝ) (q : α → ℝ) :
    scaledGibbsPosterior γ reg q = gibbsPosterior γ (fun u ↦ q u / reg) := by rfl

/-- Temperature-scaled Gibbs free energy
$-\mathrm{reg} \cdot \log \int \exp(-q(u) / \mathrm{reg})\,\mathrm{d}\gamma(u)$. -/
noncomputable def scaledGibbsFreeEnergy (γ : Measure α) (reg : ℝ) (q : α → ℝ) : ℝ :=
  -reg * Real.log (gibbsPartition γ (fun u ↦ q u / reg))

lemma scaledGibbsFreeEnergy_def (γ : Measure α) (reg : ℝ) (q : α → ℝ) :
    scaledGibbsFreeEnergy γ reg q = -reg * Real.log (gibbsPartition γ (fun u ↦ q u / reg)) := by rfl

/-- Explicit Bochner-integral formula for `scaledGibbsFreeEnergy`. -/
theorem scaledGibbsFreeEnergy_eq_neg_mul_log_integral (γ : Measure α) (reg : ℝ) (q : α → ℝ) :
    scaledGibbsFreeEnergy γ reg q = -reg * Real.log (∫ u, Real.exp (-q u / reg) ∂γ) := by
  rw [scaledGibbsFreeEnergy_def, gibbsPartition_eq_integral]
  simp only [neg_div]

/-- Identification of `scaledGibbsPosterior` with `γ.tilted (fun u ↦ -(q u / reg))`. -/
theorem scaledGibbsPosterior_eq_tilted (γ : Measure α) (reg : ℝ) (q : α → ℝ) :
    scaledGibbsPosterior γ reg q = γ.tilted (fun u ↦ -(q u / reg)) := by
  rw [scaledGibbsPosterior_def, gibbsPosterior_eq_tilted]

/-- Evaluation of `scaledGibbsPosterior` on a measurable set `s` as the normalized Boltzmann–Gibbs
density integral against `γ`. -/
theorem scaledGibbsPosterior_apply (γ : Measure α) (reg : ℝ) (q : α → ℝ) {s : Set α}
    (hs : MeasurableSet s) :
    scaledGibbsPosterior γ reg q s =
      ∫⁻ u in s,
        ENNReal.ofReal (Real.exp (-q u / reg) / ∫ v, Real.exp (-q v / reg) ∂γ) ∂γ := by
  rw [scaledGibbsPosterior_def, gibbsPosterior_apply γ _ hs]
  refine setLIntegral_congr_fun hs fun u _ ↦ ?_
  rw [gibbsDensity_apply, gibbsPartition_eq_integral, inv_mul_eq_div]
  simp only [neg_div]

/-- Shifting the potential `q` by an additive constant leaves `scaledGibbsPosterior` invariant. -/
theorem scaledGibbsPosterior_add_const (γ : Measure α) (reg : ℝ) (q : α → ℝ) (c : ℝ) :
    scaledGibbsPosterior γ reg (fun u ↦ q u + c) = scaledGibbsPosterior γ reg q := by
  rw [scaledGibbsPosterior_def, scaledGibbsPosterior_def]
  rw [show (fun u ↦ (q u + c) / reg) = fun u ↦ q u / reg + c / reg from
    funext fun u ↦ add_div (q u) c reg, gibbsPosterior_add_const]

private lemma bddBelow_div_reg {γ : Measure α} {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ}
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) : ∃ M' : ℝ, ∀ᵐ u ∂γ, M' ≤ q u / reg := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨M / reg, hM.mono fun _ hu ↦ div_le_div_of_nonneg_right hu hreg.le⟩

/-- Shifting a lower-bounded `γ`-almost-everywhere measurable potential `q` by an additive constant
`c` shifts `scaledGibbsFreeEnergy` by `+ c` whenever `0 < reg` and `γ` is a probability measure. -/
theorem scaledGibbsFreeEnergy_add_const {γ : Measure α} [IsProbabilityMeasure γ] {reg : ℝ}
    (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) (c : ℝ) :
    scaledGibbsFreeEnergy γ reg (fun u ↦ q u + c) = scaledGibbsFreeEnergy γ reg q + c := by
  have hZ : 0 < gibbsPartition γ (fun u ↦ q u / reg) :=
    gibbsPartition_pos_of_bddBelow (hq.div_const reg) (bddBelow_div_reg hreg hbdd)
  have hdiv : (fun u ↦ (q u + c) / reg) = fun u ↦ q u / reg + c / reg :=
    funext fun u ↦ add_div (q u) c reg
  rw [scaledGibbsFreeEnergy_def, scaledGibbsFreeEnergy_def, hdiv, gibbsPartition_add_const,
    Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  linarith [mul_div_cancel₀ c hreg.ne']

/-- For `0 < reg`, probability measure `γ`, and `γ`-almost-everywhere measurable lower-bounded
potential `q`, `scaledGibbsPosterior γ reg q` is a probability measure. -/
theorem isProbabilityMeasure_scaledGibbsPosterior {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    IsProbabilityMeasure (scaledGibbsPosterior γ reg q) := by
  rw [scaledGibbsPosterior_def]
  exact isProbabilityMeasure_gibbsPosterior_of_bddBelow (hq.div_const reg)
    (bddBelow_div_reg hreg hbdd)

/-- For `0 < reg`, probability measure `γ`, and `γ`-almost-everywhere measurable lower-bounded
potential `q`, `klDiv (scaledGibbsPosterior γ reg q) γ` is finite. -/
theorem klDiv_scaledGibbsPosterior_self_ne_top {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    klDiv (scaledGibbsPosterior γ reg q) γ ≠ ∞ := by
  rw [scaledGibbsPosterior_def]
  exact klDiv_gibbsPosterior_self_ne_top (hq.div_const reg) (bddBelow_div_reg hreg hbdd)

/-- For `0 < reg`, probability measure `γ`, and `γ`-almost-everywhere measurable lower-bounded
potential `q`, `q` is Bochner integrable under `scaledGibbsPosterior γ reg q`. -/
theorem integrable_scaledGibbsPosterior {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    Integrable q (scaledGibbsPosterior γ reg q) := by
  rw [scaledGibbsPosterior_def]
  exact ((integrable_self_gibbsPosterior_of_bddBelow (hq.div_const reg)
    (bddBelow_div_reg hreg hbdd)).const_mul reg).congr
    (ae_of_all _ fun u ↦ mul_div_cancel₀ (q u) hreg.ne')

private lemma klDiv_scaledGibbsPosterior_ne_top {γ μ : Measure α} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) (hq_int : Integrable q μ) (hkl : klDiv μ γ ≠ ∞) :
    klDiv μ (scaledGibbsPosterior γ reg q) ≠ ∞ := by
  rw [scaledGibbsPosterior_def]
  exact klDiv_gibbsPosterior_ne_top_of_integrable (hq.div_const reg) (bddBelow_div_reg hreg hbdd)
    (hq_int.div_const reg) hkl

/-- Exact scaled KL-regularized decomposition identity: for probability measures `γ` and `μ`,
`0 < reg`, lower-bounded `γ`-almost-everywhere measurable `q`, `Integrable q μ`, and
`klDiv μ γ ≠ ∞`, the regularized objective equals `scaledGibbsFreeEnergy γ reg q` plus
`reg * (klDiv μ (scaledGibbsPosterior γ reg q)).toReal`. -/
theorem integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_add {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ}
    (hq : AEMeasurable q γ) (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u)
    (hq_int : Integrable q μ) (hkl : klDiv μ γ ≠ ∞) :
    (∫ u, q u ∂μ) + reg * (klDiv μ γ).toReal =
      scaledGibbsFreeEnergy γ reg q + reg * (klDiv μ (scaledGibbsPosterior γ reg q)).toReal := by
  have hid := toReal_klDiv_add_integral_eq_klDiv_gibbsPosterior_sub_log
    (hq.div_const reg) (bddBelow_div_reg hreg hbdd) (hq_int.div_const reg) hkl
  rw [integral_div, ← scaledGibbsPosterior_def] at hid
  rw [scaledGibbsFreeEnergy_def]
  linarith [congrArg (reg * ·) hid, mul_div_cancel₀ (∫ u, q u ∂μ) hreg.ne']

/-- Real-valued scaled KL-regularized variational lower bound:
`scaledGibbsFreeEnergy γ reg q ≤ (∫ u, q u ∂μ) + reg * (klDiv μ γ).toReal`. -/
theorem scaledGibbsFreeEnergy_le_integral_add_mul_klDiv {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ}
    (hq : AEMeasurable q γ) (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u)
    (hq_int : Integrable q μ) (hkl : klDiv μ γ ≠ ∞) :
    scaledGibbsFreeEnergy γ reg q ≤ (∫ u, q u ∂μ) + reg * (klDiv μ γ).toReal := by
  rw [integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_add hreg hq hbdd hq_int hkl]
  exact le_add_of_nonneg_right (mul_nonneg hreg.le ENNReal.toReal_nonneg)

/-- Equality characterization in the scaled KL-regularized variational bound: among probability
measures `μ` with `Integrable q μ` and `klDiv μ γ ≠ ∞`, equality with
`scaledGibbsFreeEnergy γ reg q` holds if and only if `μ = scaledGibbsPosterior γ reg q`. -/
theorem integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ}
    (hq : AEMeasurable q γ) (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u)
    (hq_int : Integrable q μ) (hkl : klDiv μ γ ≠ ∞) :
    (∫ u, q u ∂μ) + reg * (klDiv μ γ).toReal = scaledGibbsFreeEnergy γ reg q ↔
      μ = scaledGibbsPosterior γ reg q := by
  let _ := isProbabilityMeasure_scaledGibbsPosterior hreg hq hbdd
  have hne := klDiv_scaledGibbsPosterior_ne_top hreg hq hbdd hq_int hkl
  rw [integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_add hreg hq hbdd hq_int hkl,
    add_eq_left, mul_eq_zero, ENNReal.toReal_eq_zero_iff]
  simp only [hreg.ne', false_or, hne, or_false, klDiv_eq_zero_iff]

/-- Attainment of `scaledGibbsFreeEnergy γ reg q` at `scaledGibbsPosterior γ reg q`. -/
theorem integral_scaledGibbsPosterior_add_mul_klDiv {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    (∫ u, q u ∂(scaledGibbsPosterior γ reg q)) +
        reg * (klDiv (scaledGibbsPosterior γ reg q) γ).toReal =
      scaledGibbsFreeEnergy γ reg q := by
  let _ := isProbabilityMeasure_scaledGibbsPosterior hreg hq hbdd
  exact (integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff hreg hq hbdd
    (integrable_scaledGibbsPosterior hreg hq hbdd)
    (klDiv_scaledGibbsPosterior_self_ne_top hreg hq hbdd)).mpr rfl

/-- Variational `IsLeast` characterization of `scaledGibbsFreeEnergy γ reg q` over all probability
measures `μ` satisfying `klDiv μ γ ≠ ∞` and `Integrable q μ`. -/
theorem isLeast_scaledGibbsFreeEnergy {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    IsLeast ((fun μ : Measure α ↦ (∫ u, q u ∂μ) + reg * (klDiv μ γ).toReal) ''
      {μ : Measure α | IsProbabilityMeasure μ ∧ klDiv μ γ ≠ ∞ ∧ Integrable q μ})
      (scaledGibbsFreeEnergy γ reg q) := by
  refine ⟨⟨scaledGibbsPosterior γ reg q, ⟨isProbabilityMeasure_scaledGibbsPosterior hreg hq hbdd,
    klDiv_scaledGibbsPosterior_self_ne_top hreg hq hbdd,
    integrable_scaledGibbsPosterior hreg hq hbdd⟩,
    integral_scaledGibbsPosterior_add_mul_klDiv hreg hq hbdd⟩, ?_⟩
  rintro _ ⟨μ, ⟨hμ, hkl, hq_int⟩, rfl⟩
  let _ := hμ
  exact scaledGibbsFreeEnergy_le_integral_add_mul_klDiv hreg hq hbdd hq_int hkl

/-- Existence and uniqueness of `scaledGibbsPosterior γ reg q` as the probability measure with
`klDiv μ γ ≠ ∞` and `Integrable q μ` attaining `scaledGibbsFreeEnergy γ reg q`. -/
theorem existsUnique_scaledGibbsPosterior_minimizer {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    ∃! μ : Measure α, IsProbabilityMeasure μ ∧ klDiv μ γ ≠ ∞ ∧ Integrable q μ ∧
      (∫ u, q u ∂μ) + reg * (klDiv μ γ).toReal = scaledGibbsFreeEnergy γ reg q := by
  refine ⟨scaledGibbsPosterior γ reg q, ⟨isProbabilityMeasure_scaledGibbsPosterior hreg hq hbdd,
    klDiv_scaledGibbsPosterior_self_ne_top hreg hq hbdd,
    integrable_scaledGibbsPosterior hreg hq hbdd,
    integral_scaledGibbsPosterior_add_mul_klDiv hreg hq hbdd⟩, fun μ ⟨hμ, hkl, hq_int, heq⟩ ↦
      by let _ := hμ; exact (integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff hreg hq hbdd
        hq_int hkl).mp heq⟩

/-- Extended-real variational lower bound with `klPenalty`: for any probability measure `μ` with
`Integrable q μ`, `scaledGibbsFreeEnergy γ reg q ≤ ∫ u, q u ∂μ + klPenalty reg μ γ` in `EReal`. -/
theorem coe_scaledGibbsFreeEnergy_le_integral_add_klPenalty {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ}
    (hq : AEMeasurable q γ) (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) (hq_int : Integrable q μ) :
    ((scaledGibbsFreeEnergy γ reg q : ℝ) : EReal) ≤
      ((∫ u, q u ∂μ : ℝ) : EReal) + klPenalty reg μ γ := by
  by_cases hkl : klDiv μ γ = ∞
  · rw [klPenalty_eq_top_of_pos hreg hkl, EReal.coe_add_top]
    exact le_top
  · rw [klPenalty_of_ne_top reg hkl, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact scaledGibbsFreeEnergy_le_integral_add_mul_klDiv hreg hq hbdd hq_int hkl

/-- Extended-real attainment of `scaledGibbsFreeEnergy γ reg q` at `scaledGibbsPosterior γ reg q`
using `klPenalty`. -/
theorem integral_scaledGibbsPosterior_add_klPenalty {γ : Measure α} [IsProbabilityMeasure γ]
    {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ} (hq : AEMeasurable q γ)
    (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) :
    ((∫ u, q u ∂(scaledGibbsPosterior γ reg q) : ℝ) : EReal) +
        klPenalty reg (scaledGibbsPosterior γ reg q) γ =
      ((scaledGibbsFreeEnergy γ reg q : ℝ) : EReal) := by
  rw [klPenalty_of_ne_top reg (klDiv_scaledGibbsPosterior_self_ne_top hreg hq hbdd),
    ← EReal.coe_add, integral_scaledGibbsPosterior_add_mul_klDiv hreg hq hbdd]

/-- Extended-real equality characterization with `klPenalty`: for any probability measure `μ` with
`Integrable q μ`, `∫ u, q u ∂μ + klPenalty reg μ γ = scaledGibbsFreeEnergy γ reg q` in `EReal` if
and only if `μ = scaledGibbsPosterior γ reg q`. -/
theorem integral_add_klPenalty_eq_coe_scaledGibbsFreeEnergy_iff {γ μ : Measure α}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] {reg : ℝ} (hreg : 0 < reg) {q : α → ℝ}
    (hq : AEMeasurable q γ) (hbdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ q u) (hq_int : Integrable q μ) :
    ((∫ u, q u ∂μ : ℝ) : EReal) + klPenalty reg μ γ =
        ((scaledGibbsFreeEnergy γ reg q : ℝ) : EReal) ↔
      μ = scaledGibbsPosterior γ reg q := by
  refine ⟨fun heq ↦ ?_, fun hμ ↦ hμ ▸ integral_scaledGibbsPosterior_add_klPenalty hreg hq hbdd⟩
  have hkl : klDiv μ γ ≠ ∞ := fun htop ↦ by
    rw [klPenalty_eq_top_of_pos hreg htop, EReal.coe_add_top] at heq
    exact (EReal.coe_ne_top _).symm heq
  rw [klPenalty_of_ne_top reg hkl, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  exact (integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff hreg hq hbdd hq_int hkl).mp heq

end ScaledGibbsVariational

section BellmanAndKernelVariational

/-- Single-stage dynamic-programming Fubini reduction: under stage Markov kernels and a probability
disturbance law `G.distLaw t`, `stagePolicyStep` on a real continuation value `v` reduces to the
joint-action expectation of `bellmanActionValue G i t v x` plus `klPenalty`. -/
theorem stagePolicyStep_eq_integral_bellmanActionValue {ι : Type*} [Fintype ι] {T : ℕ}
    {X : Type*} [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)]
    {D : Type*} [MeasurableSpace D] (G : KLGame ι T X U D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) (t : Fin (T + 1))
    [∀ j, IsMarkovKernel (pol j t)] [IsProbabilityMeasure (G.distLaw t)] (v : X → ℝ) (x : X)
    (hint : Integrable (fun p : (∀ j, U j) × D ↦ G.stageCost i t x p.1 + v (G.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t))) :
    stagePolicyStep G i pol t (fun y ↦ (v y : EReal)) x =
      ((∫ u, bellmanActionValue G i t v x u ∂jointActionMeasure (fun j ↦ pol j t) x : ℝ) :
        EReal) + klPenalty (G.regWeight i) (pol i t x) (G.refPolicy i t x) := by
  rw [stagePolicyStep_coe_of_integrable G i pol t v x hint, MeasureTheory.integral_prod _ hint]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with u hu
  have hv_int : Integrable (fun d ↦ v (G.dyn t x u d)) (G.distLaw t) :=
    (hu.sub (integrable_const (G.stageCost i t x u))).congr
      (ae_of_all _ fun d ↦ by simp [Pi.sub_apply])
  rw [bellmanActionValue_def, integral_add (integrable_const _) hv_int, integral_const,
    probReal_univ, one_smul]

/-- Bounded-measurable Markov-kernel variational formula: for a reference Markov kernel `refPol`,
uniformly bounded measurable action-value function `Q : X → U → ℝ`, positive regularization weight
`0 < reg`, and state `x : X`, `scaledGibbsFreeEnergy (refPol x) reg (Q x)` is the least value of
`(∫ u, Q x u ∂μ) + reg * (klDiv μ (refPol x)).toReal` over all probability measures `μ` on `U` with
`klDiv μ (refPol x) ≠ ∞`, uniquely attained at `scaledGibbsPosterior (refPol x) reg (Q x)`. -/
theorem dupuis_variational_kernel {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (refPol : Kernel X U) [IsMarkovKernel refPol] {Q : X → U → ℝ}
    (hQ_meas : ∀ x, Measurable (Q x)) (hQ_bdd : ∃ B : ℝ, ∀ x u, |Q x u| ≤ B)
    {reg : ℝ} (hreg : 0 < reg) (x : X) :
    IsLeast
      ((fun μ : Measure U ↦ (∫ u, Q x u ∂μ) + reg * (klDiv μ (refPol x)).toReal) ''
        {μ : Measure U | IsProbabilityMeasure μ ∧ klDiv μ (refPol x) ≠ ∞})
      (scaledGibbsFreeEnergy (refPol x) reg (Q x)) ∧
    ∃! μ : Measure U, IsProbabilityMeasure μ ∧ klDiv μ (refPol x) ≠ ∞ ∧
      (∫ u, Q x u ∂μ) + reg * (klDiv μ (refPol x)).toReal =
        scaledGibbsFreeEnergy (refPol x) reg (Q x) := by
  obtain ⟨B, hB⟩ := hQ_bdd
  have hQx_meas : AEMeasurable (Q x) (refPol x) := (hQ_meas x).aemeasurable
  have hQx_bdd : ∃ M : ℝ, ∀ᵐ u ∂(refPol x), M ≤ Q x u :=
    ⟨-B, ae_of_all _ fun u ↦ neg_le_of_abs_le (hB x u)⟩
  have hQx_int : ∀ (μ : Measure U), IsProbabilityMeasure μ → Integrable (Q x) μ := fun μ hμ ↦ by
    let _ := hμ
    refine (integrable_const B).mono' (hQ_meas x).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    simpa only [Real.norm_eq_abs] using hB x u
  refine ⟨⟨⟨scaledGibbsPosterior (refPol x) reg (Q x),
      ⟨isProbabilityMeasure_scaledGibbsPosterior hreg hQx_meas hQx_bdd,
        klDiv_scaledGibbsPosterior_self_ne_top hreg hQx_meas hQx_bdd⟩,
      integral_scaledGibbsPosterior_add_mul_klDiv hreg hQx_meas hQx_bdd⟩, ?_⟩,
    ⟨scaledGibbsPosterior (refPol x) reg (Q x),
      ⟨isProbabilityMeasure_scaledGibbsPosterior hreg hQx_meas hQx_bdd,
        klDiv_scaledGibbsPosterior_self_ne_top hreg hQx_meas hQx_bdd,
        integral_scaledGibbsPosterior_add_mul_klDiv hreg hQx_meas hQx_bdd⟩, ?_⟩⟩
  · rintro _ ⟨μ, ⟨hμ, hkl⟩, rfl⟩
    let _ := hμ
    exact scaledGibbsFreeEnergy_le_integral_add_mul_klDiv hreg hQx_meas hQx_bdd (hQx_int μ hμ) hkl
  · rintro μ ⟨hμ, hkl, heq⟩
    let _ := hμ
    exact (integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff hreg hQx_meas hQx_bdd
      (hQx_int μ hμ) hkl).mp heq

end BellmanAndKernelVariational

/-! ### 2. Multivariate Gaussian Posterior under a Quadratic Gibbs Tilt -/

section GaussianQuadraticTilt

variable {mi : Type*} [Fintype mi] [DecidableEq mi]

/-- Posterior covariance matrix
$\Sigma^* = (\mathrm{reg}^{-1} H + \Sigma_{\mathrm{ref}}^{-1})^{-1}$ obtained by tilting a Gaussian
reference covariance `covRef` with quadratic Hessian `H` at regularization weight `reg`. -/
noncomputable def gaussianTiltCov (reg : ℝ) (covRef H : Matrix mi mi ℝ) : Matrix mi mi ℝ :=
  (reg⁻¹ • H + covRef⁻¹)⁻¹

lemma gaussianTiltCov_def (reg : ℝ) (covRef H : Matrix mi mi ℝ) :
    gaussianTiltCov reg covRef H = (reg⁻¹ • H + covRef⁻¹)⁻¹ := by rfl

/-- Posterior mean vector
$m^* = \Sigma^* (-\mathrm{reg}^{-1} g + \Sigma_{\mathrm{ref}}^{-1} \mu_{\mathrm{ref}})$ obtained by
tilting a Gaussian reference measure $\mathcal{N}(\mu_{\mathrm{ref}}, \Sigma_{\mathrm{ref}})$ with
quadratic potential $\frac{1}{2}\langle u, H u \rangle + \langle g, u \rangle + c$. -/
noncomputable def gaussianTiltMean (reg : ℝ) (μref : EuclideanSpace ℝ mi)
    (covRef H : Matrix mi mi ℝ) (g : EuclideanSpace ℝ mi) : EuclideanSpace ℝ mi :=
  (gaussianTiltCov reg covRef H).toEuclideanLin (-(reg⁻¹ • g) + covRef⁻¹.toEuclideanLin μref)

lemma gaussianTiltMean_def (reg : ℝ) (μref : EuclideanSpace ℝ mi)
    (covRef H : Matrix mi mi ℝ) (g : EuclideanSpace ℝ mi) :
    gaussianTiltMean reg μref covRef H g =
      (gaussianTiltCov reg covRef H).toEuclideanLin
        (-(reg⁻¹ • g) + covRef⁻¹.toEuclideanLin μref) := by rfl

private lemma posDef_precision_gaussianTilt {reg : ℝ} (hreg : 0 < reg) {covRef H : Matrix mi mi ℝ}
    (hcovRef : covRef.PosDef) (hH : H.PosSemidef) :
    (reg⁻¹ • H + covRef⁻¹).PosDef :=
  hcovRef.inv.posSemidef_add (hH.smul (inv_nonneg.mpr hreg.le))

/-- Whenever `0 < reg`, `covRef` is positive definite, and `H` is positive semidefinite,
`gaussianTiltCov reg covRef H` is positive definite. -/
theorem posDef_gaussianTiltCov {reg : ℝ} (hreg : 0 < reg) {covRef H : Matrix mi mi ℝ}
    (hcovRef : covRef.PosDef) (hH : H.PosSemidef) :
    (gaussianTiltCov reg covRef H).PosDef := by
  rw [gaussianTiltCov_def]
  exact (posDef_precision_gaussianTilt hreg hcovRef hH).inv

/-- Precision-matrix inversion identity `(gaussianTiltCov reg covRef H)⁻¹ = reg⁻¹ • H + covRef⁻¹`
for `0 < reg`, positive-definite `covRef`, and positive-semidefinite `H`. -/
theorem inv_gaussianTiltCov {reg : ℝ} (hreg : 0 < reg) {covRef H : Matrix mi mi ℝ}
    (hcovRef : covRef.PosDef) (hH : H.PosSemidef) :
    (gaussianTiltCov reg covRef H)⁻¹ = reg⁻¹ • H + covRef⁻¹ := by
  rw [gaussianTiltCov_def]
  have hP := posDef_precision_gaussianTilt hreg hcovRef hH
  exact Matrix.inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'))

/-- First-order linear optimality equation satisfied by `gaussianTiltMean`:
$(\mathrm{reg}\,\Sigma_{\mathrm{ref}}^{-1} + H) m^* = -g + \mathrm{reg}\,\Sigma_{\mathrm{ref}}^{-1}
\mu_{\mathrm{ref}}$. -/
theorem gaussianTiltMean_firstOrder {reg : ℝ} (hreg : 0 < reg) (μref : EuclideanSpace ℝ mi)
    {covRef H : Matrix mi mi ℝ} (hcovRef : covRef.PosDef) (hH : H.PosSemidef)
    (g : EuclideanSpace ℝ mi) :
    (reg • covRef⁻¹ + H).toEuclideanLin (gaussianTiltMean reg μref covRef H g) =
      -g + reg • covRef⁻¹.toEuclideanLin μref := by
  set P : Matrix mi mi ℝ := reg⁻¹ • H + covRef⁻¹
  have hP : P.PosDef := posDef_precision_gaussianTilt hreg hcovRef hH
  have hmat : reg • covRef⁻¹ + H = reg • P := by
    dsimp only [P]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hreg.ne', one_smul, add_comm]
  have hmul : (reg • P) * P⁻¹ = reg • (1 : Matrix mi mi ℝ) := by
    rw [smul_mul_assoc, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
  rw [hmat, gaussianTiltMean_def, gaussianTiltCov_def, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul, hmul, map_smul, map_one,
    smul_apply, one_apply_eq_self, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hreg.ne',
    one_smul]

/-- Every quadratic potential `u ↦ 2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫ + c` with
positive-definite Hessian `H` is globally bounded below on `EuclideanSpace ℝ mi`. -/
theorem bddBelow_quad_of_posDef {H : Matrix mi mi ℝ} (hH : H.PosDef)
    (g : EuclideanSpace ℝ mi) (c : ℝ) :
    ∃ M : ℝ, ∀ u : EuclideanSpace ℝ mi, M ≤ 2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫ + c := by
  set u₀ : EuclideanSpace ℝ mi := -H⁻¹.toEuclideanLin g
  have hsym : H.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  have hHu₀ : H.toEuclideanLin u₀ = -g := by
    have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne')
    dsimp only [u₀]
    rw [map_neg, ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp,
      ← map_mul, hmul, map_one, one_apply_eq_self]
  refine ⟨c - 2⁻¹ * ⟪u₀, H.toEuclideanLin u₀⟫, fun u ↦ ?_⟩
  have hnn : 0 ≤ ⟪u - u₀, H.toEuclideanLin (u - u₀)⟫ := by
    simpa only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real, star_trivial, dotProduct, mul_comm] using
      hH.posSemidef.re_dotProduct_nonneg (u - u₀).ofLp
  have hexp : ⟪u - u₀, H.toEuclideanLin (u - u₀)⟫ =
      ⟪u, H.toEuclideanLin u⟫ + 2 * ⟪g, u⟫ + ⟪u₀, H.toEuclideanLin u₀⟫ := by
    have hcross : ⟪u, H.toEuclideanLin u₀⟫ = -⟪g, u⟫ := by
      rw [hHu₀, inner_neg_right, real_inner_comm]
    have hcross' : ⟪u₀, H.toEuclideanLin u⟫ = -⟪g, u⟫ := by
      rw [← hsym u₀ u, hHu₀, inner_neg_left]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross, hcross']
    ring
  linarith

private lemma gaussian_quad_exponent_eq {reg : ℝ} (hreg : 0 < reg) (μref : EuclideanSpace ℝ mi)
    {covRef H : Matrix mi mi ℝ} (hcovRef : covRef.PosDef) (hH : H.PosSemidef)
    (g u : EuclideanSpace ℝ mi) :
    -((2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg) +
        (-⟪u - μref, covRef⁻¹.toEuclideanLin (u - μref)⟫ / 2) =
      (-⟪u - gaussianTiltMean reg μref covRef H g, (gaussianTiltCov reg covRef H)⁻¹.toEuclideanLin
          (u - gaussianTiltMean reg μref covRef H g)⟫ / 2) +
        2⁻¹ * (⟪gaussianTiltMean reg μref covRef H g,
          (gaussianTiltCov reg covRef H)⁻¹.toEuclideanLin
            (gaussianTiltMean reg μref covRef H g)⟫ - ⟪μref, covRef⁻¹.toEuclideanLin μref⟫) := by
  set P : Matrix mi mi ℝ := reg⁻¹ • H + covRef⁻¹
  set mstar : EuclideanSpace ℝ mi := gaussianTiltMean reg μref covRef H g
  have hP : P.PosDef := posDef_precision_gaussianTilt hreg hcovRef hH
  have hinv_star : (gaussianTiltCov reg covRef H)⁻¹ = P := inv_gaussianTiltCov hreg hcovRef hH
  have hsymP : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hsymRef : covRef⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hcovRef.inv.isHermitian
  have hPm : P.toEuclideanLin mstar = -(reg⁻¹ • g) + covRef⁻¹.toEuclideanLin μref := by
    have hmul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
    dsimp only [mstar]
    rw [gaussianTiltMean_def, gaussianTiltCov_def, ← Matrix.toEuclideanCLM_apply,
      ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul, hmul, map_one,
      one_apply_eq_self]
  have hPu : ⟪u, P.toEuclideanLin u⟫ =
      reg⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪u, covRef⁻¹.toEuclideanLin u⟫ := by
    dsimp only [P]
    rw [← Matrix.toEuclideanCLM_apply, map_add, map_smul, add_apply, smul_apply,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, inner_add_right,
      real_inner_smul_right]
  have hqRef : ⟪u - μref, covRef⁻¹.toEuclideanLin (u - μref)⟫ =
      ⟪u, covRef⁻¹.toEuclideanLin u⟫ - 2 * ⟪covRef⁻¹.toEuclideanLin μref, u⟫ +
        ⟪μref, covRef⁻¹.toEuclideanLin μref⟫ := by
    have hc₁ : ⟪u, covRef⁻¹.toEuclideanLin μref⟫ = ⟪covRef⁻¹.toEuclideanLin μref, u⟫ :=
      real_inner_comm _ _
    have hc₂ : ⟪μref, covRef⁻¹.toEuclideanLin u⟫ = ⟪covRef⁻¹.toEuclideanLin μref, u⟫ :=
      (hsymRef μref u).symm
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hc₁, hc₂]
    ring
  have hqStar : ⟪u - mstar, P.toEuclideanLin (u - mstar)⟫ =
      ⟪u, P.toEuclideanLin u⟫ - 2 * ⟪-(reg⁻¹ • g) + covRef⁻¹.toEuclideanLin μref, u⟫ +
        ⟪mstar, P.toEuclideanLin mstar⟫ := by
    have hc₁ : ⟪u, P.toEuclideanLin mstar⟫ = ⟪P.toEuclideanLin mstar, u⟫ := real_inner_comm _ _
    have hc₂ : ⟪mstar, P.toEuclideanLin u⟫ = ⟪P.toEuclideanLin mstar, u⟫ := (hsymP mstar u).symm
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hc₁, hc₂, hPm]
    ring
  have hlin : ⟪-(reg⁻¹ • g) + covRef⁻¹.toEuclideanLin μref, u⟫ =
      -(reg⁻¹ * ⟪g, u⟫) + ⟪covRef⁻¹.toEuclideanLin μref, u⟫ := by
    rw [inner_add_left, inner_neg_left, real_inner_smul_left]
  rw [hinv_star, hqRef, hqStar, hPu, hlin, div_eq_mul_inv (2⁻¹ * _ + _), mul_comm _ reg⁻¹]
  ring

private lemma multivariateGaussianPDFReal_mul_exp_quad {reg : ℝ} (hreg : 0 < reg)
    (μref : EuclideanSpace ℝ mi) {covRef H : Matrix mi mi ℝ} (hcovRef : covRef.PosDef)
    (hH : H.PosSemidef) (g u : EuclideanSpace ℝ mi) :
    multivariateGaussianPDFReal μref covRef u *
        Real.exp (-((2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg)) =
      (covRef.det ^ (-(1 : ℝ) / 2) / (gaussianTiltCov reg covRef H).det ^ (-(1 : ℝ) / 2) *
          Real.exp (2⁻¹ * (⟪gaussianTiltMean reg μref covRef H g,
            (gaussianTiltCov reg covRef H)⁻¹.toEuclideanLin
              (gaussianTiltMean reg μref covRef H g)⟫ - ⟪μref, covRef⁻¹.toEuclideanLin μref⟫))) *
        multivariateGaussianPDFReal (gaussianTiltMean reg μref covRef H g)
          (gaussianTiltCov reg covRef H) u := by
  set covStar := gaussianTiltCov reg covRef H
  set mstar := gaussianTiltMean reg μref covRef H g
  have hdet_star : 0 < covStar.det := (posDef_gaussianTiltCov hreg hcovRef hH).det_pos
  have hs_ne : covStar.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet_star _).ne'
  have hexp := gaussian_quad_exponent_eq hreg μref hcovRef hH g u
  set K₀ : ℝ := 2⁻¹ * (⟪mstar, covStar⁻¹.toEuclideanLin mstar⟫ -
    ⟪μref, covRef⁻¹.toEuclideanLin μref⟫)
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  have hexp' : Real.exp (-⟪u - μref, covRef⁻¹.toEuclideanLin (u - μref)⟫ / 2) *
      Real.exp (-((2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg)) =
      Real.exp (-⟪u - mstar, covStar⁻¹.toEuclideanLin (u - mstar)⟫ / 2) * Real.exp K₀ := by
    rw [← Real.exp_add, ← Real.exp_add, add_comm (-⟪u - μref, _⟫ / 2), hexp]
  rw [mul_assoc (_ * _), hexp']
  field_simp [hs_ne]

private lemma gibbsPartition_multivariateGaussian_quad_zero {reg : ℝ} (hreg : 0 < reg)
    (μref : EuclideanSpace ℝ mi) {covRef H : Matrix mi mi ℝ} (hcovRef : covRef.PosDef)
    (hH : H.PosSemidef) (g : EuclideanSpace ℝ mi) :
    gibbsPartition (multivariateGaussian μref covRef)
        (fun u ↦ (2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg) =
      (covRef.det ^ (-(1 : ℝ) / 2) / (gaussianTiltCov reg covRef H).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (2⁻¹ * (⟪gaussianTiltMean reg μref covRef H g,
          (gaussianTiltCov reg covRef H)⁻¹.toEuclideanLin
            (gaussianTiltMean reg μref covRef H g)⟫ - ⟪μref, covRef⁻¹.toEuclideanLin μref⟫)) := by
  set covStar := gaussianTiltCov reg covRef H
  set mstar := gaussianTiltMean reg μref covRef H g
  have hcovStar : covStar.PosDef := posDef_gaussianTiltCov hreg hcovRef hH
  have hpdf_int : ∫ u, multivariateGaussianPDFReal mstar covStar u = 1 := by
    have hac := multivariateGaussian_absolutelyContinuous_volume mstar hcovStar
    have h1 := Measure.integral_toReal_rnDeriv hac
    rw [probReal_univ] at h1
    rw [← h1]
    exact integral_congr_ae ((rnDeriv_multivariateGaussian hcovStar mstar).mono fun u hu ↦ by
      dsimp only; rw [hu, toReal_multivariateGaussianPDF])
  rw [gibbsPartition_eq_integral, multivariateGaussian_eq_withDensity hcovRef μref,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF μref covRef)
      (ae_of_all _ (multivariateGaussianPDF_lt_top μref covRef))]
  simp_rw [toReal_multivariateGaussianPDF, smul_eq_mul,
    multivariateGaussianPDFReal_mul_exp_quad hreg μref hcovRef hH g, integral_const_mul]
  rw [hpdf_int, mul_one]

/-- Closed-form multivariate Gaussian posterior under a quadratic Gibbs tilt: tilting
`multivariateGaussian μref covRef` (`covRef.PosDef`) at temperature `0 < reg` by
`u ↦ 2⁻¹ * ⟪u, H u⟫ + ⟪g, u⟫ + c` (`H.PosSemidef`) yields
`multivariateGaussian (gaussianTiltMean reg μref covRef H g) (gaussianTiltCov reg covRef H)`. -/
theorem scaledGibbsPosterior_multivariateGaussian_quad {reg : ℝ} (hreg : 0 < reg)
    (μref : EuclideanSpace ℝ mi) {covRef H : Matrix mi mi ℝ} (hcovRef : covRef.PosDef)
    (hH : H.PosSemidef) (g : EuclideanSpace ℝ mi) (c : ℝ) :
    scaledGibbsPosterior (multivariateGaussian μref covRef) reg
        (fun u ↦ 2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫ + c) =
      multivariateGaussian (gaussianTiltMean reg μref covRef H g)
        (gaussianTiltCov reg covRef H) := by
  rw [scaledGibbsPosterior_add_const, scaledGibbsPosterior_def, gibbsPosterior_def,
    weightedGibbsPosterior_def]
  set covStar := gaussianTiltCov reg covRef H
  set mstar := gaussianTiltMean reg μref covRef H g
  have hcovStar : covStar.PosDef := posDef_gaussianTiltCov hreg hcovRef hH
  have hdet_ref : 0 < covRef.det := hcovRef.det_pos
  have hdet_star : 0 < covStar.det := hcovStar.det_pos
  set C₀ : ℝ := (covRef.det ^ (-(1 : ℝ) / 2) / covStar.det ^ (-(1 : ℝ) / 2)) *
    Real.exp (2⁻¹ * (⟪mstar, covStar⁻¹.toEuclideanLin mstar⟫ -
      ⟪μref, covRef⁻¹.toEuclideanLin μref⟫))
  have hC₀_pos : 0 < C₀ := by positivity
  have hZ : gibbsPartition (multivariateGaussian μref covRef)
      (fun u ↦ (2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg) = C₀ :=
    gibbsPartition_multivariateGaussian_quad_zero hreg μref hcovRef hH g
  simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
    ← gibbsPartition_def, hZ]
  rw [multivariateGaussian_eq_withDensity hcovRef μref,
    multivariateGaussian_eq_withDensity hcovStar mstar,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF μref covRef) (by fun_prop)]
  refine withDensity_congr_ae (.of_forall fun u ↦ ?_)
  rw [Pi.mul_apply, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg μref covRef u)]
  congr 1
  have hpt : multivariateGaussianPDFReal μref covRef u *
      Real.exp (-((2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg)) =
      C₀ * multivariateGaussianPDFReal mstar covStar u :=
    multivariateGaussianPDFReal_mul_exp_quad hreg μref hcovRef hH g u
  calc multivariateGaussianPDFReal μref covRef u *
        (C₀⁻¹ * Real.exp (-((2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg)))
      = C₀⁻¹ * (C₀ * multivariateGaussianPDFReal mstar covStar u) := by
          rw [← hpt]; ring
    _ = multivariateGaussianPDFReal mstar covStar u := by
          rw [← mul_assoc, inv_mul_cancel₀ hC₀_pos.ne', one_mul]

/-- Closed-form free energy of a quadratic Gibbs tilt on a nondegenerate multivariate Gaussian
reference measure. -/
theorem scaledGibbsFreeEnergy_multivariateGaussian_quad {reg : ℝ} (hreg : 0 < reg)
    (μref : EuclideanSpace ℝ mi) {covRef H : Matrix mi mi ℝ} (hcovRef : covRef.PosDef)
    (hH : H.PosSemidef) (g : EuclideanSpace ℝ mi) (c : ℝ) :
    scaledGibbsFreeEnergy (multivariateGaussian μref covRef) reg
        (fun u ↦ 2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫ + c) =
      2⁻¹ * reg * (Real.log (covRef.det / (gaussianTiltCov reg covRef H).det) -
        ⟪gaussianTiltMean reg μref covRef H g,
          (gaussianTiltCov reg covRef H)⁻¹.toEuclideanLin
            (gaussianTiltMean reg μref covRef H g)⟫ +
        ⟪μref, covRef⁻¹.toEuclideanLin μref⟫) + c := by
  set covStar := gaussianTiltCov reg covRef H
  set mstar := gaussianTiltMean reg μref covRef H g
  have hdet_ref : 0 < covRef.det := hcovRef.det_pos
  have hdet_star : 0 < covStar.det := (posDef_gaussianTiltCov hreg hcovRef hH).det_pos
  set K₀ : ℝ := 2⁻¹ * (⟪mstar, covStar⁻¹.toEuclideanLin mstar⟫ -
    ⟪μref, covRef⁻¹.toEuclideanLin μref⟫)
  set C₀ : ℝ := (covRef.det ^ (-(1 : ℝ) / 2) / covStar.det ^ (-(1 : ℝ) / 2)) * Real.exp K₀
  have hC₀_pos : 0 < C₀ := by positivity
  have hZ₀ : gibbsPartition (multivariateGaussian μref covRef)
      (fun u ↦ (2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg) = C₀ :=
    gibbsPartition_multivariateGaussian_quad_zero hreg μref hcovRef hH g
  have hdiv : (fun u ↦ (2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫ + c) / reg) =
      fun u ↦ (2⁻¹ * ⟪u, H.toEuclideanLin u⟫ + ⟪g, u⟫) / reg + c / reg :=
    funext fun _ ↦ add_div _ c reg
  have hlogC₀ : Real.log C₀ = -2⁻¹ * Real.log (covRef.det / covStar.det) + K₀ := by
    dsimp only [C₀]
    rw [Real.log_mul (div_pos (Real.rpow_pos_of_pos hdet_ref _)
        (Real.rpow_pos_of_pos hdet_star _)).ne' (Real.exp_pos K₀).ne',
      Real.log_div (Real.rpow_pos_of_pos hdet_ref _).ne' (Real.rpow_pos_of_pos hdet_star _).ne',
      Real.log_rpow hdet_ref, Real.log_rpow hdet_star, Real.log_exp,
      Real.log_div hdet_ref.ne' hdet_star.ne']
    ring
  rw [scaledGibbsFreeEnergy_def, hdiv, gibbsPartition_add_const, hZ₀,
    Real.log_mul (Real.exp_pos _).ne' hC₀_pos.ne', Real.log_exp, hlogC₀]
  dsimp only [K₀]
  linarith [mul_div_cancel₀ c hreg.ne']

end GaussianQuadraticTilt

/-! ### 3. Boundary Counterexamples for Unscaled Exponents and Zero Regularization -/

section Counterexamples

/-- Non-constant bounded measurable potential $q(u) = 1 + (1 + \|u\|^2)^{-1}$ on
`EuclideanSpace ℝ (Fin 1)` taking values in $(1, 2]$. -/
noncomputable def dupuisCounterexampleQ (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + (1 + ‖u‖ ^ 2)⁻¹

lemma dupuisCounterexampleQ_def (u : EuclideanSpace ℝ (Fin 1)) :
    dupuisCounterexampleQ u = 1 + (1 + ‖u‖ ^ 2)⁻¹ := by rfl

/-- `dupuisCounterexampleQ` is Borel measurable on `EuclideanSpace ℝ (Fin 1)`. -/
@[fun_prop]
theorem measurable_dupuisCounterexampleQ : Measurable dupuisCounterexampleQ := by
  unfold dupuisCounterexampleQ
  fun_prop

/-- Pointwise bounds `1 < dupuisCounterexampleQ u ≤ 2` and non-constancy of
`dupuisCounterexampleQ`. -/
theorem dupuisCounterexampleQ_bounds :
    (∀ u : EuclideanSpace ℝ (Fin 1),
      1 < dupuisCounterexampleQ u ∧ dupuisCounterexampleQ u ≤ 2) ∧
    dupuisCounterexampleQ 0 ≠ dupuisCounterexampleQ (EuclideanSpace.single 0 1) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [dupuisCounterexampleQ_def]
    have hden : 1 ≤ 1 + ‖u‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg ‖u‖)
    exact ⟨by linarith [inv_pos.mpr (lt_of_lt_of_le zero_lt_one hden)],
      by linarith [inv_le_one_of_one_le₀ hden]⟩
  · have he : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; simp
    rw [dupuisCounterexampleQ_def, dupuisCounterexampleQ_def, norm_zero, he]
    norm_num

private lemma integrable_dupuisCounterexampleQ (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsFiniteMeasure μ] : Integrable dupuisCounterexampleQ μ := by
  refine (integrable_const (2 : ℝ)).mono' measurable_dupuisCounterexampleQ.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  have hb := dupuisCounterexampleQ_bounds.1 u
  rw [Real.norm_of_nonneg (by linarith [hb.1])]
  exact hb.2

/-- Counterexample to omitting division by `reg` in the free-energy exponent: on
`EuclideanSpace ℝ (Fin 1)` with standard Gaussian reference measure `γ = multivariateGaussian 0 1`
and `reg = 3 > 0`, `-reg * log (∫ u, exp (-dupuisCounterexampleQ u) ∂γ)` strictly exceeds
`(∫ u, dupuisCounterexampleQ u ∂γ) + reg * (klDiv γ γ).toReal` (and hence strictly exceeds
`scaledGibbsFreeEnergy γ reg dupuisCounterexampleQ`). -/
theorem dupuis_unrepaired_omitted_div_counterexample :
    let γ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
    let reg : ℝ := 3
    0 < reg ∧
      scaledGibbsFreeEnergy γ reg dupuisCounterexampleQ ≤
        (∫ u, dupuisCounterexampleQ u ∂γ) + reg * (klDiv γ γ).toReal ∧
      (∫ u, dupuisCounterexampleQ u ∂γ) + reg * (klDiv γ γ).toReal <
        -reg * Real.log (∫ u, Real.exp (-dupuisCounterexampleQ u) ∂γ) := by
  dsimp only
  set γ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hreg : (0 : ℝ) < 3 := by norm_num
  have hQ_meas : AEMeasurable dupuisCounterexampleQ γ :=
    measurable_dupuisCounterexampleQ.aemeasurable
  have hQ_bdd : ∃ M : ℝ, ∀ᵐ u ∂γ, M ≤ dupuisCounterexampleQ u :=
    ⟨1, ae_of_all _ fun u ↦ (dupuisCounterexampleQ_bounds.1 u).1.le⟩
  have hQ_int : Integrable dupuisCounterexampleQ γ := integrable_dupuisCounterexampleQ γ
  have hle_free : scaledGibbsFreeEnergy γ 3 dupuisCounterexampleQ ≤
      (∫ u, dupuisCounterexampleQ u ∂γ) + 3 * (klDiv γ γ).toReal :=
    scaledGibbsFreeEnergy_le_integral_add_mul_klDiv hreg hQ_meas hQ_bdd hQ_int (by simp)
  have hrhs_le : (∫ u, dupuisCounterexampleQ u ∂γ) + 3 * (klDiv γ γ).toReal ≤ 2 := by
    rw [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero]
    exact (integral_mono hQ_int (integrable_const 2)
      (fun u ↦ (dupuisCounterexampleQ_bounds.1 u).2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hexp_pos : 0 < ∫ u, Real.exp (-dupuisCounterexampleQ u) ∂γ := by
    rw [← gibbsPartition_eq_integral]
    exact gibbsPartition_pos_of_bddBelow hQ_meas hQ_bdd
  have hexp_le : ∫ u, Real.exp (-dupuisCounterexampleQ u) ∂γ ≤ Real.exp (-1) := by
    rw [← gibbsPartition_eq_integral]
    exact gibbsPartition_le_exp_neg_of_bddBelow
      (ae_of_all _ fun u ↦ (dupuisCounterexampleQ_bounds.1 u).1.le)
  have hlog_le : Real.log (∫ u, Real.exp (-dupuisCounterexampleQ u) ∂γ) ≤ -1 := by
    simpa only [Real.log_exp] using Real.log_le_log hexp_pos hexp_le
  exact ⟨hreg, hle_free, by linarith⟩

/-- Counterexample at the boundary regularization weight `reg = 0`: on `EuclideanSpace ℝ (Fin 1)`
with standard Gaussian reference measure `γ = multivariateGaussian 0 1`,
`-0 * log (∫ u, exp (-dupuisCounterexampleQ u) ∂γ) = 0`, whereas for every probability measure `μ`
on `EuclideanSpace ℝ (Fin 1)`, `1 ≤ (∫ u, dupuisCounterexampleQ u ∂μ) + 0 * (klDiv μ γ).toReal`. -/
theorem dupuis_zero_reg_counterexample :
    let γ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1
    (-(0 : ℝ) * Real.log (∫ u, Real.exp (-dupuisCounterexampleQ u) ∂γ) = 0) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure μ →
        1 ≤ (∫ u, dupuisCounterexampleQ u ∂μ) + (0 : ℝ) * (klDiv μ γ).toReal := by
  dsimp only
  refine ⟨by ring, fun μ hμ ↦ ?_⟩
  let _ := hμ
  rw [zero_mul, add_zero]
  exact (show (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ by rw [integral_const, probReal_univ, one_smul]).trans_le
    (integral_mono (integrable_const 1) (integrable_dupuisCounterexampleQ μ)
      (fun u ↦ (dupuisCounterexampleQ_bounds.1 u).1.le))

end Counterexamples

end Papers.arxiv_2402_14174
