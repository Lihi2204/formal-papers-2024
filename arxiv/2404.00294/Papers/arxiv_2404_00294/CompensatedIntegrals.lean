module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.PointPatterns

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.Probability.BorelCantelli
import Papers.arxiv_2404_00294.ElementaryAnalysis
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Compensated Poisson Integrals and Almost-Sure Convergence Domains

This module formalizes compensated integrals $\int_A f \, \mathrm{d}(\eta - \mu)$ along exhausting
sequences of measurable sets, Giry and evaluation-sigma-algebra measurability of real Bochner
integrals and compensated limits, almost-sure convergence of compensated integrals of bounded
$L^2(\mu)$ functions under Poisson point pattern distributions $P_\mu$, and full-measure
convergence events for log-likelihood integrands under finite Hellinger-type square-root integrals
from Lasse Leskelä, *Information divergences and likelihood ratios of Poisson processes and point
patterns* (`MemoWithLeftovers-v2.01-clean.tex`,
`arXiv:2404.00294v2`).

## Main declarations

- **Measurability of Bochner integrals on measures and point patterns**:
  - `measurable_integral_measure`,
    `measurable_setIntegral_measure`: Giry-measurability of
    $\nu \mapsto \int g \, \mathrm{d}\nu$ and $\nu \mapsto \int_B g \, \mathrm{d}\nu$ for any
    measurable $g \colon S \to \mathbb{R}$ and measurable $B \subseteq S$.
  - `PointPattern.measurable_integral`,
    `PointPattern.measurable_setIntegral`,
    `measurableSet_integrableOn_pointPattern`: measurability of linear
    functionals and set-integrability events on `PointPattern S`.
- **Compensated integrals**:
  - `CompensatedIntegralConverges`,
    `compensatedIntegralConverges_def`,
    `compensatedIntegralConverges_iff_lintegral_abs`: convergence predicate for
    $\lim_{n \to \infty} (\int_{A \cap S_n} f \, \mathrm{d}\eta -
    \int_{A \cap S_n} f \, \mathrm{d}\mu)$ and its characterization via finite lower Lebesgue
    integrals of $|f|$.
  - `compensatedIntegral`, `compensatedIntegral_def`,
    `CompensatedIntegralConverges.tendsto_compensatedIntegral`,
    `compensatedIntegral_eq_of_tendsto`: limit value
    $\int_A f \, \mathrm{d}(\eta - \mu)$ and convergence API.
  - `measurableSet_compensatedIntegralConverges`,
    `measurable_compensatedIntegral`: measurability of the convergence event and
    the compensated integral on `PointPattern S`.
- **Almost-sure convergence of compensated Poisson integrals**:
  - `ae_compensatedIntegralConverges_poissonPPLaw`,
    `ae_compensatedIntegralConverges_poissonPPLaw_of_isBounded`: almost-sure
    convergence under `poissonPPLaw μ` for bounded measurable $f$ with $\int_A f^2 \, \mathrm{d}\mu
    < \infty$.
- **Log-likelihood truncation region and full-measure events**:
  - `logNearOneSet`, `logNearOneSet_def`,
    `measurableSet_logNearOneSet`,
    `mem_compl_logNearOneSet_of_nonneg`: positivity-guarded region
    $\{x \in S : 0 < \varphi(x) \wedge |\log \varphi(x)| \le 1\}$.
  - `poissonDensityOmega1`, `poissonDensityOmega1_eq_lt_top`,
    `mem_poissonDensityOmega1_iff_lintegral`,
    `measurableSet_poissonDensityOmega1`,
    `poissonDensityOmega2`,
    `measurableSet_poissonDensityOmega2`: convergence events $\Omega_1, \Omega_2
    \subseteq N(S)$.
  - `integrable_sq_sqrt_sub_one_iff_lintegral_lt_top`,
    `measure_compl_logNearOneSet_lt_top`,
    `ae_mem_poissonDensityOmega1_poissonPPLaw`,
    `poissonPPLaw_poissonDensityOmega1_eq_one`,
    `ae_mem_poissonDensityOmega2_poissonPPLaw`,
    `poissonPPLaw_poissonDensityOmega2_eq_one`,
    `poissonPPLaw_inter_poissonDensityOmega_eq_one`: finiteness of $\mu(A^c)$
    and full $P_\mu$-probability of $\Omega_1$, $\Omega_2$, and $\Omega_1 \cap \Omega_2$.
  - `notMem_logNearOneSet_id_zero_and_mem_one`,
    `exists_poissonDensityOmega_volume_real`: positivity-guard benchmark and
    nontrivial infinite-intensity witness on $(\mathbb{R}, \mathrm{Leb})$.

## Source correspondence

- `MemoWithLeftovers-v2.01-clean.tex` (Appendix B.2,
  `\label{sec:CompensatedPoissonIntegral}`, `lines 2919–3014`):
  - `\label{eq:CompensatedIntegral}` (`lines 2922–2932`):
    `CompensatedIntegralConverges`,
    `compensatedIntegralConverges_iff_lintegral_abs`,
    `compensatedIntegral`,
    `CompensatedIntegralConverges.tendsto_compensatedIntegral`,
    `measurableSet_compensatedIntegralConverges`,
    `measurable_compensatedIntegral`.
  - `\label{the:CompensatedPoissonIntegral}` (Lemma B.2, `lines 2937–2959`):
    `ae_compensatedIntegralConverges_poissonPPLaw`,
    `ae_compensatedIntegralConverges_poissonPPLaw_of_isBounded`.
  - `\label{the:PoissonDensityIntegral}` (Lemma B.3, `lines 2962–3012`):
    `logNearOneSet`,
    `poissonDensityOmega1`,
    `poissonDensityOmega1_eq_lt_top`,
    `poissonDensityOmega2`,
    `measure_compl_logNearOneSet_lt_top`,
    `poissonPPLaw_poissonDensityOmega1_eq_one`,
    `poissonPPLaw_poissonDensityOmega2_eq_one`,
    `poissonPPLaw_inter_poissonDensityOmega_eq_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Measurability of real Bochner integrals on measures and point patterns -/

section Measurability

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_iff_lintegral_enorm_lt_top {g : S → ℝ} (hg : Measurable g)
    (ν : Measure S) :
    Integrable g ν ↔ (∫⁻ x, ‖g x‖ₑ ∂ν) < ∞ := by
  rw [Integrable, hasFiniteIntegral_iff_eNorm, and_iff_right hg.aestronglyMeasurable]

private lemma measurableSet_integrable_measure {g : S → ℝ} (hg : Measurable g) :
    MeasurableSet {ν : Measure S | Integrable g ν} := by
  have heq : {ν : Measure S | Integrable g ν} = {ν : Measure S | (∫⁻ x, ‖g x‖ₑ ∂ν) < ∞} := by
    ext ν
    exact integrable_iff_lintegral_enorm_lt_top hg ν
  rw [heq]
  exact measurableSet_lt (Measure.measurable_lintegral hg.eNorm) measurable_const

/-- For any measurable function `g : S → ℝ`, integrating `g` against a measure is measurable with
respect to the Giry sigma-algebra on `Measure S`. -/
theorem measurable_integral_measure {g : S → ℝ} (hg : Measurable g) :
    Measurable (fun ν : Measure S ↦ ∫ x, g x ∂ν) := by
  let I : Set (Measure S) := {ν : Measure S | Integrable g ν}
  have hI : MeasurableSet I := measurableSet_integrable_measure hg
  let F : Measure S → ℝ := fun ν ↦
    (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂ν).toReal
  have hF : Measurable F :=
    (Measure.measurable_lintegral hg.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral hg.neg.ennreal_ofReal).ennreal_toReal
  have heq : (fun ν : Measure S ↦ ∫ x, g x ∂ν) = I.indicator F := by
    ext ν
    by_cases hν : ν ∈ I
    · rw [indicator_of_mem hν]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hν
    · rw [indicator_of_notMem hν]
      exact integral_undef hν
  rw [heq]
  exact hF.indicator hI

/-- For any measurable function `g : S → ℝ` and measurable set `B : Set S`, the set integral
`ν ↦ ∫ x in B, g x ∂ν` is measurable on `Measure S`. -/
theorem measurable_setIntegral_measure {g : S → ℝ} (hg : Measurable g) {B : Set S}
    (hB : MeasurableSet B) :
    Measurable (fun ν : Measure S ↦ ∫ x in B, g x ∂ν) := by
  simp_rw [← integral_indicator hB]
  exact measurable_integral_measure (hg.indicator hB)

/-- For any measurable function `g : S → ℝ`, the linear functional `η ↦ ∫ x, g x ∂η.1` is
measurable on `PointPattern S`. -/
@[fun_prop]
theorem PointPattern.measurable_integral {g : S → ℝ} (hg : Measurable g) :
    Measurable (fun η : PointPattern S ↦ ∫ x, g x ∂η.1) :=
  (measurable_integral_measure hg).comp measurable_subtype_coe

/-- For any measurable function `g : S → ℝ` and measurable set `B : Set S`, the set integral
`η ↦ ∫ x in B, g x ∂η.1` is measurable on `PointPattern S`. -/
@[fun_prop]
theorem PointPattern.measurable_setIntegral {g : S → ℝ} (hg : Measurable g) {B : Set S}
    (hB : MeasurableSet B) :
    Measurable (fun η : PointPattern S ↦ ∫ x in B, g x ∂η.1) :=
  (measurable_setIntegral_measure hg hB).comp measurable_subtype_coe

/-- For any measurable function `g : S → ℝ` and measurable set `B : Set S`, the set of point
patterns `η` on which `g` is integrable over `B` is measurable in `PointPattern S`. -/
@[measurability]
theorem measurableSet_integrableOn_pointPattern {g : S → ℝ} (hg : Measurable g) {B : Set S}
    (hB : MeasurableSet B) :
    MeasurableSet {η : PointPattern S | IntegrableOn g B η.1} := by
  simp_rw [← integrable_indicator_iff hB]
  exact (measurableSet_integrable_measure (hg.indicator hB)).preimage measurable_subtype_coe

end Measurability

/-! ### 2. Compensated integrals along exhausting sequences -/

section CompensatedIntegral

variable {S : Type*} [MeasurableSpace S]

/-- Convergence of the compensated integral $\int_A f \, \mathrm{d}(\eta - \mu)$ along a sequence
of sets `Sseq : ℕ → Set S`: on every slice `A ∩ Sseq n`, `f` is Bochner integrable with respect to
both `η` and `μ`, and the sequence of compensated partial integrals converges in `ℝ`. -/
def CompensatedIntegralConverges (Sseq : ℕ → Set S) (A : Set S) (f : S → ℝ)
    (η μ : Measure S) : Prop :=
  (∀ n, IntegrableOn f (A ∩ Sseq n) η ∧ IntegrableOn f (A ∩ Sseq n) μ) ∧
    ∃ c : ℝ, Tendsto (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ)
      atTop (𝓝 c)

/-- Defining characterization of `CompensatedIntegralConverges`. -/
theorem compensatedIntegralConverges_def (Sseq : ℕ → Set S) (A : Set S) (f : S → ℝ)
    (η μ : Measure S) :
    CompensatedIntegralConverges Sseq A f η μ ↔
      (∀ n, IntegrableOn f (A ∩ Sseq n) η ∧ IntegrableOn f (A ∩ Sseq n) μ) ∧
        ∃ c : ℝ, Tendsto (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ)
          atTop (𝓝 c) :=
  (Iff.rfl)

/-- For a measurable integrand `f : S → ℝ`, `CompensatedIntegralConverges Sseq A f η μ` holds if
and only if `(∫⁻ x in A ∩ Sseq n, ENNReal.ofReal |f x| ∂η) +
(∫⁻ x in A ∩ Sseq n, ENNReal.ofReal |f x| ∂μ) < ∞` for every `n` and the compensated partial
integrals converge in `ℝ`. -/
theorem compensatedIntegralConverges_iff_lintegral_abs {Sseq : ℕ → Set S} {A : Set S}
    {f : S → ℝ} (hf : Measurable f) {η μ : Measure S} :
    CompensatedIntegralConverges Sseq A f η μ ↔
      (∀ n, (∫⁻ x in A ∩ Sseq n, ENNReal.ofReal |f x| ∂η) +
          (∫⁻ x in A ∩ Sseq n, ENNReal.ofReal |f x| ∂μ) < ∞) ∧
        ∃ c : ℝ, Tendsto (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ)
          atTop (𝓝 c) := by
  rw [compensatedIntegralConverges_def]
  refine and_congr_left' (forall_congr' fun n ↦ ?_)
  have hnorm (x : ℝ) : ENNReal.ofReal |x| = ‖x‖ₑ := by
    rw [← Real.norm_eq_abs, ofReal_norm]
  simp_rw [IntegrableOn, integrable_iff_lintegral_enorm_lt_top hf, hnorm, ENNReal.add_lt_top]

/-- Congruence of `CompensatedIntegralConverges` for integrands agreeing on the measurable domain
`A`. -/
theorem compensatedIntegralConverges_congr {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {A : Set S} (hA : MeasurableSet A)
    {f₁ f₂ : S → ℝ} (heq : EqOn f₁ f₂ A) {η μ : Measure S} :
    CompensatedIntegralConverges Sseq A f₁ η μ ↔
      CompensatedIntegralConverges Sseq A f₂ η μ := by
  rw [compensatedIntegralConverges_def, compensatedIntegralConverges_def]
  have hslice (n : ℕ) : EqOn f₁ f₂ (A ∩ Sseq n) := heq.mono inter_subset_left
  have hint (n : ℕ) (ν : Measure S) :
      IntegrableOn f₁ (A ∩ Sseq n) ν ↔ IntegrableOn f₂ (A ∩ Sseq n) ν :=
    integrableOn_congr_fun (hslice n) (hA.inter (hmeas n))
  have hval (n : ℕ) (ν : Measure S) :
      ∫ x in A ∩ Sseq n, f₁ x ∂ν = ∫ x in A ∩ Sseq n, f₂ x ∂ν :=
    setIntegral_congr_fun (hA.inter (hmeas n)) (hslice n)
  simp_rw [hint, hval]

/-- The compensated integral $\int_A f \, \mathrm{d}(\eta - \mu)$, defined as the limit along
`atTop` of $\int_{A \cap S_n} f \, \mathrm{d}\eta - \int_{A \cap S_n} f \, \mathrm{d}\mu$. -/
def compensatedIntegral (Sseq : ℕ → Set S) (A : Set S) (f : S → ℝ) (η μ : Measure S) : ℝ :=
  limUnder atTop (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ)

/-- Defining equation for `compensatedIntegral`. -/
theorem compensatedIntegral_def (Sseq : ℕ → Set S) (A : Set S) (f : S → ℝ)
    (η μ : Measure S) :
    compensatedIntegral Sseq A f η μ =
      limUnder atTop (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ) :=
  (rfl)

/-- Whenever `CompensatedIntegralConverges Sseq A f η μ` holds, the sequence of compensated partial
integrals converges to `compensatedIntegral Sseq A f η μ`. -/
theorem CompensatedIntegralConverges.tendsto_compensatedIntegral
    {Sseq : ℕ → Set S} {A : Set S} {f : S → ℝ} {η μ : Measure S}
    (h : CompensatedIntegralConverges Sseq A f η μ) :
    Tendsto (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ)
      atTop (𝓝 (compensatedIntegral Sseq A f η μ)) := by
  rw [compensatedIntegral_def]
  exact tendsto_nhds_limUnder h.2

/-- If the compensated partial integrals converge to `c : ℝ`, then `compensatedIntegral` equals
`c`. -/
theorem compensatedIntegral_eq_of_tendsto {Sseq : ℕ → Set S} {A : Set S} {f : S → ℝ}
    {η μ : Measure S} {c : ℝ}
    (h : Tendsto (fun n ↦ ∫ x in A ∩ Sseq n, f x ∂η - ∫ x in A ∩ Sseq n, f x ∂μ) atTop (𝓝 c)) :
    compensatedIntegral Sseq A f η μ = c := by
  rw [compensatedIntegral_def]
  exact h.limUnder_eq

/-- Congruence of `compensatedIntegral` for integrands agreeing on the measurable domain `A`. -/
theorem compensatedIntegral_congr {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n))
    {A : Set S} (hA : MeasurableSet A) {f₁ f₂ : S → ℝ} (heq : EqOn f₁ f₂ A)
    (η μ : Measure S) :
    compensatedIntegral Sseq A f₁ η μ = compensatedIntegral Sseq A f₂ η μ := by
  rw [compensatedIntegral_def, compensatedIntegral_def]
  have hval (n : ℕ) (ν : Measure S) :
      ∫ x in A ∩ Sseq n, f₁ x ∂ν = ∫ x in A ∩ Sseq n, f₂ x ∂ν :=
    setIntegral_congr_fun (hA.inter (hmeas n)) (heq.mono inter_subset_left)
  simp_rw [hval]

private lemma measurable_limUnder_atTop {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℝ}
    (hu : ∀ n, Measurable (u n)) :
    Measurable (fun x ↦ limUnder atTop (fun n ↦ u n x)) := by
  let E : Set α := {x | ∃ c : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 c)}
  have hE : MeasurableSet E := MeasureTheory.measurableSet_exists_tendsto hu
  have h0 : (Eᶜ.domRestrict fun x ↦ limUnder atTop (fun n ↦ u n x)) =
      fun _ ↦ Classical.choice (inferInstance : Nonempty ℝ) :=
    funext fun ⟨x, hx⟩ ↦ limUnder_of_not_tendsto hx
  refine measurable_of_restrict_of_restrict_compl hE ?_ (h0 ▸ measurable_const)
  exact measurable_of_tendsto_metrizable (fun n ↦ (hu n).comp measurable_subtype_coe)
    (tendsto_pi_nhds.mpr fun e ↦ tendsto_nhds_limUnder e.2)

/-- For measurable sets `Sseq n`, measurable `A`, and measurable `f : S → ℝ`, the set of point
patterns `η` for which `CompensatedIntegralConverges Sseq A f η.1 μ` holds is measurable in
`PointPattern S`. -/
@[measurability]
theorem measurableSet_compensatedIntegralConverges {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {A : Set S} (hA : MeasurableSet A)
    {f : S → ℝ} (hf : Measurable f) (μ : Measure S) :
    MeasurableSet {η : PointPattern S | CompensatedIntegralConverges Sseq A f η.1 μ} := by
  simp_rw [compensatedIntegralConverges_def]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ by
      rw [Set.ofPred_and]
      exact (measurableSet_integrableOn_pointPattern hf (hA.inter (hmeas n))).inter
        (MeasurableSet.const _)
  · exact MeasureTheory.measurableSet_exists_tendsto fun n ↦
      (PointPattern.measurable_setIntegral hf (hA.inter (hmeas n))).sub measurable_const

/-- For measurable sets `Sseq n`, measurable `A`, and measurable `f : S → ℝ`, the compensated
integral `η ↦ compensatedIntegral Sseq A f η.1 μ` is a measurable real-valued random variable on
`PointPattern S`. -/
@[fun_prop]
theorem measurable_compensatedIntegral {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {A : Set S} (hA : MeasurableSet A)
    {f : S → ℝ} (hf : Measurable f) (μ : Measure S) :
    Measurable (fun η : PointPattern S ↦ compensatedIntegral Sseq A f η.1 μ) := by
  simp_rw [compensatedIntegral_def]
  exact measurable_limUnder_atTop fun n ↦
    (PointPattern.measurable_setIntegral hf (hA.inter (hmeas n))).sub measurable_const

end CompensatedIntegral

/-! ### 3. Almost-sure convergence of compensated Poisson integrals (Lemma B.2) -/

section PoissonConvergence

variable {S : Type*} [MeasurableSpace S]

private lemma integrableOn_of_bdd_of_measure_lt_top {ν : Measure S} {B : Set S}
    (hfin : ν B < ∞) {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    IntegrableOn f B ν := by
  let _ : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hfin.ne
  refine Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using hC x

private lemma centered_setIntegral_moments (μ : Measure S) [SigmaFinite μ]
    {A B : Set S} (hB : MeasurableSet B) (hBA : B ⊆ A) (hBfin : μ B < ∞)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) A μ) :
    Integrable (fun η : PointPattern S ↦ ∫ x in B, f x ∂η.1 - ∫ x in B, f x ∂μ)
        (poissonPPLaw μ) ∧
      (∫ η, (∫ x in B, f x ∂η.1 - ∫ x in B, f x ∂μ) ∂poissonPPLaw μ = 0) ∧
      Integrable (fun η : PointPattern S ↦ (∫ x in B, f x ∂η.1 - ∫ x in B, f x ∂μ) ^ 2)
        (poissonPPLaw μ) ∧
      ∫ η, (∫ x in B, f x ∂η.1 - ∫ x in B, f x ∂μ) ^ 2 ∂poissonPPLaw μ =
        ∫ x in B, f x ^ 2 ∂μ := by
  have hp := isPoissonRandomMeasure_poissonPPLaw μ
  let g : S → ℝ := B.indicator f
  have hg : Measurable g := hf.indicator hB
  have hg_int : Integrable g μ :=
    (integrable_indicator_iff hB).mpr (integrableOn_of_bdd_of_measure_lt_top hBfin hf hC)
  have hgsq_eq : (fun x ↦ g x ^ 2) = B.indicator (fun x ↦ f x ^ 2) := by
    ext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := by
    rw [hgsq_eq]
    exact (integrable_indicator_iff hB).mpr (hf2.mono_set hBA)
  have hZ (η : PointPattern S) :
      ∫ x in B, f x ∂η.1 - ∫ x in B, f x ∂μ = ∫ x, g x ∂η.1 - ∫ x, g x ∂μ := by
    rw [integral_indicator hB, integral_indicator hB]
  simp_rw [hZ]
  have hI1 : Integrable (fun η : PointPattern S ↦ ∫ x, g x ∂η.1) (poissonPPLaw μ) :=
    hp.integrable_integral hg hg_int
  refine ⟨hI1.sub (integrable_const _), ?_, ?_, ?_⟩
  · rw [integral_sub hI1 (integrable_const _), hp.integral_integral_eq hg hg_int,
      integral_const, probReal_univ, one_smul, sub_self]
  · simpa only [sq] using hp.integrable_sub_mul_sub hg hg hg_int hg_int hg_sq_int hg_sq_int
  · calc
      ∫ η, (∫ x, g x ∂η.1 - ∫ x, g x ∂μ) ^ 2 ∂poissonPPLaw μ
          = ∫ η, (∫ x, g x ∂η.1 - ∫ x, g x ∂μ) * (∫ x, g x ∂η.1 - ∫ x, g x ∂μ)
              ∂poissonPPLaw μ := by simp_rw [sq]
      _ = ∫ x, g x * g x ∂μ :=
        hp.integral_sub_mul_sub hg hg hg_int hg_int hg_sq_int hg_sq_int
      _ = ∫ x, B.indicator (fun x ↦ f x ^ 2) x ∂μ := by simp_rw [← sq, hgsq_eq]
      _ = ∫ x in B, f x ^ 2 ∂μ := integral_indicator hB

/-- Under the Poisson point pattern distribution `poissonPPLaw μ` with sigma-finite intensity `μ`,
for any monotone sequence `Sseq : ℕ → Set S` of measurable sets with `μ (Sseq n) < ∞`, measurable
set `A : Set S`, and bounded measurable function `f : S → ℝ` satisfying
`IntegrableOn (fun x ↦ f x ^ 2) A μ`, the compensated integral `∫_A f d(η - μ)` converges for
`poissonPPLaw μ`-almost every `η`. -/
theorem ae_compensatedIntegralConverges_poissonPPLaw (μ : Measure S) [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hfin : ∀ n, μ (Sseq n) < ∞) {A : Set S} (hA : MeasurableSet A)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) A μ) :
    ∀ᵐ η ∂poissonPPLaw μ, CompensatedIntegralConverges Sseq A f η.1 μ := by
  obtain ⟨C, hC⟩ := hbdd
  let P := poissonPPLaw μ
  have hp := isPoissonRandomMeasure_poissonPPLaw μ
  let V : ℕ → Set S := fun k ↦ A ∩ disjointed Sseq k
  have hV_meas (k : ℕ) : MeasurableSet (V k) :=
    hA.inter (MeasurableSet.disjointed hmeas k)
  have hV_disj : Pairwise (Disjoint on V) := fun j k hjk ↦
    (disjoint_disjointed Sseq hjk).mono inter_subset_right inter_subset_right
  have hV_fin (k : ℕ) : μ (V k) < ∞ :=
    (measure_mono (inter_subset_right.trans (disjointed_subset Sseq k))).trans_lt (hfin k)
  have hV_union (n : ℕ) : (⋃ k ∈ Finset.range (n + 1), V k) = A ∩ Sseq n := by
    have hu := biUnion_range_succ_disjointed Sseq n
    rw [hmono.partialSups_eq] at hu
    ext x
    simp [V, ← hu]
  let W : ℕ → PointPattern S → ℝ :=
    fun k η ↦ ∫ x in V k, f x ∂η.1 - ∫ x in V k, f x ∂μ
  have hW_meas (k : ℕ) : Measurable (W k) :=
    (PointPattern.measurable_setIntegral hf (hV_meas k)).sub measurable_const
  have hW_sm (k : ℕ) : StronglyMeasurable (W k) := (hW_meas k).stronglyMeasurable
  have hW_indep : iIndepFun W P := by
    have hind_rest := hp.iIndepFun_restrict hV_meas hV_disj
    exact hind_rest.comp (fun k (ν : Measure S) ↦ ∫ x, f x ∂ν - ∫ x in V k, f x ∂μ)
      (fun k ↦ (measurable_integral_measure hf).sub measurable_const)
  have hW_mom (k : ℕ) :=
    centered_setIntegral_moments μ (hV_meas k) inter_subset_left (hV_fin k) hf hC hf2
  let ℱ : Filtration ℕ _ := Filtration.natural W hW_sm
  let M : ℕ → PointPattern S → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), W k
  have hM_adap : StronglyAdapted ℱ M := fun n ↦
    Finset.stronglyMeasurable_sum (Finset.range (n + 1)) fun k hk ↦
      (Filtration.stronglyAdapted_natural hW_sm).stronglyMeasurable_le
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hM_int (n : ℕ) : Integrable (M n) P :=
    integrable_finsetSum' (Finset.range (n + 1)) fun k _ ↦ (hW_mom k).1
  have hM_mart : Martingale M ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adap hM_int fun n ↦ ?_
    have hdiff : M (n + 1) - M n = W (n + 1) := by
      ext η
      simp [M, Finset.sum_range_succ]
    rw [hdiff]
    refine (hW_indep.condExp_natural_ae_eq_of_lt hW_sm (Nat.lt_succ_self n)).trans ?_
    rw [(hW_mom (n + 1)).2.1]
    rfl
  let Z : ℕ → PointPattern S → ℝ :=
    fun n η ↦ ∫ x in A ∩ Sseq n, f x ∂η.1 - ∫ x in A ∩ Sseq n, f x ∂μ
  have hMZ_eq (n : ℕ) {η : PointPattern S} (hη : ∀ k, η.1 (Sseq k) < ∞) :
      M n η = Z n η := by
    have hηV (k : ℕ) : IntegrableOn f (V k) η.1 :=
      PointPattern.integrableOn_of_measure_lt_top η (hV_meas k)
        ((measure_mono (inter_subset_right.trans (disjointed_subset Sseq k))).trans_lt (hη k)) hf
    have hμV (k : ℕ) : IntegrableOn f (V k) μ :=
      integrableOn_of_bdd_of_measure_lt_top (hV_fin k) hf hC
    have hsum_η : ∫ x in A ∩ Sseq n, f x ∂η.1 =
        ∑ k ∈ Finset.range (n + 1), ∫ x in V k, f x ∂η.1 := by
      rw [← hV_union n]
      exact integral_biUnion_finset (Finset.range (n + 1)) (fun k _ ↦ hV_meas k)
        (hV_disj.set_pairwise _) (fun k _ ↦ hηV k)
    have hsum_μ : ∫ x in A ∩ Sseq n, f x ∂μ =
        ∑ k ∈ Finset.range (n + 1), ∫ x in V k, f x ∂μ := by
      rw [← hV_union n]
      exact integral_biUnion_finset (Finset.range (n + 1)) (fun k _ ↦ hV_meas k)
        (hV_disj.set_pairwise _) (fun k _ ↦ hμV k)
    simp only [Z, M, Finset.sum_apply, W, hsum_η, hsum_μ, ← Finset.sum_sub_distrib]
  have hae_fin : ∀ᵐ η ∂P, ∀ k, η.1 (Sseq k) < ∞ := ae_forall_lt_top_poissonPPLaw μ hfin
  let R : ℝ≥0 := Real.toNNReal ((∫ x in A, f x ^ 2 ∂μ) + 1)
  have hM_bdd (n : ℕ) : eLpNorm (M n) 1 P ≤ R := by
    have hMZ_ae : M n =ᵐ[P] Z n := hae_fin.mono fun η hη ↦ hMZ_eq n hη
    have hZ_mom := centered_setIntegral_moments μ (hA.inter (hmeas n)) inter_subset_left
      ((measure_mono inter_subset_right).trans_lt (hfin n)) hf hC hf2
    have hnorm_le (η : PointPattern S) : ‖Z n η‖ ≤ Z n η ^ 2 + 1 := by
      nlinarith [norm_nonneg (Z n η), sq_nonneg (‖Z n η‖ - 1), Real.norm_eq_abs (Z n η),
        sq_abs (Z n η)]
    have hint_norm : Integrable (fun η ↦ ‖Z n η‖) P := hZ_mom.1.norm
    have hint_dom : Integrable (fun η ↦ Z n η ^ 2 + 1) P :=
      hZ_mom.2.2.1.add (integrable_const 1)
    have h_l1 : ∫ η, ‖Z n η‖ ∂P ≤ (∫ x in A, f x ^ 2 ∂μ) + 1 := by
      calc
        ∫ η, ‖Z n η‖ ∂P ≤ ∫ η, (Z n η ^ 2 + 1) ∂P :=
          integral_mono hint_norm hint_dom hnorm_le
        _ = (∫ η, Z n η ^ 2 ∂P) + ∫ _, (1 : ℝ) ∂P :=
          integral_add hZ_mom.2.2.1 (integrable_const 1)
        _ = (∫ x in A ∩ Sseq n, f x ^ 2 ∂μ) + 1 := by
          rw [hZ_mom.2.2.2, integral_const, probReal_univ, one_smul]
        _ ≤ (∫ x in A, f x ^ 2 ∂μ) + 1 :=
          add_le_add_left (setIntegral_mono_set hf2 (ae_of_all _ fun x ↦ sq_nonneg (f x))
            (Eventually.of_forall inter_subset_left)) 1
    rw [eLpNorm_congr_ae hMZ_ae, eLpNorm_one_eq_lintegral_eNorm hZ_mom.1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hZ_mom.1]
    exact ENNReal.ofReal_le_ofReal h_l1
  have hae_conv :=
    hM_mart.submartingale.exists_ae_tendsto_of_bdd ((iSup_le hM_bdd).trans_lt ENNReal.coe_lt_top)
  filter_upwards [hae_fin, hae_conv] with η hη ⟨c, hc⟩
  rw [compensatedIntegralConverges_def]
  refine ⟨fun n ↦ ⟨?_, ?_⟩, c, ?_⟩
  · exact PointPattern.integrableOn_of_measure_lt_top η (hA.inter (hmeas n))
      ((measure_mono inter_subset_right).trans_lt (hη n)) hf
  · exact integrableOn_of_bdd_of_measure_lt_top
      ((measure_mono inter_subset_right).trans_lt (hfin n)) hf hC
  · simpa only [fun n ↦ hMZ_eq n hη] using hc

/-- Variant of `ae_compensatedIntegralConverges_poissonPPLaw` assuming metric boundedness
`Bornology.IsBounded (Set.range f)` of the integrand `f`. -/
theorem ae_compensatedIntegralConverges_poissonPPLaw_of_isBounded (μ : Measure S) [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hfin : ∀ n, μ (Sseq n) < ∞) {A : Set S} (hA : MeasurableSet A)
    {f : S → ℝ} (hf : Measurable f) (hbdd : Bornology.IsBounded (Set.range f))
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) A μ) :
    ∀ᵐ η ∂poissonPPLaw μ, CompensatedIntegralConverges Sseq A f η.1 μ := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  refine ae_compensatedIntegralConverges_poissonPPLaw μ hmeas hmono hfin hA hf ⟨C, fun x ↦ ?_⟩ hf2
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hC (mem_range_self x)

end PoissonConvergence

/-! ### 4. Log-near-one region and full-measure density convergence events (Lemma B.3) -/

section LogNearOneSet

variable {S : Type*}

/-- The positivity-guarded log-near-one set `{x | 0 < φ x ∧ |Real.log (φ x)| ≤ 1}` for a
real-valued density `φ : S → ℝ`. Including `0 < φ x` explicitly avoids Mathlib's totalized
convention `Real.log 0 = 0`. -/
def logNearOneSet (φ : S → ℝ) : Set S :=
  {x | 0 < φ x ∧ |Real.log (φ x)| ≤ 1}

/-- Defining equation for `logNearOneSet`. -/
theorem logNearOneSet_def (φ : S → ℝ) :
    logNearOneSet φ = {x | 0 < φ x ∧ |Real.log (φ x)| ≤ 1} :=
  (rfl)

@[simp, grind =]
theorem mem_logNearOneSet_iff {φ : S → ℝ} {x : S} :
    x ∈ logNearOneSet φ ↔ 0 < φ x ∧ |Real.log (φ x)| ≤ 1 :=
  (Iff.rfl)

/-- If `0 ≤ φ x` and `x ∈ (logNearOneSet φ)ᶜ`, then either `φ x = 0` or `1 < |Real.log (φ x)|`. -/
theorem mem_compl_logNearOneSet_of_nonneg {φ : S → ℝ} {x : S} (h0 : 0 ≤ φ x)
    (hx : x ∈ (logNearOneSet φ)ᶜ) :
    φ x = 0 ∨ 1 < |Real.log (φ x)| := by
  rcases eq_or_lt_of_le h0 with hzero | hpos
  · exact Or.inl hzero.symm
  · rw [mem_compl_iff, mem_logNearOneSet_iff, not_and, not_le] at hx
    exact Or.inr (hx hpos)

/-- Intersecting `(logNearOneSet φ)ᶜ` with `{x | 0 < φ x}` yields `{x | 0 < φ x ∧ 1 < |log (φ x)|}`.
-/
theorem compl_logNearOneSet_inter_pos_eq (φ : S → ℝ) :
    (logNearOneSet φ)ᶜ ∩ {x | 0 < φ x} = {x | 0 < φ x ∧ 1 < |Real.log (φ x)|} := by
  ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_logNearOneSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hnot, hpos⟩
    exact ⟨hpos, lt_of_not_ge fun hle ↦ hnot ⟨hpos, hle⟩⟩
  · rintro ⟨hpos, hgt⟩
    exact ⟨fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hgt, hpos⟩

end LogNearOneSet

section PoissonDensityEvents

variable {S : Type*} [MeasurableSpace S]

private lemma prob_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) (h : ∀ᵐ ω ∂P, ω ∈ s) :
    P s = 1 := by
  have hc : P sᶜ = 0 := ae_iff.mp h
  have hu : P s + P sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  simpa only [hc, add_zero] using hu

/-- For any measurable function `φ : S → ℝ`, `logNearOneSet φ` is measurable. -/
@[measurability]
theorem measurableSet_logNearOneSet {φ : S → ℝ} (hφ : Measurable φ) :
    MeasurableSet (logNearOneSet φ) := by
  rw [logNearOneSet_def, Set.ofPred_and]
  exact (measurableSet_lt measurable_const hφ).inter
    (measurableSet_le (continuous_abs.measurable.comp (Real.measurable_log.comp hφ))
      measurable_const)

/-- The first convergence event $\Omega_1 \subseteq N(S)$ for Poisson likelihood ratios: point
patterns `η` assigning finite mass to `(logNearOneSet φ)ᶜ` on which `Real.log ∘ φ` is integrable
over `(logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}`. -/
def poissonDensityOmega1 (φ : S → ℝ) : Set (PointPattern S) :=
  {η : PointPattern S |
    IntegrableOn (fun x ↦ Real.log (φ x)) ((logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}) η.1 ∧
      η.1 (logNearOneSet φ)ᶜ < ∞}

/-- Defining equation for `poissonDensityOmega1`. -/
theorem poissonDensityOmega1_def (φ : S → ℝ) :
    poissonDensityOmega1 φ =
      {η : PointPattern S |
        IntegrableOn (fun x ↦ Real.log (φ x)) ((logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}) η.1 ∧
          η.1 (logNearOneSet φ)ᶜ < ∞} :=
  (rfl)

@[simp, grind =]
theorem mem_poissonDensityOmega1_iff {φ : S → ℝ} {η : PointPattern S} :
    η ∈ poissonDensityOmega1 φ ↔
      IntegrableOn (fun x ↦ Real.log (φ x)) ((logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}) η.1 ∧
        η.1 (logNearOneSet φ)ᶜ < ∞ :=
  (Iff.rfl)

/-- Because every point pattern is integer-valued, finiteness of `η.1 (logNearOneSet φ)ᶜ`
automatically implies integrability of `Real.log ∘ φ` on `(logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}`
whenever `φ` is measurable, so `poissonDensityOmega1 φ = {η | η.1 (logNearOneSet φ)ᶜ < ∞}`. -/
theorem poissonDensityOmega1_eq_lt_top {φ : S → ℝ} (hφ : Measurable φ) :
    poissonDensityOmega1 φ = {η : PointPattern S | η.1 (logNearOneSet φ)ᶜ < ∞} := by
  ext η
  rw [mem_poissonDensityOmega1_iff, mem_ofPred_eq]
  refine ⟨And.right, fun hfin ↦ ⟨?_, hfin⟩⟩
  have hB : MeasurableSet ((logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}) :=
    (measurableSet_logNearOneSet hφ).compl.inter (measurableSet_lt measurable_const hφ)
  have hlog : Measurable (fun x ↦ Real.log (φ x)) := Real.measurable_log.comp hφ
  exact PointPattern.integrableOn_of_measure_lt_top η hB
    ((measure_mono inter_subset_left).trans_lt hfin) hlog

/-- Lower-Lebesgue-integral characterization of `poissonDensityOmega1 φ` for measurable `φ`. -/
theorem mem_poissonDensityOmega1_iff_lintegral {φ : S → ℝ} (hφ : Measurable φ)
    {η : PointPattern S} :
    η ∈ poissonDensityOmega1 φ ↔
      (∫⁻ x in (logNearOneSet φ)ᶜ ∩ {x | 0 < φ x}, ENNReal.ofReal |Real.log (φ x)| ∂η.1) < ∞ ∧
        η.1 (logNearOneSet φ)ᶜ < ∞ := by
  have hlog : Measurable (fun x ↦ Real.log (φ x)) := Real.measurable_log.comp hφ
  rw [mem_poissonDensityOmega1_iff]
  refine and_congr_left' ?_
  rw [IntegrableOn, integrable_iff_lintegral_enorm_lt_top hlog]
  have hnorm (x : S) : ENNReal.ofReal |Real.log (φ x)| = ‖Real.log (φ x)‖ₑ := by
    rw [← Real.norm_eq_abs, ofReal_norm]
  simp_rw [hnorm]

/-- For any measurable `φ : S → ℝ`, `poissonDensityOmega1 φ` is a measurable subset of
`PointPattern S`. -/
@[measurability]
theorem measurableSet_poissonDensityOmega1 {φ : S → ℝ} (hφ : Measurable φ) :
    MeasurableSet (poissonDensityOmega1 φ) := by
  rw [poissonDensityOmega1_eq_lt_top hφ]
  simp_rw [← PointPattern.eval_def]
  exact measurableSet_lt (measurable_eval (measurableSet_logNearOneSet hφ).compl) measurable_const

/-- The second convergence event $\Omega_2 \subseteq N(S)$ for Poisson likelihood ratios: point
patterns `η` assigning finite mass to every `Sseq n` for which the compensated integral of
`Real.log ∘ φ` over `logNearOneSet φ` converges along `Sseq`. -/
def poissonDensityOmega2 (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S) : Set (PointPattern S) :=
  {η : PointPattern S |
    CompensatedIntegralConverges Sseq (logNearOneSet φ) (fun x ↦ Real.log (φ x)) η.1 μ ∧
      ∀ n, η.1 (Sseq n) < ∞}

/-- Defining equation for `poissonDensityOmega2`. -/
theorem poissonDensityOmega2_def (Sseq : ℕ → Set S) (φ : S → ℝ) (μ : Measure S) :
    poissonDensityOmega2 Sseq φ μ =
      {η : PointPattern S |
        CompensatedIntegralConverges Sseq (logNearOneSet φ) (fun x ↦ Real.log (φ x)) η.1 μ ∧
          ∀ n, η.1 (Sseq n) < ∞} :=
  (rfl)

@[simp, grind =]
theorem mem_poissonDensityOmega2_iff {Sseq : ℕ → Set S} {φ : S → ℝ} {μ : Measure S}
    {η : PointPattern S} :
    η ∈ poissonDensityOmega2 Sseq φ μ ↔
      CompensatedIntegralConverges Sseq (logNearOneSet φ) (fun x ↦ Real.log (φ x)) η.1 μ ∧
        ∀ n, η.1 (Sseq n) < ∞ :=
  (Iff.rfl)

/-- For measurable sets `Sseq n` and measurable `φ : S → ℝ`, `poissonDensityOmega2 Sseq φ μ` is a
measurable subset of `PointPattern S`. -/
@[measurability]
theorem measurableSet_poissonDensityOmega2 {Sseq : ℕ → Set S}
    (hmeas : ∀ n, MeasurableSet (Sseq n)) {φ : S → ℝ} (hφ : Measurable φ) (μ : Measure S) :
    MeasurableSet (poissonDensityOmega2 Sseq φ μ) := by
  have hlog : Measurable (fun x ↦ Real.log (φ x)) := Real.measurable_log.comp hφ
  rw [poissonDensityOmega2_def, Set.ofPred_and]
  refine MeasurableSet.inter
    (measurableSet_compensatedIntegralConverges hmeas (measurableSet_logNearOneSet hφ) hlog μ) ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun n ↦ ?_
  simp_rw [← PointPattern.eval_def]
  exact measurableSet_lt (measurable_eval (hmeas n)) measurable_const

/-- For any measurable `φ : S → ℝ`, Bochner integrability of `x ↦ (√(φ x) - 1)²` against `μ` is
equivalent to finiteness of the lower Lebesgue integral
`∫⁻ x, ENNReal.ofReal ((√(φ x) - 1)²) ∂μ < ∞`. -/
theorem integrable_sq_sqrt_sub_one_iff_lintegral_lt_top {φ : S → ℝ} (hφ : Measurable φ)
    {μ : Measure S} :
    Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ ↔
      (∫⁻ x, ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) ∂μ) < ∞ := by
  have hsqrt : Measurable (fun x ↦ Real.sqrt (φ x)) := Real.continuous_sqrt.measurable.comp hφ
  have hg : Measurable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) :=
    (hsqrt.sub measurable_const).pow_const 2
  rw [integrable_iff_lintegral_enorm_lt_top hg]
  have hnorm (x : S) :
      ‖(Real.sqrt (φ x) - 1) ^ 2‖ₑ = ENNReal.ofReal ((Real.sqrt (φ x) - 1) ^ 2) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  simp_rw [hnorm]

/-- If `φ : S → ℝ` is nonnegative, measurable, and satisfies
`Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ`, then `(logNearOneSet φ)ᶜ` has finite
`μ`-measure. -/
theorem measure_compl_logNearOneSet_lt_top {μ : Measure S} {φ : S → ℝ}
    (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    μ (logNearOneSet φ)ᶜ < ∞ := by
  let A : Set S := logNearOneSet φ
  have hAc : MeasurableSet Aᶜ := (measurableSet_logNearOneSet hφ).compl
  let K : ℝ := (Real.exp 1 + 1) / (Real.sqrt (Real.exp 1) - 1) ^ 2
  have hdom : Integrable (fun x ↦ K * (Real.sqrt (φ x) - 1) ^ 2) μ := hsq.const_mul K
  have hpt (x : S) :
      Aᶜ.indicator (1 : S → ℝ≥0∞) x ≤ ENNReal.ofReal (K * (Real.sqrt (φ x) - 1) ^ 2) := by
    by_cases hx : x ∈ Aᶜ
    · rw [indicator_of_mem hx, Pi.one_apply]
      have hbranch := mem_compl_logNearOneSet_of_nonneg (hφ0 x) hx
      have h1 : (1 : ℝ) ≤ K * (Real.sqrt (φ x) - 1) ^ 2 := by
        linarith [hφ0 x,
          add_one_le_exp_one_const_mul_sq_sqrt_sub_one (hφ0 x) hbranch]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1
    · simp [hx]
  have heq_norm (x : S) :
      ENNReal.ofReal (K * (Real.sqrt (φ x) - 1) ^ 2) ≤ ‖K * (Real.sqrt (φ x) - 1) ^ 2‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  calc
    μ Aᶜ = ∫⁻ x, Aᶜ.indicator 1 x ∂μ := (lintegral_indicator_one hAc).symm
    _ ≤ ∫⁻ x, ‖K * (Real.sqrt (φ x) - 1) ^ 2‖ₑ ∂μ :=
      lintegral_mono fun x ↦ (hpt x).trans (heq_norm x)
    _ < ∞ := hdom.2

/-- Under `poissonPPLaw μ` with sigma-finite intensity `μ`, almost every point pattern belongs to
`poissonDensityOmega1 φ` whenever `φ ≥ 0` is measurable and `(√φ - 1)²` is `μ`-integrable. -/
theorem ae_mem_poissonDensityOmega1_poissonPPLaw (μ : Measure S) [SigmaFinite μ]
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    ∀ᵐ η ∂poissonPPLaw μ, η ∈ poissonDensityOmega1 φ := by
  have hAc_fin := measure_compl_logNearOneSet_lt_top hφ hφ0 hsq
  have hae := ae_forall_lt_top_poissonPPLaw (ι := Unit) μ
    (B := fun _ ↦ (logNearOneSet φ)ᶜ) (fun _ ↦ hAc_fin)
  filter_upwards [hae] with η hη
  rw [poissonDensityOmega1_eq_lt_top hφ]
  exact hη ()

/-- Under `poissonPPLaw μ` with sigma-finite intensity `μ`, the event `poissonDensityOmega1 φ` has
probability `1` whenever `φ ≥ 0` is measurable and `(√φ - 1)²` is `μ`-integrable. -/
theorem poissonPPLaw_poissonDensityOmega1_eq_one (μ : Measure S) [SigmaFinite μ]
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    poissonPPLaw μ (poissonDensityOmega1 φ) = 1 :=
  prob_eq_one_of_ae_mem (measurableSet_poissonDensityOmega1 hφ)
    (ae_mem_poissonDensityOmega1_poissonPPLaw μ hφ hφ0 hsq)

/-- Under `poissonPPLaw μ` with sigma-finite intensity `μ`, almost every point pattern belongs to
`poissonDensityOmega2 Sseq φ μ` for any monotone measurable sequence `Sseq` of sets of finite
`μ`-measure whenever `φ` is measurable and `(√φ - 1)²` is `μ`-integrable. -/
theorem ae_mem_poissonDensityOmega2_poissonPPLaw (μ : Measure S) [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    ∀ᵐ η ∂poissonPPLaw μ, η ∈ poissonDensityOmega2 Sseq φ μ := by
  let A : Set S := logNearOneSet φ
  have hA : MeasurableSet A := measurableSet_logNearOneSet hφ
  let f : S → ℝ := A.indicator (fun x ↦ Real.log (φ x))
  have hf : Measurable f := (Real.measurable_log.comp hφ).indicator hA
  have hbdd (x : S) : |f x| ≤ 1 := by
    by_cases hx : x ∈ A
    · have hx' : 0 < φ x ∧ |Real.log (φ x)| ≤ 1 := by rwa [← mem_logNearOneSet_iff]
      simpa only [f, indicator_of_mem hx] using hx'.2
    · simp [f, hx]
  have hf2_all : Integrable (fun x ↦ f x ^ 2) μ := by
    refine (hsq.const_mul (4 * Real.exp 3)).mono' (hf.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ A
    · have hx' : 0 < φ x ∧ |Real.log (φ x)| ≤ 1 := by rwa [← mem_logNearOneSet_iff]
      simpa only [f, indicator_of_mem hx] using
        sq_log_le_four_mul_exp_three_mul_sq_sqrt_sub_one hx'.1 hx'.2
    · simp only [f, indicator_of_notMem hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
  have hae_comp := ae_compensatedIntegralConverges_poissonPPLaw μ hmeas hmono hfin hA hf
    ⟨1, hbdd⟩ hf2_all.integrableOn
  have hae_fin := ae_forall_lt_top_poissonPPLaw μ hfin
  filter_upwards [hae_comp, hae_fin] with η hcomp hηfin
  rw [mem_poissonDensityOmega2_iff]
  exact ⟨(compensatedIntegralConverges_congr hmeas hA Set.eqOn_indicator).mp hcomp, hηfin⟩

/-- Under `poissonPPLaw μ` with sigma-finite intensity `μ`, the event
`poissonDensityOmega2 Sseq φ μ` has probability `1` for any monotone measurable sequence `Sseq` of
sets of finite `μ`-measure whenever `φ` is measurable and `(√φ - 1)²` is `μ`-integrable. -/
theorem poissonPPLaw_poissonDensityOmega2_eq_one (μ : Measure S) [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    poissonPPLaw μ (poissonDensityOmega2 Sseq φ μ) = 1 :=
  prob_eq_one_of_ae_mem (measurableSet_poissonDensityOmega2 hmeas hφ μ)
    (ae_mem_poissonDensityOmega2_poissonPPLaw μ hmeas hmono hfin hφ hsq)

/-- Under `poissonPPLaw μ` with sigma-finite intensity `μ`, the joint convergence event
`poissonDensityOmega1 φ ∩ poissonDensityOmega2 Sseq φ μ` has probability `1` whenever `Sseq` is a
monotone measurable sequence of sets of finite `μ`-measure, `φ ≥ 0` is measurable, and `(√φ - 1)²`
is `μ`-integrable. -/
theorem poissonPPLaw_inter_poissonDensityOmega_eq_one (μ : Measure S) [SigmaFinite μ]
    {Sseq : ℕ → Set S} (hmeas : ∀ n, MeasurableSet (Sseq n)) (hmono : Monotone Sseq)
    (hfin : ∀ n, μ (Sseq n) < ∞)
    {φ : S → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) μ) :
    poissonPPLaw μ (poissonDensityOmega1 φ ∩ poissonDensityOmega2 Sseq φ μ) = 1 :=
  prob_eq_one_of_ae_mem
    ((measurableSet_poissonDensityOmega1 hφ).inter
      (measurableSet_poissonDensityOmega2 hmeas hφ μ))
    ((ae_mem_poissonDensityOmega1_poissonPPLaw μ hφ hφ0 hsq).and
      (ae_mem_poissonDensityOmega2_poissonPPLaw μ hmeas hmono hfin hφ hsq))

end PoissonDensityEvents

/-! ### 5. Positivity-guard benchmark and infinite-intensity witness on `ℝ` -/

section Witnesses

/-- Benchmark for `logNearOneSet` on `id : ℝ → ℝ`: `0 ∉ logNearOneSet id` (despite Mathlib's
totalized `Real.log 0 = 0`), while `1 ∈ logNearOneSet id`. -/
theorem notMem_logNearOneSet_id_zero_and_mem_one :
    (0 : ℝ) ∉ logNearOneSet (id : ℝ → ℝ) ∧ (1 : ℝ) ∈ logNearOneSet (id : ℝ → ℝ) := by
  simp [mem_logNearOneSet_iff]

/-- Domain-authentic non-vacuity witness on `ℝ` with infinite-mass Lebesgue intensity `volume`:
there exist a monotone exhausting sequence `Sseq : ℕ → Set ℝ` of finite-measure measurable sets and
a non-constant nonnegative measurable density `φ : ℝ → ℝ` with integrable `(√φ - 1)²` and
`0 < volume (logNearOneSet φ)ᶜ < ∞` such that `poissonPPLaw volume` assigns probability `1` to
`poissonDensityOmega1 φ ∩ poissonDensityOmega2 Sseq φ volume`. -/
theorem exists_poissonDensityOmega_volume_real :
    ∃ (Sseq : ℕ → Set ℝ) (φ : ℝ → ℝ),
      (∀ n, MeasurableSet (Sseq n)) ∧ Monotone Sseq ∧ (⋃ n, Sseq n) = Set.univ ∧
        (∀ n, (volume : Measure ℝ) (Sseq n) < ∞) ∧
        (volume : Measure ℝ) Set.univ = ∞ ∧
        Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧
        Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) (volume : Measure ℝ) ∧
        0 < (volume : Measure ℝ) (logNearOneSet φ)ᶜ ∧
        (volume : Measure ℝ) (logNearOneSet φ)ᶜ < ∞ ∧
        poissonPPLaw (volume : Measure ℝ)
          (poissonDensityOmega1 φ ∩ poissonDensityOmega2 Sseq φ (volume : Measure ℝ)) = 1 := by
  let Sseq : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) (n : ℝ)
  let B : Set ℝ := Icc (0 : ℝ) 1
  let φ : ℝ → ℝ := fun x ↦ 1 + B.indicator (fun _ ↦ Real.exp 4 - 1) x
  have hS_meas (n : ℕ) : MeasurableSet (Sseq n) := measurableSet_Icc
  have hS_mono : Monotone Sseq := fun m n hmn x hx ↦
    ⟨by linarith [hx.1, (Nat.cast_le (α := ℝ)).mpr hmn],
      by linarith [hx.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
  have hS_union : (⋃ n, Sseq n) = Set.univ := by
    ext x
    simp only [Sseq, mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  have hS_fin (n : ℕ) : (volume : Measure ℝ) (Sseq n) < ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hφ : Measurable φ :=
    measurable_const.add (measurable_const.indicator measurableSet_Icc)
  have hφ0 (x : ℝ) : 0 ≤ φ x := by
    by_cases hx : x ∈ B
    · simp only [φ, indicator_of_mem hx, add_sub_cancel]
      positivity
    · simp [φ, hx]
  have hsq_eq :
      (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) =
        B.indicator (fun _ ↦ (Real.exp 2 - 1) ^ 2) := by
    ext x
    by_cases hx : x ∈ B
    · have he4 : Real.sqrt (Real.exp 4) = Real.exp 2 := by
        have hsq2 : Real.exp 4 = Real.exp 2 ^ 2 := by
          rw [sq, ← Real.exp_add]
          norm_num
        rw [hsq2, Real.sqrt_sq (Real.exp_pos 2).le]
      simp [φ, hx, he4]
    · simp [φ, hx]
  have hsq : Integrable (fun x ↦ (Real.sqrt (φ x) - 1) ^ 2) (volume : Measure ℝ) := by
    rw [hsq_eq]
    have hB_fin : (volume : Measure ℝ) B < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (hs := hB_fin.ne)).integrable_indicator measurableSet_Icc
  have hB_sub_compl : B ⊆ (logNearOneSet φ)ᶜ := by
    intro x hx
    rw [mem_compl_iff, mem_logNearOneSet_iff]
    rintro ⟨_, hle⟩
    simp only [φ, indicator_of_mem hx, add_sub_cancel, Real.log_exp] at hle
    norm_num at hle
  have hcompl_pos : 0 < (volume : Measure ℝ) (logNearOneSet φ)ᶜ := by
    have hB_pos : 0 < (volume : Measure ℝ) B := by
      rw [Real.volume_Icc]
      simp
    exact hB_pos.trans_le (measure_mono hB_sub_compl)
  refine ⟨Sseq, φ, hS_meas, hS_mono, hS_union, hS_fin, by simp, hφ, hφ0, hsq,
    hcompl_pos, measure_compl_logNearOneSet_lt_top hφ hφ0 hsq,
    poissonPPLaw_inter_poissonDensityOmega_eq_one (volume : Measure ℝ) hS_meas hS_mono hS_fin
      hφ hφ0 hsq⟩

end Witnesses

end Papers.arxiv_2404_00294

end
