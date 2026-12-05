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

public import Papers.arxiv_2404_00294.ProductPoissonRenyi

import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Generalized Tsallis Divergences and Hellinger Distances of Sigma-Finite Measures

Canonical definition, reference-measure and density invariance, Poisson–Rényi representation,
probability- and finite-measure specializations, Kullback–Leibler and Rényi bridges, $f$-divergence
convex generator representation, order monotonicity and interval continuity, skew-symmetry and
subcritical bounds, characterizations of absolute continuity and mutual singularity, and extended
Hellinger distance with triangle inequality for $\sigma$-finite measures in Lasse Leskelä,
*"Information divergences and likelihood ratios of Poisson processes and point patterns"*
(`arXiv:2404.00294v2`).

## Main declarations

* **Canonical Tsallis divergence and representation**:
  * `tsallisDiv`, `tsallisDiv_def`,
    `tsallisDiv_self`, `tsallisDiv_zero`,
    `tsallisDiv_zero_left`, `tsallisDiv_zero_right`,
    `tsallisDiv_zero_right_of_lt_one`.
  * `tsallisDiv_eq_lintegral_of_densities`,
    `tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure`,
    `tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add`.
  * `tsallisDiv_zero_eq_measure`,
    `tsallisDiv_one_of_densities`,
    `tsallisDiv_of_ne_zero_one_of_densities`,
    `tsallisDiv_eq_lintegral_of_ac`,
    `tsallisDiv_eq_lintegral_of_ac_rnDeriv`.
* **Finite-measure, probability-measure, Kullback–Leibler, Rényi, and $f$-divergence bridges**:
  * `tsallisDiv_of_isFiniteMeasure_of_lt_one`,
    `tsallisDiv_of_isFiniteMeasure_of_lt_one_of_densities`,
    `tsallisDiv_of_isFiniteMeasure_of_one_lt`,
    `tsallisDiv_of_isProbabilityMeasure_of_lt_one`,
    `tsallisDiv_of_isProbabilityMeasure_of_lt_one_of_densities`.
  * `tsallisDiv_one_eq_klDiv`,
    `tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_lt_one`,
    `tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_one_lt`,
    `tsallisDiv_coe_ereal_eq_of_renyiDiv`.
  * `tsallisGenerator`, `tsallisGenerator_def`,
    `tsallisGenerator_one_right`,
    `tsallisGenerator_nonneg_of_pos`,
    `convexOn_Ioi_tsallisGenerator`,
    `tsallisDiv_eq_lintegral_tsallisGenerator_of_pos_densities`.
* **Order monotonicity, interval continuity, skew-symmetry, and bounds**:
  * `tsallisDiv_mono`, `continuousOn_tsallisDiv`.
  * `mul_tsallisDiv_one_sub`, `one_sub_mul_tsallisDiv_comm`,
    `tsallisDiv_bounds`.
* **Absolute continuity and mutual singularity characterizations**:
  * `absolutelyContinuous_iff_tsallisDiv_zero`,
    `mutuallySingular_iff_tsallisDiv_zero`,
    `mutuallySingular_iff_tsallisDiv_zero_symm`.
* **Extended Hellinger distance and metric triangle inequality**:
  * `tsallisDiv_half_eq_two_mul_ehellingerSq`,
    `tsallisDiv_half_comm`,
    `ehellingerSq_eq_one_sub_exp_half_renyiDiv`,
    `ehellingerSq_eq_lintegral_of_densities`,
    `ehellingerSq_eq_lintegral_of_ac`.
  * `ehellingerDist`, `ehellingerDist_def`,
    `ehellingerDist_self`, `ehellingerDist_comm`,
    `ehellingerDist_eq_zero_iff`, `ehellingerDist_triangle`.
* **Intended-domain infinite-measure benchmark**:
  * `exists_tsallisDiv_volume_real`.

## Source correspondence

Anchored to `MemoWithLeftovers-v2.01-clean.tex`
(Sections 3.1–3.4 and Section 7.1, lines 373–676 and 1691–1866):

* `\label{eq:Tsallis}` (`lines 391–403`): `tsallisDiv`, `tsallisDiv_def`,
  `tsallisDiv_zero_eq_measure`, `tsallisDiv_one_of_densities`,
  `tsallisDiv_of_ne_zero_one_of_densities`.
* `\label{the:Tsallis}`, `\label{eq:TsallisPoissonNew}` (Theorem 3.1, `lines 406–418`, `1742–1865`):
  `tsallisDiv_eq_lintegral_of_densities`,
  `tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure`,
  `tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add`,
  `tsallisDiv_mono`, `continuousOn_tsallisDiv`.
* Section 3.1 Remark 3.2 (`lines 423–435`):
  `tsallisDiv_of_isProbabilityMeasure_of_lt_one`,
  `tsallisDiv_of_isProbabilityMeasure_of_lt_one_of_densities`,
  `tsallisDiv_one_eq_klDiv`,
  `tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_lt_one`,
  `tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_one_lt`,
  `tsallisDiv_coe_ereal_eq_of_renyiDiv`,
  `tsallisDiv_of_isFiniteMeasure_of_lt_one`,
  `tsallisDiv_of_isFiniteMeasure_of_lt_one_of_densities`,
  `tsallisDiv_of_isFiniteMeasure_of_one_lt`.
* Section 3.1 Remark 3.3 (`lines 437–440`):
  `tsallisDiv_half_eq_two_mul_ehellingerSq`, `tsallisDiv_one_eq_klDiv`.
* Section 3.1 Remark 3.4 (`lines 442–446`):
  `tsallisGenerator`, `tsallisGenerator_def`, `tsallisGenerator_one_right`,
  `tsallisGenerator_nonneg_of_pos`, `convexOn_Ioi_tsallisGenerator`,
  `tsallisDiv_eq_lintegral_tsallisGenerator_of_pos_densities`.
* `\label{the:TsallisAC}`, `\label{eq:TsallisAC}` (Proposition 3.5, `lines 456–475`):
  `tsallisDiv_eq_lintegral_of_ac`, `tsallisDiv_eq_lintegral_of_ac_rnDeriv`.
* `\label{the:TsallisSkewSymmetry}` (Proposition 3.6, `lines 477–483`):
  `mul_tsallisDiv_one_sub`, `one_sub_mul_tsallisDiv_comm`.
* `\label{the:TsallisBounds}` (Proposition 3.7, `lines 485–500`):
  `tsallisDiv_bounds`.
* `\label{the:AbsoluteContinuityMeasure}` (Proposition 3.8, `lines 568–585`):
  `absolutelyContinuous_iff_tsallisDiv_zero`.
* `\label{the:SingularityFiniteMeasures}` (Proposition 3.9, `lines 590–610`):
  `mutuallySingular_iff_tsallisDiv_zero`, `mutuallySingular_iff_tsallisDiv_zero_symm`.
* `\label{eq:Hellinger}`, `\label{eq:HellingerTsallis}`, `\label{eq:HellingerRenyi}`
  (`lines 619–639`): `ehellingerDist`, `tsallisDiv_half_eq_two_mul_ehellingerSq`,
  `tsallisDiv_half_comm`, `ehellingerSq_eq_one_sub_exp_half_renyiDiv`.
* `\label{the:Hellinger}` (Proposition 3.10, `lines 642–656`):
  `ehellingerSq_eq_lintegral_of_densities`, `ehellingerSq_eq_lintegral_of_ac`.
* `\label{the:HellingerTriangle}` (Proposition 3.11, `lines 658–674`):
  `ehellingerDist_triangle`.
* `\label{the:RenyiPoisson}` (Lemma 7.1, `lines 1694–1739`): imported from
  `Papers.«arxiv-2404.00294».ProductPoissonRenyi` (`renyiDiv_poissonMeasure`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_00294

open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal


/-! ### 1. Canonical definition, independence of reference measure, and closed forms -/

section DefinitionAndRepresentation

variable {S : Type*} [MeasurableSpace S]

/-- **Generalized Tsallis divergence** $T_\alpha(\lambda \Vert \mu)$ of order
$\alpha \in \mathbb{R}_+$ between measures $\lambda$ and $\mu$ on a measurable space $S$,
canonically defined using Radon–Nikodym densities with respect to $\lambda + \mu$ so no auxiliary
reference measure or density choice appears in the signature. -/
noncomputable def tsallisDiv (α : ℝ≥0) (la μ : Measure S) : ℝ≥0∞ :=
  ∫⁻ x, tsallisIntegrand α (la.rnDeriv (la + μ) x).toNNReal
    (μ.rnDeriv (la + μ) x).toNNReal ∂(la + μ)

/-- Definitional unfolding of `tsallisDiv`. -/
theorem tsallisDiv_def (α : ℝ≥0) (la μ : Measure S) :
    tsallisDiv α la μ =
      ∫⁻ x, tsallisIntegrand α (la.rnDeriv (la + μ) x).toNNReal
        (μ.rnDeriv (la + μ) x).toNNReal ∂(la + μ) := rfl

/-- Self-vanishing of `tsallisDiv`: $T_\alpha(\lambda \Vert \lambda) = 0$ for any measure
$\lambda$ and order $\alpha \ge 0$. -/
@[simp, grind =]
theorem tsallisDiv_self (α : ℝ≥0) (la : Measure S) : tsallisDiv α la la = 0 := by
  rw [tsallisDiv_def]
  simp [tsallisIntegrand_self]

private lemma lintegral_tsallisIntegrand_mul_rnDeriv {ν₁ ν₂ : Measure S}
    [SigmaFinite ν₁] [SigmaFinite ν₂] (hν : ν₁ ≪ ν₂) (α : ℝ≥0) {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, tsallisIntegrand α (f x) (g x) ∂ν₁ =
      ∫⁻ x, tsallisIntegrand α
        ((ν₁.rnDeriv ν₂ x).toNNReal * f x) ((ν₁.rnDeriv ν₂ x).toNNReal * g x) ∂ν₂ := by
  rw [← lintegral_rnDeriv_mul hν]
  · refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top ν₁ ν₂] with x hx_top
    rw [tsallisIntegrand_mul, ENNReal.coe_toNNReal hx_top, mul_comm]
  · exact ((measurable_tsallisIntegrand α).comp (hf.prodMk hg)).aemeasurable

private lemma rnDeriv_add_mul_rnDeriv_eq {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    {f : S → ℝ≥0} (hf : Measurable f) (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ ≪ ν) :
    (fun x ↦ ((la + μ).rnDeriv ν x).toNNReal * (la.rnDeriv (la + μ) x).toNNReal) =ᵐ[ν] f := by
  have hla_ac : la ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right μ
  have hla_ν : la ≪ ν := hla ▸ withDensity_absolutelyContinuous ν _
  have hsum_ν : la + μ ≪ ν := hla_ν.add_left hmu
  have hmul : la.rnDeriv ν =ᵐ[ν] fun x ↦ la.rnDeriv (la + μ) x * (la + μ).rnDeriv ν x := by
    have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hsum_ν
      (Measure.measurable_rnDeriv la (la + μ)).aemeasurable
    rwa [Measure.withDensity_rnDeriv_eq la (la + μ) hla_ac] at h1
  have hrn_la : la.rnDeriv ν =ᵐ[ν] fun x ↦ (f x : ℝ≥0∞) := by
    rw [hla]
    exact Measure.rnDeriv_withDensity ν hf.coe_nnreal_ennreal
  have htop_ae : ∀ᵐ x ∂ν, (la + μ).rnDeriv ν x ≠ 0 → la.rnDeriv (la + μ) x ≠ ∞ := by
    have hZ : MeasurableSet {x | la.rnDeriv (la + μ) x = ∞} :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv la (la + μ)) measurable_const
    have h0' : ν.withDensity ((la + μ).rnDeriv ν) {x | la.rnDeriv (la + μ) x = ∞} = 0 := by
      rw [Measure.withDensity_rnDeriv_eq (la + μ) ν hsum_ν]
      simpa only [Classical.not_not] using ae_iff.1 (Measure.rnDeriv_ne_top la (la + μ))
    rw [withDensity_measure_eq_zero_iff (Measure.measurable_rnDeriv (la + μ) ν) hZ] at h0'
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h0'
    push Not at hx
    exact ⟨pos_iff_ne_zero.2 hx.1, hx.2⟩
  filter_upwards [hmul, hrn_la, htop_ae, Measure.rnDeriv_ne_top (la + μ) ν] with
    x hmulx hla_x htopx hsum_top
  rcases eq_or_ne ((la + μ).rnDeriv ν x) 0 with h0 | h0
  · have hfx : (f x : ℝ≥0∞) = 0 := by rw [← hla_x, hmulx, h0, mul_zero]
    rw [h0, ENNReal.toNNReal_zero, zero_mul]
    exact (ENNReal.coe_eq_zero.1 hfx).symm
  · have hla_top : la.rnDeriv (la + μ) x ≠ ∞ := htopx h0
    have heq : (la + μ).rnDeriv ν x * la.rnDeriv (la + μ) x = (f x : ℝ≥0∞) := by
      rw [mul_comm, ← hmulx, hla_x]
    have heq' := congrArg ENNReal.toNNReal heq
    simpa [ENNReal.toNNReal_mul] using heq'

/-- **Reference-measure and density invariance**: for any $\sigma$-finite measures $\lambda, \mu,
\nu$ with $\lambda = \nu.\mathrm{withDensity}(f)$ and $\mu = \nu.\mathrm{withDensity}(g)$ for
measurable densities $f, g : S \to \mathbb{R}_+$, $T_\alpha(\lambda \Vert \mu) = \int_S
\text{tsallisIntegrand}(\alpha, f(x), g(x)) \, d\nu$. -/
theorem tsallisDiv_eq_lintegral_of_densities (α : ℝ≥0) {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv α la μ = ∫⁻ x, tsallisIntegrand α (f x) (g x) ∂ν := by
  have hla_ν : la ≪ ν := hla ▸ withDensity_absolutelyContinuous ν _
  have hmu_ν : μ ≪ ν := hmu ▸ withDensity_absolutelyContinuous ν _
  have hsum_ν : la + μ ≪ ν := hla_ν.add_left hmu_ν
  have hf_rn : Measurable (fun x ↦ (la.rnDeriv (la + μ) x).toNNReal) :=
    (Measure.measurable_rnDeriv la (la + μ)).ennreal_toNNReal
  have hg_rn : Measurable (fun x ↦ (μ.rnDeriv (la + μ) x).toNNReal) :=
    (Measure.measurable_rnDeriv μ (la + μ)).ennreal_toNNReal
  rw [tsallisDiv_def, lintegral_tsallisIntegrand_mul_rnDeriv hsum_ν α hf_rn hg_rn]
  have hae1 := rnDeriv_add_mul_rnDeriv_eq hf hla hmu_ν
  have hae2 :
      (fun x ↦ ((la + μ).rnDeriv ν x).toNNReal * (μ.rnDeriv (la + μ) x).toNNReal) =ᵐ[ν] g := by
    simpa only [add_comm μ la] using rnDeriv_add_mul_rnDeriv_eq hg hmu hla_ν
  refine lintegral_congr_ae ?_
  filter_upwards [hae1, hae2] with x hx1 hx2
  rw [hx1, hx2]

/-- **Poisson–Rényi representation**: for any $\sigma$-finite measures $\lambda, \mu, \nu$ with
measurable densities $f, g : S \to \mathbb{R}_+$ relative to $\nu$,
$T_\alpha(\lambda \Vert \mu) = \int_S D_\alpha(\mathrm{Poi}(f(x)) \Vert \mathrm{Poi}(g(x))) \,
d\nu$. -/
theorem tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure (α : ℝ≥0) {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv α la μ =
      ∫⁻ x, renyiDiv (α : ℝ≥0∞) (poissonMeasure (f x)) (poissonMeasure (g x)) ∂ν := by
  simp_rw [renyiDiv_poissonMeasure]
  exact tsallisDiv_eq_lintegral_of_densities α hf hg hla hmu

/-- **Canonical Poisson–Rényi representation** relative to $\lambda + \mu$ for any
measures $\lambda, \mu$. -/
theorem tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add (α : ℝ≥0) (la μ : Measure S) :
    tsallisDiv α la μ =
      ∫⁻ x, renyiDiv (α : ℝ≥0∞)
        (poissonMeasure (la.rnDeriv (la + μ) x).toNNReal)
        (poissonMeasure (μ.rnDeriv (la + μ) x).toNNReal) ∂(la + μ) := by
  simp_rw [renyiDiv_poissonMeasure, tsallisDiv_def]

/-- **Order-zero formula**: $T_0(\lambda \Vert \mu) = \mu(\{x \mid \frac{d\lambda}{d\nu}(x) = 0\})$
for any measurable densities $f, g$ of $\sigma$-finite measures $\lambda, \mu$ with respect to
$\nu$. -/
theorem tsallisDiv_zero_eq_measure {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv 0 la μ = μ {x | f x = 0} := by
  rw [tsallisDiv_eq_lintegral_of_densities 0 hf hg hla hmu]
  have hZ : MeasurableSet {x : S | f x = 0} := measurableSet_eq_fun hf measurable_const
  rw [hmu, withDensity_apply _ hZ, ← lintegral_indicator hZ]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : f x = 0
  · simp [hx, indicator_of_mem]
  · simp [hx, indicator_of_notMem]

private lemma exists_measurable_withDensity_add_pair (la μ : Measure S)
    [SigmaFinite la] [SigmaFinite μ] :
    ∃ f g : S → ℝ≥0, Measurable f ∧ Measurable g ∧
      la = (la + μ).withDensity (fun x ↦ (f x : ℝ≥0∞)) ∧
      μ = (la + μ).withDensity (fun x ↦ (g x : ℝ≥0∞)) := by
  have hla_ac : la ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right μ
  have hmu_ac : μ ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right' la
  refine ⟨fun x ↦ (la.rnDeriv (la + μ) x).toNNReal, fun x ↦ (μ.rnDeriv (la + μ) x).toNNReal,
    (Measure.measurable_rnDeriv la (la + μ)).ennreal_toNNReal,
    (Measure.measurable_rnDeriv μ (la + μ)).ennreal_toNNReal, ?_, ?_⟩
  · refine (Measure.withDensity_rnDeriv_eq la (la + μ) hla_ac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top la (la + μ)] with x hx
    exact (ENNReal.coe_toNNReal hx).symm
  · refine (Measure.withDensity_rnDeriv_eq μ (la + μ) hmu_ac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top μ (la + μ)] with x hx
    exact (ENNReal.coe_toNNReal hx).symm

/-- **Order-zero canonical formula**: $T_0(\lambda \Vert \mu) =
\mu(\{x \mid \frac{d\lambda}{d(\lambda + \mu)}(x) = 0\})$ for $\sigma$-finite $\lambda, \mu$. -/
theorem tsallisDiv_zero (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    tsallisDiv 0 la μ = μ {x | la.rnDeriv (la + μ) x = 0} := by
  set Z : Set S := {x | la.rnDeriv (la + μ) x = 0}
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv la (la + μ)) measurable_const
  have hmuZ : μ Z = ∫⁻ x, Z.indicator (μ.rnDeriv (la + μ)) x ∂(la + μ) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ (la + μ)
      (Measure.AbsolutelyContinuous.rfl.add_right' la)]
    rw [withDensity_apply _ hZ, lintegral_indicator hZ]
  rw [tsallisDiv_def, hmuZ]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top la (la + μ), Measure.rnDeriv_ne_top μ (la + μ)] with
    x hla_top hmu_top
  rw [tsallisIntegrand_zero]
  by_cases hx : la.rnDeriv (la + μ) x = 0
  · simp [Z, hx, indicator_of_mem, ENNReal.coe_toNNReal hmu_top]
  · have hx_nn : (la.rnDeriv (la + μ) x).toNNReal ≠ 0 := fun h ↦
      hx (by rw [← ENNReal.coe_toNNReal hla_top, h, ENNReal.coe_zero])
    simp [Z, hx, hx_nn, indicator_of_notMem]

/-- Left-zero evaluation: $T_\alpha(0 \Vert \mu) = \mu(S)$ for any $\sigma$-finite measure $\mu$
and order $\alpha \ge 0$. -/
@[simp, grind =]
theorem tsallisDiv_zero_left (α : ℝ≥0) (μ : Measure S) [SigmaFinite μ] :
    tsallisDiv α 0 μ = μ Set.univ := by
  have h0 : (0 : Measure S) = μ.withDensity (fun _ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) := by simp
  have h1 : μ = μ.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp
  rw [tsallisDiv_eq_lintegral_of_densities α measurable_const measurable_const h0 h1]
  have hid : tsallisIntegrand α 0 1 = 1 := by
    rcases eq_or_ne α 0 with rfl | hα0; · simp
    rcases eq_or_ne α 1 with rfl | hα1; · simp
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt]
      have h1a : (1 : ℝ) - (α : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hlt)).ne'
      simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hα0), h1a]
    · simp [tsallisIntegrand_of_one_lt hgt]
  simp_rw [hid, lintegral_one]

/-- Right-zero evaluation at order $\alpha = 0$: $T_0(\lambda \Vert 0) = 0$. -/
@[simp, grind =]
theorem tsallisDiv_zero_right (la : Measure S) : tsallisDiv 0 la 0 = 0 := by
  rw [tsallisDiv_def]
  simp only [add_zero, tsallisIntegrand_zero]
  refine (lintegral_eq_zero_iff' ?_).2 ?_
  · exact (Measurable.ite
      (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toNNReal measurable_const)
      (Measure.measurable_rnDeriv _ _).ennreal_toNNReal.coe_nnreal_ennreal
      measurable_const).aemeasurable
  · filter_upwards [Measure.rnDeriv_zero la] with x hx
    simp [hx]

/-- Right-zero evaluation for $0 < \alpha < 1$: $T_\alpha(\lambda \Vert 0) = \frac{\alpha}{1 -
\alpha} \lambda(S)$ for any $\sigma$-finite measure $\lambda$. -/
theorem tsallisDiv_zero_right_of_lt_one {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (la : Measure S) [SigmaFinite la] :
    tsallisDiv α la 0 = ENNReal.ofReal ((α : ℝ) / (1 - (α : ℝ))) * la Set.univ := by
  have h1 : la = la.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp
  have h0 : (0 : Measure S) = la.withDensity (fun _ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) := by simp
  rw [tsallisDiv_eq_lintegral_of_densities α measurable_const measurable_const h1 h0]
  have hval : tsallisIntegrand α 1 0 = ENNReal.ofReal ((α : ℝ) / (1 - (α : ℝ))) := by
    rw [tsallisIntegrand_of_lt_one hα0 hα1]
    have h1a : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hα1)
    simp only [NNReal.coe_one, mul_one, NNReal.coe_zero, mul_zero, add_zero,
      Real.zero_rpow h1a.ne', sub_zero]
  simp_rw [hval, lintegral_const]

/-- **Order-one explicit piecewise density formula**:
for $\sigma$-finite measures $\lambda, \mu, \nu$ with measurable densities $f, g : S \to
\mathbb{R}_+$ relative to $\nu$, $T_1(\lambda \Vert \mu) = \int_S (f \log(f/g) + g - f) \, d\nu$
under the zero-division conventions $0 \log(0/t) = 0$ and $s \log(s/0) = \infty$ for $s > 0$. -/
theorem tsallisDiv_one_of_densities {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv 1 la μ =
      ∫⁻ x, (if f x = 0 then (g x : ℝ≥0∞) else if g x = 0 then ∞
        else ENNReal.ofReal ((f x : ℝ) * Real.log ((f x : ℝ) / (g x : ℝ)) +
          (g x : ℝ) - (f x : ℝ))) ∂ν := by
  rw [tsallisDiv_eq_lintegral_of_densities 1 hf hg hla hmu]
  simp_rw [tsallisIntegrand_one]

/-- **Non-unit finite-order piecewise density formula**:
for $\alpha \notin \{0, 1\}$ and $\sigma$-finite measures $\lambda, \mu, \nu$ with measurable
densities $f, g : S \to \mathbb{R}_+$ relative to $\nu$,
$T_\alpha(\lambda \Vert \mu) = \int_S \frac{\alpha f + (1 - \alpha) g - f^\alpha g^{1 - \alpha}}
{1 - \alpha} \, d\nu$ with exact extended-real convention for $\alpha > 1$ at $g = 0$. -/
theorem tsallisDiv_of_ne_zero_one_of_densities {α : ℝ≥0} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {la μ ν : Measure S} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv α la μ =
      if α < 1 then
        ∫⁻ x, ENNReal.ofReal (((α : ℝ) * (f x : ℝ) + (1 - (α : ℝ)) * (g x : ℝ) -
          (f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) ∂ν
      else
        ∫⁻ x, (if f x = 0 then (g x : ℝ≥0∞) else if g x = 0 then ∞
          else ENNReal.ofReal (((α : ℝ) * (f x : ℝ) + (1 - (α : ℝ)) * (g x : ℝ) -
            (f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ)))) ∂ν := by
  rw [tsallisDiv_eq_lintegral_of_densities α hf hg hla hmu]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · rw [ite_eq_left hlt]
    simp_rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt]
  · rw [ite_eq_right (not_lt.2 hgt.le)]
    simp_rw [tsallisIntegrand_of_one_lt hgt]

/-- **Absolutely continuous specialization**: for any $\sigma$-finite measure $\mu$ and measurable
density $\varphi : S \to \mathbb{R}_+$ with $\lambda = \mu.\mathrm{withDensity}(\varphi)$ (which is
$\sigma$-finite and satisfies $\lambda \ll \mu$),
$T_\alpha(\lambda \Vert \mu) = \int_S \text{tsallisIntegrand}(\alpha, \varphi(x), 1) \, d\mu$. -/
theorem tsallisDiv_eq_lintegral_of_ac (α : ℝ≥0) {la μ : Measure S} [SigmaFinite μ]
    {φ : S → ℝ≥0} (hφ : Measurable φ) (hla : la = μ.withDensity (fun x ↦ (φ x : ℝ≥0∞))) :
    tsallisDiv α la μ = ∫⁻ x, tsallisIntegrand α (φ x) 1 ∂μ := by
  have hla_sf : SigmaFinite la := hla ▸ inferInstance
  have hmu : μ = μ.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp
  exact tsallisDiv_eq_lintegral_of_densities α hφ measurable_const hla hmu

/-- **Canonical Radon–Nikodym absolutely continuous form**: for $\sigma$-finite measures
$\lambda, \mu$ with $\lambda \ll \mu$,
$T_\alpha(\lambda \Vert \mu) = \int_S \text{tsallisIntegrand}(\alpha, (d\lambda/d\mu)(x), 1) \,
d\mu$. -/
theorem tsallisDiv_eq_lintegral_of_ac_rnDeriv (α : ℝ≥0) {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] (hla : la ≪ μ) :
    tsallisDiv α la μ = ∫⁻ x, tsallisIntegrand α (la.rnDeriv μ x).toNNReal 1 ∂μ := by
  have hla_wd : la = μ.withDensity (fun x ↦ ((la.rnDeriv μ x).toNNReal : ℝ≥0∞)) := by
    refine (Measure.withDensity_rnDeriv_eq la μ hla).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx
    exact (ENNReal.coe_toNNReal hx).symm
  exact tsallisDiv_eq_lintegral_of_ac α (Measure.measurable_rnDeriv la μ).ennreal_toNNReal hla_wd

private lemma lintegral_ofReal_densities_rpow_eq_hellingerIntegral {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {f g : S → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    ∫⁻ x, ENNReal.ofReal ((f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) ∂ν =
      hellingerIntegral (α : ℝ) la μ := by
  have hr0 : 0 < (α : ℝ) := NNReal.coe_pos.2 hα0
  have hr1 : (α : ℝ) < 1 := NNReal.coe_lt_coe.2 hα1
  have h1r : 0 < 1 - (α : ℝ) := sub_pos.2 hr1
  have hmu_ac : μ ≪ ν := hmu ▸ withDensity_absolutelyContinuous ν _
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := ν) hmu_ac hr0 hr1]
  refine lintegral_congr_ae ?_
  filter_upwards [hla ▸ Measure.rnDeriv_withDensity ν hf.coe_nnreal_ennreal,
    hmu ▸ Measure.rnDeriv_withDensity ν hg.coe_nnreal_ennreal] with x hx_la hx_mu
  rw [hx_la, hx_mu, ENNReal.ofReal_mul (Real.rpow_nonneg (f x).coe_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg (f x).coe_nonneg hr0.le,
    ← ENNReal.ofReal_rpow_of_nonneg (g x).coe_nonneg h1r.le,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Finite-measure density simplification for $0 < \alpha < 1$**: for finite measures
$\lambda, \mu$ with measurable densities $f, g : S \to \mathbb{R}_+$ relative to a $\sigma$-finite
measure $\nu$,
$T_\alpha(\lambda \Vert \mu) = \frac{\alpha \lambda(S) + (1 - \alpha) \mu(S) -
\int_S f^\alpha g^{1 - \alpha} \, d\nu}{1 - \alpha}$. -/
theorem tsallisDiv_of_isFiniteMeasure_of_lt_one_of_densities {la μ ν : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] [SigmaFinite ν] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {f g : S → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv α la μ =
      ((α : ℝ≥0∞) * la Set.univ + ((1 - α : ℝ≥0) : ℝ≥0∞) * μ Set.univ -
        ∫⁻ x, ENNReal.ofReal ((f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) ∂ν) /
        ((1 - α : ℝ≥0) : ℝ≥0∞) := by
  have hc0 : ((1 - α : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (tsub_pos_iff_lt.2 hα1).ne'
  have hcoe1 : ((1 - α : ℝ≥0) : ℝ) = 1 - (α : ℝ) := by simp [NNReal.coe_sub hα1.le]
  have h1r : 0 < 1 - (α : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hα1)
  set H := ∫⁻ x, ENNReal.ofReal ((f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) ∂ν
  have hH_ne_top : H ≠ ∞ := by
    rw [show H = hellingerIntegral (α : ℝ) la μ from
      lintegral_ofReal_densities_rpow_eq_hellingerIntegral hα0 hα1 hf hg hla hmu]
    exact ((hellingerIntegral_le_rpow_mul_rpow (NNReal.coe_pos.2 hα0)
      (NNReal.coe_lt_coe.2 hα1)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg α.coe_nonneg (measure_ne_top la _))
        (ENNReal.rpow_lt_top_of_nonneg h1r.le (measure_ne_top μ _)))).ne
  have hla_int : la Set.univ = ∫⁻ x, (f x : ℝ≥0∞) ∂ν := by
    rw [hla, withDensity_apply' _ Set.univ, setLIntegral_univ]
  have hmu_int : μ Set.univ = ∫⁻ x, (g x : ℝ≥0∞) ∂ν := by
    rw [hmu, withDensity_apply' _ Set.univ, setLIntegral_univ]
  have hmeas_ts : Measurable (fun x ↦ tsallisIntegrand α (f x) (g x)) :=
    (measurable_tsallisIntegrand α).comp (hf.prodMk hg)
  have hpoint : ∀ x, ((1 - α : ℝ≥0) : ℝ≥0∞) * tsallisIntegrand α (f x) (g x) +
      ENNReal.ofReal ((f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) =
      (α : ℝ≥0∞) * (f x : ℝ≥0∞) + ((1 - α : ℝ≥0) : ℝ≥0∞) * (g x : ℝ≥0∞) := fun x ↦ by
    rw [tsallisIntegrand_of_lt_one hα0 hα1, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hcoe1, mul_div_cancel₀ _ h1r.ne',
      ← ENNReal.ofReal_add (sub_nonneg.2 (Real.geom_mean_le_arith_mean2_weighted α.coe_nonneg
        h1r.le (f x).coe_nonneg (g x).coe_nonneg (add_sub_cancel (α : ℝ) 1)))
        (mul_nonneg (Real.rpow_nonneg (f x).coe_nonneg _) (Real.rpow_nonneg (g x).coe_nonneg _)),
      sub_add_cancel,
      ENNReal.ofReal_add (mul_nonneg α.coe_nonneg (f x).coe_nonneg)
        (mul_nonneg h1r.le (g x).coe_nonneg),
      ENNReal.ofReal_mul α.coe_nonneg, ENNReal.ofReal_mul h1r.le, ← hcoe1,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  have hsum : ((1 - α : ℝ≥0) : ℝ≥0∞) * tsallisDiv α la μ + H =
      (α : ℝ≥0∞) * la Set.univ + ((1 - α : ℝ≥0) : ℝ≥0∞) * μ Set.univ := by
    rw [tsallisDiv_eq_lintegral_of_densities α hf hg hla hmu,
      ← lintegral_const_mul _ hmeas_ts, ← lintegral_add_left (hmeas_ts.const_mul _),
      lintegral_congr hpoint, lintegral_add_left (hf.coe_nnreal_ennreal.const_mul _),
      lintegral_const_mul _ hf.coe_nnreal_ennreal, lintegral_const_mul _ hg.coe_nnreal_ennreal,
      ← hla_int, ← hmu_int]
  rw [← hsum, ENNReal.add_sub_cancel_right hH_ne_top, mul_comm,
    ENNReal.mul_div_cancel_right hc0 ENNReal.coe_ne_top]

/-- **Finite-measure Hellinger-integral formula for $0 < \alpha < 1$**: for finite measures
$\lambda, \mu$,
$T_\alpha(\lambda \Vert \mu) = \frac{\alpha \lambda(S) + (1 - \alpha) \mu(S) -
H_\alpha(\lambda \Vert \mu)}{1 - \alpha}$. -/
theorem tsallisDiv_of_isFiniteMeasure_of_lt_one {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    tsallisDiv α la μ =
      ((α : ℝ≥0∞) * la Set.univ + ((1 - α : ℝ≥0) : ℝ≥0∞) * μ Set.univ -
        hellingerIntegral (α : ℝ) la μ) / ((1 - α : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨f, g, hf, hg, hla_wd, hmu_wd⟩ := exists_measurable_withDensity_add_pair la μ
  rw [tsallisDiv_of_isFiniteMeasure_of_lt_one_of_densities hα0 hα1 hf hg hla_wd hmu_wd,
    lintegral_ofReal_densities_rpow_eq_hellingerIntegral hα0 hα1 hf hg hla_wd hmu_wd]

private lemma tsallisDiv_eq_top_of_one_le_of_not_ac {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] {α : ℝ≥0} (hα1 : 1 ≤ α) (hnot_ac : ¬ la ≪ μ) :
    tsallisDiv α la μ = ∞ := by
  obtain ⟨f, g, hf, hg, hla_wd, hmu_wd⟩ := exists_measurable_withDensity_add_pair la μ
  have hnot_wd : ¬ (la + μ).withDensity (fun x ↦ (f x : ℝ≥0∞)) ≪
      (la + μ).withDensity (fun x ↦ (g x : ℝ≥0∞)) := by rwa [← hla_wd, ← hmu_wd]
  let E : Set S := {x | 0 < f x ∧ g x = 0}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const hf).inter (measurableSet_eq_fun hg measurable_const)
  have hE_pos : (la + μ) E ≠ 0 :=
    mt (withDensity_coe_absolutelyContinuous_iff_ref_null hf hg).2 hnot_wd
  have htop_on_E : ∀ x ∈ E, tsallisIntegrand α (f x) (g x) = ∞ := by
    rintro x ⟨hfx, hgx⟩
    rcases eq_or_lt_of_le hα1 with rfl | hgt
    · simp [tsallisIntegrand_one, hfx.ne', hgx]
    · simp [tsallisIntegrand_of_one_lt hgt, hfx.ne', hgx]
  rw [tsallisDiv_eq_lintegral_of_densities α hf hg hla_wd hmu_wd, ← top_le_iff]
  calc
    ∞ = ∞ * (la + μ) E := (ENNReal.top_mul hE_pos).symm
    _ = ∫⁻ _ in E, ∞ ∂(la + μ) := (setLIntegral_const E ∞).symm
    _ = ∫⁻ x in E, tsallisIntegrand α (f x) (g x) ∂(la + μ) :=
        setLIntegral_congr_fun hE_meas fun x hx ↦ (htop_on_E x hx).symm
    _ ≤ ∫⁻ x, tsallisIntegrand α (f x) (g x) ∂(la + μ) := setLIntegral_le_lintegral E _

/-- **Finite-measure Hellinger-integral formula for $\alpha > 1$**: for finite measures
$\lambda, \mu$,
$T_\alpha(\lambda \Vert \mu) = \frac{H_\alpha(\lambda \Vert \mu) + (\alpha - 1) \mu(S) -
\alpha \lambda(S)}{\alpha - 1}$. -/
theorem tsallisDiv_of_isFiniteMeasure_of_one_lt {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] {α : ℝ≥0} (hα1 : 1 < α) :
    tsallisDiv α la μ =
      (hellingerIntegral (α : ℝ) la μ + ((α - 1 : ℝ≥0) : ℝ≥0∞) * μ Set.univ -
        (α : ℝ≥0∞) * la Set.univ) / ((α - 1 : ℝ≥0) : ℝ≥0∞) := by
  have hc0 : ((α - 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (tsub_pos_iff_lt.2 hα1).ne'
  have hd_ne_top : (α : ℝ≥0∞) * la Set.univ ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top la _)).ne
  by_cases hac : la ≪ μ
  · have hr1 : 1 < (α : ℝ) := NNReal.coe_lt_coe.2 hα1
    have hr0 : 0 < (α : ℝ) := zero_lt_one.trans hr1
    have hcoe_sub : ((α - 1 : ℝ≥0) : ℝ) = (α : ℝ) - 1 := by simp [NNReal.coe_sub hα1.le]
    let φ : S → ℝ≥0 := fun x ↦ (la.rnDeriv μ x).toNNReal
    have hφ : Measurable φ := (Measure.measurable_rnDeriv la μ).ennreal_toNNReal
    have hmeas_ts : Measurable (fun x ↦ tsallisIntegrand α (φ x) 1) :=
      (measurable_tsallisIntegrand α).comp (hφ.prodMk measurable_const)
    have hla_int : la Set.univ = ∫⁻ x, (φ x : ℝ≥0∞) ∂μ := by
      rw [← Measure.lintegral_rnDeriv hac]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx
      exact (ENNReal.coe_toNNReal hx).symm
    have hH_int : hellingerIntegral (α : ℝ) la μ =
        ∫⁻ x, ENNReal.ofReal ((φ x : ℝ) ^ (α : ℝ)) ∂μ := by
      rw [hellingerIntegral_of_one_lt_of_ac hr1 hac]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx
      rw [← ENNReal.ofReal_rpow_of_nonneg (φ x).coe_nonneg hr0.le,
        ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hx]
    have hpoint : ∀ x, ((α - 1 : ℝ≥0) : ℝ≥0∞) * tsallisIntegrand α (φ x) 1 +
        (α : ℝ≥0∞) * (φ x : ℝ≥0∞) =
        ENNReal.ofReal ((φ x : ℝ) ^ (α : ℝ)) + ((α - 1 : ℝ≥0) : ℝ≥0∞) * 1 := fun x ↦ by
      rw [tsallisIntegrand_of_one_lt hα1]
      rcases eq_or_ne (φ x) 0 with hx0 | hx0
      · simp [hx0, Real.zero_rpow hr0.ne']
      · rw [ite_eq_right hx0, ite_eq_right one_ne_zero]
        have hnn := tsallisReal_nonneg_of_one_lt hα1 (s := φ x) zero_lt_one
        have hlhs : ((α - 1 : ℝ≥0) : ℝ≥0∞) *
              ENNReal.ofReal (((α : ℝ) * (φ x : ℝ) + (1 - (α : ℝ)) * ((1 : ℝ≥0) : ℝ) -
                (φ x : ℝ) ^ (α : ℝ) * ((1 : ℝ≥0) : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) +
              (α : ℝ≥0∞) * (φ x : ℝ≥0∞) =
            ENNReal.ofReal (((α - 1 : ℝ≥0) : ℝ) *
              (((α : ℝ) * (φ x : ℝ) + (1 - (α : ℝ)) * ((1 : ℝ≥0) : ℝ) -
                (φ x : ℝ) ^ (α : ℝ) * ((1 : ℝ≥0) : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) +
              (α : ℝ) * (φ x : ℝ)) := by
          rw [ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg _) hnn)
              (mul_nonneg α.coe_nonneg (φ x).coe_nonneg),
            ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_mul α.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
        have hrhs : ENNReal.ofReal ((φ x : ℝ) ^ (α : ℝ)) + ((α - 1 : ℝ≥0) : ℝ≥0∞) * 1 =
            ENNReal.ofReal ((φ x : ℝ) ^ (α : ℝ) + ((α - 1 : ℝ≥0) : ℝ)) := by
          rw [mul_one, ENNReal.ofReal_add (Real.rpow_nonneg (φ x).coe_nonneg _)
            (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
        rw [hlhs, hrhs]
        congr 1
        rw [hcoe_sub, NNReal.coe_one, Real.one_rpow, mul_one, mul_one]
        have h1a : 1 - (α : ℝ) ≠ 0 := (sub_lt_zero.2 hr1).ne
        field_simp [h1a]
        ring
    have hsum : ((α - 1 : ℝ≥0) : ℝ≥0∞) * tsallisDiv α la μ + (α : ℝ≥0∞) * la Set.univ =
        hellingerIntegral (α : ℝ) la μ + ((α - 1 : ℝ≥0) : ℝ≥0∞) * μ Set.univ := by
      rw [tsallisDiv_eq_lintegral_of_ac_rnDeriv α hac, hla_int, hH_int]
      change ((α - 1 : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, tsallisIntegrand α (φ x) 1 ∂μ +
          (α : ℝ≥0∞) * ∫⁻ x, (φ x : ℝ≥0∞) ∂μ = _
      rw [← lintegral_const_mul _ hmeas_ts, ← lintegral_const_mul _ hφ.coe_nnreal_ennreal,
        ← lintegral_add_left (hmeas_ts.const_mul _), lintegral_congr hpoint,
        lintegral_add_left (by fun_prop), lintegral_const, mul_one]
    rw [← hsum, ENNReal.add_sub_cancel_right hd_ne_top, mul_comm,
      ENNReal.mul_div_cancel_right hc0 ENNReal.coe_ne_top]
  · rw [tsallisDiv_eq_top_of_one_le_of_not_ac hα1.le hac,
      hellingerIntegral_of_one_lt_of_not_ac (NNReal.coe_lt_coe.2 hα1) hac,
      top_add, ENNReal.top_sub hd_ne_top, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]

/-- **Classical probability-measure Tsallis formula for $0 < \alpha < 1$**: for probability
measures $\lambda, \mu$,
$T_\alpha(\lambda \Vert \mu) = \frac{1 - H_\alpha(\lambda \Vert \mu)}{1 - \alpha}$. -/
theorem tsallisDiv_of_isProbabilityMeasure_of_lt_one {la μ : Measure S}
    [IsProbabilityMeasure la] [IsProbabilityMeasure μ] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    tsallisDiv α la μ =
      (1 - hellingerIntegral (α : ℝ) la μ) / ((1 - α : ℝ≥0) : ℝ≥0∞) := by
  rw [tsallisDiv_of_isFiniteMeasure_of_lt_one hα0 hα1, measure_univ, measure_univ, mul_one,
    mul_one, ← ENNReal.coe_add, add_tsub_cancel_of_le hα1.le, ENNReal.coe_one]

/-- **Classical probability-measure density Tsallis formula for $0 < \alpha < 1$**: for probability
measures $\lambda, \mu$ with measurable densities $f, g : S \to \mathbb{R}_+$ relative to a
$\sigma$-finite measure $\nu$,
$T_\alpha(\lambda \Vert \mu) = \frac{1 - \int_S f^\alpha g^{1 - \alpha} \, d\nu}{1 - \alpha}$. -/
theorem tsallisDiv_of_isProbabilityMeasure_of_lt_one_of_densities {la μ ν : Measure S}
    [IsProbabilityMeasure la] [IsProbabilityMeasure μ] [SigmaFinite ν] {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {f g : S → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv α la μ =
      (1 - ∫⁻ x, ENNReal.ofReal ((f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) ∂ν) /
        ((1 - α : ℝ≥0) : ℝ≥0∞) := by
  rw [tsallisDiv_of_isProbabilityMeasure_of_lt_one hα0 hα1,
    lintegral_ofReal_densities_rpow_eq_hellingerIntegral hα0 hα1 hf hg hla hmu]

/-- **Unit-order Kullback–Leibler identity**: for finite measures $\lambda, \mu$,
$T_1(\lambda \Vert \mu) = \mathrm{KL}(\lambda \Vert \mu)$. -/
theorem tsallisDiv_one_eq_klDiv (la μ : Measure S) [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    tsallisDiv 1 la μ = klDiv la μ := by
  by_cases hac : la ≪ μ
  · rw [tsallisDiv_eq_lintegral_of_ac_rnDeriv 1 hac, klDiv_eq_lintegral_klFun_of_ac hac]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top la μ] with x hx
    have htr : ((la.rnDeriv μ x).toNNReal : ℝ) = (la.rnDeriv μ x).toReal := by
      rw [← ENNReal.coe_toReal ((la.rnDeriv μ x).toNNReal), ENNReal.coe_toNNReal hx]
    rw [tsallisIntegrand_one, klFun_apply]
    rcases eq_or_ne ((la.rnDeriv μ x).toNNReal) 0 with h0 | h0
    · have htr0 : (la.rnDeriv μ x).toReal = 0 := by rw [← htr, h0, NNReal.coe_zero]
      simp [h0, htr0]
    · rw [ite_eq_right h0, ite_eq_right one_ne_zero, NNReal.coe_one, div_one, htr]
  · rw [tsallisDiv_eq_top_of_one_le_of_not_ac le_rfl hac, klDiv_of_not_ac hac]

private lemma ereal_coe_nnreal_mul_ennreal (c : ℝ≥0) (z : ℝ≥0∞) :
    (((c : ℝ) : EReal) * (z : EReal)) = ((c : ℝ≥0∞) * z : ℝ≥0∞) := by
  rw [EReal.coe_ennreal_mul]
  rfl

/-- **Probability-measure Tsallis–Rényi identity for $0 < \alpha < 1$**: for probability measures
$\lambda, \mu$,
$T_\alpha(\lambda \Vert \mu) = \frac{1 - \exp(-(1 - \alpha) D_\alpha(\lambda \Vert \mu))}
{1 - \alpha}$. -/
theorem tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_lt_one {la μ : Measure S}
    [IsProbabilityMeasure la] [IsProbabilityMeasure μ] {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    tsallisDiv α la μ =
      (1 - EReal.exp (-(((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) la μ : EReal))) /
        ((1 - α : ℝ≥0) : ℝ≥0∞) := by
  have hexp := exp_mul_renyiDiv (μ := la) (ν := μ) (α := (α : ℝ≥0∞))
    (ENNReal.coe_ne_zero.2 hα0.ne') (ENNReal.coe_ne_one.2 hα1.ne) ENNReal.coe_ne_top
  rw [ENNReal.coe_toReal] at hexp
  have hsub : ((α : ℝ) - 1 : ℝ) = -(((1 - α : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_sub hα1.le, NNReal.coe_one]; ring
  have hcast : (((α : ℝ) - 1 : ℝ) : EReal) * (renyiDiv (α : ℝ≥0∞) la μ : EReal) =
      -(((1 - α : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) la μ : EReal) := by
    rw [hsub, EReal.coe_neg, neg_mul, ereal_coe_nnreal_mul_ennreal, EReal.coe_ennreal_mul]
  rw [tsallisDiv_of_isProbabilityMeasure_of_lt_one hα0 hα1, ← hexp, hcast]

/-- **Probability-measure Tsallis–Rényi identity for $\alpha > 1$**: for probability measures
$\lambda, \mu$,
$T_\alpha(\lambda \Vert \mu) = \frac{\exp((\alpha - 1) D_\alpha(\lambda \Vert \mu)) - 1}
{\alpha - 1}$. -/
theorem tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_one_lt {la μ : Measure S}
    [IsProbabilityMeasure la] [IsProbabilityMeasure μ] {α : ℝ≥0} (hα1 : 1 < α) :
    tsallisDiv α la μ =
      (EReal.exp ((((α - 1 : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) la μ : EReal)) - 1) /
        ((α - 1 : ℝ≥0) : ℝ≥0∞) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hexp := exp_mul_renyiDiv (μ := la) (ν := μ) (α := (α : ℝ≥0∞))
    (ENNReal.coe_ne_zero.2 hα0.ne') (ENNReal.coe_ne_one.2 hα1.ne') ENNReal.coe_ne_top
  rw [ENNReal.coe_toReal] at hexp
  have hsub : ((α : ℝ) - 1 : ℝ) = ((α - 1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub hα1.le, NNReal.coe_one]
  have hcast : (((α : ℝ) - 1 : ℝ) : EReal) * (renyiDiv (α : ℝ≥0∞) la μ : EReal) =
      (((α - 1 : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) la μ : EReal) := by
    rw [hsub, ereal_coe_nnreal_mul_ennreal, EReal.coe_ennreal_mul]
  rw [tsallisDiv_of_isFiniteMeasure_of_one_lt hα1, measure_univ, measure_univ, mul_one, mul_one,
    ← hexp, hcast]
  congr 1
  have hcoe : (α : ℝ≥0∞) = 1 + ((α - 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_add, add_tsub_cancel_of_le hα1.le]
  let E := EReal.exp ((((α - 1 : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) la μ : EReal))
  change E + ((α - 1 : ℝ≥0) : ℝ≥0∞) - (α : ℝ≥0∞) = E - 1
  rw [hcoe, add_comm (1 : ℝ≥0∞) ((α - 1 : ℝ≥0) : ℝ≥0∞), ← tsub_tsub,
    ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]

/-- **Unified extended-real probability-measure Tsallis–Rényi identity** for
$\alpha \notin \{0, 1\}$ and probability measures $\lambda, \mu$:
$T_\alpha(\lambda \Vert \mu) = \frac{1 - \exp(-(1 - \alpha) D_\alpha(\lambda \Vert \mu))}
{1 - \alpha}$ in $\overline{\mathbb{R}}$. -/
theorem tsallisDiv_coe_ereal_eq_of_renyiDiv {la μ : Measure S}
    [IsProbabilityMeasure la] [IsProbabilityMeasure μ] {α : ℝ≥0} (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    (tsallisDiv α la μ : EReal) =
      ((1 : EReal) - EReal.exp ((-(1 - (α : ℝ)) : ℝ) * (renyiDiv (α : ℝ≥0∞) la μ : EReal))) /
        ((1 - (α : ℝ) : ℝ) : EReal) := by
  have hexp_arg : (-(1 - (α : ℝ)) : ℝ) = (α : ℝ) - 1 := by ring
  rw [hexp_arg]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hα_pos : 0 < α := pos_iff_ne_zero.2 hα0
    have h1a : 0 < 1 - (α : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
    have hexp := exp_mul_renyiDiv (μ := la) (ν := μ) (α := (α : ℝ≥0∞))
      (ENNReal.coe_ne_zero.2 hα0) (ENNReal.coe_ne_one.2 hα1) ENNReal.coe_ne_top
    rw [ENNReal.coe_toReal] at hexp
    rw [hexp, tsallisDiv_of_isProbabilityMeasure_of_lt_one hα_pos hlt]
    have hH_le : hellingerIntegral (α : ℝ) la μ ≤ 1 :=
      hellingerIntegral_le_one (NNReal.coe_lt_coe.2 hlt).le
    lift hellingerIntegral (α : ℝ) la μ to ℝ≥0 using (hH_le.trans_lt ENNReal.one_lt_top).ne with h
    have hh_le : (h : ℝ) ≤ 1 := by exact_mod_cast hH_le
    have h1 : (1 : ℝ≥0∞) - (h : ℝ≥0∞) = ENNReal.ofReal (1 - (h : ℝ)) := by
      rw [ENNReal.ofReal_sub 1 h.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    have h2 : ((1 - α : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (α : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hlt.le, NNReal.coe_one]
    rw [h1, h2, ← ENNReal.ofReal_div_of_pos h1a, EReal.coe_ennreal_ofReal,
      max_eq_left (div_nonneg (sub_nonneg.2 hh_le) h1a.le), EReal.coe_div,
      EReal.coe_sub, EReal.coe_one, ← ENNReal.coe_toReal h,
      EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
  · have hα_pos : 0 < α := zero_lt_one.trans hgt
    have ha1 : 0 < (α : ℝ) - 1 := sub_pos.2 (NNReal.coe_lt_coe.2 hgt)
    have h1a_neg : 1 - (α : ℝ) < 0 := sub_lt_zero.2 (NNReal.coe_lt_coe.2 hgt)
    have hexp := exp_mul_renyiDiv (μ := la) (ν := μ) (α := (α : ℝ≥0∞))
      (ENNReal.coe_ne_zero.2 hα_pos.ne') (ENNReal.coe_ne_one.2 hα1) ENNReal.coe_ne_top
    rw [ENNReal.coe_toReal] at hexp
    have hsub : ((α : ℝ) - 1 : ℝ) = ((α - 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hgt.le, NNReal.coe_one]
    have hcast : (((α : ℝ) - 1 : ℝ) : EReal) * (renyiDiv (α : ℝ≥0∞) la μ : EReal) =
        (((α - 1 : ℝ≥0) : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) la μ : EReal) := by
      rw [hsub, ereal_coe_nnreal_mul_ennreal, EReal.coe_ennreal_mul]
    rw [tsallisDiv_of_isProbabilityMeasure_eq_of_renyiDiv_of_one_lt hgt, ← hcast, hexp]
    have h1_le : 1 ≤ hellingerIntegral (α : ℝ) la μ :=
      one_le_hellingerIntegral (NNReal.coe_lt_coe.2 hgt)
    rcases eq_or_ne (hellingerIntegral (α : ℝ) la μ) ∞ with htop | hfin
    · rw [htop, ENNReal.top_sub ENNReal.one_ne_top,
        ENNReal.top_div_of_ne_top ENNReal.coe_ne_top, EReal.coe_ennreal_top]
      have hnum : (1 : EReal) - ⊤ = ⊥ := rfl
      rw [hnum, EReal.bot_div_of_neg_ne_bot (EReal.coe_neg'.2 h1a_neg) (EReal.coe_ne_bot _)]
    · lift hellingerIntegral (α : ℝ) la μ to ℝ≥0 using hfin with h
      have hh_ge : 1 ≤ (h : ℝ) := by exact_mod_cast h1_le
      have h1 : (h : ℝ≥0∞) - 1 = ENNReal.ofReal ((h : ℝ) - 1) := by
        rw [ENNReal.ofReal_sub (h : ℝ) zero_le_one, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_one]
      have h2 : ((α - 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((α : ℝ) - 1) := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hgt.le, NNReal.coe_one]
      have hr : (((h : ℝ) - 1) / ((α : ℝ) - 1)) = (1 - (h : ℝ)) / (1 - (α : ℝ)) := by
        field_simp [ha1.ne', h1a_neg.ne]; ring
      rw [h1, h2, ← ENNReal.ofReal_div_of_pos ha1, EReal.coe_ennreal_ofReal,
        max_eq_left (div_nonneg (sub_nonneg.2 hh_ge) ha1.le), hr, EReal.coe_div,
        EReal.coe_sub, EReal.coe_one, ← ENNReal.coe_toReal h,
        EReal.coe_ennreal_toReal ENNReal.coe_ne_top]

/-- **Convex $f$-divergence generator for Tsallis divergence** of order $\alpha \in \mathbb{R}_+$:
$\Phi_\alpha(t) = \frac{t^\alpha - 1 - \alpha (t - 1)}{\alpha - 1}$. -/
def tsallisGenerator (α : ℝ≥0) (t : ℝ) : ℝ :=
  (t ^ (α : ℝ) - 1 - (α : ℝ) * (t - 1)) / ((α : ℝ) - 1)

/-- Definitional unfolding of `tsallisGenerator`. -/
theorem tsallisGenerator_def (α : ℝ≥0) (t : ℝ) :
    tsallisGenerator α t = (t ^ (α : ℝ) - 1 - (α : ℝ) * (t - 1)) / ((α : ℝ) - 1) := rfl

/-- Evaluation of `tsallisGenerator` at $t = 1$: $\Phi_\alpha(1) = 0$ for every $\alpha \ge 0$. -/
@[simp, grind =]
theorem tsallisGenerator_one_right (α : ℝ≥0) : tsallisGenerator α 1 = 0 := by
  simp [tsallisGenerator_def]

/-- Nonnegativity of `tsallisGenerator α t` on $(0, \infty)$ for $\alpha \ne 1$. -/
theorem tsallisGenerator_nonneg_of_pos {α : ℝ≥0} (hα : α ≠ 1) {t : ℝ} (ht : 0 < t) :
    0 ≤ tsallisGenerator α t := by
  let s : ℝ≥0 := ⟨t, ht.le⟩
  have h1a : (α : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (NNReal.coe_ne_one.2 hα)
  have h1a' : 1 - (α : ℝ) ≠ 0 := sub_ne_zero.2 (NNReal.coe_ne_one.2 hα).symm
  have heq : tsallisGenerator α t =
      (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (1 : ℝ≥0) -
        (s : ℝ) ^ (α : ℝ) * ((1 : ℝ≥0) : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
    rw [tsallisGenerator_def, show (s : ℝ) = t from rfl, NNReal.coe_one, Real.one_rpow,
      mul_one, mul_one]
    field_simp [h1a, h1a']; ring
  rw [heq]
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · exact tsallisReal_nonneg_of_lt_one hlt s 1
  · exact tsallisReal_nonneg_of_one_lt hgt zero_lt_one

/-- Convexity of `tsallisGenerator α` on $(0, \infty)$ for every $\alpha \ne 1$. -/
theorem convexOn_Ioi_tsallisGenerator {α : ℝ≥0} (hα : α ≠ 1) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (tsallisGenerator α) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · refine (convexOn_const (0 : ℝ) (convex_Ioi (0 : ℝ))).congr fun t _ ↦ ?_
    simp [tsallisGenerator_def]
  · have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hα0)
    have haff_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 1 + (α : ℝ) * (t - 1)) := by
      refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      linarith [congrArg ((1 - (α : ℝ)) * ·) hab]
    have haff_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 1 + (α : ℝ) * (t - 1)) := by
      refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      linarith [congrArg ((1 - (α : ℝ)) * ·) hab]
    rcases lt_or_gt_of_ne hα with hlt | hgt
    · have hr1 : (α : ℝ) < 1 := NNReal.coe_lt_coe.2 hlt
      have h1a : 0 < (1 - (α : ℝ))⁻¹ := inv_pos.2 (sub_pos.2 hr1)
      have hrpow_conc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (α : ℝ)) :=
        (Real.concaveOn_rpow hα_pos.le hr1.le).subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
      refine ((haff_conv.sub hrpow_conc).smul h1a.le).congr fun t _ ↦ ?_
      rw [tsallisGenerator_def]
      dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hne1 : (α : ℝ) - 1 ≠ 0 := (sub_lt_zero.2 hr1).ne
      have hne2 : 1 - (α : ℝ) ≠ 0 := (sub_pos.2 hr1).ne'
      field_simp [hne1, hne2]; ring
    · have hr1 : 1 < (α : ℝ) := NNReal.coe_lt_coe.2 hgt
      have ha1 : 0 < ((α : ℝ) - 1)⁻¹ := inv_pos.2 (sub_pos.2 hr1)
      have hrpow_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (α : ℝ)) :=
        (convexOn_rpow hr1.le).subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
      refine ((hrpow_conv.sub haff_conc).smul ha1.le).congr fun t _ ↦ ?_
      rw [tsallisGenerator_def]
      dsimp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hne : (α : ℝ) - 1 ≠ 0 := (sub_pos.2 hr1).ne'
      field_simp [hne]; ring

/-- **$f$-divergence representation of Tsallis divergence for strictly positive densities**:
when $\sigma$-finite measures $\lambda, \mu$ have strictly positive measurable densities
$f, g : S \to \mathbb{R}_+$ with respect to a $\sigma$-finite measure $\nu$ and $\alpha \ne 1$,
$T_\alpha(\lambda \Vert \mu) = \int_S g(x) \, \Phi_\alpha(f(x) / g(x)) \, d\nu$. -/
theorem tsallisDiv_eq_lintegral_tsallisGenerator_of_pos_densities {α : ℝ≥0} (hα : α ≠ 1)
    {la μ ν : Measure S} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    tsallisDiv α la μ =
      ∫⁻ x, ENNReal.ofReal ((g x : ℝ) * tsallisGenerator α ((f x : ℝ) / (g x : ℝ))) ∂ν := by
  rw [tsallisDiv_eq_lintegral_of_densities α hf hg hla hmu]
  refine lintegral_congr fun x ↦ ?_
  have hfx_pos : 0 < (f x : ℝ) := NNReal.coe_pos.2 (hf_pos x)
  have hgx_pos : 0 < (g x : ℝ) := NNReal.coe_pos.2 (hg_pos x)
  rcases eq_or_ne α 0 with rfl | hα0
  · simp [tsallisIntegrand_zero, (hf_pos x).ne', tsallisGenerator_def]
  · have h1a : 1 - (α : ℝ) ≠ 0 := sub_ne_zero.2 (NNReal.coe_ne_one.2 hα).symm
    have ha1 : (α : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (NNReal.coe_ne_one.2 hα)
    have hgen_eq : (g x : ℝ) * tsallisGenerator α ((f x : ℝ) / (g x : ℝ)) =
        (((α : ℝ) * (f x : ℝ) + (1 - (α : ℝ)) * (g x : ℝ) -
          (f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
      rw [tsallisGenerator_def, Real.div_rpow hfx_pos.le hgx_pos.le]
      have hpow : (g x : ℝ) * ((f x : ℝ) ^ (α : ℝ) / (g x : ℝ) ^ (α : ℝ)) =
          (f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ)) := by
        rw [Real.rpow_sub hgx_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hgx_pos _).ne']
      calc
        (g x : ℝ) * (((f x : ℝ) ^ (α : ℝ) / (g x : ℝ) ^ (α : ℝ) - 1 -
            (α : ℝ) * ((f x : ℝ) / (g x : ℝ) - 1)) / ((α : ℝ) - 1))
          = ((g x : ℝ) * ((f x : ℝ) ^ (α : ℝ) / (g x : ℝ) ^ (α : ℝ)) - (g x : ℝ) -
              (α : ℝ) * ((g x : ℝ) * ((f x : ℝ) / (g x : ℝ)) - (g x : ℝ))) /
                ((α : ℝ) - 1) := by ring
        _ = ((f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ)) - (g x : ℝ) -
              (α : ℝ) * ((f x : ℝ) - (g x : ℝ))) / ((α : ℝ) - 1) := by
            rw [hpow, mul_div_cancel₀ _ hgx_pos.ne']
        _ = (((α : ℝ) * (f x : ℝ) + (1 - (α : ℝ)) * (g x : ℝ) -
              (f x : ℝ) ^ (α : ℝ) * (g x : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
            field_simp [ha1, h1a]; ring
    rcases lt_or_gt_of_ne hα with hlt | hgt
    · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt, hgen_eq]
    · rw [tsallisIntegrand_of_one_lt hgt, ite_eq_right (hf_pos x).ne',
        ite_eq_right (hg_pos x).ne', hgen_eq]

end DefinitionAndRepresentation

/-! ### 2. Order monotonicity, interval continuity, skew-symmetry, and bounds -/

section MonotonicityContinuityAndBounds

variable {S : Type*} [MeasurableSpace S]

/-- **Order monotonicity of Tsallis divergence**: for any measures $\lambda, \mu$,
$\alpha \mapsto T_\alpha(\lambda \Vert \mu)$ is monotone on $\mathbb{R}_+$, proved via the
Poisson–Rényi representation and monotonicity of Rényi divergence. -/
theorem tsallisDiv_mono {la μ : Measure S} :
    Monotone (fun α : ℝ≥0 ↦ tsallisDiv α la μ) := by
  intro α β hαβ
  dsimp only
  rw [tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add α la μ,
    tsallisDiv_eq_lintegral_renyiDiv_poissonMeasure_add β la μ]
  exact lintegral_mono fun x ↦ renyiDiv_mono (ENNReal.coe_le_coe.2 hαβ)

private lemma continuousOn_tsallisIntegrand (s t : ℝ≥0) :
    ContinuousOn (fun a : ℝ≥0 ↦ tsallisIntegrand a s t)
      {a | tsallisIntegrand a s t < ∞} := by
  intro a ha
  rcases eq_or_ne s 0 with rfl | hs0
  · have hconst : (fun b : ℝ≥0 ↦ tsallisIntegrand b 0 t) = fun _ ↦ (t : ℝ≥0∞) := by
      ext b
      rcases eq_or_ne b 0 with rfl | hb0; · simp
      rcases eq_or_ne b 1 with rfl | hb1; · simp
      rcases lt_or_gt_of_ne hb1 with hlt | hgt
      · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hb0) hlt]
        have h1b : (1 : ℝ) - (b : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hlt)).ne'
        simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hb0), mul_div_cancel_left₀ _ h1b,
          ENNReal.ofReal_coe_nnreal]
      · simp [tsallisIntegrand_of_one_lt hgt]
    rw [hconst]
    exact continuousWithinAt_const
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs0)
  rcases eq_or_ne t 0 with rfl | ht0
  · have hlt1 : a < 1 := by
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · simp [tsallisIntegrand_one, hs0] at ha
      · simp [tsallisIntegrand_of_one_lt hgt, hs0] at ha
    have hformula : ∀ b : ℝ≥0, b < 1 →
        tsallisIntegrand b s 0 = ENNReal.ofReal (((b : ℝ) / (1 - (b : ℝ))) * (s : ℝ)) := by
      intro b hb
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [hs0]
      · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hb0) hb]
        have h1b : (0 : ℝ) < 1 - (b : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hb)
        rw [NNReal.coe_zero, Real.zero_rpow h1b.ne', mul_zero, mul_zero, add_zero, sub_zero]
        congr 1; ring
    have hnear : ∀ᶠ b in 𝓝[{a | tsallisIntegrand a s 0 < ∞}] a,
        tsallisIntegrand b s 0 = ENNReal.ofReal (((b : ℝ) / (1 - (b : ℝ))) * (s : ℝ)) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt1)] with b hb
      exact hformula b hb
    have hcont0 : ContinuousAt
        (fun b : ℝ≥0 ↦ ENNReal.ofReal (((b : ℝ) / (1 - (b : ℝ))) * (s : ℝ))) a := by
      have h1a : (1 : ℝ) - (a : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hlt1)).ne'
      refine ENNReal.continuous_ofReal.continuousAt.comp ?_
      fun_prop (disch := exact h1a)
    exact hcont0.continuousWithinAt.congr_of_eventuallyEq hnear (hformula a hlt1)
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
  let Φ : ℝ → ℝ := fun r ↦
    if r = 1 then (s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ)
    else (r * (s : ℝ) + (1 - r) * (t : ℝ) - (s : ℝ) ^ r * (t : ℝ) ^ (1 - r)) / (1 - r)
  have hΦ_eq : ∀ b : ℝ≥0, tsallisIntegrand b s t = ENNReal.ofReal (Φ b) := fun b ↦ by
    rcases eq_or_ne b 0 with rfl | hb0; · simp [Φ, hs0]
    rcases eq_or_ne b 1 with rfl | hb1; · simp [Φ, hs0, ht0]
    rcases lt_or_gt_of_ne hb1 with hlt | hgt
    · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hb0) hlt]; dsimp [Φ]
      rw [ite_eq_right (NNReal.coe_ne_one.2 hlt.ne)]
    · rw [tsallisIntegrand_of_one_lt hgt, ite_eq_right hs0, ite_eq_right ht0]; dsimp [Φ]
      rw [ite_eq_right (NNReal.coe_ne_one.2 hgt.ne')]
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro r
    rcases eq_or_ne r 1 with rfl | hr1
    · let g : ℝ → ℝ := fun u ↦ (s : ℝ) ^ u * (t : ℝ) ^ (1 - u)
      have hg_deriv : HasDerivAt g ((s : ℝ) * Real.log ((s : ℝ) / (t : ℝ))) 1 := by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * Real.log (s : ℝ)))
            ((s : ℝ) * Real.log (s : ℝ)) 1 := by
          simpa [Real.exp_log hs_pos, mul_comm] using
            ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log (s : ℝ))).exp
        have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp ((1 - u) * Real.log (t : ℝ)))
            (-Real.log (t : ℝ)) 1 := by
          simpa using (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
            (hasDerivAt_id (1 : ℝ))).mul_const (Real.log (t : ℝ))).exp
        have h1' : (fun u : ℝ ↦ (s : ℝ) ^ u) = fun u ↦ Real.exp (u * Real.log (s : ℝ)) := by
          ext u; rw [Real.rpow_def_of_pos hs_pos, mul_comm]
        have h2' : (fun u : ℝ ↦ (t : ℝ) ^ (1 - u)) =
            fun u ↦ Real.exp ((1 - u) * Real.log (t : ℝ)) := by
          ext u; rw [Real.rpow_def_of_pos ht_pos, mul_comm]
        have hprod := h1.mul h2
        rw [← h1', ← h2'] at hprod
        convert hprod using 1
        simp only [one_mul, sub_self, zero_mul, Real.exp_zero, mul_one, Real.exp_log hs_pos,
          Real.log_div hs_pos.ne' ht_pos.ne']
        ring
      have hslope : Tendsto (fun u : ℝ ↦ (g u - g 1) / (u - 1)) (𝓝[≠] 1)
          (𝓝 ((s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)))) :=
        hg_deriv.tendsto_slope.congr fun _ ↦ slope_def_field _ _ _
      have hlim : Tendsto Φ (𝓝[≠] 1) (𝓝 (Φ 1)) := by
        have hneg := ((tendsto_const_nhds (x := (s : ℝ) - (t : ℝ))).sub hslope).neg
        have heq_target : -((s : ℝ) - (t : ℝ) - (s : ℝ) * Real.log ((s : ℝ) / (t : ℝ))) = Φ 1 := by
          dsimp [Φ]; rw [ite_eq_left rfl]; ring
        rw [heq_target] at hneg
        refine hneg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : u ≠ 1 := hu
        have h1u : 1 - u ≠ 0 := sub_ne_zero.2 hu'.symm
        have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 hu'
        dsimp [Φ, g]; rw [ite_eq_right hu']
        simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
        field_simp [h1u, hu1]; ring
      exact continuousWithinAt_compl_self.1 hlim
    · refine ContinuousAt.congr (f := fun u : ℝ ↦
          (u * (s : ℝ) + (1 - u) * (t : ℝ) - (s : ℝ) ^ u * (t : ℝ) ^ (1 - u)) / (1 - u))
        ?_ (by filter_upwards [isOpen_ne.mem_nhds hr1] with u hu; simp [Φ, hu])
      have h1r : 1 - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr1)
      fun_prop (disch := exact h1r)
  have hcont_all : Continuous (fun b : ℝ≥0 ↦ tsallisIntegrand b s t) := by
    rw [funext hΦ_eq]
    exact ENNReal.continuous_ofReal.comp (hΦ_cont.comp NNReal.continuous_coe)
  exact hcont_all.continuousAt.continuousWithinAt

/-- **Interval continuity of Tsallis divergence**: for any measures $\lambda, \mu$,
$\alpha \mapsto T_\alpha(\lambda \Vert \mu)$ is continuous on the finiteness interval
$\{\alpha \in \mathbb{R}_+ \mid T_\alpha(\lambda \Vert \mu) < \infty\}$. -/
theorem continuousOn_tsallisDiv (la μ : Measure S) :
    ContinuousOn (fun α : ℝ≥0 ↦ tsallisDiv α la μ) {α : ℝ≥0 | tsallisDiv α la μ < ∞} := by
  let A : Set ℝ≥0 := {α : ℝ≥0 | tsallisDiv α la μ < ∞}
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u a hua ↦ ?_
  have hval_tendsto : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 (a : ℝ≥0)) :=
    (continuous_subtype_val.tendsto a).comp hua
  have hdom : ∃ β ∈ A, ∀ᶠ n in atTop, (u n : ℝ≥0) ≤ β ∧ (a : ℝ≥0) ≤ β := by
    by_cases hgt : ∃ γ ∈ A, (a : ℝ≥0) < γ
    · obtain ⟨β, hβA, haβ⟩ := hgt
      exact ⟨β, hβA, (hval_tendsto.eventually (Iio_mem_nhds haβ)).mono fun _ hn ↦ ⟨hn.le, haβ.le⟩⟩
    · push Not at hgt
      exact ⟨(a : ℝ≥0), a.2, Eventually.of_forall fun n ↦ ⟨hgt _ (u n).2, le_rfl⟩⟩
  obtain ⟨β, hβA, hle_β⟩ := hdom
  let f : S → ℝ≥0 := fun x ↦ (la.rnDeriv (la + μ) x).toNNReal
  let g : S → ℝ≥0 := fun x ↦ (μ.rnDeriv (la + μ) x).toNNReal
  have hf : Measurable f := (Measure.measurable_rnDeriv la (la + μ)).ennreal_toNNReal
  have hg : Measurable g := (Measure.measurable_rnDeriv μ (la + μ)).ennreal_toNNReal
  let ν : Measure S := la + μ
  let bound : S → ℝ≥0∞ := fun x ↦ tsallisIntegrand β (f x) (g x)
  have hbound_meas : Measurable bound := (measurable_tsallisIntegrand β).comp (hf.prodMk hg)
  have hbound_lt_top : ∫⁻ x, bound x ∂ν < ∞ := by
    have hmem : tsallisDiv β la μ < ∞ := hβA; rwa [tsallisDiv_def] at hmem
  have hae_fin : ∀ᵐ x ∂ν, bound x < ∞ := ae_lt_top hbound_meas hbound_lt_top.ne
  have hmono_pt : ∀ (c d : ℝ≥0) (x : S), c ≤ d →
      tsallisIntegrand c (f x) (g x) ≤ tsallisIntegrand d (f x) (g x) := fun c d x hcd ↦ by
    rw [← renyiDiv_poissonMeasure, ← renyiDiv_poissonMeasure]
    exact renyiDiv_mono (ENNReal.coe_le_coe.2 hcd)
  have hmeas_F : ∀ n : ℕ, Measurable (fun x ↦ tsallisIntegrand (u n : ℝ≥0) (f x) (g x)) :=
    fun n ↦ (measurable_tsallisIntegrand (u n : ℝ≥0)).comp (hf.prodMk hg)
  have hle_ev : ∀ᶠ n in atTop, ∀ᵐ x ∂ν,
      tsallisIntegrand (u n : ℝ≥0) (f x) (g x) ≤ bound x :=
    hle_β.mono fun n ⟨hnβ, _⟩ ↦ Eventually.of_forall fun x ↦ hmono_pt (u n : ℝ≥0) β x hnβ
  have hae_lim : ∀ᵐ x ∂ν,
      Tendsto (fun n ↦ tsallisIntegrand (u n : ℝ≥0) (f x) (g x)) atTop
        (𝓝 (tsallisIntegrand (a : ℝ≥0) (f x) (g x))) := by
    obtain ⟨_, hna⟩ := hle_β.exists
    filter_upwards [hae_fin] with x hx_fin
    have hx_a_fin : tsallisIntegrand (a : ℝ≥0) (f x) (g x) < ∞ :=
      (hmono_pt (a : ℝ≥0) β x hna.2).trans_lt hx_fin
    have hcont := (continuousOn_tsallisIntegrand (f x) (g x) (a : ℝ≥0) hx_a_fin).tendsto
    have hmem : ∀ᶠ n in atTop,
        (u n : ℝ≥0) ∈ {c : ℝ≥0 | tsallisIntegrand c (f x) (g x) < ∞} :=
      hle_β.mono fun n ⟨hnβ, _⟩ ↦ (hmono_pt (u n : ℝ≥0) β x hnβ).trans_lt hx_fin
    exact hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hval_tendsto hmem)
  exact (tendsto_lintegral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas_F) hle_ev hbound_lt_top.ne hae_lim).congr fun _ ↦ rfl

private lemma tsallisIntegrand_one_sub {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (s t : ℝ≥0) :
    ((1 - α : ℝ≥0) : ℝ≥0∞) * tsallisIntegrand α s t =
      (α : ℝ≥0∞) * tsallisIntegrand (1 - α) t s := by
  have h1α_pos : 0 < 1 - α := tsub_pos_iff_lt.2 hα1
  have h1α_lt : 1 - α < 1 := tsub_lt_self zero_lt_one hα0
  rw [tsallisIntegrand_of_lt_one hα0 hα1, tsallisIntegrand_of_lt_one h1α_pos h1α_lt,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  congr 1
  have hcoe1 : ((1 - α : ℝ≥0) : ℝ) = 1 - (α : ℝ) := by simp [hα1.le]
  have h1a_ne : (1 - (α : ℝ)) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hα1)).ne'
  have ha_ne : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα0).ne'
  rw [hcoe1, show (1 - (1 - (α : ℝ))) = (α : ℝ) by ring]
  field_simp [h1a_ne, ha_ne]; ring

/-- **Skew-symmetry of Tsallis divergence**: for all $\sigma$-finite measures $\lambda, \mu$ and
order $0 < \alpha < 1$,
$(1 - \alpha) T_\alpha(\mu \Vert \lambda) = \alpha T_{1 - \alpha}(\lambda \Vert \mu)$. -/
theorem mul_tsallisDiv_one_sub {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    ((1 - α : ℝ≥0) : ℝ≥0∞) * tsallisDiv α μ la =
      (α : ℝ≥0∞) * tsallisDiv (1 - α) la μ := by
  obtain ⟨f, g, hf, hg, hla_wd, hmu_wd⟩ := exists_measurable_withDensity_add_pair la μ
  rw [tsallisDiv_eq_lintegral_of_densities α hg hf hmu_wd hla_wd,
    tsallisDiv_eq_lintegral_of_densities (1 - α) hf hg hla_wd hmu_wd,
    ← lintegral_const_mul ((1 - α : ℝ≥0) : ℝ≥0∞)
      (f := fun x ↦ tsallisIntegrand α (g x) (f x))
      ((measurable_tsallisIntegrand α).comp (hg.prodMk hf)),
    ← lintegral_const_mul (α : ℝ≥0∞)
      (f := fun x ↦ tsallisIntegrand (1 - α) (f x) (g x))
      ((measurable_tsallisIntegrand (1 - α)).comp (hf.prodMk hg))]
  exact lintegral_congr fun _ ↦ tsallisIntegrand_one_sub hα0 hα1 _ _

/-- **Real-cast skew-symmetry variant**:
`(1 - (α : ℝ≥0∞)) * tsallisDiv α μ la = (α : ℝ≥0∞) * tsallisDiv (1 - α) la μ` for `0 < α < 1`. -/
theorem one_sub_mul_tsallisDiv_comm {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    (1 - (α : ℝ≥0∞)) * tsallisDiv α μ la =
      (α : ℝ≥0∞) * tsallisDiv (1 - α) la μ := by
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
  exact mul_tsallisDiv_one_sub hα0 hα1 la μ

/-- **Subcritical equivalence bounds**: for $\sigma$-finite measures $\lambda, \mu$ and
$0 < \alpha \le \beta < 1$,
$\frac{\alpha}{\beta}\frac{1 - \beta}{1 - \alpha} T_\beta(\lambda \Vert \mu) \le
T_\alpha(\lambda \Vert \mu) \le T_\beta(\lambda \Vert \mu)$. -/
theorem tsallisDiv_bounds {α β : ℝ≥0} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1)
    (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    ((α : ℝ≥0∞) / (β : ℝ≥0∞)) * ((1 - (β : ℝ≥0∞)) / (1 - (α : ℝ≥0∞))) *
        tsallisDiv β la μ ≤ tsallisDiv α la μ ∧
      tsallisDiv α la μ ≤ tsallisDiv β la μ := by
  refine ⟨?_, tsallisDiv_mono hαβ⟩
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hα1 : α < 1 := hαβ.trans_lt hβ1
  have h1α_pos : (0 : ℝ≥0∞) < 1 - (α : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]; exact ENNReal.coe_pos.2 (tsub_pos_iff_lt.2 hα1)
  have h1α_ne_top : (1 - (α : ℝ≥0∞)) ≠ ∞ := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]; exact ENNReal.coe_ne_top
  have hβ_ne0 : (β : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hβ0.ne'
  have hmul := mul_le_mul_of_nonneg_left (tsallisDiv_mono (tsub_le_tsub_left hαβ 1) (la := μ)
    (μ := la)) (zero_le : 0 ≤ (α : ℝ≥0∞) / (1 - (α : ℝ≥0∞)))
  have hlhs : ((α : ℝ≥0∞) / (1 - (α : ℝ≥0∞))) * tsallisDiv (1 - β) μ la =
      ((α : ℝ≥0∞) / (β : ℝ≥0∞)) * ((1 - (β : ℝ≥0∞)) / (1 - (α : ℝ≥0∞))) *
        tsallisDiv β la μ := by
    calc
      ((α : ℝ≥0∞) / (1 - (α : ℝ≥0∞))) * tsallisDiv (1 - β) μ la
        = ((α : ℝ≥0∞) / (1 - (α : ℝ≥0∞))) *
            (((β : ℝ≥0∞)⁻¹ * (β : ℝ≥0∞)) * tsallisDiv (1 - β) μ la) := by
          rw [ENNReal.inv_mul_cancel hβ_ne0 ENNReal.coe_ne_top, one_mul]
      _ = ((α : ℝ≥0∞) / (1 - (α : ℝ≥0∞))) *
            ((β : ℝ≥0∞)⁻¹ * ((1 - (β : ℝ≥0∞)) * tsallisDiv β la μ)) := by
          rw [mul_assoc ((β : ℝ≥0∞)⁻¹), one_sub_mul_tsallisDiv_comm hβ0 hβ1 μ la]
      _ = ((α : ℝ≥0∞) / (β : ℝ≥0∞)) * ((1 - (β : ℝ≥0∞)) / (1 - (α : ℝ≥0∞))) *
            tsallisDiv β la μ := by simp only [div_eq_mul_inv]; ring
  have hrhs : ((α : ℝ≥0∞) / (1 - (α : ℝ≥0∞))) * tsallisDiv (1 - α) μ la =
      tsallisDiv α la μ := by
    calc
      ((α : ℝ≥0∞) / (1 - (α : ℝ≥0∞))) * tsallisDiv (1 - α) μ la
        = (1 - (α : ℝ≥0∞))⁻¹ * ((1 - (α : ℝ≥0∞)) * tsallisDiv α la μ) := by
          rw [div_eq_mul_inv, mul_comm (α : ℝ≥0∞), mul_assoc,
            one_sub_mul_tsallisDiv_comm hα0 hα1 μ la]
      _ = tsallisDiv α la μ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h1α_pos.ne' h1α_ne_top, one_mul]
  rwa [hlhs, hrhs] at hmul

end MonotonicityContinuityAndBounds

/-! ### 3. Absolute continuity and mutual singularity characterizations -/

section AbsoluteContinuityAndSingularity

variable {S : Type*} [MeasurableSpace S]

/-- **Absolute continuity characterization**: for $\sigma$-finite measures $\lambda, \mu$,
$\lambda \ll \mu$ if and only if $T_0(\mu \Vert \lambda) = 0$. -/
theorem absolutelyContinuous_iff_tsallisDiv_zero {la μ : Measure S}
    [SigmaFinite la] [SigmaFinite μ] :
    la ≪ μ ↔ tsallisDiv 0 μ la = 0 := by
  obtain ⟨f, g, hf, hg, hla_wd, hmu_wd⟩ := exists_measurable_withDensity_add_pair la μ
  rw [tsallisDiv_zero_eq_measure hg hf hmu_wd hla_wd]
  have hac_iff : la ≪ μ ↔ (la + μ).withDensity (fun x ↦ (f x : ℝ≥0∞)) ≪
      (la + μ).withDensity (fun x ↦ (g x : ℝ≥0∞)) := by rw [← hla_wd, ← hmu_wd]
  rw [hac_iff, withDensity_coe_absolutelyContinuous_iff_ref_null hf hg]
  conv_rhs => rw [hla_wd, withDensity_measure_eq_zero_iff hf.coe_nnreal_ennreal
    (measurableSet_eq_fun hg measurable_const)]
  simp only [ENNReal.coe_pos]; rfl

/-- **Mutual singularity characterization**: for finite measures $\lambda, \mu$,
$\lambda \perp \mu$ if and only if $T_0(\lambda \Vert \mu) = \mu(S)$. -/
theorem mutuallySingular_iff_tsallisDiv_zero {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    la ⟂ₘ μ ↔ tsallisDiv 0 la μ = μ Set.univ := by
  obtain ⟨f, g, hf, hg, hla_wd, hmu_wd⟩ := exists_measurable_withDensity_add_pair la μ
  rw [tsallisDiv_zero_eq_measure hf hg hla_wd hmu_wd]
  have hZ : MeasurableSet {x : S | f x = 0} := measurableSet_eq_fun hf measurable_const
  have hadd : μ {x : S | f x = 0} + μ {x : S | 0 < f x} = μ Set.univ := by
    have hcompl : ({x : S | f x = 0})ᶜ = {x : S | 0 < f x} := by ext x; simp [pos_iff_ne_zero]
    rw [← hcompl]; exact measure_add_measure_compl hZ
  have hpos_iff : μ {x : S | f x = 0} = μ Set.univ ↔ μ {x : S | 0 < f x} = 0 := by
    refine ⟨fun h ↦ (ENNReal.add_right_inj (measure_ne_top μ _)).1
      (by rw [add_zero, hadd, h]), fun h ↦ by rw [h, add_zero] at hadd; exact hadd⟩
  rw [hpos_iff]
  have hsing_iff : la ⟂ₘ μ ↔ (la + μ).withDensity (fun x ↦ (f x : ℝ≥0∞)) ⟂ₘ
      (la + μ).withDensity (fun x ↦ (g x : ℝ≥0∞)) := by rw [← hla_wd, ← hmu_wd]
  rw [hsing_iff, withDensity_coe_mutuallySingular_iff_ref_null hf hg]
  conv_rhs => rw [hmu_wd, withDensity_measure_eq_zero_iff hg.coe_nnreal_ennreal
    (measurableSet_lt measurable_const hf)]
  simp only [ENNReal.coe_pos]
  have hset : {x : S | 0 < g x} ∩ {x : S | 0 < f x} = {x : S | 0 < f x ∧ 0 < g x} := by
    ext x; exact and_comm
  rw [hset]

/-- **Symmetric mutual singularity characterization**: for finite measures $\lambda, \mu$,
$\lambda \perp \mu$ if and only if $T_0(\mu \Vert \lambda) = \lambda(S)$. -/
theorem mutuallySingular_iff_tsallisDiv_zero_symm {la μ : Measure S}
    [IsFiniteMeasure la] [IsFiniteMeasure μ] :
    la ⟂ₘ μ ↔ tsallisDiv 0 μ la = la Set.univ :=
  Measure.MutuallySingular.comm.trans mutuallySingular_iff_tsallisDiv_zero

end AbsoluteContinuityAndSingularity

/-! ### 4. Hellinger distances of sigma-finite measures and triangle inequality -/

section HellingerDistance

variable {S : Type*} [MeasurableSpace S]

/-- **Tsallis–Hellinger bridge**: for $\sigma$-finite measures $\lambda, \mu$,
$T_{1/2}(\lambda \Vert \mu) = 2 H^2(\lambda, \mu)$. -/
theorem tsallisDiv_half_eq_two_mul_ehellingerSq (la μ : Measure S)
    [SigmaFinite la] [SigmaFinite μ] :
    tsallisDiv (1 / 2) la μ = 2 * ehellingerSq la μ := by
  rw [tsallisDiv_def, ehellingerSq_def, ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top la (la + μ), Measure.rnDeriv_ne_top μ (la + μ)] with
    x hla_top hmu_top
  rw [tsallisIntegrand_half, ← ENNReal.coe_toReal (la.rnDeriv (la + μ) x).toNNReal,
    ENNReal.coe_toNNReal hla_top, ← ENNReal.coe_toReal (μ.rnDeriv (la + μ) x).toNNReal,
    ENNReal.coe_toNNReal hmu_top]

/-- **Order-$1/2$ symmetry of Tsallis divergence**: for $\sigma$-finite measures $\lambda, \mu$,
$T_{1/2}(\lambda \Vert \mu) = T_{1/2}(\mu \Vert \lambda)$. -/
theorem tsallisDiv_half_comm (la μ : Measure S) [SigmaFinite la] [SigmaFinite μ] :
    tsallisDiv (1 / 2) la μ = tsallisDiv (1 / 2) μ la := by
  rw [tsallisDiv_half_eq_two_mul_ehellingerSq, tsallisDiv_half_eq_two_mul_ehellingerSq,
    ehellingerSq_comm]

/-- **Hellinger–Rényi identity**: for probability measures $\lambda, \mu$,
$H^2(\lambda, \mu) = 1 - \exp(-\frac{1}{2} D_{1/2}(\lambda \Vert \mu))$. -/
theorem ehellingerSq_eq_one_sub_exp_half_renyiDiv (la μ : Measure S)
    [IsProbabilityMeasure la] [IsProbabilityMeasure μ] :
    ehellingerSq la μ =
      1 - EReal.exp (-(((1 / 2) * renyiDiv (1 / 2) la μ : ℝ≥0∞) : EReal)) := by
  have hexp := exp_mul_renyiDiv (μ := la) (ν := μ) (α := 1 / 2) (by simp) (by norm_num) (by simp)
  have hcast : (((1 / 2 : ℝ≥0∞).toReal - 1 : ℝ) : EReal) * (renyiDiv (1 / 2) la μ : EReal) =
      -(((1 / 2) * renyiDiv (1 / 2) la μ : ℝ≥0∞) : EReal) := by
    have htr : ((1 / 2 : ℝ≥0∞).toReal - 1 : ℝ) = -((1 / 2 : ℝ≥0∞).toReal) := by norm_num
    rw [htr, EReal.coe_neg, neg_mul, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_toReal (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞)]
  have h12 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hcast, h12, ← ehellingerAffinity_def] at hexp
  rw [hexp, ← ehellingerSq_add_ehellingerAffinity (μ := la) (ν := μ),
    ENNReal.add_sub_cancel_right]
  exact ((le_add_self.trans_eq (ehellingerSq_add_ehellingerAffinity (μ := la) (ν := μ))).trans_lt
    ENNReal.one_lt_top).ne

/-- **Reference-measure and density invariance for squared Hellinger distance**: for
$\sigma$-finite measures $\lambda, \mu, \nu$ with measurable densities $f, g : S \to \mathbb{R}_+$
relative to $\nu$,
$H^2(\lambda, \mu) = \frac{1}{2} \int_S (\sqrt{f(x)} - \sqrt{g(x)})^2 \, d\nu$. -/
theorem ehellingerSq_eq_lintegral_of_densities {la μ ν : Measure S}
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν] {f g : S → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun x ↦ (f x : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun x ↦ (g x : ℝ≥0∞))) :
    ehellingerSq la μ =
      2⁻¹ * ∫⁻ x, ENNReal.ofReal ((Real.sqrt (f x : ℝ) - Real.sqrt (g x : ℝ)) ^ 2) ∂ν := by
  have hmul : 2 * ehellingerSq la μ =
      2 * (2⁻¹ * ∫⁻ x, ENNReal.ofReal ((Real.sqrt (f x : ℝ) - Real.sqrt (g x : ℝ)) ^ 2) ∂ν) := by
    rw [← tsallisDiv_half_eq_two_mul_ehellingerSq,
      tsallisDiv_eq_lintegral_of_densities (1 / 2) hf hg hla hmu,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    simp_rw [tsallisIntegrand_half]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hmul

/-- **Absolutely continuous specialization for squared Hellinger distance**: for a $\sigma$-finite
measure $\mu$ and measurable density $\varphi : S \to \mathbb{R}_+$ with
$\lambda = \mu.\mathrm{withDensity}(\varphi)$,
$H^2(\lambda, \mu) = \frac{1}{2} \int_S (\sqrt{\varphi(x)} - 1)^2 \, d\mu$. -/
theorem ehellingerSq_eq_lintegral_of_ac {la μ : Measure S} [SigmaFinite μ] {φ : S → ℝ≥0}
    (hφ : Measurable φ) (hla : la = μ.withDensity (fun x ↦ (φ x : ℝ≥0∞))) :
    ehellingerSq la μ =
      2⁻¹ * ∫⁻ x, ENNReal.ofReal ((Real.sqrt (φ x : ℝ) - 1) ^ 2) ∂μ := by
  have hla_sf : SigmaFinite la := hla ▸ inferInstance
  have hmu : μ = μ.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp
  simpa using ehellingerSq_eq_lintegral_of_densities hφ measurable_const hla hmu

/-- **Extended Hellinger distance** $H(\lambda, \mu) = H^2(\lambda, \mu)^{1/2} \in [0, \infty]$
for measures $\lambda, \mu$ on $S$, avoiding `.toReal` truncation at $\infty$. -/
noncomputable def ehellingerDist (la μ : Measure S) : ℝ≥0∞ := (ehellingerSq la μ) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `ehellingerDist`. -/
theorem ehellingerDist_def (la μ : Measure S) :
    ehellingerDist la μ = (ehellingerSq la μ) ^ (1 / 2 : ℝ) := rfl

/-- Self-vanishing of `ehellingerDist`: $H(\lambda, \lambda) = 0$. -/
@[simp, grind =]
theorem ehellingerDist_self (la : Measure S) : ehellingerDist la la = 0 := by
  simp [ehellingerDist_def]

/-- Symmetry of `ehellingerDist`: $H(\lambda, \mu) = H(\mu, \lambda)$. -/
theorem ehellingerDist_comm (la μ : Measure S) : ehellingerDist la μ = ehellingerDist μ la := by
  rw [ehellingerDist_def, ehellingerDist_def, ehellingerSq_comm]

/-- Positive definiteness of `ehellingerDist` for $\sigma$-finite measures:
$H(\lambda, \mu) = 0$ if and only if $\lambda = \mu$. -/
theorem ehellingerDist_eq_zero_iff {la μ : Measure S} [SigmaFinite la] [SigmaFinite μ] :
    ehellingerDist la μ = 0 ↔ la = μ := by
  rw [ehellingerDist_def, ENNReal.rpow_eq_zero_iff]
  simp [ehellingerSq_eq_zero_iff]

/-- **Triangle inequality for the extended Hellinger distance**:
$H(\lambda, \xi) \le H(\lambda, \mu) + H(\mu, \xi)$ for all $\sigma$-finite measures $\lambda,
\mu, \xi$, proved via $L^2(\lambda + \mu + \xi)$ Minkowski inequality. -/
theorem ehellingerDist_triangle (la μ ξ : Measure S)
    [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ξ] :
    ehellingerDist la ξ ≤ ehellingerDist la μ + ehellingerDist μ ξ := by
  let ν : Measure S := la + μ + ξ
  have hwd_ν : ∀ (a : Measure S) [SigmaFinite a], a ≪ ν →
      a = ν.withDensity (fun x ↦ ((a.rnDeriv ν x).toNNReal : ℝ≥0∞)) := fun a _ ha ↦ by
    refine (Measure.withDensity_rnDeriv_eq a ν ha).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_ne_top a ν] with x hx; exact (ENNReal.coe_toNNReal hx).symm
  have hla_wd := hwd_ν la ((Measure.AbsolutelyContinuous.rfl.add_right μ).trans
    (Measure.AbsolutelyContinuous.rfl.add_right ξ))
  have hμ_wd := hwd_ν μ ((Measure.AbsolutelyContinuous.rfl.add_right' la).trans
    (Measure.AbsolutelyContinuous.rfl.add_right ξ))
  have hξ_wd := hwd_ν ξ (Measure.AbsolutelyContinuous.rfl.add_right' (la + μ))
  let f : S → ℝ≥0 := fun x ↦ (la.rnDeriv ν x).toNNReal
  let g : S → ℝ≥0 := fun x ↦ (μ.rnDeriv ν x).toNNReal
  let h : S → ℝ≥0 := fun x ↦ (ξ.rnDeriv ν x).toNNReal
  have hf : Measurable f := (Measure.measurable_rnDeriv la ν).ennreal_toNNReal
  have hg : Measurable g := (Measure.measurable_rnDeriv μ ν).ennreal_toNNReal
  have hh : Measurable h := (Measure.measurable_rnDeriv ξ ν).ennreal_toNNReal
  let u : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |Real.sqrt (f x : ℝ) - Real.sqrt (g x : ℝ)|
  let v : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |Real.sqrt (g x : ℝ) - Real.sqrt (h x : ℝ)|
  let w : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |Real.sqrt (f x : ℝ) - Real.sqrt (h x : ℝ)|
  have hu_meas : AEMeasurable u ν := (by fun_prop : Measurable u).aemeasurable
  have hv_meas : AEMeasurable v ν := (by fun_prop : Measurable v).aemeasurable
  have hdist_repr : ∀ (a b : Measure S) [SigmaFinite a] [SigmaFinite b]
      {p q : S → ℝ≥0} (hp : Measurable p) (hq : Measurable q)
      (ha : a = ν.withDensity (fun x ↦ (p x : ℝ≥0∞)))
      (hb : b = ν.withDensity (fun x ↦ (q x : ℝ≥0∞))),
      ehellingerDist a b = (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (∫⁻ x, (ENNReal.ofReal |Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)|) ^ (2 : ℝ) ∂ν) ^
          (1 / 2 : ℝ) := fun a b _ _ p q hp hq ha hb ↦ by
    rw [ehellingerDist_def, ehellingerSq_eq_lintegral_of_densities hp hq ha hb,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 2; refine lintegral_congr fun x ↦ ?_
    rw [← sq_abs (Real.sqrt (p x : ℝ) - Real.sqrt (q x : ℝ)), ← Real.rpow_two,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  have hw_le : ∀ x, w x ≤ u x + v x := fun x ↦ by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  have hmink : (∫⁻ x, w x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, u x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) + (∫⁻ x, v x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
    (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hw_le x) zero_le_two)
      (by positivity)).trans (ENNReal.lintegral_Lp_add_le hu_meas hv_meas one_le_two)
  rw [hdist_repr la ξ hf hh hla_wd hξ_wd, hdist_repr la μ hf hg hla_wd hμ_wd,
    hdist_repr μ ξ hg hh hμ_wd hξ_wd, ← mul_add]
  exact mul_le_mul_of_nonneg_left hmink zero_le

end HellingerDistance

/-! ### 5. Intended-domain infinite-measure benchmark on ℝ -/

section Benchmark

/-- **Domain-authentic infinite-measure witness on $\mathbb{R}$**:
taking $\lambda = \mathrm{Leb}$ and $\mu = (1 + e^{-x^2}) \, \mathrm{Leb}$ yields two
$\sigma$-finite infinite measures with $\lambda \ll \mu$, finite squared Hellinger distance
$H^2(\lambda, \mu) < \infty$, strictly positive Tsallis divergence $0 < T_\alpha(\lambda \Vert \mu)$
for all $\alpha > 0$, vanishing order-zero divergence $T_0(\lambda \Vert \mu) = 0$, and finite
unit-order divergence $T_1(\lambda \Vert \mu) < \infty$. -/
theorem exists_tsallisDiv_volume_real :
    ∃ (la μ : Measure ℝ),
      SigmaFinite la ∧ SigmaFinite μ ∧ la Set.univ = ∞ ∧ μ Set.univ = ∞ ∧ la ≪ μ ∧
      ehellingerSq la μ < ∞ ∧ tsallisDiv 0 la μ = 0 ∧ tsallisDiv 1 la μ < ∞ ∧
      ∀ {α : ℝ≥0}, 0 < α → 0 < tsallisDiv α la μ := by
  let φ : ℝ → ℝ≥0 := fun x ↦ ⟨1 + Real.exp (-(x ^ 2)), by positivity⟩
  have hφ_meas : Measurable φ :=
    (continuous_const.add (Real.continuous_exp.comp (continuous_pow 2).neg)).measurable.subtype_mk
  let la : Measure ℝ := volume
  let μ : Measure ℝ := volume.withDensity (fun x ↦ (φ x : ℝ≥0∞))
  have hla_top : la Set.univ = ∞ := by simp [la]
  have hμ_ge : la ≤ μ := Measure.le_iff.2 fun A hA ↦ by
    rw [← setLIntegral_one A, withDensity_apply' _ A]
    exact setLIntegral_mono' hA fun x _ ↦ by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hμ_top : μ Set.univ = ∞ := top_le_iff.1 (hla_top ▸ hμ_ge Set.univ)
  have hla_ac : la ≪ μ := Measure.AbsolutelyContinuous.mk fun A _ hA ↦
    nonpos_iff_eq_zero.1 ((hμ_ge A).trans_eq hA)
  have hgauss_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la < ∞ := by
    have heq : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(x ^ 2)))) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-1 * x ^ 2)) := by ext x; ring_nf
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq zero_lt_one)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hla_wd : la = la.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) := by simp [la]
  have hhell_lt_top : ehellingerSq la μ < ∞ := by
    rw [ehellingerSq_eq_lintegral_of_densities measurable_const hφ_meas hla_wd rfl]
    refine ENNReal.mul_lt_top (by simp)
      (lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_) hgauss_lt_top)
    have hexp_nn : 0 ≤ Real.exp (-(x ^ 2)) := (Real.exp_pos _).le
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + Real.exp (-(x ^ 2))) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    change (Real.sqrt ((1 : ℝ≥0) : ℝ) - Real.sqrt (1 + Real.exp (-(x ^ 2)))) ^ 2 ≤
      Real.exp (-(x ^ 2))
    rw [NNReal.coe_one, Real.sqrt_one, show (1 - Real.sqrt (1 + Real.exp (-(x ^ 2)))) ^ 2 =
        (Real.sqrt (1 + Real.exp (-(x ^ 2))) - 1) *
          (Real.sqrt (1 + Real.exp (-(x ^ 2))) - 1) by ring]
    refine (mul_le_mul_of_nonneg_left (b := Real.sqrt (1 + Real.exp (-(x ^ 2))) - 1)
      (c := Real.sqrt (1 + Real.exp (-(x ^ 2))) + 1) (by linarith)
      (sub_nonneg.2 hsqrt_ge)).trans_eq ?_
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.exp (-(x ^ 2)))]
  have hts0 : tsallisDiv 0 la μ = 0 := by
    rw [tsallisDiv_zero_eq_measure measurable_const hφ_meas hla_wd rfl]; simp
  have hts1_lt_top : tsallisDiv 1 la μ < ∞ := by
    rw [tsallisDiv_one_of_densities measurable_const hφ_meas hla_wd rfl]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hgauss_lt_top
    have hφ_pos : 0 < (φ x : ℝ) := by change 0 < 1 + Real.exp (-(x ^ 2)); positivity
    rw [ite_eq_right (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      ite_eq_right (NNReal.coe_ne_zero.1 hφ_pos.ne')]
    refine ENNReal.ofReal_le_ofReal ?_
    change (1 : ℝ) * Real.log ((1 : ℝ) / (1 + Real.exp (-(x ^ 2)))) +
        (1 + Real.exp (-(x ^ 2))) - (1 : ℝ) ≤ Real.exp (-(x ^ 2))
    rw [one_mul, one_div, Real.log_inv]
    linarith [Real.log_nonneg (by linarith [(Real.exp_pos (-(x ^ 2))).le] :
      1 ≤ 1 + Real.exp (-(x ^ 2)))]
  have hhell_pos : 0 < ehellingerSq la μ := by
    rw [pos_iff_ne_zero]; intro h0
    have hB : μ (Icc (0 : ℝ) 1) = la (Icc (0 : ℝ) 1) := by rw [ehellingerSq_eq_zero_iff.1 h0]
    have hdiff : 0 < ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la := by
      have hvol : 0 < la (Icc (0 : ℝ) 1) := by simp [la]
      refine (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos (-1))).ne' hvol.ne').trans_le ?_
      rw [← setLIntegral_const (Icc (0 : ℝ) 1) (ENNReal.ofReal (Real.exp (-1)))]
      exact setLIntegral_mono' measurableSet_Icc fun x hx ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hx.1, hx.2]))
    have hμB : μ (Icc (0 : ℝ) 1) = la (Icc (0 : ℝ) 1) +
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-(x ^ 2))) ∂la := by
      rw [withDensity_apply' _ (Icc (0 : ℝ) 1), ← setLIntegral_one (Icc (0 : ℝ) 1),
        ← lintegral_add_left measurable_const]
      exact setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]; rfl
    rw [hμB] at hB
    exact hdiff.ne' ((ENNReal.add_right_inj (by simp [la] : la (Icc (0 : ℝ) 1) ≠ ∞)).1
      (by rw [add_zero, hB]))
  have hhalf_pos : 0 < tsallisDiv (1 / 2) la μ := by
    rw [tsallisDiv_half_eq_two_mul_ehellingerSq]; exact ENNReal.mul_pos two_ne_zero hhell_pos.ne'
  have hpos_all : ∀ {α : ℝ≥0}, 0 < α → 0 < tsallisDiv α la μ := fun {α} hα ↦ by
    rcases le_or_gt (1 / 2 : ℝ≥0) α with hge | hlt
    · exact hhalf_pos.trans_le (tsallisDiv_mono hge)
    · obtain ⟨hlow, _⟩ := tsallisDiv_bounds hα hlt.le (by norm_num : (1 / 2 : ℝ≥0) < 1) la μ
      have h1a_ne_top : (1 - (α : ℝ≥0∞)) ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
      have h1h_ne0 : (1 - ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ≠ 0 := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
        exact ENNReal.coe_ne_zero.2 (tsub_pos_iff_lt.2 (by norm_num : (1 / 2 : ℝ≥0) < 1)).ne'
      have hcoef_pos :
          0 < ((α : ℝ≥0∞) / ((1 / 2 : ℝ≥0) : ℝ≥0∞)) *
            ((1 - ((1 / 2 : ℝ≥0) : ℝ≥0∞)) / (1 - (α : ℝ≥0∞))) :=
        ENNReal.mul_pos (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hα.ne') ENNReal.coe_ne_top).ne'
          (ENNReal.div_pos h1h_ne0 h1a_ne_top).ne'
      exact (ENNReal.mul_pos hcoef_pos.ne' hhalf_pos.ne').trans_le hlow
  exact ⟨la, μ, inferInstance, inferInstance, hla_top, hμ_top, hla_ac, hhell_lt_top, hts0,
    hts1_lt_top, fun hα ↦ hpos_all hα⟩

end Benchmark

end Papers.arxiv_2404_00294

end
