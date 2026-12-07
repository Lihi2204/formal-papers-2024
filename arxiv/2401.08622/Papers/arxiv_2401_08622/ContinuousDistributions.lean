module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Continuous Random Variables, Classical Continuous Distributions, and PIT

Formalizes `dist.tex` (lines 1275–1665; figures `CRV-01.png`, `CHARPDF-01.png`, `UNPDF-01.png`,
`EPDF-01.png`, `NPDF-01.png`, `LPDF-01.png`, `CAPDF-01.png`, `GPDF-01.png`, `RPDF-01.png`, and
`LPDF-02.png`) under standard Lean axioms:

* **Continuous RVs & PDFs**: atomlessness, interval probability equality, normalization, and
  `f_X(x) = lim_{δ → 0⁺} P(x ≤ X ≤ x + δ) / δ`.
* **Classical continuous laws**: Uniform, equal-interval PDF characterization, Alvin's driving PDF,
  Exponential (lightbulb bounds), Normal (`normal_distribution_properties` packaging Mathlib's
  `gaussianPDFReal_def`, `gaussianPDFReal_pos`, `integral_gaussianPDFReal_eq_one`,
  `integral_id_gaussianReal`, `variance_id_gaussianReal`), Laplace, Cauchy, Gamma, Chi-squared
  (`chiSquared_sharp_from_gamma` packaging `TauCeti`'s `chiSquaredPDFReal_eq_gammaPDFReal`,
  `chiSquaredMeasure_eq_gammaMeasure`, `iIndepFun.hasLaw_sum_sq_gaussian`), Erlang, and Rayleigh
  (`chiMeasure 2 σ` / `weibullMeasure 2 (√2 * σ)`).
* **Jacobian & PIT**: multi-branch PDF, continuous-CDF atomlessness
  (`nullSingletonClass_of_continuous_cdf` wrapping `TauCeti`'s `continuousAt_cdf_iff`), PIT
  Theorems 1–2 (`cdf_map_eq_volume_restrict`, `map_quantile_volume_Ioo`), and Laplace quantile.
* **Formalization notes**: extraneous `π` in Laplace PDF, Gamma shift `Γ(α + a) = α Γ(α)`,
  Chi-squared `2^n` vs `2^(n/2)`, and Laplace inverse CDF `ln(1 - 2u)`.
-/

public section

namespace Papers.arxiv_2401_08622

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Continuous Random Variables and Probability Density Functions -/

section ContinuousRV

private lemma nullSingletonClass_of_absCont {ν : Measure ℝ} (hν : ν ≪ volume) :
    NullSingletonClass ν :=
  ⟨fun x ↦ hν (Real.volume_singleton (a := x))⟩

private lemma map_measureReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | X ω ∈ B} = (P.map X).real B := by
  rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hX hB]; rfl

private lemma measureReal_Ioo_Ioc_eq_Icc {ν : Measure ℝ}
    [NullSingletonClass ν] (a b : ℝ) :
    ν.real (Ioo a b) = ν.real (Icc a b) ∧ ν.real (Ioc a b) = ν.real (Icc a b) := by
  simp only [measureReal_def, measure_congr (Ioo_ae_eq_Icc (μ := ν)),
    measure_congr (Ioc_ae_eq_Icc (μ := ν)), and_self]

private lemma tendsto_Ioc_div_nhdsGT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (hX : AEMeasurable X P)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hmap : P.map X = volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {x : ℝ} (hfc : ContinuousAt f x) :
    Tendsto (fun δ ↦ P.real {ω | x < X ω ∧ X ω ≤ x + δ} / δ) (𝓝[>] 0) (𝓝 (f x)) := by
  refine (hasDerivAt_cdf_of_eq_withDensity hmap hf_meas hf_nn hfc).tendsto_slope_zero_right.congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hev : P.real {ω | x < X ω ∧ X ω ≤ x + δ} = (P.map X).real (Ioc x (x + δ)) :=
    map_measureReal_eq hX measurableSet_Ioc
  rw [hev, Measure.measureReal_Ioc_eq_cdf_sub (P.map X) (by linarith), smul_eq_mul, inv_mul_eq_div]

/-- Continuous RV with `HasPDF X P volume`: zero singleton measure, equal open/half-open/closed
interval probabilities, and event probabilities as Lebesgue integrals of
`(pdf X P volume ·).toReal`. -/
theorem continuousRV_hasPDF_singleton_and_intervals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → ℝ) [HasPDF X P volume] :
    NullSingletonClass (P.map X) ∧ (∀ a : ℝ, P.real {ω | X ω = a} = 0) ∧
      (∀ a b : ℝ, P.real {ω | X ω ∈ Ioo a b} = P.real {ω | X ω ∈ Icc a b} ∧
        P.real {ω | X ω ∈ Ioc a b} = P.real {ω | X ω ∈ Icc a b}) ∧
      (∀ B : Set ℝ, MeasurableSet B →
        P.real (X ⁻¹' B) = ∫ x in B, (pdf X P volume x).toReal) := by
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hns : NullSingletonClass (P.map X) :=
    nullSingletonClass_of_absCont (HasPDF.absolutelyContinuous : P.map X ≪ volume)
  refine ⟨hns, fun a ↦ ?_, fun a b ↦ ?_, fun B hB ↦ ?_⟩
  · rw [show {ω | X ω = a} = {ω | X ω ∈ ({a} : Set ℝ)} from rfl,
      map_measureReal_eq hX (measurableSet_singleton a), measureReal_def, hns.measure_singleton,
      ENNReal.toReal_zero]
  · rw [map_measureReal_eq hX measurableSet_Ioo, map_measureReal_eq hX measurableSet_Ioc,
      map_measureReal_eq hX measurableSet_Icc]
    exact measureReal_Ioo_Ioc_eq_Icc a b
  · rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hX hB,
      map_eq_setLIntegral_pdf X P volume hB]
    exact (integral_toReal (measurable_pdf X P volume).aemeasurable
      (ae_restrict_of_ae (ae_lt_top (measurable_pdf X P volume)
        (by rw [pdf.lintegral_eq_measure_univ, measure_univ]; exact ENNReal.one_ne_top)))).symm

/-- Given `P.map X = volume.withDensity (ENNReal.ofReal ∘ f)`, `X` has a PDF, `f` integrates to `1`,
singletons equal nested intersections of measure `0`, and `P(a ≤ X ≤ b) = ∫ x in Icc a b, f x`. -/
theorem continuousRV_pdf_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (hX : AEMeasurable X P)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    HasPDF X P volume ∧ Integrable f volume ∧ (∫ x, f x = 1) ∧
      (∀ a : ℝ, {ω | X ω = a} =
        ⋂ n : ℕ, {ω | a - 1 / ((n : ℝ) + 1) < X ω ∧ X ω ≤ a + 1 / ((n : ℝ) + 1)} ∧
        P.real {ω | X ω = a} = 0) ∧
      (∀ a b : ℝ, P.real {ω | X ω ∈ Ioo a b} = P.real {ω | X ω ∈ Icc a b} ∧
        P.real {ω | X ω ∈ Icc a b} = ∫ x in Icc a b, f x) := by
  have hint : Integrable f volume := integrable_of_eq_withDensity (ν := P.map X) hmap hf_meas hf_nn
  have htot : ∫ x, f x = 1 := by
    have h1 := integral_withDensity_ofReal hf_meas hf_nn (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, ← hmap, integral_const, probReal_univ] at h1
    exact h1.symm
  have hns : NullSingletonClass (P.map X) :=
    nullSingletonClass_of_absCont (hmap ▸ withDensity_absolutelyContinuous volume _)
  refine ⟨hasPDF_of_map_eq_withDensity hX _ hf_meas.ennreal_ofReal hmap, hint, htot,
    fun a ↦ ⟨?_, ?_⟩, fun a b ↦ ?_⟩
  · ext ω; simp only [mem_ofPred_eq, mem_iInter]; constructor
    · intro h n; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [h]; exact ⟨by linarith, by linarith⟩
    · intro h; by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
      have := h n; rcases lt_abs.mp hn with hlt | hlt <;> linarith
  · rw [show {ω | X ω = a} = {ω | X ω ∈ ({a} : Set ℝ)} from rfl,
      map_measureReal_eq hX (measurableSet_singleton a), measureReal_def, hns.measure_singleton,
      ENNReal.toReal_zero]
  · rw [map_measureReal_eq hX measurableSet_Ioo, map_measureReal_eq hX measurableSet_Icc]
    exact ⟨(measureReal_Ioo_Ioc_eq_Icc a b).1, by
      rw [hmap, measureReal_withDensity_ofReal (ae_restrict_of_ae hf_nn) measurableSet_Icc
        hf_meas.restrict]⟩

/-- Characterization of a continuous PDF (`dist.tex:1307`, `CHARPDF-01.png`): at continuity points
`x` of `f`, `cdf (P.map X)` has derivative `f x` and `P(x ≤ X ≤ x + δ) / δ → f x`. -/
theorem pdf_char_limit_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (hX : AEMeasurable X P)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {x : ℝ} (hfc : ContinuousAt f x) :
    HasDerivAt (cdf (P.map X)) (f x) x ∧
      Tendsto (fun δ ↦ P.real {ω | x ≤ X ω ∧ X ω ≤ x + δ} / δ) (𝓝[>] 0) (𝓝 (f x)) := by
  have _ : NullSingletonClass (P.map X) :=
    nullSingletonClass_of_absCont (hmap ▸ withDensity_absolutelyContinuous volume _)
  refine ⟨hasDerivAt_cdf_of_eq_withDensity hmap hf_meas hf_nn hfc,
    (tendsto_Ioc_div_nhdsGT hX hf_meas hf_nn hmap hfc).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ _
  rw [show {ω | x ≤ X ω ∧ X ω ≤ x + δ} = {ω | X ω ∈ Icc x (x + δ)} from rfl,
    show {ω | x < X ω ∧ X ω ≤ x + δ} = {ω | X ω ∈ Ioc x (x + δ)} from rfl,
    map_measureReal_eq hX measurableSet_Icc, map_measureReal_eq hX measurableSet_Ioc,
    (measureReal_Ioo_Ioc_eq_Icc x (x + δ)).2]

end ContinuousRV

/-! ### 2. Uniform Distribution and Piecewise Driving Time -/

section UniformAndPiecewise

/-- Properties of `uniformMeasure a b` (`dist.tex:1328-1362`, `UNPDF-01.png`): density, CDF,
interval probability `(d - c) / (b - a)`, and equal probabilities on equal-length subintervals. -/
theorem uniform_distribution_properties {a b : ℝ} (hab : a < b) :
    uniformMeasure a b = volume.withDensity (fun x ↦ ENNReal.ofReal (uniformPDFReal a b x)) ∧
      (Set.indicator (Icc a b) (fun _ ↦ (b - a)⁻¹) =ᵐ[volume] uniformPDFReal a b) ∧
      (∀ x : ℝ, cdf (uniformMeasure a b) x =
        if x ≤ a then 0 else if b ≤ x then 1 else (x - a) / (b - a)) ∧
      (∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
        (uniformMeasure a b).real (Icc c d) = (d - c) / (b - a) ∧
        (uniformMeasure a b).real (Ioo c d) = (d - c) / (b - a) ∧
        (uniformMeasure a b).real (Ioc c d) = (d - c) / (b - a)) ∧
      (∀ c₁ d₁ c₂ d₂ : ℝ, a ≤ c₁ → c₁ ≤ d₁ → d₁ ≤ b → a ≤ c₂ → c₂ ≤ d₂ → d₂ ≤ b →
        d₁ - c₁ = d₂ - c₂ →
        (uniformMeasure a b).real (Icc c₁ d₁) = (uniformMeasure a b).real (Icc c₂ d₂)) := by
  have hden : uniformMeasure a b =
      volume.withDensity (fun x ↦ ENNReal.ofReal (uniformPDFReal a b x)) := by
    rw [uniformMeasure_eq_withDensity]; congr 1; ext x; exact uniformPDF_eq_ofReal_uniformPDFReal x
  have _ : NullSingletonClass (uniformMeasure a b) :=
    nullSingletonClass_of_absCont (hden ▸ withDensity_absolutelyContinuous volume _)
  have _ : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hae : Set.indicator (Icc a b) (fun _ ↦ (b - a)⁻¹) =ᵐ[volume] uniformPDFReal a b := by
    have hc : ({a} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl, Real.volume_singleton]
    filter_upwards [hc] with x (hxa : x ≠ a)
    by_cases hmem : x ∈ Ioc a b
    · rw [Set.indicator_of_mem (Ioc_subset_Icc_self hmem), uniformPDFReal_of_mem hmem]
    · have hnot : x ∉ Icc a b := fun h ↦ hmem ⟨lt_of_le_of_ne h.1 hxa.symm, h.2⟩
      rw [Set.indicator_of_notMem hnot, uniformPDFReal_of_notMem hmem]
  have hioc : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b →
      (uniformMeasure a b).real (Ioc c d) = (d - c) / (b - a) := fun c d hac hcd hdb ↦ by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [Measure.measureReal_Ioc_eq_cdf_sub (uniformMeasure a b) hcd,
      cdf_uniformMeasure hab d, cdf_uniformMeasure hab c]
    split_ifs <;> first | linarith | (field_simp [hba]; linarith)
  refine ⟨hden, hae, fun x ↦ cdf_uniformMeasure hab x, fun c d hac hcd hdb ↦ ?_,
    fun c₁ d₁ c₂ d₂ h1 h2 h3 h4 h5 h6 hlen ↦ ?_⟩
  · have h := hioc c d hac hcd hdb
    obtain ⟨h1, h2⟩ := measureReal_Ioo_Ioc_eq_Icc (ν := uniformMeasure a b) c d
    exact ⟨by rw [← h2, h], by rw [h1, ← h2, h], h⟩
  · rw [← (measureReal_Ioo_Ioc_eq_Icc (ν := uniformMeasure a b) c₁ d₁).2,
      ← (measureReal_Ioo_Ioc_eq_Icc (ν := uniformMeasure a b) c₂ d₂).2,
      hioc c₁ d₁ h1 h2 h3, hioc c₂ d₂ h4 h5 h6, hlen]

/-- Equal-length small-interval probability characterization (`dist.tex:1357-1371`): equal
probabilities on `(x₁, x₁ + δ]` and `(x₂, x₂ + δ]` imply `f x₁ = f x₂` at continuity points. -/
theorem pdf_eq_of_equal_small_interval_probs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (hX : AEMeasurable X P)
    (hf_meas : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {x₁ x₂ : ℝ} (hf1 : ContinuousAt f x₁) (hf2 : ContinuousAt f x₂)
    (heq : ∃ ε > 0, ∀ δ ∈ Ioo 0 ε,
      P.real {ω | x₁ < X ω ∧ X ω ≤ x₁ + δ} = P.real {ω | x₂ < X ω ∧ X ω ≤ x₂ + δ}) :
    f x₁ = f x₂ := by
  obtain ⟨ε, hε, hδeq⟩ := heq
  exact tendsto_nhds_unique (tendsto_Ioc_div_nhdsGT hX hf_meas hf_nn hmap hf1)
    ((tendsto_Ioc_div_nhdsGT hX hf_meas hf_nn hmap hf2).congr'
      (by filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ; rw [hδeq δ hδ]))

/-- Alvin's piecewise driving-time PDF (`dist.tex:1374-1390`): `2/15` on `[15, 20]`, `1/15` on
`(20, 25]`, and `0` elsewhere. -/
noncomputable def alvinDrivingPDF (x : ℝ) : ℝ :=
  if x ∈ Icc (15 : ℝ) 20 then (2 / 15 : ℝ) else if x ∈ Ioc (20 : ℝ) 25 then (1 / 15 : ℝ) else 0

/-- Definitional unfolding of `alvinDrivingPDF`. -/
theorem alvinDrivingPDF_def :
    alvinDrivingPDF = fun x : ℝ ↦
      if x ∈ Icc (15 : ℝ) 20 then (2 / 15 : ℝ)
      else if x ∈ Ioc (20 : ℝ) 25 then (1 / 15 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `alvinDrivingPDF`. -/
@[simp]
theorem alvinDrivingPDF_apply (x : ℝ) :
    alvinDrivingPDF x = if x ∈ Icc (15 : ℝ) 20 then (2 / 15 : ℝ)
      else if x ∈ Ioc (20 : ℝ) 25 then (1 / 15 : ℝ) else 0 := by rfl

/-- Nonnegativity, measurability, integrability, total integral `1`, and sunny/rainy interval
probabilities (`2/3`, `1/3`) for `alvinDrivingPDF` (`dist.tex:1374-1390`). -/
theorem alvinDrivingPDF_properties :
    (∀ x : ℝ, 0 ≤ alvinDrivingPDF x) ∧ Measurable alvinDrivingPDF ∧
      Integrable alvinDrivingPDF volume ∧ (∫ x in Icc (15 : ℝ) 20, alvinDrivingPDF x = 2 / 3) ∧
      (∫ x in Icc (20 : ℝ) 25, alvinDrivingPDF x = 1 / 3) ∧ (∫ x : ℝ, alvinDrivingPDF x = 1) ∧
      IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (alvinDrivingPDF x))) := by
  have hnn : ∀ x, 0 ≤ alvinDrivingPDF x := fun x ↦ by
    rw [alvinDrivingPDF_apply]; split_ifs <;> norm_num
  have hmeas : Measurable alvinDrivingPDF := by
    rw [alvinDrivingPDF_def]
    exact Measurable.ite measurableSet_Icc measurable_const
      (Measurable.ite measurableSet_Ioc measurable_const measurable_const)
  have heq : alvinDrivingPDF = fun x ↦ (Icc (15 : ℝ) 20).indicator (fun _ ↦ (2 / 15 : ℝ)) x +
      (Ioc (20 : ℝ) 25).indicator (fun _ ↦ (1 / 15 : ℝ)) x := by
    ext x; rw [alvinDrivingPDF_apply]
    by_cases h1 : x ∈ Icc (15 : ℝ) 20
    · simp [h1, show x ∉ Ioc (20 : ℝ) 25 from fun h ↦ by linarith [h1.2, h.1]]
    · by_cases h2 : x ∈ Ioc (20 : ℝ) 25 <;> simp [h1, h2]
  have hint1 : Integrable ((Icc (15 : ℝ) 20).indicator (fun _ ↦ (2 / 15 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
  have hint2 : Integrable ((Ioc (20 : ℝ) 25).indicator (fun _ ↦ (1 / 15 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := by simp))
  have hint : Integrable alvinDrivingPDF volume := by rw [heq]; exact hint1.add hint2
  have hi1 : ∫ x in Icc (15 : ℝ) 20, alvinDrivingPDF x = 2 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Icc
        (show EqOn alvinDrivingPDF (fun _ ↦ (2 / 15 : ℝ)) (Icc 15 20) from fun x hx ↦ by
          rw [alvinDrivingPDF_apply]; simp [hx]),
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hi2 : ∫ x in Icc (20 : ℝ) 25, alvinDrivingPDF x = 1 / 3 := by
    rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (20 : ℝ)) (b := 25)),
      setIntegral_congr_fun measurableSet_Ioc
        (show EqOn alvinDrivingPDF (fun _ ↦ (1 / 15 : ℝ)) (Ioc 20 25) from fun x hx ↦ by
          rw [alvinDrivingPDF_apply]; simp [hx, show ¬(x ≤ 20) from not_le.mpr hx.1]),
      setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  have htot : ∫ x : ℝ, alvinDrivingPDF x = 1 := by
    rw [heq, integral_add hint1 hint2, integral_indicator measurableSet_Icc,
      integral_indicator measurableSet_Ioc, setIntegral_const, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  refine ⟨hnn, hmeas, hint, hi1, hi2, htot, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), htot, ENNReal.ofReal_one]

end UniformAndPiecewise

/-! ### 3. Exponential, Normal, Laplace, and Cauchy Distributions -/

section ClassicalDistributions

private lemma exp_neg_bounds_pair :
    ((0.367 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 0.368) ∧
      ((0.904 : ℝ) < Real.exp (-1 / 10) ∧ Real.exp (-1 / 10) < 0.905) := by
  have h1s : ∑ m ∈ Finset.range 7, (1 : ℝ) ^ m / m.factorial = 1957 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have h1l : (2.7175 : ℝ) < Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 7; linarith
  have h1u : Real.exp 1 < 2.719 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    rw [h1s] at hb; norm_num [Nat.factorial] at hb ⊢; linarith
  have h2s : ∑ m ∈ Finset.range 4, (1 / 10 : ℝ) ^ m / m.factorial = 6631 / 6000 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have h2l : (1.1051 : ℝ) < Real.exp (1 / 10) := by
    have := Real.sum_le_exp_of_nonneg (x := (1 / 10 : ℝ)) (by norm_num) 4; linarith
  have h2u : Real.exp (1 / 10) < 1.1052 := by
    have hb :=
      Real.exp_bound' (x := (1 / 10 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    rw [h2s] at hb; norm_num [Nat.factorial] at hb ⊢; linarith
  have he1 := Real.exp_pos 1; have hi1 : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr he1
  have he2 := Real.exp_pos (1 / 10); have hi2 : 0 < (Real.exp (1 / 10))⁻¹ := inv_pos.mpr he2
  have hm1 : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ he1.ne'
  have hm2 : Real.exp (1 / 10) * (Real.exp (1 / 10))⁻¹ = 1 := mul_inv_cancel₀ he2.ne'
  rw [Real.exp_neg, show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Exponential tail `P(X > a) = exp(-r * a)` and lightbulb examples at `a = 100`
(`λ = 0.01, 0.001`) (`dist.tex:1392-1420`, `EPDF-01.png`). -/
theorem exponential_tail_and_bulb_examples {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ((expMeasure r).real (Ioi a) = Real.exp (-(r * a))) ∧
      Tendsto (fun b ↦ ∫ x in a..b, exponentialPDFReal r x) atTop (𝓝 (Real.exp (-(r * a)))) ∧
      ((expMeasure (1 / 100)).real (Ioi 100) = Real.exp (-1) ∧
        0.367 < (expMeasure (1 / 100)).real (Ioi 100) ∧
        (expMeasure (1 / 100)).real (Ioi 100) < 0.368) ∧
      ((expMeasure (1 / 1000)).real (Ioi 100) = Real.exp (-1 / 10) ∧
        0.904 < (expMeasure (1 / 1000)).real (Ioi 100) ∧
        (expMeasure (1 / 1000)).real (Ioi 100) < 0.905) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have htail : (expMeasure r).real (Ioi a) = Real.exp (-(r * a)) := by
    simp [measureReal_Ioi_expMeasure hr a, ha]
  have hint : IntegrableOn (exponentialPDFReal r) (Ioi a) volume :=
    ((integrable_expMeasure_iff hr (g := fun _ : ℝ ↦ (1 : ℝ))).mp
      (integrable_const 1)).integrableOn.congr_fun (fun x _ ↦ mul_one _) measurableSet_Ioi
  have hIoi : ∫ x in Ioi a, exponentialPDFReal r x = Real.exp (-(r * a)) := by
    have h1 := measureReal_withDensity_ofReal (μ := volume)
      (ae_of_all _ (exponentialPDFReal_nonneg hr)) measurableSet_Ioi hint.aemeasurable
    have hm : expMeasure r = volume.withDensity (fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) :=
      by rw [expMeasure_eq_withDensity]; congr 1
    rw [← hm, htail] at h1; exact h1.symm
  have hex1 : (expMeasure (1 / 100)).real (Ioi 100) = Real.exp (-1) := by
    rw [measureReal_Ioi_expMeasure (r := 1 / 100) (by norm_num) 100]; norm_num
  have hex2 : (expMeasure (1 / 1000)).real (Ioi 100) = Real.exp (-1 / 10) := by
    rw [measureReal_Ioi_expMeasure (r := 1 / 1000) (by norm_num) 100]; norm_num
  exact ⟨htail, hIoi ▸ intervalIntegral_tendsto_integral_Ioi a hint tendsto_id,
    ⟨hex1, hex1.symm ▸ exp_neg_bounds_pair.1⟩, ⟨hex2, hex2.symm ▸ exp_neg_bounds_pair.2⟩⟩

/-- Normal distribution `gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩` (`dist.tex:1422-1440`, `NPDF-01.png`):
explicit PDF, positivity, normalization, mean `μ`, and variance `σ ^ 2`. -/
theorem normal_distribution_properties (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    v ≠ 0 ∧ (∀ x, gaussianPDFReal μ v x =
        (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))) ∧
      (∀ x, 0 < gaussianPDFReal μ v x) ∧ (∫ x, gaussianPDFReal μ v x = 1) ∧
      (∫ x, x ∂gaussianReal μ v = μ) ∧ (variance id (gaussianReal μ v) = σ ^ 2) := by
  intro v
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  exact ⟨hv, fun x ↦ by rw [gaussianPDFReal_def]; rfl, fun x ↦ gaussianPDFReal_pos μ v x hv,
    integral_gaussianPDFReal_eq_one μ hv, integral_id_gaussianReal,
    by rw [variance_id_gaussianReal]; rfl⟩

/-- Erroneous Laplace PDF written in `dist.tex:1445, 1607` with an extraneous `π` inside
`√(2πσ^2)`. -/
noncomputable def sourceLaplacePDF (σ x : ℝ) : ℝ :=
  (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-√(2 / σ ^ 2) * |x|)

/-- Definitional unfolding of `sourceLaplacePDF`. -/
theorem sourceLaplacePDF_def :
    sourceLaplacePDF = fun σ x : ℝ ↦ (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-√(2 / σ ^ 2) * |x|) := by
  rfl

/-- Pointwise evaluation of `sourceLaplacePDF`. -/
@[simp]
theorem sourceLaplacePDF_apply (σ x : ℝ) :
    sourceLaplacePDF σ x = (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-√(2 / σ ^ 2) * |x|) := by rfl

/-- Erratum (`dist.tex:1445, 1607`): the source Laplace PDF integrates to `(√π)⁻¹ ≠ 1` for every
`σ > 0` (witnessed at `σ = 1`) due to the extraneous `π` in the normalizing constant. -/
theorem laplace_source_pdf_erratum {σ : ℝ} (hσ : 0 < σ) :
    Integrable (sourceLaplacePDF σ) volume ∧ (∫ x : ℝ, sourceLaplacePDF σ x = (√π)⁻¹) ∧
      (∫ x : ℝ, sourceLaplacePDF σ x ≠ 1) ∧
      (∫ x : ℝ, sourceLaplacePDF 1 x = (√π)⁻¹ ∧ (√π)⁻¹ ≠ 1) := by
  have hsc : ∀ s > 0, ∀ x, sourceLaplacePDF s x = (√π)⁻¹ * laplacePDFReal 0 (s / √2) x := by
    intro s hs x
    rw [sourceLaplacePDF_apply, laplacePDFReal_of_pos (by positivity), sub_zero]
    have ha : √(2 * π * s ^ 2) = √π * (2 * (s / √2)) := by
      rw [show 2 * π * s ^ 2 = π * (2 * s ^ 2) by ring, Real.sqrt_mul Real.pi_pos.le,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
      congr 1; field_simp; rw [Real.sq_sqrt (by norm_num)]
    have hc : √(2 / s ^ 2) = (s / √2)⁻¹ := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hs.le]; field_simp
    rw [ha, hc, mul_inv, mul_assoc]; congr 3; ring
  have hint : Integrable (sourceLaplacePDF σ) volume := by
    rw [show sourceLaplacePDF σ = fun x ↦ (√π)⁻¹ * laplacePDFReal 0 (σ / √2) x from
      funext (hsc σ hσ)]
    exact (integrable_laplacePDFReal 0 (b := σ / √2)).const_mul _
  have hint_val : ∀ s > 0, ∫ x : ℝ, sourceLaplacePDF s x = (√π)⁻¹ := fun s hs ↦ by
    have h0 : ∫ x, laplacePDFReal 0 (s / √2) x = 1 := integral_laplacePDFReal (by positivity) 0
    simp_rw [hsc s hs, integral_const_mul, h0, mul_one]
  have hne : (√π)⁻¹ ≠ (1 : ℝ) := fun h ↦ by
    have : π = 1 := by calc π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
      _ = 1 := by rw [inv_eq_one.mp h]; norm_num
    linarith [Real.two_le_pi]
  exact ⟨hint, hint_val σ hσ, (hint_val σ hσ).symm ▸ hne, ⟨hint_val 1 one_pos, hne⟩⟩

/-- Sharp Laplace distribution (`dist.tex:1442-1460, 1623-1638`, `LPDF-01.png`):
`laplacePDFReal μ (σ / √2)` has normalizing constant `(√(2 * σ^2))⁻¹`, unit integral, mean `μ`,
variance `σ^2`, and closed-form CDF. -/
theorem laplace_sharp_properties (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let b := σ / √2
    (∀ x, laplacePDFReal μ b x =
        (√(2 * σ ^ 2))⁻¹ * Real.exp (-√(2 / σ ^ 2) * |x - μ|)) ∧
      (∀ x, 0 < laplacePDFReal μ b x) ∧ (∫ x, laplacePDFReal μ b x = 1) ∧
      (∫ x, x ∂laplaceMeasure μ b = μ) ∧ (variance id (laplaceMeasure μ b) = σ ^ 2) ∧
      (∀ x, cdf (laplaceMeasure μ b) x = if x < μ then Real.exp (√(2 / σ ^ 2) * (x - μ)) / 2
        else 1 - Real.exp (-√(2 / σ ^ 2) * (x - μ)) / 2) := by
  intro b; have hb : 0 < b := by positivity
  have h2b : 2 * b = √(2 * σ ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ.le]; dsimp [b]; field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have hbinv : b⁻¹ = √(2 / σ ^ 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hσ.le]; dsimp [b]; field_simp
  refine ⟨fun x ↦ ?_, fun x ↦ laplacePDFReal_pos hb μ x, integral_laplacePDFReal hb μ,
    integral_id_laplaceMeasure hb μ, ?_, fun x ↦ ?_⟩
  · rw [laplacePDFReal_of_pos hb, h2b, neg_div, div_eq_mul_inv, mul_comm |x - μ| b⁻¹, hbinv,
      neg_mul]
  · rw [variance_id_laplaceMeasure hb μ]; dsimp [b]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  · rw [cdf_laplaceMeasure_eq hb μ x]; split_ifs
    · rw [div_eq_mul_inv (x - μ) b, mul_comm (x - μ) b⁻¹, hbinv]
    · rw [neg_div, div_eq_mul_inv (x - μ) b, mul_comm (x - μ) b⁻¹, hbinv, neg_mul]

/-- Cauchy distribution (`dist.tex:1462-1480`, `CAPDF-01.png`): standard PDF `(π * (1 + x^2))⁻¹`,
normalization, unique mode at `x₀`, explicit `arctan` CDF, and non-integrability of `id`. -/
theorem cauchy_distribution_properties (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (∀ x, cauchyPDFReal 0 1 x = (π * (1 + x ^ 2))⁻¹) ∧ (∀ x, 0 < cauchyPDFReal x₀ γ x) ∧
      (∫ x, cauchyPDFReal x₀ γ x = 1) ∧
      (∀ x, cauchyPDFReal x₀ γ x ≤ cauchyPDFReal x₀ γ x₀) ∧
      (∀ x, x ≠ x₀ → cauchyPDFReal x₀ γ x < cauchyPDFReal x₀ γ x₀) ∧
      (∀ x, cdf (cauchyMeasure x₀ γ) x = 1 / 2 + Real.arctan ((x - x₀) / (γ : ℝ)) / π) ∧
      ¬ Integrable id (cauchyMeasure x₀ γ) := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  refine ⟨fun x ↦ by rw [cauchyPDFReal_def]; simp; ring, fun x ↦ cauchyPDF_pos x₀ hγ x,
    integral_cauchyPDFReal_eq_one x₀ hγ, fun x ↦ ?_, fun x hx ↦ ?_,
    fun x ↦ cdf_cauchyMeasure_of_scale_ne_zero x₀ hγ x, not_integrable_id_cauchyMeasure x₀ hγ⟩
  · rw [cauchyPDFReal_def, cauchyPDFReal_def, sub_self, zero_pow two_ne_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith [sq_nonneg (x - x₀)]))
      (by positivity)
  · rw [cauchyPDFReal_def, cauchyPDFReal_def, sub_self, zero_pow two_ne_zero, zero_add]
    exact mul_lt_mul_of_pos_left
      (inv_strictAnti₀ (by positivity) (by nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hx)]))
      (by positivity)

end ClassicalDistributions

/-! ### 4. Gamma, Chi-Squared, Erlang, and Rayleigh Distributions -/

section GammaAndRelated

/-- Gamma distribution (`dist.tex:1482-1493`, `GPDF-01.png`): integral formula for `Real.Gamma`,
explicit PDF, nonnegativity, probability normalization, and unit integral of `gammaPDFReal`. -/
theorem gamma_distribution_properties {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    Real.Gamma α = (∫ x in Ioi 0, Real.exp (-x) * x ^ (α - 1)) ∧
      (∀ x, gammaPDFReal α r x =
        if 0 ≤ x then r ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(r * x)) else 0) ∧
      (∀ x, 0 ≤ gammaPDFReal α r x) ∧ IsProbabilityMeasure (gammaMeasure α r) ∧
      (∫ x, gammaPDFReal α r x = 1) := by
  have hp : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasure_gammaMeasure hα hr
  have h1 := integral_gammaMeasure_eq hα hr (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h1
  exact ⟨Real.Gamma_eq_integral hα, fun _ ↦ rfl, gammaPDFReal_nonneg hα hr, hp, h1.symm⟩

/-- Erratum (`dist.tex:1504`) & Gamma identities (`dist.tex:1505-1506`): `Γ(α + a) = α Γ(α)`
fails at `α = 1, a = 2` (`Γ(3) = 2 ≠ 1`), alongside `Real.Gamma_add_one`, `Γ(n) = (n - 1)!`,
and `Γ(1/2) = √π`. -/
theorem gamma_shift_erratum :
    (Real.Gamma (1 + 2) = 2 ∧ 1 * Real.Gamma 1 = 1 ∧ Real.Gamma (1 + 2) ≠ 1 * Real.Gamma 1) ∧
      (∀ α : ℝ, α ≠ 0 → Real.Gamma (α + 1) = α * Real.Gamma α) ∧
      (∀ n : ℕ, 1 ≤ n → Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ)) ∧
      Real.Gamma (1 / 2) = √π := by
  have h3 : Real.Gamma (1 + 2 : ℝ) = 2 := by
    rw [show (1 + 2 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num [Nat.factorial]
  refine ⟨⟨h3, by rw [Real.Gamma_one, mul_one], by rw [h3, Real.Gamma_one]; norm_num⟩,
    fun α hα ↦ Real.Gamma_add_one hα, fun n hn ↦ ?_, Real.Gamma_one_half_eq⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simp only [Nat.cast_succ, Nat.succ_sub_one, Real.Gamma_nat_eq_factorial]

/-- Gamma distribution with shape `α = 1` reduces identically to `expMeasure r`
(`dist.tex:1510-1516`). -/
theorem gammaMeasure_one_eq_expMeasure (r : ℝ) :
    (∀ x, gammaPDFReal 1 r x = exponentialPDFReal r x) ∧ gammaMeasure 1 r = expMeasure r :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- Erroneous Chi-squared PDF written in `dist.tex:1519-1522` with `2^n` instead of `2^(n/2)`. -/
noncomputable def sourceChiSquaredPDF (n x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (n / 2 - 1) * Real.exp (-x / 2) / (2 ^ n * Real.Gamma (n / 2)) else 0

/-- Definitional unfolding of `sourceChiSquaredPDF`. -/
theorem sourceChiSquaredPDF_def :
    sourceChiSquaredPDF = fun n x : ℝ ↦
      if 0 ≤ x then x ^ (n / 2 - 1) * Real.exp (-x / 2) / (2 ^ n * Real.Gamma (n / 2)) else 0 := by
  rfl

/-- Pointwise evaluation of `sourceChiSquaredPDF`. -/
@[simp]
theorem sourceChiSquaredPDF_apply (n x : ℝ) :
    sourceChiSquaredPDF n x = if 0 ≤ x
      then x ^ (n / 2 - 1) * Real.exp (-x / 2) / (2 ^ n * Real.Gamma (n / 2)) else 0 := by rfl

/-- Erratum (`dist.tex:1517-1523`): `2^n` instead of `2^(n/2)` scales the Chi-squared integral by
`2^(-(n/2)) ≠ 1` for every `n > 0` (witnessed at `n = 2`, giving `1/2 ≠ 1`). -/
theorem chiSquared_gamma_factor_erratum {n : ℝ} (hn : 0 < n) :
    Integrable (sourceChiSquaredPDF n) volume ∧
      (∫ x in Ici (0 : ℝ), sourceChiSquaredPDF n x = (2 : ℝ) ^ (-(n / 2))) ∧
      (∫ x in Ici (0 : ℝ), sourceChiSquaredPDF n x ≠ 1) ∧
      (∫ x in Ici (0 : ℝ), sourceChiSquaredPDF 2 x = 1 / 2 ∧ (1 / 2 : ℝ) ≠ 1) := by
  have hsc : ∀ k > 0, ∀ x, sourceChiSquaredPDF k x = (2 : ℝ) ^ (-(k / 2)) * chiSquaredPDFReal k x :=
    fun k _ x ↦ by
      by_cases hx : 0 ≤ x
      · rw [sourceChiSquaredPDF_apply, chiSquaredPDFReal_of_nonneg hx, Real.rpow_neg two_pos.le,
          show (2 : ℝ) ^ k = (2 : ℝ) ^ (k / 2) * (2 : ℝ) ^ (k / 2) by
            rw [← Real.rpow_add two_pos]; ring_nf]
        simp [hx]; ring
      · simp [hx, chiSquaredPDFReal_of_neg (not_le.mp hx)]
  have hint_chi : ∀ k > 0, Integrable (chiSquaredPDFReal k) volume := fun k hk ↦ by
    rw [show chiSquaredPDFReal k = gammaPDFReal (k / 2) (1 / 2) from
      funext (chiSquaredPDFReal_eq_gammaPDFReal k)]
    exact integrable_gammaPDFReal (by linarith) (by norm_num)
  have hint : Integrable (sourceChiSquaredPDF n) volume := by
    rw [show sourceChiSquaredPDF n = fun x ↦ (2 : ℝ) ^ (-(n / 2)) * chiSquaredPDFReal n x from
      funext (hsc n hn)]
    exact (hint_chi n hn).const_mul _
  have hIci : ∀ k > 0, ∫ x in Ici (0 : ℝ), sourceChiSquaredPDF k x = (2 : ℝ) ^ (-(k / 2)) := by
    intro k hk
    have htot : ∫ x, chiSquaredPDFReal k x = 1 := by
      simp_rw [chiSquaredPDFReal_eq_gammaPDFReal]
      exact (gamma_distribution_properties (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2.2
    have hadd := integral_add_compl (μ := volume) (measurableSet_Ici (a := (0 : ℝ))) (hint_chi k hk)
    rw [compl_Ici, add_comm,
      setIntegral_eq_zero_of_forall_eq_zero (fun x (hx : x ∈ Iio 0) ↦ chiSquaredPDFReal_of_neg hx),
      zero_add, htot] at hadd
    simp_rw [hsc k hk, integral_const_mul, hadd, mul_one]
  have hwit : ∫ x in Ici (0 : ℝ), sourceChiSquaredPDF 2 x = 1 / 2 := by
    rw [hIci 2 (by norm_num)]; norm_num [Real.rpow_neg]
  exact ⟨hint, hIci n hn, (hIci n hn).symm ▸
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)).ne, ⟨hwit, by norm_num⟩⟩

/-- Sharp Gamma specialization to Chi-squared (`dist.tex:1517-1523`) and sum of `n` i.i.d.
standard normal squares. -/
theorem chiSquared_sharp_from_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    (∀ x, chiSquaredPDFReal n x = gammaPDFReal ((n : ℝ) / 2) (1 / 2) x) ∧
      chiSquaredMeasure n = gammaMeasure ((n : ℝ) / 2) (1 / 2) ∧
      HasLaw (fun ω ↦ ∑ i, X i ω ^ 2) (chiSquaredMeasure n) P := by
  refine ⟨fun x ↦ chiSquaredPDFReal_eq_gammaPDFReal n x,
    chiSquaredMeasure_eq_gammaMeasure (Nat.cast_pos.mpr hn), ?_⟩
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw

/-- Erlang specialization (`dist.tex:1524-1531`): `gammaPDFReal n r` for `1 ≤ n`, and the sum of
`n` i.i.d. `expMeasure r` random variables has law `gammaMeasure n r`. -/
theorem erlang_gamma_and_iid_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) :
    (∀ x, 0 ≤ x → gammaPDFReal (n : ℝ) r x =
        r ^ n / ((n - 1).factorial : ℝ) * x ^ (n - 1) * Real.exp (-(r * x))) ∧
      HasLaw (fun ω ↦ ∑ i, X i ω) (gammaMeasure (n : ℝ) r) P := by
  refine ⟨fun x hx ↦ gammaPDFReal_nat_eq hn hx, ?_⟩
  have h1 : ∀ i, HasLaw (X i) (gammaMeasure 1 r) P := fun i ↦ by
    rw [(gammaMeasure_one_eq_expMeasure r).2]; exact hlaw i
  clear hlaw
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simpa [Fin.sum_univ_one] using h1 0
    · have hsum_init : HasLaw (fun ω ↦ ∑ i : Fin (k + 1), X i.castSucc ω)
          (gammaMeasure ((k + 1 : ℕ) : ℝ) r) P :=
        ih (by omega) (hindep.precomp (Fin.castSucc_injective (n := k + 1))) (fun i ↦ h1 i.castSucc)
      have hind_pair : IndepFun (fun ω ↦ ∑ i : Fin (k + 1), X i.castSucc ω)
          (X (Fin.last (k + 1))) P :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (h1 i).aemeasurable)
          (s := Finset.univ.image Fin.castSucc) (i := Fin.last (k + 1)) (by simp)).congr
          (ae_of_all _ fun ω ↦ by
            simp only [Finset.sum_apply]
            rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)])
          (ae_of_all _ fun _ ↦ rfl)
      have hadd := hind_pair.hasLaw_add hsum_init (h1 (Fin.last (k + 1)))
      have hconv : gammaMeasure ((k + 1 : ℕ) : ℝ) r ∗ gammaMeasure 1 r =
          gammaMeasure ((k + 1 + 1 : ℕ) : ℝ) r := by
        rw [gammaMeasure_conv_gammaMeasure (by positivity) one_pos hr]; push_cast; rfl
      rw [hconv] at hadd
      exact hadd.congr (ae_of_all _ fun ω ↦ by simp [Fin.sum_univ_castSucc, add_comm])

private lemma chiMeasure_two_eq_weibull {σ : ℝ} (hσ : 0 < σ) :
    (∀ x, chiPDFReal 2 σ x = if 0 ≤ x then (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0) ∧
      (∀ x, weibullPDFReal 2 (√2 * σ) x = chiPDFReal 2 σ x) ∧
      chiMeasure 2 σ = weibullMeasure 2 (√2 * σ) := by
  have hwpos : 0 < √2 * σ := by positivity
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpdf : ∀ x, chiPDFReal 2 σ x =
      if 0 ≤ x then (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0 := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [chiPDFReal_of_nonpos hx.le, not_le.mpr hx]
    · rw [chiPDFReal_of_nonpos le_rfl]; simp
    · rw [chiPDFReal_of_pos two_pos hσ hx, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [hx.le, ite_true, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
        sub_self, Real.rpow_zero, one_mul, neg_div]
      rw [mul_div_right_comm, div_div, ← sq]
      congr 2; ring
  have hweib : ∀ x, weibullPDFReal 2 (√2 * σ) x = chiPDFReal 2 σ x := fun x ↦ by
    rw [hpdf x]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [weibullPDFReal_of_nonpos hx.le, not_le.mpr hx]
    · rw [weibullPDFReal_of_nonpos le_rfl]; simp
    · simp only [weibullPDFReal_of_pos two_pos hwpos hx, hx.le, ite_true,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
      have h1 : 2 / (√2 * σ) * (x / (√2 * σ)) = x / σ ^ 2 := by
        calc 2 / (√2 * σ) * (x / (√2 * σ)) = (2 * x) / ((√2) ^ 2 * σ ^ 2) := by ring
          _ = x / σ ^ 2 := by rw [hsq2]; ring
      have h2 : -(x / (√2 * σ)) ^ 2 = -x ^ 2 / (2 * σ ^ 2) := by
        calc -(x / (√2 * σ)) ^ 2 = -(x ^ 2) / ((√2) ^ 2 * σ ^ 2) := by ring
          _ = -x ^ 2 / (2 * σ ^ 2) := by rw [hsq2]
      rw [h1, h2]
  refine ⟨hpdf, hweib, ?_⟩
  rw [chiMeasure_eq_withDensity two_pos, weibullMeasure_def]
  congr 1; ext x; rw [chiPDF_eq_ofReal, weibullPDF_eq_ofReal, hweib x]

private lemma hasLaw_map_comp {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {X : Ω → α} {μ : Measure α} (hX : HasLaw X μ P)
    {g : α → β} (hg : Measurable g) : HasLaw (fun ω ↦ g (X ω)) (μ.map g) P :=
  (hasLaw_map hg.aemeasurable).comp hX

/-- Rayleigh distribution (`dist.tex:1535-1556`, `RPDF-01.png`): realized via `chiMeasure 2 σ` and
`weibullMeasure 2 (√2 * σ)`, with PDF, normalization, CDF, and `√(Z₁² + Z₂²)` law. -/
theorem rayleigh_distribution_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {Z₁ Z₂ : Ω → ℝ} (hZ : IndepFun Z₁ Z₂ P)
    (h1 : HasLaw Z₁ (gaussianReal 0 1) P) (h2 : HasLaw Z₂ (gaussianReal 0 1) P) :
    (∀ x, chiPDFReal 2 σ x =
        if 0 ≤ x then (x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0) ∧
      (∀ x, weibullPDFReal 2 (√2 * σ) x = chiPDFReal 2 σ x) ∧
      chiMeasure 2 σ = weibullMeasure 2 (√2 * σ) ∧ (∀ x, 0 ≤ chiPDFReal 2 σ x) ∧
      (∫ x, chiPDFReal 2 σ x = 1) ∧ IsProbabilityMeasure (chiMeasure 2 σ) ∧
      (∀ x, cdf (chiMeasure 2 σ) x =
        if 0 ≤ x then 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0) ∧
      HasLaw (fun ω ↦ √(Z₁ ω ^ 2 + Z₂ ω ^ 2)) (chiMeasure 2 1) P ∧
      HasLaw (fun ω ↦ √(Z₁ ω ^ 2 + Z₂ ω ^ 2)) (weibullMeasure 2 √2) P := by
  have hwpos : 0 < √2 * σ := by positivity
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hpdf, hweib, hmeas⟩ := chiMeasure_two_eq_weibull hσ
  have hcdf : ∀ x, cdf (chiMeasure 2 σ) x =
      if 0 ≤ x then 1 - Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0 := fun x ↦ by
    rw [hmeas, cdf_weibullMeasure_eq two_pos hwpos x]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hx.le, not_le.mpr hx]
    · simp
    · simp only [not_le.mpr hx, ite_false, hx.le, ite_true, Real.rpow_two]
      congr 2; calc -(x / (√2 * σ)) ^ 2 = -(x ^ 2) / ((√2) ^ 2 * σ ^ 2) := by ring
        _ = -x ^ 2 / (2 * σ ^ 2) := by rw [hsq2]
  have hlaw_chi : HasLaw (fun ω ↦ √(Z₁ ω ^ 2 + Z₂ ω ^ 2)) (chiMeasure 2 1) P := by
    have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    have _ : IsProbabilityMeasure (chiSquaredMeasure 2) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    have hs1 : HasLaw (fun ω ↦ Z₁ ω ^ 2) (chiSquaredMeasure 1) P := by
      rw [← gaussianReal_map_sq]; exact hasLaw_map_comp h1 (measurable_id.pow_const 2)
    have hs2 : HasLaw (fun ω ↦ Z₂ ω ^ 2) (chiSquaredMeasure 1) P := by
      rw [← gaussianReal_map_sq]; exact hasLaw_map_comp h2 (measurable_id.pow_const 2)
    have hadd := (show IndepFun (fun ω ↦ Z₁ ω ^ 2) (fun ω ↦ Z₂ ω ^ 2) P from
      hZ.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).hasLaw_add hs1 hs2
    have hconv : chiSquaredMeasure 1 ∗ chiSquaredMeasure 1 = chiSquaredMeasure 2 := by
      rw [chiSquaredMeasure_eq_gammaMeasure one_pos, chiSquaredMeasure_eq_gammaMeasure two_pos,
        gammaMeasure_conv_gammaMeasure (by positivity) (by positivity) (by positivity)]
      norm_num
    rw [hconv] at hadd
    simpa using hasLaw_chiMeasure_of_hasLaw_chiSquaredMeasure one_pos hadd
  have hlaw_weib : HasLaw (fun ω ↦ √(Z₁ ω ^ 2 + Z₂ ω ^ 2)) (weibullMeasure 2 √2) P := by
    simpa [(chiMeasure_two_eq_weibull one_pos).2.2] using hlaw_chi
  refine ⟨hpdf, hweib, hmeas, fun x ↦ chiPDFReal_nonneg 2 σ x, ?_,
    isProbabilityMeasure_chiMeasure (by norm_num) hσ, hcdf, hlaw_chi, hlaw_weib⟩
  simp_rw [← hweib]; exact integral_weibullPDFReal two_pos hwpos

end GammaAndRelated

/-! ### 5. Multi-Valued Jacobian, PIT, and Laplace Inverse CDF -/

section MultivaluedJacobianAndPIT

/-- Multi-valued change-of-variables PDF formula (`dist.tex:1563-1568`): `g ∘ X` over disjoint
branches `I i → J i` with local inverses `h i` has PDF
`∑ i, (J i).indicator (p(h i ·) * |h' i ·|)`. -/
theorem multivalued_jacobian_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : Measurable p)
    (hp_nn : ∀ x, 0 ≤ p x) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) P)
    {ι : Type*} [Fintype ι] {I J : ι → Set ℝ} {h h' : ι → ℝ → ℝ}
    (hI_meas : ∀ i, MeasurableSet (I i)) (hJ_meas : ∀ i, MeasurableSet (J i))
    (hI_disj : Pairwise (Disjoint on I)) (hI_cov : volume (⋃ i, I i)ᶜ = 0)
    (hIJ : ∀ i, g '' I i = J i) (hh_maps : ∀ i, MapsTo (h i) (J i) (I i))
    (hh_left : ∀ i, ∀ x ∈ I i, h i (g x) = x) (hh_right : ∀ i, ∀ y ∈ J i, g (h i y) = y)
    (hh_deriv : ∀ i, ∀ y ∈ J i, HasDerivWithinAt (h i) (h' i y) (J i) y)
    (hh_meas : ∀ i, Measurable (h i)) (hh'_meas : ∀ i, Measurable (h' i)) :
    let q : ℝ → ℝ := fun y ↦ ∑ i : ι, (J i).indicator (fun z ↦ p (h i z) * |h' i z|) y
    (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map g =
        volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) ∧
      HasPDF (g ∘ X) P volume ∧
      pdf (g ∘ X) P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (q y) := by
  intro q
  have hq_meas : Measurable q := Finset.measurable_sum _ fun i _ ↦
    ((hp_meas.comp (hh_meas i)).mul (continuous_abs.measurable.comp (hh'_meas i))).indicator
      (hJ_meas i)
  have hmap : (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map g =
      volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
    ext B hB
    rw [Measure.map_apply hg_meas hB, withDensity_apply _ (hg_meas hB), withDensity_apply _ hB]
    have huniv : (⋃ i, I i ∩ g ⁻¹' B) =ᵐ[volume] (g ⁻¹' B) := by
      rw [← iUnion_inter]
      exact ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr inter_subset_right],
        measure_mono_null (show g ⁻¹' B \ ((⋃ i, I i) ∩ g ⁻¹' B) ⊆ (⋃ i, I i)ᶜ from
          fun _ hx hU ↦ hx.2 ⟨hU, hx.1⟩) hI_cov⟩
    have hbranch : ∀ i : ι, ∫⁻ x in I i ∩ g ⁻¹' B, ENNReal.ofReal (p x) =
        ∫⁻ y in B, ENNReal.ofReal ((J i).indicator (fun z ↦ p (h i z) * |h' i z|) y) := fun i ↦ by
      have himg : h i '' (J i ∩ B) = I i ∩ g ⁻¹' B := by
        ext x; constructor
        · rintro ⟨y, ⟨hyJ, hyB⟩, rfl⟩
          exact ⟨hh_maps i hyJ, by simpa only [mem_preimage, hh_right i y hyJ] using hyB⟩
        · rintro ⟨hxI, hxB⟩
          exact ⟨g x, ⟨(hIJ i) ▸ mem_image_of_mem g hxI, hxB⟩, hh_left i x hxI⟩
      have hinj : InjOn (h i) (J i ∩ B) := fun y₁ hy₁ y₂ hy₂ h_eq ↦ by
        have := congrArg g h_eq; rwa [hh_right i y₁ hy₁.1, hh_right i y₂ hy₂.1] at this
      rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul ((hJ_meas i).inter hB)
          (fun y hy ↦ (hh_deriv i y hy.1).mono inter_subset_left) hinj,
        setLIntegral_congr_fun ((hJ_meas i).inter hB) (fun y _ ↦ by
          rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |h' i y|]),
        ← setLIntegral_indicator (hJ_meas i)]
      refine setLIntegral_congr_fun hB (fun y _ ↦ ?_)
      by_cases hy : y ∈ J i <;> simp [hy]
    rw [← setLIntegral_congr huniv, lintegral_iUnion (fun i ↦ (hI_meas i).inter (hg_meas hB))
      (fun i j hij ↦ (hI_disj hij).mono inter_subset_left inter_subset_left), tsum_fintype]
    simp_rw [hbranch]
    rw [← MeasureTheory.lintegral_finsetSum (μ := volume.restrict B) Finset.univ
      (f := fun i y ↦ ENNReal.ofReal ((J i).indicator (fun z ↦ p (h i z) * |h' i z|) y))
      (fun i _ ↦ (((hp_meas.comp (hh_meas i)).mul
        (continuous_abs.measurable.comp (hh'_meas i))).indicator (hJ_meas i)).ennreal_ofReal)]
    refine setLIntegral_congr_fun hB (fun y _ ↦ (ENNReal.ofReal_sum_of_nonneg
      fun i _ ↦ by by_cases hy : y ∈ J i <;> simp [hy, hp_nn _, mul_nonneg]).symm)
  have hlaw : HasLaw (g ∘ X) (volume.withDensity (fun y ↦ ENNReal.ofReal (q y))) P := by
    have hcomp := hasLaw_map_comp hX hg_meas; rwa [hmap] at hcomp
  exact ⟨hmap, hasPDF_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw,
    pdf_eq_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw⟩

/-- Continuity of the CDF implies atomlessness (`NullSingletonClass`). -/
theorem nullSingletonClass_of_continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Continuous (cdf ν)) : NullSingletonClass ν :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff ν x).mp hν.continuousAt⟩

/-- Probability Integral Transform, Theorem 1 (`dist.tex:1570-1587`): if `X` has law `ν` with
`NullSingletonClass ν`, then `cdf ν (X)` is uniform on `[0, 1]` and `P(cdf ν (X) ≤ u) = u`. -/
theorem pit_theorem_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hX : HasLaw X ν P) :
    P.map (fun ω ↦ cdf ν (X ω)) = volume.restrict (Icc (0 : ℝ) 1) ∧
      P.map (fun ω ↦ cdf ν (X ω)) = uniformMeasure 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, P.real {ω | cdf ν (X ω) ≤ u} = u) ∧
      HasPDF (fun ω ↦ cdf ν (X ω)) P volume := by
  have hmc : AEMeasurable (fun ω ↦ cdf ν (X ω)) P :=
    (cdf ν).mono.measurable.aemeasurable.comp_aemeasurable hX.aemeasurable
  have hres : P.map (fun ω ↦ cdf ν (X ω)) = volume.restrict (Icc (0 : ℝ) 1) := by
    change P.map (cdf ν ∘ X) = volume.restrict (Icc (0 : ℝ) 1)
    rw [← AEMeasurable.map_map_of_aemeasurable (cdf ν).mono.measurable.aemeasurable hX.aemeasurable,
      hX.map_eq, Measure.cdf_map_eq_volume_restrict ν]
  have hunif : uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      restrict_Ioc_eq_restrict_Icc]
  refine ⟨hres, hres.trans hunif.symm, fun u hu ↦ ?_,
    hasPDF_of_hasLaw_uniformMeasure ⟨hmc, hres.trans hunif.symm⟩⟩
  rw [show {ω | cdf ν (X ω) ≤ u} = (fun ω ↦ cdf ν (X ω)) ⁻¹' Iic u from rfl, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hmc measurableSet_Iic, hres,
    Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu.2⟩⟩
  rw [hinter, ← measureReal_def, Real.volume_real_Icc_of_le hu.1, sub_zero]

/-- Probability Integral Transform, Theorem 2 (`dist.tex:1589-1602`): if `U ~ Unif(0, 1)`, then
`X := ν.quantile ∘ U` has law `ν`, matches `cdf ν`, and shares any Lebesgue density `f` of `ν`. -/
theorem pit_theorem_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (uniformMeasure 0 1) P) {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    HasLaw (fun ω ↦ ν.quantile (U ω)) ν P ∧
      (∀ x : ℝ, cdf (P.map (fun ω ↦ ν.quantile (U ω))) x = cdf ν x) ∧
      (∀ f : ℝ → ℝ, AEMeasurable f volume → 0 ≤ᵐ[volume] f →
        ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) →
        HasPDF (fun ω ↦ ν.quantile (U ω)) P volume ∧
          pdf (fun ω ↦ ν.quantile (U ω)) P volume =ᵐ[volume] (fun x ↦ ENNReal.ofReal (f x)) ∧
          ∀ x, ContinuousAt f x → HasDerivAt (cdf (P.map (fun ω ↦ ν.quantile (U ω)))) (f x) x) := by
  have hunif : uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      restrict_Ioo_eq_restrict_Ioc]
  have hlaw : HasLaw (fun ω ↦ ν.quantile (U ω)) ν P := by
    refine ⟨(Measure.measurable_quantile ν).aemeasurable.comp_aemeasurable hU.aemeasurable, ?_⟩
    change P.map (ν.quantile ∘ U) = ν
    rw [← AEMeasurable.map_map_of_aemeasurable (Measure.measurable_quantile ν).aemeasurable
      hU.aemeasurable, hU.map_eq, hunif, Measure.map_quantile_volume_Ioo ν]
  refine ⟨hlaw, fun x ↦ by rw [hlaw.map_eq], fun f hfm hfnn hν ↦ ?_⟩
  have hlaw' : HasLaw (fun ω ↦ ν.quantile (U ω))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) P := by rwa [← hν]
  exact ⟨hasPDF_of_hasLaw_withDensity hfm.ennreal_ofReal hlaw',
    pdf_eq_of_hasLaw_withDensity hfm.ennreal_ofReal hlaw',
    fun x hfc ↦ by rw [hlaw.map_eq]; exact hasDerivAt_cdf_of_eq_withDensity hν hfm hfnn hfc⟩

/-- Erroneous Laplace inverse-CDF formula (`dist.tex:1641-1652`) using `ln(1 - 2u)` on
`[1/2, 1)`. -/
noncomputable def sourceLaplaceInvCDF (σ u : ℝ) : ℝ :=
  if u < 1 / 2 then √(σ ^ 2 / 2) * Real.log (2 * u) else √(σ ^ 2 / 2) * Real.log (1 - 2 * u)

/-- Definitional unfolding of `sourceLaplaceInvCDF`. -/
theorem sourceLaplaceInvCDF_def :
    sourceLaplaceInvCDF = fun σ u : ℝ ↦ if u < 1 / 2
      then √(σ ^ 2 / 2) * Real.log (2 * u) else √(σ ^ 2 / 2) * Real.log (1 - 2 * u) := by rfl

/-- Pointwise evaluation of `sourceLaplaceInvCDF`. -/
@[simp]
theorem sourceLaplaceInvCDF_apply (σ u : ℝ) :
    sourceLaplaceInvCDF σ u = if u < 1 / 2
      then √(σ ^ 2 / 2) * Real.log (2 * u) else √(σ ^ 2 / 2) * Real.log (1 - 2 * u) := by rfl

/-- Erratum (`dist.tex:1640-1652`): on `(1/2, 1)` (witnessed at `σ = 1, u = 3/4`),
`√(σ^2/2) * log (1 - 2u)` returns `< 0` and fails `cdf (laplaceMeasure 0 (σ / √2)) x = u`. -/
theorem laplace_inverse_cdf_erratum :
    ((3 / 4 : ℝ) ∈ Ico (1 / 2 : ℝ) 1 ∧ sourceLaplaceInvCDF 1 (3 / 4) < 0 ∧
      cdf (laplaceMeasure 0 (1 / √2)) (sourceLaplaceInvCDF 1 (3 / 4)) < 1 / 2 ∧
      cdf (laplaceMeasure 0 (1 / √2)) (sourceLaplaceInvCDF 1 (3 / 4)) ≠ 3 / 4) ∧
      (∀ σ u : ℝ, 0 < σ → u ∈ Ioo (1 / 2 : ℝ) 1 → sourceLaplaceInvCDF σ u < 0 ∧
        cdf (laplaceMeasure 0 (σ / √2)) (sourceLaplaceInvCDF σ u) < 1 / 2) := by
  have hgen : ∀ σ u : ℝ, 0 < σ → u ∈ Ioo (1 / 2 : ℝ) 1 → sourceLaplaceInvCDF σ u < 0 ∧
      cdf (laplaceMeasure 0 (σ / √2)) (sourceLaplaceInvCDF σ u) < 1 / 2 := fun σ u hσ hu ↦ by
    have hval : sourceLaplaceInvCDF σ u = √(σ ^ 2 / 2) * Real.log (1 - 2 * u) := by
      rw [sourceLaplaceInvCDF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu.1.le)]
    have hlog : Real.log (1 - 2 * u) < 0 := by
      rw [← Real.log_abs]
      exact Real.log_neg (abs_pos.mpr (by linarith [hu.1]))
        (by rw [abs_of_neg (by linarith [hu.1])]; linarith [hu.2])
    have hneg : √(σ ^ 2 / 2) * Real.log (1 - 2 * u) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hlog
    have hb : 0 < σ / √2 := by positivity
    rw [hval, cdf_laplaceMeasure_eq hb, ite_eq_left_iff.mpr (fun h ↦ absurd hneg h), sub_zero]
    have hexp : Real.exp ((√(σ ^ 2 / 2) * Real.log (1 - 2 * u)) / (σ / √2)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hneg hb)
    exact ⟨hneg, by linarith⟩
  have hw := hgen 1 (3 / 4) one_pos ⟨by norm_num, by norm_num⟩
  exact ⟨⟨⟨by norm_num, by norm_num⟩, hw.1, hw.2, by linarith⟩, hgen⟩

/-- Sharp Laplace quantile (`dist.tex:1639-1653`, `LPDF-02.png`):
`(laplaceMeasure 0 (σ/√2)).quantile` inverts the CDF, maps `Unif(0, 1)` to
`laplaceMeasure 0 (σ/√2)`, and peaks at `√2 / 2`. -/
theorem laplace_quantile_sharp {σ : ℝ} (hσ : 0 < σ) :
    (∀ u ∈ Ioo (0 : ℝ) 1, (laplaceMeasure 0 (σ / √2)).quantile u =
        (if u < 1 / 2 then √(σ ^ 2 / 2) * Real.log (2 * u)
        else -√(σ ^ 2 / 2) * Real.log (2 * (1 - u))) ∧
      cdf (laplaceMeasure 0 (σ / √2)) ((laplaceMeasure 0 (σ / √2)).quantile u) = u) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ},
        HasLaw U (uniformMeasure 0 1) P →
        HasLaw (fun ω ↦ if U ω < 1 / 2 then √(σ ^ 2 / 2) * Real.log (2 * U ω)
          else -√(σ ^ 2 / 2) * Real.log (2 * (1 - U ω))) (laplaceMeasure 0 (σ / √2)) P) ∧
      (laplacePDFReal 0 (1 / √2) 0 = √2 / 2 ∧
        0.707 < laplacePDFReal 0 (1 / √2) 0 ∧ laplacePDFReal 0 (1 / √2) 0 < 0.708) := by
  have hb : 0 < σ / √2 := by positivity
  have _ : IsProbabilityMeasure (laplaceMeasure 0 (σ / √2)) :=
    isProbabilityMeasure_laplaceMeasure hb 0
  have hbsq : √(σ ^ 2 / 2) = σ / √2 := by rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hstrict : StrictMono (cdf (laplaceMeasure 0 (σ / √2))) :=
    strictMono_cdf_of_eq_withDensity
      (by rw [laplaceMeasure_eq_withDensity]; congr 1; ext x; exact laplacePDF_eq_ofReal _ _ _)
      (measurable_laplacePDFReal _ _).aemeasurable (fun t ↦ laplacePDFReal_pos hb 0 t)
  have hq : ∀ u ∈ Ioo (0 : ℝ) 1, (laplaceMeasure 0 (σ / √2)).quantile u =
      (if u < 1 / 2 then √(σ ^ 2 / 2) * Real.log (2 * u)
      else -√(σ ^ 2 / 2) * Real.log (2 * (1 - u))) ∧
      cdf (laplaceMeasure 0 (σ / √2)) ((laplaceMeasure 0 (σ / √2)).quantile u) = u := by
    intro u hu
    have hcdf_eq : cdf (laplaceMeasure 0 (σ / √2))
        (if u < 1 / 2 then √(σ ^ 2 / 2) * Real.log (2 * u)
        else -√(σ ^ 2 / 2) * Real.log (2 * (1 - u))) = u := by
      split_ifs with hlt
      · have hx : √(σ ^ 2 / 2) * Real.log (2 * u) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (by linarith [hu.1]) (by linarith))
        rw [cdf_laplaceMeasure_eq hb, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), sub_zero, hbsq,
          mul_div_cancel_left₀ _ hb.ne', Real.exp_log (by linarith [hu.1])]; ring
      · have hx : 0 ≤ -√(σ ^ 2 / 2) * Real.log (2 * (1 - u)) :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
            (Real.log_nonpos (by linarith [hu.2]) (by linarith [not_lt.mp hlt]))
        rw [cdf_laplaceMeasure_eq hb, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx)),
          sub_zero, neg_mul, neg_neg, hbsq, mul_div_cancel_left₀ _ hb.ne',
          Real.exp_log (by linarith [hu.2])]; ring
    have hqv := Measure.quantile_eq_of_cdf_eq _ (hstrict.strictMonoOn _) hcdf_eq hu
    exact ⟨hqv, by rw [hqv, hcdf_eq]⟩
  refine ⟨hq, fun {Ω _ P _ U} hU ↦ ?_, ?_⟩
  · have h1 : ∀ᵐ x ∂uniformMeasure 0 1, x ∈ Ioo (0 : ℝ) 1 := by
      have hne1 : ∀ᵐ x ∂uniformMeasure 0 1, x ≠ 1 := by
        rw [ae_iff]; simp only [not_not]
        rw [show {a : ℝ | a = 1} = ({1} : Set ℝ) from rfl, uniformMeasure_apply,
          measure_mono_null inter_subset_left (Real.volume_singleton (a := 1)), mul_zero]
      filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1), hne1] with x hx hx1
      exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rw [← hU.map_eq] at h1
    exact (pit_theorem_two hU (ν := laplaceMeasure 0 (σ / √2))).1.congr
      (by filter_upwards [ae_of_ae_map hU.aemeasurable h1] with ω hω; exact (hq (U ω) hω).1.symm)
  · have hpk : laplacePDFReal 0 (1 / √2) 0 = √2 / 2 := by
      rw [laplacePDFReal_of_pos (by positivity), sub_zero, abs_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one]; field_simp
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp_pos : 0 < √2 / 2 := by positivity
    refine ⟨hpk, ?_, ?_⟩ <;> rw [hpk] <;> nlinarith

end MultivaluedJacobianAndPIT

end Papers.arxiv_2401_08622
