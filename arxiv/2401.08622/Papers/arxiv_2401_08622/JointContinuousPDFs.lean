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

public import PaperLib.Probability.Kernel.BivariateDensity
public import PaperLib.Probability.Kernel.ConditionalDensity
public import PaperLib.Probability.Kernel.ProcessCondDensity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Papers.arxiv_2401_08622.ContinuousDistributions
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Jointly Continuous Distributions, Conditioning, and Bayes' Rule

Formalizes `dist.tex` (lines 1666–1951; figures `JPDF-01.png`, `CPDF-02.png`, `CPDF-02-01.png`,
`CPDF-05.png`, `JMCPDF-01.png`, `PC-JPDF-01.png`, and `CPDF-06.png`) under standard Lean axioms:
joint PDFs (`def:jcrv-01`), marginals & conditional PDF/CDF (`def:cpdf-01`), standard & affine
bivariate Gaussian conditioning (with Father–Son `(69, 2, 0.3)`), triangle joint PDF (`c = 8`),
chain rule, total probability, Bayes' rule, independence, spare bulb lifetime, and all 7
arithmetic/prefactor/typo errata (`L1758, 1789, 1793, 1815, 1824, 1829, 1887, 1911, 1913`).
-/

public section

namespace Papers.arxiv_2401_08622

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

private lemma hasBivariatePDF_of_withDensity {f : ℝ → ℝ → ℝ}
    (hmeas : Measurable (Function.uncurry f)) (hnn : ∀ x y, 0 ≤ f x y) :
    HasBivariatePDF Prod.fst Prod.snd
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2))) f :=
  ⟨measurable_fst, measurable_snd, hmeas, hnn, by rw [Measure.map_id']⟩

private lemma map_snd_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | Y ω ∈ B} = ∫ y in B, ∫ x, f x y := by
  rw [show {ω | Y ω ∈ B} = Y ⁻¹' B from rfl, measureReal_def,
    ← Measure.map_apply h.measurable_right hB, ← measureReal_def, h.map_snd_eq_withDensity,
    measureReal_withDensity_ofReal (ae_of_all _ fun y ↦ integral_nonneg fun x ↦ h.nonneg x y)
      hB h.integrable_marginal_snd.integrableOn.aemeasurable]

private lemma condPDF_of_factor {f : ℝ → ℝ → ℝ} {g₁ : ℝ → ℝ} {g₂ : ℝ → ℝ → ℝ} {x : ℝ}
    (hfac : ∀ y, f x y = g₁ x * g₂ x y) (hg₂_int : Integrable (g₂ x) volume)
    (hg₂_one : ∫ y, g₂ x y = 1) (hg₁_ne : g₁ x ≠ 0) :
    Integrable (f x) volume ∧ (∫ y, f x y = g₁ x) ∧ ∀ y, condPDF f x y = g₂ x y := by
  have hf_eq : f x = fun y ↦ g₁ x * g₂ x y := funext hfac
  have hint : Integrable (f x) volume := by rw [hf_eq]; exact hg₂_int.const_mul _
  have hmx : ∫ y, f x y = g₁ x := by rw [hf_eq, integral_const_mul, hg₂_one, mul_one]
  refine ⟨hint, hmx, fun y ↦ ?_⟩
  rw [condPDF_of_integrable_of_integral_ne_zero hint (by simpa [hmx] using hg₁_ne),
    hmx, hfac y, mul_div_cancel_left₀ _ hg₁_ne]

private lemma hasLaw_gaussian_of_marginal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hm : ∀ x, ∫ y, f x y = gaussianPDFReal m v x) :
    HasLaw X (gaussianReal m v) P :=
  ⟨h.measurable_left.aemeasurable, by
    rw [h.map_fst_eq_withDensity, gaussianReal_of_var_ne_zero m hv, gaussianPDF_def]
    simp_rw [hm]⟩

private lemma condDistrib_ae_eq_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    {μX : Measure ℝ} (hmap : P.map X = μX) {m : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hcond : ∀ x y, condPDF f x y = gaussianPDFReal (m x) v y) :
    condDistrib Y X P =ᵐ[μX] fun x ↦ gaussianReal (m x) v := by
  have h1 := h.condDistrib_ae_eq_withDensity_condPDF; rw [hmap] at h1
  filter_upwards [h1] with x hx
  rw [hx, gaussianReal_of_var_ne_zero (m x) hv, gaussianPDF_def]
  congr 1; ext y; rw [hcond x y]

private lemma condDensityCDF_eq_gaussian {f : ℝ → ℝ → ℝ} {m : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hcond : ∀ x y, condPDF f x y = gaussianPDFReal (m x) v y) (x y : ℝ) :
    condDensityCDF f x y = cdf (gaussianReal (m x) v) y := by
  rw [condDensityCDF_apply]; simp_rw [hcond x]
  rw [integral_Iic_gaussianPDFReal (m x) hv y, ← cdf_gaussianReal_eq (m x) hv y]

/-! ### 1. Joint PDFs, Student Health Example, and 2D Rectangle Differentiation -/

section JointPDF

/-- Student health example (`dist.tex:1669-1682`): measurable summary `g(H, W, B, T, O)` and
planar Radon–Nikodym PDF with atomless marginals. -/
theorem student_health_joint_attribute {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H W B T O : Ω → ℝ} (hH : Measurable H) (hW : Measurable W)
    (hB : Measurable B) (hT : Measurable T) (hO : Measurable O) {g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hg : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (hXY : HasBivariatePDF X Y P f) :
    Measurable (fun ω ↦ g (H ω) (W ω) (B ω) (T ω) (O ω)) ∧
      HasPDF (fun ω ↦ (X ω, Y ω)) P volume ∧
      (∀ a : ℝ, P.real {ω | X ω = a} = 0 ∧ P.real {ω | Y ω = a} = 0) := by
  have _ := hXY.hasPDF_fst; have _ := hXY.hasPDF_snd
  exact ⟨hg.comp (hH.prodMk (hW.prodMk (hB.prodMk (hT.prodMk hO)))), hXY.hasPDF_prod, fun a ↦
    ⟨(continuousRV_hasPDF_singleton_and_intervals (P := P) (X := X)).2.1 a,
      (continuousRV_hasPDF_singleton_and_intervals (P := P) (X := Y)).2.1 a⟩⟩

/-- Joint PDF properties (`dist.tex:1684-1704`, `def:jcrv-01`): nonnegativity, unit integral,
and event probability as planar or iterated Lebesgue integral. -/
theorem joint_pdf_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    (∀ x y : ℝ, 0 ≤ f x y) ∧ (∫ p : ℝ × ℝ, f p.1 p.2 = 1) ∧
      (∫ x : ℝ, ∫ y : ℝ, f x y = 1) ∧
      (∀ B : Set (ℝ × ℝ), MeasurableSet B →
        P.real {ω | (X ω, Y ω) ∈ B} = ∫ p in B, f p.1 p.2) ∧
      (∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
        P.real {ω | X ω ∈ s ∧ Y ω ∈ t} = ∫ u in s, ∫ v in t, f u v) ∧
      (∀ a b : ℝ, P.real {ω | X ω ≤ a ∧ Y ω ≤ b} = ∫ u in Iic a, ∫ v in Iic b, f u v) := by
  refine ⟨h.nonneg, h.integral_prod_eq_one, h.iterated_integral_eq_one, fun B hB ↦ ?_,
    fun s t hs ht ↦ h.toReal_measure_prod_mem hs ht, h.toReal_measure_le_and_le⟩
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) B volume :=
    (show Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) volume from h.integrable_uncurry).integrableOn
  rw [show {ω | (X ω, Y ω) ∈ B} = (fun ω ↦ (X ω, Y ω)) ⁻¹' B from rfl, measureReal_def,
    ← Measure.map_apply (h.measurable_left.prodMk h.measurable_right) hB, ← measureReal_def,
    h.map_eq_withDensity, measureReal_withDensity_ofReal (ae_of_all _ fun p ↦ h.nonneg p.1 p.2)
      hB hint.aemeasurable]

/-- Two-dimensional Lebesgue differentiation limit (`dist.tex:1687`, `JPDF-01.png`). -/
theorem joint_pdf_rectangle_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    {x₀ y₀ : ℝ} (hfc : ContinuousAt (Function.uncurry f) (x₀, y₀)) :
    Tendsto (fun p : ℝ × ℝ ↦
        P.real {ω | X ω ∈ Icc x₀ (x₀ + p.1) ∧ Y ω ∈ Icc y₀ (y₀ + p.2)} / (p.1 * p.2))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (f x₀ y₀)) ∧
      Tendsto (fun δ : ℝ ↦
          P.real {ω | X ω ∈ Icc x₀ (x₀ + δ) ∧ Y ω ∈ Icc y₀ (y₀ + δ)} / δ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (f x₀ y₀)) := by
  have hlim : Tendsto (fun p : ℝ × ℝ ↦
      P.real {ω | X ω ∈ Icc x₀ (x₀ + p.1) ∧ Y ω ∈ Icc y₀ (y₀ + p.2)} / (p.1 * p.2))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (f x₀ y₀)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp hfc (ε / 2) (half_pos hε)
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hr) (Ioo_mem_nhdsGT hr)]
      with ⟨δ₁, δ₂⟩ ⟨⟨hδ₁, hδ₁r⟩, ⟨hδ₂, hδ₂r⟩⟩
    have hδpos : 0 < δ₁ * δ₂ := mul_pos hδ₁ hδ₂
    let R : Set (ℝ × ℝ) := Icc x₀ (x₀ + δ₁) ×ˢ Icc y₀ (y₀ + δ₂)
    have hRfin : volume R < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hRvol : volume.real R = δ₁ * δ₂ := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith)]; ring
    have hint_f : IntegrableOn (fun q : ℝ × ℝ ↦ f q.1 q.2) R volume :=
      (show Integrable (fun q : ℝ × ℝ ↦ f q.1 q.2) volume from h.integrable_uncurry).integrableOn
    have hint_c : IntegrableOn (fun _ : ℝ × ℝ ↦ f x₀ y₀) R volume := integrableOn_const hRfin.ne
    have hprob : P.real {ω | X ω ∈ Icc x₀ (x₀ + δ₁) ∧ Y ω ∈ Icc y₀ (y₀ + δ₂)} =
        ∫ q in R, f q.1 q.2 := by
      rw [measureReal_def, h.toReal_measure_prod_mem measurableSet_Icc measurableSet_Icc]
      have hp := setIntegral_prod (fun q : ℝ × ℝ ↦ f q.1 q.2)
        (by rw [← Measure.volume_eq_prod]; exact hint_f)
      rw [← Measure.volume_eq_prod] at hp; exact hp.symm
    have hdiff : ∫ q in R, (f q.1 q.2 - f x₀ y₀) =
        (∫ q in R, f q.1 q.2) - (δ₁ * δ₂) * f x₀ y₀ := by
      rw [integral_sub hint_f hint_c, setIntegral_const, smul_eq_mul, hRvol]
    have hbound : |∫ q in R, (f q.1 q.2 - f x₀ y₀)| ≤ (δ₁ * δ₂) * (ε / 2) :=
      (Real.norm_eq_abs _).symm.trans_le <| (norm_integral_le_integral_norm _).trans <|
        (setIntegral_mono_on (hint_f.sub hint_c).norm
          (integrableOn_const (C := ε / 2) hRfin.ne)
          (measurableSet_Icc.prod measurableSet_Icc)
          fun ⟨u, v⟩ ⟨⟨hxu, _⟩, ⟨hyv, _⟩⟩ ↦ by
            have hdist : dist (u, v) (x₀, y₀) < r := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
              exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith,
                by rw [abs_of_nonneg (by linarith)]; linarith⟩
            simpa [Real.norm_eq_abs, Real.dist_eq] using (hcont hdist).le).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, hRvol])
    rw [Real.dist_eq, hprob, show (∫ q in R, f q.1 q.2) / (δ₁ * δ₂) - f x₀ y₀ =
        (∫ q in R, (f q.1 q.2 - f x₀ y₀)) / (δ₁ * δ₂) by
          rw [hdiff, sub_div, mul_div_cancel_left₀ _ hδpos.ne'], abs_div, abs_of_pos hδpos]
    exact ((div_le_div_of_nonneg_right hbound hδpos.le).trans_eq
      (mul_div_cancel_left₀ _ hδpos.ne')).trans_lt (half_lt_self hε)
  exact ⟨hlim, by simpa [Function.comp_def, sq] using hlim.comp (tendsto_id.prodMk tendsto_id)⟩

end JointPDF

/-! ### 2. Marginal PDFs, Conditional PDFs, and Conditional CDF -/

section MarginalAndConditionalPDF

private lemma tendsto_setIntegral_Icc_div_nhdsGT {g : ℝ → ℝ} (hg : Integrable g volume)
    {y₀ : ℝ} (hgc : ContinuousAt g y₀) :
    Tendsto (fun δ : ℝ ↦ (∫ v in Icc y₀ (y₀ + δ), g v) / δ) (𝓝[>] (0 : ℝ)) (𝓝 (g y₀)) := by
  have h1 := intervalIntegral.integral_hasDerivAt_right (a := y₀) hg.intervalIntegrable
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hgc
  refine h1.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul, inv_mul_eq_div,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]

private lemma tendsto_setIntegral_Ioo_div_two_mul {g : ℝ → ℝ} (hg : Integrable g volume)
    {y₀ : ℝ} (hgc : ContinuousAt g y₀) :
    Tendsto (fun ε : ℝ ↦ (∫ v in Ioo (y₀ - ε) (y₀ + ε), g v) / (2 * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (g y₀)) := by
  have hL : Tendsto (fun ε : ℝ ↦ (∫ v in Icc (y₀ - ε) y₀, g v) / ε) (𝓝[>] 0) (𝓝 (g y₀)) := by
    have h1 := intervalIntegral.integral_hasDerivAt_left (b := y₀) hg.intervalIntegrable
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hgc
    have h1' : HasDerivAt (fun u ↦ ∫ x in u..y₀, g x) (-g y₀) (y₀ - 0) := by
      simpa only [sub_zero] using h1
    have h2 : HasDerivAt (fun ε : ℝ ↦ ∫ v in (y₀ - ε)..y₀, g v) (g y₀) 0 := by
      simpa [Function.comp_def] using h1'.comp 0 ((hasDerivAt_id 0).const_sub y₀)
    refine h2.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [zero_add, sub_zero, intervalIntegral.integral_same, sub_zero, smul_eq_mul, inv_mul_eq_div,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have havg := (hL.add (tendsto_setIntegral_Icc_div_nhdsGT hg hgc)).div_const 2
  rw [add_self_div_two] at havg
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsp : (∫ v in Ioo (y₀ - ε) (y₀ + ε), g v) =
      (∫ v in Icc (y₀ - ε) y₀, g v) + ∫ v in Icc y₀ (y₀ + ε), g v := by
    rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hg.integrableOn hg.integrableOn, Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  rw [hsp]; ring

/-- Marginal and conditional densities (`dist.tex:1707-1744`, `def:cpdf-01`). -/
theorem marginal_and_conditional_pdf_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    IsMarginalDensity P X (fun x ↦ ∫ y, f x y) ∧ IsMarginalDensity P Y (fun y ↦ ∫ x, f x y) ∧
      IsCondDensity P (MeasurableSpace.comap X inferInstance) Y (fun ω y ↦ condPDF f (X ω) y) ∧
      IsCondDensity P (MeasurableSpace.comap Y inferInstance) X
        (fun ω x ↦ condPDF (fun y' x' ↦ f x' y') (Y ω) x) ∧
      (∀ x : ℝ, Integrable (f x) volume → 0 < ∫ y, f x y → ∫ y, condPDF f x y = 1) ∧
      (∀ y : ℝ, Integrable (fun x ↦ f x y) volume → 0 < ∫ x, f x y →
        ∫ x, condPDF (fun y' x' ↦ f x' y') y x = 1) ∧
      (∀ᵐ x ∂(P.map X), ∫ y, condPDF f x y = 1) ∧
      (∀ᵐ y ∂(P.map Y), ∫ x, condPDF (fun y' x' ↦ f x' y') y x = 1) ∧
      (∀ᵐ x ∂(P.map X),
        condDistrib Y X P x = volume.withDensity (fun y ↦ ENNReal.ofReal (condPDF f x y))) ∧
      (∀ᵐ x ∂(P.map X), ∀ y : ℝ, (condDistrib Y X P x).real (Iic y) = condDensityCDF f x y) ∧
      (∀ᵐ y ∂(P.map Y), ∀ x : ℝ,
        (condDistrib X Y P y).real (Iic x) = condDensityCDF (fun y' x' ↦ f x' y') y x) :=
  ⟨h.isMarginalDensity_fst, h.isMarginalDensity_snd, h.isCondDensity, h.swap.isCondDensity,
    fun _ hx hp ↦ integral_condPDF_eq_one hx hp, fun _ hy hp ↦ integral_condPDF_eq_one hy hp,
    h.ae_map_integrable_and_integral_pos.mono fun _ ⟨hx, hp⟩ ↦ integral_condPDF_eq_one hx hp,
    h.swap.ae_map_integrable_and_integral_pos.mono fun _ ⟨hy, hp⟩ ↦
      integral_condPDF_eq_one hy hp, h.condDistrib_ae_eq_withDensity_condPDF,
    h.condDistrib_real_Iic_ae_eq, h.swap.condDistrib_real_Iic_ae_eq⟩

/-- Strip-ratio differentiation limits for conditional PDF (`dist.tex:1716-1719`) and
conditional CDF (`dist.tex:1799`). -/
theorem conditional_pdf_strip_and_cdf_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    {x₀ y₀ : ℝ} (hfc : ContinuousAt (Function.uncurry f) (x₀, y₀))
    (hfY_cont : ContinuousAt (fun y ↦ ∫ x, f x y) y₀)
    (hfY_int : Integrable (fun x ↦ f x y₀) volume) (hfY_pos : 0 < ∫ x, f x y₀)
    (hCDF_cont : ContinuousAt (fun y ↦ ∫ t in Iic x₀, f t y) y₀) :
    Tendsto (fun p : ℝ × ℝ ↦
        P.real {ω | X ω ∈ Icc x₀ (x₀ + p.1) ∧ Y ω ∈ Icc y₀ (y₀ + p.2)} /
          (p.1 * P.real {ω | Y ω ∈ Icc y₀ (y₀ + p.2)}))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (condPDF (fun y' x' ↦ f x' y') y₀ x₀)) ∧
      Tendsto (fun ε : ℝ ↦
          P.real {ω | X ω ≤ x₀ ∧ Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} /
            P.real {ω | Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)})
        (𝓝[>] (0 : ℝ)) (𝓝 (condDensityCDF (fun y' x' ↦ f x' y') y₀ x₀)) := by
  have hden1 : Tendsto (fun ε : ℝ ↦ P.real {ω | Y ω ∈ Icc y₀ (y₀ + ε)} / ε)
      (𝓝[>] 0) (𝓝 (∫ x, f x y₀)) :=
    (tendsto_setIntegral_Icc_div_nhdsGT h.integrable_marginal_snd hfY_cont).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε _
          rw [map_snd_measureReal h measurableSet_Icc])
  have heq1 : (fun p : ℝ × ℝ ↦
      (P.real {ω | X ω ∈ Icc x₀ (x₀ + p.1) ∧ Y ω ∈ Icc y₀ (y₀ + p.2)} / (p.1 * p.2)) /
        (P.real {ω | Y ω ∈ Icc y₀ (y₀ + p.2)} / p.2)) =ᶠ[(𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))]
      fun p : ℝ × ℝ ↦ P.real {ω | X ω ∈ Icc x₀ (x₀ + p.1) ∧ Y ω ∈ Icc y₀ (y₀ + p.2)} /
        (p.1 * P.real {ω | Y ω ∈ Icc y₀ (y₀ + p.2)}) := by
    filter_upwards [Filter.prod_mem_prod (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with ⟨δ, ε⟩ ⟨hδ, hε⟩
    have hδ0 : δ ≠ 0 := (mem_Ioi.mp hδ).ne'; have hε0 : ε ≠ 0 := (mem_Ioi.mp hε).ne'
    field_simp [hδ0, hε0]
  have hint_slice : Integrable (fun y ↦ ∫ t in Iic x₀, f t y) volume := by
    have hsw := h.swap.integrable_uncurry; rw [Measure.volume_eq_prod] at hsw
    have hind : Integrable (fun p : ℝ × ℝ ↦ (Iic x₀).indicator (fun t ↦ f t p.1) p.2)
        (volume.prod volume) := by
      have heq : (fun p : ℝ × ℝ ↦ (Iic x₀).indicator (fun t ↦ f t p.1) p.2) =
          (univ ×ˢ Iic x₀).indicator (Function.uncurry fun y x ↦ f x y) := by
        ext ⟨y, t⟩; by_cases ht : t ∈ Iic x₀ <;> simp [ht]
      refine hsw.mono' (by rw [heq]; exact (h.swap.measurable_uncurry.indicator
        (MeasurableSet.univ.prod measurableSet_Iic)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      rw [Function.uncurry_apply_pair]
      by_cases hp : p.2 ∈ Iic x₀
      · simp [hp, abs_of_nonneg (h.nonneg p.2 p.1)]
      · rw [indicator_of_notMem hp, norm_zero]; exact h.nonneg p.2 p.1
    simpa [integral_indicator measurableSet_Iic] using hind.integral_prod_left
  have hnum2 : Tendsto (fun ε : ℝ ↦
      P.real {ω | X ω ≤ x₀ ∧ Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} / (2 * ε))
      (𝓝[>] 0) (𝓝 (∫ t in Iic x₀, f t y₀)) := by
    refine (tendsto_setIntegral_Ioo_div_two_mul hint_slice hCDF_cont).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [measureReal_def, show {ω | X ω ≤ x₀ ∧ Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} =
        {ω | Y ω ∈ Ioo (y₀ - ε) (y₀ + ε) ∧ X ω ∈ Iic x₀} by ext; exact and_comm,
      h.swap.toReal_measure_prod_mem measurableSet_Ioo measurableSet_Iic]
  have hden2 : Tendsto (fun ε : ℝ ↦ P.real {ω | Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} / (2 * ε))
      (𝓝[>] 0) (𝓝 (∫ x, f x y₀)) :=
    (tendsto_setIntegral_Ioo_div_two_mul h.integrable_marginal_snd hfY_cont).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε _
          rw [map_snd_measureReal h measurableSet_Ioo])
  have heq2 : (fun ε : ℝ ↦
      (P.real {ω | X ω ≤ x₀ ∧ Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} / (2 * ε)) /
        (P.real {ω | Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} / (2 * ε))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ P.real {ω | X ω ≤ x₀ ∧ Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} /
        P.real {ω | Y ω ∈ Ioo (y₀ - ε) (y₀ + ε)} := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h2ε : (2 * ε : ℝ) ≠ 0 := by positivity
    field_simp [h2ε]
  have hcdf_eq : condDensityCDF (fun y' x' ↦ f x' y') y₀ x₀ =
      (∫ t in Iic x₀, f t y₀) / ∫ x, f x y₀ := by
    rw [condDensityCDF_apply, show (fun t ↦ condPDF (fun y' x' ↦ f x' y') y₀ t) =
      fun t ↦ f t y₀ / ∫ x, f x y₀ from
        funext (condPDF_of_integrable_of_integral_ne_zero hfY_int hfY_pos.ne'), integral_div]
  exact ⟨(((joint_pdf_rectangle_limit h hfc).1.div (hden1.comp tendsto_snd)
      hfY_pos.ne').congr' heq1).trans_eq (congrArg 𝓝
      (condPDF_of_integrable_of_integral_ne_zero (g := fun y' x' ↦ f x' y') hfY_int
        hfY_pos.ne' x₀).symm),
    ((hnum2.div hden2 hfY_pos.ne').congr' heq2).trans_eq (congrArg 𝓝 hcdf_eq.symm)⟩

end MarginalAndConditionalPDF

/-! ### 3. Standard Bivariate Gaussian and Conditioning Errata -/

section StandardBivariateGaussian

/-- Standard bivariate normal joint PDF with correlation `ρ` (`dist.tex:1749, 1806`). -/
noncomputable def stdBivariateGaussianPDF (ρ x y : ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))

/-- Definitional unfolding of `stdBivariateGaussianPDF`. -/
theorem stdBivariateGaussianPDF_def :
    stdBivariateGaussianPDF = fun ρ x y : ℝ ↦
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by rfl

/-- Pointwise evaluation of `stdBivariateGaussianPDF`. -/
@[simp]
theorem stdBivariateGaussianPDF_apply (ρ x y : ℝ) :
    stdBivariateGaussianPDF ρ x y =
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by rfl

/-- Planar probability measure associated with `stdBivariateGaussianPDF ρ`. -/
noncomputable def stdBivariateGaussianMeasure (ρ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (stdBivariateGaussianPDF ρ p.1 p.2))

/-- Definitional unfolding of `stdBivariateGaussianMeasure`. -/
theorem stdBivariateGaussianMeasure_def (ρ : ℝ) :
    stdBivariateGaussianMeasure ρ =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (stdBivariateGaussianPDF ρ p.1 p.2)) := by
  rfl

/-- Algebraic completion-of-squares factorization for `stdBivariateGaussianPDF` (`L1749-1765`). -/
theorem stdBivariateGaussian_exponent_factorization {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (1 - ρ ^ 2) = x ^ 2 + (y - ρ * x) ^ 2 / (1 - ρ ^ 2) ∧
      stdBivariateGaussianPDF ρ x y =
        gaussianPDFReal 0 1 x *
          gaussianPDFReal (ρ * x) ⟨1 - ρ ^ 2, by nlinarith [abs_lt.mp hρ]⟩ y ∧
      stdBivariateGaussianPDF ρ x y = stdBivariateGaussianPDF ρ y x := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  refine ⟨by field_simp [h1.ne']; ring, ?_, ?_⟩
  · have hpre : (2 * π * √(1 - ρ ^ 2))⁻¹ = (√(2 * π))⁻¹ * (√(2 * π * (1 - ρ ^ 2)))⁻¹ := by
      rw [← mul_inv]; congr 1
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), ← mul_assoc,
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hexp : Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) =
        Real.exp (-x ^ 2 / 2) * Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by
      rw [← Real.exp_add]; congr 1; field_simp [h1.ne']; ring
    have hg0 : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      simp [gaussianPDFReal_def]
    let v : ℝ≥0 := ⟨1 - ρ ^ 2, by nlinarith [abs_lt.mp hρ]⟩
    have hv : (v : ℝ) = 1 - ρ ^ 2 := rfl
    have hga : gaussianPDFReal (ρ * x) v y =
        (√(2 * π * (1 - ρ ^ 2)))⁻¹ * Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by
      rw [gaussianPDFReal_def, hv]
    change stdBivariateGaussianPDF ρ x y = gaussianPDFReal 0 1 x * gaussianPDFReal (ρ * x) v y
    rw [stdBivariateGaussianPDF_apply, hg0, hga, hpre, hexp]; ring
  · rw [stdBivariateGaussianPDF_apply, stdBivariateGaussianPDF_apply]; ring_nf

/-- For `|ρ| < 1`, `stdBivariateGaussianMeasure ρ` is a probability measure. -/
theorem isProbabilityMeasure_stdBivariateGaussianMeasure {ρ : ℝ} (hρ : |ρ| < 1) :
    IsProbabilityMeasure (stdBivariateGaussianMeasure ρ) := by
  let v : ℝ≥0 := ⟨1 - ρ ^ 2, by nlinarith [abs_lt.mp hρ]⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by nlinarith [abs_lt.mp hρ] : 0 < 1 - ρ ^ 2).ne'
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ stdBivariateGaussianPDF ρ p.1 p.2) := by
    simp_rw [stdBivariateGaussianPDF_apply]; fun_prop
  refine ⟨?_⟩
  rw [stdBivariateGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    Measure.volume_eq_prod, lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (stdBivariateGaussianPDF ρ x y)) =
      ENNReal.ofReal (gaussianPDFReal 0 1 x) := fun x ↦ by
    have heq : (fun y ↦ ENNReal.ofReal (stdBivariateGaussianPDF ρ x y)) = fun y ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 x) * ENNReal.ofReal (gaussianPDFReal (ρ * x) v y) := by
      ext y; rw [(stdBivariateGaussian_exponent_factorization hρ x y).2.1,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rw [heq, lintegral_const_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal,
      lintegral_gaussianPDFReal_eq_one _ hv, mul_one]
  simp_rw [hinner]; exact lintegral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Properties of the standard bivariate Gaussian (`dist.tex:1746-1784, 1803-1826`). -/
theorem stdBivariateGaussian_properties {ρ : ℝ} (hρ : |ρ| < 1) :
    have _ : IsProbabilityMeasure (stdBivariateGaussianMeasure ρ) :=
      isProbabilityMeasure_stdBivariateGaussianMeasure hρ
    let v : ℝ≥0 := ⟨1 - ρ ^ 2, by nlinarith [abs_lt.mp hρ]⟩
    v ≠ 0 ∧
      HasBivariatePDF Prod.fst Prod.snd (stdBivariateGaussianMeasure ρ)
        (stdBivariateGaussianPDF ρ) ∧
      (∀ x, ∫ y, stdBivariateGaussianPDF ρ x y = gaussianPDFReal 0 1 x) ∧
      (∀ y, ∫ x, stdBivariateGaussianPDF ρ x y = gaussianPDFReal 0 1 y) ∧
      HasLaw Prod.fst (gaussianReal 0 1) (stdBivariateGaussianMeasure ρ) ∧
      HasLaw Prod.snd (gaussianReal 0 1) (stdBivariateGaussianMeasure ρ) ∧
      (∀ x y, condPDF (stdBivariateGaussianPDF ρ) x y = gaussianPDFReal (ρ * x) v y ∧
        condPDF (stdBivariateGaussianPDF ρ) x y =
          (√(2 * π * (1 - ρ ^ 2)))⁻¹ * Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2)))) ∧
      (condDistrib Prod.snd Prod.fst (stdBivariateGaussianMeasure ρ) =ᵐ[gaussianReal 0 1]
        fun x ↦ gaussianReal (ρ * x) v) ∧
      (∀ x y, condDensityCDF (stdBivariateGaussianPDF ρ) x y =
        cdf (gaussianReal 0 1) ((y - ρ * x) / √(1 - ρ ^ 2))) := by
  have _ : IsProbabilityMeasure (stdBivariateGaussianMeasure ρ) :=
    isProbabilityMeasure_stdBivariateGaussianMeasure hρ
  intro _ v
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by nlinarith [abs_lt.mp hρ] : 0 < 1 - ρ ^ 2).ne'
  have hmeas : Measurable (Function.uncurry (stdBivariateGaussianPDF ρ)) := by
    have heq : Function.uncurry (stdBivariateGaussianPDF ρ) =
        fun p : ℝ × ℝ ↦ stdBivariateGaussianPDF ρ p.1 p.2 := rfl
    simp_rw [heq, stdBivariateGaussianPDF_apply]; fun_prop
  have hbiv : HasBivariatePDF Prod.fst Prod.snd (stdBivariateGaussianMeasure ρ)
      (stdBivariateGaussianPDF ρ) := hasBivariatePDF_of_withDensity hmeas fun x y ↦ by
    rw [(stdBivariateGaussian_exponent_factorization hρ x y).2.1]
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hcond_all : ∀ x, Integrable (stdBivariateGaussianPDF ρ x) volume ∧
      (∫ y, stdBivariateGaussianPDF ρ x y = gaussianPDFReal 0 1 x) ∧
      ∀ y, condPDF (stdBivariateGaussianPDF ρ) x y = gaussianPDFReal (ρ * x) v y := fun x ↦
    condPDF_of_factor (f := stdBivariateGaussianPDF ρ) (g₁ := gaussianPDFReal 0 1)
      (g₂ := fun x' y' ↦ gaussianPDFReal (ρ * x') v y')
      (fun y ↦ (stdBivariateGaussian_exponent_factorization hρ x y).2.1)
      (integrable_gaussianPDFReal _ _) (integral_gaussianPDFReal_eq_one _ hv)
      (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hmx : ∀ x, ∫ y, stdBivariateGaussianPDF ρ x y = gaussianPDFReal 0 1 x := fun x ↦
    (hcond_all x).2.1
  have hmy : ∀ y, ∫ x, stdBivariateGaussianPDF ρ x y = gaussianPDFReal 0 1 y := fun y ↦ by
    simp_rw [fun x ↦ (stdBivariateGaussian_exponent_factorization hρ x y).2.2]; exact hmx y
  have hlaw_x := hasLaw_gaussian_of_marginal hbiv one_ne_zero hmx
  have hlaw_y := hasLaw_gaussian_of_marginal hbiv.swap one_ne_zero hmy
  have hcond : ∀ x y, condPDF (stdBivariateGaussianPDF ρ) x y = gaussianPDFReal (ρ * x) v y :=
    fun x y ↦ (hcond_all x).2.2 y
  refine ⟨hv, hbiv, hmx, hmy, hlaw_x, hlaw_y, fun x y ↦ ⟨hcond x y, by
    rw [hcond x y, gaussianPDFReal_def]; rfl⟩,
    condDistrib_ae_eq_gaussian hbiv hlaw_x.map_eq hv hcond, fun x y ↦ ?_⟩
  rw [condDensityCDF_eq_gaussian hv hcond x y, cdf_gaussianReal_eq_cdf_zero_one (ρ * x) hv y]; rfl

/-- Erroneous conditional bivariate Gaussian PDF written in `dist.tex:1758, 1815`. -/
noncomputable def sourceBivGaussianCondPDF (ρ x y : ℝ) : ℝ :=
  (2 * π * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2)))

/-- Definitional unfolding of `sourceBivGaussianCondPDF`. -/
theorem sourceBivGaussianCondPDF_def :
    sourceBivGaussianCondPDF = fun ρ x y : ℝ ↦
      (2 * π * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by rfl

/-- Pointwise evaluation of `sourceBivGaussianCondPDF`. -/
@[simp]
theorem sourceBivGaussianCondPDF_apply (ρ x y : ℝ) :
    sourceBivGaussianCondPDF ρ x y =
      (2 * π * √(1 - ρ ^ 2))⁻¹ * Real.exp (-(y - ρ * x) ^ 2 / (2 * (1 - ρ ^ 2))) := by rfl

/-- Erratum (`dist.tex:1758, 1815`): prefactor `(2 * π * √(1 - ρ ^ 2))⁻¹` vs
`(√(2 * π * (1 - ρ ^ 2)))⁻¹`. -/
theorem bivariate_gaussian_cond_prefactor_erratum :
    (sourceBivGaussianCondPDF 0 0 0 = (2 * π)⁻¹ ∧
      condPDF (stdBivariateGaussianPDF 0) 0 0 = (√(2 * π))⁻¹ ∧
      sourceBivGaussianCondPDF 0 0 0 ≠ condPDF (stdBivariateGaussianPDF 0) 0 0) ∧
      (∫ y, sourceBivGaussianCondPDF 0 0 y = (√(2 * π))⁻¹ ∧
        (∫ y, sourceBivGaussianCondPDF 0 0 y) ≠ 1) ∧
      (∀ ρ x y : ℝ, |ρ| < 1 →
        sourceBivGaussianCondPDF ρ x y ≠ condPDF (stdBivariateGaussianPDF ρ) x y) := by
  have hgt : 1 < √(2 * π) :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have hgen : ∀ ρ x y : ℝ, |ρ| < 1 →
      sourceBivGaussianCondPDF ρ x y ≠ condPDF (stdBivariateGaussianPDF ρ) x y := by
    intro ρ x y hρ
    have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
    rw [sourceBivGaussianCondPDF_apply, ((stdBivariateGaussian_properties hρ).2.2.2.2.2.2.1 x y).2]
    intro heq
    have hsq := inv_inj.mp (mul_right_cancel₀ (Real.exp_pos _).ne' heq)
    rw [Real.sqrt_mul (by positivity)] at hsq
    have h2pi := mul_right_cancel₀ (Real.sqrt_pos.mpr h1).ne' hsq
    have : 2 * π = √(2 * π) * √(2 * π) := (Real.mul_self_sqrt (by positivity)).symm
    nlinarith
  have hstd0 := stdBivariateGaussian_properties (by norm_num : |(0 : ℝ)| < 1)
  have hint0 : ∫ y, sourceBivGaussianCondPDF 0 0 y = (√(2 * π))⁻¹ := by
    have hsc : sourceBivGaussianCondPDF 0 0 =
        fun y ↦ (√(2 * π))⁻¹ * condPDF (stdBivariateGaussianPDF 0) 0 y := by
      ext y; rw [sourceBivGaussianCondPDF_apply, (hstd0.2.2.2.2.2.2.1 0 y).2]
      simp only [sq, mul_zero, sub_zero, Real.sqrt_one, mul_one]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hunit : ∫ y, condPDF (stdBivariateGaussianPDF 0) 0 y = 1 := by
      simp_rw [fun y ↦ (hstd0.2.2.2.2.2.2.1 0 y).1]
      exact integral_gaussianPDFReal_eq_one _ hstd0.1
    rw [hsc, integral_const_mul, hunit, mul_one]
  exact ⟨⟨by simp, by rw [(hstd0.2.2.2.2.2.2.1 0 0).2]; simp, hgen 0 0 0 (by norm_num)⟩,
    ⟨hint0, by rw [hint0]; exact (inv_lt_one_of_one_lt₀ hgt).ne⟩, hgen⟩

/-- Erratum (`dist.tex:1824`): `1 - Φ((y - ρx)/√(1 - ρ²))` vs `Φ((y - ρx)/√(1 - ρ²))`. -/
theorem bivariate_gaussian_cond_cdf_erratum :
    condDensityCDF (stdBivariateGaussianPDF 0) 0 1 = cdf (gaussianReal 0 1) 1 ∧
      1 / 2 < cdf (gaussianReal 0 1) 1 ∧ 1 - cdf (gaussianReal 0 1) 1 < 1 / 2 ∧
      condDensityCDF (stdBivariateGaussianPDF 0) 0 1 ≠
        1 - cdf (gaussianReal 0 1) ((1 - 0 * 0) / √(1 - 0 ^ 2)) := by
  have hcdf := (stdBivariateGaussian_properties (by norm_num : |(0 : ℝ)| < 1)).2.2.2.2.2.2.2.2 0 1
  simp only [mul_zero, sub_zero, sq, div_one, Real.sqrt_one] at hcdf
  have hlt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) 1 := by
    rw [← cdf_gaussianReal_self 0 one_ne_zero]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one
  refine ⟨hcdf, hlt, by linarith, ?_⟩
  simp only [mul_zero, sub_zero, sq, div_one, Real.sqrt_one]; linarith

end StandardBivariateGaussian

/-! ### 4. Father–Son Height Example and Errata -/

section FatherSonHeight

/-- Joint PDF of `(μ + σX, μ + σY)` when `(X, Y)` has standard bivariate normal density `ρ`. -/
noncomputable def affineBivariateGaussianPDF (μ σ ρ s t : ℝ) : ℝ :=
  (σ ^ 2)⁻¹ * stdBivariateGaussianPDF ρ ((s - μ) / σ) ((t - μ) / σ)

/-- Definitional unfolding of `affineBivariateGaussianPDF`. -/
theorem affineBivariateGaussianPDF_def :
    affineBivariateGaussianPDF = fun μ σ ρ s t : ℝ ↦
      (σ ^ 2)⁻¹ * stdBivariateGaussianPDF ρ ((s - μ) / σ) ((t - μ) / σ) := by rfl

/-- Pointwise evaluation of `affineBivariateGaussianPDF`. -/
@[simp]
theorem affineBivariateGaussianPDF_apply (μ σ ρ s t : ℝ) :
    affineBivariateGaussianPDF μ σ ρ s t =
      (σ ^ 2)⁻¹ * stdBivariateGaussianPDF ρ ((s - μ) / σ) ((t - μ) / σ) := by rfl

private lemma lintegral_eq_mul_comp_add_const_mul {μ σ : ℝ} (hσ : 0 < σ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    (∫⁻ u : ℝ, h u) = ENNReal.ofReal σ * ∫⁻ x : ℝ, h (μ + σ * x) := by
  have h1 : (∫⁻ x : ℝ, h (μ + σ * x)) = ENNReal.ofReal σ⁻¹ * ∫⁻ u : ℝ, h u := by
    rw [← lintegral_map (f := fun y ↦ h (μ + y)) (g := fun x ↦ σ * x)
        (hh.comp (measurable_const.add measurable_id)) (measurable_const_mul σ),
      Real.map_volume_mul_left hσ.ne', abs_of_pos (inv_pos.mpr hσ), lintegral_smul_measure,
      smul_eq_mul, lintegral_add_left_eq_self h μ]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one,
    one_mul]

/-- Affine bivariate normal transformation `(S, T) = (μ + σX, μ + σY)` (`dist.tex:1786-1794`). -/
theorem affine_bivariate_normal_conditioning {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hXY : HasBivariatePDF X Y P (stdBivariateGaussianPDF ρ)) :
    let S : Ω → ℝ := fun ω ↦ μ + σ * X ω
    let T : Ω → ℝ := fun ω ↦ μ + σ * Y ω
    let v : ℝ≥0 := ⟨(1 - ρ ^ 2) * σ ^ 2,
      mul_nonneg (by nlinarith [abs_lt.mp hρ]) (sq_nonneg σ)⟩
    HasBivariatePDF S T P (affineBivariateGaussianPDF μ σ ρ) ∧
      HasLaw S (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
      HasLaw T (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
      (∀ s t : ℝ, condPDF (affineBivariateGaussianPDF μ σ ρ) s t =
        gaussianPDFReal (μ + ρ * (s - μ)) v t) ∧
      (condDistrib T S P =ᵐ[gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩]
        fun s ↦ gaussianReal (μ + ρ * (s - μ)) v) ∧
      (∀ s t : ℝ, condDensityCDF (affineBivariateGaussianPDF μ σ ρ) s t =
        cdf (gaussianReal (μ + ρ * (s - μ)) v) t) := by
  intro S T v
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos h1 (sq_pos_of_pos hσ)).ne'
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvσ : vσ ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have hvσ_coe : (vσ : ℝ) = σ ^ 2 := rfl
  have hstd := stdBivariateGaussian_properties hρ
  have hX_law := hasLaw_gaussian_of_marginal hXY one_ne_zero hstd.2.2.1
  have hY_law := hasLaw_gaussian_of_marginal hXY.swap one_ne_zero hstd.2.2.2.1
  have hS_law : HasLaw S (gaussianReal μ vσ) P := by
    convert gaussianReal_const_add (gaussianReal_const_mul hX_law σ) μ using 2
    · ring
    · apply Subtype.ext; simp [vσ]
  have hT_law : HasLaw T (gaussianReal μ vσ) P := by
    convert gaussianReal_const_add (gaussianReal_const_mul hY_law σ) μ using 2
    · ring
    · apply Subtype.ext; simp [vσ]
  have hmeas_aff : Measurable (Function.uncurry (affineBivariateGaussianPDF μ σ ρ)) := by
    have heq : Function.uncurry (affineBivariateGaussianPDF μ σ ρ) = fun q : ℝ × ℝ ↦
        (σ ^ 2)⁻¹ * Function.uncurry (stdBivariateGaussianPDF ρ) ((q.1 - μ) / σ, (q.2 - μ) / σ) :=
      rfl
    rw [heq]
    exact measurable_const.mul (hstd.2.1.measurable_uncurry.comp
      (((measurable_fst.sub measurable_const).div_const σ).prodMk
        ((measurable_snd.sub measurable_const).div_const σ)))
  have hmap_aff : Measure.map (fun ω ↦ (S ω, T ω)) P = volume.withDensity
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (affineBivariateGaussianPDF μ σ ρ q.1 q.2)) := by
    let A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (μ + σ * p.1, μ + σ * p.2)
    have hA : Measurable A := by fun_prop
    rw [show (fun ω ↦ (S ω, T ω)) = A ∘ fun ω ↦ (X ω, Y ω) from rfl,
      ← Measure.map_map hA (hXY.measurable_left.prodMk hXY.measurable_right),
      hXY.map_eq_withDensity]
    refine Measure.ext fun E hE ↦ ?_
    let G : ℝ × ℝ → ℝ≥0∞ :=
      E.indicator (fun q ↦ ENNReal.ofReal (affineBivariateGaussianPDF μ σ ρ q.1 q.2))
    have hG : Measurable G := hmeas_aff.ennreal_ofReal.indicator hE
    rw [Measure.map_apply hA hE, withDensity_apply _ (hA hE), withDensity_apply _ hE,
      ← lintegral_indicator (hA hE), ← lintegral_indicator hE, Measure.volume_eq_prod,
      lintegral_prod _ (hXY.measurable_ofReal_uncurry.indicator (hA hE)).aemeasurable,
      lintegral_prod _ hG.aemeasurable]
    have hinner : ∀ u : ℝ, (∫⁻ v : ℝ, G (u, v)) = ENNReal.ofReal σ * ∫⁻ y : ℝ, G (u, μ + σ * y) :=
      fun u ↦ lintegral_eq_mul_comp_add_const_mul (μ := μ) hσ (hG.comp measurable_prodMk_left)
    simp_rw [hinner]
    have hm1 : Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ, G (x, μ + σ * y)) := by
      simpa using (hG.comp (measurable_fst.prodMk
        (measurable_const.add (measurable_const.mul measurable_snd)))).lintegral_prod_right'
    rw [lintegral_const_mul _ hm1, lintegral_eq_mul_comp_add_const_mul (μ := μ) hσ hm1]
    have hswap : (∫⁻ x : ℝ, ∫⁻ y : ℝ, G (μ + σ * x, μ + σ * y)) =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (σ ^ 2)⁻¹ *
          (A ⁻¹' E).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (stdBivariateGaussianPDF ρ p.1 p.2))
            (x, y) := by
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      by_cases hm : (x, y) ∈ A ⁻¹' E
      · simp only [G, indicator_of_mem hm, indicator_of_mem (show A (x, y) ∈ E from hm), A,
          affineBivariateGaussianPDF_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne',
          ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg σ))]
      · rw [indicator_of_notMem hm, mul_zero]
        dsimp only [G]
        rw [indicator_of_notMem (show A (x, y) ∉ E from hm)]
    rw [hswap]
    have hpull : ∀ x : ℝ,
        (∫⁻ y : ℝ, ENNReal.ofReal (σ ^ 2)⁻¹ *
          (A ⁻¹' E).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (stdBivariateGaussianPDF ρ p.1 p.2))
            (x, y)) =
        ENNReal.ofReal (σ ^ 2)⁻¹ * ∫⁻ y : ℝ,
          (A ⁻¹' E).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (stdBivariateGaussianPDF ρ p.1 p.2))
            (x, y) :=
      fun x ↦ lintegral_const_mul _
        ((hXY.measurable_ofReal_uncurry.indicator (hA hE)).comp measurable_prodMk_left)
    simp_rw [hpull]
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right'
        (hXY.measurable_ofReal_uncurry.indicator (hA hE))),
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le,
      ← ENNReal.ofReal_mul (mul_nonneg hσ.le hσ.le),
      show σ * σ * (σ ^ 2)⁻¹ = 1 by field_simp [hσ.ne'], ENNReal.ofReal_one, one_mul]
  have hbiv_aff : HasBivariatePDF S T P (affineBivariateGaussianPDF μ σ ρ) :=
    ⟨measurable_const.add (measurable_const.mul hXY.measurable_left),
      measurable_const.add (measurable_const.mul hXY.measurable_right), hmeas_aff,
      fun s t ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) (hstd.2.1.nonneg _ _), hmap_aff⟩
  have hfac_aff : ∀ s t : ℝ, affineBivariateGaussianPDF μ σ ρ s t =
      gaussianPDFReal μ vσ s * gaussianPDFReal (μ + ρ * (s - μ)) v t := by
    have hscale : ∀ m (w : ℝ≥0) z, σ⁻¹ * gaussianPDFReal m w ((z - μ) / σ) =
        gaussianPDFReal (μ + σ * m) (w * vσ) z := fun m w z ↦ by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      have hp1 : σ * √(2 * π * (w : ℝ)) = √(2 * π * ↑(w * vσ)) := by
        rw [← Real.sqrt_sq hσ.le, ← Real.sqrt_mul (sq_nonneg σ), NNReal.coe_mul, hvσ_coe]
        congr 1; ring
      have he1 : -((z - μ) / σ - m) ^ 2 / (2 * (w : ℝ)) =
          -(z - (μ + σ * m)) ^ 2 / (2 * ↑(w * vσ)) := by
        rw [NNReal.coe_mul, hvσ_coe]; field_simp [hσ.ne']; ring
      rw [← mul_assoc, ← mul_inv, hp1, he1]
    intro s t
    rw [affineBivariateGaussianPDF_apply,
      (stdBivariateGaussian_exponent_factorization hρ ((s - μ) / σ) ((t - μ) / σ)).2.1]
    have h1' := hscale 0 1 s; simp only [mul_zero, add_zero, one_mul] at h1'
    let wρ : ℝ≥0 := ⟨1 - ρ ^ 2, h1.le⟩
    have hwρ : wρ * vσ = v := by apply Subtype.ext; change (1 - ρ ^ 2) * σ ^ 2 = _; rfl
    have h2' := hscale (ρ * ((s - μ) / σ)) wρ t
    rw [show μ + σ * (ρ * ((s - μ) / σ)) = μ + ρ * (s - μ) by field_simp [hσ.ne'], hwρ] at h2'
    rw [← h1', ← h2']; ring
  have hcond : ∀ s t : ℝ, condPDF (affineBivariateGaussianPDF μ σ ρ) s t =
      gaussianPDFReal (μ + ρ * (s - μ)) v t := fun s t ↦
    (condPDF_of_factor (f := affineBivariateGaussianPDF μ σ ρ)
      (g₁ := gaussianPDFReal μ vσ)
      (g₂ := fun s' t' ↦ gaussianPDFReal (μ + ρ * (s' - μ)) v t')
      (hfac_aff s) (integrable_gaussianPDFReal _ _) (integral_gaussianPDFReal_eq_one _ hv)
      (gaussianPDFReal_pos _ _ s hvσ).ne').2.2 t
  exact ⟨hbiv_aff, hS_law, hT_law, hcond,
    condDistrib_ae_eq_gaussian hbiv_aff hS_law.map_eq hv hcond,
    condDensityCDF_eq_gaussian hv hcond⟩

/-- Father–son height example (`dist.tex:1786-1794`) and its arithmetic errata (`L1789, 1793`). -/
theorem father_son_height_example_and_errata {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : HasBivariatePDF X Y P (stdBivariateGaussianPDF (3 / 10))) :
    let S : Ω → ℝ := fun ω ↦ 69 + 2 * X ω
    let T : Ω → ℝ := fun ω ↦ 69 + 2 * Y ω
    let vCond : ℝ≥0 := ⟨364 / 100, by norm_num⟩
    (((74 : ℝ) - 69) / 2 = 5 / 2 ∧ (23 / 10 : ℝ) ≠ 5 / 2) ∧
      ((69 : ℝ) + 2 * ((5 / 2) * (3 / 10)) = 705 / 10 ∧
        (69 : ℝ) + (5 / 2) * (3 / 10) = 6975 / 100 ∧ (6975 / 100 : ℝ) ≠ 705 / 10) ∧
      (∀ t : ℝ, condPDF (affineBivariateGaussianPDF 69 2 (3 / 10)) 74 t =
        gaussianPDFReal (705 / 10) vCond t) ∧
      (condDistrib T S P =ᵐ[gaussianReal 69 ⟨4, by norm_num⟩]
        fun s ↦ gaussianReal (69 + (3 / 10) * (s - 69)) vCond) := by
  intro S T vCond
  have haff := affine_bivariate_normal_conditioning (by norm_num : |(3 / 10 : ℝ)| < 1)
    69 two_pos hXY
  have hv : (⟨(1 - (3 / 10 : ℝ) ^ 2) * 2 ^ 2, by norm_num⟩ : ℝ≥0) = vCond := by ext; norm_num
  have hs : (⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩ : ℝ≥0) = ⟨4, by norm_num⟩ := by ext; norm_num
  have hdist := haff.2.2.2.2.1; dsimp only at haff hdist; rw [hs, hv] at hdist
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩, fun t ↦ by
    rw [haff.2.2.2.1 74 t, show (69 : ℝ) + 3 / 10 * (74 - 69) = 705 / 10 by norm_num, hv], hdist⟩

end FatherSonHeight

/-! ### 5. Triangle Joint PDF, Marginals, and Uniform Erratum -/

section TrianglePDF

/-- Triangle joint PDF `c * x * y` on `{0 ≤ y ≤ x ≤ 1}` (`dist.tex:1830-1835`). -/
noncomputable def triangleJointPDF (c x y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 then c * x * y else 0

/-- Definitional unfolding of `triangleJointPDF`. -/
theorem triangleJointPDF_def :
    triangleJointPDF = fun c x y : ℝ ↦ if 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 then c * x * y else 0 := by rfl

/-- Pointwise evaluation of `triangleJointPDF`. -/
@[simp]
theorem triangleJointPDF_apply (c x y : ℝ) :
    triangleJointPDF c x y = if 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 then c * x * y else 0 := by rfl

/-- Probability measure on `ℝ × ℝ` with joint PDF `triangleJointPDF 8`. -/
noncomputable def triangleJointMeasure : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (triangleJointPDF 8 p.1 p.2))

/-- Definitional unfolding of `triangleJointMeasure`. -/
theorem triangleJointMeasure_def :
    triangleJointMeasure =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (triangleJointPDF 8 p.1 p.2)) := by rfl

private lemma triangleJointPDF_nonneg8 (x y : ℝ) : 0 ≤ triangleJointPDF 8 x y := by
  rw [triangleJointPDF_apply]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (by norm_num) (h.1.trans h.2.1)) h.1
  · exact le_rfl

private lemma measurable_triangleJointPDF (c : ℝ) :
    Measurable (Function.uncurry (triangleJointPDF c)) := by
  have heq : Function.uncurry (triangleJointPDF c) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}.indicator (fun p ↦ c * p.1 * p.2) := by
    ext ⟨x, y⟩; simp [triangleJointPDF_apply, Set.indicator]
  have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  rw [heq]; exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ c * p.1 * p.2).indicator hs

private lemma integrable_triangleJointPDF (c : ℝ) :
    Integrable (Function.uncurry (triangleJointPDF c)) (volume : Measure (ℝ × ℝ)) := by
  refine ((integrableOn_const (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne (C := |c|)).integrable_indicator
    (measurableSet_Icc.prod measurableSet_Icc)).mono'
    (measurable_triangleJointPDF c).aestronglyMeasurable (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  by_cases hp : (x, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hp, Function.uncurry_apply_pair, triangleJointPDF_apply]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.1.trans h.2.1), abs_of_nonneg h.1]
      calc |c| * x * y ≤ |c| * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg c))
            (h.2.1.trans h.2.2) h.1 (mul_nonneg (abs_nonneg c) zero_le_one)
        _ = |c| := by ring
    · simp
  · have hz : triangleJointPDF c x y = 0 := by
      rw [triangleJointPDF_apply, ite_eq_right_iff]
      intro h; exact False.elim (hp ⟨⟨h.1.trans h.2.1, h.2.2⟩, ⟨h.1, h.2.1.trans h.2.2⟩⟩)
    rw [indicator_of_notMem hp, Function.uncurry_apply_pair, hz, norm_zero]

private lemma triangle_wedge_integral (c : ℝ) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc 0 (k * x), triangleJointPDF c x y = c * k ^ 2 / 8 := by
  have hinner : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ y in Icc 0 (k * x), triangleJointPDF c x y = (c * k ^ 2 / 2) * x ^ 3 := fun x hx ↦ by
    have hcongr : EqOn (triangleJointPDF c x) (fun y ↦ (c * x) * y) (Icc 0 (k * x)) := fun y hy ↦ by
      rw [triangleJointPDF_apply, ite_eq_left_iff.mpr]
      exact fun hn ↦ False.elim (hn ⟨hy.1, hy.2.trans (mul_le_of_le_one_left hx.1 hk1), hx.2⟩)
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (mul_nonneg hk0 hx.1), intervalIntegral.integral_const_mul,
      integral_id]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num; ring

private lemma triangle_total_integral (c : ℝ) :
    ∫ p : ℝ × ℝ, triangleJointPDF c p.1 p.2 = c / 8 := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ triangleJointPDF c p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_triangleJointPDF c
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have houter : (fun x : ℝ ↦ ∫ y, triangleJointPDF c x y) =
      (Icc (0 : ℝ) 1).indicator (fun x ↦ ∫ y in Icc 0 x, triangleJointPDF c x y) := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
      congr 1; ext y; by_cases hy : y ∈ Icc 0 x
      · simp [hy]
      · rw [indicator_of_notMem hy, triangleJointPDF_apply, ite_eq_right_iff]
        intro ⟨h0, hxy, _⟩; exact False.elim (hy ⟨h0, hxy⟩)
    · rw [indicator_of_notMem hx]
      have hz : ∀ y, triangleJointPDF c x y = 0 := fun y ↦ by
        rw [triangleJointPDF_apply, ite_eq_right_iff]
        intro ⟨h0, hxy, hx1⟩; exact False.elim (hx ⟨h0.trans hxy, hx1⟩)
      rw [show (fun y ↦ triangleJointPDF c x y) = fun _ ↦ 0 from funext hz, integral_zero]
  rw [houter, integral_indicator measurableSet_Icc]
  simpa using triangle_wedge_integral c zero_le_one le_rfl

/-- `triangleJointMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureTriangleJointMeasure : IsProbabilityMeasure triangleJointMeasure :=
  ⟨by
    have hint : Integrable (fun p : ℝ × ℝ ↦ triangleJointPDF 8 p.1 p.2) volume :=
      integrable_triangleJointPDF 8
    rw [triangleJointMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun p ↦ triangleJointPDF_nonneg8 p.1 p.2),
      triangle_total_integral 8]
    norm_num⟩

/-- Triangle joint PDF example (`dist.tex:1828-1859`, `PC-JPDF-01.png`). -/
theorem triangle_joint_pdf_properties :
    (∀ c : ℝ, ∫ p : ℝ × ℝ, triangleJointPDF c p.1 p.2 = c / 8) ∧
      IsProbabilityMeasure triangleJointMeasure ∧
      HasBivariatePDF Prod.fst Prod.snd triangleJointMeasure (triangleJointPDF 8) ∧
      (∀ k ∈ Icc (0 : ℝ) 1,
        triangleJointMeasure.real {p : ℝ × ℝ | p.2 ≤ k * p.1} = k ^ 2) ∧
      triangleJointMeasure.real {p : ℝ × ℝ | p.2 ≤ p.1 / 2} = 1 / 4 ∧
      triangleJointMeasure.real {p : ℝ × ℝ | p.2 ≤ p.1 / 4} = 1 / 16 ∧
      (∀ x : ℝ, ∫ y : ℝ, triangleJointPDF 8 x y =
        if x ∈ Icc (0 : ℝ) 1 then 4 * x ^ 3 else 0) ∧
      (∀ y : ℝ, ∫ x : ℝ, triangleJointPDF 8 x y =
        if y ∈ Icc (0 : ℝ) 1 then 4 * y * (1 - y ^ 2) else 0) := by
  have hbiv := hasBivariatePDF_of_withDensity (measurable_triangleJointPDF 8)
    triangleJointPDF_nonneg8
  have hwedge : ∀ k ∈ Icc (0 : ℝ) 1,
      triangleJointMeasure.real {p : ℝ × ℝ | p.2 ≤ k * p.1} = k ^ 2 := by
    intro k ⟨hk0, hk1⟩
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ k * p.1}
    have hE : MeasurableSet E :=
      measurableSet_le measurable_snd (measurable_const.mul measurable_fst)
    have hint : Integrable (fun p : ℝ × ℝ ↦ triangleJointPDF 8 p.1 p.2) volume :=
      integrable_triangleJointPDF 8
    rw [measureReal_def, triangleJointMeasure_def, ← measureReal_def,
      measureReal_withDensity_ofReal (ae_of_all _ fun p ↦ triangleJointPDF_nonneg8 p.1 p.2) hE
        hint.integrableOn.aemeasurable,
      ← integral_indicator hE, Measure.volume_eq_prod, integral_prod _ (hint.indicator hE)]
    have hsplit : (fun x : ℝ ↦ ∫ y : ℝ,
        E.indicator (fun p : ℝ × ℝ ↦ triangleJointPDF 8 p.1 p.2) (x, y)) =
        (Icc (0 : ℝ) 1).indicator (fun x ↦ ∫ y in Icc 0 (k * x), triangleJointPDF 8 x y) := by
      ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Icc]
        congr 1; ext y; by_cases hyE : y ≤ k * x <;> by_cases hyI : y ∈ Icc 0 (k * x)
        · simp [E, hyE, hyI]
        · rw [indicator_of_mem (show (x, y) ∈ E from hyE), indicator_of_notMem hyI,
            triangleJointPDF_apply, ite_eq_right_iff]
          intro h; exact False.elim (hyI ⟨h.1, hyE⟩)
        · exact False.elim (hyE hyI.2)
        · simp [E, hyE, hyI]
      · rw [indicator_of_notMem hx]
        have hz : ∀ y, E.indicator (fun p : ℝ × ℝ ↦ triangleJointPDF 8 p.1 p.2) (x, y) = 0 := by
          intro y; by_cases hyE : (x, y) ∈ E
          · rw [indicator_of_mem hyE, triangleJointPDF_apply, ite_eq_right_iff]
            intro ⟨h0, hxy, hx1⟩; exact False.elim (hx ⟨h0.trans hxy, hx1⟩)
          · rw [indicator_of_notMem hyE]
        rw [show (fun y ↦ E.indicator (fun p : ℝ × ℝ ↦ triangleJointPDF 8 p.1 p.2) (x, y)) =
          fun _ ↦ 0 from funext hz, integral_zero]
    rw [hsplit, integral_indicator measurableSet_Icc, triangle_wedge_integral 8 hk0 hk1]; ring
  have hmx : ∀ x : ℝ, ∫ y : ℝ, triangleJointPDF 8 x y =
      if x ∈ Icc (0 : ℝ) 1 then 4 * x ^ 3 else 0 := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]
      have heq : triangleJointPDF 8 x = (Icc 0 x).indicator (fun y ↦ 8 * x * y) := by
        ext y; by_cases hy : y ∈ Icc 0 x
        · simp [triangleJointPDF_apply, hy.1, hy.2, hx.2]
        · rw [indicator_of_notMem hy, triangleJointPDF_apply, ite_eq_right_iff]
          intro ⟨h0, hxy, _⟩; exact False.elim (hy ⟨h0, hxy⟩)
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_const_mul, integral_id]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]
      have hz : ∀ y, triangleJointPDF 8 x y = 0 := fun y ↦ by
        rw [triangleJointPDF_apply, ite_eq_right_iff]
        intro ⟨h0, hxy, hx1⟩; exact False.elim (hx ⟨h0.trans hxy, hx1⟩)
      rw [show triangleJointPDF 8 x = fun _ ↦ 0 from funext hz, integral_zero]
  have hmy : ∀ y : ℝ, ∫ x : ℝ, triangleJointPDF 8 x y =
      if y ∈ Icc (0 : ℝ) 1 then 4 * y * (1 - y ^ 2) else 0 := fun y ↦ by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]
      have heq : (fun x ↦ triangleJointPDF 8 x y) = (Icc y 1).indicator (fun x ↦ 8 * y * x) := by
        ext x; by_cases hx : x ∈ Icc y 1
        · simp [triangleJointPDF_apply, hx.1, hx.2, hy.1]; ring
        · rw [indicator_of_notMem hx, triangleJointPDF_apply, ite_eq_right_iff]
          intro ⟨_, hxy, hx1⟩; exact False.elim (hx ⟨hxy, hx1⟩)
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_const_mul, integral_id]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)]
      have hz : ∀ x, triangleJointPDF 8 x y = 0 := fun x ↦ by
        rw [triangleJointPDF_apply, ite_eq_right_iff]
        intro ⟨h0, hxy, hx1⟩; exact False.elim (hy ⟨h0, hxy.trans hx1⟩)
      rw [show (fun x ↦ triangleJointPDF 8 x y) = fun _ ↦ 0 from funext hz, integral_zero]
  exact ⟨triangle_total_integral, inferInstance, hbiv, hwedge,
    by have h := hwedge (1 / 2) ⟨by norm_num, by norm_num⟩; norm_num at h
       simpa [div_eq_mul_inv, mul_comm] using h,
    by have h := hwedge (1 / 4) ⟨by norm_num, by norm_num⟩; norm_num at h
       simpa [div_eq_mul_inv, mul_comm] using h,
    hmx, hmy⟩

/-- Erratum (`dist.tex:1829`): marginals of `triangleJointMeasure` are `4x³` and `4y(1 - y²)`,
not `U(0, 1)`. -/
theorem triangle_marginal_uniform_erratum :
    ((∫ y, triangleJointPDF 8 (1 / 2) y) = 1 / 2 ∧
      (∫ y, triangleJointPDF 8 (1 / 2) y) ≠ uniformPDFReal 0 1 (1 / 2)) ∧
      ((∫ x, triangleJointPDF 8 x (1 / 2)) = 3 / 2 ∧
        (∫ x, triangleJointPDF 8 x (1 / 2)) ≠ uniformPDFReal 0 1 (1 / 2)) ∧
      triangleJointMeasure.map Prod.fst ≠ uniformMeasure 0 1 ∧
      triangleJointMeasure.map Prod.snd ≠ uniformMeasure 0 1 := by
  have ht := triangle_joint_pdf_properties
  have hm1 : ∫ y, triangleJointPDF 8 (1 / 2) y = 1 / 2 := by
    rw [ht.2.2.2.2.2.2.1 (1 / 2)]; norm_num
  have hm2 : ∫ x, triangleJointPDF 8 x (1 / 2) = 3 / 2 := by
    rw [ht.2.2.2.2.2.2.2 (1 / 2)]; norm_num
  have hu : uniformPDFReal 0 1 (1 / 2) = 1 := by
    rw [uniformPDFReal_of_mem ⟨by norm_num, by norm_num⟩]; norm_num
  have hu_half : (uniformMeasure 0 1).real (Icc 0 (1 / 2)) = 1 / 2 := by
    rw [((uniform_distribution_properties zero_lt_one).2.2.2.1 0 (1 / 2)
      le_rfl (by norm_num) (by norm_num)).1]; norm_num
  have hf_half : (triangleJointMeasure.map Prod.fst).real (Icc 0 (1 / 2)) = 1 / 16 := by
    rw [ht.2.2.1.map_fst_eq_withDensity, measureReal_withDensity_ofReal
      (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ ht.2.2.1.nonneg x y) measurableSet_Icc
      ht.2.2.1.integrable_marginal_fst.integrableOn.aemeasurable]
    have hcongr : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∫ y, triangleJointPDF 8 x y = 4 * x ^ 3 :=
      fun x hx ↦ by rw [ht.2.2.2.2.2.2.1 x,
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨hx.1, hx.2.trans (by norm_num)⟩)]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hs_half : (triangleJointMeasure.map Prod.snd).real (Icc 0 (1 / 2)) = 7 / 16 := by
    rw [ht.2.2.1.map_snd_eq_withDensity, measureReal_withDensity_ofReal
      (ae_of_all _ fun y ↦ integral_nonneg fun x ↦ ht.2.2.1.nonneg x y) measurableSet_Icc
      ht.2.2.1.integrable_marginal_snd.integrableOn.aemeasurable]
    have hcongr : ∀ y ∈ Icc (0 : ℝ) (1 / 2),
        ∫ x, triangleJointPDF 8 x y = 4 * y - 4 * y ^ 3 := fun y hy ↦ by
      rw [ht.2.2.2.2.2.2.2 y,
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨hy.1, hy.2.trans (by norm_num)⟩)]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2))
        (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]; norm_num
  exact ⟨⟨hm1, by rw [hm1, hu]; norm_num⟩, ⟨hm2, by rw [hm2, hu]; norm_num⟩,
    fun h ↦ by rw [h, hu_half] at hf_half; norm_num at hf_half,
    fun h ↦ by rw [h, hu_half] at hs_half; norm_num at hs_half⟩

end TrianglePDF

/-! ### 6. Chain Rule, Total Probability, Continuous Bayes' Rule, and Independence -/

section ChainBayesIndependence

/-- Chain rule for joint PDF (`dist.tex:1861-1867`). -/
theorem joint_pdf_chain_rule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    (∀ x y : ℝ, Integrable (f x) volume → ∫ u, f x u ≠ 0 →
        f x y = (∫ u, f x u) * condPDF f x y) ∧
      (∀ x y : ℝ, Integrable (fun v ↦ f v y) volume → ∫ v, f v y ≠ 0 →
        f x y = (∫ v, f v y) * condPDF (fun y' x' ↦ f x' y') y x) ∧
      (∀ᵐ ω ∂P, f (X ω) (Y ω) = (∫ u, f (X ω) u) * condPDF f (X ω) (Y ω)) ∧
      (∀ᵐ ω ∂P, f (X ω) (Y ω) =
        (∫ v, f v (Y ω)) * condPDF (fun y' x' ↦ f x' y') (Y ω) (X ω)) := by
  refine ⟨fun x y hx hne ↦ by
      rw [condPDF_of_integrable_of_integral_ne_zero hx hne, mul_div_cancel₀ _ hne],
    fun x y hy hne ↦ by
      rw [condPDF_of_integrable_of_integral_ne_zero hy hne, mul_div_cancel₀ _ hne],
    ?_, ?_⟩
  · filter_upwards [ae_of_ae_map h.measurable_left.aemeasurable
        h.ae_map_integrable_and_integral_pos] with ω ⟨h1, h2⟩
    rw [condPDF_of_integrable_of_integral_ne_zero h1 h2.ne', mul_div_cancel₀ _ h2.ne']
  · filter_upwards [ae_of_ae_map h.measurable_right.aemeasurable
        h.swap.ae_map_integrable_and_integral_pos] with ω ⟨h1, h2⟩
    rw [condPDF_of_integrable_of_integral_ne_zero h1 h2.ne', mul_div_cancel₀ _ h2.ne']

/-- Continuous law of total probability (`dist.tex:1899-1904`). -/
theorem continuous_total_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    (∀ {A : Set ℝ}, MeasurableSet A →
        P.real (Y ⁻¹' A) = ∫ x, (condDistrib Y X P x).real A * (∫ u, f x u) ∧
          P.real (Y ⁻¹' A) = ∫ x, (∫ y in A, condPDF f x y) * (∫ u, f x u) ∧
          P.real (Y ⁻¹' A) = ∫ x, ∫ y in A, f x y) ∧
      (∀ y : ℝ, (∀ x, Integrable (f x) volume ∧ (∫ u, f x u = 0 → f x y = 0)) →
        ∫ x, (∫ u, f x u) * condPDF f x y = ∫ x, f x y) ∧
      (∀ᵐ y ∂(volume : Measure ℝ), ∫ x, (∫ u, f x u) * condPDF f x y = ∫ x, f x y) := by
  refine ⟨fun {A} hA ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · have hP_eq : P.real (Y ⁻¹' A) = ∫ x, ∫ y in A, f x y := by
      have h1 := h.toReal_measure_prod_mem MeasurableSet.univ hA
      simp only [mem_univ, true_and, setIntegral_univ] at h1
      rw [measureReal_def]; exact h1
    have hint_rhs : (fun x ↦ (∫ y in A, condPDF f x y) * (∫ u, f x u)) =ᵐ[volume]
        fun x ↦ ∫ y in A, f x y := by
      filter_upwards [h.ae_integrable_right] with x hx
      by_cases h0 : ∫ u, f x u = 0
      · have hae0 : f x =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (h.nonneg x) hx).mp h0
        rw [h0, mul_zero, setIntegral_congr_ae hA (hae0.mono fun y hy _ ↦ by simpa using hy),
          integral_zero]
      · simp_rw [condPDF_of_integrable_of_integral_ne_zero hx h0]
        rw [integral_div, div_mul_cancel₀ _ h0]
    have hcond_eq : (fun x ↦ (condDistrib Y X P x).real A * (∫ u, f x u)) =ᵐ[volume]
        fun x ↦ (∫ y in A, condPDF f x y) * (∫ u, f x u) := by
      have hae := h.condDistrib_real_ae_eq
      rw [h.map_fst_eq_withDensity, ae_withDensity_iff'
        h.integrable_marginal_fst.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at hae
      filter_upwards [hae] with x hx
      by_cases h0 : ∫ u, f x u = 0
      · simp [h0]
      · have hpos : ENNReal.ofReal (∫ u, f x u) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero]
          exact not_le.mpr (lt_of_le_of_ne (integral_nonneg (h.nonneg x)) (Ne.symm h0))
        rw [hx hpos hA]
    exact ⟨hP_eq.trans (integral_congr_ae (hcond_eq.trans hint_rhs).symm),
      hP_eq.trans (integral_congr_ae hint_rhs.symm), hP_eq⟩
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; by_cases h0 : ∫ u, f x u = 0
    · rw [h0, zero_mul, (hy x).2 h0]
    · rw [condPDF_of_integrable_of_integral_ne_zero (hy x).1 h0, mul_div_cancel₀ _ h0]
  · let mX : ℝ → ℝ := fun x ↦ (∫⁻ u : ℝ, ENNReal.ofReal (f x u)).toReal
    have hmX : Measurable mX :=
      (Measurable.lintegral_prod_right' h.measurable_ofReal_uncurry).ennreal_toReal
    have hmX_ae : ∀ᵐ x ∂volume, mX x = ∫ u, f x u := by
      filter_upwards [h.ae_integrable_right] with x hx
      dsimp only [mX]
      rw [← ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall (h.nonneg x)),
        ENNReal.toReal_ofReal (integral_nonneg (h.nonneg x))]
    have hp_meas :
        MeasurableSet {p : ℝ × ℝ | mX p.1 * regularizedCondDensity f p.1 p.2 = f p.1 p.2} :=
      measurableSet_eq_fun
        ((hmX.comp measurable_fst).mul (measurable_uncurry_regularizedCondDensity f))
        h.measurable_uncurry
    have hxy_ae : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, mX x * regularizedCondDensity f x y = f x y := by
      filter_upwards [h.ae_integrable_right, hmX_ae] with x hx hmx
      by_cases h0 : ∫ u, f x u = 0
      · filter_upwards [(integral_eq_zero_iff_of_nonneg (h.nonneg x) hx).mp h0] with y hy
        simp [hmx, h0, hy]
      · have hpos : 0 < ∫ u, f x u := lt_of_le_of_ne (integral_nonneg (h.nonneg x)) (Ne.symm h0)
        have hmax : ∀ t, max (f x t) 0 = f x t := fun t ↦ max_eq_left (h.nonneg x t)
        filter_upwards with y
        rw [hmx, regularizedCondDensity_of_measurable_of_integrable_of_pos h.measurable_uncurry
          (by simpa [hmax] using hx) (by simpa [hmax] using hpos)]
        simp [hmax, mul_div_cancel₀ _ h0]
    filter_upwards [(Measure.ae_ae_comm hp_meas).mp hxy_ae] with y hy
    have hslice_eq : (fun x ↦ (∫ u, f x u) * condPDF f x y) =ᵐ[volume]
        fun x ↦ mX x * regularizedCondDensity f x y := by
      filter_upwards [h.ae_integrable_right, hmX_ae] with x hx hmx
      rw [hmx]
      by_cases h0 : ∫ u, f x u = 0
      · simp [h0]
      · have hpos : 0 < ∫ u, f x u := lt_of_le_of_ne (integral_nonneg (h.nonneg x)) (Ne.symm h0)
        have hmax : ∀ t, max (f x t) 0 = f x t := fun t ↦ max_eq_left (h.nonneg x t)
        rw [condPDF_of_integrable_of_integral_ne_zero hx h0,
          regularizedCondDensity_of_measurable_of_integrable_of_pos h.measurable_uncurry
            (by simpa [hmax] using hx) (by simpa [hmax] using hpos)]
        simp [hmax]
    exact integral_congr_ae (hslice_eq.trans hy)

/-- Continuous Bayes' rule (`dist.tex:1907-1914`). -/
theorem continuous_bayes_rule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) {x y : ℝ}
    (hx_int : Integrable (f x) volume) (hx_ne : ∫ u, f x u ≠ 0)
    (hy_int : Integrable (fun v ↦ f v y) volume) (hy_ne : ∫ v, f v y ≠ 0)
    (hy_slice : ∀ u, Integrable (f u) volume ∧ (∫ t, f u t = 0 → f u y = 0)) :
    condPDF (fun y' x' ↦ f x' y') y x = ((∫ u, f x u) * condPDF f x y) / (∫ v, f v y) ∧
      condPDF (fun y' x' ↦ f x' y') y x =
        ((∫ u, f x u) * condPDF f x y) / ∫ u, (∫ t, f u t) * condPDF f u y := by
  have h1 : condPDF (fun y' x' ↦ f x' y') y x = ((∫ u, f x u) * condPDF f x y) / (∫ v, f v y) := by
    rw [condPDF_of_integrable_of_integral_ne_zero hy_int hy_ne,
      (joint_pdf_chain_rule h).1 x y hx_int hx_ne]
  exact ⟨h1, by rw [h1, (continuous_total_probability h).2.1 y hy_slice]⟩

/-- Erratum (`dist.tex:1911, 1913`): continuous Bayes denominator uses `∫` over `ℝ`, not `\sum`. -/
theorem continuous_bayes_sum_typo_erratum :
    let g : ℝ → ℝ := fun x ↦ (∫ t, unitSquarePDF x t) * condPDF unitSquarePDF x (1 / 2)
    (∫ x : ℝ, g x = 1) ∧ (∑ x ∈ ({0, 1} : Finset ℝ), g x = 2 ∧ ∑ x ∈ ({0, 1} : Finset ℝ), g x ≠ 1) ∧
      (∑' x : ℝ, g x = 0 ∧ ∑' x : ℝ, g x ≠ 1) := by
  intro g
  have hg_val : ∀ x : ℝ, g x = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hrow : unitSquarePDF x = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext t; by_cases ht : t ∈ Icc (0 : ℝ) 1
        · rw [unitSquarePDF_apply, indicator_of_mem (mem_prod.mpr ⟨hx, ht⟩), indicator_of_mem ht]
        · rw [unitSquarePDF_apply, indicator_of_notMem (fun hm ↦ ht (mem_prod.mp hm).2),
            indicator_of_notMem ht]
      have hfac := condPDF_of_factor (f := unitSquarePDF) (g₁ := fun _ ↦ (1 : ℝ))
        (g₂ := unitSquarePDF) (fun t ↦ show unitSquarePDF x t = 1 * unitSquarePDF x t by ring)
        (by rw [hrow]; exact (integrableOn_const (s := Icc (0 : ℝ) 1)
          isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc)
        (by rw [hrow, integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one])
        one_ne_zero
      rw [hfac.2.1, one_mul, hfac.2.2 (1 / 2), indicator_of_mem hx, unitSquarePDF_apply,
        indicator_of_mem (show (x, (1 / 2 : ℝ)) ∈ Icc 0 1 ×ˢ Icc 0 1 from
          ⟨hx, by norm_num, by norm_num⟩)]
    · have hz : unitSquarePDF x = fun _ ↦ 0 := funext fun t ↦ by
        rw [unitSquarePDF_apply, indicator_of_notMem (fun hm ↦ hx (mem_prod.mp hm).1)]
      rw [hz, integral_zero, zero_mul, indicator_of_notMem hx]
  have hint_g : ∫ x : ℝ, g x = 1 := by
    simp_rw [hg_val]
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, smul_eq_mul, mul_one]
  have hfin : ∑ x ∈ ({0, 1} : Finset ℝ), g x = 2 := by
    rw [Finset.sum_pair zero_ne_one, hg_val 0, hg_val 1,
      indicator_of_mem (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1),
      indicator_of_mem (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)]; norm_num
  have hnot : ¬ Summable g := fun hs ↦ by
    have hmem := hs.tendsto_cofinite_zero (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.mem_map, Filter.mem_cofinite] at hmem
    have hfin_set : {x : ℝ | (1 / 2 : ℝ) ≤ g x}.Finite :=
      hmem.subset fun x hx (hlt : g x < 1 / 2) ↦ by linarith [Set.mem_ofPred_eq.mp hx]
    have hsub : Icc (0 : ℝ) 1 ⊆ {x : ℝ | (1 / 2 : ℝ) ≤ g x} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hg_val x, indicator_of_mem hx]; norm_num
    exact (Icc_infinite (zero_lt_one (α := ℝ))).not_finite (hfin_set.subset hsub)
  exact ⟨hint_g, ⟨hfin, by linarith⟩, ⟨tsum_eq_zero_of_not_summable hnot, by
    rw [tsum_eq_zero_of_not_summable hnot]; norm_num⟩⟩

/-- Independence factorization theorem (`dist.tex:1917-1926`). -/
theorem bivariate_indepFun_iff_pdf_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    (IndepFun X Y P ↔
      (fun p : ℝ × ℝ ↦ f p.1 p.2) =ᵐ[volume]
        fun p : ℝ × ℝ ↦ (∫ v, f p.1 v) * (∫ u, f u p.2)) ∧
      ((∀ x y : ℝ, f x y = (∫ v, f x v) * (∫ u, f u y)) →
        IndepFun X Y P ∧
          (∀ x y : ℝ, Integrable (f x) volume → ∫ v, f x v ≠ 0 →
            condPDF f x y = ∫ u, f u y) ∧
          (∀ x y : ℝ, Integrable (fun v ↦ f v y) volume → ∫ u, f u y ≠ 0 →
            condPDF (fun y' x' ↦ f x' y') y x = ∫ v, f x v)) := by
  have hprod : HasPDF (fun ω ↦ (X ω, Y ω)) P ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]; exact h.hasPDF_prod
  have hpdf_xy : pdf (fun ω ↦ (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) := by
    have hp := pdf_eq_of_hasLaw_withDensity h.measurable_ofReal_uncurry.aemeasurable h.hasLaw_prod
    rwa [Measure.volume_eq_prod] at hp
  have hmul_ae : (fun z : ℝ × ℝ ↦ pdf X P volume z.1 * pdf Y P volume z.2) =ᵐ[volume.prod volume]
      fun z : ℝ × ℝ ↦ ENNReal.ofReal ((∫ v, f z.1 v) * (∫ u, f u z.2)) := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae <| pdf_eq_of_hasLaw_withDensity
      h.integrable_marginal_fst.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      ⟨h.measurable_left.aemeasurable, h.map_fst_eq_withDensity⟩
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae <| pdf_eq_of_hasLaw_withDensity
      h.integrable_marginal_snd.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      ⟨h.measurable_right.aemeasurable, h.map_snd_eq_withDensity⟩
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2, ← ENNReal.ofReal_mul (integral_nonneg fun v ↦ h.nonneg z.1 v)]
  have hiff : IndepFun X Y P ↔
      (fun p : ℝ × ℝ ↦ f p.1 p.2) =ᵐ[volume]
        fun p : ℝ × ℝ ↦ (∫ v, f p.1 v) * (∫ u, f u p.2) := by
    rw [pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))]
    have hprod_iff : (pdf (fun ω ↦ (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
        fun z ↦ pdf X P volume z.1 * pdf Y P volume z.2) ↔
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) =ᵐ[volume.prod volume]
          fun p : ℝ × ℝ ↦ ENNReal.ofReal ((∫ v, f p.1 v) * (∫ u, f u p.2)) :=
      ⟨fun h0 ↦ hpdf_xy.symm.trans (h0.trans hmul_ae),
        fun h0 ↦ hpdf_xy.trans (h0.trans hmul_ae.symm)⟩
    rw [hprod_iff, ← Measure.volume_eq_prod]
    constructor <;> intro hae <;> filter_upwards [hae] with p hp
    · exact (ENNReal.ofReal_eq_ofReal_iff (h.nonneg p.1 p.2)
        (mul_nonneg (integral_nonneg fun v ↦ h.nonneg p.1 v)
          (integral_nonneg fun u ↦ h.nonneg u p.2))).mp hp
    · rw [hp]
  refine ⟨hiff, fun hfac ↦ ⟨hiff.mpr (Eventually.of_forall fun p ↦ hfac p.1 p.2),
    fun x y hx hne ↦ by rw [condPDF_of_integrable_of_integral_ne_zero hx hne, hfac x y,
      mul_div_cancel_left₀ _ hne],
    fun x y hy hne ↦ by rw [condPDF_of_integrable_of_integral_ne_zero hy hne, hfac x y,
      mul_div_cancel_right₀ _ hne]⟩⟩

end ChainBayesIndependence

/-! ### 7. Spare Bulb Joint and Marginal Lifetime Example -/

section SpareBulb

/-- Joint PDF of original bulb lifetime `X` and spare bulb lifetime `Y` (`dist.tex:1869-1897`). -/
noncomputable def spareBulbPDF (r α x y : ℝ) : ℝ :=
  if 0 ≤ x ∧ 0 ≤ y then
    r * Real.exp (-r * x) * (r * (1 + α * x)) * Real.exp (-r * (1 + α * x) * y)
  else 0

/-- Definitional unfolding of `spareBulbPDF`. -/
theorem spareBulbPDF_def :
    spareBulbPDF = fun r α x y : ℝ ↦
      if 0 ≤ x ∧ 0 ≤ y then
        r * Real.exp (-r * x) * (r * (1 + α * x)) * Real.exp (-r * (1 + α * x) * y)
      else 0 := by rfl

/-- Pointwise evaluation of `spareBulbPDF`. -/
@[simp]
theorem spareBulbPDF_apply (r α x y : ℝ) :
    spareBulbPDF r α x y =
      if 0 ≤ x ∧ 0 ≤ y then
        r * Real.exp (-r * x) * (r * (1 + α * x)) * Real.exp (-r * (1 + α * x) * y)
      else 0 := by rfl

/-- Planar probability measure associated with `spareBulbPDF r α`. -/
noncomputable def spareBulbMeasure (r α : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (spareBulbPDF r α p.1 p.2))

/-- Definitional unfolding of `spareBulbMeasure`. -/
theorem spareBulbMeasure_def (r α : ℝ) :
    spareBulbMeasure r α =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (spareBulbPDF r α p.1 p.2)) := by rfl

private lemma exponentialPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma spareBulbPDF_eq_exp_mul (r α x y : ℝ) :
    spareBulbPDF r α x y = exponentialPDFReal r x * exponentialPDFReal (r * (1 + α * x)) y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [spareBulbPDF_apply, hx, hy, and_self, ite_true, exponentialPDFReal_eq_ite]; ring_nf
  · simp [spareBulbPDF_apply, hx, hy, exponentialPDFReal_eq_ite]
  · simp [spareBulbPDF_apply, hx, hy, exponentialPDFReal_eq_ite]
  · simp [spareBulbPDF_apply, hx, hy, exponentialPDFReal_eq_ite]

private lemma measurable_spareBulbPDF (r α : ℝ) :
    Measurable (Function.uncurry (spareBulbPDF r α)) := by
  have heq : Function.uncurry (spareBulbPDF r α) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}.indicator
        (fun p ↦ r * Real.exp (-r * p.1) * (r * (1 + α * p.1)) *
          Real.exp (-r * (1 + α * p.1) * p.2)) := by
    ext ⟨x, y⟩; simp [spareBulbPDF_apply, Set.indicator]
  have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [heq]
  exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦
    r * Real.exp (-r * p.1) * (r * (1 + α * p.1)) *
      Real.exp (-r * (1 + α * p.1) * p.2)).indicator hs

/-- For `r > 0, α > 0`, `spareBulbMeasure r α` is a probability measure. -/
theorem isProbabilityMeasure_spareBulbMeasure {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    IsProbabilityMeasure (spareBulbMeasure r α) := by
  refine ⟨?_⟩
  rw [spareBulbMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (spareBulbPDF r α p.1 p.2))
      (measurable_spareBulbPDF r α).ennreal_ofReal.aemeasurable]
  have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (spareBulbPDF r α x y)) =
      ENNReal.ofReal (exponentialPDFReal r x) := fun x ↦ by
    by_cases hx : 0 ≤ x
    · have hr' : 0 < r * (1 + α * x) := mul_pos hr (by nlinarith)
      have heq : (fun y ↦ ENNReal.ofReal (spareBulbPDF r α x y)) =
          fun y ↦ ENNReal.ofReal (exponentialPDFReal r x) *
            ENNReal.ofReal (exponentialPDFReal (r * (1 + α * x)) y) := by
        ext y; rw [spareBulbPDF_eq_exp_mul, ENNReal.ofReal_mul (exponentialPDFReal_nonneg hr x)]
      rw [heq, lintegral_const_mul _ (measurable_exponentialPDFReal _).ennreal_ofReal]
      have h1 : (∫⁻ y : ℝ, ENNReal.ofReal (exponentialPDFReal (r * (1 + α * x)) y)) = 1 :=
        lintegral_exponentialPDF_eq_one hr'
      rw [h1, mul_one]
    · have hz : ∀ y, spareBulbPDF r α x y = 0 := fun y ↦ by
        rw [spareBulbPDF_eq_exp_mul, exponentialPDFReal_eq_ite,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hx h), zero_mul]
      simp_rw [hz]; simp [exponentialPDFReal_eq_ite, hx]
  simp_rw [hinner]
  exact lintegral_exponentialPDF_eq_one hr

/-- Erroneous marginal PDF `f_Y(y)` printed in `dist.tex:1887`. -/
noncomputable def sourceSpareBulbMarginalPDF (r α y : ℝ) : ℝ :=
  if 0 ≤ y then r ^ 2 * Real.exp (-r * y) * (1 / (r * y + 1) + α / (α * y + 1) ^ 2) else 0

/-- Definitional unfolding of `sourceSpareBulbMarginalPDF`. -/
theorem sourceSpareBulbMarginalPDF_def :
    sourceSpareBulbMarginalPDF = fun r α y : ℝ ↦
      if 0 ≤ y then r ^ 2 * Real.exp (-r * y) * (1 / (r * y + 1) + α / (α * y + 1) ^ 2) else 0 := by
  rfl

/-- Pointwise evaluation of `sourceSpareBulbMarginalPDF`. -/
@[simp]
theorem sourceSpareBulbMarginalPDF_apply (r α y : ℝ) :
    sourceSpareBulbMarginalPDF r α y =
      if 0 ≤ y then r ^ 2 * Real.exp (-r * y) * (1 / (r * y + 1) + α / (α * y + 1) ^ 2) else 0 := by
  rfl

/-- Spare bulb joint and marginal lifetime properties (`dist.tex:1869-1897`, `CPDF-06.png`). -/
theorem spare_bulb_properties {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    have _ : IsProbabilityMeasure (spareBulbMeasure r α) :=
      isProbabilityMeasure_spareBulbMeasure hr hα
    HasBivariatePDF Prod.fst Prod.snd (spareBulbMeasure r α) (spareBulbPDF r α) ∧
      (∫ p : ℝ × ℝ, spareBulbPDF r α p.1 p.2 = 1) ∧
      (∀ x : ℝ, ∫ y : ℝ, spareBulbPDF r α x y = exponentialPDFReal r x) ∧
      HasLaw Prod.fst (expMeasure r) (spareBulbMeasure r α) ∧
      (∀ x y : ℝ, 0 ≤ x →
        condPDF (spareBulbPDF r α) x y = exponentialPDFReal (r * (1 + α * x)) y) ∧
      (condDistrib Prod.snd Prod.fst (spareBulbMeasure r α) =ᵐ[expMeasure r]
        fun x ↦ expMeasure (r * (1 + α * x))) ∧
      (∀ y : ℝ, ∫ x : ℝ, spareBulbPDF r α x y =
        if 0 ≤ y then
          r * Real.exp (-r * y) * (1 / (α * y + 1) + α / (r * (α * y + 1) ^ 2))
        else 0) := by
  have _ : IsProbabilityMeasure (spareBulbMeasure r α) :=
    isProbabilityMeasure_spareBulbMeasure hr hα
  have hbiv : HasBivariatePDF Prod.fst Prod.snd (spareBulbMeasure r α) (spareBulbPDF r α) :=
    hasBivariatePDF_of_withDensity (measurable_spareBulbPDF r α) fun x y ↦ by
      rw [spareBulbPDF_apply]; split_ifs with h
      · exact mul_nonneg (mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)
          (mul_nonneg hr.le (by nlinarith [h.1]))) (Real.exp_pos _).le
      · exact le_rfl
  have hexp_int : ∀ c > 0, Integrable (exponentialPDFReal c) volume ∧
      ∫ t : ℝ, exponentialPDFReal c t = 1 := fun c hc ↦
    have _ := isProbabilityMeasure_expMeasure hc
    ⟨by simpa using
        (integrable_expMeasure_iff hc (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1),
      by simpa using (integral_expMeasure_eq hc (fun _ : ℝ ↦ (1 : ℝ))).symm⟩
  have hcond_pos : ∀ x, 0 ≤ x → (∫ y, spareBulbPDF r α x y = exponentialPDFReal r x) ∧
      ∀ y, condPDF (spareBulbPDF r α) x y = exponentialPDFReal (r * (1 + α * x)) y := fun x hx ↦ by
    have hr' : 0 < r * (1 + α * x) := mul_pos hr (by nlinarith)
    have hfac := condPDF_of_factor (f := spareBulbPDF r α) (x := x) (g₁ := exponentialPDFReal r)
      (g₂ := fun t y ↦ exponentialPDFReal (r * (1 + α * t)) y)
      (spareBulbPDF_eq_exp_mul r α x) (hexp_int _ hr').1 (hexp_int _ hr').2
      (by rw [exponentialPDFReal_eq_ite, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hx)]
          exact (mul_pos hr (Real.exp_pos _)).ne')
    exact ⟨hfac.2.1, hfac.2.2⟩
  have hmx : ∀ x, ∫ y, spareBulbPDF r α x y = exponentialPDFReal r x := fun x ↦ by
    by_cases hx : 0 ≤ x
    · exact (hcond_pos x hx).1
    · have hz : spareBulbPDF r α x = fun _ ↦ 0 := funext fun y ↦ by
        rw [spareBulbPDF_eq_exp_mul, exponentialPDFReal_eq_ite,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hx h), zero_mul]
      rw [hz, integral_zero, exponentialPDFReal_eq_ite,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]
  have hlaw_x : HasLaw Prod.fst (expMeasure r) (spareBulbMeasure r α) :=
    ⟨measurable_fst.aemeasurable, by
      rw [hbiv.map_fst_eq_withDensity, expMeasure_eq_withDensity]
      congr 1; ext x; rw [hmx x, exponentialPDF]⟩
  have hdist : condDistrib Prod.snd Prod.fst (spareBulbMeasure r α) =ᵐ[expMeasure r]
      fun x ↦ expMeasure (r * (1 + α * x)) := by
    have h1' := hbiv.condDistrib_ae_eq_withDensity_condPDF
    rw [hlaw_x.map_eq] at h1'
    filter_upwards [h1', ae_pos_expMeasure r] with x hx hxpos
    rw [hx, expMeasure_eq_withDensity]
    congr 1; ext y; rw [(hcond_pos x hxpos.le).2 y, exponentialPDF]
  have hmy : ∀ y : ℝ, ∫ x : ℝ, spareBulbPDF r α x y = if 0 ≤ y then
      r * Real.exp (-r * y) * (1 / (α * y + 1) + α / (r * (α * y + 1) ^ 2)) else 0 := fun y ↦ by
    by_cases hy : 0 ≤ y
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]
      let c : ℝ := r * (α * y + 1)
      have hc : 0 < c := mul_pos hr (by nlinarith)
      have _ := isProbabilityMeasure_expMeasure hc
      have hdecomp : ∀ x : ℝ, spareBulbPDF r α x y = r * Real.exp (-r * y) *
          ((r / c) * exponentialPDFReal c x + (r * α / c) * (x * exponentialPDFReal c x)) :=
        fun x ↦ by
          by_cases hx : 0 ≤ x
          · simp only [spareBulbPDF_apply, hx, hy, and_self, ite_true, exponentialPDFReal_eq_ite]
            have hlin : (r / c) * (c * Real.exp (-(c * x))) +
                (r * α / c) * (x * (c * Real.exp (-(c * x)))) =
                r * (1 + α * x) * Real.exp (-(c * x)) := by field_simp [hc.ne']
            rw [hlin]
            have hexp : Real.exp (-r * y) * Real.exp (-(c * x)) =
                Real.exp (-r * x) * Real.exp (-r * (1 + α * x) * y) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [c]; ring
            calc r * Real.exp (-r * x) * (r * (1 + α * x)) * Real.exp (-r * (1 + α * x) * y)
                = r * (r * (1 + α * x)) *
                    (Real.exp (-r * x) * Real.exp (-r * (1 + α * x) * y)) := by ring
              _ = r * (r * (1 + α * x)) * (Real.exp (-r * y) * Real.exp (-(c * x))) := by rw [hexp]
              _ = _ := by ring
          · simp [spareBulbPDF_apply, hx, exponentialPDFReal_eq_ite]
      have h_int1 : Integrable (fun x : ℝ ↦ x * exponentialPDFReal c x) volume := by
        simpa [smul_eq_mul, mul_comm] using (integrable_expMeasure_iff hc (g := fun x : ℝ ↦ x)).mp
          (by simpa using integrable_pow_expMeasure hc 1)
      have hI1 : ∫ x : ℝ, x * exponentialPDFReal c x = c⁻¹ := by
        have h' := integral_expMeasure_eq hc (fun x : ℝ ↦ x)
        rw [integral_id_expMeasure hc] at h'; simpa [smul_eq_mul, mul_comm] using h'.symm
      simp_rw [hdecomp]
      rw [integral_const_mul, integral_add ((hexp_int c hc).1.const_mul _) (h_int1.const_mul _),
        integral_const_mul, integral_const_mul, (hexp_int c hc).2, hI1]
      congr 1; dsimp [c]; field_simp [hr.ne', (by nlinarith : α * y + 1 ≠ 0)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)]
      have hz : (fun x ↦ spareBulbPDF r α x y) = fun _ ↦ 0 := funext fun x ↦ by
        simp [spareBulbPDF_apply, hy]
      rw [hz, integral_zero]
  exact ⟨hbiv, hbiv.integral_prod_eq_one, hmx, hlaw_x,
    fun x y hx ↦ (hcond_pos x hx).2 y, hdist, hmy⟩

/-- Erratum (`dist.tex:1887`): `sourceSpareBulbMarginalPDF 2 (1/2) 0 = 6 ≠ 5/2`. -/
theorem spare_bulb_marginal_erratum :
    ∫ x : ℝ, spareBulbPDF 2 (1 / 2) x 0 = 5 / 2 ∧
      sourceSpareBulbMarginalPDF 2 (1 / 2) 0 = 6 ∧
      ∫ x : ℝ, spareBulbPDF 2 (1 / 2) x 0 ≠ sourceSpareBulbMarginalPDF 2 (1 / 2) 0 := by
  have hm := (spare_bulb_properties two_pos (by norm_num : (0 : ℝ) < 1 / 2)).2.2.2.2.2.2 0
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)] at hm
  have hm' : ∫ x : ℝ, spareBulbPDF 2 (1 / 2) x 0 = 5 / 2 := by rw [hm]; norm_num
  have hs : sourceSpareBulbMarginalPDF 2 (1 / 2) 0 = 6 := by simp; norm_num
  exact ⟨hm', hs, by linarith⟩

end SpareBulb

end Papers.arxiv_2401_08622
