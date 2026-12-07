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

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.IrwinHall.Basic
public import TauCeti.Probability.Distributions.IrwinHall.PDF
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2401_08622.ContinuousDistributions
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Derived Distributions and Functions of Independent Continuous RVs

Formalization of `dist.tex` (lines 1952–2238; figures
`DDNPDF-01.png`, `CUConv-01.png`, `CUnConv-02.png`, `DDJCRV-01.png`) under standard Lean axioms:

1. **Derived distribution of a continuous RV (`def:ddcrv-01`)**: general monotone $C^1$
   change-of-variables density and CDF formulas (strictly increasing and strictly decreasing
   cases).
2. **Worked univariate transformation examples and errata**: $\sqrt{X}$ and $X^2$ on
   $\mathrm{Unif}$, $|X|$ on $\mathrm{Unif}(-1,1)$, $X^2 \sim \chi^2_1$ and
   $\exp(X) \sim \mathrm{LogNormal}(0,1)$ for $X \sim \mathcal{N}(0, 1)$, plus errata
   counterexamples `abs_uniform_cdf_typo_erratum`, `gaussian_sq_cdf_erratum`, and
   `lognormal_copy_paste_erratum` (`dist.tex:2003, 2039, 2045, 2082, 2097`).
3. **Functions of independent jointly continuous RVs**: ratio $Y/X$, product $XY$, and
   convolution sum $X + Y$ densities, plus the $\mathrm{Unif}(0, 1)$ sum (`irwinHallMeasure 2`,
   `triangularSumPDF`) and product ($-\ln z$, `uniformProdPDF`) examples.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2401_08622

/-! ### 1. Monotone C¹ Change-of-Variables Derived Distribution (`def:ddcrv-01`) -/

section MonotoneDerivedDistribution

private lemma map_withDensity_eq_of_monotone_branch {p g h h' : ℝ → ℝ} {I J : Set ℝ}
    (hp_meas : Measurable p) (hI_ae : ∀ᵐ x ∂volume, x ∉ I → p x = 0) (hg_meas : Measurable g)
    (hI_meas : MeasurableSet I) (hJ_meas : MeasurableSet J) (hIJ : g '' I = J)
    (hh_maps : MapsTo h J I) (hh_left : ∀ x ∈ I, h (g x) = x) (hh_right : ∀ y ∈ J, g (h y) = y)
    (hh_deriv : ∀ y ∈ J, HasDerivWithinAt h (h' y) J y) (hh_meas : Measurable h)
    (hh'_meas : Measurable h') :
    let q : ℝ → ℝ := J.indicator fun z ↦ p (h z) * |h' z|
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).map g =
      volume.withDensity fun y ↦ ENNReal.ofReal (q y) := by
  intro q
  have hq_meas : Measurable q :=
    ((hp_meas.comp hh_meas).mul (continuous_abs.measurable.comp hh'_meas)).indicator hJ_meas
  ext B hB
  rw [Measure.map_apply hg_meas hB, withDensity_apply _ (hg_meas hB), withDensity_apply _ hB]
  have hsub : ∫⁻ x in g ⁻¹' B, ENNReal.ofReal (p x) =
      ∫⁻ x in I ∩ g ⁻¹' B, ENNReal.ofReal (p x) := by
    rw [← lintegral_indicator (hg_meas hB), ← lintegral_indicator (hI_meas.inter (hg_meas hB))]
    refine lintegral_congr_ae (hI_ae.mono fun x hx ↦ ?_)
    by_cases hxI : x ∈ I <;> by_cases hxB : x ∈ g ⁻¹' B <;> simp [hxI, hxB, hx]
  have himg : h '' (J ∩ B) = I ∩ g ⁻¹' B := by
    ext x; constructor
    · rintro ⟨y, ⟨hyJ, hyB⟩, rfl⟩
      exact ⟨hh_maps hyJ, by simpa only [mem_preimage, hh_right y hyJ] using hyB⟩
    · rintro ⟨hxI, hxB⟩
      exact ⟨g x, ⟨hIJ ▸ mem_image_of_mem g hxI, hxB⟩, hh_left x hxI⟩
  have hinj : InjOn h (J ∩ B) := fun y₁ hy₁ y₂ hy₂ h_eq ↦ by
    have := congrArg g h_eq; rwa [hh_right y₁ hy₁.1, hh_right y₂ hy₂.1] at this
  rw [hsub, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul (hJ_meas.inter hB)
    (fun y hy ↦ (hh_deriv y hy.1).mono inter_subset_left) hinj]
  rw [setLIntegral_congr_fun (hJ_meas.inter hB) fun y _ ↦ by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |h' y|],
    ← setLIntegral_indicator hJ_meas]
  refine setLIntegral_congr_fun hB fun y _ ↦ ?_
  by_cases hy : y ∈ J <;> simp [q, hy]

/-- General monotone $C^1$ change-of-variables derived distribution theorem (`dist.tex:1953-1968`,
`def:ddcrv-01`): yields the pushforward PDF $q(y) = \mathbf{1}_J(y)\,p(h(y))\,|h'(y)|$, the CDF
formula in both the strictly increasing ($F_Y(y) = F_X(h(y))$) and strictly decreasing
($F_Y(y) = 1 - F_X(h(y))$) cases, and `HasDerivAt (cdf (P.map (g ∘ X))) (q y) y` at
continuity points. -/
theorem derived_distribution_monotone_c1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : Measurable p)
    (hp_nn : ∀ x, 0 ≤ p x) {g h h' : ℝ → ℝ} {I J : Set ℝ}
    (hI_ae : ∀ᵐ x ∂volume, x ∉ I → p x = 0)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) P)
    (hg_meas : Measurable g) (hI_meas : MeasurableSet I) (hJ_meas : MeasurableSet J)
    (hIJ : g '' I = J) (hh_maps : MapsTo h J I) (hh_left : ∀ x ∈ I, h (g x) = x)
    (hh_right : ∀ y ∈ J, g (h y) = y) (hh_deriv : ∀ y ∈ J, HasDerivWithinAt h (h' y) J y)
    (hh_meas : Measurable h) (hh'_meas : Measurable h') :
    let q : ℝ → ℝ := J.indicator fun z ↦ p (h z) * |h' z|
    (P.map (g ∘ X) = volume.withDensity fun y ↦ ENNReal.ofReal (q y)) ∧
      HasPDF (g ∘ X) P volume ∧
      (pdf (g ∘ X) P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (q y)) ∧
      (∫ y, q y = 1) ∧
      (StrictMonoOn g I → ∀ y ∈ J, cdf (P.map (g ∘ X)) y = cdf (P.map X) (h y)) ∧
      (StrictAntiOn g I → ∀ y ∈ J, cdf (P.map (g ∘ X)) y = 1 - cdf (P.map X) (h y)) ∧
      (∀ y, ContinuousAt q y → HasDerivAt (cdf (P.map (g ∘ X))) (q y) y) := by
  intro q
  have hq_meas : Measurable q :=
    ((hp_meas.comp hh_meas).mul (continuous_abs.measurable.comp hh'_meas)).indicator hJ_meas
  have hq_nn : ∀ y, 0 ≤ q y := fun y ↦ by
    by_cases hy : y ∈ J <;> simp [q, hy, mul_nonneg (hp_nn _) (abs_nonneg _)]
  have hmap : P.map (g ∘ X) = volume.withDensity fun y ↦ ENNReal.ofReal (q y) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hX.aemeasurable, hX.map_eq]
    exact map_withDensity_eq_of_monotone_branch hp_meas hI_ae hg_meas hI_meas hJ_meas hIJ hh_maps
      hh_left hh_right hh_deriv hh_meas hh'_meas
  have hlaw : HasLaw (g ∘ X) (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) P :=
    ⟨hg_meas.aemeasurable.comp_aemeasurable hX.aemeasurable, hmap⟩
  have htot : ∫ y, q y = 1 := by
    have h1 := integral_withDensity_ofReal (μ := volume) hq_meas.aemeasurable
      (ae_of_all volume hq_nn) (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, ← hmap, integral_const, probReal_univ] at h1
    exact h1.symm
  have hXI_ae : ∀ᵐ ω ∂P, X ω ∈ I := by
    have hnull : (P.map X) Iᶜ = 0 := by
      rw [hX.map_eq, withDensity_apply _ hI_meas.compl, setLIntegral_eq_zero_iff' hI_meas.compl
        hp_meas.ennreal_ofReal.aemeasurable]
      filter_upwards [hI_ae] with x hx hxI; simp [hx hxI]
    exact ae_iff.mpr (by rwa [Measure.map_apply_of_aemeasurable hX.aemeasurable hI_meas.compl]
      at hnull)
  have hc_mono : StrictMonoOn g I → ∀ y ∈ J, cdf (P.map (g ∘ X)) y = cdf (P.map X) (h y) := by
    intro hsm y hy
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (hg_meas.aemeasurable.comp_aemeasurable hX.aemeasurable)
        measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic]
    congr 1; apply measure_congr
    filter_upwards [hXI_ae] with ω hω
    change (g (X ω) ≤ y) ↔ (X ω ≤ h y)
    have := hsm.le_iff_le hω (hh_maps hy); rwa [hh_right y hy] at this
  have hc_anti : StrictAntiOn g I → ∀ y ∈ J, cdf (P.map (g ∘ X)) y = 1 - cdf (P.map X) (h y) := by
    intro hsa y hy
    have hsng : P (X ⁻¹' {h y}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton _),
        hX.map_eq, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp
    have hIio : P (X ⁻¹' Iio (h y)) = P (X ⁻¹' Iic (h y)) :=
      le_antisymm (measure_mono fun _ hω ↦ le_of_lt hω) (by
        rw [show X ⁻¹' Iic (h y) = X ⁻¹' Iio (h y) ∪ X ⁻¹' {h y} by ext; simp [le_iff_lt_or_eq]]
        exact (measure_union_le _ _).trans_eq (by rw [hsng, add_zero]))
    have hcompl : P (g ∘ X ⁻¹' Iic y) = P (X ⁻¹' Ici (h y)) := measure_congr <|
      hXI_ae.mono fun ω hω ↦ by
        change (g (X ω) ≤ y) ↔ (h y ≤ X ω)
        have := hsa.le_iff_ge hω (hh_maps hy); rwa [hh_right y hy] at this
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (hg_meas.aemeasurable.comp_aemeasurable hX.aemeasurable)
        measurableSet_Iic,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hcompl,
      show X ⁻¹' Ici (h y) = (X ⁻¹' Iio (h y))ᶜ by ext ω; simp [not_lt], ← measureReal_def,
      probReal_compl_eq_one_sub₀ (hX.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio),
      measureReal_def, hIio]
  exact ⟨hmap, hasPDF_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw,
    pdf_eq_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw, htot, hc_mono, hc_anti,
    fun y hqc ↦ hasDerivAt_cdf_of_eq_withDensity hmap hq_meas.aemeasurable (ae_of_all _ hq_nn) hqc⟩

end MonotoneDerivedDistribution

/-! ### 2. Worked Univariate Transformation Examples and Errata -/

section UnivariateTransformationExamples

private lemma ae_compl_singleton (a : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ a :=
  ae_iff.mpr (by simp)

private lemma ae_compl_pair (a b : ℝ) : ∀ᵐ x : ℝ ∂volume, x ∈ ({a, b} : Set ℝ)ᶜ :=
  (ae_compl_singleton a).and (ae_compl_singleton b) |>.mono fun _ ⟨ha, hb⟩ h ↦ h.elim ha hb

private lemma cdf_map_eq_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) {y : ℝ}
    (h : ∀ᵐ ω ∂P, ¬ f ω ≤ y) : cdf (P.map f) y = 0 := by
  have _ : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hf measurableSet_Iic,
    measure_eq_zero_iff_ae_notMem.mpr h, ENNReal.toReal_zero]

private lemma cdf_map_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) {y : ℝ}
    (h : ∀ᵐ ω ∂P, f ω ≤ y) : cdf (P.map f) y = 1 := by
  have _ : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hf measurableSet_Iic,
    measure_congr (show f ⁻¹' Iic y =ᵐ[P] univ from ae_eq_univ.mpr h), measure_univ,
    ENNReal.toReal_one]

private lemma uniformPDFReal_nonneg (a b x : ℝ) : 0 ≤ uniformPDFReal a b x := by
  by_cases hx : x ∈ Ioc a b
  · rw [uniformPDFReal_of_mem hx]; by_cases hab : a ≤ b
    · exact inv_nonneg.mpr (sub_nonneg.mpr hab)
    · linarith [hx.1, hx.2]
  · rw [uniformPDFReal_of_notMem hx]

private lemma uniformPDFReal_eq_ae_Ioo (a b : ℝ) :
    ∀ᵐ x ∂volume, x ∉ Ioo a b → uniformPDFReal a b x = 0 := by
  filter_upwards [ae_compl_singleton b] with x hxb hx
  exact uniformPDFReal_of_notMem fun hIoc ↦ hx ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hxb⟩

private lemma hasLaw_withDensity_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hX : HasLaw X (uniformMeasure a b) P) :
    HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (uniformPDFReal a b x)) P :=
  ⟨hX.aemeasurable, by
    rw [hX.map_eq, uniformMeasure_eq_withDensity]
    congr 1; ext x; exact uniformPDF_eq_ofReal_uniformPDFReal x⟩

private lemma symm_two_branch_jacobian_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p g r r' : ℝ → ℝ} (hp_meas : Measurable p)
    (hp_nn : ∀ x, 0 ≤ p x) (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) P)
    (hg_meas : Measurable g) (hge : ∀ x, g (-x) = g x) (hg_img : g '' Ioi 0 = Ioi 0)
    (hr_maps : MapsTo r (Ioi 0) (Ioi 0)) (hr_left : ∀ x ∈ Ioi 0, r (g x) = x)
    (hr_right : ∀ y ∈ Ioi 0, g (r y) = y)
    (hr_deriv : ∀ y ∈ Ioi 0, HasDerivWithinAt r (r' y) (Ioi 0) y)
    (hr_meas : Measurable r) (hr'_meas : Measurable r') :
    let q : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun y ↦ (p (-r y) + p (r y)) * |r' y|
    ((volume.withDensity fun x ↦ ENNReal.ofReal (p x)).map g =
        volume.withDensity fun y ↦ ENNReal.ofReal (q y)) ∧
      HasPDF (g ∘ X) P volume ∧
      (pdf (g ∘ X) P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (q y)) := by
  intro q
  let I : Bool → Set ℝ := fun b ↦ if b then Ioi 0 else Iio 0
  let J : Bool → Set ℝ := fun _ ↦ Ioi 0
  let h : Bool → ℝ → ℝ := fun b y ↦ if b then r y else -r y
  let h' : Bool → ℝ → ℝ := fun b y ↦ if b then r' y else -r' y
  have hI_disj : Pairwise (Disjoint on I) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂ <;>
      first | exact absurd rfl hne | exact disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hI_cov : volume (⋃ b, I b)ᶜ = 0 := by
    rw [show (⋃ b : Bool, I b)ᶜ = ({0} : Set ℝ) from by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · by_contra hx0; rcases lt_or_gt_of_ne hx0 with h | h
        · exact hx (mem_iUnion.mpr ⟨false, h⟩)
        · exact hx (mem_iUnion.mpr ⟨true, h⟩)
      · simp only [mem_compl_iff, mem_iUnion, Bool.exists_bool, mem_singleton_iff.mp hx]
        rintro (h | h) <;> exact lt_irrefl 0 h,
      Real.volume_singleton]
  have hIJ : ∀ b, g '' I b = J b := fun b ↦ by
    cases b
    · ext y; simp only [I, J, Bool.false_eq_true, ↓reduceIte, mem_image, mem_Iio, mem_Ioi]
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩; rw [← hge x]
        exact (hg_img ▸ mem_image_of_mem g (neg_pos.mpr hx) : g (-x) ∈ Ioi 0)
      · have hy' : y ∈ g '' Ioi 0 := hg_img.symm ▸ (hy : y ∈ Ioi 0)
        rcases hy' with ⟨x, hx, rfl⟩; exact ⟨-x, neg_lt_zero.mpr hx, hge x⟩
    · simpa [I, J] using hg_img
  have hm := multivalued_jacobian_pdf hp_meas hp_nn hg_meas hX (h := h) (h' := h')
    (fun b ↦ by cases b <;> simp [I, measurableSet_Iio, measurableSet_Ioi])
    (fun _ ↦ measurableSet_Ioi) hI_disj hI_cov hIJ
    (fun b y hy ↦ by cases b <;> [exact neg_lt_zero.mpr (hr_maps hy); exact hr_maps hy])
    (fun b x hx ↦ by
      cases b
      · change -r (g x) = x
        rw [← hge x, hr_left (-x) (neg_pos.mpr hx), neg_neg]
      · exact hr_left x hx)
    (fun b y hy ↦ by cases b <;> [simp [h, hge, hr_right y hy]; exact hr_right y hy])
    (fun b y hy ↦ by cases b <;> [exact (hr_deriv y hy).neg; exact hr_deriv y hy])
    (fun b ↦ by cases b <;> [exact hr_meas.neg; exact hr_meas])
    (fun b ↦ by cases b <;> [exact hr'_meas.neg; exact hr'_meas])
  have hq_eq : (fun y ↦ ∑ b : Bool, (J b).indicator (fun z ↦ p (h b z) * |h' b z|) y) = q := by
    ext y; rw [Fintype.sum_bool]; dsimp only [J, h, h', q]
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hy, ↓reduceIte, Bool.false_eq_true, abs_neg]; ring
    · simp [indicator_of_notMem hy]
  exact ⟨hq_eq ▸ hm.1, hm.2.1, hq_eq ▸ hm.2.2⟩

/-- Example (`dist.tex:1970-1986`): if $X \sim \mathrm{Unif}(0, 1)$ and $Y = \sqrt{X}$, then
$F_Y(y) = y^2$ and $f_Y(y) = 2 y$ on $[0, 1]$. -/
theorem derived_sqrt_uniform_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) :
    let q : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun y ↦ 2 * y
    (P.map (fun ω ↦ √(X ω)) = volume.withDensity fun y ↦ ENNReal.ofReal (q y)) ∧
      HasPDF (fun ω ↦ √(X ω)) P volume ∧
      (pdf (fun ω ↦ √(X ω)) P volume =ᵐ[volume]
        fun y ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun y ↦ 2 * y) y)) ∧
      (∀ y : ℝ, cdf (P.map (fun ω ↦ √(X ω))) y =
        if y ≤ 0 then 0 else if 1 ≤ y then 1 else y ^ 2) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, cdf (P.map (fun ω ↦ √(X ω))) y = y ^ 2) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (cdf (P.map (fun ω ↦ √(X ω)))) (2 * y) y) ∧
      (∫ y in Icc (0 : ℝ) 1, (2 * y : ℝ) = 1) := by
  intro q
  have hIJ : Real.sqrt '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨Real.sqrt_pos.mpr hx.1,
        (Real.sqrt_lt' one_pos).mpr (by simpa using hx.2)⟩,
      fun hy ↦ ⟨y ^ 2, ⟨sq_pos_of_pos hy.1, by nlinarith [hy.1, hy.2]⟩, Real.sqrt_sq hy.1.le⟩⟩
  have hdd := derived_distribution_monotone_c1 measurable_uniformPDFReal (uniformPDFReal_nonneg 0 1)
    (uniformPDFReal_eq_ae_Ioo 0 1) (hasLaw_withDensity_of_uniform hX)
    Real.continuous_sqrt.measurable measurableSet_Ioo measurableSet_Ioo hIJ
    (fun y hy ↦ ⟨sq_pos_of_pos hy.1, by nlinarith [hy.1, hy.2]⟩)
    (fun x hx ↦ Real.sq_sqrt hx.1.le) (fun y hy ↦ Real.sqrt_sq hy.1.le)
    (h' := fun y ↦ 2 * y) (fun y _ ↦ ((hasDerivAt_pow 2 y).hasDerivWithinAt).congr_deriv (by ring))
    (measurable_id.pow_const 2) (measurable_const.mul measurable_id)
  have hq_eq : (Ioo (0 : ℝ) 1).indicator (fun z ↦ uniformPDFReal 0 1 (z ^ 2) * |2 * z|) = q := by
    ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hy, show q y = 2 * y from indicator_of_mem hy _,
        uniformPDFReal_of_mem ⟨sq_pos_of_pos hy.1, by nlinarith [hy.1, hy.2]⟩, sub_zero, inv_one,
        one_mul, abs_of_pos (mul_pos two_pos hy.1)]
    · simp [q, hy]
  have hmap : P.map (fun ω ↦ √(X ω)) = volume.withDensity fun y ↦ ENNReal.ofReal (q y) := by
    change P.map (Real.sqrt ∘ X) = _; simpa only [hq_eq] using hdd.1
  have hpdf_ae : pdf (fun ω ↦ √(X ω)) P volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (fun y ↦ 2 * y) y) := by
    refine hdd.2.2.1.trans (ae_compl_pair 0 1 |>.mono fun y hy ↦ ?_)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    rw [hq_eq]; by_cases hy01 : y ∈ Ioo (0 : ℝ) 1
    · simp [q, hy01, Ioo_subset_Icc_self hy01]
    · simp [q, hy01, show y ∉ Icc (0 : ℝ) 1 from fun h ↦
        hy01 ⟨lt_of_le_of_ne h.1 (Ne.symm hy.1), lt_of_le_of_ne h.2 hy.2⟩]
  have hsqrt_meas : AEMeasurable (fun ω ↦ √(X ω)) P :=
    Real.continuous_sqrt.measurable.aemeasurable.comp_aemeasurable hX.aemeasurable
  have hae_X : ∀ᵐ ω ∂P, X ω ∈ Ioc 0 1 := ae_of_ae_map hX.aemeasurable
    (by rw [hX.map_eq]; exact ae_mem_Ioc_uniformMeasure)
  have hcdf_eq : ∀ y : ℝ, cdf (P.map (fun ω ↦ √(X ω))) y =
      if y ≤ 0 then 0 else if 1 ≤ y then 1 else y ^ 2 := fun y ↦ by
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ite_true]
      exact cdf_map_eq_zero_of_ae hsqrt_meas
        (hae_X.mono fun ω hω hle ↦ (Real.sqrt_pos.mpr hω.1).not_ge (hle.trans hy0))
    · have hy0p : 0 < y := not_le.mp hy0
      simp only [hy0, ite_false]
      by_cases hy1 : 1 ≤ y
      · simp only [hy1, ite_true]
        exact cdf_map_eq_one_of_ae hsqrt_meas
          (hae_X.mono fun ω hω ↦ ((Real.sqrt_le_one).mpr hω.2).trans hy1)
      · have hyoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0p, not_le.mp hy1⟩
        simp only [hy1, ite_false]
        rw [show (fun ω ↦ √(X ω)) = Real.sqrt ∘ X from rfl,
          hdd.2.2.2.2.1 (fun _ hx₁ _ _ hlt ↦ Real.sqrt_lt_sqrt hx₁.1.le hlt) y hyoo,
          hX.map_eq, cdf_uniformMeasure zero_lt_one (y ^ 2)]
        simp [not_le.mpr (sq_pos_of_pos hy0p),
          not_le.mpr (by nlinarith [hyoo.1, hyoo.2] : y ^ 2 < 1)]
  refine ⟨hmap, hdd.2.1, hpdf_ae, hcdf_eq, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · rw [hcdf_eq y]; split_ifs with h0 h1 <;> [simp [le_antisymm h0 hy.1];
      simp [le_antisymm hy.2 h1]; rfl]
  · have hcont : ContinuousAt q y :=
      (Continuous.continuousAt (by fun_prop : Continuous fun w : ℝ ↦ 2 * w)).congr
        (by filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz; exact (indicator_of_mem hz _).symm)
    have hd := hdd.2.2.2.2.2.2 y (hq_eq.symm ▸ hcont)
    rw [hq_eq, show q y = 2 * y from indicator_of_mem hy _] at hd
    exact hd
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]; norm_num

/-- Example (`dist.tex:1988-2007`): if $X \sim \mathrm{Unif}(-1, 1)$ and $Y = |X|$, then
$Y \sim \mathrm{Unif}(0, 1)$, $F_Y(y) = F_X(y) - F_X(-y) = y$ on $[0, 1]$, and $f_Y(y) = 1$
via two symmetric Jacobian branches $\frac{1}{2}\cdot 1 + \frac{1}{2}\cdot 1 = 1$. -/
theorem derived_abs_uniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure (-1) 1) P) :
    HasLaw (fun ω ↦ |X ω|) (uniformMeasure 0 1) P ∧
      (∀ y : ℝ, cdf (P.map (fun ω ↦ |X ω|)) y =
        if y ≤ 0 then 0 else if 1 ≤ y then 1 else y) ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        cdf (P.map (fun ω ↦ |X ω|)) y = cdf (P.map X) y - cdf (P.map X) (-y) ∧
          cdf (P.map (fun ω ↦ |X ω|)) y = y) ∧
      (pdf (fun ω ↦ |X ω|) P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (uniformPDFReal 0 1 y)) := by
  have hXw := hasLaw_withDensity_of_uniform hX
  have himg : (abs : ℝ → ℝ) '' Ioi 0 = Ioi 0 := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [abs_of_pos hx], fun hy ↦ ⟨y, hy, abs_of_pos hy⟩⟩
  have hm := symm_two_branch_jacobian_pdf measurable_uniformPDFReal (uniformPDFReal_nonneg (-1) 1)
    hXw continuous_abs.measurable abs_neg himg (fun _ hy ↦ hy) (fun _ hx ↦ abs_of_pos hx)
    (fun _ hy ↦ abs_of_pos hy) (fun y _ ↦ (hasDerivAt_id y).hasDerivWithinAt) measurable_id
    measurable_const
  have hq_ae : (Ioi (0 : ℝ)).indicator (fun y ↦
      (uniformPDFReal (-1) 1 (-y) + uniformPDFReal (-1) 1 y) * |(1 : ℝ)|) =ᵐ[volume]
      uniformPDFReal 0 1 := by
    filter_upwards [ae_compl_pair 0 1] with y hy
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    by_cases hy0 : 0 < y
    · rw [indicator_of_mem hy0, abs_one, mul_one]
      by_cases hy1 : y < 1
      · rw [uniformPDFReal_of_mem (⟨by linarith, by linarith⟩ : -y ∈ Ioc (-1 : ℝ) 1),
          uniformPDFReal_of_mem (⟨by linarith, hy1.le⟩ : y ∈ Ioc (-1 : ℝ) 1),
          uniformPDFReal_of_mem (⟨hy0, hy1.le⟩ : y ∈ Ioc (0 : ℝ) 1)]; norm_num
      · have hygt : 1 < y := lt_of_le_of_ne (not_lt.mp hy1) (Ne.symm hy.2)
        rw [uniformPDFReal_of_notMem (fun h ↦ by linarith [h.1]),
          uniformPDFReal_of_notMem (fun h ↦ by linarith [h.2]),
          uniformPDFReal_of_notMem (fun h ↦ by linarith [h.2])]; norm_num
    · rw [indicator_of_notMem hy0, uniformPDFReal_of_notMem fun h ↦ hy0 h.1]
  have hmap_unif : P.map (fun ω ↦ |X ω|) = uniformMeasure 0 1 := by
    change P.map (abs ∘ X) = uniformMeasure 0 1
    rw [← AEMeasurable.map_map_of_aemeasurable continuous_abs.measurable.aemeasurable
      hXw.aemeasurable, hXw.map_eq, hm.1, uniformMeasure_eq_withDensity]
    exact withDensity_congr_ae (hq_ae.mono fun y hy ↦ by
      dsimp only; rw [hy, ← uniformPDF_eq_ofReal_uniformPDFReal])
  have hlaw : HasLaw (fun ω ↦ |X ω|) (uniformMeasure 0 1) P :=
    ⟨continuous_abs.measurable.aemeasurable.comp_aemeasurable hX.aemeasurable, hmap_unif⟩
  have hcdf : ∀ y, cdf (P.map (fun ω ↦ |X ω|)) y =
      if y ≤ 0 then 0 else if 1 ≤ y then 1 else y := fun y ↦ by
    rw [hmap_unif, cdf_uniformMeasure zero_lt_one]; simp
  refine ⟨hlaw, hcdf, fun y hy ↦ ?_, pdf_eq_of_hasLaw_withDensity
    measurable_uniformPDFReal.ennreal_ofReal.aemeasurable (hasLaw_withDensity_of_uniform hlaw)⟩
  have h1 : cdf (P.map (fun ω ↦ |X ω|)) y = y := by
    rw [hcdf y]; split_ifs with h0 h1 <;> [exact le_antisymm hy.1 h0;
      exact le_antisymm h1 hy.2; rfl]
  rw [hX.map_eq, cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) y,
    cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) (-y)]
  refine ⟨h1.trans ?_, h1⟩
  simp only [show ¬ y ≤ -1 by linarith [hy.1], show ¬ 1 ≤ -y by linarith [hy.1], ite_false]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1 <;> [norm_num;
    (simp only [not_le.mpr hy1, show ¬ -y ≤ -1 by linarith, ite_false]; ring)]

/-- Erratum (`dist.tex:2003`): the printed formula $F_X(y) - F_Y(-y)$ gives $3/4 \ne 1/2 = F_Y(1/2)$
at $y = 1/2$ (instead of $F_X(y) - F_X(-y)$). -/
theorem abs_uniform_cdf_typo_erratum :
    cdf (uniformMeasure (-1) 1) (1 / 2) - cdf (uniformMeasure 0 1) (-1 / 2) = 3 / 4 ∧
      cdf (uniformMeasure 0 1) (1 / 2) = 1 / 2 ∧
      cdf (uniformMeasure (-1) 1) (1 / 2) - cdf (uniformMeasure 0 1) (-1 / 2) ≠
        cdf (uniformMeasure 0 1) (1 / 2) := by
  rw [cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1), cdf_uniformMeasure zero_lt_one,
    cdf_uniformMeasure zero_lt_one]; norm_num

private lemma sq_le_iff {x y : ℝ} (hy : 0 ≤ y) : x ^ 2 ≤ y ↔ x ∈ Icc (-√y) (√y) := by
  rw [mem_Icc, ← abs_le, ← abs_of_nonneg (Real.sqrt_nonneg y), ← sq_le_sq, Real.sq_sqrt hy]

private lemma cdf_uniform_neg_one_one_sqrt_sub {y : ℝ} (_hy : 0 ≤ y) :
    cdf (uniformMeasure (-1) 1) (√y) - cdf (uniformMeasure (-1) 1) (-√y) =
      if 1 ≤ y then 1 else √y := by
  rw [cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) (√y),
    cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) (-√y)]
  simp only [show ¬ √y ≤ -1 by linarith [Real.sqrt_nonneg y],
    show ¬ 1 ≤ -√y by linarith [Real.sqrt_nonneg y], ite_false]
  by_cases hy1 : 1 ≤ y
  · simp [hy1, Real.one_le_sqrt.mpr hy1, show -√y ≤ -1 by linarith [Real.one_le_sqrt.mpr hy1]]
  · have hlt : √y < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using not_le.mp hy1)
    simp only [hy1, not_le.mpr hlt, show ¬ -√y ≤ -1 by linarith, ite_false]; ring

/-- Example (`dist.tex:2009-2028`): if $X \sim \mathrm{Unif}(-1, 1)$ and $Y = X^2$, then
$F_Y(y) = \sqrt{y} = F_X(\sqrt{y}) - F_X(-\sqrt{y})$ and $f_Y(y) = \frac{1}{2\sqrt{y}}$ on
$(0, 1]$. -/
theorem derived_sq_uniform_neg_one_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure (-1) 1) P) :
    let q : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun y ↦ (2 * √y)⁻¹
    (P.map (fun ω ↦ X ω ^ 2) = volume.withDensity fun y ↦ ENNReal.ofReal (q y)) ∧
      HasPDF (fun ω ↦ X ω ^ 2) P volume ∧
      (pdf (fun ω ↦ X ω ^ 2) P volume =ᵐ[volume]
        fun y ↦ ENNReal.ofReal ((Ioc (0 : ℝ) 1).indicator (fun y ↦ 1 / (2 * √y)) y)) ∧
      (∀ y : ℝ, cdf (P.map (fun ω ↦ X ω ^ 2)) y =
        if y ≤ 0 then 0 else if 1 ≤ y then 1 else √y) ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        cdf (P.map (fun ω ↦ X ω ^ 2)) y = cdf (P.map X) (√y) - cdf (P.map X) (-√y) ∧
          cdf (P.map (fun ω ↦ X ω ^ 2)) y = √y) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (cdf (P.map (fun ω ↦ X ω ^ 2))) (1 / (2 * √y)) y) := by
  intro q
  have hXw := hasLaw_withDensity_of_uniform hX
  have hsq_meas : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioi 0 = Ioi 0 := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact sq_pos_of_pos hx,
      fun hy ↦ ⟨√y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩⟩
  have hm := symm_two_branch_jacobian_pdf measurable_uniformPDFReal (uniformPDFReal_nonneg (-1) 1)
    hXw hsq_meas (fun x ↦ by ring) himg (fun _ hy ↦ Real.sqrt_pos.mpr hy)
    (fun x hx ↦ Real.sqrt_sq hx.le) (fun y hy ↦ Real.sq_sqrt hy.le) (r' := fun y ↦ (2 * √y)⁻¹)
    (fun y hy ↦ (Real.hasDerivAt_sqrt hy.ne').hasDerivWithinAt.congr_deriv (by ring))
    Real.continuous_sqrt.measurable (by fun_prop)
  have hq_ae : (Ioi (0 : ℝ)).indicator (fun y ↦
      (uniformPDFReal (-1) 1 (-√y) + uniformPDFReal (-1) 1 (√y)) * |(2 * √y)⁻¹|) =ᵐ[volume] q := by
    filter_upwards [ae_compl_pair 0 1] with y hy
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    by_cases hy0 : 0 < y
    · rw [indicator_of_mem hy0, abs_of_pos (inv_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hy0)))]
      by_cases hy1 : y < 1
      · have hsq_lt : √y < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hy1)
        rw [uniformPDFReal_of_mem (⟨by linarith, by linarith [Real.sqrt_nonneg y]⟩ :
            -√y ∈ Ioc (-1 : ℝ) 1),
          uniformPDFReal_of_mem (⟨by linarith [Real.sqrt_nonneg y], hsq_lt.le⟩ :
            √y ∈ Ioc (-1 : ℝ) 1),
          show q y = (2 * √y)⁻¹ from indicator_of_mem (⟨hy0, hy1⟩ : y ∈ Ioo (0 : ℝ) 1) _]; ring
      · have hsq_gt : 1 < √y :=
          Real.lt_sqrt_of_sq_lt (by simpa using lt_of_le_of_ne (not_lt.mp hy1) (Ne.symm hy.2))
        rw [uniformPDFReal_of_notMem (fun h ↦ by linarith [h.1]),
          uniformPDFReal_of_notMem (fun h ↦ by linarith [h.2]),
          show q y = 0 from indicator_of_notMem (fun h : y ∈ Ioo (0 : ℝ) 1 ↦ hy1 h.2) _]; ring
    · rw [indicator_of_notMem hy0,
        show q y = 0 from indicator_of_notMem (fun h : y ∈ Ioo (0 : ℝ) 1 ↦ hy0 h.1) _]
  have hq_meas : Measurable q :=
    (measurable_const.mul Real.continuous_sqrt.measurable).inv.indicator measurableSet_Ioo
  have hmap : P.map (fun ω ↦ X ω ^ 2) = volume.withDensity fun y ↦ ENNReal.ofReal (q y) := by
    change P.map ((fun x : ℝ ↦ x ^ 2) ∘ X) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hsq_meas.aemeasurable hXw.aemeasurable, hXw.map_eq,
      hm.1]
    exact withDensity_congr_ae (hq_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hlaw : HasLaw (fun ω ↦ X ω ^ 2) (volume.withDensity fun y ↦ ENNReal.ofReal (q y)) P :=
    ⟨hsq_meas.aemeasurable.comp_aemeasurable hX.aemeasurable, hmap⟩
  have hpdf_ae : pdf (fun ω ↦ X ω ^ 2) P volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal ((Ioc (0 : ℝ) 1).indicator (fun y ↦ 1 / (2 * √y)) y) := by
    refine (pdf_eq_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw).trans
      ((ae_compl_singleton 1).mono fun y (hy1 : y ≠ 1) ↦ ?_)
    by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> [simp [q, hy, Ioo_subset_Ioc_self hy, one_div];
      simp [q, hy, show y ∉ Ioc (0 : ℝ) 1 from fun h ↦ hy ⟨h.1, lt_of_le_of_ne h.2 hy1⟩]]
  have hcdf_eq : ∀ y : ℝ, cdf (P.map (fun ω ↦ X ω ^ 2)) y =
      if y ≤ 0 then 0 else if 1 ≤ y then 1 else √y := fun y ↦ by
    have hX2m : AEMeasurable (fun ω ↦ X ω ^ 2) P :=
      hsq_meas.aemeasurable.comp_aemeasurable hX.aemeasurable
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ite_true]
      have hnull : P (X ⁻¹' {0}) = 0 := by
        rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton 0),
          hX.map_eq, uniformMeasure_apply,
          measure_mono_null inter_subset_left (Real.volume_singleton (a := 0)), mul_zero]
      exact cdf_map_eq_zero_of_ae hX2m (ae_iff.mpr (by
        rw [show {ω | ¬ ¬ X ω ^ 2 ≤ y} = {ω | X ω ^ 2 ≤ y} by ext; simp]
        exact measure_mono_null (fun ω hω ↦ sq_eq_zero_iff.mp
          (le_antisymm (hω.trans hy0) (sq_nonneg _))) hnull))
    · have hy0p : 0 < y := not_le.mp hy0
      simp only [hy0, ite_false]
      have hpre : (fun ω ↦ X ω ^ 2) ⁻¹' Iic y = X ⁻¹' Icc (-√y) (√y) := by
        ext ω; exact sq_le_iff hy0p.le
      have _ : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
        isProbabilityMeasure_uniformMeasure (by norm_num)
      have _ : NullSingletonClass (uniformMeasure (-1) 1) := ⟨fun x ↦ by
        rw [uniformMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
          Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp⟩
      rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hX2m measurableSet_Iic,
        hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Icc,
        ← measureReal_def, hX.map_eq,
        show (uniformMeasure (-1) 1).real (Icc (-√y) (√y)) =
          (uniformMeasure (-1) 1).real (Ioc (-√y) (√y)) from by
            simp only [measureReal_def, measure_congr (Ioc_ae_eq_Icc (μ := uniformMeasure (-1) 1))],
        Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [Real.sqrt_nonneg y]),
        cdf_uniform_neg_one_one_sqrt_sub hy0p.le]
  refine ⟨hmap, hasPDF_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw,
    hpdf_ae, hcdf_eq, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : cdf (P.map (fun ω ↦ X ω ^ 2)) y = √y := by
      rw [hcdf_eq y]; split_ifs with h0 h1 <;> [simp [le_antisymm h0 hy.1];
        simp [le_antisymm hy.2 h1]; rfl]
    rw [hX.map_eq, cdf_uniform_neg_one_one_sqrt_sub hy.1]
    exact ⟨h1.trans (by split_ifs with h1 <;> [simp [le_antisymm hy.2 h1]; rfl]), h1⟩
  · have hcont : ContinuousAt q y :=
      ((Real.continuous_sqrt.continuousAt.const_mul 2).inv₀
        (mul_pos two_pos (Real.sqrt_pos.mpr hy.1)).ne').congr
        (by filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz; exact (indicator_of_mem hz _).symm)
    simpa [q, indicator_of_mem hy, one_div] using hasDerivAt_cdf_of_eq_withDensity hmap
      hq_meas.aemeasurable (ae_of_all _ fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) z) hcont

/-- Example (`dist.tex:2030-2065`, `DDNPDF-01.png`): if $X \sim \mathcal{N}(0, 1)$ and
$Y = X^2$, then $Y \sim \chi^2_1$ with PDF $\frac{1}{\sqrt{2\pi y}} e^{-y/2}$ on $(0, \infty)$
and $F_Y(y) = F_X(\sqrt{y}) - F_X(-\sqrt{y})$ for $y \ge 0$. -/
theorem derived_sq_std_gaussian_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ X ω ^ 2) (chiSquaredMeasure 1) P ∧
      HasPDF (fun ω ↦ X ω ^ 2) P volume ∧
      (pdf (fun ω ↦ X ω ^ 2) P volume =ᵐ[volume] chiSquaredPDF 1) ∧
      (∀ y > 0, chiSquaredPDFReal 1 y = (√(2 * π * y))⁻¹ * Real.exp (-y / 2)) ∧
      (∀ y < 0, chiSquaredPDFReal 1 y = 0) ∧
      (∀ y ≥ 0, cdf (P.map (fun ω ↦ X ω ^ 2)) y =
        cdf (gaussianReal 0 1) (√y) - cdf (gaussianReal 0 1) (-√y)) ∧
      (∀ y ≤ 0, cdf (P.map (fun ω ↦ X ω ^ 2)) y = 0) ∧
      (∀ y > 0, HasDerivAt (cdf (P.map (fun ω ↦ X ω ^ 2)))
        ((√(2 * π * y))⁻¹ * Real.exp (-y / 2)) y) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hlaw : HasLaw (fun ω ↦ X ω ^ 2) (chiSquaredMeasure 1) P :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable.comp_aemeasurable hX.aemeasurable,
      by change P.map ((fun x : ℝ ↦ x ^ 2) ∘ X) = chiSquaredMeasure 1
         rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable, hX.map_eq,
           gaussianReal_map_sq]⟩
  have hpdf_eq : ∀ y > 0, chiSquaredPDFReal 1 y = (√(2 * π * y))⁻¹ * Real.exp (-y / 2) := by
    intro y hy
    rw [chiSquaredPDFReal_of_nonneg hy.le, Real.Gamma_one_half_eq,
      show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hy.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show √(2 * π * y) = √2 * √π * √y by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]]
    field_simp
  have hcdf_pos : ∀ y ≥ 0, cdf (P.map (fun ω ↦ X ω ^ 2)) y =
      cdf (gaussianReal 0 1) (√y) - cdf (gaussianReal 0 1) (-√y) := fun y hy ↦ by
    have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic y = Icc (-√y) (√y) := by ext x; exact sq_le_iff hy
    rw [hlaw.map_eq, cdf_eq_real, ← gaussianReal_map_sq, measureReal_def,
      Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← measureReal_def,
      measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith [Real.sqrt_nonneg y])
        Ioo_subset_Icc_self le_rfl]; simp
  have hcdf_nonpos : ∀ y ≤ 0, cdf (P.map (fun ω ↦ X ω ^ 2)) y = 0 := fun y hy ↦ by
    have h0 : chiSquaredMeasure 1 (Iic 0) = 0 := by
      simpa only [not_lt, ← Iic_def] using ae_iff.mp (ae_pos_chiSquaredMeasure (k := 1) one_pos)
    rw [cdf_eq_real, measureReal_def, hlaw.map_eq, measure_mono_null (Iic_subset_Iic.mpr hy) h0,
      ENNReal.toReal_zero]
  have hderiv : ∀ y > 0, HasDerivAt (cdf (P.map (fun ω ↦ X ω ^ 2)))
      ((√(2 * π * y))⁻¹ * Real.exp (-y / 2)) y := fun y hy ↦ by
    rw [hlaw.map_eq, ← hpdf_eq y hy]
    exact hasDerivAt_cdf_of_eq_withDensity
      (by rw [chiSquaredMeasure_eq_withDensity one_pos]; congr 1; ext t
          exact chiSquaredPDF_eq_ofReal 1 t)
      (measurable_chiSquaredPDFReal 1).aemeasurable
      (ae_of_all _ (chiSquaredPDFReal_nonneg zero_le_one))
      ((((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_id)).inv₀
        (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hy)).ne').mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const 2))).congr
          (by filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz; exact (hpdf_eq z hz).symm))
  exact ⟨hlaw, hasPDF_of_hasLaw_chiSquaredMeasure one_pos hlaw,
    pdf_eq_chiSquaredPDF_of_hasLaw_chiSquaredMeasure one_pos hlaw, hpdf_eq,
    fun y hy ↦ chiSquaredPDFReal_of_neg hy, hcdf_pos, hcdf_nonpos, hderiv⟩

/-- Erratum (`dist.tex:2039, 2045`): line 2039 prints `P(X ≤ -√y) + P(X ≤ √y)` instead of
`P(X ≤ √y) - P(X ≤ -√y)` (yielding `1 ≠ cdf (chiSquaredMeasure 1) y` for every `y > 0`), and
line 2045 prints `F_X(-y) + F_Y(y) ≠ F_Y(y)`. -/
theorem gaussian_sq_cdf_erratum :
    (∀ y > 0, cdf (gaussianReal 0 1) (-√y) + cdf (gaussianReal 0 1) (√y) = 1 ∧
      cdf (chiSquaredMeasure 1) y < 1 ∧
      cdf (gaussianReal 0 1) (-√y) + cdf (gaussianReal 0 1) (√y) ≠
        cdf (chiSquaredMeasure 1) y) ∧
      (∀ y : ℝ, cdf (gaussianReal 0 1) (-y) + cdf (chiSquaredMeasure 1) y ≠
        cdf (chiSquaredMeasure 1) y) := by
  have _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  refine ⟨fun y hy ↦ ?_, fun y h ↦ by linarith [cdf_gaussianReal_pos 0 one_ne_zero (-y)]⟩
  have hid := (derived_sq_std_gaussian_chiSquared
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 1) (gaussianReal 0 1))).2.2.2.2.2.1 y hy.le
  rw [gaussianReal_map_sq] at hid
  have hlt1 : cdf (chiSquaredMeasure 1) y < 1 := by
    rw [hid]
    linarith [cdf_gaussianReal_lt_one 0 one_ne_zero (√y), cdf_gaussianReal_pos 0 one_ne_zero (-√y)]
  have hsum : cdf (gaussianReal 0 1) (-√y) + cdf (gaussianReal 0 1) (√y) = 1 := by
    rw [cdf_gaussianReal_zero_one_neg]; ring
  exact ⟨hsum, hlt1, by rw [hsum]; exact hlt1.ne'⟩

/-- Example (`dist.tex:2067-2103`): if $X \sim \mathcal{N}(0, 1)$ and $Y = \exp(X)$, then
$Y \sim \mathrm{LogNormal}(0, 1)$ with PDF $\frac{1}{\sqrt{2\pi}\,y} e^{-(\ln y)^2 / 2}$ on
$(0, \infty)$ and $F_Y(y) = F_X(\ln y)$ for $y > 0$. -/
theorem derived_exp_std_gaussian_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ Real.exp (X ω)) (logNormalMeasure 0 1) P ∧
      HasPDF (fun ω ↦ Real.exp (X ω)) P volume ∧
      (pdf (fun ω ↦ Real.exp (X ω)) P volume =ᵐ[volume] logNormalPDF 0 1) ∧
      (∀ y > 0, logNormalPDFReal 0 1 y =
        (y * √(2 * π))⁻¹ * Real.exp (-(Real.log y) ^ 2 / 2)) ∧
      (∀ y ≤ 0, logNormalPDFReal 0 1 y = 0) ∧
      (∀ y > 0, cdf (P.map (fun ω ↦ Real.exp (X ω))) y =
        cdf (gaussianReal 0 1) (Real.log y)) ∧
      (∀ y ≤ 0, cdf (P.map (fun ω ↦ Real.exp (X ω))) y = 0) ∧
      (∀ y > 0, HasDerivAt (cdf (P.map (fun ω ↦ Real.exp (X ω))))
        (logNormalPDFReal 0 1 y) y) := by
  have hlaw : HasLaw (fun ω ↦ Real.exp (X ω)) (logNormalMeasure 0 1) P :=
    ⟨Real.continuous_exp.measurable.aemeasurable.comp_aemeasurable hX.aemeasurable, by
      change P.map (Real.exp ∘ X) = logNormalMeasure 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable Real.continuous_exp.measurable.aemeasurable
        hX.aemeasurable, hX.map_eq, ← logNormalMeasure_map_exp]⟩
  have hpdf_pos : ∀ y > 0, logNormalPDFReal 0 1 y =
      (y * √(2 * π))⁻¹ * Real.exp (-(Real.log y) ^ 2 / 2) := fun y hy ↦ by
    rw [logNormalPDFReal_of_pos hy]; simp
  exact ⟨hlaw, hasPDF_of_hasLaw_logNormalMeasure one_ne_zero hlaw,
    pdf_eq_logNormalPDF_of_hasLaw_logNormalMeasure one_ne_zero hlaw, hpdf_pos,
    fun y hy ↦ logNormalPDFReal_of_nonpos hy 0 1,
    fun y hy ↦ by
      rw [hlaw.map_eq, cdf_logNormalMeasure_eq 0 one_ne_zero y,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy), cdf_gaussianReal_zero_one]; simp,
    fun y hy ↦ by
      rw [hlaw.map_eq, cdf_logNormalMeasure_eq 0 one_ne_zero y,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h],
    fun y hy ↦ by
      rw [hlaw.map_eq]
      exact hasDerivAt_cdf_of_eq_withDensity
        (by rw [logNormalMeasure_eq_withDensity 0 one_ne_zero]; congr 1; ext t
            exact logNormalPDF_eq_ofReal 0 1 t)
        (measurable_logNormalPDFReal 0 1).aemeasurable (ae_of_all _ (logNormalPDFReal_nonneg 0 1))
        ((((continuousAt_id.mul continuousAt_const).inv₀
          (mul_pos hy (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))).ne').mul
          (Real.continuous_exp.continuousAt.comp
            (((Real.continuousAt_log hy.ne').pow 2).neg.div_const 2))).congr
          (by filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz; exact (hpdf_pos z hz).symm))⟩

/-- Erratum (`dist.tex:2082, 2097`): line 2082 copy-pastes `F_X(-y) + F_Y(y) ≠ F_Y(y)` from the
previous $Y = X^2$ example, and line 2097 reuses the $\chi^2_1$ plot `DDNPDF-01.png`
(`logNormalPDFReal 0 1 1 ≠ chiSquaredPDFReal 1 1`). -/
theorem lognormal_copy_paste_erratum :
    (∀ y : ℝ, cdf (gaussianReal 0 1) (-y) + cdf (logNormalMeasure 0 1) y ≠
      cdf (logNormalMeasure 0 1) y) ∧
      logNormalPDFReal 0 1 1 ≠ chiSquaredPDFReal 1 1 := by
  refine ⟨fun y h ↦ by linarith [cdf_gaussianReal_pos 0 one_ne_zero (-y)], fun heq ↦ ?_⟩
  rw [logNormalPDFReal_of_pos one_pos, chiSquaredPDFReal_of_nonneg zero_le_one,
    Real.log_one, Real.Gamma_one_half_eq] at heq
  simp only [NNReal.coe_one, mul_one, one_mul, sub_zero, zero_div, zero_pow two_ne_zero, neg_zero,
    Real.exp_zero, Real.one_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul two_pos.le π] at heq
  have hpos : 0 < √(2 * π) := by positivity
  have hexp : Real.exp (-1 / 2 : ℝ) = 1 := by
    have := congrArg (· * √(2 * π)) heq
    simp only [inv_mul_cancel₀ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)]

end UnivariateTransformationExamples

/-! ### 3. Functions of Independent Jointly Continuous Random Variables -/

section IndepFunctions

private lemma hasBivariatePDF_of_indepFun_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ}
    (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x) (hfY_meas : Measurable fY)
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    Measure.map (fun ω ↦ (X ω, Y ω)) P =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
    hX.map_eq, hY.map_eq, prod_withDensity hfX_meas.ennreal_ofReal hfY_meas.ennreal_ofReal,
    ← Measure.volume_eq_prod]
  congr 1; ext p; exact (ENNReal.ofReal_mul (hfX_nn p.1)).symm

private lemma bivariate_transform_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hfX_meas : Measurable fX)
    (hfX_nn : ∀ x, 0 ≤ fX x) (hfY_meas : Measurable fY) (hXY : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P)
    {T : ℝ × ℝ → ℝ} (hT : Measurable T) {K : ℝ → ℝ → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (hK_nn : ∀ x z, 0 ≤ K x z)
    (hchange : ∀ x : ℝ, x ≠ 0 → ∀ B : Set ℝ, MeasurableSet B →
      ∫⁻ y : ℝ, (T ⁻¹' B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) (x, y) =
        ∫⁻ z in B, ENNReal.ofReal (K x z)) :
    let q : ℝ → ℝ := fun z ↦ ∫ x, K x z
    (P.map (fun ω ↦ T (X ω, Y ω)) = volume.withDensity fun z ↦ ENNReal.ofReal (q z)) ∧
      HasPDF (fun ω ↦ T (X ω, Y ω)) P volume ∧
      (pdf (fun ω ↦ T (X ω, Y ω)) P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (q z)) ∧
      (∀ᵐ z ∂volume, Integrable (fun x ↦ K x z) volume) ∧ (∫ z, q z = 1) := by
  intro q
  let Q : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ x, ENNReal.ofReal (K x z)
  have hQ_meas : Measurable Q := Measurable.lintegral_prod_left hK_meas.ennreal_ofReal
  have hmap_Q : P.map (fun ω ↦ T (X ω, Y ω)) = volume.withDensity Q := by
    refine Measure.ext fun B hB ↦ ?_
    have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) :=
      ((hfX_meas.comp measurable_fst).mul (hfY_meas.comp measurable_snd)).ennreal_ofReal
    change (P.map (T ∘ fun ω ↦ (X ω, Y ω))) B = (volume.withDensity Q) B
    rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable),
      hasBivariatePDF_of_indepFun_withDensity hfX_meas hfX_nn hfY_meas hXY hX hY,
      Measure.map_apply hT hB, withDensity_apply _ (hT hB), withDensity_apply _ hB,
      ← lintegral_indicator (hT hB), Measure.volume_eq_prod,
      lintegral_prod _ (hprod_meas.indicator (hT hB)).aemeasurable]
    have hcon : (fun x : ℝ ↦ ∫⁻ y : ℝ,
        (T ⁻¹' B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) (x, y)) =ᵐ[volume]
        fun x : ℝ ↦ ∫⁻ z : ℝ,
          (Prod.snd ⁻¹' B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2)) (x, z) := by
      filter_upwards [ae_compl_singleton 0] with x hx
      rw [hchange x hx B hB, ← lintegral_indicator hB]
      exact lintegral_congr fun z ↦ by by_cases hz : z ∈ B <;> simp [hz]
    have hKi : AEMeasurable
        ((Prod.snd ⁻¹' B).indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2))
        (volume : Measure (ℝ × ℝ)) :=
      (hK_meas.ennreal_ofReal.indicator (measurable_snd hB)).aemeasurable
    rw [lintegral_congr_ae hcon, ← lintegral_prod _ hKi, lintegral_prod_symm _ hKi,
      ← lintegral_indicator hB]
    exact lintegral_congr fun z ↦ by by_cases hz : z ∈ B <;> simp [Q, hz]
  have hQ_int1 : ∫⁻ z, Q z = 1 := by
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) hmap_Q
    simpa [withDensity_apply _ MeasurableSet.univ, Measure.map_apply, measure_univ] using h1.symm
  have hint_ae : ∀ᵐ z ∂volume, Integrable (fun x ↦ K x z) volume := by
    filter_upwards [ae_lt_top' hQ_meas.aemeasurable (by rw [hQ_int1]; exact ENNReal.one_ne_top)]
      with z hz
    exact ⟨(hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
      by simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (hK_nn _ z)] using hz⟩
  have hmap : P.map (fun ω ↦ T (X ω, Y ω)) = volume.withDensity fun z ↦ ENNReal.ofReal (q z) :=
    hmap_Q.trans (withDensity_congr_ae <| hint_ae.mono fun z hz ↦
      (ofReal_integral_eq_lintegral_ofReal hz (Eventually.of_forall fun _ ↦ hK_nn _ z)).symm)
  have hq_meas : Measurable q := hK_meas.stronglyMeasurable.integral_prod_left.measurable
  have hlaw : HasLaw (fun ω ↦ T (X ω, Y ω)) (volume.withDensity fun z ↦ ENNReal.ofReal (q z)) P :=
    ⟨hT.aemeasurable.comp_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable), hmap⟩
  have hq_int : ∫ z, q z = 1 := by
    have h1 := integral_withDensity_ofReal (μ := volume) hq_meas.aemeasurable
      (ae_of_all _ fun z ↦ integral_nonneg fun x ↦ hK_nn x z) (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, ← hmap, integral_const, probReal_univ] at h1
    exact h1.symm
  exact ⟨hmap, hasPDF_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw,
    pdf_eq_of_hasLaw_withDensity hq_meas.ennreal_ofReal.aemeasurable hlaw, hint_ae, hq_int⟩

private lemma lintegral_preimage_slice {fX fY : ℝ → ℝ} {T : ℝ × ℝ → ℝ} {x : ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) {ψ ψ' : ℝ → ℝ} (himg : ψ '' univ = univ)
    (hderiv : ∀ z, HasDerivAt ψ (ψ' z) z) (hinj : Injective ψ) (hinv : ∀ z, T (x, ψ z) = z)
    {k : ℝ → ℝ} (hk : ∀ z, fX x * fY (ψ z) * |ψ' z| = k z) :
    ∫⁻ y : ℝ, (T ⁻¹' B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) (x, y) =
      ∫⁻ z in B, ENNReal.ofReal (k z) := by
  have hlin := lintegral_image_eq_lintegral_abs_deriv_mul (f := ψ) (f' := ψ') MeasurableSet.univ
    (fun z _ ↦ (hderiv z).hasDerivWithinAt) (fun _ _ _ _ h ↦ hinj h)
    (fun y ↦ (T ⁻¹' B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) (x, y))
  rw [himg, setLIntegral_univ] at hlin
  rw [hlin, setLIntegral_univ, ← lintegral_indicator hB]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ B
  · simp [hz, hinv z, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |ψ' z|, hk z]
  · simp [hz, hinv z]

/-- Corollary (`dist.tex:2105-2118`): ratio $Z = Y / X$ of independent continuous RVs has PDF
$f_Z(z) = \int f_X(x)\,f_Y(xz)\,|x|\,dx$ and $P(X = 0) = 0$. -/
theorem indep_ratio_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfY_meas : Measurable fY) (hfY_nn : ∀ y, 0 ≤ fY y) (hXY : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    let q : ℝ → ℝ := fun z ↦ ∫ x, fX x * fY (x * z) * |x|
    P {ω | X ω = 0} = 0 ∧
      (P.map (fun ω ↦ Y ω / X ω) = volume.withDensity fun z ↦ ENNReal.ofReal (q z)) ∧
      HasPDF (fun ω ↦ Y ω / X ω) P volume ∧
      (pdf (fun ω ↦ Y ω / X ω) P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (q z)) ∧
      (∀ᵐ z ∂volume, Integrable (fun x ↦ fX x * fY (x * z) * |x|) volume) ∧
      (∫ z, q z = 1) := by
  have hX0 : P {ω | X ω = 0} = 0 := by
    rw [show {ω | X ω = 0} = X ⁻¹' {0} from rfl,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton 0),
      hX.map_eq, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp
  have hK_meas : Measurable (Function.uncurry fun x z : ℝ ↦ fX x * fY (x * z) * |x|) :=
    ((hfX_meas.comp measurable_fst).mul (hfY_meas.comp (measurable_fst.mul measurable_snd))).mul
      (continuous_abs.measurable.comp measurable_fst)
  exact ⟨hX0, bivariate_transform_pdf hfX_meas hfX_nn hfY_meas hXY hX hY
    (T := fun p : ℝ × ℝ ↦ p.2 / p.1) (by fun_prop) hK_meas
    (fun x z ↦ mul_nonneg (mul_nonneg (hfX_nn x) (hfY_nn _)) (abs_nonneg x))
    fun x hx B hB ↦ lintegral_preimage_slice hB (ψ := fun z ↦ x * z) (ψ' := fun _ ↦ x)
      (eq_univ_iff_forall.mpr fun y ↦ ⟨y / x, mem_univ _, mul_div_cancel₀ y hx⟩)
      (fun z ↦ ((hasDerivAt_id z).const_mul x).congr_deriv (mul_one x))
      (fun _ _ h ↦ mul_left_cancel₀ hx h) (fun z ↦ mul_div_cancel_left₀ z hx) fun _ ↦ rfl⟩

/-- Corollary (`dist.tex:2120-2133`): product $Z = X Y$ of independent continuous RVs has PDF
$f_Z(z) = \int f_X(x)\,f_Y(z / x)\,|x|^{-1}\,dx$. -/
theorem indep_mul_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfY_meas : Measurable fY) (hfY_nn : ∀ y, 0 ≤ fY y) (hXY : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    let q : ℝ → ℝ := fun z ↦ ∫ x, fX x * fY (z / x) * |x|⁻¹
    (P.map (fun ω ↦ X ω * Y ω) = volume.withDensity fun z ↦ ENNReal.ofReal (q z)) ∧
      HasPDF (fun ω ↦ X ω * Y ω) P volume ∧
      (pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (q z)) ∧
      (∀ᵐ z ∂volume, Integrable (fun x ↦ fX x * fY (z / x) * |x|⁻¹) volume) ∧
      (∫ z, q z = 1) := by
  have hK_meas : Measurable (Function.uncurry fun x z : ℝ ↦ fX x * fY (z / x) * |x|⁻¹) :=
    ((hfX_meas.comp measurable_fst).mul (hfY_meas.comp (measurable_snd.div measurable_fst))).mul
      (continuous_abs.measurable.comp measurable_fst).inv
  exact bivariate_transform_pdf hfX_meas hfX_nn hfY_meas hXY hX hY
    (T := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop) hK_meas
    (fun x z ↦ mul_nonneg (mul_nonneg (hfX_nn x) (hfY_nn _)) (inv_nonneg.mpr (abs_nonneg x)))
    fun x hx B hB ↦ lintegral_preimage_slice hB (ψ := fun z ↦ z / x) (ψ' := fun _ ↦ x⁻¹)
      (eq_univ_iff_forall.mpr fun y ↦ ⟨y * x, mem_univ _, mul_div_cancel_right₀ y hx⟩)
      (fun z ↦ ((hasDerivAt_id z).div_const x).congr_deriv (one_div x))
      (fun _ _ h ↦ (div_left_inj₀ hx).mp h) (fun z ↦ mul_div_cancel₀ z hx)
      fun _ ↦ by rw [abs_inv]

/-- Theorem (`dist.tex:2135-2148`): sum $Z = X + Y$ of independent continuous RVs has
convolution PDF $f_Z(z) = \int f_X(x)\,f_Y(z - x)\,dx$. -/
theorem indep_add_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hfX_meas : Measurable fX) (hfX_nn : ∀ x, 0 ≤ fX x)
    (hfY_meas : Measurable fY) (hfY_nn : ∀ y, 0 ≤ fY y) (hXY : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (fX x)) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P) :
    let q : ℝ → ℝ := fun z ↦ ∫ x, fX x * fY (z - x)
    (P.map (fun ω ↦ X ω + Y ω) = volume.withDensity fun z ↦ ENNReal.ofReal (q z)) ∧
      HasPDF (fun ω ↦ X ω + Y ω) P volume ∧
      (pdf (fun ω ↦ X ω + Y ω) P volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (q z)) ∧
      (∀ᵐ z ∂volume, Integrable (fun x ↦ fX x * fY (z - x)) volume) ∧
      (∫ z, q z = 1) := by
  have hK_meas : Measurable (Function.uncurry fun x z : ℝ ↦ fX x * fY (z - x)) :=
    (hfX_meas.comp measurable_fst).mul (hfY_meas.comp (measurable_snd.sub measurable_fst))
  exact bivariate_transform_pdf hfX_meas hfX_nn hfY_meas hXY hX hY
    (T := fun p : ℝ × ℝ ↦ p.1 + p.2) (by fun_prop) hK_meas
    (fun x z ↦ mul_nonneg (hfX_nn x) (hfY_nn _))
    fun x _ B hB ↦ lintegral_preimage_slice hB (ψ := fun z ↦ z - x) (ψ' := fun _ ↦ 1)
      (eq_univ_iff_forall.mpr fun y ↦ ⟨y + x, mem_univ _, add_sub_cancel_right y x⟩)
      (fun z ↦ (hasDerivAt_id z).sub_const x) (fun _ _ ↦ sub_left_injective.eq_iff.mp)
      (fun z ↦ by ring) fun _ ↦ by simp

/-- Triangular convolution PDF of $X + Y$ for independent $X, Y \sim \mathrm{Unif}(0, 1)$
(`dist.tex:2150-2194`, `CUConv-01.png`). -/
noncomputable def triangularSumPDF (z : ℝ) : ℝ :=
  if z ∈ Icc (0 : ℝ) 1 then z else if z ∈ Ioc (1 : ℝ) 2 then 2 - z else 0

/-- Definitional unfolding of `triangularSumPDF`. -/
theorem triangularSumPDF_def :
    triangularSumPDF = fun z : ℝ ↦
      if z ∈ Icc (0 : ℝ) 1 then z else if z ∈ Ioc (1 : ℝ) 2 then 2 - z else 0 := by rfl

/-- Pointwise evaluation of `triangularSumPDF`. -/
@[simp]
theorem triangularSumPDF_apply (z : ℝ) :
    triangularSumPDF z =
      if z ∈ Icc (0 : ℝ) 1 then z else if z ∈ Ioc (1 : ℝ) 2 then 2 - z else 0 := by rfl

/-- Example (`dist.tex:2150-2194`, `CUConv-01.png`, `CUnConv-02.png`): for independent
$X, Y \sim \mathrm{Unif}(0, 1)$, $X + Y \sim \mathrm{IrwinHall}(2)$ with PDF `triangularSumPDF`. -/
theorem uniform_zero_one_sum_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformMeasure 0 1) P) (hY : HasLaw Y (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (irwinHallMeasure 2) P ∧
      (∀ z : ℝ, irwinHallPDFReal 2 z = triangularSumPDF z) ∧
      (∀ z : ℝ, (∫ x, uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z - x)) = triangularSumPDF z) ∧
      (P.map (fun ω ↦ X ω + Y ω) = volume.withDensity fun z ↦ ENNReal.ofReal (triangularSumPDF z)) ∧
      HasPDF (fun ω ↦ X ω + Y ω) P volume ∧
      (pdf (fun ω ↦ X ω + Y ω) P volume =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (triangularSumPDF z)) ∧
      (∀ z : ℝ, HasDerivAt (cdf (P.map (fun ω ↦ X ω + Y ω))) (triangularSumPDF z) z) := by
  have hlaw : HasLaw (fun ω ↦ X ω + Y ω) (irwinHallMeasure 2) P := by
    rw [← irwinHallMeasure_one] at hX hY; exact hXY.hasLaw_add_irwinHallMeasure hX hY
  have hirwin : ∀ z : ℝ, irwinHallPDFReal 2 z = triangularSumPDF z := fun z ↦ by
    rw [irwinHallPDFReal_eq (n := 2) le_rfl z, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, triangularSumPDF_apply]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, Nat.factorial_one, div_one, pow_two, one_mul,
      neg_one_mul, Nat.reduceSub, Nat.cast_zero, sub_zero]
    rcases le_or_gt z 0 with h0 | hz0
    · rcases eq_or_lt_of_le h0 with rfl | hlt
      · simp
      · simp [max_eq_right h0, max_eq_right (by linarith : z - 1 ≤ 0),
          max_eq_right (by linarith : z - 2 ≤ 0), hlt.not_ge, show ¬ 1 < z by linarith]
    · by_cases h1 : z ≤ 1
      · simp [max_eq_right (by linarith : z - 2 ≤ 0), hz0.le, h1]
      · by_cases h2 : z ≤ 2
        · simp [max_eq_left hz0.le, max_eq_left (by linarith : 0 ≤ z - 1), h1, not_le.mp h1, h2]
          ring
        · simp [max_eq_left hz0.le, max_eq_left (by linarith : 0 ≤ z - 1),
            max_eq_left (by linarith : 0 ≤ z - 2), h1, h2]; ring
  have hconv : ∀ z : ℝ, (∫ x, uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z - x)) =
      triangularSumPDF z := fun z ↦ by
    have hae : (fun x ↦ uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z - x)) =ᵐ[volume]
        (Ioo (max 0 (z - 1)) (min 1 z)).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_compl_pair (1 : ℝ) (z - 1)] with x hx
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      by_cases hmem : x ∈ Ioo (max 0 (z - 1)) (min 1 z)
      · have h := hmem; simp only [mem_Ioo, max_lt_iff, lt_min_iff] at h
        rw [indicator_of_mem hmem, uniformPDFReal_of_mem ⟨h.1.1, h.2.1.le⟩,
          uniformPDFReal_of_mem ⟨by linarith [h.2.2], by linarith [h.1.2]⟩]; norm_num
      · rw [indicator_of_notMem hmem]
        by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
        · rw [uniformPDFReal_of_mem hx1, sub_zero, inv_one, one_mul, uniformPDFReal_of_notMem
            fun h ↦ hmem ⟨max_lt hx1.1 (lt_of_le_of_ne (by linarith [h.2]) (Ne.symm hx.2)),
              lt_min (lt_of_le_of_ne hx1.2 hx.1) (by linarith [h.1])⟩]
        · rw [uniformPDFReal_of_notMem hx1, zero_mul]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const,
      smul_eq_mul, mul_one, triangularSumPDF_apply]
    rcases le_or_gt z 0 with h0 | hz0
    · rw [Ioo_eq_empty (not_lt_of_ge ((min_le_right 1 z).trans (h0.trans (le_max_left 0 _))))]
      rcases eq_or_lt_of_le h0 with rfl | hlt <;>
        [simp; simp [hlt.not_ge, show ¬ 1 < z by linarith]]
    · by_cases h1 : z ≤ 1
      · rw [max_eq_left (by linarith : z - 1 ≤ 0), min_eq_right h1,
          Real.volume_real_Ioo_of_le hz0.le]; simp [hz0.le, h1]
      · by_cases h2 : z ≤ 2
        · rw [max_eq_right (by linarith : 0 ≤ z - 1), min_eq_left (not_le.mp h1).le,
            Real.volume_real_Ioo_of_le (by linarith)]; simp [h1, not_le.mp h1, h2]; ring
        · rw [Ioo_eq_empty (not_lt_of_ge (by
              linarith [min_le_left (1 : ℝ) z, le_max_right (0 : ℝ) (z - 1)]))]
          simp [h1, h2]
  have hmap : P.map (fun ω ↦ X ω + Y ω) =
      volume.withDensity fun z ↦ ENNReal.ofReal (triangularSumPDF z) := by
    rw [hlaw.map_eq, irwinHallMeasure_eq_withDensity two_pos]
    congr 1; ext z; rw [irwinHallPDF_eq_ofReal, hirwin]
  exact ⟨hlaw, hirwin, hconv, hmap, hasPDF_of_hasLaw_irwinHallMeasure two_pos hlaw,
    (pdf_eq_irwinHallPDF_of_hasLaw_irwinHallMeasure hlaw).trans
      (Eventually.of_forall fun z ↦ by rw [irwinHallPDF_eq_ofReal, hirwin]),
    fun z ↦ by rw [hlaw.map_eq, ← hirwin z]; exact hasDerivAt_cdf_irwinHallMeasure le_rfl z⟩

/-- Product PDF $f_Z(z) = -\ln z = \ln(1/z)$ on $(0, 1]$ for independent
$X, Y \sim \mathrm{Unif}(0, 1)$ (`dist.tex:2196-2238`). -/
noncomputable def uniformProdPDF (z : ℝ) : ℝ :=
  if z ∈ Ioc (0 : ℝ) 1 then -Real.log z else 0

/-- Definitional unfolding of `uniformProdPDF`. -/
theorem uniformProdPDF_def :
    uniformProdPDF = fun z : ℝ ↦ if z ∈ Ioc (0 : ℝ) 1 then -Real.log z else 0 := by rfl

/-- Pointwise evaluation of `uniformProdPDF`. -/
@[simp]
theorem uniformProdPDF_apply (z : ℝ) :
    uniformProdPDF z = if z ∈ Ioc (0 : ℝ) 1 then -Real.log z else 0 := by rfl

/-- Example (`dist.tex:2196-2238`, `DDJCRV-01.png`): for independent
$X, Y \sim \mathrm{Unif}(0, 1)$ and $Z = X Y$, $F_Z(z) = \int_0^1 \min(1, z/y)\,dy = z - z \ln z$
and $f_Z(z) = -\ln z = \ln(1/z)$ on $(0, 1]$. -/
theorem uniform_zero_one_prod_cdf_and_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (uniformMeasure 0 1) P) (hY : HasLaw Y (uniformMeasure 0 1) P) :
    (∀ z : ℝ, (∫ x, uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z / x) * |x|⁻¹) =
        uniformProdPDF z) ∧
      (P.map (fun ω ↦ X ω * Y ω) = volume.withDensity fun z ↦ ENNReal.ofReal (uniformProdPDF z)) ∧
      HasPDF (fun ω ↦ X ω * Y ω) P volume ∧
      (pdf (fun ω ↦ X ω * Y ω) P volume =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (uniformProdPDF z)) ∧
      (∫ z, uniformProdPDF z = 1) ∧
      (∀ z ∈ Ioc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, min 1 (z / y)) = z - z * Real.log z) ∧
      (∀ z : ℝ, cdf (P.map (fun ω ↦ X ω * Y ω)) z =
        if z ≤ 0 then 0 else if 1 ≤ z then 1 else z - z * Real.log z) ∧
      (∀ z ∈ Ioc (0 : ℝ) 1, cdf (P.map (fun ω ↦ X ω * Y ω)) z = ∫ y in (0 : ℝ)..1, min 1 (z / y)) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (cdf (P.map (fun ω ↦ X ω * Y ω))) (-Real.log z) z ∧
          -Real.log z = Real.log (1 / z)) := by
  have hmul := indep_mul_pdf measurable_uniformPDFReal (uniformPDFReal_nonneg 0 1)
    measurable_uniformPDFReal (uniformPDFReal_nonneg 0 1) hXY
    (hasLaw_withDensity_of_uniform hX) (hasLaw_withDensity_of_uniform hY)
  have hconv : ∀ z : ℝ, (∫ x, uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z / x) * |x|⁻¹) =
      uniformProdPDF z := fun z ↦ by
    rw [uniformProdPDF_apply]; by_cases hz : z ∈ Ioc (0 : ℝ) 1
    · have heq : (fun x : ℝ ↦ uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z / x) * |x|⁻¹) =
          (Icc z 1).indicator (fun x : ℝ ↦ x⁻¹) := by
        ext x; by_cases hx : x ∈ Icc z 1
        · have hx0 : 0 < x := hz.1.trans_le hx.1
          rw [indicator_of_mem hx, uniformPDFReal_of_mem ⟨hx0, hx.2⟩,
            uniformPDFReal_of_mem ⟨div_pos hz.1 hx0, (div_le_one hx0).mpr hx.1⟩,
            abs_of_pos hx0]; norm_num
        · rw [indicator_of_notMem hx]; by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
          · rw [uniformPDFReal_of_mem hx1, sub_zero, inv_one, one_mul, uniformPDFReal_of_notMem
              fun h ↦ (one_lt_div hx1.1).mpr (lt_of_not_ge fun hzx ↦ hx ⟨hzx, hx1.2⟩) |>.not_ge
                h.2, zero_mul]
          · rw [uniformPDFReal_of_notMem hx1, zero_mul, zero_mul]
      rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hz.2, integral_inv_of_pos hz.1 zero_lt_one, one_div,
        Real.log_inv, ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    · have h0 : ∀ x, uniformPDFReal 0 1 x * uniformPDFReal 0 1 (z / x) * |x|⁻¹ = 0 := fun x ↦ by
        by_cases hx1 : x ∈ Ioc (0 : ℝ) 1
        · rw [uniformPDFReal_of_mem hx1, sub_zero, inv_one, one_mul, uniformPDFReal_of_notMem
            (by rcases le_or_gt z 0 with hz0 | hz0
                · exact fun h ↦ (div_nonpos_of_nonpos_of_nonneg hz0 hx1.1.le).not_gt h.1
                · exact fun h ↦ ((one_lt_div hx1.1).mpr (hx1.2.trans_lt (lt_of_not_ge fun h1 ↦
                    hz ⟨hz0, h1⟩))).not_ge h.2), zero_mul]
        · rw [uniformPDFReal_of_notMem hx1, zero_mul, zero_mul]
      simp [h0, hz]
  have hmap : P.map (fun ω ↦ X ω * Y ω) =
      volume.withDensity fun z ↦ ENNReal.ofReal (uniformProdPDF z) := by
    simpa only [hconv] using hmul.1
  have hmin_data : ∀ z ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun y ↦ min 1 (z / y)) volume 0 1 ∧
      (∫ y in (0 : ℝ)..1, min 1 (z / y)) = z - z * Real.log z := fun z hz ↦ by
    have hc1 : ∀ y ∈ uIoc (0 : ℝ) z, (1 : ℝ) = min 1 (z / y) := fun y hy ↦ by
      rw [uIoc_of_le hz.1.le] at hy; exact (min_eq_left ((one_le_div hy.1).mpr hy.2)).symm
    have hc2 : ∀ y ∈ uIoc z 1, z * y⁻¹ = min 1 (z / y) := fun y hy ↦ by
      rw [uIoc_of_le hz.2] at hy
      rw [min_eq_right ((div_le_one (hz.1.trans hy.1)).mpr hy.1.le), div_eq_mul_inv]
    have hi1 : IntervalIntegrable (fun y ↦ min 1 (z / y)) volume 0 z :=
      (intervalIntegrable_const (c := 1)).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc hc1)
    have hi2 : IntervalIntegrable (fun y ↦ min 1 (z / y)) volume z 1 :=
      (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ continuousOn_id fun y hy ↦ by
        rw [uIcc_of_le hz.2] at hy; exact (hz.1.trans_le hy.1).ne')).intervalIntegrable.congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc hc2)
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      ← intervalIntegral.integral_congr_ae (Eventually.of_forall hc1),
      ← intervalIntegral.integral_congr_ae (Eventually.of_forall hc2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hz.1 zero_lt_one, sub_zero, smul_eq_mul, mul_one, one_div, Real.log_inv]
    ring
  have hcdf_min : ∀ z ∈ Ioc (0 : ℝ) 1,
      cdf (P.map (fun ω ↦ X ω * Y ω)) z = ∫ y in (0 : ℝ)..1, min 1 (z / y) := fun z hz ↦ by
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ z} :=
      measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
    have hunif : uniformMeasure 0 1 = volume.restrict (Ioc 0 1) := by
      rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    have hmeas_mul : AEMeasurable (fun ω ↦ X ω * Y ω) P := hX.aemeasurable.mul hY.aemeasurable
    rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hmeas_mul measurableSet_Iic,
      show (fun ω ↦ X ω * Y ω) ⁻¹' Iic z = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ z}
        from rfl,
      ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hS,
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
      hX.map_eq, hY.map_eq, Measure.prod_apply_symm hS]
    have hslice : (fun y : ℝ ↦
          uniformMeasure 0 1 ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ z})) =ᵐ[
        uniformMeasure 0 1] fun y : ℝ ↦ ENNReal.ofReal (min 1 (z / y)) := by
      filter_upwards [ae_mem_Ioc_uniformMeasure] with y hy
      rw [hunif, Measure.restrict_apply (hS.preimage (by fun_prop)),
        show ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ≤ z}) ∩ Ioc 0 1 =
          Ioc 0 (min 1 (z / y)) from by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioc]
          exact ⟨fun ⟨hxy, hx0, hx1⟩ ↦ ⟨hx0, le_min hx1 ((le_div_iff₀ hy.1).mpr hxy)⟩,
            fun ⟨hx0, hx⟩ ↦ ⟨(le_div_iff₀ hy.1).mp (hx.trans (min_le_right _ _)),
              hx0, hx.trans (min_le_left _ _)⟩⟩, Real.volume_Ioc, sub_zero]
    rw [lintegral_congr_ae hslice, hunif, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hmin_data z hz).1)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        le_min zero_le_one (div_nonneg hz.1.le hy.1.le)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        le_min zero_le_one (div_nonneg hz.1.le hy.1.le)),
      ← intervalIntegral.integral_of_le zero_le_one]
  have hae_XY : ∀ᵐ ω ∂P, X ω ∈ Ioc (0 : ℝ) 1 ∧ Y ω ∈ Ioc (0 : ℝ) 1 :=
    (ae_of_ae_map hX.aemeasurable (by rw [hX.map_eq]; exact ae_mem_Ioc_uniformMeasure)).and
      (ae_of_ae_map hY.aemeasurable (by rw [hY.map_eq]; exact ae_mem_Ioc_uniformMeasure))
  have hcdf_eq : ∀ z : ℝ, cdf (P.map (fun ω ↦ X ω * Y ω)) z =
      if z ≤ 0 then 0 else if 1 ≤ z then 1 else z - z * Real.log z := fun z ↦ by
    have hmeas_mul : AEMeasurable (fun ω ↦ X ω * Y ω) P := hX.aemeasurable.mul hY.aemeasurable
    by_cases hz0 : z ≤ 0
    · simp only [hz0, ite_true]; exact cdf_map_eq_zero_of_ae hmeas_mul
        (hae_XY.mono fun ω ⟨hx, hy⟩ hle ↦ (mul_pos hx.1 hy.1).not_ge (hle.trans hz0))
    · simp only [hz0, ite_false]; by_cases hz1 : 1 ≤ z
      · simp only [hz1, ite_true]; exact cdf_map_eq_one_of_ae hmeas_mul
          (hae_XY.mono fun ω ⟨hx, hy⟩ ↦ by nlinarith [hx.1, hx.2, hy.1, hy.2, hz1])
      · have hzoo : z ∈ Ioc (0 : ℝ) 1 := ⟨not_le.mp hz0, (not_le.mp hz1).le⟩
        simp only [hz1, ite_false]; rw [hcdf_min z hzoo, (hmin_data z hzoo).2]
  refine ⟨hconv, hmap, hmul.2.1, by simpa only [hconv] using hmul.2.2.1,
    by simpa only [hconv] using hmul.2.2.2.2, fun z hz ↦ (hmin_data z hz).2, hcdf_eq, hcdf_min,
    fun z hz ↦ ⟨?_, by rw [one_div, Real.log_inv]⟩⟩
  simpa [uniformProdPDF_apply, Ioo_subset_Ioc_self hz] using
    hasDerivAt_cdf_of_eq_withDensity hmap
      (Real.measurable_log.neg.ite measurableSet_Ioc measurable_const).aemeasurable
      (ae_of_all _ fun t ↦ by
        rw [uniformProdPDF_apply]; split_ifs with ht
        · exact neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
        · exact le_rfl)
      ((Real.continuousAt_log hz.1.ne').neg.congr
        (by filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
            rw [uniformProdPDF_apply,
              ite_eq_left_iff.mpr fun h ↦ absurd (Ioo_subset_Ioc_self ht) h]; rfl))

end IndepFunctions

end Papers.arxiv_2401_08622
