module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samyajoy Pal, Christian Heumann,
   "Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models",
   arXiv:2403.12158 (v1), https://arxiv.org/abs/2403.12158. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12158.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# DMM Estimation, Exact KL Properties, and Monte Carlo Estimator (`arXiv:2403.12158v1`)

Formalization of Sections 1, 2.1, and 2.2 of Samyajoy Pal and Christian Heumann,
*"Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models"*
(`arXiv:2403.12158v1`, 2024).

## Main declarations

* Exact KL properties on Dirichlet Mixture Models (Section 1):
  `dirichletMixtureMeasure_absolutelyContinuous`, `klDiv_dmm_eq_chart`, `dmmKL_self`,
  `dmmKL_eq_zero_iff`, `dmmKL_nonneg`, `integrable_dmmChartPDFReal_mul_log_other`, `dmmKL_ne_top`,
  `toReal_klDiv_dmm_eq_chart_integral`.
* DMM estimation, responsibilities, and Hard EM (Section 2.1):
  `dmmResponsibility_nonneg`, `sum_dmmResponsibility_eq_one`, `dmmResponsibility_le_one`,
  `classificationLogLikelihood_le_dmmLogLikelihood`, `hardEMWeightEstimate_nonneg`,
  `sum_hardEMWeightEstimate_eq_one`, `hardEMWeightEstimate_maximizes_logLikelihood`,
  `hasDerivAt_dirichletLogDensity`, `dirichletLogDensityGrad_eq_zero_iff`,
  `dirichletClusterLogLikelihood_stationarity_iff`.
* Monte Carlo KL estimator (Section 2.2):
  `integrable_dmmLogDensityRatio`, `integral_dmmLogDensityRatio_eq_toReal_klDiv`,
  `integral_monteCarloKL`, `monteCarloKL_tendsto_ae`, `monteCarloKL_tendsto_ae_infinitePi`,
  `memLp_log_eval_dirichletMeasure_two`, `memLp_dmmLogDensityRatio_two`,
  `variance_monteCarloKL`, `twoStageChartSampling_eq_withDensity`,
  `monteCarloKL_self`, `monteCarloKL_not_nonneg`, `monteCarloKL_not_self_identifying_finite`.

## Source correspondence

* `main.tex` (`arXiv:2403.12158v1`), Sections 1, 2.1, 2.2:
  - Divergence properties (`main.tex:50-54`): `dmmKL_self`, `dmmKL_eq_zero_iff`, `dmmKL_nonneg`.
  - Responsibilities & Hard EM (`main.tex:87-104`): `sum_dmmResponsibility_eq_one`,
    `hardEMWeightEstimate_maximizes_logLikelihood`,
    `dirichletClusterLogLikelihood_stationarity_iff`.
  - Monte Carlo KL (`main.tex:111-123`): `integral_dmmLogDensityRatio_eq_toReal_klDiv`,
    `monteCarloKL_tendsto_ae`, `variance_monteCarloKL`, `monteCarloKL_self`,
    `monteCarloKL_not_nonneg`, `monteCarloKL_not_self_identifying_finite`.

## Formalization Notes

None for Sections 1, 2.1, or 2.2; see `README.md#formalization-notes` for Section 2.3.
-/

public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_12158

section SharedHelpers

private lemma integrable_sum_fun {κ X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) (f : κ → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_fun {κ X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) (f : κ → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_fun s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma ae_mem_dirichletChartRegion_dmm {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) :
    ∀ᵐ x ∂((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)),
      x ∈ TauCeti.Probability.dirichletChartRegion i₀ := by
  rw [ae_withDensity_iff (measurable_dmmChartPDF pi α i₀)]
  refine ae_of_all _ fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [dmmChartPDF_eq_ofReal, dmmChartPDFReal_of_notMem pi α i₀ hnot, ENNReal.ofReal_zero]

private lemma exists_pos_weight {A : Type*} (pi : StdSimplex ℝ≥0 A) :
    ∃ a₀ : A, 0 < (pi.weights a₀ : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := pi.support_weights_nonempty
  exact ⟨a₀, Finsupp.mem_support_iff.mp ha₀ |>.bot_lt⟩

private lemma abs_log_dmmChartPDFReal_le {B ι : Type*} [Fintype B] [Fintype ι] [DecidableEq ι]
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι)
    {b₀ : B} (hb₀ : 0 < (ω.weights b₀ : ℝ)) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    |Real.log (dmmChartPDFReal ω β i₀ x)| ≤
      |Real.log (ω.weights b₀ : ℝ)| +
        ∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)| := by
  have hBne : (Finset.univ : Finset B).Nonempty := ⟨b₀, Finset.mem_univ b₀⟩
  obtain ⟨b₁, _, hb₁⟩ :=
    Finset.exists_max_image (Finset.univ : Finset B)
      (fun b ↦ TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x) hBne
  have hg_pos : 0 < dmmChartPDFReal ω β i₀ x := dmmChartPDFReal_pos_of_mem ω hβ i₀ hx
  have hg_le_max :
      dmmChartPDFReal ω β i₀ x ≤ TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x := by
    rw [dmmChartPDFReal_apply]
    calc ∑ b : B, (ω.weights b : ℝ) * TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x
        ≤ ∑ b : B, (ω.weights b : ℝ) *
            TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hb₁ b (Finset.mem_univ b)) (ω.weights b).coe_nonneg
      _ = (∑ b : B, (ω.weights b : ℝ)) *
            TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x := by
          rw [← Finset.sum_mul]
      _ = TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x := by
          have hw : ∑ b : B, (ω.weights b : ℝ) = 1 := by exact_mod_cast ω.total_of_fintype
          rw [hw, one_mul]
  have hlow_term :
      (ω.weights b₀ : ℝ) * TauCeti.Probability.dirichletChartPDFReal (β b₀) i₀ x ≤
        dmmChartPDFReal ω β i₀ x := by
    rw [dmmChartPDFReal_apply]
    exact Finset.single_le_sum (fun b _ ↦ mul_nonneg (ω.weights b).coe_nonneg
      (TauCeti.Probability.dirichletChartPDFReal_nonneg (hβ b) i₀ x)) (Finset.mem_univ b₀)
  have hfb₀_pos : 0 < TauCeti.Probability.dirichletChartPDFReal (β b₀) i₀ x :=
    dirichletChartPDFReal_pos_of_mem (hβ b₀) i₀ hx
  have hfb₁_pos : 0 < TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x :=
    dirichletChartPDFReal_pos_of_mem (hβ b₁) i₀ hx
  have hlog_upper :
      Real.log (dmmChartPDFReal ω β i₀ x) ≤
        |Real.log (ω.weights b₀ : ℝ)| +
          ∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)| := by
    calc Real.log (dmmChartPDFReal ω β i₀ x)
        ≤ Real.log (TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x) :=
          Real.log_le_log hg_pos hg_le_max
      _ ≤ |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b₁) i₀ x)| := le_abs_self _
      _ ≤ ∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)| :=
          Finset.single_le_sum
            (f := fun b ↦ |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)|)
            (fun b _ ↦ abs_nonneg _) (Finset.mem_univ b₁)
      _ ≤ |Real.log (ω.weights b₀ : ℝ)| +
            ∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)| :=
          le_add_of_nonneg_left (abs_nonneg _)
  have hlog_lower :
      -(|Real.log (ω.weights b₀ : ℝ)| +
          ∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)|) ≤
        Real.log (dmmChartPDFReal ω β i₀ x) := by
    have h1 := Real.log_le_log (mul_pos hb₀ hfb₀_pos) hlow_term
    rw [Real.log_mul hb₀.ne' hfb₀_pos.ne'] at h1
    have hfb₀_le : |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b₀) i₀ x)| ≤
        ∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)| :=
      Finset.single_le_sum
        (f := fun b ↦ |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)|)
        (fun b _ ↦ abs_nonneg _) (Finset.mem_univ b₀)
    linarith [neg_abs_le (Real.log (ω.weights b₀ : ℝ)),
      neg_abs_le (Real.log (TauCeti.Probability.dirichletChartPDFReal (β b₀) i₀ x))]
  exact abs_le.mpr ⟨hlog_lower, hlog_upper⟩

private lemma memLp_sum_fun {κ X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (s : Finset κ) (f : κ → X → ℝ) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma abs_log_dirichletChartPDFReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i₀ : ι) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    |Real.log (TauCeti.Probability.dirichletChartPDFReal c i₀ x)| ≤
      |Real.log (mvBeta c)| +
        ∑ i : ι, |c i - 1| * |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
  have _ : Nonempty ι := ⟨i₀⟩
  have hpdf : TauCeti.Probability.dirichletChartPDFReal c i₀ x =
      (mvBeta c)⁻¹ * ∏ i : ι, TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1) := by
    rw [TauCeti.Probability.dirichletChartPDFReal_of_mem c hx, mvBeta_def, inv_div]
    have hsplit := Fintype.prod_eq_mul_prod_subtype_ne
      (fun i ↦ TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1)) i₀
    rw [hsplit]
    simp only [TauCeti.Probability.dirichletChart_apply_self,
      TauCeti.Probability.dirichletChart_apply_coe]
    ring
  have hprod_ne : (∏ i : ι, TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne'
  rw [hpdf, Real.log_mul (inv_ne_zero (mvBeta_ne_zero hc)) hprod_ne, Real.log_inv,
    Real.log_prod fun i _ ↦
      (Real.rpow_pos_of_pos (TauCeti.Probability.dirichletChart_pos hx i) _).ne']
  have hsum_log :
      (∑ i : ι, Real.log (TauCeti.Probability.dirichletChart i₀ x i ^ (c i - 1))) =
        ∑ i : ι, (c i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_rpow (TauCeti.Probability.dirichletChart_pos hx i) _
  rw [hsum_log]
  calc |-(Real.log (mvBeta c)) +
          ∑ i : ι, (c i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i)|
      ≤ |-(Real.log (mvBeta c))| +
          |∑ i : ι, (c i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i)| :=
        abs_add_le _ _
    _ ≤ |Real.log (mvBeta c)| +
          ∑ i : ι, |(c i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
        rw [abs_neg]
        simpa only [Real.norm_eq_abs] using add_le_add_right
          (norm_sum_le (Finset.univ : Finset ι)
            (fun i ↦ (c i - 1) * Real.log (TauCeti.Probability.dirichletChart i₀ x i))) _
    _ = |Real.log (mvBeta c)| +
          ∑ i : ι, |c i - 1| * |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _

private lemma measurable_dmmLogDensityRatio {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ)
    (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) (i₀ : ι) :
    Measurable (dmmLogDensityRatio pi α ω β i₀) := by
  rw [show dmmLogDensityRatio pi α ω β i₀ =
      fun x ↦ Real.log (dmmChartPDFReal pi α i₀ x / dmmChartPDFReal ω β i₀ x) by
    ext x; exact dmmLogDensityRatio_def _ _ _ _ _ _]
  exact ((measurable_dmmChartPDFReal pi α i₀).div (measurable_dmmChartPDFReal ω β i₀)).log

private lemma withDensity_dmmChartPDF_ac {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀) ≪
      (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF ω β i₀) := by
  have hcongr₁ : dmmChartPDF pi α i₀ = fun x ↦ ENNReal.ofReal (dmmChartPDFReal pi α i₀ x) :=
    funext (dmmChartPDF_eq_ofReal pi α i₀)
  have hcongr₂ : dmmChartPDF ω β i₀ = fun x ↦ ENNReal.ofReal (dmmChartPDFReal ω β i₀ x) :=
    funext (dmmChartPDF_eq_ofReal ω β i₀)
  rw [hcongr₁, hcongr₂]
  exact withDensity_ofReal_absolutelyContinuous
    (fun _ hx ↦ dmmChartPDFReal_pos_of_mem ω hβ i₀ hx)
    (fun _ hx ↦ dmmChartPDFReal_of_notMem pi α i₀ hx)
    (measurable_dmmChartPDFReal pi α i₀)
    (measurable_dmmChartPDFReal ω β i₀)

private lemma llr_withDensity_dmmChartPDF {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    llr ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀))
        ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF ω β i₀)) =ᵐ[
        (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)]
      dmmLogDensityRatio pi α ω β i₀ := by
  have hcongr₁ : dmmChartPDF pi α i₀ = fun x ↦ ENNReal.ofReal (dmmChartPDFReal pi α i₀ x) :=
    funext (dmmChartPDF_eq_ofReal pi α i₀)
  have hcongr₂ : dmmChartPDF ω β i₀ = fun x ↦ ENNReal.ofReal (dmmChartPDFReal ω β i₀ x) :=
    funext (dmmChartPDF_eq_ofReal ω β i₀)
  have h1 := llr_withDensity_ofReal (R := (volume : Measure ({i // i ≠ i₀} → ℝ)))
    (fun _ hx ↦ dmmChartPDFReal_pos_of_mem ω hβ i₀ hx)
    (fun _ hx ↦ dmmChartPDFReal_of_notMem pi α i₀ hx)
    (measurable_dmmChartPDFReal pi α i₀)
    (measurable_dmmChartPDFReal ω β i₀)
  rw [hcongr₁, hcongr₂]
  filter_upwards [h1] with x hx
  rw [hx, dmmLogDensityRatio_def]

end SharedHelpers

section ExactDMMKL

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]

/-- Two positive-parameter Dirichlet Mixture Models on the same finite index type are mutually
absolutely continuous. -/
theorem dirichletMixtureMeasure_absolutelyContinuous [Nonempty ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) :
    dirichletMixtureMeasure pi α ≪ dirichletMixtureMeasure ω β := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  rw [dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF pi hα i₀,
    dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF ω hβ i₀]
  exact (withDensity_dmmChartPDF_ac pi α ω hβ i₀).map
    TauCeti.Probability.measurable_dirichletChart

/-- Chart reduction of KL divergence between two Dirichlet Mixture Models. -/
theorem klDiv_dmm_eq_chart [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β) =
      klDiv
        ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀))
        ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF ω β i₀)) := by
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF pi hα i₀
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF ω hβ i₀
  rw [dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF pi hα i₀,
    dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF ω hβ i₀,
    klDiv_map_dirichletChart i₀]

/-- Self-similarity of exact KL divergence on positive-parameter DMMs: `klDiv f f = 0`. -/
theorem dmmKL_self [Nonempty ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i) :
    klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure pi α) = 0 := by
  have _ := isProbabilityMeasure_dirichletMixtureMeasure pi hα
  exact klDiv_self _

/-- Self-identification of exact KL divergence on positive-parameter DMMs:
`klDiv f g = 0 ↔ f = g`. -/
theorem dmmKL_eq_zero_iff [Nonempty ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) :
    klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β) = 0 ↔
      dirichletMixtureMeasure pi α = dirichletMixtureMeasure ω β := by
  have _ := isProbabilityMeasure_dirichletMixtureMeasure pi hα
  have _ := isProbabilityMeasure_dirichletMixtureMeasure ω hβ
  exact klDiv_eq_zero_iff

/-- Positivity (nonnegativity) of real-valued KL divergence between DMMs:
`0 ≤ (klDiv f g).toReal`. -/
theorem dmmKL_nonneg (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ)
    (ω : StdSimplex ℝ≥0 B) (β : B → ι → ℝ) :
    0 ≤ (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal :=
  ENNReal.toReal_nonneg

/-- Integrability of `f(x) * log g(x)` against Lebesgue measure on the simplex chart for any two
positive-parameter DMMs. -/
theorem integrable_dmmChartPDFReal_mul_log_other [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    Integrable
      (fun x : {i // i ≠ i₀} → ℝ ↦
        dmmChartPDFReal pi α i₀ x * Real.log (dmmChartPDFReal ω β i₀ x))
      volume := by
  obtain ⟨b₀, hb₀⟩ := exists_pos_weight ω
  let bound : ({i // i ≠ i₀} → ℝ) → ℝ := fun x ↦
    ∑ a : A, (pi.weights a : ℝ) *
      (TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x * |Real.log (ω.weights b₀ : ℝ)| +
        ∑ b : B, TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x *
          |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)|)
  have hbound_int : Integrable bound volume := by
    refine integrable_sum_fun Finset.univ _ fun a _ ↦ Integrable.const_mul ?_ _
    refine ((TauCeti.Probability.integrable_dirichletChartPDFReal (hα a) i₀).mul_const _).add ?_
    refine integrable_sum_fun Finset.univ _ fun b _ ↦ ?_
    have hcomp := (integrable_dirichletChartPDFReal_mul_log_other (hα a) (hβ b) i₀).abs
    refine hcomp.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (TauCeti.Probability.dirichletChartPDFReal_nonneg (hα a) i₀ x)]
  have hf_meas : AEStronglyMeasurable
      (fun x : {i // i ≠ i₀} → ℝ ↦
        dmmChartPDFReal pi α i₀ x * Real.log (dmmChartPDFReal ω β i₀ x))
      volume :=
    ((measurable_dmmChartPDFReal pi α i₀).mul
      ((measurable_dmmChartPDFReal ω β i₀).log)).aestronglyMeasurable
  refine hbound_int.mono' hf_meas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dmmChartPDFReal_nonneg pi hα i₀ x)]
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · have hlog := abs_log_dmmChartPDFReal_le ω hβ i₀ hb₀ hx
    have hmul := mul_le_mul_of_nonneg_left hlog (dmmChartPDFReal_nonneg pi hα i₀ x)
    refine hmul.trans_eq ?_
    rw [dmmChartPDFReal_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, mul_add, Finset.mul_sum]
  · rw [dmmChartPDFReal_of_notMem pi α i₀ hx, zero_mul]
    dsimp only [bound]
    simp_rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem _ hx]
    simp

/-- Integrability of the DMM log-density ratio `dmmLogDensityRatio pi α ω β i₀` under the first
DMM's chart probability measure. -/
theorem integrable_dmmLogDensityRatio [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    Integrable (dmmLogDensityRatio pi α ω β i₀)
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)) := by
  have hint_diff : Integrable
      (fun x : {i // i ≠ i₀} → ℝ ↦
        dmmChartPDFReal pi α i₀ x *
          (Real.log (dmmChartPDFReal pi α i₀ x) - Real.log (dmmChartPDFReal ω β i₀ x)))
      volume := by
    have h1 := integrable_dmmChartPDFReal_mul_log_other pi hα pi hα i₀
    have h2 := integrable_dmmChartPDFReal_mul_log_other pi hα ω hβ i₀
    exact (h1.sub h2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hcongr_vol :
      (fun x : {i // i ≠ i₀} → ℝ ↦
        dmmLogDensityRatio pi α ω β i₀ x * (dmmChartPDF pi α i₀ x).toReal) =ᵐ[volume]
      fun x : {i // i ≠ i₀} → ℝ ↦
        dmmChartPDFReal pi α i₀ x *
          (Real.log (dmmChartPDFReal pi α i₀ x) - Real.log (dmmChartPDFReal ω β i₀ x)) := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only
    rw [dmmChartPDF_eq_ofReal, ENNReal.toReal_ofReal (dmmChartPDFReal_nonneg pi hα i₀ x),
      dmmLogDensityRatio_def]
    by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
    · have hf : 0 < dmmChartPDFReal pi α i₀ x := dmmChartPDFReal_pos_of_mem pi hα i₀ hx
      have hg : 0 < dmmChartPDFReal ω β i₀ x := dmmChartPDFReal_pos_of_mem ω hβ i₀ hx
      rw [mul_comm, Real.log_div hf.ne' hg.ne']
    · rw [dmmChartPDFReal_of_notMem pi α i₀ hx, zero_div, Real.log_zero, mul_zero, zero_mul]
  have hint_mul : Integrable
      (fun x : {i // i ≠ i₀} → ℝ ↦
        dmmLogDensityRatio pi α ω β i₀ x * (dmmChartPDF pi α i₀ x).toReal) volume :=
    hint_diff.congr hcongr_vol.symm
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)), dmmChartPDF pi α i₀ x < ∞ :=
    ae_of_all _ fun x ↦ by
      rw [dmmChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  exact (integrable_withDensity_iff (measurable_dmmChartPDF pi α i₀) hlt).mpr hint_mul

/-- Finiteness of exact KL divergence between positive-parameter Dirichlet Mixture Models. -/
theorem dmmKL_ne_top [Nonempty ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) :
    klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β) ≠ ∞ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let μ₁ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  let μ₂ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF ω β i₀)
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF pi hα i₀
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF ω hβ i₀
  have hμ₁₂ : μ₁ ≪ μ₂ := withDensity_dmmChartPDF_ac pi α ω hβ i₀
  have hllr_eq : llr μ₁ μ₂ =ᵐ[μ₁] dmmLogDensityRatio pi α ω β i₀ :=
    llr_withDensity_dmmChartPDF pi α ω hβ i₀
  have hllr_int : Integrable (llr μ₁ μ₂) μ₁ :=
    (integrable_dmmLogDensityRatio pi hα ω hβ i₀).congr hllr_eq.symm
  rw [klDiv_dmm_eq_chart pi hα ω hβ i₀, klDiv_of_ac_of_integrable hμ₁₂ hllr_int]
  exact ENNReal.ofReal_ne_top

/-- Exact real-valued KL divergence between DMMs as the chart integral of `f * log (f / g)`. -/
theorem toReal_klDiv_dmm_eq_chart_integral [DecidableEq ι]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal =
      ∫ x : {i // i ≠ i₀} → ℝ,
        dmmChartPDFReal pi α i₀ x *
          Real.log (dmmChartPDFReal pi α i₀ x / dmmChartPDFReal ω β i₀ x) := by
  let μ₁ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  let μ₂ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF ω β i₀)
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF pi hα i₀
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF ω hβ i₀
  have hμ₁₂ : μ₁ ≪ μ₂ := withDensity_dmmChartPDF_ac pi α ω hβ i₀
  have hllr_eq : llr μ₁ μ₂ =ᵐ[μ₁] dmmLogDensityRatio pi α ω β i₀ :=
    llr_withDensity_dmmChartPDF pi α ω hβ i₀
  have hllr_int : Integrable (llr μ₁ μ₂) μ₁ :=
    (integrable_dmmLogDensityRatio pi hα ω hβ i₀).congr hllr_eq.symm
  have hnn := integral_llr_add_sub_measure_univ_nonneg hμ₁₂ hllr_int
  simp_rw [probReal_univ, add_sub_cancel_right] at hnn
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)), dmmChartPDF pi α i₀ x < ∞ :=
    ae_of_all _ fun x ↦ by
      rw [dmmChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  rw [klDiv_dmm_eq_chart pi hα ω hβ i₀, klDiv_of_ac_of_integrable hμ₁₂ hllr_int]
  simp_rw [probReal_univ, add_sub_cancel_right]
  rw [ENNReal.toReal_ofReal hnn, integral_congr_ae hllr_eq,
    integral_withDensity_eq_integral_toReal_smul (measurable_dmmChartPDF pi α i₀) hlt]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [dmmChartPDF_eq_ofReal, ENNReal.toReal_ofReal (dmmChartPDFReal_nonneg pi hα i₀ x),
    smul_eq_mul, dmmLogDensityRatio_def]

end ExactDMMKL

section EstimationResults

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- Nonnegativity of posterior cluster responsibilities `dmmResponsibility`. -/
theorem dmmResponsibility_nonneg (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) (j : A) :
    0 ≤ dmmResponsibility pi α i₀ x j := by
  rw [dmmResponsibility_def]
  exact div_nonneg
    (mul_nonneg (pi.weights j).coe_nonneg
      (TauCeti.Probability.dirichletChartPDFReal_nonneg (hα j) i₀ x))
    (dmmChartPDFReal_nonneg pi hα i₀ x)

/-- Posterior cluster responsibilities sum to `1` on `dirichletChartRegion i₀`. -/
theorem sum_dmmResponsibility_eq_one (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ}
    (hα : ∀ a i, 0 < α a i) (i₀ : ι) {x : {i // i ≠ i₀} → ℝ}
    (hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    ∑ j : A, dmmResponsibility pi α i₀ x j = 1 := by
  simp_rw [dmmResponsibility_def]
  rw [← Finset.sum_div, ← dmmChartPDFReal_apply]
  exact div_self (dmmChartPDFReal_pos_of_mem pi hα i₀ hx).ne'

/-- Posterior cluster responsibilities are bounded above by `1`. -/
theorem dmmResponsibility_le_one (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) (j : A) :
    dmmResponsibility pi α i₀ x j ≤ 1 := by
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · calc dmmResponsibility pi α i₀ x j
        ≤ ∑ l : A, dmmResponsibility pi α i₀ x l :=
          Finset.single_le_sum (fun l _ ↦ dmmResponsibility_nonneg pi hα i₀ x l)
            (Finset.mem_univ j)
      _ = 1 := sum_dmmResponsibility_eq_one pi hα i₀ hx
  · rw [dmmResponsibility_def, dmmChartPDFReal_of_notMem pi α i₀ hx, div_zero]
    exact zero_le_one

/-- Hard EM classification log-likelihood is bounded above by the full DMM sample log-likelihood
`dmmLogLikelihood` (with positive component weights on the chosen labels). -/
theorem classificationLogLikelihood_le_dmmLogLikelihood (pi : StdSimplex ℝ≥0 A)
    {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i) (i₀ : ι) {N : ℕ}
    (x : Fin N → ({i // i ≠ i₀} → ℝ)) (hx : ∀ n, x n ∈ TauCeti.Probability.dirichletChartRegion i₀)
    (z : Fin N → A) (hz : ∀ n, 0 < (pi.weights (z n) : ℝ)) :
    (∑ n : Fin N, Real.log ((pi.weights (z n) : ℝ) *
        TauCeti.Probability.dirichletChartPDFReal (α (z n)) i₀ (x n))) ≤
      dmmLogLikelihood pi α i₀ x := by
  rw [dmmLogLikelihood_def]
  refine Finset.sum_le_sum fun n _ ↦ Real.log_le_log ?_ ?_
  · exact mul_pos (hz n) (dirichletChartPDFReal_pos_of_mem (hα (z n)) i₀ (hx n))
  · rw [dmmChartPDFReal_apply]
    exact Finset.single_le_sum
      (fun a _ ↦ mul_nonneg (pi.weights a).coe_nonneg
        (TauCeti.Probability.dirichletChartPDFReal_nonneg (hα a) i₀ (x n)))
      (Finset.mem_univ (z n))

/-- Nonnegativity of `hardEMWeightEstimate`. -/
theorem hardEMWeightEstimate_nonneg (counts : A → ℕ) (j : A) :
    0 ≤ hardEMWeightEstimate counts j := by
  rw [hardEMWeightEstimate_def]
  positivity

/-- Hard EM mixture weight estimates sum to `1` when total sample count is positive. -/
theorem sum_hardEMWeightEstimate_eq_one (counts : A → ℕ) (hN : 0 < ∑ l : A, counts l) :
    ∑ j : A, hardEMWeightEstimate counts j = 1 := by
  simp_rw [hardEMWeightEstimate_def]
  rw [← Finset.sum_div]
  have hN_pos : (0 : ℝ) < ∑ l : A, (counts l : ℝ) := by exact_mod_cast hN
  exact div_self hN_pos.ne'

/-- **Hard EM ML weight optimality (`main.tex:100`)**: for cluster counts `counts : A → ℕ` with
positive total count, the empirical weight vector `hardEMWeightEstimate counts` uniquely maximizes
the cluster-count log-likelihood `∑ j, counts j * log (pi.weights j)` among all simplex vectors
`pi` putting positive mass on occupied clusters. -/
theorem hardEMWeightEstimate_maximizes_logLikelihood (counts : A → ℕ)
    (hN : 0 < ∑ l : A, counts l) (pi : StdSimplex ℝ≥0 A)
    (hsupp : ∀ j : A, 0 < counts j → 0 < (pi.weights j : ℝ)) :
    (∑ j : A, (counts j : ℝ) * Real.log (pi.weights j : ℝ)) ≤
      (∑ j : A, (counts j : ℝ) * Real.log (hardEMWeightEstimate counts j)) ∧
    ((∑ j : A, (counts j : ℝ) * Real.log (pi.weights j : ℝ)) =
        (∑ j : A, (counts j : ℝ) * Real.log (hardEMWeightEstimate counts j)) ↔
      ∀ j : A, (pi.weights j : ℝ) = hardEMWeightEstimate counts j) := by
  let N : ℝ := ∑ l : A, (counts l : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast hN
  let term : A → ℝ := fun j ↦
    if counts j = 0 then 0
    else (counts j : ℝ) * ((pi.weights j : ℝ) / hardEMWeightEstimate counts j - 1 -
      Real.log ((pi.weights j : ℝ) / hardEMWeightEstimate counts j))
  let slack : A → ℝ := fun j ↦ if counts j = 0 then N * (pi.weights j : ℝ) else 0
  have hterm_nonneg : ∀ j : A, 0 ≤ term j := fun j ↦ by
    dsimp only [term]
    split_ifs with h0
    · exact le_rfl
    · have hcpos : 0 < counts j := Nat.pos_of_ne_zero h0
      have hhat : 0 < hardEMWeightEstimate counts j := by
        rw [hardEMWeightEstimate_def]
        exact div_pos (by exact_mod_cast hcpos) hN_pos
      have hr : 0 < (pi.weights j : ℝ) / hardEMWeightEstimate counts j :=
        div_pos (hsupp j hcpos) hhat
      have hlog := Real.log_le_sub_one_of_pos hr
      exact mul_nonneg (by exact_mod_cast hcpos.le) (sub_nonneg.mpr hlog)
  have hslack_nonneg : ∀ j : A, 0 ≤ slack j := fun j ↦ by
    dsimp only [slack]
    split_ifs
    · exact mul_nonneg hN_pos.le (pi.weights j).coe_nonneg
    · exact le_rfl
  have hpointwise : ∀ j : A, term j + slack j =
      (N * (pi.weights j : ℝ) - (counts j : ℝ)) +
        ((counts j : ℝ) * Real.log (hardEMWeightEstimate counts j) -
          (counts j : ℝ) * Real.log (pi.weights j : ℝ)) := fun j ↦ by
    dsimp only [term, slack]
    split_ifs with h0
    · simp [h0]
    · have hcpos : 0 < counts j := Nat.pos_of_ne_zero h0
      have hhat : 0 < hardEMWeightEstimate counts j := by
        rw [hardEMWeightEstimate_def]
        exact div_pos (by exact_mod_cast hcpos) hN_pos
      have hc_ne : (counts j : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [Real.log_div (hsupp j hcpos).ne' hhat.ne']
      have hratio : (counts j : ℝ) *
          ((pi.weights j : ℝ) / hardEMWeightEstimate counts j - 1) =
          N * (pi.weights j : ℝ) - (counts j : ℝ) := by
        have hN_def : ∑ l : A, (counts l : ℝ) = N := rfl
        rw [hardEMWeightEstimate_def, hN_def]
        field_simp [hc_ne, hN_pos.ne']
      calc (counts j : ℝ) * ((pi.weights j : ℝ) / hardEMWeightEstimate counts j - 1 -
              (Real.log (pi.weights j : ℝ) - Real.log (hardEMWeightEstimate counts j))) + 0
          = (counts j : ℝ) * ((pi.weights j : ℝ) / hardEMWeightEstimate counts j - 1) +
              ((counts j : ℝ) * Real.log (hardEMWeightEstimate counts j) -
                (counts j : ℝ) * Real.log (pi.weights j : ℝ)) := by ring
        _ = (N * (pi.weights j : ℝ) - (counts j : ℝ)) +
              ((counts j : ℝ) * Real.log (hardEMWeightEstimate counts j) -
                (counts j : ℝ) * Real.log (pi.weights j : ℝ)) := by rw [hratio]
  have hsum_eq : ∑ j : A, (term j + slack j) =
      (∑ j : A, (counts j : ℝ) * Real.log (hardEMWeightEstimate counts j)) -
        (∑ j : A, (counts j : ℝ) * Real.log (pi.weights j : ℝ)) := by
    simp_rw [hpointwise]
    rw [Finset.sum_add_distrib]
    have hcancel : ∑ j : A, (N * (pi.weights j : ℝ) - (counts j : ℝ)) = 0 := by
      have hpi : ∑ j : A, (pi.weights j : ℝ) = 1 := by exact_mod_cast pi.total_of_fintype
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hpi, mul_one]
      change N - N = 0
      ring
    rw [hcancel, zero_add, Finset.sum_sub_distrib]
  have hnonneg_sum : 0 ≤ ∑ j : A, (term j + slack j) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg (hterm_nonneg j) (hslack_nonneg j)
  refine ⟨by linarith, ⟨fun heq j ↦ ?_, fun hconst ↦ by simp_rw [hconst]⟩⟩
  have hle_sum : term j + slack j ≤ ∑ l : A, (term l + slack l) :=
    Finset.single_le_sum (fun k _ ↦ add_nonneg (hterm_nonneg k) (hslack_nonneg k))
      (Finset.mem_univ j)
  have htj : term j = 0 := by linarith [hterm_nonneg j, hslack_nonneg j, hle_sum, hsum_eq, heq]
  have hsj : slack j = 0 := by linarith [hterm_nonneg j, hslack_nonneg j, hle_sum, hsum_eq, heq]
  by_cases h0 : counts j = 0
  · dsimp only [slack] at hsj
    simp only [h0, ↓reduceIte] at hsj
    have hpi0 : (pi.weights j : ℝ) = 0 := (mul_eq_zero.mp hsj).resolve_left hN_pos.ne'
    rw [hpi0, hardEMWeightEstimate_def, h0, Nat.cast_zero, zero_div]
  · have hcpos : 0 < counts j := Nat.pos_of_ne_zero h0
    have hhat : 0 < hardEMWeightEstimate counts j := by
      rw [hardEMWeightEstimate_def]
      exact div_pos (by exact_mod_cast hcpos) hN_pos
    have hc_ne : (counts j : ℝ) ≠ 0 := by exact_mod_cast h0
    dsimp only [term] at htj
    simp only [h0, ↓reduceIte] at htj
    have hdiff : (pi.weights j : ℝ) / hardEMWeightEstimate counts j - 1 -
        Real.log ((pi.weights j : ℝ) / hardEMWeightEstimate counts j) = 0 :=
      (mul_eq_zero.mp htj).resolve_left hc_ne
    let r : ℝ := (pi.weights j : ℝ) / hardEMWeightEstimate counts j
    have hr_pos : 0 < r := div_pos (hsupp j hcpos) hhat
    have hr1 : r = 1 := by
      by_contra hne1
      have hlog_ne : Real.log r ≠ 0 := fun hl ↦ by
        apply hne1
        calc r = Real.exp (Real.log r) := (Real.exp_log hr_pos).symm
          _ = Real.exp 0 := by rw [hl]
          _ = 1 := Real.exp_zero
      have hstrict := Real.add_one_lt_exp hlog_ne
      rw [Real.exp_log hr_pos] at hstrict
      change r - 1 - Real.log r = 0 at hdiff
      linarith
    exact (div_eq_one_iff_eq hhat.ne').mp hr1

/-- **Dirichlet log-density partial derivative (`main.tex:102`)**: differentiating
`dirichletLogDensity` with respect to concentration coordinate `α m` produces `digamma (∑ l, α l) -
digamma (α m) + log (p m)`. -/
theorem hasDerivAt_dirichletLogDensity {α : ι → ℝ} (hα : ∀ l, 0 < α l)
    (p : EuclideanSpace ℝ ι) (m : ι) :
    HasDerivAt (fun t : ℝ ↦ dirichletLogDensity (Function.update α m t) p)
      (dirichletLogDensityGrad α p m) (α m) := by
  have hsum_pos : 0 < ∑ l : ι, α l :=
    Finset.sum_pos (fun l _ ↦ hα l) ⟨m, Finset.mem_univ m⟩
  have hsum_ne : ∀ k : ℕ, ∑ l : ι, α l ≠ -(k : ℝ) := fun k h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_ne : ∀ k : ℕ, α m ≠ -(k : ℝ) := fun k h ↦ by
    linarith [hα m, Nat.cast_nonneg (α := ℝ) k]
  have hlin : HasDerivAt (fun t : ℝ ↦ ∑ l : ι, Function.update α m t l) 1 (α m) := by
    have heq : (fun t : ℝ ↦ ∑ l : ι, Function.update α m t l) =
        fun t ↦ (∑ l ∈ Finset.univ.erase m, α l) + t := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self,
        add_comm t]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    simpa using (hasDerivAt_id (α m)).const_add (∑ l ∈ Finset.univ.erase m, α l)
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (∑ l : ι, Function.update α m t l)))
      (Real.digamma (∑ l : ι, α l)) (α m) := by
    have hsum_upd : ∀ k : ℕ, ∑ l : ι, Function.update α m (α m) l ≠ -(k : ℝ) := fun k ↦ by
      simpa [Function.update_eq_self] using hsum_ne k
    have hcomp := (Real.hasDerivAt_log_Gamma hsum_upd).comp (α m) hlin
    dsimp only [Function.comp_def] at hcomp
    rw [Function.update_eq_self, mul_one] at hcomp
    exact hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ l : ι, Real.log (Real.Gamma (Function.update α m t l)))
      (Real.digamma (α m)) (α m) := by
    have heq : (fun t : ℝ ↦ ∑ l : ι, Real.log (Real.Gamma (Function.update α m t l))) =
        fun t ↦ (∑ l ∈ Finset.univ.erase m, Real.log (Real.Gamma (α l))) +
          Real.log (Real.Gamma t) := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    exact (Real.hasDerivAt_log_Gamma hm_ne).const_add _
  have h3 : HasDerivAt (fun t : ℝ ↦ ∑ l : ι, (Function.update α m t l - 1) * Real.log (p l))
      (Real.log (p m)) (α m) := by
    have heq : (fun t : ℝ ↦ ∑ l : ι, (Function.update α m t l - 1) * Real.log (p l)) =
        fun t ↦ (∑ l ∈ Finset.univ.erase m, (α l - 1) * Real.log (p l)) +
          (t - 1) * Real.log (p m) := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [heq]
    have hsub := ((hasDerivAt_id (α m)).sub_const 1).mul_const (Real.log (p m))
    simpa using hsub.const_add (∑ l ∈ Finset.univ.erase m, (α l - 1) * Real.log (p l))
  have hfn : (fun t : ℝ ↦ dirichletLogDensity (Function.update α m t) p) =
      fun t ↦ (Real.log (Real.Gamma (∑ l : ι, Function.update α m t l)) -
        ∑ l : ι, Real.log (Real.Gamma (Function.update α m t l))) +
        ∑ l : ι, (Function.update α m t l - 1) * Real.log (p l) := by
    ext t
    rw [dirichletLogDensity_def]
  rw [hfn, dirichletLogDensityGrad_def]
  exact (h1.sub h2).add h3

omit [DecidableEq ι] in
/-- Stationarity equivalence for `dirichletLogDensityGrad`: `grad = 0 ↔ Ψ(α m) = Ψ(∑ l, α l) +
log (p m)`. -/
theorem dirichletLogDensityGrad_eq_zero_iff (α : ι → ℝ) (p : EuclideanSpace ℝ ι) (m : ι) :
    dirichletLogDensityGrad α p m = 0 ↔
      Real.digamma (α m) = Real.digamma (∑ l, α l) + Real.log (p m) := by
  rw [dirichletLogDensityGrad_def]
  constructor <;> intro h <;> linarith

/-- **Hard EM fixed-point MLE equation (`main.tex:102`)**: for `N > 0` observations in a cluster,
the total cluster Dirichlet log-likelihood derivative with respect to `α m` vanishes if and only
if `Ψ(α m) = Ψ(∑ l, α l) + N⁻¹ * ∑ i, log (x i m)`. -/
theorem dirichletClusterLogLikelihood_stationarity_iff {α : ι → ℝ} (hα : ∀ l, 0 < α l)
    {N : ℕ} (hN : 0 < N) (x : Fin N → EuclideanSpace ℝ ι) (m : ι) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, dirichletLogDensity (Function.update α m t) (x i))
        ((N : ℝ) * (Real.digamma (∑ l, α l) - Real.digamma (α m)) +
          ∑ i : Fin N, Real.log (x i m)) (α m) ∧
    (((N : ℝ) * (Real.digamma (∑ l, α l) - Real.digamma (α m)) +
        ∑ i : Fin N, Real.log (x i m) = 0) ↔
      Real.digamma (α m) =
        Real.digamma (∑ l, α l) + (N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (x i m)) := by
  have hsum_deriv : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin N, dirichletLogDensity (Function.update α m t) (x i))
      (∑ i : Fin N, dirichletLogDensityGrad α (x i) m) (α m) := by
    have hfn :
        (fun t : ℝ ↦ ∑ i : Fin N, dirichletLogDensity (Function.update α m t) (x i)) =
          ∑ i : Fin N, fun t : ℝ ↦ dirichletLogDensity (Function.update α m t) (x i) := by
      ext t
      simp [Finset.sum_apply]
    rw [hfn]
    exact HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hasDerivAt_dirichletLogDensity hα (x i) m
  have hgrad_sum :
      (∑ i : Fin N, dirichletLogDensityGrad α (x i) m) =
        (N : ℝ) * (Real.digamma (∑ l, α l) - Real.digamma (α m)) +
          ∑ i : Fin N, Real.log (x i m) := by
    simp_rw [dirichletLogDensityGrad_def, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
  rw [← hgrad_sum]
  refine ⟨hsum_deriv, ?_⟩
  rw [hgrad_sum]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor <;> intro h
  · have hdiv := congrArg (· * (N : ℝ)⁻¹) h
    field_simp [hN_pos.ne'] at hdiv ⊢
    linarith
  · have hmul := congrArg (· * (N : ℝ)) h
    field_simp [hN_pos.ne'] at hmul
    linarith

end EstimationResults

section MonteCarloResults

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

/-- **Unbiasedness of log-density ratio (`main.tex:113`)**:
`E_{f}[log (f(X) / g(X))] = D(f ‖ g)`. -/
theorem integral_dmmLogDensityRatio_eq_toReal_klDiv
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    (∫ x : {i // i ≠ i₀} → ℝ, dmmLogDensityRatio pi α ω β i₀ x
        ∂((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀))) =
      (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal := by
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)), dmmChartPDF pi α i₀ x < ∞ :=
    ae_of_all _ fun x ↦ by
      rw [dmmChartPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_dmmChartPDF pi α i₀) hlt,
    toReal_klDiv_dmm_eq_chart_integral pi hα ω hβ i₀]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [dmmChartPDF_eq_ofReal, ENNReal.toReal_ofReal (dmmChartPDFReal_nonneg pi hα i₀ x),
    smul_eq_mul, dmmLogDensityRatio_def, mul_comm]

/-- Expectation of the `N`-sample Monte Carlo KL estimator under i.i.d. sampling (`N ≥ 1`) equals
the true KL divergence `D(f ‖ g)`. -/
theorem integral_monteCarloKL
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ({i // i ≠ i₀} → ℝ)}
    (hX : ∀ n, HasLaw (X n)
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)) P)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫ u : Ω, monteCarloKL pi α ω β i₀ N (fun n ↦ X n u) ∂P) =
      (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal := by
  let μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  let φ := dmmLogDensityRatio pi α ω β i₀
  have hφ_meas : Measurable φ := measurable_dmmLogDensityRatio pi α ω β i₀
  have hφ_int : Integrable φ μ := integrable_dmmLogDensityRatio pi hα ω hβ i₀
  have hterm_int : ∀ n : ℕ, Integrable (fun u ↦ φ (X n u)) P := fun n ↦
    (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hX n).aemeasurable).mp (by rwa [(hX n).map_eq])
  have hterm_eq : ∀ n : ℕ, (∫ u, φ (X n u) ∂P) =
      (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal := fun n ↦ by
    change P[φ ∘ X n] = _
    rw [(hX n).integral_comp hφ_meas.aestronglyMeasurable]
    exact integral_dmmLogDensityRatio_eq_toReal_klDiv pi hα ω hβ i₀
  have hsplit :
      (∫ u : Ω, monteCarloKL pi α ω β i₀ N (fun n ↦ X n u) ∂P) =
        (N : ℝ)⁻¹ * ∫ u : Ω, ∑ n ∈ Finset.range N, φ (X n u) ∂P := by
    simp_rw [monteCarloKL_def, integral_const_mul]
    rfl
  rw [hsplit, integral_sum_fun (Finset.range N) (fun n u ↦ φ (X n u)) fun n _ ↦ hterm_int n]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- **Strong Law convergence of the Monte Carlo KL estimator (`main.tex:117-120`)**: for i.i.d.
samples from `f`, `D_MC(f ‖ g) → D(f ‖ g)` almost surely as `N → ∞`. -/
theorem monteCarloKL_tendsto_ae
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ({i // i ≠ i₀} → ℝ)}
    (hindep : Pairwise (fun m n ↦ IndepFun (X m) (X n) P))
    (hX : ∀ n, HasLaw (X n)
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)) P) :
    ∀ᵐ u ∂P, Tendsto (fun N ↦ monteCarloKL pi α ω β i₀ N (fun n ↦ X n u)) atTop
      (𝓝 (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal) := by
  let μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  let φ := dmmLogDensityRatio pi α ω β i₀
  have hφ_meas : Measurable φ := measurable_dmmLogDensityRatio pi α ω β i₀
  have hφ_int : Integrable φ μ := integrable_dmmLogDensityRatio pi hα ω hβ i₀
  have h0_int : Integrable (fun u ↦ φ (X 0 u)) P :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hX 0).aemeasurable).mp (by rwa [(hX 0).map_eq])
  have hindep' : Pairwise (fun m n ↦ IndepFun (fun u ↦ φ (X m u)) (fun u ↦ φ (X n u)) P) :=
    fun m n hmn ↦ (hindep hmn).comp hφ_meas hφ_meas
  have hident' : ∀ n, IdentDistrib (fun u ↦ φ (X n u)) (fun u ↦ φ (X 0 u)) P P := fun n ↦
    ((hX n).identDistrib (hX 0)).comp hφ_meas
  have hslln := ProbabilityTheory.strong_law_ae (fun n u ↦ φ (X n u)) h0_int hindep' hident'
  have h0_eq : (∫ u, φ (X 0 u) ∂P) =
      (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal := by
    change P[φ ∘ X 0] = _
    rw [(hX 0).integral_comp hφ_meas.aestronglyMeasurable]
    exact integral_dmmLogDensityRatio_eq_toReal_klDiv pi hα ω hβ i₀
  filter_upwards [hslln] with u hu
  simpa [monteCarloKL_def, smul_eq_mul, h0_eq] using hu

/-- Strong Law convergence of `monteCarloKL` on the canonical i.i.d. product space
`Measure.infinitePi`. -/
theorem monteCarloKL_tendsto_ae_infinitePi
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    ∀ᵐ X ∂(Measure.infinitePi fun _ : ℕ ↦
        (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)),
      Tendsto (fun N ↦ monteCarloKL pi α ω β i₀ N X) atTop
        (𝓝 (klDiv (dirichletMixtureMeasure pi α) (dirichletMixtureMeasure ω β)).toReal) := by
  let μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF pi hα i₀
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi μ
    (integrable_dmmLogDensityRatio pi hα ω hβ i₀)
  rw [← integral_dmmLogDensityRatio_eq_toReal_klDiv pi hα ω hβ i₀]
  filter_upwards [hslln] with X hX
  simpa [monteCarloKL_def, smul_eq_mul] using hX

omit [DecidableEq ι] in
/-- Second-moment finiteness of coordinate log-values `Real.log (p i)` under any positive-parameter
Dirichlet distribution. -/
theorem memLp_log_eval_dirichletMeasure_two {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    MemLp (fun p : EuclideanSpace ℝ ι ↦ Real.log (p i)) 2
      (TauCeti.Probability.dirichletMeasure a) := by
  classical
  have _ : Nonempty ι := ⟨i⟩
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ ι ↦ Real.log (p i))
      (TauCeti.Probability.dirichletMeasure a) :=
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.log).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  let δ : ℝ := a i / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith [ha i]
  let q : ι → ℝ := Function.update (fun _ ↦ 0) i (-a i / 2)
  have hq : ∀ k, 0 < a k + q k := fun k ↦ by
    dsimp only [q]
    by_cases hk : k = i
    · subst hk; simp; linarith [ha k]
    · simp [Function.update_of_ne hk, ha k]
  have hrpow_int :=
    (TauCeti.Probability.integrable_prod_rpow_dirichletMeasure (a := a) hq).const_mul (δ⁻¹ ^ 2)
  refine hrpow_int.mono' (hmeas.pow 2) ?_
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with p hpos hsum
  have hpi_pos : 0 < p i := hpos i
  have hpi_le : p i ≤ 1 := by
    calc p i ≤ ∑ k : ι, p k := Finset.single_le_sum (fun k _ ↦ (hpos k).le) (Finset.mem_univ i)
      _ = 1 := hsum
  have hpow_pos : 0 < p i ^ (-δ) := Real.rpow_pos_of_pos hpi_pos _
  have hlog_neg : Real.log (p i) ≤ 0 := Real.log_nonpos hpi_pos.le hpi_le
  have hbound_lin : -Real.log (p i) ≤ δ⁻¹ * p i ^ (-δ) := by
    have hlog_pow : Real.log (p i ^ (-δ)) = (-δ) * Real.log (p i) := Real.log_rpow hpi_pos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    have h2 : (-δ) * Real.log (p i) ≤ p i ^ (-δ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hδ).le
    rw [show δ⁻¹ * ((-δ) * Real.log (p i)) = -Real.log (p i) by field_simp [hδ.ne']] at hmul
    exact hmul
  have hsq : (Real.log (p i)) ^ 2 ≤ δ⁻¹ ^ 2 * p i ^ (-a i / 2) := by
    have habs : |Real.log (p i)| ≤ δ⁻¹ * p i ^ (-δ) := by
      rw [abs_of_nonpos hlog_neg]
      exact hbound_lin
    have hrhs_nn : 0 ≤ δ⁻¹ * p i ^ (-δ) := mul_nonneg (inv_pos.mpr hδ).le hpow_pos.le
    calc (Real.log (p i)) ^ 2 = |Real.log (p i)| ^ 2 := (sq_abs _).symm
      _ ≤ (δ⁻¹ * p i ^ (-δ)) ^ 2 := by nlinarith [abs_nonneg (Real.log (p i)), habs, hrhs_nn]
      _ = δ⁻¹ ^ 2 * (p i ^ (-δ) * p i ^ (-δ)) := by ring
      _ = δ⁻¹ ^ 2 * p i ^ (-a i / 2) := by
          rw [← Real.rpow_add hpi_pos]
          congr 2
          dsimp only [δ]
          ring
  have hprod_eq : ∏ k : ι, p k ^ q k = p i ^ (-a i / 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : ∏ k ∈ Finset.univ.erase i, p k ^ q k = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      simp [q, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase, mul_one]
    simp [q]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hprod_eq]
  exact hsq

/-- Second-moment finiteness (`L²`) of `dmmLogDensityRatio` under the first DMM's chart measure. -/
theorem memLp_dmmLogDensityRatio_two
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι) :
    MemLp (dmmLogDensityRatio pi α ω β i₀) 2
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)) := by
  let μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  have _ := isProbabilityMeasure_withDensity_dmmChartPDF pi hα i₀
  have _ : Nonempty ι := ⟨i₀⟩
  have hlog_chart_memLp : ∀ i : ι,
      MemLp (fun x : {i // i ≠ i₀} → ℝ ↦
        Real.log (TauCeti.Probability.dirichletChart i₀ x i)) 2 μ := fun i ↦ by
    have hmix : MemLp (fun p : EuclideanSpace ℝ ι ↦ Real.log (p i)) 2
        (dirichletMixtureMeasure pi α) := by
      rw [dirichletMixtureMeasure_def]
      exact TauCeti.Probability.memLp_finiteMixtureMeasure fun a _ ↦
        memLp_log_eval_dirichletMeasure_two (hα a) i
    have hlog_meas : Measurable (fun p : EuclideanSpace ℝ ι ↦ Real.log (p i)) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.log
    have hsq_int : Integrable
        (fun x ↦ (Real.log (TauCeti.Probability.dirichletChart i₀ x i)) ^ 2) μ := by
      have h1 := ((memLp_two_iff_integrable_sq hlog_meas.aestronglyMeasurable).mp hmix)
      rw [dirichletMixtureMeasure_eq_map_withDensity_dmmChartPDF pi hα i₀] at h1
      exact (integrable_map_measure (hlog_meas.pow_const 2).aestronglyMeasurable
        TauCeti.Probability.measurable_dirichletChart.aemeasurable).mp h1
    exact (memLp_two_iff_integrable_sq
      (hlog_meas.comp TauCeti.Probability.measurable_dirichletChart).aestronglyMeasurable).mpr
        hsq_int
  obtain ⟨a₀, ha₀⟩ := exists_pos_weight pi
  obtain ⟨b₀, hb₀⟩ := exists_pos_weight ω
  let C : ℝ := |Real.log (pi.weights a₀ : ℝ)| + |Real.log (ω.weights b₀ : ℝ)| +
    (∑ a : A, |Real.log (mvBeta (α a))|) + ∑ b : B, |Real.log (mvBeta (β b))|
  let K : ι → ℝ := fun i ↦ (∑ a : A, |α a i - 1|) + ∑ b : B, |β b i - 1|
  let bound : ({i // i ≠ i₀} → ℝ) → ℝ := fun x ↦
    C + ∑ i : ι, K i * ‖Real.log (TauCeti.Probability.dirichletChart i₀ x i)‖
  have hbound_memLp : MemLp bound 2 μ := by
    refine (memLp_const C).add (memLp_sum_fun Finset.univ _ fun i _ ↦ ?_)
    exact (hlog_chart_memLp i).norm.const_mul (K i)
  have hratio_meas : AEStronglyMeasurable (dmmLogDensityRatio pi α ω β i₀) μ :=
    (measurable_dmmLogDensityRatio pi α ω β i₀).aestronglyMeasurable
  refine hbound_memLp.mono' hratio_meas ?_
  filter_upwards [ae_mem_dirichletChartRegion_dmm pi α i₀] with x hx
  have hf_pos : 0 < dmmChartPDFReal pi α i₀ x := dmmChartPDFReal_pos_of_mem pi hα i₀ hx
  have hg_pos : 0 < dmmChartPDFReal ω β i₀ x := dmmChartPDFReal_pos_of_mem ω hβ i₀ hx
  have hdiv : |dmmLogDensityRatio pi α ω β i₀ x| ≤
      |Real.log (dmmChartPDFReal pi α i₀ x)| + |Real.log (dmmChartPDFReal ω β i₀ x)| := by
    rw [dmmLogDensityRatio_def, Real.log_div hf_pos.ne' hg_pos.ne']
    exact abs_sub _ _
  have hpi_le := abs_log_dmmChartPDFReal_le pi hα i₀ ha₀ hx
  have hω_le := abs_log_dmmChartPDFReal_le ω hβ i₀ hb₀ hx
  have hA_sum :
      (∑ a : A, |Real.log (TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x)|) ≤
        (∑ a : A, |Real.log (mvBeta (α a))|) +
          ∑ i : ι, (∑ a : A, |α a i - 1|) *
            |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
    calc (∑ a : A, |Real.log (TauCeti.Probability.dirichletChartPDFReal (α a) i₀ x)|)
        ≤ ∑ a : A, (|Real.log (mvBeta (α a))| +
            ∑ i : ι, |α a i - 1| * |Real.log (TauCeti.Probability.dirichletChart i₀ x i)|) :=
          Finset.sum_le_sum fun a _ ↦ abs_log_dirichletChartPDFReal_le (hα a) i₀ hx
      _ = (∑ a : A, |Real.log (mvBeta (α a))|) +
            ∑ i : ι, (∑ a : A, |α a i - 1|) *
              |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul]
  have hB_sum :
      (∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)|) ≤
        (∑ b : B, |Real.log (mvBeta (β b))|) +
          ∑ i : ι, (∑ b : B, |β b i - 1|) *
            |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
    calc (∑ b : B, |Real.log (TauCeti.Probability.dirichletChartPDFReal (β b) i₀ x)|)
        ≤ ∑ b : B, (|Real.log (mvBeta (β b))| +
            ∑ i : ι, |β b i - 1| * |Real.log (TauCeti.Probability.dirichletChart i₀ x i)|) :=
          Finset.sum_le_sum fun b _ ↦ abs_log_dirichletChartPDFReal_le (hβ b) i₀ hx
      _ = (∑ b : B, |Real.log (mvBeta (β b))|) +
            ∑ i : ι, (∑ b : B, |β b i - 1|) *
              |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul]
  have hK_eq : ∑ i : ι, K i * ‖Real.log (TauCeti.Probability.dirichletChart i₀ x i)‖ =
      (∑ i : ι, (∑ a : A, |α a i - 1|) *
          |Real.log (TauCeti.Probability.dirichletChart i₀ x i)|) +
        ∑ i : ι, (∑ b : B, |β b i - 1|) *
          |Real.log (TauCeti.Probability.dirichletChart i₀ x i)| := by
    simp_rw [K, add_mul, Finset.sum_add_distrib, Real.norm_eq_abs]
  rw [Real.norm_eq_abs]
  dsimp only [bound]
  rw [hK_eq]
  dsimp only [C]
  linarith

/-- **Monte Carlo KL variance (`main.tex:121`)**: for `N ≥ 1` i.i.d. samples from `f`,
`Var[D_MC(f ‖ g)] = N⁻¹ * Var_f[log (f / g)]`. -/
theorem variance_monteCarloKL
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i)
    (ω : StdSimplex ℝ≥0 B) {β : B → ι → ℝ} (hβ : ∀ b i, 0 < β b i) (i₀ : ι)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ({i // i ≠ i₀} → ℝ)}
    (hindep : Pairwise (fun m n ↦ IndepFun (X m) (X n) P))
    (hX : ∀ n, HasLaw (X n)
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)) P)
    {N : ℕ} (hN : 1 ≤ N) :
    Var[fun u : Ω ↦ monteCarloKL pi α ω β i₀ N (fun n ↦ X n u); P] =
      (N : ℝ)⁻¹ * Var[dmmLogDensityRatio pi α ω β i₀;
        (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)] := by
  let μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀)
  let φ := dmmLogDensityRatio pi α ω β i₀
  have hφ_meas : Measurable φ := measurable_dmmLogDensityRatio pi α ω β i₀
  have hφ_mem : MemLp φ 2 μ := memLp_dmmLogDensityRatio_two pi hα ω hβ i₀
  have hmem : ∀ n : ℕ, MemLp (fun u ↦ φ (X n u)) 2 P := fun n ↦
    (hX n).memLp_comp hφ_mem
  have hident : ∀ n : ℕ, Var[fun u ↦ φ (X n u); P] = Var[φ; μ] := fun n ↦ by
    have hid : IdentDistrib (fun u ↦ φ (X n u)) φ P μ :=
      ⟨hφ_meas.aemeasurable.comp_aemeasurable (hX n).aemeasurable, hφ_meas.aemeasurable, by
        change Measure.map (φ ∘ X n) P = Measure.map φ μ
        rw [← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hX n).aemeasurable,
          (hX n).map_eq]⟩
    exact hid.variance_eq
  have hmc_eq : (fun u ↦ monteCarloKL pi α ω β i₀ N (fun n ↦ X n u)) =
      fun u ↦ (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, fun u ↦ φ (X n u)) u := by
    ext u
    rw [monteCarloKL_def]
    congr 1
    dsimp only [φ]
    simp [Finset.sum_apply]
  rw [hmc_eq, variance_const_mul,
    variance_sum' (fun n _ ↦ hmem n)]
  have hoff : ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N, m ≠ n →
      cov[fun u ↦ φ (X m u), fun u ↦ φ (X n u); P] = 0 := fun m _ n _ hmn ↦ by
    have hind : IndepFun (fun u ↦ φ (X m u)) (fun u ↦ φ (X n u)) P :=
      (hindep hmn).comp hφ_meas hφ_meas
    exact hind.covariance_eq_zero (hmem m) (hmem n)
  have hsum_cov : (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      cov[fun u ↦ φ (X m u), fun u ↦ φ (X n u); P]) = (N : ℝ) * Var[φ; μ] := by
    have hrow : ∀ m ∈ Finset.range N, (∑ n ∈ Finset.range N,
        cov[fun u ↦ φ (X m u), fun u ↦ φ (X n u); P]) = Var[φ; μ] := fun m hm ↦ by
      rw [Finset.sum_eq_single m (fun n hn hnm ↦ hoff m hm n hn hnm.symm)
        (fun hnot ↦ absurd hm hnot), covariance_self (hmem m).aemeasurable]
      exact hident m
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_cov]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  dsimp only [φ, μ]
  field_simp [hN_pos.ne']

/-- **Two-stage sampling in the simplex chart (`main.tex:121`)**: drawing component index `a`
from `categoricalMeasure pi` and then drawing `x` from `dirichletChartPDF (α a) i₀` yields the
DMM chart measure `withDensity (dmmChartPDF pi α i₀)`. -/
theorem twoStageChartSampling_eq_withDensity [MeasurableSpace A] [MeasurableSingletonClass A]
    (pi : StdSimplex ℝ≥0 A) {α : A → ι → ℝ} (hα : ∀ a i, 0 < α a i) (i₀ : ι) :
    (TauCeti.Probability.categoricalMeasure pi).bind (fun a ↦
        (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity
          (TauCeti.Probability.dirichletChartPDF (α a) i₀)) =
      (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dmmChartPDF pi α i₀) := by
  rw [← TauCeti.Probability.finiteMixtureMeasure_eq_bind]
  ext s hs
  rw [TauCeti.Probability.finiteMixtureMeasure_def, withDensity_apply _ hs]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  simp_rw [withDensity_apply _ hs, ← lintegral_const_mul _
    (TauCeti.Probability.measurable_dirichletChartPDF _ i₀), dmmChartPDF_eq_sum pi hα i₀]
  suffices hsum : ∀ t : Finset A,
      (∑ a ∈ t, ∫⁻ x in s, (pi.weights a : ℝ≥0∞) *
          TauCeti.Probability.dirichletChartPDF (α a) i₀ x) =
        ∫⁻ x in s, ∑ a ∈ t, (pi.weights a : ℝ≥0∞) *
          TauCeti.Probability.dirichletChartPDF (α a) i₀ x from
    hsum Finset.univ
  intro t
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd := lintegral_add_left (μ := (volume : Measure ({i // i ≠ i₀} → ℝ)).restrict s)
      ((measurable_const (a := (pi.weights a : ℝ≥0∞))).mul
        (TauCeti.Probability.measurable_dirichletChartPDF (α a) i₀))
      (fun x ↦ ∑ a' ∈ t, (pi.weights a' : ℝ≥0∞) *
        TauCeti.Probability.dirichletChartPDF (α a') i₀ x)
    simpa only [Pi.add_apply, Pi.mul_apply, ih] using hadd.symm

/-- Self-similarity of the Monte Carlo KL estimator: `D_MC(f ‖ f) = 0`. -/
@[simp]
theorem monteCarloKL_self (pi : StdSimplex ℝ≥0 A) (α : A → ι → ℝ) (i₀ : ι) (N : ℕ)
    (X : ℕ → {i // i ≠ i₀} → ℝ) :
    monteCarloKL pi α pi α i₀ N X = 0 := by
  rw [monteCarloKL_def]
  have hterm : ∀ n : ℕ, dmmLogDensityRatio pi α pi α i₀ (X n) = 0 := fun n ↦ by
    rw [dmmLogDensityRatio_def]
    by_cases h : dmmChartPDFReal pi α i₀ (X n) = 0
    · rw [h, zero_div, Real.log_zero]
    · rw [div_self h, Real.log_one]
  simp [hterm]

private lemma mc_witness_props :
    let pi0 : StdSimplex ℝ≥0 (Fin 2) :=
      StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0))
        bot_le bot_le (by ext; norm_num)
    let α0 : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 3]]
    let β0 : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
    (∀ a, 0 < (pi0.weights a : ℝ) ∧ (pi0.weights a : ℝ) < 1) ∧
      (∀ a i, 0 < α0 a i) ∧ (∀ b i, 0 < β0 b i) ∧
      α0 0 ≠ α0 1 ∧ β0 0 ≠ β0 1 ∧
      dirichletMixtureMeasure pi0 α0 ≠ dirichletMixtureMeasure pi0 β0 ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        let x : {i : Fin 2 // i ≠ 0} → ℝ := fun _ ↦ t
        x ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin 2) ∧
          dmmChartPDFReal pi0 α0 0 x = (1 - t) + (3 / 2) * t ^ 2 ∧
          dmmChartPDFReal pi0 β0 0 x = 1 := by
  let pi0 : StdSimplex ℝ≥0 (Fin 2) :=
    StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0))
      bot_le bot_le (by ext; norm_num)
  let α0 : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 3]]
  let β0 : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
  have hpi0 : ∀ a : Fin 2, 0 < (pi0.weights a : ℝ) ∧ (pi0.weights a : ℝ) < 1 := fun a ↦ by
    fin_cases a <;> simp [pi0, StdSimplex.duple] <;> norm_num
  have hα0 : ∀ a i, 0 < α0 a i := fun a i ↦ by fin_cases a <;> fin_cases i <;> norm_num [α0]
  have hβ0 : ∀ b i, 0 < β0 b i := fun b i ↦ by fin_cases b <;> fin_cases i <;> norm_num [β0]
  have hα_ne : α0 0 ≠ α0 1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [α0] at h0
  have hβ_ne : β0 0 ≠ β0 1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [β0] at h0
  have hne : dirichletMixtureMeasure pi0 α0 ≠ dirichletMixtureMeasure pi0 β0 := by
    intro heq
    have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
        (TauCeti.Probability.finiteMixtureMeasure pi0 fun a ↦
          TauCeti.Probability.dirichletMeasure (α0 a)) :=
      TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun a _ ↦ by
        have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (hα0 a)
        exact (TauCeti.Probability.memLp_eval_dirichletMeasure 0 1).integrable le_rfl
    have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
        (TauCeti.Probability.finiteMixtureMeasure pi0 fun b ↦
          TauCeti.Probability.dirichletMeasure (β0 b)) :=
      TauCeti.Probability.integrable_finiteMixtureMeasure_iff.mpr fun b _ ↦ by
        have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (hβ0 b)
        exact (TauCeti.Probability.memLp_eval_dirichletMeasure 0 1).integrable le_rfl
    have hm1 : (∫ p : EuclideanSpace ℝ (Fin 2), p 0 ∂dirichletMixtureMeasure pi0 α0) =
        11 / 24 := by
      rw [dirichletMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure hint1]
      simp_rw [smul_eq_mul, TauCeti.Probability.integral_eval_dirichletMeasure (hα0 _)]
      simp [pi0, α0, Fin.sum_univ_two]
      norm_num
    have hm2 : (∫ p : EuclideanSpace ℝ (Fin 2), p 0 ∂dirichletMixtureMeasure pi0 β0) =
        1 / 2 := by
      rw [dirichletMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure hint2]
      simp_rw [smul_eq_mul, TauCeti.Probability.integral_eval_dirichletMeasure (hβ0 _)]
      simp [pi0, β0, Fin.sum_univ_two]
      norm_num
    rw [heq, hm2] at hm1
    norm_num at hm1
  refine ⟨hpi0, hα0, hβ0, hα_ne, hβ_ne, hne, fun t ht0 ht1 ↦ ?_⟩
  let x : {i : Fin 2 // i ≠ 0} → ℝ := fun _ ↦ t
  let j₁ : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have hsum1 : ∀ f : {i : Fin 2 // i ≠ 0} → ℝ, (∑ j, f j) = f j₁ := fun f ↦
    Finset.sum_eq_single j₁ (fun ⟨i, hi⟩ _ hne ↦ by
      fin_cases i
      · exact absurd rfl hi
      · exact absurd rfl hne)
      (fun hmem ↦ absurd (Finset.mem_univ j₁) hmem)
  have hprod1 : ∀ f : {i : Fin 2 // i ≠ 0} → ℝ, (∏ j, f j) = f j₁ := fun f ↦
    Finset.prod_eq_single j₁ (fun ⟨i, hi⟩ _ hne ↦ by
      fin_cases i
      · exact absurd rfl hi
      · exact absurd rfl hne)
      (fun hmem ↦ absurd (Finset.mem_univ j₁) hmem)
  have hx : x ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin 2) := by
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff]
    refine ⟨fun _ ↦ ht0, ?_⟩
    simpa [hsum1, x] using ht1
  have hpdf_f : dmmChartPDFReal pi0 α0 0 x = (1 - t) + (3 / 2) * t ^ 2 := by
    rw [dmmChartPDFReal_apply, Fin.sum_univ_two]
    have h0 : TauCeti.Probability.dirichletChartPDFReal (α0 0) 0 x = 2 * (1 - t) := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx, hsum1, hprod1]
      simp only [α0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.prod_univ_two, j₁, x]
      have hG2 : Real.Gamma 2 = 1 := by simp
      have hG3 : Real.Gamma 3 = 2 := by simp
      norm_num [Real.Gamma_one, hG2, hG3, Real.rpow_zero, Real.rpow_one]
    have h1 : TauCeti.Probability.dirichletChartPDFReal (α0 1) 0 x = 3 * t ^ 2 := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx, hsum1, hprod1]
      simp only [α0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.prod_univ_two, j₁, x]
      have hG3 : Real.Gamma 3 = 2 := by simp
      have hG4 : Real.Gamma 4 = 6 := by
        rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      rw [show (1 : ℝ) + 3 = 4 by norm_num, hG4, Real.Gamma_one, hG3]
      norm_num [Real.rpow_zero, Real.rpow_two]
    simp [pi0, h0, h1]
    ring
  have hpdf_g : dmmChartPDFReal pi0 β0 0 x = 1 := by
    rw [dmmChartPDFReal_apply, Fin.sum_univ_two]
    have h0 : TauCeti.Probability.dirichletChartPDFReal (β0 0) 0 x = 2 * (1 - t) := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx, hsum1, hprod1]
      simp only [β0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.prod_univ_two, j₁, x]
      have hG2 : Real.Gamma 2 = 1 := by simp
      have hG3 : Real.Gamma 3 = 2 := by simp
      norm_num [Real.Gamma_one, hG2, hG3, Real.rpow_zero, Real.rpow_one]
    have h1 : TauCeti.Probability.dirichletChartPDFReal (β0 1) 0 x = 2 * t := by
      rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx, hsum1, hprod1]
      simp only [β0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        Fin.prod_univ_two, j₁, x]
      have hG2 : Real.Gamma 2 = 1 := by simp
      have hG3 : Real.Gamma 3 = 2 := by simp
      norm_num [Real.Gamma_one, hG2, hG3, Real.rpow_zero, Real.rpow_one]
    simp [pi0, h0, h1]
  exact ⟨hx, hpdf_f, hpdf_g⟩

/-- Failure of positivity for the Monte Carlo KL estimator (`main.tex:123`): there exist two
distinct positive-parameter DMMs with strictly positive weights in `(0, 1)` and distinct
components, together with a valid sample point in `dirichletChartRegion`, where
`monteCarloKL < 0`. -/
theorem monteCarloKL_not_nonneg :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ)
      (X : ℕ → ({i : Fin 2 // i ≠ 0} → ℝ)),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      (∀ n, X n ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin 2)) ∧
      monteCarloKL pi α ω β 0 1 X < 0 := by
  obtain ⟨hpi0, hα0, hβ0, hα_ne, hβ_ne, hne, hprop⟩ := mc_witness_props
  obtain ⟨hx, hf, hg⟩ := hprop (1 / 2) (by norm_num) (by norm_num)
  refine ⟨_, _, _, _, fun _ _ ↦ 1 / 2,
    hpi0, hpi0, hα0, hβ0, hα_ne, hβ_ne, hne, fun _ ↦ hx, ?_⟩
  rw [monteCarloKL_def, Finset.range_one, Finset.sum_singleton, dmmLogDensityRatio_def, hf, hg]
  norm_num
  exact Real.log_neg (by norm_num) (by norm_num)

/-- Failure of finite-sample self-identification for the Monte Carlo KL estimator (`main.tex:123`):
there exist two distinct positive-parameter DMMs with strictly positive weights in `(0, 1)` and
distinct components, together with a valid sample point in `dirichletChartRegion`, where
`monteCarloKL = 0`. -/
theorem monteCarloKL_not_self_identifying_finite :
    ∃ (pi : StdSimplex ℝ≥0 (Fin 2)) (α : Fin 2 → Fin 2 → ℝ)
      (ω : StdSimplex ℝ≥0 (Fin 2)) (β : Fin 2 → Fin 2 → ℝ)
      (X : ℕ → ({i : Fin 2 // i ≠ 0} → ℝ)),
      (∀ a, 0 < (pi.weights a : ℝ) ∧ (pi.weights a : ℝ) < 1) ∧
      (∀ b, 0 < (ω.weights b : ℝ) ∧ (ω.weights b : ℝ) < 1) ∧
      (∀ a i, 0 < α a i) ∧ (∀ b i, 0 < β b i) ∧
      α 0 ≠ α 1 ∧ β 0 ≠ β 1 ∧
      dirichletMixtureMeasure pi α ≠ dirichletMixtureMeasure ω β ∧
      (∀ n, X n ∈ TauCeti.Probability.dirichletChartRegion (0 : Fin 2)) ∧
      monteCarloKL pi α ω β 0 1 X = 0 := by
  obtain ⟨hpi0, hα0, hβ0, hα_ne, hβ_ne, hne, hprop⟩ := mc_witness_props
  obtain ⟨hx, hf, hg⟩ := hprop (2 / 3) (by norm_num) (by norm_num)
  refine ⟨_, _, _, _, fun _ _ ↦ 2 / 3,
    hpi0, hpi0, hα0, hβ0, hα_ne, hβ_ne, hne, fun _ ↦ hx, ?_⟩
  rw [monteCarloKL_def, Finset.range_one, Finset.sum_singleton, dmmLogDensityRatio_def, hf, hg]
  norm_num

end MonteCarloResults

end Papers.arxiv_2403_12158
