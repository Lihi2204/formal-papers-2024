module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Papers.arxiv_2403_10437.Defs
public import Papers.arxiv_2403_10437.AveragingBounds
public import Papers.arxiv_2403_10437.MetricConvBounds
public import Papers.arxiv_2403_10437.FilterRegularity
public import Papers.arxiv_2403_10437.PlanarFilters
public import Papers.arxiv_2403_10437.ApproximateIdentity
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Radon–Nikodym Filter Density and Theorem 2.12 Filter Convolution Bounds

This module formalizes the almost everywhere Radon–Nikodym bound $0 \le f_{x, r} \le M$ for
adapted $\tau$-additive signed filters, pointwise domination
$|g * \mu_{x, r}| \le M (|g| * \mathbf{1}_{B(x, r)})$, unconditional `eLpNorm'` / `eLpNormEssSup`
bounds, and $L^p$ ($1 \le p \le \infty$) boundedness for kernel-measurable adapted filters
(including the planar Gaussian and Prewitt filters), proved under standard Lean axioms.

## Main declarations

* `IsOpenAdaptedFilter.rnDeriv_totalVariation_le_ae`,
  `IsClosedAdaptedFilter.rnDeriv_totalVariation_le_ae`: almost everywhere upper bound
  $f_{x, r} \le M$ on the Radon–Nikodym derivative of $|\mu_{x, r}|$ with respect to
  $\mu|_{B(x, r)}$.
* `IsOpenAdaptedFilter.abs_openFilterConv_le`, `IsClosedAdaptedFilter.abs_closedFilterConv_le`:
  pointwise control $|g * \mu_{x, r}| \le M (|g| * \mathbf{1}_{B(x, r)})$ for all $x \in X$.
* `IsMeasurableOpenFilter`, `IsMeasurableClosedFilter`,
  `IsOpenAdaptedFilter.aestronglyMeasurable_openFilterConv`,
  `IsClosedAdaptedFilter.aestronglyMeasurable_closedFilterConv`: Borel kernel measurability and
  resulting a.e. strong measurability of filter convolutions.
* `eLpNorm'_openFilterConv_le`, `eLpNormEssSup_openFilterConv_le`, `eLpNorm_openFilterConv_le`,
  `eLpNorm_openFilterConv_top_le`, `memLp_openFilterConv`, `openFilterConvCLM`,
  `norm_openFilterConvCLM_le`, and closed-ball counterparts `eLpNorm'_closedFilterConv_le`,
  `eLpNormEssSup_closedFilterConv_le`, `eLpNorm_closedFilterConv_le`,
  `eLpNorm_closedFilterConv_top_le`, `memLp_closedFilterConv`, `closedFilterConvCLM`,
  `norm_closedFilterConvCLM_le`: $L^p$ and operator-norm bounds for filter convolutions.

## Source correspondence

* Theorem 2.12 (`\label{constantEbis}`, `arXiv:2403.10437v1`):
  `IsOpenAdaptedFilter.rnDeriv_totalVariation_le_ae`,
  `IsClosedAdaptedFilter.rnDeriv_totalVariation_le_ae`,
  `IsOpenAdaptedFilter.abs_openFilterConv_le`, `IsClosedAdaptedFilter.abs_closedFilterConv_le`,
  `eLpNorm'_openFilterConv_le`, `eLpNormEssSup_openFilterConv_le`, `eLpNorm_openFilterConv_le`,
  `eLpNorm_openFilterConv_top_le`, `openFilterConvCLM`, `norm_openFilterConvCLM_le`,
  `eLpNorm'_closedFilterConv_le`, `eLpNormEssSup_closedFilterConv_le`,
  `eLpNorm_closedFilterConv_le`, `eLpNorm_closedFilterConv_top_le`, `closedFilterConvCLM`,
  `norm_closedFilterConvCLM_le`.

## Formalization Notes

* In `arXiv:2403.10437v1`, Definition 1.3 and Definition 2.10 omit measurable dependence of
  $\mu_{x, r}$ on $x \in X$ (see the Vitali
  adapted-filter witness `vitaliOpenFilter_counterexample` in `FilterRegularity.lean`). Without
  measurability in $x$, the pointwise bound $|g * \mu_{x, r}| \le M (|g| * \mathbf{1}_{B(x, r)})$
  holds everywhere (`IsOpenAdaptedFilter.abs_openFilterConv_le`,
  `IsClosedAdaptedFilter.abs_closedFilterConv_le`) and yields `eLpNorm'` / `eLpNormEssSup` bounds
  (`eLpNorm'_openFilterConv_le`, `eLpNormEssSup_openFilterConv_le`, `eLpNorm'_closedFilterConv_le`,
  `eLpNormEssSup_closedFilterConv_le`). Under kernel measurability (`IsMeasurableOpenFilter` /
  `IsMeasurableClosedFilter`), $g * \mu_{\cdot, r}$ is a.e. strongly measurable and Theorem 2.12
  holds for Mathlib's `eLpNorm`, `MemLp`, and bounded linear operators on $L^p(\mu)$.
-/

public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Radon–Nikodym derivative bound `0 ≤ f_{x,r} ≤ M` a.e. and pointwise filter control -/

private lemma isMetricMeasure_comap_subtype {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {S : Set X} (hSmeas : MeasurableSet S)
    (hSfin : μ S < ∞) :
    IsMetricMeasure (μ.comap (Subtype.val : ↥S → X)) := by
  have _ : BorelSpace X := hμ.borelSpace
  have emb : MeasurableEmbedding (Subtype.val : ↥S → X) := MeasurableEmbedding.subtype_coe hSmeas
  have _ : IsFiniteMeasure (μ.comap (Subtype.val : ↥S → X)) := ⟨by
    rw [emb.comap_apply, image_univ, Subtype.range_coe]; exact hSfin⟩
  have hbf := IsBoundedFiniteMeasure.of_isFiniteMeasure (μ.comap (Subtype.val : ↥S → X))
  have _ : SecondCountableTopology ↥μ.support :=
    secondCountableTopology_support_of_isBoundedFiniteMeasure hμ.isBoundedFiniteMeasure
  let A : Set ↥S := (Subtype.val : ↥S → X) ⁻¹' μ.support
  have hA_null : (μ.comap (Subtype.val : ↥S → X)) Aᶜ = 0 := by
    rw [emb.comap_apply]
    exact measure_mono_null (fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hy) hμ.hasFullSupport
  let incl : ↥A → ↥μ.support := fun a ↦ ⟨a.1.1, a.2⟩
  have hincl_ind : Topology.IsInducing incl := by
    rw [← Topology.IsInducing.subtypeVal.of_comp_iff]
    exact (Topology.IsInducing.subtypeVal :
        Topology.IsInducing (Subtype.val : ↥S → X)).comp
      (Topology.IsInducing.subtypeVal :
        Topology.IsInducing (Subtype.val : ↥A → ↥S))
  have _ : SecondCountableTopology ↥A := hincl_ind.secondCountableTopology
  have htau : IsTauAdditive (μ.comap (Subtype.val : ↥S → X)) := by
    classical
    intro 𝒞 h𝒞
    apply le_antisymm
    · let V : 𝒞 → Set ↥A := fun U ↦ Subtype.val ⁻¹' U.1
      obtain ⟨t, htc, htu⟩ := eq_open_union_countable V fun U ↦
        (h𝒞 U.1 U.2).preimage continuous_subtype_val
      let 𝒟 : Set (Set ↥S) := Subtype.val '' t
      have h𝒟sub : 𝒟 ⊆ 𝒞 := image_subset_iff.mpr fun U _ ↦ U.2
      have hcov : ⋃₀ 𝒞 ⊆ ⋃₀ 𝒟 ∪ Aᶜ := by
        intro y hy
        by_cases hyA : y ∈ A
        · obtain ⟨U, hU𝒞, hyU⟩ := hy
          have hyV : (⟨y, hyA⟩ : ↥A) ∈ ⋃ W : 𝒞, V W := mem_iUnion.mpr ⟨⟨U, hU𝒞⟩, hyU⟩
          rw [← htu] at hyV
          rcases mem_iUnion₂.mp hyV with ⟨W, hWt, hyW⟩
          exact Or.inl ⟨W.1, mem_image_of_mem Subtype.val hWt, hyW⟩
        · exact Or.inr hyA
      have hle𝒟 : (μ.comap (Subtype.val : ↥S → X)) (⋃₀ 𝒞) ≤
          (μ.comap (Subtype.val : ↥S → X)) (⋃₀ 𝒟) :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hA_null, add_zero]))
      refine hle𝒟.trans ?_
      rcases 𝒟.eq_empty_or_nonempty with h𝒟e | h𝒟ne
      · rw [h𝒟e, sUnion_empty, measure_empty]; exact zero_le
      · obtain ⟨f, hf⟩ := (htc.image Subtype.val).exists_eq_range h𝒟ne
        change 𝒟 = range f at hf
        rw [hf, sUnion_range, MeasureTheory.measure_iUnion_eq_iSup_accumulate]
        refine iSup_le fun n ↦ ?_
        let ℱ : Finset (Set ↥S) := (Finset.range (n + 1)).image f
        have hℱ : (↑ℱ : Set (Set ↥S)) ⊆ 𝒞 := fun _ hU ↦ by
          rcases Finset.mem_image.mp hU with ⟨k, _, rfl⟩
          exact h𝒟sub (hf.symm ▸ mem_range_self k)
        refine le_iSup₂_of_le ℱ hℱ (measure_mono fun y hy ↦ ?_)
        rcases mem_accumulate.mp hy with ⟨k, _, hyk⟩
        exact mem_iUnion₂.mpr
          ⟨f k, Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)), hyk⟩
    · exact iSup₂_le fun ℱ hℱ ↦ measure_mono fun _ hy ↦ by
        rcases mem_iUnion₂.mp hy with ⟨U, hUℱ, hyU⟩; exact subset_sUnion_of_mem (hℱ hUℱ) hyU
  exact ⟨inferInstance, htau, hbf⟩

private lemma setAverage_rnDeriv_eq_div {Y : Type*} [MeasurableSpace Y]
    (σ ν : Measure Y) [IsFiniteMeasure σ] [IsFiniteMeasure ν] (hac : σ ≪ ν)
    {S : Set Y} (hS : MeasurableSet S) :
    (⨍ y in S, (σ.rnDeriv ν y).toReal ∂ν) = (σ S).toReal / (ν S).toReal := by
  have hlint : ∫⁻ y in S, σ.rnDeriv ν y ∂ν = σ S := by
    rw [← withDensity_apply _ hS, σ.withDensity_rnDeriv_eq ν hac]
  have hlt_top : ∀ᵐ y ∂(ν.restrict S), σ.rnDeriv ν y < ∞ :=
    ae_restrict_of_ae (Measure.rnDeriv_lt_top σ ν)
  have h_int_eq : ∫ y in S, (σ.rnDeriv ν y).toReal ∂ν = (σ S).toReal := by
    rw [integral_toReal (Measure.measurable_rnDeriv σ ν).aemeasurable hlt_top, hlint]
  rw [setAverage_eq, smul_eq_mul, h_int_eq, Measure.real, div_eq_inv_mul]

private lemma map_comap_subtype_eq_restrict {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) :
    (μ.comap (Subtype.val : ↥S → X)).map Subtype.val = μ.restrict S := by
  have emb := MeasurableEmbedding.subtype_coe hS
  ext E hE
  rw [Measure.map_apply measurable_subtype_coe hE, emb.comap_apply,
    image_preimage_eq_inter_range, Subtype.range_coe, Measure.restrict_apply hE]

private lemma integrable_comap_subtype_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ) :
    Integrable (fun y : ↥S ↦ f y.1) (μ.comap (Subtype.val : ↥S → X)) ↔ IntegrableOn f S μ := by
  have emb := MeasurableEmbedding.subtype_coe hS
  have heq : (fun y : ↥S ↦ f y.1) = f ∘ Subtype.val := rfl
  rw [heq, ← emb.integrable_map_iff, map_comap_subtype_eq_restrict μ hS]; rfl

private lemma integral_comap_subtype_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ) :
    (∫ y : ↥S, f y.1 ∂(μ.comap (Subtype.val : ↥S → X))) = ∫ y in S, f y ∂μ := by
  have emb := MeasurableEmbedding.subtype_coe hS
  rw [← emb.integral_map (g := f), map_comap_subtype_eq_restrict μ hS]

private lemma rnDeriv_totalVariation_le_ae_aux {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {S : Set X} (hSmeas : MeasurableSet S) (hSfin : μ S < ∞)
    (ballSub : ↥S → ℝ → Set ↥S)
    (hballSub_meas : ∀ (y : ↥S) (s : ℝ), MeasurableSet (ballSub y s))
    (hballSub_pos : ∀ (y : ↥S) (s : ℝ),
      y ∈ (μ.comap (Subtype.val : ↥S → X)).support → 0 < s →
        0 < (μ.comap (Subtype.val : ↥S → X)) (ballSub y s))
    (hsubseq_ex : ∀ (f : ↥S → ℝ), MemLp f 1 (μ.comap (Subtype.val : ↥S → X)) →
      ∀ (rad : ℕ → ℝ), (∀ n, 0 < rad n) → Tendsto rad atTop (𝓝 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ᵐ y ∂(μ.comap (Subtype.val : ↥S → X)),
            Tendsto (fun j ↦ ⨍ z in ballSub y (rad (φ j)), f z
              ∂(μ.comap (Subtype.val : ↥S → X))) atTop (𝓝 (f y)))
    {σ : SignedMeasure ↥S} (hac : σ.totalVariation ≪ μ.comap (Subtype.val : ↥S → X))
    (hadapt : ∀ (y : ↥S) (s : ℝ), 0 < s → s ≤ r →
      σ.totalVariation (ballSub y s) ≤
        ENNReal.ofReal M * (μ.comap (Subtype.val : ↥S → X)) (ballSub y s)) :
    ∀ᵐ y ∂(μ.comap (Subtype.val : ↥S → X)),
      (σ.totalVariation.rnDeriv (μ.comap (Subtype.val : ↥S → X)) y).toReal ≤ M := by
  have _ : BorelSpace X := hμ.borelSpace
  let μB : Measure ↥S := μ.comap (Subtype.val : ↥S → X)
  have hμS : IsMetricMeasure μB := isMetricMeasure_comap_subtype hμ hSmeas hSfin
  have _ : IsFiniteMeasure μB := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hSmeas).comap_apply, image_univ, Subtype.range_coe]
    exact hSfin⟩
  let f : ↥S → ℝ := fun y ↦ (σ.totalVariation.rnDeriv μB y).toReal
  have hf_mem : MemLp f 1 μB :=
    memLp_one_iff_integrable.mpr (Measure.integrable_toReal_rnDeriv)
  let rad : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 1)
  have hrad_pos : ∀ n, 0 < rad n := fun n ↦ by dsimp only [rad]; positivity
  have hrad_le : ∀ n, rad n ≤ r := fun n ↦ by
    dsimp only [rad]
    exact div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrad_tendsto : Tendsto rad atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, _, hsubseq⟩ := hsubseq_ex f hf_mem rad hrad_pos hrad_tendsto
  rw [ae_iff]; by_contra hpos_set
  have hcompl_null : μB {y : ↥S |
      ¬ (y ∈ μB.support ∧
        Tendsto (fun j ↦ ⨍ z in ballSub y (rad (φ j)), f z ∂μB) atTop (𝓝 (f y)))} = 0 := by
    rw [← ae_iff]
    exact Filter.Eventually.and (hasFullSupport_iff_ae.mp hμS.hasFullSupport) hsubseq
  have hdiff_pos : 0 < μB ({y | ¬ f y ≤ M} \ {y |
      ¬ (y ∈ μB.support ∧
        Tendsto (fun j ↦ ⨍ z in ballSub y (rad (φ j)), f z ∂μB) atTop (𝓝 (f y)))}) := by
    rw [measure_sdiff_null hcompl_null]
    exact pos_iff_ne_zero.mpr hpos_set
  obtain ⟨y, hy_bad, hy_good⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
  rw [Set.mem_ofPred_eq, not_and_or] at hy_good
  have hsupp_y : y ∈ μB.support := by
    by_contra hns; exact hy_good (Or.inl hns)
  have htend_y : Tendsto (fun j ↦ ⨍ z in ballSub y (rad (φ j)), f z ∂μB) atTop (𝓝 (f y)) := by
    by_contra hnt; exact hy_good (Or.inr hnt)
  have hfy : M < f y := not_le.mp hy_bad
  obtain ⟨j, hj⟩ := ((tendsto_order.mp htend_y).1 M hfy).exists
  let s : ℝ := rad (φ j)
  have hs0 : 0 < s := hrad_pos (φ j)
  have hsr : s ≤ r := hrad_le (φ j)
  have hμB_ball_pos : 0 < μB (ballSub y s) := hballSub_pos y s hsupp_y hs0
  have havg : (⨍ z in ballSub y s, f z ∂μB) =
      (σ.totalVariation (ballSub y s)).toReal / (μB (ballSub y s)).toReal :=
    setAverage_rnDeriv_eq_div σ.totalVariation μB hac (hballSub_meas y s)
  have hadapt_y := hadapt y s hs0 hsr
  have hdiv_le : (σ.totalVariation (ballSub y s)).toReal / (μB (ballSub y s)).toReal ≤ M := by
    rw [div_le_iff₀ (ENNReal.toReal_pos hμB_ball_pos.ne' (measure_ne_top μB _))]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μB _)) hadapt_y
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
  linarith [hj, havg]

/-- Theorem 2.12 (Radon–Nikodym bound, open balls): for an open-ball adapted $\tau$-additive filter
$\{\mu_{x, r}\}$ with constant $M$, the Radon–Nikodym derivative $f_{x, r} = d|\mu_{x, r}| / d\mu$
satisfies $0 \le f_{x, r}(y) \le M$ for $\mu|_{B^o(x, r)}$-a.e. $y \in B^o(x, r)$. -/
theorem IsOpenAdaptedFilter.rnDeriv_totalVariation_le_ae {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (x : X) :
    ∀ᵐ y ∂(μ.comap (Subtype.val : ↥(Metric.ball x r) → X)),
      ((ν x).totalVariation.rnDeriv
        (μ.comap (Subtype.val : ↥(Metric.ball x r) → X)) y).toReal ≤ M :=
  have _ : BorelSpace X := hμ.borelSpace
  rnDeriv_totalVariation_le_ae_aux hμ hr hadapt.1 Metric.isOpen_ball.measurableSet
    (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
    (fun y s ↦ Metric.ball y s) (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
    (fun _ _ hy hs ↦ measure_ball_pos_of_mem_support hy hs)
    (fun f hf rad hrad_pos hrad_tendsto ↦
      exists_subseq_ae_tendsto_openAveragingOp
        (isMetricMeasure_comap_subtype hμ Metric.isOpen_ball.measurableSet
          (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r))
        (hE.subtype _) f hf hrad_pos hrad_tendsto)
    (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
    fun y s hs hsr ↦ by
      have hball : (Metric.ball y s : Set ↥(Metric.ball x r)) =
          (Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' Metric.ball y.1 s := rfl
      rw [hball, (MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).comap_apply,
        image_preimage_eq_inter_range, Subtype.range_coe]
      exact hadapt.2 x y.1 s hs hsr

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.rnDeriv_totalVariation_le_ae`. -/
theorem IsClosedAdaptedFilter.rnDeriv_totalVariation_le_ae {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M) (x : X) :
    ∀ᵐ y ∂(μ.comap (Subtype.val : ↥(Metric.closedBall x r) → X)),
      ((ν x).totalVariation.rnDeriv
        (μ.comap (Subtype.val : ↥(Metric.closedBall x r) → X)) y).toReal ≤ M :=
  have _ : BorelSpace X := hμ.borelSpace
  rnDeriv_totalVariation_le_ae_aux hμ hr hadapt.1 Metric.isClosed_closedBall.measurableSet
    (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
    (fun y s ↦ Metric.closedBall y s) (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)
    (fun _ _ hy hs ↦ measure_closedBall_pos_of_mem_support hy hs)
    (fun f hf rad hrad_pos hrad_tendsto ↦
      exists_subseq_ae_tendsto_closedAveragingOp
        (isMetricMeasure_comap_subtype hμ Metric.isClosed_closedBall.measurableSet
          (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r))
        (hE.subtype _) f hf hrad_pos hrad_tendsto)
    (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
    fun y s hs hsr ↦ by
      have hball : (Metric.closedBall y s : Set ↥(Metric.closedBall x r)) =
          (Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' Metric.closedBall y.1 s := rfl
      rw [hball,
        (MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply,
        image_preimage_eq_inter_range, Subtype.range_coe]
      exact hadapt.2 x y.1 s hs hsr

private lemma integrable_of_adaptedFilter_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M : ℝ}
    {S : Set X} (hSmeas : MeasurableSet S) (hSfin : μ S < ∞)
    {σ : SignedMeasure ↥S} (hac : σ.totalVariation ≪ μ.comap (Subtype.val : ↥S → X))
    (hrn : ∀ᵐ y ∂(μ.comap (Subtype.val : ↥S → X)),
      (σ.totalVariation.rnDeriv (μ.comap (Subtype.val : ↥S → X)) y).toReal ≤ M)
    {g : X → ℝ} (hgS : IntegrableOn g S μ) :
    σ.Integrable (fun y : ↥S ↦ g y.1) := by
  let μB : Measure ↥S := μ.comap (Subtype.val : ↥S → X)
  let _ : IsFiniteMeasure μB := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hSmeas).comap_apply, image_univ, Subtype.range_coe]
    exact hSfin⟩
  have hgB : Integrable (fun y : ↥S ↦ g y.1) μB :=
    (integrable_comap_subtype_iff μ hSmeas g).mpr hgS
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation,
    ← σ.totalVariation.withDensity_rnDeriv_eq μB hac,
    integrable_withDensity_iff (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
  have hmul := hgB.bdd_mul ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable)
    (by filter_upwards [hrn] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hy)
  simpa only [mul_comm] using hmul

private lemma abs_setFilterConv_le_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M : ℝ}
    {S : Set X} (hSmeas : MeasurableSet S) (hSfin : μ S < ∞)
    {σ : SignedMeasure ↥S} (hac : σ.totalVariation ≪ μ.comap (Subtype.val : ↥S → X))
    (hrn : ∀ᵐ y ∂(μ.comap (Subtype.val : ↥S → X)),
      (σ.totalVariation.rnDeriv (μ.comap (Subtype.val : ↥S → X)) y).toReal ≤ M)
    {g : X → ℝ} (hgS : IntegrableOn (fun y ↦ |g y|) S μ) :
    |∫ᵛ y : ↥S, g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; σ]| ≤ M * ∫ y in S, |g y| ∂μ := by
  let μB : Measure ↥S := μ.comap (Subtype.val : ↥S → X)
  have _ : IsFiniteMeasure μB := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hSmeas).comap_apply, image_univ, Subtype.range_coe]
    exact hSfin⟩
  have hgB : Integrable (fun y : ↥S ↦ |g y.1|) μB :=
    (integrable_comap_subtype_iff μ hSmeas (fun y ↦ |g y|)).mpr hgS
  have hprod_int : Integrable (fun y : ↥S ↦
      (σ.totalVariation.rnDeriv μB y).toReal * |g y.1|) μB :=
    hgB.bdd_mul ((Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable)
      (by filter_upwards [hrn] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hy)
  have hnorm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp [norm_mul]
  have h1 := VectorMeasure.norm_integral_le_integral_norm
    (μ := σ) (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun y : ↥S ↦ g y.1)
  rw [← SignedMeasure.totalVariation_eq_variation] at h1
  simp only [Real.norm_eq_abs] at h1
  calc
    |∫ᵛ y : ↥S, g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; σ]|
      ≤ ∫ y : ↥S, |g y.1| ∂σ.totalVariation :=
        (h1.trans (mul_le_mul_of_nonneg_right hnorm
          (integral_nonneg fun _ ↦ abs_nonneg _))).trans_eq (one_mul _)
    _ = ∫ y : ↥S, |g y.1| ∂(μB.withDensity (σ.totalVariation.rnDeriv μB)) := by
        rw [σ.totalVariation.withDensity_rnDeriv_eq μB hac]
    _ = ∫ y : ↥S, (σ.totalVariation.rnDeriv μB y).toReal * |g y.1| ∂μB := by
        rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
          (Measure.rnDeriv_lt_top _ _)]
        simp [smul_eq_mul]
    _ ≤ ∫ y : ↥S, M * |g y.1| ∂μB := by
        refine integral_mono_ae hprod_int (hgB.const_mul M) ?_
        filter_upwards [hrn] with y hy
        exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    _ = M * ∫ y in S, |g y| ∂μ := by
        rw [integral_const_mul, integral_comap_subtype_eq μ hSmeas (fun y ↦ |g y|)]

/-- Pointwise control for open-ball filter convolutions (Theorem 2.12): for every $x \in X$,
$|g * \mu_{x, r}| \le M (|g| * \mathbf{1}_{B^o(x, r)})$. -/
theorem IsOpenAdaptedFilter.abs_openFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ)
    (x : X) :
    |openFilterConv g ν x| ≤ M * openMetricConv μ (fun y ↦ |g y|) r x :=
  have _ : BorelSpace X := hμ.borelSpace
  abs_setFilterConv_le_aux Metric.isOpen_ball.measurableSet
    (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
    (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
    (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
    (hg.abs _ Metric.isBounded_ball)

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.abs_openFilterConv_le`. -/
theorem IsClosedAdaptedFilter.abs_closedFilterConv_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) (x : X) :
    |closedFilterConv g ν x| ≤ M * closedMetricConv μ (fun y ↦ |g y|) r x :=
  have _ : BorelSpace X := hμ.borelSpace
  abs_setFilterConv_le_aux Metric.isClosed_closedBall.measurableSet
    (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
    (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
    (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
    (hg.abs _ Metric.isBounded_closedBall)

/-! ### 2. Unconditional `eLpNorm'` / `eLpNormEssSup` bounds and kernel measurability -/

private lemma eLpNorm'_setFilterConv_le_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E M : ℝ} (hM : 0 ≤ M)
    (ballFn : X → Set X) (g fConv cConv : X → ℝ)
    (hpt : ∀ x, |fConv x| ≤ M * cConv x)
    (hc_nonneg : ∀ x, 0 ≤ cConv x)
    (hconv' : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      eLpNorm' cConv p.toReal μ ≤
        (⨆ x : X, μ (ballFn x)) * ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm' fConv p.toReal μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (ballFn x)) *
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop
  have hmono : eLpNorm' fConv p.toReal μ ≤ eLpNorm' (fun x ↦ M * cConv x) p.toReal μ := by
    refine eLpNorm'_mono_ae hp0.le (Eventually.of_forall fun x ↦ ?_)
    have h1 := hpt x
    have h2 : 0 ≤ M * cConv x := mul_nonneg hM (hc_nonneg x)
    simpa only [Real.norm_eq_abs, abs_of_nonneg h2] using h1
  have hconst : eLpNorm' (fun x ↦ M * cConv x) p.toReal μ =
      ENNReal.ofReal M * eLpNorm' cConv p.toReal μ := by
    have hsmul : (fun x ↦ M * cConv x) = M • cConv := rfl
    rw [hsmul, eLpNorm'_const_smul M hp0, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  calc
    eLpNorm' fConv p.toReal μ
      ≤ ENNReal.ofReal M * eLpNorm' cConv p.toReal μ := by rwa [hconst] at hmono
    _ ≤ ENNReal.ofReal M * ((⨆ x : X, μ (ballFn x)) *
          ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ) :=
        mul_le_mul_of_nonneg_left (hconv' hp hptop) zero_le
    _ = ENNReal.ofReal M * (⨆ x : X, μ (ballFn x)) *
          ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by ac_rfl

private lemma eLpNormEssSup_setFilterConv_le_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {M : ℝ} (hM : 0 ≤ M)
    (ballFn : X → Set X) (g fConv cConv : X → ℝ)
    (hpt : ∀ x, |fConv x| ≤ M * cConv x)
    (hc_nonneg : ∀ x, 0 ≤ cConv x)
    (hconv_top : eLpNormEssSup cConv μ ≤ (⨆ x : X, μ (ballFn x)) * eLpNorm g ∞ μ) :
    eLpNormEssSup fConv μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (ballFn x)) * eLpNorm g ∞ μ := by
  have hmono : eLpNormEssSup fConv μ ≤ eLpNormEssSup (fun x ↦ M * cConv x) μ := by
    simp only [eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_mono_ae (Eventually.of_forall fun x ↦ ?_)
    have h1 := hpt x
    have h2 : 0 ≤ M * cConv x := mul_nonneg hM (hc_nonneg x)
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h2]
    exact ENNReal.ofReal_le_ofReal h1
  have hconst : eLpNormEssSup (fun x ↦ M * cConv x) μ =
      ENNReal.ofReal M * eLpNormEssSup cConv μ := by
    have hsmul : (fun x ↦ M * cConv x) = M • cConv := rfl
    rw [hsmul, eLpNormEssSup_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  calc
    eLpNormEssSup fConv μ
      ≤ ENNReal.ofReal M * eLpNormEssSup cConv μ := by rwa [hconst] at hmono
    _ ≤ ENNReal.ofReal M * ((⨆ x : X, μ (ballFn x)) * eLpNorm g ∞ μ) :=
        mul_le_mul_of_nonneg_left hconv_top zero_le
    _ = ENNReal.ofReal M * (⨆ x : X, μ (ballFn x)) * eLpNorm g ∞ μ := by ac_rfl

/-- Unconditional $L^p$ seminorm bound (`eLpNorm'`, $1 \le p < \infty$) for open-ball filter
convolutions on metric measure spaces with the equal-radius Besicovitch intersection property. -/
theorem eLpNorm'_openFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm' (openFilterConv g ν) p.toReal μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.ball x r)) *
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hg_abs : ∀ {q : ℝ≥0∞}, eLpNorm (fun y ↦ |g y|) q μ = eLpNorm g q μ := fun {q} ↦ by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm g hg.aestronglyMeasurable
  have haesm_abs : AEStronglyMeasurable (openMetricConv μ (fun y ↦ |g y|) r) μ :=
    aestronglyMeasurable_openMetricConv hg.abs.aestronglyMeasurable r
  exact eLpNorm'_setFilterConv_le_aux (E := E) hadapt.1 (fun x ↦ Metric.ball x r) g
    (openFilterConv g ν) (openMetricConv μ (fun y ↦ |g y|) r)
    (hadapt.abs_openFilterConv_le hμ hE hr hν hg)
    (openMetricConv_nonneg μ (fun _ ↦ abs_nonneg _) r)
    (fun {q} hq hqtop ↦ by
      have hconv := eLpNorm_openMetricConv_le hE hμ.isTauAdditive hr (fun y ↦ |g y|) hq hqtop
      rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans_le hq).ne' hqtop haesm_abs, hg_abs] at hconv
      exact hconv)
    hp hptop

/-- Unconditional $L^\infty$ essential supremum bound for open-ball filter convolutions. -/
theorem eLpNormEssSup_openFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) :
    eLpNormEssSup (openFilterConv g ν) μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.ball x r)) * eLpNorm g ∞ μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have haesm_abs : AEStronglyMeasurable (openMetricConv μ (fun y ↦ |g y|) r) μ :=
    aestronglyMeasurable_openMetricConv hg.abs.aestronglyMeasurable r
  have hg_abs : ∀ {q : ℝ≥0∞}, eLpNorm (fun y ↦ |g y|) q μ = eLpNorm g q μ := fun {q} ↦ by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm g hg.aestronglyMeasurable
  have hconv := eLpNorm_openMetricConv_top_le hμ.isTauAdditive hr (fun y ↦ |g y|)
  rw [eLpNorm_exponent_top haesm_abs, hg_abs] at hconv
  exact eLpNormEssSup_setFilterConv_le_aux hadapt.1 (fun x ↦ Metric.ball x r) g
    (openFilterConv g ν) (openMetricConv μ (fun y ↦ |g y|) r)
    (hadapt.abs_openFilterConv_le hμ hE hr hν hg)
    (openMetricConv_nonneg μ (fun _ ↦ abs_nonneg _) r)
    hconv

/-- Unconditional $L^p$ seminorm bound (`eLpNorm'`, $1 \le p < \infty$) for closed-ball filter
convolutions on metric measure spaces with the equal-radius Besicovitch intersection property. -/
theorem eLpNorm'_closedFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm' (closedFilterConv g ν) p.toReal μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.closedBall x r)) *
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hg_abs : ∀ {q : ℝ≥0∞}, eLpNorm (fun y ↦ |g y|) q μ = eLpNorm g q μ := fun {q} ↦ by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm g hg.aestronglyMeasurable
  have haesm_abs : AEStronglyMeasurable (closedMetricConv μ (fun y ↦ |g y|) r) μ :=
    aestronglyMeasurable_closedMetricConv hμ hg.abs.aestronglyMeasurable r
  exact eLpNorm'_setFilterConv_le_aux (E := E) hadapt.1 (fun x ↦ Metric.closedBall x r) g
    (closedFilterConv g ν) (closedMetricConv μ (fun y ↦ |g y|) r)
    (hadapt.abs_closedFilterConv_le hμ hE hr hν hg)
    (closedMetricConv_nonneg μ (fun _ ↦ abs_nonneg _) r)
    (fun {q} hq hqtop ↦ by
      have hconv := eLpNorm_closedMetricConv_le hμ hE hr (fun y ↦ |g y|) hq hqtop
      rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans_le hq).ne' hqtop haesm_abs, hg_abs] at hconv
      exact hconv)
    hp hptop

/-- Unconditional $L^\infty$ essential supremum bound for closed-ball filter convolutions. -/
theorem eLpNormEssSup_closedFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) :
    eLpNormEssSup (closedFilterConv g ν) μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.closedBall x r)) * eLpNorm g ∞ μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have haesm_abs : AEStronglyMeasurable (closedMetricConv μ (fun y ↦ |g y|) r) μ :=
    aestronglyMeasurable_closedMetricConv hμ hg.abs.aestronglyMeasurable r
  have hg_abs : ∀ {q : ℝ≥0∞}, eLpNorm (fun y ↦ |g y|) q μ = eLpNorm g q μ := fun {q} ↦ by
    simpa only [Real.norm_eq_abs] using eLpNorm_norm g hg.aestronglyMeasurable
  have hconv := eLpNorm_closedMetricConv_top_le hμ hr (fun y ↦ |g y|)
  rw [eLpNorm_exponent_top haesm_abs, hg_abs] at hconv
  exact eLpNormEssSup_setFilterConv_le_aux hadapt.1 (fun x ↦ Metric.closedBall x r) g
    (closedFilterConv g ν) (closedMetricConv μ (fun y ↦ |g y|) r)
    (hadapt.abs_closedFilterConv_le hμ hE hr hν hg)
    (closedMetricConv_nonneg μ (fun _ ↦ abs_nonneg _) r)
    hconv

/-- Kernel measurability for an open-ball filter $\{\mu_{x, r}\}_{x \in X}$: for every measurable
set $A \subseteq X$, $x \mapsto \mu_{x, r}(A \cap B^o(x, r))$ is measurable. -/
def IsMeasurableOpenFilter {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    Measurable (fun x : X ↦ ν x ((Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' A))

/-- Explicit unfolding of `IsMeasurableOpenFilter`. -/
@[simp, grind =]
theorem isMeasurableOpenFilter_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)) :
    IsMeasurableOpenFilter r ν ↔
      ∀ A : Set X, MeasurableSet A →
        Measurable (fun x : X ↦ ν x ((Subtype.val : ↥(Metric.ball x r) → X) ⁻¹' A)) := Iff.rfl

/-- Kernel measurability for a closed-ball filter $\{\mu_{x, r}\}_{x \in X}$: for every measurable
set $A \subseteq X$, $x \mapsto \mu_{x, r}(A \cap B^{cl}(x, r))$ is measurable. -/
def IsMeasurableClosedFilter {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    Measurable (fun x : X ↦ ν x ((Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' A))

/-- Explicit unfolding of `IsMeasurableClosedFilter`. -/
@[simp, grind =]
theorem isMeasurableClosedFilter_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (r : ℝ) (ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)) :
    IsMeasurableClosedFilter r ν ↔
      ∀ A : Set X, MeasurableSet A →
        Measurable (fun x : X ↦ ν x ((Subtype.val : ↥(Metric.closedBall x r) → X) ⁻¹' A)) := Iff.rfl

/-- Kernel measurability of the discrete $3 \times 3$ Gaussian filter on `PlanarPixelSpace`. -/
theorem isMeasurableClosedFilter_gaussianPixelFilter :
    IsMeasurableClosedFilter 1 gaussianPixelFilter :=
  measurable_gaussianPixelFilter_kernel

/-- Kernel measurability of the discrete $3 \times 3$ signed Prewitt filter on
`PlanarPixelSpace`. -/
theorem isMeasurableClosedFilter_prewittPixelFilter :
    IsMeasurableClosedFilter 1 prewittPixelFilter :=
  measurable_prewittPixelFilter_kernel

/-- Kernel measurability of the continuous planar signed gradient filter on `Fin 2 → ℝ`. -/
theorem isMeasurableClosedFilter_planarGradientFilter (r : ℝ) :
    IsMeasurableClosedFilter r (planarGradientFilter r) :=
  measurable_planarGradientFilter_kernel r

private lemma integral_simpleFunc_comp_subtype_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (φ : Y → X) (hφ : Measurable φ) (μ : Measure Y) [IsFiniteMeasure μ]
    (s : SimpleFunc X ℝ) :
    (∫ y : Y, s (φ y) ∂μ) = ∑ c ∈ s.range, c * μ.real (φ ⁻¹' (s ⁻¹' {c})) := by
  classical
  have hsum_fn : (fun y : Y ↦ s (φ y)) =
      fun y : Y ↦ ∑ c ∈ s.range, ((φ ⁻¹' (s ⁻¹' {c})).indicator (fun _ ↦ c)) y := by
    ext y
    have hmem : s (φ y) ∈ s.range := s.mem_range_self (φ y)
    rw [Finset.sum_eq_single (s (φ y))]
    · simp
    · intro c _ hc
      have hnot : y ∉ φ ⁻¹' (s ⁻¹' {c}) := by simp [Ne.symm hc]
      simp [hnot]
    · intro hnot; exact absurd hmem hnot
  rw [hsum_fn]
  have hint_c : ∀ c : ℝ, Integrable ((φ ⁻¹' (s ⁻¹' {c})).indicator (fun _ : Y ↦ c)) μ := by
    intro c
    have hon : IntegrableOn (fun _ : Y ↦ c) (φ ⁻¹' (s ⁻¹' {c})) μ :=
      integrableOn_const (hs := measure_ne_top μ _) (hC := by simp)
    exact hon.integrable_indicator ((s.measurableSet_fiber c).preimage hφ)
  have hsum_int : ∀ F : Finset ℝ,
      Integrable (fun y : Y ↦ ∑ c ∈ F, ((φ ⁻¹' (s ⁻¹' {c})).indicator (fun _ ↦ c)) y) μ ∧
      (∫ y : Y, ∑ c ∈ F, ((φ ⁻¹' (s ⁻¹' {c})).indicator (fun _ ↦ c)) y ∂μ) =
        ∑ c ∈ F, ∫ y : Y, ((φ ⁻¹' (s ⁻¹' {c})).indicator (fun _ ↦ c)) y ∂μ := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_c a).add ih.1, by rw [integral_add (hint_c a) ih.1, ih.2]⟩
  rw [(hsum_int s.range).2]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_indicator_const c ((s.measurableSet_fiber c).preimage hφ), smul_eq_mul, mul_comm]

private lemma measurable_setFilterConv_of_kernel {X : Type*} [MeasurableSpace X]
    {ballFn : X → Set X} {ν : ∀ x : X, SignedMeasure ↥(ballFn x)}
    (hker : ∀ A : Set X, MeasurableSet A →
      Measurable (fun x : X ↦ ν x ((Subtype.val : ↥(ballFn x) → X) ⁻¹' A)))
    {g₀ : X → ℝ} (hg₀_meas : Measurable g₀)
    (hg₀_int : ∀ x : X, Integrable (fun y : ↥(ballFn x) ↦ |g₀ y.1|) (ν x).totalVariation) :
    Measurable (fun x : X ↦
      ∫ᵛ y : ↥(ballFn x), g₀ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) := by
  let s : ℕ → SimpleFunc X ℝ := SimpleFunc.approxOn g₀ hg₀_meas univ 0 trivial
  have hs_meas : ∀ n : ℕ, Measurable (fun x : X ↦
      ∫ᵛ y : ↥(ballFn x), s n y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) := by
    intro n
    have hdecomp : (fun x : X ↦
        ∫ᵛ y : ↥(ballFn x), s n y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) =
        fun x : X ↦ ∑ c ∈ (s n).range,
          c * ν x ((Subtype.val : ↥(ballFn x) → X) ⁻¹' (s n ⁻¹' {c})) := by
      ext x
      have hint_s : (ν x).Integrable (fun y : ↥(ballFn x) ↦ s n y.1) := by
        rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
        refine ((hg₀_int x).add (hg₀_int x)).mono'
          (((s n).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ?_)
        simpa [Real.norm_eq_abs, Pi.add_apply] using
          SimpleFunc.norm_approxOn_zero_le hg₀_meas (mem_univ (0 : ℝ)) y.1 n
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart (ν x) hint_s,
        integral_simpleFunc_comp_subtype_eq Subtype.val measurable_subtype_coe _ (s n),
        integral_simpleFunc_comp_subtype_eq Subtype.val measurable_subtype_coe _ (s n),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hSmeas : MeasurableSet ((Subtype.val : ↥(ballFn x) → X) ⁻¹' (s n ⁻¹' {c})) :=
        ((s n).measurableSet_fiber c).preimage measurable_subtype_coe
      rw [← mul_sub]
      congr 1
      conv_rhs => rw [← (ν x).toSignedMeasure_toJordanDecomposition]
      rw [JordanDecomposition.toSignedMeasure, sub_apply,
        Measure.toSignedMeasure_apply_measurable hSmeas,
        Measure.toSignedMeasure_apply_measurable hSmeas, Measure.real, Measure.real]
    rw [hdecomp]
    exact Finset.measurable_fun_sum _ fun c _ ↦
      measurable_const.mul (hker _ ((s n).measurableSet_fiber c))
  refine measurable_of_tendsto_metrizable' atTop hs_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hint_g : (ν x).Integrable (fun y : ↥(ballFn x) ↦ g₀ y.1) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact (hg₀_int x).mono' ((hg₀_meas.comp measurable_subtype_coe).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hint_s : ∀ n, (ν x).Integrable (fun y : ↥(ballFn x) ↦ s n y.1) := fun n ↦ by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    refine ((hg₀_int x).add (hg₀_int x)).mono'
      (((s n).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    simpa [Real.norm_eq_abs, Pi.add_apply] using
      SimpleFunc.norm_approxOn_zero_le hg₀_meas (mem_univ (0 : ℝ)) y.1 n
  have hpos_le : (ν x).toJordanDecomposition.posPart ≤ (ν x).totalVariation := by
    rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl
  have hneg_le : (ν x).toJordanDecomposition.negPart ≤ (ν x).totalVariation := by
    rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl
  have hdom_pos : Tendsto
      (fun n ↦ ∫ y : ↥(ballFn x), s n y.1 ∂(ν x).toJordanDecomposition.posPart)
      atTop (𝓝 (∫ y : ↥(ballFn x), g₀ y.1 ∂(ν x).toJordanDecomposition.posPart)) :=
    tendsto_integral_of_dominated_convergence (fun y : ↥(ballFn x) ↦ |g₀ y.1| + |g₀ y.1|)
      (fun n ↦ ((s n).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
      (((hg₀_int x).add (hg₀_int x)).mono_measure hpos_le)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using
          SimpleFunc.norm_approxOn_zero_le hg₀_meas (mem_univ (0 : ℝ)) y.1 n)
      (Eventually.of_forall fun y ↦
        SimpleFunc.tendsto_approxOn hg₀_meas (mem_univ (0 : ℝ)) (by simp))
  have hdom_neg : Tendsto
      (fun n ↦ ∫ y : ↥(ballFn x), s n y.1 ∂(ν x).toJordanDecomposition.negPart)
      atTop (𝓝 (∫ y : ↥(ballFn x), g₀ y.1 ∂(ν x).toJordanDecomposition.negPart)) :=
    tendsto_integral_of_dominated_convergence (fun y : ↥(ballFn x) ↦ |g₀ y.1| + |g₀ y.1|)
      (fun n ↦ ((s n).measurable.comp measurable_subtype_coe).aestronglyMeasurable)
      (((hg₀_int x).add (hg₀_int x)).mono_measure hneg_le)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs] using
          SimpleFunc.norm_approxOn_zero_le hg₀_meas (mem_univ (0 : ℝ)) y.1 n)
      (Eventually.of_forall fun y ↦
        SimpleFunc.tendsto_approxOn hg₀_meas (mem_univ (0 : ℝ)) (by simp))
  have hlim_eq : (fun n ↦ ∫ᵛ y : ↥(ballFn x), s n y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) =
      fun n ↦ ∫ y : ↥(ballFn x), s n y.1 ∂(ν x).toJordanDecomposition.posPart -
        ∫ y : ↥(ballFn x), s n y.1 ∂(ν x).toJordanDecomposition.negPart :=
    funext fun n ↦
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart (ν x) (hint_s n)
  rw [hlim_eq, VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart (ν x) hint_g]
  exact hdom_pos.sub hdom_neg

private lemma setFilterConv_congr_ae_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ballFn : X → Set X}
    (hball_meas : ∀ x : X, MeasurableSet (ballFn x))
    {ν : ∀ x : X, SignedMeasure ↥(ballFn x)}
    (hac : ∀ x : X, (ν x).totalVariation ≪ μ.comap (Subtype.val : ↥(ballFn x) → X))
    {g₁ g₂ : X → ℝ}
    (hint₁ : ∀ x : X, (ν x).Integrable (fun y : ↥(ballFn x) ↦ g₁ y.1))
    (hfg : g₁ =ᵐ[μ] g₂) :
    (fun x : X ↦ ∫ᵛ y : ↥(ballFn x), g₁ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) =
      fun x : X ↦ ∫ᵛ y : ↥(ballFn x), g₂ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] := by
  ext x
  have hcomap_ae : (fun y : ↥(ballFn x) ↦ g₁ y.1) =ᵐ[μ.comap (Subtype.val : ↥(ballFn x) → X)]
      fun y : ↥(ballFn x) ↦ g₂ y.1 := by
    have hfg' : ∀ᵐ z ∂μ, g₁ z = g₂ z := hfg
    change ∀ᵐ y ∂(μ.comap (Subtype.val : ↥(ballFn x) → X)), g₁ y.1 = g₂ y.1
    rw [ae_iff] at hfg' ⊢
    rw [(MeasurableEmbedding.subtype_coe (hball_meas x)).comap_apply]
    exact measure_mono_null (fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hy) hfg'
  have hae_x : (fun y : ↥(ballFn x) ↦ g₁ y.1) =ᵐ[(ν x).totalVariation]
      fun y : ↥(ballFn x) ↦ g₂ y.1 := hac x hcomap_ae
  have hint₂ : (ν x).Integrable (fun y : ↥(ballFn x) ↦ g₂ y.1) := by
    change Integrable (fun y : ↥(ballFn x) ↦ g₂ y.1) (ν x).variation
    rw [← SignedMeasure.totalVariation_eq_variation]
    have h1 : Integrable (fun y : ↥(ballFn x) ↦ g₁ y.1) (ν x).totalVariation := by
      have h := hint₁ x
      change Integrable (fun y : ↥(ballFn x) ↦ g₁ y.1) (ν x).variation at h
      rwa [← SignedMeasure.totalVariation_eq_variation] at h
    exact h1.congr hae_x
  have hsub_zero : ∫ᵛ y : ↥(ballFn x), (g₁ y.1 - g₂ y.1)
      ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] = 0 := by
    rw [← norm_le_zero_iff]
    have hnorm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by simp [norm_mul]
    have h1 := VectorMeasure.norm_integral_le_integral_norm
      (μ := ν x) (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun y : ↥(ballFn x) ↦ g₁ y.1 - g₂ y.1)
    rw [← SignedMeasure.totalVariation_eq_variation] at h1
    have hzero_int : ∫ y : ↥(ballFn x), ‖g₁ y.1 - g₂ y.1‖ ∂(ν x).totalVariation = 0 :=
      integral_eq_zero_of_ae (hae_x.mono fun y hy ↦ by simp [hy])
    calc
      ‖∫ᵛ y : ↥(ballFn x), (g₁ y.1 - g₂ y.1) ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]‖
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
            ∫ y : ↥(ballFn x), ‖g₁ y.1 - g₂ y.1‖ ∂(ν x).totalVariation := h1
      _ ≤ 1 * 0 := mul_le_mul hnorm hzero_int.le (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_one
      _ = 0 := mul_zero 1
  have hsub := VectorMeasure.integral_sub (B := ContinuousLinearMap.mul ℝ ℝ) (hint₁ x) hint₂
  change ∫ᵛ y : ↥(ballFn x), (g₁ y.1 - g₂ y.1) ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] =
    (∫ᵛ y : ↥(ballFn x), g₁ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) -
      (∫ᵛ y : ↥(ballFn x), g₂ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) at hsub
  rw [hsub_zero] at hsub
  exact sub_eq_zero.mp hsub.symm

/-- Almost-everywhere strong measurability of open-ball filter convolutions for kernel-measurable
adapted filters. -/
theorem IsOpenAdaptedFilter.aestronglyMeasurable_openFilterConv {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) :
    AEStronglyMeasurable (openFilterConv g ν) μ := by
  have _ : BorelSpace X := hμ.borelSpace
  let g₀ : X → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.measurable_mk
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hint_g : ∀ x : X, (ν x).Integrable (fun y : ↥(Metric.ball x r) ↦ g y.1) := fun x ↦
    integrable_of_adaptedFilter_aux Metric.isOpen_ball.measurableSet
      (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
      (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
      (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x) (hg _ Metric.isBounded_ball)
  rw [openFilterConv_def,
    setFilterConv_congr_ae_aux (fun _ ↦ Metric.isOpen_ball.measurableSet)
      (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν) hint_g hg₀_ae]
  refine (measurable_setFilterConv_of_kernel hker hg₀_meas fun x ↦ ?_).aestronglyMeasurable
  have hg₀_abs : IntegrableOn (fun y ↦ |g₀ y|) (Metric.ball x r) μ :=
    (hg.abs _ Metric.isBounded_ball).congr (ae_restrict_of_ae (hg₀_ae.mono fun y hy ↦ by simp [hy]))
  have hint := integrable_of_adaptedFilter_aux Metric.isOpen_ball.measurableSet
    (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
    (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
    (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x) hg₀_abs
  rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation] at hint

/-- Closed-ball counterpart of `IsOpenAdaptedFilter.aestronglyMeasurable_openFilterConv`. -/
theorem IsClosedAdaptedFilter.aestronglyMeasurable_closedFilterConv {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) :
    AEStronglyMeasurable (closedFilterConv g ν) μ := by
  have _ : BorelSpace X := hμ.borelSpace
  let g₀ : X → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.measurable_mk
  have hg₀_ae : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hint_g : ∀ x : X, (ν x).Integrable (fun y : ↥(Metric.closedBall x r) ↦ g y.1) := fun x ↦
    integrable_of_adaptedFilter_aux Metric.isClosed_closedBall.measurableSet
      (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
      (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
      (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x) (hg _ Metric.isBounded_closedBall)
  rw [closedFilterConv_def,
    setFilterConv_congr_ae_aux (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
      (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν) hint_g hg₀_ae]
  refine (measurable_setFilterConv_of_kernel hker hg₀_meas fun x ↦ ?_).aestronglyMeasurable
  have hg₀_abs : IntegrableOn (fun y ↦ |g₀ y|) (Metric.closedBall x r) μ :=
    (hg.abs _ Metric.isBounded_closedBall).congr
      (ae_restrict_of_ae (hg₀_ae.mono fun y hy ↦ by simp [hy]))
  have hint := integrable_of_adaptedFilter_aux Metric.isClosed_closedBall.measurableSet
    (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
    (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
    (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x) hg₀_abs
  rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation] at hint

/-! ### 3. Theorem 2.12: $L^p$ and operator-norm bounds -/

/-- Theorem 2.12 (open balls, $1 \le p < \infty$): on a metric measure space with equal-radius
Besicovitch constant $E$, for any kernel-measurable adapted $\tau$-additive open-ball filter
$\{\mu_{x, r}\}$ with constant $M$ and boundedly locally integrable $g$,
$\|g * \mu_{\cdot, r}\|_{L^p(\mu)} \le M \left(\sup_{x \in X} \mu(B^o(x, r))\right) E^{1/p}
  \|g\|_{L^p(\mu)}$. -/
theorem eLpNorm_openFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (openFilterConv g ν) p μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.ball x r)) *
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
  rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans_le hp).ne' hptop
    (hadapt.aestronglyMeasurable_openFilterConv hμ hE hr hν hker hg)]
  exact eLpNorm'_openFilterConv_le hμ hE hr hν hadapt hg hp hptop

/-- Theorem 2.12 (open balls, $p = \infty$):
$\|g * \mu_{\cdot, r}\|_{L^\infty(\mu)} \le M \left(\sup_{x \in X} \mu(B^o(x, r))\right)
  \|g\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_openFilterConv_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) :
    eLpNorm (openFilterConv g ν) ∞ μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.ball x r)) * eLpNorm g ∞ μ := by
  rw [eLpNorm_exponent_top (hadapt.aestronglyMeasurable_openFilterConv hμ hE hr hν hker hg)]
  exact eLpNormEssSup_openFilterConv_le hμ hE hr hν hadapt hg

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) is preserved by `openFilterConv` for a
kernel-measurable adapted filter when $\sup_{x \in X} \mu(B^o(x, r)) < \infty$. -/
theorem memLp_openFilterConv {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    (hfin : (⨆ x : X, μ (Metric.ball x r)) < ∞)
    {g : X → ℝ} {p : ℝ≥0∞} (hg : MemLp g p μ) (hp : 1 ≤ p) :
    MemLp (openFilterConv g ν) p μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hgloc : IsBoundedLocallyIntegrable g μ :=
    MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp hg
  rw [memLp_iff]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_openFilterConv_top_le hμ hE hr hν hadapt hker hgloc).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) hg.eLpNorm_lt_top)
  · exact (eLpNorm_openFilterConv_le hμ hE hr hν hadapt hker hgloc hp hptop).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) ENNReal.ofReal_lt_top)
        hg.eLpNorm_lt_top)

/-- Theorem 2.12 (closed balls, $1 \le p < \infty$):
$\|g * \mu_{\cdot, r}\|_{L^p(\mu)} \le M \left(\sup_{x \in X} \mu(B^{cl}(x, r))\right) E^{1/p}
  \|g\|_{L^p(\mu)}$. -/
theorem eLpNorm_closedFilterConv_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (closedFilterConv g ν) p μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.closedBall x r)) *
        ENNReal.ofReal (E ^ (1 / p.toReal)) * eLpNorm g p μ := by
  rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans_le hp).ne' hptop
    (hadapt.aestronglyMeasurable_closedFilterConv hμ hE hr hν hker hg)]
  exact eLpNorm'_closedFilterConv_le hμ hE hr hν hadapt hg hp hptop

/-- Theorem 2.12 (closed balls, $p = \infty$):
$\|g * \mu_{\cdot, r}\|_{L^\infty(\mu)} \le M \left(\sup_{x \in X} \mu(B^{cl}(x, r))\right)
  \|g\|_{L^\infty(\mu)}$. -/
theorem eLpNorm_closedFilterConv_top_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) {g : X → ℝ} (hg : IsBoundedLocallyIntegrable g μ) :
    eLpNorm (closedFilterConv g ν) ∞ μ ≤
      ENNReal.ofReal M * (⨆ x : X, μ (Metric.closedBall x r)) * eLpNorm g ∞ μ := by
  rw [eLpNorm_exponent_top (hadapt.aestronglyMeasurable_closedFilterConv hμ hE hr hν hker hg)]
  exact eLpNormEssSup_closedFilterConv_le hμ hE hr hν hadapt hg

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) is preserved by `closedFilterConv` for a
kernel-measurable adapted filter when $\sup_{x \in X} \mu(B^{cl}(x, r)) < \infty$. -/
theorem memLp_closedFilterConv {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) (hfin : (⨆ x : X, μ (Metric.closedBall x r)) < ∞)
    {g : X → ℝ} {p : ℝ≥0∞} (hg : MemLp g p μ) (hp : 1 ≤ p) :
    MemLp (closedFilterConv g ν) p μ := by
  have _ : BorelSpace X := hμ.borelSpace
  have hgloc : IsBoundedLocallyIntegrable g μ :=
    MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp hg
  rw [memLp_iff]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact (eLpNorm_closedFilterConv_top_le hμ hE hr hν hadapt hker hgloc).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) hg.eLpNorm_lt_top)
  · exact (eLpNorm_closedFilterConv_le hμ hE hr hν hadapt hker hgloc hp hptop).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin) ENNReal.ofReal_lt_top)
        hg.eLpNorm_lt_top)

private noncomputable def mkFilterConvCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {E M : ℝ} (hE : HasEqualRadiusBesicovitch X E) (hM : 0 ≤ M)
    (ballFn : X → Set X) (ν : ∀ x : X, SignedMeasure ↥(ballFn x))
    (hfin : (⨆ x : X, μ (ballFn x)) < ∞)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (hmemLp : ∀ {g : X → ℝ} {q : ℝ≥0∞}, MemLp g q μ → 1 ≤ q →
      MemLp (fun x ↦ ∫ᵛ y : ↥(ballFn x), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) q μ)
    (heLp : ∀ {g : X → ℝ} {q : ℝ≥0∞}, MemLp g q μ → 1 ≤ q → q ≠ ∞ →
      eLpNorm (fun x ↦ ∫ᵛ y : ↥(ballFn x), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) q μ ≤
        ENNReal.ofReal M * (⨆ x : X, μ (ballFn x)) *
          ENNReal.ofReal (E ^ (1 / q.toReal)) * eLpNorm g q μ)
    (heLp_top : ∀ {g : X → ℝ}, MemLp g ∞ μ →
      eLpNorm (fun x ↦ ∫ᵛ y : ↥(ballFn x), g y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) ∞ μ ≤
        ENNReal.ofReal M * (⨆ x : X, μ (ballFn x)) * eLpNorm g ∞ μ)
    (hcongr : ∀ {g₁ g₂ : X → ℝ}, MemLp g₁ p μ → g₁ =ᵐ[μ] g₂ →
      (fun x ↦ ∫ᵛ y : ↥(ballFn x), g₁ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) =
        fun x ↦ ∫ᵛ y : ↥(ballFn x), g₂ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x])
    (hadd : ∀ (x : X) {g₁ g₂ : X → ℝ}, MemLp g₁ p μ → MemLp g₂ p μ →
      ∫ᵛ y : ↥(ballFn x), (g₁ y.1 + g₂ y.1) ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] =
        ∫ᵛ y : ↥(ballFn x), g₁ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] +
          ∫ᵛ y : ↥(ballFn x), g₂ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x])
    (hsmul : ∀ (x : X) (c : ℝ) (g₁ : X → ℝ),
      ∫ᵛ y : ↥(ballFn x), (c * g₁ y.1) ∂[ContinuousLinearMap.mul ℝ ℝ; ν x] =
        c * ∫ᵛ y : ↥(ballFn x), g₁ y.1 ∂[ContinuousLinearMap.mul ℝ ℝ; ν x]) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmemLp (Lp.memLp f) hp.out).toLp _
      map_add' := fun f g ↦ Lp.ext <| by
        have hfg' := (hmemLp (Lp.memLp (f + g)) hp.out).coeFn_toLp
        have hf' := (hmemLp (Lp.memLp f) hp.out).coeFn_toLp
        have hg' := (hmemLp (Lp.memLp g) hp.out).coeFn_toLp
        filter_upwards [hfg', Lp.coeFn_add ((hmemLp (Lp.memLp f) hp.out).toLp _)
            ((hmemLp (Lp.memLp g) hp.out).toLp _), hf', hg'] with x hfg hadd' hf hg
        rw [hfg, congrFun (hcongr (Lp.memLp (f + g)) (Lp.coeFn_add f g)) x,
          hadd', Pi.add_apply, hf, hg]
        exact hadd x (Lp.memLp f) (Lp.memLp g)
      map_smul' := fun c f ↦ Lp.ext <| by
        have hcf' := (hmemLp (Lp.memLp (c • f)) hp.out).coeFn_toLp
        have hf' := (hmemLp (Lp.memLp f) hp.out).coeFn_toLp
        filter_upwards [hcf', Lp.coeFn_smul c ((hmemLp (Lp.memLp f) hp.out).toLp _), hf']
          with x hcf hsmul' hf
        rw [hcf, congrFun (hcongr (Lp.memLp (c • f)) (Lp.coeFn_smul c f)) x,
          RingHom.id_apply, hsmul', Pi.smul_apply, hf, smul_eq_mul]
        exact hsmul x c f }
    (M * (⨆ x : X, μ (ballFn x)).toReal * E ^ (1 / p.toReal)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      rcases eq_or_ne p ∞ with rfl | hptop
      · simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one]
        have hto := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
            (Lp.eLpNorm_ne_top f))
          (heLp_top (Lp.memLp f))
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
      · have hto := ENNReal.toReal_mono
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
              ENNReal.ofReal_ne_top)
            (Lp.eLpNorm_ne_top f))
          (heLp (Lp.memLp f) hp.out hptop)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal (Real.rpow_nonneg hE.1 _)] at hto

/-- Continuous linear open-ball filter convolution operator
$T_{\nu, r} : L^p(\mu) \to L^p(\mu)$ ($1 \le p \le \infty$) for a kernel-measurable adapted
$\tau$-additive filter when $\sup_{x \in X} \mu(B^o(x, r)) < \infty$. -/
noncomputable def openFilterConvCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    (hfin : (⨆ x : X, μ (Metric.ball x r)) < ∞) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  have _ : BorelSpace X := hμ.borelSpace
  mkFilterConvCLM hE hadapt.1 (fun x ↦ Metric.ball x r) ν hfin p
    (fun hg hq ↦ memLp_openFilterConv hμ hE hr hν hadapt hker hfin hg hq)
    (fun hg hq hqtop ↦ eLpNorm_openFilterConv_le hμ hE hr hν hadapt hker
      (MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hq hg) hq hqtop)
    (fun hg ↦ eLpNorm_openFilterConv_top_le hμ hE hr hν hadapt hker
      (MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure le_top hg))
    (fun hg₁ hfg ↦
      setFilterConv_congr_ae_aux (fun _ ↦ Metric.isOpen_ball.measurableSet)
        (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν)
        (fun x ↦ integrable_of_adaptedFilter_aux Metric.isOpen_ball.measurableSet
          (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
          (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
          (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
          ((MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp.out hg₁) _
            Metric.isBounded_ball))
        hfg)
    (fun x _ _ hg₁ hg₂ ↦
      VectorMeasure.integral_add
        (integrable_of_adaptedFilter_aux Metric.isOpen_ball.measurableSet
          (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
          (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
          (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
          ((MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp.out hg₁) _
            Metric.isBounded_ball))
        (integrable_of_adaptedFilter_aux Metric.isOpen_ball.measurableSet
          (isBoundedFiniteMeasure_iff_ball.mp hμ.isBoundedFiniteMeasure x r)
          (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
          (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
          ((MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp.out hg₂) _
            Metric.isBounded_ball)))
    (fun x c g₁ ↦ VectorMeasure.integral_const_mul (ν x) c (fun y ↦ g₁ y.1))

/-- Almost-everywhere evaluation of `openFilterConvCLM` agrees with `openFilterConv`. -/
theorem openFilterConvCLM_coeFn {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    (hfin : (⨆ x : X, μ (Metric.ball x r)) < ∞) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)]
    (f : Lp ℝ p μ) :
    (openFilterConvCLM hμ hE hr hν hadapt hker hfin p f : X → ℝ) =ᵐ[μ] openFilterConv f ν :=
  (memLp_openFilterConv hμ hE hr hν hadapt hker hfin (Lp.memLp f) hp.out).coeFn_toLp

/-- Operator-norm bound $\|T_{\nu, r}\|_{L^p \to L^p} \le M \left(\sup_x \mu(B^o(x, r))\right)
E^{1/p}$ for `openFilterConvCLM`. -/
theorem norm_openFilterConvCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.ball x r)} (hν : ∀ x : X, IsTauAdditiveSigned (ν x))
    (hadapt : IsOpenAdaptedFilter μ r ν M) (hker : IsMeasurableOpenFilter r ν)
    (hfin : (⨆ x : X, μ (Metric.ball x r)) < ∞) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖openFilterConvCLM hμ hE hr hν hadapt hker hfin p‖ ≤
      M * (⨆ x : X, μ (Metric.ball x r)).toReal * E ^ (1 / p.toReal) := by
  unfold openFilterConvCLM mkFilterConvCLM
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg hadapt.1 ENNReal.toReal_nonneg) (Real.rpow_nonneg hE.1 _)) _

/-- Continuous linear closed-ball filter convolution operator
$T_{\nu, r} : L^p(\mu) \to L^p(\mu)$ ($1 \le p \le \infty$) for a kernel-measurable adapted
$\tau$-additive filter when $\sup_{x \in X} \mu(B^{cl}(x, r)) < \infty$. -/
noncomputable def closedFilterConvCLM {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) (hfin : (⨆ x : X, μ (Metric.closedBall x r)) < ∞)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  have _ : BorelSpace X := hμ.borelSpace
  mkFilterConvCLM hE hadapt.1 (fun x ↦ Metric.closedBall x r) ν hfin p
    (fun hg hq ↦ memLp_closedFilterConv hμ hE hr hν hadapt hker hfin hg hq)
    (fun hg hq hqtop ↦ eLpNorm_closedFilterConv_le hμ hE hr hν hadapt hker
      (MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hq hg) hq hqtop)
    (fun hg ↦ eLpNorm_closedFilterConv_top_le hμ hE hr hν hadapt hker
      (MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure le_top hg))
    (fun hg₁ hfg ↦
      setFilterConv_congr_ae_aux (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
        (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν)
        (fun x ↦ integrable_of_adaptedFilter_aux Metric.isClosed_closedBall.measurableSet
          (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
          (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
          (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
          ((MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp.out hg₁) _
            Metric.isBounded_closedBall))
        hfg)
    (fun x _ _ hg₁ hg₂ ↦
      VectorMeasure.integral_add
        (integrable_of_adaptedFilter_aux Metric.isClosed_closedBall.measurableSet
          (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
          (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
          (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
          ((MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp.out hg₁) _
            Metric.isBounded_closedBall))
        (integrable_of_adaptedFilter_aux Metric.isClosed_closedBall.measurableSet
          (isBoundedFiniteMeasure_iff_closedBall.mp hμ.isBoundedFiniteMeasure x r)
          (hadapt.absolutelyContinuous_totalVariation hμ hE hr hν x)
          (hadapt.rnDeriv_totalVariation_le_ae hμ hE hr hν x)
          ((MemLp.isBoundedLocallyIntegrable hμ.isBoundedFiniteMeasure hp.out hg₂) _
            Metric.isBounded_closedBall)))
    (fun x c g₁ ↦ VectorMeasure.integral_const_mul (ν x) c (fun y ↦ g₁ y.1))

/-- Almost-everywhere evaluation of `closedFilterConvCLM` agrees with `closedFilterConv`. -/
theorem closedFilterConvCLM_coeFn {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) (hfin : (⨆ x : X, μ (Metric.closedBall x r)) < ∞)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    (closedFilterConvCLM hμ hE hr hν hadapt hker hfin p f : X → ℝ) =ᵐ[μ] closedFilterConv f ν :=
  (memLp_closedFilterConv hμ hE hr hν hadapt hker hfin (Lp.memLp f) hp.out).coeFn_toLp

/-- Operator-norm bound $\|T_{\nu, r}\|_{L^p \to L^p} \le M \left(\sup_x \mu(B^{cl}(x, r))\right)
E^{1/p}$ for `closedFilterConvCLM`. -/
theorem norm_closedFilterConvCLM_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsMetricMeasure μ) {E r M : ℝ}
    (hE : HasEqualRadiusBesicovitch X E) (hr : 0 < r)
    {ν : ∀ x : X, SignedMeasure ↥(Metric.closedBall x r)}
    (hν : ∀ x : X, IsTauAdditiveSigned (ν x)) (hadapt : IsClosedAdaptedFilter μ r ν M)
    (hker : IsMeasurableClosedFilter r ν) (hfin : (⨆ x : X, μ (Metric.closedBall x r)) < ∞)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖closedFilterConvCLM hμ hE hr hν hadapt hker hfin p‖ ≤
      M * (⨆ x : X, μ (Metric.closedBall x r)).toReal * E ^ (1 / p.toReal) := by
  unfold closedFilterConvCLM mkFilterConvCLM
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg hadapt.1 ENNReal.toReal_nonneg) (Real.rpow_nonneg hE.1 _)) _

/-! ### 4. Instantiation of Theorem 2.12 on the planar Gaussian and Prewitt pixel filters -/

private lemma isBoundedLocallyIntegrable_planarPixelMeasure (g : PlanarPixelSpace → ℝ) :
    IsBoundedLocallyIntegrable g planarPixelMeasure :=
  isBoundedLocallyIntegrable_iff_closedBall.mpr fun x r ↦ by
    have hfin : (Metric.closedBall x r).Finite :=
      Measure.count_apply_lt_top.mp
        (isBoundedFiniteMeasure_iff_closedBall.mp
          isMetricMeasure_planarPixelMeasure.isBoundedFiniteMeasure x r)
    have _ : Fintype ↥(Metric.closedBall x r) := hfin.fintype
    exact IntegrableOn.of_bound
      (isBoundedFiniteMeasure_iff_closedBall.mp
        isMetricMeasure_planarPixelMeasure.isBoundedFiniteMeasure x r)
      continuous_of_discreteTopology.aestronglyMeasurable
      (∑ y : ↥(Metric.closedBall x r), ‖g y.1‖)
      ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun y hy ↦
        Finset.single_le_sum (fun z _ ↦ norm_nonneg (g z.1))
          (Finset.mem_univ (⟨y, hy⟩ : ↥(Metric.closedBall x r))))

/-- Theorem 2.12 instantiated on the $3 \times 3$ Gaussian smoothing filter on `PlanarPixelSpace`
($M = 1/4$, $\sup_x \mu(B^{cl}(x, 1)) = 9$, $E = 4$). -/
theorem eLpNorm_closedFilterConv_gaussianPixelFilter_le (g : PlanarPixelSpace → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (closedFilterConv g gaussianPixelFilter) p planarPixelMeasure ≤
      ENNReal.ofReal (1 / 4) * 9 * ENNReal.ofReal ((4 : ℝ) ^ (1 / p.toReal)) *
        eLpNorm g p planarPixelMeasure := by
  have hsup : (⨆ x : PlanarPixelSpace, planarPixelMeasure (Metric.closedBall x 1)) = 9 := by
    have _ : Nonempty PlanarPixelSpace := ⟨planarPixel 0 0⟩
    simp [planarPixelMeasure_closedBall_one]
  simpa [hsup] using eLpNorm_closedFilterConv_le isMetricMeasure_planarPixelMeasure
    hasEqualRadiusBesicovitch_planarPixelSpace zero_lt_one isTauAdditiveSigned_gaussianPixelFilter
    isClosedAdaptedFilter_gaussianPixelFilter isMeasurableClosedFilter_gaussianPixelFilter
    (isBoundedLocallyIntegrable_planarPixelMeasure g) hp hptop

/-- Theorem 2.12 instantiated on the $3 \times 3$ signed Prewitt edge-detection filter on
`PlanarPixelSpace` ($M = 1$, $\sup_x \mu(B^{cl}(x, 1)) = 9$, $E = 4$). -/
theorem eLpNorm_closedFilterConv_prewittPixelFilter_le (g : PlanarPixelSpace → ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (closedFilterConv g prewittPixelFilter) p planarPixelMeasure ≤
      9 * ENNReal.ofReal ((4 : ℝ) ^ (1 / p.toReal)) * eLpNorm g p planarPixelMeasure := by
  have hsup : (⨆ x : PlanarPixelSpace, planarPixelMeasure (Metric.closedBall x 1)) = 9 := by
    have _ : Nonempty PlanarPixelSpace := ⟨planarPixel 0 0⟩
    simp [planarPixelMeasure_closedBall_one]
  simpa [hsup] using eLpNorm_closedFilterConv_le isMetricMeasure_planarPixelMeasure
    hasEqualRadiusBesicovitch_planarPixelSpace zero_lt_one isTauAdditiveSigned_prewittPixelFilter
    isClosedAdaptedFilter_prewittPixelFilter isMeasurableClosedFilter_prewittPixelFilter
    (isBoundedLocallyIntegrable_planarPixelMeasure g) hp hptop

end Papers.arxiv_2403_10437
