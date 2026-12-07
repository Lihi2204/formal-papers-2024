module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CompatibleMetric.ContinuousPseudometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Completion

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# $\ell^1$-Products, Radon Probability Measures, and Couplings

This module formalizes the measure-theoretic and $\ell^1$-product infrastructure on arbitrary
(possibly non-separable, possibly incomplete) metrizable spaces needed for the Wasserstein-1
construction and Kantorovich–Rubinstein duality in `WassersteinDuality.lean`:

1. **$\ell^1$-product metrics**: `ell1CompatibleMetric`, `ell1Emb`, and the isometric embedding of
   compatible metric spaces (`isometry_ell1CompatibleMetric` and preservation of finite-distance
   classes).
2. **Radon probability measures on `borel Z`**: `RadonProbMeasure Z`, Dirac and finite convex
   combinations (`diracRadonProb`, `convexCombRadonProb`, `convexCombFinRadonProb`),
   $\sigma$-compact full-measure supports (`RadonProbMeasure.exists_isSigmaCompact_measure_eq_one`),
   continuous pushforwards (`RadonProbMeasure.mapContinuous`), and subspace extensions
   (`extRadonProb`).
3. **Product Radon measures and couplings**: `RadonProbMeasure.prod`, `IsRadonCoupling`,
   `prod_isRadonCoupling`, `IsRadonCoupling.swap`, `diracCouplingLeft`, `diracCouplingRight`,
   `diagRadonCoupling`, and `IsRadonCoupling.integral_sub_eq`.

## Main declarations

- `Papers.arxiv_2407_03030.ell1CompatibleMetric`, `Papers.arxiv_2407_03030.ell1Emb`,
  `Papers.arxiv_2407_03030.isometry_ell1CompatibleMetric`
- `Papers.arxiv_2407_03030.RadonProbMeasure`, `Papers.arxiv_2407_03030.diracRadonProb`,
  `Papers.arxiv_2407_03030.convexCombRadonProb`, `Papers.arxiv_2407_03030.extRadonProb`
- `Papers.arxiv_2407_03030.RadonProbMeasure.prod`, `Papers.arxiv_2407_03030.IsRadonCoupling`,
  `Papers.arxiv_2407_03030.prod_isRadonCoupling`

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v4`.
- Subsubsection 2.4.1 (`\label{subsec:ell1}`, Proposition `\label{prop:ellisom}`):
  `ell1CompatibleMetric`, `ell1Emb`, `ell1CompatibleMetric_emb_eq`,
  `isometry_ell1CompatibleMetric`, `ell1CompatibleMetric_mem_finiteDistClass`.
- Subsection 2.4.2:
  `RadonProbMeasure`, `RadonProbMeasure.exists_isSigmaCompact_measure_eq_one`, `extRadonProb`,
  `extRadonProb_apply_eq_inter`, `extRadonProb_compl_range`, `IsRadonCoupling`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_03030

universe u v

/-! ### 1. $\ell^1$-Products of Compatible Metric Spaces -/

section Ell1Product

variable {Z : Type*} [TopologicalSpace Z]

/-- The $\ell^1$-product compatible metric `(x, s), (y, t) ↦ d x y + dist s t` on `Z × S`. -/
noncomputable def ell1CompatibleMetric (S : Type*) [MetricSpace S] (d : CompatibleMetric Z) :
    CompatibleMetric (Z × S) where
  dist p q := d p.1 q.1 + dist p.2 q.2
  dist_self p := by simp
  eq_of_dist_eq_zero p q h := by
    have hd0 : 0 ≤ d p.1 q.1 := d.dist_nonneg p.1 q.1
    have hs0 : 0 ≤ dist p.2 q.2 := dist_nonneg
    have h1 : d p.1 q.1 = 0 := by linarith
    have h2 : dist p.2 q.2 = 0 := by linarith
    exact Prod.ext (d.eq_of_dist_eq_zero h1) (eq_of_dist_eq_zero h2)
  dist_comm p q := by rw [d.dist_comm p.1 q.1, dist_comm p.2 q.2]
  dist_triangle p q r := by
    linarith [d.dist_triangle p.1 q.1 r.1, dist_triangle p.2 q.2 r.2]
  isOpen_iff U := by
    refine ⟨fun hU p hp ↦ ?_, fun hU ↦ ?_⟩
    · obtain ⟨u, v, huo, hvo, hp1, hp2, huv⟩ := isOpen_prod_iff.mp hU p.1 p.2 hp
      obtain ⟨ε₁, hε₁, hball₁⟩ := (d.isOpen_iff u).mp huo p.1 hp1
      obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hvo p.2 hp2
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq ↦ huv ⟨hball₁ q.1 ?_, hball₂ ?_⟩⟩
      · exact (le_add_of_nonneg_right dist_nonneg).trans_lt (hq.trans_le (min_le_left _ _))
      · refine Metric.mem_ball.mpr ?_
        rw [dist_comm]
        exact (le_add_of_nonneg_left (d.dist_nonneg p.1 q.1)).trans_lt
          (hq.trans_le (min_le_right _ _))
    · rw [isOpen_iff_forall_mem_open]
      intro p hp
      obtain ⟨δ, hδ, hball⟩ := hU p hp
      let _ : MetricSpace Z := d.toMetricSpace
      have hcont : Continuous (fun q : Z × S ↦ d p.1 q.1 + dist p.2 q.2) :=
        (continuous_const.dist continuous_fst).add (continuous_const.dist continuous_snd)
      refine ⟨{q : Z × S | d p.1 q.1 + dist p.2 q.2 < δ}, hball,
        isOpen_Iio.preimage hcont, ?_⟩
      simp [hδ]

/-- Pointwise evaluation of `ell1CompatibleMetric`. -/
@[simp]
lemma ell1CompatibleMetric_apply (S : Type*) [MetricSpace S] (d : CompatibleMetric Z)
    (p q : Z × S) :
    ell1CompatibleMetric S d p q = d p.1 q.1 + dist p.2 q.2 :=
  rfl

/-- Canonical slice embedding `x ↦ (x, o)` into the product `Z × S`. -/
def ell1Emb {S : Type*} (o : S) (x : Z) : Z × S := (x, o)

omit [TopologicalSpace Z] in
/-- Definitional unfolding of `ell1Emb`. -/
lemma ell1Emb_def {S : Type*} (o : S) (x : Z) : ell1Emb o x = (x, o) := rfl

omit [TopologicalSpace Z] in
/-- Evaluation of `ell1Emb`. -/
@[simp]
lemma ell1Emb_apply {S : Type*} (o : S) (x : Z) : ell1Emb o x = (x, o) := rfl

/-- The slice map `ell1Emb o : Z → Z × S` is a topological embedding. -/
theorem isEmbedding_ell1Emb {S : Type*} [TopologicalSpace S] (o : S) :
    Topology.IsEmbedding (ell1Emb (Z := Z) o) :=
  Topology.IsEmbedding.of_leftInverse (f := Prod.fst) (g := ell1Emb o)
    (fun _ ↦ rfl) continuous_fst (continuous_id.prodMk continuous_const)

/-- The slice map `ell1Emb o` is an isometric embedding from `(Z, d)` into
`(Z × S, ell1CompatibleMetric S d)`. -/
theorem ell1CompatibleMetric_emb_eq (S : Type*) [MetricSpace S] (d : CompatibleMetric Z)
    (o : S) (x y : Z) :
    ell1CompatibleMetric S d (ell1Emb o x) (ell1Emb o y) = d x y := by
  simp

/-- The operator `d ↦ ell1CompatibleMetric S d` is an isometry of extended metric spaces
whenever `S` is nonempty. -/
theorem isometry_ell1CompatibleMetric (S : Type*) [MetricSpace S] [Nonempty S] :
    Isometry (ell1CompatibleMetric (Z := Z) S) := by
  intro d e
  simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun q ↦ ?_)
  · refine le_iSup_of_le (p.1.1, p.2.1) (le_of_eq ?_)
    congr 2
    dsimp [ell1CompatibleMetric]
    ring
  · obtain ⟨o⟩ := ‹Nonempty S›
    refine le_iSup_of_le ((q.1, o), (q.2, o)) (le_of_eq ?_)
    congr 2
    simp [ell1CompatibleMetric]

/-- Extended `supEDist` under `ell1CompatibleMetric` equals `edist d e` when `S` is nonempty. -/
@[simp]
theorem supEDist_ell1CompatibleMetric (S : Type*) [MetricSpace S] [Nonempty S]
    (d e : CompatibleMetric Z) :
    (ell1CompatibleMetric S d).supEDist (ell1CompatibleMetric S e) = edist d e := by
  rw [← CompatibleMetric.edist_eq_supEDist]
  exact (isometry_ell1CompatibleMetric S) d e

/-- `ell1CompatibleMetric S d` induces the product topology on `Z × S` for
every `d : CompatibleMetric Z`. -/
theorem ell1CompatibleMetric_toTopologicalSpace (S : Type*) [MetricSpace S]
    (d : CompatibleMetric Z) :
    (ell1CompatibleMetric S d).toMetricSpace.toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceProd :=
  rfl

/-- Metrics in the same finite-distance class induce $\ell^1$-product metrics in
the same finite-distance class on `Z × S`. -/
theorem ell1CompatibleMetric_mem_finiteDistClass (S : Type*) [MetricSpace S]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d e : CompatibleMetric Z}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (ell1CompatibleMetric S d) (ell1CompatibleMetric S e) < ⊤ := by
  have hde : edist d e < ⊤ := CompatibleMetric.FiniteDistClass.edist_lt_top hd he
  have hle : edist (ell1CompatibleMetric S d) (ell1CompatibleMetric S e) ≤ edist d e := by
    simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
    refine iSup_le fun p ↦ le_iSup_of_le (p.1.1, p.2.1) (le_of_eq ?_)
    congr 2
    dsimp [ell1CompatibleMetric]
    ring
  exact hle.trans_lt hde

end Ell1Product

/-! ### 2. Radon Probability Measures on Borel Spaces -/

section RadonMeasures

/-- A Radon probability measure on a topological space `Z` equipped with its Borel $\sigma$-algebra
`borel Z` (chosen explicitly rather than through a `[MeasurableSpace Z]` binder, so non-separable
products `Z × Z` can use `borel (Z × Z)` directly). -/
@[ext]
structure RadonProbMeasure (Z : Type u) [TopologicalSpace Z] : Type u where
  /-- Underlying Borel measure on `(Z, borel Z)`. -/
  toMeasure : @Measure Z (borel Z)
  /-- Total mass equals `1`. -/
  isProbability : @IsProbabilityMeasure Z (borel Z) toMeasure
  /-- Inner regularity of every Borel set with respect to compact subsets. -/
  innerRegular : ∀ ⦃A : Set Z⦄, @MeasurableSet Z (borel Z) A →
    ∀ ε > (0 : ℝ≥0∞), ∃ K ⊆ A, IsCompact K ∧ toMeasure (A \ K) < ε

attribute [instance] RadonProbMeasure.isProbability

/-- Every $\sigma$-compact subset of a `T2Space Z` is Borel measurable. -/
lemma borel_measurableSet_of_isSigmaCompact {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {S : Set Z} (hS : IsSigmaCompact S) :
    @MeasurableSet Z (borel Z) S := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  obtain ⟨K, hKc, rfl⟩ := hS
  exact MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet

namespace RadonProbMeasure

/-- Bridge lemma: on any `T2Space Z`, `μ.innerRegular` is equivalent to Mathlib's
`@Measure.InnerRegular Z (borel Z) _ μ.toMeasure`. -/
theorem innerRegular_iff_measureInnerRegular {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (μ : @Measure Z (borel Z)) [@IsProbabilityMeasure Z (borel Z) μ] :
    (∀ ⦃A : Set Z⦄, @MeasurableSet Z (borel Z) A →
      ∀ ε > (0 : ℝ≥0∞), ∃ K ⊆ A, IsCompact K ∧ μ (A \ K) < ε) ↔
      @Measure.InnerRegular Z (borel Z) _ μ := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  constructor
  · intro h
    refine ⟨fun A hA r hr ↦ ?_⟩
    obtain ⟨K, hKA, hKcomp, hKlt⟩ := h hA (μ A - r) (tsub_pos_of_lt hr)
    refine ⟨K, hKA, hKcomp, ?_⟩
    have hsub : μ A - μ K < μ A - r := le_measure_sdiff.trans_lt hKlt
    exact lt_of_tsub_lt_tsub_left hsub
  · intro h A hA ε hε
    exact MeasurableSet.exists_isCompact_sdiff_lt hA (measure_ne_top μ A) hε.ne'

/-- Construct a `RadonProbMeasure Z` from an inner-regular Borel probability measure in a `T2Space`.
-/
noncomputable def ofInnerRegular {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (μ : @Measure Z (borel Z)) [hprob : @IsProbabilityMeasure Z (borel Z) μ]
    (hreg : @Measure.InnerRegular Z (borel Z) _ μ) : RadonProbMeasure Z where
  toMeasure := μ
  isProbability := hprob
  innerRegular := by
    intro A hA ε hε
    exact (innerRegular_iff_measureInnerRegular μ).mpr hreg hA ε hε

/-- Lebesgue integral of `f : Z → ℝ≥0∞` against a `RadonProbMeasure Z`. -/
noncomputable def lintegral {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z)
    (f : Z → ℝ≥0∞) : ℝ≥0∞ :=
  @MeasureTheory.lintegral Z (borel Z) μ.toMeasure f

/-- Definitional unfolding of `RadonProbMeasure.lintegral`. -/
lemma lintegral_def {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z)
    (f : Z → ℝ≥0∞) :
    μ.lintegral f = @MeasureTheory.lintegral Z (borel Z) μ.toMeasure f :=
  rfl

/-- Bochner integral of `f : Z → ℝ` against a `RadonProbMeasure Z`. -/
noncomputable def integral {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z)
    (f : Z → ℝ) : ℝ :=
  MeasureTheory.integral (μ := (μ.toMeasure : @Measure Z (borel Z))) f

/-- Definitional unfolding of `RadonProbMeasure.integral`. -/
lemma integral_def {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z)
    (f : Z → ℝ) :
    μ.integral f = MeasureTheory.integral (μ := (μ.toMeasure : @Measure Z (borel Z))) f :=
  rfl

/-- Integrability of `f : Z → ℝ` with respect to `(Z, borel Z, μ.toMeasure)`. -/
def Integrable {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z)
    (f : Z → ℝ) : Prop :=
  Integrable[borel Z] f μ.toMeasure

/-- Definitional unfolding of `RadonProbMeasure.Integrable`. -/
lemma integrable_def {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z)
    (f : Z → ℝ) :
    μ.Integrable f = Integrable[borel Z] f μ.toMeasure :=
  rfl

/-- A `RadonProbMeasure Z` assigns measure `1` to `Set.univ`. -/
lemma measure_univ {Z : Type u} [TopologicalSpace Z] (μ : RadonProbMeasure Z) :
    μ.toMeasure Set.univ = 1 :=
  @MeasureTheory.measure_univ Z (borel Z) μ.toMeasure μ.isProbability

/-- Every Radon probability measure on a `T2Space Z` is concentrated on a $\sigma$-compact subset
`S ⊆ Z` (hence $F_\sigma$ in metrizable spaces). -/
theorem exists_isSigmaCompact_measure_eq_one {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (μ : RadonProbMeasure Z) :
    ∃ S : Set Z, IsSigmaCompact S ∧ μ.toMeasure S = 1 := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  have hK : ∀ n : ℕ, ∃ K : Set Z, IsCompact K ∧ μ.toMeasure (Set.univ \ K) < (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ n :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) n
    obtain ⟨K, _, hKc, hKlt⟩ := μ.innerRegular MeasurableSet.univ _ hpos
    exact ⟨K, hKc, hKlt⟩
  choose K hKc hKlt using hK
  let S : Set Z := ⋃ n : ℕ, K n
  have hS_sc : IsSigmaCompact S := isSigmaCompact_iUnion_of_isCompact K hKc
  have hS_meas : MeasurableSet S := borel_measurableSet_of_isSigmaCompact hS_sc
  have hcompl_zero : μ.toMeasure Sᶜ = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
    have hsub : Sᶜ ⊆ Set.univ \ K n := by
      intro x hx
      refine ⟨trivial, fun hxn ↦ hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)⟩
    exact (measure_mono hsub).trans ((hKlt n).le.trans hn.le)
  have huniv : μ.toMeasure (S ∪ Sᶜ) = μ.toMeasure S + μ.toMeasure Sᶜ :=
    measure_union disjoint_compl_right hS_meas.compl
  rw [Set.union_compl_self, μ.measure_univ, hcompl_zero, add_zero] at huniv
  exact ⟨S, hS_sc, huniv.symm⟩

/-- Pushforward of a `RadonProbMeasure Z` along a continuous map `f : Z → Ω` into a `T2Space Ω`. -/
noncomputable def mapContinuous {Z : Type u} {Ω : Type v} [TopologicalSpace Z] [TopologicalSpace Ω]
    [T2Space Ω] (f : Z → Ω) (hf : Continuous f) (μ : RadonProbMeasure Z) :
    RadonProbMeasure Ω :=
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  have hfm : Measurable f := hf.measurable
  { toMeasure := μ.toMeasure.map f
    isProbability :=
      (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).mpr μ.isProbability
    innerRegular := by
      intro A hA ε hε
      obtain ⟨K, hKA, hKc, hKlt⟩ := μ.innerRegular (hfm hA) ε hε
      refine ⟨f '' K, Set.image_subset_iff.mpr hKA, hKc.image hf, ?_⟩
      have himg_meas : MeasurableSet (f '' K) := (hKc.image hf).isClosed.measurableSet
      rw [Measure.map_apply hfm (hA.diff himg_meas)]
      have hsub : f ⁻¹' (A \ f '' K) ⊆ f ⁻¹' A \ K := by
        rintro x ⟨hxA, hxn⟩
        exact ⟨hxA, fun hxK ↦ hxn ⟨x, hxK, rfl⟩⟩
      exact (measure_mono hsub).trans_lt hKlt }

/-- Evaluation of `(μ.mapContinuous f hf).toMeasure` on a Borel set. -/
@[simp]
lemma mapContinuous_apply {Z : Type u} {Ω : Type v} [TopologicalSpace Z] [TopologicalSpace Ω]
    [T2Space Ω] {f : Z → Ω} (hf : Continuous f) (μ : RadonProbMeasure Z)
    {A : Set Ω} (hA : @MeasurableSet Ω (borel Ω) A) :
    (μ.mapContinuous f hf).toMeasure A = μ.toMeasure (f ⁻¹' A) := by
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  exact Measure.map_apply hf.measurable hA

/-- Lebesgue integral under `mapContinuous`. -/
lemma mapContinuous_lintegral {Z : Type u} {Ω : Type v} [TopologicalSpace Z] [TopologicalSpace Ω]
    [T2Space Ω] {f : Z → Ω} (hf : Continuous f) (μ : RadonProbMeasure Z)
    {g : Ω → ℝ≥0∞} (hg : @Measurable Ω _ (borel Ω) _ g) :
    (μ.mapContinuous f hf).lintegral g = μ.lintegral (fun x ↦ g (f x)) := by
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  exact MeasureTheory.lintegral_map hg hf.measurable

/-- Bochner integral under `mapContinuous` for continuous integrands. -/
lemma mapContinuous_integral_of_continuous {Z : Type u} {Ω : Type v} [TopologicalSpace Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Continuous f) (μ : RadonProbMeasure Z)
    {g : Ω → ℝ} (hg : Continuous g) :
    (μ.mapContinuous f hf).integral g = μ.integral (fun x ↦ g (f x)) := by
  rw [integral_def, integral_def]
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  exact MeasureTheory.integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable

/-- Integrability pullback under `mapContinuous` for continuous functions. -/
lemma mapContinuous_integrable_iff_of_continuous {Z : Type u} {Ω : Type v} [TopologicalSpace Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Continuous f) (μ : RadonProbMeasure Z)
    {g : Ω → ℝ} (hg : Continuous g) :
    (μ.mapContinuous f hf).Integrable g ↔ μ.Integrable (fun x ↦ g (f x)) := by
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  exact MeasureTheory.integrable_map_measure hg.aestronglyMeasurable hf.measurable.aemeasurable

end RadonProbMeasure

/-- Dirac Radon probability measure $\delta_x$ on a `T1Space Z`. -/
noncomputable def diracRadonProb {Z : Type u} [TopologicalSpace Z] [T1Space Z] (x : Z) :
    RadonProbMeasure Z :=
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  { toMeasure := Measure.dirac x
    isProbability := Measure.dirac.isProbabilityMeasure
    innerRegular := by
      intro A hA ε hε
      by_cases hx : x ∈ A
      · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
        simpa [Measure.dirac_apply] using hε
      · refine ⟨∅, Set.empty_subset A, isCompact_empty, ?_⟩
        simp [Measure.dirac_apply, hx, hε] }

/-- Evaluation of `diracRadonProb x` on any set. -/
@[simp]
lemma diracRadonProb_apply {Z : Type u} [TopologicalSpace Z] [T1Space Z] (x : Z) (A : Set Z) :
    (diracRadonProb x).toMeasure A = A.indicator 1 x := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  exact Measure.dirac_apply x A

/-- Lebesgue integral against `diracRadonProb x`. -/
@[simp]
lemma diracRadonProb_lintegral {Z : Type u} [TopologicalSpace Z] [T1Space Z] (x : Z)
    (f : Z → ℝ≥0∞) :
    (diracRadonProb x).lintegral f = f x := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  exact MeasureTheory.lintegral_dirac x f

/-- Bochner integral against `diracRadonProb x`. -/
@[simp]
lemma diracRadonProb_integral {Z : Type u} [TopologicalSpace Z] [T1Space Z] (x : Z)
    (f : Z → ℝ) :
    (diracRadonProb x).integral f = f x := by
  rw [RadonProbMeasure.integral_def]
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  exact MeasureTheory.integral_dirac f x

/-- Pushing `diracRadonProb x` forward along a continuous map yields `diracRadonProb (f x)`. -/
@[simp]
lemma mapContinuous_diracRadonProb {Z : Type u} {Ω : Type v} [TopologicalSpace Z] [T1Space Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Continuous f) (x : Z) :
    (diracRadonProb x).mapContinuous f hf = diracRadonProb (f x) := by
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  apply RadonProbMeasure.ext
  ext A hA
  change ((diracRadonProb x).toMeasure.map f) A = (diracRadonProb (f x)).toMeasure A
  rw [Measure.map_apply hf.measurable hA]
  simp only [diracRadonProb_apply]
  rfl

/-- Finite convex combination $\sum_{i \in s} c_i \delta_{x_i}$ of Dirac measures as a
`RadonProbMeasure Z`. -/
noncomputable def convexCombRadonProb {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc0 : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) (x : ι → Z) : RadonProbMeasure Z where
  toMeasure := ∑ i ∈ s, ENNReal.ofReal (c i) • @Measure.dirac Z (borel Z) (x i)
  isProbability := by
    let _ : MeasurableSpace Z := borel Z
    have _ : BorelSpace Z := ⟨rfl⟩
    refine ⟨?_⟩
    change (⇑(∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (x i))) Set.univ = 1
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hc0, hc1, ENNReal.ofReal_one]
  innerRegular := by
    classical
    let _ : MeasurableSpace Z := borel Z
    have _ : BorelSpace Z := ⟨rfl⟩
    intro A hA ε hε
    let t := s.filter fun i ↦ x i ∈ A
    let K : Set Z := ↑(t.image x)
    have hKA : K ⊆ A := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact (Finset.mem_filter.mp hi).2
    have hKc : IsCompact K := Finset.finite_toSet (t.image x) |>.isCompact
    have hzero : (∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (x i)) (A \ K) = 0 := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [smul_apply, smul_eq_mul]
      by_cases hxi : x i ∈ A
      · have hxK : x i ∈ K := Finset.mem_coe.mpr
          (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨hi, hxi⟩))
        have hnot : x i ∉ A \ K := fun h ↦ h.2 hxK
        simp [Measure.dirac_apply, hnot]
      · have hnot : x i ∉ A \ K := fun h ↦ hxi h.1
        simp [Measure.dirac_apply, hnot]
    exact ⟨K, hKA, hKc, hzero.symm ▸ hε⟩

/-- Evaluation lemma for `convexCombRadonProb.toMeasure`. -/
lemma convexCombRadonProb_toMeasure {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc0 : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) (x : ι → Z) :
    (convexCombRadonProb s c hc0 hc1 x).toMeasure =
      ∑ i ∈ s, ENNReal.ofReal (c i) • @Measure.dirac Z (borel Z) (x i) :=
  rfl

/-- `Fin n` specialization of `convexCombRadonProb`. -/
noncomputable def convexCombFinRadonProb {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {n : ℕ} (c : Fin n → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1) (x : Fin n → Z) :
    RadonProbMeasure Z :=
  convexCombRadonProb Finset.univ c (fun i _ ↦ hc0 i) hc1 x

/-- Lebesgue integral against `convexCombRadonProb`. -/
lemma convexCombRadonProb_lintegral {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc0 : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) (x : ι → Z) (f : Z → ℝ≥0∞) :
    (convexCombRadonProb s c hc0 hc1 x).lintegral f =
      ∑ i ∈ s, ENNReal.ofReal (c i) * f (x i) := by
  rw [RadonProbMeasure.lintegral_def, convexCombRadonProb_toMeasure]
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  rw [MeasureTheory.lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac, smul_eq_mul]

/-- Every continuous function is integrable against `convexCombRadonProb`. -/
lemma convexCombRadonProb_integrable_of_continuous {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc0 : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) (x : ι → Z) {f : Z → ℝ} :
    (convexCombRadonProb s c hc0 hc1 x).Integrable f := by
  rw [RadonProbMeasure.integrable_def, convexCombRadonProb_toMeasure]
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  rw [MeasureTheory.integrable_finsetSum_measure]
  intro i _
  exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral against `convexCombRadonProb`. -/
lemma convexCombRadonProb_integral {Z : Type u} [TopologicalSpace Z] [T1Space Z]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc0 : ∀ i ∈ s, 0 ≤ c i)
    (hc1 : ∑ i ∈ s, c i = 1) (x : ι → Z) (f : Z → ℝ) :
    (convexCombRadonProb s c hc0 hc1 x).integral f = ∑ i ∈ s, c i * f (x i) := by
  rw [RadonProbMeasure.integral_def, convexCombRadonProb_toMeasure]
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  rw [MeasureTheory.integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hc0 i hi)]
  · intro i _
    exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Extension `μ̂` of a Radon probability measure `μ` on `Z` along a topological embedding
`f : Z → Ω` into a `T2Space Ω`. -/
noncomputable def extRadonProb {Z : Type u} {Ω : Type v} [TopologicalSpace Z] [TopologicalSpace Ω]
    [T2Space Ω] {f : Z → Ω} (hf : Topology.IsEmbedding f) (μ : RadonProbMeasure Z) :
    RadonProbMeasure Ω :=
  μ.mapContinuous f hf.continuous

/-- Evaluation of `extRadonProb hf μ` on Borel sets agrees with `μ(f⁻¹(A) ∩ S)` for any Borel set
`S` with `μ S = 1` (hence is independent of the choice of $\sigma$-compact support `S`). -/
theorem extRadonProb_apply_eq_inter {Z : Type u} {Ω : Type v} [TopologicalSpace Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Topology.IsEmbedding f)
    (μ : RadonProbMeasure Z) {S : Set Z} (hSm : @MeasurableSet Z (borel Z) S)
    (hS : μ.toMeasure S = 1) {A : Set Ω} (hA : @MeasurableSet Ω (borel Ω) A) :
    (extRadonProb hf μ).toMeasure A = μ.toMeasure (f ⁻¹' A ∩ S) := by
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  rw [extRadonProb, RadonProbMeasure.mapContinuous_apply hf.continuous μ hA]
  have hSc : μ.toMeasure Sᶜ = 0 := by
    have huniv := measure_compl hSm (measure_ne_top μ.toMeasure S)
    rw [μ.measure_univ, hS, tsub_self] at huniv
    exact huniv
  have hdisj : Disjoint (f ⁻¹' A ∩ S) (f ⁻¹' A \ S) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hunion : f ⁻¹' A = (f ⁻¹' A ∩ S) ∪ (f ⁻¹' A \ S) := (Set.inter_union_sdiff _ _).symm
  have hdiff_zero : μ.toMeasure (f ⁻¹' A \ S) = 0 :=
    le_antisymm ((measure_mono (Set.sdiff_subset_compl (f ⁻¹' A) S)).trans_eq hSc) zero_le
  have hm2 : MeasurableSet (f ⁻¹' A \ S) := (hf.continuous.measurable hA).diff hSm
  conv_lhs => rw [hunion, measure_union hdisj hm2, hdiff_zero, add_zero]

/-- The extension `extRadonProb hf μ` assigns measure `0` to `(Set.range f)ᶜ`. -/
theorem extRadonProb_compl_range {Z : Type u} {Ω : Type v} [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Topology.IsEmbedding f)
    (μ : RadonProbMeasure Z) :
    (extRadonProb hf μ).toMeasure (Set.range f)ᶜ = 0 := by
  let _ : MeasurableSpace Z := borel Z
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Z := ⟨rfl⟩
  have _ : BorelSpace Ω := ⟨rfl⟩
  obtain ⟨S, hS_sc, hS_one⟩ := μ.exists_isSigmaCompact_measure_eq_one
  have hfS_sc : IsSigmaCompact (f '' S) := hS_sc.image hf.continuous
  have hfS_meas : MeasurableSet (f '' S) := borel_measurableSet_of_isSigmaCompact hfS_sc
  have hsub : (Set.range f)ᶜ ⊆ (f '' S)ᶜ := by
    intro y hy hmem
    obtain ⟨x, _, rfl⟩ := hmem
    exact hy ⟨x, rfl⟩
  refine le_antisymm ((measure_mono hsub).trans_eq ?_) zero_le
  rw [extRadonProb, RadonProbMeasure.mapContinuous_apply hf.continuous μ hfS_meas.compl]
  have hS_meas : MeasurableSet S := borel_measurableSet_of_isSigmaCompact hS_sc
  have hSc : μ.toMeasure Sᶜ = 0 := by
    have huniv := measure_compl hS_meas (measure_ne_top μ.toMeasure S)
    rw [μ.measure_univ, hS_one, tsub_self] at huniv
    exact huniv
  have hsub2 : f ⁻¹' (f '' S)ᶜ ⊆ Sᶜ := by
    intro x hx hxS
    exact hx ⟨x, hxS, rfl⟩
  exact le_antisymm ((measure_mono hsub2).trans_eq hSc) zero_le

/-- Lebesgue integral against `extRadonProb hf μ` equals integral on `Z` for Borel functions. -/
lemma extRadonProb_lintegral {Z : Type u} {Ω : Type v} [TopologicalSpace Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Topology.IsEmbedding f)
    (μ : RadonProbMeasure Z) {g : Ω → ℝ≥0∞} (hg : @Measurable Ω _ (borel Ω) _ g) :
    (extRadonProb hf μ).lintegral g = μ.lintegral (fun x ↦ g (f x)) :=
  RadonProbMeasure.mapContinuous_lintegral hf.continuous μ hg

/-- Bochner integral against `extRadonProb hf μ` equals integral on `Z` for continuous functions.
-/
lemma extRadonProb_integral_of_continuous {Z : Type u} {Ω : Type v} [TopologicalSpace Z]
    [TopologicalSpace Ω] [T2Space Ω] {f : Z → Ω} (hf : Topology.IsEmbedding f)
    (μ : RadonProbMeasure Z) {g : Ω → ℝ} (hg : Continuous g) :
    (extRadonProb hf μ).integral g = μ.integral (fun x ↦ g (f x)) :=
  RadonProbMeasure.mapContinuous_integral_of_continuous hf.continuous μ hg

end RadonMeasures

/-! ### 3. Product Radon Measures and Couplings -/

section Couplings

private noncomputable def prodSupport {X : Type*} [TopologicalSpace X] [T2Space X]
    (μ : RadonProbMeasure X) : Set X :=
  Classical.choose μ.exists_isSigmaCompact_measure_eq_one

private lemma prodSupport_isSigmaCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    (μ : RadonProbMeasure X) : IsSigmaCompact (prodSupport μ) :=
  (Classical.choose_spec μ.exists_isSigmaCompact_measure_eq_one).1

private lemma prodSupport_measure_eq_one {X : Type*} [TopologicalSpace X] [T2Space X]
    (μ : RadonProbMeasure X) : μ.toMeasure (prodSupport μ) = 1 :=
  (Classical.choose_spec μ.exists_isSigmaCompact_measure_eq_one).2

private noncomputable def prodSubMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    (μ : RadonProbMeasure X) : @Measure (prodSupport μ) (borel (prodSupport μ)) :=
  @Measure.comap (prodSupport μ) X (borel (prodSupport μ)) (borel X) Subtype.val μ.toMeasure

private lemma prodSubMeasure_isProbability {X : Type*} [TopologicalSpace X] [T2Space X]
    (μ : RadonProbMeasure X) :
    @IsProbabilityMeasure (prodSupport μ) (borel (prodSupport μ)) (prodSubMeasure μ) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace (prodSupport μ) := borel (prodSupport μ)
  have _ : BorelSpace (prodSupport μ) := ⟨rfl⟩
  have hrange : MeasurableSet (Set.range (Subtype.val : prodSupport μ → X)) := by
    rw [Subtype.range_coe]
    exact borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact μ)
  have hemb : MeasurableEmbedding (Subtype.val : prodSupport μ → X) :=
    Topology.IsEmbedding.subtypeVal.measurableEmbedding hrange
  refine ⟨?_⟩
  rw [prodSubMeasure, hemb.comap_apply, Set.image_univ, Subtype.range_coe]
  exact prodSupport_measure_eq_one μ

private noncomputable def prodMeasureOnSupports {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    (α : RadonProbMeasure X) (β : RadonProbMeasure Y) :
    @Measure (prodSupport α × prodSupport β)
      (@Prod.instMeasurableSpace (prodSupport α) (prodSupport β)
        (borel (prodSupport α)) (borel (prodSupport β))) :=
  @Measure.prod (prodSupport α) (prodSupport β)
    (borel (prodSupport α)) (borel (prodSupport β))
    (prodSubMeasure α) (prodSubMeasure β)

/-- Product `α.prod β : RadonProbMeasure (X × Y)` of two Radon probability measures on metrizable
spaces, constructed via $\sigma$-compact full-measure supports `S_X` and `S_Y` so that
`Prod.instMeasurableSpace = borel (S_X × S_Y)` holds on `S_X × S_Y`. -/
@[no_expose]
noncomputable def RadonProbMeasure.prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    (α : RadonProbMeasure X) (β : RadonProbMeasure Y) : RadonProbMeasure (X × Y) := by
  let mX : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let mY : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let _ : SigmaCompactSpace (prodSupport α) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (prodSupport_isSigmaCompact α)
  let _ : SigmaCompactSpace (prodSupport β) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (prodSupport_isSigmaCompact β)
  let _ : SecondCountableTopology (prodSupport α) := inferInstance
  let _ : SecondCountableTopology (prodSupport β) := inferInstance
  let _ : MeasurableSpace (prodSupport α) := borel (prodSupport α)
  let _ : MeasurableSpace (prodSupport β) := borel (prodSupport β)
  have _ : BorelSpace (prodSupport α) := ⟨rfl⟩
  have _ : BorelSpace (prodSupport β) := ⟨rfl⟩
  let _ : MeasurableSpace (prodSupport α × prodSupport β) := Prod.instMeasurableSpace
  have _ : BorelSpace (prodSupport α × prodSupport β) := Prod.borelSpace
  let _ : MeasurableSpace (X × Y) := borel (X × Y)
  have _ : BorelSpace (X × Y) := ⟨rfl⟩
  let _ : @IsProbabilityMeasure (prodSupport α) (borel (prodSupport α)) (prodSubMeasure α) :=
    prodSubMeasure_isProbability α
  let _ : @IsProbabilityMeasure (prodSupport β) (borel (prodSupport β)) (prodSubMeasure β) :=
    prodSubMeasure_isProbability β
  let πS : Measure (prodSupport α × prodSupport β) := prodMeasureOnSupports α β
  have hπS_prob : IsProbabilityMeasure πS := by
    dsimp [πS, prodMeasureOnSupports]
    infer_instance
  have hπS_reg : Measure.InnerRegular πS := by
    let _ := hπS_prob
    infer_instance
  let f : prodSupport α × prodSupport β → X × Y := Prod.map Subtype.val Subtype.val
  have hf : Continuous f := continuous_subtype_val.prodMap continuous_subtype_val
  have hfm : Measurable f := hf.measurable
  exact
    { toMeasure := πS.map f
      isProbability :=
        (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).mpr hπS_prob
      innerRegular := by
        intro A hA ε hε
        have hpre : MeasurableSet (f ⁻¹' A) := hfm hA
        have hlt := hpre.exists_isCompact_sdiff_lt (measure_ne_top πS (f ⁻¹' A)) hε.ne'
        obtain ⟨K, hKA, hKc, hKlt⟩ := hlt
        refine ⟨f '' K, Set.image_subset_iff.mpr hKA, hKc.image hf, ?_⟩
        have himg_meas : MeasurableSet (f '' K) := (hKc.image hf).isClosed.measurableSet
        rw [Measure.map_apply hfm (hA.diff himg_meas)]
        have hsub : f ⁻¹' (A \ f '' K) ⊆ f ⁻¹' A \ K := by
          rintro x ⟨hxA, hxn⟩
          exact ⟨hxA, fun hxK ↦ hxn ⟨x, hxK, rfl⟩⟩
        exact (measure_mono hsub).trans_lt hKlt }

/-- A Radon coupling of `α` and `β` is a Radon probability measure `π` on `(Z × Z, borel (Z × Z))`
whose marginals on cylinders `A × Set.univ` and `Set.univ × A` equal `α(A)` and `β(A)` for all
Borel sets `A`. -/
structure IsRadonCoupling {Z : Type u} [TopologicalSpace Z]
    (π : RadonProbMeasure (Z × Z)) (α β : RadonProbMeasure Z) : Prop where
  /-- First marginal condition: `π(A × Z) = α(A)` for all Borel `A ⊆ Z`. -/
  fst_eq : ∀ ⦃A : Set Z⦄, @MeasurableSet Z (borel Z) A →
    π.toMeasure (A ×ˢ Set.univ) = α.toMeasure A
  /-- Second marginal condition: `π(Z × A) = β(A)` for all Borel `A ⊆ Z`. -/
  snd_eq : ∀ ⦃A : Set Z⦄, @MeasurableSet Z (borel Z) A →
    π.toMeasure (Set.univ ×ˢ A) = β.toMeasure A

/-- Every Radon coupling satisfies `π.mapContinuous Prod.fst = α` when `T2Space Z`. -/
lemma IsRadonCoupling.mapContinuous_fst {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {π : RadonProbMeasure (Z × Z)} {α β : RadonProbMeasure Z} (hπ : IsRadonCoupling π α β) :
    π.mapContinuous Prod.fst continuous_fst = α := by
  let _ : MeasurableSpace Z := borel Z
  apply RadonProbMeasure.ext
  refine Measure.ext fun A hA ↦ ?_
  rw [RadonProbMeasure.mapContinuous_apply continuous_fst π hA]
  simpa [Set.prod_univ] using hπ.fst_eq hA

/-- Second marginal pushforward of a Radon coupling in a `T2Space`. -/
lemma IsRadonCoupling.mapContinuous_snd {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {π : RadonProbMeasure (Z × Z)} {α β : RadonProbMeasure Z} (hπ : IsRadonCoupling π α β) :
    π.mapContinuous Prod.snd continuous_snd = β := by
  let _ : MeasurableSpace Z := borel Z
  apply RadonProbMeasure.ext
  refine Measure.ext fun A hA ↦ ?_
  rw [RadonProbMeasure.mapContinuous_apply continuous_snd π hA]
  simpa [Set.univ_prod] using hπ.snd_eq hA

/-- Product Radon coupling `α.prod β` satisfies `IsRadonCoupling (α.prod β) α β`. -/
theorem prod_isRadonCoupling {Z : Type u} [TopologicalSpace Z] [MetrizableSpace Z]
    (α β : RadonProbMeasure Z) :
    IsRadonCoupling (α.prod β) α β := by
  let mZ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let _ : SigmaCompactSpace (prodSupport α) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (prodSupport_isSigmaCompact α)
  let _ : SigmaCompactSpace (prodSupport β) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (prodSupport_isSigmaCompact β)
  let _ : SecondCountableTopology (prodSupport α) := inferInstance
  let _ : SecondCountableTopology (prodSupport β) := inferInstance
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  let _ : MeasurableSpace (prodSupport α) := borel (prodSupport α)
  let _ : MeasurableSpace (prodSupport β) := borel (prodSupport β)
  have _ : BorelSpace (prodSupport α) := ⟨rfl⟩
  have _ : BorelSpace (prodSupport β) := ⟨rfl⟩
  let _ : MeasurableSpace (prodSupport α × prodSupport β) := Prod.instMeasurableSpace
  have _ : BorelSpace (prodSupport α × prodSupport β) := Prod.borelSpace
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  have _ : BorelSpace (Z × Z) := ⟨rfl⟩
  have _ : IsProbabilityMeasure (prodSubMeasure α) := prodSubMeasure_isProbability α
  have _ : IsProbabilityMeasure (prodSubMeasure β) := prodSubMeasure_isProbability β
  have hrange₁ : MeasurableSet (Set.range (Subtype.val : prodSupport α → Z)) := by
    rw [Subtype.range_coe]
    exact borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact α)
  have hrange₂ : MeasurableSet (Set.range (Subtype.val : prodSupport β → Z)) := by
    rw [Subtype.range_coe]
    exact borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact β)
  have hemb₁ : MeasurableEmbedding (Subtype.val : prodSupport α → Z) :=
    Topology.IsEmbedding.subtypeVal.measurableEmbedding hrange₁
  have hemb₂ : MeasurableEmbedding (Subtype.val : prodSupport β → Z) :=
    Topology.IsEmbedding.subtypeVal.measurableEmbedding hrange₂
  let f : prodSupport α × prodSupport β → Z × Z := Prod.map Subtype.val Subtype.val
  have hf : Continuous f := continuous_subtype_val.prodMap continuous_subtype_val
  have hfm : Measurable f := hf.measurable
  have hfst : ∀ ⦃A : Set Z⦄, MeasurableSet A →
      (α.prod β).toMeasure (A ×ˢ Set.univ) = α.toMeasure A := by
    intro A hA
    rw [Set.prod_univ]
    have hprod_meas : MeasurableSet (Prod.fst ⁻¹' A : Set (Z × Z)) :=
      continuous_fst.measurable hA
    change (Measure.map f (prodMeasureOnSupports α β)) (Prod.fst ⁻¹' A) = α.toMeasure A
    rw [Measure.map_apply hfm hprod_meas]
    have hpre : (f ⁻¹' (Prod.fst ⁻¹' A)) = (Subtype.val ⁻¹' A) ×ˢ Set.univ := by ext p; simp [f]
    rw [hpre, prodMeasureOnSupports, Measure.prod_prod, MeasureTheory.measure_univ, mul_one,
      prodSubMeasure, hemb₁.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hSc : α.toMeasure (prodSupport α)ᶜ = 0 := by
      have huniv := measure_compl
        (borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact α))
        (measure_ne_top α.toMeasure _)
      rw [α.measure_univ, prodSupport_measure_eq_one α, tsub_self] at huniv
      exact huniv
    have hdisj : Disjoint (A ∩ prodSupport α) (A \ prodSupport α) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hunion : A = (A ∩ prodSupport α) ∪ (A \ prodSupport α) :=
      (Set.inter_union_sdiff _ _).symm
    have hdiff0 : α.toMeasure (A \ prodSupport α) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl A _)).trans_eq hSc) zero_le
    conv_rhs => rw [hunion, measure_union hdisj
      (hA.diff (borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact α))),
      hdiff0, add_zero]
  have hsnd : ∀ ⦃A : Set Z⦄, MeasurableSet A →
      (α.prod β).toMeasure (Set.univ ×ˢ A) = β.toMeasure A := by
    intro A hA
    rw [Set.univ_prod]
    have hprod_meas : MeasurableSet (Prod.snd ⁻¹' A : Set (Z × Z)) :=
      continuous_snd.measurable hA
    change (Measure.map f (prodMeasureOnSupports α β)) (Prod.snd ⁻¹' A) = β.toMeasure A
    rw [Measure.map_apply hfm hprod_meas]
    have hpre : (f ⁻¹' (Prod.snd ⁻¹' A)) = Set.univ ×ˢ (Subtype.val ⁻¹' A) := by ext p; simp [f]
    rw [hpre, prodMeasureOnSupports, Measure.prod_prod, MeasureTheory.measure_univ, one_mul,
      prodSubMeasure, hemb₂.comap_apply, Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hSc : β.toMeasure (prodSupport β)ᶜ = 0 := by
      have huniv := measure_compl
        (borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact β))
        (measure_ne_top β.toMeasure _)
      rw [β.measure_univ, prodSupport_measure_eq_one β, tsub_self] at huniv
      exact huniv
    have hdisj : Disjoint (A ∩ prodSupport β) (A \ prodSupport β) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hunion : A = (A ∩ prodSupport β) ∪ (A \ prodSupport β) :=
      (Set.inter_union_sdiff _ _).symm
    have hdiff0 : β.toMeasure (A \ prodSupport β) = 0 :=
      le_antisymm ((measure_mono (Set.sdiff_subset_compl A _)).trans_eq hSc) zero_le
    conv_rhs => rw [hunion, measure_union hdisj
      (hA.diff (borel_measurableSet_of_isSigmaCompact (prodSupport_isSigmaCompact β))),
      hdiff0, add_zero]
  exact ⟨hfst, hsnd⟩

/-- Coordinate swap sends a coupling of `(α, β)` to a coupling of `(β, α)`. -/
theorem IsRadonCoupling.swap {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {π : RadonProbMeasure (Z × Z)} {α β : RadonProbMeasure Z} (hπ : IsRadonCoupling π α β) :
    IsRadonCoupling (π.mapContinuous Prod.swap continuous_swap) β α where
  fst_eq A hA := by
    rw [Set.prod_univ, RadonProbMeasure.mapContinuous_apply continuous_swap π
      (continuous_fst.borel_measurable hA)]
    simpa [Set.preimage, Set.univ_prod] using hπ.snd_eq hA
  snd_eq A hA := by
    rw [Set.univ_prod, RadonProbMeasure.mapContinuous_apply continuous_swap π
      (continuous_snd.borel_measurable hA)]
    simpa [Set.preimage, Set.prod_univ] using hπ.fst_eq hA

/-- Left Dirac coupling `(x, ·)_# β` couples `diracRadonProb x` and `β`. -/
noncomputable def diracCouplingLeft {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (x : Z) (β : RadonProbMeasure Z) : RadonProbMeasure (Z × Z) :=
  β.mapContinuous (Prod.mk x) (continuous_const.prodMk continuous_id)

/-- Definitional unfolding of `diracCouplingLeft`. -/
lemma diracCouplingLeft_def {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (x : Z) (β : RadonProbMeasure Z) :
    diracCouplingLeft x β = β.mapContinuous (Prod.mk x) (continuous_const.prodMk continuous_id) :=
  rfl

/-- `diracCouplingLeft x β` is a Radon coupling of `diracRadonProb x` and `β`. -/
theorem isRadonCoupling_diracCouplingLeft {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (x : Z) (β : RadonProbMeasure Z) :
    IsRadonCoupling (diracCouplingLeft x β) (diracRadonProb x) β where
  fst_eq A hA := by
    rw [Set.prod_univ, diracCouplingLeft_def, RadonProbMeasure.mapContinuous_apply _ β
      (continuous_fst.borel_measurable hA)]
    by_cases hx : x ∈ A
    · have hpre : ((Prod.mk x : Z → Z × Z) ⁻¹' (Prod.fst ⁻¹' A)) = Set.univ := by ext y; simp [hx]
      rw [hpre, β.measure_univ, diracRadonProb_apply, Set.indicator_of_mem hx, Pi.one_apply]
    · have hpre : ((Prod.mk x : Z → Z × Z) ⁻¹' (Prod.fst ⁻¹' A)) = ∅ := by ext y; simp [hx]
      rw [hpre, MeasureTheory.measure_empty (μ := β.toMeasure), diracRadonProb_apply,
        Set.indicator_of_notMem hx]
  snd_eq A hA := by
    rw [Set.univ_prod, diracCouplingLeft_def, RadonProbMeasure.mapContinuous_apply _ β
      (continuous_snd.borel_measurable hA)]
    have hpre : ((Prod.mk x : Z → Z × Z) ⁻¹' (Prod.snd ⁻¹' A)) = A := by ext y; simp
    rw [hpre]

/-- Right Dirac coupling `(·, y)_# α` couples `α` and `diracRadonProb y`. -/
noncomputable def diracCouplingRight {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (α : RadonProbMeasure Z) (y : Z) : RadonProbMeasure (Z × Z) :=
  α.mapContinuous (fun x ↦ (x, y)) (continuous_id.prodMk continuous_const)

/-- Definitional unfolding of `diracCouplingRight`. -/
lemma diracCouplingRight_def {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (α : RadonProbMeasure Z) (y : Z) :
    diracCouplingRight α y =
      α.mapContinuous (fun x ↦ (x, y)) (continuous_id.prodMk continuous_const) :=
  rfl

/-- `diracCouplingRight α y` is a Radon coupling of `α` and `diracRadonProb y`. -/
theorem isRadonCoupling_diracCouplingRight {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (α : RadonProbMeasure Z) (y : Z) :
    IsRadonCoupling (diracCouplingRight α y) α (diracRadonProb y) where
  fst_eq A hA := by
    rw [Set.prod_univ, diracCouplingRight_def, RadonProbMeasure.mapContinuous_apply _ α
      (continuous_fst.borel_measurable hA)]
    have hpre : ((fun x : Z ↦ (x, y)) ⁻¹' (Prod.fst ⁻¹' A)) = A := by ext x; simp
    rw [hpre]
  snd_eq A hA := by
    rw [Set.univ_prod, diracCouplingRight_def, RadonProbMeasure.mapContinuous_apply _ α
      (continuous_snd.borel_measurable hA)]
    by_cases hy : y ∈ A
    · have hpre : ((fun x : Z ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' A)) = Set.univ := by ext x; simp [hy]
      rw [hpre, α.measure_univ, diracRadonProb_apply, Set.indicator_of_mem hy, Pi.one_apply]
    · have hpre : ((fun x : Z ↦ (x, y)) ⁻¹' (Prod.snd ⁻¹' A)) = ∅ := by ext x; simp [hy]
      rw [hpre, MeasureTheory.measure_empty (μ := α.toMeasure), diracRadonProb_apply,
        Set.indicator_of_notMem hy]

/-- Any Radon coupling of `α` and `diracRadonProb p` is supported on `Z × {p}` when `T1Space Z`.
-/
lemma IsRadonCoupling.measure_compl_snd_singleton_eq_zero {Z : Type u} [TopologicalSpace Z]
    [T1Space Z] {π : RadonProbMeasure (Z × Z)} {α : RadonProbMeasure Z} {p : Z}
    (hπ : IsRadonCoupling π α (diracRadonProb p)) :
    π.toMeasure {q : Z × Z | q.2 ≠ p} = 0 := by
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  have hpc : MeasurableSet ({p}ᶜ : Set Z) :=
    (isClosed_singleton (x := p)).isOpen_compl.measurableSet
  have hset : {q : Z × Z | q.2 ≠ p} = Set.univ ×ˢ ({p}ᶜ : Set Z) := by
    ext q; simp
  rw [hset, hπ.snd_eq hpc, diracRadonProb_apply, Set.indicator_of_notMem (by simp)]

/-- Diagonal Radon coupling `(x ↦ (x, x))_# α` couples `α` with itself. -/
noncomputable def diagRadonCoupling {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (α : RadonProbMeasure Z) : RadonProbMeasure (Z × Z) :=
  α.mapContinuous (fun x ↦ (x, x)) (continuous_id.prodMk continuous_id)

/-- Definitional unfolding of `diagRadonCoupling`. -/
lemma diagRadonCoupling_def {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (α : RadonProbMeasure Z) :
    diagRadonCoupling α = α.mapContinuous (fun x ↦ (x, x)) (continuous_id.prodMk continuous_id) :=
  rfl

/-- `diagRadonCoupling α` is a Radon coupling of `α` and `α`. -/
theorem isRadonCoupling_diagRadonCoupling {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (α : RadonProbMeasure Z) :
    IsRadonCoupling (diagRadonCoupling α) α α where
  fst_eq A hA := by
    rw [Set.prod_univ, diagRadonCoupling_def, RadonProbMeasure.mapContinuous_apply _ α
      (continuous_fst.borel_measurable hA)]
    have hpre : ((fun x : Z ↦ (x, x)) ⁻¹' (Prod.fst ⁻¹' A)) = A := by ext x; simp
    rw [hpre]
  snd_eq A hA := by
    rw [Set.univ_prod, diagRadonCoupling_def, RadonProbMeasure.mapContinuous_apply _ α
      (continuous_snd.borel_measurable hA)]
    have hpre : ((fun x : Z ↦ (x, x)) ⁻¹' (Prod.snd ⁻¹' A)) = A := by ext x; simp
    rw [hpre]

/-- For a continuous function `f : Z → ℝ` integrable under both marginals of a Radon coupling `π`,
`π.integral (fun q ↦ f q.1 - f q.2) = α.integral f - β.integral f`. -/
lemma IsRadonCoupling.integral_sub_eq {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {π : RadonProbMeasure (Z × Z)} {α β : RadonProbMeasure Z} (hπ : IsRadonCoupling π α β)
    {f : Z → ℝ} (hf : Continuous f) (hα : α.Integrable f) (hβ : β.Integrable f) :
    π.integral (fun q ↦ f q.1 - f q.2) = α.integral f - β.integral f := by
  have h1 : π.Integrable (fun q ↦ f q.1) := by
    rw [← hπ.mapContinuous_fst] at hα
    exact (RadonProbMeasure.mapContinuous_integrable_iff_of_continuous continuous_fst π hf).mp hα
  have h2 : π.Integrable (fun q ↦ f q.2) := by
    rw [← hπ.mapContinuous_snd] at hβ
    exact (RadonProbMeasure.mapContinuous_integrable_iff_of_continuous continuous_snd π hf).mp hβ
  have hi1 : π.integral (fun q ↦ f q.1) = α.integral f := by
    rw [← hπ.mapContinuous_fst]
    exact (RadonProbMeasure.mapContinuous_integral_of_continuous continuous_fst π hf).symm
  have hi2 : π.integral (fun q ↦ f q.2) = β.integral f := by
    rw [← hπ.mapContinuous_snd]
    exact (RadonProbMeasure.mapContinuous_integral_of_continuous continuous_snd π hf).symm
  rw [← hi1, ← hi2]
  rw [RadonProbMeasure.integral_def, RadonProbMeasure.integral_def, RadonProbMeasure.integral_def]
  rw [RadonProbMeasure.integrable_def] at h1 h2
  let _ : MeasurableSpace (Z × Z) := borel (Z × Z)
  exact MeasureTheory.integral_sub h1 h2

end Couplings

end Papers.arxiv_2407_03030
