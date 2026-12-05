module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meshal Abuqrais, Davide Pigoli, "A
   Riemannian covariance for manifold-valued data", arXiv:2410.06164v1 (arXiv:2410.06164),
   https://arxiv.org/abs/2410.06164. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06164.Consistency
public import Papers.arxiv_2410_06164.Properties
public import Papers.arxiv_2410_06164.SampleMeans
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Measure.FrechetMean.Stability
import TauCeti.Topology.VectorBundle.Smul

/-!
# Strong Consistency at Sample Weighted Geodesic Averages (Section 4)

This module formalizes the weighted geodesic average extension at the end of Section 4 (lines
648–650, together with Section 3.3, lines 441–444) of Meshal Abuqrais and Davide Pigoli, *"A
Riemannian covariance for manifold-valued data"* (`arXiv:2410.06164v1`), under standard Lean
axioms:

* **Continuity (`IsGeodesicallyConvexOpen.continuousOn_geodesicWeightedPoint`)**: proves continuity
  of `geodesicWeightedPoint` on `C ×ˢ C` and joint continuity of
  `(t, p, q) ↦ geodesicPoint I M t p q`.
* **Fréchet total variance positivity (`frechetTotalVariance_pos_of_hasRiemannianDensity`)**:
  discharges strict positivity of `(⨅ p, frechetPower 2 (P.map X) p).toReal` under
  `HasRiemannianDensity` in positive manifold dimension `0 < Module.finrank ℝ E`.
* **Fixed-weight and plug-in variance-weight consistency**: proves almost-sure strong consistency
  for `sampleCrossCovMatrix`, `sampleRcov`, `sampleCrossCorrMatrix`, and `sampleRcorr` at both
  fixed weighted geodesic averages and plug-in empirical Fréchet total variance weighted averages.

## Source correspondence

From `Riemannian_covariance.tex` (`arXiv:2410.06164v1`):
weighted geodesic averages (§4, lines 648–650; §3.3, lines 441–444).

## Formalization notes

See `Papers/arxiv_2410_06164/README.md` (`## Formalization Notes`).
-/

public section

open Bundle Filter Finset Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

/-! ### 1. Weighted Geodesic Continuity and Total Fréchet Variance Positivity -/

section WeightedGeodesicContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem weight_div_mem_Icc {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂) :
    w₁ / (w₁ + w₂) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hw₁ hw_pos.le, (div_le_one hw_pos).mpr (by linarith)⟩

/-- For `w₁, w₂ ≥ 0` with `0 < w₁ + w₂` and a geodesically convex open set `C` on a complete
Riemannian manifold, `(p, q) ↦ geodesicWeightedPoint I M w₁ w₂ p q` is continuous on `C ×ˢ C`. -/
theorem IsGeodesicallyConvexOpen.continuousOn_geodesicWeightedPoint {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂) :
    ContinuousOn (fun z : M × M ↦ geodesicWeightedPoint I M w₁ w₂ z.1 z.2) (C ×ˢ C) := by
  simp_rw [geodesicWeightedPoint_def]
  exact hC.continuousOn_geodesicPoint (weight_div_mem_Icc hw₁ hw₂ hw_pos)

private theorem continuousAt_geodesicPoint_prod {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {p q : M} (hp : p ∈ C) (hq : q ∈ C) :
    ContinuousAt (fun z : ℝ × M × M ↦ geodesicPoint I M z.1 z.2.1 z.2.2) (t₀, p, q) := by
  simp_rw [geodesicPoint_def]
  have hq_eb : q ∈ Metric.eball p (injectivityRadiusAt I M p) := hC.mem_eball hp hq
  have hlog_cont : ContinuousAt
      (fun u : M × M ↦ (⟨u.1, riemannianBallLog I M u.1 u.2⟩ : TangentBundle I M)) (p, q) :=
    continuousAt_riemannianBallLog_prod hq_eb
  have hsmul_cont : Continuous
      (fun w : ℝ × TangentBundle I M ↦ TotalSpace.mk' E w.2.proj (w.1 • w.2.2)) :=
    continuous_fst.smul_totalSpace continuous_snd
  have hv_mem : t₀ • riemannianBallLog I M p q ∈ expDomain I M p := by
    have hv_inj : riemannianBallLog I M p q ∈ injectivityBall I M p := riemannianBallLog_mem hq_eb
    have ht_inj : t₀ • riemannianBallLog I M p q ∈ injectivityBall I M p := by
      have h0 : (0 : TangentSpace I p) ∈ injectivityBall I M p :=
        (isNormalDomain_injectivityBall p).zero_mem
      simpa using convex_injectivityBall p h0 hv_inj (sub_nonneg.mpr ht₀.2) ht₀.1 (by ring)
    exact (isNormalDomain_injectivityBall p).subset_expDomain ht_inj
  have hexp_cont : ContinuousAt
      (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.2)
      (TotalSpace.mk' E p (t₀ • riemannianBallLog I M p q)) :=
    (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hv_mem)).continuousAt
  have hlog_snd : ContinuousAt
      (fun z : ℝ × M × M ↦ (⟨z.2.1, riemannianBallLog I M z.2.1 z.2.2⟩ : TangentBundle I M))
      (t₀, p, q) :=
    ContinuousAt.comp_of_eq hlog_cont continuousAt_snd rfl
  have hcomp : ContinuousAt
      (fun z : ℝ × M × M ↦ TotalSpace.mk' E z.2.1 (z.1 • riemannianBallLog I M z.2.1 z.2.2))
      (t₀, p, q) :=
    ContinuousAt.comp_of_eq hsmul_cont.continuousAt (continuousAt_fst.prodMk hlog_snd) rfl
  exact ContinuousAt.comp_of_eq hexp_cont hcomp rfl

end WeightedGeodesicContinuity

section FrechetVariancePositivity

/-- On a compact smooth Riemannian manifold of positive model dimension `0 < Module.finrank ℝ E`,
every `P`-a.e. measurable `X` with `HasRiemannianDensity I M P X` has strictly positive quadratic
Fréchet total variance `0 < (⨅ p : M, frechetPower 2 (P.map X) p).toReal`. -/
theorem frechetTotalVariance_pos_of_hasRiemannianDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {X : α → M}
    (hdens : HasRiemannianDensity I M P X) (hX : AEMeasurable X P) :
    0 < (⨅ p : M, frechetPower 2 (P.map X) p).toReal := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  obtain ⟨x₀⟩ := (Measure.nonempty_of_neZero P).map X
  have hm : ∀ z : M, AEMeasurable (fun y ↦ edist z y) (P.map X) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  obtain ⟨μ, hμ⟩ := exists_isFrechetBarycenter one_le_two (P.map X) (frechetRadius_two_ne_top x₀)
  have hmin := ((isFrechetBarycenter_iff_forall_frechetPower_le
    (by norm_num) ENNReal.ofNat_ne_top hm).mp hμ).2
  have hEq : (⨅ p : M, frechetPower 2 (P.map X) p) = frechetPower 2 (P.map X) μ :=
    le_antisymm (iInf_le _ μ) (le_iInf hmin)
  rw [hEq, frechetPower_two_toReal_eq_integral_dist_sq]
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hint : Integrable (fun x : M ↦ dist μ x ^ 2) (P.map X) := by
    have hcont : Continuous (fun x : M ↦ dist μ x ^ 2) :=
      (continuous_const.dist continuous_id).pow 2
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  have hae_zero : ∀ᵐ x ∂P.map X, dist μ x ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hzero.symm
  have hae_mem : ∀ᵐ x ∂P.map X, x ∈ ({μ} : Set M) := by
    filter_upwards [hae_zero] with x hx
    rw [sq_eq_zero_iff, dist_eq_zero] at hx
    exact Set.mem_singleton_iff.mpr hx.symm
  have hcompl_zero : (P.map X) ({μ} : Set M)ᶜ = 0 := ae_iff.mp hae_mem
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  have hmap_zero : (P.map X) {μ} = 0 :=
    (hasRiemannianDensity_iff P X).mp hdens (riemannianVolume_singleton_eq_zero hdim μ)
  have hone : (1 : ℝ≥0∞) ≤ (P.map X) {μ} + (P.map X) ({μ} : Set M)ᶜ := by
    rw [← hprob.measure_univ]
    exact measure_univ_le_add_compl _
  rw [hmap_zero, hcompl_zero, add_zero] at hone
  exact absurd hone (by norm_num)

end FrechetVariancePositivity

/-! ### 2. Weighted Geodesic Averages Between Sample Fréchet Means -/

section WeightedSampleMeanConsistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Almost-sure convergence of `geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)` to
`geodesicWeightedPoint I M w₁ w₂ μ ν` for nonnegative weights `w₁, w₂` with `0 < w₁ + w₂`. -/
theorem ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C)
    {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw_pos : 0 < w₁ + w₂) {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν}) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))
      atTop (𝓝 (geodesicWeightedPoint I M w₁ w₂ μ ν)) := by
  obtain ⟨htendX, htendY⟩ := ae_tendsto_empiricalFrechetBarycenter_pair
    hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat
  exact (ae_eventually_mem_and_tendsto_comp_two hC.isOpen hμC hνC
    (hC.continuousOn_geodesicWeightedPoint hw₁ hw₂ hw_pos) htendX htendY).mono fun _ h ↦ h.2

/-- Strong consistency of `sampleCrossCovMatrix` in a local orthonormal frame `e` at the sample
weighted geodesic average `geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCovMatrix_sampleWeightedPoint {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {P : Measure α} [IsProbabilityMeasure P] {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    (hwV : geodesicWeightedPoint I M w₁ w₂ μ ν ∈ V) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))
        (e (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν)
        (e (geodesicWeightedPoint I M w₁ w₂ μ ν)))) :=
  (ae_tendsto_sampleCrossCovMatrix hV he hwV (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX
      hsuppY (ae_tendsto_shiftBaseSeq (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
        hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Normal-orthonormal-frame specialization of `sampleCrossCovMatrix` strong consistency at the
sample weighted geodesic average `geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis_sampleWeightedPoint {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    (b : OrthonormalBasis ι ℝ (TangentSpace I (geodesicWeightedPoint I M w₁ w₂ μ ν))) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))
        ((isNormalDomain_injectivityBall
          (geodesicWeightedPoint I M w₁ w₂ μ ν)).normalOrthonormalBasis b
          (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0)
        (geodesicWeightedPoint I M w₁ w₂ μ ν) b)) :=
  (ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis b (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY (ae_tendsto_shiftBaseSeq
        (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
          hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Coordinate-free strong consistency of `sampleRcov` at the sample weighted geodesic average
`geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleRcov_sampleWeightedPoint {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)))
      atTop (𝓝 (rcov I M P (X 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))) :=
  (ae_tendsto_sampleRcov (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
        hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Strong consistency of `sampleCrossCorrMatrix` in a local orthonormal frame `e` at the sample
weighted geodesic average `geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_sampleWeightedPoint {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {P : Measure α} [IsProbabilityMeasure P] {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    (hwV : geodesicWeightedPoint I M w₁ w₂ μ ν ∈ V) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hposX : 0 < rcov I M P (X 0) (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))
    (hposY : 0 < rcov I M P (Y 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))
        (e (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν)
        (e (geodesicWeightedPoint I M w₁ w₂ μ ν)))) :=
  (ae_tendsto_sampleCrossCorrMatrix hV he hwV (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX
      hsuppY hposX hposY (ae_tendsto_shiftBaseSeq
        (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
          hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Normal-orthonormal-frame specialization of `sampleCrossCorrMatrix` strong consistency at the
sample weighted geodesic average `geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis_sampleWeightedPoint {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    (b : OrthonormalBasis ι ℝ (TangentSpace I (geodesicWeightedPoint I M w₁ w₂ μ ν))) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hposX : 0 < rcov I M P (X 0) (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))
    (hposY : 0 < rcov I M P (Y 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))
        ((isNormalDomain_injectivityBall
          (geodesicWeightedPoint I M w₁ w₂ μ ν)).normalOrthonormalBasis b
          (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0)
        (geodesicWeightedPoint I M w₁ w₂ μ ν) b)) :=
  (ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis b (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY hposX hposY (ae_tendsto_shiftBaseSeq
        (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
          hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Coordinate-free strong consistency of `sampleRcorr` at the sample weighted geodesic average
`geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleRcorr_sampleWeightedPoint {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hposX : 0 < rcov I M P (X 0) (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))
    (hposY : 0 < rcov I M P (Y 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))) :=
  (ae_tendsto_sampleRcorr (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hposX hposY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
        hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Plug-in empirical Fréchet total variance weighting: when
`0 < (⨅ p, frechetPower 2 (P.map (X 0)) p).toReal + (⨅ p, frechetPower 2 (P.map (Y 0)) p).toReal`,
the data-driven weighted geodesic average converges a.s. to the population weighted point. -/
theorem ae_tendsto_geodesicWeightedPoint_empiricalFrechetVariance {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C)
    {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hw_pos : 0 < (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal +
      (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ geodesicWeightedPoint I M
        (frechetPower 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a)).toReal
        (frechetPower 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)).toReal
        (μHat n a) (νHat n a))
      atTop (𝓝 (geodesicWeightedPoint I M
        (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
        (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν)) := by
  obtain ⟨htendX, htendY⟩ := ae_tendsto_empiricalFrechetBarycenter_pair
    hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat
  have hvarX := ae_tendsto_empiricalFrechetPower_two
    (hindep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
    (fun k ↦ (hident k).comp measurable_fst) hmeasX hμHat
  have hvarY := ae_tendsto_empiricalFrechetPower_two
    (hindep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
    (fun k ↦ (hident k).comp measurable_snd) hmeasY hνHat
  have hcont := continuousAt_geodesicPoint_prod hC
    (weight_div_mem_Icc ENNReal.toReal_nonneg ENNReal.toReal_nonneg hw_pos) hμC hνC
  simp_rw [geodesicWeightedPoint_def]
  filter_upwards [htendX, htendY, hvarX, hvarY] with a haX haY haVX haVY
  exact hcont.tendsto.comp
    ((haVX.div (haVX.add haVY) hw_pos.ne').prodMk_nhds (haX.prodMk_nhds haY))

end WeightedSampleMeanConsistency

section WeightedSampleMeanVolumeDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Strong consistency of `sampleCrossCorrMatrix` at the sample weighted geodesic average under
`HasRiemannianDensity` in positive manifold dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_sampleWeightedPoint_of_hasRiemannianDensity {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂)
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    (hwV : geodesicWeightedPoint I M w₁ w₂ μ ν ∈ V) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))
        (e (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν)
        (e (geodesicWeightedPoint I M w₁ w₂ μ ν)))) :=
  (ae_tendsto_sampleCrossCorrMatrix_of_hasRiemannianDensity hdim hV he hwV
      (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hdensX hdensY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
        hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Coordinate-free strong consistency of `sampleRcorr` at the sample weighted geodesic average
under `HasRiemannianDensity` in positive manifold dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleRcorr_sampleWeightedPoint_of_hasRiemannianDensity {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E)
    {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw_pos : 0 < w₁ + w₂) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν) r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M w₁ w₂ (μHat n a) (νHat n a)))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) (geodesicWeightedPoint I M w₁ w₂ μ ν))) :=
  (ae_tendsto_sampleRcorr_of_hasRiemannianDensity hdim (fun _ _ hne ↦ hindep.indepFun hne) hident
      hsuppX hsuppY hdensX hdensY (ae_tendsto_shiftBaseSeq
        (ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans
          hC hμC hνC hw₁ hw₂ hw_pos hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- End-to-end strong consistency of `sampleRcov` at the plug-in empirical Fréchet-total-variance
weighted geodesic average (§4, lines 648–650) under `HasRiemannianDensity` in positive manifold
dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleRcov_frechetVarianceWeightedPoint_of_hasRiemannianDensity {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E)
    {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0)
      (geodesicWeightedPoint I M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
        (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0)
      (geodesicWeightedPoint I M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
        (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν) r)
    (hdensX : HasRiemannianDensity I M P (X 0))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M
          (frechetPower 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a)).toReal
          (frechetPower 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)).toReal
          (μHat n a) (νHat n a)))
      atTop (𝓝 (rcov I M P (X 0) (Y 0)
        (geodesicWeightedPoint I M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
          (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν))) := by
  have hw_pos : 0 < (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal +
      (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal :=
    add_pos_of_pos_of_nonneg
      (frechetTotalVariance_pos_of_hasRiemannianDensity hdim hdensX (hmeasX 0).aemeasurable)
      ENNReal.toReal_nonneg
  exact (ae_tendsto_sampleRcov (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY
      (ae_tendsto_shiftBaseSeq (ae_tendsto_geodesicWeightedPoint_empiricalFrechetVariance
        hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hw_pos hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- End-to-end strong consistency of `sampleRcorr` at the Fréchet-total-variance weighted geodesic
average under `HasRiemannianDensity` in positive manifold dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleRcorr_frechetVarianceWeightedPoint_of_hasRiemannianDensity {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E)
    {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0)
      (geodesicWeightedPoint I M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
        (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0)
      (geodesicWeightedPoint I M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
        (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν) r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicWeightedPoint I M
          (frechetPower 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a)).toReal
          (frechetPower 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)).toReal
          (μHat n a) (νHat n a)))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0)
        (geodesicWeightedPoint I M (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal
          (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal μ ν))) := by
  have hw_pos : 0 < (⨅ p : M, frechetPower 2 (P.map (X 0)) p).toReal +
      (⨅ p : M, frechetPower 2 (P.map (Y 0)) p).toReal :=
    add_pos_of_pos_of_nonneg
      (frechetTotalVariance_pos_of_hasRiemannianDensity hdim hdensX (hmeasX 0).aemeasurable)
      ENNReal.toReal_nonneg
  exact (ae_tendsto_sampleRcorr_of_hasRiemannianDensity hdim (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY hdensX hdensY (ae_tendsto_shiftBaseSeq
        (ae_tendsto_geodesicWeightedPoint_empiricalFrechetVariance
          hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hw_pos hμHat hνHat))).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

end WeightedSampleMeanVolumeDensity

end Papers.arxiv_2410_06164

end
