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

/-!
# Strong Consistency at Sample Geodesic Midpoints (Proposition 4.6)

This module formalizes Proposition 4.6 (lines 618–645, together with Section 3.3, lines 434–445)
of Meshal Abuqrais and Davide Pigoli, *"A Riemannian covariance for manifold-valued data"*
(`arXiv:2410.06164v1`), under standard Lean axioms:

* For unique quadratic Fréchet barycenters `μ, ν ∈ C` in a geodesically convex open set `C`,
  marginal empirical barycenters `μHat n, νHat n` eventually lie in `C` a.s., and any
  minimizing geodesic midpoints between them converge a.s. to `geodesicMidpoint I M μ ν`.
* Sample cross-covariance, coordinate-free `sampleRcov`, cross-correlation, and `sampleRcorr` at
  sample size `n + 1` and the sample geodesic midpoint `geodesicMidpoint I M (μHat n a) (νHat n a)`
  are strongly consistent (both under explicit positivity and under `HasRiemannianDensity`).

## Source correspondence

From `Riemannian_covariance.tex` (`arXiv:2410.06164v1`):
Proposition 4.6 (lines 618–645) and Section 3.3 (lines 434–445).

## Formalization notes

See `Papers/arxiv_2410_06164/README.md` (`## Formalization Notes`).
-/

public section

open Bundle Filter Finset Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

/-! ### Proposition 4.6: Distinct Unique Fréchet Means and Sample Geodesic Midpoint -/

section SampleMidpointConsistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Proposition 4.6 (Sample geodesic midpoint convergence, lines 618–643)**: marginal empirical
Fréchet barycenters `μHat n, νHat n` eventually lie in `C` a.s. and their geodesic midpoint
converges a.s. to `geodesicMidpoint I M μ ν`. -/
theorem ae_eventually_mem_and_tendsto_geodesicMidpoint_sampleFrechetMeans {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν}) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, (∀ᶠ n in atTop, μHat n a ∈ C ∧ νHat n a ∈ C) ∧
      Tendsto (fun n ↦ geodesicMidpoint I M (μHat n a) (νHat n a))
        atTop (𝓝 (geodesicMidpoint I M μ ν)) := by
  obtain ⟨htendX, htendY⟩ := ae_tendsto_empiricalFrechetBarycenter_pair
    hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat
  exact ae_eventually_mem_and_tendsto_comp_two hC.isOpen hμC hνC
    hC.continuousOn_geodesicMidpoint htendX htendY

/-- Once `μHat n a, νHat n a ∈ C`, any minimizing geodesic segment `γSeq n a` joining them satisfies
`γSeq n a (1 / 2) = geodesicMidpoint I M (μHat n a) (νHat n a)`, converging a.s. -/
theorem ae_eventually_eq_geodesicMidpoint_of_isGeodesicSegment {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C)
    {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν}) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a))
    {γSeq : ℕ → α → ℝ → M} (hγ : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      μHat n a ∈ C → νHat n a ∈ C → IsGeodesicSegment (γSeq n a) (μHat n a) (νHat n a)) :
    ∀ᵐ a ∂P, (∀ᶠ n in atTop, γSeq n a (1 / 2) = geodesicMidpoint I M (μHat n a) (νHat n a)) ∧
      Tendsto (fun n ↦ γSeq n a (1 / 2)) atTop (𝓝 (geodesicMidpoint I M μ ν)) := by
  have hmid := ae_eventually_mem_and_tendsto_geodesicMidpoint_sampleFrechetMeans
    hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat
  filter_upwards [hmid, hγ] with a ⟨hmem_a, htend_a⟩ hγ_a
  have heq : ∀ᶠ n in atTop, γSeq n a (1 / 2) = geodesicMidpoint I M (μHat n a) (νHat n a) := by
    filter_upwards [hmem_a, hγ_a] with n ⟨hμn, hνn⟩ hseg
    rw [geodesicMidpoint_def, ← geodesicPoint_def]
    exact hC.apply_eq_geodesicPoint hμn hνn (hseg hμn hνn) ⟨by norm_num, by norm_num⟩
  exact ⟨heq, htend_a.congr' (heq.mono fun _ h ↦ h.symm)⟩

private theorem ae_tendsto_shift_midpoint {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C)
    {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C) {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν}) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun N ↦ shiftBaseSeq (geodesicMidpoint I M μ ν)
        (fun n a ↦ geodesicMidpoint I M (μHat n a) (νHat n a)) N a)
      atTop (𝓝 (geodesicMidpoint I M μ ν)) :=
  ae_tendsto_shiftBaseSeq
    ((ae_eventually_mem_and_tendsto_geodesicMidpoint_sampleFrechetMeans
      hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hμHat hνHat).mono fun _ h ↦ h.2)

/-- Strong consistency of `sampleCrossCovMatrix` in a local orthonormal frame `e` at the sample
geodesic midpoint `geodesicMidpoint I M (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCovMatrix_sampleMidpoint {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {P : Measure α} [IsProbabilityMeasure P] {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) (hmV : geodesicMidpoint I M μ ν ∈ V) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a))
        (e (geodesicMidpoint I M (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν)
        (e (geodesicMidpoint I M μ ν)))) :=
  (ae_tendsto_sampleCrossCovMatrix hV he hmV (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX
      hsuppY (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hμHat
        hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Normal-orthonormal-frame specialization of `sampleCrossCovMatrix` strong consistency at the
sample geodesic midpoint `geodesicMidpoint I M (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis_sampleMidpoint {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C)
    (b : OrthonormalBasis ι ℝ (TangentSpace I (geodesicMidpoint I M μ ν))) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a))
        ((isNormalDomain_injectivityBall (geodesicMidpoint I M μ ν)).normalOrthonormalBasis b
          (geodesicMidpoint I M (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν) b)) :=
  (ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis b (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY
        huniqX huniqY hμHat hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Coordinate-free strong consistency of `sampleRcov` at the sample geodesic midpoint
`geodesicMidpoint I M (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleRcov_sampleMidpoint {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a)))
      atTop (𝓝 (rcov I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν))) :=
  (ae_tendsto_sampleRcov (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY
      (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hμHat
        hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Strong consistency of `sampleCrossCorrMatrix` in a local orthonormal frame `e` at the sample
geodesic midpoint `geodesicMidpoint I M (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_sampleMidpoint {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {P : Measure α} [IsProbabilityMeasure P] {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) (hmV : geodesicMidpoint I M μ ν ∈ V) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    (hposX : 0 < rcov I M P (X 0) (X 0) (geodesicMidpoint I M μ ν))
    (hposY : 0 < rcov I M P (Y 0) (Y 0) (geodesicMidpoint I M μ ν)) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a))
        (e (geodesicMidpoint I M (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν)
        (e (geodesicMidpoint I M μ ν)))) :=
  (ae_tendsto_sampleCrossCorrMatrix hV he hmV (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX
      hsuppY hposX hposY (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY huniqX
        huniqY hμHat hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Normal-orthonormal-frame specialization of `sampleCrossCorrMatrix` strong consistency at the
sample geodesic midpoint `geodesicMidpoint I M (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis_sampleMidpoint {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C)
    (b : OrthonormalBasis ι ℝ (TangentSpace I (geodesicMidpoint I M μ ν))) {r : ℝ}
    {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    (hposX : 0 < rcov I M P (X 0) (X 0) (geodesicMidpoint I M μ ν))
    (hposY : 0 < rcov I M P (Y 0) (Y 0) (geodesicMidpoint I M μ ν)) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a))
        ((isNormalDomain_injectivityBall (geodesicMidpoint I M μ ν)).normalOrthonormalBasis b
          (geodesicMidpoint I M (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν) b)) :=
  (ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis b (fun _ _ hne ↦ hindep.indepFun hne)
      hident hsuppX hsuppY hposX hposY (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX
        hmeasY huniqX huniqY hμHat hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- Coordinate-free strong consistency of `sampleRcorr` at the sample geodesic midpoint
`geodesicMidpoint I M (μHat n a) (νHat n a)`. -/
theorem ae_tendsto_sampleRcorr_sampleMidpoint {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    (hposX : 0 < rcov I M P (X 0) (X 0) (geodesicMidpoint I M μ ν))
    (hposY : 0 < rcov I M P (Y 0) (Y 0) (geodesicMidpoint I M μ ν)) {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a)))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν))) :=
  (ae_tendsto_sampleRcorr (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hposX hposY
      (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hμHat
        hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

end SampleMidpointConsistency

section SampleMidpointVolumeDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Proposition 4.6 (Matrix cross-correlation consistency at sample geodesic midpoint under
`HasRiemannianDensity`, lines 618–628)**: strong consistency of `sampleCrossCorrMatrix` at the
sample geodesic midpoint in positive manifold dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_sampleMidpoint_of_hasRiemannianDensity {α ι : Type*}
    [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M}
    (hμC : μ ∈ C) (hνC : ν ∈ C) {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)}
    {V : Set M} (hV : IsOpen V) (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    (hmV : geodesicMidpoint I M μ ν ∈ V) {r : ℝ} {X Y : ℕ → α → M}
    (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a))
        (e (geodesicMidpoint I M (μHat n a) (νHat n a))))
      atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν)
        (e (geodesicMidpoint I M μ ν)))) :=
  (ae_tendsto_sampleCrossCorrMatrix_of_hasRiemannianDensity hdim hV he hmV
      (fun _ _ hne ↦ hindep.indepFun hne) hident hsuppX hsuppY hdensX hdensY
      (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY huniqX huniqY hμHat
        hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

/-- **Proposition 4.6 (Coordinate-free `sampleRcorr` consistency at sample geodesic midpoint under
`HasRiemannianDensity`, lines 618–628)**: coordinate-free strong consistency of `sampleRcorr` at
the sample geodesic midpoint in positive manifold dimension `0 < Module.finrank ℝ E`. -/
theorem ae_tendsto_sampleRcorr_sampleMidpoint_of_hasRiemannianDensity {α : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] (hdim : 0 < Module.finrank ℝ E)
    {C : Set M} (hC : IsGeodesicallyConvexOpen I M C) {μ ν : M} (hμC : μ ∈ C) (hνC : ν ∈ C)
    {r : ℝ} {X Y : ℕ → α → M} (hindep : iIndepFun (fun k a ↦ (X k a, Y k a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hmeasX : ∀ k, Measurable (X k)) (hmeasY : ∀ k, Measurable (Y k))
    (huniqX : frechetBarycenters 2 (P.map (X 0)) = {μ})
    (huniqY : frechetBarycenters 2 (P.map (Y 0)) = {ν})
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) (geodesicMidpoint I M μ ν) r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) (geodesicMidpoint I M μ ν) r)
    (hdensX : HasRiemannianDensity I M P (X 0)) (hdensY : HasRiemannianDensity I M P (Y 0))
    {μHat νHat : ℕ → α → M}
    (hμHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ X k a) n : Measure M) (μHat n a))
    (hνHat : ∀ᵐ a ∂P, ∀ᶠ n in atTop,
      IsFrechetBarycenter 2 (empiricalMeasure (fun k ↦ Y k a) n : Measure M) (νHat n a)) :
    ∀ᵐ a ∂P, Tendsto (fun n ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) (n + 1)
        (geodesicMidpoint I M (μHat n a) (νHat n a)))
      atTop (𝓝 (rcorr I M P (X 0) (Y 0) (geodesicMidpoint I M μ ν))) :=
  (ae_tendsto_sampleRcorr_of_hasRiemannianDensity hdim (fun _ _ hne ↦ hindep.indepFun hne) hident
      hsuppX hsuppY hdensX hdensY (ae_tendsto_shift_midpoint hC hμC hνC hindep hident hmeasX hmeasY
        huniqX huniqY hμHat hνHat)).mono
    fun _ ha ↦ ha.comp (tendsto_add_atTop_nat 1)

end SampleMidpointVolumeDensity

end Papers.arxiv_2410_06164

end
