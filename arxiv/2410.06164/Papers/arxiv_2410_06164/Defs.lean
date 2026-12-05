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

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.BallLogarithm
public import PaperLib.Geometry.Riemannian.VariableBaseLog
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Betweenness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.MeasureTheory.Measure.FrechetMean.Empirical
public import TauCeti.MeasureTheory.Measure.FrechetMean.Stability
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Definitions of Riemannian Covariance, Correlation, and Paired-Sample Estimators

This module formalizes the core definitions of Sections 3 and 4 of Meshal Abuqrais and Davide
Pigoli, *"A Riemannian covariance for manifold-valued data"* (`arXiv:2410.06164v1`):

* **Standing distributional condition (`HasRiemannianDensity`)**: the law `P.map X` is absolutely
  continuous with respect to `TauCeti.riemannianVolume I M` (§2.2, lines 255–257; §3, line 310).
* **Domain of comparison (`comparisonDomain`, `selfComparisonDomain`)**: Definition 3.1
  (lines 323–330), the locus of base points `p : M` whose open geodesic injectivity ball
  `Metric.eball p (injectivityRadiusAt I M p)` contains the topological supports
  `(P.map X).support` and `(P.map Y).support`, together with the concentric sub-ball predicate
  `IsCompactlySupportedInBall` used in §4 (lines 466, 479, 604, 621) and their equivalence on
  compact Riemannian manifolds (`exists_isCompactlySupportedInBall_iff_mem_selfComparisonDomain`).
* **Pennec cross-covariance (`pennecCrossCovMatrix`) and Riemannian covariance
  (`riemannianCrossCovMatrix`, `rcov`)**: Equation (2) (lines 316–318) and Definition 3.2
  (lines 334–344). Following lines 354–356, the cross-covariance matrix is represented in an
  orthonormal basis `b : OrthonormalBasis ι ℝ (TangentSpace I p)`, while its trace `rcov` is proved
  independent of the choice of orthonormal basis (`trace_riemannianCrossCovMatrix_eq_rcov`).
* **Riemannian correlation (`riemannianCrossCorrMatrix`, `rcorr`)**: Definition 3.4
  (lines 386–396).
* **Paired-sample empirical estimators and pooled empirical measure (`pooledEmpiricalMeasure`,
  `sampleCrossCovMatrix`, `sampleRcov`, `sampleCrossCorrMatrix`, `sampleRcorr`)**: Section 3.3
  (lines 413–445) and Section 4 (lines 600–650).
* **Geodesically convex open sets and geodesic midpoints / weighted averages
  (`IsGeodesicallyConvexOpen`, `geodesicPoint`, `geodesicMidpoint`, `geodesicWeightedPoint`)**:
  Section 3.3 (lines 441–445) and Proposition 4.6 (lines 618–650), built on
  `Metric.IsGeodesicallyConvex` with uniqueness of minimizing geodesic segments proved via
  `TauCeti.Manifold.IsNormalDomain.eqOn_riemannianExp_smul_of_isGeodesicSegment`.
-/

public section

open Bundle Filter Finset Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

/-! ### 1. Standing Volume-Density Condition and Domain of Comparison -/

section VolumeDensity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- Standing distributional assumption of §2.2 (lines 255–257) and §3 (line 310): the law
`P.map X` of an `M`-valued random variable `X` is absolutely continuous with respect to the
Riemannian volume measure `TauCeti.riemannianVolume I M`. -/
def HasRiemannianDensity {α : Type*} [MeasurableSpace α] (P : Measure α) (X : α → M) : Prop :=
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  (P.map X).AbsolutelyContinuous (riemannianVolume I M)

@[simp]
theorem hasRiemannianDensity_iff {α : Type*} [MeasurableSpace α] (P : Measure α) (X : α → M)
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    HasRiemannianDensity I M P X ↔ (P.map X).AbsolutelyContinuous (riemannianVolume I M) := by
  unfold HasRiemannianDensity
  rfl

end VolumeDensity

section ComparisonDomain

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **Compact support inside a sub-injectivity geodesic ball** (§4, lines 466, 479, 604, 621):
`IsCompactlySupportedInBall I M P X p r` states that `0 < r`,
`ENNReal.ofReal r < injectivityRadiusAt I M p`, and `X a ∈ Metric.ball p r` `P`-almost surely. -/
def IsCompactlySupportedInBall {α : Type*} [MeasurableSpace α] (P : Measure α) (X : α → M)
    (p : M) (r : ℝ) : Prop :=
  0 < r ∧ ENNReal.ofReal r < injectivityRadiusAt I M p ∧ ∀ᵐ a ∂P, X a ∈ Metric.ball p r

@[simp]
theorem isCompactlySupportedInBall_iff {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X : α → M} {p : M} {r : ℝ} :
    IsCompactlySupportedInBall I M P X p r ↔
      0 < r ∧ ENNReal.ofReal r < injectivityRadiusAt I M p ∧ ∀ᵐ a ∂P, X a ∈ Metric.ball p r := by
  unfold IsCompactlySupportedInBall
  rfl

section MeasurableComparisonDomain

variable [MeasurableSpace M]

variable (I M) in
/-- **Definition 3.1 (Domain of comparison, lines 323–328)**: for two `M`-valued random variables
`X, Y : α → M` on `(α, P)`, `comparisonDomain I M P X Y` is the set $\mathcal{D}(X, Y)$ of points
`p : M` whose open geodesic injectivity ball $\mathcal{B}_p = B(p, \mathrm{inj}(p))$ contains the
topological supports `(P.map X).support` and `(P.map Y).support` of the laws of `X` and `Y`. -/
def comparisonDomain {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) : Set M :=
  {p : M |
    (P.map X).support ⊆ Metric.eball p (injectivityRadiusAt I M p) ∧
    (P.map Y).support ⊆ Metric.eball p (injectivityRadiusAt I M p)}

@[simp]
theorem mem_comparisonDomain_iff {α : Type*} [MeasurableSpace α] {P : Measure α} {X Y : α → M}
    {p : M} :
    p ∈ comparisonDomain I M P X Y ↔
      (P.map X).support ⊆ Metric.eball p (injectivityRadiusAt I M p) ∧
      (P.map Y).support ⊆ Metric.eball p (injectivityRadiusAt I M p) := by
  unfold comparisonDomain
  rfl

theorem comparisonDomain_comm {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) :
    comparisonDomain I M P X Y = comparisonDomain I M P Y X := by
  ext p
  simp only [mem_comparisonDomain_iff, and_comm]

variable (I M) in
/-- **Definition 3.1 (Self-comparison domain $\mathcal{D}(X)$, line 329)**:
`selfComparisonDomain I M P X` is $\mathcal{D}(X, X)$, the set of points `p : M` whose open
injectivity ball $\mathcal{B}_p$ contains `(P.map X).support`. -/
def selfComparisonDomain {α : Type*} [MeasurableSpace α] (P : Measure α) (X : α → M) : Set M :=
  comparisonDomain I M P X X

theorem selfComparisonDomain_def {α : Type*} [MeasurableSpace α] (P : Measure α) (X : α → M) :
    selfComparisonDomain I M P X = comparisonDomain I M P X X := by
  unfold selfComparisonDomain
  rfl

@[simp]
theorem mem_selfComparisonDomain_iff {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → M}
    {p : M} :
    p ∈ selfComparisonDomain I M P X ↔
      (P.map X).support ⊆ Metric.eball p (injectivityRadiusAt I M p) := by
  simp [selfComparisonDomain_def]

theorem selfComparisonDomain_eq_of_ae_eq {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X Y : α → M} (hXY : X =ᵐ[P] Y) :
    comparisonDomain I M P X Y = selfComparisonDomain I M P X := by
  ext p
  simp only [mem_comparisonDomain_iff, mem_selfComparisonDomain_iff, Measure.map_congr hXY,
    and_self]

theorem mem_selfComparisonDomain_left {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X Y : α → M} {p : M} (hp : p ∈ comparisonDomain I M P X Y) :
    p ∈ selfComparisonDomain I M P X :=
  mem_selfComparisonDomain_iff.mpr (mem_comparisonDomain_iff.mp hp).1

theorem mem_selfComparisonDomain_right {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X Y : α → M} {p : M} (hp : p ∈ comparisonDomain I M P X Y) :
    p ∈ selfComparisonDomain I M P Y :=
  mem_selfComparisonDomain_iff.mpr (mem_comparisonDomain_iff.mp hp).2

/-- On a second-countable space with measurable open sets, membership in
`selfComparisonDomain I M P X` implies that `X a ∈ Metric.eball p (injectivityRadiusAt I M p)`
`P`-almost surely. -/
theorem ae_mem_eball_of_mem_selfComparisonDomain [OpensMeasurableSpace M]
    [SecondCountableTopology M] {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → M}
    {p : M} (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P) :
    ∀ᵐ a ∂P, X a ∈ Metric.eball p (injectivityRadiusAt I M p) := by
  have hsupp : ∀ᵐ x ∂P.map X, x ∈ (P.map X).support := Measure.support_mem_ae
  have heb : ∀ᵐ x ∂P.map X, x ∈ Metric.eball p (injectivityRadiusAt I M p) :=
    hsupp.mono fun _ hx ↦ (mem_selfComparisonDomain_iff.mp hp) hx
  exact (ae_map_iff hX Metric.isOpen_eball.measurableSet).mp heb

/-- If `X` is `P`-a.e. measurable and supported `P`-a.e. in a sub-injectivity ball
`Metric.ball p r`, then `p` belongs to `selfComparisonDomain I M P X`. -/
theorem IsCompactlySupportedInBall.mem_selfComparisonDomain [OpensMeasurableSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → M} {p : M} {r : ℝ}
    (h : IsCompactlySupportedInBall I M P X p r) (hX : AEMeasurable X P) :
    p ∈ selfComparisonDomain I M P X := by
  rcases isCompactlySupportedInBall_iff.mp h with ⟨_, hlt, hae⟩
  have hae_closed : ∀ᵐ a ∂P, X a ∈ Metric.closedBall p r :=
    hae.mono fun _ ha ↦ Metric.ball_subset_closedBall ha
  have hmap_closed : Metric.closedBall p r ∈ ae (P.map X) :=
    (ae_map_iff hX Metric.isClosed_closedBall.measurableSet).mpr hae_closed
  have hsupp : (P.map X).support ⊆ Metric.closedBall p r :=
    Measure.support_subset_of_isClosed Metric.isClosed_closedBall hmap_closed
  refine mem_selfComparisonDomain_iff.mpr (hsupp.trans fun x hx ↦ ?_)
  rw [Metric.mem_closedBall, dist_comm] at hx
  rw [Metric.mem_eball', edist_dist]
  exact (ENNReal.ofReal_le_ofReal hx).trans_lt hlt

/-- If both `X` and `Y` are `P`-a.e. measurable and satisfy `IsCompactlySupportedInBall` at `p`,
then `p ∈ comparisonDomain I M P X Y`. -/
theorem mem_comparisonDomain_of_isCompactlySupportedInBall [OpensMeasurableSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} {X Y : α → M} {p : M} {rX rY : ℝ}
    (hX : IsCompactlySupportedInBall I M P X p rX) (hX_meas : AEMeasurable X P)
    (hY : IsCompactlySupportedInBall I M P Y p rY) (hY_meas : AEMeasurable Y P) :
    p ∈ comparisonDomain I M P X Y :=
  mem_comparisonDomain_iff.mpr
    ⟨mem_selfComparisonDomain_iff.mp (hX.mem_selfComparisonDomain hX_meas),
      mem_selfComparisonDomain_iff.mp (hY.mem_selfComparisonDomain hY_meas)⟩

omit [MeasurableSpace M] in
private theorem exists_pos_radius_gt_of_lt [I.Boundaryless] [IsRiemannianManifold I M]
    {p : M} {R : ℝ} (hR : 0 ≤ R) (hlt : ENNReal.ofReal R < injectivityRadiusAt I M p) :
    ∃ r : ℝ, 0 < r ∧ R < r ∧ ENNReal.ofReal r < injectivityRadiusAt I M p := by
  by_cases htop : injectivityRadiusAt I M p = ⊤
  · refine ⟨R + 1, by linarith, lt_add_one R, ?_⟩
    rw [htop]
    exact ENNReal.ofReal_lt_top
  · have hpos : 0 < injectivityRadiusAt I M p := zero_lt_injectivityRadiusAt (I := I) (M := M) p
    have hIpos : 0 < (injectivityRadiusAt I M p).toReal := ENNReal.toReal_pos hpos.ne' htop
    have hRI : R < (injectivityRadiusAt I M p).toReal := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hlt
      rwa [ENNReal.toReal_ofReal hR] at h1
    set r : ℝ := (R + (injectivityRadiusAt I M p).toReal) / 2
    refine ⟨r, by dsimp [r]; linarith, by dsimp [r]; linarith, ?_⟩
    calc ENNReal.ofReal r
        < ENNReal.ofReal (injectivityRadiusAt I M p).toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hIpos).mpr (by dsimp [r]; linarith)
      _ = injectivityRadiusAt I M p := ENNReal.ofReal_toReal htop

/-- **Equivalence of `selfComparisonDomain` and `IsCompactlySupportedInBall` on compact Riemannian
manifolds** (unifying Definition 3.1 and §4's concentric compact-ball support condition): on a
compact boundaryless Riemannian manifold, `p ∈ selfComparisonDomain I M P X` if and only if `X` is
`P`-a.e. supported in `Metric.ball p r` for some `0 < r` with
`ENNReal.ofReal r < injectivityRadiusAt I M p`. -/
theorem exists_isCompactlySupportedInBall_iff_mem_selfComparisonDomain
    [OpensMeasurableSpace M] [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} {X : α → M} {p : M}
    (hX : AEMeasurable X P) :
    (∃ r : ℝ, IsCompactlySupportedInBall I M P X p r) ↔ p ∈ selfComparisonDomain I M P X := by
  refine ⟨fun ⟨r, hr⟩ ↦ hr.mem_selfComparisonDomain hX, fun hp ↦ ?_⟩
  have hsupp : (P.map X).support ⊆ Metric.eball p (injectivityRadiusAt I M p) :=
    mem_selfComparisonDomain_iff.mp hp
  set K : Set M := (P.map X).support
  have hK : IsCompact K := Measure.isClosed_support.isCompact
  have hae_K : ∀ᵐ x ∂P.map X, x ∈ K := Measure.support_mem_ae
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · have h0lt : ENNReal.ofReal 0 < injectivityRadiusAt I M p := by
      simpa using zero_lt_injectivityRadiusAt (I := I) (M := M) p
    obtain ⟨r, hr_pos, -, hr_lt⟩ := exists_pos_radius_gt_of_lt le_rfl h0lt
    refine ⟨r, isCompactlySupportedInBall_iff.mpr ⟨hr_pos, hr_lt, ?_⟩⟩
    have hae_ball : ∀ᵐ x ∂P.map X, x ∈ Metric.ball p r := by
      filter_upwards [hae_K] with x hx
      rw [hK_emp] at hx
      exact hx.elim
    exact (ae_map_iff hX Metric.isOpen_ball.measurableSet).mp hae_ball
  · obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
      hK.exists_isMaxOn hK_ne (continuous_const.dist continuous_id).continuousOn
    have hx₀_eb : x₀ ∈ Metric.eball p (injectivityRadiusAt I M p) := hsupp hx₀K
    rw [Metric.mem_eball', edist_dist] at hx₀_eb
    obtain ⟨r, hr_pos, hRr, hr_lt⟩ := exists_pos_radius_gt_of_lt dist_nonneg hx₀_eb
    refine ⟨r, isCompactlySupportedInBall_iff.mpr ⟨hr_pos, hr_lt, ?_⟩⟩
    have hK_sub : K ⊆ Metric.ball p r := fun x hx ↦ by
      rw [Metric.mem_ball, dist_comm]
      exact (hx₀_max hx).trans_lt hRr
    have hae_ball : ∀ᵐ x ∂P.map X, x ∈ Metric.ball p r := hae_K.mono fun x hx ↦ hK_sub hx
    exact (ae_map_iff hX Metric.isOpen_ball.measurableSet).mp hae_ball

end MeasurableComparisonDomain

end ComparisonDomain

/-! ### 2. Population Riemannian Cross-Covariance, Covariance, and Correlation -/

section PopulationMeasures

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **Equation (2) (Pennec uncentered cross-covariance matrix, lines 316–318)**:
in an orthonormal basis `b` of `T_p M`, the $(i, j)$-entry of
$E[(\log_p X)(\log_p Y)^T]$ is $E[\langle b_i, \log_p X \rangle \langle b_j, \log_p Y \rangle]$. -/
def pennecCrossCovMatrix {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ a, b.repr (riemannianBallLog I M p (X a)) i *
      b.repr (riemannianBallLog I M p (Y a)) j ∂P

@[simp]
theorem pennecCrossCovMatrix_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (i j : ι) :
    pennecCrossCovMatrix I M P X Y p b i j =
      ∫ a, b.repr (riemannianBallLog I M p (X a)) i *
        b.repr (riemannianBallLog I M p (Y a)) j ∂P := by
  unfold pennecCrossCovMatrix
  rfl

@[simp]
theorem pennecCrossCovMatrix_transpose {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    (pennecCrossCovMatrix I M P X Y p b).transpose = pennecCrossCovMatrix I M P Y X p b := by
  ext i j
  simp [mul_comm]

variable (I M) in
/-- **Definition 3.2 (Riemannian cross-covariance matrix $\Sigma_p(X, Y)$, lines 334–339)**:
in an orthonormal basis `b` of `T_p M`,
$$\Sigma_p(X, Y) = E\bigl[(\log_p X)(\log_p Y)^T\bigr] - E[\log_p X]\,E[\log_p Y]^T.$$ -/
def riemannianCrossCovMatrix {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (∫ a, b.repr (riemannianBallLog I M p (X a)) i *
        b.repr (riemannianBallLog I M p (Y a)) j ∂P) -
      (∫ a, b.repr (riemannianBallLog I M p (X a)) i ∂P) *
        (∫ a, b.repr (riemannianBallLog I M p (Y a)) j ∂P)

@[simp]
theorem riemannianCrossCovMatrix_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (i j : ι) :
    riemannianCrossCovMatrix I M P X Y p b i j =
      (∫ a, b.repr (riemannianBallLog I M p (X a)) i *
          b.repr (riemannianBallLog I M p (Y a)) j ∂P) -
        (∫ a, b.repr (riemannianBallLog I M p (X a)) i ∂P) *
          (∫ a, b.repr (riemannianBallLog I M p (Y a)) j ∂P) := by
  unfold riemannianCrossCovMatrix
  rfl

@[simp]
theorem riemannianCrossCovMatrix_transpose {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    (riemannianCrossCovMatrix I M P X Y p b).transpose =
      riemannianCrossCovMatrix I M P Y X p b := by
  ext i j
  simp [mul_comm]

theorem riemannianCrossCovMatrix_eq_pennec_sub {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    riemannianCrossCovMatrix I M P X Y p b =
      pennecCrossCovMatrix I M P X Y p b -
        Matrix.of fun i j ↦
          (∫ a, b.repr (riemannianBallLog I M p (X a)) i ∂P) *
            (∫ a, b.repr (riemannianBallLog I M p (Y a)) j ∂P) := by
  ext i j
  simp

variable (I M) in
/-- **Definition 3.2 (Riemannian covariance $\mathrm{Rcov}_p(X, Y)$, lines 340–343 & 354–356)**:
the coordinate-free scalar Riemannian covariance
$$\mathrm{Rcov}_p(X, Y) = E\bigl[\langle \log_p X, \log_p Y \rangle_p\bigr]
  - \bigl\langle E[\log_p X], E[\log_p Y] \bigr\rangle_p,$$
which equals $\mathrm{tr}(\Sigma_p(X, Y))$ in every orthonormal basis of $T_p M$
(`trace_riemannianCrossCovMatrix_eq_rcov`). -/
def rcov {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) (p : M) : ℝ :=
  (∫ a, ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ ∂P) -
    ⟪∫ a, riemannianBallLog I M p (X a) ∂P, ∫ a, riemannianBallLog I M p (Y a) ∂P⟫_ℝ

theorem rcov_def {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) (p : M) :
    rcov I M P X Y p =
      (∫ a, ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ ∂P) -
        ⟪∫ a, riemannianBallLog I M p (X a) ∂P, ∫ a, riemannianBallLog I M p (Y a) ∂P⟫_ℝ := by
  unfold rcov
  rfl

theorem rcov_comm {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) (p : M) :
    rcov I M P X Y p = rcov I M P Y X p := by
  simp only [rcov_def, real_inner_comm]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem sum_repr_mul_repr_eq_inner {ι : Type*} [Fintype ι] {p : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (u v : TangentSpace I p) :
    (∑ i : ι, b.repr u i * b.repr v i) = ⟪u, v⟫_ℝ := by
  calc
    (∑ i : ι, b.repr u i * b.repr v i) = ∑ i : ι, ⟪u, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        real_inner_comm (b i) u]
    _ = ⟪u, v⟫_ℝ := b.sum_inner_mul_inner u v

/-- **Basis independence of $\mathrm{Rcov}_p(X, Y) = \mathrm{tr}(\Sigma_p(X, Y))$**
(Definition 3.2, lines 341–343 and 354–356): for any integrable tangent logarithms and any
orthonormal basis `b` of `T_p M`, the trace of `riemannianCrossCovMatrix I M P X Y p b` equals
`rcov I M P X Y p`. -/
theorem trace_riemannianCrossCovMatrix_eq_rcov {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} {X Y : α → M} {p : M}
    (hX_int : Integrable (fun a ↦ riemannianBallLog I M p (X a)) P)
    (hY_int : Integrable (fun a ↦ riemannianBallLog I M p (Y a)) P)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (hXY_int : ∀ i : ι,
      Integrable (fun a ↦
        b.repr (riemannianBallLog I M p (X a)) i *
          b.repr (riemannianBallLog I M p (Y a)) i) P) :
    Matrix.trace (riemannianCrossCovMatrix I M P X Y p b) = rcov I M P X Y p := by
  rw [Matrix.trace, rcov_def]
  simp only [Matrix.diag_apply, riemannianCrossCovMatrix_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [← integral_finsetSum _ fun i _ ↦ hXY_int i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    exact sum_repr_mul_repr_eq_inner b (riemannianBallLog I M p (X a))
      (riemannianBallLog I M p (Y a))
  · have hcoord : ∀ (Z : α → M) (hZ : Integrable (fun a ↦ riemannianBallLog I M p (Z a)) P)
        (i : ι),
        (∫ a, b.repr (riemannianBallLog I M p (Z a)) i ∂P) =
          b.repr (∫ a, riemannianBallLog I M p (Z a) ∂P) i := by
      intro Z hZ i
      let L : TangentSpace I p →L[ℝ] ℝ := innerSL ℝ (b i)
      have hcomm := L.integral_comp_comm hZ
      simpa only [L, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply] using hcomm
    simp_rw [hcoord X hX_int, hcoord Y hY_int]
    exact sum_repr_mul_repr_eq_inner b
      (∫ a, riemannianBallLog I M p (X a) ∂P)
      (∫ a, riemannianBallLog I M p (Y a) ∂P)

variable (I M) in
/-- **Definition 3.4 (Riemannian cross-correlation matrix $\mathcal{R}_p(X, Y)$, lines 386–391)**:
$$\mathcal{R}_p(X, Y) =
  \frac{\Sigma_p(X, Y)}{\sqrt{\mathrm{tr}(\Sigma_p(X, X))}\,\sqrt{\mathrm{tr}(\Sigma_p(Y, Y))}}.$$
-/
def riemannianCrossCorrMatrix {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix ι ι ℝ :=
  (Real.sqrt (Matrix.trace (riemannianCrossCovMatrix I M P X X p b)) *
      Real.sqrt (Matrix.trace (riemannianCrossCovMatrix I M P Y Y p b)))⁻¹ •
    riemannianCrossCovMatrix I M P X Y p b

@[simp]
theorem riemannianCrossCorrMatrix_apply {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (i j : ι) :
    riemannianCrossCorrMatrix I M P X Y p b i j =
      riemannianCrossCovMatrix I M P X Y p b i j /
        (Real.sqrt (Matrix.trace (riemannianCrossCovMatrix I M P X X p b)) *
          Real.sqrt (Matrix.trace (riemannianCrossCovMatrix I M P Y Y p b))) := by
  unfold riemannianCrossCorrMatrix
  simp [div_eq_inv_mul]

@[simp]
theorem riemannianCrossCorrMatrix_transpose {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P : Measure α) (X Y : α → M) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    (riemannianCrossCorrMatrix I M P X Y p b).transpose =
      riemannianCrossCorrMatrix I M P Y X p b := by
  ext i j
  simp [mul_comm]

variable (I M) in
/-- **Definition 3.4 (Riemannian correlation $\mathrm{Rcorr}_p(X, Y)$, lines 392–395 & Eq. 5)**:
the coordinate-free scalar Riemannian Pearson correlation
$$\mathrm{Rcorr}_p(X, Y) =
  \frac{\mathrm{Rcov}_p(X, Y)}{\sqrt{\mathrm{Rcov}_p(X, X)}\,\sqrt{\mathrm{Rcov}_p(Y, Y)}}.$$ -/
def rcorr {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) (p : M) : ℝ :=
  rcov I M P X Y p / (Real.sqrt (rcov I M P X X p) * Real.sqrt (rcov I M P Y Y p))

theorem rcorr_def {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) (p : M) :
    rcorr I M P X Y p =
      rcov I M P X Y p / (Real.sqrt (rcov I M P X X p) * Real.sqrt (rcov I M P Y Y p)) := by
  unfold rcorr
  rfl

theorem rcorr_comm {α : Type*} [MeasurableSpace α] (P : Measure α) (X Y : α → M) (p : M) :
    rcorr I M P X Y p = rcorr I M P Y X p := by
  rw [rcorr_def, rcorr_def, rcov_comm (I := I) (M := M) P X Y p, mul_comm]

theorem trace_riemannianCrossCorrMatrix_eq_rcorr {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} {X Y : α → M} {p : M}
    {b : OrthonormalBasis ι ℝ (TangentSpace I p)}
    (htrXY : Matrix.trace (riemannianCrossCovMatrix I M P X Y p b) = rcov I M P X Y p)
    (htrXX : Matrix.trace (riemannianCrossCovMatrix I M P X X p b) = rcov I M P X X p)
    (htrYY : Matrix.trace (riemannianCrossCovMatrix I M P Y Y p b) = rcov I M P Y Y p) :
    Matrix.trace (riemannianCrossCorrMatrix I M P X Y p b) = rcorr I M P X Y p := by
  unfold riemannianCrossCorrMatrix
  rw [Matrix.trace_smul, htrXY, htrXX, htrYY, smul_eq_mul, rcorr_def, div_eq_inv_mul]

end PopulationMeasures

/-! ### 3. Paired-Sample Empirical Estimators and Pooled Empirical Measure (§3.3 & §4) -/

section PooledEmpiricalMeasure

variable {M : Type*} [MeasurableSpace M]

/-- **Balanced two-sample pooled empirical measure** (§3.3, lines 435–440; §4, lines 600–625):
the equal-weight mixture of `TauCeti.Probability.empiricalMeasure X n` and
`TauCeti.Probability.empiricalMeasure Y n` over the first `n + 1` paired observations. -/
def pooledEmpiricalMeasure (X Y : ℕ → M) (n : ℕ) : Measure M :=
  (2⁻¹ : ℝ≥0∞) • (empiricalMeasure X n : Measure M) +
    (2⁻¹ : ℝ≥0∞) • (empiricalMeasure Y n : Measure M)

/-- Definitional unfolding of `pooledEmpiricalMeasure`. -/
theorem pooledEmpiricalMeasure_def (X Y : ℕ → M) (n : ℕ) :
    pooledEmpiricalMeasure X Y n =
      (2⁻¹ : ℝ≥0∞) • (empiricalMeasure X n : Measure M) +
        (2⁻¹ : ℝ≥0∞) • (empiricalMeasure Y n : Measure M) := by
  unfold pooledEmpiricalMeasure
  rfl

/-- `pooledEmpiricalMeasure X Y n` is a probability measure for every `n : ℕ`. -/
scoped instance isProbabilityMeasure_pooledEmpiricalMeasure (X Y : ℕ → M) (n : ℕ) :
    IsProbabilityMeasure (pooledEmpiricalMeasure X Y n) where
  measure_univ := by
    rw [pooledEmpiricalMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]

/-- Decomposition of the second-order Fréchet functional `TauCeti.frechetPower 2` of
`pooledEmpiricalMeasure X Y n` into the average of the two single-sample empirical Fréchet
functionals. -/
theorem frechetPower_two_pooledEmpiricalMeasure [PseudoMetricSpace M]
    (X Y : ℕ → M) (n : ℕ) (p : M) :
    frechetPower 2 (pooledEmpiricalMeasure X Y n) p =
      (2⁻¹ : ℝ≥0∞) * frechetPower 2 (empiricalMeasure X n : Measure M) p +
        (2⁻¹ : ℝ≥0∞) * frechetPower 2 (empiricalMeasure Y n : Measure M) p := by
  rw [frechetPower_def, pooledEmpiricalMeasure_def, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, ← frechetPower_def, ← frechetPower_def,
    smul_eq_mul, smul_eq_mul]

/-- Explicit finite-sum formula for `TauCeti.frechetPower 2 (pooledEmpiricalMeasure X Y n) p` over
`Finset.range (n + 1)`. -/
theorem frechetPower_two_pooledEmpiricalMeasure_eq_sum [PseudoMetricSpace M]
    [OpensMeasurableSpace M] (X Y : ℕ → M) (n : ℕ) (p : M) :
    frechetPower 2 (pooledEmpiricalMeasure X Y n) p =
      (2⁻¹ : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), edist p (X i) ^ (2 : ℝ)) +
        (2⁻¹ : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), edist p (Y i) ^ (2 : ℝ)) := by
  have hmeas : Measurable fun y : M ↦ edist p y ^ (2 : ℝ) :=
    (ENNReal.continuous_rpow_const.comp (continuous_const.edist continuous_id)).measurable
  rw [frechetPower_two_pooledEmpiricalMeasure, frechetPower_def, frechetPower_def]
  simp only [ENNReal.toReal_ofNat, lintegral_empiricalMeasure hmeas]

end PooledEmpiricalMeasure

section SampleEstimators

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **Paired-sample Riemannian cross-covariance matrix $\widehat{\Sigma}_p(X, Y)$**
(Section 3.3, lines 415–418): for $N$ paired observations `(X k, Y k)` ($0 \le k < N$) and an
orthonormal basis `b` of `T_p M`,
$$\widehat{\Sigma}_p(X, Y) = \frac{1}{N} \sum_{k=0}^{N-1} (\log_p X_k)(\log_p Y_k)^T
  - \left(\frac{1}{N} \sum_{k=0}^{N-1} \log_p X_k\right)
    \left(\frac{1}{N} \sum_{k=0}^{N-1} \log_p Y_k\right)^T.$$ -/
def sampleCrossCovMatrix {ι : Type*} [Fintype ι]
    (X Y : ℕ → M) (N : ℕ) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        b.repr (riemannianBallLog I M p (X k)) i *
          b.repr (riemannianBallLog I M p (Y k)) j) -
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b.repr (riemannianBallLog I M p (X k)) i) *
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b.repr (riemannianBallLog I M p (Y k)) j)

@[simp]
theorem sampleCrossCovMatrix_apply {ι : Type*} [Fintype ι]
    (X Y : ℕ → M) (N : ℕ) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i j : ι) :
    sampleCrossCovMatrix I M X Y N p b i j =
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          b.repr (riemannianBallLog I M p (X k)) i *
            b.repr (riemannianBallLog I M p (Y k)) j) -
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b.repr (riemannianBallLog I M p (X k)) i) *
          ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b.repr (riemannianBallLog I M p (Y k)) j) := by
  unfold sampleCrossCovMatrix
  rfl

@[simp]
theorem sampleCrossCovMatrix_transpose {ι : Type*} [Fintype ι]
    (X Y : ℕ → M) (N : ℕ) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    (sampleCrossCovMatrix I M X Y N p b).transpose = sampleCrossCovMatrix I M Y X N p b := by
  ext i j
  simp [mul_comm]

variable (I M) in
/-- **Sample Riemannian covariance $\widehat{\mathrm{Rcov}}_p(X, Y)$**
(Section 3.3, lines 419–422): the coordinate-free trace of $\widehat{\Sigma}_p(X, Y)$,
$$\widehat{\mathrm{Rcov}}_p(X, Y) =
  \frac{1}{N} \sum_{k=0}^{N-1} \langle \log_p X_k, \log_p Y_k \rangle_p
  - \left\langle \frac{1}{N} \sum_{k=0}^{N-1} \log_p X_k,
      \frac{1}{N} \sum_{k=0}^{N-1} \log_p Y_k \right\rangle_p.$$ -/
def sampleRcov (X Y : ℕ → M) (N : ℕ) (p : M) : ℝ :=
  ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ⟪riemannianBallLog I M p (X k), riemannianBallLog I M p (Y k)⟫_ℝ) -
    ⟪(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, riemannianBallLog I M p (X k),
     (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, riemannianBallLog I M p (Y k)⟫_ℝ

theorem sampleRcov_def (X Y : ℕ → M) (N : ℕ) (p : M) :
    sampleRcov I M X Y N p =
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ⟪riemannianBallLog I M p (X k), riemannianBallLog I M p (Y k)⟫_ℝ) -
        ⟪(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, riemannianBallLog I M p (X k),
         (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, riemannianBallLog I M p (Y k)⟫_ℝ := by
  unfold sampleRcov
  rfl

theorem sampleRcov_comm (X Y : ℕ → M) (N : ℕ) (p : M) :
    sampleRcov I M X Y N p = sampleRcov I M Y X N p := by
  simp only [sampleRcov_def, real_inner_comm]

/-- **Exact trace identity**
$\mathrm{tr}(\widehat{\Sigma}_p(X, Y)) = \widehat{\mathrm{Rcov}}_p(X, Y)$
(Section 3.3, line 421): holds unconditionally for all `N : ℕ` and every orthonormal basis `b` of
`T_p M`. -/
@[simp]
theorem trace_sampleCrossCovMatrix (X Y : ℕ → M) (N : ℕ) (p : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix.trace (sampleCrossCovMatrix I M X Y N p b) = sampleRcov I M X Y N p := by
  rw [Matrix.trace, sampleRcov_def]
  simp only [Matrix.diag_apply, sampleCrossCovMatrix_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sum_repr_mul_repr_eq_inner b (riemannianBallLog I M p (X k))
      (riemannianBallLog I M p (Y k))
  · have hcoord : ∀ (Z : ℕ → M) (i : ι),
        ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b.repr (riemannianBallLog I M p (Z k)) i) =
          b.repr ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, riemannianBallLog I M p (Z k)) i := by
      intro Z i
      simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right, inner_sum]
    simp_rw [hcoord X, hcoord Y]
    exact sum_repr_mul_repr_eq_inner b _ _

variable (I M) in
/-- **Sample Riemannian cross-correlation matrix $\widehat{\mathcal{R}}_p(X, Y)$**
(Section 3.3, lines 423–426). -/
def sampleCrossCorrMatrix {ι : Type*} [Fintype ι]
    (X Y : ℕ → M) (N : ℕ) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix ι ι ℝ :=
  (Real.sqrt (Matrix.trace (sampleCrossCovMatrix I M X X N p b)) *
      Real.sqrt (Matrix.trace (sampleCrossCovMatrix I M Y Y N p b)))⁻¹ •
    sampleCrossCovMatrix I M X Y N p b

@[simp]
theorem sampleCrossCorrMatrix_apply {ι : Type*} [Fintype ι]
    (X Y : ℕ → M) (N : ℕ) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i j : ι) :
    sampleCrossCorrMatrix I M X Y N p b i j =
      sampleCrossCovMatrix I M X Y N p b i j /
        (Real.sqrt (sampleRcov I M X X N p) * Real.sqrt (sampleRcov I M Y Y N p)) := by
  unfold sampleCrossCorrMatrix
  simp [div_eq_inv_mul]

@[simp]
theorem sampleCrossCorrMatrix_transpose {ι : Type*} [Fintype ι]
    (X Y : ℕ → M) (N : ℕ) (p : M) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    (sampleCrossCorrMatrix I M X Y N p b).transpose =
      sampleCrossCorrMatrix I M Y X N p b := by
  ext i j
  simp [mul_comm]

variable (I M) in
/-- **Sample Riemannian correlation $\widehat{\mathrm{Rcorr}}_p(X, Y)$**
(Section 3.3, lines 427–430). -/
def sampleRcorr (X Y : ℕ → M) (N : ℕ) (p : M) : ℝ :=
  sampleRcov I M X Y N p /
    (Real.sqrt (sampleRcov I M X X N p) * Real.sqrt (sampleRcov I M Y Y N p))

theorem sampleRcorr_def (X Y : ℕ → M) (N : ℕ) (p : M) :
    sampleRcorr I M X Y N p =
      sampleRcov I M X Y N p /
        (Real.sqrt (sampleRcov I M X X N p) * Real.sqrt (sampleRcov I M Y Y N p)) := by
  unfold sampleRcorr
  rfl

theorem sampleRcorr_comm (X Y : ℕ → M) (N : ℕ) (p : M) :
    sampleRcorr I M X Y N p = sampleRcorr I M Y X N p := by
  rw [sampleRcorr_def, sampleRcorr_def, sampleRcov_comm (I := I) (M := M) X Y N p, mul_comm]

@[simp]
theorem trace_sampleCrossCorrMatrix (X Y : ℕ → M) (N : ℕ) (p : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix.trace (sampleCrossCorrMatrix I M X Y N p b) = sampleRcorr I M X Y N p := by
  unfold sampleCrossCorrMatrix
  rw [Matrix.trace_smul, trace_sampleCrossCovMatrix,
    trace_sampleCrossCovMatrix, trace_sampleCrossCovMatrix, smul_eq_mul,
    sampleRcorr_def, div_eq_inv_mul]

end SampleEstimators

/-! ### 4. Geodesically Convex Open Sets, Midpoints, and Weighted Geodesic Averages -/

section GeodesicConvexity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I M) in
/-- **Geodesically convex open set** (§2.1, lines 214–215; §4, lines 617–621 & 631–642):
an open subset `C ⊆ M` that is geodesically convex in the canonical metric-segment sense
(`Metric.IsGeodesicallyConvex C`) and lies inside the open injectivity ball
`q ∈ Metric.eball p (injectivityRadiusAt I M p)` of each of its points. -/
structure IsGeodesicallyConvexOpen (C : Set M) : Prop where
  /-- Openness of `C`. -/
  isOpen : IsOpen C
  /-- Geodesic convexity of `C` along constant-speed minimizing geodesic segments. -/
  isGeodesicallyConvex : Metric.IsGeodesicallyConvex C
  /-- Every pair of points in `C` lies within the open injectivity ball of the first point. -/
  mem_eball : ∀ ⦃p⦄, p ∈ C → ∀ ⦃q⦄, q ∈ C → q ∈ Metric.eball p (injectivityRadiusAt I M p)

variable (I M) in
/-- **Point at parameter $t \in \mathbb{R}$ along the canonical radial geodesic from `p` to `q`**
(Section 3.3, lines 441–444; Proposition 4.6, lines 635–642 & 648–650):
$$\gamma_{p, q}(t) = \exp_p(t \log_p q).$$ -/
def geodesicPoint (t : ℝ) (p q : M) : M :=
  riemannianExp I M p (t • riemannianBallLog I M p q)

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem geodesicPoint_def (t : ℝ) (p q : M) :
    geodesicPoint I M t p q = riemannianExp I M p (t • riemannianBallLog I M p q) := by
  unfold geodesicPoint
  rfl

omit [IsRiemannianManifold I M] in
@[simp]
theorem geodesicPoint_zero (p q : M) :
    geodesicPoint I M 0 p q = p := by
  simp [geodesicPoint_def]

theorem geodesicPoint_one [CompleteSpace M] {p q : M}
    (hq : q ∈ Metric.eball p (injectivityRadiusAt I M p)) :
    geodesicPoint I M 1 p q = q := by
  simp [geodesicPoint_def, riemannianExp_riemannianBallLog hq]

variable (I M) in
/-- **Geodesic midpoint $h(p, q) = \exp_p(\frac{1}{2}\log_p q)$**
(Proposition 4.6, lines 635–641): the midpoint $t = 1/2$ along the minimizing geodesic from `p` to
`q`. -/
def geodesicMidpoint (p q : M) : M :=
  geodesicPoint I M (1 / 2 : ℝ) p q

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem geodesicMidpoint_def (p q : M) :
    geodesicMidpoint I M p q = riemannianExp I M p ((1 / 2 : ℝ) • riemannianBallLog I M p q) := by
  unfold geodesicMidpoint geodesicPoint
  rfl

variable (I M) in
/-- **Weighted geodesic average $\gamma_{p, q}\bigl(\frac{w_1}{w_1 + w_2}\bigr)$**
(Section 4, lines 648–650): evaluates `geodesicPoint` at $t = w_1 / (w_1 + w_2)$. -/
def geodesicWeightedPoint (w₁ w₂ : ℝ) (p q : M) : M :=
  geodesicPoint I M (w₁ / (w₁ + w₂)) p q

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem geodesicWeightedPoint_def (w₁ w₂ : ℝ) (p q : M) :
    geodesicWeightedPoint I M w₁ w₂ p q =
      geodesicPoint I M (w₁ / (w₁ + w₂)) p q := by
  unfold geodesicWeightedPoint
  rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] in
@[simp]
theorem geodesicWeightedPoint_one_one (p q : M) :
    geodesicWeightedPoint I M 1 1 p q = geodesicMidpoint I M p q := by
  unfold geodesicWeightedPoint geodesicMidpoint
  norm_num

section CompleteGeodesicConvexity

variable [CompleteSpace M]

/-- On any geodesically convex open set `C` in a complete Riemannian manifold, for `p, q ∈ C`,
`geodesicPoint I M · p q` is a metric geodesic segment (`TauCeti.IsGeodesicSegment`) joining `p`
to `q`. -/
theorem IsGeodesicallyConvexOpen.isGeodesicSegment_geodesicPoint {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {p q : M} (hp : p ∈ C) (hq : q ∈ C) :
    IsGeodesicSegment (fun t ↦ geodesicPoint I M t p q) p q := by
  have hq_eb : q ∈ Metric.eball p (injectivityRadiusAt I M p) := hC.mem_eball hp hq
  set v := riemannianBallLog I M p q
  have hexp : riemannianExp I M p v = q := riemannianExp_riemannianBallLog hq_eb
  have hnorm : ‖v‖ ≤ dist p (riemannianExp I M p v) := by
    rw [hexp, ← dist_eq_norm_riemannianBallLog hq_eb]
  have hseg := isGeodesicSegment_maximalGeodesic (I := I) (M := M) hnorm
  rw [hexp] at hseg
  refine hseg.congr fun t _ ↦ ?_
  rw [geodesicPoint_def, riemannianExp_smul]

/-- For `p, q ∈ C` in a geodesically convex open set `C` and `t ∈ [0, 1]`,
`geodesicPoint I M t p q` remains in `C`. -/
theorem IsGeodesicallyConvexOpen.segment_mem {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {p q : M} (hp : p ∈ C) (hq : q ∈ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    geodesicPoint I M t p q ∈ C :=
  (Metric.isGeodesicallyConvex_iff.mp hC.isGeodesicallyConvex)
    (hC.isGeodesicSegment_geodesicPoint hp hq) hp hq t ht

/-- For `p, q ∈ C` in a geodesically convex open set `C` on a complete Riemannian manifold, any
minimizing geodesic segment `γ` joining `p` to `q` satisfies `γ t = geodesicPoint I M t p q` for
all `t ∈ [0, 1]` (and in particular `γ (1 / 2) = geodesicMidpoint I M p q`). -/
theorem IsGeodesicallyConvexOpen.apply_eq_geodesicPoint {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {p q : M} (hp : p ∈ C) (hq : q ∈ C)
    {γ : ℝ → M} (hγ : IsGeodesicSegment γ p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = geodesicPoint I M t p q := by
  have hq_eb : q ∈ Metric.eball p (injectivityRadiusAt I M p) := hC.mem_eball hp hq
  have hq_dist : ENNReal.ofReal (dist p q) < injectivityRadiusAt I M p := by
    simpa only [Metric.mem_eball', edist_dist] using hq_eb
  obtain ⟨r, _, hqr, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq_dist
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hqr)
  have hd : dist p q < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hqr
  have hN : IsNormalDomain I M p (Metric.ball 0 r) :=
    isNormalDomain_ball_of_lt_injectivityRadiusAt hr hrlt
  set w : TangentSpace I p := riemannianBallLog I M p q
  have hw : w ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, ← dist_eq_norm_riemannianBallLog hq_eb]
    exact hd
  have hexp : riemannianExp I M p w = q := riemannianExp_riemannianBallLog hq_eb
  have hγ' : IsGeodesicSegment γ p (riemannianExp I M p w) := hexp.symm ▸ hγ
  rw [geodesicPoint_def]
  exact hN.eqOn_riemannianExp_smul_of_isGeodesicSegment Subset.rfl hw hγ' ht

/-- **Joint continuity of `(p, q) ↦ geodesicPoint I M t p q` on `C ×ˢ C`**
(Proposition 4.6 proof, lines 638–642): for any `t ∈ [0, 1]` and any geodesically convex open set
`C`, `(p, q) ↦ exp_p (t • log_p q)` is continuous on `C ×ˢ C`. -/
theorem IsGeodesicallyConvexOpen.continuousOn_geodesicPoint {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun z : M × M ↦ geodesicPoint I M t z.1 z.2) (C ×ˢ C) := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hq_eb : q ∈ Metric.eball p (injectivityRadiusAt I M p) := hC.mem_eball hp hq
  have hlog_cont : ContinuousAt
      (fun z : M × M ↦ (⟨z.1, riemannianBallLog I M z.1 z.2⟩ : TangentBundle I M)) (p, q) :=
    continuousAt_riemannianBallLog_prod hq_eb
  have hsmul_cont : Continuous
      (fun w : TangentBundle I M ↦ TotalSpace.mk' E w.proj (t • w.2)) :=
    continuous_const.smul_totalSpace continuous_id
  have hv_mem : t • riemannianBallLog I M p q ∈ expDomain I M p := by
    have hv_inj : riemannianBallLog I M p q ∈ injectivityBall I M p :=
      riemannianBallLog_mem hq_eb
    have ht_inj : t • riemannianBallLog I M p q ∈ injectivityBall I M p := by
      have h0 : (0 : TangentSpace I p) ∈ injectivityBall I M p :=
        (isNormalDomain_injectivityBall p).zero_mem
      simpa using convex_injectivityBall p h0 hv_inj (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact (isNormalDomain_injectivityBall p).subset_expDomain ht_inj
  have hexp_cont : ContinuousAt
      (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.2)
      (TotalSpace.mk' E p (t • riemannianBallLog I M p q)) :=
    (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hv_mem)).continuousAt
  have hcomp : ContinuousAt
      (fun z : M × M ↦ TotalSpace.mk' E z.1 (t • riemannianBallLog I M z.1 z.2)) (p, q) :=
    ContinuousAt.comp_of_eq hsmul_cont.continuousAt hlog_cont rfl
  exact ContinuousAt.comp_of_eq hexp_cont hcomp rfl

/-- **Joint continuity of `geodesicMidpoint` on `C ×ˢ C`**
(Proposition 4.6 proof, lines 639–642). -/
theorem IsGeodesicallyConvexOpen.continuousOn_geodesicMidpoint {C : Set M}
    (hC : IsGeodesicallyConvexOpen I M C) :
    ContinuousOn (fun z : M × M ↦ geodesicMidpoint I M z.1 z.2) (C ×ˢ C) := by
  have h := hC.continuousOn_geodesicPoint (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  exact h.congr fun z _ ↦ by
    dsimp only
    rw [geodesicMidpoint_def, geodesicPoint_def]

end CompleteGeodesicConvexity

end GeodesicConvexity

end Papers.arxiv_2410_06164

end
