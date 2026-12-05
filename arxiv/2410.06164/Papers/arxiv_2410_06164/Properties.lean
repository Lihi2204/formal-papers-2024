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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_06164.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Population Properties of Riemannian Covariance, Correlation, and Fréchet Functions

This module formalizes the population-level identities, bounds, non-degeneracy properties, and
compactness extrema in Sections 3 and 4 (and Appendices A.1–A.3) of Meshal Abuqrais and Davide
Pigoli, *"A Riemannian covariance for manifold-valued data"* (`arXiv:2410.06164v1`), under
standard Lean axioms:

* **Integrability and centered inner-product identities**: on a compact smooth boundaryless
  Riemannian manifold equipped with a finite or probability measure, tangent logarithms on the
  domain of comparison are integrable, the trace of the Riemannian cross-covariance matrix equals
  `rcov`, and `rcov` admits the centered inner-product representation
  $$\mathrm{Rcov}_p(X, Y) = E\bigl[\langle \log_p X - E[\log_p X],
    \log_p Y - E[\log_p Y] \rangle_p\bigr].$$
* **Relation between self-covariance and the Fréchet second-moment function**: using
  `TauCeti.frechetPower`,
  $\mathrm{Rcov}_p(X, X) = \mathcal{F}_{2, X}(p) - \|E[\log_p X]\|^2$, specialization at a
  quadratic Fréchet barycenter `TauCeti.IsFrechetBarycenter 2 (P.map X) μ` (and unique barycenter)
  with `μ ∈ selfComparisonDomain I M P X` giving
  $\mathrm{Rcov}_\mu(X, X) = \mathcal{F}_{2, X}(\mu) = \inf_p \mathcal{F}_{2, X}(p)$, and the
  common-mean simplification $\mathrm{Rcov}_\mu(X, Y) = E[\langle \log_\mu X, \log_\mu Y \rangle]$.
* **Cauchy–Schwarz inequality, correlation bounds, and volume-density positivity**:
  $(\mathrm{Rcov}_p(X, Y))^2 \le \mathrm{Rcov}_p(X, X)\,\mathrm{Rcov}_p(Y, Y)$,
  $\mathrm{Rcorr}_p(X, Y) \in [-1, 1]$, atomlessness of `TauCeti.riemannianVolume` in positive
  dimension, and strict positivity `0 < rcov I M P X X p` under `HasRiemannianDensity`.
* **Continuity, boundedness, and attainment of extrema of the $r$-th Fréchet power**: on a compact
  connected pseudometric space equipped with a probability measure,
  `fun p ↦ (TauCeti.frechetPower (ENNReal.ofReal r) (P.map X) p).toReal` is continuous, bounded
  below and above, and attains both its global minimum and global maximum for every $r > 0$.

## Main declarations

* `Papers.arxiv_2410_06164.integrable_riemannianBallLog_of_mem_selfComparisonDomain`,
  `Papers.arxiv_2410_06164.integrable_inner_riemannianBallLog`,
  `Papers.arxiv_2410_06164.integrable_repr_mul_repr_riemannianBallLog`: integrability of
  tangent logarithms, inner products, and orthonormal-coordinate products on `comparisonDomain`.
* `Papers.arxiv_2410_06164.trace_riemannianCrossCovMatrix_eq_rcov_of_mem_comparisonDomain`,
  `Papers.arxiv_2410_06164.trace_riemannianCrossCorrMatrix_eq_rcorr_of_mem_comparisonDomain`:
  basis-independent trace identities on compact Riemannian manifolds.
* `Papers.arxiv_2410_06164.rcov_eq_integral_inner_sub_mean`,
  `Papers.arxiv_2410_06164.rcov_self_eq_integral_norm_sub_mean_sq`,
  `Papers.arxiv_2410_06164.rcov_self_nonneg`: centered inner-product identity, centered
  squared-norm variance identity, and nonnegativity of `rcov I M P X X p`.
* `Papers.arxiv_2410_06164.frechetPower_ofReal_ne_top`,
  `Papers.arxiv_2410_06164.frechetPower_toReal_eq_integral_dist_rpow`,
  `Papers.arxiv_2410_06164.frechetPower_two_ne_top`,
  `Papers.arxiv_2410_06164.frechetPower_two_toReal_eq_integral_dist_sq`,
  `Papers.arxiv_2410_06164.iInf_toReal_frechetPower_two`: finite-valued Bochner-integral and
  infimum bridges for `TauCeti.frechetPower` on compact spaces.
* `Papers.arxiv_2410_06164.integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter`,
  and its compact-ball variant
  `integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter_of_isCompactlySupportedInBall`:
  Karcher first-order vanishing $E[\log_\mu X] = 0$ at a quadratic Fréchet barycenter.
* `Papers.arxiv_2410_06164.rcov_self_eq_frechetPower_sub_norm_sq`,
  `Papers.arxiv_2410_06164.trace_riemannianCrossCovMatrix_self_eq_frechetPower_sub_norm_sq`,
  `Papers.arxiv_2410_06164.rcov_self_eq_frechetPower_of_isFrechetBarycenter`,
  `Papers.arxiv_2410_06164.rcov_self_eq_iInf_frechetPower_of_isFrechetBarycenter`,
  `Papers.arxiv_2410_06164.rcov_self_eq_frechetPower_of_unique_isFrechetBarycenter`,
  `Papers.arxiv_2410_06164.rcov_eq_integral_inner_of_isFrechetBarycenter`,
  `Papers.arxiv_2410_06164.rcov_eq_integral_inner_of_isFrechetBarycenter_right`,
  `Papers.arxiv_2410_06164.rcov_eq_integral_inner_of_common_isFrechetBarycenter`: decomposition of
  $\mathrm{Rcov}_p(X, X)$ via `TauCeti.frechetPower 2` and specializations at Fréchet barycenters.
* `Papers.arxiv_2410_06164.rcov_sq_le_mul_rcov_self`,
  `Papers.arxiv_2410_06164.abs_rcov_le_sqrt_mul_sqrt`,
  `Papers.arxiv_2410_06164.abs_rcorr_le_one`,
  `Papers.arxiv_2410_06164.rcorr_mem_Icc`: Cauchy–Schwarz inequality for `rcov` and $[-1, 1]$
  range bound for `rcorr`.
* `Papers.arxiv_2410_06164.riemannianVolume_singleton_eq_zero`,
  `Papers.arxiv_2410_06164.rcov_self_pos_of_hasRiemannianDensity`: singleton nullity of
  Riemannian volume in positive dimension and strict positivity of `rcov I M P X X p`.
* `Papers.arxiv_2410_06164.continuous_toReal_frechetPower`,
  `Papers.arxiv_2410_06164.exists_isMin_and_isMax_frechetPower`: continuity, attainment of
  minimum and maximum, and global boundedness of `TauCeti.frechetPower` for $r > 0$.

## Source correspondence

From `Riemannian_covariance.tex` (`arXiv:2410.06164v1`):

* Proposition 3.3 (`\label{proposition Rcov(X,X) and Frechet function simple relation}`,
  lines 358–367; proof in Appendix A.1, lines 947–960):
  `rcov_self_eq_frechetPower_sub_norm_sq`,
  `trace_riemannianCrossCovMatrix_self_eq_frechetPower_sub_norm_sq`,
  `rcov_self_eq_frechetPower_of_isFrechetBarycenter`,
  `rcov_self_eq_iInf_frechetPower_of_isFrechetBarycenter`,
  `rcov_self_eq_frechetPower_of_unique_isFrechetBarycenter`.
* Common Fréchet mean remark (Section 3.1, lines 375–378):
  `rcov_eq_integral_inner_of_isFrechetBarycenter`,
  `rcov_eq_integral_inner_of_isFrechetBarycenter_right`,
  `rcov_eq_integral_inner_of_common_isFrechetBarycenter`.
* Proposition 3.5 (`\label{proposition: Rcorr is between -1 and 1}`, lines 399–402; proof in
  Appendix A.2, lines 961–988, including Equations (5)–(7)):
  `trace_riemannianCrossCorrMatrix_eq_rcorr_of_mem_comparisonDomain`,
  `rcov_eq_integral_inner_sub_mean`, `rcov_sq_le_mul_rcov_self`,
  `abs_rcov_le_sqrt_mul_sqrt`, `abs_rcorr_le_one`, `rcorr_mem_Icc`,
  `riemannianVolume_singleton_eq_zero`, `rcov_self_pos_of_hasRiemannianDensity`.
* Lemma 4.1 (`\label{lemma: boundedness of Frechet function}`, lines 451–459; proof in
  Appendix A.3, lines 990–1002):
  `continuous_toReal_frechetPower`, `exists_isMin_and_isMax_frechetPower`.

## Formalization notes

See `Papers/arxiv_2410_06164/README.md` (`## Formalization Notes`).
-/

public section

open Bundle Filter Finset Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

/-! ### 1. Integrability and Centered Inner-Product Identities -/

section MeasurabilityHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem aestronglyMeasurable_riemannianBallLog_map {α : Type*} [MeasurableSpace α]
    {P : Measure α} {X : α → M} {p : M} (hp : p ∈ selfComparisonDomain I M P X)
    (hX : AEMeasurable X P) :
    AEStronglyMeasurable (riemannianBallLog I M p) (P.map X) := by
  have hmap : ∀ᵐ x ∂P.map X, x ∈ Metric.eball p (injectivityRadiusAt I M p) :=
    (ae_map_iff hX Metric.isOpen_eball.measurableSet).mpr
      (ae_mem_eball_of_mem_selfComparisonDomain hp hX)
  rw [← Measure.restrict_eq_self_of_ae_mem hmap]
  exact (continuousOn_riemannianBallLog p).aestronglyMeasurable Metric.isOpen_eball.measurableSet

private theorem aestronglyMeasurable_riemannianBallLog_comp {α : Type*} [MeasurableSpace α]
    {P : Measure α} {X : α → M} {p : M} (hp : p ∈ selfComparisonDomain I M P X)
    (hX : AEMeasurable X P) :
    AEStronglyMeasurable (fun a ↦ riemannianBallLog I M p (X a)) P :=
  (aestronglyMeasurable_riemannianBallLog_map hp hX).comp_aemeasurable hX

end MeasurabilityHelpers

section IntegrabilityAndCentering

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact boundaryless Riemannian manifold with a finite measure `P`, if `p` belongs to
`selfComparisonDomain I M P X` and `X` is `P`-a.e. measurable, then
`a ↦ riemannianBallLog I M p (X a)` is Bochner integrable. -/
theorem integrable_riemannianBallLog_of_mem_selfComparisonDomain {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {X : α → M} {p : M}
    (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P) :
    Integrable (fun a ↦ riemannianBallLog I M p (X a)) P := by
  refine Integrable.of_bound (aestronglyMeasurable_riemannianBallLog_comp hp hX)
    (Metric.diam (Set.univ : Set M)) ?_
  filter_upwards [ae_mem_eball_of_mem_selfComparisonDomain hp hX] with a ha
  rw [← dist_eq_norm_riemannianBallLog ha]
  exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p) (Set.mem_univ (X a))

/-- On a compact boundaryless Riemannian manifold with a finite measure `P`, for any
`p ∈ comparisonDomain I M P X Y` and `P`-a.e. measurable `X, Y`, the pointwise inner product
`a ↦ ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ` is integrable. -/
theorem integrable_inner_riemannianBallLog {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    Integrable
      (fun a ↦ ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ) P := by
  have hpX : p ∈ selfComparisonDomain I M P X := mem_selfComparisonDomain_left hp
  have hpY : p ∈ selfComparisonDomain I M P Y := mem_selfComparisonDomain_right hp
  have hmeas : AEStronglyMeasurable
      (fun a ↦ ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ) P :=
    (aestronglyMeasurable_riemannianBallLog_comp hpX hX).inner
      (aestronglyMeasurable_riemannianBallLog_comp hpY hY)
  refine Integrable.of_bound hmeas (Metric.diam (Set.univ : Set M) ^ 2) ?_
  filter_upwards [ae_mem_eball_of_mem_selfComparisonDomain hpX hX,
    ae_mem_eball_of_mem_selfComparisonDomain hpY hY] with a haX haY
  have hdX : ‖riemannianBallLog I M p (X a)‖ ≤ Metric.diam (Set.univ : Set M) := by
    rw [← dist_eq_norm_riemannianBallLog haX]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p) (Set.mem_univ (X a))
  have hdY : ‖riemannianBallLog I M p (Y a)‖ ≤ Metric.diam (Set.univ : Set M) := by
    rw [← dist_eq_norm_riemannianBallLog haY]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p) (Set.mem_univ (Y a))
  rw [Real.norm_eq_abs, sq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hdX hdY (norm_nonneg _) Metric.diam_nonneg)

/-- On a compact boundaryless Riemannian manifold with a finite measure `P`, for any
`p ∈ comparisonDomain I M P X Y`, `P`-a.e. measurable `X, Y`, orthonormal basis `b` of `T_p M`,
and indices `i, j`, the coordinate product
`a ↦ b.repr (riemannianBallLog I M p (X a)) i * b.repr (riemannianBallLog I M p (Y a)) j`
is integrable. -/
theorem integrable_repr_mul_repr_riemannianBallLog {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i j : ι) :
    Integrable (fun a ↦
      b.repr (riemannianBallLog I M p (X a)) i *
        b.repr (riemannianBallLog I M p (Y a)) j) P := by
  have hpX : p ∈ selfComparisonDomain I M P X := mem_selfComparisonDomain_left hp
  have hpY : p ∈ selfComparisonDomain I M P Y := mem_selfComparisonDomain_right hp
  have hmeasX : AEStronglyMeasurable (fun a ↦ b.repr (riemannianBallLog I M p (X a)) i) P := by
    have h := (innerSL ℝ (b i)).integrable_comp
      (integrable_riemannianBallLog_of_mem_selfComparisonDomain hpX hX)
    simpa only [Function.comp_def, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply] using
      h.aestronglyMeasurable
  have hmeasY : AEStronglyMeasurable (fun a ↦ b.repr (riemannianBallLog I M p (Y a)) j) P := by
    have h := (innerSL ℝ (b j)).integrable_comp
      (integrable_riemannianBallLog_of_mem_selfComparisonDomain hpY hY)
    simpa only [Function.comp_def, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply] using
      h.aestronglyMeasurable
  refine Integrable.of_bound (hmeasX.mul hmeasY) (Metric.diam (Set.univ : Set M) ^ 2) ?_
  filter_upwards [ae_mem_eball_of_mem_selfComparisonDomain hpX hX,
    ae_mem_eball_of_mem_selfComparisonDomain hpY hY] with a haX haY
  have hcoordX : |b.repr (riemannianBallLog I M p (X a)) i| ≤ Metric.diam (Set.univ : Set M) := by
    rw [OrthonormalBasis.repr_apply_apply]
    calc |⟪b i, riemannianBallLog I M p (X a)⟫_ℝ|
        ≤ ‖b i‖ * ‖riemannianBallLog I M p (X a)‖ := abs_real_inner_le_norm _ _
      _ = ‖riemannianBallLog I M p (X a)‖ := by rw [b.orthonormal.1 i, one_mul]
      _ = dist p (X a) := (dist_eq_norm_riemannianBallLog haX).symm
      _ ≤ Metric.diam (Set.univ : Set M) :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p) (Set.mem_univ (X a))
  have hcoordY : |b.repr (riemannianBallLog I M p (Y a)) j| ≤ Metric.diam (Set.univ : Set M) := by
    rw [OrthonormalBasis.repr_apply_apply]
    calc |⟪b j, riemannianBallLog I M p (Y a)⟫_ℝ|
        ≤ ‖b j‖ * ‖riemannianBallLog I M p (Y a)‖ := abs_real_inner_le_norm _ _
      _ = ‖riemannianBallLog I M p (Y a)‖ := by rw [b.orthonormal.1 j, one_mul]
      _ = dist p (Y a) := (dist_eq_norm_riemannianBallLog haY).symm
      _ ≤ Metric.diam (Set.univ : Set M) :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p) (Set.mem_univ (Y a))
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul hcoordX hcoordY (abs_nonneg _) Metric.diam_nonneg

/-- On a compact boundaryless Riemannian manifold with a finite measure `P`, for any
`p ∈ comparisonDomain I M P X Y` and `P`-a.e. measurable `X, Y`, the trace of
`riemannianCrossCovMatrix I M P X Y p b` equals `rcov I M P X Y p` in every orthonormal basis `b`
of `T_p M`. -/
theorem trace_riemannianCrossCovMatrix_eq_rcov_of_mem_comparisonDomain
    {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix.trace (riemannianCrossCovMatrix I M P X Y p b) = rcov I M P X Y p :=
  trace_riemannianCrossCovMatrix_eq_rcov
    (integrable_riemannianBallLog_of_mem_selfComparisonDomain
      (mem_selfComparisonDomain_left hp) hX)
    (integrable_riemannianBallLog_of_mem_selfComparisonDomain
      (mem_selfComparisonDomain_right hp) hY)
    b
    (fun i ↦ integrable_repr_mul_repr_riemannianBallLog hp hX hY b i i)

/-- On a compact boundaryless Riemannian manifold with a finite measure `P`, for any
`p ∈ comparisonDomain I M P X Y` and `P`-a.e. measurable `X, Y`, the trace of
`riemannianCrossCorrMatrix I M P X Y p b` equals `rcorr I M P X Y p` in every orthonormal basis
`b` of `T_p M`. -/
theorem trace_riemannianCrossCorrMatrix_eq_rcorr_of_mem_comparisonDomain
    {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix.trace (riemannianCrossCorrMatrix I M P X Y p b) = rcorr I M P X Y p := by
  have hpXX : p ∈ comparisonDomain I M P X X := by
    rw [← selfComparisonDomain_def]
    exact mem_selfComparisonDomain_left hp
  have hpYY : p ∈ comparisonDomain I M P Y Y := by
    rw [← selfComparisonDomain_def]
    exact mem_selfComparisonDomain_right hp
  exact trace_riemannianCrossCorrMatrix_eq_rcorr
    (trace_riemannianCrossCovMatrix_eq_rcov_of_mem_comparisonDomain hp hX hY b)
    (trace_riemannianCrossCovMatrix_eq_rcov_of_mem_comparisonDomain hpXX hX hX b)
    (trace_riemannianCrossCovMatrix_eq_rcov_of_mem_comparisonDomain hpYY hY hY b)

private theorem integrable_centered_inner_riemannianBallLog {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    Integrable
      (fun a ↦ ⟪riemannianBallLog I M p (X a) - ∫ a', riemannianBallLog I M p (X a') ∂P,
                riemannianBallLog I M p (Y a) - ∫ a', riemannianBallLog I M p (Y a') ∂P⟫_ℝ) P := by
  set mX : TangentSpace I p := ∫ a', riemannianBallLog I M p (X a') ∂P
  set mY : TangentSpace I p := ∫ a', riemannianBallLog I M p (Y a') ∂P
  have hX_int := integrable_riemannianBallLog_of_mem_selfComparisonDomain
    (mem_selfComparisonDomain_left hp) hX
  have hY_int := integrable_riemannianBallLog_of_mem_selfComparisonDomain
    (mem_selfComparisonDomain_right hp) hY
  have hXY_int := integrable_inner_riemannianBallLog hp hX hY
  have hXmY_int : Integrable (fun a ↦ ⟪riemannianBallLog I M p (X a), mY⟫_ℝ) P := by
    have h := (innerSL ℝ mY).integrable_comp hX_int
    refine h.congr (Filter.Eventually.of_forall fun a ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_comm]
  have hmXY_int : Integrable (fun a ↦ ⟪mX, riemannianBallLog I M p (Y a)⟫_ℝ) P := by
    have h := (innerSL ℝ mX).integrable_comp hY_int
    simpa only [Function.comp_def, innerSL_apply_apply] using h
  have h_expand : (fun a ↦ ⟪riemannianBallLog I M p (X a) - mX,
        riemannianBallLog I M p (Y a) - mY⟫_ℝ) =
      fun a ↦ (⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ -
        ⟪riemannianBallLog I M p (X a), mY⟫_ℝ -
        ⟪mX, riemannianBallLog I M p (Y a)⟫_ℝ) + ⟪mX, mY⟫_ℝ := by
    ext a
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [h_expand]
  exact ((hXY_int.sub hXmY_int).sub hmXY_int).add (integrable_const _)

/-- **Centered inner-product identity for Riemannian covariance**: under a probability measure `P`
on a compact boundaryless Riemannian manifold, for `p ∈ comparisonDomain I M P X Y` and `P`-a.e.
measurable `X, Y`,
$$\mathrm{Rcov}_p(X, Y) = E\bigl[\langle \log_p X - E[\log_p X],
  \log_p Y - E[\log_p Y] \rangle_p\bigr].$$ -/
theorem rcov_eq_integral_inner_sub_mean {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    rcov I M P X Y p =
      ∫ a, ⟪riemannianBallLog I M p (X a) - ∫ a', riemannianBallLog I M p (X a') ∂P,
            riemannianBallLog I M p (Y a) - ∫ a', riemannianBallLog I M p (Y a') ∂P⟫_ℝ ∂P := by
  set mX : TangentSpace I p := ∫ a', riemannianBallLog I M p (X a') ∂P
  set mY : TangentSpace I p := ∫ a', riemannianBallLog I M p (Y a') ∂P
  have hX_int := integrable_riemannianBallLog_of_mem_selfComparisonDomain
    (mem_selfComparisonDomain_left hp) hX
  have hY_int := integrable_riemannianBallLog_of_mem_selfComparisonDomain
    (mem_selfComparisonDomain_right hp) hY
  have hXY_int := integrable_inner_riemannianBallLog hp hX hY
  have hXmY_int : Integrable (fun a ↦ ⟪riemannianBallLog I M p (X a), mY⟫_ℝ) P := by
    have h := (innerSL ℝ mY).integrable_comp hX_int
    refine h.congr (Filter.Eventually.of_forall fun a ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_comm]
  have hmXY_int : Integrable (fun a ↦ ⟪mX, riemannianBallLog I M p (Y a)⟫_ℝ) P := by
    have h := (innerSL ℝ mX).integrable_comp hY_int
    simpa only [Function.comp_def, innerSL_apply_apply] using h
  have hXmY_val : (∫ a, ⟪riemannianBallLog I M p (X a), mY⟫_ℝ ∂P) = ⟪mX, mY⟫_ℝ := by
    have hcomm := (innerSL ℝ mY).integral_comp_comm hX_int
    calc (∫ a, ⟪riemannianBallLog I M p (X a), mY⟫_ℝ ∂P)
        = ∫ a, ⟪mY, riemannianBallLog I M p (X a)⟫_ℝ ∂P := by
            simp_rw [real_inner_comm]
      _ = ⟪mY, mX⟫_ℝ := by simpa only [innerSL_apply_apply] using hcomm
      _ = ⟪mX, mY⟫_ℝ := real_inner_comm mX mY
  have hmXY_val : (∫ a, ⟪mX, riemannianBallLog I M p (Y a)⟫_ℝ ∂P) = ⟪mX, mY⟫_ℝ := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ mX).integral_comp_comm hY_int
  have hdiff1_int : Integrable (fun a ↦
      ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ -
        ⟪riemannianBallLog I M p (X a), mY⟫_ℝ) P := hXY_int.sub hXmY_int
  have hdiff2_int : Integrable (fun a ↦
      ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ -
        ⟪riemannianBallLog I M p (X a), mY⟫_ℝ -
        ⟪mX, riemannianBallLog I M p (Y a)⟫_ℝ) P := hdiff1_int.sub hmXY_int
  have h_expand : (fun a ↦ ⟪riemannianBallLog I M p (X a) - mX,
        riemannianBallLog I M p (Y a) - mY⟫_ℝ) =
      fun a ↦ (⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ -
        ⟪riemannianBallLog I M p (X a), mY⟫_ℝ -
        ⟪mX, riemannianBallLog I M p (Y a)⟫_ℝ) + ⟪mX, mY⟫_ℝ := by
    ext a
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [h_expand, integral_add hdiff2_int (integrable_const _),
    integral_sub hdiff1_int hmXY_int, integral_sub hXY_int hXmY_int,
    integral_const, probReal_univ, one_smul, hXmY_val, hmXY_val, rcov_def]
  ring

/-- Under a probability measure `P` on a compact boundaryless Riemannian manifold, for any
`p ∈ selfComparisonDomain I M P X` and `P`-a.e. measurable `X`,
`rcov I M P X X p` equals the expected squared tangent norm around the mean tangent logarithm. -/
theorem rcov_self_eq_integral_norm_sub_mean_sq {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X : α → M} {p : M}
    (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P) :
    rcov I M P X X p =
      ∫ a, ‖riemannianBallLog I M p (X a) - ∫ a', riemannianBallLog I M p (X a') ∂P‖ ^ 2 ∂P := by
  have hp' : p ∈ comparisonDomain I M P X X := by rwa [← selfComparisonDomain_def]
  rw [rcov_eq_integral_inner_sub_mean hp' hX hX]
  simp_rw [real_inner_self_eq_norm_sq]

/-- Under a probability measure `P` on a compact boundaryless Riemannian manifold, self-covariance
`rcov I M P X X p` is nonnegative on `selfComparisonDomain I M P X`. -/
theorem rcov_self_nonneg {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X : α → M} {p : M}
    (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P) :
    0 ≤ rcov I M P X X p := by
  rw [rcov_self_eq_integral_norm_sub_mean_sq hp hX]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end IntegrabilityAndCentering

/-! ### 2. Self-Covariance, Fréchet Second-Moment Function, and Common Fréchet Means -/

section FrechetPowerHelpers

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [CompactSpace M]

private theorem frechetPower_ofReal_eq_ofReal_integral {Q : Measure M} [IsFiniteMeasure Q]
    {r : ℝ} (hr : 0 ≤ r) (p : M) :
    frechetPower (ENNReal.ofReal r) Q p = ENNReal.ofReal (∫ x, dist p x ^ r ∂Q) := by
  have hint : Integrable (fun x : M ↦ dist p x ^ r) Q := by
    have hcont : Continuous (fun x : M ↦ dist p x ^ r) :=
      (continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr hr
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
  rw [frechetPower_def, ENNReal.toReal_ofReal hr,
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg dist_nonneg r)]
  refine lintegral_congr fun x ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr]

/-- On a compact pseudometric space with a finite measure `Q` and `0 ≤ r`,
`TauCeti.frechetPower (ENNReal.ofReal r) Q p` is finite. -/
theorem frechetPower_ofReal_ne_top {Q : Measure M} [IsFiniteMeasure Q]
    {r : ℝ} (hr : 0 ≤ r) (p : M) :
    frechetPower (ENNReal.ofReal r) Q p ≠ ⊤ := by
  rw [frechetPower_ofReal_eq_ofReal_integral hr p]
  exact ENNReal.ofReal_ne_top

/-- On a compact pseudometric space with a finite measure `Q` and `0 ≤ r`, the real part of
`TauCeti.frechetPower (ENNReal.ofReal r) Q p` equals the Bochner integral `∫ x, dist p x ^ r ∂Q`. -/
theorem frechetPower_toReal_eq_integral_dist_rpow {Q : Measure M} [IsFiniteMeasure Q]
    {r : ℝ} (hr : 0 ≤ r) (p : M) :
    (frechetPower (ENNReal.ofReal r) Q p).toReal = ∫ x, dist p x ^ r ∂Q := by
  rw [frechetPower_ofReal_eq_ofReal_integral hr p,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg r)]

/-- On a compact pseudometric space with a finite measure `Q`, `TauCeti.frechetPower 2 Q p` is
finite. -/
theorem frechetPower_two_ne_top {Q : Measure M} [IsFiniteMeasure Q] (p : M) :
    frechetPower 2 Q p ≠ ⊤ := by
  simpa only [ENNReal.ofReal_ofNat] using
    frechetPower_ofReal_ne_top (Q := Q) (by norm_num : (0 : ℝ) ≤ 2) p

/-- On a compact pseudometric space with a finite measure `Q`, the real part of
`TauCeti.frechetPower 2 Q p` equals `∫ x, dist p x ^ 2 ∂Q`. -/
theorem frechetPower_two_toReal_eq_integral_dist_sq {Q : Measure M} [IsFiniteMeasure Q]
    (p : M) :
    (frechetPower 2 Q p).toReal = ∫ x, dist p x ^ 2 ∂Q := by
  simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using
    frechetPower_toReal_eq_integral_dist_rpow (Q := Q) (by norm_num : (0 : ℝ) ≤ 2) p

/-- On a compact pseudometric space with a finite measure `Q`, taking `.toReal` commutes with the
infimum of `TauCeti.frechetPower 2 Q`. -/
theorem iInf_toReal_frechetPower_two {Q : Measure M} [IsFiniteMeasure Q] :
    (⨅ p : M, (frechetPower 2 Q p).toReal) = (⨅ p : M, frechetPower 2 Q p).toReal := by
  rcases isEmpty_or_nonempty M with _ | hM
  · simp
  · have hne : (⨅ p : M, frechetPower 2 Q p) ≠ ⊤ := by
      obtain ⟨p₀⟩ := hM
      exact ne_top_of_le_ne_top (frechetPower_two_ne_top p₀)
        (iInf_le (fun p : M ↦ frechetPower 2 Q p) p₀)
    have hbdd : BddBelow (Set.range fun p : M ↦ (frechetPower 2 Q p).toReal) :=
      ⟨0, by rintro _ ⟨p, rfl⟩; exact ENNReal.toReal_nonneg⟩
    refine le_antisymm ?_ ?_
    · have h0 : 0 ≤ ⨅ p : M, (frechetPower 2 Q p).toReal :=
        le_ciInf fun _ ↦ ENNReal.toReal_nonneg
      have hle : ENNReal.ofReal (⨅ p : M, (frechetPower 2 Q p).toReal) ≤
          ⨅ p : M, frechetPower 2 Q p := by
        refine le_iInf fun p ↦ ?_
        calc ENNReal.ofReal (⨅ q : M, (frechetPower 2 Q q).toReal)
            ≤ ENNReal.ofReal (frechetPower 2 Q p).toReal :=
              ENNReal.ofReal_le_ofReal (ciInf_le hbdd p)
          _ = frechetPower 2 Q p := ENNReal.ofReal_toReal (frechetPower_two_ne_top p)
      calc (⨅ p : M, (frechetPower 2 Q p).toReal)
          = (ENNReal.ofReal (⨅ p : M, (frechetPower 2 Q p).toReal)).toReal :=
            (ENNReal.toReal_ofReal h0).symm
        _ ≤ (⨅ p : M, frechetPower 2 Q p).toReal := ENNReal.toReal_mono hne hle
    · refine le_ciInf fun p ↦ ?_
      exact ENNReal.toReal_mono (frechetPower_two_ne_top p)
        (iInf_le (fun q : M ↦ frechetPower 2 Q q) p)

end FrechetPowerHelpers

section FrechetMeanRelations

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Karcher first-order vanishing at a quadratic Fréchet barycenter** (under
`IsCompactlySupportedInBall`): if `X` is `P`-a.e. measurable under a finite measure `P`,
supported `P`-a.e. in a sub-injectivity ball `Metric.ball μ r`, and
`TauCeti.IsFrechetBarycenter 2 (P.map X) μ`, then `∫ a, riemannianBallLog I M μ (X a) ∂P = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter_of_isCompactlySupportedInBall
    [CompleteSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {μ : M} {r : ℝ} (hX : AEMeasurable X P)
    (hsupp : IsCompactlySupportedInBall I M P X μ r)
    (hμ : IsFrechetBarycenter 2 (P.map X) μ) :
    ∫ a, riemannianBallLog I M μ (X a) ∂P = 0 := by
  obtain ⟨hr, hlt, hae_ball⟩ := isCompactlySupportedInBall_iff.mp hsupp
  have hae_eball : ∀ᵐ a ∂P, X a ∈ Metric.eball μ (ENNReal.ofReal r) := by
    filter_upwards [hae_ball] with a ha
    rw [Metric.mem_eball, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (Metric.mem_ball.mp ha)
  have hQ : ∀ᵐ x ∂P.map X, x ∈ Metric.eball μ (ENNReal.ofReal r) :=
    (ae_map_iff hX Metric.isOpen_eball.measurableSet).mpr hae_eball
  have hint0 :=
    RiemannianGeometry.integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter hr hlt hQ hμ
  have hmeas : AEStronglyMeasurable (riemannianBallLog I M μ) (P.map X) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hQ]
    exact ((continuousOn_riemannianBallLog μ).mono
      (Metric.eball_subset_eball hlt.le)).aestronglyMeasurable Metric.isOpen_eball.measurableSet
  rwa [integral_map hX hmeas] at hint0

/-- **Karcher first-order vanishing at a quadratic Fréchet barycenter**: on a compact boundaryless
Riemannian manifold with a finite measure `P`, if `X` is `P`-a.e. measurable,
`μ ∈ selfComparisonDomain I M P X`, and `TauCeti.IsFrechetBarycenter 2 (P.map X) μ`, then
`∫ a, riemannianBallLog I M μ (X a) ∂P = 0`. -/
theorem integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {μ : M} (hX : AEMeasurable X P)
    (hμ_dom : μ ∈ selfComparisonDomain I M P X)
    (hμ : IsFrechetBarycenter 2 (P.map X) μ) :
    ∫ a, riemannianBallLog I M μ (X a) ∂P = 0 := by
  obtain ⟨r, hr⟩ := (exists_isCompactlySupportedInBall_iff_mem_selfComparisonDomain hX).mpr hμ_dom
  exact integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter_of_isCompactlySupportedInBall
    hX hr hμ

/-- **Proposition 3.3 (Decomposition of self-covariance via `TauCeti.frechetPower 2`,
lines 358–362 & Appendix A.1)**: on a compact boundaryless Riemannian manifold with a finite
measure `P`, for any `p ∈ selfComparisonDomain I M P X` and `P`-a.e. measurable `X`,
$$\mathrm{Rcov}_p(X, X) = \mathcal{F}_{2, X}(p) - \|E[\log_p X]\|^2.$$ -/
theorem rcov_self_eq_frechetPower_sub_norm_sq [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {p : M}
    (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P) :
    rcov I M P X X p =
      (frechetPower 2 (P.map X) p).toReal - ‖∫ a, riemannianBallLog I M p (X a) ∂P‖ ^ 2 := by
  rw [rcov_def, real_inner_self_eq_norm_sq]
  congr 1
  have hmeas_dist : AEStronglyMeasurable (fun x : M ↦ dist p x ^ 2) (P.map X) :=
    ((continuous_const.dist continuous_id).pow 2).measurable.aestronglyMeasurable
  rw [frechetPower_two_toReal_eq_integral_dist_sq, integral_map hX hmeas_dist]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_eball_of_mem_selfComparisonDomain hp hX] with a ha
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_riemannianBallLog ha]

/-- **Proposition 3.3 (Trace form of the Fréchet second-moment decomposition, lines 358–362)**: on
a compact boundaryless Riemannian manifold with a finite measure `P`, for any
`p ∈ selfComparisonDomain I M P X`, `P`-a.e. measurable `X`, and orthonormal basis `b` of `T_p M`,
$$\mathrm{tr}(\Sigma_p(X, X)) = \mathcal{F}_{2, X}(p) - \|E[\log_p X]\|^2.$$ -/
theorem trace_riemannianCrossCovMatrix_self_eq_frechetPower_sub_norm_sq [CompactSpace M]
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {p : M} (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    Matrix.trace (riemannianCrossCovMatrix I M P X X p b) =
      (frechetPower 2 (P.map X) p).toReal - ‖∫ a, riemannianBallLog I M p (X a) ∂P‖ ^ 2 := by
  have hp' : p ∈ comparisonDomain I M P X X := by rwa [← selfComparisonDomain_def]
  rw [trace_riemannianCrossCovMatrix_eq_rcov_of_mem_comparisonDomain hp' hX hX b,
    rcov_self_eq_frechetPower_sub_norm_sq hp hX]

/-- **Proposition 3.3 (Specialization at a quadratic Fréchet barycenter, lines 363–366)**: at any
quadratic Fréchet barycenter `μ` of `P.map X` on a compact boundaryless Riemannian manifold with
`μ ∈ selfComparisonDomain I M P X`, self-covariance equals
`(TauCeti.frechetPower 2 (P.map X) μ).toReal`. -/
theorem rcov_self_eq_frechetPower_of_isFrechetBarycenter [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {μ : M} (hX : AEMeasurable X P)
    (hμ_dom : μ ∈ selfComparisonDomain I M P X)
    (hμ : IsFrechetBarycenter 2 (P.map X) μ) :
    rcov I M P X X μ = (frechetPower 2 (P.map X) μ).toReal := by
  rw [rcov_self_eq_frechetPower_sub_norm_sq hμ_dom hX,
    integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter hX hμ_dom hμ,
    norm_zero, sq, mul_zero, sub_zero]

/-- **Proposition 3.3 (Total-variance form at a quadratic Fréchet barycenter, lines 276 &
363–366)**: at a quadratic Fréchet barycenter `μ` of `P.map X` on a compact boundaryless Riemannian
manifold with `μ ∈ selfComparisonDomain I M P X`, self-covariance equals the Fréchet total variance
`⨅ p : M, (TauCeti.frechetPower 2 (P.map X) p).toReal`. -/
theorem rcov_self_eq_iInf_frechetPower_of_isFrechetBarycenter [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {μ : M} (hX : AEMeasurable X P)
    (hμ_dom : μ ∈ selfComparisonDomain I M P X)
    (hμ : IsFrechetBarycenter 2 (P.map X) μ) :
    rcov I M P X X μ = ⨅ p : M, (frechetPower 2 (P.map X) p).toReal := by
  have hm : ∀ z : M, AEMeasurable (fun y ↦ edist z y) (P.map X) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hmin := ((isFrechetBarycenter_iff_forall_frechetPower_le
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hm).mp hμ).2
  have hEq : frechetPower 2 (P.map X) μ = ⨅ p : M, frechetPower 2 (P.map X) p :=
    le_antisymm (le_iInf hmin) (iInf_le _ μ)
  rw [rcov_self_eq_frechetPower_of_isFrechetBarycenter hX hμ_dom hμ, hEq,
    iInf_toReal_frechetPower_two]

/-- **Proposition 3.3 (Unique Fréchet mean specialization, lines 363–366)**: at the unique
quadratic Fréchet barycenter `μ` of `P.map X` on a compact boundaryless Riemannian manifold with
`μ ∈ selfComparisonDomain I M P X`, self-covariance equals
`(TauCeti.frechetPower 2 (P.map X) μ).toReal`. -/
theorem rcov_self_eq_frechetPower_of_unique_isFrechetBarycenter [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} {μ : M} (hX : AEMeasurable X P)
    (hμ_dom : μ ∈ selfComparisonDomain I M P X)
    (huniq : frechetBarycenters 2 (P.map X) = {μ}) :
    rcov I M P X X μ = (frechetPower 2 (P.map X) μ).toReal := by
  have hμ : IsFrechetBarycenter 2 (P.map X) μ :=
    mem_frechetBarycenters.mp (huniq ▸ Set.mem_singleton μ)
  exact rcov_self_eq_frechetPower_of_isFrechetBarycenter hX hμ_dom hμ

/-- **Reduction of Definition 3.2 to Pennec's cross-covariance matrix (Equation (2), lines 316–318
& 338)**: at a quadratic Fréchet barycenter `μ` of `P.map X` with `μ ∈ comparisonDomain I M P X Y`,
`riemannianCrossCovMatrix I M P X Y μ b` equals the uncentered `pennecCrossCovMatrix I M P X Y μ b`
in every orthonormal basis `b` of `T_μ M`. -/
theorem riemannianCrossCovMatrix_eq_pennecCrossCovMatrix_of_isFrechetBarycenter [CompactSpace M]
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} (Y : α → M) {μ : M} (hX : AEMeasurable X P)
    (hμ_dom : μ ∈ comparisonDomain I M P X Y)
    (hμX : IsFrechetBarycenter 2 (P.map X) μ)
    (b : OrthonormalBasis ι ℝ (TangentSpace I μ)) :
    riemannianCrossCovMatrix I M P X Y μ b = pennecCrossCovMatrix I M P X Y μ b := by
  have hpX : μ ∈ selfComparisonDomain I M P X := mem_selfComparisonDomain_left hμ_dom
  have hX_int := integrable_riemannianBallLog_of_mem_selfComparisonDomain hpX hX
  have hzero := integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter hX hpX hμX
  ext i j
  rw [riemannianCrossCovMatrix_apply, pennecCrossCovMatrix_apply]
  have hcoord : (∫ a, b.repr (riemannianBallLog I M μ (X a)) i ∂P) = 0 := by
    have hcomm := (innerSL ℝ (b i)).integral_comp_comm hX_int
    simpa only [innerSL_apply_apply, OrthonormalBasis.repr_apply_apply, hzero,
      inner_zero_right] using hcomm
  rw [hcoord, zero_mul, sub_zero]

/-- **Equation (2) (Pennec self-covariance recovery, lines 316–318)**: at a quadratic Fréchet
barycenter `μ ∈ selfComparisonDomain I M P X`, `riemannianCrossCovMatrix I M P X X μ b` coincides
with Pennec's uncentered cross-covariance matrix `pennecCrossCovMatrix I M P X X μ b`. -/
theorem riemannianCrossCovMatrix_self_eq_pennecCrossCovMatrix_of_isFrechetBarycenter
    [CompactSpace M] {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsFiniteMeasure P] {X : α → M} {μ : M}
    (hX : AEMeasurable X P) (hμ_dom : μ ∈ selfComparisonDomain I M P X)
    (hμX : IsFrechetBarycenter 2 (P.map X) μ)
    (b : OrthonormalBasis ι ℝ (TangentSpace I μ)) :
    riemannianCrossCovMatrix I M P X X μ b = pennecCrossCovMatrix I M P X X μ b := by
  have hdom : μ ∈ comparisonDomain I M P X X := by rwa [← selfComparisonDomain_def]
  exact riemannianCrossCovMatrix_eq_pennecCrossCovMatrix_of_isFrechetBarycenter X hX hdom hμX b

/-- **Uncentered cross-covariance formula at a quadratic Fréchet barycenter**: on a compact
boundaryless Riemannian manifold with a finite measure `P`, when
`μ ∈ comparisonDomain I M P X Y`, `X` is `P`-a.e. measurable, and
`TauCeti.IsFrechetBarycenter 2 (P.map X) μ`,
$$\mathrm{Rcov}_\mu(X, Y) = E\bigl[\langle \log_\mu X, \log_\mu Y \rangle_\mu\bigr].$$ -/
theorem rcov_eq_integral_inner_of_isFrechetBarycenter [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X : α → M} (Y : α → M) {μ : M} (hX : AEMeasurable X P)
    (hμ_dom : μ ∈ comparisonDomain I M P X Y)
    (hμX : IsFrechetBarycenter 2 (P.map X) μ) :
    rcov I M P X Y μ =
      ∫ a, ⟪riemannianBallLog I M μ (X a), riemannianBallLog I M μ (Y a)⟫_ℝ ∂P := by
  rw [rcov_def,
    integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter hX
      (mem_selfComparisonDomain_left hμ_dom) hμX,
    inner_zero_left, sub_zero]

/-- **Right-handed uncentered cross-covariance formula at a quadratic Fréchet barycenter**: on a
compact boundaryless Riemannian manifold with a finite measure `P`, when
`μ ∈ comparisonDomain I M P X Y`, `Y` is `P`-a.e. measurable, and
`TauCeti.IsFrechetBarycenter 2 (P.map Y) μ`,
$$\mathrm{Rcov}_\mu(X, Y) = E\bigl[\langle \log_\mu X, \log_\mu Y \rangle_\mu\bigr].$$ -/
theorem rcov_eq_integral_inner_of_isFrechetBarycenter_right [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    (X : α → M) {Y : α → M} {μ : M} (hY : AEMeasurable Y P)
    (hμ_dom : μ ∈ comparisonDomain I M P X Y)
    (hμY : IsFrechetBarycenter 2 (P.map Y) μ) :
    rcov I M P X Y μ =
      ∫ a, ⟪riemannianBallLog I M μ (X a), riemannianBallLog I M μ (Y a)⟫_ℝ ∂P := by
  rw [rcov_comm, rcov_eq_integral_inner_of_isFrechetBarycenter X hY
    (by rwa [comparisonDomain_comm]) hμY]
  simp_rw [real_inner_comm]

/-- **Common Fréchet barycenter cross-covariance identity**: on a compact boundaryless Riemannian
manifold with a finite measure `P`, when `μ ∈ comparisonDomain I M P X Y` is a common quadratic
Fréchet barycenter of both `P.map X` and `P.map Y`, both expected tangent logarithms vanish at `μ`
and $\mathrm{Rcov}_\mu(X, Y) = E\bigl[\langle \log_\mu X, \log_\mu Y \rangle_\mu\bigr]$. -/
theorem rcov_eq_integral_inner_of_common_isFrechetBarycenter [CompactSpace M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P]
    {X Y : α → M} {μ : M} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hμ_dom : μ ∈ comparisonDomain I M P X Y)
    (hμX : IsFrechetBarycenter 2 (P.map X) μ)
    (hμY : IsFrechetBarycenter 2 (P.map Y) μ) :
    (∫ a, riemannianBallLog I M μ (X a) ∂P = 0) ∧
      (∫ a, riemannianBallLog I M μ (Y a) ∂P = 0) ∧
      rcov I M P X Y μ =
        ∫ a, ⟪riemannianBallLog I M μ (X a), riemannianBallLog I M μ (Y a)⟫_ℝ ∂P :=
  ⟨integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter hX
      (mem_selfComparisonDomain_left hμ_dom) hμX,
    integral_riemannianBallLog_eq_zero_of_isFrechetBarycenter hY
      (mem_selfComparisonDomain_right hμ_dom) hμY,
    rcov_eq_integral_inner_of_isFrechetBarycenter Y hX hμ_dom hμX⟩

end FrechetMeanRelations

/-! ### 3. Cauchy–Schwarz Bound, Correlation Range $[-1, 1]$, and Volume-Density Positivity -/

section CorrelationBounds

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Proposition 3.5 (Cauchy–Schwarz inequality for Riemannian covariance, Appendix A.2
Eq. (7))**: under a probability measure `P` on a compact boundaryless Riemannian manifold, for any
`p ∈ comparisonDomain I M P X Y` and `P`-a.e. measurable `X, Y`,
$$(\mathrm{Rcov}_p(X, Y))^2 \le \mathrm{Rcov}_p(X, X)\,\mathrm{Rcov}_p(Y, Y).$$ -/
theorem rcov_sq_le_mul_rcov_self {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (rcov I M P X Y p) ^ 2 ≤ rcov I M P X X p * rcov I M P Y Y p := by
  have hpX : p ∈ selfComparisonDomain I M P X := mem_selfComparisonDomain_left hp
  have hpY : p ∈ selfComparisonDomain I M P Y := mem_selfComparisonDomain_right hp
  have hpXX : p ∈ comparisonDomain I M P X X := by rwa [← selfComparisonDomain_def]
  have hpYY : p ∈ comparisonDomain I M P Y Y := by rwa [← selfComparisonDomain_def]
  set u : α → TangentSpace I p :=
    fun a ↦ riemannianBallLog I M p (X a) - ∫ a', riemannianBallLog I M p (X a') ∂P
  set v : α → TangentSpace I p :=
    fun a ↦ riemannianBallLog I M p (Y a) - ∫ a', riemannianBallLog I M p (Y a') ∂P
  have hu2_int : Integrable (fun a ↦ ‖u a‖ ^ 2) P := by
    have h := integrable_centered_inner_riemannianBallLog hpXX hX hX
    simpa only [real_inner_self_eq_norm_sq] using h
  have hv2_int : Integrable (fun a ↦ ‖v a‖ ^ 2) P := by
    have h := integrable_centered_inner_riemannianBallLog hpYY hY hY
    simpa only [real_inner_self_eq_norm_sq] using h
  have huv_int : Integrable (fun a ↦ ⟪u a, v a⟫_ℝ) P :=
    integrable_centered_inner_riemannianBallLog hp hX hY
  have hquad : ∀ t : ℝ,
      0 ≤ rcov I M P X X p - 2 * t * rcov I M P X Y p + t ^ 2 * rcov I M P Y Y p := by
    intro t
    have hnonneg : 0 ≤ ∫ a, ‖u a - t • v a‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun a ↦ ‖u a - t • v a‖ ^ 2) =
        fun a ↦ (‖u a‖ ^ 2 - 2 * t * ⟪u a, v a⟫_ℝ) + t ^ 2 * ‖v a‖ ^ 2 := by
      ext a
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hdiff_int : Integrable (fun a ↦ ‖u a‖ ^ 2 - 2 * t * ⟪u a, v a⟫_ℝ) P :=
      hu2_int.sub (huv_int.const_mul (2 * t))
    rw [hexpand,
      integral_add hdiff_int (hv2_int.const_mul (t ^ 2)),
      integral_sub hu2_int (huv_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul,
      ← rcov_self_eq_integral_norm_sub_mean_sq hpX hX,
      ← rcov_eq_integral_inner_sub_mean hp hX hY,
      ← rcov_self_eq_integral_norm_sub_mean_sq hpY hY] at hnonneg
    exact hnonneg
  have hYY_nonneg : 0 ≤ rcov I M P Y Y p := rcov_self_nonneg hpY hY
  rcases eq_or_lt_of_le hYY_nonneg with hYY0 | hYY_pos
  · rw [← hYY0, mul_zero]
    have hXY0 : rcov I M P X Y p = 0 := by
      by_contra hne
      have htest := hquad ((rcov I M P X X p + 1) / (2 * rcov I M P X Y p))
      rw [← hYY0, mul_zero, add_zero] at htest
      have hmul : 2 * ((rcov I M P X X p + 1) / (2 * rcov I M P X Y p)) * rcov I M P X Y p =
          rcov I M P X X p + 1 := by
        field_simp
      linarith
    rw [hXY0]
    norm_num
  · have htest := hquad (rcov I M P X Y p / rcov I M P Y Y p)
    have hmul : 0 ≤ rcov I M P Y Y p *
        (rcov I M P X X p - 2 * (rcov I M P X Y p / rcov I M P Y Y p) * rcov I M P X Y p +
          (rcov I M P X Y p / rcov I M P Y Y p) ^ 2 * rcov I M P Y Y p) :=
      mul_nonneg hYY_pos.le htest
    have hsimp : rcov I M P Y Y p *
        (rcov I M P X X p - 2 * (rcov I M P X Y p / rcov I M P Y Y p) * rcov I M P X Y p +
          (rcov I M P X Y p / rcov I M P Y Y p) ^ 2 * rcov I M P Y Y p) =
        rcov I M P X X p * rcov I M P Y Y p - (rcov I M P X Y p) ^ 2 := by
      have hne : rcov I M P Y Y p ≠ 0 := hYY_pos.ne'
      field_simp
      ring
    linarith

/-- **Proposition 3.5 (Square-root Cauchy–Schwarz bound, Appendix A.2)**:
`|\mathrm{Rcov}_p(X, Y)| \le \sqrt{\mathrm{Rcov}_p(X, X)}\,\sqrt{\mathrm{Rcov}_p(Y, Y)}`. -/
theorem abs_rcov_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    |rcov I M P X Y p| ≤
      Real.sqrt (rcov I M P X X p) * Real.sqrt (rcov I M P Y Y p) := by
  have hX0 : 0 ≤ rcov I M P X X p := rcov_self_nonneg (mem_selfComparisonDomain_left hp) hX
  rw [← Real.sqrt_mul hX0, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (rcov_sq_le_mul_rcov_self hp hX hY)

/-- **Proposition 3.5 (Absolute-value bound for Riemannian correlation, lines 399–402 &
Appendix A.2)**: under a probability measure `P` on a compact boundaryless Riemannian manifold, for
`p ∈ comparisonDomain I M P X Y` and `P`-a.e. measurable `X, Y`, `|rcorr I M P X Y p| ≤ 1`. -/
theorem abs_rcorr_le_one {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    |rcorr I M P X Y p| ≤ 1 := by
  rw [rcorr_def, abs_div]
  set D : ℝ := Real.sqrt (rcov I M P X X p) * Real.sqrt (rcov I M P Y Y p)
  have hD_nonneg : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hD_nonneg]
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
  · rw [← hD0, div_zero]
    norm_num
  · exact (div_le_one hD_pos).mpr (abs_rcov_le_sqrt_mul_sqrt hp hX hY)

/-- **Proposition 3.5 (Range bound for Riemannian correlation, lines 399–402)**: under a
probability measure `P` on a compact boundaryless Riemannian manifold, for
`p ∈ comparisonDomain I M P X Y` and `P`-a.e. measurable `X, Y`,
$\mathrm{Rcorr}_p(X, Y) \in [-1, 1]$. -/
theorem rcorr_mem_Icc {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    rcorr I M P X Y p ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_rcorr_le_one hp hX hY)

/-- **Zero Riemannian covariance under stochastic independence** (§§1, 3.1, 5): on a compact
boundaryless Riemannian manifold equipped with a finite measure `P`, if `X` and `Y` are
independent (`IndepFun X Y P`), `P`-a.e. measurable, and `p ∈ comparisonDomain I M P X Y`, then
`rcov I M P X Y p = 0`. -/
theorem rcov_eq_zero_of_indepFun {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hindep : IndepFun X Y P) :
    rcov I M P X Y p = 0 := by
  have hpX : p ∈ selfComparisonDomain I M P X := mem_selfComparisonDomain_left hp
  have hpY : p ∈ selfComparisonDomain I M P Y := mem_selfComparisonDomain_right hp
  have hfX : Integrable (riemannianBallLog I M p) (P.map X) :=
    (integrable_map_measure (aestronglyMeasurable_riemannianBallLog_map hpX hX) hX).mpr
      (integrable_riemannianBallLog_of_mem_selfComparisonDomain hpX hX)
  have hfY : Integrable (riemannianBallLog I M p) (P.map Y) :=
    (integrable_map_measure (aestronglyMeasurable_riemannianBallLog_map hpY hY) hY).mpr
      (integrable_riemannianBallLog_of_mem_selfComparisonDomain hpY hY)
  have hbilin := hindep.integral_bilin_comp_comp hX hY hfX hfY (innerSL ℝ)
  change (∫ a, ⟪riemannianBallLog I M p (X a), riemannianBallLog I M p (Y a)⟫_ℝ ∂P) =
    ⟪∫ a, riemannianBallLog I M p (X a) ∂P, ∫ a, riemannianBallLog I M p (Y a) ∂P⟫_ℝ at hbilin
  rw [rcov_def, hbilin, sub_self]

/-- **Zero Riemannian cross-covariance matrix under stochastic independence** (§§3.1, 5): on a
compact boundaryless Riemannian manifold equipped with a finite measure `P`, if `X` and `Y` are
independent (`IndepFun X Y P`), `P`-a.e. measurable, and `p ∈ comparisonDomain I M P X Y`, then
`riemannianCrossCovMatrix I M P X Y p b = 0` in every orthonormal basis `b` of `T_p M`. -/
theorem riemannianCrossCovMatrix_eq_zero_of_indepFun {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hindep : IndepFun X Y P) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    riemannianCrossCovMatrix I M P X Y p b = 0 := by
  have hpX : p ∈ selfComparisonDomain I M P X := mem_selfComparisonDomain_left hp
  have hpY : p ∈ selfComparisonDomain I M P Y := mem_selfComparisonDomain_right hp
  have hfX : Integrable (riemannianBallLog I M p) (P.map X) :=
    (integrable_map_measure (aestronglyMeasurable_riemannianBallLog_map hpX hX) hX).mpr
      (integrable_riemannianBallLog_of_mem_selfComparisonDomain hpX hX)
  have hfY : Integrable (riemannianBallLog I M p) (P.map Y) :=
    (integrable_map_measure (aestronglyMeasurable_riemannianBallLog_map hpY hY) hY).mpr
      (integrable_riemannianBallLog_of_mem_selfComparisonDomain hpY hY)
  ext i j
  have hfi : Integrable (fun x : M ↦ b.repr (riemannianBallLog I M p x) i) (P.map X) := by
    simpa only [Function.comp_def, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply] using
      (innerSL ℝ (b i)).integrable_comp hfX
  have hgj : Integrable (fun y : M ↦ b.repr (riemannianBallLog I M p y) j) (P.map Y) := by
    simpa only [Function.comp_def, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply] using
      (innerSL ℝ (b j)).integrable_comp hfY
  have hmul := hindep.integral_bilin_comp_comp hX hY hfi hgj (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at hmul
  simp [riemannianCrossCovMatrix_apply, hmul]

/-- **Zero Riemannian cross-correlation matrix under stochastic independence** (§§3.2, 5). -/
theorem riemannianCrossCorrMatrix_eq_zero_of_indepFun {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hindep : IndepFun X Y P) (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    riemannianCrossCorrMatrix I M P X Y p b = 0 := by
  ext i j
  rw [riemannianCrossCorrMatrix_apply, riemannianCrossCovMatrix_eq_zero_of_indepFun hp hX hY
    hindep b]
  simp

/-- **Zero Riemannian correlation under stochastic independence** (§§1, 3.2, 5). -/
theorem rcorr_eq_zero_of_indepFun {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {X Y : α → M} {p : M}
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hindep : IndepFun X Y P) :
    rcorr I M P X Y p = 0 := by
  rw [rcorr_def, rcov_eq_zero_of_indepFun hp hX hY hindep, zero_div]

end CorrelationBounds

section VolumeNonDegeneracy

section SingletonNull

/-- On any Lindelöf $C^1$ Riemannian manifold of positive model dimension
`0 < Module.finrank ℝ E`, every singleton `{y}` has zero Riemannian volume. -/
theorem riemannianVolume_singleton_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 0 < Module.finrank ℝ E) (y : M) :
    riemannianVolume I M {y} = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hsub : ({y} : Set M) ⊆ (extChartAt I y).source :=
    Set.singleton_subset_iff.mpr (mem_extChartAt_source y)
  rw [riemannianVolume_eq_zero_iff_image_of_subset hsub (Module.finBasis ℝ E).addHaar,
    Set.image_singleton]
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  exact measure_singleton _

end SingletonNull

/-- **Strict positivity of self-covariance under `HasRiemannianDensity`**: on a compact
boundaryless Riemannian manifold of positive dimension `0 < Module.finrank ℝ E`, if `X` is `P`-a.e.
measurable under a probability measure `P`, has a law absolutely continuous with respect to
`TauCeti.riemannianVolume I M` (`HasRiemannianDensity I M P X`), and
`p ∈ selfComparisonDomain I M P X`, then `0 < rcov I M P X X p`. -/
theorem rcov_self_pos_of_hasRiemannianDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {X : α → M} {p : M}
    (hdens : HasRiemannianDensity I M P X)
    (hp : p ∈ selfComparisonDomain I M P X) (hX : AEMeasurable X P) :
    0 < rcov I M P X X p := by
  refine lt_of_le_of_ne (rcov_self_nonneg hp hX) fun hzero ↦ ?_
  set m : TangentSpace I p := ∫ a', riemannianBallLog I M p (X a') ∂P
  have hint_zero : ∫ a, ‖riemannianBallLog I M p (X a) - m‖ ^ 2 ∂P = 0 := by
    rw [← rcov_self_eq_integral_norm_sub_mean_sq hp hX]
    exact hzero.symm
  have hpXX : p ∈ comparisonDomain I M P X X := by rwa [← selfComparisonDomain_def]
  have hint : Integrable (fun a ↦ ‖riemannianBallLog I M p (X a) - m‖ ^ 2) P := by
    have h := integrable_centered_inner_riemannianBallLog hpXX hX hX
    simpa only [real_inner_self_eq_norm_sq] using h
  have hae_norm_zero : ∀ᵐ a ∂P, ‖riemannianBallLog I M p (X a) - m‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint).mp hint_zero
  set y₀ : M := riemannianExp I M p m
  have hae_eq : ∀ᵐ a ∂P, X a ∈ ({y₀} : Set M) := by
    filter_upwards [ae_mem_eball_of_mem_selfComparisonDomain hp hX, hae_norm_zero] with a ha hsq
    have hlog : riemannianBallLog I M p (X a) = m :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [Set.mem_singleton_iff, ← riemannianExp_riemannianBallLog ha, hlog]
  have hae_map : ∀ᵐ y ∂P.map X, y ∈ ({y₀} : Set M) :=
    (ae_map_iff hX (measurableSet_singleton y₀)).mpr hae_eq
  have hcompl_zero : (P.map X) ({y₀} : Set M)ᶜ = 0 := ae_iff.mp hae_map
  have hprob_map : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsManifold I 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  have hvol_zero : riemannianVolume I M {y₀} = 0 :=
    riemannianVolume_singleton_eq_zero hdim y₀
  have hmap_zero : (P.map X) {y₀} = 0 :=
    (hasRiemannianDensity_iff P X).mp hdens hvol_zero
  have hone : (1 : ℝ≥0∞) ≤ (P.map X) {y₀} + (P.map X) ({y₀} : Set M)ᶜ := by
    rw [← hprob_map.measure_univ]
    exact measure_univ_le_add_compl _
  rw [hmap_zero, hcompl_zero, add_zero] at hone
  exact absurd hone (by norm_num)

/-- **Proposition 3.5 with non-degenerate correlation denominator under `HasRiemannianDensity`**
(Definition 3.4 & Proposition 3.5, lines 386–402): on a positive-dimensional compact boundaryless
Riemannian manifold, if `X` and `Y` satisfy `HasRiemannianDensity` and
`p ∈ comparisonDomain I M P X Y`, then the normalizing denominator of `rcorr` and
`riemannianCrossCorrMatrix` is strictly positive and `rcorr I M P X Y p ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem rcorr_mem_Icc_and_denom_pos_of_hasRiemannianDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    (hdim : 0 < Module.finrank ℝ E) {X Y : α → M} {p : M}
    (hdensX : HasRiemannianDensity I M P X) (hdensY : HasRiemannianDensity I M P Y)
    (hp : p ∈ comparisonDomain I M P X Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    0 < Real.sqrt (rcov I M P X X p) * Real.sqrt (rcov I M P Y Y p) ∧
      rcorr I M P X Y p ∈ Set.Icc (-1 : ℝ) 1 := by
  have hposX := rcov_self_pos_of_hasRiemannianDensity hdim hdensX
    (mem_selfComparisonDomain_left hp) hX
  have hposY := rcov_self_pos_of_hasRiemannianDensity hdim hdensY
    (mem_selfComparisonDomain_right hp) hY
  exact ⟨mul_pos (Real.sqrt_pos.mpr hposX) (Real.sqrt_pos.mpr hposY), rcorr_mem_Icc hp hX hY⟩

end VolumeNonDegeneracy

/-! ### 3b. Finite-Sample Centering, Cauchy–Schwarz, and `[-1, 1]` Bounds (§3.3) -/

section SampleEstimatorBounds

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Centered finite-sum identity for `sampleRcov`** (§3.3, lines 419–422): for `0 < N`,
`sampleRcov I M X Y N p` equals the average inner product of sample-centered tangent logarithms. -/
theorem sampleRcov_eq_sum_inner_sub_mean (X Y : ℕ → M) {N : ℕ} (hN : 0 < N) (p : M) :
    sampleRcov I M X Y N p =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ⟪riemannianBallLog I M p (X k) -
            (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, riemannianBallLog I M p (X j),
          riemannianBallLog I M p (Y k) -
            (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, riemannianBallLog I M p (Y j)⟫_ℝ := by
  set mX : TangentSpace I p := (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, riemannianBallLog I M p (X j)
  set mY : TangentSpace I p := (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, riemannianBallLog I M p (Y j)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp : ∀ k : ℕ,
      ⟪riemannianBallLog I M p (X k) - mX, riemannianBallLog I M p (Y k) - mY⟫_ℝ =
        (⟪riemannianBallLog I M p (X k), riemannianBallLog I M p (Y k)⟫_ℝ -
          ⟪riemannianBallLog I M p (X k), mY⟫_ℝ -
          ⟪mX, riemannianBallLog I M p (Y k)⟫_ℝ) + ⟪mX, mY⟫_ℝ := fun k ↦ by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← sum_inner, ← inner_sum]
  have hconst : ⟪∑ _k ∈ Finset.range N, mX, mY⟫_ℝ = (N : ℝ) * ⟪mX, mY⟫_ℝ := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, inner_smul_left,
      RCLike.conj_to_real]
  rw [hconst]
  have hmXmY₁ : (N : ℝ)⁻¹ * ⟪∑ k ∈ Finset.range N, riemannianBallLog I M p (X k), mY⟫_ℝ =
      ⟪mX, mY⟫_ℝ := by
    dsimp only [mX]
    rw [inner_smul_left, RCLike.conj_to_real]
  have hmXmY₂ : (N : ℝ)⁻¹ * ⟪mX, ∑ k ∈ Finset.range N, riemannianBallLog I M p (Y k)⟫_ℝ =
      ⟪mX, mY⟫_ℝ := by
    dsimp only [mY]
    rw [inner_smul_right]
  rw [sampleRcov_def]
  change _ = (N : ℝ)⁻¹ * (((∑ k ∈ Finset.range N,
      ⟪riemannianBallLog I M p (X k), riemannianBallLog I M p (Y k)⟫_ℝ) -
      ⟪∑ k ∈ Finset.range N, riemannianBallLog I M p (X k), mY⟫_ℝ -
      ⟪mX, ∑ k ∈ Finset.range N, riemannianBallLog I M p (Y k)⟫_ℝ) +
      (N : ℝ) * ⟪mX, mY⟫_ℝ)
  have h1 : (N : ℝ)⁻¹ * ((N : ℝ) * ⟪mX, mY⟫_ℝ) = ⟪mX, mY⟫_ℝ := inv_mul_cancel_left₀ hN_ne _
  linarith [hmXmY₁, hmXmY₂, h1]

/-- **Nonnegativity of sample self-covariance** (§3.3, lines 419–430). -/
theorem sampleRcov_self_nonneg (X : ℕ → M) (N : ℕ) (p : M) :
    0 ≤ sampleRcov I M X X N p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sampleRcov_def]
  · rw [sampleRcov_eq_sum_inner_sub_mean X X hN p]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun k _ ↦ ?_)
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- **Finite-sample Cauchy–Schwarz inequality for `sampleRcov`** (§3.3, lines 428–430). -/
theorem sampleRcov_sq_le_mul_sampleRcov_self (X Y : ℕ → M) (N : ℕ) (p : M) :
    (sampleRcov I M X Y N p) ^ 2 ≤ sampleRcov I M X X N p * sampleRcov I M Y Y N p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sampleRcov_def]
  · set u : ℕ → TangentSpace I p := fun k ↦
      riemannianBallLog I M p (X k) -
        (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, riemannianBallLog I M p (X j)
    set v : ℕ → TangentSpace I p := fun k ↦
      riemannianBallLog I M p (Y k) -
        (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, riemannianBallLog I M p (Y j)
    have hquad : ∀ t : ℝ,
        0 ≤ sampleRcov I M X X N p - 2 * t * sampleRcov I M X Y N p +
          t ^ 2 * sampleRcov I M Y Y N p := fun t ↦ by
      have h0 : 0 ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖u k - t • v k‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hexp : ∀ k : ℕ, ‖u k - t • v k‖ ^ 2 =
          (⟪u k, u k⟫_ℝ - 2 * t * ⟪u k, v k⟫_ℝ) + t ^ 2 * ⟪v k, v k⟫_ℝ := fun k ↦ by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
      rw [mul_add, mul_sub, mul_left_comm (N : ℝ)⁻¹ (2 * t),
        mul_left_comm (N : ℝ)⁻¹ (t ^ 2)] at h0
      rw [sampleRcov_eq_sum_inner_sub_mean X X hN p,
        sampleRcov_eq_sum_inner_sub_mean X Y hN p,
        sampleRcov_eq_sum_inner_sub_mean Y Y hN p]
      exact h0
    have hYY_nn : 0 ≤ sampleRcov I M Y Y N p := sampleRcov_self_nonneg Y N p
    rcases eq_or_lt_of_le hYY_nn with hYY0 | hYY_pos
    · rw [← hYY0, mul_zero]
      have hXY0 : sampleRcov I M X Y N p = 0 := by
        by_contra hne
        have htest := hquad ((sampleRcov I M X X N p + 1) / (2 * sampleRcov I M X Y N p))
        rw [← hYY0, mul_zero, add_zero] at htest
        have hmul :
            2 * ((sampleRcov I M X X N p + 1) / (2 * sampleRcov I M X Y N p)) *
              sampleRcov I M X Y N p = sampleRcov I M X X N p + 1 := by
          field_simp
        linarith
      rw [hXY0]
      norm_num
    · have htest := hquad (sampleRcov I M X Y N p / sampleRcov I M Y Y N p)
      have hmul := mul_nonneg hYY_pos.le htest
      have hsimp : sampleRcov I M Y Y N p *
          (sampleRcov I M X X N p -
            2 * (sampleRcov I M X Y N p / sampleRcov I M Y Y N p) * sampleRcov I M X Y N p +
            (sampleRcov I M X Y N p / sampleRcov I M Y Y N p) ^ 2 * sampleRcov I M Y Y N p) =
          sampleRcov I M X X N p * sampleRcov I M Y Y N p - (sampleRcov I M X Y N p) ^ 2 := by
        have hne : sampleRcov I M Y Y N p ≠ 0 := hYY_pos.ne'
        field_simp
        ring
      linarith

/-- **Finite-sample `[-1, 1]` range bound for `sampleRcorr`** (§3.3, lines 427–430). -/
theorem sampleRcorr_mem_Icc (X Y : ℕ → M) (N : ℕ) (p : M) :
    sampleRcorr I M X Y N p ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ?_
  rw [sampleRcorr_def, abs_div]
  set D : ℝ := Real.sqrt (sampleRcov I M X X N p) * Real.sqrt (sampleRcov I M Y Y N p)
  have hD_nn : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hD_nn]
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0, div_zero]
    norm_num
  · refine (div_le_one hD_pos).mpr ?_
    have hX0 : 0 ≤ sampleRcov I M X X N p := sampleRcov_self_nonneg X N p
    dsimp only [D]
    rw [← Real.sqrt_mul hX0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sampleRcov_sq_le_mul_sampleRcov_self X Y N p)

end SampleEstimatorBounds

/-! ### 4. Continuity, Extrema, and Boundedness of the $r$-th Fréchet Power -/

section FrechetExtrema

variable
  {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [CompactSpace M]

private theorem integrable_dist_rpow_of_compact {Q : Measure M} [IsFiniteMeasure Q]
    {r : ℝ} (hr : 0 < r) (p : M) :
    Integrable (fun x : M ↦ dist p x ^ r) Q := by
  have hcont : Continuous (fun x : M ↦ dist p x ^ r) :=
    (continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr hr.le
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

/-- **Lemma 4.1 (Continuity of the $r$-th Fréchet power function, lines 451–453 & Appendix A.3)**:
on a compact pseudometric space `M`, for any `M`-valued `P`-a.e. measurable random variable `X` on
a probability space `(α, P)` and every exponent `r > 0`,
`fun p : M ↦ (TauCeti.frechetPower (ENNReal.ofReal r) (P.map X) p).toReal` is continuous on `M`. -/
theorem continuous_toReal_frechetPower {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X : α → M} (hX : AEMeasurable X P)
    {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hf_cont : Continuous (fun z : M × M ↦ dist z.1 z.2 ^ r) :=
    (continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr hr.le
  have hf_uc : UniformContinuous (fun z : M × M ↦ dist z.1 z.2 ^ r) :=
    CompactSpace.uniformContinuous_of_continuous hf_cont
  rw [Metric.continuous_iff]
  intro p ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := (Metric.uniformContinuous_iff.mp hf_uc) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun q hqp ↦ ?_⟩
  have hpoint : ∀ x : M, |dist q x ^ r - dist p x ^ r| < ε / 2 := by
    intro x
    have hdist : dist (q, x) (p, x) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hqp
    simpa only [Real.dist_eq] using hδ_bound hdist
  have hint_q : Integrable (fun x : M ↦ dist q x ^ r) (P.map X) :=
    integrable_dist_rpow_of_compact hr q
  have hint_p : Integrable (fun x : M ↦ dist p x ^ r) (P.map X) :=
    integrable_dist_rpow_of_compact hr p
  have hint_diff : Integrable (fun x : M ↦ dist q x ^ r - dist p x ^ r) (P.map X) :=
    hint_q.sub hint_p
  have hint_abs : Integrable (fun x : M ↦ |dist q x ^ r - dist p x ^ r|) (P.map X) :=
    hint_diff.norm
  rw [Real.dist_eq,
    frechetPower_toReal_eq_integral_dist_rpow hr.le q,
    frechetPower_toReal_eq_integral_dist_rpow hr.le p,
    ← integral_sub hint_q hint_p]
  calc |∫ x, (dist q x ^ r - dist p x ^ r) ∂(P.map X)|
      ≤ ∫ x, |dist q x ^ r - dist p x ^ r| ∂(P.map X) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x : M ↦ dist q x ^ r - dist p x ^ r)
    _ ≤ ∫ _, (ε / 2) ∂(P.map X) :=
        integral_mono hint_abs (integrable_const _) fun x ↦ (hpoint x).le
    _ = ε / 2 := by
        rw [integral_const, probReal_univ, one_smul]
    _ < ε := half_lt_self hε

/-- **Lemma 4.1 (Continuity, attainment of minimum and maximum, and boundedness of the $r$-th
Fréchet power, lines 451–459 & Appendix A.3)**: on a compact connected pseudometric space `M`
(including every compact connected Riemannian manifold), for any `M`-valued `P`-a.e. measurable
random variable `X` on a probability space `(α, P)` and every exponent `r > 0`,
`fun p : M ↦ (TauCeti.frechetPower (ENNReal.ofReal r) (P.map X) p).toReal` is continuous, attains
both a global minimum and a global maximum on `M`, and has bounded range below and above. -/
theorem exists_isMin_and_isMax_frechetPower [ConnectedSpace M]
    {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {X : α → M} (hX : AEMeasurable X P)
    {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal) ∧
      ((∃ p_min : M, IsMinOn
          (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal) Set.univ p_min) ∧
        (∃ p_max : M, IsMaxOn
          (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal) Set.univ p_max)) ∧
      (BddBelow (Set.range
          (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal)) ∧
        BddAbove (Set.range
          (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal))) := by
  have hcont : Continuous (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal) :=
    continuous_toReal_frechetPower hX hr
  have : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨p_min, -, hp_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨p_max, -, hp_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hbdd_below :
      BddBelow (Set.range (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hcont).bddBelow
  have hbdd_above :
      BddAbove (Set.range (fun p : M ↦ (frechetPower (ENNReal.ofReal r) (P.map X) p).toReal)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hcont).bddAbove
  exact ⟨hcont, ⟨⟨p_min, hp_min⟩, ⟨p_max, hp_max⟩⟩, ⟨hbdd_below, hbdd_above⟩⟩

end FrechetExtrema

end Papers.arxiv_2410_06164

end
