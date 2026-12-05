module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal,
   "The distance function to a finite set is a topological Morse function",
   arXiv:2407.15578 (v1), https://arxiv.org/abs/2407.15578. Original paper
   copyright (c) 2024 Charles Arnal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nearest-Point Projections, Generalized Distance Gradient, and Segment Slope Bounds

This module formalizes the metric and differential geometry of the distance function
$d_X(z) = \mathrm{infDist}(z, X)$ to a subset $X$ of a metric or real inner product space:

1. The nearest-point projection set $\Pi_X(z)$
   (`Papers.arxiv_2407_15578.TopologicalMorse.nearestPoints`), its compactness and finiteness
   properties, local containment and local equality of `Metric.infDist` around any point for finite
   nonempty $X$, and the Voronoi inner-product characterization when $\Pi_X(z) = X$.
2. The metric projection $\sigma_X(z)$ onto the closed convex hull of $\Pi_X(z)$
   (`Papers.arxiv_2407_15578.TopologicalMorse.convNearestProj`), Lieutier's generalized gradient
   $\nabla d_X(z)$ (`Papers.arxiv_2407_15578.TopologicalMorse.distGenGrad`), differential critical
   points and values (`Papers.arxiv_2407_15578.TopologicalMorse.IsDiffCriticalPoint`,
   `Papers.arxiv_2407_15578.TopologicalMorse.IsDiffCriticalValue`), and their convex-hull
   characterization $z \in X \cup \mathrm{Conv}(\Pi_X(z))$ for finite nonempty $X$.
3. The one-dimensional directional segment lower bound
   (`TopologicalMorse.exists_mem_segment_nearestPoints_inner_le_infDist_sub`)
   bounding $d_X(p'') - d_X(p')$ from below by $\langle \|p - x\|^{-1}(p - x), p'' - p' \rangle$
   at an interior/right-endpoint point $p = (1 - t_0) p' + t_0 p''$ and $x \in \Pi_X(p)$ along any
   segment avoiding a compact nonempty set $X$.

## Main declarations

- `Papers.arxiv_2407_15578.TopologicalMorse.nearestPoints`: the set
  $\Pi_X(z) = \{x \in X : d(z, x) = d_X(z)\}$, together with `nonempty_nearestPoints_of_isCompact`,
  `nonempty_nearestPoints_of_finite`, `finite_nearestPoints`, `isCompact_nearestPoints`,
  `infDist_nearestPoints_eq`, `nearestPoints_nearestPoints`, `nearestPoints_eq_singleton_of_mem`,
  `notMem_of_nearestPoints_eq_self_of_nontrivial`, and
  `infDist_pos_of_nearestPoints_eq_self_of_nontrivial`.
- `Papers.arxiv_2407_15578.TopologicalMorse.eventually_nearestPoints_subset`,
  `Papers.arxiv_2407_15578.TopologicalMorse.eventuallyEq_infDist_nearestPoints`,
  `Papers.arxiv_2407_15578.TopologicalMorse.eventuallyEq_infDist_singleton_of_mem`: local behavior
  of $\Pi_X$ and $d_X$ for finite nonempty $X$.
- `Papers.arxiv_2407_15578.TopologicalMorse.mem_nearestPoints_iff_forall_inner_sub_le`,
  `Papers.arxiv_2407_15578.TopologicalMorse.mem_nearestPoints_iff_forall_inner_le`,
  `Papers.arxiv_2407_15578.TopologicalMorse.inner_nonneg_of_mem_nearestPoints_of_mem_convexHull`:
  Voronoi inner-product characterizations when $\Pi_X(z) = X$.
- `Papers.arxiv_2407_15578.TopologicalMorse.convNearestProj`: metric projection $\sigma_X(z)$ of
  $z$ onto the closed convex hull of $\Pi_X(z)$, characterized via `convNearestProj_mem_convexHull`,
  `inner_sub_convNearestProj_le_zero`, `eq_convNearestProj_iff`, and
  `convNearestProj_eq_self_iff`.
- `Papers.arxiv_2407_15578.TopologicalMorse.distGenGrad`: generalized gradient $\nabla d_X(z)$ of
  the distance function.
- `Papers.arxiv_2407_15578.TopologicalMorse.IsDiffCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsDiffCriticalValue`: differential critical points and
  critical values of $d_X$, characterized via `isDiffCriticalPoint_iff` and
  `isDiffCriticalPoint_iff_of_notMem`.
- `Papers.arxiv_2407_15578.TopologicalMorse.exists_mem_segment_nearestPoints_inner_le_infDist_sub`:
  directional segment lower bound for `Metric.infDist` to a compact nonempty set.

## Source correspondence

- `arXiv:2407.15578v1`, Section 1 (lines 103–110, 151–152) and Section 2 (Theorem 1.2,
  Proposition 2.1, Proposition 2.2, Equation (4), lines 193–201, 263–306, 383–395).
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### Nearest-Point Projection Set $\Pi_X(z)$ -/

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- The set $\Pi_X(z) = \{x \in X : d(z, x) = d_X(z)\}$ of nearest-point projections of $z$
onto $X$. -/
def nearestPoints (X : Set E) (z : E) : Set E :=
  {x ∈ X | dist z x = Metric.infDist z X}

theorem nearestPoints_def (X : Set E) (z : E) :
    nearestPoints X z = {x ∈ X | dist z x = Metric.infDist z X} := by
  rfl

@[simp, grind =]
theorem mem_nearestPoints_iff {X : Set E} {z x : E} :
    x ∈ nearestPoints X z ↔ x ∈ X ∧ dist z x = Metric.infDist z X := by
  rfl

/-- Every nearest point of $z$ in $X$ belongs to $X$. -/
theorem nearestPoints_subset (X : Set E) (z : E) : nearestPoints X z ⊆ X := by
  exact Set.sep_subset X _

/-- If $X$ is compact and nonempty, then $\Pi_X(z)$ is nonempty for every $z$. -/
theorem nonempty_nearestPoints_of_isCompact {X : Set E} (hX : IsCompact X) (hne : X.Nonempty)
    (z : E) : (nearestPoints X z).Nonempty := by
  obtain ⟨x, hx, hdist⟩ := hX.exists_infDist_eq_dist hne z
  exact ⟨x, mem_nearestPoints_iff.mpr ⟨hx, hdist.symm⟩⟩

/-- If $X$ is finite and nonempty, then $\Pi_X(z)$ is nonempty for every $z$. -/
theorem nonempty_nearestPoints_of_finite {X : Set E} (hX : X.Finite) (hne : X.Nonempty) (z : E) :
    (nearestPoints X z).Nonempty :=
  nonempty_nearestPoints_of_isCompact hX.isCompact hne z

/-- If $X$ is finite, then $\Pi_X(z)$ is finite for every $z$. -/
theorem finite_nearestPoints {X : Set E} (hX : X.Finite) (z : E) : (nearestPoints X z).Finite :=
  hX.subset (nearestPoints_subset X z)

/-- If $X$ is compact, then $\Pi_X(z)$ is compact for every $z$. -/
theorem isCompact_nearestPoints {X : Set E} (hX : IsCompact X) (z : E) :
    IsCompact (nearestPoints X z) := by
  have hEq : nearestPoints X z = X ∩ {x | dist z x = Metric.infDist z X} := rfl
  rw [hEq]
  exact hX.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)

/-- If $X$ is compact and nonempty, the distance from $z$ to $\Pi_X(z)$ equals the distance from
$z$ to $X$. -/
theorem infDist_nearestPoints_eq {X : Set E} (hX : IsCompact X) (hne : X.Nonempty) (z : E) :
    Metric.infDist z (nearestPoints X z) = Metric.infDist z X := by
  obtain ⟨x, hx⟩ := nonempty_nearestPoints_of_isCompact hX hne z
  apply le_antisymm
  · exact (mem_nearestPoints_iff.mp hx).2 ▸ Metric.infDist_le_dist_of_mem hx
  · exact Metric.infDist_le_infDist_of_subset (nearestPoints_subset X z) ⟨x, hx⟩

/-- Taking nearest points at $z$ is idempotent: $\Pi_{\Pi_X(z)}(z) = \Pi_X(z)$. -/
@[simp]
theorem nearestPoints_nearestPoints (X : Set E) (z : E) :
    nearestPoints (nearestPoints X z) z = nearestPoints X z := by
  rcases (nearestPoints X z).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp, nearestPoints_def]
  · have hinf : Metric.infDist z (nearestPoints X z) = Metric.infDist z X := by
      apply le_antisymm
      · exact (mem_nearestPoints_iff.mp hx₀).2 ▸ Metric.infDist_le_dist_of_mem hx₀
      · exact Metric.infDist_le_infDist_of_subset (nearestPoints_subset X z) ⟨x₀, hx₀⟩
    ext x
    simp only [mem_nearestPoints_iff, hinf, and_assoc, and_self]

end PseudoMetricSpace

section MetricSpace

variable {E : Type*} [MetricSpace E]

/-- In a metric space, the nearest-point set of any $x \in X$ in $X$ is the singleton $\{x\}$. -/
theorem nearestPoints_eq_singleton_of_mem {X : Set E} {x : E} (hx : x ∈ X) :
    nearestPoints X x = {x} := by
  ext y
  rw [mem_nearestPoints_iff, Set.mem_singleton_iff, Metric.infDist_zero_of_mem hx, dist_eq_zero]
  exact ⟨fun hy ↦ hy.2.symm, fun hy ↦ ⟨hy ▸ hx, hy.symm⟩⟩

/-- If $\Pi_X(z) = X$ and $X$ contains at least two distinct points, then $z \notin X$. -/
theorem notMem_of_nearestPoints_eq_self_of_nontrivial {X : Set E} {z : E}
    (hproj : nearestPoints X z = X) (hX : X.Nontrivial) : z ∉ X := by
  intro hz
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hX
  have hsing : X = {z} := hproj.symm.trans (nearestPoints_eq_singleton_of_mem hz)
  rw [hsing, Set.mem_singleton_iff] at hx₁ hx₂
  exact hne (hx₁.trans hx₂.symm)

/-- If $\Pi_X(z) = X$ and $X$ contains at least two distinct points, then $d_X(z) > 0$. -/
theorem infDist_pos_of_nearestPoints_eq_self_of_nontrivial {X : Set E} {z : E}
    (hproj : nearestPoints X z = X) (hX : X.Nontrivial) : 0 < Metric.infDist z X := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hX
  rw [← hproj, mem_nearestPoints_iff] at hx₁ hx₂
  refine lt_of_le_of_ne Metric.infDist_nonneg fun hzero ↦ hne ?_
  have hz₁ : z = x₁ := dist_eq_zero.mp (hx₁.2.trans hzero.symm)
  have hz₂ : z = x₂ := dist_eq_zero.mp (hx₂.2.trans hzero.symm)
  exact hz₁.symm.trans hz₂

/-- For a finite nonempty set $X$, the nearest-point map is locally upper semicontinuous at $z$:
for all $p$ sufficiently close to $z$, $\Pi_X(p) \subseteq \Pi_X(z)$. -/
theorem eventually_nearestPoints_subset {X : Set E} (hX : X.Finite) (hne : X.Nonempty) (z : E) :
    ∀ᶠ p in 𝓝 z, nearestPoints X p ⊆ nearestPoints X z := by
  obtain ⟨x₀, hx₀⟩ := nonempty_nearestPoints_of_finite hX hne z
  rw [mem_nearestPoints_iff] at hx₀
  have hlt : ∀ y ∈ X \ nearestPoints X z, ∀ᶠ p in 𝓝 z, dist p x₀ < dist p y := by
    intro y hy
    have hzy : dist z x₀ < dist z y := by
      rw [hx₀.2]
      exact lt_of_le_of_ne (Metric.infDist_le_dist_of_mem hy.1) fun hEq ↦
        hy.2 (mem_nearestPoints_iff.mpr ⟨hy.1, hEq.symm⟩)
    exact (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).mem_nhds hzy
  filter_upwards [(Filter.eventually_all_finite hX.sdiff).mpr hlt] with p hp y hy
  rw [mem_nearestPoints_iff] at hy
  by_contra hyz
  exact (hp y ⟨hy.1, hyz⟩).not_ge (hy.2.symm ▸ Metric.infDist_le_dist_of_mem hx₀.1)

/-- For a finite nonempty set $X$, the distance functions $d_X$ and $d_{\Pi_X(z)}$ coincide on a
neighborhood of $z$. -/
theorem eventuallyEq_infDist_nearestPoints {X : Set E} (hX : X.Finite) (hne : X.Nonempty)
    (z : E) :
    (fun p ↦ Metric.infDist p X) =ᶠ[𝓝 z] (fun p ↦ Metric.infDist p (nearestPoints X z)) := by
  filter_upwards [eventually_nearestPoints_subset hX hne z] with p hp
  obtain ⟨x, hx⟩ := nonempty_nearestPoints_of_finite hX hne p
  have hxz : x ∈ nearestPoints X z := hp hx
  apply le_antisymm
  · exact Metric.infDist_le_infDist_of_subset (nearestPoints_subset X z) ⟨x, hxz⟩
  · exact (mem_nearestPoints_iff.mp hx).2 ▸ Metric.infDist_le_dist_of_mem hxz

/-- For a finite set $X$ and $x \in X$, the distance function $d_X$ coincides with $p \mapsto
d(p, x)$ on a neighborhood of $x$. -/
theorem eventuallyEq_infDist_singleton_of_mem {X : Set E} {x : E} (hX : X.Finite) (hx : x ∈ X) :
    (fun p ↦ Metric.infDist p X) =ᶠ[𝓝 x] (fun p ↦ dist p x) :=
  (eventuallyEq_infDist_nearestPoints hX ⟨x, hx⟩ x).trans <| by
    simp [nearestPoints_eq_singleton_of_mem hx]

end MetricSpace

/-! ### Voronoi Inner-Product Characterizations on Equidistant Spheres -/

section InnerProductVoronoi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When all points of $X$ are equidistant from $z$ ($\Pi_X(z) = X$), a point $x \in X$ belongs to
$\Pi_X(p)$ if and only if $x - z$ maximizes the inner product with $p - z$ over $X$. -/
theorem mem_nearestPoints_iff_forall_inner_sub_le {X : Set E} {z p x : E}
    (hproj : nearestPoints X z = X) (hx : x ∈ X) :
    x ∈ nearestPoints X p ↔ ∀ x' ∈ X, ⟪p - z, x' - z⟫_ℝ ≤ ⟪p - z, x - z⟫_ℝ := by
  have hx_proj : x ∈ nearestPoints X z := hproj.symm ▸ hx
  have hnorm_x : ‖x - z‖ = Metric.infDist z X := by
    rw [← dist_eq_norm, dist_comm]
    exact (mem_nearestPoints_iff.mp hx_proj).2
  rw [mem_nearestPoints_iff, and_iff_right hx]
  have hle_iff : dist p x = Metric.infDist p X ↔ ∀ x' ∈ X, dist p x ≤ dist p x' := by
    constructor
    · intro hEq x' hx'
      exact hEq ▸ Metric.infDist_le_dist_of_mem hx'
    · intro hall
      exact le_antisymm ((Metric.le_infDist ⟨x, hx⟩).mpr hall) (Metric.infDist_le_dist_of_mem hx)
  rw [hle_iff]
  refine forall₂_congr fun x' hx' ↦ ?_
  have hx'_proj : x' ∈ nearestPoints X z := hproj.symm ▸ hx'
  have hnorm_x' : ‖x' - z‖ = Metric.infDist z X := by
    rw [← dist_eq_norm, dist_comm]
    exact (mem_nearestPoints_iff.mp hx'_proj).2
  have hsq : dist p x ≤ dist p x' ↔ ‖(p - z) - (x - z)‖ ^ 2 ≤ ‖(p - z) - (x' - z)‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show p - x = (p - z) - (x - z) by abel,
      show p - x' = (p - z) - (x' - z) by abel]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq, norm_sub_sq_real (p - z) (x - z), norm_sub_sq_real (p - z) (x' - z), hnorm_x, hnorm_x']
  constructor <;> intro h <;> linarith

/-- Centered ($z = 0$) Voronoi characterization: when $\Pi_X(0) = X$, a point $x \in X$ belongs to
$\Pi_X(p)$ if and only if $\langle p, x' \rangle \le \langle p, x \rangle$ for all $x' \in X$. -/
theorem mem_nearestPoints_iff_forall_inner_le {X : Set E} {p x : E}
    (hproj : nearestPoints X 0 = X) (hx : x ∈ X) :
    x ∈ nearestPoints X p ↔ ∀ x' ∈ X, ⟪p, x'⟫_ℝ ≤ ⟪p, x⟫_ℝ := by
  simpa using mem_nearestPoints_iff_forall_inner_sub_le hproj hx

/-- When $\Pi_X(z) = X$ and $z \in \mathrm{Conv}(X)$, every nearest point $x \in \Pi_X(p)$
satisfies $0 \le \langle p - z, x - z \rangle$. -/
theorem inner_nonneg_of_mem_nearestPoints_of_mem_convexHull {X : Set E} {z p x : E}
    (hproj : nearestPoints X z = X) (hz : z ∈ convexHull ℝ X) (hx : x ∈ nearestPoints X p) :
    0 ≤ ⟪p - z, x - z⟫_ℝ := by
  have hxX : x ∈ X := (mem_nearestPoints_iff.mp hx).1
  have hall := (mem_nearestPoints_iff_forall_inner_sub_le hproj hxX).mp hx
  let H : Set E := {y : E | ⟪p - z, y - z⟫_ℝ ≤ ⟪p - z, x - z⟫_ℝ}
  have hconv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    change ⟪p - z, (a • y₁ + b • y₂) - z⟫_ℝ ≤ ⟪p - z, x - z⟫_ℝ
    have hsub : (a • y₁ + b • y₂) - z = a • (y₁ - z) + b • (y₂ - z) := by
      calc
        (a • y₁ + b • y₂) - z = a • y₁ + b • y₂ - (a + b) • z := by rw [hab, one_smul]
        _ = a • (y₁ - z) + b • (y₂ - z) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hy₁' : ⟪p - z, y₁ - z⟫_ℝ ≤ ⟪p - z, x - z⟫_ℝ := hy₁
    have hy₂' : ⟪p - z, y₂ - z⟫_ℝ ≤ ⟪p - z, x - z⟫_ℝ := hy₂
    calc
      a * ⟪p - z, y₁ - z⟫_ℝ + b * ⟪p - z, y₂ - z⟫_ℝ
        ≤ a * ⟪p - z, x - z⟫_ℝ + b * ⟪p - z, x - z⟫_ℝ := by gcongr
      _ = (a + b) * ⟪p - z, x - z⟫_ℝ := by ring
      _ = ⟪p - z, x - z⟫_ℝ := by rw [hab, one_mul]
  have hXH : X ⊆ H := fun x' hx' ↦ hall x' hx'
  have hzH : z ∈ H := convexHull_min hXH hconv hz
  simpa [H] using hzH

/-- For a finite set $X$, the convex hull $\mathrm{Conv}(\Pi_X(z))$ is closed, so its closure
equals $\mathrm{Conv}(\Pi_X(z))$ itself. -/
theorem closure_convexHull_nearestPoints_eq {X : Set E} (hX : X.Finite) (z : E) :
    closure (convexHull ℝ (nearestPoints X z)) = convexHull ℝ (nearestPoints X z) :=
  ((finite_nearestPoints hX z).isCompact_convexHull ℝ).isClosed.closure_eq

end InnerProductVoronoi

/-! ### Convex-Hull Metric Projection $\sigma_X(z)$ and Generalized Gradient $\nabla d_X(z)$ -/

section GeneralizedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exists_norm_eq_iInf_closure_convexHull_nearestPoints {X : Set E} {z : E}
    (hnp : (nearestPoints X z).Nonempty) :
    ∃ s ∈ closure (convexHull ℝ (nearestPoints X z)),
      ‖z - s‖ = ⨅ w : closure (convexHull ℝ (nearestPoints X z)), ‖z - w‖ :=
  exists_norm_eq_iInf_of_complete_convex
    ((hnp.mono (subset_convexHull ℝ (nearestPoints X z))).closure)
    isClosed_closure.isComplete
    (convex_convexHull ℝ (nearestPoints X z)).closure
    z

/-- The metric projection $\sigma_X(z)$ of $z$ onto the closed convex hull of $\Pi_X(z)$
(returning $z$ in the degenerate case $\Pi_X(z) = \emptyset$). When $X$ is finite and nonempty,
$\overline{\mathrm{Conv}(\Pi_X(z))} = \mathrm{Conv}(\Pi_X(z))$. -/
noncomputable def convNearestProj (X : Set E) (z : E) : E := by
  classical
  exact if hnp : (nearestPoints X z).Nonempty then
    (exists_norm_eq_iInf_closure_convexHull_nearestPoints hnp).choose
  else
    z

/-- When $\Pi_X(z) = \emptyset$, $\sigma_X(z)$ returns $z$. -/
theorem convNearestProj_of_nearestPoints_eq_empty {X : Set E} {z : E}
    (hemp : nearestPoints X z = ∅) : convNearestProj X z = z := by
  classical
  have hnot : ¬(nearestPoints X z).Nonempty := by simp [hemp]
  simp only [convNearestProj, hnot, ↓reduceDIte]

/-- Whenever $\Pi_X(z)$ is nonempty, $\sigma_X(z)$ belongs to
$\overline{\mathrm{Conv}(\Pi_X(z))}$. -/
theorem convNearestProj_mem_closure_convexHull_of_nonempty {X : Set E} {z : E}
    (hnp : (nearestPoints X z).Nonempty) :
    convNearestProj X z ∈ closure (convexHull ℝ (nearestPoints X z)) := by
  classical
  simp only [convNearestProj, hnp, ↓reduceDIte]
  exact (exists_norm_eq_iInf_closure_convexHull_nearestPoints hnp).choose_spec.1

/-- Whenever $\Pi_X(z)$ is nonempty, $\sigma_X(z)$ minimizes $\|z - w\|$ over
$w \in \overline{\mathrm{Conv}(\Pi_X(z))}$. -/
theorem norm_sub_convNearestProj_eq_iInf_of_nonempty {X : Set E} {z : E}
    (hnp : (nearestPoints X z).Nonempty) :
    ‖z - convNearestProj X z‖ =
      ⨅ w : closure (convexHull ℝ (nearestPoints X z)), ‖z - w‖ := by
  classical
  simp only [convNearestProj, hnp, ↓reduceDIte]
  exact (exists_norm_eq_iInf_closure_convexHull_nearestPoints hnp).choose_spec.2

/-- Variational inequality characterizing $\sigma_X(z)$ on $\overline{\mathrm{Conv}(\Pi_X(z))}$
whenever $\Pi_X(z)$ is nonempty. -/
theorem inner_sub_convNearestProj_le_zero_of_nonempty {X : Set E} {z : E}
    (hnp : (nearestPoints X z).Nonempty) :
    ∀ y ∈ closure (convexHull ℝ (nearestPoints X z)),
      ⟪z - convNearestProj X z, y - convNearestProj X z⟫_ℝ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (nearestPoints X z)).closure
    (convNearestProj_mem_closure_convexHull_of_nonempty hnp)).mp
    (norm_sub_convNearestProj_eq_iInf_of_nonempty hnp)

/-- Uniqueness and distance-minimization characterization of $\sigma_X(z)$ on
$\overline{\mathrm{Conv}(\Pi_X(z))}$ whenever $\Pi_X(z)$ is nonempty. -/
theorem eq_convNearestProj_iff_of_nonempty {X : Set E} {z s : E}
    (hnp : (nearestPoints X z).Nonempty) :
    s = convNearestProj X z ↔
      s ∈ closure (convexHull ℝ (nearestPoints X z)) ∧
        ∀ y ∈ closure (convexHull ℝ (nearestPoints X z)), ‖z - s‖ ≤ ‖z - y‖ := by
  constructor
  · rintro rfl
    refine ⟨convNearestProj_mem_closure_convexHull_of_nonempty hnp, fun y hy ↦ ?_⟩
    rw [norm_sub_convNearestProj_eq_iInf_of_nonempty hnp]
    have hbdd : BddBelow (Set.range fun w : closure (convexHull ℝ (nearestPoints X z)) ↦ ‖z - w‖) :=
      ⟨0, Set.forall_mem_range.mpr fun w ↦ norm_nonneg _⟩
    exact ciInf_le hbdd ⟨y, hy⟩
  · rintro ⟨hs_cl, hs_min⟩
    have h_iInf : ‖z - s‖ = ⨅ w : closure (convexHull ℝ (nearestPoints X z)), ‖z - w‖ := by
      have : Nonempty (closure (convexHull ℝ (nearestPoints X z))) := ⟨⟨s, hs_cl⟩⟩
      apply le_antisymm
      · exact le_ciInf fun w ↦ hs_min w.1 w.2
      · have hbdd :
            BddBelow (Set.range fun w : closure (convexHull ℝ (nearestPoints X z)) ↦ ‖z - w‖) :=
          ⟨0, Set.forall_mem_range.mpr fun w ↦ norm_nonneg _⟩
        exact ciInf_le hbdd ⟨s, hs_cl⟩
    have hs_inner : ∀ y ∈ closure (convexHull ℝ (nearestPoints X z)), ⟪z - s, y - s⟫_ℝ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero
        (convex_convexHull ℝ (nearestPoints X z)).closure hs_cl).mp h_iInf
    have hc_cl : convNearestProj X z ∈ closure (convexHull ℝ (nearestPoints X z)) :=
      convNearestProj_mem_closure_convexHull_of_nonempty hnp
    have h1 : ⟪z - s, convNearestProj X z - s⟫_ℝ ≤ 0 := hs_inner (convNearestProj X z) hc_cl
    have h2 : ⟪z - convNearestProj X z, s - convNearestProj X z⟫_ℝ ≤ 0 :=
      inner_sub_convNearestProj_le_zero_of_nonempty hnp s hs_cl
    have hnorm_sq : ‖s - convNearestProj X z‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hdecomp :
          ⟪s - convNearestProj X z, s - convNearestProj X z⟫_ℝ =
            ⟪z - convNearestProj X z, s - convNearestProj X z⟫_ℝ +
              ⟪z - s, convNearestProj X z - s⟫_ℝ := by
        rw [show convNearestProj X z - s = -(s - convNearestProj X z) by abel,
          inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
        congr 1
        abel
      linarith
    have hnorm_le : ‖s - convNearestProj X z‖ ≤ 0 := by
      nlinarith [norm_nonneg (s - convNearestProj X z)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_le)

/-- For finite nonempty $X$, $\sigma_X(z)$ belongs to $\mathrm{Conv}(\Pi_X(z))$. -/
theorem convNearestProj_mem_convexHull {X : Set E} (hX : X.Finite) (hne : X.Nonempty) (z : E) :
    convNearestProj X z ∈ convexHull ℝ (nearestPoints X z) := by
  rw [← closure_convexHull_nearestPoints_eq hX z]
  exact convNearestProj_mem_closure_convexHull_of_nonempty
    (nonempty_nearestPoints_of_finite hX hne z)

/-- Variational inequality characterizing $\sigma_X(z)$ on $\mathrm{Conv}(\Pi_X(z))$ for finite
nonempty $X$. -/
theorem inner_sub_convNearestProj_le_zero {X : Set E} (hX : X.Finite) (hne : X.Nonempty) (z : E) :
    ∀ y ∈ convexHull ℝ (nearestPoints X z),
      ⟪z - convNearestProj X z, y - convNearestProj X z⟫_ℝ ≤ 0 := by
  rw [← closure_convexHull_nearestPoints_eq hX z]
  exact inner_sub_convNearestProj_le_zero_of_nonempty (nonempty_nearestPoints_of_finite hX hne z)

/-- Uniqueness and distance-minimization characterization of $\sigma_X(z)$ on
$\mathrm{Conv}(\Pi_X(z))$ for finite nonempty $X$. -/
theorem eq_convNearestProj_iff {X : Set E} {z s : E} (hX : X.Finite) (hne : X.Nonempty) :
    s = convNearestProj X z ↔
      s ∈ convexHull ℝ (nearestPoints X z) ∧
        ∀ y ∈ convexHull ℝ (nearestPoints X z), ‖z - s‖ ≤ ‖z - y‖ := by
  rw [eq_convNearestProj_iff_of_nonempty (nonempty_nearestPoints_of_finite hX hne z),
    closure_convexHull_nearestPoints_eq hX z]

/-- For finite nonempty $X$, $\sigma_X(z) = z$ if and only if $z \in \mathrm{Conv}(\Pi_X(z))$. -/
theorem convNearestProj_eq_self_iff {X : Set E} {z : E} (hX : X.Finite) (hne : X.Nonempty) :
    convNearestProj X z = z ↔ z ∈ convexHull ℝ (nearestPoints X z) := by
  rw [eq_comm, eq_convNearestProj_iff hX hne]
  exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun y ↦ imp_intro (by simp)⟩⟩

/-- Lieutier's generalized gradient $\nabla d_X(z)$ of the distance function $d_X$, equal to $0$
for $z \in X$ and to $d_X(z)^{-1} (z - \sigma_X(z))$ for $z \notin X$. -/
noncomputable def distGenGrad (X : Set E) (z : E) : E := by
  classical
  exact if z ∈ X then 0 else (Metric.infDist z X)⁻¹ • (z - convNearestProj X z)

theorem distGenGrad_def (X : Set E) (z : E) [Decidable (z ∈ X)] :
    distGenGrad X z = if z ∈ X then 0 else (Metric.infDist z X)⁻¹ • (z - convNearestProj X z) := by
  classical
  simp only [distGenGrad]
  split_ifs <;> rfl

@[simp, grind =]
theorem distGenGrad_of_mem {X : Set E} {z : E} (hz : z ∈ X) : distGenGrad X z = 0 := by
  classical
  simp only [distGenGrad, hz, ↓reduceIte]

/-- Outside $X$, the generalized gradient of $d_X$ is $d_X(z)^{-1}(z - \sigma_X(z))$. -/
theorem distGenGrad_of_notMem {X : Set E} {z : E} (hz : z ∉ X) :
    distGenGrad X z = (Metric.infDist z X)⁻¹ • (z - convNearestProj X z) := by
  classical
  simp only [distGenGrad, hz, ↓reduceIte]

/-- A point $z$ is a differential critical point of $d_X$ if $\nabla d_X(z) = 0$. -/
def IsDiffCriticalPoint (X : Set E) (z : E) : Prop :=
  distGenGrad X z = 0

theorem isDiffCriticalPoint_def (X : Set E) (z : E) :
    IsDiffCriticalPoint X z ↔ distGenGrad X z = 0 := by
  rfl

@[simp, grind =]
theorem isDiffCriticalPoint_iff_distGenGrad_eq_zero {X : Set E} {z : E} :
    IsDiffCriticalPoint X z ↔ distGenGrad X z = 0 := by
  rfl

/-- A real number $r$ is a differential critical value of $d_X$ if $r = d_X(z)$ for some
differential critical point $z$ of $d_X$. -/
def IsDiffCriticalValue (X : Set E) (r : ℝ) : Prop :=
  ∃ z : E, IsDiffCriticalPoint X z ∧ Metric.infDist z X = r

theorem isDiffCriticalValue_def (X : Set E) (r : ℝ) :
    IsDiffCriticalValue X r ↔ ∃ z : E, IsDiffCriticalPoint X z ∧ Metric.infDist z X = r := by
  rfl

@[simp, grind =]
theorem isDiffCriticalValue_iff {X : Set E} {r : ℝ} :
    IsDiffCriticalValue X r ↔ ∃ z : E, IsDiffCriticalPoint X z ∧ Metric.infDist z X = r := by
  rfl

/-- For a finite nonempty set $X$, a point $z \notin X$ is a differential critical point of $d_X$
if and only if $z \in \mathrm{Conv}(\Pi_X(z))$. -/
theorem isDiffCriticalPoint_iff_of_notMem {X : Set E} {z : E} (hX : X.Finite) (hne : X.Nonempty)
    (hz : z ∉ X) :
    IsDiffCriticalPoint X z ↔ z ∈ convexHull ℝ (nearestPoints X z) := by
  have hpos : 0 < Metric.infDist z X := (hX.isClosed.notMem_iff_infDist_pos hne).mp hz
  rw [isDiffCriticalPoint_iff_distGenGrad_eq_zero, distGenGrad_of_notMem hz,
    smul_eq_zero_iff_right (inv_ne_zero hpos.ne'), sub_eq_zero, eq_comm,
    convNearestProj_eq_self_iff hX hne]

/-- For a finite nonempty set $X$, the differential critical points of $d_X$ are precisely the
points of $X$ together with the points $z$ satisfying $z \in \mathrm{Conv}(\Pi_X(z))$. -/
theorem isDiffCriticalPoint_iff {X : Set E} {z : E} (hX : X.Finite) (hne : X.Nonempty) :
    IsDiffCriticalPoint X z ↔ z ∈ X ∨ z ∈ convexHull ℝ (nearestPoints X z) := by
  by_cases hz : z ∈ X
  · exact ⟨imp_intro (Or.inl hz), imp_intro (by simp [hz])⟩
  · rw [isDiffCriticalPoint_iff_of_notMem hX hne hz]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hz⟩

end GeneralizedGradient

/-! ### Directional Segment Lower Bound for `Metric.infDist` -/

section SegmentLowerBound

/-- Along any closed segment $[(1 - t) p' + t p'']_{t \in [0, 1]}$ disjoint from a compact nonempty
set $X$ in a real inner product space, there exist $t_0 \in (0, 1]$ and $x \in \Pi_X(p)$ at
$p = (1 - t_0) p' + t_0 p''$ with $p \neq x$ and
$\langle \|p - x\|^{-1}(p - x), p'' - p' \rangle \le d_X(p'') - d_X(p')$. -/
theorem exists_mem_segment_nearestPoints_inner_le_infDist_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {p' p'' : E} (hX : IsCompact X) (hne : X.Nonempty)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • p' + t • p'' ∉ X) :
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1,
      ∃ x ∈ nearestPoints X ((1 - t₀) • p' + t₀ • p''),
        (1 - t₀) • p' + t₀ • p'' ≠ x ∧
          ⟪‖((1 - t₀) • p' + t₀ • p'') - x‖⁻¹ • (((1 - t₀) • p' + t₀ • p'') - x),
            p'' - p'⟫_ℝ ≤ Metric.infDist p'' X - Metric.infDist p' X := by
  let Δ : ℝ := Metric.infDist p'' X - Metric.infDist p' X
  let q : ℝ → E := fun t ↦ (1 - t) • p' + t • p''
  let h : ℝ → ℝ := fun t ↦ Metric.infDist (q t) X - Δ * t
  have h01 : h 0 = h 1 := by
    simp only [h, q, Δ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, mul_zero,
      mul_one]
    ring
  have hq_cont : Continuous q := by fun_prop
  have hh_cont : Continuous h :=
    ((Metric.continuous_infDist_pt X).comp hq_cont).sub (continuous_const.mul continuous_id)
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hh_cont.continuousOn
  let t₀ : ℝ := if t₁ = 0 then 1 else t₁
  have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 := by
    by_cases ht₁0 : t₁ = 0
    · simp [t₀, ht₁0]
    · simp only [t₀, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq ht₁0, Set.mem_Ioc]
      exact ⟨lt_of_le_of_ne ht₁_mem.1 (Ne.symm ht₁0), ht₁_mem.2⟩
  have ht₀_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t₀ ≤ h t := by
    intro t ht
    by_cases ht₁0 : t₁ = 0
    · simp only [t₀, ht₁0, ↓reduceIte, ← h01]
      exact ht₁0 ▸ ht₁_min ht
    · simp only [t₀, ht₁0, ↓reduceIte]
      exact ht₁_min ht
  let p : E := q t₀
  have hp_notMem : p ∉ X := hseg t₀ (Set.Ioc_subset_Icc_self ht₀_mem)
  obtain ⟨x, hx⟩ := nonempty_nearestPoints_of_isCompact hX hne p
  have hx_mem : x ∈ X := (mem_nearestPoints_iff.mp hx).1
  have hx_dist : dist p x = Metric.infDist p X := (mem_nearestPoints_iff.mp hx).2
  have hpne : p ≠ x := fun hEq ↦ hp_notMem (hEq ▸ hx_mem)
  have hpx_ne : p - x ≠ 0 := sub_ne_zero.mpr hpne
  have hnorm_pos : 0 < ‖p - x‖ := norm_pos_iff.mpr hpx_ne
  let g : ℝ → ℝ := fun t ↦ ‖q t - x‖ - Δ * t
  have hgt₀ : g t₀ = h t₀ := by
    simp only [g, h, p, ← dist_eq_norm, hx_dist]
  have hg_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t₀ ≤ g t := by
    intro t ht
    rw [hgt₀]
    refine (ht₀_min t ht).trans ?_
    simp only [h, g, ← dist_eq_norm]
    linarith [Metric.infDist_le_dist_of_mem (x := q t) hx_mem]
  have hqx_deriv : HasDerivAt (fun t ↦ q t - x) (p'' - p') t₀ := by
    have hq_deriv : HasDerivAt q ((-1 : ℝ) • p' + (1 : ℝ) • p'') t₀ :=
      (HasDerivAt.smul_const (HasDerivAt.const_sub 1 (hasDerivAt_id t₀)) p').add
        (HasDerivAt.smul_const (hasDerivAt_id t₀) p'')
    have hvec : (-1 : ℝ) • p' + (1 : ℝ) • p'' = p'' - p' := by
      simp [sub_eq_add_neg, add_comm]
    exact (hvec ▸ hq_deriv).sub_const x
  have hnorm_deriv : HasDerivAt (fun t ↦ ‖q t - x‖) ⟪‖p - x‖⁻¹ • (p - x), p'' - p'⟫_ℝ t₀ := by
    have hsq_deriv : HasDerivAt (fun t ↦ ‖q t - x‖ ^ 2) (2 * ⟪p - x, p'' - p'⟫_ℝ) t₀ :=
      hqx_deriv.norm_sq
    have hsqrt_deriv := hsq_deriv.sqrt (pow_ne_zero 2 hnorm_pos.ne')
    have hfun : (fun t ↦ √(‖q t - x‖ ^ 2)) = fun t ↦ ‖q t - x‖ := by
      ext t
      exact Real.sqrt_sq (norm_nonneg _)
    have hval :
        2 * ⟪p - x, p'' - p'⟫_ℝ / (2 * √(‖p - x‖ ^ 2)) =
          ⟪‖p - x‖⁻¹ • (p - x), p'' - p'⟫_ℝ := by
      rw [Real.sqrt_sq (norm_nonneg _), real_inner_smul_left]
      have hne_norm : ‖p - x‖ ≠ 0 := hnorm_pos.ne'
      field_simp [hne_norm]
    rwa [hfun, hval] at hsqrt_deriv
  have hlin_deriv : HasDerivAt (fun t ↦ Δ * t) Δ t₀ := by
    simpa using HasDerivAt.const_mul Δ (hasDerivAt_id t₀)
  have hg_deriv : HasDerivAt g (⟪‖p - x‖⁻¹ • (p - x), p'' - p'⟫_ℝ - Δ) t₀ :=
    hnorm_deriv.sub hlin_deriv
  have hleft_tendsto := (hasDerivAt_iff_tendsto_slope_left_right.mp hg_deriv).1
  have hslope_nonpos : ∀ᶠ t in 𝓝[<] t₀, slope g t₀ t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_mem.1] with t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans ht₀_mem.2⟩
    have hgt : 0 ≤ g t - g t₀ := sub_nonneg.mpr (hg_min t ht_Icc)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos hgt (sub_nonpos.mpr ht.2.le)
  have hderiv_nonpos : ⟪‖p - x‖⁻¹ • (p - x), p'' - p'⟫_ℝ - Δ ≤ 0 :=
    le_of_tendsto hleft_tendsto hslope_nonpos
  exact ⟨t₀, ht₀_mem, x, hx, hpne, sub_nonpos.mp hderiv_nonpos⟩

end SegmentLowerBound

end Papers.arxiv_2407_15578.TopologicalMorse
