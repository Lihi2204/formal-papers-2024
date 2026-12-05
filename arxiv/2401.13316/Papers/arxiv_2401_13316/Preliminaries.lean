module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-wen Zhou, Ling-ling Liu, Chao Min,
   Yao-jia Zhang, Nan-Jing Huang, "On the supporting quasi-hyperplane and separation theorem of
   geodesic convex sets with applications on Riemannian manifolds", arXiv:2401.13316,
   https://arxiv.org/abs/2401.13316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.GeodesicConvex.MetricProjection
public import PaperLib.Geometry.Riemannian.HessianComparison
public import Mathlib.Analysis.Convex.Cone.InnerDual

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Preliminaries: Tangent Cones, Normal Cones, and Radial Interior Segments

This module formalizes the geometric definitions and radial-segment / distance-convexity
preliminaries in Section 2 of Zhou, Liu, Min, Zhang, and Huang (`arXiv:2401.13316v1`) on smooth
finite-dimensional boundaryless Riemannian manifolds using the shared geodesic-convexity,
geodesic-flow, Whitehead convexity-radius, and metric-projection infrastructure in
`PaperLib.Geometry.Riemannian.GeodesicConvex`:

1. **Interior, boundary, inverse exponential vector, radial interior directions, tangent cone,
   polar cone, and normal cone** (Definitions 2.1, 2.8, and Lemma 2.3):
   `manifoldInterior`, `manifoldBoundary`, `bundleLogVec`, `radialInteriorDirections` ($V(x)$),
   `tangentCone` ($T_C(p) = V(p) \cup \{0\}$), `polarCone` ($K^*$), and
   `normalCone` ($N_C(p) = T_C(p)^*$).
2. **Radial interior segment preservation** (`riemannianExp_smul_mem_interior_of_mem_interior`):
   inside a local convexity ball `C ∩ Metric.ball x ε`, the minimal geodesic from `x ∈ C` to
   `z ∈ interior C ∩ Metric.ball x ε` remains in `interior C` at every `s ∈ (0, 1]`.
3. **Geodesic convexity of distance on normal balls under nonpositive sectional curvature**
   (Lemma 2.6, `\label{p2.3}`): `isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos`.

## Main declarations

* `Papers.«arxiv-2401.13316».manifoldInterior`, `Papers.«arxiv-2401.13316».manifoldBoundary`
* `Papers.«arxiv-2401.13316».bundleLogVec`,
  `Papers.«arxiv-2401.13316».radialInteriorDirections`,
  `Papers.«arxiv-2401.13316».tangentCone`, `Papers.«arxiv-2401.13316».polarCone`,
  `Papers.«arxiv-2401.13316».normalCone`
* `Papers.«arxiv-2401.13316».riemannianExp_smul_mem_interior_of_mem_interior`
* `Papers.«arxiv-2401.13316».isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos`

## Source correspondence

* `main.tex` (`arXiv:2401.13316v1`), Section 2:
  * Definition 2.1: `manifoldInterior`, `manifoldBoundary`
  * Definition 2.2, Definition 2.3, Lemma 2.1 (`\label{l2.1}`),
    Definitions 2.4–2.7 (`\label{rodf1}`), Lemma 2.2, Lemma 2.3 (`\label{roth1}`):
    `TauCeti.Manifold.riemannianExp`, `GeodesicConvex.geodesicFlow`,
    `GeodesicConvex.tendsto_bundleLog_of_mem_geodesicLogDomainPair`,
    `GeodesicConvex.tendsto_proj_of_tendsto_tangentBundle`,
    `GeodesicConvex.tendsto_inner_of_tendsto_totalSpace`,
    `GeodesicConvex.IsWeaklyGeodesicConvex`, `GeodesicConvex.IsGeodesicConvex`,
    `GeodesicConvex.IsStronglyGeodesicConvex`, `GeodesicConvex.convexityRadius`,
    `GeodesicConvex.IsLocallyGeodesicConvex`, `GeodesicConvex.metricProjDomain`,
    `GeodesicConvex.metricProj`
  * Definition 2.8: `radialInteriorDirections`, `tangentCone`, `polarCone`, `normalCone`
  * Definition 2.9 (`\label{d2.9}`) & Lemma 2.6 (`\label{p2.3}`):
    `GeodesicConvex.IsGeodesicConvexFunOn`,
    `isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos` (see also `DistanceConvexity.lean`
    for joint two-geodesic distance convexity).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function GeodesicConvex Manifold Metric Set TauCeti.Manifold
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2401_13316

section Definitions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **interior** $\mathrm{int}(C)$ of a subset `C ⊆ M`. -/
def manifoldInterior (C : Set M) : Set M :=
  interior C

/-- The **boundary** $\mathrm{bd}(C) := C \setminus \mathrm{int}(C)$ of a subset `C ⊆ M`. -/
def manifoldBoundary (C : Set M) : Set M :=
  C \ interior C

@[simp]
theorem manifoldInterior_eq (C : Set M) : manifoldInterior C = interior C :=
  rfl

@[simp]
theorem manifoldBoundary_eq (C : Set M) : manifoldBoundary C = C \ interior C :=
  rfl

/-- For a closed subset `C ⊆ M`, `manifoldBoundary C` coincides with `frontier C`. -/
theorem manifoldBoundary_eq_frontier {C : Set M} (hC : IsClosed C) :
    manifoldBoundary C = frontier C := by
  rw [manifoldBoundary_eq, frontier, hC.closure_eq]

variable (I) in
/-- The **set of radial interior directions** $V(x) \subseteq T_x M$ of `C ⊆ M` at `x : M`:
tangent vectors `v` for which there exists a local convexity radius `0 < ε` below
`convexityRadius I M x` and `0 < t < ε` with `exp_x (t • (v / ‖v‖)) ∈ interior C`. -/
def radialInteriorDirections (C : Set M) (x : M) : Set (TangentSpace I x) :=
  {v : TangentSpace I x |
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < convexityRadius I M x ∧
      IsStronglyGeodesicConvex I (C ∩ Metric.ball x ε) ∧
      ∃ t : ℝ, 0 < t ∧ t < ε ∧
        riemannianExp I M x ((t / ‖v‖) • v) ∈ interior C}

@[simp]
theorem mem_radialInteriorDirections_iff {C : Set M} {x : M} {v : TangentSpace I x} :
    v ∈ radialInteriorDirections I C x ↔
      ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < convexityRadius I M x ∧
        IsStronglyGeodesicConvex I (C ∩ Metric.ball x ε) ∧
        ∃ t : ℝ, 0 < t ∧ t < ε ∧
          riemannianExp I M x ((t / ‖v‖) • v) ∈ interior C :=
  Iff.rfl

variable (I) in
/-- The **tangent cone** $T_C(p) := V(p) \cup \{0\} \subseteq T_p M$ of `C ⊆ M` at `p : M`. -/
def tangentCone (C : Set M) (p : M) : Set (TangentSpace I p) :=
  radialInteriorDirections I C p ∪ {0}

@[simp]
theorem mem_tangentCone_iff {C : Set M} {p : M} {v : TangentSpace I p} :
    v ∈ tangentCone I C p ↔ v ∈ radialInteriorDirections I C p ∨ v = 0 :=
  Iff.rfl

theorem zero_mem_tangentCone (C : Set M) (p : M) :
    (0 : TangentSpace I p) ∈ tangentCone I C p :=
  Or.inr rfl

theorem radialInteriorDirections_subset_tangentCone (C : Set M) (p : M) :
    radialInteriorDirections I C p ⊆ tangentCone I C p :=
  subset_union_left

/-- The **polar cone** $K^* := \{u \in V \mid \forall v \in K,\; \langle u, v \rangle \le 0\}$
of a subset `K` of a real inner-product space. -/
def polarCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : Set V) : Set V :=
  {u : V | ∀ v ∈ K, ⟪u, v⟫_ℝ ≤ 0}

@[simp]
theorem mem_polarCone_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {u : V} :
    u ∈ polarCone K ↔ ∀ v ∈ K, ⟪u, v⟫_ℝ ≤ 0 :=
  Iff.rfl

theorem zero_mem_polarCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Set V) : (0 : V) ∈ polarCone K := by
  intro v _; simp

theorem polarCone_anti {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K₁ K₂ : Set V} (h : K₁ ⊆ K₂) : polarCone K₂ ⊆ polarCone K₁ :=
  fun _ hu v hv ↦ hu v (h hv)

theorem isClosed_polarCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : Set V) :
    IsClosed (polarCone K) := by
  have heq : polarCone K = ⋂ v ∈ K, {u : V | ⟪u, v⟫_ℝ ≤ 0} := by
    ext u; simp
  rw [heq]
  exact isClosed_biInter fun v _ ↦
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem convex_polarCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : Set V) :
    Convex ℝ (polarCone K) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb _ v hv
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  nlinarith [hu₁ v hv, hu₂ v hv]

theorem smul_mem_polarCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {u : V} (hu : u ∈ polarCone K) {c : ℝ} (hc : 0 ≤ c) :
    c • u ∈ polarCone K := by
  intro v hv
  rw [inner_smul_left, RCLike.conj_to_real]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hu v hv)

theorem polarCone_convexHull {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Set V) : polarCone (convexHull ℝ K) = polarCone K := by
  refine le_antisymm (polarCone_anti (subset_convexHull ℝ K)) fun u hu v hv ↦ ?_
  have hconv : Convex ℝ {w : V | ⟪u, w⟫_ℝ ≤ 0} := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb _
    simp only [mem_ofPred_eq] at hw₁ hw₂ ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith
  exact convexHull_min (fun w hw ↦ hu w hw) hconv hv

variable (I) in
/-- The **normal cone** $N_C(p) := T_C(p)^* \subseteq T_p M$ of `C ⊆ M` at `p : M`. -/
def normalCone (C : Set M) (p : M) : Set (TangentSpace I p) :=
  polarCone (tangentCone I C p)

@[simp]
theorem mem_normalCone_iff {C : Set M} {p : M} {u : TangentSpace I p} :
    u ∈ normalCone I C p ↔ ∀ v ∈ tangentCone I C p, ⟪u, v⟫_ℝ ≤ 0 :=
  Iff.rfl

theorem mem_normalCone_iff_forall_mem_radialInteriorDirections {C : Set M} {p : M}
    {u : TangentSpace I p} :
    u ∈ normalCone I C p ↔ ∀ v ∈ radialInteriorDirections I C p, ⟪u, v⟫_ℝ ≤ 0 := by
  refine ⟨fun hu v hv ↦ hu v (Or.inl hv), fun hu v hv ↦ ?_⟩
  rcases hv with hv | rfl
  · exact hu v hv
  · simp

theorem isClosed_normalCone (C : Set M) (p : M) : IsClosed (normalCone I C p) :=
  isClosed_polarCone _

theorem convex_normalCone (C : Set M) (p : M) : Convex ℝ (normalCone I C p) :=
  convex_polarCone _

theorem zero_mem_normalCone (C : Set M) (p : M) : (0 : TangentSpace I p) ∈ normalCone I C p :=
  zero_mem_polarCone _

theorem smul_mem_normalCone {C : Set M} {p : M} {u : TangentSpace I p}
    (hu : u ∈ normalCone I C p) {c : ℝ} (hc : 0 ≤ c) : c • u ∈ normalCone I C p :=
  smul_mem_polarCone hu hc

end Definitions

/-! ### Fibered inverse exponential map `bundleLogVec` -/

section BundleLogVec

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- Initial velocity vector $\exp_x^{-1} y \in T_x M$ of the unique minimal geodesic from `x` to
`y` for `(x, y) ∈ geodesicLogDomainPair I M` (totalized to `0` outside the normal log domain). -/
def bundleLogVec (x y : M) : TangentSpace I x := by
  classical
  exact if h : (x, y) ∈ geodesicLogDomainPair I M then
    bundleLog_proj h ▸ (bundleLog I M (x, y)).2
  else 0

/-- Total-space identity `⟨x, bundleLogVec I M x y⟩ = bundleLog I M (x, y)` on
`geodesicLogDomainPair I M`. -/
theorem totalSpace_mk_bundleLogVec {x y : M} (h : (x, y) ∈ geodesicLogDomainPair I M) :
    (TotalSpace.mk' E x (bundleLogVec I M x y) : TangentBundle I M) = bundleLog I M (x, y) := by
  classical
  dsimp [bundleLogVec]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact TotalSpace.ext (bundleLog_proj h).symm (eqRec_heq (bundleLog_proj h) _)

/-- Exponentiating `bundleLogVec I M x y` yields `y` for `(x, y) ∈ geodesicLogDomainPair I M`. -/
@[simp]
theorem riemannianExp_bundleLogVec {x y : M} (h : (x, y) ∈ geodesicLogDomainPair I M) :
    riemannianExp I M x (bundleLogVec I M x y) = y := by
  have h1 := riemannianExp_bundleLog h
  rw [← totalSpace_mk_bundleLogVec h] at h1
  exact h1

/-- `‖bundleLogVec I M x y‖ < geodesicNormalRadius I M x` on `geodesicLogDomainPair I M`. -/
theorem norm_bundleLogVec_lt_geodesicNormalRadius {x y : M}
    (h : (x, y) ∈ geodesicLogDomainPair I M) :
    ‖bundleLogVec I M x y‖ < geodesicNormalRadius I M x := by
  have hm := bundleLog_mem h
  rw [← totalSpace_mk_bundleLogVec h, mem_geodesicExpDomainBundle_iff] at hm
  exact hm

/-- `bundleLogVec I M x (exp_x v) = v` for `‖v‖ < geodesicNormalRadius I M x`. -/
@[simp]
theorem bundleLogVec_riemannianExp {x : M} {v : TangentSpace I x}
    (hv : ‖v‖ < geodesicNormalRadius I M x) :
    bundleLogVec I M x (riemannianExp I M x v) = v := by
  have hz : (TotalSpace.mk' E x v : TangentBundle I M) ∈ geodesicExpDomainBundle I M := hv
  have hpair : (x, riemannianExp I M x v) ∈ geodesicLogDomainPair I M :=
    ⟨TotalSpace.mk' E x v, hz, rfl⟩
  have h1 := totalSpace_mk_bundleLogVec hpair
  have h2 : bundleLog I M (x, riemannianExp I M x v) = TotalSpace.mk' E x v :=
    bundleLog_bundleProdExp hz
  rw [h2] at h1
  exact (TotalSpace.mk_inj (F := E)).mp h1

/-- `bundleLogVec I M x x = 0`. -/
@[simp]
theorem bundleLogVec_self (x : M) : bundleLogVec I M x x = 0 := by
  simpa using bundleLogVec_riemannianExp (I := I) (x := x) (v := 0)
    (by simpa using geodesicNormalRadius_pos x)

/-- For `(x, y) ∈ geodesicLogDomainPair I M`, `bundleLogVec I M x y = 0` iff `x = y`. -/
theorem bundleLogVec_eq_zero_iff {x y : M} (h : (x, y) ∈ geodesicLogDomainPair I M) :
    bundleLogVec I M x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ bundleLogVec_self x⟩
  have hexp := riemannianExp_bundleLogVec h
  rw [h0, riemannianExp_zero] at hexp
  exact hexp

/-- For `‖v‖ < geodesicNormalRadius I M x`, `(x, exp_x v) ∈ geodesicLogDomainPair I M`. -/
theorem mem_geodesicLogDomainPair_riemannianExp {x : M} {v : TangentSpace I x}
    (hv : ‖v‖ < geodesicNormalRadius I M x) :
    (x, riemannianExp I M x v) ∈ geodesicLogDomainPair I M :=
  ⟨TotalSpace.mk' E x v, hv, rfl⟩

/-- `‖bundleLogVec I M x y‖ = dist x y` on `geodesicLogDomainPair I M`. -/
theorem norm_bundleLogVec_eq_dist [IsRiemannianManifold I M] {x y : M}
    (h : (x, y) ∈ geodesicLogDomainPair I M) :
    ‖bundleLogVec I M x y‖ = dist x y := by
  have h1 := norm_bundleLog_eq_dist h
  rw [← totalSpace_mk_bundleLogVec h] at h1
  exact h1

/-- Sequential continuity of `y ↦ bundleLogVec I M x y` at a fixed base point `x`. -/
theorem tendsto_bundleLogVec_at_point {α : Type*} {l : Filter α} {x y₀ : M} {y : α → M}
    (h0 : (x, y₀) ∈ geodesicLogDomainPair I M) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun a ↦ bundleLogVec I M x (y a)) l (𝓝 (bundleLogVec I M x y₀)) := by
  have htot : Tendsto (fun a ↦ bundleLog I M (x, y a)) l (𝓝 (bundleLog I M (x, y₀))) :=
    tendsto_bundleLog_of_mem_geodesicLogDomainPair h0 tendsto_const_nhds hy
  have htot' : Tendsto (fun a ↦ (TotalSpace.mk' E x (bundleLogVec I M x (y a)) :
      TangentBundle I M)) l (𝓝 (TotalSpace.mk' E x (bundleLogVec I M x y₀))) := by
    rw [totalSpace_mk_bundleLogVec h0]
    refine htot.congr' ?_
    have hev : ∀ᶠ a in l, (x, y a) ∈ geodesicLogDomainPair I M :=
      (tendsto_const_nhds.prodMk_nhds hy).eventually
        ((geodesicLogDomainPair I M).isOpen.mem_nhds h0)
    filter_upwards [hev] with a ha
    exact (totalSpace_mk_bundleLogVec ha).symm
  let tr := trivializationAt E (TangentSpace I) x
  have hx_tr : x ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have htr_cont : ContinuousAt tr (TotalSpace.mk' E x (bundleLogVec I M x y₀)) :=
    tr.continuousAt (tr.mem_source.mpr hx_tr)
  have hcoord : Tendsto (fun a ↦ (tr (TotalSpace.mk' E x (bundleLogVec I M x (y a)))).2) l
      (𝓝 (tr (TotalSpace.mk' E x (bundleLogVec I M x y₀))).2) :=
    (continuous_snd.continuousAt.comp htr_cont).tendsto.comp htot'
  let e_x : TangentSpace I x ≃L[ℝ] E := tr.continuousLinearEquivAt ℝ x hx_tr
  have htr_eq : ∀ w : TangentSpace I x, (tr (TotalSpace.mk' E x w)).2 = e_x w := fun w ↦
    (congrFun (tr.continuousLinearEquivAt_apply ℝ x hx_tr) w).symm
  simp_rw [htr_eq] at hcoord
  have hback := e_x.symm.continuous.continuousAt.tendsto.comp hcoord
  rw [e_x.symm_apply_apply (bundleLogVec I M x y₀)] at hback
  exact hback.congr fun a ↦ e_x.symm_apply_apply (bundleLogVec I M x (y a))

end BundleLogVec

/-! ### Radial interior segments and distance convexity -/

section RadialSegments

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Positive scaling preserves `radialInteriorDirections I C p`. -/
theorem smul_mem_radialInteriorDirections {C : Set M} {p : M} {v : TangentSpace I p}
    (hv : v ∈ radialInteriorDirections I C p) {c : ℝ} (hc : 0 < c) :
    c • v ∈ radialInteriorDirections I C p := by
  obtain ⟨ε, hε, hε_rad, hconv, t, ht0, htε, hmem⟩ := hv
  refine ⟨ε, hε, hε_rad, hconv, t, ht0, htε, ?_⟩
  have hdir : (t / ‖c • v‖) • (c • v) = (t / ‖v‖) • v := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    field_simp [hc.ne']
  rwa [hdir]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Nonnegative scaling preserves `tangentCone I C p`. -/
theorem smul_mem_tangentCone {C : Set M} {p : M} {v : TangentSpace I p}
    (hv : v ∈ tangentCone I C p) {c : ℝ} (hc : 0 ≤ c) :
    c • v ∈ tangentCone I C p := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases hv with hv | rfl
    · exact Or.inl (smul_mem_radialInteriorDirections hv hc_pos)
    · simp

/-- **Radial interior segment lemma**: inside a local convexity ball `C ∩ Metric.ball x ε`, if
`x ∈ C` and `z ∈ interior C ∩ Metric.ball x ε`, then for every `s ∈ (0, 1]`, the point
`exp_x (s • log_x z)` lies in `interior C`. -/
theorem riemannianExp_smul_mem_interior_of_mem_interior {C : Set M} {x z : M} {ε : ℝ}
    (hx : x ∈ C) (hε : 0 < ε) (hε_rad : ENNReal.ofReal ε < convexityRadius I M x)
    (hconv : IsStronglyGeodesicConvex I (C ∩ Metric.ball x ε))
    (hz_int : z ∈ interior C) (hz_ball : z ∈ Metric.ball x ε) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    riemannianExp I M x (s • riemannianLog I M x (Metric.ball 0 ε) z) ∈ interior C := by
  have hN_x := isNormalDomain_of_lt_convexityRadius hε hε_rad
  have hz_img : z ∈ riemannianExp I M x '' Metric.ball (0 : TangentSpace I x) ε :=
    mem_image_riemannianExp_ball_of_mem_ball hN_x hz_ball
  let w : TangentSpace I x := riemannianLog I M x (Metric.ball 0 ε) z
  have hw_ball : w ∈ Metric.ball (0 : TangentSpace I x) ε := riemannianLog_mem hz_img
  have hw_norm_lt : ‖w‖ < ε := mem_ball_zero_iff.mp hw_ball
  have hexp_w : riemannianExp I M x w = z := riemannianExp_riemannianLog hz_img
  let W₀ : Set M := interior C ∩ Metric.ball x ε
  have hW₀_open : IsOpen W₀ := isOpen_interior.inter Metric.isOpen_ball
  have hz_W₀ : z ∈ W₀ := ⟨hz_int, hz_ball⟩
  let psi : M → M := fun y ↦ riemannianExp I M x (s • riemannianLog I M x (Metric.ball 0 ε) y)
  let psiInv : M → M := fun y ↦ riemannianExp I M x (s⁻¹ • riemannianLog I M x (Metric.ball 0 ε) y)
  have hpsi_maps : MapsTo psi W₀ C := by
    intro y hy
    have hy_img : y ∈ riemannianExp I M x '' Metric.ball (0 : TangentSpace I x) ε :=
      mem_image_riemannianExp_ball_of_mem_ball hN_x hy.2
    let vy := riemannianLog I M x (Metric.ball 0 ε) y
    have hvy_ball : vy ∈ Metric.ball (0 : TangentSpace I x) ε := riemannianLog_mem hy_img
    have hexp_vy : riemannianExp I M x vy = y := riemannianExp_riemannianLog hy_img
    have hgeo : IsMinimalGeodesicFromTo I (fun t : ℝ ↦ riemannianExp I M x (t • vy)) x y := by
      refine ⟨?_, by simp, by simpa using hexp_vy, ?_⟩
      · have hmax := (isGeodesicCurveOnFrom_maximalGeodesic x vy).isGeodesicCurveOn
        have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M x vy := fun t ht ↦
          hN_x.mem_geodesicInterval hvy_ball ht.1 ht.2
        exact (hmax.mono (uniqueDiffOn_Icc zero_lt_one) hsub).congr fun t _ ↦
          riemannianExp_smul x vy t
      · rw [hN_x.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hvy_ball, hexp_vy]
    exact (hconv.mapsTo_of_isMinimalGeodesicFromTo ⟨hx, Metric.mem_ball_self hε⟩
      ⟨interior_subset hy.1, hy.2⟩ hgeo ⟨hs0.le, hs1⟩).1
  have hpsi_z : psi z = riemannianExp I M x (s • w) := rfl
  have hsε_pos : 0 < s * ε := mul_pos hs0 hε
  have hsε_le : s * ε ≤ ε := mul_le_of_le_one_left hε.le hs1
  have hN_s : IsNormalDomain I M x (Metric.ball 0 (s * ε)) :=
    hN_x.mono (Metric.ball_subset_ball hsε_le) Metric.isOpen_ball
      (Metric.mem_ball_self hsε_pos)
      ((convex_ball (0 : TangentSpace I x) (s * ε)).starConvex (Metric.mem_ball_self hsε_pos))
  have hsw_ball_s : s • w ∈ Metric.ball (0 : TangentSpace I x) (s * ε) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_lt_mul_of_pos_left hw_norm_lt hs0
  have hsw_ball : s • w ∈ Metric.ball (0 : TangentSpace I x) ε :=
    Metric.ball_subset_ball hsε_le hsw_ball_s
  have hsw_img_s : psi z ∈ riemannianExp I M x '' Metric.ball (0 : TangentSpace I x) (s * ε) := by
    rw [hpsi_z]; exact ⟨s • w, hsw_ball_s, rfl⟩
  have hsw_img : psi z ∈ riemannianExp I M x '' Metric.ball (0 : TangentSpace I x) ε :=
    image_mono (Metric.ball_subset_ball hsε_le) hsw_img_s
  have hpsiInv_cont : ContinuousAt psiInv (psi z) := by
    have hlog_cont : ContinuousAt (riemannianLog I M x (Metric.ball 0 ε)) (psi z) :=
      (hN_x.contMDiffOn_riemannianLog.continuousOn).continuousAt
        (hN_x.isOpen_image.mem_nhds hsw_img)
    have hexp_cont : ContinuousAt (riemannianExp I M x)
        (s⁻¹ • riemannianLog I M x (Metric.ball 0 ε) (psi z)) := by
      have hinv_mem : s⁻¹ • riemannianLog I M x (Metric.ball 0 ε) (psi z) ∈ Metric.ball 0 ε := by
        rw [hpsi_z, hN_x.riemannianLog_riemannianExp hsw_ball, smul_smul, inv_mul_cancel₀ hs0.ne',
          one_smul]
        exact hw_ball
      have hexp_on : ContinuousOn (riemannianExp I M x) (expDomain I M x) :=
        (contMDiffOn_riemannianExp (I := I) (M := M) (p := x)).continuousOn
      exact hexp_on.continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hinv_mem) hN_x.subset_expDomain)
    have hsmul_cont : ContinuousAt (fun v : TangentSpace I x ↦ s⁻¹ • v)
        (riemannianLog I M x (Metric.ball 0 ε) (psi z)) :=
      (continuous_const.smul continuous_id).continuousAt
    simp only [psiInv]
    exact (hexp_cont.comp hsmul_cont).comp hlog_cont
  have hpsiInv_z : psiInv (psi z) = z := by
    dsimp [psiInv]
    rw [hpsi_z, hN_x.riemannianLog_riemannianExp hsw_ball, smul_smul, inv_mul_cancel₀ hs0.ne',
      one_smul, hexp_w]
  let U_nhds : Set M :=
    psiInv ⁻¹' W₀ ∩ (riemannianExp I M x '' Metric.ball (0 : TangentSpace I x) (s * ε))
  have hU_nhds : U_nhds ∈ 𝓝 (psi z) :=
    Filter.inter_mem (hpsiInv_cont.preimage_mem_nhds (hW₀_open.mem_nhds (hpsiInv_z.symm ▸ hz_W₀)))
      (hN_s.isOpen_image.mem_nhds hsw_img_s)
  have hsub : U_nhds ⊆ C := by
    rintro u ⟨hu_W₀, vu, hvu_mem, rfl⟩
    have hvu_ball : vu ∈ Metric.ball (0 : TangentSpace I x) ε :=
      Metric.ball_subset_ball hsε_le hvu_mem
    have hsinv_ball : s⁻¹ • vu ∈ Metric.ball (0 : TangentSpace I x) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
      have h1 := mem_ball_zero_iff.mp hvu_mem
      calc s⁻¹ * ‖vu‖ < s⁻¹ * (s * ε) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hs0)
        _ = ε := by field_simp [hs0.ne']
    have hpsiInv_u : psiInv (riemannianExp I M x vu) = riemannianExp I M x (s⁻¹ • vu) := by
      dsimp [psiInv]
      rw [hN_x.riemannianLog_riemannianExp hvu_ball]
    have hpsi_psiInv : psi (psiInv (riemannianExp I M x vu)) = riemannianExp I M x vu := by
      rw [hpsiInv_u]
      dsimp [psi]
      rw [hN_x.riemannianLog_riemannianExp hsinv_ball, smul_smul, mul_inv_cancel₀ hs0.ne',
        one_smul]
    rw [← hpsi_psiInv]
    exact hpsi_maps hu_W₀
  rw [← hpsi_z]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hU_nhds hsub)

/-- **Geodesic convexity of distance on normal balls under nonpositive sectional curvature**:
if `Metric.ball 0 r` is a normal domain at `y : M` and all radial sectional curvatures from `y`
inside `Metric.ball y r` are `≤ 0`, then `x ↦ dist x y` is a geodesically convex function on
`Metric.ball y r`. -/
theorem isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos {y : M} {r : ℝ}
    (hU : IsNormalDomain I M y (Metric.ball 0 r))
    (hK : ∀ u : TangentSpace I y, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M y (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M y (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M y (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M y (τ • u)) t) ≤ 0) :
    IsGeodesicConvexFunOn I (Metric.ball y r) (fun x ↦ dist x y) := by
  intro a b hab γ hγ hγ_ball
  have hr_pos : 0 < r :=
    dist_nonneg.trans_lt (Metric.mem_ball.mp (hγ_ball ⟨le_rfl, hab⟩))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨convex_Icc a a, fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
    obtain rfl : a = t₁ := le_antisymm ht₁.1 ht₁.2
    obtain rfl : a = t₂ := le_antisymm ht₂.1 ht₂.2
    have hlin : α • a + β • a = a := by simp only [smul_eq_mul]; linear_combination a * hαβ
    rw [hlin]
    simp only [Function.comp_apply, smul_eq_mul]
    nlinarith [dist_nonneg (x := γ a) (y := y)]
  obtain ⟨c, hca, d, hbd, η, hη, hη_eq⟩ :=
    (hγ.mono isOpen_Ioo.uniqueDiffOn
      Ioo_subset_Icc_self).exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab_lt hγ.continuousOn
  have hsub_cd : Icc a b ⊆ Ioo c d := fun t ht ↦ ⟨hca.trans_le ht.1, ht.2.trans_lt hbd⟩
  have hhess_nonneg : ∀ q ∈ Metric.ball y r \ {y}, ∀ v : TangentSpace I q,
      0 ≤ hessian I (dist y) q v v := by
    rintro q ⟨hq_ball, hq_ne⟩ v
    have hpos : 0 < dist y q := dist_pos.mpr (Ne.symm hq_ne)
    have hlt : dist y q < r := by simpa only [dist_comm] using Metric.mem_ball.mp hq_ball
    let w₀ := riemannianLog I M y (Metric.ball 0 r) q
    let u := ‖w₀‖⁻¹ • w₀
    have hw0_norm : ‖w₀‖ = dist y q := norm_riemannianLog_eq_dist hU hq_ball
    have hu1 : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hw0_norm, inv_mul_cancel₀ hpos.ne']
    have hK_q : ∀ t ∈ Ioo (0 : ℝ) (dist y q),
        ∀ w : TangentSpace I (riemannianExp I M y (t • u)),
          LinearIndependent ℝ
            ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M y (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) (riemannianExp I M y (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M y (τ • u)) t) ≤ 0 :=
      fun t ht w hli ↦ hK u hu1 t ⟨ht.1, ht.2.trans hlt⟩ w hli
    have hcomp := hessian_dist_ge_curvatureCotangent_sub_sq hU hq_ball hq_ne
      (fun h ↦ (lt_irrefl 0 h).elim) hK_q v
    rw [TauCeti.curvatureCotangent_zero_left] at hcomp
    have hcs : ⟪mgradient I (dist y) q, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 := real_inner_le_norm (mgradient I (dist y) q) v
      rw [norm_mgradient_dist_eq_one hU hq_ball hq_ne, one_mul] at h1
      have h2 : |⟪mgradient I (dist y) q, v⟫_ℝ| ≤ ‖v‖ := abs_le.mpr
        ⟨by have := real_inner_le_norm (mgradient I (dist y) q) (-v)
            rw [norm_mgradient_dist_eq_one hU hq_ball hq_ne, one_mul, norm_neg,
              inner_neg_right] at this
            linarith, h1⟩
      have hsq : |⟪mgradient I (dist y) q, v⟫_ℝ| ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs] at hsq
    have hdiv_nonneg : 0 ≤ (dist y q)⁻¹ * (‖v‖ ^ 2 - ⟪mgradient I (dist y) q, v⟫_ℝ ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr hcs)
    linarith
  have hconv_on_sub : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → Icc s₁ s₂ ⊆ Icc a b →
      (∀ t ∈ Ioo s₁ s₂, η t ≠ y) → ConvexOn ℝ (Icc s₁ s₂) ((fun x ↦ dist y x) ∘ η) := by
    intro s₁ s₂ hs₁₂ hsub_ab hne_open
    rcases eq_or_lt_of_le hs₁₂ with rfl | hs₁₂_lt
    · refine ⟨convex_Icc s₁ s₁, fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
      obtain rfl : s₁ = t₁ := le_antisymm ht₁.1 ht₁.2
      obtain rfl : s₁ = t₂ := le_antisymm ht₂.1 ht₂.2
      have hlin : α • s₁ + β • s₁ = s₁ := by simp only [smul_eq_mul]; linear_combination s₁ * hαβ
      rw [hlin]
      simp only [Function.comp_apply, smul_eq_mul]
      nlinarith [dist_nonneg (x := y) (y := η s₁)]
    let U₁ : Set M := Metric.ball y r \ {y}
    have hU₁_open : IsOpen U₁ := Metric.isOpen_ball.sdiff isClosed_singleton
    let W : Set ℝ := Ioo c d ∩ η ⁻¹' U₁
    have hW_open : IsOpen W := hη.continuousOn.isOpen_inter_preimage isOpen_Ioo hU₁_open
    have hIoo_W : Ioo s₁ s₂ ⊆ W := fun t ht ↦ by
      have ht_ab : t ∈ Icc a b := hsub_ab ⟨ht.1.le, ht.2.le⟩
      refine ⟨hsub_cd ht_ab, ?_, hne_open t ht⟩
      rw [hη_eq ht_ab]
      exact hγ_ball ht_ab
    have hη_W : IsGeodesicCurveOn I η W := hη.mono hW_open.uniqueDiffOn inter_subset_left
    have hd_W : ∀ t ∈ W,
        HasDerivAt ((dist y) ∘ η) (⟪mgradient I (dist y) (η t), curveVelocity I η t⟫_ℝ) t ∧
        HasDerivAt (deriv ((dist y) ∘ η))
          (hessian I (dist y) (η t) (curveVelocity I η t) (curveVelocity I η t)) t := fun t ht ↦
      hasDerivAt_deriv_comp_geodesic_open hU₁_open
        (fun q hq ↦
          ((contMDiffAt_dist_of_mem_ball_ne hU hq.1 hq.2).of_le (by simp)).contMDiffWithinAt)
        hW_open hη_W ht (fun _ hr ↦ hr.2)
    have hcont_g : ContinuousOn ((dist y) ∘ η) (Icc s₁ s₂) :=
      (continuous_const.dist continuous_id).continuousOn.comp
        (hη.continuousOn.mono fun t ht ↦ hsub_cd (hsub_ab ht)) (mapsTo_univ _ _)
    refine convexOn_of_deriv2_nonneg (convex_Icc s₁ s₂) hcont_g ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hd_W t (hIoo_W ht)).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ (hd_W t (hIoo_W ht)).2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change 0 ≤ deriv (deriv ((dist y) ∘ η)) t
      rw [(hd_W t (hIoo_W ht)).2.deriv]
      exact hhess_nonneg (η t) (hIoo_W ht).2 (curveVelocity I η t)
  have hconv_dist_y : ConvexOn ℝ (Icc a b) ((fun x ↦ dist y x) ∘ η) := by
    by_cases hex : ∃ t₀ ∈ Icc a b, η t₀ = y
    · obtain ⟨t₀, ht₀_ab, ht₀_y⟩ := hex
      by_cases hconst : ∀ t ∈ Icc a b, η t = y
      · refine ⟨convex_Icc a b, fun t₁ ht₁ t₂ ht₂ α β hα hβ _ ↦ ?_⟩
        have h1 : η t₁ = y := hconst t₁ ht₁
        have h2 : η t₂ = y := hconst t₂ ht₂
        have h3 : η (α • t₁ + β • t₂) = y := hconst _ (convex_Icc a b ht₁ ht₂ hα hβ ‹_›)
        simp only [Function.comp_apply]
        rw [h1, h2, h3, dist_self]
        simp
      · push Not at hconst
        obtain ⟨t₁, ht₁_ab, ht₁_ne⟩ := hconst
        have ht₀_cd : t₀ ∈ Ioo c d := hsub_cd ht₀_ab
        have hfrom0 := hη.isGeodesicCurveOnFrom_comp_add_const ht₀_cd
        let v₀ : TangentSpace I y := ht₀_y ▸ curveVelocity I η t₀
        have hv₀_ne : v₀ ≠ 0 := by
          intro h0
          have hv_vel0 : curveVelocity I η t₀ = 0 := by
            generalize ht₀_y = hy0 at v₀ h0
            subst hy0
            exact h0
          have heq_max := hfrom0.eqOn_maximalGeodesic_of_subset isPreconnected_Ioo fun τ _ ↦ by
            rw [hv_vel0]
            exact mem_geodesicInterval_iff_smul_mem_expDomain.mpr (by simp)
          have ht₁_pre : t₁ - t₀ ∈ Ioo (c - t₀) (d - t₀) :=
            ⟨by linarith [(hsub_cd ht₁_ab).1], by linarith [(hsub_cd ht₁_ab).2]⟩
          have hval := heq_max ht₁_pre
          dsimp [Function.comp_def] at hval
          rw [sub_add_cancel, hv_vel0, ← riemannianExp_smul, smul_zero, riemannianExp_zero,
            ht₀_y] at hval
          exact ht₁_ne hval.symm
        have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
        have hη_exp : ∀ s ∈ Ioo c d, (s - t₀) • v₀ ∈ Metric.ball (0 : TangentSpace I y) r →
            η s = riemannianExp I M y ((s - t₀) • v₀) := by
          intro s hs hs_ball
          have hscaled := hfrom0.comp_mul_left (s - t₀) (uniqueDiffOn_Icc zero_lt_one)
            (fun τ hτ ↦ by
              rcases le_total 0 (s - t₀) with h0s | hs0
              · exact ⟨by nlinarith [hτ.1, ht₀_cd.1], by nlinarith [hτ.2, hs.2]⟩
              · exact ⟨by nlinarith [hτ.2, hs.1], by nlinarith [hτ.1, ht₀_cd.2]⟩)
            ⟨le_rfl, zero_le_one⟩
          have hU_η : IsNormalDomain I M (η t₀) (Metric.ball 0 r) := by
            generalize ht₀_y = hy0
            subst hy0
            exact hU
          have hball_η : (s - t₀) • curveVelocity I η t₀ ∈
              Metric.ball (0 : TangentSpace I (η t₀)) r := by
            generalize ht₀_y = hy0 at v₀ hs_ball
            subst hy0
            exact hs_ball
          have heq_max := hscaled.eqOn_maximalGeodesic_of_subset isPreconnected_Icc fun τ hτ ↦
            hU_η.mem_geodesicInterval hball_η hτ.1 hτ.2
          have h1 := heq_max ⟨zero_le_one, le_rfl⟩
          dsimp [Function.comp_def] at h1
          rw [mul_one, sub_add_cancel, ← riemannianExp_smul, one_smul] at h1
          generalize ht₀_y = hy0 at v₀ h1
          subst hy0
          exact h1.symm
        have huniq_y : ∀ t ∈ Icc a b, η t = y → t = t₀ := by
          intro t ht hty
          by_contra hne_t
          by_cases hlt_r : |t - t₀| * ‖v₀‖ < r
          · have hball : (t - t₀) • v₀ ∈ Metric.ball (0 : TangentSpace I y) r := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]; exact hlt_r
            have hexp := hη_exp t (hsub_cd ht) hball
            conv_lhs at hexp => rw [hty, ← riemannianExp_zero (I := I) y]
            have hne_vec : (t - t₀) • v₀ ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hne_t) hv₀_ne
            exact hne_vec (hU.injOn hball (Metric.mem_ball_self hr_pos) hexp.symm)
          · push Not at hlt_r
            let δ : ℝ := r / ‖v₀‖
            have hδ_pos : 0 < δ := div_pos hr_pos hv₀_pos
            have hδ_le : δ ≤ |t - t₀| := (div_le_iff₀ hv₀_pos).mpr hlt_r
            let s₁ : ℝ := if t₀ ≤ t then t₀ + δ else t₀ - δ
            have hs₁_ab : s₁ ∈ Icc a b := by
              dsimp [s₁]
              split_ifs with hle
              · have habs : |t - t₀| = t - t₀ := abs_of_nonneg (sub_nonneg.mpr hle)
                refine ⟨ht₀_ab.1.trans (by linarith), ?_⟩
                linarith [ht.2]
              · push Not at hle
                have habs : |t - t₀| = t₀ - t := by rw [abs_of_neg (sub_neg.mpr hle)]; ring
                refine ⟨?_, (by linarith : t₀ - δ ≤ t₀).trans ht₀_ab.2⟩
                linarith [ht.1]
            have hcont_at : ContinuousAt (fun s : ℝ ↦ dist y (η s)) s₁ :=
              (continuous_const.dist continuous_id).continuousAt.comp
                (((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hη).1.contMDiffAt
                  (isOpen_Ioo.mem_nhds (hsub_cd hs₁_ab))).continuousAt
            let seq : ℕ → ℝ := fun k ↦
              if t₀ ≤ t then t₀ + (1 - 1 / ((k : ℝ) + 2)) * δ
              else t₀ - (1 - 1 / ((k : ℝ) + 2)) * δ
            have hdiv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have hseq_lim : Tendsto seq atTop (𝓝 s₁) := by
              dsimp [seq, s₁]
              split_ifs
              · have h1 : Tendsto (fun k : ℕ ↦ t₀ + (1 - 1 / ((k : ℝ) + 2)) * δ)
                    atTop (𝓝 (t₀ + (1 - 0) * δ)) :=
                  tendsto_const_nhds.add ((tendsto_const_nhds.sub hdiv0).mul_const δ)
                simpa using h1
              · have h1 : Tendsto (fun k : ℕ ↦ t₀ - (1 - 1 / ((k : ℝ) + 2)) * δ)
                    atTop (𝓝 (t₀ - (1 - 0) * δ)) :=
                  tendsto_const_nhds.sub ((tendsto_const_nhds.sub hdiv0).mul_const δ)
                simpa using h1
            have hlim : Tendsto (fun k : ℕ ↦ dist y (η (seq k))) atTop (𝓝 (dist y (η s₁))) :=
              hcont_at.tendsto.comp hseq_lim
            have hval : ∀ k : ℕ, dist y (η (seq k)) = (1 - 1 / ((k : ℝ) + 2)) * r := by
              intro k
              have hk0 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
                have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                rw [sub_pos, div_lt_one this]; linarith
              have hk1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
                have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
                linarith
              have habs_seq : |seq k - t₀| = (1 - 1 / ((k : ℝ) + 2)) * δ := by
                dsimp [seq]
                split_ifs
                · rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hk0.le hδ_pos.le)]
                · have : t₀ - (1 - 1 / ((k : ℝ) + 2)) * δ - t₀ =
                      -((1 - 1 / ((k : ℝ) + 2)) * δ) := by ring
                  rw [this, abs_neg, abs_of_nonneg (mul_nonneg hk0.le hδ_pos.le)]
              have hseq_ab : seq k ∈ Icc a b := by
                dsimp [seq]
                split_ifs with hle
                · have habs : |t - t₀| = t - t₀ := abs_of_nonneg (sub_nonneg.mpr hle)
                  refine ⟨ht₀_ab.1.trans (by nlinarith), ?_⟩
                  nlinarith [ht.2]
                · push Not at hle
                  have habs : |t - t₀| = t₀ - t := by rw [abs_of_neg (sub_neg.mpr hle)]; ring
                  refine ⟨?_, (by nlinarith : t₀ - (1 - 1 / ((k : ℝ) + 2)) * δ ≤ t₀).trans
                    ht₀_ab.2⟩
                  nlinarith [ht.1]
              have hball_k : (seq k - t₀) • v₀ ∈ Metric.ball (0 : TangentSpace I y) r := by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, habs_seq]
                have hmul : (1 - 1 / ((k : ℝ) + 2)) * δ < 1 * δ :=
                  mul_lt_mul_of_pos_right hk1 hδ_pos
                have hδr : δ * ‖v₀‖ = r := div_mul_cancel₀ r hv₀_pos.ne'
                nlinarith
              rw [hη_exp (seq k) (hsub_cd hseq_ab) hball_k,
                hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl hball_k,
                norm_smul, Real.norm_eq_abs, habs_seq]
              have hδr : δ * ‖v₀‖ = r := div_mul_cancel₀ r hv₀_pos.ne'
              nlinarith
            simp_rw [hval] at hlim
            have hlim2 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * r) atTop (𝓝 r) := by
              have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * r)
                  atTop (𝓝 ((1 - 0) * r)) :=
                (tendsto_const_nhds.sub hdiv0).mul_const r
              simpa using h1
            have hdr : dist y (η s₁) = r := tendsto_nhds_unique hlim hlim2
            have hds₁ : dist y (η s₁) < r := by
              rw [hη_eq hs₁_ab]
              simpa [dist_comm] using Metric.mem_ball.mp (hγ_ball hs₁_ab)
            linarith
        have hconvL := hconv_on_sub a t₀ ht₀_ab.1 (Icc_subset_Icc le_rfl ht₀_ab.2) fun t ht hty ↦
          ne_of_lt ht.2 (huniq_y t ⟨ht.1.le, ht.2.le.trans ht₀_ab.2⟩ hty)
        have hconvR := hconv_on_sub t₀ b ht₀_ab.2 (Icc_subset_Icc ht₀_ab.1 le_rfl) fun t ht hty ↦
          ne_of_gt ht.1 (huniq_y t ⟨ht₀_ab.1.trans ht.1.le, ht.2.le⟩ hty)
        refine ⟨convex_Icc a b, fun s₁ hs₁ s₂ hs₂ α β hα hβ hαβ ↦ ?_⟩
        have ht₀_eq : t₀ = α * t₀ + β * t₀ := by linear_combination t₀ * hαβ.symm
        by_cases h1R : t₀ ≤ s₁
        · by_cases h2R : t₀ ≤ s₂
          · exact hconvR.2 ⟨h1R, hs₁.2⟩ ⟨h2R, hs₂.2⟩ hα hβ hαβ
          · push Not at h2R
            have h0_val : ((dist y) ∘ η) t₀ = 0 := by simp [ht₀_y]
            have hβ_term : β * (s₂ - t₀) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr h2R.le)
            rcases le_total t₀ (α • s₁ + β • s₂) with hmidR | hmidL
            · rcases eq_or_lt_of_le h1R with rfl | hs1_gt
              · simp only [smul_eq_mul] at hmidR
                have hsplit : α * t₀ + β * s₂ = α * t₀ + β * t₀ + β * (s₂ - t₀) := by ring
                have hmid_eq : α • t₀ + β • s₂ = t₀ := by
                  simp only [smul_eq_mul]
                  linarith [ht₀_eq, hβ_term, hsplit]
                rw [hmid_eq, h0_val]
                simp only [Function.comp_apply, smul_eq_mul]
                nlinarith [dist_nonneg (x := y) (y := η t₀), dist_nonneg (x := y) (y := η s₂)]
              · let μ : ℝ := (α • s₁ + β • s₂ - t₀) / (s₁ - t₀)
                have hμ_nonneg : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hmidR) (sub_nonneg.mpr h1R)
                have hμ_le_α : μ ≤ α := by
                  rw [div_le_iff₀ (sub_pos.mpr hs1_gt)]
                  simp only [smul_eq_mul]
                  nlinarith
                have hμ_le_1 : μ ≤ 1 := hμ_le_α.trans (by linarith)
                have hcomb : (1 - μ) • t₀ + μ • s₁ = α • s₁ + β • s₂ := by
                  dsimp [μ]
                  field_simp [sub_ne_zero.mpr hs1_gt.ne']
                  ring
                have hc := hconvR.2 ⟨le_rfl, ht₀_ab.2⟩ ⟨h1R, hs₁.2⟩ (sub_nonneg.mpr hμ_le_1)
                  hμ_nonneg (sub_add_cancel 1 μ)
                rw [hcomb, h0_val] at hc
                simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add] at hc ⊢
                nlinarith [dist_nonneg (x := y) (y := η s₁), dist_nonneg (x := y) (y := η s₂)]
            · have hα_term : 0 ≤ α * (s₁ - t₀) := mul_nonneg hα (sub_nonneg.mpr h1R)
              let μ : ℝ := (t₀ - (α • s₁ + β • s₂)) / (t₀ - s₂)
              have hμ_nonneg : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hmidL) (sub_nonneg.mpr h2R.le)
              have hμ_le_β : μ ≤ β := by
                rw [div_le_iff₀ (sub_pos.mpr h2R)]
                simp only [smul_eq_mul]
                nlinarith
              have hμ_le_1 : μ ≤ 1 := hμ_le_β.trans (by linarith)
              have hcomb : μ • s₂ + (1 - μ) • t₀ = α • s₁ + β • s₂ := by
                dsimp [μ]
                field_simp [sub_ne_zero.mpr h2R.ne']
                ring
              have hc := hconvL.2 ⟨hs₂.1, h2R.le⟩ ⟨ht₀_ab.1, le_rfl⟩ hμ_nonneg
                (sub_nonneg.mpr hμ_le_1) (add_sub_cancel μ 1)
              rw [hcomb, h0_val] at hc
              simp only [Function.comp_apply, smul_eq_mul, mul_zero, add_zero] at hc ⊢
              nlinarith [dist_nonneg (x := y) (y := η s₁), dist_nonneg (x := y) (y := η s₂)]
        · push Not at h1R
          by_cases h2L : s₂ ≤ t₀
          · exact hconvL.2 ⟨hs₁.1, h1R.le⟩ ⟨hs₂.1, h2L⟩ hα hβ hαβ
          · push Not at h2L
            have h0_val : ((dist y) ∘ η) t₀ = 0 := by simp [ht₀_y]
            have hα_term : α * (s₁ - t₀) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr h1R.le)
            have hβ_term : 0 ≤ β * (s₂ - t₀) := mul_nonneg hβ (sub_nonneg.mpr h2L.le)
            rcases le_total (α • s₁ + β • s₂) t₀ with hmidL | hmidR
            · let μ : ℝ := (t₀ - (α • s₁ + β • s₂)) / (t₀ - s₁)
              have hμ_nonneg : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hmidL) (sub_nonneg.mpr h1R.le)
              have hμ_le_α : μ ≤ α := by
                rw [div_le_iff₀ (sub_pos.mpr h1R)]
                simp only [smul_eq_mul]
                nlinarith
              have hμ_le_1 : μ ≤ 1 := hμ_le_α.trans (by linarith)
              have hcomb : μ • s₁ + (1 - μ) • t₀ = α • s₁ + β • s₂ := by
                dsimp [μ]
                field_simp [sub_ne_zero.mpr h1R.ne']
                ring
              have hc := hconvL.2 ⟨hs₁.1, h1R.le⟩ ⟨ht₀_ab.1, le_rfl⟩ hμ_nonneg
                (sub_nonneg.mpr hμ_le_1) (add_sub_cancel μ 1)
              rw [hcomb, h0_val] at hc
              simp only [Function.comp_apply, smul_eq_mul, mul_zero, add_zero] at hc ⊢
              nlinarith [dist_nonneg (x := y) (y := η s₁), dist_nonneg (x := y) (y := η s₂)]
            · let μ : ℝ := (α • s₁ + β • s₂ - t₀) / (s₂ - t₀)
              have hμ_nonneg : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hmidR) (sub_nonneg.mpr h2L.le)
              have hμ_le_β : μ ≤ β := by
                rw [div_le_iff₀ (sub_pos.mpr h2L)]
                simp only [smul_eq_mul]
                nlinarith
              have hμ_le_1 : μ ≤ 1 := hμ_le_β.trans (by linarith)
              have hcomb : (1 - μ) • t₀ + μ • s₂ = α • s₁ + β • s₂ := by
                dsimp [μ]
                field_simp [sub_ne_zero.mpr h2L.ne']
                ring
              have hc := hconvR.2 ⟨le_rfl, ht₀_ab.2⟩ ⟨h2L.le, hs₂.2⟩ (sub_nonneg.mpr hμ_le_1)
                hμ_nonneg (sub_add_cancel 1 μ)
              rw [hcomb, h0_val] at hc
              simp only [Function.comp_apply, smul_eq_mul, mul_zero, zero_add] at hc ⊢
              nlinarith [dist_nonneg (x := y) (y := η s₁), dist_nonneg (x := y) (y := η s₂)]
    · push Not at hex
      exact hconv_on_sub a b hab le_rfl fun t ht ↦ hex t ⟨ht.1.le, ht.2.le⟩
  refine ⟨convex_Icc a b, fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
  have ht_ab := convex_Icc a b ht₁ ht₂ hα hβ hαβ
  have h1 := hconv_dist_y.2 ht₁ ht₂ hα hβ hαβ
  simp only [Function.comp_apply] at h1 ⊢
  rw [← hη_eq ht_ab, ← hη_eq ht₁, ← hη_eq ht₂, dist_comm _ y, dist_comm _ y, dist_comm _ y]
  exact h1

end RadialSegments

end Papers.arxiv_2401_13316
