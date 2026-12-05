module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio Quarteroni, "Robust Radial Basis
Function Interpolation Based on Geodesic Distance for the Numerical Coupling of Multiphysics
Problems", arXiv:2403.03665, https://arxiv.org/abs/2403.03665 (DOI: 10.1137/24m1643888).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, algorithms, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Basic

/-!
# Geodesic Distance Discretizations and Thresholded Euclidean Distance

Continuous domain geodesic distance, discrete shortest-path geodesic distance on mesh graphs,
nearest-vertex ambient extensions, curvature-aware Euclidean distance thresholding, strict metric
definiteness, Note 2 branch-overlap counterexample and trichotomy repair, and the
$\beta = +\infty$ high-curvature ablation for rescaled localized radial basis function
interpolation with geodesic thresholding (`RL-RBF-G`) from Michele Bucelli, Francesco Regazzoni,
Luca Dede', and Alfio Quarteroni, *Robust radial basis function interpolation based on geodesic
distance for the numerical coupling of multiphysics problems*
(`paper-rbf-geodesic.tex`).

## Main declarations
- **Continuous domain geodesic distance**:
  `Papers.«arxiv-2403.03665».IsAdmissibleCurve`, `Papers.«arxiv-2403.03665».domainGeodesicDist`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_self_of_mem`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_eq_top_of_notMem_left`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_eq_top_of_notMem_right`,
  `Papers.«arxiv-2403.03665».edist_le_domainGeodesicDist`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_comm`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_anti`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_eq_edist_of_convex`,
  `Papers.«arxiv-2403.03665».not_isAdmissibleCurve_of_separated`,
  `Papers.«arxiv-2403.03665».domainGeodesicDist_eq_top_of_separated`,
  `Papers.«arxiv-2403.03665».exists_nontrivial_isAdmissibleCurve_separation`.
- **Discrete mesh-vertex geodesic distance**:
  `Papers.«arxiv-2403.03665».meshArcWeight`,
  `Papers.«arxiv-2403.03665».isConservativeWeight_meshArcWeight`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_self`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_nonneg`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_comm`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_triangle`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_le_of_adj`,
  `Papers.«arxiv-2403.03665».coe_dist_le_meshVertexGeodesicDist`,
  `Papers.«arxiv-2403.03665».nonempty_path_vertex_iff_reachable`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_eq_top_iff_not_reachable`,
  `Papers.«arxiv-2403.03665».meshVertexGeodesicDist_ne_top_iff_reachable`.
- **Nearest-vertex ambient extension and positivity failure**:
  `Papers.«arxiv-2403.03665».IsClosestMeshVertex`, `Papers.«arxiv-2403.03665».closestMeshVertex`,
  `Papers.«arxiv-2403.03665».isClosestMeshVertex_closestMeshVertex`,
  `Papers.«arxiv-2403.03665».dist_closestMeshVertex_le`,
  `Papers.«arxiv-2403.03665».closestMeshVertex_pos_of_injective`,
  `Papers.«arxiv-2403.03665».discreteGeodesicDist`,
  `Papers.«arxiv-2403.03665».discreteGeodesicDist_pos_of_injective`,
  `Papers.«arxiv-2403.03665».dist_le_discreteGeodesicDist_add_two_mul`,
  `Papers.«arxiv-2403.03665».dist_le_discreteGeodesicDist_add_two_mul_of_exists`,
  `Papers.«arxiv-2403.03665».coe_le_discreteGeodesicDist_of_add_two_mul_le_dist`,
  `Papers.«arxiv-2403.03665».coe_lt_discreteGeodesicDist_of_add_two_mul_lt_dist`,
  `Papers.«arxiv-2403.03665».exists_ne_and_discreteGeodesicDist_eq_zero`,
  `Papers.«arxiv-2403.03665».exists_nontrivial_isClosestMeshVertex_separation`.
- **Thresholded Euclidean distance, strict definiteness, Note 2, and $\beta = +\infty$**:
  `Papers.«arxiv-2403.03665».thresholdedDistCore`, `Papers.«arxiv-2403.03665».thresholdedDist`,
  `Papers.«arxiv-2403.03665».geodesicDistToSrc`,
  `Papers.«arxiv-2403.03665».thresholdedDistCore_congr_of_le_cutoff`,
  `Papers.«arxiv-2403.03665».thresholdedDist_congr_of_le_cutoff`,
  `Papers.«arxiv-2403.03665».coe_euclidDist_le_thresholdedDistCore`,
  `Papers.«arxiv-2403.03665».coe_dist_le_thresholdedDist`,
  `Papers.«arxiv-2403.03665».coe_le_thresholdedDist_of_le_dist`,
  `Papers.«arxiv-2403.03665».thresholdedDist_eq_top_of_add_two_mul_lt_dist`,
  `Papers.«arxiv-2403.03665».thresholdedDist_eq_zero_iff`,
  `Papers.«arxiv-2403.03665».thresholdedDist_branches_overlap_counterexample`,
  `Papers.«arxiv-2403.03665».thresholdedDistCore_trichotomy`,
  `Papers.«arxiv-2403.03665».noCurvatureThresholdedDist`,
  `Papers.«arxiv-2403.03665».noCurvatureThresholdedDist_le_thresholdedDist`,
  `Papers.«arxiv-2403.03665».thresholdedDist_eq_noCurvatureThresholdedDist_of_le_mul`,
  `Papers.«arxiv-2403.03665».exists_thresholdedDist_eq_noCurvatureThresholdedDist`,
  `Papers.«arxiv-2403.03665».eventually_thresholdedDist_eq_noCurvatureThresholdedDist`,
  `Papers.«arxiv-2403.03665».fossaOvalis_highCurvature_separation`.

## Source correspondence
`paper-rbf-geodesic.tex`:
- Section 2.2 (`\label{sec:geodesic-distance-thresholding}`):
  - Definition 1 (lines 148–150, domain geodesic distance): `IsAdmissibleCurve`,
    `domainGeodesicDist`, `edist_le_domainGeodesicDist`, `domainGeodesicDist_eq_edist_of_convex`,
    `domainGeodesicDist_eq_top_of_separated`.
  - Definition 2 (`\label{def:geodist-discrete}`, lines 154–157, mesh-vertex discrete geodesic
    distance): `meshArcWeight`, `meshVertexGeodesicDist`, `coe_dist_le_meshVertexGeodesicDist`,
    `meshVertexGeodesicDist_eq_top_iff_not_reachable`.
  - Definition 3 (`\label{def:geodist-discrete-extended}`, lines 161–166) and Figure 1(c)
    (`\label{fig:geodesic-distance-positivity}`, line 82): `IsClosestMeshVertex`,
    `closestMeshVertex`, `discreteGeodesicDist`, `discreteGeodesicDist_pos_of_injective`,
    `exists_ne_and_discreteGeodesicDist_eq_zero`.
  - Definition 4 (`\label{eq:distance-cutoff}`, Eq. (8), lines 168–179) and Eq. (9) (lines
    184–188): `thresholdedDistCore`, `thresholdedDist`, `geodesicDistToSrc`,
    `thresholdedDist_eq_zero_iff`.
- Section 3.3 (Eqs. (10)–(12), lines 271–283) and Section 3.4 (`\label{sec:algorithm-geodist}`,
  lines 293–295): `dist_le_discreteGeodesicDist_add_two_mul`,
  `dist_le_discreteGeodesicDist_add_two_mul_of_exists`,
  `coe_le_discreteGeodesicDist_of_add_two_mul_le_dist`,
  `coe_le_thresholdedDist_of_le_dist`, `thresholdedDistCore_congr_of_le_cutoff`.
- Section 4.2.2 (`\label{sec:high-curvature}`, Eq. (17), lines 575–598, Figure 9
  `\label{fig:high-curvature}`): `noCurvatureThresholdedDist`,
  `exists_thresholdedDist_eq_noCurvatureThresholdedDist`, `fossaOvalis_highCurvature_separation`.

## Formalization notes
- **Note 2 (Overlap between Branch 1 and Branch 3 in Definition 4 / Eq. (8),
  lines 171–175)**: As printed in Eq. (8), Branch 1 assigns $+\infty$ when $g_h(x, y) > R$ while
  Branch 3 assigns $\|x - y\|$ when $g_h(x, y) \le \beta h_{\max} + \|x - y\|$ without requiring
  $g_h(x, y) \le R$. Whenever $R < g_h(x, y) \le \beta h_{\max} + \|x - y\|$ (for instance when
  $R \le \|x - y\|$ and $x, y$ lie in the same connected component with low curvature), both
  conditions hold simultaneously and prescribe contradictory values $+\infty \ne \|x - y\|$.
  Certified by `thresholdedDist_branches_overlap_counterexample` on a connected 2-vertex mesh in
  `EuclideanSpace ℝ (Fin 2)` with $\beta = 1$, $h_{\max} = 2$, $R = 1$, and repaired in
  `thresholdedDistCore` by guarding Branch 3 with $g_h(x, y) \le R$ (pairwise disjointness and
  exhaustiveness certified in `thresholdedDistCore_trichotomy`).
-/

@[expose] public section

namespace Papers.arxiv_2403_03665

open scoped ENNReal NNReal

/-! ### 1. Continuous Domain Geodesic Distance -/

section ContinuousPseudoMetric
variable {E : Type*} [PseudoMetricSpace E]

/-- A parameterized curve `γ : ℝ → E` on `[0, 1]` is admissible in `Ω` from `x` to `y` if `γ` is
continuous on `Set.Icc 0 1`, maps `Set.Icc 0 1` into `Ω`, starts at `x`, and ends at `y`. -/
def IsAdmissibleCurve (Ω : Set E) (x y : E) (γ : ℝ → E) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) Ω ∧ γ 0 = x ∧ γ 1 = y

/-- Definitional formula for `Papers.«arxiv-2403.03665».IsAdmissibleCurve`. -/
lemma isAdmissibleCurve_def (Ω : Set E) (x y : E) (γ : ℝ → E) :
    IsAdmissibleCurve Ω x y γ =
      (ContinuousOn γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) Ω ∧ γ 0 = x ∧ γ 1 = y) := rfl

/-- Characterization of admissible `[0, 1]`-curves in `Ω` connecting `x` to `y`. -/
@[simp, grind =] lemma isAdmissibleCurve_iff {Ω : Set E} {x y : E} {γ : ℝ → E} :
    IsAdmissibleCurve Ω x y γ ↔
      ContinuousOn γ (Set.Icc 0 1) ∧ Set.MapsTo γ (Set.Icc 0 1) Ω ∧ γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- The initial endpoint `x` of any admissible curve in `Ω` belongs to `Ω`. -/
theorem IsAdmissibleCurve.left_mem {Ω : Set E} {x y : E} {γ : ℝ → E}
    (h : IsAdmissibleCurve Ω x y γ) : x ∈ Ω := h.2.2.1 ▸ h.2.1 ⟨le_rfl, zero_le_one⟩

/-- The terminal endpoint `y` of any admissible curve in `Ω` belongs to `Ω`. -/
theorem IsAdmissibleCurve.right_mem {Ω : Set E} {x y : E} {γ : ℝ → E}
    (h : IsAdmissibleCurve Ω x y γ) : y ∈ Ω := h.2.2.2 ▸ h.2.1 ⟨zero_le_one, le_rfl⟩

/-- For any `x ∈ Ω`, the constant curve at `x` is admissible from `x` to `x`. -/
theorem isAdmissibleCurve_const {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    IsAdmissibleCurve Ω x x (fun _ ↦ x) := ⟨continuousOn_const, fun _ _ ↦ hx, rfl, rfl⟩

/-- Admissible curves persist when enlarging the ambient domain `Ω₁ ⊆ Ω₂`. -/
theorem IsAdmissibleCurve.mono {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) {x y : E} {γ : ℝ → E}
    (h : IsAdmissibleCurve Ω₁ x y γ) : IsAdmissibleCurve Ω₂ x y γ :=
  ⟨h.1, h.2.1.mono_right hsub, h.2.2⟩

/-- Time reversal `t ↦ γ (1 - t)` turns an admissible curve from `x` to `y` into one from `y`
to `x`. -/
theorem IsAdmissibleCurve.symm_curve {Ω : Set E} {x y : E} {γ : ℝ → E}
    (h : IsAdmissibleCurve Ω x y γ) : IsAdmissibleCurve Ω y x (fun t ↦ γ (1 - t)) := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  exact ⟨h.1.comp (continuous_const.sub continuous_id).continuousOn hmaps, h.2.1.comp hmaps,
    by simpa using h.2.2.2, by simpa using h.2.2.1⟩

/-- Intrinsic geodesic distance in `ℝ≥0∞` between `x` and `y` inside `Ω`, defined as the infimum
of total curve variations `eVariationOn γ (Set.Icc 0 1)` over all admissible curves `γ` in `Ω`
from `x` to `y` (evaluating to `⊤` when no such curve exists). -/
noncomputable def domainGeodesicDist (Ω : Set E) (x y : E) : ℝ≥0∞ :=
  sInf ((fun γ ↦ eVariationOn γ (Set.Icc 0 1)) '' {γ | IsAdmissibleCurve Ω x y γ})

/-- Definitional formula for `Papers.«arxiv-2403.03665».domainGeodesicDist`. -/
lemma domainGeodesicDist_def (Ω : Set E) (x y : E) :
    domainGeodesicDist Ω x y =
      sInf ((fun γ ↦ eVariationOn γ (Set.Icc 0 1)) '' {γ | IsAdmissibleCurve Ω x y γ}) := rfl

/-- Every admissible curve in `Ω` from `x` to `y` bounds `domainGeodesicDist Ω x y` from above by
its variation on `[0, 1]`. -/
theorem domainGeodesicDist_le_of_isAdmissibleCurve {Ω : Set E} {x y : E} {γ : ℝ → E}
    (hγ : IsAdmissibleCurve Ω x y γ) :
    domainGeodesicDist Ω x y ≤ eVariationOn γ (Set.Icc 0 1) := sInf_le ⟨γ, hγ, rfl⟩

/-- When no admissible curve in `Ω` connects `x` to `y`, `domainGeodesicDist Ω x y = ⊤`. -/
theorem domainGeodesicDist_eq_top_of_not_exists {Ω : Set E} {x y : E}
    (hemp : ¬ ∃ γ, IsAdmissibleCurve Ω x y γ) : domainGeodesicDist Ω x y = ⊤ := by
  have hset : {γ | IsAdmissibleCurve Ω x y γ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ hemp ⟨γ, hγ⟩
  rw [domainGeodesicDist_def, hset, Set.image_empty, sInf_empty]

/-- For every point `x ∈ Ω`, the domain geodesic distance from `x` to itself is `0`. -/
theorem domainGeodesicDist_self_of_mem {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    domainGeodesicDist Ω x x = 0 :=
  le_zero_iff.mp ((domainGeodesicDist_le_of_isAdmissibleCurve
    (isAdmissibleCurve_const hx)).trans_eq
    (eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)))

/-- If `x ∉ Ω`, then `domainGeodesicDist Ω x y = ⊤`. -/
theorem domainGeodesicDist_eq_top_of_notMem_left {Ω : Set E} {x y : E} (hx : x ∉ Ω) :
    domainGeodesicDist Ω x y = ⊤ :=
  domainGeodesicDist_eq_top_of_not_exists fun ⟨_, hγ⟩ ↦ hx hγ.left_mem

/-- If `y ∉ Ω`, then `domainGeodesicDist Ω x y = ⊤`. -/
theorem domainGeodesicDist_eq_top_of_notMem_right {Ω : Set E} {x y : E} (hy : y ∉ Ω) :
    domainGeodesicDist Ω x y = ⊤ :=
  domainGeodesicDist_eq_top_of_not_exists fun ⟨_, hγ⟩ ↦ hy hγ.right_mem

/-- The ambient extended distance `edist x y` is a lower bound for `domainGeodesicDist Ω x y`. -/
theorem edist_le_domainGeodesicDist (Ω : Set E) (x y : E) :
    edist x y ≤ domainGeodesicDist Ω x y :=
  le_sInf fun _ ⟨γ, hγ, h⟩ ↦ h ▸ by
    simpa only [hγ.2.2.1, hγ.2.2.2] using
      eVariationOn.edist_le γ (s := Set.Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma domainGeodesicDist_le_symm (Ω : Set E) (x y : E) :
    domainGeodesicDist Ω y x ≤ domainGeodesicDist Ω x y :=
  le_sInf fun _ ⟨γ, hγ, h⟩ ↦ h ▸ (domainGeodesicDist_le_of_isAdmissibleCurve hγ.symm_curve).trans
    (eVariationOn.comp_le_of_antitoneOn γ (fun t ↦ 1 - t)
      (fun _ _ _ _ hab ↦ sub_le_sub_left hab 1)
      (fun _ ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩))

/-- The domain geodesic distance is symmetric in its two endpoints. -/
theorem domainGeodesicDist_comm (Ω : Set E) (x y : E) :
    domainGeodesicDist Ω x y = domainGeodesicDist Ω y x :=
  le_antisymm (domainGeodesicDist_le_symm Ω y x) (domainGeodesicDist_le_symm Ω x y)

/-- Enlarging the domain `Ω₁ ⊆ Ω₂` can only decrease `domainGeodesicDist`. -/
theorem domainGeodesicDist_anti {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) (x y : E) :
    domainGeodesicDist Ω₂ x y ≤ domainGeodesicDist Ω₁ x y :=
  sInf_le_sInf (Set.image_mono fun _ hγ ↦ hγ.mono hsub)

/-- If `Ω ⊆ U ∪ W` for disjoint open sets `U` and `W` with `x ∈ U` and `y ∈ W`, no admissible
curve in `Ω` can connect `x` to `y`. -/
theorem not_isAdmissibleCurve_of_separated {Ω U W : Set E} (hU : IsOpen U) (hW : IsOpen W)
    (hdisj : Disjoint U W) (hΩ : Ω ⊆ U ∪ W) {x y : E} (hx : x ∈ U) (hy : y ∈ W)
    (γ : ℝ → E) : ¬ IsAdmissibleCurve Ω x y γ := by
  intro hγ
  have hconn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) := isPreconnected_Icc.image γ hγ.1
  have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ U ∪ W := hγ.2.1.image_subset.trans hΩ
  have hneU : (γ '' Set.Icc (0 : ℝ) 1 ∩ U).Nonempty :=
    ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ.2.2.1⟩, hx⟩
  have hneW : (γ '' Set.Icc (0 : ℝ) 1 ∩ W).Nonempty :=
    ⟨y, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ.2.2.2⟩, hy⟩
  obtain ⟨z, -, hzU, hzW⟩ := hconn U W hU hW hsub hneU hneW
  exact Set.disjoint_iff.mp hdisj ⟨hzU, hzW⟩

/-- Across disjoint open regions `U` and `W` covering `Ω`, points `x ∈ U` and `y ∈ W` have
infinite domain geodesic distance `domainGeodesicDist Ω x y = ⊤` while `edist x y < ⊤`. -/
theorem domainGeodesicDist_eq_top_of_separated {Ω U W : Set E} (hU : IsOpen U) (hW : IsOpen W)
    (hdisj : Disjoint U W) (hΩ : Ω ⊆ U ∪ W) {x y : E} (hx : x ∈ U) (hy : y ∈ W) :
    domainGeodesicDist Ω x y = ⊤ ∧ edist x y < ⊤ :=
  ⟨domainGeodesicDist_eq_top_of_not_exists fun ⟨γ, hγ⟩ ↦
    not_isAdmissibleCurve_of_separated hU hW hdisj hΩ hx hy γ hγ, edist_lt_top x y⟩

end ContinuousPseudoMetric

section ContinuousConvex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any convex subset `Ω` of a real normed space, the domain geodesic distance between any two
points `x, y ∈ Ω` coincides with their ambient extended distance `edist x y`. -/
theorem domainGeodesicDist_eq_edist_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) : domainGeodesicDist Ω x y = edist x y := by
  refine le_antisymm ?_ (edist_le_domainGeodesicDist Ω x y)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmaps : Set.MapsTo γ (Set.Icc 0 1) Ω := fun t ht ↦
    hΩ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ : IsAdmissibleCurve Ω x y γ :=
    ⟨hcont.continuousOn, hmaps, by simp [γ], by simp [γ]⟩
  have hsub_eq : ∀ s t : ℝ, γ s - γ t = (s - t) • (y - x) := fun s t ↦ by
    simp only [γ, sub_smul, one_smul, smul_sub]
    abel
  have hlip : LipschitzWith (nndist x y) γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, ← dist_eq_norm,
      dist_comm y x, coe_nndist, mul_comm]
  have hvar : eVariationOn γ (Set.Icc 0 1) ≤ edist x y := by
    calc
      eVariationOn (γ ∘ id) (Set.Icc 0 1)
        ≤ (nndist x y : ℝ≥0∞) * eVariationOn id (Set.Icc 0 1) :=
        hlip.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ _ _)
      _ = edist x y := by
        rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one, edist_nndist]
  exact (domainGeodesicDist_le_of_isAdmissibleCurve hγ).trans hvar

/-- Nontrivial positive and negative separation witness on `ℝ` for `IsAdmissibleCurve` and slit
domain geodesic distance: on `Ω = (-∞, 0) ∪ (0, ∞)`, `t ↦ 1 + t` is admissible from `1` to `2`
while no admissible curve joins `-1` to `1`, yielding `domainGeodesicDist Ω (-1) 1 = ⊤`. -/
theorem exists_nontrivial_isAdmissibleCurve_separation :
    let Ω : Set ℝ := Set.Iio 0 ∪ Set.Ioi 0
    Nontrivial ℝ ∧
      IsAdmissibleCurve Ω 1 2 (fun t : ℝ ↦ 1 + t) ∧
      (∀ γ : ℝ → ℝ, ¬ IsAdmissibleCurve Ω (-1) 1 γ) ∧
      domainGeodesicDist Ω (-1) 1 = ⊤ ∧ edist (-1 : ℝ) 1 < ⊤ := by
  intro Ω
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ lt_asymm hx1 hx2
  have hsep := domainGeodesicDist_eq_top_of_separated (Ω := Ω) isOpen_Iio isOpen_Ioi
    hdisj Set.Subset.rfl (show (-1 : ℝ) ∈ Set.Iio 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
  refine ⟨inferInstance, ⟨(continuous_const.add continuous_id).continuousOn, ?_, by norm_num,
    by norm_num⟩, fun γ ↦ not_isAdmissibleCurve_of_separated isOpen_Iio isOpen_Ioi
      hdisj Set.Subset.rfl (by norm_num) (by norm_num) γ, hsep.1, hsep.2⟩
  intro t ht
  exact Or.inr (Set.mem_Ioi.mpr (by linarith [ht.1]))

end ContinuousConvex

/-! ### 2. Discrete Geodesic Distance on Mesh Vertices -/

section MeshVertices
variable {V E : Type*} [PseudoMetricSpace E]

/-- Euclidean edge-length weight on the doubled quiver `TauCeti.DoubledQuiver G` of a mesh graph
`G : SimpleGraph V` with vertex coordinates `pos : V → E`. -/
def meshArcWeight (G : SimpleGraph V) (pos : V → E) {u v : TauCeti.DoubledQuiver G}
    (e : u ⟶ v) : ℝ :=
  dist (pos (TauCeti.DoubledQuiver.totalArrowEquivDart G ⟨u, v, e⟩).fst)
    (pos (TauCeti.DoubledQuiver.totalArrowEquivDart G ⟨u, v, e⟩).snd)

/-- Definitional formula for `Papers.«arxiv-2403.03665».meshArcWeight`. -/
lemma meshArcWeight_def (G : SimpleGraph V) (pos : V → E) {u v : TauCeti.DoubledQuiver G}
    (e : u ⟶ v) :
    meshArcWeight G pos e =
      dist (pos (TauCeti.DoubledQuiver.totalArrowEquivDart G ⟨u, v, e⟩).fst)
        (pos (TauCeti.DoubledQuiver.totalArrowEquivDart G ⟨u, v, e⟩).snd) := rfl

private lemma meshArcWeight_eq_dist_symm (G : SimpleGraph V) (pos : V → E)
    {u v : TauCeti.DoubledQuiver G} (e : u ⟶ v) :
    meshArcWeight G pos e =
      dist (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm u))
        (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm v)) := by
  rw [meshArcWeight_def, TauCeti.DoubledQuiver.totalArrowEquivDart_apply]

/-- Evaluation of `meshArcWeight` on an oriented adjacency arrow `TauCeti.DoubledQuiver.arrow G h`.
-/
@[simp, grind =] theorem meshArcWeight_arrow (G : SimpleGraph V) (pos : V → E) {u v : V}
    (h : G.Adj u v) :
    meshArcWeight G pos (TauCeti.DoubledQuiver.arrow G h) = dist (pos u) (pos v) := by
  rw [meshArcWeight_eq_dist_symm, TauCeti.DoubledQuiver.vertexEquiv_symm_vertex,
    TauCeti.DoubledQuiver.vertexEquiv_symm_vertex]

/-- Every arrow in `TauCeti.DoubledQuiver G` has nonnegative Euclidean length. -/
theorem meshArcWeight_nonneg (G : SimpleGraph V) (pos : V → E) {u v : TauCeti.DoubledQuiver G}
    (e : u ⟶ v) : 0 ≤ meshArcWeight G pos e := by
  rw [meshArcWeight_def]
  exact dist_nonneg

/-- Reversing an arrow in `TauCeti.DoubledQuiver G` preserves `meshArcWeight`. -/
@[simp, grind =] theorem meshArcWeight_reverse (G : SimpleGraph V) (pos : V → E)
    {u v : TauCeti.DoubledQuiver G} (e : u ⟶ v) :
    meshArcWeight G pos (Quiver.reverse e) = meshArcWeight G pos e := by
  rw [meshArcWeight_eq_dist_symm, meshArcWeight_eq_dist_symm, dist_comm]

/-- Euclidean mesh arc weights are conservative (`0 ≤ p.addWeight` on all closed walks). -/
theorem isConservativeWeight_meshArcWeight (G : SimpleGraph V) (pos : V → E) :
    Quiver.IsConservativeWeight (meshArcWeight G pos) :=
  Quiver.isConservativeWeight_of_nonneg fun _ _ e ↦ meshArcWeight_nonneg G pos e

private lemma addWeight_toPath {W : Type*} [Quiver W] (w : ∀ {i j : W}, (i ⟶ j) → ℝ)
    {a b : W} (e : a ⟶ b) : e.toPath.addWeight w = w e := by
  rw [Quiver.Hom.toPath, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add]

private lemma addWeight_reverse_meshArcWeight (G : SimpleGraph V) (pos : V → E)
    {a b : TauCeti.DoubledQuiver G} (p : Quiver.Path a b) :
    p.reverse.addWeight (meshArcWeight G pos) = p.addWeight (meshArcWeight G pos) := by
  induction p with
  | nil => simp
  | cons p' e ih =>
    rw [Quiver.Path.reverse, Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons,
      addWeight_toPath, meshArcWeight_reverse, ih, add_comm]

private lemma dist_le_addWeight_meshArcWeight (G : SimpleGraph V) (pos : V → E)
    {a b : TauCeti.DoubledQuiver G} (p : Quiver.Path a b) :
    dist (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm a))
      (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm b)) ≤
        p.addWeight (meshArcWeight G pos) := by
  induction p with
  | nil => simp
  | @cons b c p' e ih =>
    rw [Quiver.Path.addWeight_cons, meshArcWeight_eq_dist_symm]
    exact (dist_triangle _ (pos ((TauCeti.DoubledQuiver.vertexEquiv G).symm b)) _).trans
      (add_le_add ih le_rfl)

private lemma reachable_of_quiverPath (G : SimpleGraph V) {a b : TauCeti.DoubledQuiver G}
    (p : Quiver.Path a b) :
    G.Reachable ((TauCeti.DoubledQuiver.vertexEquiv G).symm a)
      ((TauCeti.DoubledQuiver.vertexEquiv G).symm b) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons b c _ e ih =>
    have hadj : G.Adj ((TauCeti.DoubledQuiver.vertexEquiv G).symm b)
        ((TauCeti.DoubledQuiver.vertexEquiv G).symm c) := by
      have hd := (TauCeti.DoubledQuiver.totalArrowEquivDart G ⟨b, c, e⟩).adj
      rwa [TauCeti.DoubledQuiver.totalArrowEquivDart_apply] at hd
    exact ih.trans hadj.reachable

/-- Existence of a directed path between `vertex G u` and `vertex G v` in `TauCeti.DoubledQuiver G`
is equivalent to graph reachability `G.Reachable u v`. -/
theorem nonempty_path_vertex_iff_reachable (G : SimpleGraph V) {u v : V} :
    Nonempty (Quiver.Path (TauCeti.DoubledQuiver.vertex G u)
      (TauCeti.DoubledQuiver.vertex G v)) ↔ G.Reachable u v := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hr := reachable_of_quiverPath G p
    rwa [TauCeti.DoubledQuiver.vertexEquiv_symm_vertex,
      TauCeti.DoubledQuiver.vertexEquiv_symm_vertex] at hr
  · have hrt := (G.reachable_iff_reflTransGen u v).mp h
    clear h
    induction hrt with
    | refl => exact ⟨Quiver.Path.nil⟩
    | tail _ ha ih =>
      obtain ⟨p'⟩ := ih
      exact ⟨p'.cons (TauCeti.DoubledQuiver.arrow G ha)⟩

/-- Discrete shortest-path geodesic distance in `WithTop ℝ` between two vertices `u, v : V` of a
mesh graph `G` embedded via `pos : V → E`, taking value `⊤` when `u` and `v` lie in distinct
connected components of `G`. -/
noncomputable def meshVertexGeodesicDist (G : SimpleGraph V) (pos : V → E)
    (u v : V) : WithTop ℝ :=
  Quiver.shortestPathDist (meshArcWeight G pos)
    (TauCeti.DoubledQuiver.vertex G u) (TauCeti.DoubledQuiver.vertex G v)

/-- Definitional formula for `Papers.«arxiv-2403.03665».meshVertexGeodesicDist`. -/
lemma meshVertexGeodesicDist_def (G : SimpleGraph V) (pos : V → E) (u v : V) :
    meshVertexGeodesicDist G pos u v =
      Quiver.shortestPathDist (meshArcWeight G pos)
        (TauCeti.DoubledQuiver.vertex G u) (TauCeti.DoubledQuiver.vertex G v) := rfl

/-- The discrete geodesic distance from any mesh vertex `u` to itself is `0`. -/
@[simp, grind =] theorem meshVertexGeodesicDist_self (G : SimpleGraph V) (pos : V → E)
    (u : V) : meshVertexGeodesicDist G pos u u = 0 :=
  (isConservativeWeight_meshArcWeight G pos).shortestPathDist_self
    (TauCeti.DoubledQuiver.vertex G u)

/-- The discrete geodesic distance between any two mesh vertices is nonnegative. -/
theorem meshVertexGeodesicDist_nonneg [Finite V] (G : SimpleGraph V) (pos : V → E) (u v : V) :
    0 ≤ meshVertexGeodesicDist G pos u v :=
  (isConservativeWeight_meshArcWeight G pos).le_shortestPathDist_iff.mpr fun p ↦
    WithTop.coe_le_coe.mpr (p.addWeight_nonneg fun _ _ e ↦ meshArcWeight_nonneg G pos e)

/-- The discrete geodesic distance on mesh vertices is symmetric. -/
theorem meshVertexGeodesicDist_comm [Finite V] (G : SimpleGraph V) (pos : V → E) (u v : V) :
    meshVertexGeodesicDist G pos u v = meshVertexGeodesicDist G pos v u := by
  have hsymm : ∀ a b : V, meshVertexGeodesicDist G pos a b ≤ meshVertexGeodesicDist G pos b a :=
    fun a b ↦ (isConservativeWeight_meshArcWeight G pos).le_shortestPathDist_iff.mpr fun p ↦ by
      rw [← addWeight_reverse_meshArcWeight G pos p]
      exact (isConservativeWeight_meshArcWeight G pos).shortestPathDist_le_addWeight p.reverse
  exact le_antisymm (hsymm u v) (hsymm v u)

/-- Triangle inequality for `meshVertexGeodesicDist` in `WithTop ℝ`. -/
theorem meshVertexGeodesicDist_triangle [Finite V] (G : SimpleGraph V) (pos : V → E)
    (u v w : V) :
    meshVertexGeodesicDist G pos u w ≤
      meshVertexGeodesicDist G pos u v + meshVertexGeodesicDist G pos v w := by
  by_cases huv : meshVertexGeodesicDist G pos u v = ⊤
  · rw [huv, WithTop.top_add]; exact le_top
  · by_cases hvw : meshVertexGeodesicDist G pos v w = ⊤
    · rw [hvw, WithTop.add_top]; exact le_top
    · have hc := isConservativeWeight_meshArcWeight G pos
      obtain ⟨p₁⟩ := hc.shortestPathDist_ne_top_iff.mp huv
      obtain ⟨p₂⟩ := hc.shortestPathDist_ne_top_iff.mp hvw
      obtain ⟨π, hπ_feas, -, hπ_dist⟩ :=
        hc.exists_shortestPath_potential (TauCeti.DoubledQuiver.vertex G u)
      have huw : meshVertexGeodesicDist G pos u w =
          ((π (TauCeti.DoubledQuiver.vertex G w) -
            π (TauCeti.DoubledQuiver.vertex G u) : ℝ) : WithTop ℝ) :=
        hπ_dist (TauCeti.DoubledQuiver.vertex G w) ⟨p₁.comp p₂⟩
      have huv_eq : meshVertexGeodesicDist G pos u v =
          ((π (TauCeti.DoubledQuiver.vertex G v) -
            π (TauCeti.DoubledQuiver.vertex G u) : ℝ) : WithTop ℝ) :=
        hπ_dist (TauCeti.DoubledQuiver.vertex G v) ⟨p₁⟩
      have hvw_lb : ((π (TauCeti.DoubledQuiver.vertex G w) -
            π (TauCeti.DoubledQuiver.vertex G v) : ℝ) : WithTop ℝ) ≤
          meshVertexGeodesicDist G pos v w :=
        hc.le_shortestPathDist_iff.mpr fun q ↦ WithTop.coe_le_coe.mpr (hπ_feas.sub_le_addWeight q)
      have hsplit : π (TauCeti.DoubledQuiver.vertex G w) - π (TauCeti.DoubledQuiver.vertex G u) =
          (π (TauCeti.DoubledQuiver.vertex G v) - π (TauCeti.DoubledQuiver.vertex G u)) +
            (π (TauCeti.DoubledQuiver.vertex G w) - π (TauCeti.DoubledQuiver.vertex G v)) := by
        ring
      rw [huw, huv_eq, hsplit, WithTop.coe_add]
      exact add_le_add le_rfl hvw_lb

/-- Adjacent mesh vertices `G.Adj u v` have discrete geodesic distance at most
`dist (pos u) (pos v)`. -/
theorem meshVertexGeodesicDist_le_of_adj [Finite V] (G : SimpleGraph V) (pos : V → E) {u v : V}
    (h : G.Adj u v) : meshVertexGeodesicDist G pos u v ≤ (dist (pos u) (pos v) : WithTop ℝ) := by
  refine ((isConservativeWeight_meshArcWeight G pos).shortestPathDist_le_addWeight
    (TauCeti.DoubledQuiver.arrow G h).toPath).trans_eq ?_
  rw [addWeight_toPath, meshArcWeight_arrow]

/-- The ambient Euclidean distance `dist (pos u) (pos v)` is a lower bound on
`meshVertexGeodesicDist G pos u v`. -/
theorem coe_dist_le_meshVertexGeodesicDist [Finite V] (G : SimpleGraph V) (pos : V → E)
    (u v : V) : (dist (pos u) (pos v) : WithTop ℝ) ≤ meshVertexGeodesicDist G pos u v := by
  refine (isConservativeWeight_meshArcWeight G pos).le_shortestPathDist_iff.mpr fun p ↦ ?_
  refine WithTop.coe_le_coe.mpr ?_
  have hdist := dist_le_addWeight_meshArcWeight G pos p
  rwa [TauCeti.DoubledQuiver.vertexEquiv_symm_vertex,
    TauCeti.DoubledQuiver.vertexEquiv_symm_vertex] at hdist

/-- `meshVertexGeodesicDist G pos u v = ⊤` if and only if `v` is not reachable from `u` in `G`. -/
theorem meshVertexGeodesicDist_eq_top_iff_not_reachable [Finite V] (G : SimpleGraph V)
    (pos : V → E) {u v : V} :
    meshVertexGeodesicDist G pos u v = ⊤ ↔ ¬ G.Reachable u v := by
  rw [meshVertexGeodesicDist_def,
    (isConservativeWeight_meshArcWeight G pos).shortestPathDist_eq_top_iff,
    ← not_nonempty_iff, nonempty_path_vertex_iff_reachable]

/-- `meshVertexGeodesicDist G pos u v ≠ ⊤` if and only if `G.Reachable u v`. -/
theorem meshVertexGeodesicDist_ne_top_iff_reachable [Finite V] (G : SimpleGraph V)
    (pos : V → E) {u v : V} :
    meshVertexGeodesicDist G pos u v ≠ ⊤ ↔ G.Reachable u v := by
  rw [ne_eq, meshVertexGeodesicDist_eq_top_iff_not_reachable, Classical.not_not]

end MeshVertices

/-! ### 3. Extended Discrete Geodesic Distance on Ambient Space -/

section ExtendedPseudoMetric
variable {V E : Type*} [PseudoMetricSpace E]

/-- Predicate asserting that `v : V` minimizes the Euclidean distance `dist x (pos w)` among all
mesh vertices `w : V`. -/
def IsClosestMeshVertex (pos : V → E) (x : E) (v : V) : Prop :=
  ∀ w : V, dist x (pos v) ≤ dist x (pos w)

/-- Definitional formula for `Papers.«arxiv-2403.03665».IsClosestMeshVertex`. -/
lemma isClosestMeshVertex_def (pos : V → E) (x : E) (v : V) :
    IsClosestMeshVertex pos x v = ∀ w : V, dist x (pos v) ≤ dist x (pos w) := rfl

/-- Characterization of closest mesh vertices to an ambient point `x`. -/
@[simp, grind =] lemma isClosestMeshVertex_iff {pos : V → E} {x : E} {v : V} :
    IsClosestMeshVertex pos x v ↔ ∀ w : V, dist x (pos v) ≤ dist x (pos w) := Iff.rfl

/-- Every mesh coordinate `pos v` has `v` itself as a closest mesh vertex. -/
theorem isClosestMeshVertex_pos_self (pos : V → E) (v : V) :
    IsClosestMeshVertex pos (pos v) v := fun w ↦ by
  rw [dist_self]
  exact dist_nonneg

/-- Canonical nearest mesh vertex in a finite nonempty vertex set `V` to an ambient point `x : E`.
-/
noncomputable def closestMeshVertex [Fintype V] [Nonempty V] (pos : V → E) (x : E) : V :=
  (Finset.exists_min_image Finset.univ (fun v ↦ dist x (pos v)) Finset.univ_nonempty).choose

/-- Definitional formula for `Papers.«arxiv-2403.03665».closestMeshVertex`. -/
lemma closestMeshVertex_def [Fintype V] [Nonempty V] (pos : V → E) (x : E) :
    closestMeshVertex pos x =
      (Finset.exists_min_image Finset.univ (fun v ↦ dist x (pos v)) Finset.univ_nonempty).choose :=
  rfl

/-- `closestMeshVertex pos x` satisfies `IsClosestMeshVertex pos x`. -/
theorem isClosestMeshVertex_closestMeshVertex [Fintype V] [Nonempty V] (pos : V → E) (x : E) :
    IsClosestMeshVertex pos x (closestMeshVertex pos x) := fun w ↦
  (Finset.exists_min_image Finset.univ (fun v ↦ dist x (pos v)) Finset.univ_nonempty).choose_spec.2
    w (Finset.mem_univ w)

/-- Distance from `x` to `pos (closestMeshVertex pos x)` never exceeds `dist x (pos w)`. -/
theorem dist_closestMeshVertex_le [Fintype V] [Nonempty V] (pos : V → E) (x : E) (w : V) :
    dist x (pos (closestMeshVertex pos x)) ≤ dist x (pos w) :=
  isClosestMeshVertex_closestMeshVertex pos x w

/-- Extended discrete geodesic distance on ambient space `E`, evaluating `meshVertexGeodesicDist`
at the nearest mesh vertices `closestMeshVertex pos x` and `closestMeshVertex pos y`. -/
noncomputable def discreteGeodesicDist [Fintype V] [Nonempty V] (G : SimpleGraph V) (pos : V → E)
    (x y : E) : WithTop ℝ :=
  meshVertexGeodesicDist G pos (closestMeshVertex pos x) (closestMeshVertex pos y)

/-- Definitional formula for `Papers.«arxiv-2403.03665».discreteGeodesicDist`. -/
lemma discreteGeodesicDist_def [Fintype V] [Nonempty V] (G : SimpleGraph V) (pos : V → E)
    (x y : E) :
    discreteGeodesicDist G pos x y =
      meshVertexGeodesicDist G pos (closestMeshVertex pos x) (closestMeshVertex pos y) := rfl

/-- Reflexivity of `discreteGeodesicDist`: `discreteGeodesicDist G pos x x = 0`. -/
@[simp, grind =] theorem discreteGeodesicDist_self [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (pos : V → E) (x : E) : discreteGeodesicDist G pos x x = 0 :=
  meshVertexGeodesicDist_self G pos (closestMeshVertex pos x)

/-- Nonnegativity of `discreteGeodesicDist` for all `x, y : E`. -/
theorem discreteGeodesicDist_nonneg [Fintype V] [Nonempty V] (G : SimpleGraph V) (pos : V → E)
    (x y : E) : 0 ≤ discreteGeodesicDist G pos x y :=
  meshVertexGeodesicDist_nonneg G pos (closestMeshVertex pos x) (closestMeshVertex pos y)

/-- Symmetry of `discreteGeodesicDist` in its two ambient points. -/
theorem discreteGeodesicDist_comm [Fintype V] [Nonempty V] (G : SimpleGraph V) (pos : V → E)
    (x y : E) : discreteGeodesicDist G pos x y = discreteGeodesicDist G pos y x :=
  meshVertexGeodesicDist_comm G pos (closestMeshVertex pos x) (closestMeshVertex pos y)

/-- Triangle inequality for `discreteGeodesicDist` in `WithTop ℝ`. -/
theorem discreteGeodesicDist_triangle [Fintype V] [Nonempty V] (G : SimpleGraph V) (pos : V → E)
    (x y z : E) :
    discreteGeodesicDist G pos x z ≤
      discreteGeodesicDist G pos x y + discreteGeodesicDist G pos y z :=
  meshVertexGeodesicDist_triangle G pos (closestMeshVertex pos x)
    (closestMeshVertex pos y) (closestMeshVertex pos z)

/-- The Euclidean distance between nearest mesh vertices bounds `discreteGeodesicDist` below. -/
theorem coe_dist_closestMeshVertex_le_discreteGeodesicDist [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → E) (x y : E) :
    (dist (pos (closestMeshVertex pos x)) (pos (closestMeshVertex pos y)) : WithTop ℝ) ≤
      discreteGeodesicDist G pos x y :=
  coe_dist_le_meshVertexGeodesicDist G pos (closestMeshVertex pos x) (closestMeshVertex pos y)

/-- **Ambient Euclidean–geodesic bound (closest-vertex form)**: if `x` and `y` lie within `hMax` of
their respective nearest mesh vertices, then
`((dist x y : ℝ) : WithTop ℝ) ≤ discreteGeodesicDist G pos x y + ((2 * hMax : ℝ) : WithTop ℝ)`. -/
theorem dist_le_discreteGeodesicDist_add_two_mul [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (pos : V → E) {x y : E} {hMax : ℝ}
    (hx : dist x (pos (closestMeshVertex pos x)) ≤ hMax)
    (hy : dist y (pos (closestMeshVertex pos y)) ≤ hMax) :
    ((dist x y : ℝ) : WithTop ℝ) ≤
      discreteGeodesicDist G pos x y + ((2 * hMax : ℝ) : WithTop ℝ) := by
  let u := closestMeshVertex pos x
  let v := closestMeshVertex pos y
  have hreal : dist x y ≤ dist (pos u) (pos v) + 2 * hMax := by
    have h1 := dist_triangle x (pos u) y
    have h2 := dist_triangle (pos u) (pos v) y
    have h3 : dist (pos v) y = dist y (pos v) := dist_comm (pos v) y
    linarith
  calc
    ((dist x y : ℝ) : WithTop ℝ)
      ≤ ((dist (pos u) (pos v) + 2 * hMax : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hreal
    _ = (dist (pos u) (pos v) : WithTop ℝ) + ((2 * hMax : ℝ) : WithTop ℝ) := WithTop.coe_add _ _
    _ ≤ discreteGeodesicDist G pos x y + ((2 * hMax : ℝ) : WithTop ℝ) :=
      add_le_add (coe_dist_le_meshVertexGeodesicDist G pos u v) le_rfl

/-- **Ambient Euclidean–geodesic bound (existential-vertex form)**: if each of `x` and `y` lies
within `hMax` of *some* mesh vertex, then
`((dist x y : ℝ) : WithTop ℝ) ≤ discreteGeodesicDist G pos x y + ((2 * hMax : ℝ) : WithTop ℝ)`. -/
theorem dist_le_discreteGeodesicDist_add_two_mul_of_exists [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → E) {x y : E} {hMax : ℝ}
    (hx : ∃ u : V, dist x (pos u) ≤ hMax) (hy : ∃ v : V, dist y (pos v) ≤ hMax) :
    ((dist x y : ℝ) : WithTop ℝ) ≤
      discreteGeodesicDist G pos x y + ((2 * hMax : ℝ) : WithTop ℝ) := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact dist_le_discreteGeodesicDist_add_two_mul G pos
    ((dist_closestMeshVertex_le pos x u).trans hu) ((dist_closestMeshVertex_le pos y v).trans hv)

/-- Bounding-box lower-bound corollary: if `x` and `y` each lie within `hMax` of some mesh vertex
and `R + 2 * hMax ≤ dist x y`, then `(R : WithTop ℝ) ≤ discreteGeodesicDist G pos x y`. -/
theorem coe_le_discreteGeodesicDist_of_add_two_mul_le_dist [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → E) {x y : E} {R hMax : ℝ}
    (hx : ∃ u : V, dist x (pos u) ≤ hMax) (hy : ∃ v : V, dist y (pos v) ≤ hMax)
    (hdist : R + 2 * hMax ≤ dist x y) :
    (R : WithTop ℝ) ≤ discreteGeodesicDist G pos x y := by
  have hub := dist_le_discreteGeodesicDist_add_two_mul_of_exists G pos hx hy
  by_cases htop : discreteGeodesicDist G pos x y = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hg, ← WithTop.coe_add, WithTop.coe_le_coe] at hub
    rw [← hg, WithTop.coe_le_coe]
    linarith

/-- Strict bounding-box exclusion corollary: if `x` and `y` each lie within `hMax` of some mesh
vertex and `R + 2 * hMax < dist x y`, then `(R : WithTop ℝ) < discreteGeodesicDist G pos x y`. -/
theorem coe_lt_discreteGeodesicDist_of_add_two_mul_lt_dist [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (pos : V → E) {x y : E} {R hMax : ℝ}
    (hx : ∃ u : V, dist x (pos u) ≤ hMax) (hy : ∃ v : V, dist y (pos v) ≤ hMax)
    (hdist : R + 2 * hMax < dist x y) :
    (R : WithTop ℝ) < discreteGeodesicDist G pos x y := by
  have hub := dist_le_discreteGeodesicDist_add_two_mul_of_exists G pos hx hy
  by_cases htop : discreteGeodesicDist G pos x y = ⊤
  · rw [htop]
    exact WithTop.coe_lt_top R
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hg, ← WithTop.coe_add, WithTop.coe_le_coe] at hub
    rw [← hg, WithTop.coe_lt_coe]
    linarith

end ExtendedPseudoMetric

section ExtendedMetric
variable {V E : Type*} [MetricSpace E]

/-- When `pos` is injective on a `MetricSpace`, `v` is the unique closest mesh vertex to `pos v`. -/
theorem IsClosestMeshVertex.eq_of_pos_of_injective {pos : V → E} (hinj : Function.Injective pos)
    {v u : V} (h : IsClosestMeshVertex pos (pos v) u) : u = v := by
  have hle : dist (pos v) (pos u) ≤ 0 := (h v).trans_eq (dist_self (pos v))
  exact hinj (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- When `pos` is injective, `closestMeshVertex pos (pos v) = v`. -/
theorem closestMeshVertex_pos_of_injective [Fintype V] [Nonempty V] {pos : V → E}
    (hinj : Function.Injective pos) (v : V) : closestMeshVertex pos (pos v) = v :=
  (isClosestMeshVertex_closestMeshVertex pos (pos v)).eq_of_pos_of_injective hinj

/-- When `pos` is injective, `discreteGeodesicDist` evaluated at mesh vertex coordinates agrees
with `meshVertexGeodesicDist`. -/
theorem discreteGeodesicDist_pos_of_injective [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {pos : V → E} (hinj : Function.Injective pos) (u v : V) :
    discreteGeodesicDist G pos (pos u) (pos v) = meshVertexGeodesicDist G pos u v := by
  rw [discreteGeodesicDist_def, closestMeshVertex_pos_of_injective hinj u,
    closestMeshVertex_pos_of_injective hinj v]

end ExtendedMetric

/-! ### 4. Thresholded Euclidean Distance, Strict Definiteness, Erratum 2 & High-Curvature Limit -/

section ThresholdCore

/-- Core three-branch thresholded distance combinator in `WithTop ℝ`: returns `⊤` when
`(R : WithTop ℝ) < gh`, returns `gh` when `((βhMax + euclidDist : ℝ) : WithTop ℝ) < gh ≤ R`,
and returns `(euclidDist : WithTop ℝ)` when `gh ≤ R` and `gh ≤ βhMax + euclidDist`. -/
noncomputable def thresholdedDistCore (gh : WithTop ℝ) (euclidDist βhMax R : ℝ) : WithTop ℝ :=
  if (R : WithTop ℝ) < gh then ⊤
  else if ((βhMax + euclidDist : ℝ) : WithTop ℝ) < gh then gh
  else (euclidDist : WithTop ℝ)

/-- Definitional formula for `Papers.«arxiv-2403.03665».thresholdedDistCore`. -/
lemma thresholdedDistCore_def (gh : WithTop ℝ) (euclidDist βhMax R : ℝ) :
    thresholdedDistCore gh euclidDist βhMax R =
      if (R : WithTop ℝ) < gh then ⊤
      else if ((βhMax + euclidDist : ℝ) : WithTop ℝ) < gh then gh
      else (euclidDist : WithTop ℝ) := rfl

/-- First branch of `thresholdedDistCore`: returns `⊤` when `(R : WithTop ℝ) < gh`. -/
theorem thresholdedDistCore_of_gt {gh : WithTop ℝ} {d b R : ℝ} (hR : (R : WithTop ℝ) < gh) :
    thresholdedDistCore gh d b R = ⊤ := by
  rw [thresholdedDistCore_def]
  split_ifs
  rfl

/-- Second branch of `thresholdedDistCore`: returns `gh` when `((b + d : ℝ) : WithTop ℝ) < gh`
and `gh ≤ (R : WithTop ℝ)`. -/
theorem thresholdedDistCore_of_mid {gh : WithTop ℝ} {d b R : ℝ}
    (hmid : ((b + d : ℝ) : WithTop ℝ) < gh) (hR : gh ≤ (R : WithTop ℝ)) :
    thresholdedDistCore gh d b R = gh := by
  rw [thresholdedDistCore_def]
  split_ifs with h₁
  · exact absurd h₁ (not_lt.mpr hR)
  · rfl

/-- Third branch of `thresholdedDistCore`: returns `(d : WithTop ℝ)` when `gh ≤ (R : WithTop ℝ)`
and `gh ≤ ((b + d : ℝ) : WithTop ℝ)`. -/
theorem thresholdedDistCore_of_le {gh : WithTop ℝ} {d b R : ℝ}
    (hR : gh ≤ (R : WithTop ℝ)) (hle : gh ≤ ((b + d : ℝ) : WithTop ℝ)) :
    thresholdedDistCore gh d b R = (d : WithTop ℝ) := by
  rw [thresholdedDistCore_def]
  split_ifs with h₁ h₂
  · exact absurd h₁ (not_lt.mpr hR)
  · exact absurd h₂ (not_lt.mpr hle)
  · rfl

/-- Evaluating `thresholdedDistCore` at `gh = ⊤` always yields `⊤`. -/
@[simp, grind =] theorem thresholdedDistCore_top (d b R : ℝ) :
    thresholdedDistCore ⊤ d b R = ⊤ :=
  thresholdedDistCore_of_gt (WithTop.coe_lt_top R)

/-- At `gh = 0` and `d = 0` with `0 ≤ R`, `thresholdedDistCore` evaluates to `0`. -/
@[simp, grind =] theorem thresholdedDistCore_zero_zero (b : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    thresholdedDistCore 0 0 b R = 0 := by
  have hnlt : ¬ ((R : WithTop ℝ) < 0) := not_lt.mpr (WithTop.coe_le_coe.mpr hR)
  rw [thresholdedDistCore_def]
  split_ifs <;> rfl

/-- `thresholdedDistCore gh d b R = ⊤` if and only if `(R : WithTop ℝ) < gh`. -/
@[simp, grind =] theorem thresholdedDistCore_eq_top_iff {gh : WithTop ℝ} {d b R : ℝ} :
    thresholdedDistCore gh d b R = ⊤ ↔ (R : WithTop ℝ) < gh := by
  refine ⟨fun htop ↦ ?_, thresholdedDistCore_of_gt⟩
  by_contra hnlt
  have hle : gh ≤ (R : WithTop ℝ) := le_of_not_gt hnlt
  have hne : gh ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top R))
  rw [thresholdedDistCore_def] at htop
  split_ifs at htop
  · exact hne htop
  · exact WithTop.coe_ne_top htop

/-- Nonnegativity of `thresholdedDistCore` when `0 ≤ gh` and `0 ≤ d`. -/
theorem thresholdedDistCore_nonneg {gh : WithTop ℝ} {d b R : ℝ} (hgh : 0 ≤ gh) (hd : 0 ≤ d) :
    0 ≤ thresholdedDistCore gh d b R := by
  rw [thresholdedDistCore_def]
  split_ifs
  · exact le_top
  · exact hgh
  · exact WithTop.coe_le_coe.mpr hd

/-- **Cutoff congruence for `thresholdedDistCore`**: two tentative geodesic distances `gh₁` and
`gh₂` that agree on whether they are at most `R` and coincide whenever `≤ R` yield identical
`thresholdedDistCore` values. -/
theorem thresholdedDistCore_congr_of_le_cutoff {gh₁ gh₂ : WithTop ℝ} {d b R : ℝ}
    (hiff : gh₁ ≤ (R : WithTop ℝ) ↔ gh₂ ≤ (R : WithTop ℝ))
    (heq : gh₁ ≤ (R : WithTop ℝ) → gh₁ = gh₂) :
    thresholdedDistCore gh₁ d b R = thresholdedDistCore gh₂ d b R := by
  by_cases h₁ : gh₁ ≤ (R : WithTop ℝ)
  · rw [heq h₁]
  · have h₂ : ¬ gh₂ ≤ (R : WithTop ℝ) := fun h ↦ h₁ (hiff.mpr h)
    rw [thresholdedDistCore_of_gt (lt_of_not_ge h₁), thresholdedDistCore_of_gt (lt_of_not_ge h₂)]

/-- **Euclidean lower bound for `thresholdedDistCore`**: whenever `0 ≤ b`, `(d : WithTop ℝ)`
bounds `thresholdedDistCore gh d b R` from below. -/
theorem coe_euclidDist_le_thresholdedDistCore {gh : WithTop ℝ} {d b R : ℝ} (hb : 0 ≤ b) :
    (d : WithTop ℝ) ≤ thresholdedDistCore gh d b R := by
  rw [thresholdedDistCore_def]
  split_ifs with hR hmid
  · exact le_top
  · exact (WithTop.coe_le_coe.mpr (le_add_of_nonneg_left hb)).trans hmid.le
  · exact le_rfl

/-- **Exhaustiveness and pairwise mutual exclusion of the repaired three-branch conditions** in
`thresholdedDistCore`. -/
theorem thresholdedDistCore_trichotomy (gh : WithTop ℝ) (d b R : ℝ) :
    let B₁ := (R : WithTop ℝ) < gh
    let B₂ := ((b + d : ℝ) : WithTop ℝ) < gh ∧ gh ≤ (R : WithTop ℝ)
    let B₃ := gh ≤ (R : WithTop ℝ) ∧ gh ≤ ((b + d : ℝ) : WithTop ℝ)
    (B₁ ∨ B₂ ∨ B₃) ∧ ¬ (B₁ ∧ B₂) ∧ ¬ (B₁ ∧ B₃) ∧ ¬ (B₂ ∧ B₃) := by
  dsimp only
  refine ⟨?_, fun ⟨h1, _, h2⟩ ↦ not_lt_of_ge h2 h1, fun ⟨h1, h2, _⟩ ↦ not_lt_of_ge h2 h1,
    fun ⟨⟨h1, _⟩, _, h2⟩ ↦ not_lt_of_ge h2 h1⟩
  rcases lt_or_ge (R : WithTop ℝ) gh with hR | hR
  · exact Or.inl hR
  · rcases lt_or_ge ((b + d : ℝ) : WithTop ℝ) gh with hmid | hle
    · exact Or.inr (Or.inl ⟨hmid, hR⟩)
    · exact Or.inr (Or.inr ⟨hR, hle⟩)

end ThresholdCore

section ThresholdPseudoMetric
variable {V E : Type*} [PseudoMetricSpace E] [Fintype V] [Nonempty V]

/-- Curvature- and support-thresholded Euclidean distance in `WithTop ℝ` on a reference mesh
`(G, pos)` with curvature coefficient `β`, maximum element diameter `hMax`, and cutoff radius
`R`. -/
noncomputable def thresholdedDist (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ) (x y : E)
    (R : ℝ) : WithTop ℝ :=
  thresholdedDistCore (discreteGeodesicDist G pos x y) (dist x y) (β * hMax) R

/-- Definitional formula for `Papers.«arxiv-2403.03665».thresholdedDist`. -/
lemma thresholdedDist_def (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ) (x y : E) (R : ℝ) :
    thresholdedDist G pos β hMax x y R =
      thresholdedDistCore (discreteGeodesicDist G pos x y) (dist x y) (β * hMax) R := rfl

/-- Source-point family of thresholded geodesic distances `x ↦ d(x, xSrc j; r j)` for `RL-RBF-G`
interpolation. -/
noncomputable def geodesicDistToSrc (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ)
    {ιSrc : Type*} (xSrc : ιSrc → E) (r : ιSrc → ℝ) (x : E) (j : ιSrc) : WithTop ℝ :=
  thresholdedDist G pos β hMax x (xSrc j) (r j)

/-- Definitional formula for `Papers.«arxiv-2403.03665».geodesicDistToSrc`. -/
lemma geodesicDistToSrc_def (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ)
    {ιSrc : Type*} (xSrc : ιSrc → E) (r : ιSrc → ℝ) (x : E) (j : ιSrc) :
    geodesicDistToSrc G pos β hMax xSrc r x j = thresholdedDist G pos β hMax x (xSrc j) (r j) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2403.03665».geodesicDistToSrc`. -/
@[simp, grind =] lemma geodesicDistToSrc_apply (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ)
    {ιSrc : Type*} (xSrc : ιSrc → E) (r : ιSrc → ℝ) (x : E) (j : ιSrc) :
    geodesicDistToSrc G pos β hMax xSrc r x j = thresholdedDist G pos β hMax x (xSrc j) (r j) :=
  rfl

/-- First branch of `thresholdedDist`: returns `⊤` when `(R : WithTop ℝ) < discreteGeodesicDist`.
-/
theorem thresholdedDist_of_gt (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ) {x y : E} {R : ℝ}
    (hR : (R : WithTop ℝ) < discreteGeodesicDist G pos x y) :
    thresholdedDist G pos β hMax x y R = ⊤ :=
  thresholdedDistCore_of_gt hR

/-- Second branch of `thresholdedDist`: returns `discreteGeodesicDist G pos x y` in the
high-curvature regime within support cutoff `R`. -/
theorem thresholdedDist_of_mid (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ} {x y : E} {R : ℝ}
    (hmid : ((β * hMax + dist x y : ℝ) : WithTop ℝ) < discreteGeodesicDist G pos x y)
    (hR : discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ)) :
    thresholdedDist G pos β hMax x y R = discreteGeodesicDist G pos x y :=
  thresholdedDistCore_of_mid hmid hR

/-- Third branch of `thresholdedDist`: returns `(dist x y : WithTop ℝ)` when
`discreteGeodesicDist G pos x y ≤ R` and `discreteGeodesicDist G pos x y ≤ β * hMax + dist x y`. -/
theorem thresholdedDist_of_le (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ} {x y : E} {R : ℝ}
    (hR : discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ))
    (hle : discreteGeodesicDist G pos x y ≤ ((β * hMax + dist x y : ℝ) : WithTop ℝ)) :
    thresholdedDist G pos β hMax x y R = (dist x y : WithTop ℝ) :=
  thresholdedDistCore_of_le hR hle

/-- Reflexivity of `thresholdedDist` for nonnegative cutoff radius `0 ≤ R`. -/
@[simp, grind =] theorem thresholdedDist_self (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ)
    (x : E) {R : ℝ} (hR : 0 ≤ R) :
    thresholdedDist G pos β hMax x x R = 0 := by
  rw [thresholdedDist_def, discreteGeodesicDist_self, dist_self, thresholdedDistCore_zero_zero _ hR]

/-- Symmetry of `thresholdedDist` in `x` and `y` at fixed cutoff radius `R`. -/
theorem thresholdedDist_comm (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ) (x y : E) (R : ℝ) :
    thresholdedDist G pos β hMax x y R = thresholdedDist G pos β hMax y x R := by
  rw [thresholdedDist_def, thresholdedDist_def, discreteGeodesicDist_comm, dist_comm]

/-- Nonnegativity of `thresholdedDist` for all points and parameters. -/
theorem thresholdedDist_nonneg (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ) (x y : E) (R : ℝ) :
    0 ≤ thresholdedDist G pos β hMax x y R :=
  thresholdedDistCore_nonneg (discreteGeodesicDist_nonneg G pos x y) dist_nonneg

/-- `thresholdedDist G pos β hMax x y R = ⊤` iff `(R : WithTop ℝ) < discreteGeodesicDist G pos x y`.
-/
@[simp, grind =] theorem thresholdedDist_eq_top_iff (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ)
    (x y : E) (R : ℝ) :
    thresholdedDist G pos β hMax x y R = ⊤ ↔ (R : WithTop ℝ) < discreteGeodesicDist G pos x y :=
  thresholdedDistCore_eq_top_iff

/-- Cutoff congruence specialized to `thresholdedDist`: replacing `discreteGeodesicDist G pos x y`
by any cutoff-truncated value `gh` agreeing on `≤ R` preserves the thresholded distance. -/
theorem thresholdedDist_congr_of_le_cutoff (G : SimpleGraph V) (pos : V → E) (β hMax : ℝ)
    (x y : E) (R : ℝ) {gh : WithTop ℝ}
    (hiff : gh ≤ (R : WithTop ℝ) ↔ discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ))
    (heq : gh ≤ (R : WithTop ℝ) → gh = discreteGeodesicDist G pos x y) :
    thresholdedDistCore gh (dist x y) (β * hMax) R = thresholdedDist G pos β hMax x y R :=
  thresholdedDistCore_congr_of_le_cutoff hiff heq

/-- **Euclidean lower bound for `thresholdedDist`**: whenever `0 ≤ β * hMax`,
`(dist x y : WithTop ℝ) ≤ thresholdedDist G pos β hMax x y R`. -/
theorem coe_dist_le_thresholdedDist (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ}
    (hb : 0 ≤ β * hMax) (x y : E) (R : ℝ) :
    (dist x y : WithTop ℝ) ≤ thresholdedDist G pos β hMax x y R :=
  coe_euclidDist_le_thresholdedDistCore hb

/-- Support-radius lower bound: whenever `R ≤ dist x y` and `0 ≤ β * hMax`,
`(R : WithTop ℝ) ≤ thresholdedDist G pos β hMax x y R`. -/
theorem coe_le_thresholdedDist_of_le_dist (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ}
    (hb : 0 ≤ β * hMax) {x y : E} {R : ℝ} (hR : R ≤ dist x y) :
    (R : WithTop ℝ) ≤ thresholdedDist G pos β hMax x y R :=
  (WithTop.coe_le_coe.mpr hR).trans (coe_dist_le_thresholdedDist G pos hb x y R)

/-- Bounding-box infinite-cutoff corollary: if `x` and `y` each lie within `hMax` of some mesh
vertex and `R + 2 * hMax < dist x y`, then `thresholdedDist G pos β hMax x y R = ⊤`. -/
theorem thresholdedDist_eq_top_of_add_two_mul_lt_dist (G : SimpleGraph V) (pos : V → E)
    (β hMax : ℝ) {x y : E} {R : ℝ}
    (hx : ∃ u : V, dist x (pos u) ≤ hMax) (hy : ∃ v : V, dist y (pos v) ≤ hMax)
    (hdist : R + 2 * hMax < dist x y) :
    thresholdedDist G pos β hMax x y R = ⊤ :=
  thresholdedDist_of_gt G pos β hMax
    (coe_lt_discreteGeodesicDist_of_add_two_mul_lt_dist G pos hx hy hdist)

/-- High-curvature-disabled ($\beta = +\infty$) thresholded Euclidean distance: returns `⊤` when
`(R : WithTop ℝ) < discreteGeodesicDist G pos x y` and `(dist x y : WithTop ℝ)` otherwise. -/
noncomputable def noCurvatureThresholdedDist (G : SimpleGraph V) (pos : V → E) (x y : E)
    (R : ℝ) : WithTop ℝ :=
  if (R : WithTop ℝ) < discreteGeodesicDist G pos x y then ⊤ else (dist x y : WithTop ℝ)

/-- Definitional formula for `Papers.«arxiv-2403.03665».noCurvatureThresholdedDist`. -/
lemma noCurvatureThresholdedDist_def (G : SimpleGraph V) (pos : V → E) (x y : E) (R : ℝ) :
    noCurvatureThresholdedDist G pos x y R =
      if (R : WithTop ℝ) < discreteGeodesicDist G pos x y then ⊤ else (dist x y : WithTop ℝ) := rfl

/-- First branch of `noCurvatureThresholdedDist`: returns `⊤` when `(R : WithTop ℝ) < gh`. -/
theorem noCurvatureThresholdedDist_of_gt (G : SimpleGraph V) (pos : V → E) {x y : E} {R : ℝ}
    (hR : (R : WithTop ℝ) < discreteGeodesicDist G pos x y) :
    noCurvatureThresholdedDist G pos x y R = ⊤ := by
  rw [noCurvatureThresholdedDist_def]
  split_ifs
  rfl

/-- Second branch of `noCurvatureThresholdedDist`: returns `(dist x y : WithTop ℝ)` when
`discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ)`. -/
theorem noCurvatureThresholdedDist_of_le (G : SimpleGraph V) (pos : V → E) {x y : E} {R : ℝ}
    (hR : discreteGeodesicDist G pos x y ≤ (R : WithTop ℝ)) :
    noCurvatureThresholdedDist G pos x y R = (dist x y : WithTop ℝ) := by
  rw [noCurvatureThresholdedDist_def]
  split_ifs with h₁
  · exact absurd h₁ (not_lt.mpr hR)
  · rfl

/-- Reflexivity of `noCurvatureThresholdedDist` for `0 ≤ R`. -/
@[simp, grind =] theorem noCurvatureThresholdedDist_self (G : SimpleGraph V) (pos : V → E)
    (x : E) {R : ℝ} (hR : 0 ≤ R) :
    noCurvatureThresholdedDist G pos x x R = 0 := by
  rw [noCurvatureThresholdedDist_of_le G pos, dist_self, WithTop.coe_zero]
  rw [discreteGeodesicDist_self]
  exact WithTop.coe_le_coe.mpr hR

/-- Symmetry of `noCurvatureThresholdedDist` in `x` and `y`. -/
theorem noCurvatureThresholdedDist_comm (G : SimpleGraph V) (pos : V → E) (x y : E) (R : ℝ) :
    noCurvatureThresholdedDist G pos x y R = noCurvatureThresholdedDist G pos y x R := by
  rw [noCurvatureThresholdedDist_def, noCurvatureThresholdedDist_def, discreteGeodesicDist_comm,
    dist_comm]

/-- Nonnegativity of `noCurvatureThresholdedDist`. -/
theorem noCurvatureThresholdedDist_nonneg (G : SimpleGraph V) (pos : V → E) (x y : E) (R : ℝ) :
    0 ≤ noCurvatureThresholdedDist G pos x y R := by
  rw [noCurvatureThresholdedDist_def]
  split_ifs
  · exact le_top
  · exact WithTop.coe_le_coe.mpr dist_nonneg

/-- For `0 ≤ β * hMax`, disabling high-curvature detection never exceeds `thresholdedDist`. -/
theorem noCurvatureThresholdedDist_le_thresholdedDist (G : SimpleGraph V) (pos : V → E)
    {β hMax : ℝ} (hb : 0 ≤ β * hMax) (x y : E) (R : ℝ) :
    noCurvatureThresholdedDist G pos x y R ≤ thresholdedDist G pos β hMax x y R := by
  rcases lt_or_ge (R : WithTop ℝ) (discreteGeodesicDist G pos x y) with hgt | hle
  · rw [noCurvatureThresholdedDist_of_gt G pos hgt, thresholdedDist_of_gt G pos β hMax hgt]
  · rw [noCurvatureThresholdedDist_of_le G pos hle]
    exact coe_dist_le_thresholdedDist G pos hb x y R

/-- Whenever `R ≤ β * hMax`, `thresholdedDist` coincides identically with
`noCurvatureThresholdedDist` for all ambient points `x, y : E`. -/
theorem thresholdedDist_eq_noCurvatureThresholdedDist_of_le_mul (G : SimpleGraph V) (pos : V → E)
    {β hMax R : ℝ} (hβ : R ≤ β * hMax) (x y : E) :
    thresholdedDist G pos β hMax x y R = noCurvatureThresholdedDist G pos x y R := by
  rcases lt_or_ge (R : WithTop ℝ) (discreteGeodesicDist G pos x y) with hgt | hle
  · rw [thresholdedDist_of_gt G pos β hMax hgt, noCurvatureThresholdedDist_of_gt G pos hgt]
  · have hbd : discreteGeodesicDist G pos x y ≤ ((β * hMax + dist x y : ℝ) : WithTop ℝ) :=
      hle.trans (WithTop.coe_le_coe.mpr (by linarith [dist_nonneg (x := x) (y := y)]))
    rw [thresholdedDist_of_le G pos hle hbd, noCurvatureThresholdedDist_of_le G pos hle]

/-- **Large-`β` stabilization**: for `0 < hMax`, there exists a threshold `β₀` (`R / hMax`) above
which `thresholdedDist G pos β hMax x y R = noCurvatureThresholdedDist G pos x y R`. -/
theorem exists_thresholdedDist_eq_noCurvatureThresholdedDist (G : SimpleGraph V) (pos : V → E)
    {hMax : ℝ} (hhMax : 0 < hMax) (x y : E) (R : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      thresholdedDist G pos β hMax x y R = noCurvatureThresholdedDist G pos x y R :=
  ⟨R / hMax, fun _ hβ ↦ thresholdedDist_eq_noCurvatureThresholdedDist_of_le_mul G pos
    ((div_le_iff₀ hhMax).mp hβ) x y⟩

/-- Filter formulation of the $\beta \to +\infty$ identity: for `0 < hMax`, eventually along
`Filter.atTop`, `thresholdedDist G pos β hMax x y R = noCurvatureThresholdedDist G pos x y R`. -/
theorem eventually_thresholdedDist_eq_noCurvatureThresholdedDist (G : SimpleGraph V) (pos : V → E)
    {hMax : ℝ} (hhMax : 0 < hMax) (x y : E) (R : ℝ) :
    ∀ᶠ β in Filter.atTop,
      thresholdedDist G pos β hMax x y R = noCurvatureThresholdedDist G pos x y R := by
  obtain ⟨β₀, hβ₀⟩ := exists_thresholdedDist_eq_noCurvatureThresholdedDist G pos hhMax x y R
  exact Filter.eventually_atTop.mpr ⟨β₀, hβ₀⟩

end ThresholdPseudoMetric

section ThresholdMetric
variable {V E : Type*} [MetricSpace E] [Fintype V] [Nonempty V]

/-- **Strict definiteness of `thresholdedDist`**: on any `MetricSpace E`, for `0 ≤ R` and
`0 ≤ β * hMax`, `thresholdedDist G pos β hMax x y R = 0` if and only if `x = y`, curing the
positivity failure of raw `discreteGeodesicDist`. -/
theorem thresholdedDist_eq_zero_iff (G : SimpleGraph V) (pos : V → E) {β hMax : ℝ}
    (hb : 0 ≤ β * hMax) {R : ℝ} (hR : 0 ≤ R) {x y : E} :
    thresholdedDist G pos β hMax x y R = 0 ↔ x = y := by
  refine ⟨fun hzero ↦ ?_, fun hxy ↦ hxy ▸ thresholdedDist_self G pos β hMax x hR⟩
  have hle : (dist x y : WithTop ℝ) ≤ ((0 : ℝ) : WithTop ℝ) :=
    (coe_dist_le_thresholdedDist G pos hb x y R).trans_eq hzero
  exact dist_eq_zero.mp (le_antisymm (WithTop.coe_le_coe.mp hle) dist_nonneg)

end ThresholdMetric

/-! ### 5. Concrete Euclidean Mesh Counterexamples and Separation Witnesses -/

section PlanarWitnesses

private lemma dist_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    dist (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) !₂[a₂, b₂] =
      √((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma vec2_ne_of_snd_ne {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) :
    (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[a₂, b₂] := fun heq ↦
  h (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq)

private lemma vec2_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[a₂, b₂] := fun heq ↦
  h (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq)

private noncomputable def wideTwoPos : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then !₂[0, 0] else !₂[4, 0]

private lemma isClosestMeshVertex_wideTwoPos_zero {s : ℝ} (hs : s ^ 2 = 1) :
    IsClosestMeshVertex wideTwoPos !₂[0, s] 0 ∧ ¬ IsClosestMeshVertex wideTwoPos !₂[0, s] 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hd0 : dist !₂[0, s] (wideTwoPos 0) = 1 := by
    simp only [wideTwoPos, ↓reduceIte, dist_vec2, sub_zero, hs]; norm_num
  have hd1 : dist !₂[0, s] (wideTwoPos 1) = √17 := by
    simp only [wideTwoPos, h10, ↓reduceIte, dist_vec2, sub_zero, hs]; norm_num
  have hlt : dist !₂[0, s] (wideTwoPos 0) < dist !₂[0, s] (wideTwoPos 1) := by
    rw [hd0, hd1, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun w ↦ ?_, fun h1 ↦ not_lt_of_ge (h1 0) hlt⟩
  fin_cases w
  · exact le_rfl
  · exact hlt.le

private lemma closestMeshVertex_wideTwoPos_eq_zero {s : ℝ} (hs : s ^ 2 = 1) :
    closestMeshVertex wideTwoPos !₂[0, s] = 0 := by
  have hnot1 := (isClosestMeshVertex_wideTwoPos_zero hs).2
  have hspec := isClosestMeshVertex_closestMeshVertex wideTwoPos !₂[0, s]
  rcases Fin.eq_zero_or_eq_succ (closestMeshVertex wideTwoPos !₂[0, s]) with h0 | ⟨k, hk⟩
  · exact h0
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [hk] at hspec
    exact absurd hspec hnot1

/-- Nontrivial positive and negative separation witness on `EuclideanSpace ℝ (Fin 2)` for
`IsClosestMeshVertex` on a 2-vertex mesh `pos 0 = (0, 0)`, `pos 1 = (4, 0)`. -/
theorem exists_nontrivial_isClosestMeshVertex_separation :
    let pos : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[0, 0] else !₂[4, 0]
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    Nontrivial (Fin 2) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      IsClosestMeshVertex pos x 0 ∧ ¬ IsClosestMeshVertex pos x 1 := by
  have h := isClosestMeshVertex_wideTwoPos_zero (s := 1) (by norm_num)
  exact ⟨inferInstance, inferInstance, h.1, h.2⟩

/-- **Positivity failure of `discreteGeodesicDist`**: on a nontrivial connected 2-vertex mesh in
`EuclideanSpace ℝ (Fin 2)` (`pos 0 = (0, 0)`, `pos 1 = (4, 0)`), the distinct ambient points
`x = (0, 1)` and `y = (0, -1)` both project to vertex `0` and therefore satisfy
`discreteGeodesicDist G pos x y = 0` despite `x ≠ y`. -/
theorem exists_ne_and_discreteGeodesicDist_eq_zero :
    ∃ (G : SimpleGraph (Fin 2)) (pos : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (x y : EuclideanSpace ℝ (Fin 2)),
      G.Adj 0 1 ∧ Function.Injective pos ∧ x ≠ y ∧ discreteGeodesicDist G pos x y = 0 := by
  have hinj : Function.Injective wideTwoPos := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (vec2_ne_of_fst_ne (by norm_num [wideTwoPos]))
    · exact absurd hij.symm (vec2_ne_of_fst_ne (by norm_num [wideTwoPos]))
    · rfl
  refine ⟨⊤, wideTwoPos, !₂[0, 1], !₂[0, -1], by decide, hinj, vec2_ne_of_snd_ne (by norm_num), ?_⟩
  rw [discreteGeodesicDist_def, closestMeshVertex_wideTwoPos_eq_zero (by norm_num),
    closestMeshVertex_wideTwoPos_eq_zero (by norm_num), meshVertexGeodesicDist_self]

/-- **Compiling counterexample for literal unguarded third branch**: on a connected 2-vertex mesh in
`EuclideanSpace ℝ (Fin 2)` with edge length `hMax = 2`, curvature parameter `β = 1`, and support
radius `R = 1`, the endpoints `x = (0, 0)` and `y = (2, 0)` satisfy BOTH
`(R : WithTop ℝ) < discreteGeodesicDist G pos x y` (`1 < 2`) AND
`discreteGeodesicDist G pos x y ≤ ((β * hMax + dist x y : ℝ) : WithTop ℝ)` (`2 ≤ 4`), while the
two branch values `⊤` and `(dist x y : WithTop ℝ)` are distinct. -/
theorem thresholdedDist_branches_overlap_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (pos : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (β hMax R : ℝ) (x y : EuclideanSpace ℝ (Fin 2)),
      G.Adj 0 1 ∧ Function.Injective pos ∧ 0 < β ∧ 0 < hMax ∧ 0 < R ∧
      (∀ u v : Fin 2, G.Adj u v → dist (pos u) (pos v) ≤ hMax) ∧
      (R : WithTop ℝ) < discreteGeodesicDist G pos x y ∧
      discreteGeodesicDist G pos x y ≤ ((β * hMax + dist x y : ℝ) : WithTop ℝ) ∧
      (⊤ : WithTop ℝ) ≠ (dist x y : WithTop ℝ) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let pos : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then !₂[0, 0] else !₂[2, 0]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinj : Function.Injective pos := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (vec2_ne_of_fst_ne (by norm_num))
    · exact absurd hij.symm (vec2_ne_of_fst_ne (by norm_num))
    · rfl
  have hd01 : dist (pos 0) (pos 1) = 2 := by
    simp only [pos, h10, ↓reduceIte, dist_vec2]
    rw [show (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hadj01 : G.Adj 0 1 := by decide
  have hgh : discreteGeodesicDist G pos (pos 0) (pos 1) = ((2 : ℝ) : WithTop ℝ) := by
    rw [discreteGeodesicDist_pos_of_injective G hinj]
    exact le_antisymm ((meshVertexGeodesicDist_le_of_adj G pos hadj01).trans_eq (by rw [hd01]))
      (by simpa only [hd01] using coe_dist_le_meshVertexGeodesicDist G pos 0 1)
  refine ⟨G, pos, 1, 2, 1, pos 0, pos 1, hadj01, hinj, by norm_num, by norm_num, by norm_num,
    fun u v huv ↦ ?_, ?_, ?_, WithTop.top_ne_coe⟩
  · fin_cases u <;> fin_cases v
    · exact absurd rfl (G.ne_of_adj huv)
    · exact hd01.le
    · rw [dist_comm]; exact hd01.le
    · exact absurd rfl (G.ne_of_adj huv)
  · rw [hgh, WithTop.coe_lt_coe]; norm_num
  · rw [hgh, hd01, WithTop.coe_le_coe]; norm_num

private def vFoldAdj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Thin V-fold 3-vertex mesh graph `0 — 1 — 2` modeling two opposing walls (`0` and `2`) meeting
at a hinge (`1`) with no direct cross-cleft edge between `0` and `2`. -/
private def vFoldGraph : SimpleGraph (Fin 3) where
  Adj := vFoldAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private lemma vFoldGraph_adj {u v : Fin 3} : vFoldGraph.Adj u v ↔ vFoldAdj u v := Iff.rfl

/-- Planar coordinates of the thin V-fold mesh: jaws `(4, 3)` and `(4, -3)` joined through the
hinge `(0, 0)`, with exact edge lengths `5` and cross-cleft Euclidean gap `6`. -/
private noncomputable def vFoldPos : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[4, 3]
  | 1 => !₂[0, 0]
  | 2 => !₂[4, -3]

/-- **High-curvature fossa-ovalis separation witness**: on the 3-vertex thin V-fold mesh in
`EuclideanSpace ℝ (Fin 2)` of maximum edge length `hMax = 5`, across the opposing wall vertices
`x = (4, 3)` and `y = (4, -3)` at support radius `R = 12`, curvature-aware thresholding with
`β = 1 / 2` evaluates to the geodesic detour `10`, whereas disabling curvature detection
(`noCurvatureThresholdedDist`, $\beta = +\infty$) collapses to the cross-wall Euclidean gap `6`. -/
theorem fossaOvalis_highCurvature_separation :
    ∃ (G : SimpleGraph (Fin 3)) (pos : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      Function.Injective pos ∧
      (∀ u v : Fin 3, G.Adj u v → dist (pos u) (pos v) ≤ 5) ∧
      dist (pos 0) (pos 2) = 6 ∧
      discreteGeodesicDist G pos (pos 0) (pos 2) = ((10 : ℝ) : WithTop ℝ) ∧
      thresholdedDist G pos (1 / 2) 5 (pos 0) (pos 2) 12 = ((10 : ℝ) : WithTop ℝ) ∧
      noCurvatureThresholdedDist G pos (pos 0) (pos 2) 12 = ((6 : ℝ) : WithTop ℝ) ∧
      noCurvatureThresholdedDist G pos (pos 0) (pos 2) 12 <
        thresholdedDist G pos (1 / 2) 5 (pos 0) (pos 2) 12 := by
  have hinj : Function.Injective vFoldPos := fun i j hij ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 =>
      exact absurd hij (vec2_ne_of_fst_ne (by norm_num))
    | 0, 2 | 2, 0 =>
      exact absurd hij (vec2_ne_of_snd_ne (by norm_num))
  have hd01 : dist (vFoldPos 0) (vFoldPos 1) = 5 := by
    simp only [vFoldPos, dist_vec2]
    rw [show (4 - 0 : ℝ) ^ 2 + (3 - 0) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd12 : dist (vFoldPos 1) (vFoldPos 2) = 5 := by
    simp only [vFoldPos, dist_vec2]
    rw [show (0 - 4 : ℝ) ^ 2 + (0 - -3) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd02 : dist (vFoldPos 0) (vFoldPos 2) = 6 := by
    simp only [vFoldPos, dist_vec2]
    rw [show (4 - 4 : ℝ) ^ 2 + (3 - -3) ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hadj_len : ∀ u v : Fin 3, vFoldGraph.Adj u v → dist (vFoldPos u) (vFoldPos v) = 5 := by
    intro u v hadj
    rcases vFoldGraph_adj.mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd01
    · rw [dist_comm]; exact hd01
    · exact hd12
    · rw [dist_comm]; exact hd12
  have hgh02 : discreteGeodesicDist vFoldGraph vFoldPos (vFoldPos 0) (vFoldPos 2) =
      ((10 : ℝ) : WithTop ℝ) := by
    rw [discreteGeodesicDist_pos_of_injective vFoldGraph hinj]
    have hadj01 : vFoldGraph.Adj 0 1 := vFoldGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)
    have hadj12 : vFoldGraph.Adj 1 2 := vFoldGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hub : meshVertexGeodesicDist vFoldGraph vFoldPos 0 2 ≤ ((10 : ℝ) : WithTop ℝ) := by
      let p02 := (TauCeti.DoubledQuiver.arrow vFoldGraph hadj01).toPath.comp
        (TauCeti.DoubledQuiver.arrow vFoldGraph hadj12).toPath
      refine ((isConservativeWeight_meshArcWeight vFoldGraph vFoldPos).shortestPathDist_le_addWeight
        p02).trans_eq ?_
      simp only [p02, Quiver.Path.addWeight_comp, addWeight_toPath, meshArcWeight_arrow, hd01, hd12]
      exact WithTop.coe_inj.mpr (by norm_num)
    let pot : Fin 3 → ℝ
      | 0 => 0
      | 1 => 5
      | 2 => 10
    let π : TauCeti.DoubledQuiver vFoldGraph → ℝ :=
      fun a ↦ pot ((TauCeti.DoubledQuiver.vertexEquiv vFoldGraph).symm a)
    have hπ : Quiver.IsFeasiblePotential (meshArcWeight vFoldGraph vFoldPos) π := by
      intro a b e
      have hadj : vFoldGraph.Adj ((TauCeti.DoubledQuiver.vertexEquiv vFoldGraph).symm a)
          ((TauCeti.DoubledQuiver.vertexEquiv vFoldGraph).symm b) := by
        have hd := (TauCeti.DoubledQuiver.totalArrowEquivDart vFoldGraph ⟨a, b, e⟩).adj
        rwa [TauCeti.DoubledQuiver.totalArrowEquivDart_apply] at hd
      change π b - π a ≤ meshArcWeight vFoldGraph vFoldPos e
      rw [meshArcWeight_eq_dist_symm, hadj_len _ _ hadj]
      dsimp only [π]
      rcases vFoldGraph_adj.mp hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        (rw [hu, hv]; norm_num [pot])
    have hlb : ((10 : ℝ) : WithTop ℝ) ≤ meshVertexGeodesicDist vFoldGraph vFoldPos 0 2 := by
      refine (isConservativeWeight_meshArcWeight vFoldGraph vFoldPos).le_shortestPathDist_iff.mpr
        fun p ↦ WithTop.coe_le_coe.mpr ?_
      have hsub := hπ.sub_le_addWeight p
      simpa only [π, TauCeti.DoubledQuiver.vertexEquiv_symm_vertex, pot, sub_zero] using hsub
    exact le_antisymm hub hlb
  have hthresh : thresholdedDist vFoldGraph vFoldPos (1 / 2) 5 (vFoldPos 0) (vFoldPos 2) 12 =
      ((10 : ℝ) : WithTop ℝ) := by
    rw [thresholdedDist_of_mid vFoldGraph vFoldPos, hgh02]
    · rw [hgh02, hd02, WithTop.coe_lt_coe]; norm_num
    · rw [hgh02, WithTop.coe_le_coe]; norm_num
  have hnoCurv : noCurvatureThresholdedDist vFoldGraph vFoldPos (vFoldPos 0) (vFoldPos 2) 12 =
      ((6 : ℝ) : WithTop ℝ) := by
    rw [noCurvatureThresholdedDist_of_le vFoldGraph vFoldPos, hd02]
    rw [hgh02, WithTop.coe_le_coe]; norm_num
  refine ⟨vFoldGraph, vFoldPos, hinj, fun u v h ↦ (hadj_len u v h).le, hd02, hgh02, hthresh,
    hnoCurv, ?_⟩
  rw [hnoCurv, hthresh, WithTop.coe_lt_coe]
  norm_num

end PlanarWitnesses

end Papers.arxiv_2403_03665
