module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.StarBody

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Core Definitions for Planar Radial Mean Bodies

This module introduces the foundational geometric and analytic definitions used in the
formalization of J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`):

- **Base-point radial function (`Papers.arxiv_2412_01475.radialFunAt`)**: for a subset $K
  \subseteq E$ of a real
  normed space, base point $x \in E$, and direction $v \in E$,
  $\varrho_K(x, v) = \rho_{(-x) + K}(v) = \sup \{c \ge 0 \mid x + c v \in K\}$, together with
  nonnegativity, zero-direction vanishing, positive $(-1)$-homogeneity, translation equivariance,
  ray membership characterization, interior positivity, and supremum attainment.
- **X-ray length (`Papers.arxiv_2412_01475.xrayLength`)**: the one-dimensional Lebesgue length
  $X_v K(y)$ of the
  chord $K \cap (y + \langle v \rangle)$, with unit-vector formula, nonnegativity, direction
  invariance under negation and nonzero scaling, line-translation and body-translation invariance,
  exact decomposition $X_v K(p) = \varrho_K(p, v) + \varrho_K(p, -v)$ for compact convex $K$,
  disjoint-line vanishing, and diameter bound for subsets of a closed ball.
- **Radial mean functional and body (`Papers.arxiv_2412_01475.radialMeanNorm`,
  `Papers.arxiv_2412_01475.radialMeanBody`)**: the
  Gardner–Zhang radial mean functional $\|\cdot\|_{R_p K}$ and its sublevel set
  $R_p K = \{x \mid \|x\|_{R_p K} \le 1\}$, with nonnegativity, origin membership, translation
  invariance, and positive $1$-homogeneity for $p \ne 0$.
- **Homogeneous functions (`Papers.arxiv_2412_01475.IsHomogeneousOfDegree`)**: nonnegative
  functions satisfying
  $f(t x) = |t|^\alpha f(x)$ for all $t \in \mathbb{R}$.
- **Planar quarter-turn rotations (`Papers.arxiv_2412_01475.rotLeft`,
  `Papers.arxiv_2412_01475.rotRight`)**: counterclockwise and
  clockwise $90^\circ$ linear isometries $L$ and $R = L^{-1} = -L$ on `EuclideanSpace ℝ (Fin 2)`
  wrapping `ConvexBody.planarRot90`, with coordinate, composition, inner-product, determinant, and
  norm identities.
- **Planar cones (`Papers.arxiv_2412_01475.closedConeOutsideOrigin`,
  `Papers.arxiv_2412_01475.openCone`)**: closed cones outside the
  origin and open cones in $\mathbb{R}^2$, with openness, convexity, positive scaling closure, and
  inclusion relations.
- **Convex polygons and no opposite parallel sides (`Papers.arxiv_2412_01475.nextFin`,
  `Papers.arxiv_2412_01475.IsPolygonBoundary`,
  `Papers.arxiv_2412_01475.IsConvexPolygon`,
  `Papers.arxiv_2412_01475.HasNoOppositeParallelSides`)**: cyclic boundary representations
  of planar convex polygons, translation invariance, the parallel-side collinearity bridge lemma,
  and non-vacuity / sharpness witnesses (`Papers.arxiv_2412_01475.stdTriangle2` and
  `Convex.symmUnitCube 2`).

## Main declarations

- `Papers.arxiv_2412_01475.radialFunAt`, `Papers.arxiv_2412_01475.radialFunAt_def`,
  `Papers.arxiv_2412_01475.radialFunAt_eq_sSup`,
  `Papers.arxiv_2412_01475.radialFunAt_nonneg`, `Papers.arxiv_2412_01475.radialFunAt_zero_dir`,
  `Papers.arxiv_2412_01475.radialFunAt_smul_pos`,
  `Papers.arxiv_2412_01475.radialFunAt_vadd`,
  `Papers.arxiv_2412_01475.add_smul_mem_iff_le_radialFunAt`,
  `Papers.arxiv_2412_01475.radialFunAt_pos_of_mem_interior`,
  `Papers.arxiv_2412_01475.radialFunAt_smul_mem`.
- `Papers.arxiv_2412_01475.xrayLength`, `Papers.arxiv_2412_01475.xrayLength_def`,
  `Papers.arxiv_2412_01475.xrayLength_zero_dir`,
  `Papers.arxiv_2412_01475.xrayLength_of_ne_zero`, `Papers.arxiv_2412_01475.xrayLength_unit`,
  `Papers.arxiv_2412_01475.xrayLength_nonneg`,
  `Papers.arxiv_2412_01475.xrayLength_neg_dir`, `Papers.arxiv_2412_01475.xrayLength_smul_dir`,
  `Papers.arxiv_2412_01475.xrayLength_add_smul`,
  `Papers.arxiv_2412_01475.xrayLength_vadd`,
  `Papers.arxiv_2412_01475.xrayLength_eq_radialFunAt_add_neg`,
  `Papers.arxiv_2412_01475.xrayLength_eq_zero_of_disjoint`,
  `Papers.arxiv_2412_01475.xrayLength_le_two_mul_of_subset_closedBall`.
- `Papers.arxiv_2412_01475.radialMeanNorm`, `Papers.arxiv_2412_01475.radialMeanNorm_def`,
  `Papers.arxiv_2412_01475.radialMeanBody`,
  `Papers.arxiv_2412_01475.radialMeanBody_def`, `Papers.arxiv_2412_01475.mem_radialMeanBody`,
  `Papers.arxiv_2412_01475.radialMeanNorm_zero`,
  `Papers.arxiv_2412_01475.radialMeanNorm_of_ne_zero`,
  `Papers.arxiv_2412_01475.radialMeanNorm_zero_param`,
  `Papers.arxiv_2412_01475.radialMeanNorm_nonneg`,
  `Papers.arxiv_2412_01475.zero_mem_radialMeanBody`,
  `Papers.arxiv_2412_01475.radialMeanNorm_vadd`,
  `Papers.arxiv_2412_01475.radialMeanBody_vadd`,
  `Papers.arxiv_2412_01475.radialMeanNorm_smul_pos`.
- `Papers.arxiv_2412_01475.IsHomogeneousOfDegree`,
  `Papers.arxiv_2412_01475.isHomogeneousOfDegree_def`,
  `Papers.arxiv_2412_01475.isHomogeneousOfDegree_iff`,
  `Papers.arxiv_2412_01475.IsHomogeneousOfDegree.nonneg`,
  `Papers.arxiv_2412_01475.IsHomogeneousOfDegree.smul`,
  `Papers.arxiv_2412_01475.IsHomogeneousOfDegree.smul_of_pos`,
  `Papers.arxiv_2412_01475.IsHomogeneousOfDegree.neg`.
- `Papers.arxiv_2412_01475.rotLeft`, `Papers.arxiv_2412_01475.rotRight`,
  `Papers.arxiv_2412_01475.rotLeft_def`, `Papers.arxiv_2412_01475.rotRight_def`,
  `Papers.arxiv_2412_01475.rotLeft_apply_zero`, `Papers.arxiv_2412_01475.rotLeft_apply_one`,
  `Papers.arxiv_2412_01475.rotRight_apply_zero`,
  `Papers.arxiv_2412_01475.rotRight_apply_one`,
  `Papers.arxiv_2412_01475.rotRight_eq_neg_rotLeft`, `Papers.arxiv_2412_01475.rotLeft_rotRight`,
  `Papers.arxiv_2412_01475.rotRight_rotLeft`, `Papers.arxiv_2412_01475.rotLeft_rotLeft`,
  `Papers.arxiv_2412_01475.rotRight_rotRight`,
  `Papers.arxiv_2412_01475.inner_rotRight_left`, `Papers.arxiv_2412_01475.inner_rotLeft_left`,
  `Papers.arxiv_2412_01475.inner_rotLeft_self`,
  `Papers.arxiv_2412_01475.inner_rotRight_self`, `Papers.arxiv_2412_01475.inner_rotLeft_eq_det`,
  `Papers.arxiv_2412_01475.norm_rotLeft`,
  `Papers.arxiv_2412_01475.norm_rotRight`.
- `Papers.arxiv_2412_01475.closedConeOutsideOrigin`,
  `Papers.arxiv_2412_01475.closedConeOutsideOrigin_def`,
  `Papers.arxiv_2412_01475.mem_closedConeOutsideOrigin`, `Papers.arxiv_2412_01475.openCone`,
  `Papers.arxiv_2412_01475.openCone_def`,
  `Papers.arxiv_2412_01475.mem_openCone`,
  `Papers.arxiv_2412_01475.zero_notMem_closedConeOutsideOrigin`,
  `Papers.arxiv_2412_01475.zero_notMem_openCone`, `Papers.arxiv_2412_01475.isOpen_openCone`,
  `Papers.arxiv_2412_01475.convex_openCone`,
  `Papers.arxiv_2412_01475.smul_mem_openCone_of_pos`,
  `Papers.arxiv_2412_01475.smul_mem_closedConeOutsideOrigin_of_pos`,
  `Papers.arxiv_2412_01475.openCone_subset_closedConeOutsideOrigin`.
- `Papers.arxiv_2412_01475.nextFin`, `Papers.arxiv_2412_01475.nextFin_def`,
  `Papers.arxiv_2412_01475.val_nextFin`, `Papers.arxiv_2412_01475.IsPolygonBoundary`,
  `Papers.arxiv_2412_01475.IsPolygonBoundary.pos_k`,
  `Papers.arxiv_2412_01475.IsPolygonBoundary.vadd`, `Papers.arxiv_2412_01475.IsConvexPolygon`,
  `Papers.arxiv_2412_01475.isConvexPolygon_def`, `Papers.arxiv_2412_01475.isConvexPolygon_iff`,
  `Papers.arxiv_2412_01475.IsConvexPolygon.isConvexBody`,
  `Papers.arxiv_2412_01475.IsConvexPolygon.vadd`,
  `Papers.arxiv_2412_01475.HasNoOppositeParallelSides`,
  `Papers.arxiv_2412_01475.hasNoOppositeParallelSides_def`,
  `Papers.arxiv_2412_01475.hasNoOppositeParallelSides_iff`,
  `Papers.arxiv_2412_01475.HasNoOppositeParallelSides.vadd`,
  `Papers.arxiv_2412_01475.HasNoOppositeParallelSides.not_opposite_parallel_sides`,
  `Papers.arxiv_2412_01475.stdTriangle2`,
  `Papers.arxiv_2412_01475.stdTriangle2_def`, `Papers.arxiv_2412_01475.mem_stdTriangle2`,
  `Papers.arxiv_2412_01475.isConvexBody_stdTriangle2`,
  `Papers.arxiv_2412_01475.isConvexPolygon_stdTriangle2`,
  `Papers.arxiv_2412_01475.hasNoOppositeParallelSides_stdTriangle2`,
  `Papers.arxiv_2412_01475.not_hasNoOppositeParallelSides_symmUnitCube_two`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_introduction}`, equation `\label{eq_norm_Lp}`:
  `Papers.arxiv_2412_01475.radialFunAt`, `Papers.arxiv_2412_01475.radialMeanNorm`,
  `Papers.arxiv_2412_01475.radialMeanBody`.
- Section `\label{sec_preliminaries}`:
  `Papers.arxiv_2412_01475.closedConeOutsideOrigin`, `Papers.arxiv_2412_01475.openCone`,
  `Papers.arxiv_2412_01475.IsHomogeneousOfDegree`,
  `Papers.arxiv_2412_01475.xrayLength`, `Papers.arxiv_2412_01475.IsPolygonBoundary`,
  `Papers.arxiv_2412_01475.IsConvexPolygon`,
  `Papers.arxiv_2412_01475.HasNoOppositeParallelSides`, `Papers.arxiv_2412_01475.rotLeft`,
  `Papers.arxiv_2412_01475.rotRight`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Radial function at a base point -/

section RadialFunAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial function $\varrho_K(x, v) = \sup \{c \ge 0 \mid x + c v \in K\}$ of a subset
$K \subseteq E$ with respect to a base point $x \in E$ in direction $v \in E$. -/
noncomputable def radialFunAt (K : Set E) (x v : E) : ℝ :=
  radialFun ((-x) +ᵥ K) v

/-- Definitional unfolding of `radialFunAt`. -/
theorem radialFunAt_def (K : Set E) (x v : E) :
    radialFunAt K x v = radialFun ((-x) +ᵥ K) v :=
  rfl

/-- Supremum characterization of `radialFunAt`:
$\varrho_K(x, v) = \sup \{c \ge 0 \mid x + c v \in K\}$. -/
theorem radialFunAt_eq_sSup (K : Set E) (x v : E) :
    radialFunAt K x v = sSup {c : ℝ | 0 ≤ c ∧ x + c • v ∈ K} := by
  rw [radialFunAt_def, radialFun_def]
  congr 1; ext c
  simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨y, hy, h⟩ ↦ by rwa [show x + c • v = y by rw [← h, add_neg_cancel_left]],
     fun h ↦ ⟨x + c • v, h, neg_add_cancel_left x (c • v)⟩⟩

/-- The base-point radial function $\varrho_K(x, v)$ is always nonnegative. -/
theorem radialFunAt_nonneg (K : Set E) (x v : E) : 0 ≤ radialFunAt K x v :=
  radialFun_nonneg _ _

/-- In the zero direction, the base-point radial function evaluates to `0` (either the parameter set
is empty or it is `[0, ∞)`, whose real `sSup` is `0`). -/
@[simp, grind =]
theorem radialFunAt_zero_dir (K : Set E) (x : E) : radialFunAt K x 0 = 0 := by
  rw [radialFunAt_eq_sSup]
  by_cases hx : x ∈ K
  · have hset : {c : ℝ | 0 ≤ c ∧ x + c • (0 : E) ∈ K} = Ici (0 : ℝ) := by ext c; simp [hx]
    rw [hset]
    refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    have hle : max M 0 + 1 ≤ M := hM (show 0 ≤ max M 0 + 1 by linarith [le_max_right M 0])
    linarith [le_max_left M 0]
  · have hset : {c : ℝ | 0 ≤ c ∧ x + c • (0 : E) ∈ K} = ∅ := by ext c; simp [hx]
    rw [hset, Real.sSup_empty]

/-- Positive $(-1)$-homogeneity of `radialFunAt` in the direction argument: for $t > 0$,
$\varrho_K(x, t v) = t^{-1} \varrho_K(x, v)$. -/
theorem radialFunAt_smul_pos (K : Set E) (x : E) {t : ℝ} (ht : 0 < t) (v : E) :
    radialFunAt K x (t • v) = t⁻¹ * radialFunAt K x v :=
  radialFun_smul_pos ((-x) +ᵥ K) ht v

/-- Translation invariance of `radialFunAt`:
$\varrho_{a + K}(a + x, v) = \varrho_K(x, v)$. -/
@[simp, grind =]
theorem radialFunAt_vadd (K : Set E) (a x v : E) :
    radialFunAt (a +ᵥ K) (a + x) v = radialFunAt K x v := by
  rw [radialFunAt_def, radialFunAt_def, vadd_vadd, show -(a + x) + a = -x by abel]

/-- For a compact convex set $K \subseteq E$, $x \in K$, $v \ne 0$, and $c \ge 0$, we have
$x + c v \in K \iff c \le \varrho_K(x, v)$. -/
theorem add_smul_mem_iff_le_radialFunAt {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K)
    {x : E} (hx : x ∈ K) {v : E} (hv : v ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    x + c • v ∈ K ↔ c ≤ radialFunAt K x v := by
  have hLc : IsCompact ((-x) +ᵥ K) := by
    simpa [← image_vadd] using hKc.image (continuous_const_vadd (-x))
  have h0 : (0 : E) ∈ (-x) +ᵥ K := ⟨x, hx, neg_add_cancel x⟩
  have hiff := smul_mem_iff_le_radialFun hLc ((hK.vadd (-x)).starConvex h0) h0 hv hc
  rw [← radialFunAt_def] at hiff
  refine Iff.trans ?_ hiff
  simp only [mem_vadd_set, vadd_eq_add]
  exact ⟨fun h ↦ ⟨x + c • v, h, neg_add_cancel_left x (c • v)⟩,
    fun ⟨y, hy, h⟩ ↦ by rwa [show x + c • v = y by rw [← h, add_neg_cancel_left]]⟩

/-- For a compact set $K \subseteq E$, an interior base point $x \in \mathrm{int}(K)$, and any
nonzero direction $v \ne 0$, we have $\varrho_K(x, v) > 0$. -/
theorem radialFunAt_pos_of_mem_interior {K : Set E} (hKc : IsCompact K)
    {x : E} (hx : x ∈ interior K) {v : E} (hv : v ≠ 0) :
    0 < radialFunAt K x v := by
  have hLc : IsCompact ((-x) +ᵥ K) := by
    simpa [← image_vadd] using hKc.image (continuous_const_vadd (-x))
  have h0 : (0 : E) ∈ interior ((-x) +ᵥ K) := by
    have hmem : (0 : E) ∈ (Homeomorph.addLeft (-x)) '' interior K := ⟨x, hx, neg_add_cancel x⟩
    rw [Homeomorph.image_interior] at hmem
    simpa [← image_vadd] using hmem
  exact radialFun_pos_of_zero_mem_interior hLc h0 hv

/-- For a compact set $K \subseteq E$, $x \in K$, and $v \ne 0$, the supremum $\varrho_K(x, v)$ is
attained: $x + \varrho_K(x, v) \cdot v \in K$. -/
theorem radialFunAt_smul_mem {K : Set E} (hKc : IsCompact K) {x : E} (hx : x ∈ K)
    {v : E} (hv : v ≠ 0) :
    x + radialFunAt K x v • v ∈ K := by
  have hLc : IsCompact ((-x) +ᵥ K) := by
    simpa [← image_vadd] using hKc.image (continuous_const_vadd (-x))
  have h0 : (0 : E) ∈ (-x) +ᵥ K := ⟨x, hx, neg_add_cancel x⟩
  have hmem := radialFun_smul_mem hLc h0 hv
  rw [← radialFunAt_def] at hmem
  rcases hmem with ⟨y, hy, h⟩
  simp only [vadd_eq_add] at h
  rwa [show x + radialFunAt K x v • v = y by rw [← h, add_neg_cancel_left]]

end RadialFunAt

/-! ### X-ray length -/

section XrayLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The X-ray length $X_v K(y)$ of a subset $K \subseteq E$ along the line $y + \langle v \rangle$,
measured as the one-dimensional Lebesgue measure of $\{t \in \mathbb{R} \mid
y + t (\|v\|^{-1} v) \in K\}$ when $v \ne 0$, and $0$ when $v = 0$. -/
noncomputable def xrayLength (K : Set E) (v y : E) : ℝ :=
  if ‖v‖ = 0 then 0 else volume.real {t : ℝ | y + t • (‖v‖⁻¹ • v) ∈ K}

/-- Definitional unfolding of `xrayLength`. -/
theorem xrayLength_def (K : Set E) (v y : E) :
    xrayLength K v y = if ‖v‖ = 0 then 0 else volume.real {t : ℝ | y + t • (‖v‖⁻¹ • v) ∈ K} :=
  rfl

/-- In the zero direction, the X-ray length vanishes identically. -/
@[simp, grind =]
theorem xrayLength_zero_dir (K : Set E) (y : E) : xrayLength K 0 y = 0 := by
  simp [xrayLength_def]

/-- Evaluation of `xrayLength` for a nonzero direction vector $v \ne 0$. -/
theorem xrayLength_of_ne_zero (K : Set E) {v : E} (hv : v ≠ 0) (y : E) :
    xrayLength K v y = volume.real {t : ℝ | y + t • (‖v‖⁻¹ • v) ∈ K} := by
  simp [xrayLength_def, norm_eq_zero, hv]

/-- Formula for `xrayLength` along a unit direction vector `‖v‖ = 1`. -/
theorem xrayLength_unit (K : Set E) {v : E} (hv : ‖v‖ = 1) (y : E) :
    xrayLength K v y = volume.real {t : ℝ | y + t • v ∈ K} := by
  simp [xrayLength_def, hv]

/-- The X-ray length $X_v K(y)$ is always nonnegative. -/
theorem xrayLength_nonneg (K : Set E) (v y : E) : 0 ≤ xrayLength K v y := by
  rw [xrayLength_def]
  split_ifs
  · exact le_rfl
  · exact measureReal_nonneg

/-- Negating the direction does not change the X-ray length: $X_{-v} K(y) = X_v K(y)$. -/
@[simp, grind =]
theorem xrayLength_neg_dir (K : Set E) (v y : E) : xrayLength K (-v) y = xrayLength K v y := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [xrayLength_of_ne_zero K (neg_ne_zero.mpr hv), xrayLength_of_ne_zero K hv]
    have hset : {t : ℝ | y + t • (‖-v‖⁻¹ • (-v)) ∈ K} = -{t : ℝ | y + t • (‖v‖⁻¹ • v) ∈ K} := by
      ext t; simp only [mem_ofPred_eq, mem_neg, norm_neg, smul_neg, neg_smul]
    rw [hset, volumeReal_neg]

private lemma inv_norm_smul_pos {t : ℝ} (ht : 0 < t) (v : E) :
    ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul, mul_comm t⁻¹ ‖v‖⁻¹,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- Nonzero scalar dilation of the direction leaves the X-ray length invariant: for $c \ne 0$,
$X_{c v} K(y) = X_v K(y)$. -/
theorem xrayLength_smul_dir (K : Set E) {c : ℝ} (hc : c ≠ 0) (v y : E) :
    xrayLength K (c • v) y = xrayLength K v y := by
  by_cases hv : v = 0
  · subst hv; simp
  · rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · have hpos : 0 < -c := neg_pos.mpr hc_neg
      rw [show c • v = -((-c) • v) by rw [neg_smul, neg_neg], xrayLength_neg_dir,
        xrayLength_of_ne_zero K (smul_ne_zero hpos.ne' hv), xrayLength_of_ne_zero K hv,
        inv_norm_smul_pos hpos v]
    · rw [xrayLength_of_ne_zero K (smul_ne_zero hc_pos.ne' hv), xrayLength_of_ne_zero K hv,
        inv_norm_smul_pos hc_pos v]

/-- Shifting the base point along the line of direction $v$ does not change the X-ray length:
$X_v K(y + s v) = X_v K(y)$. -/
@[simp, grind =]
theorem xrayLength_add_smul (K : Set E) (v y : E) (s : ℝ) :
    xrayLength K v (y + s • v) = xrayLength K v y := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [xrayLength_of_ne_zero K hv, xrayLength_of_ne_zero K hv]
    set u : E := ‖v‖⁻¹ • v
    have hset : {t : ℝ | (y + s • v) + t • u ∈ K} =
        (-(s * ‖v‖)) +ᵥ {t : ℝ | y + t • u ∈ K} := by
      ext t
      simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
      have hpt : (y + s • v) + t • u = y + (s * ‖v‖ + t) • u := by
        rw [add_assoc, add_smul]
        congr 1
        simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀ hnv, mul_one]
      exact ⟨fun ht ↦ ⟨s * ‖v‖ + t, by rwa [← hpt], by ring⟩,
        fun ⟨t', ht', heq⟩ ↦ by rwa [hpt, ← show t' = s * ‖v‖ + t by linarith]⟩
    rw [hset, measureReal_def, measure_vadd, ← measureReal_def]

/-- Simultaneous translation of $K$ and the base point leaves the X-ray length unchanged:
$X_v(a + K)(a + y) = X_v K(y)$. -/
@[simp, grind =]
theorem xrayLength_vadd (K : Set E) (a v y : E) :
    xrayLength (a +ᵥ K) v (a + y) = xrayLength K v y := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [xrayLength_of_ne_zero _ hv, xrayLength_of_ne_zero _ hv]
    congr 1; ext t
    simp only [mem_ofPred_eq, mem_vadd_set, vadd_eq_add, add_assoc]
    exact ⟨fun ⟨z, hz, h⟩ ↦ by rwa [← add_left_cancel h],
      fun h ↦ ⟨y + t • (‖v‖⁻¹ • v), h, rfl⟩⟩

/-- For a compact convex set $K \subseteq E$, a unit direction $v$ (`‖v‖ = 1`), and any point
$p \in K$, the X-ray length through $p$ decomposes as
$X_v K(p) = \varrho_K(p, v) + \varrho_K(p, -v)$. -/
theorem xrayLength_eq_radialFunAt_add_neg {K : Set E} (hKc : IsCompact K) (hK : Convex ℝ K)
    {v : E} (hv : ‖v‖ = 1) {p : E} (hp : p ∈ K) :
    xrayLength K v p = radialFunAt K p v + radialFunAt K p (-v) := by
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
  rw [xrayLength_unit K hv p]
  have hset : {t : ℝ | p + t • v ∈ K} = Icc (-radialFunAt K p (-v)) (radialFunAt K p v) := by
    ext t
    simp only [mem_ofPred_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [add_smul_mem_iff_le_radialFunAt hKc hK hp hv0 ht]
      exact ⟨fun h ↦ ⟨by linarith [radialFunAt_nonneg K p (-v)], h⟩, And.right⟩
    · have hpt : p + t • v = p + (-t) • (-v) := by rw [smul_neg, neg_smul, neg_neg]
      rw [hpt, add_smul_mem_iff_le_radialFunAt hKc hK hp hnv0 (by linarith)]
      exact ⟨fun h ↦ ⟨by linarith, by linarith [radialFunAt_nonneg K p v]⟩,
        fun h ↦ by linarith [h.1]⟩
  rw [hset, measureReal_def, Real.volume_Icc, sub_neg_eq_add,
    ENNReal.toReal_ofReal (add_nonneg (radialFunAt_nonneg K p v) (radialFunAt_nonneg K p (-v)))]

/-- If the line $y + \langle v \rangle$ does not intersect $K$, then $X_v K(y) = 0$. -/
theorem xrayLength_eq_zero_of_disjoint {K : Set E} {v y : E}
    (hdisj : ∀ t : ℝ, y + t • v ∉ K) :
    xrayLength K v y = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [xrayLength_of_ne_zero K hv]
    have hempty : {t : ℝ | y + t • (‖v‖⁻¹ • v) ∈ K} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [smul_smul]; exact hdisj (t * ‖v‖⁻¹)
    rw [hempty, measureReal_empty]

/-- If $K$ is contained in a closed ball $\overline{B}(x_0, R)$ with $R \ge 0$, then every X-ray
length of $K$ is bounded above by the diameter $2 R$. -/
theorem xrayLength_le_two_mul_of_subset_closedBall {K : Set E} {x₀ : E} {R : ℝ} (hR : 0 ≤ R)
    (hK : K ⊆ closedBall x₀ R) (v y : E) :
    xrayLength K v y ≤ 2 * R := by
  by_cases hv : v = 0
  · subst hv; simp; linarith
  · rw [xrayLength_of_ne_zero K hv]
    set u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    set S : Set ℝ := {t : ℝ | y + t • u ∈ K}
    rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
    · rw [hS, measureReal_empty]; linarith
    have hdiff : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ - t₂ ≤ 2 * R := fun t₁ ht₁ t₂ ht₂ ↦ by
      have hdist : dist (y + t₁ • u) (y + t₂ • u) ≤ 2 * R := by
        calc dist (y + t₁ • u) (y + t₂ • u)
            ≤ dist (y + t₁ • u) x₀ + dist x₀ (y + t₂ • u) := dist_triangle _ _ _
          _ = dist (y + t₁ • u) x₀ + dist (y + t₂ • u) x₀ := by rw [dist_comm x₀]
          _ ≤ R + R := add_le_add (mem_closedBall.mp (hK ht₁)) (mem_closedBall.mp (hK ht₂))
          _ = 2 * R := by ring
      have hnorm : dist (y + t₁ • u) (y + t₂ • u) = |t₁ - t₂| := by
        rw [dist_eq_norm, show (y + t₁ • u) - (y + t₂ • u) = (t₁ - t₂) • u by
            rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, hu, mul_one]
      exact (le_abs_self (t₁ - t₂)).trans (hnorm ▸ hdist)
    have hsub : S ⊆ Icc (sInf S) (sSup S) := fun t ht ↦
      ⟨csInf_le ⟨t₀ - 2 * R, fun s hs ↦ by linarith [hdiff t₀ ht₀ s hs]⟩ ht,
        le_csSup ⟨t₀ + 2 * R, fun s hs ↦ by linarith [hdiff s hs t₀ ht₀]⟩ ht⟩
    have hgap : sSup S - sInf S ≤ 2 * R := by
      have h1 : ∀ t₂ ∈ S, sSup S - 2 * R ≤ t₂ := fun t₂ ht₂ ↦ by
        have hsup : sSup S ≤ t₂ + 2 * R :=
          csSup_le ⟨t₀, ht₀⟩ fun t₁ ht₁ ↦ by linarith [hdiff t₁ ht₁ t₂ ht₂]
        linarith
      linarith [le_csInf ⟨t₀, ht₀⟩ h1]
    have hfin : volume (Icc (sInf S) (sSup S)) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    calc volume.real S
        ≤ volume.real (Icc (sInf S) (sSup S)) := measureReal_mono hsub hfin
      _ = (ENNReal.ofReal (sSup S - sInf S)).toReal := by rw [measureReal_def, Real.volume_Icc]
      _ ≤ (ENNReal.ofReal (2 * R)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hgap)
      _ = 2 * R := ENNReal.toReal_ofReal (by linarith)

end XrayLength

/-! ### Radial mean functional and radial mean body -/

section RadialMeanBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gardner–Zhang radial mean functional $\|v\|_{R_p K}$ of parameter $p \in \mathbb{R}$
associated with a set $K \subseteq E$: equal to $0$ at $v = 0$, to
$\exp(-\mathrm{vol}(K)^{-1} \int_K \log \varrho_K(x, v)\,dx)$ at $p = 0$, and to
$(\mathrm{vol}(K)^{-1} \int_K \varrho_K(x, v)^p\,dx)^{-1/p}$ for $p \ne 0$. -/
noncomputable def radialMeanNorm (K : Set E) (p : ℝ) (v : E) : ℝ :=
  if ‖v‖ = 0 then 0
  else if p = 0 then
    Real.exp (-(volume.real K)⁻¹ * ∫ x in K, Real.log (radialFunAt K x v))
  else
    ((volume.real K)⁻¹ * ∫ x in K, (radialFunAt K x v) ^ p) ^ (-p⁻¹)

/-- Definitional unfolding of `radialMeanNorm`. -/
theorem radialMeanNorm_def (K : Set E) (p : ℝ) (v : E) :
    radialMeanNorm K p v =
      if ‖v‖ = 0 then 0
      else if p = 0 then
        Real.exp (-(volume.real K)⁻¹ * ∫ x in K, Real.log (radialFunAt K x v))
      else
        ((volume.real K)⁻¹ * ∫ x in K, (radialFunAt K x v) ^ p) ^ (-p⁻¹) :=
  rfl

/-- The radial mean body $R_p K = \{x \in E \mid \|x\|_{R_p K} \le 1\}$ of parameter
$p \in \mathbb{R}$. -/
def radialMeanBody (K : Set E) (p : ℝ) : Set E :=
  {x : E | radialMeanNorm K p x ≤ 1}

/-- Definitional unfolding of `radialMeanBody`. -/
theorem radialMeanBody_def (K : Set E) (p : ℝ) :
    radialMeanBody K p = {x : E | radialMeanNorm K p x ≤ 1} :=
  rfl

/-- Membership characterization of `radialMeanBody`. -/
@[simp, grind =]
theorem mem_radialMeanBody {K : Set E} {p : ℝ} {x : E} :
    x ∈ radialMeanBody K p ↔ radialMeanNorm K p x ≤ 1 :=
  Iff.rfl

/-- The radial mean functional vanishes at the origin. -/
@[simp, grind =]
theorem radialMeanNorm_zero (K : Set E) (p : ℝ) : radialMeanNorm K p 0 = 0 := by
  simp [radialMeanNorm_def]

/-- Evaluation of `radialMeanNorm` at a nonzero direction $v \ne 0$ and nonzero parameter
$p \ne 0$. -/
theorem radialMeanNorm_of_ne_zero (K : Set E) {p : ℝ} (hp : p ≠ 0) {v : E} (hv : v ≠ 0) :
    radialMeanNorm K p v =
      ((volume.real K)⁻¹ * ∫ x in K, (radialFunAt K x v) ^ p) ^ (-p⁻¹) := by
  simp [radialMeanNorm_def, norm_eq_zero, hv, hp]

/-- Evaluation of `radialMeanNorm` at parameter $p = 0$ and a nonzero direction $v \ne 0$. -/
theorem radialMeanNorm_zero_param (K : Set E) {v : E} (hv : v ≠ 0) :
    radialMeanNorm K 0 v =
      Real.exp (-(volume.real K)⁻¹ * ∫ x in K, Real.log (radialFunAt K x v)) := by
  simp [radialMeanNorm_def, norm_eq_zero, hv]

/-- The radial mean functional is always nonnegative. -/
theorem radialMeanNorm_nonneg (K : Set E) (p : ℝ) (v : E) : 0 ≤ radialMeanNorm K p v := by
  rw [radialMeanNorm_def]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le
  · exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun x ↦ Real.rpow_nonneg (radialFunAt_nonneg K x v) p)) _

/-- The origin always lies in `radialMeanBody K p`. -/
theorem zero_mem_radialMeanBody (K : Set E) (p : ℝ) : (0 : E) ∈ radialMeanBody K p := by
  simp

private lemma setIntegral_vadd_eq (K : Set E) (a : E) (f : E → ℝ) :
    ∫ x in a +ᵥ K, f x = ∫ x in K, f (a + x) := by
  rw [show a +ᵥ K = (a + ·) '' K from image_vadd.symm]
  exact (measurePreserving_add_left volume a).setIntegral_image_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding f K

/-- Translation invariance of the radial mean functional:
$\|v\|_{R_p(a + K)} = \|v\|_{R_p K}$. -/
@[simp, grind =]
theorem radialMeanNorm_vadd (K : Set E) (a : E) (p : ℝ) (v : E) :
    radialMeanNorm (a +ᵥ K) p v = radialMeanNorm K p v := by
  have hvol : volume.real (a +ᵥ K) = volume.real K := by
    rw [measureReal_def, measure_vadd, ← measureReal_def]
  rw [radialMeanNorm_def, radialMeanNorm_def, hvol]
  split_ifs
  · rfl
  · rw [setIntegral_vadd_eq]; simp_rw [radialFunAt_vadd]
  · rw [setIntegral_vadd_eq]; simp_rw [radialFunAt_vadd]

/-- Translation invariance of the radial mean body: $R_p(a + K) = R_p K$. -/
@[simp, grind =]
theorem radialMeanBody_vadd (K : Set E) (a : E) (p : ℝ) :
    radialMeanBody (a +ᵥ K) p = radialMeanBody K p := by
  ext x; simp

/-- Positive $1$-homogeneity of `radialMeanNorm` for $p \ne 0$: for $t > 0$,
$\|t v\|_{R_p K} = t \|v\|_{R_p K}$. -/
theorem radialMeanNorm_smul_pos (K : Set E) {p : ℝ} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) (v : E) :
    radialMeanNorm K p (t • v) = t * radialMeanNorm K p v := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [radialMeanNorm_of_ne_zero K hp (smul_ne_zero ht.ne' hv), radialMeanNorm_of_ne_zero K hp hv]
    have hfun : (fun x : E ↦ (radialFunAt K x (t • v)) ^ p) =
        fun x : E ↦ t⁻¹ ^ p * (radialFunAt K x v) ^ p := by
      ext x
      rw [radialFunAt_smul_pos K x ht v,
        Real.mul_rpow (inv_nonneg.mpr ht.le) (radialFunAt_nonneg K x v)]
    rw [hfun, integral_const_mul]
    have hbase : 0 ≤ (volume.real K)⁻¹ * ∫ x in K, (radialFunAt K x v) ^ p :=
      mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (radialFunAt_nonneg K x v) p)
    rw [show (volume.real K)⁻¹ * (t⁻¹ ^ p * ∫ x in K, (radialFunAt K x v) ^ p) =
        t⁻¹ ^ p * ((volume.real K)⁻¹ * ∫ x in K, (radialFunAt K x v) ^ p) by ring,
      Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr ht.le) p) hbase,
      ← Real.rpow_mul (inv_nonneg.mpr ht.le), mul_neg, mul_inv_cancel₀ hp,
      Real.rpow_neg_one, inv_inv]

end RadialMeanBody

/-! ### Homogeneous functions -/

section Homogeneous

/-- A real-valued function $f \colon E \to \mathbb{R}$ is *homogeneous of degree $\alpha$* if it is
everywhere nonnegative and satisfies $f(t x) = |t|^\alpha f(x)$ for all $t \in \mathbb{R}$ and
$x \in E$. -/
def IsHomogeneousOfDegree {E : Type*} [SMul ℝ E] (α : ℝ) (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ (t : ℝ) (x : E), f (t • x) = |t| ^ α * f x

/-- Definitional unfolding of `IsHomogeneousOfDegree`. -/
theorem isHomogeneousOfDegree_def {E : Type*} [SMul ℝ E] (α : ℝ) (f : E → ℝ) :
    IsHomogeneousOfDegree α f =
      ((∀ x, 0 ≤ f x) ∧ ∀ (t : ℝ) (x : E), f (t • x) = |t| ^ α * f x) :=
  rfl

/-- Logical characterization of `IsHomogeneousOfDegree`. -/
@[simp, grind =]
theorem isHomogeneousOfDegree_iff {E : Type*} [SMul ℝ E] {α : ℝ} {f : E → ℝ} :
    IsHomogeneousOfDegree α f ↔
      (∀ x, 0 ≤ f x) ∧ ∀ (t : ℝ) (x : E), f (t • x) = |t| ^ α * f x :=
  Iff.rfl

/-- A function homogeneous of degree $\alpha$ is everywhere nonnegative. -/
theorem IsHomogeneousOfDegree.nonneg {E : Type*} [SMul ℝ E] {α : ℝ} {f : E → ℝ}
    (hf : IsHomogeneousOfDegree α f) (x : E) : 0 ≤ f x :=
  hf.1 x

/-- Scaling law for a function homogeneous of degree $\alpha$. -/
theorem IsHomogeneousOfDegree.smul {E : Type*} [SMul ℝ E] {α : ℝ} {f : E → ℝ}
    (hf : IsHomogeneousOfDegree α f) (t : ℝ) (x : E) : f (t • x) = |t| ^ α * f x :=
  hf.2 t x

/-- Positive scaling law for a function homogeneous of degree $\alpha$: for $t > 0$,
$f(t x) = t^\alpha f(x)$. -/
theorem IsHomogeneousOfDegree.smul_of_pos {E : Type*} [SMul ℝ E] {α : ℝ} {f : E → ℝ}
    (hf : IsHomogeneousOfDegree α f) {t : ℝ} (ht : 0 < t) (x : E) :
    f (t • x) = t ^ α * f x := by
  rw [hf.smul t x, abs_of_pos ht]

/-- Every function homogeneous of degree $\alpha$ is even: $f(-x) = f(x)$. -/
theorem IsHomogeneousOfDegree.neg {E : Type*} [AddCommGroup E] [Module ℝ E] {α : ℝ} {f : E → ℝ}
    (hf : IsHomogeneousOfDegree α f) (x : E) : f (-x) = f x := by
  simpa [neg_one_smul] using hf.smul (-1 : ℝ) x

end Homogeneous

/-! ### Planar 90-degree rotations -/

section PlanarRotations

/-- Counterclockwise `90`-degree rotation $L$ on `EuclideanSpace ℝ (Fin 2)`, sending
$(x_0, x_1) \mapsto (-x_1, x_0)$. -/
noncomputable def rotLeft : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ConvexBody.planarRot90

/-- Clockwise `90`-degree rotation $R = L^{-1} = -L$ on `EuclideanSpace ℝ (Fin 2)`, sending
$(x_0, x_1) \mapsto (x_1, -x_0)$. -/
noncomputable def rotRight : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ConvexBody.planarRot90.symm

/-- Definitional unfolding of `rotLeft`. -/
theorem rotLeft_def : rotLeft = ConvexBody.planarRot90 :=
  rfl

/-- Definitional unfolding of `rotRight`. -/
theorem rotRight_def : rotRight = ConvexBody.planarRot90.symm :=
  rfl

/-- First coordinate of `rotLeft x`: `(rotLeft x) 0 = -x 1`. -/
@[simp, grind =]
theorem rotLeft_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rotLeft x 0 = -x 1 :=
  ConvexBody.planarRot90_apply_zero x

/-- Second coordinate of `rotLeft x`: `(rotLeft x) 1 = x 0`. -/
@[simp, grind =]
theorem rotLeft_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rotLeft x 1 = x 0 :=
  ConvexBody.planarRot90_apply_one x

/-- First coordinate of `rotRight x`: `(rotRight x) 0 = x 1`. -/
@[simp, grind =]
theorem rotRight_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rotRight x 0 = x 1 :=
  ConvexBody.planarRot90_symm_apply_zero x

/-- Second coordinate of `rotRight x`: `(rotRight x) 1 = -x 0`. -/
@[simp, grind =]
theorem rotRight_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rotRight x 1 = -x 0 :=
  ConvexBody.planarRot90_symm_apply_one x

/-- Clockwise `90`-degree rotation equals the negation of counterclockwise `90`-degree rotation:
$R x = -L x$. -/
theorem rotRight_eq_neg_rotLeft (x : EuclideanSpace ℝ (Fin 2)) : rotRight x = -rotLeft x := by
  ext i; fin_cases i <;> simp

/-- `rotLeft` is a left inverse to `rotRight`: $L(R x) = x$. -/
@[simp, grind =]
theorem rotLeft_rotRight (x : EuclideanSpace ℝ (Fin 2)) : rotLeft (rotRight x) = x := by
  ext i; fin_cases i <;> simp

/-- `rotRight` is a left inverse to `rotLeft`: $R(L x) = x$. -/
@[simp, grind =]
theorem rotRight_rotLeft (x : EuclideanSpace ℝ (Fin 2)) : rotRight (rotLeft x) = x := by
  ext i; fin_cases i <;> simp

/-- Applying `rotLeft` twice negates every vector: $L(L x) = -x$. -/
@[simp, grind =]
theorem rotLeft_rotLeft (x : EuclideanSpace ℝ (Fin 2)) : rotLeft (rotLeft x) = -x := by
  ext i; fin_cases i <;> simp

/-- Applying `rotRight` twice negates every vector: $R(R x) = -x$. -/
@[simp, grind =]
theorem rotRight_rotRight (x : EuclideanSpace ℝ (Fin 2)) : rotRight (rotRight x) = -x := by
  ext i; fin_cases i <;> simp

/-- Adjoint identity between clockwise and counterclockwise `90`-degree rotations:
$\langle R x, y \rangle = \langle x, L y \rangle$. -/
theorem inner_rotRight_left (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotRight x, y⟫ = ⟪x, rotLeft y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [star_trivial, rotRight_apply_zero, rotRight_apply_one, rotLeft_apply_zero,
    rotLeft_apply_one]
  ring

/-- Skew-adjointness of `rotLeft`: $\langle L x, y \rangle = -\langle x, L y \rangle$. -/
theorem inner_rotLeft_left (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotLeft x, y⟫ = -⟪x, rotLeft y⟫ := by
  rw [← inner_rotRight_left, rotRight_eq_neg_rotLeft, inner_neg_left, neg_neg]

/-- Every vector in $\mathbb{R}^2$ is orthogonal to its counterclockwise `90`-degree rotation:
$\langle L x, x \rangle = 0$. -/
@[simp, grind =]
theorem inner_rotLeft_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪rotLeft x, x⟫ = 0 :=
  ConvexBody.inner_planarRot90_self x

/-- Every vector in $\mathbb{R}^2$ is orthogonal to its clockwise `90`-degree rotation:
$\langle R x, x \rangle = 0$. -/
@[simp, grind =]
theorem inner_rotRight_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪rotRight x, x⟫ = 0 := by
  rw [rotRight_eq_neg_rotLeft, inner_neg_left, inner_rotLeft_self, neg_zero]

/-- Determinant formula for $\langle L x, y \rangle$:
$\langle L x, y \rangle = x_0 y_1 - x_1 y_0$. -/
theorem inner_rotLeft_eq_det (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotLeft x, y⟫ = x 0 * y 1 - x 1 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, rotLeft_apply_zero, rotLeft_apply_one]
  ring

/-- `rotLeft` preserves the Euclidean norm. -/
theorem norm_rotLeft (x : EuclideanSpace ℝ (Fin 2)) : ‖rotLeft x‖ = ‖x‖ :=
  rotLeft.norm_map x

/-- `rotRight` preserves the Euclidean norm. -/
theorem norm_rotRight (x : EuclideanSpace ℝ (Fin 2)) : ‖rotRight x‖ = ‖x‖ :=
  rotRight.norm_map x

end PlanarRotations

/-! ### Planar cones -/

section PlanarCones

/-- A closed planar cone outside the origin determined by two normal vectors $v_1, v_2$:
$\{x \in \mathbb{R}^2 \setminus \{0\} \mid \langle x, v_1 \rangle \ge 0,\;
\langle x, v_2 \rangle \ge 0\}$. -/
def closedConeOutsideOrigin (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ≠ 0 ∧ 0 ≤ ⟪x, v₁⟫ ∧ 0 ≤ ⟪x, v₂⟫}

/-- Definitional unfolding of `closedConeOutsideOrigin`. -/
theorem closedConeOutsideOrigin_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    closedConeOutsideOrigin v₁ v₂ = {x | x ≠ 0 ∧ 0 ≤ ⟪x, v₁⟫ ∧ 0 ≤ ⟪x, v₂⟫} :=
  rfl

/-- Membership characterization for `closedConeOutsideOrigin`. -/
@[simp, grind =]
theorem mem_closedConeOutsideOrigin {v₁ v₂ x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedConeOutsideOrigin v₁ v₂ ↔ x ≠ 0 ∧ 0 ≤ ⟪x, v₁⟫ ∧ 0 ≤ ⟪x, v₂⟫ :=
  Iff.rfl

/-- An open planar cone determined by two normal vectors $v_1, v_2$:
$\{x \in \mathbb{R}^2 \mid \langle x, v_1 \rangle > 0,\; \langle x, v_2 \rangle > 0\}$. -/
def openCone (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < ⟪x, v₁⟫ ∧ 0 < ⟪x, v₂⟫}

/-- Definitional unfolding of `openCone`. -/
theorem openCone_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    openCone v₁ v₂ = {x | 0 < ⟪x, v₁⟫ ∧ 0 < ⟪x, v₂⟫} :=
  rfl

/-- Membership characterization for `openCone`. -/
@[simp, grind =]
theorem mem_openCone {v₁ v₂ x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openCone v₁ v₂ ↔ 0 < ⟪x, v₁⟫ ∧ 0 < ⟪x, v₂⟫ :=
  Iff.rfl

/-- The origin never belongs to `closedConeOutsideOrigin v₁ v₂`. -/
theorem zero_notMem_closedConeOutsideOrigin (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ closedConeOutsideOrigin v₁ v₂ := by
  simp

/-- The origin never belongs to `openCone v₁ v₂`. -/
theorem zero_notMem_openCone (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ openCone v₁ v₂ := by
  simp

/-- Every open planar cone `openCone v₁ v₂` is an open subset of $\mathbb{R}^2$. -/
theorem isOpen_openCone (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : IsOpen (openCone v₁ v₂) := by
  rw [show openCone v₁ v₂ =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < ⟪x, v₁⟫} ∩
      {x : EuclideanSpace ℝ (Fin 2) | 0 < ⟪x, v₂⟫} from rfl]
  exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
    (isOpen_lt continuous_const (continuous_id.inner continuous_const))

/-- Every open planar cone `openCone v₁ v₂` is convex. -/
theorem convex_openCone (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (openCone v₁ v₂) := by
  intro x hx y hy a b ha hb hab
  rw [mem_openCone] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp [hy.1, hy.2]
  · exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

/-- Open planar cones are closed under positive scalar multiplication. -/
theorem smul_mem_openCone_of_pos {v₁ v₂ x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 < t)
    (hx : x ∈ openCone v₁ v₂) : t • x ∈ openCone v₁ v₂ := by
  rw [mem_openCone] at hx ⊢
  rw [real_inner_smul_left, real_inner_smul_left]
  exact ⟨mul_pos ht hx.1, mul_pos ht hx.2⟩

/-- Closed planar cones outside the origin are closed under positive scalar multiplication. -/
theorem smul_mem_closedConeOutsideOrigin_of_pos {v₁ v₂ x : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht : 0 < t) (hx : x ∈ closedConeOutsideOrigin v₁ v₂) :
    t • x ∈ closedConeOutsideOrigin v₁ v₂ := by
  rw [mem_closedConeOutsideOrigin] at hx ⊢
  rw [real_inner_smul_left, real_inner_smul_left]
  exact ⟨smul_ne_zero ht.ne' hx.1, mul_nonneg ht.le hx.2.1, mul_nonneg ht.le hx.2.2⟩

/-- Every open planar cone is contained in the corresponding closed cone outside the origin. -/
theorem openCone_subset_closedConeOutsideOrigin (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    openCone v₁ v₂ ⊆ closedConeOutsideOrigin v₁ v₂ := by
  intro x hx
  rw [mem_openCone] at hx
  refine ⟨fun hx0 ↦ ?_, hx.1.le, hx.2.le⟩
  rw [hx0, inner_zero_left] at hx
  exact lt_irrefl 0 hx.1

end PlanarCones

/-! ### Convex polygons and no opposite parallel sides -/

section ConvexPolygons

/-- Cyclic successor index $(i + 1) \bmod k$ in `Fin k` for $k > 0$. -/
def nextFin {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- Definitional unfolding of `nextFin`. -/
theorem nextFin_def {k : ℕ} (hk : 0 < k) (i : Fin k) :
    nextFin hk i = ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ :=
  rfl

/-- Underlying natural-number value of `nextFin`. -/
@[simp, grind =]
theorem val_nextFin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (nextFin hk i).1 = (i.1 + 1) % k :=
  rfl

/-- A cyclic sequence of vertices $q \colon \mathrm{Fin}\,k \to \mathbb{R}^2$ ($k \ge 3$) is a
polygonal boundary representation of $K \subseteq \mathbb{R}^2$ if $K$ is a full-dimensional convex
body equal to $\mathrm{conv}(\mathrm{range}\,q)$, consecutive vertices are distinct, the boundary
$\partial K$ is the union of the closed side segments $[q_i, q_{i+1}]$, and the open side segments
$(q_i, q_{i+1})$ are pairwise disjoint. -/
structure IsPolygonBoundary (K : Set (EuclideanSpace ℝ (Fin 2))) {k : ℕ}
    (q : Fin k → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The polygon has at least three vertices. -/
  three_le : 3 ≤ k
  /-- `K` is a full-dimensional convex body in `ℝ²`. -/
  isConvexBody : IsConvexBody K
  /-- `K` equals the convex hull of the vertex set. -/
  eq_convexHull : K = convexHull ℝ (range q)
  /-- Consecutive cyclic vertices are distinct. -/
  ne_next : ∀ i : Fin k, q i ≠ q (nextFin (by omega) i)
  /-- The boundary of `K` is the union of the closed side segments. -/
  frontier_eq :
    frontier K = ⋃ i : Fin k, segment ℝ (q i) (q (nextFin (by omega) i))
  /-- Open side segments of distinct indices are pairwise disjoint. -/
  pairwise_disjoint_openSegment :
    Pairwise fun i j : Fin k ↦
      Disjoint (openSegment ℝ (q i) (q (nextFin (by omega) i)))
        (openSegment ℝ (q j) (q (nextFin (by omega) j)))

/-- A polygonal boundary representation has strictly positive vertex count $k > 0$. -/
theorem IsPolygonBoundary.pos_k {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hq : IsPolygonBoundary K q) : 0 < k :=
  lt_of_lt_of_le (by decide : 0 < 3) hq.three_le

/-- Translating a polygon and its vertices by a vector $a \in \mathbb{R}^2$ preserves polygonal
boundary representations. -/
theorem IsPolygonBoundary.vadd {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hq : IsPolygonBoundary K q)
    (a : EuclideanSpace ℝ (Fin 2)) :
    IsPolygonBoundary (a +ᵥ K) (fun i ↦ a + q i) := by
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineMap.const ℝ _ a + AffineMap.id ℝ _
  have hvadd_eq : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), a +ᵥ s = f '' s := fun s ↦ by
    ext x; simp [f, mem_vadd_set, mem_image]
  refine ⟨hq.three_le, hq.isConvexBody.vadd a, ?_, ?_, ?_, ?_⟩
  · rw [hvadd_eq, hq.eq_convexHull, f.image_convexHull, ← range_comp]; rfl
  · intro i h; exact hq.ne_next i (add_left_cancel h)
  · have hfront : frontier (a +ᵥ K) = (Homeomorph.addLeft a) '' frontier K := by
      rw [← image_vadd]
      exact Homeomorph.image_frontier (Homeomorph.addLeft a) K |>.symm
    rw [hfront, hq.frontier_eq, image_iUnion]
    refine iUnion_congr fun i ↦ ?_
    change f '' segment ℝ (q i) (q (nextFin hq.pos_k i)) = _
    rw [image_segment]; rfl
  · intro i j hij
    have himg : Disjoint (f '' openSegment ℝ (q i) (q (nextFin hq.pos_k i)))
        (f '' openSegment ℝ (q j) (q (nextFin hq.pos_k j))) :=
      disjoint_image_of_injective (add_right_injective a) (hq.pairwise_disjoint_openSegment hij)
    rwa [image_openSegment, image_openSegment] at himg

/-- A planar subset $K \subseteq \mathbb{R}^2$ is a *convex polygon* if it admits a polygonal
boundary representation `IsPolygonBoundary K q`. -/
def IsConvexPolygon (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)), IsPolygonBoundary K q

/-- Definitional unfolding of `IsConvexPolygon`. -/
theorem isConvexPolygon_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsConvexPolygon K = ∃ (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)), IsPolygonBoundary K q :=
  rfl

/-- Logical characterization of `IsConvexPolygon`. -/
@[simp, grind =]
theorem isConvexPolygon_iff {K : Set (EuclideanSpace ℝ (Fin 2))} :
    IsConvexPolygon K ↔ ∃ (k : ℕ) (q : Fin k → EuclideanSpace ℝ (Fin 2)), IsPolygonBoundary K q :=
  Iff.rfl

/-- Every convex polygon is a full-dimensional convex body. -/
theorem IsConvexPolygon.isConvexBody {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexPolygon K) : IsConvexBody K :=
  let ⟨_, _, hq⟩ := hK; hq.isConvexBody

/-- Translation preserves convex polygons. -/
theorem IsConvexPolygon.vadd {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexPolygon K) (a : EuclideanSpace ℝ (Fin 2)) :
    IsConvexPolygon (a +ᵥ K) :=
  let ⟨k, q, hq⟩ := hK; ⟨k, fun i ↦ a + q i, hq.vadd a⟩

/-- A planar subset $K \subseteq \mathbb{R}^2$ has *no opposite parallel sides* if for every
nonzero direction $u \in \mathbb{R}^2$, at least one of the two opposite supporting faces
$\{x \in K \mid \forall y \in K,\, \langle y, u \rangle \le \langle x, u \rangle\}$ and
$\{x \in K \mid \forall y \in K,\, \langle y, -u \rangle \le \langle x, -u \rangle\}$ contains at
most one point. -/
def HasNoOppositeParallelSides (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
    ({x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}).Subsingleton ∨
    ({x ∈ K | ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪x, -u⟫}).Subsingleton

/-- Definitional unfolding of `HasNoOppositeParallelSides`. -/
theorem hasNoOppositeParallelSides_def (K : Set (EuclideanSpace ℝ (Fin 2))) :
    HasNoOppositeParallelSides K =
      ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
        ({x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}).Subsingleton ∨
        ({x ∈ K | ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪x, -u⟫}).Subsingleton :=
  rfl

/-- Logical characterization of `HasNoOppositeParallelSides`. -/
@[simp, grind =]
theorem hasNoOppositeParallelSides_iff {K : Set (EuclideanSpace ℝ (Fin 2))} :
    HasNoOppositeParallelSides K ↔
      ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
        ({x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}).Subsingleton ∨
        ({x ∈ K | ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪x, -u⟫}).Subsingleton :=
  Iff.rfl

private lemma subsingleton_supportFace_vadd {K : Set (EuclideanSpace ℝ (Fin 2))}
    {a u : EuclideanSpace ℝ (Fin 2)}
    (h : ({x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}).Subsingleton) :
    ({x ∈ a +ᵥ K | ∀ y ∈ a +ᵥ K, ⟪y, u⟫ ≤ ⟪x, u⟫}).Subsingleton := by
  rintro x₁ ⟨⟨z₁, hz₁, rfl⟩, hx₁⟩ x₂ ⟨⟨z₂, hz₂, rfl⟩, hx₂⟩
  have hmem : ∀ z ∈ K, (∀ y ∈ a +ᵥ K, ⟪y, u⟫ ≤ ⟪a + z, u⟫) →
      z ∈ {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫} := fun z hz hmax ↦
    ⟨hz, fun y hy ↦ by
      have := hmax (a + y) ⟨y, hy, rfl⟩
      rw [inner_add_left, inner_add_left] at this; linarith⟩
  simp [h (hmem z₁ hz₁ hx₁) (hmem z₂ hz₂ hx₂)]

/-- Translation preserves the `HasNoOppositeParallelSides` property. -/
theorem HasNoOppositeParallelSides.vadd {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : HasNoOppositeParallelSides K) (a : EuclideanSpace ℝ (Fin 2)) :
    HasNoOppositeParallelSides (a +ᵥ K) := fun u hu ↦
  (hK u hu).imp subsingleton_supportFace_vadd subsingleton_supportFace_vadd

private lemma eq_smul_rotLeft_of_inner_eq_zero {d w : EuclideanSpace ℝ (Fin 2)}
    (hd : d ≠ 0) (horth : ⟪d, w⟫ = 0) :
    w = (⟪rotLeft d, w⟫ / ‖d‖ ^ 2) • rotLeft d := by
  have hsq_ne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hd).ne'
  have hnorm_sq : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hdw : d 0 * w 0 + d 1 * w 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at horth
    simpa [mul_comm] using horth
  rw [inner_rotLeft_eq_det]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, rotLeft_apply_zero]
    apply mul_right_cancel₀ hsq_ne
    rw [show (d 0 * w 1 - d 1 * w 0) / ‖d‖ ^ 2 * (-d 1) * ‖d‖ ^ 2 =
        (d 0 * w 1 - d 1 * w 0) * (-d 1) by field_simp [hsq_ne], hnorm_sq]
    linear_combination d 0 * hdw
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, rotLeft_apply_one]
    apply mul_right_cancel₀ hsq_ne
    rw [show (d 0 * w 1 - d 1 * w 0) / ‖d‖ ^ 2 * d 0 * ‖d‖ ^ 2 =
        (d 0 * w 1 - d 1 * w 0) * d 0 by field_simp [hsq_ne], hnorm_sq]
    linear_combination d 1 * hdw

private lemma polygon_side_support_normal {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hq : IsPolygonBoundary K q) (i : Fin k) :
    let u := rotLeft (q (nextFin hq.pos_k i) - q i)
    (q i ∈ {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫} ∧
      q (nextFin hq.pos_k i) ∈ {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}) ∨
    (q i ∈ {x ∈ K | ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪x, -u⟫} ∧
      q (nextFin hq.pos_k i) ∈ {x ∈ K | ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪x, -u⟫}) := by
  intro u
  set i' : Fin k := nextFin hq.pos_k i
  set d : EuclideanSpace ℝ (Fin 2) := q i' - q i
  have hd : d ≠ 0 := sub_ne_zero.mpr (hq.ne_next i).symm
  have hqi_mem : q i ∈ K := hq.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i, rfl⟩
  have hqi'_mem : q i' ∈ K := hq.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i', rfl⟩
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • q i + (1 / 2 : ℝ) • q i'
  have hm_front : m ∈ frontier K := by
    rw [hq.frontier_eq]
    exact mem_iUnion.mpr ⟨i, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    hq.isConvexBody.convex.interior isOpen_interior hm_front.2
  set w : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
  have hfw : ∀ y, f y = ⟪y, w⟫ := fun y ↦ by
    rw [real_inner_comm]
    exact ((InnerProductSpace.toDual ℝ _).apply_symm_apply f ▸ rfl :
      f y = InnerProductSpace.toDual ℝ _ w y)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    obtain ⟨y₀, hy₀⟩ := hq.isConvexBody.nonempty_interior
    have hlt := hf y₀ hy₀
    rw [hfw y₀, hfw m, hw0, inner_zero_right, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  have hle_K : ∀ y ∈ K, ⟪y, w⟫ ≤ ⟪m, w⟫ := by
    have hcl : closure (interior K) = K := by
      rw [hq.isConvexBody.convex.closure_interior_eq_closure_of_nonempty_interior
        hq.isConvexBody.nonempty_interior, hq.isConvexBody.isClosed.closure_eq]
    intro y hy
    rw [← hcl] at hy
    exact closure_minimal
      (fun z hz ↦ by have hlt := hf z hz; rw [hfw z, hfw m] at hlt; exact hlt.le)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const) hy
  have hqi_le : ⟪q i, w⟫ ≤ ⟪m, w⟫ := hle_K (q i) hqi_mem
  have hqi'_le : ⟪q i', w⟫ ≤ ⟪m, w⟫ := hle_K (q i') hqi'_mem
  have hm_eq : ⟪m, w⟫ = (1 / 2 : ℝ) * ⟪q i, w⟫ + (1 / 2 : ℝ) * ⟪q i', w⟫ := by
    simp only [m, inner_add_left, real_inner_smul_left]
  have horth : ⟪d, w⟫ = 0 := by rw [inner_sub_left]; linarith
  set t : ℝ := ⟪rotLeft d, w⟫ / ‖d‖ ^ 2
  have hw_eq : w = t • u := eq_smul_rotLeft_of_inner_eq_zero hd horth
  have ht_ne : t ≠ 0 := fun ht0 ↦ hw_ne (by simpa [ht0] using hw_eq)
  have hdu : ⟪q i', u⟫ = ⟪q i, u⟫ := by
    have h0 : ⟪d, u⟫ = 0 := by rw [real_inner_comm]; exact inner_rotLeft_self d
    rw [inner_sub_left] at h0; linarith
  have hmu : ⟪m, u⟫ = ⟪q i, u⟫ := by
    simp only [m, inner_add_left, real_inner_smul_left, hdu]; ring
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · right
    have hmax : ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪q i, -u⟫ := fun y hy ↦ by
      have h1 := hle_K y hy
      rw [hw_eq, real_inner_smul_right, real_inner_smul_right, hmu] at h1
      rw [inner_neg_right, inner_neg_right]; nlinarith
    exact ⟨⟨hqi_mem, hmax⟩, ⟨hqi'_mem, fun y hy ↦ by
      have h := hmax y hy; rw [inner_neg_right, inner_neg_right] at h ⊢; linarith⟩⟩
  · left
    have hmax : ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪q i, u⟫ := fun y hy ↦ by
      have h1 := hle_K y hy
      rw [hw_eq, real_inner_smul_right, real_inner_smul_right, hmu] at h1
      nlinarith
    exact ⟨⟨hqi_mem, hmax⟩, ⟨hqi'_mem, fun y hy ↦ by rw [hdu]; exact hmax y hy⟩⟩

/-- **Parallel-side bridge lemma**: if a planar convex polygon $K$ has no opposite parallel sides,
then any two parallel sides of $K$ must lie on the same line:
$\langle L(q_{i+1} - q_i),\, q_{j+1} - q_j \rangle = 0 \implies
\langle L(q_{i+1} - q_i),\, q_j - q_i \rangle = 0$. -/
theorem HasNoOppositeParallelSides.not_opposite_parallel_sides
    {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hq : IsPolygonBoundary K q) (hno : HasNoOppositeParallelSides K) (i j : Fin k)
    (hpar : ⟪rotLeft (q (nextFin hq.pos_k i) - q i),
      q (nextFin hq.pos_k j) - q j⟫ = 0) :
    ⟪rotLeft (q (nextFin hq.pos_k i) - q i), q j - q i⟫ = 0 := by
  set i' : Fin k := nextFin hq.pos_k i
  set j' : Fin k := nextFin hq.pos_k j
  set dᵢ : EuclideanSpace ℝ (Fin 2) := q i' - q i
  set dⱼ : EuclideanSpace ℝ (Fin 2) := q j' - q j
  set u : EuclideanSpace ℝ (Fin 2) := rotLeft dᵢ
  set uⱼ : EuclideanSpace ℝ (Fin 2) := rotLeft dⱼ
  have hdᵢ : dᵢ ≠ 0 := sub_ne_zero.mpr (hq.ne_next i).symm
  have hdⱼ : dⱼ ≠ 0 := sub_ne_zero.mpr (hq.ne_next j).symm
  have hu : u ≠ 0 := fun h0 ↦ hdᵢ (by simpa [u] using congrArg rotRight h0)
  have hdⱼ_eq := eq_smul_rotLeft_of_inner_eq_zero hu hpar
  set c : ℝ := -(⟪rotLeft u, dⱼ⟫ / ‖u‖ ^ 2)
  have hdⱼ_smul : dⱼ = c • dᵢ := by
    calc dⱼ = (⟪rotLeft u, dⱼ⟫ / ‖u‖ ^ 2) • rotLeft u := hdⱼ_eq
      _ = (⟪rotLeft u, dⱼ⟫ / ‖u‖ ^ 2) • (-dᵢ) := by rw [rotLeft_rotLeft]
      _ = c • dᵢ := by rw [smul_neg, ← neg_smul]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hdⱼ (by simpa [hc0] using hdⱼ_smul)
  have huⱼ_eq : uⱼ = c • u := by change rotLeft dⱼ = c • rotLeft dᵢ; rw [hdⱼ_smul, map_smul]
  set Fpos : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ K | ∀ y ∈ K, ⟪y, u⟫ ≤ ⟪x, u⟫}
  set Fneg : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ K | ∀ y ∈ K, ⟪y, -u⟫ ≤ ⟪x, -u⟫}
  have hi_face : (q i ∈ Fpos ∧ q i' ∈ Fpos) ∨ (q i ∈ Fneg ∧ q i' ∈ Fneg) :=
    polygon_side_support_normal hq i
  have hj_face_raw :
      (q j ∈ {x ∈ K | ∀ y ∈ K, ⟪y, uⱼ⟫ ≤ ⟪x, uⱼ⟫} ∧
        q j' ∈ {x ∈ K | ∀ y ∈ K, ⟪y, uⱼ⟫ ≤ ⟪x, uⱼ⟫}) ∨
      (q j ∈ {x ∈ K | ∀ y ∈ K, ⟪y, -uⱼ⟫ ≤ ⟪x, -uⱼ⟫} ∧
        q j' ∈ {x ∈ K | ∀ y ∈ K, ⟪y, -uⱼ⟫ ≤ ⟪x, -uⱼ⟫}) :=
    polygon_side_support_normal hq j
  have hscale : ∀ {s : ℝ} (_ : 0 < s) {v x : EuclideanSpace ℝ (Fin 2)},
      x ∈ {z ∈ K | ∀ y ∈ K, ⟪y, s • v⟫ ≤ ⟪z, s • v⟫} →
      x ∈ {z ∈ K | ∀ y ∈ K, ⟪y, v⟫ ≤ ⟪z, v⟫} := fun hs _ _ ⟨hxK, hmax⟩ ↦
    ⟨hxK, fun y hy ↦ by
      have h1 := hmax y hy; rw [real_inner_smul_right, real_inner_smul_right] at h1; nlinarith⟩
  have hj_face : (q j ∈ Fpos ∧ q j' ∈ Fpos) ∨ (q j ∈ Fneg ∧ q j' ∈ Fneg) := by
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have hnc : 0 < -c := neg_pos.mpr hc_neg
      rcases hj_face_raw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        rw [show uⱼ = (-c) • (-u) by rw [huⱼ_eq, smul_neg, neg_smul, neg_neg]] at h1 h2
        exact ⟨hscale hnc h1, hscale hnc h2⟩
      · left
        rw [show -uⱼ = (-c) • u by rw [huⱼ_eq, ← neg_smul]] at h1 h2
        exact ⟨hscale hnc h1, hscale hnc h2⟩
    · rcases hj_face_raw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [huⱼ_eq] at h1 h2; exact ⟨hscale hc_pos h1, hscale hc_pos h2⟩
      · right; rw [show -uⱼ = c • (-u) by rw [huⱼ_eq, smul_neg]] at h1 h2
        exact ⟨hscale hc_pos h1, hscale hc_pos h2⟩
  have hqi_u_eq_qj_u : ⟪q j, u⟫ = ⟪q i, u⟫ := by
    rcases hno u hu with hFpos_sub | hFneg_sub
    · have hi_neg : q i ∈ Fneg := hi_face.elim
        (fun ⟨h1, h2⟩ ↦ absurd (hFpos_sub h1 h2) (hq.ne_next i)) And.left
      have hj_neg : q j ∈ Fneg := hj_face.elim
        (fun ⟨h1, h2⟩ ↦ absurd (hFpos_sub h1 h2) (hq.ne_next j)) And.left
      have h1 := hi_neg.2 (q j) hj_neg.1
      have h2 := hj_neg.2 (q i) hi_neg.1
      rw [inner_neg_right, inner_neg_right] at h1 h2; linarith
    · have hi_pos : q i ∈ Fpos := hi_face.elim And.left
        (fun ⟨h1, h2⟩ ↦ absurd (hFneg_sub h1 h2) (hq.ne_next i))
      have hj_pos : q j ∈ Fpos := hj_face.elim And.left
        (fun ⟨h1, h2⟩ ↦ absurd (hFneg_sub h1 h2) (hq.ne_next j))
      exact le_antisymm (hi_pos.2 (q j) hj_pos.1) (hj_pos.2 (q i) hi_pos.1)
  rw [real_inner_comm, inner_sub_left, hqi_u_eq_qj_u, sub_self]

/-! ### Non-vacuity and sharpness witnesses -/

/-- The standard right triangle
$\{(x_0, x_1) \in \mathbb{R}^2 \mid x_0 \ge 0,\; x_1 \ge 0,\; x_0 + x_1 \le 1\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def stdTriangle2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

/-- Definitional unfolding of `stdTriangle2`. -/
theorem stdTriangle2_def :
    stdTriangle2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} :=
  rfl

/-- Membership characterization for `stdTriangle2`. -/
@[simp, grind =]
theorem mem_stdTriangle2 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ stdTriangle2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 :=
  Iff.rfl

private lemma isClosed_stdTriangle2 : IsClosed stdTriangle2 := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  rw [show stdTriangle2 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
      ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 1}) by ext x; simp]
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le (hc0.add hc1) continuous_const))

private lemma mem_ball_of_coords_dist_sq {x y : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (hsq : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 < ε ^ 2) : y ∈ ball x ε := by
  rw [mem_ball, dist_eq_norm]
  have hnorm_sq : ‖y - x‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  nlinarith [norm_nonneg (y - x)]

private lemma interior_stdTriangle2 :
    interior stdTriangle2 = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hsub : ball x ε ⊆ stdTriangle2 := hball.trans interior_subset
    have h0 : 0 < x 0 := by
      have hy := (mem_stdTriangle2.mp (hsub (mem_ball_of_coords_dist_sq hε
        (y := WithLp.toLp 2 ![x 0 - ε / 2, x 1]) (by simp; nlinarith)))).1
      simp only [Matrix.cons_val_zero] at hy; linarith
    have h1 : 0 < x 1 := by
      have hy := (mem_stdTriangle2.mp (hsub (mem_ball_of_coords_dist_sq hε
        (y := WithLp.toLp 2 ![x 0, x 1 - ε / 2]) (by simp; nlinarith)))).2.1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy; linarith
    have hsum : x 0 + x 1 < 1 := by
      have hy := (mem_stdTriangle2.mp (hsub (mem_ball_of_coords_dist_sq hε
        (y := WithLp.toLp 2 ![x 0 + ε / 4, x 1 + ε / 4]) (by simp; nlinarith)))).2.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy; linarith
    exact ⟨h0, h1, hsum⟩
  · refine interior_maximal (fun x hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) ?_
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    rw [show {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1} =
        {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} ∩
        ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 < 1}) by ext x; simp]
    exact (isOpen_lt continuous_const hc0).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt (hc0.add hc1) continuous_const))

/-- The standard right triangle `stdTriangle2` is a full-dimensional convex body. -/
theorem isConvexBody_stdTriangle2 : IsConvexBody stdTriangle2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    rw [mem_stdTriangle2] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ a * x 0 + b * y 0; nlinarith
    · change 0 ≤ a * x 1 + b * y 1; nlinarith
    · change (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 1; nlinarith
  · refine (isConvexBody_symmUnitCube 2).isCompact.of_isClosed_subset isClosed_stdTriangle2 ?_
    intro x hx i
    rw [mem_stdTriangle2] at hx
    fin_cases i
    · change |x 0| ≤ 1; rw [abs_of_nonneg hx.1]; linarith
    · change |x 1| ≤ 1; rw [abs_of_nonneg hx.2.1]; linarith
  · refine ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], ?_⟩
    rw [interior_stdTriangle2]; norm_num

private def stdTriangle2Verts : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, 1]

/-- Non-vacuity witness: the standard right triangle `stdTriangle2` is a convex polygon. -/
theorem isConvexPolygon_stdTriangle2 : IsConvexPolygon stdTriangle2 := by
  refine ⟨3, stdTriangle2Verts, ⟨le_rfl, isConvexBody_stdTriangle2, ?_, ?_, ?_, ?_⟩⟩
  · refine Subset.antisymm ?_ ?_
    · intro x hx
      rw [mem_stdTriangle2] at hx
      have hv0 : stdTriangle2Verts 0 ∈ convexHull ℝ (range stdTriangle2Verts) :=
        subset_convexHull ℝ _ ⟨0, rfl⟩
      have hv1 : stdTriangle2Verts 1 ∈ convexHull ℝ (range stdTriangle2Verts) :=
        subset_convexHull ℝ _ ⟨1, rfl⟩
      have hv2 : stdTriangle2Verts 2 ∈ convexHull ℝ (range stdTriangle2Verts) :=
        subset_convexHull ℝ _ ⟨2, rfl⟩
      rcases eq_or_lt_of_le (add_nonneg hx.1 hx.2.1) with hs0 | hs_pos
      · have hxeq : x = stdTriangle2Verts 0 := by
          ext i; fin_cases i <;> simp [stdTriangle2Verts, show x 0 = 0 by linarith,
            show x 1 = 0 by linarith]
        rwa [hxeq]
      · set s : ℝ := x 0 + x 1
        have hm : (x 0 / s) • stdTriangle2Verts 1 + (x 1 / s) • stdTriangle2Verts 2 ∈
            convexHull ℝ (range stdTriangle2Verts) :=
          convex_convexHull ℝ _ hv1 hv2 (div_nonneg hx.1 hs_pos.le) (div_nonneg hx.2.1 hs_pos.le)
            (by rw [← add_div, div_self hs_pos.ne'])
        have hcomb := convex_convexHull ℝ _ hv0 hm (sub_nonneg.mpr hx.2.2) hs_pos.le
          (sub_add_cancel 1 s)
        have hxeq : (1 - s) • stdTriangle2Verts 0 +
            s • ((x 0 / s) • stdTriangle2Verts 1 + (x 1 / s) • stdTriangle2Verts 2) = x := by
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              stdTriangle2Verts, Matrix.cons_val_zero, mul_zero, zero_add, mul_one, add_zero]
            exact mul_div_cancel₀ (x 0) hs_pos.ne'
          · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              stdTriangle2Verts, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add,
              mul_one]
            exact mul_div_cancel₀ (x 1) hs_pos.ne'
        rwa [hxeq] at hcomb
    · refine convexHull_min ?_ isConvexBody_stdTriangle2.convex
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [stdTriangle2Verts, mem_stdTriangle2]
  · intro i h
    fin_cases i
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [stdTriangle2Verts, nextFin] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [stdTriangle2Verts, nextFin] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [stdTriangle2Verts, nextFin] at this
  · rw [frontier, isClosed_stdTriangle2.closure_eq, interior_stdTriangle2]
    ext x
    simp only [mem_sdiff, mem_stdTriangle2, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨⟨hx0, hx1, hsum⟩, hnot⟩
      have hbd : x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1 := by
        by_contra h; push Not at h
        exact hnot ⟨lt_of_le_of_ne hx0 (Ne.symm h.1),
          lt_of_le_of_ne hx1 (Ne.symm h.2.1), lt_of_le_of_ne hsum h.2.2⟩
      rcases hbd with h0 | h1 | h12
      · refine ⟨2, x 1, 1 - x 1, hx1, by linarith, by ring, ?_⟩
        ext i; fin_cases i <;> simp [stdTriangle2Verts, nextFin, h0]
      · refine ⟨0, 1 - x 0, x 0, by linarith, hx0, by ring, ?_⟩
        ext i; fin_cases i <;> simp [stdTriangle2Verts, nextFin, h1]
      · refine ⟨1, x 0, x 1, hx0, hx1, h12, ?_⟩
        ext i; fin_cases i <;> simp [stdTriangle2Verts, nextFin]
    · rintro ⟨i, a, b, ha, hb, hab, rfl⟩
      fin_cases i
      · refine ⟨⟨by simp [stdTriangle2Verts, nextFin, hb], by simp [stdTriangle2Verts, nextFin],
          by simp [stdTriangle2Verts, nextFin]; linarith⟩,
          fun h ↦ by simp [stdTriangle2Verts, nextFin] at h⟩
      · refine ⟨⟨by simp [stdTriangle2Verts, nextFin, ha], by simp [stdTriangle2Verts, nextFin, hb],
          by simp [stdTriangle2Verts, nextFin]; linarith⟩,
          fun h ↦ by simp [stdTriangle2Verts, nextFin] at h; linarith⟩
      · refine ⟨⟨by simp [stdTriangle2Verts, nextFin], by simp [stdTriangle2Verts, nextFin, ha],
          by simp [stdTriangle2Verts, nextFin]; linarith⟩,
          fun h ↦ by simp [stdTriangle2Verts, nextFin] at h⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩ ⟨c, d, hc, hd, hcd, hEq⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp [stdTriangle2Verts, nextFin] at h1; linarith
    · simp [stdTriangle2Verts, nextFin] at h0; linarith
    · simp [stdTriangle2Verts, nextFin] at h1; linarith
    · exact hij rfl
    · simp [stdTriangle2Verts, nextFin] at h0; linarith
    · simp [stdTriangle2Verts, nextFin] at h0; linarith
    · simp [stdTriangle2Verts, nextFin] at h0; linarith
    · exact hij rfl

private lemma subsingleton_stdTriangle2_face_origin {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : v 0 < 0) (hv1 : v 1 < 0) :
    ({x ∈ stdTriangle2 | ∀ y ∈ stdTriangle2, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := by
  have heq : ∀ x ∈ stdTriangle2, (∀ y ∈ stdTriangle2, ⟪y, v⟫ ≤ ⟪x, v⟫) → x = 0 := fun x hx hm ↦ by
    have hle := hm 0 (by simp)
    rw [inner_zero_left, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two] at hle
    simp only [star_trivial] at hle; rw [mem_stdTriangle2] at hx
    ext i; fin_cases i <;> simp [show x 0 = 0 by nlinarith, show x 1 = 0 by nlinarith]
  rintro x₁ ⟨hx₁, hm₁⟩ x₂ ⟨hx₂, hm₂⟩; rw [heq x₁ hx₁ hm₁, heq x₂ hx₂ hm₂]

private lemma subsingleton_stdTriangle2_face_e0 {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : 0 < v 0) (hv1 : v 1 < v 0) :
    ({x ∈ stdTriangle2 | ∀ y ∈ stdTriangle2, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heq : ∀ x ∈ stdTriangle2, (∀ y ∈ stdTriangle2, ⟪y, v⟫ ≤ ⟪x, v⟫) → x = e₀ := fun x hx hm ↦ by
    have hle := hm e₀ (by simp [e₀])
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp only [e₀, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero] at hle
    rw [mem_stdTriangle2] at hx
    have hx1 : x 1 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [e₀, hx1, show x 0 = 1 by nlinarith]
  rintro x₁ ⟨hx₁, hm₁⟩ x₂ ⟨hx₂, hm₂⟩; rw [heq x₁ hx₁ hm₁, heq x₂ hx₂ hm₂]

private lemma subsingleton_stdTriangle2_face_e1 {v : EuclideanSpace ℝ (Fin 2)}
    (hv1 : 0 < v 1) (hv0 : v 0 < v 1) :
    ({x ∈ stdTriangle2 | ∀ y ∈ stdTriangle2, ⟪y, v⟫ ≤ ⟪x, v⟫}).Subsingleton := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have heq : ∀ x ∈ stdTriangle2, (∀ y ∈ stdTriangle2, ⟪y, v⟫ ≤ ⟪x, v⟫) → x = e₁ := fun x hx hm ↦ by
    have hle := hm e₁ (by simp [e₁])
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    simp only [e₁, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add] at hle
    rw [mem_stdTriangle2] at hx
    have hx0 : x 0 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [e₁, hx0, show x 1 = 1 by nlinarith]
  rintro x₁ ⟨hx₁, hm₁⟩ x₂ ⟨hx₂, hm₂⟩; rw [heq x₁ hx₁ hm₁, heq x₂ hx₂ hm₂]

/-- Non-vacuity witness: the standard right triangle `stdTriangle2` has no opposite parallel
sides. -/
theorem hasNoOppositeParallelSides_stdTriangle2 : HasNoOppositeParallelSides stdTriangle2 := by
  intro u hu
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases lt_trichotomy (u 0) 0 with h0_neg | h0_zero | h0_pos
  · rcases lt_or_ge (u 1) 0 with h1_neg | h1_nonneg
    · exact Or.inl (subsingleton_stdTriangle2_face_origin h0_neg h1_neg)
    · exact Or.inr (subsingleton_stdTriangle2_face_e0 (by simp; linarith) (by simp; linarith))
  · rcases lt_or_gt_of_ne (hne.resolve_left (not_not.mpr h0_zero)) with h1_neg | h1_pos
    · exact Or.inr (subsingleton_stdTriangle2_face_e1 (by simp; linarith) (by simp; linarith))
    · exact Or.inl (subsingleton_stdTriangle2_face_e1 h1_pos (by linarith))
  · rcases le_or_gt (u 1) 0 with h1_nonpos | h1_pos
    · exact Or.inl (subsingleton_stdTriangle2_face_e0 h0_pos (by linarith))
    · exact Or.inr (subsingleton_stdTriangle2_face_origin (by simp; linarith) (by simp; linarith))

/-- Sharpness witness: the symmetric unit square `Convex.symmUnitCube 2` (`[-1, 1]²`) fails
`HasNoOppositeParallelSides` because its opposite vertical edges $\{1\} \times [-1, 1]$ and
$\{-1\} \times [-1, 1]$ are parallel and non-degenerate. -/
theorem not_hasNoOppositeParallelSides_symmUnitCube_two :
    ¬ HasNoOppositeParallelSides (symmUnitCube 2) := by
  intro hno
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu : u ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [u] at this
  have hinner_u : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪y, u⟫ = y 0 := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [u]
  rcases hno u hu with hpos | hneg
  · have hmem : ∀ s : ℝ, |s| ≤ 1 →
        WithLp.toLp 2 ![1, s] ∈ {x ∈ symmUnitCube 2 | ∀ y ∈ symmUnitCube 2, ⟪y, u⟫ ≤ ⟪x, u⟫} :=
      fun s hs ↦ ⟨fun i ↦ by fin_cases i <;> simp [hs], fun y hy ↦ by
        rw [hinner_u, hinner_u]; simp only [Matrix.cons_val_zero]
        exact (le_abs_self (y 0)).trans (hy 0)⟩
    have h12 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (hpos (hmem 1 (by norm_num)) (hmem (-1) (by norm_num)))
    norm_num at h12
  · have hmem : ∀ s : ℝ, |s| ≤ 1 →
        WithLp.toLp 2 ![-1, s] ∈
          {x ∈ symmUnitCube 2 | ∀ y ∈ symmUnitCube 2, ⟪y, -u⟫ ≤ ⟪x, -u⟫} :=
      fun s hs ↦ ⟨fun i ↦ by fin_cases i <;> simp [hs], fun y hy ↦ by
        rw [inner_neg_right, inner_neg_right, hinner_u, hinner_u]
        simp only [Matrix.cons_val_zero, neg_neg]; linarith [neg_abs_le (y 0), hy 0]⟩
    have h12 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (hneg (hmem 1 (by norm_num)) (hmem (-1) (by norm_num)))
    norm_num at h12

end ConvexPolygons

end Papers.arxiv_2412_01475
