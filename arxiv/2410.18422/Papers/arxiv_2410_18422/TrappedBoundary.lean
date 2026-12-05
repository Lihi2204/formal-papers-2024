module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v1),
   https://arxiv.org/abs/2410.18422v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2410_18422.Defs

import PaperLib.Topology.Circle.Geodesic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Lines, Unoriented Line Angles, Shortest Circular Arcs, and Section 2 Preliminaries

Affine lines spanned by pairs of points, unoriented acute line angles, shortest circular arcs on
$\partial B(x, t)$, complementary-domain arc decompositions, the Trapped Boundary Lemma, the
Line Choice Corollary, and good approximating lines from Section 2 of Emily Casey, *"Quantitative
control on the Carleson $\varepsilon$-function determines regularity"*, `arXiv:2410.18422v1`.

## Main declarations
- `lineThrough`, `lineAngle`, `infDist_eq_dist_mul_sin_lineAngle`.
- `shortestCircleArc`, `shortestCircleArcMeasureToLine`, `shortestCircleArcToLine`.
- `exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi`, `exists_complementary_domain_arcs`,
  `mem_gap_of_frontier`.
- `trapped_boundary`, `exists_opposite_boundary_point`, `line_choice`, `IsGoodApproxLine`.

## Source correspondence
- `main.tex`, Section 2 (`\label{section: prelims}`, lines 415–613):
  - `\label{LEM: Trapped boundary lemma}`: `trapped_boundary`.
  - `\label{COR: line choice}`: `line_choice`.
  - `\label{def: good approx line}`: `IsGoodApproxLine`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2410_18422

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

variable {Ω Γ : Set Plane} {x x₀ y z p q u v w : Plane} {r t c α C₀ r₀ : ℝ}
variable {L L₁ L₂ L₃ : AffineSubspace ℝ Plane}

/-! ### 1. Affine lines through two points and unoriented acute line angles -/

/-- The affine line (or singleton if $p = q$) spanned by $p, q \in \mathbb{R}^2$. -/
noncomputable def lineThrough (p q : Plane) : AffineSubspace ℝ Plane := affineSpan ℝ {p, q}

/-- Unfolding identity for `lineThrough`. -/
theorem lineThrough_def (p q : Plane) : lineThrough p q = affineSpan ℝ {p, q} := by rfl

/-- First point belongs to `lineThrough p q`. -/
@[simp] theorem left_mem_lineThrough (p q : Plane) : p ∈ lineThrough p q :=
  mem_affineSpan ℝ (by simp)

/-- Second point belongs to `lineThrough p q`. -/
@[simp] theorem right_mem_lineThrough (p q : Plane) : q ∈ lineThrough p q :=
  mem_affineSpan ℝ (by simp)

/-- Symmetry of `lineThrough p q`. -/
theorem lineThrough_comm (p q : Plane) : lineThrough p q = lineThrough q p := by
  rw [lineThrough_def, lineThrough_def, Set.pair_comm]

/-- Direction submodule of `lineThrough p q`. -/
theorem direction_lineThrough (p q : Plane) : (lineThrough p q).direction = ℝ ∙ (q - p) := by
  rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
  ext v; simp only [Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc]; module⟩, fun ⟨c, hc⟩ ↦ ⟨-c, by rw [← hc]; module⟩⟩

/-- Explicit parametric membership characterization for `lineThrough p q`. -/
theorem mem_lineThrough_iff : z ∈ lineThrough p q ↔ ∃ c : ℝ, z = p + c • (q - p) := by
  rw [← AffineSubspace.mk'_eq (left_mem_lineThrough p q), AffineSubspace.mem_mk',
    direction_lineThrough, Submodule.mem_span_singleton, vsub_eq_sub]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [← sub_eq_iff_eq_add', hc]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, add_sub_cancel_left]⟩⟩

/-- For distinct $p \neq q$, `lineThrough p q` is a 1-dimensional affine line. -/
theorem isAffineLine_lineThrough (hpq : p ≠ q) : IsAffineLine (lineThrough p q) := by
  rw [isAffineLine_iff, direction_lineThrough]
  exact finrank_span_singleton (sub_ne_zero.mpr hpq.symm)

/-- Replacing $q$ by its antipode $2p - q$ across $p$ preserves `lineThrough p q`. -/
@[simp] theorem lineThrough_antipodal (p q : Plane) :
    lineThrough p ((2 : ℝ) • p - q) = lineThrough p q := by
  ext z; simp only [mem_lineThrough_iff, show (2 : ℝ) • p - q - p = -(q - p) by module]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by rw [hc, neg_smul, smul_neg]⟩,
    fun ⟨c, hc⟩ ↦ ⟨-c, by rw [hc, neg_smul, smul_neg, neg_neg]⟩⟩

private lemma ne_center_of_mem_sphere (ht : 0 < t) (hp : p ∈ Metric.sphere x t) : p ≠ x :=
  fun h ↦ by subst h; simp at hp; linarith

/-- Unoriented acute angle $\measuredangle(L_1, L_2) \in [0, \pi / 2]$ between affine subspaces. -/
noncomputable def lineAngle (L₁ L₂ : AffineSubspace ℝ Plane) : ℝ :=
  sInf {θ : ℝ | ∃ u₁ ∈ L₁.direction, u₁ ≠ 0 ∧ ∃ u₂ ∈ L₂.direction, u₂ ≠ 0 ∧
    θ = min (InnerProductGeometry.angle u₁ u₂) (Real.pi - InnerProductGeometry.angle u₁ u₂)}

/-- Unfolding identity for `lineAngle`. -/
theorem lineAngle_def (L₁ L₂ : AffineSubspace ℝ Plane) :
    lineAngle L₁ L₂ = sInf {θ : ℝ | ∃ u₁ ∈ L₁.direction, u₁ ≠ 0 ∧ ∃ u₂ ∈ L₂.direction, u₂ ≠ 0 ∧
      θ = min (InnerProductGeometry.angle u₁ u₂)
        (Real.pi - InnerProductGeometry.angle u₁ u₂)} := by rfl

private lemma min_angle_pi_sub_smul_left (hc : c ≠ 0) :
    min (InnerProductGeometry.angle (c • u) w) (Real.pi - InnerProductGeometry.angle (c • u) w) =
      min (InnerProductGeometry.angle u w) (Real.pi - InnerProductGeometry.angle u w) := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ h, InnerProductGeometry.angle_neg_left,
      sub_sub_cancel, min_comm]
  · exact (hc rfl).elim
  · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ h]

private lemma span_eq_direction (hL : IsAffineLine L) (hv : v ∈ L.direction) (hv0 : v ≠ 0) :
    (ℝ ∙ v) = L.direction :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hv))
    ((finrank_span_singleton hv0).trans (isAffineLine_iff.mp hL).symm)

/-- Explicit formula for `lineAngle L₁ L₂` from nonzero spanning vectors of two affine lines. -/
theorem lineAngle_eq_of_mem_direction (hL₁ : IsAffineLine L₁) (hL₂ : IsAffineLine L₂)
    {v₁ v₂ : Plane} (hv₁ : v₁ ∈ L₁.direction) (hv₁0 : v₁ ≠ 0) (hv₂ : v₂ ∈ L₂.direction)
    (hv₂0 : v₂ ≠ 0) :
    lineAngle L₁ L₂ =
      min (InnerProductGeometry.angle v₁ v₂) (Real.pi - InnerProductGeometry.angle v₁ v₂) := by
  have hspan₁ := span_eq_direction hL₁ hv₁ hv₁0; have hspan₂ := span_eq_direction hL₂ hv₂ hv₂0
  have hset : {θ : ℝ | ∃ u₁ ∈ L₁.direction, u₁ ≠ 0 ∧ ∃ u₂ ∈ L₂.direction, u₂ ≠ 0 ∧
      θ = min (InnerProductGeometry.angle u₁ u₂) (Real.pi - InnerProductGeometry.angle u₁ u₂)} =
      {min (InnerProductGeometry.angle v₁ v₂) (Real.pi - InnerProductGeometry.angle v₁ v₂)} := by
    ext θ; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨v₁, hv₁, hv₁0, v₂, hv₂, hv₂0, h⟩⟩
    rintro ⟨u₁, hu₁, hu₁0, u₂, hu₂, hu₂0, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp (hspan₁ ▸ hu₁)
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp (hspan₂ ▸ hu₂)
    rw [min_angle_pi_sub_smul_left (fun h ↦ hu₁0 (by simp [h])),
      InnerProductGeometry.angle_comm v₁ (c₂ • v₂),
      min_angle_pi_sub_smul_left (fun h ↦ hu₂0 (by simp [h])), InnerProductGeometry.angle_comm]
  rw [lineAngle_def, hset, csInf_singleton]

/-- Formula for `lineAngle (lineThrough x v) (lineThrough x w)` when $v, w \neq x$. -/
theorem lineAngle_lineThrough (hv : v ≠ x) (hw : w ≠ x) :
    lineAngle (lineThrough x v) (lineThrough x w) =
      min (InnerProductGeometry.angle (v - x) (w - x))
        (Real.pi - InnerProductGeometry.angle (v - x) (w - x)) :=
  lineAngle_eq_of_mem_direction (isAffineLine_lineThrough hv.symm)
    (isAffineLine_lineThrough hw.symm)
    (direction_lineThrough x v ▸ Submodule.mem_span_singleton_self _) (sub_ne_zero.mpr hv)
    (direction_lineThrough x w ▸ Submodule.mem_span_singleton_self _) (sub_ne_zero.mpr hw)

/-- `lineAngle` is symmetric. -/
theorem lineAngle_comm (L₁ L₂ : AffineSubspace ℝ Plane) : lineAngle L₁ L₂ = lineAngle L₂ L₁ := by
  rw [lineAngle_def, lineAngle_def]; congr 1; ext θ; simp only [mem_ofPred_eq]; exact
    ⟨fun ⟨u₁, h1, h10, u₂, h2, h20, hθ⟩ ↦ ⟨u₂, h2, h20, u₁, h1, h10,
      by rwa [InnerProductGeometry.angle_comm]⟩, fun ⟨u₂, h2, h20, u₁, h1, h10, hθ⟩ ↦
      ⟨u₁, h1, h10, u₂, h2, h20, by rwa [InnerProductGeometry.angle_comm]⟩⟩

/-- `lineAngle` of an affine line with itself is $0$. -/
theorem lineAngle_self (hL : IsAffineLine L) : lineAngle L L = 0 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.direction_ne_bot
  rw [lineAngle_eq_of_mem_direction hL hL hv hv0 hv hv0, InnerProductGeometry.angle_self hv0,
    sub_zero, min_eq_left Real.pi_pos.le]

/-- `lineAngle` is always nonnegative. -/
theorem lineAngle_nonneg (L₁ L₂ : AffineSubspace ℝ Plane) : 0 ≤ lineAngle L₁ L₂ :=
  Real.sInf_nonneg (by
    rintro _ ⟨u₁, _, _, u₂, _, _, rfl⟩
    exact le_min (InnerProductGeometry.angle_nonneg u₁ u₂)
      (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi u₁ u₂)))

/-- `lineAngle` never exceeds $\pi / 2$. -/
theorem lineAngle_le_pi_div_two (L₁ L₂ : AffineSubspace ℝ Plane) :
    lineAngle L₁ L₂ ≤ Real.pi / 2 := by
  rw [lineAngle_def]
  set S := {θ : ℝ | ∃ u₁ ∈ L₁.direction, u₁ ≠ 0 ∧ ∃ u₂ ∈ L₂.direction, u₂ ≠ 0 ∧
    θ = min (InnerProductGeometry.angle u₁ u₂) (Real.pi - InnerProductGeometry.angle u₁ u₂)}
  rcases S.eq_empty_or_nonempty with hemp | ⟨θ, hθ⟩
  · rw [hemp, Real.sInf_empty]; positivity
  · have hbdd : BddBelow S := ⟨0, by
      rintro _ ⟨u₁, _, _, u₂, _, _, rfl⟩
      exact le_min (InnerProductGeometry.angle_nonneg u₁ u₂)
        (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi u₁ u₂))⟩
    refine (csInf_le hbdd hθ).trans ?_; obtain ⟨u₁, _, _, u₂, _, _, rfl⟩ := hθ
    linarith [min_le_left (InnerProductGeometry.angle u₁ u₂)
      (Real.pi - InnerProductGeometry.angle u₁ u₂),
      min_le_right (InnerProductGeometry.angle u₁ u₂)
      (Real.pi - InnerProductGeometry.angle u₁ u₂)]

/-- Triangle inequality for `lineAngle` across affine lines. -/
theorem lineAngle_triangle (h₁ : IsAffineLine L₁) (h₂ : IsAffineLine L₂) (h₃ : IsAffineLine L₃) :
    lineAngle L₁ L₃ ≤ lineAngle L₁ L₂ + lineAngle L₂ L₃ := by
  have align {L M : AffineSubspace ℝ Plane} (hL : IsAffineLine L) (hM : IsAffineLine M)
      {v : Plane} (hv : v ∈ L.direction) (hv0 : v ≠ 0) :
      ∃ w ∈ M.direction, w ≠ 0 ∧ lineAngle L M = InnerProductGeometry.angle v w := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM.direction_ne_bot
    by_cases hle : InnerProductGeometry.angle v u ≤ Real.pi / 2
    · exact ⟨u, hu, hu0, (lineAngle_eq_of_mem_direction hL hM hv hv0 hu hu0).trans
        (min_eq_left (by linarith))⟩
    · refine ⟨-u, M.direction.neg_mem hu, neg_ne_zero.mpr hu0, ?_⟩
      rw [lineAngle_eq_of_mem_direction hL hM hv hv0 (M.direction.neg_mem hu) (neg_ne_zero.mpr hu0),
        InnerProductGeometry.angle_neg_right, min_eq_left (by linarith)]
  obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁.direction_ne_bot
  obtain ⟨v₂, hv₂, hv₂0, h₁₂⟩ := align h₁ h₂ hv₁ hv₁0
  obtain ⟨v₃, hv₃, hv₃0, h₂₃⟩ := align h₂ h₃ hv₂ hv₂0
  rw [lineAngle_eq_of_mem_direction h₁ h₃ hv₁ hv₁0 hv₃ hv₃0, h₁₂, h₂₃]
  exact (min_le_left _ _).trans (InnerProductGeometry.angle_le_angle_add_angle v₁ v₂ v₃)

private lemma exists_unit_direction (hL : IsAffineLine L) :
    ∃ e ∈ L.direction, ‖e‖ = 1 ∧ e ≠ 0 ∧ (ℝ ∙ e) = L.direction := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL.direction_ne_bot
  let e : Plane := ‖u‖⁻¹ • u; have he_mem : e ∈ L.direction := L.direction.smul_mem ‖u‖⁻¹ hu
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  have he0 : e ≠ 0 := fun h ↦ by rw [h, norm_zero] at he_norm; exact zero_ne_one he_norm
  exact ⟨e, he_mem, he_norm, he0, span_eq_direction hL he_mem he0⟩

/-- Distance from $p$ to $L \ni x_0$ ($p \neq x_0$) is $\mathrm{dist}(p, x_0)\sin\measuredangle$. -/
theorem infDist_eq_dist_mul_sin_lineAngle (hL : IsAffineLine L) (hx₀ : x₀ ∈ L) (hp : p ≠ x₀) :
    Metric.infDist p (L : Set Plane) = dist p x₀ * Real.sin (lineAngle (lineThrough x₀ p) L) := by
  obtain ⟨e, he_mem, he_norm, he0, hspan⟩ := exists_unit_direction hL
  have hL_char (q : Plane) : q ∈ (L : Set Plane) ↔ ∃ c : ℝ, q = x₀ + c • e := by
    rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq hx₀, AffineSubspace.mem_mk', ← hspan,
      Submodule.mem_span_singleton, vsub_eq_sub]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [← sub_eq_iff_eq_add', hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc, add_sub_cancel_left]⟩⟩
  let c₀ : ℝ := ⟪p - x₀, e⟫; let q₀ : Plane := x₀ + c₀ • e
  have hq₀L : q₀ ∈ (L : Set Plane) := (hL_char q₀).mpr ⟨c₀, rfl⟩
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have horth : ⟪(p - x₀) - c₀ • e, e⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hee, mul_one]; dsimp [c₀]; ring
  have hinf : Metric.infDist p (L : Set Plane) = dist p q₀ :=
    le_antisymm (infDist_le_dist_of_mem hq₀L) ((le_infDist ⟨q₀, hq₀L⟩).mpr fun q hq ↦ by
      obtain ⟨c, rfl⟩ := (hL_char q).mp hq
      rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        show p - q₀ = (p - x₀) - c₀ • e by dsimp [q₀]; abel,
        show p - (x₀ + c • e) = ((p - x₀) - c₀ • e) + (c₀ - c) • e by module,
        norm_add_pow_two_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖(c₀ - c) • e‖])
  have hsin_eq : Real.sin (lineAngle (lineThrough x₀ p) L) =
      Real.sin (InnerProductGeometry.angle (p - x₀) e) := by
    rw [lineAngle_eq_of_mem_direction (isAffineLine_lineThrough hp.symm) hL
      (direction_lineThrough x₀ p ▸ Submodule.mem_span_singleton_self _) (sub_ne_zero.mpr hp)
      he_mem he0]
    exact (le_total (InnerProductGeometry.angle (p - x₀) e)
      (Real.pi - InnerProductGeometry.angle (p - x₀) e)).elim
      (fun h ↦ by rw [min_eq_left h]) fun h ↦ by rw [min_eq_right h, Real.sin_pi_sub]
  rw [hinf, hsin_eq, ← sq_eq_sq₀ dist_nonneg
    (mul_nonneg dist_nonneg (InnerProductGeometry.sin_angle_nonneg _ _)),
    show dist p q₀ = ‖(p - x₀) - c₀ • e‖ by rw [dist_eq_norm]; dsimp [q₀]; congr 1; abel,
    dist_eq_norm]
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm (p - x₀) e
  rw [he_norm, mul_one, mul_comm] at hsin
  have hrad : 0 ≤ ⟪p - x₀, p - x₀⟫ * ⟪e, e⟫ - ⟪p - x₀, e⟫ * ⟪p - x₀, e⟫ := by
    have hcs := abs_real_inner_le_norm (p - x₀) e; rw [he_norm, mul_one] at hcs
    rw [real_inner_self_eq_norm_sq, hee, mul_one]; nlinarith [abs_le.mp hcs]
  rw [hsin, Real.sq_sqrt hrad, norm_sub_pow_two_real, real_inner_smul_right, norm_smul, he_norm,
    mul_one, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq, hee, mul_one]; dsimp [c₀]; ring

/-! ### 2. Shortest circular arcs on $\partial B(x, t)$ -/

private lemma exp_div_exp (u₁ u₂ : ℝ) : Circle.exp u₂ * (Circle.exp u₁)⁻¹ = Circle.exp (u₂ - u₁) :=
  mul_right_cancel (b := Circle.exp u₁)
    (by rw [inv_mul_cancel_right, ← Circle.exp_add, sub_add_cancel])

private noncomputable def unitDir (v : Plane) : Circle :=
  if hv : v = 0 then 1 else ⟨‖v‖⁻¹ • complexPlaneEquiv.symm v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, LinearIsometryEquiv.norm_map,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

private lemma coe_unitDir (hv : v ≠ 0) : (unitDir v : ℂ) = ‖v‖⁻¹ • complexPlaneEquiv.symm v := by
  simp [unitDir, hv]

private lemma complexPlaneEquiv_unitDir (ht : 0 ≤ t) (hp : p ∈ Metric.sphere x t) :
    x + t • complexPlaneEquiv (unitDir (p - x) : ℂ) = p := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [Metric.sphere_zero, mem_singleton_iff] at hp; simp [hp]
  · have hnorm : ‖p - x‖ = t := by rwa [← dist_eq_norm, ← mem_sphere]
    rw [coe_unitDir (norm_ne_zero_iff.mp (hnorm ▸ htpos.ne')), map_smul,
      LinearIsometryEquiv.apply_symm_apply, smul_smul, hnorm, mul_inv_cancel₀ htpos.ne', one_smul,
      add_sub_cancel]

private lemma geodesicDist_unitDir (hu : u ≠ 0) (hw : w ≠ 0) :
    Circle.geodesicDist (unitDir u) (unitDir w) = InnerProductGeometry.angle u w := by
  apply Real.injOn_cos ⟨Circle.geodesicDist_nonneg _ _, Circle.geodesicDist_le_pi _ _⟩
    ⟨InnerProductGeometry.angle_nonneg u w, InnerProductGeometry.angle_le_pi u w⟩
  let q : Circle := unitDir w * (unitDir u)⁻¹
  rw [Circle.geodesicDist_eq_abs_arg_div, Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero q),
    Circle.norm_coe q, div_one, InnerProductGeometry.cos_angle]
  have hinv : (q : ℂ) = (unitDir w : ℂ) * star (unitDir u : ℂ) := by
    change ((unitDir w : ℂ) * (((unitDir u)⁻¹ : Circle) : ℂ)) = _
    rw [Circle.coe_inv_eq_conj]; rfl
  rw [hinv, show ((unitDir w : ℂ) * star (unitDir u : ℂ)).re = ⟪(unitDir u : ℂ), (unitDir w : ℂ)⟫
      by simp [Complex.inner, mul_comm], coe_unitDir hu, coe_unitDir hw, real_inner_smul_left,
    real_inner_smul_right, LinearIsometryEquiv.inner_map_map]; ring

/-- **Shortest closed circular arc** $\mathrm{arc}_{x, t}(v, w) \subseteq \partial B(x, t)$. -/
noncomputable def shortestCircleArc (x : Plane) (t : ℝ) (v w : Plane) : Set Plane := by
  classical
  exact if 0 ≤ t then
    let zv := unitDir (v - x); let zw := unitDir (w - x)
    circlePt x t '' Set.uIcc (Complex.arg (zv : ℂ))
      (Complex.arg (zv : ℂ) + Complex.arg ((zw * zv⁻¹ : Circle) : ℂ))
  else ∅

private lemma shortestCircleArc_of_nonneg (ht : 0 ≤ t) (v w : Plane) :
    shortestCircleArc x t v w = circlePt x t '' Set.uIcc (Complex.arg (unitDir (v - x) : ℂ))
      (Complex.arg (unitDir (v - x) : ℂ) +
        Complex.arg ((unitDir (w - x) * (unitDir (v - x))⁻¹ : Circle) : ℂ)) := by
  simp only [shortestCircleArc, ht, ↓reduceIte]

/-- `shortestCircleArc x t v w` lies in `Metric.sphere x t` for $t \ge 0$. -/
theorem shortestCircleArc_subset_sphere (ht : 0 ≤ t) (v w : Plane) :
    shortestCircleArc x t v w ⊆ Metric.sphere x t := by
  rw [shortestCircleArc_of_nonneg ht]
  exact image_subset_iff.mpr fun θ _ ↦ circlePt_mem_sphere x ht θ

/-- `shortestCircleArc x t v w` is connected for $t \ge 0$. -/
theorem isConnected_shortestCircleArc (ht : 0 ≤ t) (v w : Plane) :
    IsConnected (shortestCircleArc x t v w) := by
  rw [shortestCircleArc_of_nonneg ht, uIcc]
  exact (isConnected_Icc inf_le_sup).image _ (continuous_circlePt x t).continuousOn

/-- First endpoint membership in `shortestCircleArc`. -/
theorem left_mem_shortestCircleArc (ht : 0 ≤ t) (hv : v ∈ Metric.sphere x t) (w : Plane) :
    v ∈ shortestCircleArc x t v w := by
  rw [shortestCircleArc_of_nonneg ht]; exact ⟨Complex.arg (unitDir (v - x) : ℂ), left_mem_uIcc,
    by rw [circlePt_def, Circle.exp_arg, complexPlaneEquiv_unitDir ht hv]⟩

/-- Second endpoint membership in `shortestCircleArc`. -/
theorem right_mem_shortestCircleArc (ht : 0 ≤ t) (v : Plane) (hw : w ∈ Metric.sphere x t) :
    w ∈ shortestCircleArc x t v w := by
  rw [shortestCircleArc_of_nonneg ht]; set zv := unitDir (v - x); set zw := unitDir (w - x)
  refine ⟨Complex.arg (zv : ℂ) + Complex.arg ((zw * zv⁻¹ : Circle) : ℂ), right_mem_uIcc, ?_⟩
  rw [circlePt_def, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm, inv_mul_cancel_right,
    complexPlaneEquiv_unitDir ht hw]

/-- Real $\mathcal{H}^1$-measure of `shortestCircleArc x t v w` ($t \ge 0$, $v, w \neq x$). -/
theorem toReal_hausdorffMeasure_shortestCircleArc (ht : 0 ≤ t) (hv : v ≠ x) (hw : w ≠ x) :
    (μH[1] (shortestCircleArc x t v w)).toReal =
      t * InnerProductGeometry.angle (v - x) (w - x) := by
  rw [shortestCircleArc_of_nonneg ht, uIcc]
  set θ := Complex.arg (unitDir (v - x) : ℂ)
  set δ := Complex.arg ((unitDir (w - x) * (unitDir (v - x))⁻¹ : Circle) : ℂ)
  have hdiff : θ ⊔ (θ + δ) - θ ⊓ (θ + δ) = |δ| := by
    rcases le_total 0 δ with h | h
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos h]; ring
  have hlen : θ ⊔ (θ + δ) - θ ⊓ (θ + δ) ≤ 2 * Real.pi := by
    rw [hdiff]
    linarith [Complex.abs_arg_le_pi ((unitDir (w - x) * (unitDir (v - x))⁻¹ : Circle) : ℂ),
      Real.pi_pos]
  rw [hausdorffMeasure_circlePt_image_Icc x ht inf_le_sup hlen, hdiff,
    ← Circle.geodesicDist_eq_abs_arg_div,
    geodesicDist_unitDir (sub_ne_zero.mpr hv) (sub_ne_zero.mpr hw), mul_comm,
    ENNReal.toReal_ofReal (mul_nonneg ht (InnerProductGeometry.angle_nonneg _ _))]

/-- Antipodal arc-length identity for `shortestCircleArc`. -/
theorem toReal_hausdorffMeasure_shortestCircleArc_antipodal (ht : 0 ≤ t) (hv : v ≠ x) (hw : w ≠ x) :
    (μH[1] (shortestCircleArc x t ((2 : ℝ) • x - v) w)).toReal =
      Real.pi * t - (μH[1] (shortestCircleArc x t v w)).toReal := by
  have hv' : (2 : ℝ) • x - v ≠ x := fun h ↦ hv (by
    calc v = (2 : ℝ) • x - ((2 : ℝ) • x - v) := by module
      _ = x := by rw [h]; module)
  rw [toReal_hausdorffMeasure_shortestCircleArc ht hv' hw,
    toReal_hausdorffMeasure_shortestCircleArc ht hv hw,
    show ((2 : ℝ) • x - v) - x = -(v - x) by module, InnerProductGeometry.angle_neg_left]; ring

/-- Triangle inequality for $\mathcal{H}^1$-measures of `shortestCircleArc`s. -/
theorem toReal_hausdorffMeasure_shortestCircleArc_triangle (ht : 0 ≤ t) (hu : u ≠ x) (hv : v ≠ x)
    (hw : w ≠ x) :
    (μH[1] (shortestCircleArc x t u w)).toReal ≤
      (μH[1] (shortestCircleArc x t u v)).toReal + (μH[1] (shortestCircleArc x t v w)).toReal := by
  rw [toReal_hausdorffMeasure_shortestCircleArc ht hu hw,
    toReal_hausdorffMeasure_shortestCircleArc ht hu hv,
    toReal_hausdorffMeasure_shortestCircleArc ht hv hw, ← mul_add]
  exact mul_le_mul_of_nonneg_left (InnerProductGeometry.angle_le_angle_add_angle _ _ _) ht

private lemma unitDir_circlePt_sub (ht : 0 < t) (θ : ℝ) :
    unitDir (circlePt x t θ - x) = Circle.exp θ := by
  have hp := sub_ne_zero.mpr (ne_center_of_mem_sphere ht (circlePt_mem_sphere x ht.le θ))
  apply Subtype.ext; rw [coe_unitDir hp, circlePt_def, add_sub_cancel_left, norm_smul,
    LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos ht,
    map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Additivity of angles along a non-antipodal `shortestCircleArc`. -/
theorem angle_add_angle_of_mem_shortestCircleArc (ht : 0 < t) (hv : v ∈ Metric.sphere x t)
    (hw : w ∈ Metric.sphere x t) (hant : w ≠ (2 : ℝ) • x - v) (hp : p ∈ shortestCircleArc x t v w) :
    InnerProductGeometry.angle (v - x) (p - x) + InnerProductGeometry.angle (p - x) (w - x) =
      InnerProductGeometry.angle (v - x) (w - x) := by
  have hne (q : Plane) (hq : q ∈ Metric.sphere x t) : q - x ≠ 0 :=
    sub_ne_zero.mpr (ne_center_of_mem_sphere ht hq)
  have hpS := shortestCircleArc_subset_sphere ht.le v w hp
  rw [← geodesicDist_unitDir (hne v hv) (hne p hpS), ← geodesicDist_unitDir (hne p hpS) (hne w hw),
    ← geodesicDist_unitDir (hne v hv) (hne w hw)]
  rw [shortestCircleArc_of_nonneg ht.le] at hp
  set zv := unitDir (v - x); set zw := unitDir (w - x)
  set θ := Complex.arg (zv : ℂ); set δ := Complex.arg ((zw * zv⁻¹ : Circle) : ℂ)
  obtain ⟨s, hs, hps⟩ := hp
  have hδ_ne_pi : δ ≠ Real.pi := fun hpi ↦ hant <| by
    have hq : zw * zv⁻¹ = Circle.exp Real.pi := by rw [← Circle.exp_arg (zw * zv⁻¹)]; congr 1
    have harg : ((zw * zv⁻¹ : Circle) : ℂ) = -1 := by rw [hq, Circle.coe_exp, Complex.exp_pi_mul_I]
    have hzw : (zw : ℂ) = -(zv : ℂ) := by
      simpa [Circle.coe_mul, inv_mul_cancel_right] using congrArg (· * (zv : ℂ)) harg
    calc w = x + t • complexPlaneEquiv (zw : ℂ) := (complexPlaneEquiv_unitDir ht.le hw).symm
      _ = (2 : ℝ) • x - v := by
        rw [hzw, map_neg, smul_neg, ← complexPlaneEquiv_unitDir ht.le hv]; module
  have hδ_lt_pi : |δ| < Real.pi := (Complex.abs_arg_le_pi _).lt_of_ne fun h ↦ by
    rcases abs_cases δ with ⟨habs, _⟩ | _; · exact hδ_ne_pi (habs ▸ h)
    · linarith [Complex.neg_pi_lt_arg ((zw * zv⁻¹ : Circle) : ℂ)]
  have hdist_exp (u₁ u₂ : ℝ) (hu : |u₂ - u₁| < Real.pi) :
      Circle.geodesicDist (Circle.exp u₁) (Circle.exp u₂) = |u₂ - u₁| := by
    rw [Circle.geodesicDist_eq_abs_arg_div, exp_div_exp,
      Circle.arg_exp (neg_lt_of_abs_lt hu) (lt_of_abs_lt hu).le]
  rw [show unitDir (p - x) = Circle.exp s from hps ▸ unitDir_circlePt_sub ht s,
    show zv = Circle.exp θ from (Circle.exp_arg zv).symm, show zw = Circle.exp (θ + δ) by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm, inv_mul_cancel_right]]
  have hsum : |s - θ| + |(θ + δ) - s| = |δ| := by
    rcases le_total 0 δ with hδ0 | hδ0
    · have hs' : θ ≤ s ∧ s ≤ θ + δ := by simpa [uIcc_of_le (by linarith : θ ≤ θ + δ)] using hs
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hδ0]; ring
    · have hs' : θ + δ ≤ s ∧ s ≤ θ := by simpa [uIcc_of_ge (by linarith : θ + δ ≤ θ)] using hs
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos hδ0]; ring
  rw [hdist_exp θ s (by linarith [abs_nonneg ((θ + δ) - s)]),
    hdist_exp s (θ + δ) (by linarith [abs_nonneg (s - θ)]),
    hdist_exp θ (θ + δ) (by rw [add_sub_cancel_left]; exact hδ_lt_pi), add_sub_cancel_left, hsum]

/-- Minimum $\mathcal{H}^1$-measure of a shortest arc on $\partial B(x, t)$ from $p$ to $L$. -/
noncomputable def shortestCircleArcMeasureToLine (x : Plane) (t : ℝ) (p : Plane)
    (L : AffineSubspace ℝ Plane) : ℝ :=
  sInf ((fun q ↦ (μH[1] (shortestCircleArc x t p q)).toReal) ''
    (Metric.sphere x t ∩ (L : Set Plane)))

/-- Unfolding identity for `shortestCircleArcMeasureToLine`. -/
theorem shortestCircleArcMeasureToLine_def (x : Plane) (t : ℝ) (p : Plane)
    (L : AffineSubspace ℝ Plane) :
    shortestCircleArcMeasureToLine x t p L = sInf ((fun q ↦
      (μH[1] (shortestCircleArc x t p q)).toReal) ''
      (Metric.sphere x t ∩ (L : Set Plane))) := by rfl

private lemma sphere_inter_affineLine (ht : 0 < t) (hx : x ∈ L) {e : Plane} (he_norm : ‖e‖ = 1)
    (hspan : (ℝ ∙ e) = L.direction) :
    Metric.sphere x t ∩ (L : Set Plane) = {x + t • e, x - t • e} := by
  ext q; rw [mem_inter_iff, mem_sphere, SetLike.mem_coe, ← AffineSubspace.mk'_eq hx,
    AffineSubspace.mem_mk', ← hspan, Submodule.mem_span_singleton, mem_insert_iff,
    mem_singleton_iff]
  refine ⟨fun ⟨hd, c, hc⟩ ↦ ?_, ?_⟩
  · have hq : q = x + c • e := by rw [vsub_eq_sub] at hc; rw [← sub_eq_iff_eq_add', hc]
    rw [hq, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      abs_eq ht.le] at hd
    exact hd.elim (fun h ↦ Or.inl (h ▸ hq)) fun h ↦ Or.inr (by rw [hq, h, neg_smul, sub_eq_add_neg])
  · rintro (rfl | rfl)
    · exact ⟨by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos ht], t, by rw [vsub_eq_sub, add_sub_cancel_left]⟩
    · exact ⟨by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos ht], -t, by rw [vsub_eq_sub, neg_smul]; abel⟩

/-- Formula $\mathcal{H}^1(\mathrm{arc}_{x, t}(p, L)) = t\measuredangle(L(x, p), L)$ ($x \in L$). -/
theorem shortestCircleArcMeasureToLine_eq (ht : 0 < t) (hL : IsAffineLine L) (hx : x ∈ L)
    (hp : p ∈ Metric.sphere x t) :
    shortestCircleArcMeasureToLine x t p L = t * lineAngle (lineThrough x p) L := by
  obtain ⟨e, he_mem, he_norm, he0, hspan⟩ := exists_unit_direction hL
  have hinter := sphere_inter_affineLine ht hx he_norm hspan
  have hp_ne := ne_center_of_mem_sphere ht hp
  rw [shortestCircleArcMeasureToLine_def, hinter, image_pair, csInf_pair,
    toReal_hausdorffMeasure_shortestCircleArc ht.le hp_ne
      (ne_center_of_mem_sphere ht (hinter ▸ mem_insert _ _).1),
    toReal_hausdorffMeasure_shortestCircleArc ht.le hp_ne
      (ne_center_of_mem_sphere ht (hinter ▸ mem_insert_of_mem _ rfl).1),
    add_sub_cancel_left, show (x - t • e) - x = -(t • e) by abel,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht, InnerProductGeometry.angle_neg_right,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht, ← mul_min_of_nonneg _ _ ht.le,
    lineAngle_eq_of_mem_direction (isAffineLine_lineThrough hp_ne.symm) hL
      (direction_lineThrough x p ▸ Submodule.mem_span_singleton_self _) (sub_ne_zero.mpr hp_ne)
      he_mem he0]

/-- Shortest circular arc set on $\partial B(x, t)$ from $p$ to an affine line $L$. -/
noncomputable def shortestCircleArcToLine (x : Plane) (t : ℝ) (p : Plane)
    (L : AffineSubspace ℝ Plane) : Set Plane := by
  classical
  exact if h : ∃ q ∈ Metric.sphere x t ∩ (L : Set Plane),
      (μH[1] (shortestCircleArc x t p q)).toReal = shortestCircleArcMeasureToLine x t p L then
    shortestCircleArc x t p (Classical.choose h) else ∅

/-- Realizing properties and exact $\mathcal{H}^1$-measure of `shortestCircleArcToLine`. -/
theorem shortestCircleArcToLine_spec (ht : 0 < t) (hL : IsAffineLine L) (hx : x ∈ L)
    (hp : p ∈ Metric.sphere x t) :
    shortestCircleArcToLine x t p L ⊆ Metric.sphere x t ∧ p ∈ shortestCircleArcToLine x t p L ∧
      (shortestCircleArcToLine x t p L ∩ (L : Set Plane)).Nonempty ∧
      IsConnected (shortestCircleArcToLine x t p L) ∧
      (μH[1] (shortestCircleArcToLine x t p L)).toReal = t * lineAngle (lineThrough x p) L := by
  classical
  obtain ⟨e, _, he_norm, _, hspan⟩ := exists_unit_direction hL
  have hinter := sphere_inter_affineLine ht hx he_norm hspan
  have hex : ∃ q ∈ Metric.sphere x t ∩ (L : Set Plane),
      (μH[1] (shortestCircleArc x t p q)).toReal = shortestCircleArcMeasureToLine x t p L := by
    have hmin : shortestCircleArcMeasureToLine x t p L =
        min ((μH[1] (shortestCircleArc x t p (x + t • e))).toReal)
          ((μH[1] (shortestCircleArc x t p (x - t • e))).toReal) := by
      rw [shortestCircleArcMeasureToLine_def, hinter, image_pair, csInf_pair]
    exact (min_cases ((μH[1] (shortestCircleArc x t p (x + t • e))).toReal)
      ((μH[1] (shortestCircleArc x t p (x - t • e))).toReal)).elim
      (fun ⟨hm, _⟩ ↦ ⟨x + t • e, hinter ▸ mem_insert _ _, (hmin.trans hm).symm⟩)
      fun ⟨hm, _⟩ ↦ ⟨x - t • e, hinter ▸ mem_insert_of_mem _ rfl, (hmin.trans hm).symm⟩
  have hdef : shortestCircleArcToLine x t p L = shortestCircleArc x t p (Classical.choose hex) := by
    dsimp only [shortestCircleArcToLine]; split_ifs with h; · rfl
    · exact (h hex).elim
  obtain ⟨hq_mem, hq_meas⟩ := Classical.choose_spec hex; rw [hdef]
  exact ⟨shortestCircleArc_subset_sphere ht.le _ _, left_mem_shortestCircleArc ht.le hp _,
    ⟨Classical.choose hex, right_mem_shortestCircleArc ht.le p hq_mem.1, hq_mem.2⟩,
    isConnected_shortestCircleArc ht.le _ _,
    hq_meas.trans (shortestCircleArcMeasureToLine_eq ht hL hx hp)⟩

/-- Triangle inequality bounding `shortestCircleArcMeasureToLine` via $z \in \partial B(x, t)$. -/
theorem shortestCircleArcMeasureToLine_le_add (ht : 0 < t) (hL : IsAffineLine L) (hx : x ∈ L)
    (hp : p ∈ Metric.sphere x t) (hz : z ∈ Metric.sphere x t) :
    shortestCircleArcMeasureToLine x t p L ≤
      (μH[1] (shortestCircleArc x t p z)).toReal + shortestCircleArcMeasureToLine x t z L := by
  have hp_ne := ne_center_of_mem_sphere ht hp; have hz_ne := ne_center_of_mem_sphere ht hz
  rw [shortestCircleArcMeasureToLine_eq ht hL hx hp, shortestCircleArcMeasureToLine_eq ht hL hx hz,
    toReal_hausdorffMeasure_shortestCircleArc ht.le hp_ne hz_ne, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((lineAngle_triangle (isAffineLine_lineThrough hp_ne.symm)
    (isAffineLine_lineThrough hz_ne.symm) hL).trans ?_) ht.le
  rw [lineAngle_lineThrough hp_ne hz_ne]
  linarith [min_le_left (InnerProductGeometry.angle (p - x) (z - x))
    (Real.pi - InnerProductGeometry.angle (p - x) (z - x))]

/-- Antipodal invariance of `shortestCircleArcMeasureToLine`. -/
theorem shortestCircleArcMeasureToLine_antipodal (ht : 0 < t) (hL : IsAffineLine L)
    (hx : x ∈ L) (hp : p ∈ Metric.sphere x t) :
    shortestCircleArcMeasureToLine x t ((2 : ℝ) • x - p) L =
      shortestCircleArcMeasureToLine x t p L := by
  have hp' : (2 : ℝ) • x - p ∈ Metric.sphere x t := by
    rw [mem_sphere, dist_eq_norm, show ((2 : ℝ) • x - p) - x = -(p - x) by module, norm_neg,
      ← dist_eq_norm, mem_sphere.mp hp]
  rw [shortestCircleArcMeasureToLine_eq ht hL hx hp', shortestCircleArcMeasureToLine_eq ht hL hx hp,
    lineThrough_antipodal]

/-! ### 3. Section 2: Complementary arcs, Trapped Boundary Lemma, and Line Choice -/

/-- If $\varepsilon(x, t) \le c < \pi$ ($t > 0$), then $\partial B(x, t)$ meets $\partial\Omega$. -/
theorem exists_sphere_inter_frontier_of_carlesonEpsilon_lt_pi (hΩ : IsPlanarJordanDomain Ω)
    (ht : 0 < t) (hε : carlesonEpsilon Ω x t ≤ c) (hc : c < Real.pi) :
    (Metric.sphere x t ∩ frontier Ω).Nonempty := by
  obtain ⟨⟨hlo₁, _⟩, ⟨hlo₂, _⟩⟩ := maxOpenArcMeasure_bounds_of_carlesonEpsilon_le ht hε
  obtain ⟨_, hinter₁⟩ := nonempty_sphere_inter_of_maxOpenArcMeasure_pos (U := Ω) (by nlinarith)
  obtain ⟨_, hinter₂⟩ := nonempty_sphere_inter_of_maxOpenArcMeasure_pos
    (U := exteriorDomain Ω) (by nlinarith)
  have hconn : IsPreconnected (Metric.sphere x t) := by
    rw [← circlePt_image_Icc_two_pi x ht.le 0]
    exact isPreconnected_Icc.image _ (continuous_circlePt x t).continuousOn
  exact hΩ.inter_frontier_nonempty_of_isPreconnected hconn hinter₁ hinter₂

/-- Complementary domain arcs on $\partial B(x, t)$ when $\varepsilon(x, t) \le c < \pi$. -/
theorem exists_complementary_domain_arcs (hΩ : IsPlanarJordanDomain Ω) (ht : 0 < t)
    (hε : carlesonEpsilon Ω x t ≤ c) (hc : c < Real.pi)
    (hfront : (Metric.sphere x t ∩ frontier Ω).Nonempty) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ b₁ ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ a₁ + 2 * Real.pi ∧
      Real.pi - c ≤ b₁ - a₁ ∧ Real.pi - c ≤ b₂ - a₂ ∧
      circlePt x t '' Set.Ioo a₁ b₁ ⊆ Ω ∧ circlePt x t '' Set.Ioo a₂ b₂ ⊆ exteriorDomain Ω := by
  obtain ⟨⟨hlo₁, _⟩, ⟨hlo₂, _⟩⟩ := maxOpenArcMeasure_bounds_of_carlesonEpsilon_le ht hε
  obtain ⟨_, hinter₁⟩ := nonempty_sphere_inter_of_maxOpenArcMeasure_pos (U := Ω) (by nlinarith)
  obtain ⟨_, hinter₂⟩ := nonempty_sphere_inter_of_maxOpenArcMeasure_pos
    (U := exteriorDomain Ω) (by nlinarith)
  obtain ⟨q₀, hq₀S, hq₀F⟩ := hfront
  obtain ⟨a₁, b₁, hab₁, hlen₁, hsub₁, _, _, _, hmeas₁⟩ := exists_maxOpenArcMeasure_attained
    hΩ.isOpen ht hinter₁ ⟨q₀, hq₀S, fun h ↦ disjoint_left.mp hΩ.disjoint_frontier h hq₀F⟩
  obtain ⟨a₂', b₂', hab₂', hlen₂', hsub₂', _, _, _, hmeas₂⟩ := exists_maxOpenArcMeasure_attained
    (isOpen_exteriorDomain Ω) ht hinter₂
    ⟨q₀, hq₀S, fun h ↦ disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hq₀F h⟩
  have ha₁_cl : circlePt x t a₁ ∈ closure Ω := closure_mono (hsub₁.trans inter_subset_right)
    (image_closure_subset_closure_image (continuous_circlePt x t)
      ⟨a₁, by rw [closure_Ioo hab₁.ne]; exact left_mem_Icc.mpr hab₁.le, rfl⟩)
  obtain ⟨a₂, b₂, ha₁a₂, hab₂, hb₂_hi, hdiff₂, himg₂⟩ := circlePt_shift_arc hab₂' fun hmem ↦
    (mem_exteriorDomain_iff.mp ((hsub₂'.trans inter_subset_right) hmem)) ha₁_cl
  have hsub₂ : circlePt x t '' Set.Ioo a₂ b₂ ⊆ exteriorDomain Ω :=
    himg₂ ▸ hsub₂'.trans inter_subset_right
  have hb₁a₂ : b₁ ≤ a₂ := le_of_not_gt fun hlt ↦ by
    have hlt_min : a₂ < min b₁ b₂ := lt_min hlt hab₂; let m := (a₂ + min b₁ b₂) / 2
    exact disjoint_left.mp (disjoint_exteriorDomain Ω)
      ((hsub₁.trans inter_subset_right)
        ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_left b₁ b₂]⟩, rfl⟩)
      (hsub₂ ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [min_le_right b₁ b₂]⟩, rfl⟩)
  rw [hausdorffMeasure_circlePt_image_Ioo x ht.le hab₁.le hlen₁,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab₁.le) ht.le)] at hmeas₁
  rw [hausdorffMeasure_circlePt_image_Ioo x ht.le hab₂'.le hlen₂',
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab₂'.le) ht.le)] at hmeas₂
  exact ⟨a₁, b₁, a₂, b₂, hab₁, hb₁a₂, hab₂, hb₂_hi, by nlinarith, by nlinarith,
    hsub₁.trans inter_subset_right, hsub₂⟩

private lemma angle_circlePt_eq {θ₁ θ₂ : ℝ} (ht : 0 < t) (hdiff : |θ₂ - θ₁| ≤ 2 * Real.pi) :
    InnerProductGeometry.angle (circlePt x t θ₁ - x) (circlePt x t θ₂ - x) =
      min |θ₂ - θ₁| (2 * Real.pi - |θ₂ - θ₁|) := by
  wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
  · rw [InnerProductGeometry.angle_comm, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (by linarith)
  have hp (θ : ℝ) : circlePt x t θ - x ≠ 0 :=
    sub_ne_zero.mpr (ne_center_of_mem_sphere ht (circlePt_mem_sphere x ht.le θ))
  rw [← geodesicDist_unitDir (hp θ₁) (hp θ₂), unitDir_circlePt_sub ht θ₁,
    unitDir_circlePt_sub ht θ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
  set d := θ₂ - θ₁; have hd0 : 0 ≤ d := sub_nonneg.mpr hle
  have hd2pi : d ≤ 2 * Real.pi := by simpa [d, abs_of_nonneg hd0] using hdiff
  rw [Circle.geodesicDist_eq_abs_arg_div, exp_div_exp]
  rcases le_or_gt d Real.pi with hπ | hπ
  · rw [min_eq_left (by linarith), Circle.arg_exp (by linarith [Real.pi_pos]) hπ, abs_of_nonneg hd0]
  · have hexp : Circle.exp d = Circle.exp (d - 2 * Real.pi) := by
      rw [← Circle.exp_add_two_pi (d - 2 * Real.pi)]; congr 1; ring
    rw [min_eq_right (by linarith), hexp, Circle.arg_exp (by linarith) (by linarith [Real.pi_pos]),
      abs_of_nonpos (by linarith)]; ring

/-- Every boundary point on $\partial B(x, t)$ lies in one of the two complementary angular gaps. -/
theorem mem_gap_of_frontier (hΩ : IsPlanarJordanDomain Ω) {a₁ b₁ a₂ b₂ : ℝ} (ht : 0 < t)
    (hb₂_hi : b₂ ≤ a₁ + 2 * Real.pi) (hI₁ : circlePt x t '' Set.Ioo a₁ b₁ ⊆ Ω)
    (hI₂ : circlePt x t '' Set.Ioo a₂ b₂ ⊆ exteriorDomain Ω)
    (hq : q ∈ Metric.sphere x t ∩ frontier Ω) :
    ∃ θ, circlePt x t θ = q ∧ (θ ∈ Set.Icc b₁ a₂ ∨ θ ∈ Set.Icc b₂ (a₁ + 2 * Real.pi)) := by
  obtain ⟨θ', hθ'Icc, hθ'eq⟩ := circlePt_image_Icc_two_pi x ht.le a₁ ▸ hq.1
  by_cases h_eq : θ' = a₁
  · exact ⟨a₁ + 2 * Real.pi, by rw [circlePt_add_two_pi, ← h_eq, hθ'eq], Or.inr ⟨hb₂_hi, le_rfl⟩⟩
  · have hgt : a₁ < θ' := hθ'Icc.1.lt_of_ne (Ne.symm h_eq)
    have hn1 : θ' ∉ Set.Ioo a₁ b₁ := fun hm ↦
      disjoint_left.mp hΩ.disjoint_frontier (hI₁ ⟨θ', hm, hθ'eq⟩) hq.2
    have hn2 : θ' ∉ Set.Ioo a₂ b₂ := fun hm ↦
      disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hq.2 (hI₂ ⟨θ', hm, hθ'eq⟩)
    rcases le_or_gt θ' a₂ with hle | hgt2
    · exact ⟨θ', hθ'eq, Or.inl ⟨le_of_not_gt fun h ↦ hn1 ⟨hgt, h⟩, hle⟩⟩
    · exact ⟨θ', hθ'eq, Or.inr ⟨le_of_not_gt fun h ↦ hn2 ⟨hgt2, h⟩, hθ'Icc.2⟩⟩

private lemma cross_gap_angle_ge {a₁ b₁ a₂ b₂ c θ₁ θ₂ : ℝ} (hab₂ : a₂ < b₂)
    (hlen₁ : Real.pi - c ≤ b₁ - a₁) (hlen₂ : Real.pi - c ≤ b₂ - a₂) (h₁ : θ₁ ∈ Set.Icc b₁ a₂)
    (h₂ : θ₂ ∈ Set.Icc b₂ (a₁ + 2 * Real.pi)) :
    Real.pi - c ≤ min |θ₂ - θ₁| (2 * Real.pi - |θ₂ - θ₁|) := by
  rw [abs_of_nonneg (by linarith [h₁.2, h₂.1])]
  exact le_min (by linarith [h₁.2, h₂.1]) (by linarith [h₁.1, h₂.2])

/-- For any two boundary points $v, w \in \partial B(x, t) \cap \partial\Omega$ ($0 < t \le r_0$)
around $x \in \partial\Omega$, the $\mathcal{H}^1$-measure of the shortest circular arc joining
$v$ and $w$ on $\partial B(x, t)$ lies in $[0, 2 C_0 t^{\alpha + 1}] \cup
[\pi t - C_0 t^{\alpha + 1}, \pi t]$. -/
theorem trapped_boundary (hΩ : IsPlanarJordanDomain Ω)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx : x ∈ frontier Ω) (ht₀ : 0 < t) (ht₁ : t ≤ r₀)
    (hv : v ∈ Metric.sphere x t ∩ frontier Ω) (hw : w ∈ Metric.sphere x t ∩ frontier Ω) :
    (μH[1] (shortestCircleArc x t v w)).toReal ∈ Set.Icc 0 (2 * C₀ * t ^ (α + 1)) ∨
      (μH[1] (shortestCircleArc x t v w)).toReal ∈
        Set.Icc (Real.pi * t - C₀ * t ^ (α + 1)) (Real.pi * t) := by
  have hpow : t ^ (α + 1) = t ^ α * t := by rw [Real.rpow_add ht₀, Real.rpow_one]
  have hmeas := toReal_hausdorffMeasure_shortestCircleArc ht₀.le
    (ne_center_of_mem_sphere ht₀ hv.1) (ne_center_of_mem_sphere ht₀ hw.1)
  have h_le_pi : (μH[1] (shortestCircleArc x t v w)).toReal ≤ Real.pi * t := by
    rw [hmeas]; nlinarith [InnerProductGeometry.angle_le_pi (v - x) (w - x)]
  have h_nn : 0 ≤ (μH[1] (shortestCircleArc x t v w)).toReal := ENNReal.toReal_nonneg
  rcases le_or_gt Real.pi (C₀ * t ^ α) with hlarge | hsmall
  · exact Or.inr ⟨by rw [hpow]; nlinarith, h_le_pi⟩
  · obtain ⟨a₁, b₁, a₂, b₂, hab₁, hb₁a₂, hab₂, hb₂_hi, hlen₁, hlen₂, hI₁, hI₂⟩ :=
      exists_complementary_domain_arcs hΩ ht₀ (hε x hx t ht₀ ht₁) hsmall ⟨v, hv⟩
    obtain ⟨θv, hθv_eq, hθv_gap⟩ := mem_gap_of_frontier hΩ ht₀ hb₂_hi hI₁ hI₂ hv
    obtain ⟨θw, hθw_eq, hθw_gap⟩ := mem_gap_of_frontier hΩ ht₀ hb₂_hi hI₁ hI₂ hw
    have hdiff : |θw - θv| ≤ 2 * Real.pi := by
      rcases hθv_gap with hv' | hv' <;> rcases hθw_gap with hw' | hw' <;>
        (rw [abs_le]; constructor <;>
          linarith [hv'.1, hv'.2, hw'.1, hw'.2, hab₁, hb₁a₂, hab₂, hb₂_hi])
    have hang : (μH[1] (shortestCircleArc x t v w)).toReal =
        t * min |θw - θv| (2 * Real.pi - |θw - θv|) := by
      rw [hmeas, ← hθv_eq, ← hθw_eq, angle_circlePt_eq ht₀ hdiff]
    rcases hθv_gap with hv1 | hv2 <;> rcases hθw_gap with hw1 | hw2
    · have hd : |θw - θv| ≤ 2 * (C₀ * t ^ α) := by
        rw [abs_le]; constructor <;> linarith [hv1.1, hv1.2, hw1.1, hw1.2, hlen₁, hlen₂, hb₂_hi]
      exact Or.inl ⟨h_nn, by
        rw [hang, hpow]; nlinarith [min_le_left |θw - θv| (2 * Real.pi - |θw - θv|)]⟩
    · exact Or.inr ⟨by
        rw [hang, hpow]; nlinarith [cross_gap_angle_ge hab₂ hlen₁ hlen₂ hv1 hw2], h_le_pi⟩
    · have hc := cross_gap_angle_ge hab₂ hlen₁ hlen₂ hw1 hv2; rw [abs_sub_comm] at hc
      exact Or.inr ⟨by rw [hang, hpow]; nlinarith, h_le_pi⟩
    · have hd : |θw - θv| ≤ 2 * (C₀ * t ^ α) := by
        rw [abs_le]; constructor <;> linarith [hv2.1, hv2.2, hw2.1, hw2.2, hlen₁, hlen₂, hb₁a₂]
      exact Or.inl ⟨h_nn, by
        rw [hang, hpow]; nlinarith [min_le_left |θw - θv| (2 * Real.pi - |θw - θv|)]⟩

private lemma frontier_pt_on_Icc (hΩ : IsPlanarJordanDomain Ω) (x : Plane) {u v : ℝ} (huv : u ≤ v)
    (h1 : circlePt x t u ∈ Ω ∨ circlePt x t v ∈ Ω)
    (h2 : circlePt x t u ∈ exteriorDomain Ω ∨ circlePt x t v ∈ exteriorDomain Ω) :
    ∃ θ ∈ Set.Icc u v, circlePt x t θ ∈ frontier Ω := by
  obtain ⟨_, ⟨⟨θ, hθ, rfl⟩, hF⟩⟩ := hΩ.inter_frontier_nonempty_of_isPreconnected
    (isPreconnected_Icc.image _ (continuous_circlePt x t).continuousOn)
    (h1.elim (fun h ↦ ⟨_, ⟨u, left_mem_Icc.mpr huv, rfl⟩, h⟩)
      fun h ↦ ⟨_, ⟨v, right_mem_Icc.mpr huv, rfl⟩, h⟩)
    (h2.elim (fun h ↦ ⟨_, ⟨u, left_mem_Icc.mpr huv, rfl⟩, h⟩)
      fun h ↦ ⟨_, ⟨v, right_mem_Icc.mpr huv, rfl⟩, h⟩)
  exact ⟨θ, hθ, hF⟩

/-- **Opposite-side boundary point existence** on $\partial B(x, t) \cap \partial\Omega$. -/
theorem exists_opposite_boundary_point (hΩ : IsPlanarJordanDomain Ω)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx : x ∈ frontier Ω) (ht₀ : 0 < t) (ht₁ : t ≤ r₀) (hsmall : C₀ * t ^ α < Real.pi)
    (hy : y ∈ Metric.sphere x t ∩ frontier Ω) :
    ∃ y' ∈ Metric.sphere x t ∩ frontier Ω,
      (μH[1] (shortestCircleArc x t y y')).toReal ∈
        Set.Icc (Real.pi * t - C₀ * t ^ (α + 1)) (Real.pi * t) := by
  obtain ⟨a₁, b₁, a₂, b₂, hab₁, hb₁a₂, hab₂, hb₂_hi, hlen₁, hlen₂, hI₁, hI₂⟩ :=
    exists_complementary_domain_arcs hΩ ht₀ (hε x hx t ht₀ ht₁) hsmall ⟨y, hy⟩
  let m₁ := (a₁ + b₁) / 2; let m₂ := (a₂ + b₂) / 2
  have hm₁ : circlePt x t m₁ ∈ Ω :=
    hI₁ ⟨m₁, ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩, rfl⟩
  have hm₂ : circlePt x t m₂ ∈ exteriorDomain Ω :=
    hI₂ ⟨m₂, ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩, rfl⟩
  obtain ⟨θy, hθy_eq, hθy_gap⟩ := mem_gap_of_frontier hΩ ht₀ hb₂_hi hI₁ hI₂ hy
  have hpow : t ^ (α + 1) = t ^ α * t := by rw [Real.rpow_add ht₀, Real.rpow_one]
  have finish {θ : ℝ} (hθF : circlePt x t θ ∈ frontier Ω) (hd : |θ - θy| ≤ 2 * Real.pi)
      (hlo : Real.pi - C₀ * t ^ α ≤ min |θ - θy| (2 * Real.pi - |θ - θy|)) :
      ∃ y' ∈ Metric.sphere x t ∩ frontier Ω, (μH[1] (shortestCircleArc x t y y')).toReal ∈
        Set.Icc (Real.pi * t - C₀ * t ^ (α + 1)) (Real.pi * t) :=
    ⟨circlePt x t θ, ⟨circlePt_mem_sphere x ht₀.le θ, hθF⟩, by
      rw [toReal_hausdorffMeasure_shortestCircleArc ht₀.le (ne_center_of_mem_sphere ht₀ hy.1)
        (ne_center_of_mem_sphere ht₀ (circlePt_mem_sphere x ht₀.le θ)), ← hθy_eq]
      exact ⟨by rw [angle_circlePt_eq ht₀ hd, hpow]; nlinarith,
        by nlinarith [InnerProductGeometry.angle_le_pi (circlePt x t θy - x) (circlePt x t θ - x)]⟩⟩
  rcases hθy_gap with hy1 | hy2
  · obtain ⟨θ₂, hθ₂m, hθ₂F⟩ := frontier_pt_on_Icc hΩ x (u := m₂) (v := m₁ + 2 * Real.pi)
      (by dsimp [m₁, m₂]; linarith) (Or.inr ((circlePt_add_two_pi x t m₁).symm ▸ hm₁)) (Or.inl hm₂)
    have hθ₂ : θ₂ ∈ Set.Icc b₂ (a₁ + 2 * Real.pi) :=
      ⟨le_of_not_gt fun hlt ↦ disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hθ₂F
        (hI₂ ⟨θ₂, ⟨by dsimp [m₂] at hθ₂m; linarith [hθ₂m.1], hlt⟩, rfl⟩),
       le_of_not_gt fun hgt ↦ disjoint_left.mp hΩ.disjoint_frontier
        ((show circlePt x t (θ₂ - 2 * Real.pi) = circlePt x t θ₂ by
          simpa [sub_eq_add_neg] using circlePt_add_int_mul_two_pi x t θ₂ (-1)) ▸
          hI₁ ⟨θ₂ - 2 * Real.pi, ⟨by linarith, by dsimp [m₁] at hθ₂m; linarith [hθ₂m.2]⟩, rfl⟩)
        hθ₂F⟩
    exact finish hθ₂F
      (by rw [abs_le]; constructor <;> linarith [hy1.1, hy1.2, hθ₂.1, hθ₂.2, hab₁, hb₁a₂, hab₂])
      (cross_gap_angle_ge hab₂ hlen₁ hlen₂ hy1 hθ₂)
  · obtain ⟨θ₁, hθ₁m, hθ₁F⟩ := frontier_pt_on_Icc hΩ x (u := m₁) (v := m₂)
      (by dsimp [m₁, m₂]; linarith) (Or.inl hm₁) (Or.inr hm₂)
    have hθ₁ : θ₁ ∈ Set.Icc b₁ a₂ :=
      ⟨le_of_not_gt fun hlt ↦ disjoint_left.mp hΩ.disjoint_frontier
        (hI₁ ⟨θ₁, ⟨by dsimp [m₁] at hθ₁m; linarith [hθ₁m.1], hlt⟩, rfl⟩) hθ₁F,
       le_of_not_gt fun hgt ↦ disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hθ₁F
        (hI₂ ⟨θ₁, ⟨hgt, by dsimp [m₂] at hθ₁m; linarith [hθ₁m.2]⟩, rfl⟩)⟩
    have hc := cross_gap_angle_ge hab₂ hlen₁ hlen₂ hθ₁ hy2; rw [abs_sub_comm] at hc
    exact finish hθ₁F
      (by rw [abs_le]; constructor <;> linarith [hy2.1, hy2.2, hθ₁.1, hθ₁.2, hab₁, hb₁a₂, hab₂]) hc

/-- **Line Choice.** Boundary points on $\partial B(x_0, t)$ span lines within $2 C_0 t^\alpha$. -/
theorem line_choice (hΩ : IsPlanarJordanDomain Ω)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hx₀ : x₀ ∈ frontier Ω) (ht₀ : 0 < t) (ht₁ : t ≤ r₀)
    (hy : y ∈ Metric.sphere x₀ t ∩ frontier Ω) (hw : w ∈ Metric.sphere x₀ t ∩ frontier Ω) :
    lineAngle (lineThrough x₀ w) (lineThrough x₀ y) ≤ 2 * C₀ * t ^ α := by
  have hy_ne := ne_center_of_mem_sphere ht₀ hy.1; have hw_ne := ne_center_of_mem_sphere ht₀ hw.1
  rw [lineAngle_lineThrough hw_ne hy_ne]
  have htrap := trapped_boundary hΩ hε hx₀ ht₀ ht₁ hw hy
  rw [toReal_hausdorffMeasure_shortestCircleArc ht₀.le hw_ne hy_ne, Real.rpow_add ht₀,
    Real.rpow_one] at htrap
  have hC₀_nonneg := (carlesonEpsilon_nonneg Ω x₀ ht₀.le).trans (hε x₀ hx₀ t ht₀ ht₁)
  rcases htrap with ⟨_, hhi⟩ | ⟨hlo, _⟩
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- **Good approximating line** at scale $r > 0$ for $\Gamma$ at $x \in \Gamma$. -/
def IsGoodApproxLine (Γ : Set Plane) (x : Plane) (r : ℝ) (L : AffineSubspace ℝ Plane) : Prop :=
  x ∈ Γ ∧ 0 < r ∧ ∃ y ∈ Metric.sphere x r ∩ Γ, L = lineThrough x y

/-- Unfolding characterization of `IsGoodApproxLine`. -/
@[simp, grind =] theorem isGoodApproxLine_iff :
    IsGoodApproxLine Γ x r L ↔
      x ∈ Γ ∧ 0 < r ∧ ∃ y ∈ Metric.sphere x r ∩ Γ, L = lineThrough x y := by rfl

/-- Every good approximating line is a 1-dimensional affine line. -/
theorem IsGoodApproxLine.isAffineLine (hL : IsGoodApproxLine Γ x r L) : IsAffineLine L := by
  obtain ⟨_, hr, y, hy, rfl⟩ := hL
  exact isAffineLine_lineThrough (ne_center_of_mem_sphere hr hy.1).symm

/-- Every good approximating line at $x$ contains $x$. -/
theorem IsGoodApproxLine.mem_center (hL : IsGoodApproxLine Γ x r L) : x ∈ L := by
  obtain ⟨_, _, y, _, rfl⟩ := hL; exact left_mem_lineThrough x y

/-- Two good approximating lines at $(x, r)$ ($r \le r_0$) make angle at most $2 C_0 r^\alpha$. -/
theorem IsGoodApproxLine.lineAngle_le (hΩ : IsPlanarJordanDomain Ω)
    (hε : ∀ x ∈ frontier Ω, ∀ r, 0 < r → r ≤ r₀ → carlesonEpsilon Ω x r ≤ C₀ * r ^ α)
    (hr₁ : r ≤ r₀) (hL₁ : IsGoodApproxLine (frontier Ω) x r L₁)
    (hL₂ : IsGoodApproxLine (frontier Ω) x r L₂) : lineAngle L₁ L₂ ≤ 2 * C₀ * r ^ α := by
  obtain ⟨hx, hr₀, y₁, hy₁, rfl⟩ := hL₁; obtain ⟨_, _, y₂, hy₂, rfl⟩ := hL₂
  exact line_choice hΩ hε hx hr₀ hr₁ hy₂ hy₁

end Papers.arxiv_2410_18422
