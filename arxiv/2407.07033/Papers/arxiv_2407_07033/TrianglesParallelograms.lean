module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "The Dyn–Farkhi conjecture and
   the convex hull of a sumset in two dimensions", arXiv:2407.07033,
   https://arxiv.org/abs/2407.07033, DOI: https://doi.org/10.1090/proc/17313. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Papers.arxiv_2407_07033.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Hausdorff Distance to Convex Hull for Triangles, Parallelograms, and Examples (Sections 2–3)

This module formalizes Examples 2.1–2.2 and Lemmas 3.1–3.3 (plus Remark 3.1) from Mark Meyer's
paper *"The Dyn–Farkhi conjecture and the convex hull of a sumset in two dimensions"*
(`arXiv:2407.07033`):

- `parallelogramVertices` and its basic API (`parallelogramVertices_def`,
  `mem_parallelogramVertices`, `convexHull_parallelogramVertices_eq`).
- `hullHausdorffDist_triangle_le_circumradius`, `circumcenter_mem_convexHull_of_nonobtuse`, and
  `hullHausdorffDist_triangle_eq_circumradius_of_nonobtuse` for any non-obtuse triangle.
- **Lemma 3.1**:
  `hausdorff_distance_acute_triangle` giving $d(\mathrm{vert}(T)) = \frac{c}{2\sin\gamma} =
  \frac{a}{2\sin\alpha} = \frac{b}{2\sin\beta}$.
- **Remark 3.1**: `hausdorff_distance_right_triangle` giving $d(\mathrm{vert}(T)) = c/2$.
- **Lemma 3.2**:
  `hausdorff_distance_obtuse_triangle` giving $d(\mathrm{vert}(T)) = \frac{b}{2\cos\alpha}$
  via explicit 3-triangle decomposition and midpoint bisection.
- `hullHausdorffDist_rectangle`, **Lemma 3.3**:
  `hausdorff_distance_parallelogram`, and the degenerate-safe `hullHausdorffDist_parallelogram_le`.
- **Examples 2.1 and 2.2**: `example_2_1` and `example_2_2`.

## Main declarations

- `Papers.arxiv_2407_07033.parallelogramVertices`, `convexHull_parallelogramVertices_eq`.
- `Papers.arxiv_2407_07033.hullHausdorffDist_triangle_le_circumradius`,
  `Papers.arxiv_2407_07033.circumcenter_mem_convexHull_of_nonobtuse`,
  `Papers.arxiv_2407_07033.hullHausdorffDist_triangle_eq_circumradius_of_nonobtuse`.
- `Papers.arxiv_2407_07033.hausdorff_distance_acute_triangle`,
  `Papers.arxiv_2407_07033.hausdorff_distance_right_triangle`,
  `Papers.arxiv_2407_07033.hausdorff_distance_obtuse_triangle`.
- `Papers.arxiv_2407_07033.hullHausdorffDist_rectangle`,
  `Papers.arxiv_2407_07033.hausdorff_distance_parallelogram`,
  `Papers.arxiv_2407_07033.hullHausdorffDist_parallelogram_le`.
- `Papers.arxiv_2407_07033.example_2_1`, `Papers.arxiv_2407_07033.example_2_2`.

## Source correspondence

- Section 2 (`main.tex:128–144`): `example_2_1`, `example_2_2`.
- Section 3 (`main.tex:156–320`): `hausdorff_distance_acute_triangle`,
  `hausdorff_distance_obtuse_triangle`, `hausdorff_distance_right_triangle`
  (Remark 3.1), `hausdorff_distance_parallelogram`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07033

open Metric Set EuclideanGeometry
open scoped Pointwise RealInnerProductSpace EuclideanGeometry Real

/-! ### Parallelogram Vertices API -/

section ParallelogramVertices

/-- The four-point vertex set `{p, p + u, p + v, p + u + v}` of the parallelogram spanned by
`u` and `v` based at `p`. -/
def parallelogramVertices {E : Type*} [Add E] (p u v : E) : Set E :=
  {p, p + u, p + v, p + u + v}

/-- Definitional unfolding of `parallelogramVertices`. -/
theorem parallelogramVertices_def {E : Type*} [Add E] (p u v : E) :
    parallelogramVertices p u v = {p, p + u, p + v, p + u + v} := by
  rfl

/-- Membership characterization for `parallelogramVertices`. -/
@[simp]
theorem mem_parallelogramVertices {E : Type*} [Add E] (p u v x : E) :
    x ∈ parallelogramVertices p u v ↔ x = p ∨ x = p + u ∨ x = p + v ∨ x = p + u + v := by
  simp [parallelogramVertices_def]

/-- `parallelogramVertices p u v` is always nonempty. -/
@[simp]
theorem parallelogramVertices_nonempty {E : Type*} [Add E] (p u v : E) :
    (parallelogramVertices p u v).Nonempty :=
  ⟨p, by simp⟩

/-- `parallelogramVertices p u v` is always finite. -/
theorem parallelogramVertices_finite {E : Type*} [Add E] (p u v : E) :
    (parallelogramVertices p u v).Finite :=
  ((Set.finite_singleton _).insert _).insert _ |>.insert _

/-- `parallelogramVertices p u v` is compact in any topological space. -/
theorem isCompact_parallelogramVertices {E : Type*} [Add E] [TopologicalSpace E] (p u v : E) :
    IsCompact (parallelogramVertices p u v) :=
  (parallelogramVertices_finite p u v).isCompact

/-- `parallelogramVertices p u v` is bounded in any pseudo-metric space. -/
theorem isBounded_parallelogramVertices {E : Type*} [Add E] [PseudoMetricSpace E] (p u v : E) :
    Bornology.IsBounded (parallelogramVertices p u v) :=
  (parallelogramVertices_finite p u v).isBounded

/-- The convex hull of `parallelogramVertices p u v` is the affine unit square
`{p + s • u + t • v | s, t ∈ [0, 1]}`. -/
theorem convexHull_parallelogramVertices_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p u v : E) :
    convexHull ℝ (parallelogramVertices p u v) =
      {x : E | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = p + s • u + t • v} := by
  have hsum : parallelogramVertices p u v = ({p, p + u} : Set E) + ({0, v} : Set E) := by
    ext x
    simp only [mem_parallelogramVertices, Set.mem_add, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro hx
      rcases hx with hx | hx | hx | hx
      · exact ⟨p, Or.inl rfl, 0, Or.inl rfl, by rw [hx]; abel⟩
      · exact ⟨p + u, Or.inr rfl, 0, Or.inl rfl, by rw [hx]; abel⟩
      · exact ⟨p, Or.inl rfl, v, Or.inr rfl, by rw [hx]⟩
      · exact ⟨p + u, Or.inr rfl, v, Or.inr rfl, by rw [hx]⟩
    · rintro ⟨a, ha | ha, b, hb | hb, hx⟩ <;> rw [← hx, ha, hb]
      · left; abel
      · right; right; left; rfl
      · right; left; abel
      · right; right; right; rfl
  rw [hsum, convexHull_add, convexHull_pair, convexHull_pair]
  ext x
  simp only [Set.mem_add, Set.mem_ofPred_eq, segment_eq_image_lineMap, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨s, hs, t, ht, ?_⟩
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [add_sub_cancel_left, sub_zero]
    abel
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨AffineMap.lineMap p (p + u) s, ⟨s, hs, rfl⟩, AffineMap.lineMap 0 v t,
      ⟨t, ht, rfl⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [add_sub_cancel_left, sub_zero]
    abel

private lemma parallelogramVertices_swap {E : Type*} [AddCommGroup E] (p u v : E) :
    parallelogramVertices p v u = parallelogramVertices p u v := by
  ext x
  simp only [mem_parallelogramVertices]
  constructor <;>
    (rintro (hx | hx | hx | hx) <;> rw [hx] <;> [exact Or.inl rfl;
      exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr (Or.inr (by abel)))])

private lemma parallelogramVertices_flip_left {E : Type*} [AddCommGroup E] (p u v : E) :
    parallelogramVertices (p + u) (-u) v = parallelogramVertices p u v := by
  ext x
  simp only [mem_parallelogramVertices]
  constructor
  · rintro (hx | hx | hx | hx) <;> rw [hx]
    · right; left; rfl
    · left; abel
    · right; right; right; abel
    · right; right; left; abel
  · rintro (hx | hx | hx | hx) <;> rw [hx]
    · right; left; abel
    · left; rfl
    · right; right; right; abel
    · right; right; left; abel

end ParallelogramVertices

/-! ### Triangles: Non-obtuse, Acute, Right, and Obtuse (Lemmas 3.1–3.2, Remark 3.1) -/

private lemma range_three_vec {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = ({a, b, c} : Set α) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

section Triangles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma angle_eq_inner_angle (x y z : E) :
    ∠ x y z = InnerProductGeometry.angle (x - y) (z - y) :=
  rfl

private lemma nonneg_inner_of_angle_le (x y z : E) (h : ∠ x y z ≤ π / 2) :
    0 ≤ ⟪x - y, z - y⟫ := by
  rw [angle_eq_inner_angle] at h
  by_contra hlt
  push Not at hlt
  exact absurd (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp hlt) (not_lt.mpr h)

private lemma pi_div_two_lt_angle_of_inner_neg (x y z : E) (h : ⟪x - y, z - y⟫ < 0) :
    π / 2 < ∠ x y z := by
  rw [angle_eq_inner_angle]
  exact InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp h

private lemma affineIndependent_of_inner_sq_lt {p : E} {u v : E}
    (h : ⟪u, v⟫ ^ 2 < ‖u‖ ^ 2 * ‖v‖ ^ 2) :
    AffineIndependent ℝ ![p, p + u, p + v] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p, p + u, p + v] 0,
    Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hp0 : ![p, p + u, p + v] 0 = p := rfl
  have hp1 : ![p, p + u, p + v] 1 = p + u := rfl
  have hp2 : ![p, p + u, p + v] 2 = p + v := rfl
  change g ⟨1, _⟩ • (![p, p + u, p + v] 1 -ᵥ ![p, p + u, p + v] 0) +
    g ⟨2, _⟩ • (![p, p + u, p + v] 2 -ᵥ ![p, p + u, p + v] 0) = 0 at hg
  rw [hp0, hp1, hp2, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, add_sub_cancel_left] at hg
  set c₁ := g ⟨1, by decide⟩
  set c₂ := g ⟨2, by decide⟩
  have h1 : ⟪c₁ • u + c₂ • v, u⟫ = 0 := by rw [hg, inner_zero_left]
  have h2 : ⟪c₁ • u + c₂ • v, v⟫ = 0 := by rw [hg, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1 h2
  rw [real_inner_comm u v] at h1
  have hdet : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 ≠ 0 := by linarith
  have hc₁ : c₁ * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) = 0 := by
    calc c₁ * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)
        = (c₁ * ‖u‖ ^ 2 + c₂ * ⟪u, v⟫) * ‖v‖ ^ 2 - (c₁ * ⟪u, v⟫ + c₂ * ‖v‖ ^ 2) * ⟪u, v⟫ := by
          ring
      _ = 0 := by rw [h1, h2]; ring
  have hc₂ : c₂ * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) = 0 := by
    calc c₂ * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)
        = (c₁ * ⟪u, v⟫ + c₂ * ‖v‖ ^ 2) * ‖u‖ ^ 2 - (c₁ * ‖u‖ ^ 2 + c₂ * ⟪u, v⟫) * ⟪u, v⟫ := by
          ring
      _ = 0 := by rw [h1, h2]; ring
  have hc1z : c₁ = 0 := (mul_eq_zero.mp hc₁).resolve_right hdet
  have hc2z : c₂ = 0 := (mul_eq_zero.mp hc₂).resolve_right hdet
  rintro ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · exact hc1z
  · exact hc2z

private lemma sum_sq_dist_eq_circumradius_sq_sub (T : Affine.Triangle ℝ E) (w : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) :
    let x := ∑ i, w i • T.points i
    ∑ i, w i * dist x (T.points i) ^ 2 = T.circumradius ^ 2 - dist x T.circumcenter ^ 2 := by
  intro x
  set P := T.circumcenter
  set R := T.circumradius
  have hxp : x - P = ∑ i, w i • (T.points i - P) := by
    calc x - P
        = (∑ i, w i • T.points i) - (∑ i, w i) • P := by rw [hw, one_smul]
      _ = ∑ i, (w i • T.points i - w i • P) := by
          rw [Finset.sum_smul, Finset.sum_sub_distrib]
      _ = ∑ i, w i • (T.points i - P) := Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  have hterm : ∀ i : Fin 3, w i * dist x (T.points i) ^ 2 =
      w i * ‖x - P‖ ^ 2 - 2 * ⟪x - P, w i • (T.points i - P)⟫ + w i * R ^ 2 := by
    intro i
    have hv : ‖T.points i - P‖ = R := by
      rw [← dist_eq_norm]; exact T.dist_circumcenter_eq_circumradius i
    have hdiff : x - T.points i = (x - P) - (T.points i - P) := by abel
    rw [dist_eq_norm, hdiff, norm_sub_sq_real, hv, real_inner_smul_right]
    ring
  calc ∑ i, w i * dist x (T.points i) ^ 2
      = ∑ i, (w i * ‖x - P‖ ^ 2 - 2 * ⟪x - P, w i • (T.points i - P)⟫ + w i * R ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i, w i) * ‖x - P‖ ^ 2 - 2 * ⟪x - P, ∑ i, w i • (T.points i - P)⟫ +
          (∑ i, w i) * R ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, ← inner_sum]
    _ = R ^ 2 - dist x P ^ 2 := by
        rw [hw, one_mul, one_mul, ← hxp, real_inner_self_eq_norm_sq, ← dist_eq_norm]
        ring

/-- For any triangle `T` in a real inner product space, the Hausdorff distance from its vertices
to its convex hull is at most its circumradius. -/
theorem hullHausdorffDist_triangle_le_circumradius (T : Affine.Triangle ℝ E) :
    hullHausdorffDist (Set.range T.points) ≤ T.circumradius := by
  have hbdd : Bornology.IsBounded (Set.range T.points) := (Set.finite_range _).isBounded
  refine hullHausdorffDist_le_of_nonneg hbdd T.circumradius_nonneg fun x hx ↦ ?_
  rw [T.convexHull_eq_closedInterior] at hx
  rcases hx with ⟨w, hw1, hwI, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  set x := ∑ i, w i • T.points i
  have hsq : Metric.infDist x (Set.range T.points) ^ 2 ≤ T.circumradius ^ 2 := by
    have hpt : ∀ i : Fin 3,
        w i * Metric.infDist x (Set.range T.points) ^ 2 ≤ w i * dist x (T.points i) ^ 2 := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hwI i).1
      exact pow_le_pow_left₀ Metric.infDist_nonneg
        (Metric.infDist_le_dist_of_mem (Set.mem_range_self i)) 2
    calc Metric.infDist x (Set.range T.points) ^ 2
        = (∑ i, w i) * Metric.infDist x (Set.range T.points) ^ 2 := by rw [hw1, one_mul]
      _ = ∑ i, w i * Metric.infDist x (Set.range T.points) ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ i, w i * dist x (T.points i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = T.circumradius ^ 2 - dist x T.circumcenter ^ 2 :=
          sum_sq_dist_eq_circumradius_sq_sub T w hw1
      _ ≤ T.circumradius ^ 2 := sub_le_self _ (sq_nonneg _)
  exact (sq_le_sq₀ Metric.infDist_nonneg T.circumradius_nonneg).mp hsq

/-- If all three interior angles of a triangle `T` are at most `π / 2`, then `T.circumcenter`
lies in `convexHull ℝ (Set.range T.points)`. -/
theorem circumcenter_mem_convexHull_of_nonobtuse (T : Affine.Triangle ℝ E)
    (h0 : ∠ (T.points 1) (T.points 0) (T.points 2) ≤ π / 2)
    (h1 : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ π / 2)
    (h2 : ∠ (T.points 0) (T.points 2) (T.points 1) ≤ π / 2) :
    T.circumcenter ∈ convexHull ℝ (Set.range T.points) := by
  set v₀ := T.points 0
  set v₁ := T.points 1
  set v₂ := T.points 2
  set u := v₁ - v₀
  set v := v₂ - v₀
  have h_uv0 : 0 ≤ ⟪u, v⟫ := nonneg_inner_of_angle_le v₁ v₀ v₂ h0
  have h_uv1 : 0 ≤ ⟪u - v, u⟫ := by
    have hneg := nonneg_inner_of_angle_le v₀ v₁ v₂ h1
    have heq1 : v₀ - v₁ = -u := by simp [u]
    have heq2 : v₂ - v₁ = v - u := by simp [u, v]
    rw [heq1, heq2, inner_neg_left, ← inner_neg_right, neg_sub, real_inner_comm] at hneg
    exact hneg
  have h_uv2 : 0 ≤ ⟪v - u, v⟫ := by
    have hneg := nonneg_inner_of_angle_le v₀ v₂ v₁ h2
    have heq1 : v₀ - v₂ = -v := by simp [v]
    have heq2 : v₁ - v₂ = u - v := by simp [u, v]
    rw [heq1, heq2, inner_neg_left, ← inner_neg_right, neg_sub, real_inner_comm] at hneg
    exact hneg
  set S₀ := 2 * ⟪u, v⟫
  set S₁ := 2 * ⟪u - v, u⟫
  set S₂ := 2 * ⟪v - u, v⟫
  set D := S₀ * S₁ + S₁ * S₂ + S₂ * S₀
  have hS0_eq : S₀ = 2 * ⟪u, v⟫ := rfl
  have hS1_eq : S₁ = 2 * (‖u‖ ^ 2 - ⟪u, v⟫) := by
    simp only [S₁, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm u v]
  have hS2_eq : S₂ = 2 * (‖v‖ ^ 2 - ⟪u, v⟫) := by
    simp only [S₂, inner_sub_left, real_inner_self_eq_norm_sq]
  have hD_eq : D = 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    rw [show D = S₀ * S₁ + S₁ * S₂ + S₂ * S₀ from rfl, hS0_eq, hS1_eq, hS2_eq]
    ring
  have hncol : ¬Collinear ℝ ({v₁, v₀, v₂} : Set E) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)).mp T.independent
  have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    rw [← angle_eq_inner_angle v₁ v₀ v₂]
    exact EuclideanGeometry.sin_pos_of_not_collinear hncol
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hsqrt_pos : 0 < Real.sqrt (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) := by
    rw [← InnerProductGeometry.sin_angle_mul_norm_mul_norm]
    exact mul_pos hsin_pos (mul_pos (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hv_ne))
  have hD_pos : 0 < D := by
    rw [hD_eq]
    have hinner_pos : 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ := Real.sqrt_pos.mp hsqrt_pos
    simp only [real_inner_self_eq_norm_sq] at hinner_pos
    linarith [show ⟪u, v⟫ * ⟪u, v⟫ = ⟪u, v⟫ ^ 2 by ring]
  set w₀ := ‖u - v‖ ^ 2 * S₀ / D
  set w₁ := ‖v‖ ^ 2 * S₁ / D
  set w₂ := ‖u‖ ^ 2 * S₂ / D
  have hw0 : 0 ≤ w₀ := div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hD_pos.le
  have hw1 : 0 ≤ w₁ := div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hD_pos.le
  have hw2 : 0 ≤ w₂ := div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) hD_pos.le
  have hsum : w₀ + w₁ + w₂ = 1 := by
    have huv_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have hmul : (w₀ + w₁ + w₂) * D = D := by
      simp only [w₀, w₁, w₂, add_mul, div_mul_cancel₀ _ hD_pos.ne']
      rw [huv_sq, hS0_eq, hS1_eq, hS2_eq, hD_eq]
      ring
    exact (mul_eq_right₀ hD_pos.ne').mp hmul
  set w : Fin 3 → ℝ := ![w₀, w₁, w₂]
  have hw_sum : ∑ i, w i = 1 := by simpa [w, Fin.sum_univ_three, add_assoc] using hsum
  have hw_Icc : ∀ i, w i ∈ Set.Icc 0 1 := by
    intro i
    fin_cases i <;> dsimp [w] <;> constructor <;> linarith
  set q := w₁ • u + w₂ • v
  set p := v₀ + q
  have hp_comb : Finset.univ.affineCombination ℝ T.points w = p := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
    have hv1 : T.points 1 = v₀ + u := (add_sub_cancel v₀ v₁).symm
    have hv2 : T.points 2 = v₀ + v := (add_sub_cancel v₀ v₂).symm
    change w₀ • v₀ + w₁ • T.points 1 + w₂ • T.points 2 = v₀ + (w₁ • u + w₂ • v)
    rw [hv1, hv2, smul_add, smul_add]
    calc w₀ • v₀ + (w₁ • v₀ + w₁ • u) + (w₂ • v₀ + w₂ • v)
        = (w₀ + w₁ + w₂) • v₀ + (w₁ • u + w₂ • v) := by simp only [add_smul]; abel
      _ = v₀ + (w₁ • u + w₂ • v) := by rw [hsum, one_smul]
  have hp_conv : p ∈ convexHull ℝ (Set.range T.points) := by
    rw [T.convexHull_eq_closedInterior, ← hp_comb,
      T.affineCombination_mem_closedInterior_iff hw_sum]
    exact hw_Icc
  have hp_span : p ∈ affineSpan ℝ (Set.range T.points) := by
    rw [← hp_comb]
    exact affineCombination_mem_affineSpan hw_sum T.points
  have hqu : ⟪q, u⟫ = ‖u‖ ^ 2 / 2 := by
    have hq_in : ⟪q, u⟫ = w₁ * ‖u‖ ^ 2 + w₂ * ⟪u, v⟫ := by
      simp only [q, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm u v]
    have hmul : ⟪q, u⟫ * D = (‖u‖ ^ 2 / 2) * D := by
      rw [hq_in, show w₁ = ‖v‖ ^ 2 * S₁ / D from rfl, show w₂ = ‖u‖ ^ 2 * S₂ / D from rfl,
        add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD_pos.ne',
        mul_right_comm _ _ D, div_mul_cancel₀ _ hD_pos.ne', hS1_eq, hS2_eq, hD_eq]
      ring
    exact mul_right_cancel₀ hD_pos.ne' hmul
  have hqv : ⟪q, v⟫ = ‖v‖ ^ 2 / 2 := by
    have hq_in : ⟪q, v⟫ = w₁ * ⟪u, v⟫ + w₂ * ‖v‖ ^ 2 := by
      simp only [q, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmul : ⟪q, v⟫ * D = (‖v‖ ^ 2 / 2) * D := by
      rw [hq_in, show w₁ = ‖v‖ ^ 2 * S₁ / D from rfl, show w₂ = ‖u‖ ^ 2 * S₂ / D from rfl,
        add_mul, mul_right_comm _ _ D, div_mul_cancel₀ _ hD_pos.ne',
        mul_right_comm _ _ D, div_mul_cancel₀ _ hD_pos.ne', hS1_eq, hS2_eq, hD_eq]
      ring
    exact mul_right_cancel₀ hD_pos.ne' hmul
  have hd0 : dist (T.points 0) p = ‖q‖ := by
    change dist v₀ (v₀ + q) = ‖q‖
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  have hd1 : dist (T.points 1) p = ‖q‖ := by
    have hv1 : T.points 1 - p = u - q := by change v₁ - (v₀ + q) = (v₁ - v₀) - q; abel
    rw [dist_eq_norm, hv1]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, real_inner_comm q u, hqu]
    ring
  have hd2 : dist (T.points 2) p = ‖q‖ := by
    have hv2 : T.points 2 - p = v - q := by change v₂ - (v₀ + q) = (v₂ - v₀) - q; abel
    rw [dist_eq_norm, hv2]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, real_inner_comm q v, hqv]
    ring
  have hdist : ∀ i : Fin 3, dist (T.points i) p = ‖q‖ := by
    intro i; fin_cases i <;> assumption
  have hp_eq : p = T.circumcenter := T.eq_circumcenter_of_dist_eq hp_span hdist
  rwa [← hp_eq]

/-- For a non-obtuse triangle `T`, `hullHausdorffDist (Set.range T.points) = T.circumradius`. -/
theorem hullHausdorffDist_triangle_eq_circumradius_of_nonobtuse (T : Affine.Triangle ℝ E)
    (h0 : ∠ (T.points 1) (T.points 0) (T.points 2) ≤ π / 2)
    (h1 : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ π / 2)
    (h2 : ∠ (T.points 0) (T.points 2) (T.points 1) ≤ π / 2) :
    hullHausdorffDist (Set.range T.points) = T.circumradius := by
  refine le_antisymm (hullHausdorffDist_triangle_le_circumradius T) ?_
  have hmem : T.circumcenter ∈ convexHull ℝ (Set.range T.points) :=
    circumcenter_mem_convexHull_of_nonobtuse T h0 h1 h2
  have hbdd : Bornology.IsBounded (Set.range T.points) := (Set.finite_range _).isBounded
  refine le_trans ?_ (infDist_le_hullHausdorffDist hbdd hmem)
  refine (Metric.le_infDist (Set.range_nonempty _)).mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [T.dist_circumcenter_eq_circumradius' i]

/-- For an acute triangle `T`, the Hausdorff distance from its vertices to its convex hull equals
all three circumradius expressions `c / (2 * sin γ) = a / (2 * sin α) = b / (2 * sin β)`. -/
theorem hausdorff_distance_acute_triangle (T : Affine.Triangle ℝ E)
    (h0 : ∠ (T.points 1) (T.points 0) (T.points 2) < π / 2)
    (h1 : ∠ (T.points 0) (T.points 1) (T.points 2) < π / 2)
    (h2 : ∠ (T.points 0) (T.points 2) (T.points 1) < π / 2) :
    hullHausdorffDist (Set.range T.points) =
        dist (T.points 0) (T.points 1) /
          (2 * Real.sin (∠ (T.points 0) (T.points 2) (T.points 1))) ∧
      hullHausdorffDist (Set.range T.points) =
        dist (T.points 1) (T.points 2) /
          (2 * Real.sin (∠ (T.points 1) (T.points 0) (T.points 2))) ∧
      hullHausdorffDist (Set.range T.points) =
        dist (T.points 0) (T.points 2) /
          (2 * Real.sin (∠ (T.points 0) (T.points 1) (T.points 2))) := by
  rw [hullHausdorffDist_triangle_eq_circumradius_of_nonobtuse T h0.le h1.le h2.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [← T.dist_div_sin_angle_div_two_eq_circumradius (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1), div_div, mul_comm]
  · rw [← T.dist_div_sin_angle_div_two_eq_circumradius (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2), div_div, mul_comm]
  · rw [← T.dist_div_sin_angle_div_two_eq_circumradius (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2), div_div, mul_comm]

/-- If a triangle `T` has a right angle at `T.points 2`, then
`hullHausdorffDist (Set.range T.points) = dist (T.points 0) (T.points 1) / 2`. -/
theorem hausdorff_distance_right_triangle (T : Affine.Triangle ℝ E)
    (h2 : ∠ (T.points 0) (T.points 2) (T.points 1) = π / 2) :
    hullHausdorffDist (Set.range T.points) = dist (T.points 0) (T.points 1) / 2 := by
  have h10 : T.points 1 ≠ T.points 0 := T.independent.injective.ne (by decide)
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (T.points 2) h10
  have hncol012 : ¬Collinear ℝ ({T.points 0, T.points 1, T.points 2} : Set E) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  have hncol201 : ¬Collinear ℝ ({T.points 2, T.points 0, T.points 1} : Set E) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)).mp T.independent
  have ha0 : 0 < ∠ (T.points 2) (T.points 0) (T.points 1) :=
    EuclideanGeometry.angle_pos_of_not_collinear hncol201
  have ha1 : 0 < ∠ (T.points 0) (T.points 1) (T.points 2) :=
    EuclideanGeometry.angle_pos_of_not_collinear hncol012
  rw [EuclideanGeometry.angle_comm (T.points 1) (T.points 2) (T.points 0), h2] at hsum
  have h0_le : ∠ (T.points 1) (T.points 0) (T.points 2) ≤ π / 2 := by
    rw [EuclideanGeometry.angle_comm]; linarith
  have h1_le : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ π / 2 := by linarith
  rw [hullHausdorffDist_triangle_eq_circumradius_of_nonobtuse T h0_le h1_le h2.le]
  rw [← T.dist_div_sin_angle_div_two_eq_circumradius (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1), h2, Real.sin_pi_div_two, div_one]

private lemma infDist_mem_closedBall_convex_tri {p₀ p₁ p₂ center : E} {R : ℝ}
    (hp₀ : p₀ ∈ Metric.closedBall center R) (hp₁ : p₁ ∈ Metric.closedBall center R)
    (hp₂ : p₂ ∈ Metric.closedBall center R) {μ₀ μ₁ μ₂ : ℝ} (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) (hμ : μ₀ + μ₁ + μ₂ = 1) {A : Set E} (hcen : center ∈ A) :
    Metric.infDist (μ₀ • p₀ + μ₁ • p₁ + μ₂ • p₂) A ≤ R := by
  have hconv : Convex ℝ (Metric.closedBall center R) := convex_closedBall center R
  let z : Fin 3 → E := ![p₀, p₁, p₂]
  let μ : Fin 3 → ℝ := ![μ₀, μ₁, μ₂]
  have hmem : (∑ i : Fin 3, μ i • z i) ∈ Metric.closedBall center R :=
    hconv.sum_mem (fun i _ ↦ by fin_cases i <;> assumption)
      (by simpa [μ, Fin.sum_univ_three, add_assoc] using hμ)
      (fun i _ ↦ by fin_cases i <;> assumption)
  have hzeq : ∑ i : Fin 3, μ i • z i = μ₀ • p₀ + μ₁ • p₁ + μ₂ • p₂ := by
    simp [μ, z, Fin.sum_univ_three, add_assoc]
  rw [hzeq, Metric.mem_closedBall] at hmem
  exact (Metric.infDist_le_dist_of_mem hcen).trans hmem

private lemma midpoint_eq_half_smul_add (p q : E) :
    midpoint ℝ p q = (2 : ℝ)⁻¹ • (p + q) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]

private lemma infDist_tri_bisect {p q r : E} {w₁ w₂ w₃ R : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw3 : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hr1 : r ∈ Metric.closedBall p R) (hr2 : r ∈ Metric.closedBall q R)
    (hm1 : midpoint ℝ p q ∈ Metric.closedBall p R) (hm2 : midpoint ℝ p q ∈ Metric.closedBall q R)
    (hR : 0 ≤ R) {A : Set E} (hpA : p ∈ A) (hqA : q ∈ A) :
    Metric.infDist (w₁ • p + w₂ • q + w₃ • r) A ≤ R := by
  rcases le_total w₂ w₁ with h12 | h12
  · have hbis : w₁ • p + w₂ • q + w₃ • r =
        (w₁ - w₂) • p + (2 * w₂) • midpoint ℝ p q + w₃ • r := by
      rw [midpoint_eq_half_smul_add, smul_smul, show (2 * w₂) * (2 : ℝ)⁻¹ = w₂ by ring,
        smul_add, sub_smul]
      abel
    rw [hbis]
    exact infDist_mem_closedBall_convex_tri (Metric.mem_closedBall_self hR) hm1 hr1
      (by linarith) (by linarith) hw3 (by linarith) hpA
  · have hbis : w₁ • p + w₂ • q + w₃ • r =
        (w₂ - w₁) • q + (2 * w₁) • midpoint ℝ p q + w₃ • r := by
      rw [midpoint_eq_half_smul_add, smul_smul, show (2 * w₁) * (2 : ℝ)⁻¹ = w₁ by ring,
        smul_add, sub_smul]
      abel
    rw [hbis]
    exact infDist_mem_closedBall_convex_tri (Metric.mem_closedBall_self hR) hm2 hr2
      (by linarith) (by linarith) hw3 (by linarith) hqA

/-- For an obtuse triangle `T` with side lengths `a = dist v₁ v₂`, `b = dist v₂ v₃`,
`c = dist v₁ v₃` satisfying `a ≤ b < c` and `π / 2 < ∠ v₁ v₂ v₃`,
`hullHausdorffDist (Set.range T.points) = b / (2 * Real.cos (∠ v₁ v₃ v₂))`. -/
theorem hausdorff_distance_obtuse_triangle (T : Affine.Triangle ℝ E)
    (h_ab : dist (T.points 0) (T.points 1) ≤ dist (T.points 1) (T.points 2))
    (h_bc : dist (T.points 1) (T.points 2) < dist (T.points 0) (T.points 2))
    (h_obt : π / 2 < ∠ (T.points 0) (T.points 1) (T.points 2)) :
    hullHausdorffDist (Set.range T.points) =
      dist (T.points 1) (T.points 2) /
        (2 * Real.cos (∠ (T.points 0) (T.points 2) (T.points 1))) := by
  set v₁ := T.points 0
  set v₂ := T.points 1
  set v₃ := T.points 2
  set a := dist v₁ v₂
  set b := dist v₂ v₃
  set c := dist v₁ v₃
  set α := ∠ v₁ v₃ v₂
  set γ := ∠ v₁ v₂ v₃
  have ha_pos : 0 < a := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hb_pos : 0 < b := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hc_pos : 0 < c := dist_pos.mpr (T.independent.injective.ne (by decide))
  have hncol : ¬Collinear ℝ ({v₁, v₂, v₃} : Set E) :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  have hγ_lt : γ < π := EuclideanGeometry.angle_lt_pi_of_not_collinear hncol
  have hcosγ_neg : Real.cos γ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt h_obt (by linarith [Real.pi_pos])
  have hloc_γ : c * c = a * a + b * b - 2 * a * b * Real.cos γ := by
    simpa [a, b, c, γ, dist_comm v₃ v₂] using
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        v₁ v₂ v₃
  have hc_gt : a ^ 2 + b ^ 2 < c ^ 2 := by
    have hprod_pos : 0 < a * b := mul_pos ha_pos hb_pos
    have hneg : 2 * a * b * Real.cos γ < 0 := by
      have : (2 * (a * b)) * Real.cos γ < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hcosγ_neg
      linarith
    nlinarith
  have hloc_α : a * a = c * c + b * b - 2 * c * b * Real.cos α := by
    simpa [a, b, c, α, dist_comm v₂ v₃] using
      EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
        v₁ v₃ v₂
  have hden1_pos : 0 < a ^ 2 + c ^ 2 - b ^ 2 := by
    have hbc_sq : b ^ 2 < c ^ 2 := (sq_lt_sq₀ hb_pos.le hc_pos.le).mpr h_bc
    nlinarith [sq_pos_of_pos ha_pos]
  have hden2_pos : 0 < b ^ 2 + c ^ 2 - a ^ 2 := by nlinarith
  set s₁₂ := a ^ 2 / (a ^ 2 + c ^ 2 - b ^ 2)
  set t₂₃ := b ^ 2 / (b ^ 2 + c ^ 2 - a ^ 2)
  have hs_pos : 0 < s₁₂ := div_pos (sq_pos_of_pos ha_pos) hden1_pos
  have ht_pos : 0 < t₂₃ := div_pos (sq_pos_of_pos hb_pos) hden2_pos
  have hgap : 1 - (s₁₂ + t₂₃) =
      c ^ 2 * (c ^ 2 - a ^ 2 - b ^ 2) / ((a ^ 2 + c ^ 2 - b ^ 2) * (b ^ 2 + c ^ 2 - a ^ 2)) := by
    simp only [s₁₂, t₂₃]; field_simp [hden1_pos.ne', hden2_pos.ne']; ring
  have hst_lt : s₁₂ + t₂₃ < 1 := by
    have hpos : 0 < 1 - (s₁₂ + t₂₃) := by
      rw [hgap]
      exact div_pos (mul_pos (sq_pos_of_pos hc_pos) (by linarith)) (mul_pos hden1_pos hden2_pos)
    linarith
  have ht_lt_half : t₂₃ < 1 - t₂₃ := by
    have hgap_t : 1 - 2 * t₂₃ = (c ^ 2 - a ^ 2 - b ^ 2) / (b ^ 2 + c ^ 2 - a ^ 2) := by
      simp only [t₂₃]; field_simp [hden2_pos.ne']; ring
    have hpos : 0 < 1 - 2 * t₂₃ := by rw [hgap_t]; exact div_pos (by linarith) hden2_pos
    linarith
  set P₁₂ := (1 - s₁₂) • v₁ + s₁₂ • v₃
  set P₂₃ := t₂₃ • v₁ + (1 - t₂₃) • v₃
  set R₁₂ := s₁₂ * c
  set R₂₃ := t₂₃ * c
  have hR12_nonneg : 0 ≤ R₁₂ := (mul_pos hs_pos hc_pos).le
  have hR23_pos : 0 < R₂₃ := mul_pos ht_pos hc_pos
  have hR_le : R₁₂ ≤ R₂₃ := by
    have hdiff : R₂₃ - R₁₂ =
        c * ((b ^ 2 - a ^ 2) * (c ^ 2 - a ^ 2 - b ^ 2)) /
          ((b ^ 2 + c ^ 2 - a ^ 2) * (a ^ 2 + c ^ 2 - b ^ 2)) := by
      simp only [R₁₂, R₂₃, s₁₂, t₂₃]; field_simp [hden1_pos.ne', hden2_pos.ne']; ring
    have hba : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith [ha_pos, hb_pos, h_ab]
    have hdiff_nonneg : 0 ≤ R₂₃ - R₁₂ := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg hc_pos.le (mul_nonneg hba (by linarith)))
        (mul_pos hden2_pos hden1_pos).le
    linarith
  have hR23_eq : R₂₃ = b / (2 * Real.cos α) := by
    have h2bc : (2 * (b * c)) * Real.cos α = b ^ 2 + c ^ 2 - a ^ 2 := by linarith
    have hbc_pos : 0 < 2 * (b * c) := mul_pos (by norm_num) (mul_pos hb_pos hc_pos)
    have hcos_pos : 0 < Real.cos α := by
      by_contra hle
      push Not at hle
      have hnp : (2 * (b * c)) * Real.cos α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbc_pos.le hle
      linarith
    have h2bc' : b ^ 2 + c ^ 2 - a ^ 2 = 2 * b * c * Real.cos α := by linarith
    simp only [R₂₃, t₂₃, h2bc']
    field_simp [hb_pos.ne', hc_pos.ne', hcos_pos.ne']
  have hnorm_a : ‖v₁ - v₂‖ = a := (dist_eq_norm v₁ v₂).symm
  have hnorm_b : ‖v₂ - v₃‖ = b := (dist_eq_norm v₂ v₃).symm
  have hnorm_c : ‖v₁ - v₃‖ = c := (dist_eq_norm v₁ v₃).symm
  have hnorm_a' : ‖v₂ - v₁‖ = a := by rw [norm_sub_rev, hnorm_a]
  have hnorm_b' : ‖v₃ - v₂‖ = b := by rw [norm_sub_rev, hnorm_b]
  have hnorm_c' : ‖v₃ - v₁‖ = c := by rw [norm_sub_rev, hnorm_c]
  have hinner1 : 2 * ⟪v₁ - v₂, v₃ - v₁⟫ = -(a ^ 2 + c ^ 2 - b ^ 2) := by
    have hdiff : v₂ - v₃ = (v₁ - v₃) - (v₁ - v₂) := by abel
    have hb2 : b ^ 2 = ‖v₁ - v₃‖ ^ 2 - 2 * ⟪v₁ - v₃, v₁ - v₂⟫ + ‖v₁ - v₂‖ ^ 2 := by
      rw [← norm_sub_sq_real (v₁ - v₃) (v₁ - v₂), ← hdiff, hnorm_b]
    rw [hnorm_c, hnorm_a] at hb2
    have hcomm : ⟪v₁ - v₂, v₃ - v₁⟫ = -⟪v₁ - v₃, v₁ - v₂⟫ := by
      rw [show v₃ - v₁ = -(v₁ - v₃) by abel, inner_neg_right, real_inner_comm]
    linarith
  have hinner2 : 2 * ⟪v₃ - v₂, v₁ - v₃⟫ = -(b ^ 2 + c ^ 2 - a ^ 2) := by
    have hdiff : v₂ - v₁ = (v₃ - v₁) - (v₃ - v₂) := by abel
    have ha2 : a ^ 2 = ‖v₃ - v₁‖ ^ 2 - 2 * ⟪v₃ - v₁, v₃ - v₂⟫ + ‖v₃ - v₂‖ ^ 2 := by
      rw [← norm_sub_sq_real (v₃ - v₁) (v₃ - v₂), ← hdiff, hnorm_a']
    rw [hnorm_c', hnorm_b'] at ha2
    have hcomm : ⟪v₃ - v₂, v₁ - v₃⟫ = -⟪v₃ - v₁, v₃ - v₂⟫ := by
      rw [show v₁ - v₃ = -(v₃ - v₁) by abel, inner_neg_right, real_inner_comm]
    linarith
  have hP12_v1 : dist P₁₂ v₁ = R₁₂ := by
    have hsub : P₁₂ - v₁ = s₁₂ • (v₃ - v₁) := by
      simp only [P₁₂, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs_pos.le, hnorm_c']
  have hP12_v2 : dist P₁₂ v₂ = R₁₂ := by
    have hsub : P₁₂ - v₂ = (v₁ - v₂) + s₁₂ • (v₃ - v₁) := by
      simp only [P₁₂, sub_smul, one_smul, smul_sub]; abel
    refine (sq_eq_sq₀ dist_nonneg hR12_nonneg).mp ?_
    rw [dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le,
      real_inner_smul_right, hnorm_a, hnorm_c']
    have hs_mul : s₁₂ * (a ^ 2 + c ^ 2 - b ^ 2) = a ^ 2 := by
      simp only [s₁₂]; field_simp [hden1_pos.ne']
    calc a ^ 2 + 2 * (s₁₂ * ⟪v₁ - v₂, v₃ - v₁⟫) + (s₁₂ * c) ^ 2
        = a ^ 2 + s₁₂ * (2 * ⟪v₁ - v₂, v₃ - v₁⟫) + R₁₂ ^ 2 := by ring
      _ = a ^ 2 - s₁₂ * (a ^ 2 + c ^ 2 - b ^ 2) + R₁₂ ^ 2 := by rw [hinner1]; ring
      _ = R₁₂ ^ 2 := by rw [hs_mul]; ring
  have hP23_v3 : dist P₂₃ v₃ = R₂₃ := by
    have hsub : P₂₃ - v₃ = t₂₃ • (v₁ - v₃) := by
      simp only [P₂₃, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, hnorm_c]
  have hP23_v2 : dist P₂₃ v₂ = R₂₃ := by
    have hsub : P₂₃ - v₂ = (v₃ - v₂) + t₂₃ • (v₁ - v₃) := by
      simp only [P₂₃, sub_smul, one_smul, smul_sub]; abel
    refine (sq_eq_sq₀ dist_nonneg hR23_pos.le).mp ?_
    rw [dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
      real_inner_smul_right, hnorm_b', hnorm_c]
    have ht_mul : t₂₃ * (b ^ 2 + c ^ 2 - a ^ 2) = b ^ 2 := by
      simp only [t₂₃]; field_simp [hden2_pos.ne']
    calc b ^ 2 + 2 * (t₂₃ * ⟪v₃ - v₂, v₁ - v₃⟫) + (t₂₃ * c) ^ 2
        = b ^ 2 + t₂₃ * (2 * ⟪v₃ - v₂, v₁ - v₃⟫) + R₂₃ ^ 2 := by ring
      _ = b ^ 2 - t₂₃ * (b ^ 2 + c ^ 2 - a ^ 2) + R₂₃ ^ 2 := by rw [hinner2]; ring
      _ = R₂₃ ^ 2 := by rw [ht_mul]; ring
  have hP23_v1 : R₂₃ < dist P₂₃ v₁ := by
    have hsub : P₂₃ - v₁ = (1 - t₂₃) • (v₃ - v₁) := by
      simp only [P₂₃, sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), hnorm_c']
    exact mul_lt_mul_of_pos_right ht_lt_half hc_pos
  have ha_half : a / 2 ≤ R₂₃ := by
    have htri : a ≤ dist v₁ P₁₂ + dist P₁₂ v₂ := dist_triangle v₁ P₁₂ v₂
    rw [dist_comm v₁ P₁₂, hP12_v1, hP12_v2] at htri; linarith
  have hb_half : b / 2 ≤ R₂₃ := by
    have htri : b ≤ dist v₂ P₂₃ + dist P₂₃ v₃ := dist_triangle v₂ P₂₃ v₃
    rw [dist_comm v₂ P₂₃, hP23_v2, hP23_v3] at htri; linarith
  have hbdd : Bornology.IsBounded (Set.range T.points) := (Set.finite_range _).isBounded
  have hv1_mem : v₁ ∈ Set.range T.points := Set.mem_range_self 0
  have hv2_mem : v₂ ∈ Set.range T.points := Set.mem_range_self 1
  have hv3_mem : v₃ ∈ Set.range T.points := Set.mem_range_self 2
  rw [← hR23_eq]
  refine le_antisymm ?_ ?_
  · refine hullHausdorffDist_le_of_nonneg hbdd hR23_pos.le fun x hx ↦ ?_
    rw [T.convexHull_eq_closedInterior] at hx
    rcases hx with ⟨w, hw1, hwI, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_three]
    set w₀ := w 0
    set w₁ := w 1
    set w₂ := w 2
    have hw0_nn : 0 ≤ w₀ := (hwI 0).1
    have hw1_nn : 0 ≤ w₁ := (hwI 1).1
    have hw2_nn : 0 ≤ w₂ := (hwI 2).1
    have hw_sum : w₀ + w₁ + w₂ = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw1
    have hball_P12_v1 : P₁₂ ∈ Metric.closedBall v₁ R₂₃ :=
      Metric.mem_closedBall.mpr (hP12_v1.le.trans hR_le)
    have hball_P12_v2 : P₁₂ ∈ Metric.closedBall v₂ R₂₃ :=
      Metric.mem_closedBall.mpr (hP12_v2.le.trans hR_le)
    have hball_P23_v2 : P₂₃ ∈ Metric.closedBall v₂ R₂₃ := Metric.mem_closedBall.mpr hP23_v2.le
    have hball_P23_v3 : P₂₃ ∈ Metric.closedBall v₃ R₂₃ := Metric.mem_closedBall.mpr hP23_v3.le
    have hm12_v1 : midpoint ℝ v₁ v₂ ∈ Metric.closedBall v₁ R₂₃ := by
      rw [Metric.mem_closedBall, dist_midpoint_left, Real.norm_of_nonneg (by positivity)]
      simpa [div_eq_inv_mul] using ha_half
    have hm12_v2 : midpoint ℝ v₁ v₂ ∈ Metric.closedBall v₂ R₂₃ := by
      rw [Metric.mem_closedBall, dist_midpoint_right, Real.norm_of_nonneg (by positivity)]
      simpa [div_eq_inv_mul] using ha_half
    have hm23_v2 : midpoint ℝ v₂ v₃ ∈ Metric.closedBall v₂ R₂₃ := by
      rw [Metric.mem_closedBall, dist_midpoint_left, Real.norm_of_nonneg (by positivity)]
      simpa [div_eq_inv_mul] using hb_half
    have hm23_v3 : midpoint ℝ v₂ v₃ ∈ Metric.closedBall v₃ R₂₃ := by
      rw [Metric.mem_closedBall, dist_midpoint_right, Real.norm_of_nonneg (by positivity)]
      simpa [div_eq_inv_mul] using hb_half
    rcases le_or_gt w₂ (s₁₂ * (w₀ + w₂)) with hc1 | hc1
    · set l₁ := (s₁₂ * (w₀ + w₂) - w₂) / s₁₂
      set l₂ := w₁
      set l₃ := w₂ / s₁₂
      have hl1_nn : 0 ≤ l₁ := div_nonneg (by linarith) hs_pos.le
      have hl3_nn : 0 ≤ l₃ := div_nonneg hw2_nn hs_pos.le
      have hl_sum : l₁ + l₂ + l₃ = 1 := by
        have hmul : (l₁ + l₂ + l₃) * s₁₂ = 1 * s₁₂ := by
          calc (l₁ + l₂ + l₃) * s₁₂
              = l₁ * s₁₂ + l₂ * s₁₂ + l₃ * s₁₂ := by ring
            _ = (s₁₂ * (w₀ + w₂) - w₂) + w₁ * s₁₂ + w₂ := by
                rw [div_mul_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hs_pos.ne']
            _ = (w₀ + w₁ + w₂) * s₁₂ := by ring
            _ = 1 * s₁₂ := by rw [hw_sum]
        exact mul_right_cancel₀ hs_pos.ne' hmul
      have hx_eq : w₀ • v₁ + w₁ • v₂ + w₂ • v₃ = l₁ • v₁ + l₂ • v₂ + l₃ • P₁₂ := by
        have h1 : l₁ + l₃ * (1 - s₁₂) = w₀ := by
          have hmul : (l₁ + l₃ * (1 - s₁₂)) * s₁₂ = w₀ * s₁₂ := by
            simp only [l₁, l₃, add_mul]
            rw [mul_right_comm (w₂ / s₁₂), div_mul_cancel₀ _ hs_pos.ne',
              div_mul_cancel₀ _ hs_pos.ne']
            ring
          exact mul_right_cancel₀ hs_pos.ne' hmul
        have h3 : l₃ * s₁₂ = w₂ := div_mul_cancel₀ w₂ hs_pos.ne'
        simp only [P₁₂, smul_add, smul_smul]
        calc w₀ • v₁ + w₁ • v₂ + w₂ • v₃
            = (l₁ + l₃ * (1 - s₁₂)) • v₁ + l₂ • v₂ + (l₃ * s₁₂) • v₃ := by rw [h1, h3]
          _ = l₁ • v₁ + l₂ • v₂ + ((l₃ * (1 - s₁₂)) • v₁ + (l₃ * s₁₂) • v₃) := by
              rw [add_smul]; abel
      rw [hx_eq]
      exact infDist_tri_bisect hl1_nn hw1_nn hl3_nn hl_sum hball_P12_v1 hball_P12_v2
        hm12_v1 hm12_v2 hR23_pos.le hv1_mem hv2_mem
    · rcases le_or_gt w₂ ((1 - t₂₃) * (w₀ + w₂)) with hc2 | hc2
      · set d := (1 - t₂₃) - s₁₂
        have hd_pos : 0 < d := by linarith
        set l₁ := ((1 - t₂₃) * (w₀ + w₂) - w₂) / d
        set l₂ := w₁
        set l₃ := (w₂ - s₁₂ * (w₀ + w₂)) / d
        have hl1_nn : 0 ≤ l₁ := div_nonneg (by linarith) hd_pos.le
        have hl3_nn : 0 ≤ l₃ := div_nonneg (by linarith) hd_pos.le
        have hl_sum : l₁ + l₂ + l₃ = 1 := by
          have hmul : (l₁ + l₂ + l₃) * d = 1 * d := by
            calc (l₁ + l₂ + l₃) * d
                = l₁ * d + l₂ * d + l₃ * d := by ring
              _ = ((1 - t₂₃) * (w₀ + w₂) - w₂) + w₁ * d + (w₂ - s₁₂ * (w₀ + w₂)) := by
                  rw [div_mul_cancel₀ _ hd_pos.ne', div_mul_cancel₀ _ hd_pos.ne']
              _ = (w₀ + w₁ + w₂) * d := by simp only [d]; ring
              _ = 1 * d := by rw [hw_sum]
          exact mul_right_cancel₀ hd_pos.ne' hmul
        have hx_eq : w₀ • v₁ + w₁ • v₂ + w₂ • v₃ = l₁ • P₁₂ + l₂ • v₂ + l₃ • P₂₃ := by
          have h1 : l₁ * (1 - s₁₂) + l₃ * t₂₃ = w₀ := by
            have hmul : (l₁ * (1 - s₁₂) + l₃ * t₂₃) * d = w₀ * d := by
              simp only [l₁, l₃, add_mul]
              rw [mul_right_comm _ (1 - s₁₂) d, div_mul_cancel₀ _ hd_pos.ne',
                mul_right_comm _ t₂₃ d, div_mul_cancel₀ _ hd_pos.ne']
              simp only [d]; ring
            exact mul_right_cancel₀ hd_pos.ne' hmul
          have h3 : l₁ * s₁₂ + l₃ * (1 - t₂₃) = w₂ := by
            have hmul : (l₁ * s₁₂ + l₃ * (1 - t₂₃)) * d = w₂ * d := by
              simp only [l₁, l₃, add_mul]
              rw [mul_right_comm _ s₁₂ d, div_mul_cancel₀ _ hd_pos.ne',
                mul_right_comm _ (1 - t₂₃) d, div_mul_cancel₀ _ hd_pos.ne']
              simp only [d]; ring
            exact mul_right_cancel₀ hd_pos.ne' hmul
          simp only [P₁₂, P₂₃, smul_add, smul_smul]
          calc w₀ • v₁ + w₁ • v₂ + w₂ • v₃
              = (l₁ * (1 - s₁₂) + l₃ * t₂₃) • v₁ + l₂ • v₂ +
                  (l₁ * s₁₂ + l₃ * (1 - t₂₃)) • v₃ := by rw [h1, h3]
            _ = (l₁ * (1 - s₁₂)) • v₁ + (l₁ * s₁₂) • v₃ + l₂ • v₂ +
                  ((l₃ * t₂₃) • v₁ + (l₃ * (1 - t₂₃)) • v₃) := by
                simp only [add_smul]; abel
        rw [hx_eq]
        exact infDist_mem_closedBall_convex_tri hball_P12_v2
          (Metric.mem_closedBall_self hR23_pos.le) hball_P23_v2 hl1_nn hw1_nn hl3_nn hl_sum
          hv2_mem
      · have hc3 : w₀ ≤ t₂₃ * (w₀ + w₂) := by
          have h1 : (1 - t₂₃) * (w₀ + w₂) + t₂₃ * (w₀ + w₂) = w₀ + w₂ := by ring
          linarith
        set μ₁ := w₁
        set μ₂ := (t₂₃ * (w₀ + w₂) - w₀) / t₂₃
        set μ₃ := w₀ / t₂₃
        have hμ2_nn : 0 ≤ μ₂ := div_nonneg (by linarith) ht_pos.le
        have hμ3_nn : 0 ≤ μ₃ := div_nonneg hw0_nn ht_pos.le
        have hμ_sum : μ₁ + μ₂ + μ₃ = 1 := by
          have hmul : (μ₁ + μ₂ + μ₃) * t₂₃ = 1 * t₂₃ := by
            calc (μ₁ + μ₂ + μ₃) * t₂₃
                = μ₁ * t₂₃ + μ₂ * t₂₃ + μ₃ * t₂₃ := by ring
              _ = w₁ * t₂₃ + (t₂₃ * (w₀ + w₂) - w₀) + w₀ := by
                  rw [div_mul_cancel₀ _ ht_pos.ne', div_mul_cancel₀ _ ht_pos.ne']
              _ = (w₀ + w₁ + w₂) * t₂₃ := by ring
              _ = 1 * t₂₃ := by rw [hw_sum]
          exact mul_right_cancel₀ ht_pos.ne' hmul
        have hx_eq : w₀ • v₁ + w₁ • v₂ + w₂ • v₃ = μ₁ • v₂ + μ₂ • v₃ + μ₃ • P₂₃ := by
          have h1 : μ₃ * t₂₃ = w₀ := div_mul_cancel₀ w₀ ht_pos.ne'
          have h3 : μ₂ + μ₃ * (1 - t₂₃) = w₂ := by
            have hmul : (μ₂ + μ₃ * (1 - t₂₃)) * t₂₃ = w₂ * t₂₃ := by
              simp only [μ₂, μ₃, add_mul]
              rw [div_mul_cancel₀ _ ht_pos.ne', mul_right_comm (w₀ / t₂₃),
                div_mul_cancel₀ _ ht_pos.ne']
              ring
            exact mul_right_cancel₀ ht_pos.ne' hmul
          simp only [P₂₃, smul_add, smul_smul]
          calc w₀ • v₁ + w₁ • v₂ + w₂ • v₃
              = (μ₃ * t₂₃) • v₁ + μ₁ • v₂ + (μ₂ + μ₃ * (1 - t₂₃)) • v₃ := by rw [h1, h3]
            _ = μ₁ • v₂ + μ₂ • v₃ + ((μ₃ * t₂₃) • v₁ + (μ₃ * (1 - t₂₃)) • v₃) := by
                rw [add_smul]; abel
        rw [hx_eq]
        exact infDist_tri_bisect hw1_nn hμ2_nn hμ3_nn hμ_sum hball_P23_v2 hball_P23_v3
          hm23_v2 hm23_v3 hR23_pos.le hv2_mem hv3_mem
  · have hP23_mem : P₂₃ ∈ convexHull ℝ (Set.range T.points) := by
      rw [T.convexHull_eq_closedInterior]
      refine ⟨![t₂₃, 0, 1 - t₂₃], by simp [Fin.sum_univ_three], fun i ↦ ?_, ?_⟩
      · fin_cases i <;> dsimp <;> constructor <;> linarith
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_three]),
          Fin.sum_univ_three]
        simp [P₂₃, v₁, v₃]
    refine le_trans ?_ (infDist_le_hullHausdorffDist hbdd hP23_mem)
    refine (Metric.le_infDist (Set.range_nonempty _)).mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hP23_v1.le
    · exact hP23_v2.ge
    · exact hP23_v3.ge

end Triangles

/-! ### Parallelograms (Lemma 3.3 and General Bound) -/

section Parallelograms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_convexHull_three_of_nonneg {a b c : E} {w₀ w₁ w₂ : ℝ}
    (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  have hc := Finset.centerMass_mem_convexHull (s := ({a, b, c} : Set E))
    (Finset.univ : Finset (Fin 3)) (w := ![w₀, w₁, w₂]) (z := ![a, b, c])
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three]; linarith)
    (fun i _ ↦ by fin_cases i <;> simp)
  rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Fin.sum_univ_three]; linarith),
    Fin.sum_univ_three] at hc
  change w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ ({a, b, c} : Set E) at hc
  exact hc

private lemma parallelogram_hullHausdorffDist_le_triangle (p u v : E) :
    hullHausdorffDist (parallelogramVertices p u v) ≤ hullHausdorffDist {p, p + u, p + v} := by
  have hbddP : Bornology.IsBounded (parallelogramVertices p u v) :=
    isBounded_parallelogramVertices p u v
  have hbddT : Bornology.IsBounded ({p, p + u, p + v} : Set E) :=
    (((Set.finite_singleton _).insert _).insert _).isBounded
  refine hullHausdorffDist_le_of_nonneg hbddP hullHausdorffDist_nonneg fun x hx ↦ ?_
  rw [convexHull_parallelogramVertices_eq] at hx
  rcases hx with ⟨s, hs, t, ht, rfl⟩
  let φ : E → E := fun z ↦ (p + u + v) - (z - p)
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun a b ↦ by
    have hsub : φ a - φ b = b - a := by simp only [φ]; abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_sub_rev]
  have hsubT : ({p, p + u, p + v} : Set E) ⊆ parallelogramVertices p u v := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_parallelogramVertices] at hy ⊢
    tauto
  have hφ_img : φ '' ({p, p + u, p + v} : Set E) ⊆ parallelogramVertices p u v := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    simp only [mem_parallelogramVertices, φ]
    rcases hy with hy | hy | hy <;> rw [hy]
    · right; right; right; abel
    · right; right; left; abel
    · right; left; abel
  rcases le_or_gt (s + t) 1 with hst | hst
  · have hz_mem : p + s • u + t • v ∈ convexHull ℝ ({p, p + u, p + v} : Set E) := by
      have heq : p + s • u + t • v = (1 - s - t) • p + s • (p + u) + t • (p + v) := by
        simp only [smul_add, sub_smul, one_smul]; abel
      rw [heq]
      exact mem_convexHull_three_of_nonneg (by linarith) hs.1 ht.1 (by ring)
    have hle : Metric.infDist (p + s • u + t • v) (parallelogramVertices p u v) ≤
        Metric.infDist (p + s • u + t • v) ({p, p + u, p + v} : Set E) :=
      Metric.infDist_le_infDist_of_subset hsubT ⟨p, by simp⟩
    exact hle.trans (infDist_le_hullHausdorffDist hbddT hz_mem)
  · have hφz_eq : φ (p + s • u + t • v) = p + (1 - s) • u + (1 - t) • v := by
      simp only [φ, sub_smul, one_smul]; abel
    have hφz_mem : φ (p + s • u + t • v) ∈ convexHull ℝ ({p, p + u, p + v} : Set E) := by
      rw [hφz_eq]
      have heq : p + (1 - s) • u + (1 - t) • v =
          (s + t - 1) • p + (1 - s) • (p + u) + (1 - t) • (p + v) := by
        simp only [smul_add, add_smul, sub_smul, one_smul]; abel
      rw [heq]
      exact mem_convexHull_three_of_nonneg (by linarith) (by linarith [hs.2])
        (by linarith [ht.2]) (by ring)
    have hφ_inv : φ (φ (p + s • u + t • v)) = p + s • u + t • v := by simp only [φ]; abel
    have hle1 : Metric.infDist (p + s • u + t • v) (parallelogramVertices p u v) ≤
        Metric.infDist (φ (φ (p + s • u + t • v))) (φ '' ({p, p + u, p + v} : Set E)) := by
      rw [hφ_inv]
      exact Metric.infDist_le_infDist_of_subset hφ_img ⟨φ p, p, by simp, rfl⟩
    rw [Metric.infDist_image hφ_iso] at hle1
    exact hle1.trans (infDist_le_hullHausdorffDist hbddT hφz_mem)

/-- For a rectangle (`⟪u, v⟫ = 0`), `hullHausdorffDist (parallelogramVertices p u v)` equals
`Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2`. -/
theorem hullHausdorffDist_rectangle (p u v : E) (huv : ⟪u, v⟫ = 0) :
    hullHausdorffDist (parallelogramVertices p u v) = Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  set R := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2
  have hR_nn : 0 ≤ R := by positivity
  have hR_sq : R ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
    rw [show R = Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 from rfl, div_pow,
      Real.sq_sqrt (by positivity)]
    ring
  have hbdd := isBounded_parallelogramVertices p u v
  refine le_antisymm ?_ ?_
  · refine hullHausdorffDist_le_of_nonneg hbdd hR_nn fun x hx ↦ ?_
    rw [convexHull_parallelogramVertices_eq] at hx
    rcases hx with ⟨s, hs, t, ht, rfl⟩
    have hquad : ∀ (a b : ℝ) (y : E), a ^ 2 ≤ 1 / 4 → b ^ 2 ≤ 1 / 4 →
        (p + s • u + t • v) - y = a • u + b • v → y ∈ parallelogramVertices p u v →
        Metric.infDist (p + s • u + t • v) (parallelogramVertices p u v) ≤ R := by
      intro a b y ha hb hdiff hy
      refine (Metric.infDist_le_dist_of_mem hy).trans ?_
      refine (sq_le_sq₀ dist_nonneg hR_nn).mp ?_
      rw [dist_eq_norm, hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, huv]
      simp only [mul_zero, add_zero, mul_pow, sq_abs, hR_sq]
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    rcases le_total s (1 / 2 : ℝ) with hs_le | hs_ge <;>
      rcases le_total t (1 / 2 : ℝ) with ht_le | ht_ge
    · exact hquad s t p (by nlinarith [hs.1]) (by nlinarith [ht.1]) (by abel) (by simp)
    · exact hquad s (t - 1) (p + v) (by nlinarith [hs.1]) (by nlinarith [ht.2])
        (by rw [sub_smul, one_smul]; abel) (by simp)
    · exact hquad (s - 1) t (p + u) (by nlinarith [hs.2]) (by nlinarith [ht.1])
        (by rw [sub_smul, one_smul]; abel) (by simp)
    · exact hquad (s - 1) (t - 1) (p + u + v) (by nlinarith [hs.2]) (by nlinarith [ht.2])
        (by rw [sub_smul, sub_smul, one_smul, one_smul]; abel) (by simp)
  · set c := p + (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hc_mem : c ∈ convexHull ℝ (parallelogramVertices p u v) := by
      rw [convexHull_parallelogramVertices_eq]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    refine le_trans ?_ (infDist_le_hullHausdorffDist hbdd hc_mem)
    refine (Metric.le_infDist (parallelogramVertices_nonempty p u v)).mpr ?_
    have hdist_orth : ∀ (a b : ℝ) (y : E), a ^ 2 = 1 / 4 → b ^ 2 = 1 / 4 →
        c - y = a • u + b • v → R ≤ dist c y := by
      intro a b y ha hb hdiff
      refine (sq_le_sq₀ hR_nn dist_nonneg).mp ?_
      rw [dist_eq_norm, hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, huv]
      simp only [mul_zero, add_zero, mul_pow, sq_abs, ha, hb, hR_sq]
      ring_nf; exact le_rfl
    have hu_half : (1 / 2 : ℝ) • u - u = (-1 / 2 : ℝ) • u := by
      calc (1 / 2 : ℝ) • u - u = (1 / 2 : ℝ) • u - (1 : ℝ) • u := by rw [one_smul]
        _ = ((1 / 2 : ℝ) - 1) • u := (sub_smul _ _ _).symm
        _ = (-1 / 2 : ℝ) • u := by norm_num
    have hv_half : (1 / 2 : ℝ) • v - v = (-1 / 2 : ℝ) • v := by
      calc (1 / 2 : ℝ) • v - v = (1 / 2 : ℝ) • v - (1 : ℝ) • v := by rw [one_smul]
        _ = ((1 / 2 : ℝ) - 1) • v := (sub_smul _ _ _).symm
        _ = (-1 / 2 : ℝ) • v := by norm_num
    intro y hy
    simp only [mem_parallelogramVertices] at hy
    rcases hy with hy | hy | hy | hy <;> rw [hy]
    · exact hdist_orth (1 / 2) (1 / 2) p (by norm_num) (by norm_num) (by simp only [c]; abel)
    · refine hdist_orth (-1 / 2) (1 / 2) (p + u) (by norm_num) (by norm_num) ?_
      calc c - (p + u) = ((1 / 2 : ℝ) • u - u) + (1 / 2 : ℝ) • v := by simp only [c]; abel
        _ = (-1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by rw [hu_half]
    · refine hdist_orth (1 / 2) (-1 / 2) (p + v) (by norm_num) (by norm_num) ?_
      calc c - (p + v) = (1 / 2 : ℝ) • u + ((1 / 2 : ℝ) • v - v) := by simp only [c]; abel
        _ = (1 / 2 : ℝ) • u + (-1 / 2 : ℝ) • v := by rw [hv_half]
    · refine hdist_orth (-1 / 2) (-1 / 2) (p + u + v) (by norm_num) (by norm_num) ?_
      calc c - (p + u + v) = ((1 / 2 : ℝ) • u - u) + ((1 / 2 : ℝ) • v - v) := by
            simp only [c]; abel
        _ = (-1 / 2 : ℝ) • u + (-1 / 2 : ℝ) • v := by rw [hu_half, hv_half]

/-- For a nondegenerate parallelogram with side lengths `0 < ‖u‖ ≤ ‖v‖` and acute or right corner
angle `0 ≤ ⟪u, v⟫ < ‖u‖ * ‖v‖`, `hullHausdorffDist (parallelogramVertices p u v)` is bounded above
by the rectangle value `Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2`. -/
theorem hausdorff_distance_parallelogram (p u v : E) (hu : 0 < ‖u‖) (huv_norm : ‖u‖ ≤ ‖v‖)
    (huv_nonneg : 0 ≤ ⟪u, v⟫) (huv_lt : ⟪u, v⟫ < ‖u‖ * ‖v‖) :
    hullHausdorffDist (parallelogramVertices p u v) ≤ Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  refine (parallelogram_hullHausdorffDist_le_triangle p u v).trans ?_
  set a := ‖u‖
  set x := ‖v‖
  set k := ⟪u, v⟫
  have hx_pos : 0 < x := lt_of_lt_of_le hu huv_norm
  have hdet : k ^ 2 < a ^ 2 * x ^ 2 := by nlinarith
  have hind : AffineIndependent ℝ ![p, p + u, p + v] := affineIndependent_of_inner_sq_lt hdet
  let T : Affine.Triangle ℝ E := ⟨![p, p + u, p + v], hind⟩
  have hrange : Set.range T.points = ({p, p + u, p + v} : Set E) :=
    range_three_vec p (p + u) (p + v)
  rw [← hrange]
  have hR_nn : 0 ≤ Real.sqrt (a ^ 2 + x ^ 2) / 2 := by positivity
  rcases le_or_gt k (a ^ 2) with hcase | hcase
  · have h0 : ∠ (T.points 1) (T.points 0) (T.points 2) ≤ π / 2 := by
      have hi : ¬(⟪u, v⟫ < 0) := not_lt.mpr huv_nonneg
      rw [InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, not_lt] at hi
      simpa [T, angle_eq_inner_angle] using hi
    have h1 : ∠ (T.points 0) (T.points 1) (T.points 2) ≤ π / 2 := by
      have hi : 0 ≤ ⟪-u, v - u⟫ := by
        rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; linarith
      rw [← not_lt, InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, not_lt] at hi
      simpa [T, angle_eq_inner_angle] using hi
    have h2 : ∠ (T.points 0) (T.points 2) (T.points 1) ≤ π / 2 := by
      have hi : 0 ≤ ⟪-v, u - v⟫ := by
        rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
        linarith [(sq_le_sq₀ hu.le hx_pos.le).mpr huv_norm]
      rw [← not_lt, InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, not_lt] at hi
      simpa [T, angle_eq_inner_angle] using hi
    rw [hullHausdorffDist_triangle_eq_circumradius_of_nonobtuse T h0 h1 h2]
    rw [← T.dist_div_sin_angle_div_two_eq_circumradius (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)]
    set γ := ∠ (T.points 1) (T.points 0) (T.points 2)
    have hncol : ¬Collinear ℝ ({T.points 1, T.points 0, T.points 2} : Set E) :=
      (affineIndependent_iff_not_collinear_of_ne (by decide : (1 : Fin 3) ≠ 0)
        (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)).mp T.independent
    have hsin_pos : 0 < Real.sin γ := EuclideanGeometry.sin_pos_of_not_collinear hncol
    have hsin_sq : Real.sin γ ^ 2 = (a ^ 2 * x ^ 2 - k ^ 2) / (a ^ 2 * x ^ 2) := by
      have hcos : Real.cos γ = k / (a * x) := by
        simpa [T, γ, a, x, k, angle_eq_inner_angle] using InnerProductGeometry.cos_angle u v
      have hpy : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
      rw [hcos] at hpy
      have hax0 : a * x ≠ 0 := (mul_pos hu hx_pos).ne'
      field_simp at hpy ⊢
      linarith
    have hdist_sq : dist (T.points 1) (T.points 2) ^ 2 = a ^ 2 + x ^ 2 - 2 * k := by
      have hsub : T.points 1 - T.points 2 = u - v := by simp [T]
      rw [dist_eq_norm, hsub, norm_sub_sq_real]; ring
    refine (sq_le_sq₀ (by positivity) hR_nn).mp ?_
    rw [div_pow, div_pow, hsin_sq, hdist_sq, div_pow, Real.sq_sqrt (by positivity),
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hpoly : 0 ≤ k * (2 * a ^ 2 * x ^ 2 - (a ^ 2 + x ^ 2) * k) := by
      have hax : a ^ 2 ≤ x ^ 2 := (sq_le_sq₀ hu.le hx_pos.le).mpr huv_norm
      have h1 : (a ^ 2 + x ^ 2) * k ≤ (a ^ 2 + x ^ 2) * a ^ 2 :=
        mul_le_mul_of_nonneg_left hcase (by positivity)
      have h2 : (a ^ 2 + x ^ 2) * a ^ 2 ≤ 2 * a ^ 2 * x ^ 2 := by nlinarith
      exact mul_nonneg huv_nonneg (by linarith)
    have hden1 : 0 < a ^ 2 * x ^ 2 - k ^ 2 := by linarith
    have hden2 : 0 < a ^ 2 * x ^ 2 := mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hx_pos)
    have hden_pos : 0 < (a ^ 2 * x ^ 2 - k ^ 2) / (a ^ 2 * x ^ 2) * 4 :=
      mul_pos (div_pos hden1 hden2) (by norm_num)
    rw [div_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have hlhs : (a ^ 2 + x ^ 2 - 2 * k) * 4 ≤
        (a ^ 2 + x ^ 2) * ((a ^ 2 * x ^ 2 - k ^ 2) / (a ^ 2 * x ^ 2) * 4) := by
      rw [← mul_div_right_comm, ← mul_div_assoc, le_div_iff₀ hden2]
      linarith
    exact hlhs
  · have h_obt : π / 2 < ∠ p (p + u) (p + v) := by
      refine pi_div_two_lt_angle_of_inner_neg p (p + u) (p + v) ?_
      have heq1 : p - (p + u) = -u := by abel
      have heq2 : p + v - (p + u) = v - u := by abel
      rw [heq1, heq2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    set d₂ := ‖u - v‖
    have hd2_sq : d₂ ^ 2 = a ^ 2 + x ^ 2 - 2 * k := by rw [norm_sub_sq_real u v]; ring
    have hd2_lt_x : d₂ < x := by
      refine (sq_lt_sq₀ (norm_nonneg _) hx_pos.le).mp ?_
      nlinarith [sq_pos_of_pos hu, hd2_sq, hcase]
    have hx_le_R : x / 2 ≤ Real.sqrt (a ^ 2 + x ^ 2) / 2 :=
      div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])) (by norm_num)
    rcases le_total a d₂ with had | hda
    · have h_ab : dist (T.points 0) (T.points 1) ≤ dist (T.points 1) (T.points 2) := by
        simpa [T, dist_eq_norm, a, d₂] using had
      have h_bc : dist (T.points 1) (T.points 2) < dist (T.points 0) (T.points 2) := by
        simpa [T, dist_eq_norm, d₂, x, norm_sub_rev] using hd2_lt_x
      have hobt' : π / 2 < ∠ (T.points 0) (T.points 1) (T.points 2) := by
        simpa [T] using h_obt
      rw [hausdorff_distance_obtuse_triangle T h_ab h_bc hobt']
      have hcos : Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) =
          (x ^ 2 - k) / (x * d₂) := by
        have h1 : T.points 0 - T.points 2 = -v := by simp [T]
        have h2 : T.points 1 - T.points 2 = u - v := by simp [T]
        have hc := InnerProductGeometry.cos_angle (-v) (u - v)
        have h_in : ⟪-v, u - v⟫ = x ^ 2 - k := by
          rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u v]
          ring
        have hd2_eq : ‖u - v‖ = d₂ := rfl
        have hv_eq : ‖-v‖ = x := norm_neg v
        rw [h_in, hv_eq, hd2_eq] at hc
        rw [angle_eq_inner_angle, h1, h2]
        exact hc
      have hdist_12 : dist (T.points 1) (T.points 2) = d₂ := by simp [T, dist_eq_norm, d₂]
      rw [hdist_12, hcos]
      have hd2_pos : 0 < d₂ := lt_of_lt_of_le hu had
      have hxk_pos : 0 < x ^ 2 - k := by nlinarith [hu, huv_norm, huv_lt]
      have h_eq : d₂ / (2 * ((x ^ 2 - k) / (x * d₂))) =
          x * (a ^ 2 + x ^ 2 - 2 * k) / (2 * (x ^ 2 - k)) := by
        rw [← hd2_sq]; field_simp [hx_pos.ne', hd2_pos.ne', hxk_pos.ne']
      rw [h_eq]
      refine le_trans ?_ hx_le_R
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hx_pos, hcase]
    · have hind' : AffineIndependent ℝ ![p + v, p + u, p] := by
        have hdet' : ⟪u - v, -v⟫ ^ 2 < ‖u - v‖ ^ 2 * ‖-v‖ ^ 2 := by
          have hin : ⟪u - v, -v⟫ = x ^ 2 - k := by
            rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
            ring
          rw [hin, show ‖u - v‖ ^ 2 = a ^ 2 + x ^ 2 - 2 * k from hd2_sq, norm_neg]
          nlinarith [hdet]
        have heq : ![p + v, p + u, p] = ![p + v, (p + v) + (u - v), (p + v) + (-v)] := by
          ext i; fin_cases i <;> simp
        rw [heq]
        exact affineIndependent_of_inner_sq_lt hdet'
      let T' : Affine.Triangle ℝ E := ⟨![p + v, p + u, p], hind'⟩
      have hrange' : Set.range T'.points = Set.range T.points := by
        rw [hrange, range_three_vec]
        ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hrange']
      have hT'0 : T'.points 0 = p + v := rfl
      have hT'1 : T'.points 1 = p + u := rfl
      have hT'2 : T'.points 2 = p := rfl
      have h_ab : dist (T'.points 0) (T'.points 1) ≤ dist (T'.points 1) (T'.points 2) := by
        rw [hT'0, hT'1, hT'2, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
          add_sub_cancel_left, norm_sub_rev]
        exact hda
      have h_bc : dist (T'.points 1) (T'.points 2) < dist (T'.points 0) (T'.points 2) := by
        rw [hT'0, hT'1, hT'2, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
          add_sub_cancel_left]
        nlinarith [hu, huv_norm, hcase]
      have hobt' : π / 2 < ∠ (T'.points 0) (T'.points 1) (T'.points 2) := by
        rw [hT'0, hT'1, hT'2, EuclideanGeometry.angle_comm]; exact h_obt
      rw [hausdorff_distance_obtuse_triangle T' h_ab h_bc hobt']
      have hcos : Real.cos (∠ (T'.points 0) (T'.points 2) (T'.points 1)) = k / (a * x) := by
        rw [hT'0, hT'1, hT'2, angle_eq_inner_angle, add_sub_cancel_left, add_sub_cancel_left,
          InnerProductGeometry.cos_angle, real_inner_comm u v, mul_comm x a]
      have hdist_12 : dist (T'.points 1) (T'.points 2) = a := by
        rw [hT'1, hT'2, dist_eq_norm, add_sub_cancel_left]
      rw [hdist_12, hcos]
      have hk_pos : 0 < k := lt_trans (sq_pos_of_pos hu) hcase
      have h_eq : a / (2 * (k / (a * x))) = a ^ 2 * x / (2 * k) := by
        field_simp [hu.ne', hx_pos.ne', hk_pos.ne']
      rw [h_eq]
      refine le_trans ?_ hx_le_R
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hx_pos, hcase]

private lemma hullHausdorffDist_parallelogram_ordered (p u v : E) (huv_norm : ‖u‖ ≤ ‖v‖)
    (huv_nonneg : 0 ≤ ⟪u, v⟫) :
    hullHausdorffDist (parallelogramVertices p u v) ≤ Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    subst hu0
    have hset : parallelogramVertices p 0 v = ({p, p + v} : Set E) := by
      ext y; simp [mem_parallelogramVertices]
    rw [hset, hullHausdorffDist_pair, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_zero]
    simp [Real.sqrt_sq (norm_nonneg v)]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hcs : ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    rcases lt_or_eq_of_le hcs with hlt | heq
    · exact hausdorff_distance_parallelogram p u v hu_pos huv_norm huv_nonneg hlt
    · have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hu_pos huv_norm
      have hang : InnerProductGeometry.angle u v = 0 :=
        (InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero (norm_ne_zero_iff.mp hu)
          (norm_ne_zero_iff.mp hv_pos.ne')).mp heq
      obtain ⟨_, r, hr_pos, rfl⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hang
      have hr1 : 1 ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le] at huv_norm
        nlinarith [hu_pos]
      set R := Real.sqrt (‖u‖ ^ 2 + ‖r • u‖ ^ 2) / 2
      have hR_nn : 0 ≤ R := by positivity
      have hu_le_R : ‖u‖ / 2 ≤ R :=
        div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖r • u‖]))
          (by norm_num)
      have hgap_le_R : (r - 1) * ‖u‖ / 2 ≤ R := by
        have h1 : (r - 1) * ‖u‖ ≤ ‖r • u‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [hu_pos]
        refine le_trans (div_le_div_of_nonneg_right h1 (by norm_num)) ?_
        exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖u‖]))
          (by norm_num)
      have hbdd := isBounded_parallelogramVertices p u (r • u)
      refine hullHausdorffDist_le_of_nonneg hbdd hR_nn fun x hx ↦ ?_
      rw [convexHull_parallelogramVertices_eq] at hx
      rcases hx with ⟨s, hs, t, ht, rfl⟩
      set t0 := s + t * r
      have hx_eq : p + s • u + t • (r • u) = p + t0 • u := by
        simp only [t0, add_smul, smul_smul]; abel
      rw [hx_eq]
      have ht0_nn : 0 ≤ t0 := add_nonneg hs.1 (mul_nonneg ht.1 hr_pos.le)
      have ht0_top : t0 ≤ 1 + r := by nlinarith [hs.2, ht.2, hr_pos]
      have hseg_bound : ∀ {a b : E} {θ : ℝ}, a ∈ parallelogramVertices p u (r • u) →
          b ∈ parallelogramVertices p u (r • u) → 0 ≤ θ → θ ≤ 1 → dist a b / 2 ≤ R →
          Metric.infDist (AffineMap.lineMap a b θ) (parallelogramVertices p u (r • u)) ≤ R := by
        intro a b θ ha hb hθ0 hθ1 hR
        rcases le_total θ (1 / 2 : ℝ) with hθ | hθ
        · refine (Metric.infDist_le_dist_of_mem ha).trans ?_
          rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg hθ0, ← dist_eq_norm, dist_comm b a]
          exact le_trans (mul_le_mul_of_nonneg_right hθ dist_nonneg) (by linarith)
        · refine (Metric.infDist_le_dist_of_mem hb).trans ?_
          rw [← AffineMap.lineMap_apply_one_sub b a θ, dist_eq_norm,
            AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr hθ1), ← dist_eq_norm]
          have h1m : 1 - θ ≤ 1 / 2 := by linarith
          exact le_trans (mul_le_mul_of_nonneg_right h1m dist_nonneg) (by linarith)
      rcases le_or_gt t0 1 with h1 | h1
      · have hline : p + t0 • u = AffineMap.lineMap p (p + u) t0 := by
          rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]; abel
        rw [hline]
        exact hseg_bound (by simp) (by simp) ht0_nn h1 (by simpa [dist_eq_norm] using hu_le_R)
      · rcases le_or_gt t0 r with h2 | h2
        · have hr1_pos : 0 < r - 1 := by linarith
          set θ := (t0 - 1) / (r - 1)
          have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hr1_pos.le
          have hθ1 : θ ≤ 1 := (div_le_one hr1_pos).mpr (by linarith)
          have hru : r • u - u = (r - 1) • u := by rw [sub_smul, one_smul]
          have hline : p + t0 • u = AffineMap.lineMap (p + u) (p + r • u) θ := by
            rw [AffineMap.lineMap_apply_module', add_sub_add_left_eq_sub, hru, smul_smul,
              div_mul_cancel₀ _ hr1_pos.ne', sub_smul, one_smul]
            abel
          rw [hline]
          refine hseg_bound (by simp) (by simp) hθ0 hθ1 ?_
          rw [dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_rev, hru, norm_smul,
            Real.norm_of_nonneg hr1_pos.le]
          exact hgap_le_R
        · have hline : p + t0 • u = AffineMap.lineMap (p + r • u) (p + u + r • u) (t0 - r) := by
            rw [AffineMap.lineMap_apply_module']
            have hsub : p + u + r • u - (p + r • u) = u := by abel
            rw [hsub, sub_smul]; abel
          rw [hline]
          refine hseg_bound (by simp) (by simp) (by linarith) (by linarith) ?_
          have hdist : dist (p + r • u) (p + u + r • u) = ‖u‖ := by
            rw [dist_eq_norm, show p + r • u - (p + u + r • u) = -u by abel, norm_neg]
          rw [hdist]
          exact hu_le_R

/-- General degenerate-safe parallelogram bound: for arbitrary `p, u, v : E` in a real inner
product space,
`hullHausdorffDist (parallelogramVertices p u v) ≤ Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2`. -/
theorem hullHausdorffDist_parallelogram_le (p u v : E) :
    hullHausdorffDist (parallelogramVertices p u v) ≤ Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  wlog huv_nonneg : 0 ≤ ⟪u, v⟫
  · have hneg : 0 ≤ ⟪-u, v⟫ := by
      rw [inner_neg_left]; exact le_of_lt (neg_pos.mpr (lt_of_not_ge huv_nonneg))
    rw [← parallelogramVertices_flip_left p u v]
    simpa [norm_neg] using this (p + u) (-u) v hneg
  · rcases le_total ‖u‖ ‖v‖ with hnorm | hnorm
    · exact hullHausdorffDist_parallelogram_ordered p u v hnorm huv_nonneg
    · rw [← parallelogramVertices_swap p u v]
      have hcomm : 0 ≤ ⟪v, u⟫ := by rwa [real_inner_comm]
      simpa [add_comm (‖u‖ ^ 2)] using
        hullHausdorffDist_parallelogram_ordered p v u hnorm hcomm

end Parallelograms

/-! ### Perpendicular Segment Sumset and Triangle Non-Convexity Examples -/

section Examples

/-- For `0 ≤ dA` and `0 ≤ dB`, the perpendicular two-point sets `A = {(0, 0), (2 dA, 0)}` and
`B = {(0, 0), (0, 2 dB)}` in `EuclideanSpace ℝ (Fin 2)` satisfy `d(A) = dA`, `d(B) = dB`, and
`d(A + B) = Real.sqrt (dA ^ 2 + dB ^ 2)`. -/
theorem example_2_1 {dA dB : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[2 * dA, 0]}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[0, 2 * dB]}
    hullHausdorffDist A = dA ∧ hullHausdorffDist B = dB ∧
      hullHausdorffDist (A + B) = Real.sqrt (dA ^ 2 + dB ^ 2) := by
  intro A B
  have hA_eq : hullHausdorffDist A = dA := by
    rw [show A = {!₂[0, 0], !₂[2 * dA, 0]} from rfl, hullHausdorffDist_pair]
    have hd : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2 * dA, 0] = 2 * dA := by
      refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, abs_of_nonneg hdA]
    rw [hd]; ring
  have hB_eq : hullHausdorffDist B = dB := by
    rw [show B = {!₂[0, 0], !₂[0, 2 * dB]} from rfl, hullHausdorffDist_pair]
    have hd : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 2 * dB] = 2 * dB := by
      refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, abs_of_nonneg hdB]
    rw [hd]; ring
  have hAB_set : A + B = parallelogramVertices (!₂[0, 0] : EuclideanSpace ℝ (Fin 2))
      !₂[2 * dA, 0] !₂[0, 2 * dB] := by
    ext x
    simp only [A, B, Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_parallelogramVertices]
    constructor
    · rintro ⟨a, ha | ha, b, hb | hb, rfl⟩ <;> rw [ha, hb]
      · left; ext i; fin_cases i <;> simp
      · right; right; left; ext i; fin_cases i <;> simp
      · right; left; ext i; fin_cases i <;> simp
      · right; right; right; ext i; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨!₂[0, 0], Or.inl rfl, !₂[0, 0], Or.inl rfl, by ext i; fin_cases i <;> simp⟩
      · exact ⟨!₂[2 * dA, 0], Or.inr rfl, !₂[0, 0], Or.inl rfl, by ext i; fin_cases i <;> simp⟩
      · exact ⟨!₂[0, 0], Or.inl rfl, !₂[0, 2 * dB], Or.inr rfl, by ext i; fin_cases i <;> simp⟩
      · exact ⟨!₂[2 * dA, 0], Or.inr rfl, !₂[0, 2 * dB], Or.inr rfl,
          by ext i; fin_cases i <;> simp⟩
  have huv : ⟪(!₂[2 * dA, 0] : EuclideanSpace ℝ (Fin 2)), !₂[0, 2 * dB]⟫ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hAB_eq : hullHausdorffDist (A + B) = Real.sqrt (dA ^ 2 + dB ^ 2) := by
    rw [hAB_set, hullHausdorffDist_rectangle _ _ _ huv]
    have hu_sq : ‖(!₂[2 * dA, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 * dA ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; ring
    have hv_sq : ‖(!₂[0, 2 * dB] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 * dB ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; ring
    rw [hu_sq, hv_sq, show 4 * dA ^ 2 + 4 * dB ^ 2 = 2 ^ 2 * (dA ^ 2 + dB ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  exact ⟨hA_eq, hB_eq, hAB_eq⟩

/-- For `A = {(-2, 0), (2, 0), (0, 1)}` in `EuclideanSpace ℝ (Fin 2)`,
`hullHausdorffDist A = 5 / 4`, `2 ≤ effectiveStdDev A`, `hullHausdorffDist A < effectiveStdDev A`,
and `hullHausdorffDist A < minEnclosingRadius A`. -/
theorem example_2_2 :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[-2, 0], !₂[2, 0], !₂[0, 1]}
    hullHausdorffDist A = 5 / 4 ∧ 2 ≤ effectiveStdDev A ∧
      hullHausdorffDist A < effectiveStdDev A ∧ hullHausdorffDist A < minEnclosingRadius A := by
  intro A
  set v₁ : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  set v₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  set v₃ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  have hdet : ⟪v₂ - v₁, v₃ - v₁⟫ ^ 2 < ‖v₂ - v₁‖ ^ 2 * ‖v₃ - v₁‖ ^ 2 := by
    have hin : ⟪v₂ - v₁, v₃ - v₁⟫ = 8 := by
      simp [v₁, v₂, v₃, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    have hn1 : ‖v₂ - v₁‖ ^ 2 = 5 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v₁, v₂]; norm_num
    have hn2 : ‖v₃ - v₁‖ ^ 2 = 16 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v₁, v₃]; norm_num
    rw [hin, hn1, hn2]; norm_num
  have hind : AffineIndependent ℝ ![v₁, v₂, v₃] := by
    have heq : ![v₁, v₂, v₃] = ![v₁, v₁ + (v₂ - v₁), v₁ + (v₃ - v₁)] := by
      ext i j; fin_cases i <;> simp
    rw [heq]
    exact affineIndependent_of_inner_sq_lt hdet
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![v₁, v₂, v₃], hind⟩
  have hrange : Set.range T.points = A := by
    rw [show T.points = ![v₁, v₂, v₃] from rfl, range_three_vec]
    ext y; simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff, v₁, v₂, v₃]; tauto
  have h_d01 : dist (T.points 0) (T.points 1) ^ 2 = 5 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [T, v₁, v₂, Real.dist_eq]; norm_num
  have h_d12 : dist (T.points 1) (T.points 2) ^ 2 = 5 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [T, v₂, v₃, Real.dist_eq]; norm_num
  have h_d02 : dist (T.points 0) (T.points 2) ^ 2 = 16 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [T, v₁, v₃, Real.dist_eq]; norm_num
  have h_ab : dist (T.points 0) (T.points 1) ≤ dist (T.points 1) (T.points 2) :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have h_bc : dist (T.points 1) (T.points 2) < dist (T.points 0) (T.points 2) :=
    (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have h_obt : π / 2 < ∠ (T.points 0) (T.points 1) (T.points 2) := by
    refine pi_div_two_lt_angle_of_inner_neg _ _ _ ?_
    simp [T, v₁, v₂, v₃, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hdistA : hullHausdorffDist A = 5 / 4 := by
    rw [← hrange, hausdorff_distance_obtuse_triangle T h_ab h_bc h_obt]
    have hb : dist (T.points 1) (T.points 2) = Real.sqrt 5 :=
      ((Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg).mpr h_d12.symm).symm
    have hc : dist (T.points 0) (T.points 2) = 4 := by
      refine (sq_eq_sq₀ dist_nonneg (by norm_num)).mp ?_; linarith
    have hcos : Real.cos (∠ (T.points 0) (T.points 2) (T.points 1)) = 2 / Real.sqrt 5 := by
      rw [angle_eq_inner_angle, InnerProductGeometry.cos_angle]
      have hin : ⟪T.points 0 - T.points 2, T.points 1 - T.points 2⟫ = 8 := by
        simp [T, v₁, v₂, v₃, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
      rw [← dist_eq_norm (T.points 0) (T.points 2), ← dist_eq_norm (T.points 1) (T.points 2),
        hin, hb, hc]
      have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp; ring
    rw [hb, hcos]
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; linarith
  have hbdd : Bornology.IsBounded A := (((Set.finite_singleton _).insert _).insert _).isBounded
  have h0_mem : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ A := by
    have hsub : ({v₁, v₃} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A := by
      intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> simp [A, v₁, v₃]
    have hseg : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ ({v₁, v₃} : Set _) := by
      rw [convexHull_pair]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [v₁, v₃]
    exact convexHull_mono hsub hseg
  have hvar_ge : 4 ≤ effectivePointVariance A (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [effectivePointVariance_def]
    have hne_pts : v₁ ≠ v₃ := by
      intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [v₁, v₃] at h0; norm_num at h0
    have hne_set : {v : ℝ | ∃ (s : Finset (EuclideanSpace ℝ (Fin 2)))
        (w : EuclideanSpace ℝ (Fin 2) → ℝ),
        (s : Set _) ⊆ A ∧ (∀ a ∈ s, 0 < w a) ∧ (∑ a ∈ s, w a = 1) ∧
          (∑ a ∈ s, w a • a = !₂[0, 0]) ∧
          v = ∑ a ∈ s, w a * dist a !₂[0, 0] ^ 2}.Nonempty := by
      refine ⟨4, {v₁, v₃}, fun _ ↦ 1 / 2, ?_, fun _ _ ↦ by norm_num,
        by simp [Finset.sum_pair hne_pts]; norm_num, ?_, ?_⟩
      · intro y hy; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> simp [A, v₁, v₃]
      · rw [Finset.sum_pair hne_pts]
        ext i; fin_cases i <;> simp [v₁, v₃]
      · rw [Finset.sum_pair hne_pts]
        have d1 : dist v₁ !₂[0, 0] ^ 2 = 4 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [v₁]; norm_num
        have d3 : dist v₃ !₂[0, 0] ^ 2 = 4 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [v₃]; norm_num
        rw [d1, d3]; norm_num
    refine le_csInf hne_set ?_
    rintro _ ⟨s, w, hs, hw, hsum, hxw, rfl⟩
    have hv2_not : v₂ ∉ s := by
      intro hv2s
      have hcoord : (∑ a ∈ s, w a • a) 1 = (0 : ℝ) := by rw [hxw]; simp
      have hcoord2 : ∀ t : Finset (EuclideanSpace ℝ (Fin 2)),
          (∑ a ∈ t, w a • a) 1 = ∑ a ∈ t, w a * a 1 := by
        intro t
        induction t using Finset.induction with
        | empty => simp
        | @insert a t hat ih => simp [Finset.sum_insert hat, ih]
      rw [hcoord2 s] at hcoord
      have hnn : ∀ a ∈ s, 0 ≤ w a * a 1 := by
        intro a ha
        have hw_nn : 0 ≤ w a := (hw a ha).le
        have haA := hs ha
        simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at haA
        rcases haA with ha_eq | ha_eq | ha_eq <;> rw [ha_eq] at hw_nn ⊢
        · simp
        · simp
        · simpa using hw_nn
      have hle : w v₂ * v₂ 1 ≤ ∑ a ∈ s, w a * a 1 := Finset.single_le_sum hnn hv2s
      have hpos : 0 < w v₂ * v₂ 1 := by
        have hv2_1 : v₂ 1 = 1 := by simp [v₂]
        rw [hv2_1, mul_one]; exact hw v₂ hv2s
      linarith
    have hdist4 : ∀ a ∈ s, dist a (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 = 4 := by
      intro a ha
      have haA := hs ha
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at haA
      rcases haA with ha_eq | ha_eq | ha_eq
      · rw [ha_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp; norm_num
      · rw [ha_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp; norm_num
      · rw [show v₂ = !₂[0, 1] from rfl] at hv2_not
        rw [ha_eq] at ha
        exact absurd ha hv2_not
    have hsum4 : ∑ a ∈ s, w a * dist a (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ^ 2 = 4 := by
      calc ∑ a ∈ s, w a * dist a !₂[0, 0] ^ 2
          = ∑ a ∈ s, w a * 4 := Finset.sum_congr rfl fun a ha ↦ by rw [hdist4 a ha]
        _ = (∑ a ∈ s, w a) * 4 := (Finset.sum_mul _ _ _).symm
        _ = 4 := by rw [hsum, one_mul]
    exact hsum4.ge
  have hv_ge : 2 ≤ effectiveStdDev A := by
    rw [effectiveStdDev_def]
    have hvar_ge' : (4 : ℝ) ≤ effectiveVariance A :=
      hvar_ge.trans (effectivePointVariance_le_effectiveVariance hbdd h0_mem)
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [hsq4] using Real.sqrt_le_sqrt hvar_ge'
  have hlt_v : hullHausdorffDist A < effectiveStdDev A := by linarith
  have hlt_rad : hullHausdorffDist A < minEnclosingRadius A :=
    hlt_v.trans_le (effectiveStdDev_le_minEnclosingRadius hbdd)
  exact ⟨hdistA, hv_ge, hlt_v, hlt_rad⟩

end Examples

end Papers.arxiv_2407_07033
