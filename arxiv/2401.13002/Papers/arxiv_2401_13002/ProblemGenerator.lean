module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, "Theorem Discovery Amongst
   Cyclic Polygons", arXiv:2401.13002, https://arxiv.org/abs/2401.13002, DOI:
   https://doi.org/10.4204/EPTCS.398.18. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import PaperLib.Geometry.Euclidean.Concircular.Basic
public import Papers.arxiv_2401_13002.CyclicPolygon

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automated Problem Generator, Angle Propagation Rules, Point Merging, and Pentagon Theorem

This module formalizes Section 5 (`main.tex:359-468`) of Philip Todd, *Theorem Discovery Amongst
Cyclic Polygons* (`arXiv:2401.13002`), including:

* The 7 Euclidean angle generation rules (`main.tex:376-384`), reusing
  `PaperLib.Geometry.Euclidean.Concircular.Basic` for cyclic-quadrilateral opposite-angle and
  same-side inscribed-angle rules.
* The affine linear-combination angle propagation algebra and soundness of the breadth-first
  proof generator (`main.tex:391-418`).
* Figure 5 (`\label{pointmerge}`, `main.tex:363-373`): alternating angles of a convex cyclic
  hexagon (a), vertex-merging into a cyclic pentagon (b), and edge-merging into a radius-angle
  relation (c).
* Figure 6 (`\label{problemgenerated}`, `main.tex:388, 396-416`): $\angle BDE = \angle ACE +
  \angle AFB$ in a convex cyclic hexagon.
* Theorem 5.1 (`main.tex:428-459`, Figure 7 `\label{problemgenerated2}`):
  $\angle BGE + \angle AHE = \angle DFE + \frac{\pi}{2}$ in a cyclic pentagon with center $O$
  (note: angles in `main.tex:428-459` are written in degrees, where $90^\circ = \pi / 2$ radians),
  together with a concrete rational-coordinate joint-hypothesis witness.

## Main definitions

* `Papers.arxiv_2401_13002.AngleExpr`: linear combination of $k$ named angles and $\pi$ with
  rational coefficients (`main.tex:391-394`).

## Main results

* `Papers.arxiv_2401_13002.rule1_angle_add_of_ray_between`, `rule2_triangle_angle_sum`,
  `rule3_linear_pair_angle_sum`, `rule4_inscribed_angle_same_side`,
  `rule5_cyclicQuad_opposite_angles`, `rule6_central_angle_same_side`,
  `rule6_central_angle_opp_side`, `rule7_isosceles_radius_angle`: the 7 angle generation rules.
* `Papers.arxiv_2401_13002.figure5a_convex_cyclic_hexagon`,
  `figure5b_convex_cyclic_pentagon`, `figure5c_convex_cyclic_pentagon_center`: Figure 5(a)-(c).
* `Papers.arxiv_2401_13002.figure6_cyclic_hexagon_angle`: Figure 6.
* `Papers.arxiv_2401_13002.theorem_pentagon_intersections` and `pentagon_theorem_witness`:
  Theorem 5.1 (`main.tex:428-459`) and a concrete non-regular Pythagorean-triple witness.
-/

public section

open scoped BigOperators Real InnerProductSpace EuclideanGeometry
open EuclideanGeometry

namespace Papers.arxiv_2401_13002

/-! ### Planar half-plane characterizations via `planarCross` -/

private lemma mem_line_iff_exists_smul {A B p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ line[ℝ, A, B] ↔ ∃ t : ℝ, p - A = t • (B - A) := by
  have hmemA : A ∈ line[ℝ, A, B] := subset_affineSpan ℝ _ (by simp)
  rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hmemA, direction_affineSpan,
    vectorSpan_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub] at hr
    rw [← neg_sub A p, ← hr, ← smul_neg, neg_sub]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub, ← neg_sub p A, ht, ← smul_neg, neg_sub]

private lemma mem_line_iff_planarCross_eq_zero {A B p : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    p ∈ line[ℝ, A, B] ↔ planarCross (B - A) (p - A) = 0 := by
  rw [mem_line_iff_exists_smul]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht, planarCross_smul_right, planarCross_self, mul_zero]
  · intro h0
    have hne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
    have hcoord : (B - A) 0 ≠ 0 ∨ (B - A) 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext k; fin_cases k
      · exact h.1
      · exact h.2
    rw [planarCross_def] at h0
    rcases hcoord with h0ne | h1ne
    · refine ⟨(p - A) 0 / (B - A) 0, ?_⟩
      ext k; fin_cases k
      · change (p - A) 0 = (((p - A) 0 / (B - A) 0) • (B - A)) 0
        rw [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0ne]
      · change (p - A) 1 = (((p - A) 0 / (B - A) 0) • (B - A)) 1
        rw [PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ h0ne
        have hmul : (B - A) 0 * ((p - A) 0 / (B - A) 0 * (B - A) 1) = (p - A) 0 * (B - A) 1 := by
          field_simp [h0ne]
        linarith
    · refine ⟨(p - A) 1 / (B - A) 1, ?_⟩
      ext k; fin_cases k
      · change (p - A) 0 = (((p - A) 1 / (B - A) 1) • (B - A)) 0
        rw [PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ h1ne
        have hmul : (B - A) 1 * ((p - A) 1 / (B - A) 1 * (B - A) 0) = (p - A) 1 * (B - A) 0 := by
          field_simp [h1ne]
        linarith
      · change (p - A) 1 = (((p - A) 1 / (B - A) 1) • (B - A)) 1
        rw [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1ne]

/-- In `ℝ²`, `x` and `y` lie strictly on opposite sides of `line[ℝ, A, B]` (`A ≠ B`) if and only
if `planarCross (B - A) (x - A)` and `planarCross (B - A) (y - A)` have opposite signs. -/
theorem line_sOppSide_iff_planarCross_mul_neg {A B x y : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    line[ℝ, A, B].SOppSide x y ↔
      planarCross (B - A) (x - A) * planarCross (B - A) (y - A) < 0 := by
  set lx := planarCross (B - A) (x - A)
  set ly := planarCross (B - A) (y - A)
  constructor
  · intro hopp
    have hx_ne : lx ≠ 0 := fun h => hopp.left_notMem ((mem_line_iff_planarCross_eq_zero hAB).mpr h)
    have hy_ne : ly ≠ 0 := fun h => hopp.right_notMem ((mem_line_iff_planarCross_eq_zero hAB).mpr h)
    rcases hopp.1 with ⟨p, hp, q, hq, hray⟩
    have hlp : planarCross (B - A) (p - A) = 0 := (mem_line_iff_planarCross_eq_zero hAB).mp hp
    have hlq : planarCross (B - A) (q - A) = 0 := (mem_line_iff_planarCross_eq_zero hAB).mp hq
    have hxp_cr : planarCross (B - A) (x -ᵥ p) = lx := by
      have : x -ᵥ p = (x - A) - (p - A) := by rw [vsub_eq_sub]; abel
      rw [this, planarCross_sub_right, hlp, sub_zero]
    have hqy_cr : planarCross (B - A) (q -ᵥ y) = -ly := by
      have : q -ᵥ y = (q - A) - (y - A) := by rw [vsub_eq_sub]; abel
      rw [this, planarCross_sub_right, hlq, zero_sub]
    have hxp_ne : x -ᵥ p ≠ 0 := fun h0 => by
      rw [h0, planarCross_zero_right] at hxp_cr; exact hx_ne hxp_cr.symm
    have hqy_ne : q -ᵥ y ≠ 0 := fun h0 => by
      rw [h0, planarCross_zero_right] at hqy_cr; exact hy_ne (neg_eq_zero.mp hqy_cr.symm)
    rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hsmul⟩
    · exact absurd h0 hxp_ne
    · exact absurd h0 hqy_ne
    · have hcr := congrArg (planarCross (B - A)) hsmul
      rw [planarCross_smul_right, planarCross_smul_right, hxp_cr, hqy_cr] at hcr
      have hmul : r₂ * (lx * ly) = -(r₁ * lx ^ 2) := by
        calc r₂ * (lx * ly) = -(lx * (r₂ * (-ly))) := by ring
          _ = -(lx * (r₁ * lx)) := by rw [← hcr]
          _ = -(r₁ * lx ^ 2) := by ring
      have hpos : 0 < r₁ * lx ^ 2 := mul_pos hr₁ (sq_pos_of_ne_zero hx_ne)
      nlinarith
  · intro hneg
    have hx_ne : lx ≠ 0 := fun h => by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
    have hy_ne : ly ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
    have hdiff_ne : lx - ly ≠ 0 := by
      intro h0
      have heq : lx = ly := sub_eq_zero.mp h0
      rw [heq] at hneg
      nlinarith [sq_nonneg ly]
    set t := lx / (lx - ly)
    have ht0 : 0 < t := by
      have hpos : 0 < lx * (lx - ly) := by nlinarith [sq_pos_of_ne_zero hx_ne]
      have : t = lx * (lx - ly) / (lx - ly) ^ 2 := by
        simp only [t]; field_simp [hdiff_ne]
      rw [this]
      exact div_pos hpos (sq_pos_of_ne_zero hdiff_ne)
    have ht1 : t < 1 := by
      have hsub : 1 - t = (-ly) / (lx - ly) := by simp only [t]; field_simp [hdiff_ne]; ring
      have hpos : 0 < (-ly) * (lx - ly) := by nlinarith [sq_pos_of_ne_zero hy_ne]
      have h1t_pos : 0 < 1 - t := by
        rw [hsub]
        have : (-ly) / (lx - ly) = (-ly) * (lx - ly) / (lx - ly) ^ 2 := by field_simp [hdiff_ne]
        rw [this]
        exact div_pos hpos (sq_pos_of_ne_zero hdiff_ne)
      linarith
    set p := AffineMap.lineMap x y t
    have hp_mem : p ∈ line[ℝ, A, B] := by
      rw [mem_line_iff_planarCross_eq_zero hAB]
      have hline : p - A = (1 - t) • (x - A) + t • (y - A) := by
        simp only [p, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext k; fin_cases k <;> simp <;> ring
      rw [hline, planarCross_add_right, planarCross_smul_right, planarCross_smul_right]
      simp only [t]
      field_simp [hdiff_ne]
      ring
    have hray : SameRay ℝ (x -ᵥ p) (p -ᵥ y) := by
      refine Or.inr (Or.inr ⟨1 - t, t, by linarith, ht0, ?_⟩)
      simp only [p, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext k; fin_cases k <;> simp <;> ring
    refine ⟨⟨p, hp_mem, p, hp_mem, hray⟩, ?_, ?_⟩
    · intro hx; exact hx_ne ((mem_line_iff_planarCross_eq_zero hAB).mp hx)
    · intro hy; exact hy_ne ((mem_line_iff_planarCross_eq_zero hAB).mp hy)

/-- In `ℝ²`, `x` and `y` lie strictly on the same side of `line[ℝ, A, B]` (`A ≠ B`) if and only
if `planarCross (B - A) (x - A)` and `planarCross (B - A) (y - A)` have the same nonzero sign. -/
theorem line_sSameSide_iff_planarCross_mul_pos {A B x y : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B) :
    line[ℝ, A, B].SSameSide x y ↔
      0 < planarCross (B - A) (x - A) * planarCross (B - A) (y - A) := by
  set lx := planarCross (B - A) (x - A)
  set ly := planarCross (B - A) (y - A)
  have hneg_line : ∀ z : EuclideanSpace ℝ (Fin 2),
      planarCross (B - A) ((A + A - z) - A) = -planarCross (B - A) (z - A) := fun z => by
    have : A + A - z - A = -(z - A) := by abel
    rw [this, show -(z - A) = (-1 : ℝ) • (z - A) by simp, planarCross_smul_right]
    ring
  have hopp_refl : ∀ z : EuclideanSpace ℝ (Fin 2),
      planarCross (B - A) (z - A) ≠ 0 → line[ℝ, A, B].SOppSide z (A + A - z) := by
    intro z hz
    rw [line_sOppSide_iff_planarCross_mul_neg hAB, hneg_line]
    nlinarith [sq_pos_of_ne_zero hz]
  constructor
  · intro hsame
    have hx_ne : lx ≠ 0 :=
      fun h => hsame.left_notMem ((mem_line_iff_planarCross_eq_zero hAB).mpr h)
    have hy_ne : ly ≠ 0 :=
      fun h => hsame.right_notMem ((mem_line_iff_planarCross_eq_zero hAB).mpr h)
    have hopp : line[ℝ, A, B].SOppSide (A + A - x) y :=
      (hopp_refl x hx_ne).symm.trans_sSameSide hsame
    rw [line_sOppSide_iff_planarCross_mul_neg hAB, hneg_line] at hopp
    linarith
  · intro hpos
    have hx_ne : lx ≠ 0 := fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have h1 : line[ℝ, A, B].SOppSide x (A + A - x) := hopp_refl x hx_ne
    have h2 : line[ℝ, A, B].SOppSide (A + A - x) y := by
      rw [line_sOppSide_iff_planarCross_mul_neg hAB, hneg_line]
      linarith
    exact h1.trans h2

/-! ### The 7 Angle Generation Rules (`main.tex:376-384`) -/

/-- **Rule 1** (`main.tex:377`): If ray `AD` lies strictly between rays `AB` and `AC`
(`D -ᵥ A = s • (B -ᵥ A) + t • (C -ᵥ A)` with `0 < s, 0 < t` and `D ≠ A`), then
$\angle BAC = \angle DAB + \angle DAC$. -/
theorem rule1_angle_add_of_ray_between {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C D : P} {s t : ℝ}
    (hBA : B ≠ A) (hCA : C ≠ A) (hDA : D ≠ A)
    (hs : 0 < s) (ht : 0 < t)
    (hcomb : D -ᵥ A = s • (B -ᵥ A) + t • (C -ᵥ A)) :
    ∠ B A C = ∠ D A B + ∠ D A C := by
  have hnb : 0 < ‖B -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hBA)
  have hnc : 0 < ‖C -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hCA)
  have hnd : 0 < ‖D -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hDA)
  set u : V := ‖B -ᵥ A‖⁻¹ • (B -ᵥ A)
  set v : V := ‖C -ᵥ A‖⁻¹ • (C -ᵥ A)
  set a : ℝ := s * ‖B -ᵥ A‖
  set b : ℝ := t * ‖C -ᵥ A‖
  have ha : 0 < a := mul_pos hs hnb
  have hb : 0 < b := mul_pos ht hnc
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnb), inv_mul_cancel₀ hnb.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnc), inv_mul_cancel₀ hnc.ne']
  have hD_eq : D -ᵥ A = a • u + b • v := by
    rw [hcomb]
    simp only [a, b, u, v, smul_smul, mul_assoc, mul_inv_cancel₀ hnb.ne', mul_inv_cancel₀ hnc.ne',
      mul_one]
  set w : V := a • u + b • v
  have hwn : 0 < ‖w‖ := by rwa [← hD_eq]
  have hang_BC : ∠ B A C = InnerProductGeometry.angle u v := by
    rw [EuclideanGeometry.angle,
      show B -ᵥ A = ‖B -ᵥ A‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnb.ne'],
      show C -ᵥ A = ‖C -ᵥ A‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hnc.ne'],
      InnerProductGeometry.angle_smul_left_of_pos _ _ hnb,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hnc]
  have hang_DB : ∠ D A B = InnerProductGeometry.angle w u := by
    rw [EuclideanGeometry.angle, hD_eq,
      show B -ᵥ A = ‖B -ᵥ A‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnb.ne'],
      InnerProductGeometry.angle_smul_right_of_pos _ _ hnb]
  have hang_DC : ∠ D A C = InnerProductGeometry.angle w v := by
    rw [EuclideanGeometry.angle, hD_eq,
      show C -ᵥ A = ‖C -ᵥ A‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hnc.ne'],
      InnerProductGeometry.angle_smul_right_of_pos _ _ hnc]
  rw [hang_BC, hang_DB, hang_DC]
  set θ := InnerProductGeometry.angle u v
  set θ₁ := InnerProductGeometry.angle w u
  set θ₂ := InnerProductGeometry.angle w v
  have hθ_lo : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  have hθ_hi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hθ₁_lo : 0 ≤ θ₁ := InnerProductGeometry.angle_nonneg w u
  have hθ₁_hi : θ₁ ≤ Real.pi := InnerProductGeometry.angle_le_pi w u
  have hθ₂_lo : 0 ≤ θ₂ := InnerProductGeometry.angle_nonneg w v
  have hθ₂_hi : θ₂ ≤ Real.pi := InnerProductGeometry.angle_le_pi w v
  have huv : inner ℝ u v = Real.cos θ := by
    have := InnerProductGeometry.cos_angle u v
    rw [hu, hv, mul_one, div_one] at this
    exact this.symm
  have hwu : inner ℝ w u = a + b * Real.cos θ := by
    simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, real_inner_comm u v, huv]
  have hwv : inner ℝ w v = a * Real.cos θ + b := by
    simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
      mul_one, huv]
  have hwsq : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v, huv]
    ring
  have hcos1 : Real.cos θ₁ = (a + b * Real.cos θ) / ‖w‖ := by
    rw [InnerProductGeometry.cos_angle, hwu, hu, mul_one]
  have hcos2 : Real.cos θ₂ = (a * Real.cos θ + b) / ‖w‖ := by
    rw [InnerProductGeometry.cos_angle, hwv, hv, mul_one]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_lo hθ_hi
  have hsin1_nn : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₁_lo hθ₁_hi
  have hsin2_nn : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₂_lo hθ₂_hi
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsin1 : Real.sin θ₁ = b * Real.sin θ / ‖w‖ := by
    have hsq : Real.sin θ₁ ^ 2 = (b * Real.sin θ / ‖w‖) ^ 2 := by
      have h1 : Real.sin θ₁ ^ 2 = 1 - Real.cos θ₁ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ₁]
      rw [h1, hcos1]
      have hne : ‖w‖ ≠ 0 := hwn.ne'
      field_simp [hne]
      rw [hwsq, hsin_sq]; ring
    exact (sq_eq_sq₀ hsin1_nn (div_nonneg (mul_nonneg hb.le hsin_nn) hwn.le)).mp hsq
  have hsin2 : Real.sin θ₂ = a * Real.sin θ / ‖w‖ := by
    have hsq : Real.sin θ₂ ^ 2 = (a * Real.sin θ / ‖w‖) ^ 2 := by
      have h1 : Real.sin θ₂ ^ 2 = 1 - Real.cos θ₂ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ₂]
      rw [h1, hcos2]
      have hne : ‖w‖ ≠ 0 := hwn.ne'
      field_simp [hne]
      rw [hwsq, hsin_sq]; ring
    exact (sq_eq_sq₀ hsin2_nn (div_nonneg (mul_nonneg ha.le hsin_nn) hwn.le)).mp hsq
  have hcos_sum : Real.cos (θ₁ + θ₂) = Real.cos θ := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    rw [hwsq, hsin_sq]; ring
  have hsin_sum : Real.sin (θ₁ + θ₂) = Real.sin θ := by
    rw [Real.sin_add, hsin1, hcos2, hcos1, hsin2]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    rw [hwsq]; ring
  have hsum_le_pi : θ₁ + θ₂ ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    by_cases hlt2 : θ₁ + θ₂ < 2 * Real.pi
    · have hneg : Real.sin (θ₁ + θ₂) < 0 := by
        have h := Real.sin_pos_of_pos_of_lt_pi (x := θ₁ + θ₂ - Real.pi)
          (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at h
        linarith
      linarith [hsin_sum, hsin_nn]
    · have heq2 : θ₁ + θ₂ = 2 * Real.pi := by linarith
      have h1 : θ₁ = Real.pi := by linarith
      have h2 : θ₂ = Real.pi := by linarith
      rw [h1, Real.cos_pi] at hcos1
      rw [h2, Real.cos_pi] at hcos2
      have h1' : a + b * Real.cos θ = -‖w‖ := by
        have := congrArg (· * ‖w‖) hcos1
        rw [div_mul_cancel₀ _ hwn.ne'] at this; linarith
      have h2' : a * Real.cos θ + b = -‖w‖ := by
        have := congrArg (· * ‖w‖) hcos2
        rw [div_mul_cancel₀ _ hwn.ne'] at this; linarith
      have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
      have hadd : (a + b) * (1 + Real.cos θ) = -2 * ‖w‖ := by linarith
      nlinarith [ha, hb, hwn]
  have hinj := Real.injOn_cos ⟨hθ_lo, hθ_hi⟩ ⟨by linarith, hsum_le_pi⟩ hcos_sum.symm
  exact hinj

/-- **Rule 2** (`main.tex:378`): The interior angles of a triangle add to $\pi$. -/
theorem rule2_triangle_angle_sum {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C : P} (hBC : B ≠ C) :
    ∠ A B C + ∠ B C A + ∠ C A B = Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hBC
  rw [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm B C A,
    EuclideanGeometry.angle_comm A B C]
  linarith

/-- **Rule 3** (`main.tex:379`): Two adjacent angles forming a straight line (`Sbtw ℝ A B C`)
add to $\pi$. -/
theorem rule3_linear_pair_angle_sum {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C D : P} (hbtw : Sbtw ℝ A B C) :
    ∠ A B D + ∠ D B C = Real.pi := by
  rcases hbtw.1 with ⟨t, ⟨ht0, ht1⟩, hB⟩
  have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h => by
    subst h; simp only [AffineMap.lineMap_apply_zero] at hB; exact hbtw.ne_left hB.symm
  have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h => by
    subst h; simp only [AffineMap.lineMap_apply_one] at hB; exact hbtw.ne_right hB.symm
  have hBA : A -ᵥ B = (-t) • (C -ᵥ A) := by
    rw [← hB, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]
  have hCB : C -ᵥ B = (1 - t) • (C -ᵥ A) := by
    rw [← hB, AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, sub_smul, one_smul]
  have hC_eq : C -ᵥ B = ((1 - t) / t) • -(A -ᵥ B) := by
    rw [hBA, hCB, neg_smul, neg_neg, smul_smul, div_mul_cancel₀ _ ht0'.ne']
  rw [EuclideanGeometry.angle_comm D B C, EuclideanGeometry.angle, EuclideanGeometry.angle,
    hC_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos (by linarith) ht0'),
    InnerProductGeometry.angle_neg_left]
  ring

/-- **Rule 4** (`main.tex:380`): Two inscribed angles on the same side of the same chord of a
circle are equal (reusing `PaperLib.Geometry.Euclidean.Concircular.Basic`). -/
theorem rule4_inscribed_angle_same_side {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C D : P} (hcirc : Concyclic ({A, C, B, D} : Set P))
    (hsame : line[ℝ, A, B].SSameSide C D) :
    ∠ A C B = ∠ A D B := by
  have h := cyclicQuad_same_side_angles_eq hcirc hsame
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
    ← neg_vsub_eq_vsub_rev C A, ← neg_vsub_eq_vsub_rev C B,
    ← neg_vsub_eq_vsub_rev D A, ← neg_vsub_eq_vsub_rev D B,
    InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_neg_neg]
  exact h

/-- **Rule 5** (`main.tex:381`): Opposite angles of a cyclic quadrilateral add to $\pi$
(reusing `PaperLib.Geometry.Euclidean.Concircular.Basic`). -/
theorem rule5_cyclicQuad_opposite_angles {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C D : P} (hcirc : Concyclic ({A, B, C, D} : Set P))
    (hopp : line[ℝ, A, C].SOppSide B D) :
    ∠ A B C + ∠ A D C = Real.pi := by
  have h := cyclicQuad_opposite_angles_add_eq_pi hcirc hopp
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle,
    ← neg_vsub_eq_vsub_rev B A, ← neg_vsub_eq_vsub_rev B C,
    ← neg_vsub_eq_vsub_rev D A, ← neg_vsub_eq_vsub_rev D C,
    InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_neg_neg]
  exact h

/-- **Rule 7** (`main.tex:383`): For any chord `AB` (`A ≠ B`) of a circle centered at `O` of
radius `R > 0`, $\angle OAB = \angle OBA = \frac{1}{2}(\pi - \angle AOB)$. -/
theorem rule7_isosceles_radius_angle {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {O A B : P} {R : ℝ} (hA : dist A O = R) (hB : dist B O = R) (hAB : A ≠ B) :
    ∠ O A B = ∠ O B A ∧ ∠ O A B = (Real.pi - ∠ A O B) / 2 := by
  have hdist : dist O A = dist O B := by rw [dist_comm O A, dist_comm O B, hA, hB]
  have heq : ∠ O A B = ∠ O B A := EuclideanGeometry.angle_eq_angle_of_dist_eq hdist
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi O hAB
  rw [EuclideanGeometry.angle_comm B A O, heq] at hsum
  exact ⟨heq, by linarith⟩

/-! ### Inscribed-angle master lemma and Rule 6 (`main.tex:382, 456`) -/

private lemma planarCross_unit_triple (α β γ : ℝ) :
    planarCross (unitVec β - unitVec α) (unitVec γ - unitVec α) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  have h1 : planarCross (unitVec β - unitVec α) (unitVec γ - unitVec α) =
      Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
    rw [planarCross_sub_left, planarCross_sub_right, planarCross_sub_right,
      planarCross_unitVec, planarCross_unitVec, planarCross_unitVec, planarCross_self]
    have hba : Real.sin (α - β) = -Real.sin (β - α) := by rw [← Real.sin_neg]; congr 1; ring
    linarith
  rw [h1]
  set x := (β - α) / 2
  set y := (γ - β) / 2
  have hx : β - α = 2 * x := by ring
  have hy : γ - β = 2 * y := by ring
  have hxy : γ - α = 2 * (x + y) := by ring
  have hxy2 : (γ - α) / 2 = x + y := by ring
  rw [hxy2, hx, hy, hxy, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_add, Real.cos_add]
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  calc 2 * Real.sin x * Real.cos x + 2 * Real.sin y * Real.cos y -
        2 * (Real.sin x * Real.cos y + Real.cos x * Real.sin y) *
          (Real.cos x * Real.cos y - Real.sin x * Real.sin y)
      = 2 * Real.sin x * Real.cos x * (1 - Real.cos y ^ 2 + Real.sin y ^ 2) +
          2 * Real.sin y * Real.cos y * (1 - Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
    _ = 4 * Real.sin x * Real.sin y * (Real.sin x * Real.cos y + Real.cos x * Real.sin y) := by
          rw [hcx, hcy]; ring

private lemma inner_unit_sub_sub (α β γ : ℝ) :
    inner ℝ (unitVec α - unitVec γ) (unitVec β - unitVec γ) =
      4 * Real.sin ((γ - α) / 2) * Real.sin ((γ - β) / 2) * Real.cos ((β - α) / 2) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_unitVec, inner_unitVec,
    inner_unitVec, real_inner_self_eq_norm_sq, norm_unitVec, one_pow]
  set x := (γ - α) / 2
  set y := (γ - β) / 2
  have h1 : β - α = 2 * (x - y) := by ring
  have h2 : γ - α = 2 * x := by ring
  have h3 : γ - β = 2 * y := by ring
  have h4 : (β - α) / 2 = x - y := by ring
  have h6 : Real.cos (β - γ) = Real.cos (γ - β) := by rw [← Real.cos_neg]; congr 1; ring
  rw [h6, h4, h1, h2, h3, Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.cos_sub]
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  calc 2 * (Real.cos x * Real.cos y + Real.sin x * Real.sin y) ^ 2 - 1 -
        (2 * Real.cos x ^ 2 - 1) - (2 * Real.cos y ^ 2 - 1 - 1)
      = 2 * (Real.cos x ^ 2 * Real.cos y ^ 2 + Real.sin x ^ 2 * Real.sin y ^ 2 -
          Real.cos x ^ 2 - Real.cos y ^ 2 + 1) +
        4 * Real.sin x * Real.sin y * Real.cos x * Real.cos y := by ring
    _ = 4 * Real.sin x * Real.sin y *
          (Real.cos x * Real.cos y + Real.sin x * Real.sin y) := by
          rw [hcx, hcy]; ring

private lemma norm_unit_sub (α γ : ℝ) :
    ‖unitVec α - unitVec γ‖ = |2 * Real.sin ((γ - α) / 2)| := by
  have hsq : ‖unitVec α - unitVec γ‖ ^ 2 = (2 * Real.sin ((γ - α) / 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_unitVec, norm_unitVec,
      inner_unitVec, inner_unitVec]
    have hneg : Real.cos (α - γ) = Real.cos (γ - α) := by rw [← Real.cos_neg]; congr 1; ring
    have h2 : γ - α = 2 * ((γ - α) / 2) := by ring
    rw [hneg]
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((γ - α) / 2)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

/-- Master inscribed-angle formula on a circle `(O, R)` (`0 < R`): for points
$A = O + R e^{i\alpha}$, $B = O + R e^{i\beta}$, $C = O + R e^{i\gamma}$ with
$\alpha < \beta < \gamma < \alpha + 2\pi$,
$$\angle ACB = \frac{\beta - \alpha}{2}.$$ -/
theorem inscribed_angle_eq_half_arc {O : EuclideanSpace ℝ (Fin 2)} {R α β γ : ℝ} (hR : 0 < R)
    (hab : α < β) (hbc : β < γ) (hca : γ < α + 2 * Real.pi) :
    ∠ (O + R • unitVec α) (O + R • unitVec γ) (O + R • unitVec β) = (β - α) / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  have h1 : (O + R • unitVec α) - (O + R • unitVec γ) = R • (unitVec α - unitVec γ) := by
    rw [smul_sub]; abel
  have h2 : (O + R • unitVec β) - (O + R • unitVec γ) = R • (unitVec β - unitVec γ) := by
    rw [smul_sub]; abel
  rw [h1, h2, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hR, InnerProductGeometry.angle,
    inner_unit_sub_sub, norm_unit_sub, norm_unit_sub]
  have hs1 : 0 < Real.sin ((γ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin ((γ - β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have hden : 2 * Real.sin ((γ - α) / 2) * (2 * Real.sin ((γ - β) / 2)) ≠ 0 := by positivity
  have hfrac : 4 * Real.sin ((γ - α) / 2) * Real.sin ((γ - β) / 2) * Real.cos ((β - α) / 2) /
      (2 * Real.sin ((γ - α) / 2) * (2 * Real.sin ((γ - β) / 2))) =
      Real.cos ((β - α) / 2) := by
    field_simp; ring
  rw [hfrac, Real.arccos_cos (by linarith) (by linarith)]

private lemma exists_circle_angle {O A : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hA : dist A O = R) :
    ∃ α : ℝ, A = O + R • unitVec α := by
  set u : EuclideanSpace ℝ (Fin 2) := R⁻¹ • (A - O)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm, hA,
      inv_mul_cancel₀ hR.ne']
  let e0 : EuclideanSpace ℝ (Fin 2) := unitVec 0
  have he0 : ‖e0‖ = 1 := norm_unitVec 0
  refine ⟨directedAngle e0 u, ?_⟩
  have hu_eq : u = unitVec (directedAngle e0 u) := by
    ext k
    fin_cases k
    · change u 0 = unitVec (directedAngle e0 u) 0
      rw [unitVec_apply_zero, cos_directedAngle he0 hu]
      simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · change u 1 = unitVec (directedAngle e0 u) 1
      rw [unitVec_apply_one, sin_directedAngle he0 hu, planarCross_def]
      simp [e0]
  rw [← hu_eq]
  simp only [u, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  abel

private lemma unitVec_add_two_pi (α : ℝ) : unitVec (α + 2 * Real.pi) = unitVec α := by
  ext k; fin_cases k <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma exists_ordered_circle_angles {O A B C : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ α β γ : ℝ,
      A = O + R • unitVec α ∧
      ((B = O + R • unitVec β ∧ C = O + R • unitVec γ) ∨
       (C = O + R • unitVec β ∧ B = O + R • unitVec γ)) ∧
      α < β ∧ β < γ ∧ γ < α + 2 * Real.pi := by
  rcases exists_circle_angle hR hA with ⟨α, rfl⟩
  rcases exists_circle_angle hR hB with ⟨β₀, rfl⟩
  rcases exists_circle_angle hR hC with ⟨γ₀, rfl⟩
  -- Shift `β₀`, `γ₀` into `(α, α + 2π)` via `directedAngle`.
  have hshift : ∀ x : ℝ, O + R • unitVec α ≠ O + R • unitVec x →
      ∃ y : ℝ, O + R • unitVec x = O + R • unitVec y ∧ α < y ∧ y < α + 2 * Real.pi := by
    intro x hne
    set δ := directedAngle (unitVec α) (unitVec x)
    have hmem := directedAngle_mem_Ioc (unitVec α) (unitVec x)
    have hcos := cos_directedAngle (norm_unitVec α) (norm_unitVec x)
    have hsin := sin_directedAngle (norm_unitVec α) (norm_unitVec x)
    have hux : unitVec x = unitVec (α + δ) := by
      have hsc : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
      ext k
      fin_cases k
      · change unitVec x 0 = unitVec (α + δ) 0
        rw [unitVec_apply_zero, unitVec_apply_zero, Real.cos_add, hcos, hsin,
          inner_unitVec, planarCross_unitVec, Real.cos_sub, Real.sin_sub]
        calc Real.cos x = Real.cos x * (Real.cos α ^ 2 + (1 - Real.cos α ^ 2)) := by ring
          _ = Real.cos x * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hsc]
          _ = Real.cos α * (Real.cos x * Real.cos α + Real.sin x * Real.sin α) -
                Real.sin α * (Real.sin x * Real.cos α - Real.cos x * Real.sin α) := by ring
      · change unitVec x 1 = unitVec (α + δ) 1
        rw [unitVec_apply_one, unitVec_apply_one, Real.sin_add, hcos, hsin,
          inner_unitVec, planarCross_unitVec, Real.cos_sub, Real.sin_sub]
        calc Real.sin x = Real.sin x * (Real.cos α ^ 2 + (1 - Real.cos α ^ 2)) := by ring
          _ = Real.sin x * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hsc]
          _ = Real.sin α * (Real.cos x * Real.cos α + Real.sin x * Real.sin α) +
                Real.cos α * (Real.sin x * Real.cos α - Real.cos x * Real.sin α) := by ring
    have hδ_ne0 : δ ≠ 0 := by
      intro h0
      apply hne
      rw [hux, h0, add_zero]
    rcases lt_or_gt_of_ne hδ_ne0 with hneg | hpos
    · refine ⟨α + δ + 2 * Real.pi, ?_, by linarith [hmem.1], by linarith⟩
      rw [unitVec_add_two_pi, hux]
    · refine ⟨α + δ, by rw [hux], by linarith, by linarith [hmem.2, Real.pi_pos]⟩
  rcases hshift β₀ hAB with ⟨β, hB_eq, hαβ, hβ_lt⟩
  rcases hshift γ₀ hAC with ⟨γ, hC_eq, hαγ, hγ_lt⟩
  have hβγ_ne : β ≠ γ := by
    intro heq
    apply hBC
    rw [hB_eq, hC_eq, heq]
  rcases lt_or_gt_of_ne hβγ_ne with hlt | hgt
  · exact ⟨α, β, γ, rfl, Or.inl ⟨hB_eq, hC_eq⟩, hαβ, hlt, hγ_lt⟩
  · exact ⟨α, γ, β, rfl, Or.inr ⟨hC_eq, hB_eq⟩, hαγ, hgt, hβ_lt⟩

private lemma central_angle_unitVec {O : EuclideanSpace ℝ (Fin 2)} {R α β : ℝ}
    (hR : 0 < R) (hlo : 0 < β - α) (hhi : β - α < 2 * Real.pi) :
    (β - α ≤ Real.pi → ∠ (O + R • unitVec α) O (O + R • unitVec β) = β - α) ∧
    (Real.pi ≤ β - α → ∠ (O + R • unitVec α) O (O + R • unitVec β) = 2 * Real.pi - (β - α)) := by
  have hang : ∠ (O + R • unitVec α) O (O + R • unitVec β) = Real.arccos (Real.cos (β - α)) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, add_sub_cancel_left,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hR,
      InnerProductGeometry.angle, inner_unitVec, norm_unitVec, norm_unitVec, mul_one, div_one]
  rw [hang]
  constructor
  · intro hle
    exact Real.arccos_cos hlo.le hle
  · intro hge
    have hcos : Real.cos (β - α) = Real.cos (2 * Real.pi - (β - α)) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos]
    exact Real.arccos_cos (by linarith) (by linarith)

private lemma planarCross_chord_center {O : EuclideanSpace ℝ (Fin 2)} {R α β : ℝ} :
    planarCross ((O + R • unitVec β) - (O + R • unitVec α)) (O - (O + R • unitVec α)) =
      R ^ 2 * Real.sin (β - α) := by
  have h1 : (O + R • unitVec β) - (O + R • unitVec α) = R • (unitVec β - unitVec α) := by
    rw [smul_sub]; abel
  have h2 : O - (O + R • unitVec α) = (-R) • unitVec α := by
    rw [neg_smul]; abel
  rw [h1, h2, planarCross_smul_left, planarCross_smul_right, planarCross_sub_left,
    planarCross_self, sub_zero, planarCross_unitVec]
  have hneg : Real.sin (α - β) = -Real.sin (β - α) := by rw [← Real.sin_neg]; congr 1; ring
  rw [hneg]; ring

private lemma circle_rule6_core {O A B C : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    (line[ℝ, A, B].SSameSide O C → ∠ A O B = 2 * ∠ A C B) ∧
    (line[ℝ, A, B].SOppSide O C → ∠ A O B = 2 * Real.pi - 2 * ∠ A C B) := by
  rcases exists_ordered_circle_angles hR hA hB hC hAB hAC hBC with
    ⟨α, β, γ, rfl, hcases, hαβ, hβγ, hγα⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case 1: `A = α`, `B = β`, `C = γ`, `α < β < γ < α + 2π`.
    have hinsc : ∠ (O + R • unitVec α) (O + R • unitVec γ) (O + R • unitVec β) = (β - α) / 2 :=
      inscribed_angle_eq_half_arc hR hαβ hβγ hγα
    have hcent := central_angle_unitVec (O := O) (R := R) (α := α) (β := β) hR
      (by linarith) (by linarith)
    have hcrO : planarCross ((O + R • unitVec β) - (O + R • unitVec α))
        (O - (O + R • unitVec α)) = R ^ 2 * Real.sin (β - α) := planarCross_chord_center
    have hcrC : 0 < planarCross ((O + R • unitVec β) - (O + R • unitVec α))
        ((O + R • unitVec γ) - (O + R • unitVec α)) := by
      have h1 : (O + R • unitVec β) - (O + R • unitVec α) = R • (unitVec β - unitVec α) := by
        rw [smul_sub]; abel
      have h2 : (O + R • unitVec γ) - (O + R • unitVec α) = R • (unitVec γ - unitVec α) := by
        rw [smul_sub]; abel
      rw [h1, h2, planarCross_smul_left, planarCross_smul_right, planarCross_unit_triple]
      have hs1 := Real.sin_pos_of_pos_of_lt_pi (x := (β - α) / 2) (by linarith) (by linarith)
      have hs2 := Real.sin_pos_of_pos_of_lt_pi (x := (γ - β) / 2) (by linarith) (by linarith)
      have hs3 := Real.sin_pos_of_pos_of_lt_pi (x := (γ - α) / 2) (by linarith) (by linarith)
      positivity
    constructor
    · intro hsame
      rw [line_sSameSide_iff_planarCross_mul_pos hAB, hcrO] at hsame
      have hsin_pos : 0 < Real.sin (β - α) := by
        by_contra h; push Not at h
        have h1 : R ^ 2 * Real.sin (β - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) h
        nlinarith
      have hlt_pi : β - α < Real.pi := by
        by_contra hge
        push Not at hge
        have hle0 : Real.sin (β - α) ≤ 0 := by
          have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - α - Real.pi)
            (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at h; linarith
        linarith
      rw [hcent.1 hlt_pi.le, hinsc]; ring
    · intro hopp
      rw [line_sOppSide_iff_planarCross_mul_neg hAB, hcrO] at hopp
      have hsin_neg : Real.sin (β - α) < 0 := by
        by_contra h; push Not at h
        have h1 : 0 ≤ R ^ 2 * Real.sin (β - α) := mul_nonneg (sq_nonneg R) h
        nlinarith
      have hgt_pi : Real.pi < β - α := by
        by_contra hle
        push Not at hle
        have hge0 : 0 ≤ Real.sin (β - α) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        linarith
      rw [hcent.2 hgt_pi.le, hinsc]; ring
  · -- Case 2: `A = α`, `C = β`, `B = γ`, `α < β < γ < α + 2π` (`γ < α + 2π < β + 2π`).
    have hA' : O + R • unitVec α = O + R • unitVec (α + 2 * Real.pi) := by
      rw [unitVec_add_two_pi]
    have hC' : O + R • unitVec β = O + R • unitVec (β + 2 * Real.pi) := by
      rw [unitVec_add_two_pi]
    have hinsc : ∠ (O + R • unitVec α) (O + R • unitVec β) (O + R • unitVec γ) =
        (α + 2 * Real.pi - γ) / 2 := by
      rw [EuclideanGeometry.angle_comm, hA', hC']
      exact inscribed_angle_eq_half_arc hR hγα (by linarith) (by linarith)
    have hcent := central_angle_unitVec (O := O) (R := R) (α := α) (β := γ) hR
      (by linarith) (by linarith)
    have hcrO : planarCross ((O + R • unitVec γ) - (O + R • unitVec α))
        (O - (O + R • unitVec α)) = R ^ 2 * Real.sin (γ - α) := planarCross_chord_center
    have hcrC : planarCross ((O + R • unitVec γ) - (O + R • unitVec α))
        ((O + R • unitVec β) - (O + R • unitVec α)) < 0 := by
      have h1 : (O + R • unitVec γ) - (O + R • unitVec α) = R • (unitVec γ - unitVec α) := by
        rw [smul_sub]; abel
      have h2 : (O + R • unitVec β) - (O + R • unitVec α) = R • (unitVec β - unitVec α) := by
        rw [smul_sub]; abel
      rw [h1, h2, planarCross_smul_left, planarCross_smul_right,
        planarCross_antisymm (unitVec γ - unitVec α), planarCross_unit_triple]
      have hs1 := Real.sin_pos_of_pos_of_lt_pi (x := (β - α) / 2) (by linarith) (by linarith)
      have hs2 := Real.sin_pos_of_pos_of_lt_pi (x := (γ - β) / 2) (by linarith) (by linarith)
      have hs3 := Real.sin_pos_of_pos_of_lt_pi (x := (γ - α) / 2) (by linarith) (by linarith)
      have hpos : 0 < R * (R * (4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) *
          Real.sin ((γ - α) / 2))) := by positivity
      linarith
    constructor
    · intro hsame
      rw [line_sSameSide_iff_planarCross_mul_pos hAB, hcrO] at hsame
      have hsin_neg : Real.sin (γ - α) < 0 := by
        by_contra h; push Not at h
        have h1 : 0 ≤ R ^ 2 * Real.sin (γ - α) := mul_nonneg (sq_nonneg R) h
        nlinarith
      have hgt_pi : Real.pi < γ - α := by
        by_contra hle
        push Not at hle
        have hge0 : 0 ≤ Real.sin (γ - α) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
        linarith
      rw [hcent.2 hgt_pi.le, hinsc]; ring
    · intro hopp
      rw [line_sOppSide_iff_planarCross_mul_neg hAB, hcrO] at hopp
      have hsin_pos : 0 < Real.sin (γ - α) := by
        by_contra h; push Not at h
        have h1 : R ^ 2 * Real.sin (γ - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) h
        nlinarith
      have hlt_pi : γ - α < Real.pi := by
        by_contra hge
        push Not at hge
        have hle0 : Real.sin (γ - α) ≤ 0 := by
          have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := γ - α - Real.pi)
            (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at h; linarith
        linarith
      rw [hcent.1 hlt_pi.le, hinsc]; ring

/-- **Rule 6 (same-side arc)** (`main.tex:382`): When the center `O` and circumference point `C`
lie on the same side of chord `AB`, $\angle AOB = 2 \angle ACB$. -/
theorem rule6_central_angle_same_side {O A B C : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hsame : line[ℝ, A, B].SSameSide O C) :
    ∠ A O B = 2 * ∠ A C B :=
  (circle_rule6_core hR hA hB hC hAB hAC hBC).1 hsame

/-- **Rule 6 (opposite-side arc)** (`main.tex:456`): When the center `O` and circumference point
`C` lie on opposite sides of chord `AB`, $\angle AOB = 2\pi - 2 \angle ACB$. -/
theorem rule6_central_angle_opp_side {O A B C : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R) (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hopp : line[ℝ, A, B].SOppSide O C) :
    ∠ A O B = 2 * Real.pi - 2 * ∠ A C B :=
  (circle_rule6_core hR hA hB hC hAB hAC hBC).2 hopp

/-! ### Linear-combination proof-generator algebra (`main.tex:391-418`) -/

/-- A symbolic angle expression representing a rational linear combination of `k` named angles
plus a rational multiple of $\pi$ (`main.tex:391-394`). -/
@[ext]
structure AngleExpr (k : ℕ) where
  /-- Coefficients of the `k` named angles. -/
  coeffs : Fin k → ℚ
  /-- Coefficient of $\pi$. -/
  piCoeff : ℚ

namespace AngleExpr

/-- Evaluate an `AngleExpr k` at a vector `x : Fin k → ℝ` of angle values. -/
noncomputable def eval {k : ℕ} (e : AngleExpr k) (x : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, (e.coeffs i : ℝ) * x i) + (e.piCoeff : ℝ) * Real.pi

/-- Basis vector representing the `i`-th named angle (`1` in coordinate `i`, `0` elsewhere). -/
def basis {k : ℕ} (i : Fin k) : AngleExpr k where
  coeffs j := by classical exact if j = i then 1 else 0
  piCoeff := 0

theorem eval_basis {k : ℕ} (i : Fin k) (x : Fin k → ℝ) :
    (basis i).eval x = x i := by
  classical
  simp [eval, basis, apply_ite]

/-- Addition of two angle expressions (Rule 1). -/
def add {k : ℕ} (e₁ e₂ : AngleExpr k) : AngleExpr k where
  coeffs i := e₁.coeffs i + e₂.coeffs i
  piCoeff := e₁.piCoeff + e₂.piCoeff

theorem eval_add {k : ℕ} (e₁ e₂ : AngleExpr k) (x : Fin k → ℝ) :
    (e₁.add e₂).eval x = e₁.eval x + e₂.eval x := by
  simp only [eval, add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Subtraction of two angle expressions (Rule 1 inverse). -/
def sub {k : ℕ} (e₁ e₂ : AngleExpr k) : AngleExpr k where
  coeffs i := e₁.coeffs i - e₂.coeffs i
  piCoeff := e₁.piCoeff - e₂.piCoeff

theorem eval_sub {k : ℕ} (e₁ e₂ : AngleExpr k) (x : Fin k → ℝ) :
    (e₁.sub e₂).eval x = e₁.eval x - e₂.eval x := by
  simp only [eval, sub, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Supplement $\pi - e$ (Rules 3 and 5). -/
def supp {k : ℕ} (e : AngleExpr k) : AngleExpr k where
  coeffs i := -e.coeffs i
  piCoeff := 1 - e.piCoeff

theorem eval_supp {k : ℕ} (e : AngleExpr k) (x : Fin k → ℝ) :
    e.supp.eval x = Real.pi - e.eval x := by
  simp only [eval, supp, Rat.cast_neg, Rat.cast_sub, Rat.cast_one, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Third angle of a triangle $\pi - e_1 - e_2$ (Rule 2). -/
def triThird {k : ℕ} (e₁ e₂ : AngleExpr k) : AngleExpr k :=
  (e₁.add e₂).supp

theorem eval_triThird {k : ℕ} (e₁ e₂ : AngleExpr k) (x : Fin k → ℝ) :
    (e₁.triThird e₂).eval x = Real.pi - e₁.eval x - e₂.eval x := by
  rw [triThird, eval_supp, eval_add]; ring

/-- Isosceles base angle $\frac{1}{2}(\pi - e)$ (Rule 7). -/
def isoBase {k : ℕ} (e : AngleExpr k) : AngleExpr k where
  coeffs i := -(e.coeffs i / 2)
  piCoeff := (1 - e.piCoeff) / 2

theorem eval_isoBase {k : ℕ} (e : AngleExpr k) (x : Fin k → ℝ) :
    e.isoBase.eval x = (Real.pi - e.eval x) / 2 := by
  simp only [eval, isoBase, Rat.cast_neg, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
    Rat.cast_ofNat]
  have hsum :
      ∑ i : Fin k, -((e.coeffs i : ℝ) / 2) * x i =
      -(∑ i : Fin k, (e.coeffs i : ℝ) * x i) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [hsum]; ring

/-- Soundness of collision detection (`main.tex:394`): when two derived expressions represent
the same geometric angle, their difference evaluates to `0`. -/
theorem eval_sub_eq_zero_of_eq {k : ℕ} {e₁ e₂ : AngleExpr k} {x : Fin k → ℝ}
    (heq : e₁.eval x = e₂.eval x) :
    (e₁.sub e₂).eval x = 0 := by
  rw [eval_sub, heq, sub_self]

/-- Auxiliary-angle elimination (`main.tex:418`): if a derived relation `e.eval (Fin.snoc x w) = 0`
holds for two distinct values `w₁ ≠ w₂` of an auxiliary angle (with the named angles `x` fixed),
then the auxiliary coefficient `e.coeffs (Fin.last k)` vanishes automatically. -/
theorem coeff_last_eq_zero_of_two_values {k : ℕ} (e : AngleExpr (k + 1))
    (x : Fin k → ℝ) {w₁ w₂ : ℝ} (hne : w₁ ≠ w₂)
    (h1 : e.eval (Fin.snoc x w₁) = 0) (h2 : e.eval (Fin.snoc x w₂) = 0) :
    e.coeffs (Fin.last k) = 0 := by
  have hsub := congrArg₂ (· - ·) h1 h2
  simp only [eval, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, sub_self] at hsub
  have hmul : (e.coeffs (Fin.last k) : ℝ) * (w₁ - w₂) = 0 := by linarith
  have hcoeff_r : (e.coeffs (Fin.last k) : ℝ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  exact_mod_cast hcoeff_r

/-- Replay of the Figure 6 proof-generator vector trace (`main.tex:396-404`):
equating `basis 0 - basis 1` with `basis 2` yields the coefficient vector `(1, -1, -1, 0)`. -/
theorem figure6_generator_vector_trace :
    let eBDE : AngleExpr 3 := basis 0
    let eACE : AngleExpr 3 := basis 1
    let eAFB : AngleExpr 3 := basis 2
    let eACB₁ : AngleExpr 3 := eAFB
    let eBCE : AngleExpr 3 := eBDE
    let eACB₂ : AngleExpr 3 := eBCE.sub eACE
    let rel : AngleExpr 3 := eACB₂.sub eACB₁
    rel.coeffs 0 = 1 ∧ rel.coeffs 1 = -1 ∧ rel.coeffs 2 = -1 ∧ rel.piCoeff = 0 := by
  simp [basis, sub]

end AngleExpr

/-! ### Figure 5 (`\label{pointmerge}`, `main.tex:363-373`) -/

/-- Point at angle `θ` on the circle centered at `O` of radius `R`. -/
noncomputable def circlePt (O : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  O + R • unitVec θ

theorem dist_circlePt (O : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    dist (circlePt O R θ) O = R := by
  simp [circlePt, dist_eq_norm, norm_smul, abs_of_pos hR]

private lemma inscribed_angle_wrap {O : EuclideanSpace ℝ (Fin 2)} {R α β γ : ℝ} (hR : 0 < R)
    (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    ∠ (circlePt O R α) (circlePt O R β) (circlePt O R γ) =
      (α + 2 * Real.pi - γ) / 2 := by
  simp only [circlePt]
  rw [EuclideanGeometry.angle_comm, ← unitVec_add_two_pi α, ← unitVec_add_two_pi β]
  exact inscribed_angle_eq_half_arc hR h3 (by linarith) (by linarith)

/-- **Figure 5(a)** (`main.tex:363`): In any convex cyclic hexagon $ABCDEF$,
$$\angle ABC + \angle CDE + \angle EFA = 2\pi.$$ -/
theorem figure5a_convex_cyclic_hexagon {O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {θA θB θC θD θE θF : ℝ}
    (hAB : θA < θB) (hBC : θB < θC) (hCD : θC < θD)
    (hDE : θD < θE) (hEF : θE < θF) (hFA : θF < θA + 2 * Real.pi) :
    ∠ (circlePt O R θA) (circlePt O R θB) (circlePt O R θC) +
      ∠ (circlePt O R θC) (circlePt O R θD) (circlePt O R θE) +
      ∠ (circlePt O R θE) (circlePt O R θF) (circlePt O R θA) = 2 * Real.pi := by
  have h1 := inscribed_angle_wrap (O := O) hR hAB hBC (by linarith : θC < θA + 2 * Real.pi)
  have h2 := inscribed_angle_wrap (O := O) hR hCD hDE (by linarith : θE < θC + 2 * Real.pi)
  have h3 : ∠ (circlePt O R θE) (circlePt O R θF) (circlePt O R θA) = (θE - θA) / 2 := by
    simp only [circlePt]
    rw [EuclideanGeometry.angle_comm]
    exact inscribed_angle_eq_half_arc hR (by linarith) hEF hFA
  linarith

/-- **Figure 5(b)** (`main.tex:363`, merging points `F` and `C` of the hexagon): In any convex
cyclic pentagon $ABCDE$,
$$\angle ABC + \angle CDE - \angle ECA = \pi.$$ -/
theorem figure5b_convex_cyclic_pentagon {O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {θA θB θC θD θE : ℝ}
    (hAB : θA < θB) (hBC : θB < θC) (hCD : θC < θD)
    (hDE : θD < θE) (hEA : θE < θA + 2 * Real.pi) :
    ∠ (circlePt O R θA) (circlePt O R θB) (circlePt O R θC) +
      ∠ (circlePt O R θC) (circlePt O R θD) (circlePt O R θE) -
      ∠ (circlePt O R θE) (circlePt O R θC) (circlePt O R θA) = Real.pi := by
  have h1 := inscribed_angle_wrap (O := O) hR hAB hBC (by linarith : θC < θA + 2 * Real.pi)
  have h2 := inscribed_angle_wrap (O := O) hR hCD hDE (by linarith : θE < θC + 2 * Real.pi)
  have h3 : ∠ (circlePt O R θE) (circlePt O R θC) (circlePt O R θA) =
      (θA + 2 * Real.pi - θE) / 2 := by
    simp only [circlePt]
    rw [← unitVec_add_two_pi θA, ← unitVec_add_two_pi θC]
    exact inscribed_angle_eq_half_arc hR hEA (by linarith) (by linarith)
  linarith

/-- **Figure 5(c)** (`main.tex:363, 371-372`, merging adjacent points `F` and `E` of the
hexagon): In a convex cyclic pentagon $ABCDE$ with center $O$ (with $O$ on the $B, C, D$-side
of chord $AE$, i.e. $\pi \le \theta_E - \theta_A$),
$$\angle ABC + \angle CDE + \angle OEA = \frac{3\pi}{2}.$$ -/
theorem figure5c_convex_cyclic_pentagon_center {O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {θA θB θC θD θE : ℝ}
    (hAB : θA < θB) (hBC : θB < θC) (hCD : θC < θD)
    (hDE : θD < θE) (hEA : θE < θA + 2 * Real.pi) (hcenter : Real.pi ≤ θE - θA) :
    ∠ (circlePt O R θA) (circlePt O R θB) (circlePt O R θC) +
      ∠ (circlePt O R θC) (circlePt O R θD) (circlePt O R θE) +
      ∠ O (circlePt O R θE) (circlePt O R θA) = 3 * Real.pi / 2 := by
  have h1 := inscribed_angle_wrap (O := O) hR hAB hBC (by linarith : θC < θA + 2 * Real.pi)
  have h2 := inscribed_angle_wrap (O := O) hR hCD hDE (by linarith : θE < θC + 2 * Real.pi)
  have hcent : ∠ (circlePt O R θA) O (circlePt O R θE) = 2 * Real.pi - (θE - θA) :=
    (central_angle_unitVec (O := O) hR (by linarith) (by linarith)).2 hcenter
  have hAE : circlePt O R θA ≠ circlePt O R θE := by
    intro h
    have hnorm : ‖circlePt O R θA - circlePt O R θE‖ = 0 := by rw [h, sub_self, norm_zero]
    have hsub : circlePt O R θA - circlePt O R θE = R • (unitVec θA - unitVec θE) := by
      simp only [circlePt, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_unit_sub] at hnorm
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := (θE - θA) / 2) (by linarith) (by linarith)
    rw [abs_of_pos (by positivity)] at hnorm
    nlinarith
  have hiso := rule7_isosceles_radius_angle (dist_circlePt O hR θA) (dist_circlePt O hR θE) hAE
  have hOEA : ∠ O (circlePt O R θE) (circlePt O R θA) =
      (Real.pi - ∠ (circlePt O R θA) O (circlePt O R θE)) / 2 := by
    rw [← hiso.1]; exact hiso.2
  linarith

/-! ### Figure 6 (`\label{problemgenerated}`, `main.tex:388, 396-416`) -/

/-- **Figure 6** (`\label{problemgenerated}`, `main.tex:388, 396-416`): In any convex cyclic
hexagon $ABCDEF$,
$$\angle BDE = \angle ACE + \angle AFB,$$
proved following the paper's 4-step proof (Rule 4 twice and Rule 1 once). -/
theorem figure6_cyclic_hexagon_angle {O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {θA θB θC θD θE θF : ℝ}
    (hAB : θA < θB) (hBC : θB < θC) (hCD : θC < θD)
    (hDE : θD < θE) (hEF : θE < θF) (hFA : θF < θA + 2 * Real.pi) :
    ∠ (circlePt O R θB) (circlePt O R θD) (circlePt O R θE) =
      ∠ (circlePt O R θA) (circlePt O R θC) (circlePt O R θE) +
      ∠ (circlePt O R θA) (circlePt O R θF) (circlePt O R θB) := by
  -- Step 1 (`main.tex:410`): `∠ AFB = ∠ ACB` (both stand on chord `AB`, same side).
  have hAFB : ∠ (circlePt O R θA) (circlePt O R θF) (circlePt O R θB) = (θB - θA) / 2 :=
    inscribed_angle_eq_half_arc hR hAB (by linarith) hFA
  have hACB : ∠ (circlePt O R θA) (circlePt O R θC) (circlePt O R θB) = (θB - θA) / 2 :=
    inscribed_angle_eq_half_arc hR hAB hBC (by linarith)
  have hAFB_eq_ACB :
      ∠ (circlePt O R θA) (circlePt O R θF) (circlePt O R θB) =
      ∠ (circlePt O R θA) (circlePt O R θC) (circlePt O R θB) := hAFB.trans hACB.symm
  -- Step 2 (`main.tex:412`): `∠ BDE = ∠ BCE` (both stand on chord `BE`, same side).
  have hBDE := inscribed_angle_wrap (O := O) hR (by linarith : θB < θD) hDE
    (by linarith : θE < θB + 2 * Real.pi)
  have hBCE := inscribed_angle_wrap (O := O) hR hBC (by linarith : θC < θE)
    (by linarith : θE < θB + 2 * Real.pi)
  have hBDE_eq_BCE :
      ∠ (circlePt O R θB) (circlePt O R θD) (circlePt O R θE) =
      ∠ (circlePt O R θB) (circlePt O R θC) (circlePt O R θE) := hBDE.trans hBCE.symm
  -- Step 3 (`main.tex:414`): `∠ BCE = ∠ ACB + ∠ ACE` (ray `CA` lies between `CB` and `CE`).
  have hACE := inscribed_angle_wrap (O := O) hR (by linarith : θA < θC) (by linarith : θC < θE)
    (by linarith : θE < θA + 2 * Real.pi)
  -- Step 4 (`main.tex:416`): combine the equalities.
  linarith

/-! ### Theorem 5.1 (`main.tex:428-459`, Figure 7 `\label{problemgenerated2}`) -/

private lemma angle_eq_of_sameRay_left {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C D : P} (hray : SameRay ℝ (A -ᵥ B) (D -ᵥ B)) (hA : A ≠ B) (hD : D ≠ B) :
    ∠ A B C = ∠ D B C := by
  have h1 : A -ᵥ B ≠ 0 := vsub_ne_zero.mpr hA
  have h2 : D -ᵥ B ≠ 0 := vsub_ne_zero.mpr hD
  rcases hray.exists_pos h1 h2 with ⟨r₁, r₂, hr₁, hr₂, heq⟩
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle]
  calc InnerProductGeometry.angle (A -ᵥ B) (C -ᵥ B)
      = InnerProductGeometry.angle (r₁ • (A -ᵥ B)) (C -ᵥ B) :=
        (InnerProductGeometry.angle_smul_left_of_pos _ _ hr₁).symm
    _ = InnerProductGeometry.angle (r₂ • (D -ᵥ B)) (C -ᵥ B) := by rw [heq]
    _ = InnerProductGeometry.angle (D -ᵥ B) (C -ᵥ B) :=
        InnerProductGeometry.angle_smul_left_of_pos _ _ hr₂

/-- **Theorem 5.1** (`main.tex:428-459`, Figure 7 `\label{problemgenerated2}`):
Let $ABCDE$ be a cyclic pentagon with circumcenter $O$ (radius $R > 0$). Let $F$ be the
intersection of $AE$ and $DC$, $G$ the intersection of $OE$ and $CB$, and $H$ the intersection
of $ED$ and $BA$, in the diagram configuration of Figure 7 (`Sbtw H A B`, `Sbtw A E F`,
`Sbtw H E D`, `Sbtw F D C`, `SameRay (G - B) (C - B)`, `SameRay (O - E) (G - E)`, convex cyclic
quadrilateral `CDEB`, and `O`, `A` on opposite sides of chord `BE`). Then (in radians, matching
$90^\circ = \pi / 2$ in `main.tex:429`):
$$\angle BGE + \angle AHE = \angle DFE + \frac{\pi}{2}.$$ -/
theorem theorem_pentagon_intersections {O A B C D E F G H : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : 0 < R)
    (hA : dist A O = R) (hB : dist B O = R) (hC : dist C O = R)
    (hD : dist D O = R) (hE : dist E O = R)
    (hHAB : Sbtw ℝ H A B) (hAEF : Sbtw ℝ A E F)
    (hHED : Sbtw ℝ H E D) (hFDC : Sbtw ℝ F D C)
    (hGBC : SameRay ℝ (G -ᵥ B) (C -ᵥ B)) (hGB : G ≠ B) (hGE : G ≠ E)
    (hBE : B ≠ E) (hBC : B ≠ C)
    (hOEG : SameRay ℝ (O -ᵥ E) (G -ᵥ E))
    (hCDEB : line[ℝ, C, E].SOppSide B D)
    (hOABE : line[ℝ, B, E].SOppSide O A) :
    ∠ B G E + ∠ A H E = ∠ D F E + Real.pi / 2 := by
  -- Set `x = ∠ DFE`, `y = ∠ BGE`, `z = ∠ AHE`, `w = ∠ AEH` (`main.tex:434-436`).
  set x := ∠ D F E
  set y := ∠ B G E
  set z := ∠ A H E
  set w := ∠ A E H
  -- Step 1 (`main.tex:438`): In `△ AEH`, `∠ EAH = π - z - w`.
  have hEAH : ∠ E A H = Real.pi - z - w := by
    have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hHED.left_ne
    rw [EuclideanGeometry.angle_comm E A H]
    linarith [htri, EuclideanGeometry.angle_comm A H E, EuclideanGeometry.angle_comm A E H]
  -- Step 2 (`main.tex:440`): Since `Sbtw H A B`, `∠ EAB = π - ∠ EAH = z + w`.
  have hEAB : ∠ E A B = z + w := by
    have hlin := rule3_linear_pair_angle_sum (D := E) hHAB
    rw [EuclideanGeometry.angle_comm H A E] at hlin
    linarith
  -- Step 3 (`main.tex:442`): Since `Sbtw A E F`, `∠ HEF = π - w`.
  have hHEF : ∠ H E F = Real.pi - w := by
    have hlin := rule3_linear_pair_angle_sum (D := H) hAEF
    linarith
  -- Step 4 (`main.tex:444`): Since `Sbtw H E D`, `∠ FED = w`.
  have hFED : ∠ F E D = w := by
    have hlin := rule3_linear_pair_angle_sum (D := F) hHED
    linarith
  -- Step 5 (`main.tex:446`): In `△ DEF`, `∠ EDF = π - x - w`.
  have hEDF : ∠ E D F = Real.pi - x - w := by
    have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi D hAEF.ne_right
    linarith
  -- Step 6 (`main.tex:448`): Since `Sbtw F D C`, `∠ EDC = x + w`.
  have hEDC : ∠ E D C = x + w := by
    have hlin := rule3_linear_pair_angle_sum (D := E) hFDC
    rw [EuclideanGeometry.angle_comm F D E] at hlin
    linarith
  -- Step 7 (`main.tex:450`): Cyclic quadrilateral `CDEB` gives `∠ CBE = π - ∠ CDE = π - x - w`.
  have hCDEB_circ : Concyclic ({C, B, E, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply concyclic_of_subset_sphere_of_le (c := O) (R := R) (pl := ⊤)
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hC
      · exact hB
      · exact hE
      · exact hD
    · intro p _; trivial
    · rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have hCBE : ∠ C B E = Real.pi - x - w := by
    have hcyc := rule5_cyclicQuad_opposite_angles hCDEB_circ hCDEB
    rw [EuclideanGeometry.angle_comm C D E] at hcyc
    linarith
  -- Step 8 (`main.tex:452`): Since `G` lies on ray `BC`, `∠ EBG = ∠ EBC = π - x - w`;
  -- in `△ BGE`, `∠ BEG = x + w - y`.
  have hEBG : ∠ E B G = Real.pi - x - w := by
    rw [EuclideanGeometry.angle_comm E B G,
      angle_eq_of_sameRay_left hGBC hGB hBC.symm, hCBE]
  have hBEG : ∠ B E G = x + w - y := by
    have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi E hGB.symm
    rw [EuclideanGeometry.angle_comm G B E, EuclideanGeometry.angle_comm E G B] at htri
    linarith
  -- Step 9 (`main.tex:454`): Since `O` and `G` lie on the same ray from `E`, `∠ OEB = ∠ GEB`,
  -- and isosceles `△ BEO` gives `∠ BOE = π - 2 ∠ OEB = 2y - 2x - 2w + π`.
  have hOE_ne : O ≠ E := by
    intro h; rw [h, dist_self] at hE; linarith
  have hOEB : ∠ O E B = x + w - y := by
    rw [angle_eq_of_sameRay_left hOEG hOE_ne hGE, EuclideanGeometry.angle_comm G E B, hBEG]
  have hBOE : ∠ B O E = 2 * y - 2 * x - 2 * w + Real.pi := by
    have hiso := rule7_isosceles_radius_angle hB hE hBE
    have hOEB' : ∠ O E B = (Real.pi - ∠ B O E) / 2 := by rw [← hiso.1]; exact hiso.2
    linarith
  -- Step 10 (`main.tex:456`): Since `O` and `A` are on opposite sides of chord `BE`,
  -- `∠ BOE = 2π - 2 ∠ BAE`, so `∠ BAE = x + w - y + π / 2`.
  have hBA_ne : B ≠ A := hHAB.ne_right.symm
  have hEA_ne : E ≠ A := hAEF.left_ne.symm
  have hrule6 := rule6_central_angle_opp_side hR hB hE hA hBE hBA_ne hEA_ne hOABE
  -- Step 11 (`main.tex:458`): Equating `∠ BAE = z + w` and `∠ BAE = x + w - y + π / 2`.
  rw [EuclideanGeometry.angle_comm B A E] at hrule6
  linarith

/-- Concrete non-regular Pythagorean-triple witness on the unit circle showing that all
hypotheses of `theorem_pentagon_intersections` (Theorem 5.1) are jointly satisfiable:
$O = (0, 0)$, $R = 1$, $A = (1, 0)$, $B = (3/5, 4/5)$, $C = (-4/5, 3/5)$, $D = (-4/5, -3/5)$,
$E = (3/5, -4/5)$, $F = (-4/5, -18/5)$, $G = (-15/31, 20/31)$, $H = (19/13, -12/13)$. -/
theorem pentagon_theorem_witness :
    ∃ (O A B C D E F G H : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧
      dist A O = R ∧ dist B O = R ∧ dist C O = R ∧ dist D O = R ∧ dist E O = R ∧
      Sbtw ℝ H A B ∧ Sbtw ℝ A E F ∧ Sbtw ℝ H E D ∧ Sbtw ℝ F D C ∧
      SameRay ℝ (G -ᵥ B) (C -ᵥ B) ∧ G ≠ B ∧ G ≠ E ∧ B ≠ E ∧ B ≠ C ∧
      SameRay ℝ (O -ᵥ E) (G -ᵥ E) ∧
      line[ℝ, C, E].SOppSide B D ∧
      line[ℝ, B, E].SOppSide O A := by
  let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(4 / 5), 3 / 5]
  let D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(4 / 5), -(3 / 5)]
  let E : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, -(4 / 5)]
  let F : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(4 / 5), -(18 / 5)]
  let G : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(15 / 31), 20 / 31]
  let H : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![19 / 13, -(12 / 13)]
  have hdist : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      dist (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) O = 1 := by
    intro x y hxy
    have hsq : dist (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) O ^ 2 = 1 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [O, dotProduct, Fin.sum_univ_two]
      linarith
    nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))) (y := O)]
  have hsbtw_of : ∀ (P Q S : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      0 < t → t < 1 → P ≠ S → AffineMap.lineMap P S t = Q → Sbtw ℝ P Q S := by
    intro P Q S t ht0 ht1 hne heq
    refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, heq⟩, ?_, ?_⟩
    · intro hQP
      apply hne
      have h1 : (1 - t) • P + t • S = P := by
        conv_rhs => rw [← hQP, ← heq]
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext k; fin_cases k <;> simp <;> ring
      have h2 : t • (S - P) = 0 := by
        rw [smul_sub, sub_eq_zero]
        have h1' : t • S = P - (1 - t) • P := eq_sub_of_add_eq' h1
        rw [h1', sub_smul, one_smul, sub_sub_cancel]
      have h3 : S - P = 0 := (smul_eq_zero.mp h2).resolve_left ht0.ne'
      exact (sub_eq_zero.mp h3).symm
    · intro hQS
      apply hne
      have h1 : (1 - t) • P + t • S = S := by
        conv_rhs => rw [← hQS, ← heq]
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext k; fin_cases k <;> simp <;> ring
      have h2 : (1 - t) • (P - S) = 0 := by
        rw [smul_sub, sub_eq_zero]
        have h1' : (1 - t) • P = S - t • S := eq_sub_of_add_eq h1
        rw [h1', sub_smul, one_smul]
      have h3 : P - S = 0 := (smul_eq_zero.mp h2).resolve_left (by linarith)
      exact sub_eq_zero.mp h3
  have hne_pt : ∀ (P Q : EuclideanSpace ℝ (Fin 2)), (P 0 ≠ Q 0 ∨ P 1 ≠ Q 1) → P ≠ Q := by
    intro P Q h heq
    rcases h with h0 | h1
    · exact h0 (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq)
    · exact h1 (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq)
  refine ⟨O, A, B, C, D, E, F, G, H, 1, by norm_num,
    hdist _ _ (by norm_num), hdist _ _ (by norm_num), hdist _ _ (by norm_num),
    hdist _ _ (by norm_num), hdist _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- `Sbtw ℝ H A B`: `A = lineMap H B (15 / 28)`.
    refine hsbtw_of H A B (15 / 28) (by norm_num) (by norm_num)
      (hne_pt H B (Or.inl (by simp [H, B]; norm_num))) ?_
    ext k; fin_cases k <;> simp [AffineMap.lineMap_apply, H, A, B] <;> norm_num
  · -- `Sbtw ℝ A E F`: `E = lineMap A F (2 / 9)`.
    refine hsbtw_of A E F (2 / 9) (by norm_num) (by norm_num)
      (hne_pt A F (Or.inl (by simp [A, F]; norm_num))) ?_
    ext k; fin_cases k <;> simp [AffineMap.lineMap_apply, A, E, F] <;> norm_num
  · -- `Sbtw ℝ H E D`: `E = lineMap H D (8 / 21)`.
    refine hsbtw_of H E D (8 / 21) (by norm_num) (by norm_num)
      (hne_pt H D (Or.inl (by simp [H, D]; norm_num))) ?_
    ext k; fin_cases k <;> simp [AffineMap.lineMap_apply, H, E, D] <;> norm_num
  · -- `Sbtw ℝ F D C`: `D = lineMap F C (5 / 7)`.
    refine hsbtw_of F D C (5 / 7) (by norm_num) (by norm_num)
      (hne_pt F C (Or.inr (by simp [F, C]; norm_num))) ?_
    ext k; fin_cases k <;> simp [AffineMap.lineMap_apply, F, D, C]
    norm_num
  · -- `SameRay ℝ (G - B) (C - B)`: `31 • (G - B) = 24 • (C - B)`.
    refine Or.inr (Or.inr ⟨31, 24, by norm_num, by norm_num, ?_⟩)
    ext k; fin_cases k <;> simp [G, B, C] <;> norm_num
  · exact hne_pt G B (Or.inl (by simp [G, B]; norm_num))
  · exact hne_pt G E (Or.inl (by simp [G, E]; norm_num))
  · exact hne_pt B E (Or.inr (by simp [B, E]; norm_num))
  · exact hne_pt B C (Or.inl (by simp [B, C]; norm_num))
  · -- `SameRay ℝ (O - E) (G - E)`: `56 • (O - E) = 31 • (G - E)`.
    refine Or.inr (Or.inr ⟨56, 31, by norm_num, by norm_num, ?_⟩)
    ext k; fin_cases k <;> simp [O, G, E] <;> norm_num
  · -- `line[ℝ, C, E].SOppSide B D`
    rw [line_sOppSide_iff_planarCross_mul_neg (hne_pt C E (Or.inl (by simp [C, E]; norm_num)))]
    simp [planarCross_def, B, C, D, E]
    norm_num
  · -- `line[ℝ, B, E].SOppSide O A`
    rw [line_sOppSide_iff_planarCross_mul_neg (hne_pt B E (Or.inr (by simp [B, E]; norm_num)))]
    simp [planarCross_def, O, A, B, E]
    norm_num

end Papers.arxiv_2401_13002
