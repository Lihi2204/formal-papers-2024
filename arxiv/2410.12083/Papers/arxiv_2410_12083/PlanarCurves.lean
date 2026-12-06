module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local Geometry of Cubic Bézier Curves for Planar Graph Drawings

Formalizes all local lemmas of Section 4.2 of `arXiv:2410.12083` (`main.tex` L701–878) for
the canonical edge curve `γ(t) = B t³ + 3 P t (1 - t)` with `P = (1 - k)(1, 1) + k Q`,
`Q = (1 - s)(1, 0) + s (3/2, 1/2)`, `s = b₂ / b₁`:

* `planarEdgeBezier_mem_wedge` (Lemma at `main.tex` L738): `γ(t)` lies in `{x > y > 0}` on `(0, 1)`.
* `planarEdgeBezier_disjoint_of_k_lt` and `planarEdgeBezier_above_of_k_lt` (`\label{changing k}`,
  `main.tex` L763): parallel edge curves with `k₁ > k₂` meet only at endpoints and `γ₂` lies above
  `γ₁`.
* `planarEdgeBezier_disjoint_of_moving_B` and `planarEdgeBezier_above_of_moving_B_uv` / `_xy`
  (`\label{moving B}`, `main.tex` L786): curves with common `k` and endpoint moving along an angle
  in `[π/4, 3π/4]` meet only at `A` and `γ₂` lies above `γ₁`.
* `planarEdgeBezier_angle_ge` and boundary-ray clearance lemmas (Lemma at `main.tex` L809):
  explicit `Ω(1 / d)` angular resolution with universal constant `2 / 5`.
* `planarEdgeBezier_curvature_le_six_sqrt` (Lemma at `main.tex` L833): explicit `O(√b₁)`
  curvature bound `κ(t) ≤ 6 √b₁` for all `b₁ ≥ 4`, `0 ≤ b₂ ≤ b₁`, `k ∈ [0, 1]`, `t ∈ [0, 1]`.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

/-! ### 1. Canonical Planar Edge Curve Definition (`main.tex` L715–718) -/

section PlanarEdgeDef

/-- Intermediate point `Q = (1 - s)(1, 0) + s(3/2, 1/2)` with `s = B 1 / B 0`. -/
@[expose] noncomputable def planarEdgeQ (B : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s := B 1 / B 0
  (1 - s) • mkPt 1 0 + s • mkPt (3 / 2) (1 / 2)

/-- Repeated control point `P = (1 - k)(1, 1) + k Q` (`main.tex` L717). -/
@[expose] noncomputable def planarEdgeP (B : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - k) • mkPt 1 1 + k • planarEdgeQ B

/-- Canonical cubic Bézier edge curve `γ(t) = B t³ + 3 P t² (1 - t) + 3 P t (1 - t)²`
from `A = (0, 0)` to `B` (`main.tex` L715). -/
@[expose, simps] noncomputable def planarEdgeBezier (B : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    CubicBezier where
  p0 := mkPt 0 0
  p1 := planarEdgeP B k
  p2 := planarEdgeP B k
  p3 := B

theorem planarEdgeQ_zero (B : EuclideanSpace ℝ (Fin 2)) :
    planarEdgeQ B 0 = 1 + (B 1 / B 0) / 2 := by
  simp only [planarEdgeQ, PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul]; ring

theorem planarEdgeQ_one (B : EuclideanSpace ℝ (Fin 2)) :
    planarEdgeQ B 1 = (B 1 / B 0) / 2 := by
  simp only [planarEdgeQ, PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul]; ring

theorem planarEdgeP_zero (B : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    planarEdgeP B k 0 = 1 + k * (B 1 / B 0) / 2 := by
  simp only [planarEdgeP, PiLp.add_apply, PiLp.smul_apply, mkPt_zero, smul_eq_mul,
    planarEdgeQ_zero]; ring

theorem planarEdgeP_one (B : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    planarEdgeP B k 1 = 1 - k + k * (B 1 / B 0) / 2 := by
  simp only [planarEdgeP, PiLp.add_apply, PiLp.smul_apply, mkPt_one, smul_eq_mul,
    planarEdgeQ_one]; ring

theorem planarEdgeP_sub_coords (B : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    planarEdgeP B k 0 - planarEdgeP B k 1 = k := by
  rw [planarEdgeP_zero, planarEdgeP_one]; ring

theorem planarEdgeP_add_coords (B : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    planarEdgeP B k 0 + planarEdgeP B k 1 = 2 - k * (1 - B 1 / B 0) := by
  rw [planarEdgeP_zero, planarEdgeP_one]; ring

theorem planarEdgeBezier_eval (B : EuclideanSpace ℝ (Fin 2)) (k t : ℝ) :
    (planarEdgeBezier B k).eval t = (t ^ 3) • B + (3 * t * (1 - t)) • planarEdgeP B k := by
  apply mkPt_ext <;>
    simp only [CubicBezier.eval_coord_zero, CubicBezier.eval_coord_one, planarEdgeBezier,
      PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul] <;> ring

theorem planarEdgeBezier_deriv (B : EuclideanSpace ℝ (Fin 2)) (k t : ℝ) :
    deriv (planarEdgeBezier B k).eval t =
      (3 * t ^ 2) • B + (3 * (1 - 2 * t)) • planarEdgeP B k := by
  rw [CubicBezier.deriv_eval]
  apply mkPt_ext <;>
    simp only [CubicBezier.derivEval_eq, planarEdgeBezier_p0, planarEdgeBezier_p1,
      planarEdgeBezier_p2, planarEdgeBezier_p3, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul] <;> ring

theorem planarEdgeBezier_deriv2 (B : EuclideanSpace ℝ (Fin 2)) (k t : ℝ) :
    deriv (deriv (planarEdgeBezier B k).eval) t =
      (6 * t) • B - (6 : ℝ) • planarEdgeP B k := by
  rw [CubicBezier.deriv_deriv_eval]
  apply mkPt_ext <;>
    simp only [CubicBezier.deriv2Eval_eq, planarEdgeBezier_p0, planarEdgeBezier_p1,
      planarEdgeBezier_p2, planarEdgeBezier_p3, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, mkPt_zero, mkPt_one, smul_eq_mul] <;> ring

/-- Helper: `t ↦ a t³ + 3 c t (1 - t)` is strictly increasing on `[0, 1]` whenever
`0 < c` and `c ≤ a`. -/
theorem cubic_strictMonoOn_Icc {a c : ℝ} (hc : 0 < c) (hca : c ≤ a) :
    StrictMonoOn (fun t : ℝ ↦ a * t ^ 3 + 3 * c * t * (1 - t)) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hdiff : (a * t₂ ^ 3 + 3 * c * t₂ * (1 - t₂)) - (a * t₁ ^ 3 + 3 * c * t₁ * (1 - t₁)) =
      (t₂ - t₁) * ((a - c) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) +
        c * ((1 - t₂) ^ 2 + (1 - t₂) * (1 - t₁) + (1 - t₁) ^ 2)) := by ring
  have h1 : 0 ≤ (a - c) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) := by
    have : 0 ≤ t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 := by nlinarith [ht₁.1, ht₂.1]
    exact mul_nonneg (sub_nonneg.mpr hca) this
  have h2 : 0 < c * ((1 - t₂) ^ 2 + (1 - t₂) * (1 - t₁) + (1 - t₁) ^ 2) := by
    have h1t1 : 0 < 1 - t₁ := by linarith [ht₂.2]
    have h1t2 : 0 ≤ 1 - t₂ := sub_nonneg.mpr ht₂.2
    have hq : 0 < (1 - t₂) ^ 2 + (1 - t₂) * (1 - t₁) + (1 - t₁) ^ 2 := by nlinarith
    exact mul_pos hc hq
  have : 0 < (t₂ - t₁) * ((a - c) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2) +
      c * ((1 - t₂) ^ 2 + (1 - t₂) * (1 - t₁) + (1 - t₁) ^ 2)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  linarith

end PlanarEdgeDef

/-! ### 2. Planarity Lemmas (`main.tex` L738, `\label{changing k}`, `\label{moving B}`) -/

section PlanarEdgePlanarity

/-- **Lemma (`main.tex` L738–740)**:
For `B = (b₁, b₂)` with `0 ≤ b₂ ≤ b₁ - 1` and `k ∈ (0, 1)`, `γ(t)` lies strictly inside the
wedge `{x > y > 0}` for all `t ∈ (0, 1)`. -/
theorem planarEdgeBezier_mem_wedge {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (planarEdgeBezier B k).eval t 1 ∧
      (planarEdgeBezier B k).eval t 1 < (planarEdgeBezier B k).eval t 0 := by
  have hb0 : 0 < B 0 := by linarith
  have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hb2 hb0.le
  have hPy : 0 < planarEdgeP B k 1 := by
    rw [planarEdgeP_one]
    have : 0 ≤ k * (B 1 / B 0) / 2 := by nlinarith [hk.1]
    linarith [hk.2]
  have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have ht3 : 0 < t ^ 3 := pow_pos ht.1 3
  constructor
  · rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : (t ^ 3 * B 0 + 3 * t * (1 - t) * planarEdgeP B k 0) -
        (t ^ 3 * B 1 + 3 * t * (1 - t) * planarEdgeP B k 1) =
        t ^ 3 * (B 0 - B 1) + 3 * t * (1 - t) * k := by
      linear_combination 3 * t * (1 - t) * planarEdgeP_sub_coords B k
    have hpos : 0 < t ^ 3 * (B 0 - B 1) + 3 * t * (1 - t) * k := by nlinarith [hk.1]
    linarith

/-- Strong `(u, v) = (x - y, x + y)` bounding-box containment for `2 ≤ B 1` and `1 ≤ B 0 - B 1`:
on `(0, 1)`, `γ(t)` stays strictly inside both the Port-`R` wedge of `(0, 0)`, the Free-`L` wedge
of `B`, and the `(u, v)`-rectangle between `(0, 0)` and `B`. -/
theorem planarEdgeBezier_uv_bounds {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 2 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1 ∧
      (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1 < B 0 - B 1 ∧
      0 < (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1 ∧
      (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1 < B 0 + B 1 ∧
      0 < (planarEdgeBezier B k).eval t 1 ∧
      (planarEdgeBezier B k).eval t 1 < B 1 := by
  have hb0 : 0 < B 0 := by linarith
  have hs0 : 0 ≤ B 1 / B 0 := div_nonneg (by linarith) hb0.le
  have hs1 : B 1 / B 0 < 1 := (div_lt_one hb0).mpr (by linarith)
  have hu_eq : (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1 =
      (B 0 - B 1) * t ^ 3 + 3 * k * t * (1 - t) := by
    rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 3 * t * (1 - t) * planarEdgeP_sub_coords B k
  have hv_eq : (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1 =
      (B 0 + B 1) * t ^ 3 + 3 * (2 - k * (1 - B 1 / B 0)) * t * (1 - t) := by
    rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 3 * t * (1 - t) * planarEdgeP_add_coords B k
  have hy_eq : (planarEdgeBezier B k).eval t 1 =
      B 1 * t ^ 3 + 3 * planarEdgeP B k 1 * t * (1 - t) := by
    rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hPu : 0 < k ∧ k ≤ B 0 - B 1 := ⟨hk.1, by linarith [hk.2]⟩
  have hPv_pos : 0 < 2 - k * (1 - B 1 / B 0) := by nlinarith [hk.2]
  have hPv_le : 2 - k * (1 - B 1 / B 0) ≤ B 0 + B 1 := by nlinarith [hk.1]
  have hPy_pos : 0 < planarEdgeP B k 1 := by
    rw [planarEdgeP_one]; nlinarith [hk.1, hk.2]
  have hPy_le : planarEdgeP B k 1 ≤ B 1 := by
    rw [planarEdgeP_one]; nlinarith [hk.1, hk.2]
  have hu_mono := cubic_strictMonoOn_Icc hPu.1 hPu.2
  have hv_mono := cubic_strictMonoOn_Icc hPv_pos hPv_le
  have hy_mono := cubic_strictMonoOn_Icc hPy_pos hPy_le
  have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_eq]; simpa using hu_mono (left_mem_Icc.mpr zero_le_one) htIcc ht.1
  · rw [hu_eq]; simpa using hu_mono htIcc (right_mem_Icc.mpr zero_le_one) ht.2
  · rw [hv_eq]; simpa using hv_mono (left_mem_Icc.mpr zero_le_one) htIcc ht.1
  · rw [hv_eq]; simpa using hv_mono htIcc (right_mem_Icc.mpr zero_le_one) ht.2
  · rw [hy_eq]; simpa using hy_mono (left_mem_Icc.mpr zero_le_one) htIcc ht.1
  · rw [hy_eq]; simpa using hy_mono htIcc (right_mem_Icc.mpr zero_le_one) ht.2

theorem planarEdgeBezier_u_strictMonoOn {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb12 : 1 ≤ B 0 - B 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun t ↦ (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1)
      (Icc 0 1) := by
  have heq : (fun t ↦ (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1) =
      fun t ↦ (B 0 - B 1) * t ^ 3 + 3 * k * t * (1 - t) := funext fun t ↦ by
    rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 3 * t * (1 - t) * planarEdgeP_sub_coords B k
  rw [heq]
  exact cubic_strictMonoOn_Icc hk.1 (by linarith [hk.2])

theorem planarEdgeBezier_v_strictMonoOn {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hsum : 2 ≤ B 0 + B 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun t ↦ (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1)
      (Icc 0 1) := by
  have hb0 : 0 < B 0 := by linarith
  have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hb2 hb0.le
  have hs1 : B 1 / B 0 < 1 := (div_lt_one hb0).mpr (by linarith)
  have heq : (fun t ↦ (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1) =
      fun t ↦ (B 0 + B 1) * t ^ 3 + 3 * (2 - k * (1 - B 1 / B 0)) * t * (1 - t) := funext fun t ↦ by
    rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 3 * t * (1 - t) * planarEdgeP_add_coords B k
  rw [heq]
  exact cubic_strictMonoOn_Icc (by nlinarith [hk.2]) (by nlinarith [hk.1])

theorem planarEdgeBezier_isSimple {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb12 : 1 ≤ B 0 - B 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (planarEdgeBezier B k).IsSimple := by
  intro t₁ ht₁ t₂ ht₂ h
  exact (planarEdgeBezier_u_strictMonoOn hb12 hk).injOn ht₁ ht₂ (by rw [h])

/-- **Lemma (`\label{changing k}`, `main.tex` L763–768 — disjointness)**:
Two canonical edge curves with the same endpoints `(0, 0)` and `B` and distinct parameters
`k₁ > k₂` in `(0, 1)` intersect on `[0, 1]` only at the endpoints `t = 0` and `t = 1`. -/
theorem planarEdgeBezier_disjoint_of_k_lt {B : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hk : k₂ < k₁)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (heq : (planarEdgeBezier B k₁).eval t₁ = (planarEdgeBezier B k₂).eval t₂) :
    (t₁ = 0 ∧ t₂ = 0) ∨ (t₁ = 1 ∧ t₂ = 1) := by
  have hb0 : 0 < B 0 := by linarith
  set s := B 1 / B 0
  have hs0 : 0 ≤ s := div_nonneg hb2 hb0.le
  have hs1 : s < 1 := (div_lt_one hb0).mpr (by linarith)
  -- Project onto direction perpendicular to P(k₂) - P(k₁): u_perp(x, y) = (1 - s/2) x + (s/2) y
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (1 - s / 2) * p 0 + (s / 2) * p 1
  have hproj_P : ∀ k : ℝ, proj (planarEdgeP B k) = 1 := fun k ↦ by
    dsimp only [proj]; rw [planarEdgeP_zero, planarEdgeP_one]; ring
  have hproj_B : 1 ≤ proj B := by
    dsimp only [proj, s]
    have hrew : (1 - B 1 / B 0 / 2) * B 0 + B 1 / B 0 / 2 * B 1 =
        (B 0 - B 1) + B 1 / 2 + B 1 ^ 2 / (2 * B 0) := by
      field_simp [hb0.ne']; ring
    rw [hrew]
    have hsq : 0 ≤ B 1 ^ 2 / (2 * B 0) := by positivity
    linarith
  have hproj_eval : ∀ k t : ℝ,
      proj ((planarEdgeBezier B k).eval t) = proj B * t ^ 3 + 3 * 1 * t * (1 - t) := fun k t ↦ by
    dsimp only [proj]
    rw [planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination 3 * t * (1 - t) * hproj_P k
  have hmono := cubic_strictMonoOn_Icc (a := proj B) (c := 1) zero_lt_one hproj_B
  have ht_eq : t₁ = t₂ := by
    have h1 := congrArg proj heq
    rw [hproj_eval k₁ t₁, hproj_eval k₂ t₂] at h1
    exact hmono.injOn ht₁ ht₂ h1
  subst ht_eq
  have hy := congrArg (fun p ↦ p 1) heq
  rw [planarEdgeBezier_eval, planarEdgeBezier_eval] at hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarEdgeP_one] at hy
  have hfac : 3 * t₁ * (1 - t₁) * (k₁ - k₂) * (1 - s / 2) = 0 := by linarith
  have hne1 : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hk.ne'
  have hne2 : 1 - s / 2 ≠ 0 := by linarith
  have ht10 : t₁ * (1 - t₁) = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · have : 3 * (t₁ * (1 - t₁)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      · exact absurd h1b hne1
    · exact absurd h2 hne2
  rcases mul_eq_zero.mp ht10 with h0 | h1
  · exact Or.inl ⟨h0, h0⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Exact difference in `u = x - y` coordinates between two canonical planar edge curves at the
same parameter `t`. -/
private lemma planarEdgeBezier_u_sub_eq (B C : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ t : ℝ) :
    ((planarEdgeBezier B k₁).eval t 0 - (planarEdgeBezier B k₁).eval t 1) -
      ((planarEdgeBezier C k₂).eval t 0 - (planarEdgeBezier C k₂).eval t 1) =
    t ^ 3 * ((B 0 - B 1) - (C 0 - C 1)) + 3 * t * (1 - t) * (k₁ - k₂) := by
  rw [planarEdgeBezier_eval, planarEdgeBezier_eval]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination 3 * t * (1 - t) * planarEdgeP_sub_coords B k₁ -
    3 * t * (1 - t) * planarEdgeP_sub_coords C k₂

/-- **Lemma (`\label{changing k}`, `main.tex` L763–768 — ordering in `(u, v)`)**:
When `k₂ < k₁` and `2 ≤ B 0 + B 1`, at any matching `u = x - y` coordinate on `(0, 1)`,
`γ₂` has strictly larger `v = x + y` coordinate than `γ₁`. -/
theorem planarEdgeBezier_above_of_k_lt_uv {B : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hsum : 2 ≤ B 0 + B 1)
    (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1) (hk : k₂ < k₁)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1)
    (hu : (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1 =
      (planarEdgeBezier B k₂).eval t₂ 0 - (planarEdgeBezier B k₂).eval t₂ 1) :
    (planarEdgeBezier B k₁).eval t₁ 0 + (planarEdgeBezier B k₁).eval t₁ 1 <
      (planarEdgeBezier B k₂).eval t₂ 0 + (planarEdgeBezier B k₂).eval t₂ 1 := by
  have hb0 : 0 < B 0 := by linarith
  have hs1 : B 1 / B 0 < 1 := (div_lt_one hb0).mpr (by linarith)
  have hu_lt : (planarEdgeBezier B k₂).eval t₁ 0 - (planarEdgeBezier B k₂).eval t₁ 1 <
      (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1 := by
    have hdiff := planarEdgeBezier_u_sub_eq B B k₁ k₂ t₁
    have hpos : 0 < 3 * t₁ * (1 - t₁) * (k₁ - k₂) :=
      mul_pos (mul_pos (mul_pos (by norm_num) ht₁.1) (sub_pos.mpr ht₁.2)) (sub_pos.mpr hk)
    linarith
  have ht_lt : t₁ < t₂ := by
    by_contra hle
    push Not at hle
    have hmono := (planarEdgeBezier_u_strictMonoOn hb12 hk₂).monotoneOn
      ⟨ht₂.1.le, ht₂.2.le⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hle
    linarith
  have hv1 : (planarEdgeBezier B k₁).eval t₁ 0 + (planarEdgeBezier B k₁).eval t₁ 1 <
      (planarEdgeBezier B k₂).eval t₁ 0 + (planarEdgeBezier B k₂).eval t₁ 1 := by
    rw [planarEdgeBezier_eval, planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : ((t₁ ^ 3 * B 0 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₂ 0) +
        (t₁ ^ 3 * B 1 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₂ 1)) -
        ((t₁ ^ 3 * B 0 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₁ 0) +
        (t₁ ^ 3 * B 1 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₁ 1)) =
        3 * t₁ * (1 - t₁) * (k₁ - k₂) * (1 - B 1 / B 0) := by
      linear_combination 3 * t₁ * (1 - t₁) * planarEdgeP_add_coords B k₂ -
        3 * t₁ * (1 - t₁) * planarEdgeP_add_coords B k₁
    have hpos : 0 < 3 * t₁ * (1 - t₁) * (k₁ - k₂) * (1 - B 1 / B 0) := by
      have : 0 < 1 - B 1 / B 0 := sub_pos.mpr hs1
      have : 0 < 1 - t₁ := sub_pos.mpr ht₁.2
      have : 0 < k₁ - k₂ := sub_pos.mpr hk
      have := ht₁.1
      positivity
    linarith
  have hv2 := planarEdgeBezier_v_strictMonoOn hb2 hb12 hsum hk₂
    ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ ht_lt
  linarith

/-- **Lemma (`\label{changing k}`, `main.tex` L763–768 — vertical ordering)**:
When `k₂ < k₁` and `2 ≤ B 0 + B 1`, at any matching `x`-coordinate on `(0, 1)`, `γ₂` lies strictly
above `γ₁` (`y₂ > y₁`). -/
theorem planarEdgeBezier_above_of_k_lt {B : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hsum : 2 ≤ B 0 + B 1)
    (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1) (hk : k₂ < k₁)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1)
    (hx : (planarEdgeBezier B k₁).eval t₁ 0 = (planarEdgeBezier B k₂).eval t₂ 0) :
    (planarEdgeBezier B k₁).eval t₁ 1 < (planarEdgeBezier B k₂).eval t₂ 1 := by
  by_contra hle
  push Not at hle
  have hb0 : 0 < B 0 := by linarith
  have hs1 : B 1 / B 0 < 1 := (div_lt_one hb0).mpr (by linarith)
  have hu_lt : (planarEdgeBezier B k₂).eval t₁ 0 - (planarEdgeBezier B k₂).eval t₁ 1 <
      (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1 := by
    have hdiff := planarEdgeBezier_u_sub_eq B B k₁ k₂ t₁
    have hpos : 0 < 3 * t₁ * (1 - t₁) * (k₁ - k₂) :=
      mul_pos (mul_pos (mul_pos (by norm_num) ht₁.1) (sub_pos.mpr ht₁.2)) (sub_pos.mpr hk)
    linarith
  have hv_lt : (planarEdgeBezier B k₁).eval t₁ 0 + (planarEdgeBezier B k₁).eval t₁ 1 <
      (planarEdgeBezier B k₂).eval t₁ 0 + (planarEdgeBezier B k₂).eval t₁ 1 := by
    rw [planarEdgeBezier_eval, planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : ((t₁ ^ 3 * B 0 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₂ 0) +
        (t₁ ^ 3 * B 1 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₂ 1)) -
        ((t₁ ^ 3 * B 0 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₁ 0) +
        (t₁ ^ 3 * B 1 + 3 * t₁ * (1 - t₁) * planarEdgeP B k₁ 1)) =
        3 * t₁ * (1 - t₁) * (k₁ - k₂) * (1 - B 1 / B 0) := by
      linear_combination 3 * t₁ * (1 - t₁) * planarEdgeP_add_coords B k₂ -
        3 * t₁ * (1 - t₁) * planarEdgeP_add_coords B k₁
    have hpos : 0 < 3 * t₁ * (1 - t₁) * (k₁ - k₂) * (1 - B 1 / B 0) := by
      have : 0 < 1 - B 1 / B 0 := sub_pos.mpr hs1
      have : 0 < 1 - t₁ := sub_pos.mpr ht₁.2
      have : 0 < k₁ - k₂ := sub_pos.mpr hk
      have := ht₁.1
      positivity
    linarith
  have hu2 : (planarEdgeBezier B k₂).eval t₁ 0 - (planarEdgeBezier B k₂).eval t₁ 1 <
      (planarEdgeBezier B k₂).eval t₂ 0 - (planarEdgeBezier B k₂).eval t₂ 1 := by linarith
  have hv2 : (planarEdgeBezier B k₂).eval t₂ 0 + (planarEdgeBezier B k₂).eval t₂ 1 <
      (planarEdgeBezier B k₂).eval t₁ 0 + (planarEdgeBezier B k₂).eval t₁ 1 := by linarith
  have ht_lt : t₁ < t₂ := by
    by_contra hge; push Not at hge
    have := (planarEdgeBezier_u_strictMonoOn hb12 hk₂).monotoneOn
      ⟨ht₂.1.le, ht₂.2.le⟩ ⟨ht₁.1.le, ht₁.2.le⟩ hge
    linarith
  have ht_gt : t₂ < t₁ := by
    by_contra hge; push Not at hge
    have := (planarEdgeBezier_v_strictMonoOn hb2 hb12 hsum hk₂).monotoneOn
      ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ hge
    linarith
  linarith

/-- Helper: when `C - B` makes angle in `[π/4, 3π/4]` (i.e. `C 0 - C 1 ≤ B 0 - B 1` and
`B 0 + B 1 ≤ C 0 + C 1`), the slope `s = y / x` increases: `B 1 / B 0 ≤ C 1 / C 0`. -/
theorem slope_le_of_moving_B {B C : EuclideanSpace ℝ (Fin 2)}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hc2 : 0 ≤ C 1) (hc12 : 1 ≤ C 0 - C 1)
    (hu_le : C 0 - C 1 ≤ B 0 - B 1) (hv_le : B 0 + B 1 ≤ C 0 + C 1) :
    B 1 / B 0 ≤ C 1 / C 0 := by
  have hb0 : 0 < B 0 := by linarith
  have hc0 : 0 < C 0 := by linarith
  rw [div_le_div_iff₀ hb0 hc0]
  have hid : 2 * (C 1 * B 0 - B 1 * C 0) =
      (C 0 + C 1) * (B 0 - B 1) - (C 0 - C 1) * (B 0 + B 1) := by ring
  have h1 : (C 0 - C 1) * (B 0 + B 1) ≤ (B 0 - B 1) * (C 0 + C 1) := by nlinarith
  linarith

private lemma planarEdgeBezier_u_sub_moving_B (B C : EuclideanSpace ℝ (Fin 2)) (k t : ℝ) :
    ((planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1) -
      ((planarEdgeBezier C k).eval t 0 - (planarEdgeBezier C k).eval t 1) =
      t ^ 3 * ((B 0 - B 1) - (C 0 - C 1)) := by
  rw [planarEdgeBezier_eval, planarEdgeBezier_eval]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination 3 * t * (1 - t) * planarEdgeP_sub_coords B k -
    3 * t * (1 - t) * planarEdgeP_sub_coords C k

private lemma planarEdgeBezier_v_sub_moving_B (B C : EuclideanSpace ℝ (Fin 2)) (k t : ℝ) :
    ((planarEdgeBezier C k).eval t 0 + (planarEdgeBezier C k).eval t 1) -
      ((planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1) =
      t ^ 3 * ((C 0 + C 1) - (B 0 + B 1)) +
        3 * t * (1 - t) * k * (C 1 / C 0 - B 1 / B 0) := by
  rw [planarEdgeBezier_eval, planarEdgeBezier_eval]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination 3 * t * (1 - t) * planarEdgeP_add_coords C k -
    3 * t * (1 - t) * planarEdgeP_add_coords B k

/-- **Lemma (`\label{moving B}`, `main.tex` L786–791 — disjointness)**:
Two canonical edge curves with the same `k ∈ (0, 1)` and distinct endpoints `B ≠ C` such that
`C - B` makes an angle in `[π/4, 3π/4]` (i.e. `C 0 - C 1 ≤ B 0 - B 1` and `B 0 + B 1 ≤ C 0 + C 1`)
intersect on `[0, 1]` only at `A = (0, 0)` (`t₁ = t₂ = 0`). -/
theorem planarEdgeBezier_disjoint_of_moving_B {B C : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1)
    (hc2 : 0 ≤ C 1) (hc12 : 1 ≤ C 0 - C 1) (hc_sum : 2 ≤ C 0 + C 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (hBC : B ≠ C)
    (hu_le : C 0 - C 1 ≤ B 0 - B 1) (hv_le : B 0 + B 1 ≤ C 0 + C 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1)
    (heq : (planarEdgeBezier B k).eval t₁ = (planarEdgeBezier C k).eval t₂) :
    t₁ = 0 ∧ t₂ = 0 := by
  have hs_le := slope_le_of_moving_B hb2 hb12 hc2 hc12 hu_le hv_le
  have hstrict : C 0 - C 1 < B 0 - B 1 ∨ B 0 + B 1 < C 0 + C 1 := by
    by_contra hneither
    push Not at hneither
    apply hBC
    apply mkPt_ext <;> linarith
  have hdu := planarEdgeBezier_u_sub_moving_B B C k t₁
  have hdv := planarEdgeBezier_v_sub_moving_B B C k t₁
  have h2_nn : 0 ≤ 3 * t₁ * (1 - t₁) * k * (C 1 / C 0 - B 1 / B 0) := by
    have := ht₁.1; have := sub_nonneg.mpr ht₁.2; have := hk.1; have := sub_nonneg.mpr hs_le
    positivity
  have hu_at_t1 : (planarEdgeBezier C k).eval t₁ 0 - (planarEdgeBezier C k).eval t₁ 1 ≤
      (planarEdgeBezier B k).eval t₁ 0 - (planarEdgeBezier B k).eval t₁ 1 := by
    have : 0 ≤ t₁ ^ 3 * ((B 0 - B 1) - (C 0 - C 1)) :=
      mul_nonneg (pow_nonneg ht₁.1 3) (sub_nonneg.mpr hu_le)
    linarith
  have hv_at_t1 : (planarEdgeBezier B k).eval t₁ 0 + (planarEdgeBezier B k).eval t₁ 1 ≤
      (planarEdgeBezier C k).eval t₁ 0 + (planarEdgeBezier C k).eval t₁ 1 := by
    have : 0 ≤ t₁ ^ 3 * ((C 0 + C 1) - (B 0 + B 1)) :=
      mul_nonneg (pow_nonneg ht₁.1 3) (sub_nonneg.mpr hv_le)
    linarith
  have hu_eq : (planarEdgeBezier B k).eval t₁ 0 - (planarEdgeBezier B k).eval t₁ 1 =
      (planarEdgeBezier C k).eval t₂ 0 - (planarEdgeBezier C k).eval t₂ 1 := by rw [heq]
  have hv_eq : (planarEdgeBezier B k).eval t₁ 0 + (planarEdgeBezier B k).eval t₁ 1 =
      (planarEdgeBezier C k).eval t₂ 0 + (planarEdgeBezier C k).eval t₂ 1 := by rw [heq]
  have ht1_le : t₁ ≤ t₂ := by
    by_contra hgt; push Not at hgt
    have := planarEdgeBezier_u_strictMonoOn hc12 hk ht₂ ht₁ hgt
    linarith
  have ht2_le : t₂ ≤ t₁ := by
    by_contra hgt; push Not at hgt
    have := planarEdgeBezier_v_strictMonoOn hc2 hc12 hc_sum hk ht₁ ht₂ hgt
    linarith
  have ht_eq : t₁ = t₂ := le_antisymm ht1_le ht2_le
  subst ht_eq
  by_contra hne0
  have ht_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (fun h ↦ hne0 ⟨h.symm, h.symm⟩)
  have ht3 : 0 < t₁ ^ 3 := pow_pos ht_pos 3
  rcases hstrict with hu_lt | hv_lt <;> nlinarith

/-- **Lemma (`\label{moving B}`, `main.tex` L786–791 — ordering in `(u, v)`)**:
Under the hypotheses of `\label{moving B}`, at any matching `u = x - y` coordinate on `(0, 1]`,
`γ₂` has strictly larger `v = x + y` coordinate than `γ₁`. -/
theorem planarEdgeBezier_above_of_moving_B_uv {B C : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1)
    (hc2 : 0 ≤ C 1) (hc12 : 1 ≤ C 0 - C 1) (hc_sum : 2 ≤ C 0 + C 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (hBC : B ≠ C)
    (hu_le : C 0 - C 1 ≤ B 0 - B 1) (hv_le : B 0 + B 1 ≤ C 0 + C 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioc (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioc (0 : ℝ) 1)
    (hu : (planarEdgeBezier B k).eval t₁ 0 - (planarEdgeBezier B k).eval t₁ 1 =
      (planarEdgeBezier C k).eval t₂ 0 - (planarEdgeBezier C k).eval t₂ 1) :
    (planarEdgeBezier B k).eval t₁ 0 + (planarEdgeBezier B k).eval t₁ 1 <
      (planarEdgeBezier C k).eval t₂ 0 + (planarEdgeBezier C k).eval t₂ 1 := by
  by_contra hle
  push Not at hle
  have hs_le := slope_le_of_moving_B hb2 hb12 hc2 hc12 hu_le hv_le
  have hstrict : C 0 - C 1 < B 0 - B 1 ∨ B 0 + B 1 < C 0 + C 1 := by
    by_contra hneither; push Not at hneither; apply hBC; apply mkPt_ext <;> linarith
  have hdu := planarEdgeBezier_u_sub_moving_B B C k t₁
  have hdv := planarEdgeBezier_v_sub_moving_B B C k t₁
  have ht3 : 0 < t₁ ^ 3 := pow_pos ht₁.1 3
  have h2_nn : 0 ≤ 3 * t₁ * (1 - t₁) * k * (C 1 / C 0 - B 1 / B 0) := by
    have := ht₁.1.le; have := sub_nonneg.mpr ht₁.2; have := hk.1; have := sub_nonneg.mpr hs_le
    positivity
  have hu_at_t1 : (planarEdgeBezier C k).eval t₁ 0 - (planarEdgeBezier C k).eval t₁ 1 ≤
      (planarEdgeBezier B k).eval t₁ 0 - (planarEdgeBezier B k).eval t₁ 1 := by nlinarith
  have hv_at_t1 : (planarEdgeBezier B k).eval t₁ 0 + (planarEdgeBezier B k).eval t₁ 1 ≤
      (planarEdgeBezier C k).eval t₁ 0 + (planarEdgeBezier C k).eval t₁ 1 := by nlinarith
  have ht1_le : t₁ ≤ t₂ := by
    by_contra hgt; push Not at hgt
    have := planarEdgeBezier_u_strictMonoOn hc12 hk ⟨ht₂.1.le, ht₂.2⟩ ⟨ht₁.1.le, ht₁.2⟩ hgt
    linarith
  have ht2_le : t₂ ≤ t₁ := by
    by_contra hgt; push Not at hgt
    have := planarEdgeBezier_v_strictMonoOn hc2 hc12 hc_sum hk
      ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ hgt
    linarith
  have ht_eq : t₁ = t₂ := le_antisymm ht1_le ht2_le
  subst ht_eq
  rcases hstrict with hu_lt | hv_lt <;> nlinarith

/-- **Lemma (`\label{moving B}`, `main.tex` L786–791 — vertical ordering)**:
Under the hypotheses of `\label{moving B}`, at any matching `x`-coordinate on `(0, 1]`,
`γ₂` lies strictly above `γ₁` (`y₂ > y₁`). -/
theorem planarEdgeBezier_above_of_moving_B_xy {B C : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1)
    (hc2 : 0 ≤ C 1) (hc12 : 1 ≤ C 0 - C 1) (hc_sum : 2 ≤ C 0 + C 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (hBC : B ≠ C)
    (hu_le : C 0 - C 1 ≤ B 0 - B 1) (hv_le : B 0 + B 1 ≤ C 0 + C 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioc (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioc (0 : ℝ) 1)
    (hx : (planarEdgeBezier B k).eval t₁ 0 = (planarEdgeBezier C k).eval t₂ 0) :
    (planarEdgeBezier B k).eval t₁ 1 < (planarEdgeBezier C k).eval t₂ 1 := by
  by_contra hle
  push Not at hle
  have hs_le := slope_le_of_moving_B hb2 hb12 hc2 hc12 hu_le hv_le
  have hstrict : C 0 - C 1 < B 0 - B 1 ∨ B 0 + B 1 < C 0 + C 1 := by
    by_contra hneither; push Not at hneither; apply hBC; apply mkPt_ext <;> linarith
  have hdu := planarEdgeBezier_u_sub_moving_B B C k t₁
  have hdv := planarEdgeBezier_v_sub_moving_B B C k t₁
  have ht3 : 0 < t₁ ^ 3 := pow_pos ht₁.1 3
  have h2_nn : 0 ≤ 3 * t₁ * (1 - t₁) * k * (C 1 / C 0 - B 1 / B 0) := by
    have := ht₁.1.le; have := sub_nonneg.mpr ht₁.2; have := hk.1; have := sub_nonneg.mpr hs_le
    positivity
  have hu2 : (planarEdgeBezier C k).eval t₁ 0 - (planarEdgeBezier C k).eval t₁ 1 ≤
      (planarEdgeBezier C k).eval t₂ 0 - (planarEdgeBezier C k).eval t₂ 1 := by nlinarith
  have hv2 : (planarEdgeBezier C k).eval t₂ 0 + (planarEdgeBezier C k).eval t₂ 1 ≤
      (planarEdgeBezier C k).eval t₁ 0 + (planarEdgeBezier C k).eval t₁ 1 := by nlinarith
  have ht1_le : t₁ ≤ t₂ := by
    by_contra hgt; push Not at hgt
    have := planarEdgeBezier_u_strictMonoOn hc12 hk ⟨ht₂.1.le, ht₂.2⟩ ⟨ht₁.1.le, ht₁.2⟩ hgt
    linarith
  have ht2_le : t₂ ≤ t₁ := by
    by_contra hgt; push Not at hgt
    have := planarEdgeBezier_v_strictMonoOn hc2 hc12 hc_sum hk
      ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ hgt
    linarith
  have ht_eq : t₁ = t₂ := le_antisymm ht1_le ht2_le
  subst ht_eq
  rcases hstrict with hu_lt | hv_lt <;> nlinarith

/-- Combined same-region ordering and disjointness (`main.tex` L796): when `k₂ < k₁` and
`B ≠ C` with `C - B` in angle `[π/4, 3π/4]`, the upper curve `γ(C, k₂)` lies strictly above the
lower curve `γ(B, k₁)` in `(u, v)` and they intersect on `[0, 1]` only at `t₁ = t₂ = 0`. -/
theorem planarEdgeBezier_above_and_disjoint_uv {B C : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℝ}
    (hb2 : 0 ≤ B 1) (hb12 : 1 ≤ B 0 - B 1) (hb_sum : 2 ≤ B 0 + B 1)
    (hc2 : 0 ≤ C 1) (hc12 : 1 ≤ C 0 - C 1) (hc_sum : 2 ≤ C 0 + C 1)
    (hk₁ : k₁ ∈ Ioo (0 : ℝ) 1) (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1) (hk : k₂ < k₁) (hBC : B ≠ C)
    (hu_le : C 0 - C 1 ≤ B 0 - B 1) (hv_le : B 0 + B 1 ≤ C 0 + C 1)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioc (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioc (0 : ℝ) 1)
    (hu : (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1 =
      (planarEdgeBezier C k₂).eval t₂ 0 - (planarEdgeBezier C k₂).eval t₂ 1) :
    (planarEdgeBezier B k₁).eval t₁ 0 + (planarEdgeBezier B k₁).eval t₁ 1 <
      (planarEdgeBezier C k₂).eval t₂ 0 + (planarEdgeBezier C k₂).eval t₂ 1 := by
  -- Use intermediate curve γ_mid = planarEdgeBezier B k₂, which has u-range [0, B 0 - B 1]
  -- Wait: u(γ₁(t₁)) ∈ (0, B 0 - B 1], so by IVT on strictly increasing u(γ_mid), there is
  -- t_mid ∈ (0, 1] with u(γ_mid(t_mid)) = u(γ₁(t₁)) = u(γ₂(t₂))!
  set u₀ := (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1
  have hu_pos : 0 < u₀ := by
    have h0 := planarEdgeBezier_u_strictMonoOn hb12 hk₁
      (left_mem_Icc.mpr zero_le_one) ⟨ht₁.1.le, ht₁.2⟩ ht₁.1
    dsimp only at h0
    rw [CubicBezier.eval_zero] at h0
    simp only [planarEdgeBezier, mkPt_zero, mkPt_one, sub_self] at h0
    exact h0
  have hu_le_B : u₀ ≤ B 0 - B 1 := by
    have h1 := (planarEdgeBezier_u_strictMonoOn hb12 hk₁).monotoneOn
      ⟨ht₁.1.le, ht₁.2⟩ (right_mem_Icc.mpr zero_le_one) ht₁.2
    dsimp only at h1
    rw [CubicBezier.eval_one] at h1
    exact h1
  let f : ℝ → ℝ := fun t ↦ (planarEdgeBezier B k₂).eval t 0 - (planarEdgeBezier B k₂).eval t 1
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact ((PiLp.continuous_apply 2 _ 0).comp (planarEdgeBezier B k₂).continuous_eval).sub
      ((PiLp.continuous_apply 2 _ 1).comp (planarEdgeBezier B k₂).continuous_eval)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [CubicBezier.eval_zero]; simp [planarEdgeBezier]
  have hf1 : f 1 = B 0 - B 1 := by
    dsimp only [f]; rw [CubicBezier.eval_one]; rfl
  have hu_mem : u₀ ∈ Icc (f 0) (f 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t_m, ht_m, hfm⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont hu_mem
  have htm_pos : 0 < t_m := by
    by_contra h0; push Not at h0
    have : t_m = 0 := le_antisymm h0 ht_m.1
    rw [this, hf0] at hfm; linarith
  have hv_upper : (planarEdgeBezier B k₂).eval t_m 0 + (planarEdgeBezier B k₂).eval t_m 1 <
      (planarEdgeBezier C k₂).eval t₂ 0 + (planarEdgeBezier C k₂).eval t₂ 1 :=
    planarEdgeBezier_above_of_moving_B_uv hb2 hb12 hc2 hc12 hc_sum hk₂ hBC hu_le hv_le
      ⟨htm_pos, ht_m.2⟩ ht₂ (by dsimp [f] at hfm; linarith)
  by_cases ht1_eq1 : t₁ = 1
  · subst ht1_eq1
    have htm_eq1 : t_m = 1 := by
      have hu1 : u₀ = B 0 - B 1 := by
        dsimp only [u₀]; rw [CubicBezier.eval_one]; rfl
      have hfm1 : f t_m = f 1 := by rw [hfm, hu1, hf1]
      exact (planarEdgeBezier_u_strictMonoOn hb12 hk₂).injOn ht_m (right_mem_Icc.mpr zero_le_one)
        hfm1
    subst htm_eq1
    rw [CubicBezier.eval_one] at hv_upper ⊢
    exact hv_upper
  · have ht1_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 ht1_eq1
    have htm_lt1 : t_m < 1 := by
      by_contra hge; push Not at hge
      have htm1 : t_m = 1 := le_antisymm ht_m.2 hge
      rw [htm1, hf1] at hfm
      have hlt := planarEdgeBezier_u_strictMonoOn hb12 hk₁
        ⟨ht₁.1.le, ht₁.2⟩ (right_mem_Icc.mpr zero_le_one) ht1_lt1
      dsimp only at hlt
      rw [CubicBezier.eval_one] at hlt
      change u₀ < B 0 - B 1 at hlt
      linarith
    have hv_lower := planarEdgeBezier_above_of_k_lt_uv hb2 hb12 hb_sum hk₂ hk
      ⟨ht₁.1, ht1_lt1⟩ ⟨htm_pos, htm_lt1⟩ hfm.symm
    linarith

/-- Whenever `2 ≤ B 1` and `B 1 ≤ B 0` and `k ∈ [0, 1]`, the `y`-coordinate of
`planarEdgeBezier B k` stays strictly below `B 1` on `(0, 1)`. -/
theorem planarEdgeBezier_y_lt_B1 {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 2 ≤ B 1) (hb12 : B 1 ≤ B 0) (hk : k ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (planarEdgeBezier B k).eval t 1 < B 1 := by
  have hb0 : 0 < B 0 := by linarith
  have hs1 : B 1 / B 0 ≤ 1 := (div_le_one hb0).mpr hb12
  have hPy_le : planarEdgeP B k 1 ≤ 1 := by
    rw [planarEdgeP_one]; nlinarith [hk.1, hk.2]
  rw [planarEdgeBezier_eval]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : B 1 - (B 1 * t ^ 3 + 3 * t * (1 - t) * planarEdgeP B k 1) =
      (1 - t) * (B 1 * (1 + t + t ^ 2) - 3 * t * planarEdgeP B k 1) := by ring
  have h2 : 0 < B 1 * (1 + t + t ^ 2) - 3 * t * planarEdgeP B k 1 := by
    have hq : 2 * (1 + t + t ^ 2) - 3 * t = 2 * (t - 1 / 4) ^ 2 + 15 / 8 := by ring
    nlinarith [sq_nonneg (t - 1 / 4), ht.1, ht.2]
  have h3 : 0 < (1 - t) * (B 1 * (1 + t + t ^ 2) - 3 * t * planarEdgeP B k 1) :=
    mul_pos (sub_pos.mpr ht.2) h2
  linarith

/-- **Upper-Left Target Separation** (extending `\label{moving B}` to the entire cone `(π/4, π)`
whenever `B 1 + 1 ≤ C 1` and `u(C) < u(B)`): for `t₁, t₂ ∈ (0, 1]` with equal `u = x - y`
coordinates, `γ(C, k₂)` lies strictly above `γ(B, k₁)` in `y` (and hence in `v = x + y`). -/
theorem planarEdgeBezier_above_of_upperLeft_B {B C : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℝ}
    (hb2 : 0 ≤ B 1) (hb_u : 4 ≤ B 0 - B 1) (hc_u : 4 ≤ C 0 - C 1)
    (hy_inc : B 1 + 1 ≤ C 1) (hu_dec : C 0 - C 1 < B 0 - B 1)
    (hk₁ : k₁ ∈ Ioo (0 : ℝ) 1) (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1) (hk : k₂ ≤ k₁)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioc (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioc (0 : ℝ) 1)
    (hu_eq : (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1 =
      (planarEdgeBezier C k₂).eval t₂ 0 - (planarEdgeBezier C k₂).eval t₂ 1) :
    (planarEdgeBezier B k₁).eval t₁ 1 < (planarEdgeBezier C k₂).eval t₂ 1 ∧
      (planarEdgeBezier B k₁).eval t₁ 0 + (planarEdgeBezier B k₁).eval t₁ 1 <
        (planarEdgeBezier C k₂).eval t₂ 0 + (planarEdgeBezier C k₂).eval t₂ 1 := by
  have hb0 : 0 < B 0 := by linarith
  have hc2 : 0 < C 1 := by linarith
  have hc0 : 0 < C 0 := by linarith
  have hlt_u : (planarEdgeBezier C k₂).eval t₁ 0 - (planarEdgeBezier C k₂).eval t₁ 1 <
      (planarEdgeBezier B k₁).eval t₁ 0 - (planarEdgeBezier B k₁).eval t₁ 1 := by
    have hdiff := planarEdgeBezier_u_sub_eq B C k₁ k₂ t₁
    have ht1_pos : 0 < t₁ ^ 3 := pow_pos ht₁.1 3
    have hrem : 0 ≤ 3 * t₁ * (1 - t₁) * (k₁ - k₂) := by
      have h1 : 0 < t₁ := ht₁.1
      have h2 : 0 ≤ 1 - t₁ := sub_nonneg.mpr ht₁.2
      have h3 : 0 ≤ k₁ - k₂ := sub_nonneg.mpr hk
      positivity
    nlinarith only [hdiff, ht1_pos, hu_dec, hrem]
  have ht_lt : t₁ < t₂ := by
    by_contra hge; push Not at hge
    have hmono := planarEdgeBezier_u_strictMonoOn (by linarith : 1 ≤ C 0 - C 1) hk₂
    have hle : (planarEdgeBezier C k₂).eval t₂ 0 - (planarEdgeBezier C k₂).eval t₂ 1 ≤
        (planarEdgeBezier C k₂).eval t₁ 0 - (planarEdgeBezier C k₂).eval t₁ 1 :=
      hmono.monotoneOn ⟨ht₂.1.le, ht₂.2⟩ ⟨ht₁.1.le, ht₁.2⟩ hge
    linarith
  have hs_lt : B 1 / B 0 < C 1 / C 0 := by
    rw [div_lt_div_iff₀ hb0 hc0]
    nlinarith
  have hPy_le : planarEdgeP B k₁ 1 ≤ planarEdgeP C k₂ 1 := by
    rw [planarEdgeP_one, planarEdgeP_one]
    have hs1 : B 1 / B 0 ≤ 1 := (div_le_one hb0).mpr (by linarith)
    nlinarith [hk₁.1, hk₁.2, hk₂.1, hk₂.2]
  have hPy_pos : 0 < planarEdgeP B k₁ 1 := by
    rw [planarEdgeP_one]
    have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hb2 hb0.le
    nlinarith [hk₁.1, hk₁.2]
  have hPy_le1 : planarEdgeP B k₁ 1 ≤ 1 := by
    rw [planarEdgeP_one]
    have hs1 : B 1 / B 0 ≤ 1 := (div_le_one hb0).mpr (by linarith)
    nlinarith [hk₁.1, hk₁.2]
  have hy_lt : (planarEdgeBezier B k₁).eval t₁ 1 < (planarEdgeBezier C k₂).eval t₂ 1 := by
    rw [planarEdgeBezier_eval, planarEdgeBezier_eval]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hpow_lt : t₁ ^ 3 < t₂ ^ 3 := pow_lt_pow_left₀ ht_lt ht₁.1.le (by decide)
    have h1 : B 1 * t₁ ^ 3 ≤ B 1 * t₂ ^ 3 := mul_le_mul_of_nonneg_left hpow_lt.le hb2
    have h2 : 3 * t₂ * (1 - t₂) * planarEdgeP B k₁ 1 ≤
        3 * t₂ * (1 - t₂) * planarEdgeP C k₂ 1 := by
      have hfac : 0 ≤ 3 * t₂ * (1 - t₂) := by nlinarith [ht₂.1, ht₂.2]
      exact mul_le_mul_of_nonneg_left hPy_le hfac
    by_cases ht2_half : t₂ ≤ 1 / 2
    · have hprod : t₁ * (1 - t₁) < t₂ * (1 - t₂) := by
        have : t₂ * (1 - t₂) - t₁ * (1 - t₁) = (t₂ - t₁) * (1 - t₁ - t₂) := by ring
        nlinarith [ht₁.1]
      have ht2_cube : 0 < t₂ ^ 3 := pow_pos ht₂.1 3
      nlinarith
    · push Not at ht2_half
      have hdiff_prod : t₁ * (1 - t₁) - t₂ * (1 - t₂) ≤ (t₂ - 1 / 2) ^ 2 := by
        have : (t₂ - 1 / 2) ^ 2 - (t₁ * (1 - t₁) - t₂ * (1 - t₂)) = (t₁ - 1 / 2) ^ 2 := by ring
        nlinarith [sq_nonneg (t₁ - 1 / 2)]
      have hmagic : t₂ ^ 3 - 3 * (t₂ - 1 / 2) ^ 2 = (t₂ - 1) ^ 3 + 1 / 4 := by ring
      have hneg_cube : -(1 / 8 : ℝ) ≤ (t₂ - 1) ^ 3 := by
        have hle : -(1 / 2 : ℝ) ≤ t₂ - 1 := by linarith
        have hnonpos : t₂ - 1 ≤ 0 := by linarith [ht₂.2]
        have h1' : (t₂ - 1) ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
      have hpos_core : 1 / 8 ≤ t₂ ^ 3 - 3 * (t₂ - 1 / 2) ^ 2 := by linarith
      nlinarith [sq_nonneg (t₂ - 1 / 2), pow_pos ht₂.1 3]
  exact ⟨hy_lt, by linarith⟩

end PlanarEdgePlanarity

/-! ### 3. Angular Resolution Lemma (`main.tex` L809–828) -/

section AngularResolution

theorem planarCross_planarEdgeP (B C : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℝ) :
    planarCross (planarEdgeP B k₁) (planarEdgeP C k₂) =
      (k₁ - k₂) + (k₁ * k₂ / 2) * (C 1 / C 0 - B 1 / B 0) := by
  rw [planarCross_def, planarEdgeP_zero, planarEdgeP_one, planarEdgeP_zero, planarEdgeP_one]
  ring

theorem norm_planarEdgeP_le {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb0 : 0 < B 0) (hb12 : B 1 ≤ B 0) (hk : k ∈ Icc (0 : ℝ) 1) :
    ‖planarEdgeP B k‖ ^ 2 ≤ 5 / 2 := by
  set s := B 1 / B 0
  have hs0 : 0 ≤ s := div_nonneg hb2 hb0.le
  have hs1 : s ≤ 1 := (div_le_one hb0).mpr hb12
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [star_trivial, planarEdgeP_zero, planarEdgeP_one]
  have hx : 1 + k * s / 2 ≤ 3 / 2 := by nlinarith [hk.2]
  have hx0 : 0 ≤ 1 + k * s / 2 := by nlinarith [hk.1]
  have hy0 : 0 ≤ 1 - k + k * s / 2 := by nlinarith [hk.1, hk.2]
  have hrew : (1 + k * s / 2) * (1 + k * s / 2) +
      (1 - k + k * s / 2) * (1 - k + k * s / 2) =
      2 - 2 * k + k ^ 2 + k * s * (2 - k + k * s / 2) := by ring
  rw [hrew]
  -- Maximize over s ∈ [0, 1] at s = 1: 2 - 2k + k^2 + k(2 - k + k/2) = 2 + (1/2) k^2 <= 5/2!
  have h1 : k * s * (2 - k + k * s / 2) ≤ k * 1 * (2 - k + k * 1 / 2) := by
    have h2 : 0 ≤ 2 - k + k * s / 2 := by nlinarith [hk.1, hk.2]
    have h3 : 2 - k + k * s / 2 ≤ 2 - k + k * 1 / 2 := by nlinarith [hk.1]
    nlinarith [hk.1]
  nlinarith [hk.1, hk.2]

/-- Elementary sine-to-angle lower bound from `planarCross`: for nonzero vectors `u, v ∈ ℝ²`,
`|planarCross u v| / (‖u‖ * ‖v‖) ≤ InnerProductGeometry.angle u v`. -/
theorem abs_planarCross_div_le_angle {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    |planarCross u v| / (‖u‖ * ‖v‖) ≤ InnerProductGeometry.angle u v := by
  have hsin_sq : (Real.sin (InnerProductGeometry.angle u v)) ^ 2 =
      (|planarCross u v| / (‖u‖ * ‖v‖)) ^ 2 := by
    have hcos : Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) := by
      have habs : |⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)| ≤ 1 := by
        rw [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
          div_le_one (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))]
        exact abs_real_inner_le_norm u v
      rw [InnerProductGeometry.angle, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]
    have hlag := planarCross_sq_add_inner_sq u v
    have hn : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
    have h1 : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
        1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)]
    rw [h1, hcos, div_pow, div_pow, sq_abs]
    field_simp [hn]
    linear_combination -hlag
  have hsin_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg u v)
      (InnerProductGeometry.angle_le_pi u v)
  have hratio_nonneg : 0 ≤ |planarCross u v| / (‖u‖ * ‖v‖) := by positivity
  have hsin_eq : Real.sin (InnerProductGeometry.angle u v) = |planarCross u v| / (‖u‖ * ‖v‖) := by
    nlinarith
  rw [← hsin_eq]
  exact Real.sin_le (InnerProductGeometry.angle_nonneg u v)

/-- **Lemma (Angular Resolution, `main.tex` L809–828)**:
For two canonical edge curves leaving `(0, 0)` through the same Port-`R` region with `k₂ < k₁`
and `B 1 / B 0 ≤ C 1 / C 0`, the angle between their initial tangent vectors at `t = 0` is at
least `(2 / 5) * (k₁ - k₂)`. -/
theorem planarEdgeBezier_angle_ge {B C : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : ℝ}
    (hb2 : 0 ≤ B 1) (hb0 : 0 < B 0) (hb12 : B 1 ≤ B 0)
    (hc2 : 0 ≤ C 1) (hc0 : 0 < C 0) (hc12 : C 1 ≤ C 0)
    (hs_le : B 1 / B 0 ≤ C 1 / C 0)
    (hk₁ : k₁ ∈ Icc (0 : ℝ) 1) (hk₂ : k₂ ∈ Icc (0 : ℝ) 1) (hk : k₂ < k₁) :
    (2 / 5 : ℝ) * (k₁ - k₂) ≤
      InnerProductGeometry.angle (deriv (planarEdgeBezier B k₁).eval 0)
        (deriv (planarEdgeBezier C k₂).eval 0) := by
  have hd : ∀ (X : EuclideanSpace ℝ (Fin 2)) (k : ℝ),
      deriv (planarEdgeBezier X k).eval 0 = (3 : ℝ) • planarEdgeP X k := fun X k ↦ by
    rw [CubicBezier.deriv_eval_zero]
    have h0 : mkPt 0 0 = 0 := mkPt_ext rfl rfl
    simp [planarEdgeBezier, h0]
  rw [hd B k₁, hd C k₂, InnerProductGeometry.angle_smul_smul (by norm_num : (3 : ℝ) ≠ 0)]
  have hP1_ne : planarEdgeP B k₁ ≠ 0 := by
    intro h0; have hx := congrArg (fun p ↦ p 0) h0
    rw [planarEdgeP_zero] at hx; simp only [PiLp.zero_apply] at hx
    have : 0 ≤ k₁ * (B 1 / B 0) / 2 := by
      have := hk₁.1; have := div_nonneg hb2 hb0.le; positivity
    linarith
  have hP2_ne : planarEdgeP C k₂ ≠ 0 := by
    intro h0; have hx := congrArg (fun p ↦ p 0) h0
    rw [planarEdgeP_zero] at hx; simp only [PiLp.zero_apply] at hx
    have : 0 ≤ k₂ * (C 1 / C 0) / 2 := by
      have := hk₂.1; have := div_nonneg hc2 hc0.le; positivity
    linarith
  have hcr : k₁ - k₂ ≤ |planarCross (planarEdgeP B k₁) (planarEdgeP C k₂)| := by
    rw [planarCross_planarEdgeP]
    have hnonneg : 0 ≤ (k₁ * k₂ / 2) * (C 1 / C 0 - B 1 / B 0) := by
      have := hk₁.1; have := hk₂.1; have := sub_nonneg.mpr hs_le; positivity
    have hpos : 0 ≤ (k₁ - k₂) + (k₁ * k₂ / 2) * (C 1 / C 0 - B 1 / B 0) := by linarith
    rw [abs_of_nonneg hpos]; linarith
  have hn1 := norm_planarEdgeP_le hb2 hb0 hb12 hk₁
  have hn2 := norm_planarEdgeP_le hc2 hc0 hc12 hk₂
  have hprod : ‖planarEdgeP B k₁‖ * ‖planarEdgeP C k₂‖ ≤ 5 / 2 := by
    have hsq : (‖planarEdgeP B k₁‖ * ‖planarEdgeP C k₂‖) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ‖planarEdgeP B k₁‖, sq_nonneg ‖planarEdgeP C k₂‖]
    nlinarith [norm_nonneg (planarEdgeP B k₁), norm_nonneg (planarEdgeP C k₂)]
  have hprod_pos : 0 < ‖planarEdgeP B k₁‖ * ‖planarEdgeP C k₂‖ :=
    mul_pos (norm_pos_iff.mpr hP1_ne) (norm_pos_iff.mpr hP2_ne)
  calc (2 / 5 : ℝ) * (k₁ - k₂) = (k₁ - k₂) / (5 / 2) := by ring
    _ ≤ |planarCross (planarEdgeP B k₁) (planarEdgeP C k₂)| /
          (‖planarEdgeP B k₁‖ * ‖planarEdgeP C k₂‖) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 2) hprod_pos]
        nlinarith [sub_pos.mpr hk]
    _ ≤ InnerProductGeometry.angle (planarEdgeP B k₁) (planarEdgeP C k₂) :=
        abs_planarCross_div_le_angle hP1_ne hP2_ne

/-- Angle clearance between a Port-`R` curve and the upper boundary ray `(1, 1)` (`y = x`). -/
theorem planarEdgeBezier_angle_upper_boundary {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb0 : 0 < B 0) (hb12 : B 1 ≤ B 0) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (2 / 5 : ℝ) * k ≤
      InnerProductGeometry.angle (mkPt 1 1) (deriv (planarEdgeBezier B k).eval 0) := by
  have hd : deriv (planarEdgeBezier B k).eval 0 = (3 : ℝ) • planarEdgeP B k := by
    rw [CubicBezier.deriv_eval_zero]
    have h0 : mkPt 0 0 = 0 := mkPt_ext rfl rfl
    simp [planarEdgeBezier, h0]
  rw [hd, InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 3)]
  have h11_ne : mkPt 1 1 ≠ 0 := by
    intro h0; have := congrArg (fun p ↦ p 0) h0; simp at this
  have hP_ne : planarEdgeP B k ≠ 0 := by
    intro h0; have hx := congrArg (fun p ↦ p 0) h0
    rw [planarEdgeP_zero] at hx; simp only [PiLp.zero_apply] at hx
    have : 0 ≤ k * (B 1 / B 0) / 2 := by
      have := hk.1.le; have := div_nonneg hb2 hb0.le; positivity
    linarith
  have hcr : |planarCross (mkPt 1 1) (planarEdgeP B k)| = k := by
    rw [planarCross_def, mkPt_zero, mkPt_one, planarEdgeP_zero, planarEdgeP_one]
    have : 1 * (1 - k + k * (B 1 / B 0) / 2) - 1 * (1 + k * (B 1 / B 0) / 2) = -k := by ring
    rw [this, abs_neg, abs_of_pos hk.1]
  have hn1 : ‖mkPt 1 1‖ ^ 2 = 2 := by rw [norm_sq_mkPt]; norm_num
  have hn2 := norm_planarEdgeP_le hb2 hb0 hb12 ⟨hk.1.le, hk.2.le⟩
  have hprod : ‖mkPt 1 1‖ * ‖planarEdgeP B k‖ ≤ 5 / 2 := by
    have hsq : (‖mkPt 1 1‖ * ‖planarEdgeP B k‖) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, hn1]; nlinarith [sq_nonneg ‖planarEdgeP B k‖]
    nlinarith [norm_nonneg (mkPt 1 1), norm_nonneg (planarEdgeP B k)]
  have hprod_pos : 0 < ‖mkPt 1 1‖ * ‖planarEdgeP B k‖ :=
    mul_pos (norm_pos_iff.mpr h11_ne) (norm_pos_iff.mpr hP_ne)
  calc (2 / 5 : ℝ) * k = k / (5 / 2) := by ring
    _ ≤ |planarCross (mkPt 1 1) (planarEdgeP B k)| / (‖mkPt 1 1‖ * ‖planarEdgeP B k‖) := by
        rw [hcr, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 2) hprod_pos]
        nlinarith [hk.1]
    _ ≤ InnerProductGeometry.angle (mkPt 1 1) (planarEdgeP B k) :=
        abs_planarCross_div_le_angle h11_ne hP_ne

/-- Angle clearance between a Port-`R` curve and the lower boundary ray `(1, 0)` (`y = 0`). -/
theorem planarEdgeBezier_angle_lower_boundary {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hb0 : 0 < B 0) (hb12 : B 1 ≤ B 0) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (2 / 5 : ℝ) * (1 - k) ≤
      InnerProductGeometry.angle (mkPt 1 0) (deriv (planarEdgeBezier B k).eval 0) := by
  have hd : deriv (planarEdgeBezier B k).eval 0 = (3 : ℝ) • planarEdgeP B k := by
    rw [CubicBezier.deriv_eval_zero]
    have h0 : mkPt 0 0 = 0 := mkPt_ext rfl rfl
    simp [planarEdgeBezier, h0]
  rw [hd, InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 3)]
  have h10_ne : mkPt 1 0 ≠ 0 := by
    intro h0; have := congrArg (fun p ↦ p 0) h0; simp at this
  have hP_ne : planarEdgeP B k ≠ 0 := by
    intro h0; have hx := congrArg (fun p ↦ p 0) h0
    rw [planarEdgeP_zero] at hx; simp only [PiLp.zero_apply] at hx
    have : 0 ≤ k * (B 1 / B 0) / 2 := by
      have := hk.1.le; have := div_nonneg hb2 hb0.le; positivity
    linarith
  have hcr : 1 - k ≤ |planarCross (mkPt 1 0) (planarEdgeP B k)| := by
    rw [planarCross_def, mkPt_zero, mkPt_one, planarEdgeP_one]
    have hnonneg : 0 ≤ k * (B 1 / B 0) / 2 := by
      have := hk.1.le; have := div_nonneg hb2 hb0.le; positivity
    have hval : 1 * (1 - k + k * (B 1 / B 0) / 2) - 0 * planarEdgeP B k 0 =
        (1 - k) + k * (B 1 / B 0) / 2 := by ring
    rw [hval, abs_of_nonneg (by linarith [hk.2])]
    linarith
  have hn1 : ‖mkPt 1 0‖ ^ 2 = 1 := by rw [norm_sq_mkPt]; norm_num
  have hn2 := norm_planarEdgeP_le hb2 hb0 hb12 ⟨hk.1.le, hk.2.le⟩
  have hprod : ‖mkPt 1 0‖ * ‖planarEdgeP B k‖ ≤ 5 / 2 := by
    have hsq : (‖mkPt 1 0‖ * ‖planarEdgeP B k‖) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, hn1]; nlinarith [sq_nonneg ‖planarEdgeP B k‖]
    nlinarith [norm_nonneg (mkPt 1 0), norm_nonneg (planarEdgeP B k)]
  have hprod_pos : 0 < ‖mkPt 1 0‖ * ‖planarEdgeP B k‖ :=
    mul_pos (norm_pos_iff.mpr h10_ne) (norm_pos_iff.mpr hP_ne)
  calc (2 / 5 : ℝ) * (1 - k) = (1 - k) / (5 / 2) := by ring
    _ ≤ |planarCross (mkPt 1 0) (planarEdgeP B k)| / (‖mkPt 1 0‖ * ‖planarEdgeP B k‖) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 2) hprod_pos]
        nlinarith [hk.2]
    _ ≤ InnerProductGeometry.angle (mkPt 1 0) (planarEdgeP B k) :=
        abs_planarCross_div_le_angle h10_ne hP_ne

end AngularResolution

/-! ### 4. Curvature Lemma (`main.tex` L833–878) -/

section CurvatureBound

/-- Regularity of the canonical planar edge curve whenever `2 ≤ B 0`, `0 ≤ B 1 ≤ B 0`,
and `k ∈ [0, 1]`. -/
theorem planarEdgeBezier_isRegular {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb0 : 2 ≤ B 0) (hb2 : 0 ≤ B 1) (hb12 : B 1 ≤ B 0) (hk : k ∈ Icc (0 : ℝ) 1) :
    (planarEdgeBezier B k).IsRegular := by
  have hb0_pos : 0 < B 0 := by linarith
  have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hb2 hb0_pos.le
  have hs1 : B 1 / B 0 ≤ 1 := (div_le_one hb0_pos).mpr hb12
  have hPx_ge : 1 ≤ planarEdgeP B k 0 := by rw [planarEdgeP_zero]; nlinarith [hk.1]
  have hPx_le : planarEdgeP B k 0 ≤ 3 / 2 := by rw [planarEdgeP_zero]; nlinarith [hk.2]
  intro t ht hzero
  have hx := congrArg (fun p ↦ p 0) hzero
  rw [planarEdgeBezier_deriv] at hx
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hx
  have hpos : 0 < B 0 * t ^ 2 + (1 - 2 * t) * planarEdgeP B k 0 := by
    by_cases ht12 : t ≤ 1 / 2
    · have h1 : 0 ≤ 1 - 2 * t := by linarith
      have h2 : B 0 * t ^ 2 + (1 - 2 * t) * planarEdgeP B k 0 ≥ 2 * t ^ 2 + (1 - 2 * t) := by
        nlinarith [sq_nonneg t]
      have h3 : 2 * t ^ 2 + (1 - 2 * t) = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
      nlinarith [sq_nonneg (t - 1 / 2)]
    · push Not at ht12
      have h1 : 1 - 2 * t < 0 := by linarith
      have h2 : B 0 * t ^ 2 + (1 - 2 * t) * planarEdgeP B k 0 ≥
          2 * t ^ 2 + (3 / 2) * (1 - 2 * t) := by nlinarith [sq_nonneg t]
      have h3 : 2 * t ^ 2 + (3 / 2) * (1 - 2 * t) = 2 * (t - 3 / 4) ^ 2 + 3 / 8 := by ring
      nlinarith [sq_nonneg (t - 3 / 4)]
  linarith

private lemma planarEdgeBezier_curv_case2 {B0 h Px t nd : ℝ}
    (hb0 : 4 ≤ B0) (hPx_ge : 1 ≤ Px) (hPx_le : Px ≤ 3 / 2) (ht13 : 1 / 3 < t) (_ht1 : t ≤ 1)
    (hh_def : h = B0 * t ^ 2 + (1 - 2 * t) * Px) (hnorm_ge : 3 * h ≤ nd)
    {num : ℝ} (hnum_le : num ≤ 18 * t * (1 - t) * B0) :
    num / nd ^ 3 ≤ 6 * Real.sqrt B0 := by
  have hh_ge : B0 / 9 ≤ h := by
    by_cases ht12 : t ≤ 1 / 2
    · have h1 : 0 ≤ (1 - 2 * t) * Px := mul_nonneg (by linarith) (by linarith)
      have ht2 : 1 / 9 ≤ t ^ 2 := by nlinarith
      nlinarith
    · push Not at ht12
      have h1 : B0 * t ^ 2 + (3 / 2) * (1 - 2 * t) ≤ h := by nlinarith
      have h2 : (5 / 8) * B0 * t ^ 2 ≤ B0 * t ^ 2 + (3 / 2) * (1 - 2 * t) := by
        have heq : (B0 * t ^ 2 + (3 / 2) * (1 - 2 * t)) - (5 / 8) * B0 * t ^ 2 =
            (3 / 8) * (B0 - 4) * t ^ 2 + (3 / 2) * (t - 1) ^ 2 := by ring
        have hpos1 : 0 ≤ (3 / 8) * (B0 - 4) * t ^ 2 := by
          have : 0 ≤ B0 - 4 := by linarith
          positivity
        have hpos2 : 0 ≤ (3 / 2) * (t - 1) ^ 2 := by positivity
        linarith
      have ht2 : 1 / 4 ≤ t ^ 2 := by nlinarith
      nlinarith
  have hh_pos : 0 < h := by linarith
  have hden_ge : 27 * (B0 / 9) ^ 3 ≤ nd ^ 3 := by
    have h1 : (3 * (B0 / 9)) ^ 3 ≤ (3 * h) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : (3 * h) ^ 3 ≤ nd ^ 3 := pow_le_pow_left₀ (by linarith) hnorm_ge 3
    have h3 : 27 * (B0 / 9) ^ 3 = (3 * (B0 / 9)) ^ 3 := by ring
    linarith
  have hden_pos : 0 < nd ^ 3 := by
    have : 0 < 27 * (B0 / 9) ^ 3 := by positivity
    linarith
  rw [div_le_iff₀ hden_pos]
  have ht14 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hnum2 : 18 * t * (1 - t) * B0 ≤ (9 / 2) * B0 := by nlinarith
  have hsqrt_ge : 2 ≤ Real.sqrt B0 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hB0_cube : (9 / 2) * B0 ≤ 6 * Real.sqrt B0 * (27 * (B0 / 9) ^ 3) := by
    have heq : 27 * (B0 / 9) ^ 3 = B0 ^ 3 / 27 := by ring
    rw [heq]
    have hB0_sq : 16 ≤ B0 ^ 2 := by nlinarith
    have hB0_cb : 16 * B0 ≤ B0 ^ 3 := by nlinarith
    nlinarith
  nlinarith

/-- **Lemma (Curvature, `main.tex` L833–835)**:
For any canonical planar edge curve with `4 ≤ B 0`, `0 ≤ B 1 ≤ B 0`, and `k ∈ [0, 1]`,
the curvature satisfies `κ(t) ≤ 6 * √(B 0)` for all `t ∈ [0, 1]`. -/
theorem planarEdgeBezier_curvature_le_six_sqrt {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb0 : 4 ≤ B 0) (hb2 : 0 ≤ B 1) (hb12 : B 1 ≤ B 0) (hk : k ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    planarCurvature (planarEdgeBezier B k).eval t ≤ 6 * Real.sqrt (B 0) := by
  have hb0_pos : 0 < B 0 := by linarith
  set s := B 1 / B 0
  have hs0 : 0 ≤ s := div_nonneg hb2 hb0_pos.le
  have hs1 : s ≤ 1 := (div_le_one hb0_pos).mpr hb12
  have hPx_ge : 1 ≤ planarEdgeP B k 0 := by rw [planarEdgeP_zero]; nlinarith [hk.1]
  have hPx_le : planarEdgeP B k 0 ≤ 3 / 2 := by rw [planarEdgeP_zero]; nlinarith [hk.2]
  -- Exact cross product: γ'(t) × γ''(t) = 18 t (t - 1) (B × P)
  have hcross_eq : planarCross (deriv (planarEdgeBezier B k).eval t)
      (deriv (deriv (planarEdgeBezier B k).eval) t) =
      18 * t * (t - 1) * planarCross B (planarEdgeP B k) := by
    rw [planarEdgeBezier_deriv, planarEdgeBezier_deriv2]
    simp only [planarCross_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  -- |B × P| ≤ B 0
  have hBP_abs : |planarCross B (planarEdgeP B k)| ≤ B 0 := by
    have hBP : planarCross B (planarEdgeP B k) =
        B 0 * ((1 - s) - k * (1 - s / 2 + s ^ 2 / 2)) := by
      rw [planarCross_def, planarEdgeP_zero, planarEdgeP_one]
      have hB1 : B 1 = s * B 0 := (div_mul_cancel₀ (B 1) hb0_pos.ne').symm
      rw [hB1]; field_simp [hb0_pos.ne']; ring
    rw [hBP, abs_mul, abs_of_pos hb0_pos]
    have hq0 : 0 ≤ 1 - s / 2 + s ^ 2 / 2 := by nlinarith [sq_nonneg s]
    have hq1 : 1 - s / 2 + s ^ 2 / 2 ≤ 1 := by nlinarith
    have hlo : -1 ≤ (1 - s) - k * (1 - s / 2 + s ^ 2 / 2) := by nlinarith [hk.1, hk.2]
    have hhi : (1 - s) - k * (1 - s / 2 + s ^ 2 / 2) ≤ 1 := by nlinarith [hk.1, hk.2]
    have habs : |(1 - s) - k * (1 - s / 2 + s ^ 2 / 2)| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
    nlinarith
  have hnum_le : |planarCross (deriv (planarEdgeBezier B k).eval t)
      (deriv (deriv (planarEdgeBezier B k).eval) t)| ≤ 18 * t * (1 - t) * B 0 := by
    rw [hcross_eq]
    have h1 : 18 * t * (t - 1) * planarCross B (planarEdgeP B k) =
        -(18 * t * (1 - t)) * planarCross B (planarEdgeP B k) := by ring
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (by
      have := ht.1; have := sub_nonneg.mpr ht.2; positivity)]
    exact mul_le_mul_of_nonneg_left hBP_abs (by
      have := ht.1; have := sub_nonneg.mpr ht.2; positivity)
  -- Speed lower bound via x-component: ‖γ'(t)‖ ≥ γ'_x(t) = 3 h(t)
  set h := B 0 * t ^ 2 + (1 - 2 * t) * planarEdgeP B k 0
  have hd0_eq : deriv (planarEdgeBezier B k).eval t 0 = 3 * h := by
    rw [planarEdgeBezier_deriv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h]; ring
  have hnorm_ge : 3 * h ≤ ‖deriv (planarEdgeBezier B k).eval t‖ := by
    rw [← hd0_eq]
    exact (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (deriv (planarEdgeBezier B k).eval t) 0)
  rw [planarCurvature_def, planarSignedCurvature_def, abs_div,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  by_cases ht13 : t ≤ 1 / 3
  · -- Case 1: t ∈ [0, 1/3] ⇒ h ≥ (√B₀ * t)² + 1/3, so h³ ≥ (√B₀ * t) / 9
    set u := Real.sqrt (B 0) * t
    have hu_nonneg : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) ht.1
    have hu_sq : u ^ 2 = B 0 * t ^ 2 := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt hb0_pos.le]
    have hh_ge : u ^ 2 + 1 / 3 ≤ h := by
      rw [hu_sq]; dsimp only [h]; nlinarith
    have hh_pos : 0 < h := by nlinarith [sq_nonneg u]
    have hh_ge_u : u ≤ h := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hh_ge_third : 1 / 3 ≤ h := by nlinarith [sq_nonneg u]
    have hh3_ge : u / 9 ≤ h ^ 3 := by
      have hsq : 1 / 9 ≤ h ^ 2 := by nlinarith
      nlinarith
    have hden_ge : 27 * h ^ 3 ≤ ‖deriv (planarEdgeBezier B k).eval t‖ ^ 3 := by
      have : (3 * h) ^ 3 ≤ ‖deriv (planarEdgeBezier B k).eval t‖ ^ 3 :=
        pow_le_pow_left₀ (by linarith) hnorm_ge 3
      linarith
    have hden_pos : 0 < ‖deriv (planarEdgeBezier B k).eval t‖ ^ 3 := by
      have : 0 < 27 * h ^ 3 := by positivity
      linarith
    rw [div_le_iff₀ hden_pos]
    have hstep1 : 18 * t * (1 - t) * B 0 ≤ 18 * t * B 0 := by nlinarith [ht.1, ht.2]
    have hstep2 : 18 * t * B 0 = 6 * Real.sqrt (B 0) * (3 * u) := by
      dsimp only [u]
      have hsq : Real.sqrt (B 0) * Real.sqrt (B 0) = B 0 := Real.mul_self_sqrt hb0_pos.le
      linear_combination 18 * t * hsq.symm
    have hstep3 : 3 * u ≤ 27 * h ^ 3 := by linarith
    nlinarith [Real.sqrt_nonneg (B 0)]
  · -- Case 2: t ∈ [1/3, 1] ⇒ h ≥ B 0 / 9 ⇒ κ(t) ≤ (243 / 2) / B₀² ≤ 6 √B₀
    push Not at ht13
    exact planarEdgeBezier_curv_case2 hb0 hPx_ge hPx_le ht13 ht.2 rfl hnorm_ge hnum_le

end CurvatureBound

end Papers.arxiv_2410_12083
