module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalCuts

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Reflex Shadow-Ray Structure and Blocking-Vertex Geometry (Section 3)

This module proves the core geometric ray-blocking lemma used in the backward direction of
Lemma 1 (`arXiv:2405.21034`, `main.tex:65-71`): whenever a compact path-connected set
`X ⊆ polygonRegion P` containing `s` fails to see all of `polygonRegion P`, there is an unseen
interior point `y`, a boundary visibility point `w ∈ polygonInterior P ∩ V({y})`, an open
half-plane `Hpos` on one side of `line(y, w)`, and a reflex vertex `vstar ∈ openSegment ℝ y w`
whose exterior quadrant faces `Hpos`, together with a uniform interior tube along `segment ℝ w
vstar`
connecting `s` to `Hpos` arbitrarily close to `vstar`.

## Main definitions
* `ReflexShadowRay`: geometric witness bundling `y`, `w`, `sg`, `t_v`, `vstar`, incident edges,
  half-plane signs, and the interior `Hpos`-tube from `s`.

## Main results
* `exists_reflex_shadow_ray_of_not_see_all`: constructs a `ReflexShadowRay` whenever
  `visibilityRegion (polygonRegion P) X ≠ polygonRegion P`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-- Geometric witness for the backward direction of Lemma 1: an unseen interior point `y`, a
visibility-frontier interior point `w`, an open half-plane `Hpos` (`sg ∈ {1, -1}`), a reflex
vertex `vstar = (1 - t_v) • w + t_v • y` blocking visibility into `Hpos`, its two orthogonal
cut extensions `(iH, bH)` and `(iV, bV)`, and a uniform interior tube connecting `s` into `Hpos`
arbitrarily close to `vstar`. -/
structure ReflexShadowRay (P : SimplePolygon ℝ ℂ) (s : ℂ) (X : Set ℂ) where
  /-- Unseen interior point `y ∈ polygonInterior P`. -/
  y : ℂ
  /-- Visibility-frontier point `w ∈ polygonInterior P ∩ V({y})`. -/
  w : ℂ
  /-- Half-plane orientation sign (`±1`). -/
  sideSign : ℝ
  /-- Parameter `t_v ∈ (0, 1)` locating the blocking reflex vertex on `segment ℝ w y`. -/
  t_v : ℝ
  /-- Vertex index of the blocking reflex vertex `vstar`. -/
  k : Fin P.numVertices
  /-- Sign `±1` of the horizontal incident edge at `vstar`. -/
  sx : ℝ
  /-- Sign `±1` of the vertical incident edge at `vstar`. -/
  sy : ℝ
  /-- Local quadrant isolation radius `rv > 0` around `vstar`. -/
  rv : ℝ
  /-- Horizontal incident edge index at `vstar`. -/
  iH : Fin P.numVertices
  /-- Vertical incident edge index at `vstar`. -/
  iV : Fin P.numVertices
  /-- Direction flag for the horizontal extension at `vstar`. -/
  bH : Bool
  /-- Direction flag for the vertical extension at `vstar`. -/
  bV : Bool
  hy_int : y ∈ polygonInterior P
  hw_int : w ∈ polygonInterior P
  hwy_ne : w ≠ y
  hseg_yw : segment ℝ y w ⊆ polygonRegion P
  hX_disj_Vy : Disjoint X (visibilityRegion (polygonRegion P) {y})
  hsideSign : sideSign = 1 ∨ sideSign = -1
  htv_pos : 0 < t_v
  htv_lt1 : t_v < 1
  hvstar_k : (1 - t_v) • w + t_v • y = P.toPolygon k
  hvstar_bd : (1 - t_v) • w + t_v • y ∈ polygonBoundary P
  hsx : sx = 1 ∨ sx = -1
  hsy : sy = 1 ∨ sy = -1
  hrv : 0 < rv
  hrays_bd : ∀ t ∈ Ioo 0 rv,
    (⟨((1 - t_v) • w + t_v • y).re + t * sx, ((1 - t_v) • w + t_v • y).im⟩ : ℂ) ∈
        polygonBoundary P ∧
      (⟨((1 - t_v) • w + t_v • y).re, ((1 - t_v) • w + t_v • y).im + t * sy⟩ : ℂ) ∈
        polygonBoundary P
  hreflex :
    Disjoint
      { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
        0 < sx * (z.re - ((1 - t_v) • w + t_v • y).re) ∧
        0 < sy * (z.im - ((1 - t_v) • w + t_v • y).im) }
      (polygonRegion P) ∧
    { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
      sx * (z.re - ((1 - t_v) • w + t_v • y).re) < 0 ∨
      sy * (z.im - ((1 - t_v) • w + t_v • y).im) < 0 } ⊆ polygonInterior P
  hQext_in_Hpos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < sideSign * cross2D (w - y) ⟨a * sx, b * sy⟩
  hcr_x : 0 ≤ sideSign * cross2D (w - y) ⟨sx, 0⟩
  hcr_y : 0 ≤ sideSign * cross2D (w - y) ⟨0, sy⟩
  hvH : cutStart P iH bH = (1 - t_v) • w + t_v • y
  hdH : cutDir P iH bH = ⟨-sx, 0⟩
  henter_H : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
    cutStart P iH bH + t • cutDir P iH bH ∈ polygonInterior P
  hvV : cutStart P iV bV = (1 - t_v) • w + t_v • y
  hdV : cutDir P iV bV = ⟨0, -sy⟩
  henter_V : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
    cutStart P iV bV + t • cutDir P iV bV ∈ polygonInterior P
  hshift_tube : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < t_v →
    ∃ r_t > 0, ∀ t ∈ Icc 0 (t_v - δ₀),
      ∀ z ∈ ball ((1 - t) • w + t • y) r_t,
        0 < sideSign * cross2D (w - y) (z - y) → z ∈ polygonInterior P
  hs_join_Hpos_near_vstar : ∀ δ_v : ℝ, 0 < δ_v → δ_v < t_v * ‖w - y‖ →
    ∃ ε_v : ℝ, 0 < ε_v ∧ ∀ ε' ∈ Ioo (0 : ℝ) ε_v,
      JoinedIn
        ((polygonRegion P \ visibilityRegion (polygonRegion P) {y}) ∪
          (polygonInterior P ∩ { z : ℂ | 0 < sideSign * cross2D (w - y) (z - y) }))
        s
        (((1 - t_v) • w + t_v • y) +
          δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
          ε' • (⟨-(sideSign * ((w - y) / (‖w - y‖ : ℂ)).im),
            sideSign * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ))

/-- Step 6a: the first visibility-blocking point `vstar` on `openSegment ℝ w y` cannot lie in the
interior of a polygon edge, so it must be a vertex `P.toPolygon k`. -/
theorem shadow_ray_vstar_is_vertex {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {y w : ℂ} {sg t_v : ℝ}
    (hsg : sg = 1 ∨ sg = -1) (hwy_ne : w ≠ y) (hseg_yw : segment ℝ y w ⊆ polygonRegion P)
    (htv_pos : 0 < t_v) (htv_lt1 : t_v < 1)
    (hvstar_bd : (1 - t_v) • w + t_v • y ∈ polygonBoundary P)
    (htv_cl : (1 - t_v) • w + t_v • y ∈
      closure ({ z : ℂ | 0 < sg * cross2D (w - y) (z - y) } \ polygonRegion P))
    (htv_inf : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • w + t • y ∈
        closure ({ z : ℂ | 0 < sg * cross2D (w - y) (z - y) } \ polygonRegion P) → t_v ≤ t) :
    ∃ k : Fin P.numVertices, (1 - t_v) • w + t_v • y = P.toPolygon k := by
  let Hpos : Set ℂ := { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }
  let p : ℝ → ℂ := fun t ↦ (1 - t) • w + t • y
  let vstar : ℂ := p t_v
  obtain ⟨i, hi_edge⟩ := mem_polygonBoundary_iff_exists_edge.mp hvstar_bd
  by_cases h1 : vstar = P.toPolygon i
  · exact ⟨i, h1⟩
  · by_cases h2 : vstar = P.toPolygon (finRotate P.numVertices i)
    · exact ⟨finRotate P.numVertices i, h2⟩
    · -- `vstar` is an open-edge point of edge `i`: impossible because `segment ℝ y w ⊆ P` passes
      -- through `vstar` while `vstar ∈ closure (Hpos \ P)` and `p(t) ∉ Epos` for `t < t_v`!
      exfalso
      have hvstar_open : vstar ∈ openSegment ℝ (P.toPolygon i)
        (P.toPolygon (finRotate P.numVertices i)) := by
        rcases hi_edge with ⟨a, b, ha, hb, hab, heq⟩
        refine ⟨a, b, lt_of_le_of_ne ha fun h0 ↦ h2 (by
            change (1 - t_v) • w + t_v • y = _
            rw [← heq, ← h0, zero_smul, zero_add, show b = 1 by linarith, one_smul]),
          lt_of_le_of_ne hb fun h0 ↦ h1 (by
            change (1 - t_v) • w + t_v • y = _
            rw [← heq, ← h0, zero_smul, add_zero, show a = 1 by linarith, one_smul]),
          hab, heq⟩
      -- Because `segment ℝ y w ⊆ P` passes straight through `vstar`, the open-edge half-disk
      -- lemma forces the line `y ↔ w` to COINCIDE with the line of edge `i`, which forces `p(t)`
      -- for
      -- `t < t_v` close to `t_v` to ALSO lie on `openSegment` and hence in `closure (Hpos \ P)` —
      -- contradicting `t_v = sInf Epos`!!
      rcases hP.edge_axisAligned i with hre | him
      · obtain ⟨r, hr, hside⟩ := vertical_edge_side_dichotomy i hre hvstar_open
        -- `segment ℝ y w` stays inside `P`, so neither `y` nor `w` can lie strictly on the exterior
        -- side
        -- (`vstar` is strictly between `y` and `w`!), hence `y.re = w.re = vstar.re`!
        have hyw_re : y.re = vstar.re ∧ w.re = vstar.re := by
          have hcol_re : y.re = w.re := by
            by_contra hne_re
            have hdisj_side : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
                Disjoint { z ∈ ball vstar r | 0 < sgn * (z.re - vstar.re) } (polygonRegion P) := by
              rcases hside with ⟨_, hneg⟩ | ⟨_, hpos⟩
              · refine ⟨-1, Or.inr rfl, Set.disjoint_left.mpr fun z hz hzP ↦
                  Set.disjoint_left.mp hneg ⟨hz.1, by linarith [hz.2]⟩ hzP⟩
              · refine ⟨1, Or.inl rfl, Set.disjoint_left.mpr fun z hz hzP ↦
                  Set.disjoint_left.mp hpos ⟨hz.1, by linarith [hz.2]⟩ hzP⟩
            obtain ⟨sgn, hsgn, hdisj_s⟩ := hdisj_side
            let η := min (r / (2 * ‖w - y‖)) (min (t_v / 2) ((1 - t_v) / 2))
            have hη : 0 < η :=
              lt_min (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne))))
              (lt_min (half_pos htv_pos) (half_pos (sub_pos.mpr htv_lt1)))
            have hne_s : sgn * (y.re - w.re) ≠ 0 :=
              mul_ne_zero (by rcases hsgn with h | h <;> norm_num [h]) (sub_ne_zero.mpr hne_re)
            let t1 := if 0 < sgn * (y.re - w.re) then t_v + η else t_v - η
            have ht1_Icc : t1 ∈ Icc (0 : ℝ) 1 := by
              have h1 : η ≤ t_v / 2 := (min_le_right _ _).trans (min_le_left _ _)
              have h2 : η ≤ (1 - t_v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
              dsimp only [t1]; split_ifs <;> constructor <;> linarith
            have hp1_P : p t1 ∈ polygonRegion P :=
              hseg_yw ⟨t1, 1 -
                t1, ht1_Icc.1, by linarith [ht1_Icc.2], by ring, by dsimp only [p]; abel⟩
            have hp1_ball : p t1 ∈ ball vstar r := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : p t1 - vstar = (t1 - t_v) • (y - w) := by
                dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring
              rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
              have habs : |t1 - t_v| = η := by
                dsimp only [t1]; split_ifs
                · rw [add_sub_cancel_left, abs_of_pos hη]
                · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
              rw [habs]
              have h1 : η ≤ r / (2 * ‖w - y‖) := min_le_left _ _
              have h2 : η * ‖w - y‖ ≤ r / 2 :=
                (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
                  (le_of_eq (by field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne)]))
              linarith
            have hp1_side : 0 < sgn * ((p t1).re - vstar.re) := by
              have hre_diff : (p t1).re - vstar.re = (t1 - t_v) * (y.re - w.re) := by
                dsimp only [p, vstar]
                simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero]; ring
              rw [hre_diff, show sgn * ((t1 - t_v) * (y.re - w.re)) =
                (t1 - t_v) * (sgn * (y.re - w.re)) by ring]
              dsimp only [t1]; split_ifs with h
              · rw [add_sub_cancel_left]; exact mul_pos hη h
              · rw [sub_sub_cancel_left]
                have hlt := lt_of_le_of_ne (not_lt.mp h) hne_s; nlinarith
            exact Set.disjoint_left.mp hdisj_s ⟨hp1_ball, hp1_side⟩ hp1_P
          have hvre : vstar.re = w.re := by
            dsimp only [vstar, p]
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, hcol_re]; ring
          exact ⟨hcol_re.trans hvre.symm, hvre.symm⟩
        -- Since `y.re = w.re = vstar.re`, `Hpos` is ONE of `{z.re > vstar.re}` or `{z.re <
        -- vstar.re}`!
        -- And `vstar ∈ closure (Hpos \ P)` forces `Hpos` to be the exterior half-disk of edge `i`,
        -- so EVERY `p(t)` with `t < t_v` close to `t_v` ALSO lies in `ball vstar r` on `re =
        -- vstar.re`,
        -- hence ALSO lies in `closure (Hpos \ P)`, contradicting `t_v = sInf Epos`!
        have hdisj_Hpos : Disjoint (ball vstar r ∩ Hpos) (polygonRegion P) := by
          have hHpos_sign : (∀ z, z ∈ Hpos ↔ vstar.re < z.re) ∨ (∀ z, z ∈ Hpos ↔
            z.re < vstar.re) := by
            have hne_im : w.im - y.im ≠ 0 :=
              fun h ↦ hwy_ne (Complex.ext (hyw_re.2.trans hyw_re.1.symm) (sub_eq_zero.mp h))
            have hcr : ∀ z : ℂ, sg * cross2D (w - y) (z - y) =
              -(sg * (w.im - y.im)) * (z.re - vstar.re) := by
              intro z; simp only [cross2D_eq]
              simp only [Complex.sub_re, Complex.sub_im, hyw_re.1, hyw_re.2]; ring
            have hne_mul : sg * (w.im - y.im) ≠ 0 :=
              mul_ne_zero (by rcases hsg with h | h <;> norm_num [h]) hne_im
            rcases lt_or_gt_of_ne hne_mul with hlt | hgt
            · left; intro z; change 0 < sg * cross2D (w - y) (z - y) ↔ _; rw [hcr z]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
            · right; intro z; change 0 < sg * cross2D (w - y) (z - y) ↔ _; rw [hcr z]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
          rcases hHpos_sign with hpos | hneg <;> rcases hside with ⟨hint_p, hdisj_n⟩ | ⟨hint_n,
            hdisj_p⟩
          · exfalso
            obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp htv_cl r hr
            exact hz.2 (polygonInterior_subset_polygonRegion P
              (hint_p ⟨Metric.mem_ball.mpr (dist_comm vstar z ▸ hzball), (hpos z).mp hz.1⟩))
          · exact Set.disjoint_left.mpr fun z hz hzP ↦
              Set.disjoint_left.mp hdisj_p ⟨hz.1, (hpos z).mp hz.2⟩ hzP
          · exact Set.disjoint_left.mpr fun z hz hzP ↦
              Set.disjoint_left.mp hdisj_n ⟨hz.1, (hneg z).mp hz.2⟩ hzP
          · exfalso
            obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp htv_cl r hr
            exact hz.2 (polygonInterior_subset_polygonRegion P
              (hint_n ⟨Metric.mem_ball.mpr (dist_comm vstar z ▸ hzball), (hneg z).mp hz.1⟩))
        let η := min (r / (2 * ‖w - y‖)) (t_v / 2)
        have hη : 0 < η :=
          lt_min (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne))))
            (half_pos htv_pos)
        have htv'_cl : p (t_v - η) ∈ closure (Hpos \ polygonRegion P) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hp'_ball : dist (p (t_v - η)) vstar < r := by
            rw [dist_eq_norm, show p (t_v - η) - vstar = (-η) • (y - w) by
              dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring,
              norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη, norm_sub_rev]
            have h1 : η ≤ r / (2 * ‖w - y‖) := min_le_left _ _
            have h2 : η * ‖w - y‖ ≤ r / 2 := (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
              (le_of_eq (by field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne)]))
            linarith
          let δ := min (ε / 2) ((r - dist (p (t_v - η)) vstar) / 2)
          have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
          -- Pick `z ∈ Hpos` at distance `δ` horizontally from `p(t_v - η)`!
          have hne_im : w.im - y.im ≠ 0 :=
            fun h ↦ hwy_ne (Complex.ext (hyw_re.2.trans hyw_re.1.symm) (sub_eq_zero.mp h))
          let sgn : ℝ := if 0 < -(sg * (w.im - y.im)) then 1 else -1
          let z : ℂ := ⟨(p (t_v - η)).re + δ * sgn, (p (t_v - η)).im⟩
          have hp'_re : (p (t_v - η)).re = vstar.re := by
            dsimp only [p]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hyw_re.1, hyw_re.2]; ring
          have hz_Hpos : z ∈ Hpos := by
            change 0 < sg * cross2D (w - y) (z - y)
            have hcr : sg * cross2D (w - y) (z - y) = -(sg * (w.im - y.im)) * (δ * sgn) := by
              simp only [cross2D_eq]
              simp only [z, Complex.sub_re, Complex.sub_im, hp'_re, hyw_re.1, hyw_re.2]; ring
            rw [hcr]; dsimp only [sgn]; split_ifs with h
            · nlinarith
            · have hlt : -(sg * (w.im - y.im)) < 0 := lt_of_le_of_ne (not_lt.mp h)
                (neg_ne_zero.mpr (mul_ne_zero (by rcases hsg with h1 | h1 <;>
                  norm_num [h1]) hne_im))
              nlinarith
          have hz_dist : dist (p (t_v - η)) z = δ := by
            rw [dist_comm, dist_eq_norm, show z - p (t_v - η) =
              ((δ * sgn : ℝ) : ℂ) by apply Complex.ext <;> simp [z],
              Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ,
              show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, mul_one]
          have hz_ball : z ∈ ball vstar r := by
            rw [Metric.mem_ball]
            linarith [dist_triangle z (p (t_v - η)) vstar, dist_comm (p (t_v - η)) z,
              min_le_right (ε / 2) ((r - dist (p (t_v - η)) vstar) / 2)]
          exact ⟨z, ⟨hz_Hpos, fun hzP ↦ Set.disjoint_left.mp hdisj_Hpos ⟨hz_ball, hz_Hpos⟩ hzP⟩,
            by linarith [min_le_left (ε / 2) ((r - dist (p (t_v - η)) vstar) / 2)]⟩
        exact not_le.mpr (show t_v - η < t_v by linarith) (htv_inf (t_v -
          η) ⟨by linarith [min_le_right (r / (2 * ‖w - y‖)) (t_v / 2)], by linarith⟩ htv'_cl)
      · -- Horizontal edge `i`: symmetric!
        obtain ⟨r, hr, hside⟩ := horizontal_edge_side_dichotomy i him hvstar_open
        have hyw_im : y.im = vstar.im ∧ w.im = vstar.im := by
          have hcol_im : y.im = w.im := by
            by_contra hne_im
            have hdisj_side : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
                Disjoint { z ∈ ball vstar r | 0 < sgn * (z.im - vstar.im) } (polygonRegion P) := by
              rcases hside with ⟨_, hneg⟩ | ⟨_, hpos⟩
              · refine ⟨-1, Or.inr rfl, Set.disjoint_left.mpr fun z hz hzP ↦
                  Set.disjoint_left.mp hneg ⟨hz.1, by linarith [hz.2]⟩ hzP⟩
              · refine ⟨1, Or.inl rfl, Set.disjoint_left.mpr fun z hz hzP ↦
                  Set.disjoint_left.mp hpos ⟨hz.1, by linarith [hz.2]⟩ hzP⟩
            obtain ⟨sgn, hsgn, hdisj_s⟩ := hdisj_side
            let η := min (r / (2 * ‖w - y‖)) (min (t_v / 2) ((1 - t_v) / 2))
            have hη : 0 < η :=
              lt_min (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne))))
              (lt_min (half_pos htv_pos) (half_pos (sub_pos.mpr htv_lt1)))
            have hne_s : sgn * (y.im - w.im) ≠ 0 :=
              mul_ne_zero (by rcases hsgn with h | h <;> norm_num [h]) (sub_ne_zero.mpr hne_im)
            let t1 := if 0 < sgn * (y.im - w.im) then t_v + η else t_v - η
            have ht1_Icc : t1 ∈ Icc (0 : ℝ) 1 := by
              have h1 : η ≤ t_v / 2 := (min_le_right _ _).trans (min_le_left _ _)
              have h2 : η ≤ (1 - t_v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
              dsimp only [t1]; split_ifs <;> constructor <;> linarith
            have hp1_P : p t1 ∈ polygonRegion P :=
              hseg_yw ⟨t1, 1 -
                t1, ht1_Icc.1, by linarith [ht1_Icc.2], by ring, by dsimp only [p]; abel⟩
            have hp1_ball : p t1 ∈ ball vstar r := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hsub : p t1 - vstar = (t1 - t_v) • (y - w) := by
                dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring
              rw [hsub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
              have habs : |t1 - t_v| = η := by
                dsimp only [t1]; split_ifs
                · rw [add_sub_cancel_left, abs_of_pos hη]
                · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
              rw [habs]
              have h1 : η ≤ r / (2 * ‖w - y‖) := min_le_left _ _
              have h2 : η * ‖w - y‖ ≤ r / 2 :=
                (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
                  (le_of_eq (by field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne)]))
              linarith
            have hp1_side : 0 < sgn * ((p t1).im - vstar.im) := by
              have him_diff : (p t1).im - vstar.im = (t1 - t_v) * (y.im - w.im) := by
                dsimp only [p, vstar]
                simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, add_zero]; ring
              rw [him_diff, show sgn * ((t1 - t_v) * (y.im - w.im)) =
                (t1 - t_v) * (sgn * (y.im - w.im)) by ring]
              dsimp only [t1]; split_ifs with h
              · rw [add_sub_cancel_left]; exact mul_pos hη h
              · rw [sub_sub_cancel_left]
                have hlt := lt_of_le_of_ne (not_lt.mp h) hne_s; nlinarith
            exact Set.disjoint_left.mp hdisj_s ⟨hp1_ball, hp1_side⟩ hp1_P
          have hvim : vstar.im = w.im := by
            dsimp only [vstar, p]
            simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, hcol_im]; ring
          exact ⟨hcol_im.trans hvim.symm, hvim.symm⟩
        have hdisj_Hpos : Disjoint (ball vstar r ∩ Hpos) (polygonRegion P) := by
          have hHpos_sign : (∀ z, z ∈ Hpos ↔ vstar.im < z.im) ∨ (∀ z, z ∈ Hpos ↔
            z.im < vstar.im) := by
            have hne_re : w.re - y.re ≠ 0 :=
              fun h ↦ hwy_ne (Complex.ext (sub_eq_zero.mp h) (hyw_im.2.trans hyw_im.1.symm))
            have hcr : ∀ z : ℂ, sg * cross2D (w - y) (z - y) =
              (sg * (w.re - y.re)) * (z.im - vstar.im) := by
              intro z; simp only [cross2D_eq]
              simp only [Complex.sub_re, Complex.sub_im, hyw_im.1, hyw_im.2]; ring
            have hne_mul : sg * (w.re - y.re) ≠ 0 :=
              mul_ne_zero (by rcases hsg with h | h <;> norm_num [h]) hne_re
            rcases lt_or_gt_of_ne hne_mul with hlt | hgt
            · right; intro z; change 0 < sg * cross2D (w - y) (z - y) ↔ _; rw [hcr z]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
            · left; intro z; change 0 < sg * cross2D (w - y) (z - y) ↔ _; rw [hcr z]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
          rcases hHpos_sign with hpos | hneg <;> rcases hside with ⟨hint_p, hdisj_n⟩ | ⟨hint_n,
            hdisj_p⟩
          · exfalso
            obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp htv_cl r hr
            exact hz.2 (polygonInterior_subset_polygonRegion P
              (hint_p ⟨Metric.mem_ball.mpr (dist_comm vstar z ▸ hzball), (hpos z).mp hz.1⟩))
          · exact Set.disjoint_left.mpr fun z hz hzP ↦
              Set.disjoint_left.mp hdisj_p ⟨hz.1, (hpos z).mp hz.2⟩ hzP
          · exact Set.disjoint_left.mpr fun z hz hzP ↦
              Set.disjoint_left.mp hdisj_n ⟨hz.1, (hneg z).mp hz.2⟩ hzP
          · exfalso
            obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp htv_cl r hr
            exact hz.2 (polygonInterior_subset_polygonRegion P
              (hint_n ⟨Metric.mem_ball.mpr (dist_comm vstar z ▸ hzball), (hneg z).mp hz.1⟩))
        let η := min (r / (2 * ‖w - y‖)) (t_v / 2)
        have hη : 0 < η :=
          lt_min (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne))))
            (half_pos htv_pos)
        have htv'_cl : p (t_v - η) ∈ closure (Hpos \ polygonRegion P) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hp'_ball : dist (p (t_v - η)) vstar < r := by
            rw [dist_eq_norm, show p (t_v - η) - vstar = (-η) • (y - w) by
              dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring,
              norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη, norm_sub_rev]
            have h1 : η ≤ r / (2 * ‖w - y‖) := min_le_left _ _
            have h2 : η * ‖w - y‖ ≤ r / 2 := (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
              (le_of_eq (by field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne)]))
            linarith
          let δ := min (ε / 2) ((r - dist (p (t_v - η)) vstar) / 2)
          have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
          have hne_re : w.re - y.re ≠ 0 :=
            fun h ↦ hwy_ne (Complex.ext (sub_eq_zero.mp h) (hyw_im.2.trans hyw_im.1.symm))
          let sgn : ℝ := if 0 < sg * (w.re - y.re) then 1 else -1
          let z : ℂ := ⟨(p (t_v - η)).re, (p (t_v - η)).im + δ * sgn⟩
          have hp'_im : (p (t_v - η)).im = vstar.im := by
            dsimp only [p]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hyw_im.1, hyw_im.2]; ring
          have hz_Hpos : z ∈ Hpos := by
            change 0 < sg * cross2D (w - y) (z - y)
            have hcr : sg * cross2D (w - y) (z - y) = (sg * (w.re - y.re)) * (δ * sgn) := by
              simp only [cross2D_eq]
              simp only [z, Complex.sub_re, Complex.sub_im, hp'_im, hyw_im.1, hyw_im.2]; ring
            rw [hcr]; dsimp only [sgn]; split_ifs with h
            · nlinarith
            · have hlt : sg * (w.re - y.re) < 0 := lt_of_le_of_ne (not_lt.mp h)
                (mul_ne_zero (by rcases hsg with h1 | h1 <;> norm_num [h1]) hne_re)
              nlinarith
          have hz_dist : dist (p (t_v - η)) z = δ := by
            rw [dist_comm, dist_eq_norm,
              show z - p (t_v - η) =
                ((δ * sgn : ℝ) : ℂ) * Complex.I by apply Complex.ext <;> simp [z],
              norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos hδ, show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, mul_one]
          have hz_ball : z ∈ ball vstar r := by
            rw [Metric.mem_ball]
            linarith [dist_triangle z (p (t_v - η)) vstar, dist_comm (p (t_v - η)) z,
              min_le_right (ε / 2) ((r - dist (p (t_v - η)) vstar) / 2)]
          exact ⟨z, ⟨hz_Hpos, fun hzP ↦ Set.disjoint_left.mp hdisj_Hpos ⟨hz_ball, hz_Hpos⟩ hzP⟩,
            by linarith [min_le_left (ε / 2) ((r - dist (p (t_v - η)) vstar) / 2)]⟩
        exact not_le.mpr (show t_v - η < t_v by linarith) (htv_inf (t_v -
          η) ⟨by linarith [min_le_right (r / (2 * ‖w - y‖)) (t_v / 2)], by linarith⟩ htv'_cl)

/-- Step 6b–7: the blocking vertex `vstar = P.toPolygon k` is reflex, and its entire exterior
quadrant lies in `Hpos`, yielding nonnegative cross-product signs along the two edge rays. -/
theorem shadow_ray_reflex_quadrant {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {y w : ℂ} {sg t_v : ℝ} {k : Fin P.numVertices}
    (hsg : sg = 1 ∨ sg = -1) (hwy_ne : w ≠ y) (hseg_yw : segment ℝ y w ⊆ polygonRegion P)
    (htv_pos : 0 < t_v) (htv_lt1 : t_v < 1)
    (hvstar_k : (1 - t_v) • w + t_v • y = P.toPolygon k)
    (htv_cl : (1 - t_v) • w + t_v • y ∈
      closure ({ z : ℂ | 0 < sg * cross2D (w - y) (z - y) } \ polygonRegion P)) :
    ∃ (sx sy rv : ℝ), (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧ 0 < rv ∧
      (∀ t ∈ Ioo 0 rv,
        (⟨((1 - t_v) • w + t_v • y).re + t * sx, ((1 - t_v) • w + t_v • y).im⟩ : ℂ) ∈
            polygonBoundary P ∧
          (⟨((1 - t_v) • w + t_v • y).re, ((1 - t_v) • w + t_v • y).im + t * sy⟩ : ℂ) ∈
            polygonBoundary P) ∧
      (Disjoint
        { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
          0 < sx * (z.re - ((1 - t_v) • w + t_v • y).re) ∧
          0 < sy * (z.im - ((1 - t_v) • w + t_v • y).im) } (polygonRegion P) ∧
        { z ∈ ball ((1 - t_v) • w + t_v • y) rv |
          sx * (z.re - ((1 - t_v) • w + t_v • y).re) < 0 ∨
          sy * (z.im - ((1 - t_v) • w + t_v • y).im) < 0 } ⊆ polygonInterior P) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → 0 < sg * cross2D (w - y) ⟨a * sx, b * sy⟩) ∧
      (0 ≤ sg * cross2D (w - y) ⟨sx, 0⟩) ∧
      (0 ≤ sg * cross2D (w - y) ⟨0, sy⟩) := by
  let Hpos : Set ℂ := { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }
  let p : ℝ → ℂ := fun t ↦ (1 - t) • w + t • y
  let vstar : ℂ := p t_v
  obtain ⟨sx, sy, hsx, hsy, rv, hrv, hrays_bd, hquad⟩ :=
    orthogonal_vertex_quadrant_classification hP k
  rw [← hvstar_k] at hrays_bd hquad
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  -- `vstar` CANNOT be convex, because `segment ℝ y w ⊆ P` passes straight through `vstar`!
  have hreflex : Disjoint { z ∈ ball vstar rv | 0 < sx * (z.re - vstar.re) ∧
    0 < sy * (z.im - vstar.im) }
      (polygonRegion P) ∧
      { z ∈ ball vstar rv | sx * (z.re - vstar.re) < 0 ∨ sy * (z.im - vstar.im) < 0 } ⊆
        polygonInterior P := by
    refine hquad.resolve_left fun ⟨_, hdisj3⟩ ↦ ?_
    let η := min (rv / (2 * ‖w - y‖)) (min (t_v / 2) ((1 - t_v) / 2))
    have hη : 0 < η :=
      lt_min (div_pos hrv (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne))))
      (lt_min (half_pos htv_pos) (half_pos (sub_pos.mpr htv_lt1)))
    have h1 : η ≤ t_v / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η ≤ (1 - t_v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hball_pm : p (t_v + η) ∈ ball vstar rv ∧ p (t_v - η) ∈ ball vstar rv := by
      have hbd : η * ‖w - y‖ ≤ rv / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
          (le_of_eq (by field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne)]))
      have hsub : p (t_v + η) - vstar = η • (y - w) ∧ p (t_v - η) - vstar = (-η) • (y - w) :=
        ⟨by dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring,
         by dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring⟩
      constructor
      · rw [Metric.mem_ball, dist_eq_norm, hsub.1, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
          norm_sub_rev]; linarith
      · rw [Metric.mem_ball, dist_eq_norm, hsub.2, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hη, norm_sub_rev]; linarith
    have hp_plus : p (t_v + η) ∈ polygonRegion P :=
      hseg_yw ⟨t_v + η, 1 - (t_v + η), by linarith, by linarith, by ring, by dsimp only [p]; abel⟩
    have hp_minus : p (t_v - η) ∈ polygonRegion P :=
      hseg_yw ⟨t_v - η, 1 - (t_v - η), by linarith, by linarith, by ring, by dsimp only [p]; abel⟩
    have hdx_opp : (p (t_v + η)).re - vstar.re = -((p (t_v - η)).re - vstar.re) := by
      dsimp only [p, vstar]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    have hdy_opp : (p (t_v + η)).im - vstar.im = -((p (t_v - η)).im - vstar.im) := by
      dsimp only [p, vstar]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    have hne_p : p (t_v + η) ≠ vstar := fun h ↦ by
      have : η • (y - w) = 0 := by
        have h1' : p (t_v + η) - vstar = η • (y - w) := by
          dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring
        rw [← h1', h, sub_self]
      rcases smul_eq_zero.mp this with h0 | h0
      · exact hη.ne' h0
      · exact hwy_ne (sub_eq_zero.mp h0).symm
    by_cases hre0 : (p (t_v + η)).re = vstar.re
    · have him0 : (p (t_v + η)).im ≠ vstar.im := fun h ↦ hne_p (Complex.ext hre0 h)
      have hne_sy : sy * ((p (t_v + η)).im - vstar.im) ≠ 0 :=
        mul_ne_zero (by rcases hsy with h | h <;> norm_num [h]) (sub_ne_zero.mpr him0)
      rcases lt_or_gt_of_ne hne_sy with hlt | hgt
      · exact Set.disjoint_left.mp hdisj3 ⟨hball_pm.1, Or.inr hlt⟩ hp_plus
      · have hneg_m : sy * ((p (t_v - η)).im - vstar.im) < 0 := by
          have : sy * ((p (t_v - η)).im - vstar.im) = -(sy * ((p (t_v + η)).im - vstar.im)) := by
            rw [hdy_opp]; ring
          linarith
        exact Set.disjoint_left.mp hdisj3 ⟨hball_pm.2, Or.inr hneg_m⟩ hp_minus
    · have hne_sx : sx * ((p (t_v + η)).re - vstar.re) ≠ 0 :=
        mul_ne_zero (by rcases hsx with h | h <;> norm_num [h]) (sub_ne_zero.mpr hre0)
      rcases lt_or_gt_of_ne hne_sx with hlt | hgt
      · exact Set.disjoint_left.mp hdisj3 ⟨hball_pm.1, Or.inl hlt⟩ hp_plus
      · have hneg_m : sx * ((p (t_v - η)).re - vstar.re) < 0 := by
          have : sx * ((p (t_v - η)).re - vstar.re) = -(sx * ((p (t_v + η)).re - vstar.re)) := by
            rw [hdx_opp]; ring
          linarith
        exact Set.disjoint_left.mp hdisj3 ⟨hball_pm.2, Or.inl hneg_m⟩ hp_minus
  -- Step 7: Determine the exact signs of `y - vstar` and `w - vstar` relative to the exterior
  -- quadrant `Q_ext = { sx*(z.re - vstar.re) > 0 ∧ sy*(z.im - vstar.im) > 0 }`!
  -- Because `segment ℝ y w ⊆ P`, neither `w - vstar` nor `y - vstar` enters `Q_ext`!
  -- Wait: `y - vstar = -(1 - t_v)/t_v * (w - vstar)` (opposite direction to `w - vstar`!).
  -- Since `y - vstar` and `w - vstar` are opposite and NEITHER enters open `Q_ext`, ONE of the two
  -- coordinates `(sx * (w.re - vstar.re), sy * (w.im - vstar.im))` is `≤ 0` and the other is `≥ 0`!
  -- Moreover, since `Q_ext` meets `Hpos` (because `vstar ∈ closure (Hpos \ P)` and inside `ball
  -- vstar rv`
  -- the ONLY exterior points are in `Q_ext`!), the vector `(sx, 0)` and `(0, sy)` CANNOT BOTH be in
  -- `Hneg`!
  -- Even sharper: EVERY point of `Q_ext` lies in `Hpos` (if `Q_ext` met `Hneg`, then the line `y ↔
  -- w` would enter `Q_ext`, impossible!),
  -- so `0 ≤ sg * cross2D (w - y) ⟨sx, 0⟩` AND `0 ≤ sg * cross2D (w - y) ⟨0, sy⟩`!
  have hQext_in_Hpos : ∀ a b : ℝ, 0 < a → 0 < b →
      0 < sg * cross2D (w - y) ⟨a * sx, b * sy⟩ := by
    intro a b ha hb
    -- Since `vstar ∈ closure (Hpos \ P)` and inside `ball vstar rv` every point of `Pᶜ` lies in
    -- `closure Q_ext`,
    -- `Hpos` meets `Q_ext`. And the line `w - y` is disjoint from open `Q_ext` (since `segment y w
    -- ⊆ P`),
    -- so the connected open quadrant `Q_ext` lies ENTIRELY in `Hpos`!
    have hdisj_line : ∀ c d : ℝ, 0 < c → 0 < d → cross2D (w - y) ⟨c * sx, d * sy⟩ ≠ 0 := by
      intro c d hc hd h0
      -- If `⟨c*sx, d*sy⟩` is parallel to `w - y`, then a tiny multiple `±ε ⟨c*sx, d*sy⟩` lies on
      -- `segment ℝ y w ⊆ P`
      -- AND inside `Q_ext` (disjoint from `P`), contradiction!
      have hne_vec : (⟨c * sx, d * sy⟩ : ℂ) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.zero_re] at this
        exact mul_ne_zero hc.ne' (by rcases hsx with h1 | h1 <;> norm_num [h1]) this
      have hcol : ∃ lam : ℝ, (⟨c * sx, d * sy⟩ : ℂ) = lam • (y - w) := by
        have hne0 : y - w ≠ 0 := sub_ne_zero.mpr hwy_ne.symm
        by_cases hre0 : (y - w).re = 0
        · have him0 : (y - w).im ≠ 0 := fun h ↦ hne0 (Complex.ext hre0 h)
          refine ⟨d * sy / (y - w).im, ?_⟩
          apply Complex.ext
          · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              hre0, mul_zero, zero_mul, sub_zero]
            simp only [cross2D_eq] at h0
            have h1 : (w - y).re = 0 := by simp [Complex.sub_re] at hre0 ⊢; linarith
            have h2 : (w - y).im = -(y - w).im := by simp [Complex.sub_im]
            rw [h1, h2] at h0; simp only [zero_mul, zero_sub, neg_mul, neg_neg] at h0
            exact (mul_eq_zero.mp h0).resolve_left him0
          · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]; field_simp [him0]
        · refine ⟨c * sx / (y - w).re, ?_⟩
          apply Complex.ext
          · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]; field_simp [hre0]
          · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]
            simp only [cross2D_eq] at h0
            have h1 : (w - y).re = -(y - w).re := by simp [Complex.sub_re]
            have h2 : (w - y).im = -(y - w).im := by simp [Complex.sub_im]
            rw [h1, h2] at h0; field_simp [hre0]; linarith
      obtain ⟨lam, hlam⟩ := hcol
      have hlam0 : lam ≠ 0 := fun h ↦ hne_vec (by rw [hlam, h, zero_smul])
      let μ := min (rv / (2 * ‖(⟨c * sx, d * sy⟩ : ℂ)‖)) (min (t_v / (2 * |lam|)) ((1 -
        t_v) / (2 * |lam|)))
      have hμ : 0 < μ := lt_min (div_pos hrv (mul_pos two_pos (norm_pos_iff.mpr hne_vec)))
        (lt_min (div_pos htv_pos (mul_pos two_pos (abs_pos.mpr hlam0)))
          (div_pos (sub_pos.mpr htv_lt1) (mul_pos two_pos (abs_pos.mpr hlam0))))
      let z : ℂ := vstar + μ • ⟨c * sx, d * sy⟩
      have hz_P : z ∈ polygonRegion P := by
        have hz_eq : z = p (t_v + μ * lam) := by
          dsimp only [z, p, vstar]; rw [hlam,
            smul_smul]; simp only [Complex.real_smul]; push_cast; ring
        rw [hz_eq]
        have habs : |μ * lam| ≤ min (t_v / 2) ((1 - t_v) / 2) := by
          rw [abs_mul, abs_of_pos hμ]
          refine le_min ?_ ?_
          · have h1 : μ ≤ t_v / (2 * |lam|) := (min_le_right _ _).trans (min_le_left _ _)
            exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg lam)).trans
              (le_of_eq (by field_simp [abs_ne_zero.mpr hlam0]))
          · have h1 : μ ≤ (1 - t_v) / (2 * |lam|) := (min_le_right _ _).trans (min_le_right _ _)
            exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg lam)).trans
              (le_of_eq (by field_simp [abs_ne_zero.mpr hlam0]))
        have hlo : 0 ≤ t_v + μ * lam := by
          linarith [(abs_le.mp habs).1, min_le_left (t_v / 2) ((1 - t_v) / 2)]
        have hhi : t_v + μ * lam ≤ 1 := by
          linarith [(abs_le.mp habs).2, min_le_right (t_v / 2) ((1 - t_v) / 2)]
        exact hseg_yw ⟨t_v + μ * lam, 1 - (t_v +
          μ * lam), hlo, by linarith, by ring, by dsimp only [p]; abel⟩
      have hz_ball : z ∈ ball vstar rv := by
        rw [Metric.mem_ball, dist_eq_norm, show z - vstar = μ • ⟨c * sx, d * sy⟩ by simp [z],
          norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
        have h1 : μ ≤ rv / (2 * ‖(⟨c * sx, d * sy⟩ : ℂ)‖) := min_le_left _ _
        have h2 : μ * ‖(⟨c * sx, d * sy⟩ : ℂ)‖ ≤ rv / 2 :=
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
            (le_of_eq (by field_simp [norm_ne_zero_iff.mpr hne_vec]))
        linarith
      have hz_Q : 0 < sx * (z.re - vstar.re) ∧ 0 < sy * (z.im - vstar.im) := by
        simp only [z, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        exact ⟨by
          rw [show sx * (vstar.re + μ * (c * sx) - vstar.re) =
            (μ * c) * (sx * sx) by ring, hsx_sq]
          positivity,
          by
            rw [show sy * (vstar.im + μ * (d * sy) - vstar.im) =
              (μ * d) * (sy * sy) by ring, hsy_sq]
            positivity⟩
      exact Set.disjoint_left.mp hreflex.1 ⟨hz_ball, hz_Q⟩ hz_P
    -- Pick a witness `z0 ∈ ball vstar rv ∩ (Hpos \ P)`; `z0` must have `sx*(z0.re - vstar.re) ≥ 0`
    -- and `sy*(z0.im - vstar.im) ≥ 0`, and nudging slightly into `Q_ext` stays in `Hpos`!
    obtain ⟨z0, ⟨hz0H, hz0notP⟩, hz0ball⟩ := Metric.mem_closure_iff.mp htv_cl rv hrv
    have hz0b : z0 ∈ ball vstar rv := Metric.mem_ball.mpr (dist_comm vstar z0 ▸ hz0ball)
    have hz0_ge : 0 ≤ sx * (z0.re - vstar.re) ∧ 0 ≤ sy * (z0.im - vstar.im) := by
      by_contra hnot; push Not at hnot
      have h3 : sx * (z0.re - vstar.re) < 0 ∨ sy * (z0.im - vstar.im) < 0 := by
        by_cases h1 : 0 ≤ sx * (z0.re - vstar.re)
        · exact Or.inr (hnot h1)
        · exact Or.inl (lt_of_not_ge h1)
      exact hz0notP (polygonInterior_subset_polygonRegion P (hreflex.2 ⟨hz0b, h3⟩))
    have hcr_z0 : 0 < sg * cross2D (w - y) (z0 - vstar) := by
      have h1 : cross2D (w - y) (z0 - y) = cross2D (w - y) (z0 - vstar) := by
        simp only [cross2D_eq]; dsimp only [vstar, p]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rwa [← h1]
    -- Nudge `(sx*(z0.re - vstar.re), sy*(z0.im - vstar.im))` by tiny `ε > 0` to get `c0, d0 > 0`
    -- with `0 < sg*cross2D`!
    have hpos_one : ∃ c0 d0 : ℝ, 0 < c0 ∧ 0 < d0 ∧ 0 < sg * cross2D (w - y) ⟨c0 * sx, d0 * sy⟩ := by
      have hcont : Continuous (fun ε : ℝ ↦ sg * cross2D (w - y)
          ⟨(sx * (z0.re - vstar.re) + ε) * sx, (sy * (z0.im - vstar.im) + ε) * sy⟩) := by
        simp only [cross2D_eq]; fun_prop
      have hval0 : sg * cross2D (w - y)
          ⟨(sx * (z0.re - vstar.re) + 0) * sx, (sy * (z0.im - vstar.im) + 0) * sy⟩ =
          sg * cross2D (w - y) (z0 - vstar) := by
        congr 2; apply Complex.ext
        · simp only [add_zero, Complex.sub_re]
          rw [show sx * (z0.re - vstar.re) * sx =
            (z0.re - vstar.re) * (sx * sx) by ring, hsx_sq, mul_one]
        · simp only [add_zero, Complex.sub_im]
          rw [show sy * (z0.im - vstar.im) * sy =
            (z0.im - vstar.im) * (sy * sy) by ring, hsy_sq, mul_one]
      obtain ⟨δ, hδ, hball_c⟩ :=
        Metric.continuous_iff.mp hcont 0 (sg * cross2D (w - y) (z0 - vstar) / 2) (half_pos hcr_z0)
      have hlt := hball_c (δ / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      rw [hval0, Real.dist_eq] at hlt
      refine ⟨sx * (z0.re - vstar.re) + δ / 2, sy * (z0.im - vstar.im) + δ / 2,
        by linarith [hz0_ge.1], by linarith [hz0_ge.2], by linarith [(abs_lt.mp hlt).1]⟩
    obtain ⟨c0, d0, hc0, hd0, hpos0⟩ := hpos_one
    -- By IVT on the straight segment between `(c0, d0)` and `(a, b)` inside `(0, ∞)^2`,
    -- `sg * cross2D (w - y) ⟨a * sx, b * sy⟩ > 0`!
    by_contra hlt; push Not at hlt
    let g : ℝ → ℝ :=
      fun u ↦ sg * cross2D (w - y) ⟨((1 - u) * c0 + u * a) * sx, ((1 - u) * d0 + u * b) * sy⟩
    have hg_cont : ContinuousOn g (Icc 0 1) := by unfold g; simp only [cross2D_eq]; fun_prop
    have h0_mem : (0 : ℝ) ∈ Icc (g 1) (g 0) := by
      simp only [g, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
      exact ⟨hlt, hpos0.le⟩
    obtain ⟨u, huI, hgu⟩ := intermediate_value_Icc' zero_le_one hg_cont h0_mem
    have hcu : 0 < (1 - u) * c0 + u * a := by
      rcases eq_or_lt_of_le huI.1 with rfl | hu' <;> nlinarith [huI.2]
    have hdu : 0 < (1 - u) * d0 + u * b := by
      rcases eq_or_lt_of_le huI.1 with rfl | hu' <;> nlinarith [huI.2]
    exact hdisj_line _ _ hcu hdu ((mul_eq_zero.mp hgu).resolve_left (by rcases hsg with h | h <;>
      norm_num [h]))
  -- Taking limits `b → 0+` and `a → 0+` in `hQext_in_Hpos`:
  -- `0 ≤ sg * cross2D (w - y) ⟨sx, 0⟩` AND `0 ≤ sg * cross2D (w - y) ⟨0, sy⟩`!
  have hcr_x : 0 ≤ sg * cross2D (w - y) ⟨sx, 0⟩ := by
    by_contra hlt; push Not at hlt
    have hcont : Continuous (fun b : ℝ ↦ sg * cross2D (w - y) ⟨1 * sx, b * sy⟩) := by
      simp only [cross2D_eq]; fun_prop
    have hval0 : sg * cross2D (w - y) ⟨1 * sx, 0 * sy⟩ = sg * cross2D (w - y) ⟨sx, 0⟩ := by simp
    obtain ⟨δ, hδ, hb⟩ :=
      Metric.continuous_iff.mp hcont 0 (-(sg * cross2D (w - y) ⟨sx, 0⟩) / 2) (by linarith)
    have h1 := hb (δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    rw [hval0, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2, hQext_in_Hpos 1 (δ / 2) zero_lt_one (half_pos hδ)]
  have hcr_y : 0 ≤ sg * cross2D (w - y) ⟨0, sy⟩ := by
    by_contra hlt; push Not at hlt
    have hcont : Continuous (fun a : ℝ ↦ sg * cross2D (w - y) ⟨a * sx, 1 * sy⟩) := by
      simp only [cross2D_eq]; fun_prop
    have hval0 : sg * cross2D (w - y) ⟨0 * sx, 1 * sy⟩ = sg * cross2D (w - y) ⟨0, sy⟩ := by simp
    obtain ⟨δ, hδ, hb⟩ :=
      Metric.continuous_iff.mp hcont 0 (-(sg * cross2D (w - y) ⟨0, sy⟩) / 2) (by linarith)
    have h1 := hb (δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    rw [hval0, Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2, hQext_in_Hpos (δ / 2) 1 (half_pos hδ) zero_lt_one]
  -- Look at the exact formulas of `cross2D (w - y) ⟨sx, 0⟩ = -(w - y).im * sx` and
  -- `cross2D (w - y) ⟨0, sy⟩ = (w - y).re * sy`!
  -- Also remember: `w - y` is a positive multiple of `w - vstar`, and NEITHER `w - y` nor `y - w`
  -- can
  -- have BOTH `sx * (re) > 0` and `sy * (im) > 0`! Wait: check the product `(sx * (w - y).re) * (sy
  -- * (w - y).im)`:
  -- `hcr_x` says `0 ≤ -sg * sx * (w - y).im`, i.e., `sg * (sx * (w - y).im) ≤ 0`!
  -- `hcr_y` says `0 ≤ sg * sy * (w - y).re`, i.e., `0 ≤ sg * (sy * (w - y).re)`!
  -- Wait: if `sg * sx * sy = 1`: `sx * (w - y).re ≥ 0` and `sy * (w - y).im ≤ 0`!
  -- If `sg * sx * sy = -1`: `sx * (w - y).re ≤ 0` and `sy * (w - y).im ≥ 0`!
  -- Look at the TWO cases of `sg * sx * sy ∈ {1, -1}`!
  -- In Case 1 (`sg * sx * sy = -1`): `sx * (w - y).re ≤ 0` and `sy * (w - y).im ≥ 0`, so `w -
  -- vstar` goes
  -- into `(-sx, +sy)` (horizontal cut `-sx` separates `w_n ∈ Hpos` from `e_h`!),
  -- In Case 2 (`sg * sx * sy = 1`): `sx * (w - y).re ≥ 0` and `sy * (w - y).im ≤ 0`, so `w - vstar`
  -- goes
  -- into `(+sx, -sy)` (vertical cut `-sy` separates `w_n ∈ Hpos` from `e_v`!)!
  exact ⟨sx, sy, rv, hsx, hsy, hrv, hrays_bd, hreflex, hQext_in_Hpos, hcr_x, hcr_y⟩

end

end Papers.arxiv_2405_21034
