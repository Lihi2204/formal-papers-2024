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

public import Papers.arxiv_2405_21034.OrthogonalVisibilityBase

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Geometry.Polygon.Simple
import TauCeti.Topology.FilledHull

/-!
# Reflex Shadow-Ray Extraction for Unseen Points (Section 3)

This module proves the core geometric ray-blocking lemma used in the backward direction of
Lemma 1 (`arXiv:2405.21034`, `main.tex:65-71`): whenever a compact path-connected set
`X ⊆ polygonRegion P` containing `s` fails to see all of `polygonRegion P`, there exists a
`ReflexShadowRay` witness with an unseen interior point `y`, a blocking reflex vertex `vstar`,
and a uniform interior tube connecting `s` into the open half-plane `Hpos` near `vstar`.

## Main results
* `exists_reflex_shadow_ray_of_not_see_all`: constructs a `ReflexShadowRay` whenever
  `visibilityRegion (polygonRegion P) X ≠ polygonRegion P`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

private lemma shadow_ray_incident_cuts {P : SimplePolygon ℝ ℂ}
    (hP : IsOrthogonalPolygon P) {vstar : ℂ} {k : Fin P.numVertices} {sx sy rv : ℝ}
    (hvstar_k : vstar = P.toPolygon k) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hrv : 0 < rv)
    (hreflex :
      Disjoint { z ∈ ball vstar rv | 0 < sx * (z.re - vstar.re) ∧ 0 < sy * (z.im - vstar.im) }
        (polygonRegion P) ∧
      { z ∈ ball vstar rv | sx * (z.re - vstar.re) < 0 ∨ sy * (z.im - vstar.im) < 0 } ⊆
        polygonInterior P) :
    ∃ (iH iV : Fin P.numVertices) (bH bV : Bool),
      cutStart P iH bH = vstar ∧ cutDir P iH bH = ⟨-sx, 0⟩ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
        cutStart P iH bH + t • cutDir P iH bH ∈ polygonInterior P) ∧
      cutStart P iV bV = vstar ∧ cutDir P iV bV = ⟨0, -sy⟩ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε,
        cutStart P iV bV + t • cutDir P iV bV ∈ polygonInterior P) := by
  have hsx_sq : sx * sx = 1 := by rcases hsx with h | h <;> simp [h]
  have hsy_sq : sy * sy = 1 := by rcases hsy with h | h <;> simp [h]
  -- Step 8: Extract the two incident edges `(iH, bH)` (along `+sx`, cut `-sx`) and `(iV, bV)`
  -- (along `+sy`, cut `-sy`) at `vstar = P k`!
  let iprev := (finRotate P.numVertices).symm k
  have hrot : finRotate P.numVertices iprev = k := (finRotate P.numVertices).apply_symm_apply k
  have hinc_pair : ∃ (iH iV : Fin P.numVertices) (bH bV : Bool),
      cutStart P iH bH = vstar ∧ cutDir P iH bH = ⟨-sx, 0⟩ ∧
      cutStart P iV bV = vstar ∧ cutDir P iV bV = ⟨0, -sy⟩ := by
    -- Check which of `(k, false)` and `(iprev, true)` is horizontal vs vertical!
    have hcheck_dir : ∀ (j : Fin P.numVertices) (b : Bool), cutStart P j b = vstar →
        cutDir P j b = ⟨-sx, 0⟩ ∨ cutDir P j b = ⟨0, -sy⟩ := by
      intro j b hjv
      -- `cutPrev P j b` lies on `segment ℝ (P j) (P (j+1)) ⊆ polygonBoundary P`, so for small `t >
      -- 0`,
      -- `vstar - t • cutDir P j b ∈ polygonBoundary P` — which MUST be one of the two edge rays
      -- `⟨vstar.re + t*sx, vstar.im⟩`
      -- or `⟨vstar.re, vstar.im + t*sy⟩` (since the other two rays `⟨-sx, 0⟩` and `⟨0, -sy⟩` lie in
      -- `polygonInterior P`!)!
      have hne : cutStart P j b ≠ cutPrev P j b := by
        cases b <;> simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte]
        · exact polygon_edge_endpoints_ne P j
        · exact (polygon_edge_endpoints_ne P j).symm
      have hnp : 0 < ‖cutStart P j b - cutPrev P j b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let t := min (rv / 2) (‖cutStart P j b - cutPrev P j b‖ / 2)
      have ht : 0 < t := lt_min (half_pos hrv) (half_pos hnp)
      have hpt_bd : vstar - t • cutDir P j b ∈ polygonBoundary P := by
        have hmem_seg : vstar - t • cutDir P j b ∈ segment ℝ (cutStart P j b) (cutPrev P j b) := by
          let α := t / ‖cutStart P j b - cutPrev P j b‖
          refine ⟨1 - α, α,
            sub_nonneg.mpr ((div_le_one hnp).mpr ((min_le_right _ _).trans (by linarith))),
            div_nonneg ht.le hnp.le, by ring, ?_⟩
          have h1 : (‖cutStart P j b - cutPrev P j b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnp.ne'
          have hmul : cutStart P j b - cutPrev P j b =
              (‖cutStart P j b - cutPrev P j b‖ : ℂ) * cutDir P j b := by
            rw [cutDir_eq_div]; exact (mul_div_cancel₀ _ h1).symm
          have hprev : cutPrev P j b =
            vstar - (‖cutStart P j b - cutPrev P j b‖ : ℂ) * cutDir P j b := by
            rw [← hjv, ← hmul]; ring
          rw [hjv, hprev]; simp only [α, Complex.real_smul]; push_cast; field_simp [hnp.ne']; ring
        have hseg_bd : segment ℝ (cutStart P j b) (cutPrev P j b) ⊆ polygonBoundary P := by
          cases b
          · exact edge_segment_subset_polygonBoundary P j
          · rw [cutStart_eq_ite, cutPrev_eq_ite]; simp only [↓reduceIte]; rw [segment_symm]
            exact edge_segment_subset_polygonBoundary P j
        exact hseg_bd hmem_seg
      rcases cutDir_axis_unit hP j b with ⟨hre, him⟩ | ⟨hre, him⟩
      · right
        have him_val : (cutDir P j b).im = sy ∨ (cutDir P j b).im = -sy := by
          rcases (abs_eq zero_le_one).mp him with h1 | h1 <;> rcases hsy with h2 | h2 <;> simp [h1,
            h2]
        rcases him_val with h_eq | h_eq
        · exfalso
          have hpt_in : vstar - t • cutDir P j b ∈ polygonInterior P := by
            apply hreflex.2; refine ⟨?_, Or.inr ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_eq_abs, abs_of_pos ht]
              have hdn : ‖cutDir P j b‖ = 1 := by
                have hsq : ‖cutDir P j b‖ ^ 2 = 1 := by
                  rw [Complex.sq_norm, Complex.normSq_apply, hre, zero_mul, zero_add, ← sq,
                    ← sq_abs, him]; norm_num
                nlinarith [norm_nonneg (cutDir P j b)]
              rw [hdn, mul_one]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrv)
            · simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, h_eq, zero_mul, add_zero]
              rw [show sy * (vstar.im - t * sy - vstar.im) =
                -t * (sy * sy) by ring, hsy_sq]; linarith
          exact (polygonInterior_eq_sdiff P ▸ hpt_in).2 hpt_bd
        · exact Complex.ext hre h_eq
      · left
        have hre_val : (cutDir P j b).re = sx ∨ (cutDir P j b).re = -sx := by
          rcases (abs_eq zero_le_one).mp hre with h1 | h1 <;> rcases hsx with h2 | h2 <;> simp [h1,
            h2]
        rcases hre_val with h_eq | h_eq
        · exfalso
          have hpt_in : vstar - t • cutDir P j b ∈ polygonInterior P := by
            apply hreflex.2; refine ⟨?_, Or.inl ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_eq_abs, abs_of_pos ht]
              have hdn : ‖cutDir P j b‖ = 1 := by
                have hsq : ‖cutDir P j b‖ ^ 2 = 1 := by
                  rw [Complex.sq_norm, Complex.normSq_apply, him, zero_mul, add_zero, ← sq,
                    ← sq_abs, hre]; norm_num
                nlinarith [norm_nonneg (cutDir P j b)]
              rw [hdn, mul_one]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrv)
            · simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, h_eq, zero_mul, sub_zero]
              rw [show sx * (vstar.re - t * sx - vstar.re) =
                -t * (sx * sx) by ring, hsx_sq]; linarith
          exact (polygonInterior_eq_sdiff P ▸ hpt_in).2 hpt_bd
        · exact Complex.ext h_eq him
    have hv1 : cutStart P k false = vstar := hvstar_k.symm
    have hv2 : cutStart P iprev true = vstar := by simp [cutStart_eq_ite, hrot, hvstar_k]
    have h1 := hcheck_dir k false hv1
    have h2 := hcheck_dir iprev true hv2
    have hne_dirs : cutDir P k false ≠ cutDir P iprev true := by
      intro heq
      rcases orthogonal_vertex_incident_dirs hP k with ⟨⟨hre_p, _⟩, ⟨him_n, _⟩⟩ | ⟨⟨him_p, _⟩,
        ⟨hre_n, _⟩⟩
      · have h1im : (cutDir P k false).im = 0 := by
          rw [cutDir_eq_div]
          simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte,
            Complex.div_ofReal_im, Complex.sub_im, him_n, sub_self, zero_div]
        have h2re : (cutDir P iprev true).re = 0 := by
          rw [cutDir_eq_div]; simp only [cutStart_eq_ite, cutPrev_eq_ite, hrot, ↓reduceIte,
            Complex.div_ofReal_re, Complex.sub_re]
          rw [hre_p, sub_self, zero_div]
        rw [← heq] at h2re
        rcases cutDir_axis_unit hP k false with ⟨_, him⟩ | ⟨hre, _⟩
        · rw [h1im] at him; simp at him
        · rw [h2re] at hre; simp at hre
      · have h1re : (cutDir P k false).re = 0 := by
          rw [cutDir_eq_div]
          simp only [cutStart_eq_ite, cutPrev_eq_ite, Bool.false_eq_true, ↓reduceIte,
            Complex.div_ofReal_re, Complex.sub_re, hre_n, sub_self, zero_div]
        have h2im : (cutDir P iprev true).im = 0 := by
          rw [cutDir_eq_div]; simp only [cutStart_eq_ite, cutPrev_eq_ite, hrot, ↓reduceIte,
            Complex.div_ofReal_im, Complex.sub_im]
          rw [him_p, sub_self, zero_div]
        rw [← heq] at h2im
        rcases cutDir_axis_unit hP k false with ⟨_, him⟩ | ⟨hre, _⟩
        · rw [h2im] at him; simp at him
        · rw [h1re] at hre; simp at hre
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (hne_dirs (h1.trans h2.symm))
    · exact ⟨k, iprev, false, true, hv1, h1, hv2, h2⟩
    · exact ⟨iprev, k, true, false, hv2, h2, hv1, h1⟩
    · exact False.elim (hne_dirs (h1.trans h2.symm))
  obtain ⟨iH, iV, bH, bV, hvH, hdH, hvV, hdV⟩ := hinc_pair
  -- Both `(iH, bH)` and `(iV, bV)` immediately enter `polygonInterior P`!
  have henter_H : ∃ ε : ℝ, 0 < ε ∧
    ∀ t ∈ Ioo (0 : ℝ) ε, cutStart P iH bH + t • cutDir P iH bH ∈ polygonInterior P := by
    refine ⟨rv / 2, half_pos hrv, fun t ht ↦ ?_⟩
    rw [hvH, hdH]; apply hreflex.2; refine ⟨?_, Or.inl ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
      have hn : ‖(⟨-sx, 0⟩ : ℂ)‖ = 1 := by
        have hsq : ‖(⟨-sx, 0⟩ : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, add_zero]
          have : -sx * -sx = sx * sx := by ring
          rw [this, hsx_sq]
        nlinarith [norm_nonneg (⟨-sx, 0⟩ : ℂ)]
      rw [hn, mul_one]; linarith [ht.2]
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      rw [show sx * (vstar.re + t * -sx - vstar.re) =
        -t * (sx * sx) by ring, hsx_sq]; linarith [ht.1]
  have henter_V : ∃ ε : ℝ, 0 < ε ∧
    ∀ t ∈ Ioo (0 : ℝ) ε, cutStart P iV bV + t • cutDir P iV bV ∈ polygonInterior P := by
    refine ⟨rv / 2, half_pos hrv, fun t ht ↦ ?_⟩
    rw [hvV, hdV]; apply hreflex.2; refine ⟨?_, Or.inr ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1]
      have hn : ‖(⟨0, -sy⟩ : ℂ)‖ = 1 := by
        have hsq : ‖(⟨0, -sy⟩ : ℂ)‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp only [mul_zero, zero_add]
          have : -sy * -sy = sy * sy := by ring
          rw [this, hsy_sq]
        nlinarith [norm_nonneg (⟨0, -sy⟩ : ℂ)]
      rw [hn, mul_one]; linarith [ht.2]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, add_zero]
      rw [show sy * (vstar.im + t * -sy - vstar.im) =
        -t * (sy * sy) by ring, hsy_sq]; linarith [ht.1]
  exact ⟨iH, iV, bH, bV, hvH, hdH, henter_H, hvV, hdV, henter_V⟩

/-- Steps 9–10: construct the uniform interior `Hpos`-tube along `segment ℝ w vstar` and join `s`
into `Hpos` arbitrarily close to `vstar` while staying inside `(P \ Vy) ∪ (int P ∩ Hpos)`. -/
private lemma shadow_ray_shift_tube {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {s s' y w : ℂ} {sg tstar t_close rw_b t_v : ℝ} {γ : Path y s'}
    (hsg : sg = 1 ∨ sg = -1) (hwy_ne : w ≠ y) (hrw_b : 0 < rw_b)
    (htstar_Icc : tstar ∈ Icc (0 : ℝ) 1) (ht_close_gt : tstar < t_close) (ht_close_le1 : t_close ≤
      1)
    (hw_eq : w = γ ⟨tstar, htstar_Icc⟩)
    (hγ_int : ∀ u : I, γ u ∈ polygonInterior P)
    (hseg_ss'_sub : segment ℝ s s' ⊆ polygonRegion P \ visibilityRegion (polygonRegion P) {y})
    (htstar_ge : ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1,
      γ ⟨t, ht⟩ ∈ visibilityRegion (polygonRegion P) {y} → t ≤ tstar)
    (hsg_pos : ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1, tstar < t → t ≤ t_close →
      0 < sg * cross2D (w - y) (γ ⟨t, ht⟩ - y))
    (htv_pos : 0 < t_v) (htv_lt1 : t_v < 1)
    (htv_inf : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • w + t • y ∈
        closure ({ z : ℂ | 0 < sg * cross2D (w - y) (z - y) } \ polygonRegion P) → t_v ≤ t) :
    (∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < t_v →
      ∃ r_t > 0, ∀ t ∈ Icc 0 (t_v - δ₀),
        ∀ z ∈ ball ((1 - t) • w + t • y) r_t,
          0 < sg * cross2D (w - y) (z - y) → z ∈ polygonInterior P) ∧
    (∀ δ_v : ℝ, 0 < δ_v → δ_v < t_v * ‖w - y‖ →
      ∃ ε_v : ℝ, 0 < ε_v ∧ ∀ ε' ∈ Ioo (0 : ℝ) ε_v,
        JoinedIn
          ((polygonRegion P \ visibilityRegion (polygonRegion P) {y}) ∪
            (polygonInterior P ∩ { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }))
          s
          (((1 - t_v) • w + t_v • y) +
            δ_v • ((w - y) / (‖w - y‖ : ℂ)) +
            ε' • (⟨-(sg * ((w - y) / (‖w - y‖ : ℂ)).im),
              sg * ((w - y) / (‖w - y‖ : ℂ)).re⟩ : ℂ))) := by
  let Vy : Set ℂ := visibilityRegion (polygonRegion P) {y}
  let Hpos : Set ℂ := { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }
  let p : ℝ → ℂ := fun t ↦ (1 - t) • w + t • y
  let vstar : ℂ := p t_v
  have hp_cont : Continuous p := by unfold p; fun_prop
  -- Step 9: Unified construction of the shifted `Hpos`-path from `s` (via `s'`, `γ([t_close, 1])`,
  -- and a tiny offset into `Hpos` parallel to `segment ℝ w vstar`) into `Hpos` near `vstar`!
  -- Because `∀ t ∈ [0, t_v), p t ∉ closure (Hpos \ P)`, compactness of `[0, t_v - δ₀]` gives a
  -- uniform tube `Hpos ∩ thickening r_tube (segment ℝ w (p (t_v - δ₀))) ⊆ polygonInterior P`!
  have hshift_tube : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < t_v →
      ∃ r_t > 0, ∀ t ∈ Icc 0 (t_v - δ₀),
        ∀ z ∈ ball (p t) r_t, z ∈ Hpos → z ∈ polygonInterior P := by
    intro δ₀ hδ₀ hδ₀_lt
    let K : Set ℂ := p '' Icc 0 (t_v - δ₀)
    have hK_comp : IsCompact K := isCompact_Icc.image hp_cont
    have hK_disj : Disjoint K (closure (Hpos \ polygonRegion P)) :=
      Set.disjoint_left.mpr fun z hzK hzcl ↦ by
      rcases hzK with ⟨t, htI, rfl⟩
      have : t_v ≤ t := htv_inf t ⟨htI.1, htI.2.trans (by linarith)⟩ hzcl
      linarith [htI.2]
    -- Since `K` is compact and `closure (Hpos \ P)` is closed and disjoint from `K`, there exists
    -- `r_t > 0`
    -- such that `∀ z ∈ K, ball z r_t ∩ (Hpos \ P) = ∅`!
    have hex_r : ∃ r_t > 0, ∀ t ∈ Icc 0 (t_v -
      δ₀), Disjoint (ball (p t) r_t) (closure (Hpos \ polygonRegion P)) := by
      have hopen_U : IsOpen (closure (Hpos \ polygonRegion P))ᶜ := isClosed_closure.isOpen_compl
      have hsub_U : K ⊆ (closure (Hpos \ polygonRegion P))ᶜ := fun z hzK hcl ↦
        Set.disjoint_left.mp hK_disj hzK hcl
      -- Cover `K` by `ball x (r_x / 2)` where `ball x r_x ⊆ U`!
      have hcov : ∀ z ∈ K, ∃ r_z > 0, ball z r_z ⊆ (closure (Hpos \ polygonRegion P))ᶜ :=
        fun z hz ↦ Metric.mem_nhds_iff.mp (hopen_U.mem_nhds (hsub_U hz))
      choose rz hrz_pos hrz_sub using hcov
      have hsub_cov : K ⊆ ⋃ (z : K), ball z.1 (rz z.1 z.2 / 2) := fun z hz ↦
        mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hrz_pos z hz))⟩
      obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ ball z.1 (rz z.1 z.2 / 2))
        (fun _ ↦ isOpen_ball) hsub_cov
      have hF_ne : F.Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
        have hwK : w ∈ K := ⟨0, ⟨le_rfl, by linarith⟩, by simp [p]⟩
        have := hF_cov hwK; simp [hE] at this
      let S := F.image fun z : K ↦ rz z.1 z.2 / 2
      have hSne : S.Nonempty := hF_ne.image _
      let r_t := S.min' hSne
      have hrt_pos : 0 < r_t := by
        obtain ⟨z, _, hz_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        dsimp only [r_t]; rw [← hz_eq]; exact half_pos (hrz_pos z.1 z.2)
      refine ⟨r_t, hrt_pos, fun t htI ↦ Set.disjoint_left.mpr fun q hqball hqcl ↦ ?_⟩
      have hptK : p t ∈ K := ⟨t, htI, rfl⟩
      have hmemF := hF_cov hptK
      simp only [mem_iUnion] at hmemF
      obtain ⟨z, hzF, hpt_bz⟩ := hmemF
      have hrt_le : r_t ≤ rz z.1 z.2 / 2 := Finset.min'_le S _ (Finset.mem_image_of_mem _ hzF)
      have hq_bz : q ∈ ball z.1 (rz z.1 z.2) := by
        rw [Metric.mem_ball] at hqball hpt_bz ⊢
        linarith [dist_triangle q (p t) z.1]
      exact hrz_sub z.1 z.2 hq_bz hqcl
    obtain ⟨r_t, hrt_pos, hrt_disj⟩ := hex_r
    refine ⟨r_t, hrt_pos, fun t htI z hzball hzH ↦ ?_⟩
    -- `ball z r'` inside `ball (p t) r_t ∩ Hpos` is contained in `polygonRegion P`, hence `z ∈
    -- polygonInterior P`!
    have hH_open : IsOpen Hpos := by
      have : Hpos = (fun z : ℂ ↦ sg * cross2D (w - y) (z - y)) ⁻¹' Ioi 0 := rfl
      rw [this]; exact isOpen_Ioi.preimage (by simp only [cross2D_eq]; fun_prop)
    have hsub_P : ball (p t) r_t ∩ Hpos ⊆ polygonRegion P := fun q ⟨hq1, hq2⟩ ↦ by
      by_contra hnotP
      exact Set.disjoint_left.mp (hrt_disj t htI) hq1 (subset_closure ⟨hq2, hnotP⟩)
    rw [← interior_polygonRegion]
    exact mem_interior.mpr ⟨ball (p t) r_t ∩ Hpos, hsub_P, isOpen_ball.inter hH_open, ⟨hzball, hzH⟩⟩
  -- Step 10: Construct the exact visibility cut `(iC, bC)` (either `(iH, bH)` or `(iV, bV)`) that
  let d_w : ℂ := (w - y) / (‖w - y‖ : ℂ)
  have hdw_norm : ‖d_w‖ = 1 := by
    have hne0 : ‖w - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne)
    simp only [d_w, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)),
      div_self hne0]
  have hwy_eq : w - y = ‖w - y‖ • d_w := by
    have hne0 : (‖w - y‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwy_ne))
    simpa [d_w, Complex.real_smul] using (mul_div_cancel₀ (w - y) hne0).symm
  -- Unit normal `n_H` pointing INTO `Hpos`: `sg * (-d_w.im, d_w.re)`!
  let nH : ℂ := ⟨-(sg * d_w.im), sg * d_w.re⟩
  have hnH_norm : ‖nH‖ = 1 := by
    have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> simp [h]
    have hdw2 : d_w.re ^ 2 + d_w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hdw_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have hsq : ‖nH‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [nH]
      have : -(sg * d_w.im) * -(sg * d_w.im) + sg * d_w.re * (sg * d_w.re) =
          (sg * sg) * (d_w.re ^ 2 + d_w.im ^ 2) := by ring
      rw [this, hsg2, hdw2, mul_one]
    nlinarith [norm_nonneg nH]
  have hnH_cross : ∀ α : ℝ, sg * cross2D (w - y) (α • nH) = α * ‖w - y‖ := by
    intro α
    have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> simp [h]
    have hdw2 : d_w.re ^ 2 + d_w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hdw_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    conv_lhs => rw [hwy_eq]
    simp only [cross2D_eq, nH, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination α * ‖w - y‖ * (d_w.re ^ 2 + d_w.im ^ 2) * hsg2 + α * ‖w - y‖ * hdw2
  -- Helper: connect `s` (through `s'` and `γ([t_close, 1])` and the `Hpos`-tube!) to ANY point
  -- `vstar + t_0 • d_w + ε_0 • nH` (for tiny `t_0, ε_0 > 0`) staying ENTIRELY inside `P \ (V({y}) ∪
  -- Hneg_closed)`
  -- (specifically: inside `(P \ Vy) ∪ (Hpos ∩ polygonInterior P)`!!)!
  have hs_join_Hpos_near_vstar : ∀ (δ_v : ℝ), 0 < δ_v → δ_v < t_v * ‖w - y‖ →
      ∃ ε_v : ℝ, 0 < ε_v ∧ ∀ ε' ∈ Ioo (0 : ℝ) ε_v,
        JoinedIn ((polygonRegion P \ Vy) ∪ (polygonInterior P ∩ Hpos)) s
          (vstar + δ_v • d_w + ε' • nH) := by
    intro δ_v hδv_pos hδv_lt
    let δ₀ := δ_v / ‖w - y‖
    have hwy_pos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy_ne)
    have hδ₀_pos : 0 < δ₀ := div_pos hδv_pos hwy_pos
    have hδ₀_lt : δ₀ < t_v := (div_lt_iff₀ hwy_pos).mpr hδv_lt
    obtain ⟨r_t, hrt_pos, hrt_int⟩ := hshift_tube δ₀ hδ₀_pos hδ₀_lt
    have hp_end : p (t_v - δ₀) = vstar + δ_v • d_w := by
      have h1 : p (t_v - δ₀) = vstar + δ₀ • (w - y) := by
        dsimp only [p, vstar]; simp only [Complex.real_smul]; push_cast; ring
      rw [h1, hwy_eq, smul_smul]; congr 2
      exact div_mul_cancel₀ δ_v hwy_pos.ne'
    let ε_v := min (r_t / 2) (rw_b / 2)
    have hεv_pos : 0 < ε_v := lt_min (half_pos hrt_pos) (half_pos hrw_b)
    refine ⟨ε_v, hεv_pos, fun ε' hε' ↦ ?_⟩
    -- 1. `s → s'` in `P \ Vy`.
    have hj1 : JoinedIn ((polygonRegion P \ Vy) ∪ (polygonInterior P ∩ Hpos)) s s' :=
      ⟨{ toFun := fun u ↦ (1 - (u : ℝ)) • s + (u : ℝ) • s'
         continuous_toFun := by fun_prop
         source' := by simp
         target' := by simp }, fun u ↦ Or.inl (hseg_ss'_sub ⟨1 - (u : ℝ), (u : ℝ),
           sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩)⟩
    -- 2. Pick `t_a ∈ (tstar, t_close]` so close to `tstar` that `γ(t_a) ∈ ball w ε_v`!
    obtain ⟨η_a, hηa_pos, hηa_cont⟩ :=
      Metric.continuous_iff.mp γ.continuous ⟨tstar, htstar_Icc⟩ ε_v hεv_pos
    let t_a := min t_close (tstar + η_a / 2)
    have hta_gt : tstar < t_a := lt_min ht_close_gt (by linarith)
    have hta_le : t_a ≤ t_close := min_le_left _ _
    have hta_Icc : t_a ∈ Icc (0 : ℝ) 1 := ⟨htstar_Icc.1.trans hta_gt.le, hta_le.trans ht_close_le1⟩
    have hγta_ball : γ ⟨t_a, hta_Icc⟩ ∈ ball w ε_v := hw_eq.symm ▸ hηa_cont ⟨t_a, hta_Icc⟩ (by
      change dist (⟨t_a, hta_Icc⟩ : I) ⟨tstar, htstar_Icc⟩ < η_a
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_right t_close (tstar + η_a / 2)])
    have hγta_Hpos : γ ⟨t_a, hta_Icc⟩ ∈ Hpos := hsg_pos t_a hta_Icc hta_gt hta_le
    -- `s' → γ(t_a)` backwards along `γ([t_a, 1])` in `P \ Vy`!
    have hj2 : JoinedIn ((polygonRegion P \ Vy) ∪ (polygonInterior P ∩ Hpos)) s' (γ ⟨t_a,
      hta_Icc⟩) := by
      refine ⟨{ toFun := fun u ↦ γ ⟨(1 - (u : ℝ)) * 1 + (u : ℝ) * t_a,
                  by nlinarith [u.2.1, u.2.2, hta_Icc.1], by nlinarith [u.2.1, u.2.2, hta_Icc.2]⟩
                continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
                source' := by
                  have h1 : (⟨(1 - ((0 : I) : ℝ)) * 1 + ((0 : I) : ℝ) * t_a,
                      by nlinarith [(0 : I).2.1, (0 : I).2.2, hta_Icc.1],
                      by nlinarith [(0 : I).2.1, (0 : I).2.2, hta_Icc.2]⟩ : I) = 1 :=
                    Subtype.ext (by simp)
                  rw [h1, γ.target]
                target' := by
                  have h1 : (⟨(1 - ((1 : I) : ℝ)) * 1 + ((1 : I) : ℝ) * t_a,
                      by nlinarith [(1 : I).2.1, (1 : I).2.2, hta_Icc.1],
                      by nlinarith [(1 : I).2.1, (1 : I).2.2, hta_Icc.2]⟩ : I) = ⟨t_a, hta_Icc⟩ :=
                    Subtype.ext (by simp)
                  rw [h1] }, fun u ↦ Or.inl ⟨polygonInterior_subset_polygonRegion P (hγ_int _),
                    fun hv ↦ ?_⟩⟩
      have hgt : tstar < (1 - (u : ℝ)) * 1 + (u : ℝ) * t_a := by nlinarith [u.2.1, u.2.2]
      exact not_le.mpr hgt (htstar_ge _
        ⟨by nlinarith [u.2.1, u.2.2, hta_Icc.1], by nlinarith [u.2.1, u.2.2, hta_Icc.2]⟩ hv)
    -- 3. `γ(t_a) → w + ε' • nH` straight segment inside `ball w r_t ∩ Hpos ⊆ polygonInterior P ∩
    -- Hpos`!
    have hj3 : JoinedIn ((polygonRegion P \ Vy) ∪ (polygonInterior P ∩ Hpos)) (γ ⟨t_a,
      hta_Icc⟩) (w + ε' • nH) := by
      have hw_eps_ball : w + ε' • nH ∈ ball w r_t := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε'.1, hnH_norm, mul_one]
        linarith [hε'.2, min_le_left (r_t / 2) (rw_b / 2)]
      have hγta_rt : γ ⟨t_a, hta_Icc⟩ ∈ ball w r_t :=
        Metric.ball_subset_ball (by linarith [min_le_left (r_t / 2) (rw_b / 2)]) hγta_ball
      have hw_eps_Hpos : w + ε' • nH ∈ Hpos := by
        change 0 < sg * cross2D (w - y) (w + ε' • nH - y)
        have hcr : cross2D (w - y) (w + ε' • nH - y) = cross2D (w - y) (ε' • nH) := by
          simp only [cross2D_eq]; simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im]; ring
        rw [hcr, hnH_cross]; exact mul_pos hε'.1 hwy_pos
      have hH_conv : Convex ℝ Hpos := fun a ha b hb u1 u2 hu1 hu2 hu12 ↦ by
        have ha' : 0 < sg * cross2D (w - y) (a - y) := ha
        have hb' : 0 < sg * cross2D (w - y) (b - y) := hb
        change 0 < sg * cross2D (w - y) (u1 • a + u2 • b - y)
        have hu2_eq : u2 = 1 - u1 := by linarith
        subst hu2_eq
        have hcr : sg * cross2D (w - y) (u1 • a + (1 - u1) • b - y) =
            u1 * (sg * cross2D (w - y) (a - y)) + (1 - u1) * (sg * cross2D (w - y) (b - y)) := by
          simp only [cross2D_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        rw [hcr]; rcases eq_or_lt_of_le hu1 with rfl | hu1' <;> nlinarith [ha', hb']
      refine ⟨{ toFun := fun u ↦ (1 - (u : ℝ)) • γ ⟨t_a, hta_Icc⟩ + (u : ℝ) • (w + ε' • nH)
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun u ↦ Or.inr ?_⟩
      have hz_seg : (1 - (u : ℝ)) • γ ⟨t_a, hta_Icc⟩ + (u : ℝ) • (w + ε' • nH) ∈
          segment ℝ (γ ⟨t_a, hta_Icc⟩) (w + ε' • nH) :=
        ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩
      have hz_b : (1 - (u : ℝ)) • γ ⟨t_a, hta_Icc⟩ + (u : ℝ) • (w + ε' • nH) ∈ ball (p 0) r_t := by
        simpa [p] using (convex_ball w r_t).segment_subset hγta_rt hw_eps_ball hz_seg
      have hz_H : (1 - (u : ℝ)) • γ ⟨t_a, hta_Icc⟩ + (u : ℝ) • (w + ε' • nH) ∈ Hpos :=
        hH_conv.segment_subset hγta_Hpos hw_eps_Hpos hz_seg
      exact ⟨hrt_int 0 ⟨le_rfl, by linarith⟩ _ hz_b hz_H, hz_H⟩
    -- 4. `w + ε' • nH → p(t_v - δ₀) + ε' • nH = vstar + δ_v • d_w + ε' • nH` straight along the
    -- shifted tube!
    have hj4 : JoinedIn ((polygonRegion P \ Vy) ∪ (polygonInterior P ∩ Hpos))
        (w + ε' • nH) (vstar + δ_v • d_w + ε' • nH) := by
      refine ⟨{ toFun := fun u ↦ p ((u : ℝ) * (t_v - δ₀)) + ε' • nH
                continuous_toFun := by unfold p; fun_prop
                source' := by simp [p]
                target' := by simp [hp_end] }, fun u ↦ Or.inr ?_⟩
      have hu_Icc : (u : ℝ) * (t_v - δ₀) ∈ Icc 0 (t_v - δ₀) :=
        ⟨mul_nonneg u.2.1 (by linarith), by nlinarith [u.2.2]⟩
      have hz_b : p ((u : ℝ) * (t_v - δ₀)) + ε' • nH ∈ ball (p ((u : ℝ) * (t_v - δ₀))) r_t := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε'.1, hnH_norm, mul_one]
        linarith [hε'.2, min_le_left (r_t / 2) (rw_b / 2)]
      have hz_H : p ((u : ℝ) * (t_v - δ₀)) + ε' • nH ∈ Hpos := by
        change 0 < sg * cross2D (w - y) (p ((u : ℝ) * (t_v - δ₀)) + ε' • nH - y)
        have hcr : cross2D (w - y) (p ((u : ℝ) * (t_v - δ₀)) + ε' • nH - y) =
          cross2D (w - y) (ε' • nH) := by
          unfold p; simp only [cross2D_eq]; simp only [Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        rw [hcr, hnH_cross]; exact mul_pos hε'.1 hwy_pos
      exact ⟨hrt_int _ hu_Icc _ hz_b hz_H, hz_H⟩
    exact ((hj1.trans hj2).trans hj3).trans hj4
  exact ⟨hshift_tube, hs_join_Hpos_near_vstar⟩

/-- **Reflex Shadow-Ray Extraction**: whenever a compact path-connected subset `X ⊆ polygonRegion P`
containing `s` does not see all of `polygonRegion P`, there exists a `ReflexShadowRay P s X`. -/
theorem exists_reflex_shadow_ray_of_not_see_all {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P)
    {X : Set ℂ} (hXcomp : IsCompact X)
    (hsX : s ∈ X) (hne : visibilityRegion (polygonRegion P) X ≠ polygonRegion P) :
    Nonempty (ReflexShadowRay P s X) := by
  -- Step 1: Pick an unseen interior point `y ∈ polygonInterior P \ V(X)`.
  have hex_y : ∃ y ∈ polygonInterior P, y ∉ visibilityRegion (polygonRegion P) X := by
    by_contra hall; push Not at hall
    have hcl_sub : polygonRegion P ⊆ visibilityRegion (polygonRegion P) X :=
      (closure_polygonInterior P).symm.subset.trans
        (closure_minimal hall (isClosed_visibilityRegion_of_isCompact hXcomp))
    exact hne (subset_antisymm (visibilityRegion_subset _ _) hcl_sub)
  obtain ⟨y, hy_int, hy_unseen⟩ := hex_y
  have hyP : y ∈ polygonRegion P := polygonInterior_subset_polygonRegion P hy_int
  let Vy := visibilityRegion (polygonRegion P) {y}
  have hVy_closed : IsClosed Vy := isClosed_visibilityRegion_of_isCompact isCompact_singleton
  have hX_disj_Vy : Disjoint X Vy := Set.disjoint_left.mpr fun x hxX hxVy ↦ by
    obtain ⟨y', hy', hsee⟩ := mem_visibilityRegion_iff.mp hxVy
    rw [mem_singleton_iff] at hy'; subst hy'
    exact hy_unseen (mem_visibilityRegion_iff.mpr ⟨x, hxX, hsee.symm⟩)
  have hs_notVy : s ∉ Vy := Set.disjoint_left.mp hX_disj_Vy hsX
  obtain ⟨s', hs'_int, hseg_ss'_sub⟩ :=
    exists_interior_point_segment_avoiding hP s hs hVy_closed hs_notVy
  -- Step 3: Take a path `γ` in `polygonInterior P` from `y` to `s'`, and let `t*` be the LAST time
  -- `γ t ∈ Vy`, `w = γ t* ∈ polygonInterior P ∩ Vy`!
  obtain ⟨γ, hγ_int⟩ := (isPathConnected_polygonInterior P).joinedIn y hy_int s' hs'_int
  let Svis : Set ℝ := { t : ℝ | ∃ ht : t ∈ Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∈ Vy }
  have h0_Svis : (0 : ℝ) ∈ Svis := ⟨⟨le_rfl, zero_le_one⟩, by
    rw [show (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) = 0 from rfl, γ.source]
    exact mem_visibilityRegion_iff.mpr ⟨y, mem_singleton y, sees_self hyP⟩⟩
  have hSvis_ne : Svis.Nonempty := ⟨0, h0_Svis⟩
  have hSvis_bdd : BddAbove Svis := ⟨1, fun _ ⟨ht, _⟩ ↦ ht.2⟩
  let tstar : ℝ := sSup Svis
  have htstar_Icc : tstar ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hSvis_bdd h0_Svis, csSup_le hSvis_ne fun _ ⟨ht, _⟩ ↦ ht.2⟩
  let w : ℂ := γ ⟨tstar, htstar_Icc⟩
  have hw_int : w ∈ polygonInterior P := hγ_int ⟨tstar, htstar_Icc⟩
  have hw_Vy : w ∈ Vy := by
    have hcl : w ∈ closure Vy := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨η, hη, hη_cont⟩ := Metric.continuous_iff.mp γ.continuous ⟨tstar, htstar_Icc⟩ ε hε
      obtain ⟨t, ⟨htI, htV⟩, htgt⟩ :=
        exists_lt_of_lt_csSup hSvis_ne (show tstar - η < tstar by linarith)
      have htle : t ≤ tstar := le_csSup hSvis_bdd ⟨htI, htV⟩
      refine ⟨γ ⟨t, htI⟩, htV, ?_⟩
      rw [dist_comm]
      exact hη_cont ⟨t, htI⟩ (by
        change dist (⟨t, htI⟩ : I) ⟨tstar, htstar_Icc⟩ < η
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
    rwa [hVy_closed.closure_eq] at hcl
  have htstar_lt1 : tstar < 1 := lt_of_le_of_ne htstar_Icc.2 fun h1 ↦ by
    have hws' : w = s' := by
      have : (⟨tstar, htstar_Icc⟩ : I) = 1 := Subtype.ext h1
      change γ ⟨tstar, htstar_Icc⟩ = s'; rw [this, γ.target]
    exact (hseg_ss'_sub (right_mem_segment ℝ s s')).2 (hws' ▸ hw_Vy)
  have hseg_yw : segment ℝ y w ⊆ polygonRegion P := by
    obtain ⟨y', hy', hsee⟩ := mem_visibilityRegion_iff.mp hw_Vy
    rw [mem_singleton_iff] at hy'; subst hy'; exact (sees_iff.mp hsee).2.2
  have hwy_ne : w ≠ y := by
    intro hwy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hy_int)
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuous_iff.mp γ.continuous ⟨tstar, htstar_Icc⟩ δ hδ
    let t1 := min 1 (tstar + η / 2)
    have ht1_gt : tstar < t1 := lt_min htstar_lt1 (by linarith)
    have ht1_Icc : t1 ∈ Icc (0 : ℝ) 1 := ⟨htstar_Icc.1.trans ht1_gt.le, min_le_left _ _⟩
    have ht1_ball : γ ⟨t1, ht1_Icc⟩ ∈ ball y δ := by
      rw [Metric.mem_ball]
      have hdeq : dist (γ ⟨t1, ht1_Icc⟩) y = dist (γ ⟨t1, ht1_Icc⟩) (γ ⟨tstar, htstar_Icc⟩) := by
        congr 1; exact hwy.symm
      rw [hdeq]
      exact hη_cont ⟨t1, ht1_Icc⟩ (by
        change dist (⟨t1, ht1_Icc⟩ : I) ⟨tstar, htstar_Icc⟩ < η
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right 1 (tstar + η / 2)])
    have ht1_Vy : γ ⟨t1, ht1_Icc⟩ ∈ Vy :=
      mem_visibilityRegion_iff.mpr ⟨y, mem_singleton y,
        sees_iff.mpr ⟨hyP, polygonInterior_subset_polygonRegion P (hball ht1_ball),
          ((convex_ball y δ).segment_subset (Metric.mem_ball_self hδ) ht1_ball).trans
            (hball.trans (polygonInterior_subset_polygonRegion P))⟩⟩
    exact not_le.mpr ht1_gt (le_csSup hSvis_bdd ⟨ht1_Icc, ht1_Vy⟩)
  -- Step 4: Construct a sequence `w_n = γ(t_n) → w` (`t_n > tstar`, `w_n ∉ Vy`) all on ONE open
  -- half-plane `H_+ = { z | 0 < sg * cross2D (w - y) (z - y) }` (`sg ∈ {1, -1}`)!
  obtain ⟨rw_b, hrw_b, hball_w⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hw_int)
  have hside_ne : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), tstar < t → γ ⟨t, ht⟩ ∈ ball w rw_b →
      cross2D (w - y) (γ ⟨t, ht⟩ - y) ≠ 0 := by
    intro t ht hgt hwb hcr0
    have hnotVy : γ ⟨t, ht⟩ ∉ Vy := fun hv ↦ not_le.mpr hgt (le_csSup hSvis_bdd ⟨ht, hv⟩)
    -- If `cross2D (w - y) (z - y) = 0`, `z` lies on the line `y ↔ w`, and `z ∈ ball w rw_b` implies
    -- `segment ℝ y z ⊆ segment ℝ y w ∪ segment ℝ w z ⊆ P`, so `z ∈ Vy`!
    have hseg_wz : segment ℝ w (γ ⟨t, ht⟩) ⊆ polygonRegion P :=
      ((convex_ball w rw_b).segment_subset (Metric.mem_ball_self hrw_b) hwb).trans
        (hball_w.trans (polygonInterior_subset_polygonRegion P))
    have hcol : ∃ lam : ℝ, γ ⟨t, ht⟩ - y = lam • (w - y) := by
      have hne0 : w - y ≠ 0 := sub_ne_zero.mpr hwy_ne
      by_cases hre0 : (w - y).re = 0
      · have him0 : (w - y).im ≠ 0 := fun h ↦ hne0 (Complex.ext hre0 h)
        refine ⟨(γ ⟨t, ht⟩ - y).im / (w - y).im, ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            hre0, mul_zero, zero_mul, sub_zero]
          simp only [cross2D_eq] at hcr0; rw [hre0, zero_mul, zero_sub, neg_eq_zero] at hcr0
          exact (mul_eq_zero.mp hcr0).resolve_left him0
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]; field_simp [him0]
      · refine ⟨(γ ⟨t, ht⟩ - y).re / (w - y).re, ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]; field_simp [hre0]
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          simp only [cross2D_eq] at hcr0
          field_simp [hre0]; linarith
    obtain ⟨lam, hlam⟩ := hcol
    have hseg_yz : segment ℝ y (γ ⟨t, ht⟩) ⊆ polygonRegion P := by
      rcases le_or_gt lam 0 with hle0 | hpos
      · -- `y ∈ segment ℝ (γ t) w`: actually `γ t ∈ ball w rw_b` and `lam ≤ 0` means `y ∈ segment ℝ
        -- (γ t) w ⊆ ball w rw_b`, so `segment ℝ y (γ t) ⊆ segment ℝ w (γ t)`!
        have hy_seg : y ∈ segment ℝ w (γ ⟨t, ht⟩) := by
          let α := 1 / (1 - lam)
          refine ⟨1 - α, α, by dsimp only [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith,
            div_nonneg zero_le_one (by linarith), by ring, ?_⟩
          have hgz : γ ⟨t, ht⟩ = y + lam • (w - y) := eq_add_of_sub_eq' hlam
          rw [hgz]; simp only [α, Complex.real_smul]; push_cast; have hne1 : (1 - (lam : ℂ)) ≠
            0 := by exact_mod_cast (show 1 - lam ≠ 0 by linarith)
          field_simp [hne1]; ring
        exact ((convex_segment _ _).segment_subset hy_seg (right_mem_segment ℝ _ _)).trans hseg_wz
      · rcases le_or_gt lam 1 with hle1 | hgt1
        · have hz_seg : γ ⟨t, ht⟩ ∈ segment ℝ y w := by
            refine ⟨1 - lam, lam, by linarith, hpos.le, by ring, ?_⟩
            have hgz : γ ⟨t, ht⟩ = y + lam • (w - y) := eq_add_of_sub_eq' hlam
            rw [hgz]; simp only [Complex.real_smul]; push_cast; ring
          exact ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hz_seg).trans hseg_yw
        · -- `w ∈ segment ℝ y (γ t)` (`lam > 1`), so `segment ℝ y (γ t) ⊆ segment ℝ y w ∪ segment ℝ
          -- w (γ t)`!
          rintro z ⟨a, b, ha, hb, hab, rfl⟩
          have hgz : γ ⟨t, ht⟩ = y + lam • (w - y) := eq_add_of_sub_eq' hlam
          have hzeq : a • y + b • γ ⟨t, ht⟩ = y + (b * lam) • (w - y) := by
            have ha_eq : a = 1 - b := by linarith
            subst ha_eq; rw [hgz]
            simp only [Complex.real_smul]; push_cast; ring
          rcases le_or_gt (b * lam) 1 with hbl | hbl
          · apply hseg_yw
            refine ⟨1 - b * lam, b * lam, by linarith, mul_nonneg hb hpos.le, by ring, ?_⟩
            rw [hzeq]; simp only [Complex.real_smul]; push_cast; ring
          · apply hseg_wz
            let β := (b * lam - 1) / (lam - 1)
            refine ⟨1 - β, β, by
              dsimp only [β]; rw [sub_nonneg, div_le_one (by linarith)]; nlinarith,
              div_nonneg (by linarith) (by linarith), by ring, ?_⟩
            rw [hzeq, hgz]; simp only [β, Complex.real_smul]; push_cast
            have hne1 : ((lam : ℂ) - 1) ≠ 0 := by exact_mod_cast (show lam - 1 ≠ 0 by linarith)
            field_simp [hne1]; ring
    exact hnotVy (mem_visibilityRegion_iff.mpr
      ⟨y, mem_singleton y, sees_iff.mpr ⟨hyP, polygonInterior_subset_polygonRegion P (hγ_int _),
        hseg_yz⟩⟩)
  -- Pick a single side `sg ∈ {1, -1}` visited by `γ(t)` for `t > tstar` arbitrarily close to
  -- `tstar`!
  obtain ⟨ηw, hηw, hηw_cont⟩ := Metric.continuous_iff.mp γ.continuous ⟨tstar, htstar_Icc⟩ rw_b hrw_b
  let t_close : ℝ := min 1 (tstar + ηw / 2)
  have ht_close_gt : tstar < t_close := lt_min htstar_lt1 (by linarith)
  have hside_const : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
      ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1, tstar < t → t ≤ t_close →
        0 < sg * cross2D (w - y) (γ ⟨t, ht⟩ - y) := by
    have ht_close_Icc : t_close ∈ Icc (0 : ℝ) 1 :=
      ⟨htstar_Icc.1.trans ht_close_gt.le, min_le_left _ _⟩
    have hball_all : ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1, tstar < t → t ≤ t_close →
        γ ⟨t, ht⟩ ∈ ball w rw_b := fun t ht hgt hle ↦
      hηw_cont ⟨t, ht⟩ (by
        change dist (⟨t, ht⟩ : I) ⟨tstar, htstar_Icc⟩ < ηw
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_right 1 (tstar + ηw / 2)])
    have hne_c :=
      hside_ne t_close ht_close_Icc ht_close_gt (hball_all t_close ht_close_Icc ht_close_gt le_rfl)
    let sg : ℝ := if 0 < cross2D (w - y) (γ ⟨t_close, ht_close_Icc⟩ - y) then 1 else -1
    have hsg : sg = 1 ∨ sg = -1 := by dsimp only [sg]; split_ifs <;> simp
    have hsg_c : 0 < sg * cross2D (w - y) (γ ⟨t_close, ht_close_Icc⟩ - y) := by
      dsimp only [sg]; split_ifs with h
      · linarith
      · have := lt_of_le_of_ne (not_lt.mp h) hne_c; linarith
    refine ⟨sg, hsg, fun t ht hgt hle ↦ ?_⟩
    by_contra hle0; push Not at hle0
    -- By IVT on `[t, t_close]`, some `t' ∈ [t, t_close]` has `cross2D = 0`, contradicting
    -- `hside_ne`!
    let g : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc (0 : ℝ) 1 then
      sg * cross2D (w - y) (γ ⟨u, hu⟩ - y) else 0
    have hg_cont : ContinuousOn g (Icc t t_close) := by
      have hsub : Icc t t_close ⊆ Icc (0 : ℝ) 1 := fun u hu ↦
        ⟨ht.1.trans hu.1, hu.2.trans ht_close_Icc.2⟩
      have hcont_sub : ContinuousOn (fun u : ℝ ↦ sg * cross2D (w - y)
          (γ (Set.projIcc (0 : ℝ) 1 zero_le_one u) - y)) (Icc t t_close) := by
        simp only [cross2D_eq]
        have hc : Continuous (fun u : ℝ ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one u)) :=
          γ.continuous.comp continuous_projIcc
        fun_prop
      refine hcont_sub.congr fun u hu ↦ ?_
      have huI : u ∈ Icc (0 : ℝ) 1 := hsub hu
      simp only [g, huI, ↓reduceDIte]
      have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one u = ⟨u, huI⟩ := Set.projIcc_of_mem _ huI
      rw [hproj]
    have h0_mem : (0 : ℝ) ∈ Icc (g t) (g t_close) := by
      simp only [g, ht, ht_close_Icc, ↓reduceDIte]; exact ⟨hle0, hsg_c.le⟩
    obtain ⟨t', ht'I, hg0⟩ := intermediate_value_Icc hle hg_cont h0_mem
    have ht'01 : t' ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans ht'I.1, ht'I.2.trans ht_close_Icc.2⟩
    simp only [g, ht'01, ↓reduceDIte] at hg0
    have hcr0 : cross2D (w - y) (γ ⟨t', ht'01⟩ - y) = 0 :=
      (mul_eq_zero.mp hg0).resolve_left (by rcases hsg with h | h <;> norm_num [h])
    exact hside_ne t' ht'01 (lt_of_lt_of_le hgt ht'I.1)
      (hball_all t' ht'01 (lt_of_lt_of_le hgt ht'I.1) ht'I.2) hcr0
  obtain ⟨sg, hsg, hsg_pos⟩ := hside_const
  -- Step 5: Define the open half-plane `H_+ := { z | 0 < sg * cross2D (w - y) (z - y) }` and find
  -- the FIRST point `v* = p(t_*)` from `w` toward `y` (`p(t) = (1-t)•w + t•y`) lying in `closure
  -- (H_+ \ P)`!
  let Hpos : Set ℂ := { z : ℂ | 0 < sg * cross2D (w - y) (z - y) }
  let p : ℝ → ℂ := fun t ↦ (1 - t) • w + t • y
  let Epos : Set ℝ := { t ∈ Icc (0 : ℝ) 1 | p t ∈ closure (Hpos \ polygonRegion P) }
  have hp_cont : Continuous p := by unfold p; fun_prop
  have hEpos_closed : IsClosed Epos :=
    isClosed_Icc.inter (isClosed_closure.preimage hp_cont)
  have hEpos_ne : Epos.Nonempty := by
    -- For each `n`, take `t_n = tstar + (t_close - tstar) / (n + 1)`, so `w_n = γ(t_n) ∉ Vy` lies
    -- in `Hpos`,
    -- pick `z_n ∈ segment ℝ y w_n \ P ⊆ Hpos \ P`, and pass to a convergent subsequence!
    have hz_ex : ∀ n : ℕ, ∃ α ∈ Icc (0 : ℝ) 1,
        (1 - α) • γ ⟨tstar + (t_close - tstar) / (n + 1 : ℝ),
          ⟨by linarith [htstar_Icc.1, div_pos (sub_pos.mpr ht_close_gt) (Nat.cast_add_one_pos n)],
           by
             have : (t_close - tstar) / (n + 1 : ℝ) ≤ t_close - tstar :=
               div_le_self (sub_pos.mpr ht_close_gt).le (by exact_mod_cast Nat.succ_pos n)
             linarith [min_le_left 1 (tstar + ηw / 2)]⟩⟩ +
        α • y ∈ Hpos \ polygonRegion P := by
      intro n
      let tn := tstar + (t_close - tstar) / (n + 1 : ℝ)
      have htn_gt : tstar < tn := by
        dsimp only [tn]; linarith [div_pos (sub_pos.mpr ht_close_gt) (Nat.cast_add_one_pos n)]
      have htn_le : tn ≤ t_close := by
        dsimp only [tn]
        have : (t_close - tstar) / (n + 1 : ℝ) ≤ t_close - tstar :=
          div_le_self (sub_pos.mpr ht_close_gt).le (by exact_mod_cast Nat.succ_pos n)
        linarith
      have htn_Icc : tn ∈ Icc (0 : ℝ) 1 :=
        ⟨htstar_Icc.1.trans htn_gt.le, htn_le.trans (min_le_left _ _)⟩
      have hwn_notVy : γ ⟨tn, htn_Icc⟩ ∉ Vy :=
        fun hv ↦ not_le.mpr htn_gt (le_csSup hSvis_bdd ⟨htn_Icc, hv⟩)
      have hwn_notseg : ¬ (segment ℝ y (γ ⟨tn, htn_Icc⟩) ⊆ polygonRegion P) := fun hsub ↦
        hwn_notVy (mem_visibilityRegion_iff.mpr
          ⟨y, mem_singleton y, sees_iff.mpr ⟨hyP, polygonInterior_subset_polygonRegion P (hγ_int _),
            hsub⟩⟩)
      rw [Set.not_subset] at hwn_notseg
      obtain ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, hznotP⟩ := hwn_notseg
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 ↦ by
        have ha1 : a = 1 := by linarith
        rw [← hb0, ha1, one_smul, zero_smul, add_zero] at hznotP; exact hznotP hyP
      have ha_eq : a = 1 - b := by linarith
      refine ⟨a, ⟨ha, by linarith⟩, ?_, ?_⟩
      · have hcr : cross2D (w - y) (((1 - a) • γ ⟨tn, htn_Icc⟩ + a • y) - y) =
            (1 - a) * cross2D (w - y) (γ ⟨tn, htn_Icc⟩ - y) := by
          simp only [cross2D_eq]
          simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        change 0 < sg * cross2D (w - y) (((1 - a) • γ ⟨tn, htn_Icc⟩ + a • y) - y)
        rw [hcr, show sg * ((1 - a) * cross2D (w - y) (γ ⟨tn, htn_Icc⟩ - y)) =
          (1 - a) * (sg * cross2D (w - y) (γ ⟨tn, htn_Icc⟩ - y)) by ring]
        exact mul_pos (by linarith) (hsg_pos tn htn_Icc htn_gt htn_le)
      · have heq : (1 - a) • γ ⟨tn, htn_Icc⟩ + a • y = a • y + b • γ ⟨tn, htn_Icc⟩ := by
          rw [show 1 - a = b by linarith, add_comm]
        rwa [heq]
    choose αseq hαI hα_mem using hz_ex
    obtain ⟨αstar, hαstar_I, φ, hφ_mono, hα_lim⟩ := isCompact_Icc.tendsto_subseq hαI
    refine ⟨αstar, hαstar_I, ?_⟩
    have htn_lim : Tendsto (fun n : ℕ ↦ (⟨tstar + (t_close - tstar) / (n + 1 : ℝ),
        ⟨by linarith [htstar_Icc.1, div_pos (sub_pos.mpr ht_close_gt) (Nat.cast_add_one_pos n)],
         by
           have : (t_close - tstar) / (n + 1 : ℝ) ≤ t_close - tstar :=
             div_le_self (sub_pos.mpr ht_close_gt).le (by exact_mod_cast Nat.succ_pos n)
           linarith [min_le_left 1 (tstar + ηw / 2)]⟩⟩ : I)) atTop (𝓝 ⟨tstar, htstar_Icc⟩) := by
      rw [tendsto_subtype_rng]
      have h0 : Tendsto (fun n : ℕ ↦ (t_close - tstar) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hwn_lim : Tendsto (fun n ↦ γ ⟨tstar + (t_close - tstar) / (φ n + 1 : ℝ), _⟩) atTop (𝓝 w) :=
      (γ.continuous.tendsto _).comp (htn_lim.comp hφ_mono.tendsto_atTop)
    have hpt_lim : Tendsto (fun n ↦ (1 - αseq (φ n)) • γ ⟨tstar + (t_close - tstar) / (φ n +
      1 : ℝ), _⟩ +
        αseq (φ n) • y) atTop (𝓝 (p αstar)) :=
      ((tendsto_const_nhds.sub hα_lim).smul hwn_lim).add (hα_lim.smul tendsto_const_nhds)
    exact mem_closure_of_tendsto hpt_lim (Filter.Eventually.of_forall fun n ↦ hα_mem (φ n))
  let t_v : ℝ := sInf Epos
  have htv_mem : t_v ∈ Epos := hEpos_closed.csInf_mem hEpos_ne ⟨0, fun _ h ↦ h.1.1⟩
  have htv_pos : 0 < t_v := lt_of_le_of_ne htv_mem.1.1 fun h0 ↦ by
    have hw_cl : w ∈ closure (Hpos \ polygonRegion P) := by
      have : p t_v = w := by simp [p, ← h0]
      exact this ▸ htv_mem.2
    obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp hw_cl rw_b hrw_b
    exact hz.2 (polygonInterior_subset_polygonRegion P (hball_w (Metric.mem_ball.mpr
      (dist_comm w z ▸ hzball))))
  have htv_lt1 : t_v < 1 := lt_of_le_of_ne htv_mem.1.2 fun h1 ↦ by
    have hy_cl : y ∈ closure (Hpos \ polygonRegion P) := by
      have : p t_v = y := by simp [p, h1]
      exact this ▸ htv_mem.2
    obtain ⟨ry, hry, hby⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hy_int)
    obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp hy_cl ry hry
    exact hz.2 (polygonInterior_subset_polygonRegion P (hby (Metric.mem_ball.mpr
      (dist_comm y z ▸ hzball))))
  let vstar : ℂ := p t_v
  have hvstar_P : vstar ∈ polygonRegion P :=
    hseg_yw ⟨t_v, 1 - t_v, htv_pos.le, by linarith, by ring, by dsimp only [vstar, p]; abel⟩
  have hvstar_bd : vstar ∈ polygonBoundary P := by
    by_contra hnot
    have hint : vstar ∈ polygonInterior P := by
      rw [polygonInterior_eq_sdiff]; exact ⟨hvstar_P, hnot⟩
    obtain ⟨rv, hrv, hbv⟩ := Metric.mem_nhds_iff.mp ((isOpen_polygonInterior P).mem_nhds hint)
    obtain ⟨z, hz, hzball⟩ := Metric.mem_closure_iff.mp htv_mem.2 rv hrv
    exact hz.2 (polygonInterior_subset_polygonRegion P (hbv (Metric.mem_ball.mpr
      (dist_comm vstar z ▸ hzball))))
  -- Step 6: Prove `vstar` MUST be a reflex vertex `P.toPolygon k` with exterior quadrant in
  -- `closure Hpos`!
  have htv_inf : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • w + t • y ∈
        closure ({ z : ℂ | 0 < sg * cross2D (w - y) (z - y) } \ polygonRegion P) → t_v ≤ t :=
    fun t htI hcl ↦ csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨htI, hcl⟩
  obtain ⟨k, hvstar_k⟩ := shadow_ray_vstar_is_vertex hP hsg hwy_ne hseg_yw htv_pos htv_lt1
    hvstar_bd htv_mem.2 htv_inf
  obtain ⟨sx, sy, rv, hsx, hsy, hrv, hrays_bd, hreflex, hQext_in_Hpos, hcr_x, hcr_y⟩ :=
    shadow_ray_reflex_quadrant hP hsg hwy_ne hseg_yw htv_pos htv_lt1 hvstar_k htv_mem.2
  obtain ⟨iH, iV, bH, bV, hvH, hdH, henter_H, hvV, hdV, henter_V⟩ :=
    shadow_ray_incident_cuts hP hvstar_k hsx hsy hrv hreflex
  obtain ⟨hshift_tube, hs_join_Hpos_near_vstar⟩ :=
    shadow_ray_shift_tube hsg hwy_ne hrw_b htstar_Icc ht_close_gt (min_le_left _ _) rfl hγ_int
      hseg_ss'_sub (fun t ht hv ↦ le_csSup hSvis_bdd ⟨ht, hv⟩) hsg_pos htv_pos htv_lt1 htv_inf
  exact ⟨{
    y := y, w := w, sideSign := sg, t_v := t_v, k := k, sx := sx, sy := sy, rv := rv,
    iH := iH, iV := iV, bH := bH, bV := bV,
    hy_int := hy_int, hw_int := hw_int, hwy_ne := hwy_ne, hseg_yw := hseg_yw,
    hX_disj_Vy := hX_disj_Vy, hsideSign := hsg, htv_pos := htv_pos, htv_lt1 := htv_lt1,
    hvstar_k := hvstar_k, hvstar_bd := hvstar_bd, hsx := hsx, hsy := hsy, hrv := hrv,
    hrays_bd := hrays_bd, hreflex := hreflex, hQext_in_Hpos := hQext_in_Hpos,
    hcr_x := hcr_x, hcr_y := hcr_y, hvH := hvH, hdH := hdH, henter_H := henter_H,
    hvV := hvV, hdV := hdV, henter_V := henter_V,
    hshift_tube := hshift_tube, hs_join_Hpos_near_vstar := hs_join_Hpos_near_vstar
  }⟩

end

end Papers.arxiv_2405_21034
