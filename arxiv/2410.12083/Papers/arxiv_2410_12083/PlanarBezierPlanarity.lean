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

public import Papers.arxiv_2410_12083.PlanarBezierEdgeSep

/-!
# Global Planarity of the Canonical Cubic Bézier Drawing

Proves `StepPlanarInv` by induction over the canonical ordering (`stepPlanarInv_base`,
`stepPlanarInv_step`, `stepPlanarInv_final`) and concludes global planarity
(`planarBezierDrawing_isPlanar`).
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

section CanonicalDrawingConstruction

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

private lemma stepPlanarInv_base (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] : StepPlanarInv C G 2 le_rfl (by have := C.hn; omega) := by
  classical
  have h3 : 3 ≤ C.n := C.hn
  set v0 : Fin C.n := ⟨0, by omega⟩
  set v1 : Fin C.n := ⟨1, by omega⟩
  set v2 : Fin C.n := ⟨2, by omega⟩
  have hL02 : IsLeftEdge C v0 v2 := Or.inl ⟨rfl, rfl⟩
  have hR12 : IsRightEdge C v1 v2 := Or.inl ⟨rfl, rfl⟩
  have h01 : shiftPt C v0 = mkPt 0 0 := by
    have := C.shiftInv_final.v0_pos; simp [shiftPt_eq_mkPt, v0, this.1, this.2]
  have hv1y : C.finalShift.y v1 = 0 := C.shiftInv_final.v1_pos.2
  have hv1x : (12 : ℝ) ≤ (C.finalShift.x v1 : ℝ) := by
    have := C.shiftInv_final.v1_pos.1; rw [this]; exact_mod_cast (show 12 ≤
      12 + 16 * (C.n - 1 - 2) by omega)
  obtain ⟨hy02, hu02, hv02⟩ := shiftInv_left_geom C hL02
  obtain ⟨hy12, hu12, hv12⟩ := shiftInv_right_geom C hR12
  have hu0 : uCoord (shiftPt C v0) = 0 := by simp [uCoord_eq_sub, h01]
  have hv0 : vCoord (shiftPt C v0) = 0 := by simp [vCoord_eq_add, h01]
  have hu1 : uCoord (shiftPt C v1) = (C.finalShift.x v1 : ℝ) := by
    simp [uCoord_eq_sub, hv1y]
  have hv1 : vCoord (shiftPt C v1) = (C.finalShift.x v1 : ℝ) := by
    simp [vCoord_eq_add, hv1y]
  have hu0_2 : (0 : ℝ) + 4 ≤ uCoord (shiftPt C v2) := by
    have h : (uInt C.finalShift v0 : ℝ) + 4 ≤ (uInt C.finalShift v2 : ℝ) := by exact_mod_cast hu02
    rw [uInt_cast, uInt_cast] at h
    have hv0p := C.shiftInv_final.v0_pos
    change (C.finalShift.x v0 : ℝ) - (C.finalShift.y v0 : ℝ) + 4 ≤
      (C.finalShift.x v2 : ℝ) - (C.finalShift.y v2 : ℝ) at h
    simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]
    have h0x : C.finalShift.x v0 = 0 := hv0p.1
    have h0y : C.finalShift.y v0 = 0 := hv0p.2
    rw [h0x, h0y] at h; simp only [Nat.cast_zero, sub_zero] at h; exact h
  have hu2_1 : uCoord (shiftPt C v2) + 8 ≤ uCoord (shiftPt C v1) := by
    have h : (uInt C.finalShift v2 : ℝ) + 8 ≤ (uInt C.finalShift v1 : ℝ) := by exact_mod_cast hu12
    rw [uInt_cast, uInt_cast] at h
    simpa [uCoord_eq_sub, hv1y] using h
  have hv0_2 : (0 : ℝ) + 8 ≤ vCoord (shiftPt C v2) := by
    have h : (vInt C.finalShift v0 : ℝ) + 8 ≤ (vInt C.finalShift v2 : ℝ) := by exact_mod_cast hv02
    rw [vInt_cast, vInt_cast] at h
    have hv0p := C.shiftInv_final.v0_pos
    simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one]
    have h0x : C.finalShift.x v0 = 0 := hv0p.1
    have h0y : C.finalShift.y v0 = 0 := hv0p.2
    rw [h0x, h0y] at h; simp only [Nat.cast_zero, add_zero] at h; exact h
  have hv2_1 : vCoord (shiftPt C v2) + 4 ≤ vCoord (shiftPt C v1) := by
    have h : (vInt C.finalShift v2 : ℝ) + 4 ≤ (vInt C.finalShift v1 : ℝ) := by exact_mod_cast hv12
    rw [vInt_cast, vInt_cast] at h
    simpa [vCoord_eq_add, hv1y] using h
  -- Contour 2 consists of edge 0 = (v0, v2) and edge 1 = (v2, v1)
  have hc0_eq : ∀ hi, contourCurve C G 2 le_rfl (by omega) 0 hi = directedEdgeCurve C G v0 v2 := by
    intro hi; simp [contourCurve_eq, C.contour_two, v0, v2]
  have hc1_eq : ∀ hi, contourCurve C G 2 le_rfl (by omega) 1 hi =
      (directedEdgeCurve C G v1 v2).reverse := by
    intro hi; simp [contourCurve_eq, C.contour_two, v1, v2]
  -- Helper: every point of contour 2 has y ≥ 0, and strictly y > 0 when u ∈ (0, x(v1))
  have hc_y_pos : ∀ i (hi : i + 1 < (C.contour 2).length) t (ht : t ∈ Icc (0 : ℝ) 1),
      0 < uCoord ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) →
      uCoord ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) < uCoord (shiftPt C v1) →
      uCoord ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) <
        vCoord ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) := by
    intro i hi t ht hgt hlt
    have hi_len : (C.contour 2).length = 3 := by simp [C.contour_two]
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · rw [hc0_eq] at hgt hlt ⊢
      by_cases ht0 : t = 0
      · subst ht0; rw [CubicBezier.eval_zero, directedEdgeCurve_p0, hu0] at hgt; linarith
      · by_cases ht1 : t = 1
        · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
          have : (2 : ℝ) ≤ (C.finalShift.y v2 : ℝ) := by
            have := C.shiftInv_final.v0_pos.2; exact_mod_cast (show 2 ≤ C.finalShift.y v2 by omega)
          simp only [uCoord_eq_sub, vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
        · have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          have hw := planarEdgeBezier_mem_wedge (B := shiftPt C v2 - shiftPt C v0)
            (k := paramR C G v0 v2)
            (by
              have : (C.finalShift.y v0 : ℝ) + 2 ≤ (C.finalShift.y v2 : ℝ) := by exact_mod_cast hy02
              simp only [PiLp.sub_apply, shiftPt_one]; linarith)
            (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; simp only [uCoord_eq_sub,
              shiftPt_zero, shiftPt_one] at hu0_2; rw [C.shiftInv_final.v0_pos.1,
                C.shiftInv_final.v0_pos.2]; push_cast; linarith)
            (paramR_mem_Ioo C G hL02) htIoo
          rw [directedEdgeCurve_of_left C G hL02]
          simp only [uCoord_eq_sub, vCoord_eq_add,
            CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul, isoPortR_apply,
            PiLp.add_apply]
          have hv0y : shiftPt C v0 1 = 0 := by rw [h01]; rfl
          linarith [hw.1, hv0y]
    · rw [hc1_eq] at hgt hlt ⊢
      by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, CubicBezier.reverse_p3, directedEdgeCurve_p0] at hlt
        exact absurd hlt (lt_irrefl _)
      · by_cases ht0 : t = 0
        · subst ht0; rw [CubicBezier.eval_zero, CubicBezier.reverse_p0, directedEdgeCurve_p3]
          have : (2 : ℝ) ≤ (C.finalShift.y v2 : ℝ) := by
            have := C.shiftInv_final.v0_pos.2; exact_mod_cast (show 2 ≤ C.finalShift.y v2 by omega)
          simp only [uCoord_eq_sub, vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
        · have htIoo : 1 - t ∈ Ioo (0 : ℝ) 1 :=
            ⟨by linarith [lt_of_le_of_ne ht.2 ht1], by linarith [lt_of_le_of_ne ht.1 (Ne.symm ht0)]⟩
          have hnotL : ¬ IsLeftEdge C v1 v2 := fun h ↦ not_left_and_right C h hR12
          set B := isoPortL (shiftPt C v2 - shiftPt C v1)
          have hB0 : B 0 = (C.finalShift.x v1 : ℝ) - (C.finalShift.x v2 : ℝ) := by
            simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
          have hB1 : B 1 = (C.finalShift.y v2 : ℝ) - (C.finalShift.y v1 : ℝ) := by
            simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt_one]
          have hy2_ge : (2 : ℝ) ≤ (C.finalShift.y v2 : ℝ) := by
            have := C.shiftInv_final.v0_pos.2
            exact_mod_cast (show 2 ≤ C.finalShift.y v2 by omega)
          have hw := planarEdgeBezier_mem_wedge (B := B) (k := paramL C G v1 v2)
            (by rw [hB1, hv1y]; simp only [Nat.cast_zero, sub_zero]; linarith)
            (by
              rw [hB0, hB1]; simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one] at hv2_1
              linarith)
            (paramL_mem_Ioo C G hR12) htIoo
          rw [CubicBezier.eval_reverse, directedEdgeCurve_of_right C G hR12]
          simp only [uCoord_eq_sub, vCoord_eq_add, CubicBezier.eval_mapAffine,
            similarityAffine_apply, one_smul,
            PiLp.add_apply, isoPortL_zero, isoPortL_one]
          have hv1y' : shiftPt C v1 1 = 0 := by simp [hv1y]
          linarith [hw.1, hv1y']
  -- Helper: any point on contour 2 itself satisfies BelowContour 2
  have hcontour_below : ∀ i (hi : i + 1 < (C.contour 2).length) t (ht : t ∈ Icc (0 : ℝ) 1),
      BelowContour C G 2 le_rfl (by omega)
        ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) := by
    intro i hi t ht
    obtain ⟨hp0, hp3, hmu, hmv⟩ := contourCurve_uv_strictMono C G le_rfl (by omega) i hi
    have hi_len : (C.contour 2).length = 3 := by simp [C.contour_two]
    have hbd_u : uCoord (shiftPt C v0) ≤
      uCoord ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) ∧
        uCoord ((contourCurve C G 2 le_rfl (by omega) i hi).eval t) ≤ uCoord (shiftPt C v1) := by
      have h1 := hmu.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
      have h2 := hmu.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
      rw [CubicBezier.eval_zero, hp0] at h1; rw [CubicBezier.eval_one, hp3] at h2
      have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · simp only [C.contour_two, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        exact ⟨h1, h2.trans (by linarith)⟩
      · simp only [C.contour_two, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        exact ⟨(by linarith : uCoord (shiftPt C v0) ≤ uCoord (shiftPt C v2)).trans h1, h2⟩
    refine ⟨hbd_u.1, hbd_u.2, fun j hj s hs heq ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hts : t = s := hmu.injOn ht hs heq.symm
      rw [hts]
    · have hi01 : i = 0 ∨ i = 1 := by omega
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
      · exact absurd rfl hij
      · obtain ⟨hp0j, _, hmuj, _⟩ := contourCurve_uv_strictMono C G le_rfl (by omega) 1 hj
        have h1 := hmu.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
        have h2 := hmuj.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
        rw [CubicBezier.eval_one, hp3] at h1; rw [CubicBezier.eval_zero, hp0j] at h2
        simp only [C.contour_two, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        have ht1 : t = 1 := hmu.injOn ht (right_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_one, hp3]; simp only [C.contour_two, List.getElem_cons_succ,
            List.getElem_cons_zero]; linarith)
        have hs0 : s = 0 := hmuj.injOn hs (left_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_zero, hp0j]; simp only [C.contour_two, List.getElem_cons_succ,
            List.getElem_cons_zero]; linarith)
        subst ht1; subst hs0
        rw [CubicBezier.eval_one, hp3, CubicBezier.eval_zero, hp0j]
      · obtain ⟨_, hp3j, hmuj, _⟩ := contourCurve_uv_strictMono C G le_rfl (by omega) 0 hj
        have h1 := hmu.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
        have h2 := hmuj.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2
        rw [CubicBezier.eval_zero, hp0] at h1; rw [CubicBezier.eval_one, hp3j] at h2
        simp only [C.contour_two, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        have ht0 : t = 0 := hmu.injOn ht (left_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_zero, hp0]; simp only [C.contour_two, List.getElem_cons_succ,
            List.getElem_cons_zero]; linarith)
        have hs1 : s = 1 := hmuj.injOn hs (right_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_one, hp3j]; simp only [C.contour_two, List.getElem_cons_succ,
            List.getElem_cons_zero]; linarith)
        subst ht0; subst hs1
        rw [CubicBezier.eval_zero, hp0, CubicBezier.eval_one, hp3j]
      · exact absurd rfl hij
  -- Base edge (0, 1) lies strictly below contour 2 on (0, 1) and on contour 2 at 0, 1
  have hbase_curve : directedEdgeCurve C G v0 v1 =
    CubicBezier.line (shiftPt C v0) (shiftPt C v1) := by
    have h1 : ¬ IsLeftEdge C v0 v1 := by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> simp [v1] at h
    have h2 : ¬ IsRightEdge C v0 v1 := by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> simp [v1] at h
    have h3 : ¬ IsInnerEdge C v0 v1 := by rintro ⟨h, _⟩; simp [v1] at h
    exact directedEdgeCurve_of_not_edge C G h1 h2 h3
  have hbase_eval : ∀ t, (directedEdgeCurve C G v0 v1).eval t =
      mkPt (t * (C.finalShift.x v1 : ℝ)) 0 := fun t ↦ by
    rw [hbase_curve, CubicBezier.eval_line, h01]
    apply mkPt_ext <;> simp [hv1y]
  refine
    { vert_below := fun w hw ↦ by
        have hw012 : w = v0 ∨ w = v1 ∨ w = v2 := by
          have : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hw012 with rfl | rfl | rfl
        · have h := hcontour_below 0 (by simp [C.contour_two]) 0 (left_mem_Icc.mpr zero_le_one)
          rwa [hc0_eq, CubicBezier.eval_zero, directedEdgeCurve_p0] at h
        · have h := hcontour_below 1 (by simp [C.contour_two]) 1 (right_mem_Icc.mpr zero_le_one)
          rwa [hc1_eq, CubicBezier.eval_one, CubicBezier.reverse_p3, directedEdgeCurve_p0] at h
        · have h := hcontour_below 0 (by simp [C.contour_two]) 1 (right_mem_Icc.mpr zero_le_one)
          rwa [hc0_eq, CubicBezier.eval_one, directedEdgeCurve_p3] at h
      edge_below := fun a b hab hb _ t ht ↦ by
        have hab' : (a = v0 ∧ b = v1) ∨ (a = v0 ∧ b = v2) ∨ (a = v1 ∧ b = v2) := by
          have : (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2) := by omega
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
          · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
          · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
        rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hbase_eval]
          refine ⟨by rw [show uCoord (shiftPt C ⟨0, by omega⟩) = 0 from hu0]
                     simp only [uCoord_eq_sub, mkPt_zero, mkPt_one, sub_zero]
                     nlinarith [ht.1, hv1x],
            by rw [show uCoord (shiftPt C ⟨1, by omega⟩) = (C.finalShift.x v1 : ℝ) from hu1]
               simp only [uCoord_eq_sub, mkPt_zero, mkPt_one, sub_zero]; nlinarith [ht.2, hv1x],
            fun i hi s hs heq ↦ ?_⟩
          by_cases ht0 : t = 0
          · subst ht0
            have h := hcontour_below 0 (by simp [C.contour_two]) 0 (left_mem_Icc.mpr zero_le_one)
            rw [hc0_eq, CubicBezier.eval_zero, directedEdgeCurve_p0, h01] at h
            simpa using h.2.2 i hi s hs (by simpa using heq)
          · by_cases ht1 : t = 1
            · subst ht1
              have h := hcontour_below 1 (by simp [C.contour_two]) 1 (right_mem_Icc.mpr zero_le_one)
              rw [hc1_eq, CubicBezier.eval_one, CubicBezier.reverse_p3, directedEdgeCurve_p0] at h
              have hv1_pt : shiftPt C v1 = mkPt (C.finalShift.x v1 : ℝ) 0 := by
                apply mkPt_ext <;> simp [hv1y]
              rw [hv1_pt] at h
              simpa using h.2.2 i hi s hs (by simpa using heq)
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
              have hlt := hc_y_pos i hi s hs
                (by rw [heq]; simp only [uCoord_eq_sub, mkPt_zero, mkPt_one, sub_zero]; nlinarith)
                (by
                  rw [heq, hu1]; simp only [uCoord_eq_sub, mkPt_zero, mkPt_one, sub_zero]
                  nlinarith)
              rw [heq] at hlt
              simp only [uCoord_eq_sub, vCoord_eq_add, mkPt_zero, mkPt_one,
                sub_zero, add_zero] at hlt ⊢
              exact hlt.le
        · have h := hcontour_below 0 (by simp [C.contour_two]) t ht
          rwa [hc0_eq] at h
        · have h := hcontour_below 1 (by simp [C.contour_two]) (1 - t)
            ⟨by linarith [ht.2], by linarith [ht.1]⟩
          rwa [hc1_eq, CubicBezier.eval_reverse, sub_sub_cancel] at h
      vert_inj := fun a b ha hb hEq ↦ by
        have hwa : a = v0 ∨ a = v1 ∨ a = v2 := by
          have : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by omega
          rcases this with h | h | h <;> [exact Or.inl (Fin.ext h);
            exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))]
        have hwb : b = v0 ∨ b = v1 ∨ b = v2 := by
          have : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by omega
          rcases this with h | h | h <;> [exact Or.inl (Fin.ext h);
            exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))]
        have hu_eq : uCoord (shiftPt C a) = uCoord (shiftPt C b) := congrArg uCoord hEq
        rcases hwa with rfl | rfl | rfl <;> rcases hwb with rfl | rfl | rfl <;>
          first | rfl | linarith
      vert_not_in_edge := fun a b w hab hb hw _ t ht heq ↦ by
        have hu_eq := congrArg uCoord heq
        have hv_eq := congrArg vCoord heq
        have hab' : (a = v0 ∧ b = v1) ∨ (a = v0 ∧ b = v2) ∨ (a = v1 ∧ b = v2) := by
          have : (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2) := by omega
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            [exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩;
             exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩);
             exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)]
        have hww : w = v0 ∨ w = v1 ∨ w = v2 := by
          have : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 := by omega
          rcases this with h | h | h <;> [exact Or.inl (Fin.ext h);
            exact Or.inr (Or.inl (Fin.ext h)); exact Or.inr (Or.inr (Fin.ext h))]
        rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hbase_eval] at heq
          have hy := congrArg (fun p ↦ p 1) heq
          have hx := congrArg (fun p ↦ p 0) heq
          simp only [mkPt_zero, mkPt_one] at hx hy
          rcases hww with rfl | rfl | rfl
          · rw [h01, mkPt_zero] at hx; nlinarith [ht.1]
          · simp only [shiftPt_zero] at hx; nlinarith [ht.2]
          · simp only [shiftPt_one] at hy
            have : (2 : ℝ) ≤ (C.finalShift.y v2 : ℝ) := by
              have := C.shiftInv_final.v0_pos.2; exact_mod_cast (show 2 ≤
                C.finalShift.y v2 by omega)
            linarith
        · have hbx := leftEdge_uv_box C G hL02 ht
          rcases hww with rfl | rfl | rfl <;> linarith
        · have hbx := rightEdge_uv_box C G hR12 ht
          rcases hww with rfl | rfl | rfl <;> linarith
      edge_disj := fun a₁ b₁ a₂ b₂ h1 hb1 h2 hb2 _ _ hne t₁ ht₁ t₂ ht₂ heq ↦ by
        have hpair : ∀ x y : Fin C.n, x.1 < y.1 → y.1 ≤ 2 →
            (x = v0 ∧ y = v1) ∨ (x = v0 ∧ y = v2) ∨ (x = v1 ∧ y = v2) := fun x y hxy hy2 ↦ by
          have : (x.1 = 0 ∧ y.1 = 1) ∨ (x.1 = 0 ∧ y.1 = 2) ∨ (x.1 = 1 ∧ y.1 = 2) := by omega
          rcases this with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
            [exact Or.inl ⟨Fin.ext c1, Fin.ext c2⟩;
             exact Or.inr (Or.inl ⟨Fin.ext c1, Fin.ext c2⟩);
             exact Or.inr (Or.inr ⟨Fin.ext c1, Fin.ext c2⟩)]
        have hbase_disj_contour : ∀ i (hi : i + 1 < (C.contour 2).length) (s₁ s₂ : ℝ),
            s₁ ∈ Ioo (0 : ℝ) 1 → s₂ ∈ Ioo (0 : ℝ) 1 →
            (directedEdgeCurve C G v0 v1).eval s₁ ≠
              (contourCurve C G 2 le_rfl (by omega) i hi).eval s₂ := by
          intro i hi s₁ s₂ hs₁ hs₂ hEq
          rw [hbase_eval] at hEq
          have hlt := hc_y_pos i hi s₂ ⟨hs₂.1.le, hs₂.2.le⟩
            (by
              rw [← hEq]; simp only [uCoord_eq_sub, mkPt_zero, mkPt_one, sub_zero]
              nlinarith [hs₁.1])
            (by rw [← hEq, hu1]; simp only [uCoord_eq_sub, mkPt_zero, mkPt_one, sub_zero];
                nlinarith [hs₁.2])
          rw [← hEq] at hlt
          simp only [uCoord_eq_sub, vCoord_eq_add, mkPt_zero, mkPt_one, sub_zero, add_zero] at hlt
          exact lt_irrefl _ hlt
        rcases hpair a₁ b₁ h1 hb1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hpair a₂ b₂ h2 hb2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
        · exact hbase_disj_contour 0 (by simp [C.contour_two]) t₁ t₂ ht₁ ht₂ (by rwa [hc0_eq])
        · exact hbase_disj_contour 1 (by simp [C.contour_two]) t₁ (1 - t₂) ht₁
            ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
            (by rw [hc1_eq, CubicBezier.eval_reverse, sub_sub_cancel]; exact heq)
        · exact hbase_disj_contour 0 (by simp [C.contour_two]) t₂ t₁ ht₂ ht₁
            (by rw [hc0_eq]; exact heq.symm)
        · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
        · have hb1 := leftEdge_uv_box C G hL02 ht₁
          have hb2 := rightEdge_uv_box C G hR12 ht₂
          have := congrArg uCoord heq; linarith
        · exact hbase_disj_contour 1 (by simp [C.contour_two]) t₂ (1 - t₁) ht₂
            ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
            (by rw [hc1_eq, CubicBezier.eval_reverse, sub_sub_cancel]; exact heq.symm)
        · have hb1 := rightEdge_uv_box C G hR12 ht₁
          have hb2 := leftEdge_uv_box C G hL02 ht₂
          have := congrArg uCoord heq; linarith
        · exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl) }

/-- Inductive step `k → k + 1` of the monotone `(u, v)` contour planarity proof. -/
private lemma stepPlanarInv_step (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 < C.n)
    (ih : StepPlanarInv C G k hk (by omega)) :
    StepPlanarInv C G (k + 1) (by omega) hkn := by
  classical
  set L := C.contour k
  set L' := C.contour (k + 1)
  set pk := C.p (k + 1)
  set qk := C.q (k + 1)
  have hL_len : L.length = (C.contour k).length := rfl
  have hL'_len : L'.length = (C.contour (k + 1)).length := rfl
  have hpk_eq : pk = C.p (k + 1) := rfl
  have hqk_eq : qk = C.q (k + 1) := rfl
  have hpq : pk < qk ∧ qk < L.length := C.pq_bounds k hk hkn
  set wp := L[pk]'(by omega)
  set wq := L[qk]'hpq.2
  set vk : Fin C.n := ⟨k + 1, hkn⟩
  have hL_new : IsLeftEdge C wp vk := Or.inr ⟨show 3 ≤ vk.1 by dsimp [vk]; omega, by
    simp only [vk, Nat.add_sub_cancel]; exact List.getElem?_eq_getElem (by omega)⟩
  have hR_new : IsRightEdge C wq vk := Or.inr ⟨show 3 ≤ vk.1 by dsimp [vk]; omega, by
    simp only [vk, Nat.add_sub_cancel]; exact List.getElem?_eq_getElem hpq.2⟩
  have hwp_lt : wp.1 < vk.1 := isLeftEdge_lt C hL_new
  have hwq_lt : wq.1 < vk.1 := isRightEdge_lt C hR_new
  -- Contour curve correspondence between L' and L
  have hsucc := C.contour_succ k hk hkn
  have hlen_take : (L.take (pk + 1)).length = pk + 1 := by rw [List.length_take]; omega
  have hlen_L' : L'.length = pk + 2 + (L.length - qk) := by
    rw [show L' = _ from hsucc, List.length_append, List.length_append, List.length_singleton,
      hlen_take, List.length_drop]
  have hget_L' : ∀ (j : ℕ) (hj : j < L'.length),
      L'[j]'hj =
        if h1 : j ≤ pk then L[j]'(by omega)
        else if j = pk + 1 then vk
        else L[qk + (j - (pk + 2))]'(by omega) := by
    intro j hj
    have hj' : j < ((L.take (pk + 1) ++ [vk]) ++ L.drop qk).length := by
      simpa only [L', hsucc] using hj
    have hEq : L'[j]'hj = ((L.take (pk + 1) ++ [vk]) ++ L.drop qk)[j]'hj' := by
      congr 1
    rw [hEq]
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp [hlen_take]; omega),
        List.getElem_append_left (by omega), List.getElem_take]
    · subst h2
      rw [List.getElem_append_left (by simp [hlen_take]),
        List.getElem_append_right (by omega)]
      simp [hlen_take]
    · rw [List.getElem_append_right (by simp [hlen_take]; omega), List.getElem_drop]
      congr 1; simp only [List.length_append, List.length_singleton, hlen_take]
  -- Explicit formula for contourCurve at k + 1
  have hcc_left : ∀ (i : ℕ) (hi : i + 1 < L'.length) (hip : i < pk),
      contourCurve C G (k + 1) (by omega) hkn i hi =
        contourCurve C G k hk (by omega) i (by omega) := by
    intro i hi hip
    rw [contourCurve_eq, contourCurve_eq]
    have ha : (C.contour (k + 1))[i]'(by omega) = (C.contour k)[i]'(by omega) := by
      change L'[i]'(by omega) = L[i]'(by omega)
      rw [hget_L' i (by omega)]; simp [show i ≤ pk by omega]
    have hb : (C.contour (k + 1))[i + 1]'hi = (C.contour k)[i + 1]'(by omega) := by
      change L'[i + 1]'hi = L[i + 1]'(by omega)
      rw [hget_L' (i + 1) hi]; simp [show i + 1 ≤ pk by omega]
    simp only [ha, hb]
  have hcc_p : ∀ (hi : pk + 1 < L'.length),
      contourCurve C G (k + 1) (by omega) hkn pk hi = directedEdgeCurve C G wp vk := by
    intro hi
    rw [contourCurve_eq]
    have ha : (C.contour (k + 1))[pk]'(by omega) = wp := by
      change L'[pk]'(by omega) = wp; rw [hget_L' pk (by omega)]; simp [wp]
    have hb : (C.contour (k + 1))[pk + 1]'hi = vk := by
      change L'[pk + 1]'hi = vk
      rw [hget_L' (pk + 1) hi]; simp [show ¬ pk + 1 ≤ pk by omega]
    simp only [ha, hb, hwp_lt, ↓reduceIte]
  have hcc_p1 : ∀ (hi : pk + 2 < L'.length),
      contourCurve C G (k + 1) (by omega) hkn (pk + 1) hi =
        (directedEdgeCurve C G wq vk).reverse := by
    intro hi
    rw [contourCurve_eq]
    have ha : (C.contour (k + 1))[pk + 1]'(by omega) = vk := by
      change L'[pk + 1]'(by omega) = vk
      rw [hget_L' (pk + 1) (by omega)]; simp [show ¬ pk + 1 ≤ pk by omega]
    have hb : (C.contour (k + 1))[pk + 1 + 1]'hi = wq := by
      change L'[pk + 1 + 1]'hi = wq
      rw [hget_L' (pk + 1 + 1) hi]
      have h1 : ¬ pk + 1 + 1 ≤ pk := by omega
      simp [h1, wq]
    simp only [ha, hb, not_lt.mpr hwq_lt.le, ↓reduceIte]
  have hcc_right : ∀ (i : ℕ) (hi : i + 1 < L'.length) (hip : pk + 2 ≤ i),
      contourCurve C G (k + 1) (by omega) hkn i hi =
        contourCurve C G k hk (by omega) (qk + (i - (pk + 2))) (by omega) := by
    intro i hi hip
    rw [contourCurve_eq, contourCurve_eq]
    have ha : (C.contour (k + 1))[i]'(by omega) =
        (C.contour k)[qk + (i - (pk + 2))]'(by omega) := by
      change L'[i]'(by omega) = L[qk + (i - (pk + 2))]'(by omega)
      rw [hget_L' i (by omega)]
      have h1 : ¬ i ≤ pk := by omega
      have h2 : ¬ i = pk + 1 := by omega
      simp [h1, h2]
    have hb : (C.contour (k + 1))[i + 1]'hi =
        (C.contour k)[qk + (i - (pk + 2)) + 1]'(by omega) := by
      change L'[i + 1]'hi = L[qk + (i - (pk + 2)) + 1]'(by omega)
      rw [hget_L' (i + 1) hi]
      have h1 : ¬ i + 1 ≤ pk := by omega
      have h2 : ¬ i + 1 = pk + 1 := by omega
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      congr 1; omega
    simp only [ha, hb]
  -- Helper: u-span of contourCurve k i is [u(L[i]), u(L[i+1])]
  have hu_span : ∀ i (hi : i + 1 < L.length) t (ht : t ∈ Icc (0 : ℝ) 1),
      uCoord (shiftPt C (L[i]'(by omega))) ≤
        uCoord ((contourCurve C G k hk (by omega) i hi).eval t) ∧
      uCoord ((contourCurve C G k hk (by omega) i hi).eval t) ≤
        uCoord (shiftPt C (L[i + 1]'hi)) ∧
      vCoord (shiftPt C (L[i]'(by omega))) ≤
        vCoord ((contourCurve C G k hk (by omega) i hi).eval t) ∧
      vCoord ((contourCurve C G k hk (by omega) i hi).eval t) ≤
        vCoord (shiftPt C (L[i + 1]'hi)) := by
    intro i hi t ht
    obtain ⟨hp0, hp3, hmu, hmv⟩ := contourCurve_uv_strictMono C G hk (by omega) i hi
    have h1 := hmu.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
    have h2 := hmu.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
    have h3 := hmv.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
    have h4 := hmv.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
    rw [CubicBezier.eval_zero, hp0] at h1 h3
    rw [CubicBezier.eval_one, hp3] at h2 h4
    exact ⟨h1, h2, h3, h4⟩
  -- Helper: uCoord & vCoord monotonicity along L
  have hL_u_lt : ∀ {i j : ℕ} (hij : i < j) (hj : j < L.length),
      uCoord (shiftPt C (L[i]'(by omega))) < uCoord (shiftPt C (L[j]'hj)) := by
    intro i j hij hj
    have h1 := (contour_mono_uv_final C hk (by omega) hij.le hj).1
    have hge : (1 : ℤ) ≤ ((j - i : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ j - i by omega)
    have h2 : (uInt C.finalShift (L[i]'(by omega)) : ℝ) + 4 ≤
      (uInt C.finalShift (L[j]'hj) : ℝ) := by
      exact_mod_cast (by linarith : uInt C.finalShift (L[i]'(by omega)) + 4 ≤
        uInt C.finalShift (L[j]'hj))
    simp only [uInt_eq_sub] at h2; push_cast at h2
    simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
  have hL_v_lt : ∀ {i j : ℕ} (hij : i < j) (hj : j < L.length),
      vCoord (shiftPt C (L[i]'(by omega))) < vCoord (shiftPt C (L[j]'hj)) := by
    intro i j hij hj
    have h1 := (contour_mono_uv_final C hk (by omega) hij.le hj).2
    have hge : (1 : ℤ) ≤ ((j - i : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ j - i by omega)
    have h2 : (vInt C.finalShift (L[i]'(by omega)) : ℝ) + 4 ≤
      (vInt C.finalShift (L[j]'hj) : ℝ) := by
      exact_mod_cast (by linarith : vInt C.finalShift (L[i]'(by omega)) + 4 ≤
        vInt C.finalShift (L[j]'hj))
    simp only [vInt_eq_add] at h2; push_cast at h2
    simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
  -- 1. Prove ALL new left edge points (t ∈ (0, 1]) are STRICTLY ABOVE Γ_k!
  have hleft_above : ∀ t ∈ Ioc (0 : ℝ) 1,
      AboveContour C G k hk (by omega) ((directedEdgeCurve C G wp vk).eval t) := by
    intro t ht i hi t' ht' hu_eq
    have hsp := hu_span i hi t' ht'
    have hu_gt_wp : uCoord (shiftPt C wp) < uCoord ((directedEdgeCurve C G wp vk).eval t) := by
      by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
        have hu := (shiftInv_left_geom C hL_new).2.1
        have : (uInt C.finalShift wp : ℝ) + 4 ≤ (uInt C.finalShift vk : ℝ) := by exact_mod_cast hu
        simp only [uInt_eq_sub] at this; push_cast at this
        simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
      · exact (leftEdge_uv_box C G hL_new ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).1
    have hu_le_vk : uCoord ((directedEdgeCurve C G wp vk).eval t) ≤ uCoord (shiftPt C vk) := by
      by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
      · exact (leftEdge_uv_box C G hL_new ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).2.1.le
    have hvk_lt_wp1 : uCoord (shiftPt C vk) < uCoord (shiftPt C (L[pk + 1]'(by omega))) := by
      obtain ⟨_, hright, hinn, _⟩ := C.shiftInv_final.step_edges (k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hright hinn
      have h4 : uInt C.finalShift vk + 4 ≤ uInt C.finalShift (L[pk + 1]'(by omega)) := by
        by_cases heq : pk + 1 = qk
        · simp only [heq]; simp only [uInt_eq_sub, L, vk, qk] at hright ⊢; omega
        · have := (hinn (pk + 1) (by omega) (by omega)).1
          simp only [uInt_eq_sub, L, vk] at this ⊢; omega
      have h4' : (uInt C.finalShift vk : ℝ) + 4 ≤
        (uInt C.finalShift (L[pk + 1]'(by omega)) : ℝ) := by
        exact_mod_cast h4
      simp only [uInt_eq_sub] at h4'; push_cast at h4'
      simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
    have hi_eq : i = pk := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : uCoord (shiftPt C (L[i + 1]'hi)) ≤ uCoord (shiftPt C wp) := by
          by_cases h1 : i + 1 = pk
          · simp [wp, h1]
          · exact (hL_u_lt (by omega : i + 1 < pk) (by omega)).le
        linarith
      · have hge : uCoord (shiftPt C (L[pk + 1]'(by omega))) ≤
        uCoord (shiftPt C (L[i]'(by omega))) := by
          by_cases h1 : pk + 1 = i
          · simp [h1]
          · exact (hL_u_lt (by omega : pk + 1 < i) (by omega)).le
        linarith
    subst hi_eq
    exact leftEdge_above_oldContourEdge C G hk hkn t ht t' ht' hu_eq
  -- 2. Prove vk itself is STRICTLY ABOVE Γ_k!
  have hvk_above : AboveContour C G k hk (by omega) (shiftPt C vk) := by
    have h := hleft_above 1 (right_mem_Ioc.mpr zero_lt_one)
    rwa [CubicBezier.eval_one, directedEdgeCurve_p3] at h
  -- 3. Prove ALL new right edge points (t ∈ (0, 1]) are STRICTLY ABOVE Γ_k!
  have hright_above : ∀ t ∈ Ioc (0 : ℝ) 1,
      AboveContour C G k hk (by omega) ((directedEdgeCurve C G wq vk).eval t) := by
    intro t ht i hi t' ht' hu_eq
    have hsp := hu_span i hi t' ht'
    have hv_ge_vk : vCoord (shiftPt C vk) ≤ vCoord ((directedEdgeCurve C G wq vk).eval t) := by
      by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
      · exact (rightEdge_uv_box C G hR_new ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).2.2.1.le
    have hv_lt_wq : vCoord ((directedEdgeCurve C G wq vk).eval t) < vCoord (shiftPt C wq) := by
      by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
        have hv := (shiftInv_right_geom C hR_new).2.2
        have : (vInt C.finalShift vk : ℝ) + 4 ≤ (vInt C.finalShift wq : ℝ) := by exact_mod_cast hv
        simp only [vInt_eq_add] at this; push_cast at this
        simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
      · exact (rightEdge_uv_box C G hR_new ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).2.2.2
    have hu_lt_wq : uCoord ((directedEdgeCurve C G wq vk).eval t) < uCoord (shiftPt C wq) := by
      by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
        have hu := (shiftInv_right_geom C hR_new).2.1
        have : (uInt C.finalShift vk : ℝ) + 8 ≤ (uInt C.finalShift wq : ℝ) := by exact_mod_cast hu
        simp only [uInt_eq_sub] at this; push_cast at this
        simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
      · exact (rightEdge_uv_box C G hR_new ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).2.1
    have hwq1_lt_vk : vCoord (shiftPt C (L[qk - 1]'(by omega))) < vCoord (shiftPt C vk) := by
      obtain ⟨hleft, _, hinn, _⟩ := C.shiftInv_final.step_edges (k + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hleft hinn
      have h4 : vInt C.finalShift (L[qk - 1]'(by omega)) + 4 ≤ vInt C.finalShift vk := by
        by_cases heq : qk - 1 = pk
        · simp only [heq]; simp only [vInt_eq_add, L, vk, pk] at hleft ⊢; omega
        · have := (hinn (qk - 1) (by omega) (by omega)).2
          simp only [vInt_eq_add, L, vk] at this ⊢; omega
      have h4' : (vInt C.finalShift (L[qk - 1]'(by omega)) : ℝ) + 4 ≤
        (vInt C.finalShift vk : ℝ) := by
        exact_mod_cast h4
      simp only [vInt_eq_add] at h4'; push_cast at h4'
      simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
    by_cases hi_ge : qk ≤ i
    · -- Impossible: u(L[i]) ≥ u(wq) > u(new)
      have hge : uCoord (shiftPt C wq) ≤ uCoord (shiftPt C (L[i]'(by omega))) := by
        by_cases heq : qk = i
        · simp [wq, heq]
        · exact (hL_u_lt (by omega : qk < i) (by omega)).le
      linarith
    · by_cases hi_lt : i < qk - 1
      · -- Easy: v(contour(i)) ≤ v(L[i+1]) ≤ v(L[qk - 1]) < v(vk) ≤ v(new)!
        have hle : vCoord (shiftPt C (L[i + 1]'hi)) ≤
          vCoord (shiftPt C (L[qk - 1]'(by omega))) := by
          by_cases heq : i + 1 = qk - 1
          · simp [heq]
          · exact (hL_v_lt (by omega : i + 1 < qk - 1) (by omega)).le
        linarith
      · -- Exactly i = qk - 1! Use IVT on v + rightEdge_left_of_oldContourEdge!
        have hi_eq : i = qk - 1 := by omega
        subst hi_eq
        obtain ⟨hp0, hp3, hmu, hmv⟩ := contourCurve_uv_strictMono C G hk (by omega) (qk - 1) hi
        set c_old := contourCurve C G k hk (by omega) (qk - 1) hi
        have hcont_v : ContinuousOn (fun s ↦ vCoord (c_old.eval s)) (Icc 0 1) := by
          have hce : Continuous c_old.eval := c_old.contDiff_eval.continuous
          exact (((PiLp.continuous_apply 2 _ 0).comp hce).add
            ((PiLp.continuous_apply 2 _ 1).comp hce)).continuousOn
        have hqsub : qk - 1 + 1 = qk := by omega
        have hmem_v : vCoord ((directedEdgeCurve C G wq vk).eval t) ∈
            Icc (vCoord (c_old.eval 0)) (vCoord (c_old.eval 1)) := by
          rw [CubicBezier.eval_zero, CubicBezier.eval_one, hp0, hp3]
          have hget_wq : L[qk - 1 + 1]'hi = wq := by simp [wq, hqsub]
          rw [hget_wq]; exact ⟨by linarith, hv_lt_wq.le⟩
        obtain ⟨t_v, ht_v, htv_eq⟩ := intermediate_value_Icc zero_le_one hcont_v hmem_v
        have hu_lt := rightEdge_left_of_oldContourEdge C G hk hkn t ht t_v ht_v htv_eq
        rw [← hu_eq] at hu_lt
        have ht'_lt_tv : t' < t_v := by
          by_contra hge; push Not at hge
          have := hmu.monotoneOn ht_v ht' hge; linarith
        have hv_lt := hmv ht' ht_v ht'_lt_tv
        linarith
  -- 4. Prove ALL new inner edge points (t ∈ (0, 1)) are STRICTLY ABOVE Γ_k!
  have hinner_above : ∀ a (hI : IsInnerEdge C a vk), ∀ t ∈ Ioo (0 : ℝ) 1,
      AboveContour C G k hk (by omega) ((directedEdgeCurve C G a vk).eval t) := by
    intro a hI t ht i hi t' ht' hu_eq
    have hbx := innerEdge_uv_box C G hI ht
    have hsp := hu_span i hi t' ht'
    rcases hI with ⟨_, r, hr1, hr2, hget⟩
    have hr_lt : r < L.length := by
      have := hpq.2; dsimp only [vk] at hr1 hr2; omega
    simp only [vk, Nat.add_sub_cancel] at hget
    rw [List.getElem?_eq_getElem hr_lt, Option.some.injEq] at hget
    have hi_lt_r : i < r := by
      by_contra hge; push Not at hge
      have h1 : uCoord (shiftPt C a) ≤ uCoord (shiftPt C (L[i]'(by omega))) := by
        rw [← hget]
        by_cases heq : r = i
        · simp [heq]
        · exact (hL_u_lt (by omega : r < i) (by omega)).le
      linarith
    have hv_le : vCoord (shiftPt C (L[i + 1]'hi)) ≤ vCoord (shiftPt C a) := by
      rw [← hget]
      by_cases heq : i + 1 = r
      · simp [heq]
      · exact (hL_v_lt (by omega : i + 1 < r) hr_lt).le
    linarith
  -- 5. Monotonicity: BelowContour k p → BelowContour (k + 1) p!
  have hbelow_lift : ∀ {p : EuclideanSpace ℝ (Fin 2)},
      BelowContour C G k hk (by omega) p → BelowContour C G (k + 1) (by omega) hkn p := by
    intro p hp
    refine ⟨hp.1, hp.2.1, fun i hi t ht hu_eq ↦ ?_⟩
    by_cases h1 : i < pk
    · rw [hcc_left i hi h1] at hu_eq ⊢
      exact hp.2.2 i (by omega) t ht hu_eq
    · by_cases h2 : i = pk
      · subst h2; rw [hcc_p hi] at hu_eq ⊢
        by_cases ht0 : t = 0
        · subst ht0; rw [CubicBezier.eval_zero, directedEdgeCurve_p0] at hu_eq ⊢
          have h := hp.2.2 pk (by omega) 0 (left_mem_Icc.mpr zero_le_one)
          obtain ⟨hp0, _, _, _⟩ := contourCurve_uv_strictMono C G hk (by omega) pk (by omega)
          rw [CubicBezier.eval_zero, hp0] at h; exact h hu_eq
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          obtain ⟨j, hj, s, hs, hsu⟩ := exists_contourCurve_u_eq C G hk (by omega) hp.1 hp.2.1
          have hlo := hp.2.2 j hj s hs hsu
          have hhi := hleft_above t ⟨ht_pos, ht.2⟩ j hj s hs (hsu.trans hu_eq.symm)
          linarith
      · by_cases h3 : i = pk + 1
        · subst h3; rw [hcc_p1 hi] at hu_eq ⊢
          rw [CubicBezier.eval_reverse] at hu_eq ⊢
          by_cases ht1 : t = 1
          · subst ht1; simp only [sub_self, CubicBezier.eval_zero, directedEdgeCurve_p0] at hu_eq ⊢
            have h := hp.2.2 (qk - 1) (by omega) 1 (right_mem_Icc.mpr zero_le_one)
            obtain ⟨_, hp3, _, _⟩ :=
              contourCurve_uv_strictMono C G hk (by omega) (qk - 1) (by omega)
            have hqsub : qk - 1 + 1 = qk := by omega
            have hget_wq : L[qk - 1 + 1]'(by omega) = wq := by simp [wq, hqsub]
            rw [CubicBezier.eval_one, hp3, hget_wq] at h; exact h hu_eq
          · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
            obtain ⟨j, hj, s, hs, hsu⟩ := exists_contourCurve_u_eq C G hk (by omega) hp.1 hp.2.1
            have hlo := hp.2.2 j hj s hs hsu
            have hhi := hright_above (1 - t) ⟨by linarith, by linarith [ht.1]⟩ j hj s hs
              (hsu.trans hu_eq.symm)
            linarith
        · rw [hcc_right i hi (by omega)] at hu_eq ⊢
          exact hp.2.2 (qk + (i - (pk + 2))) (by omega) t ht hu_eq
  -- 6. Every point on contour (k + 1) lies BelowContour (k + 1)!
  have hcc'_below : ∀ i (hi : i + 1 < L'.length) t (ht : t ∈ Icc (0 : ℝ) 1),
      BelowContour C G (k + 1) (by omega) hkn
        ((contourCurve C G (k + 1) (by omega) hkn i hi).eval t) := by
    intro i hi t ht
    obtain ⟨hp0, hp3, hmu, _⟩ := contourCurve_uv_strictMono C G (by omega) hkn i hi
    obtain ⟨hlen', hhead', hlast'⟩ := C.contour_endpoints (k + 1) (by omega) hkn
    have h0_eq' : L'[0]'(by omega) = ⟨0, by omega⟩ := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead'
      exact hhead'
    have hlast_eq' : L'[L'.length - 1]'(by omega) = ⟨1, by omega⟩ := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hlast'
      exact hlast'
    have hL'_u_le : ∀ {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (hj₂ : j₂ < L'.length),
        uCoord (shiftPt C (L'[j₁]'(by omega))) ≤ uCoord (shiftPt C (L'[j₂]'hj₂)) := by
      intro j₁ j₂ hle hj₂
      have h1 := (contour_mono_uv_final C (by omega) hkn hle hj₂).1
      have h2 : (uInt C.finalShift (L'[j₁]'(by omega)) : ℝ) ≤
        (uInt C.finalShift (L'[j₂]'hj₂) : ℝ) := by
        exact_mod_cast (by linarith : uInt C.finalShift (L'[j₁]'(by omega)) ≤
          uInt C.finalShift (L'[j₂]'hj₂))
      simp only [uInt_eq_sub] at h2; push_cast at h2
      simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
    have h1 := hmu.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
    have h2 := hmu.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
    rw [CubicBezier.eval_zero, hp0] at h1; rw [CubicBezier.eval_one, hp3] at h2
    refine ⟨(h0_eq' ▸ hL'_u_le (Nat.zero_le i) (by omega)).trans h1,
      h2.trans (hlast_eq' ▸ hL'_u_le (by omega : i + 1 ≤ L'.length - 1) (by omega)),
      fun j hj s hs heq ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; rw [hmu.injOn ht hs heq.symm]
    · obtain ⟨hp0j, hp3j, hmuj, _⟩ := contourCurve_uv_strictMono C G (by omega) hkn j hj
      have hj1 := hmuj.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
      have hj2 := hmuj.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2
      rw [CubicBezier.eval_zero, hp0j] at hj1; rw [CubicBezier.eval_one, hp3j] at hj2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hbridge := hL'_u_le (by omega : i + 1 ≤ j) (by omega)
        have heq_u : uCoord (shiftPt C (L'[i + 1]'hi)) = uCoord (shiftPt C (L'[j]'(by omega))) := by
          linarith
        have hij1 : i + 1 = j := by
          by_contra hne'
          have hmono := (contour_mono_uv_final C (by omega) hkn (by omega : i + 1 ≤ j) (by omega)).1
          have hge1 : (1 : ℤ) ≤ ((j - (i + 1) : ℕ) : ℤ) := by
            exact_mod_cast (show 1 ≤ j - (i + 1) by omega)
          have h4 : (uInt C.finalShift (L'[i + 1]'hi) : ℝ) + 4 ≤
              (uInt C.finalShift (L'[j]'(by omega)) : ℝ) := by exact_mod_cast (by linarith)
          simp only [uInt_eq_sub] at h4; push_cast at h4
          simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one] at heq_u
          linarith
        subst hij1
        have ht1 : t = 1 := hmu.injOn ht (right_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_one, hp3]; linarith)
        have hs0 : s = 0 := hmuj.injOn hs (left_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_zero, hp0j]; linarith)
        subst ht1; subst hs0; rw [CubicBezier.eval_one, hp3, CubicBezier.eval_zero, hp0j]
      · have hbridge := hL'_u_le (by omega : j + 1 ≤ i) (by omega)
        have heq_u : uCoord (shiftPt C (L'[j + 1]'hj)) = uCoord (shiftPt C (L'[i]'(by omega))) := by
          linarith
        have hji1 : j + 1 = i := by
          by_contra hne'
          have hmono := (contour_mono_uv_final C (by omega) hkn (by omega : j + 1 ≤ i) (by omega)).1
          have hge1 : (1 : ℤ) ≤ ((i - (j + 1) : ℕ) : ℤ) := by
            exact_mod_cast (show 1 ≤ i - (j + 1) by omega)
          have h4 : (uInt C.finalShift (L'[j + 1]'hj) : ℝ) + 4 ≤
              (uInt C.finalShift (L'[i]'(by omega)) : ℝ) := by exact_mod_cast (by linarith)
          simp only [uInt_eq_sub] at h4; push_cast at h4
          simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one] at heq_u
          linarith
        subst hji1
        have ht0 : t = 0 := hmu.injOn ht (left_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_zero, hp0]; linarith)
        have hs1 : s = 1 := hmuj.injOn hs (right_mem_Icc.mpr zero_le_one) (by
          rw [CubicBezier.eval_one, hp3j]; linarith)
        subst ht0; subst hs1; rw [CubicBezier.eval_zero, hp0, CubicBezier.eval_one, hp3j]
  -- 7. Every new inner edge (a, vk) lies BelowContour (k + 1)!
  have hinner_below' : ∀ a (hI : IsInnerEdge C a vk) t (ht : t ∈ Icc (0 : ℝ) 1),
      BelowContour C G (k + 1) (by omega) hkn ((directedEdgeCurve C G a vk).eval t) := by
    intro a hI t ht
    by_cases ht0 : t = 0
    · subst ht0; rw [CubicBezier.eval_zero, directedEdgeCurve_p0]
      exact hbelow_lift (ih.vert_below a (by
        have := isInnerEdge_lt C hI; dsimp [vk] at this; omega))
    · by_cases ht1 : t = 1
      · subst ht1; rw [CubicBezier.eval_one, directedEdgeCurve_p3]
        have h := hcc'_below pk (by omega) 1 (right_mem_Icc.mpr zero_le_one)
        rwa [hcc_p, CubicBezier.eval_one, directedEdgeCurve_p3] at h
      · have htIoo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
        have hbx := innerEdge_uv_box C G hI htIoo
        have hvk_b : BelowContour C G (k + 1) (by omega) hkn (shiftPt C vk) := by
          have h := hcc'_below pk (by omega) 1 (right_mem_Icc.mpr zero_le_one)
          rwa [hcc_p, CubicBezier.eval_one, directedEdgeCurve_p3] at h
        have ha_b := hbelow_lift (ih.vert_below a (by
          have := isInnerEdge_lt C hI; dsimp [vk] at this; omega))
        refine ⟨hvk_b.1.trans hbx.1.le, hbx.2.1.le.trans ha_b.2.1, fun i hi s hs hu_eq ↦ ?_⟩
        obtain ⟨hp0i, hp3i, hmui, hmvi⟩ := contourCurve_uv_strictMono C G (by omega) hkn i hi
        have hs1 := hmui.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
        have hs2 := hmui.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2
        have hsv1 := hmvi.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
        rw [CubicBezier.eval_zero, hp0i] at hs1 hsv1; rw [CubicBezier.eval_one, hp3i] at hs2
        have hi_ge : pk + 1 ≤ i := by
          by_contra hlt; push Not at hlt
          have hle_vk : uCoord (shiftPt C (L'[i + 1]'hi)) ≤ uCoord (shiftPt C vk) := by
            have hmono := (contour_mono_uv_final C (by omega) hkn (by omega : i + 1 ≤
              pk + 1) (by omega)).1
            have h1 : (uInt C.finalShift (L'[i + 1]'hi) : ℝ) ≤
              (uInt C.finalShift (L'[pk + 1]'(by omega)) : ℝ) := by
              exact_mod_cast (by linarith : uInt C.finalShift (L'[i + 1]'hi) ≤
                uInt C.finalShift (L'[pk + 1]'(by omega)))
            have hget_vk : L'[pk + 1]'(by omega) = vk := by
              rw [hget_L' (pk + 1) (by omega)]; simp [show ¬ pk + 1 ≤ pk by omega]
            rw [hget_vk] at h1
            simp only [uInt_eq_sub] at h1; push_cast at h1
            simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
          linarith
        have hvk_le_vi : vCoord (shiftPt C vk) ≤ vCoord (shiftPt C (L'[i]'(by omega))) := by
          have hmono := (contour_mono_uv_final C (by omega) hkn hi_ge (by omega)).2
          have h1 : (vInt C.finalShift (L'[pk + 1]'(by omega)) : ℝ) ≤
            (vInt C.finalShift (L'[i]'(by omega)) : ℝ) := by
            exact_mod_cast (by linarith : vInt C.finalShift (L'[pk + 1]'(by omega)) ≤
              vInt C.finalShift (L'[i]'(by omega)))
          have hget_vk : L'[pk + 1]'(by omega) = vk := by
            rw [hget_L' (pk + 1) (by omega)]; simp [show ¬ pk + 1 ≤ pk by omega]
          rw [hget_vk] at h1
          simp only [vInt_eq_add] at h1; push_cast at h1
          simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
        linarith
  -- Helper: any new edge (a, vk) (a < vk, T.Adj a vk) is strictly above Γ_k on (0, 1)
  have hnew_edge_above : ∀ a : Fin C.n, a.1 < k + 1 → T.Adj (C.equiv a) (C.equiv vk) →
      ∀ t ∈ Ioo (0 : ℝ) 1,
        AboveContour C G k hk (by omega) ((directedEdgeCurve C G a vk).eval t) := by
    intro a ha hadj t ht
    rcases edge_classify C ha hadj with hB | hL | hR | hI
    · exact absurd hB.2 (by dsimp [vk]; omega)
    · have ha_wp : a = wp := by
        rcases hL with ⟨_, h2⟩ | ⟨_, hget⟩
        · dsimp [vk] at h2; omega
        · simp only [vk, Nat.add_sub_cancel] at hget
          rw [List.getElem?_eq_getElem (by omega : pk < L.length), Option.some.injEq] at hget
          exact hget.symm
      subst ha_wp; exact hleft_above t ⟨ht.1, ht.2.le⟩
    · have ha_wq : a = wq := by
        rcases hR with ⟨_, h2⟩ | ⟨_, hget⟩
        · dsimp [vk] at h2; omega
        · simp only [vk, Nat.add_sub_cancel] at hget
          rw [List.getElem?_eq_getElem hpq.2, Option.some.injEq] at hget
          exact hget.symm
      subst ha_wq; exact hright_above t ⟨ht.1, ht.2.le⟩
    · exact hinner_above a hI t ht
  -- Helper: any two distinct new edges (a₁, vk) and (a₂, vk) are disjoint on (0, 1)
  have hnew_edges_disj : ∀ a₁ a₂ : Fin C.n, a₁.1 < k + 1 → a₂.1 < k + 1 →
      T.Adj (C.equiv a₁) (C.equiv vk) → T.Adj (C.equiv a₂) (C.equiv vk) → a₁ ≠ a₂ →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (directedEdgeCurve C G a₁ vk).eval t₁ ≠ (directedEdgeCurve C G a₂ vk).eval t₂ := by
    intro a₁ a₂ ha₁ ha₂ hadj₁ hadj₂ hne t₁ ht₁ t₂ ht₂ heq
    have htype : ∀ a, a.1 < k + 1 → T.Adj (C.equiv a) (C.equiv vk) →
        a = wp ∨ a = wq ∨ IsInnerEdge C a vk := by
      intro a ha hadj
      rcases edge_classify C ha hadj with hB | hL | hR | hI
      · exact absurd hB.2 (by dsimp [vk]; omega)
      · left; rcases hL with ⟨_, h2⟩ | ⟨_, hget⟩
        · dsimp [vk] at h2; omega
        · simp only [vk, Nat.add_sub_cancel] at hget
          rw [List.getElem?_eq_getElem (by omega : pk < L.length), Option.some.injEq] at hget
          exact hget.symm
      · right; left; rcases hR with ⟨_, h2⟩ | ⟨_, hget⟩
        · dsimp [vk] at h2; omega
        · simp only [vk, Nat.add_sub_cancel] at hget
          rw [List.getElem?_eq_getElem hpq.2, Option.some.injEq] at hget
          exact hget.symm
      · exact Or.inr (Or.inr hI)
    have hu_eq := congrArg uCoord heq
    have hv_eq := congrArg vCoord heq
    rcases htype a₁ ha₁ hadj₁ with rfl | rfl | hI₁ <;>
      rcases htype a₂ ha₂ hadj₂ with rfl | rfl | hI₂
    · exact hne rfl
    · have h1 := leftEdge_uv_box C G hL_new ht₁; have h2 :=
      rightEdge_uv_box C G hR_new ht₂; linarith
    · have h1 := leftEdge_uv_box C G hL_new ht₁; have h2 := innerEdge_uv_box C G hI₂ ht₂; linarith
    · have h1 := rightEdge_uv_box C G hR_new ht₁; have h2 :=
      leftEdge_uv_box C G hL_new ht₂; linarith
    · exact hne rfl
    · have h1 := rightEdge_uv_box C G hR_new ht₁; have h2 := innerEdge_uv_box C G hI₂ ht₂; linarith
    · have h1 := innerEdge_uv_box C G hI₁ ht₁; have h2 := leftEdge_uv_box C G hL_new ht₂; linarith
    · have h1 := innerEdge_uv_box C G hI₁ ht₁; have h2 := rightEdge_uv_box C G hR_new ht₂; linarith
    · exact innerEdges_disjoint C G hI₁ hI₂ hne ht₁ ht₂ heq
  -- Assemble StepPlanarInv (k + 1)!
  refine
    { vert_below := fun w hw ↦ by
        by_cases hwk : w.1 ≤ k
        · exact hbelow_lift (ih.vert_below w hwk)
        · have hweq : w = vk := Fin.ext (by dsimp [vk]; omega)
          subst hweq
          have h := hcc'_below pk (by omega) 1 (right_mem_Icc.mpr zero_le_one)
          rwa [hcc_p, CubicBezier.eval_one, directedEdgeCurve_p3] at h
      edge_below := fun a b hab hb hadj t ht ↦ by
        by_cases hbk : b.1 ≤ k
        · exact hbelow_lift (ih.edge_below a b hab hbk hadj t ht)
        · have hbeq : b = vk := Fin.ext (by dsimp [vk]; omega)
          subst hbeq
          rcases edge_classify C hab hadj with hB | hL | hR | hI
          · exact absurd hB.2 (by dsimp [vk]; omega)
          · have ha_wp : a = wp := by
              rcases hL with ⟨_, h2⟩ | ⟨_, hget⟩
              · dsimp [vk] at h2; omega
              · simp only [vk, Nat.add_sub_cancel] at hget
                rw [List.getElem?_eq_getElem (by omega : pk < L.length), Option.some.injEq] at hget
                exact hget.symm
            subst ha_wp
            have h := hcc'_below pk (by omega) t ht
            rwa [hcc_p] at h
          · have ha_wq : a = wq := by
              rcases hR with ⟨_, h2⟩ | ⟨_, hget⟩
              · dsimp [vk] at h2; omega
              · simp only [vk, Nat.add_sub_cancel] at hget
                rw [List.getElem?_eq_getElem hpq.2, Option.some.injEq] at hget
                exact hget.symm
            subst ha_wq
            have h := hcc'_below (pk +
              1) (by omega) (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            simpa [hcc_p1, CubicBezier.eval_reverse] using h
          · exact hinner_below' a hI t ht
      vert_inj := fun a b ha hb hEq ↦ by
        by_cases hak : a.1 ≤ k <;> by_cases hbk : b.1 ≤ k
        · exact ih.vert_inj a b hak hbk hEq
        · have hbeq : b = vk := Fin.ext (by dsimp [vk]; omega)
          subst hbeq
          exact absurd hEq (ne_of_below_above C G hk (by omega) (ih.vert_below a hak) hvk_above)
        · have haeq : a = vk := Fin.ext (by dsimp [vk]; omega)
          subst haeq
          exact absurd hEq.symm
            (ne_of_below_above C G hk (by omega) (ih.vert_below b hbk) hvk_above)
        · exact Fin.ext (by omega)
      vert_not_in_edge := fun a b w hab hb hw hadj t ht ↦ by
        by_cases hbk : b.1 ≤ k
        · by_cases hwk : w.1 ≤ k
          · exact ih.vert_not_in_edge a b w hab hbk hwk hadj t ht
          · have hweq : w = vk := Fin.ext (by dsimp [vk]; omega)
            subst hweq
            exact ne_of_below_above C G hk (by omega)
              (ih.edge_below a b hab hbk hadj t ⟨ht.1.le, ht.2.le⟩) hvk_above
        · have hbeq : b = vk := Fin.ext (by dsimp [vk]; omega)
          subst hbeq
          by_cases hwk : w.1 ≤ k
          · exact (ne_of_below_above C G hk (by omega) (ih.vert_below w hwk)
              (hnew_edge_above a hab hadj t ht)).symm
          · have hweq : w = vk := Fin.ext (by dsimp [vk]; omega)
            subst hweq
            intro heq
            have hsimp := (directedEdgeCurve_isRegular_and_curv C G hab hadj).2.1
            have h1 : (directedEdgeCurve C G a vk).eval 1 = shiftPt C vk := by
              rw [CubicBezier.eval_one, directedEdgeCurve_p3]
            have := hsimp ⟨ht.1.le, ht.2.le⟩ (right_mem_Icc.mpr zero_le_one) (heq.trans h1.symm)
            linarith [ht.2]
      edge_disj := fun a₁ b₁ a₂ b₂ h1 hb1 h2 hb2 hadj1 hadj2 hne t₁ ht₁ t₂ ht₂ ↦ by
        by_cases hb1k : b₁.1 ≤ k <;> by_cases hb2k : b₂.1 ≤ k
        · exact ih.edge_disj a₁ b₁ a₂ b₂ h1 hb1k h2 hb2k hadj1 hadj2 hne t₁ ht₁ t₂ ht₂
        · have hb2eq : b₂ = vk := Fin.ext (by dsimp [vk]; omega)
          subst hb2eq
          exact ne_of_below_above C G hk (by omega)
            (ih.edge_below a₁ b₁ h1 hb1k hadj1 t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
            (hnew_edge_above a₂ h2 hadj2 t₂ ht₂)
        · have hb1eq : b₁ = vk := Fin.ext (by dsimp [vk]; omega)
          subst hb1eq
          exact (ne_of_below_above C G hk (by omega)
            (ih.edge_below a₂ b₂ h2 hb2k hadj2 t₂ ⟨ht₂.1.le, ht₂.2.le⟩)
            (hnew_edge_above a₁ h1 hadj1 t₁ ht₁)).symm
        · have hb1eq : b₁ = vk := Fin.ext (by dsimp [vk]; omega)
          have hb2eq : b₂ = vk := Fin.ext (by dsimp [vk]; omega)
          subst hb1eq; subst hb2eq
          have ha_ne : a₁ ≠ a₂ := hne.elim id (fun h ↦ absurd rfl h)
          exact hnew_edges_disj a₁ a₂ h1 h2 hadj1 hadj2 ha_ne t₁ ht₁ t₂ ht₂ }

private lemma stepPlanarInv_final (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    StepPlanarInv C G (C.n - 1) (by have := C.hn; omega) (by have := C.hn; omega) := by
  have hrec : ∀ k (hk : 2 ≤ k) (hkn : k < C.n), StepPlanarInv C G k hk hkn := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hkn
      by_cases hk2 : k + 1 = 2
      · have hk1 : k = 1 := by omega
        subst hk1; exact stepPlanarInv_base C G
      · exact stepPlanarInv_step C G (by omega) hkn (ih (by omega) (by omega))
  exact hrec (C.n - 1) (by have := C.hn; omega) (by have := C.hn; omega)

/-- The cubic Bézier drawing `planarBezierDrawing C G` of `T` is topologically planar. -/
theorem planarBezierDrawing_isPlanar (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] : (planarBezierDrawing C G).IsPlanar := by
  have hfin := stepPlanarInv_final C G
  rw [CubicBezierDrawing.isPlanar_iff, SimpleGraph.isPlanarDrawing_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Vertex injectivity
    intro u v hEq
    have hpt := planarToComplex.injective hEq
    exact C.equiv.symm.injective (hfin.vert_inj _ _ (by omega) (by omega) hpt)
  · -- Each edge path is injective (simple)
    intro u v h
    have hsimp : ((planarBezierDrawing C G).edgeCurve h).IsSimple := by
      simp only [planarBezierDrawing_edgeCurve]
      split_ifs with hlt
      · exact (directedEdgeCurve_isRegular_and_curv C G hlt (by simpa using h)).2.1
      · have hlt' : (C.equiv.symm v).1 < (C.equiv.symm u).1 :=
          lt_of_le_of_ne (not_lt.mp hlt)
            (fun heq ↦ h.ne (C.equiv.symm.injective (Fin.ext heq.symm)))
        exact (directedEdgeCurve_isRegular_and_curv C G hlt' (by simpa using h.symm)).2.1.reverse
    exact hsimp.injective_toPath
  · -- Reversal symmetry of trace
    intro u v h
    change range ((planarBezierDrawing C G).edgeCurve h.symm).toPath =
      range ((planarBezierDrawing C G).edgeCurve h).toPath
    rw [(planarBezierDrawing C G).symm_curve h, CubicBezier.range_toPath_reverse]
  · -- No vertex lies in the open interior of any edge
    intro u v h w hw
    change planarToComplex (shiftPt C (C.equiv.symm w)) ∈
      ((planarBezierDrawing C G).edgeCurve h).toPath '' Ioo (0 : unitInterval) 1 at hw
    rw [CubicBezier.image_Ioo_toPath] at hw
    rcases hw with ⟨p, ⟨t, ht, rfl⟩, hp⟩
    have hpt := planarToComplex.injective hp
    simp only [planarBezierDrawing_edgeCurve] at hpt
    split_ifs at hpt with hlt
    · exact hfin.vert_not_in_edge _ _ _ hlt (by omega) (by omega) (by simpa using h) t ht hpt
    · have hlt' : (C.equiv.symm v).1 < (C.equiv.symm u).1 :=
        lt_of_le_of_ne (not_lt.mp hlt)
          (fun heq ↦ h.ne (C.equiv.symm.injective (Fin.ext heq.symm)))
      rw [CubicBezier.eval_reverse] at hpt
      exact hfin.vert_not_in_edge _ _ _ hlt' (by omega) (by omega) (by simpa using h.symm)
        (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hpt
  · -- Distinct unoriented edges have disjoint open interiors
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    change z ∈ ((planarBezierDrawing C G).edgeCurve h₁).toPath '' Ioo (0 : unitInterval) 1 at hz₁
    change z ∈ ((planarBezierDrawing C G).edgeCurve h₂).toPath '' Ioo (0 : unitInterval) 1 at hz₂
    rw [CubicBezier.image_Ioo_toPath] at hz₁ hz₂
    rcases hz₁ with ⟨p₁, ⟨t₁, ht₁, rfl⟩, hp₁⟩
    rcases hz₂ with ⟨p₂, ⟨t₂, ht₂, rfl⟩, hp₂⟩
    have hpt : ((planarBezierDrawing C G).edgeCurve h₁).eval t₁ =
        ((planarBezierDrawing C G).edgeCurve h₂).eval t₂ :=
      planarToComplex.injective (hp₁.trans hp₂.symm)
    set a₁ := C.equiv.symm u₁; set b₁ := C.equiv.symm v₁
    set a₂ := C.equiv.symm u₂; set b₂ := C.equiv.symm v₂
    have hord : ∀ (x y : Fin C.n) (hxy : T.Adj (C.equiv x) (C.equiv y)) (t : ℝ),
        t ∈ Ioo (0 : ℝ) 1 →
        ∃ (p q : Fin C.n) (s : ℝ), p.1 < q.1 ∧ T.Adj (C.equiv p) (C.equiv q) ∧
          s ∈ Ioo (0 : ℝ) 1 ∧ s(p, q) = s(x, y) ∧
          (if x.1 < y.1 then directedEdgeCurve C G x y
            else (directedEdgeCurve C G y x).reverse).eval t =
            (directedEdgeCurve C G p q).eval s := by
      intro x y hxy t ht
      by_cases hlt : x.1 < y.1
      · exact ⟨x, y, t, hlt, hxy, ht, rfl, by simp [hlt]⟩
      · have hlt' : y.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt)
          (fun heq ↦ hxy.ne (congrArg C.equiv (Fin.ext heq.symm)))
        exact ⟨y, x, 1 - t, hlt', hxy.symm, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          Sym2.eq_swap, by simp [hlt, CubicBezier.eval_reverse]⟩
    obtain ⟨p₁, q₁, s₁, hlt₁, hadj₁, hs₁, hsym₁, heq₁⟩ :=
      hord a₁ b₁ (by simpa [a₁, b₁] using h₁) t₁ ht₁
    obtain ⟨p₂, q₂, s₂, hlt₂, hadj₂, hs₂, hsym₂, heq₂⟩ :=
      hord a₂ b₂ (by simpa [a₂, b₂] using h₂) t₂ ht₂
    simp only [planarBezierDrawing_edgeCurve] at hpt
    rw [heq₁, heq₂] at hpt
    have hpq_ne : p₁ ≠ p₂ ∨ q₁ ≠ q₂ := by
      by_contra hboth; push Not at hboth
      apply hne
      have hs : s(a₁, b₁) = s(a₂, b₂) := hsym₁.symm.trans (by rw [hboth.1, hboth.2]; exact hsym₂)
      have := congrArg (Sym2.map C.equiv) hs
      simpa [a₁, b₁, a₂, b₂] using this
    exact hfin.edge_disj p₁ q₁ p₂ q₂ hlt₁ (by omega) hlt₂ (by omega) hadj₁ hadj₂ hpq_ne
      s₁ hs₁ s₂ hs₂ hpt


end CanonicalDrawingConstruction

end Papers.arxiv_2410_12083
