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

public import Papers.arxiv_2410_12083.PlanarBezierSetup

/-!
# Edge Separation Lemmas and Inductive Planarity Invariant

Proves local separation between newly added left/right/inner edges and the previous contour
in the Section 4 planar cubic Bézier drawing, establishes `(u, v)` bounding boxes for each edge
type, and defines the inductive planarity invariant `StepPlanarInv`.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

section CanonicalDrawingConstruction

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- Key local separation along `Port R`: comparing new left edge `(w_p, v)` against old contour
edge `e_0 = (w_p, w_{p+1})`. -/
lemma leftEdge_above_oldContourEdge (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 < C.n) :
    let pk := C.p (k + 1)
    let hpq := C.pq_bounds k hk hkn
    let wp := (C.contour k)[pk]'(by omega)
    let vk : Fin C.n := ⟨k + 1, hkn⟩
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      uCoord ((contourCurve C G k hk (by omega) pk (by omega)).eval t') =
        uCoord ((directedEdgeCurve C G wp vk).eval t) →
      vCoord ((contourCurve C G k hk (by omega) pk (by omega)).eval t') <
        vCoord ((directedEdgeCurve C G wp vk).eval t) := by
  classical
  dsimp only
  intro t ht t' ht' hu_eq
  have hpq := C.pq_bounds k hk hkn
  set wp := (C.contour k)[C.p (k + 1)]'(by omega)
  set wp1 := (C.contour k)[C.p (k + 1) + 1]'(by omega)
  set vk : Fin C.n := ⟨k + 1, hkn⟩
  have hL_new : IsLeftEdge C wp vk := Or.inr ⟨show 3 ≤ k + 1 by omega, by
    simp only [vk, Nat.add_sub_cancel]; exact List.getElem?_eq_getElem (by omega)⟩
  have hdir_new : directedEdgeCurve C G wp vk =
      (planarEdgeBezier (shiftPt C vk - shiftPt C wp) (paramR C G wp vk)).mapAffine
        (similarityAffine (shiftPt C wp) 1 isoPortR) := by
    exact directedEdgeCurve_of_left C G hL_new
  obtain ⟨hy_new, hu_new, hv_new⟩ := shiftInv_left_geom C hL_new
  have hy_new' : (C.finalShift.y wp : ℝ) + 2 ≤ (C.finalShift.y vk : ℝ) := by exact_mod_cast hy_new
  have hu_new' : (uInt C.finalShift wp : ℝ) + 4 ≤ (uInt C.finalShift vk : ℝ) := by
    exact_mod_cast hu_new
  rw [uInt_cast, uInt_cast] at hu_new'
  -- Relationship between vk and wp1 (works for BOTH pk + 1 < qk and pk + 1 = qk!)
  have hvk_wp1 : uInt C.finalShift vk + 4 ≤ uInt C.finalShift wp1 ∧
      (C.finalShift.y wp1 : ℤ) + 2 ≤ C.finalShift.y vk := by
    obtain ⟨_, hright, hinn, _⟩ := C.shiftInv_final.step_edges (k + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hright hinn
    by_cases heq : C.p (k + 1) + 1 = C.q (k + 1)
    · have hwp1_eq : wp1 = (C.contour k)[C.q (k + 1)]'hpq.2 := by simp [wp1, heq]
      rw [hwp1_eq]
      exact ⟨by simp only [uInt_eq_sub, vk] at hright ⊢; omega,
        by dsimp only [vk] at hright ⊢; omega⟩
    · have h1 := hinn (C.p (k + 1) + 1) (by omega) (by omega)
      simp only [uInt_eq_sub, vk, wp1] at h1 ⊢
      exact ⟨by omega, by omega⟩
  -- On (0, 1], new left curve has y > y(wp) strictly!
  have hy_new_gt : (C.finalShift.y wp : ℝ) < (directedEdgeCurve C G wp vk).eval t 1 := by
    rw [hdir_new, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul, isoPortR_apply]
    simp only [PiLp.add_apply, shiftPt_one]
    have hk_new := paramR_mem_Ioo C G hL_new
    by_cases ht1 : t = 1
    · subst ht1
      rw [CubicBezier.eval_one]; simp only [planarEdgeBezier_p3, PiLp.sub_apply, shiftPt_one]
      linarith
    · have hw := planarEdgeBezier_mem_wedge (B := shiftPt C vk - shiftPt C wp)
        (k := paramR C G wp vk)
        (by simp only [PiLp.sub_apply, shiftPt_one]; linarith)
        (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
        hk_new ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      linarith [hw.1]
  -- Also t' > 0 because u(new(t)) > u(wp) = u(old(0))
  have ht'_pos : 0 < t' := by
    by_contra hle; push Not at hle
    have ht'0 : t' = 0 := le_antisymm hle ht'.1
    subst ht'0
    obtain ⟨hp0, _, _, _⟩ := contourCurve_uv_strictMono C G hk (by omega) (C.p (k + 1)) (by omega)
    rw [CubicBezier.eval_zero, hp0] at hu_eq
    have hu_gt : uCoord (shiftPt C wp) < uCoord ((directedEdgeCurve C G wp vk).eval t) := by
      rw [hdir_new]
      have hm := planarEdgeBezier_u_strictMonoOn (B := shiftPt C vk - shiftPt C wp)
        (k := paramR C G wp vk)
        (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
        (paramR_mem_Ioo C G hL_new) (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2⟩ ht.1
      simp only [uCoord_eq_sub, CubicBezier.eval_zero, planarEdgeBezier_p0, mkPt_zero, mkPt_one,
        sub_self,
        CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul, isoPortR_apply,
        PiLp.add_apply] at hm ⊢
      linarith
    linarith
  -- Also t' < 1 because u(new(t)) ≤ u(vk) < u(wp1) = u(old(1))
  have ht'_lt1 : t' < 1 := by
    by_contra hge; push Not at hge
    have ht'1 : t' = 1 := le_antisymm ht'.2 hge
    subst ht'1
    obtain ⟨_, hp3, _, _⟩ := contourCurve_uv_strictMono C G hk (by omega) (C.p (k + 1)) (by omega)
    rw [CubicBezier.eval_one, hp3] at hu_eq
    have hu_le : uCoord ((directedEdgeCurve C G wp vk).eval t) ≤ uCoord (shiftPt C vk) := by
      rw [hdir_new]
      have hm := planarEdgeBezier_u_strictMonoOn (B := shiftPt C vk - shiftPt C wp)
        (k := paramR C G wp vk)
        (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
        (paramR_mem_Ioo C G hL_new)
      have h1 := hm.monotoneOn ⟨ht.1.le, ht.2⟩ (right_mem_Icc.mpr zero_le_one) ht.2
      simp only [uCoord_eq_sub, CubicBezier.eval_one, planarEdgeBezier_p3,
        CubicBezier.eval_mapAffine,
        similarityAffine_apply, one_smul, isoPortR_apply, PiLp.add_apply, PiLp.sub_apply] at h1 ⊢
      linarith
    have hu_lt : uCoord (shiftPt C vk) < uCoord (shiftPt C wp1) := by
      have h1 : (uInt C.finalShift vk : ℝ) + 4 ≤ (uInt C.finalShift wp1 : ℝ) := by
        exact_mod_cast hvk_wp1.1
      rw [uInt_cast, uInt_cast] at h1
      simp only [uCoord_eq_sub, shiftPt_zero, shiftPt_one]; linarith
    linarith
  rcases contour_adj_left_or_right C k hk (by omega) (C.p (k + 1)) (by omega) with hL_old | hR_old
  · -- Subcase 1: old contour edge (wp, wp1) is ALSO a Port R edge! Apply upperLeft_B!
    have hlt_old : wp.1 < wp1.1 := isLeftEdge_lt C hL_old
    have hc_old : contourCurve C G k hk (by omega) (C.p (k + 1)) (by omega) =
        (planarEdgeBezier (shiftPt C wp1 - shiftPt C wp) (paramR C G wp wp1)).mapAffine
          (similarityAffine (shiftPt C wp) 1 isoPortR) := by
      rw [contourCurve_eq]; simp only [hlt_old, ↓reduceIte, wp, wp1]
      exact directedEdgeCurve_of_left C G hL_old
    obtain ⟨hy_old, hu_old, _⟩ := shiftInv_left_geom C hL_old
    have hy_old' : (C.finalShift.y wp : ℝ) + 2 ≤ (C.finalShift.y wp1 : ℝ) := by
      exact_mod_cast hy_old
    have hu_old' : (uInt C.finalShift wp : ℝ) + 4 ≤ (uInt C.finalShift wp1 : ℝ) := by
      exact_mod_cast hu_old
    rw [uInt_cast, uInt_cast] at hu_old'
    have hvk_u' : (uInt C.finalShift vk : ℝ) + 4 ≤ (uInt C.finalShift wp1 : ℝ) := by
      exact_mod_cast hvk_wp1.1
    rw [uInt_cast, uInt_cast] at hvk_u'
    have hvk_y' : (C.finalShift.y wp1 : ℝ) + 2 ≤ (C.finalShift.y vk : ℝ) := by
      exact_mod_cast hvk_wp1.2
    have hwp1_lt : wp1.1 < vk.1 := by
      have := C.mem_contour_le k hk (by omega) wp1 (List.getElem_mem _)
      dsimp only [vk]; omega
    have hmem_new : vk ∈ portRSet C wp := by
      exact (mem_portRSet_iff _ _ _).mpr hL_new
    have hmem_old : wp1 ∈ portRSet C wp := by
      exact (mem_portRSet_iff _ _ _).mpr hL_old
    have hk_lt : paramR C G wp vk < paramR C G wp wp1 :=
      slotParam_strictMono (portRSet C wp) (fun x ↦ G.Adj (C.equiv wp) (C.equiv x))
        (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1)
        (G.degree (C.equiv wp)) hmem_new hmem_old hwp1_lt
    have hsep := planarEdgeBezier_above_of_upperLeft_B
      (B := shiftPt C wp1 - shiftPt C wp) (C := shiftPt C vk - shiftPt C wp)
      (k₁ := paramR C G wp wp1) (k₂ := paramR C G wp vk)
      (by simp only [PiLp.sub_apply, shiftPt_one]; linarith)
      (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
      (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
      (by simp only [PiLp.sub_apply, shiftPt_one]; linarith)
      (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
      (paramR_mem_Ioo C G hL_old) (paramR_mem_Ioo C G hL_new) hk_lt.le
      ⟨ht'_pos, ht'.2⟩ ht
      (by
        rw [hc_old, hdir_new] at hu_eq
        simp only [uCoord_eq_sub, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul,
          isoPortR_apply, PiLp.add_apply] at hu_eq
        linarith)
    rw [hc_old, hdir_new]
    simp only [vCoord_eq_add, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul,
      isoPortR_apply, PiLp.add_apply]
    linarith [hsep.2]
  · -- Subcase 2: old contour edge (wp, wp1) is a Port L(wp1) edge! Separated by y = y(wp)!
    have hlt_old : wp1.1 < wp.1 := isRightEdge_lt C hR_old
    have hnotL : ¬ IsLeftEdge C wp1 wp := fun hL ↦ not_left_and_right C hL hR_old
    have hc_old : contourCurve C G k hk (by omega) (C.p (k + 1)) (by omega) =
        ((planarEdgeBezier (isoPortL (shiftPt C wp - shiftPt C wp1)) (paramL C G wp1 wp)).mapAffine
          (similarityAffine (shiftPt C wp1) 1 isoPortL)).reverse := by
      rw [contourCurve_eq]; simp only [not_lt.mpr hlt_old.le, ↓reduceIte, wp, wp1]
      rw [directedEdgeCurve_of_right C G hR_old]
    obtain ⟨hy_old, hu_old, hv_old⟩ := shiftInv_right_geom C hR_old
    set B := isoPortL (shiftPt C wp - shiftPt C wp1)
    have hB0 : B 0 = (C.finalShift.x wp1 : ℝ) - (C.finalShift.x wp : ℝ) := by
      simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
    have hB1 : B 1 = (C.finalShift.y wp : ℝ) - (C.finalShift.y wp1 : ℝ) := by
      simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt_one]
    have hy' : (C.finalShift.y wp1 : ℝ) + 2 ≤ (C.finalShift.y wp : ℝ) := by exact_mod_cast hy_old
    have hv' : (vInt C.finalShift wp : ℝ) + 4 ≤ (vInt C.finalShift wp1 : ℝ) := by
      exact_mod_cast hv_old
    rw [vInt_cast, vInt_cast] at hv'
    have hy_old_lt : (contourCurve C G k hk (by omega) (C.p (k + 1)) (by omega)).eval t' 1 <
        (C.finalShift.y wp : ℝ) := by
      rw [hc_old, CubicBezier.eval_reverse, CubicBezier.eval_mapAffine, similarityAffine_apply,
        one_smul]
      simp only [PiLp.add_apply, shiftPt_one, isoPortL_one]
      have h1 := planarEdgeBezier_y_lt_B1 (B := B) (k := paramL C G wp1 wp) (t := 1 - t')
        (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith)
        ⟨(paramL_mem_Ioo C G hR_old).1.le, (paramL_mem_Ioo C G hR_old).2.le⟩
        ⟨by linarith [ht'_lt1], by linarith [ht'_pos]⟩
      rw [hB1] at h1; linarith
    -- Equal u and strictly larger y gives strictly larger v = u + 2 y!
    simp only [uCoord_eq_sub, vCoord_eq_add] at hu_eq ⊢
    linarith

/-- Key local separation along `Port L`: comparing new right edge `(w_q, v)` against old contour
edge `e_1 = (w_{q-1}, w_q)` at equal `v`-coordinate, yielding strictly smaller `u`-coordinate! -/
lemma rightEdge_left_of_oldContourEdge (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 < C.n) :
    let qk := C.q (k + 1)
    let hpq := C.pq_bounds k hk hkn
    let wq := (C.contour k)[qk]'hpq.2
    let vk : Fin C.n := ⟨k + 1, hkn⟩
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      vCoord ((contourCurve C G k hk (by omega) (qk - 1) (by omega)).eval t') =
        vCoord ((directedEdgeCurve C G wq vk).eval t) →
      uCoord ((directedEdgeCurve C G wq vk).eval t) <
        uCoord ((contourCurve C G k hk (by omega) (qk - 1) (by omega)).eval t') := by
  classical
  dsimp only
  intro t ht t' ht' hv_eq
  have hpq := C.pq_bounds k hk hkn
  set wq := (C.contour k)[C.q (k + 1)]'hpq.2
  set wq1 := (C.contour k)[C.q (k + 1) - 1]'(by omega)
  set vk : Fin C.n := ⟨k + 1, hkn⟩
  have hR_new : IsRightEdge C wq vk := Or.inr ⟨show 3 ≤ k + 1 by omega, by
    simp only [vk, Nat.add_sub_cancel]; exact List.getElem?_eq_getElem hpq.2⟩
  have hnotL_new : ¬ IsLeftEdge C wq vk := fun hL ↦ not_left_and_right C hL hR_new
  have hdir_new : directedEdgeCurve C G wq vk =
      (planarEdgeBezier (isoPortL (shiftPt C vk - shiftPt C wq)) (paramL C G wq vk)).mapAffine
        (similarityAffine (shiftPt C wq) 1 isoPortL) := by
    exact directedEdgeCurve_of_right C G hR_new
  obtain ⟨hy_new, hu_new, hv_new⟩ := shiftInv_right_geom C hR_new
  have hvk_wq1 : vInt C.finalShift wq1 + 4 ≤ vInt C.finalShift vk ∧
      (C.finalShift.y wq1 : ℤ) + 2 ≤ C.finalShift.y vk := by
    obtain ⟨hleft, _, hinn, _⟩ := C.shiftInv_final.step_edges (k + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hleft hinn
    by_cases heq : C.q (k + 1) - 1 = C.p (k + 1)
    · have hwq1_eq : wq1 = (C.contour k)[C.p (k + 1)]'(by omega) := by simp [wq1, heq]
      rw [hwq1_eq]
      exact ⟨by simp only [vInt_eq_add, vk] at hleft ⊢; omega,
        by dsimp only [vk] at hleft ⊢; omega⟩
    · have h1 := hinn (C.q (k + 1) - 1) (by omega) (by omega)
      simp only [vInt_eq_add, vk, wq1] at h1 ⊢
      exact ⟨by omega, by omega⟩
  have hqsub : C.q (k + 1) - 1 + 1 = C.q (k + 1) := by omega
  set Bn := isoPortL (shiftPt C vk - shiftPt C wq)
  have hBn0 : Bn 0 = (C.finalShift.x wq : ℝ) - (C.finalShift.x vk : ℝ) := by
    simp only [Bn, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
  have hBn1 : Bn 1 = (C.finalShift.y vk : ℝ) - (C.finalShift.y wq : ℝ) := by
    simp only [Bn, isoPortL_one, PiLp.sub_apply, shiftPt_one]
  have hy_new' : (C.finalShift.y wq : ℝ) + 2 ≤ (C.finalShift.y vk : ℝ) := by exact_mod_cast hy_new
  have hu_new' : (uInt C.finalShift vk : ℝ) + 8 ≤ (uInt C.finalShift wq : ℝ) := by
    exact_mod_cast hu_new
  have hv_new' : (vInt C.finalShift vk : ℝ) + 4 ≤ (vInt C.finalShift wq : ℝ) := by
    exact_mod_cast hv_new
  rw [uInt_cast, uInt_cast] at hu_new'; rw [vInt_cast, vInt_cast] at hv_new'
  have hy_new_gt : (C.finalShift.y wq : ℝ) < (directedEdgeCurve C G wq vk).eval t 1 := by
    rw [hdir_new, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul]
    simp only [PiLp.add_apply, shiftPt_one, isoPortL_one]
    by_cases ht1 : t = 1
    · subst ht1
      rw [CubicBezier.eval_one]; simp only [planarEdgeBezier_p3, hBn1]; linarith
    · have hw := planarEdgeBezier_mem_wedge (B := Bn) (k := paramL C G wq vk)
        (by rw [hBn1]; linarith) (by rw [hBn0, hBn1]; linarith)
        (paramL_mem_Ioo C G hR_new) ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      linarith [hw.1]
  have ht'_lt1 : t' < 1 := by
    by_contra hge; push Not at hge
    have ht'1 : t' = 1 := le_antisymm ht'.2 hge
    subst ht'1
    obtain ⟨_, hp3, _, _⟩ := contourCurve_uv_strictMono C G hk (by omega) (C.q (k + 1) - 1)
      (by omega)
    rw [CubicBezier.eval_one, hp3] at hv_eq
    have hget_wq : (C.contour k)[C.q (k + 1) - 1 + 1]'(by omega) = wq := by simp [wq, hqsub]
    rw [hget_wq] at hv_eq
    have hv_lt : vCoord ((directedEdgeCurve C G wq vk).eval t) < vCoord (shiftPt C wq) := by
      rw [hdir_new]
      have hm := planarEdgeBezier_u_strictMonoOn (B := Bn) (k := paramL C G wq vk)
        (by rw [hBn0, hBn1]; linarith) (paramL_mem_Ioo C G hR_new)
        (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2⟩ ht.1
      simp only [vCoord_eq_add, CubicBezier.eval_zero, planarEdgeBezier_p0, mkPt_zero, mkPt_one,
        sub_self,
        CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul, PiLp.add_apply,
        isoPortL_zero, isoPortL_one] at hm ⊢
      linarith
    linarith
  have ht'_pos : 0 < t' := by
    by_contra hle; push Not at hle
    have ht'0 : t' = 0 := le_antisymm hle ht'.1
    subst ht'0
    obtain ⟨hp0, _, _, _⟩ := contourCurve_uv_strictMono C G hk (by omega) (C.q (k + 1) - 1)
      (by omega)
    rw [CubicBezier.eval_zero, hp0] at hv_eq
    have hv_ge : vCoord (shiftPt C vk) ≤ vCoord ((directedEdgeCurve C G wq vk).eval t) := by
      rw [hdir_new]
      have hm := planarEdgeBezier_u_strictMonoOn (B := Bn) (k := paramL C G wq vk)
        (by rw [hBn0, hBn1]; linarith) (paramL_mem_Ioo C G hR_new)
      have h1 := hm.monotoneOn ⟨ht.1.le, ht.2⟩ (right_mem_Icc.mpr zero_le_one) ht.2
      simp only [vCoord_eq_add, CubicBezier.eval_one, planarEdgeBezier_p3,
        CubicBezier.eval_mapAffine,
        similarityAffine_apply, one_smul, PiLp.add_apply, isoPortL_zero, isoPortL_one,
        hBn0, hBn1, shiftPt_zero, shiftPt_one] at h1 ⊢
      linarith
    have hv_lt : vCoord (shiftPt C wq1) < vCoord (shiftPt C vk) := by
      have h1 : (vInt C.finalShift wq1 : ℝ) + 4 ≤ (vInt C.finalShift vk : ℝ) := by
        exact_mod_cast hvk_wq1.1
      rw [vInt_cast, vInt_cast] at h1
      simp only [vCoord_eq_add, shiftPt_zero, shiftPt_one]; linarith
    linarith
  have hkind := contour_adj_left_or_right C k hk (by omega) (C.q (k + 1) - 1) (by omega)
  have hget_wq : (C.contour k)[C.q (k + 1) - 1 + 1]'(by omega) = wq := by simp [wq, hqsub]
  simp only [hget_wq] at hkind
  rcases hkind with hL_old | hR_old
  · -- Subcase 1: old edge (wq1, wq) is a Port R(wq1) edge! Separated by y = y(wq)!
    have hlt_old : wq1.1 < wq.1 := isLeftEdge_lt C hL_old
    have hc_old : contourCurve C G k hk (by omega) (C.q (k + 1) - 1) (by omega) =
        (planarEdgeBezier (shiftPt C wq - shiftPt C wq1) (paramR C G wq1 wq)).mapAffine
          (similarityAffine (shiftPt C wq1) 1 isoPortR) := by
      rw [contourCurve_eq]; simp only [hget_wq, hlt_old, ↓reduceIte, wq1]
      exact directedEdgeCurve_of_left C G hL_old
    obtain ⟨hy_old, hu_old, _⟩ := shiftInv_left_geom C hL_old
    have hy_old' : (C.finalShift.y wq1 : ℝ) + 2 ≤ (C.finalShift.y wq : ℝ) := by
      exact_mod_cast hy_old
    have hu_old' : (uInt C.finalShift wq1 : ℝ) + 4 ≤ (uInt C.finalShift wq : ℝ) := by
      exact_mod_cast hu_old
    rw [uInt_cast, uInt_cast] at hu_old'
    have hy_old_lt : (contourCurve C G k hk (by omega) (C.q (k + 1) - 1) (by omega)).eval t' 1 <
        (C.finalShift.y wq : ℝ) := by
      rw [hc_old, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul, isoPortR_apply]
      simp only [PiLp.add_apply, shiftPt_one]
      have h1 := planarEdgeBezier_y_lt_B1 (B := shiftPt C wq - shiftPt C wq1)
        (k := paramR C G wq1 wq)
        (by simp only [PiLp.sub_apply, shiftPt_one]; linarith)
        (by simp only [PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
        ⟨(paramR_mem_Ioo C G hL_old).1.le, (paramR_mem_Ioo C G hL_old).2.le⟩ ⟨ht'_pos, ht'_lt1⟩
      simp only [PiLp.sub_apply, shiftPt_one] at h1; linarith
    simp only [uCoord_eq_sub, vCoord_eq_add] at hv_eq ⊢
    linarith
  · -- Subcase 2: old edge (wq1, wq) is ALSO a Port L(wq) edge! Apply upperLeft_B!
    have hlt_old : wq.1 < wq1.1 := isRightEdge_lt C hR_old
    have hnotL_old : ¬ IsLeftEdge C wq wq1 := fun hL ↦ not_left_and_right C hL hR_old
    have hc_old : contourCurve C G k hk (by omega) (C.q (k + 1) - 1) (by omega) =
        ((planarEdgeBezier (isoPortL (shiftPt C wq1 - shiftPt C wq))
          (paramL C G wq wq1)).mapAffine (similarityAffine (shiftPt C wq) 1 isoPortL)).reverse := by
      rw [contourCurve_eq]; simp only [hget_wq, not_lt.mpr hlt_old.le, ↓reduceIte, wq1]
      rw [directedEdgeCurve_of_right C G hR_old]
    obtain ⟨hy_old, hu_old, hv_old⟩ := shiftInv_right_geom C hR_old
    set Bo := isoPortL (shiftPt C wq1 - shiftPt C wq)
    have hBo0 : Bo 0 = (C.finalShift.x wq : ℝ) - (C.finalShift.x wq1 : ℝ) := by
      simp only [Bo, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
    have hBo1 : Bo 1 = (C.finalShift.y wq1 : ℝ) - (C.finalShift.y wq : ℝ) := by
      simp only [Bo, isoPortL_one, PiLp.sub_apply, shiftPt_one]
    have hy_old' : (C.finalShift.y wq : ℝ) + 2 ≤ (C.finalShift.y wq1 : ℝ) := by
      exact_mod_cast hy_old
    have hv_old' : (vInt C.finalShift wq1 : ℝ) + 4 ≤ (vInt C.finalShift wq : ℝ) := by
      exact_mod_cast hv_old
    rw [vInt_cast, vInt_cast] at hv_old'
    have hvk_v' : (vInt C.finalShift wq1 : ℝ) + 4 ≤ (vInt C.finalShift vk : ℝ) := by
      exact_mod_cast hvk_wq1.1
    rw [vInt_cast, vInt_cast] at hvk_v'
    have hvk_y' : (C.finalShift.y wq1 : ℝ) + 2 ≤ (C.finalShift.y vk : ℝ) := by
      exact_mod_cast hvk_wq1.2
    have hwq1_lt : wq1.1 < vk.1 := by
      have := C.mem_contour_le k hk (by omega) wq1 (List.getElem_mem _)
      dsimp only [vk]; omega
    have hmem_new : vk ∈ portLSet C wq := by
      exact (mem_portLSet_iff _ _ _).mpr hR_new
    have hmem_old : wq1 ∈ portLSet C wq := by
      exact (mem_portLSet_iff _ _ _).mpr hR_old
    have hk_lt : paramL C G wq vk < paramL C G wq wq1 :=
      slotParam_strictMono (portLSet C wq) (fun x ↦ G.Adj (C.equiv wq) (C.equiv x))
        (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1)
        (G.degree (C.equiv wq)) hmem_new hmem_old hwq1_lt
    have hsep := planarEdgeBezier_above_of_upperLeft_B (B := Bo) (C := Bn)
      (k₁ := paramL C G wq wq1) (k₂ := paramL C G wq vk) (t₁ := 1 - t') (t₂ := t)
      (by rw [hBo1]; linarith) (by rw [hBo0, hBo1]; linarith) (by rw [hBn0, hBn1]; linarith)
      (by rw [hBo1, hBn1]; linarith) (by rw [hBo0, hBo1, hBn0, hBn1]; linarith)
      (paramL_mem_Ioo C G hR_old) (paramL_mem_Ioo C G hR_new) hk_lt.le
      ⟨by linarith [ht'_lt1], by linarith [ht'_pos]⟩ ht
      (by
        rw [hc_old, hdir_new] at hv_eq
        simp only [vCoord_eq_add, CubicBezier.eval_reverse, CubicBezier.eval_mapAffine,
          similarityAffine_apply, one_smul, PiLp.add_apply, isoPortL_zero, isoPortL_one] at hv_eq
        linarith)
    rw [hc_old, hdir_new]
    simp only [uCoord_eq_sub, CubicBezier.eval_reverse, CubicBezier.eval_mapAffine,
      similarityAffine_apply, one_smul, PiLp.add_apply, isoPortL_zero, isoPortL_one]
    linarith [hsep.2]

/-- Two distinct inner edges `(a₁, vk)` and `(a₂, vk)` incident to `vk` are disjoint on `(0, 1)`. -/
lemma innerEdges_disjoint (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a₁ a₂ b : Fin C.n}
    (hI₁ : IsInnerEdge C a₁ b) (hI₂ : IsInnerEdge C a₂ b) (hne : a₁ ≠ a₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (0 : ℝ) 1) :
    (directedEdgeCurve C G a₁ b).eval t₁ ≠ (directedEdgeCurve C G a₂ b).eval t₂ := by
  classical
  have hnotL₁ : ¬ IsLeftEdge C a₁ b := fun hL ↦ not_left_and_inner C hL hI₁
  have hnotR₁ : ¬ IsRightEdge C a₁ b := fun hR ↦ not_right_and_inner C hR hI₁
  have hnotL₂ : ¬ IsLeftEdge C a₂ b := fun hL ↦ not_left_and_inner C hL hI₂
  have hnotR₂ : ¬ IsRightEdge C a₂ b := fun hR ↦ not_right_and_inner C hR hI₂
  -- Helper: order a₁, a₂ by contour index r₁ < r₂ (giving Δu ≥ 4 and Δv ≥ 4 between them!)
  have hrel : ∀ x₁ x₂ : Fin C.n, IsInnerEdge C x₁ b → IsInnerEdge C x₂ b → x₁ ≠ x₂ →
      (uInt C.finalShift x₁ + 4 ≤ uInt C.finalShift x₂ ∧
        vInt C.finalShift x₁ + 4 ≤ vInt C.finalShift x₂) ∨
      (uInt C.finalShift x₂ + 4 ≤ uInt C.finalShift x₁ ∧
        vInt C.finalShift x₂ + 4 ≤ vInt C.finalShift x₁) := by
    intro x₁ x₂ ⟨hb, r₁, hr1a, hr1b, hget1⟩ ⟨_, r₂, hr2a, hr2b, hget2⟩ hne'
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hr1_lt : r₁ < (C.contour (b.1 - 1)).length := by
      have := hpq.2; simp only [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] at this; omega
    have hr2_lt : r₂ < (C.contour (b.1 - 1)).length := by
      have := hpq.2; simp only [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] at this; omega
    rw [List.getElem?_eq_getElem hr1_lt, Option.some.injEq] at hget1
    rw [List.getElem?_eq_getElem hr2_lt, Option.some.injEq] at hget2
    have hne_r : r₁ ≠ r₂ := fun h ↦ hne' (by subst h; exact hget1.symm.trans hget2)
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · left
      obtain ⟨hu, hv⟩ := contour_mono_uv_final C (k := b.1 - 1) (by omega) (by omega)
        (Nat.le_of_lt hlt) hr2_lt
      rw [hget1, hget2] at hu hv
      have hge1 : (1 : ℤ) ≤ ((r₂ - r₁ : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ r₂ - r₁ by omega)
      exact ⟨by linarith, by linarith⟩
    · right
      obtain ⟨hu, hv⟩ := contour_mono_uv_final C (k := b.1 - 1) (by omega) (by omega)
        (Nat.le_of_lt hgt) hr1_lt
      rw [hget1, hget2] at hu hv
      have hge1 : (1 : ℤ) ≤ ((r₁ - r₂ : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ r₁ - r₂ by omega)
      exact ⟨by linarith, by linarith⟩
  -- Compare x(a₁), x(a₂) against x(b)
  have hwedge_MR : ∀ x (hI : IsInnerEdge C x b) (hx : C.finalShift.x b ≤ C.finalShift.x x)
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1),
      (C.finalShift.x b : ℝ) < (directedEdgeCurve C G x b).eval t 0 := by
    intro x hI hx t ht
    have hnotL : ¬ IsLeftEdge C x b := fun hL ↦ not_left_and_inner C hL hI
    have hnotR : ¬ IsRightEdge C x b := fun hR ↦ not_right_and_inner C hR hI
    obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    set B := isoPortMR.symm (shiftPt C x - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y x : ℝ) := by
      simp only [B, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x x : ℝ) - (C.finalShift.x b : ℝ) := by
      simp only [B, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
    have hu' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift x : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift x : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hx' : (C.finalShift.x b : ℝ) ≤ (C.finalShift.x x : ℝ) := by exact_mod_cast hx
    have hw := planarEdgeBezier_mem_wedge (B := B) (k := paramMR C G b x) (t := 1 - t)
      (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith) (paramMR_mem_Ioo C G hI hx)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [directedEdgeCurve_of_inner_right C G hI hx]
    simp only [CubicBezier.eval_reverse,
      CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul, PiLp.add_apply, shiftPt_zero,
      isoPortMR_zero]
    linarith [hw.1]
  have hwedge_ML : ∀ x (hI : IsInnerEdge C x b) (hx : C.finalShift.x x < C.finalShift.x b)
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1),
      (directedEdgeCurve C G x b).eval t 0 < (C.finalShift.x b : ℝ) := by
    intro x hI hx t ht
    have hnotL : ¬ IsLeftEdge C x b := fun hL ↦ not_left_and_inner C hL hI
    have hnotR : ¬ IsRightEdge C x b := fun hR ↦ not_right_and_inner C hR hI
    obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    set B := isoPortML (shiftPt C x - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y x : ℝ) := by
      simp only [B, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x b : ℝ) - (C.finalShift.x x : ℝ) := by
      simp only [B, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
    have hu' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift x : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift x : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hx' : (C.finalShift.x x : ℝ) < (C.finalShift.x b : ℝ) := by exact_mod_cast hx
    have hw := planarEdgeBezier_mem_wedge (B := B) (k := paramML C G b x) (t := 1 - t)
      (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith) (paramML_mem_Ioo C G hI hx)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [directedEdgeCurve_of_inner_left C G hI hx]
    simp only [CubicBezier.eval_reverse, CubicBezier.eval_mapAffine, similarityAffine_apply,
      one_smul,
      PiLp.add_apply, shiftPt_zero, isoPortML_zero]
    linarith [hw.1]
  by_cases hx1 : C.finalShift.x b ≤ C.finalShift.x a₁ <;>
    by_cases hx2 : C.finalShift.x b ≤ C.finalShift.x a₂
  · -- Both in Port M-R! Separated by planarEdgeBezier_above_and_disjoint_uv!
    have hboth : ∀ x₁ x₂ (hIx₁ : IsInnerEdge C x₁ b) (hIx₂ : IsInnerEdge C x₂ b)
        (hxb₁ : C.finalShift.x b ≤ C.finalShift.x x₁) (hxb₂ : C.finalShift.x b ≤ C.finalShift.x x₂)
        (huv : uInt C.finalShift x₁ + 4 ≤ uInt C.finalShift x₂ ∧
          vInt C.finalShift x₁ + 4 ≤ vInt C.finalShift x₂)
        {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1),
        (directedEdgeCurve C G x₁ b).eval s₁ ≠ (directedEdgeCurve C G x₂ b).eval s₂ := by
      intro x₁ x₂ hIx₁ hIx₂ hxb₁ hxb₂ ⟨hdu, hdv⟩ s₁ s₂ hs₁ hs₂ heq
      have hnL1 : ¬ IsLeftEdge C x₁ b := fun h ↦ not_left_and_inner C h hIx₁
      have hnR1 : ¬ IsRightEdge C x₁ b := fun h ↦ not_right_and_inner C h hIx₁
      have hnL2 : ¬ IsLeftEdge C x₂ b := fun h ↦ not_left_and_inner C h hIx₂
      have hnR2 : ¬ IsRightEdge C x₂ b := fun h ↦ not_right_and_inner C h hIx₂
      rw [directedEdgeCurve_of_inner_right C G hIx₁ hxb₁,
        directedEdgeCurve_of_inner_right C G hIx₂ hxb₂] at heq
      simp only [CubicBezier.eval_reverse, CubicBezier.eval_mapAffine, similarityAffine_apply,
          one_smul] at heq
      have hloc := isoPortMR.injective (add_left_cancel heq)
      obtain ⟨hu1, hv1⟩ := shiftInv_inner_geom C hIx₁
      obtain ⟨hu2, hv2⟩ := shiftInv_inner_geom C hIx₂
      set B₁ := isoPortMR.symm (shiftPt C x₁ - shiftPt C b)
      set B₂ := isoPortMR.symm (shiftPt C x₂ - shiftPt C b)
      have hB10 : B₁ 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y x₁ : ℝ) := by
        simp only [B₁, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB11 : B₁ 1 = (C.finalShift.x x₁ : ℝ) - (C.finalShift.x b : ℝ) := by
        simp only [B₁, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
      have hB20 : B₂ 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y x₂ : ℝ) := by
        simp only [B₂, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB21 : B₂ 1 = (C.finalShift.x x₂ : ℝ) - (C.finalShift.x b : ℝ) := by
        simp only [B₂, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
      have hdu' : (uInt C.finalShift x₁ : ℝ) + 4 ≤ (uInt C.finalShift x₂ : ℝ) := by
        exact_mod_cast hdu
      have hdv' : (vInt C.finalShift x₁ : ℝ) + 4 ≤ (vInt C.finalShift x₂ : ℝ) := by
        exact_mod_cast hdv
      have hu1' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift x₁ : ℝ) := by
        exact_mod_cast hu1
      have hv1' : (vInt C.finalShift x₁ : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by
        exact_mod_cast hv1
      have hu2' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift x₂ : ℝ) := by
        exact_mod_cast hu2
      have hv2' : (vInt C.finalShift x₂ : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by
        exact_mod_cast hv2
      have hxb1' : (C.finalShift.x b : ℝ) ≤ (C.finalShift.x x₁ : ℝ) := by exact_mod_cast hxb₁
      have hxb2' : (C.finalShift.x b : ℝ) ≤ (C.finalShift.x x₂ : ℝ) := by exact_mod_cast hxb₂
      rw [uInt_cast, uInt_cast] at hdu' hu1' hu2'
      rw [vInt_cast, vInt_cast] at hdv' hv1' hv2'
      have hmem2 : x₂ ∈ portMRSet C b := by
        exact (mem_portMRSet_iff _ _ _).mpr ⟨hIx₂, hxb₂⟩
      have hmem1 : x₁ ∈ portMRSet C b := by
        exact (mem_portMRSet_iff _ _ _).mpr ⟨hIx₁, hxb₁⟩
      have hk_lt : paramMR C G b x₂ < paramMR C G b x₁ :=
        slotParam_strictMono (portMRSet C b) (fun x ↦ G.Adj (C.equiv b) (C.equiv x))
          (fun x y ↦ uInt C.finalShift y < uInt C.finalShift x) (fun _ ↦ lt_irrefl _)
          (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) (G.degree (C.equiv b)) hmem2 hmem1 (by omega)
      have habove := planarEdgeBezier_above_and_disjoint_uv (B := B₁) (C := B₂)
        (k₁ := paramMR C G b x₁) (k₂ := paramMR C G b x₂) (t₁ := 1 - s₁) (t₂ := 1 - s₂)
        (by rw [hB11]; linarith) (by rw [hB10, hB11]; linarith) (by rw [hB10, hB11]; linarith)
        (by rw [hB21]; linarith) (by rw [hB20, hB21]; linarith) (by rw [hB20, hB21]; linarith)
        (paramMR_mem_Ioo C G hIx₁ hxb₁) (paramMR_mem_Ioo C G hIx₂ hxb₂) hk_lt
        (by
          intro hEq
          have h1 := congrArg (fun p ↦ p 1) hEq; rw [hB11, hB21] at h1; linarith)
        (by rw [hB10, hB11, hB20, hB21]; linarith) (by rw [hB10, hB11, hB20, hB21]; linarith)
        ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩ ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
        (by rw [hloc])
      rw [hloc] at habove; exact lt_irrefl _ habove
    rcases hrel a₁ a₂ hI₁ hI₂ hne with h12 | h21
    · exact hboth a₁ a₂ hI₁ hI₂ hx1 hx2 h12 ht₁ ht₂
    · exact (hboth a₂ a₁ hI₂ hI₁ hx2 hx1 h21 ht₂ ht₁).symm
  · -- a₁ in Port M-R (x > x(b)), a₂ in Port M-L (x < x(b))!
    intro heq
    have h1 := hwedge_MR a₁ hI₁ hx1 ht₁
    have h2 := hwedge_ML a₂ hI₂ (not_le.mp hx2) ht₂
    have := congrArg (fun p ↦ p 0) heq; linarith
  · -- a₁ in Port M-L (x < x(b)), a₂ in Port M-R (x > x(b))!
    intro heq
    have h1 := hwedge_ML a₁ hI₁ (not_le.mp hx1) ht₁
    have h2 := hwedge_MR a₂ hI₂ hx2 ht₂
    have := congrArg (fun p ↦ p 0) heq; linarith
  · -- Both in Port M-L! Separated by planarEdgeBezier_above_and_disjoint_uv!
    have hboth : ∀ x₁ x₂ (hIx₁ : IsInnerEdge C x₁ b) (hIx₂ : IsInnerEdge C x₂ b)
        (hxb₁ : C.finalShift.x x₁ < C.finalShift.x b) (hxb₂ : C.finalShift.x x₂ < C.finalShift.x b)
        (huv : uInt C.finalShift x₁ + 4 ≤ uInt C.finalShift x₂ ∧
          vInt C.finalShift x₁ + 4 ≤ vInt C.finalShift x₂)
        {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1),
        (directedEdgeCurve C G x₁ b).eval s₁ ≠ (directedEdgeCurve C G x₂ b).eval s₂ := by
      intro x₁ x₂ hIx₁ hIx₂ hxb₁ hxb₂ ⟨hdu, hdv⟩ s₁ s₂ hs₁ hs₂ heq
      have hnL1 : ¬ IsLeftEdge C x₁ b := fun h ↦ not_left_and_inner C h hIx₁
      have hnR1 : ¬ IsRightEdge C x₁ b := fun h ↦ not_right_and_inner C h hIx₁
      have hnL2 : ¬ IsLeftEdge C x₂ b := fun h ↦ not_left_and_inner C h hIx₂
      have hnR2 : ¬ IsRightEdge C x₂ b := fun h ↦ not_right_and_inner C h hIx₂
      rw [directedEdgeCurve_of_inner_left C G hIx₁ hxb₁,
        directedEdgeCurve_of_inner_left C G hIx₂ hxb₂] at heq
      simp only [CubicBezier.eval_reverse, CubicBezier.eval_mapAffine,
        similarityAffine_apply, one_smul] at heq
      have hloc := isoPortML.injective (add_left_cancel heq)
      obtain ⟨hu1, hv1⟩ := shiftInv_inner_geom C hIx₁
      obtain ⟨hu2, hv2⟩ := shiftInv_inner_geom C hIx₂
      set B₁ := isoPortML (shiftPt C x₁ - shiftPt C b)
      set B₂ := isoPortML (shiftPt C x₂ - shiftPt C b)
      have hB10 : B₁ 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y x₁ : ℝ) := by
        simp only [B₁, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB11 : B₁ 1 = (C.finalShift.x b : ℝ) - (C.finalShift.x x₁ : ℝ) := by
        simp only [B₁, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
      have hB20 : B₂ 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y x₂ : ℝ) := by
        simp only [B₂, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB21 : B₂ 1 = (C.finalShift.x b : ℝ) - (C.finalShift.x x₂ : ℝ) := by
        simp only [B₂, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
      have hdu' : (uInt C.finalShift x₁ : ℝ) + 4 ≤ (uInt C.finalShift x₂ : ℝ) := by
        exact_mod_cast hdu
      have hdv' : (vInt C.finalShift x₁ : ℝ) + 4 ≤ (vInt C.finalShift x₂ : ℝ) := by
        exact_mod_cast hdv
      have hu1' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift x₁ : ℝ) := by
        exact_mod_cast hu1
      have hv1' : (vInt C.finalShift x₁ : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by
        exact_mod_cast hv1
      have hu2' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift x₂ : ℝ) := by
        exact_mod_cast hu2
      have hv2' : (vInt C.finalShift x₂ : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by
        exact_mod_cast hv2
      have hxb1' : (C.finalShift.x x₁ : ℝ) < (C.finalShift.x b : ℝ) := by exact_mod_cast hxb₁
      have hxb2' : (C.finalShift.x x₂ : ℝ) < (C.finalShift.x b : ℝ) := by exact_mod_cast hxb₂
      rw [uInt_cast, uInt_cast] at hdu' hu1' hu2'
      rw [vInt_cast, vInt_cast] at hdv' hv1' hv2'
      have hmem1 : x₁ ∈ portMLSet C b := by
        exact (mem_portMLSet_iff _ _ _).mpr ⟨hIx₁, hxb₁⟩
      have hmem2 : x₂ ∈ portMLSet C b := by
        exact (mem_portMLSet_iff _ _ _).mpr ⟨hIx₂, hxb₂⟩
      -- Here x₁ is ABOVE x₂ in local coords: B₁ 1 > B₂ 1 and paramML(x₁) < paramML(x₂)!
      have hk_lt : paramML C G b x₁ < paramML C G b x₂ :=
        slotParam_strictMono (portMLSet C b) (fun x ↦ G.Adj (C.equiv b) (C.equiv x))
          (fun x y ↦ uInt C.finalShift x < uInt C.finalShift y) (fun _ ↦ lt_irrefl _)
          (fun _ _ _ h1 h2 ↦ lt_trans h1 h2) (G.degree (C.equiv b)) hmem1 hmem2 (by omega)
      have habove := planarEdgeBezier_above_and_disjoint_uv (B := B₂) (C := B₁)
        (k₁ := paramML C G b x₂) (k₂ := paramML C G b x₁) (t₁ := 1 - s₂) (t₂ := 1 - s₁)
        (by rw [hB21]; linarith) (by rw [hB20, hB21]; linarith) (by rw [hB20, hB21]; linarith)
        (by rw [hB11]; linarith) (by rw [hB10, hB11]; linarith) (by rw [hB10, hB11]; linarith)
        (paramML_mem_Ioo C G hIx₂ hxb₂) (paramML_mem_Ioo C G hIx₁ hxb₁) hk_lt
        (by
          intro hEq
          have h1 := congrArg (fun p ↦ p 1) hEq; rw [hB11, hB21] at h1; linarith)
        (by rw [hB10, hB11, hB20, hB21]; linarith) (by rw [hB10, hB11, hB20, hB21]; linarith)
        ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩ ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
        (by rw [hloc])
      rw [hloc] at habove; exact lt_irrefl _ habove
    rcases hrel a₁ a₂ hI₁ hI₂ hne with h12 | h21
    · exact hboth a₁ a₂ hI₁ hI₂ (not_le.mp hx1) (not_le.mp hx2) h12 ht₁ ht₂
    · exact (hboth a₂ a₁ hI₂ hI₁ (not_le.mp hx2) (not_le.mp hx1) h21 ht₂ ht₁).symm

/-- Open `(u, v)`-box containment for any `planarEdgeBezier B k` with `0 ≤ B 1`, `1 ≤ B 0 - B 1`,
`2 ≤ B 0 + B 1`, and `k ∈ (0, 1)`. -/
private lemma planarEdgeBezier_uv_Ioo {B : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hb2 : 0 ≤ B 1) (hbu : 1 ≤ B 0 - B 1) (hbv : 2 ≤ B 0 + B 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1 ∧
      (planarEdgeBezier B k).eval t 0 - (planarEdgeBezier B k).eval t 1 < B 0 - B 1 ∧
      0 < (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1 ∧
      (planarEdgeBezier B k).eval t 0 + (planarEdgeBezier B k).eval t 1 < B 0 + B 1 := by
  have hu := planarEdgeBezier_u_strictMonoOn hbu hk
  have hv := planarEdgeBezier_v_strictMonoOn hb2 hbu hbv hk
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have h0 := hu (left_mem_Icc.mpr zero_le_one) htI ht.1
  have h1 := hu htI (right_mem_Icc.mpr zero_le_one) ht.2
  have h2 := hv (left_mem_Icc.mpr zero_le_one) htI ht.1
  have h3 := hv htI (right_mem_Icc.mpr zero_le_one) ht.2
  simp only [CubicBezier.eval_zero, CubicBezier.eval_one, planarEdgeBezier_p0,
    planarEdgeBezier_p3, mkPt_zero, mkPt_one,
    sub_self, add_zero] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- `(u, v)`-box bounds for any inner edge `(a, b)` on `(0, 1)`. -/
lemma innerEdge_uv_box (C : CanonicalOrdering T) (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : Fin C.n} (hI : IsInnerEdge C a b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    uCoord (shiftPt C b) < uCoord ((directedEdgeCurve C G a b).eval t) ∧
      uCoord ((directedEdgeCurve C G a b).eval t) < uCoord (shiftPt C a) ∧
      vCoord (shiftPt C a) < vCoord ((directedEdgeCurve C G a b).eval t) ∧
      vCoord ((directedEdgeCurve C G a b).eval t) < vCoord (shiftPt C b) := by
  classical
  have hnL : ¬ IsLeftEdge C a b := fun h ↦ not_left_and_inner C h hI
  have hnR : ¬ IsRightEdge C a b := fun h ↦ not_right_and_inner C h hI
  obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
  have hu' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
  have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
  rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
  by_cases hx : C.finalShift.x b ≤ C.finalShift.x a
  · set B := isoPortMR.symm (shiftPt C a - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x a : ℝ) - (C.finalShift.x b : ℝ) := by
      simp only [B, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
    have hx' : (C.finalShift.x b : ℝ) ≤ (C.finalShift.x a : ℝ) := by exact_mod_cast hx
    have hbx := planarEdgeBezier_uv_Ioo (B := B) (k := paramMR C G b a) (t := 1 - t)
      (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith) (by rw [hB0, hB1]; linarith)
      (paramMR_mem_Ioo C G hI hx) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [directedEdgeCurve_of_inner_right C G hI hx]
    simp only [uCoord_eq_sub, vCoord_eq_add,
      CubicBezier.eval_reverse, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul,
      PiLp.add_apply, isoPortMR_zero, isoPortMR_one, shiftPt_zero, shiftPt_one]
    rw [hB0, hB1] at hbx
    exact ⟨by linarith [hbx.2.2.1], by linarith [hbx.2.2.2],
      by linarith [hbx.2.1], by linarith [hbx.1]⟩
  · set B := isoPortML (shiftPt C a - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x b : ℝ) - (C.finalShift.x a : ℝ) := by
      simp only [B, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
    have hx' : (C.finalShift.x a : ℝ) < (C.finalShift.x b : ℝ) := by exact_mod_cast (not_le.mp hx)
    have hbx := planarEdgeBezier_uv_Ioo (B := B) (k := paramML C G b a) (t := 1 - t)
      (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith) (by rw [hB0, hB1]; linarith)
      (paramML_mem_Ioo C G hI (not_le.mp hx)) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [directedEdgeCurve_of_inner_left C G hI (not_le.mp hx)]
    simp only [uCoord_eq_sub, vCoord_eq_add,
      CubicBezier.eval_reverse, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul,
      PiLp.add_apply, isoPortML_zero, isoPortML_one, shiftPt_zero, shiftPt_one]
    rw [hB0, hB1] at hbx
    exact ⟨by linarith [hbx.1], by linarith [hbx.2.1],
      by linarith [hbx.2.2.2], by linarith [hbx.2.2.1]⟩

/-- `(u, v)`-box bounds for any left edge `(a, b)` on `(0, 1)`. -/
lemma leftEdge_uv_box (C : CanonicalOrdering T) (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : Fin C.n} (hL : IsLeftEdge C a b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    uCoord (shiftPt C a) < uCoord ((directedEdgeCurve C G a b).eval t) ∧
      uCoord ((directedEdgeCurve C G a b).eval t) < uCoord (shiftPt C b) ∧
      vCoord (shiftPt C a) < vCoord ((directedEdgeCurve C G a b).eval t) ∧
      vCoord ((directedEdgeCurve C G a b).eval t) < vCoord (shiftPt C b) := by
  classical
  obtain ⟨hy, hu, hv⟩ := shiftInv_left_geom C hL
  set B := shiftPt C b - shiftPt C a
  have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y b : ℝ) := by exact_mod_cast hy
  have hu' : (uInt C.finalShift a : ℝ) + 4 ≤ (uInt C.finalShift b : ℝ) := by exact_mod_cast hu
  have hv' : (vInt C.finalShift a : ℝ) + 8 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
  rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
  have hbx := planarEdgeBezier_uv_Ioo (B := B) (k := paramR C G a b)
    (by simp only [B, PiLp.sub_apply, shiftPt_one]; linarith)
    (by simp only [B, PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
    (by simp only [B, PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
    (paramR_mem_Ioo C G hL) ht
  rw [directedEdgeCurve_of_left C G hL]
  simp only [uCoord_eq_sub, vCoord_eq_add, CubicBezier.eval_mapAffine,
    similarityAffine_apply, one_smul, isoPortR_apply, PiLp.add_apply]
  simp only [B, PiLp.sub_apply, shiftPt_zero, shiftPt_one] at hbx ⊢
  exact ⟨by linarith [hbx.1], by linarith [hbx.2.1],
    by linarith [hbx.2.2.1], by linarith [hbx.2.2.2]⟩

/-- `(u, v)`-box bounds for any right edge `(a, b)` on `(0, 1)`. -/
lemma rightEdge_uv_box (C : CanonicalOrdering T) (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : Fin C.n} (hR : IsRightEdge C a b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    uCoord (shiftPt C b) < uCoord ((directedEdgeCurve C G a b).eval t) ∧
      uCoord ((directedEdgeCurve C G a b).eval t) < uCoord (shiftPt C a) ∧
      vCoord (shiftPt C b) < vCoord ((directedEdgeCurve C G a b).eval t) ∧
      vCoord ((directedEdgeCurve C G a b).eval t) < vCoord (shiftPt C a) := by
  classical
  have hnL : ¬ IsLeftEdge C a b := fun h ↦ not_left_and_right C h hR
  obtain ⟨hy, hu, hv⟩ := shiftInv_right_geom C hR
  set B := isoPortL (shiftPt C b - shiftPt C a)
  have hB0 : B 0 = (C.finalShift.x a : ℝ) - (C.finalShift.x b : ℝ) := by
    simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
  have hB1 : B 1 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := by
    simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt_one]
  have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y b : ℝ) := by exact_mod_cast hy
  have hu' : (uInt C.finalShift b : ℝ) + 8 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
  have hv' : (vInt C.finalShift b : ℝ) + 4 ≤ (vInt C.finalShift a : ℝ) := by exact_mod_cast hv
  rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
  have hbx := planarEdgeBezier_uv_Ioo (B := B) (k := paramL C G a b)
    (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith) (by rw [hB0, hB1]; linarith)
    (paramL_mem_Ioo C G hR) ht
  rw [directedEdgeCurve_of_right C G hR]
  simp only [uCoord_eq_sub, vCoord_eq_add, CubicBezier.eval_mapAffine,
    similarityAffine_apply, one_smul, PiLp.add_apply, isoPortL_zero, isoPortL_one,
    shiftPt_zero, shiftPt_one]
  rw [hB0, hB1] at hbx
  exact ⟨by linarith [hbx.2.2.2], by linarith [hbx.2.2.1],
    by linarith [hbx.2.1], by linarith [hbx.1]⟩

/-- Inductive planarity invariant up to step `k` (`2 ≤ k < C.n`). -/
structure StepPlanarInv (C : CanonicalOrdering T) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (hkn : k < C.n) : Prop where
  /-- Every placed vertex `w ≤ k` lies on or below `Γ_k`. -/
  vert_below : ∀ w : Fin C.n, w.1 ≤ k → BelowContour C G k hk hkn (shiftPt C w)
  /-- Every placed edge `(a, b)` (`a < b ≤ k`) lies on or below `Γ_k` on `[0, 1]`. -/
  edge_below : ∀ a b : Fin C.n, a.1 < b.1 → b.1 ≤ k → T.Adj (C.equiv a) (C.equiv b) →
    ∀ t ∈ Icc (0 : ℝ) 1, BelowContour C G k hk hkn ((directedEdgeCurve C G a b).eval t)
  /-- Distinct placed vertices have distinct positions. -/
  vert_inj : ∀ a b : Fin C.n, a.1 ≤ k → b.1 ≤ k → shiftPt C a = shiftPt C b → a = b
  /-- No placed vertex lies in the open interior of any placed edge. -/
  vert_not_in_edge : ∀ a b w : Fin C.n, a.1 < b.1 → b.1 ≤ k → w.1 ≤ k →
    T.Adj (C.equiv a) (C.equiv b) → ∀ t ∈ Ioo (0 : ℝ) 1,
      (directedEdgeCurve C G a b).eval t ≠ shiftPt C w
  /-- Distinct placed edges have disjoint open interiors. -/
  edge_disj : ∀ a₁ b₁ a₂ b₂ : Fin C.n, a₁.1 < b₁.1 → b₁.1 ≤ k → a₂.1 < b₂.1 → b₂.1 ≤ k →
    T.Adj (C.equiv a₁) (C.equiv b₁) → T.Adj (C.equiv a₂) (C.equiv b₂) →
    (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      (directedEdgeCurve C G a₁ b₁).eval t₁ ≠ (directedEdgeCurve C G a₂ b₂).eval t₂

end CanonicalDrawingConstruction

/-! ### 6b. Contour Permanence and Same-Port Slope Monotonicity -/

section ContourSlopeMonotonicity

variable {V : Type*} {T : SimpleGraph V}

/-- Exact length update formula for `C.contour (m + 1)`. -/
private lemma contour_succ_len (C : CanonicalOrdering T) (m : ℕ) (hm : 2 ≤ m) (hmn : m + 1 < C.n) :
    (C.contour (m + 1)).length =
      C.p (m + 1) + 2 + ((C.contour m).length - C.q (m + 1)) := by
  have hpq := C.pq_bounds m hm hmn
  rw [C.contour_succ m hm hmn, List.length_append, List.length_append, List.length_singleton,
    List.length_take, List.length_drop, min_eq_left (by omega)]

/-- Once a vertex `a` sits strictly between `C.p b` and `C.q b` on `C.contour (b - 1)`, it is
permanently covered and never appears on `C.contour m` for any `m ≥ b`. -/
private lemma not_mem_contour_of_covered (C : CanonicalOrdering T) {a : Fin C.n}
    {b r : ℕ} (hb : 3 ≤ b) (hbn : b < C.n)
    (hr1 : C.p b < r) (hr2 : r < C.q b) (hget : (C.contour (b - 1))[r]? = some a)
    {m : ℕ} (hbm : b ≤ m) (hmn : m < C.n) : a ∉ C.contour m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hbm_eq : m + 1 = b
    · subst hbm_eq
      have hnd := C.contour_nodup m (by omega) (by omega)
      have hpq := C.pq_bounds m (by omega) hmn
      have hr_lt : r < (C.contour m).length := by
        have := hpq.2; simp only [Nat.add_sub_cancel] at hr1 hr2 hget ⊢; omega
      simp only [Nat.add_sub_cancel] at hget
      rw [List.getElem?_eq_getElem hr_lt, Option.some.injEq] at hget
      rw [C.contour_succ m (by omega) hmn]
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro htake
        rw [List.mem_iff_getElem] at htake
        rcases htake with ⟨i, hi, hEq⟩
        simp only [List.length_take, List.getElem_take] at hi hEq
        have hi_lt : i < (C.contour m).length := by omega
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨r, hr_lt⟩) (hEq.trans hget.symm))
        dsimp at hidx; omega
      · intro hEq
        have ha_le := C.mem_contour_le m (by omega) (by omega) a (hget ▸ List.getElem_mem hr_lt)
        rw [hEq] at ha_le; dsimp at ha_le; omega
      · intro hdrop
        rw [List.mem_iff_getElem] at hdrop
        rcases hdrop with ⟨i, hi, hEq⟩
        simp only [List.length_drop, List.getElem_drop] at hi hEq
        have hi_lt : C.q (m + 1) + i < (C.contour m).length := by omega
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨C.q (m + 1) + i, hi_lt⟩) (a₂ := ⟨r, hr_lt⟩) (hEq.trans hget.symm))
        dsimp at hidx; omega
    · have hprev := ih (by omega) (by omega)
      rw [C.contour_succ m (by omega) hmn]
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨fun h ↦ hprev (List.mem_of_mem_take h), fun hEq ↦ ?_⟩,
        fun h ↦ hprev (List.mem_of_mem_drop h)⟩
      have ha_lt : a.1 < b := isInnerEdge_lt C (b := ⟨b, hbn⟩) ⟨hb, r, hr1, hr2, hget⟩
      rw [hEq] at ha_lt; dsimp at ha_lt; omega

/-- Uniqueness of the `Free M` edge arriving at `w` (once `w` is covered as an inner vertex at step
`b`, `w` leaves the contour forever and cannot be an inner vertex at any later step `b' > b`). -/
lemma isInnerEdge_unique_top (C : CanonicalOrdering T) {a b₁ b₂ : Fin C.n}
    (h₁ : IsInnerEdge C a b₁) (h₂ : IsInnerEdge C a b₂) : b₁ = b₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rcases h₁.2 with ⟨r₁, hr1, hr2, hget1⟩
    rcases h₂.2 with ⟨r₂, _, _, hget2⟩
    exact not_mem_contour_of_covered C h₁.1 b₁.2 hr1 hr2 hget1 (by omega) (by omega)
      (List.mem_of_getElem? hget2)
  · rcases h₂.2 with ⟨r₂, hr1, hr2, hget2⟩
    rcases h₁.2 with ⟨r₁, _, _, hget1⟩
    exact not_mem_contour_of_covered C h₂.1 b₂.2 hr1 hr2 hget2 (by omega) (by omega)
      (List.mem_of_getElem? hget1)

/-- If a vertex `w` with `w.1 ≤ k₁` appears on `C.contour k₂` (`k₁ ≤ k₂`), then it already
appeared on `C.contour k₁` (once off the contour, a vertex never returns). -/
private lemma mem_contour_of_mem_later (C : CanonicalOrdering T) {w : Fin C.n}
    {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂) (hk₂ : k₂ < C.n)
    (hw : w.1 ≤ k₁) (hmem : w ∈ C.contour k₂) : w ∈ C.contour k₁ := by
  by_contra hnot
  have hstay : ∀ m, k₁ ≤ m → m < C.n → w ∉ C.contour m := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hle' hm'
      by_cases heq : m + 1 = k₁
      · rwa [heq]
      · have hprev := ih (by omega) (by omega)
        rw [C.contour_succ m (by omega) hm']
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨fun h ↦ hprev (List.mem_of_mem_take h),
          fun h ↦ by rw [h] at hw; dsimp at hw; omega⟩,
          fun h ↦ hprev (List.mem_of_mem_drop h)⟩
  exact hstay k₂ hle hk₂ hmem

/-- If `w = (C.contour m)[i]` and `a = (C.contour m)[i + 1]`, `w ∈ C.contour (m + 1)`, and
`C.p (m + 1) ≠ i`, then `w` and `a` remain consecutive on `C.contour (m + 1)`. -/
private lemma contour_adj_preserve_left (C : CanonicalOrdering T) {w a : Fin C.n}
    {m i : ℕ} (hm : 2 ≤ m) (hmn : m + 1 < C.n) (hi : i + 1 < (C.contour m).length)
    (hw : (C.contour m)[i]'(by omega) = w) (ha : (C.contour m)[i + 1]'hi = a)
    (hw_next : w ∈ C.contour (m + 1)) (hneq : C.p (m + 1) ≠ i) :
    ∃ j, ∃ hj : j + 1 < (C.contour (m + 1)).length,
      (C.contour (m + 1))[j]'(by omega) = w ∧ (C.contour (m + 1))[j + 1]'hj = a := by
  have hpq := C.pq_bounds m hm hmn
  have hnot_cov : ¬ (C.p (m + 1) < i ∧ i < C.q (m + 1)) := fun ⟨h1, h2⟩ ↦
    not_mem_contour_of_covered C (b := m + 1) (r := i) (by omega) hmn h1 h2
      (by simpa [List.getElem?_eq_getElem (by omega : i < (C.contour m).length)] using hw)
      le_rfl hmn hw_next
  have hlen' := contour_succ_len C m hm hmn
  by_cases hle : i + 1 ≤ C.p (m + 1)
  · refine ⟨i, by omega, ?_, ?_⟩
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega), hw]
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi, ha]
  · have hq_le : C.q (m + 1) ≤ i := by omega
    refine ⟨C.p (m + 1) + 2 + (i - C.q (m + 1)), by omega, ?_, ?_⟩
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      have hidx : C.q (m + 1) + (C.p (m + 1) + 2 + (i - C.q (m + 1)) -
          (((C.contour m).take (C.p (m + 1) + 1)).length + 1)) = i := by
        rw [List.length_take]; omega
      simp only [List.length_append, List.length_singleton, hidx,
        List.getElem?_eq_getElem (by omega : i < (C.contour m).length), hw]
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      have hidx : C.q (m + 1) + (C.p (m + 1) + 2 + (i - C.q (m + 1)) + 1 -
          (((C.contour m).take (C.p (m + 1) + 1)).length + 1)) = i + 1 := by
        rw [List.length_take]; omega
      simp only [List.length_append, List.length_singleton, hidx,
        List.getElem?_eq_getElem hi, ha]

/-- Mirror of `contour_adj_preserve_left`: if `a = (C.contour m)[i]` and `w = (C.contour m)[i + 1]`,
`w ∈ C.contour (m + 1)`, and `C.q (m + 1) ≠ i + 1`, then `a` and `w` remain consecutive on
`C.contour (m + 1)`. -/
private lemma contour_adj_preserve_right (C : CanonicalOrdering T) {a w : Fin C.n}
    {m i : ℕ} (hm : 2 ≤ m) (hmn : m + 1 < C.n) (hi : i + 1 < (C.contour m).length)
    (ha : (C.contour m)[i]'(by omega) = a) (hw : (C.contour m)[i + 1]'hi = w)
    (hw_next : w ∈ C.contour (m + 1)) (hneq : C.q (m + 1) ≠ i + 1) :
    ∃ j, ∃ hj : j + 1 < (C.contour (m + 1)).length,
      (C.contour (m + 1))[j]'(by omega) = a ∧ (C.contour (m + 1))[j + 1]'hj = w := by
  have hpq := C.pq_bounds m hm hmn
  have hnot_cov : ¬ (C.p (m + 1) < i + 1 ∧ i + 1 < C.q (m + 1)) := fun ⟨h1, h2⟩ ↦
    not_mem_contour_of_covered C (b := m + 1) (r := i + 1) (by omega) hmn h1 h2
      (by simpa [List.getElem?_eq_getElem hi] using hw) le_rfl hmn hw_next
  have hlen' := contour_succ_len C m hm hmn
  by_cases hle : i + 1 ≤ C.p (m + 1)
  · refine ⟨i, by omega, ?_, ?_⟩
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega), ha]
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi, hw]
  · have hq_le : C.q (m + 1) ≤ i := by omega
    refine ⟨C.p (m + 1) + 2 + (i - C.q (m + 1)), by omega, ?_, ?_⟩
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      have hidx : C.q (m + 1) + (C.p (m + 1) + 2 + (i - C.q (m + 1)) -
          (((C.contour m).take (C.p (m + 1) + 1)).length + 1)) = i := by
        rw [List.length_take]; omega
      simp only [List.length_append, List.length_singleton, hidx,
        List.getElem?_eq_getElem (by omega : i < (C.contour m).length), ha]
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem, C.contour_succ m hm hmn,
        List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      have hidx : C.q (m + 1) + (C.p (m + 1) + 2 + (i - C.q (m + 1)) + 1 -
          (((C.contour m).take (C.p (m + 1) + 1)).length + 1)) = i + 1 := by
        rw [List.length_take]; omega
      simp only [List.length_append, List.length_singleton, hidx,
        List.getElem?_eq_getElem hi, hw]

/-- Slope monotonicity helper: if `0 ≤ y₁ ≤ x₁`, `0 < x₁`, `0 < x₂`, `y₁ ≤ y₂`, and
`x₂ - x₁ ≤ y₂ - y₁`, then `y₁ / x₁ ≤ y₂ / x₂`. -/
lemma div_le_div_of_dx_le_dy {x₁ y₁ x₂ y₂ : ℝ} (hy1 : 0 ≤ y₁) (hx1 : 0 < x₁)
    (hxy1 : y₁ ≤ x₁) (hx2 : 0 < x₂) (hdy : y₁ ≤ y₂) (hdiff : x₂ - x₁ ≤ y₂ - y₁) :
    y₁ / x₁ ≤ y₂ / x₂ := by
  rw [div_le_div_iff₀ hx1 hx2]
  nlinarith

/-- Slope monotonicity in `Port R(w)`: later left-contour neighbors of `w` (`a₁.1 < a₂.1`) have
non-decreasing slope `(y(a) - y(w)) / (x(a) - x(w))`. -/
lemma leftEdge_slope_mono (C : CanonicalOrdering T) {w : Fin C.n} :
    ∀ d (a₁ a₂ : Fin C.n), a₂.1 - a₁.1 = d → a₁.1 < a₂.1 →
      IsLeftEdge C w a₁ → IsLeftEdge C w a₂ →
      ((C.finalShift.y a₁ : ℝ) - (C.finalShift.y w : ℝ)) /
          ((C.finalShift.x a₁ : ℝ) - (C.finalShift.x w : ℝ)) ≤
        ((C.finalShift.y a₂ : ℝ) - (C.finalShift.y w : ℝ)) /
          ((C.finalShift.x a₂ : ℝ) - (C.finalShift.x w : ℝ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a₁ a₂ hd hlt hL1 hL2
    classical
    by_cases hmid : ∃ b : Fin C.n, a₁.1 < b.1 ∧ b.1 < a₂.1 ∧ IsLeftEdge C w b
    · rcases hmid with ⟨b, hb1, hb2, hLb⟩
      exact (ih (b.1 - a₁.1) (by omega) a₁ b rfl hb1 hL1 hLb).trans
        (ih (a₂.1 - b.1) (by omega) b a₂ rfl hb2 hLb hL2)
    · push Not at hmid
      have ha1_ge2 : 2 ≤ a₁.1 := by rcases hL1 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have ha2_ge3 : 3 ≤ a₂.1 := by omega
      have hget2 : (C.contour (a₂.1 - 1))[C.p a₂.1]? = some w := by
        rcases hL2 with ⟨_, h⟩ | ⟨_, hget⟩
        · omega
        · exact hget
      have hw_end : w ∈ C.contour (a₂.1 - 1) := List.mem_of_getElem? hget2
      have hw_lt1 : w.1 < a₁.1 := isLeftEdge_lt C hL1
      -- Step 1: at m = a₁.1, w and a₁ are consecutive on C.contour a₁.1
      have hbase : ∃ i, ∃ hi : i + 1 < (C.contour a₁.1).length,
          (C.contour a₁.1)[i]'(by omega) = w ∧ (C.contour a₁.1)[i + 1]'hi = a₁ := by
        rcases hL1 with ⟨hw0, ha2⟩ | ⟨ha3, hget1⟩
        · refine ⟨0, by rw [ha2, C.contour_two]; simp, ?_, ?_⟩
          · simp only [ha2, C.contour_two]; exact Fin.ext hw0.symm
          · simp only [ha2, C.contour_two]; exact Fin.ext ha2.symm
        · have hpq1 := C.pq_bounds (a₁.1 - 1) (by omega) (by omega)
          have hlen1 := contour_succ_len C (a₁.1 - 1) (by omega) (by omega)
          have hsub : a₁.1 - 1 + 1 = a₁.1 := by omega
          rw [hsub] at hpq1 hlen1
          have hwp : (C.contour (a₁.1 - 1))[C.p a₁.1]'(by omega) = w := by
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget1; exact hget1
          refine ⟨C.p a₁.1, by omega, ?_, ?_⟩
          · rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← hsub,
              C.contour_succ (a₁.1 - 1) (by omega) (by omega),
              List.getElem?_append_left (by simp [hsub]; omega),
              List.getElem?_append_left (by simp [hsub]; omega),
              List.getElem?_take_of_lt (by simp [hsub])]
            simpa [hsub, List.getElem?_eq_getElem (by omega : C.p a₁.1 <
              (C.contour (a₁.1 - 1)).length)] using congrArg some hwp
          · rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← hsub,
              C.contour_succ (a₁.1 - 1) (by omega) (by omega),
              List.getElem?_append_left (by simp [hsub]; omega),
              List.getElem?_append_right (by simp [hsub])]
            simp [hsub, show C.p a₁.1 + 1 ≤ (C.contour (a₁.1 - 1)).length by omega]
      -- Step 2: propagate adjacency from m = a₁.1 to m = a₂.1 - 1
      have hprop : ∀ m, a₁.1 ≤ m → m ≤ a₂.1 - 1 →
          ∃ i, ∃ hi : i + 1 < (C.contour m).length,
            (C.contour m)[i]'(by omega) = w ∧ (C.contour m)[i + 1]'hi = a₁ := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ih_m =>
          intro h1 h2
          by_cases heq : m + 1 = a₁.1
          · rw [heq]; exact hbase
          · obtain ⟨i, hi, hw_i, ha_i⟩ := ih_m (by omega) (by omega)
            have hw_next : w ∈ C.contour (m + 1) :=
              mem_contour_of_mem_later C (by omega) (by omega) (by omega) (by omega) hw_end
            have hneq : C.p (m + 1) ≠ i := fun hp_eq ↦
              hmid ⟨m + 1, by omega⟩ (show a₁.1 < (⟨m + 1, by omega⟩ : Fin C.n).1 by dsimp; omega)
                (show (⟨m + 1, by omega⟩ : Fin C.n).1 < a₂.1 by dsimp; omega)
                (Or.inr ⟨show 3 ≤ (⟨m + 1, by omega⟩ : Fin C.n).1 by dsimp; omega, by
                  simpa [hp_eq, List.getElem?_eq_getElem (by omega : i < (C.contour m).length)]
                    using hw_i⟩)
            exact contour_adj_preserve_left C (by omega) (by omega) hi hw_i ha_i hw_next hneq
      obtain ⟨i, hi, hw_i, ha_i⟩ := hprop (a₂.1 - 1) (by omega) le_rfl
      have hpq2 := C.pq_bounds (a₂.1 - 1) (by omega) (by omega)
      have hsub2 : a₂.1 - 1 + 1 = a₂.1 := by omega
      rw [hsub2] at hpq2
      have hnd := C.contour_nodup (a₂.1 - 1) (by omega) (by omega)
      have hwp2 : (C.contour (a₂.1 - 1))[C.p a₂.1]'(by omega) = w := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget2; exact hget2
      have hi_eq : i = C.p a₂.1 := by
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩)
          (a₂ := ⟨C.p a₂.1, by omega⟩) (hw_i.trans hwp2.symm)
        exact congrArg Fin.val this
      have ha1_get : (C.contour (a₂.1 - 1))[C.p a₂.1 + 1]? = some a₁ := by
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        simpa [hi_eq] using ha_i
      obtain ⟨hy1, hu1, _⟩ := shiftInv_left_geom C hL1
      obtain ⟨hy2, hu2, _⟩ := shiftInv_left_geom C hL2
      have hy1' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₁ : ℝ) := by exact_mod_cast hy1
      have hu1' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
        exact_mod_cast hu1
      have hy2' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by exact_mod_cast hy2
      have hu2' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
        exact_mod_cast hu2
      simp only [uInt_eq_sub] at hu1' hu2'; push_cast at hu1' hu2'
      refine div_le_div_of_dx_le_dy (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
      · by_cases hcq : C.p a₂.1 + 1 = C.q a₂.1
        · obtain ⟨hy12, _, _⟩ := shiftInv_right_geom C (Or.inr ⟨ha2_ge3, hcq ▸ ha1_get⟩)
          have : (C.finalShift.y a₁ : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by exact_mod_cast hy12
          linarith
        · obtain ⟨hu12, hv12⟩ :=
          shiftInv_inner_geom C ⟨ha2_ge3, C.p a₂.1 + 1, by omega, by omega, ha1_get⟩
          have hu12' : (uInt C.finalShift a₂ : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
            exact_mod_cast hu12
          have hv12' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift a₂ : ℝ) := by
            exact_mod_cast hv12
          simp only [uInt_eq_sub, vInt_eq_add] at hu12' hv12'; push_cast at hu12' hv12'; linarith
      · by_cases hcq : C.p a₂.1 + 1 = C.q a₂.1
        · obtain ⟨_, hu12, _⟩ := shiftInv_right_geom C (Or.inr ⟨ha2_ge3, hcq ▸ ha1_get⟩)
          have hu12' : (uInt C.finalShift a₂ : ℝ) + 8 ≤ (uInt C.finalShift a₁ : ℝ) := by
            exact_mod_cast hu12
          simp only [uInt_eq_sub] at hu12'; push_cast at hu12'; linarith
        · obtain ⟨hu12, _⟩ :=
          shiftInv_inner_geom C ⟨ha2_ge3, C.p a₂.1 + 1, by omega, by omega, ha1_get⟩
          have hu12' : (uInt C.finalShift a₂ : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
            exact_mod_cast hu12
          simp only [uInt_eq_sub] at hu12'; push_cast at hu12'; linarith

/-- Slope monotonicity in `Port L(w)`: later right-contour neighbors of `w` (`a₁.1 < a₂.1`) have
non-decreasing reflected slope `(y(a) - y(w)) / (x(w) - x(a))`. -/
lemma rightEdge_slope_mono (C : CanonicalOrdering T) {w : Fin C.n} :
    ∀ d (a₁ a₂ : Fin C.n), a₂.1 - a₁.1 = d → a₁.1 < a₂.1 →
      IsRightEdge C w a₁ → IsRightEdge C w a₂ →
      ((C.finalShift.y a₁ : ℝ) - (C.finalShift.y w : ℝ)) /
          ((C.finalShift.x w : ℝ) - (C.finalShift.x a₁ : ℝ)) ≤
        ((C.finalShift.y a₂ : ℝ) - (C.finalShift.y w : ℝ)) /
          ((C.finalShift.x w : ℝ) - (C.finalShift.x a₂ : ℝ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a₁ a₂ hd hlt hR1 hR2
    classical
    by_cases hmid : ∃ b : Fin C.n, a₁.1 < b.1 ∧ b.1 < a₂.1 ∧ IsRightEdge C w b
    · rcases hmid with ⟨b, hb1, hb2, hRb⟩
      exact (ih (b.1 - a₁.1) (by omega) a₁ b rfl hb1 hR1 hRb).trans
        (ih (a₂.1 - b.1) (by omega) b a₂ rfl hb2 hRb hR2)
    · push Not at hmid
      have ha1_ge2 : 2 ≤ a₁.1 := by rcases hR1 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have ha2_ge3 : 3 ≤ a₂.1 := by omega
      have hget2 : (C.contour (a₂.1 - 1))[C.q a₂.1]? = some w := by
        rcases hR2 with ⟨_, h⟩ | ⟨_, hget⟩
        · omega
        · exact hget
      have hw_end : w ∈ C.contour (a₂.1 - 1) := List.mem_of_getElem? hget2
      have hw_lt1 : w.1 < a₁.1 := isRightEdge_lt C hR1
      have hbase : ∃ i, ∃ hi : i + 1 < (C.contour a₁.1).length,
          (C.contour a₁.1)[i]'(by omega) = a₁ ∧ (C.contour a₁.1)[i + 1]'hi = w := by
        rcases hR1 with ⟨hw1, ha2⟩ | ⟨ha3, hget1⟩
        · refine ⟨1, by rw [ha2, C.contour_two]; simp, ?_, ?_⟩
          · simp only [ha2, C.contour_two]; exact Fin.ext ha2.symm
          · simp only [ha2, C.contour_two]; exact Fin.ext hw1.symm
        · have hpq1 := C.pq_bounds (a₁.1 - 1) (by omega) (by omega)
          have hlen1 := contour_succ_len C (a₁.1 - 1) (by omega) (by omega)
          have hsub : a₁.1 - 1 + 1 = a₁.1 := by omega
          rw [hsub] at hpq1 hlen1
          have hwq : (C.contour (a₁.1 - 1))[C.q a₁.1]'(by omega) = w := by
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget1; exact hget1
          refine ⟨C.p a₁.1 + 1, by omega, ?_, ?_⟩
          · rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← hsub,
              C.contour_succ (a₁.1 - 1) (by omega) (by omega),
              List.getElem?_append_left (by simp [hsub]; omega),
              List.getElem?_append_right (by simp [hsub])]
            simp [hsub, show C.p a₁.1 + 1 ≤ (C.contour (a₁.1 - 1)).length by omega]
          · rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← hsub,
              C.contour_succ (a₁.1 - 1) (by omega) (by omega),
              List.getElem?_append_right (by simp [hsub]), List.getElem?_drop]
            have hidx : C.q a₁.1 + (C.p a₁.1 + 2 - (((C.contour (a₁.1 - 1)).take (C.p a₁.1 +
              1)).length + 1)) = C.q a₁.1 := by rw [List.length_take]; omega
            simp only [hsub, List.length_append, List.length_singleton, hidx,
              List.getElem?_eq_getElem (by omega : C.q a₁.1 < (C.contour (a₁.1 - 1)).length), hwq]
      have hprop : ∀ m, a₁.1 ≤ m → m ≤ a₂.1 - 1 →
          ∃ i, ∃ hi : i + 1 < (C.contour m).length,
            (C.contour m)[i]'(by omega) = a₁ ∧ (C.contour m)[i + 1]'hi = w := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ih_m =>
          intro h1 h2
          by_cases heq : m + 1 = a₁.1
          · rw [heq]; exact hbase
          · obtain ⟨i, hi, ha_i, hw_i⟩ := ih_m (by omega) (by omega)
            have hw_next : w ∈ C.contour (m + 1) :=
              mem_contour_of_mem_later C (by omega) (by omega) (by omega) (by omega) hw_end
            have hneq : C.q (m + 1) ≠ i + 1 := fun hq_eq ↦
              hmid ⟨m + 1, by omega⟩ (show a₁.1 < (⟨m + 1, by omega⟩ : Fin C.n).1 by dsimp; omega)
                (show (⟨m + 1, by omega⟩ : Fin C.n).1 < a₂.1 by dsimp; omega)
                (Or.inr ⟨show 3 ≤ (⟨m + 1, by omega⟩ : Fin C.n).1 by dsimp; omega, by
                  simpa [hq_eq, List.getElem?_eq_getElem hi] using hw_i⟩)
            exact contour_adj_preserve_right C (by omega) (by omega) hi ha_i hw_i hw_next hneq
      obtain ⟨i, hi, ha_i, hw_i⟩ := hprop (a₂.1 - 1) (by omega) le_rfl
      have hpq2 := C.pq_bounds (a₂.1 - 1) (by omega) (by omega)
      have hsub2 : a₂.1 - 1 + 1 = a₂.1 := by omega
      rw [hsub2] at hpq2
      have hnd := C.contour_nodup (a₂.1 - 1) (by omega) (by omega)
      have hwq2 : (C.contour (a₂.1 - 1))[C.q a₂.1]'(by omega) = w := by
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget2; exact hget2
      have hi_eq : i + 1 = C.q a₂.1 := by
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i + 1, hi⟩)
          (a₂ := ⟨C.q a₂.1, by omega⟩) (hw_i.trans hwq2.symm)
        exact congrArg Fin.val this
      have ha1_get : (C.contour (a₂.1 - 1))[C.q a₂.1 - 1]? = some a₁ := by
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        simpa [show C.q a₂.1 - 1 = i by omega] using ha_i
      obtain ⟨hy1, _, hv1⟩ := shiftInv_right_geom C hR1
      obtain ⟨hy2, _, hv2⟩ := shiftInv_right_geom C hR2
      have hy1' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₁ : ℝ) := by exact_mod_cast hy1
      have hv1' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
        exact_mod_cast hv1
      have hy2' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by exact_mod_cast hy2
      have hv2' : (vInt C.finalShift a₂ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
        exact_mod_cast hv2
      simp only [vInt_eq_add] at hv1' hv2'; push_cast at hv1' hv2'
      refine div_le_div_of_dx_le_dy (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
      · by_cases hcp : C.p a₂.1 = C.q a₂.1 - 1
        · obtain ⟨hy12, _, _⟩ := shiftInv_left_geom C (Or.inr ⟨ha2_ge3, hcp ▸ ha1_get⟩)
          have : (C.finalShift.y a₁ : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by exact_mod_cast hy12
          linarith
        · obtain ⟨hu12, hv12⟩ :=
          shiftInv_inner_geom C ⟨ha2_ge3, C.q a₂.1 - 1, by omega, by omega, ha1_get⟩
          have hu12' : (uInt C.finalShift a₂ : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
            exact_mod_cast hu12
          have hv12' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift a₂ : ℝ) := by
            exact_mod_cast hv12
          simp only [uInt_eq_sub, vInt_eq_add] at hu12' hv12'; push_cast at hu12' hv12'; linarith
      · by_cases hcp : C.p a₂.1 = C.q a₂.1 - 1
        · obtain ⟨hy12, hu12, _⟩ := shiftInv_left_geom C (Or.inr ⟨ha2_ge3, hcp ▸ ha1_get⟩)
          have hy12' : (C.finalShift.y a₁ : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by
            exact_mod_cast hy12
          have hu12' : (uInt C.finalShift a₁ : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
            exact_mod_cast hu12
          simp only [uInt_eq_sub] at hu12'; push_cast at hu12'; linarith
        · obtain ⟨_, hv12⟩ :=
          shiftInv_inner_geom C ⟨ha2_ge3, C.q a₂.1 - 1, by omega, by omega, ha1_get⟩
          have hv12' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift a₂ : ℝ) := by
            exact_mod_cast hv12
          simp only [vInt_eq_add] at hv12'; push_cast at hv12'; linarith

/-- Along the covered contour slice `[C.p w.1, C.q w.1]` at step `w` (`3 ≤ w.1`), any two
strictly ordered indices `r₁ < r₂` satisfy `u(a₁) + 4 ≤ u(a₂)` and `v(a₁) + 4 ≤ v(a₂)` in
`C.finalShift`. -/
lemma step_contour_uv_lt (C : CanonicalOrdering T) {w : Fin C.n} (hw : 3 ≤ w.1)
    {r₁ r₂ : ℕ} (hr1 : C.p w.1 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ ≤ C.q w.1)
    {a₁ a₂ : Fin C.n} (hg1 : (C.contour (w.1 - 1))[r₁]? = some a₁)
    (hg2 : (C.contour (w.1 - 1))[r₂]? = some a₂) :
    uInt C.finalShift a₁ + 4 ≤ uInt C.finalShift a₂ ∧
      vInt C.finalShift a₁ + 4 ≤ vInt C.finalShift a₂ := by
  have hpq := C.pq_bounds (w.1 - 1) (by omega) (by omega)
  have hsub : w.1 - 1 + 1 = w.1 := by omega
  rw [hsub] at hpq
  have hstep := (C.shiftInv_final.step_edges w.1 hw (by omega)).2.2.2
  have hind : ∀ (r : ℕ) (_ : r₁ < r) (hr : r ≤ C.q w.1),
      uInt C.finalShift ((C.contour (w.1 - 1))[r₁]'(by omega)) + 4 ≤
        uInt C.finalShift ((C.contour (w.1 - 1))[r]'(by omega)) ∧
      vInt C.finalShift ((C.contour (w.1 - 1))[r₁]'(by omega)) + 4 ≤
        vInt C.finalShift ((C.contour (w.1 - 1))[r]'(by omega)) := by
    intro r; induction r with
    | zero => intro h; omega
    | succ r ih_r =>
      intro hlt' hle'
      have hconsec := hstep r (by omega) hle'
      by_cases heq : r = r₁
      · subst heq; exact hconsec
      · obtain ⟨hu_prev, hv_prev⟩ := ih_r (by omega) (by omega)
        exact ⟨by simp only [uInt_eq_sub] at hu_prev ⊢; omega,
          by simp only [vInt_eq_add] at hv_prev ⊢; omega⟩
  have hres := hind r₂ h12 hr2
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg1 hg2
  rwa [hg1, hg2] at hres

end ContourSlopeMonotonicity

end Papers.arxiv_2410_12083
