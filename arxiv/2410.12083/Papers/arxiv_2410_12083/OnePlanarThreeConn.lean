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

public import Papers.arxiv_2410_12083.OnePlanarCollar

import Papers.arxiv_2410_12083.OnePlanarThreeConnHelpers
import Papers.arxiv_2410_12083.OnePlanarBekos
import Mathlib.Analysis.Convex.Combination

/-!
# Three-Connected Case for 1-Planar Cubic Bézier RAC Drawings

Proves the `3`-connected case of the recursive collared drawing theorem (`arXiv:2410.12083`,
Section 3): given a clean `3`-vertex-connected `OnePlanarMap V X` with outer real edge
`(u_out, v_out)`, applying Bekos's Lemma 7 (`bekos_lemma7_delete_crossings`), Tutte's convex
embedding (`tutte_convexDrawing`), Theorem 2 (`exists_outside_bezier_pair`) if the outer face is
a crossing 4-face, and Theorem 3 (`exists_inside_bezier_rac_diagonal`) on every interior 4-face
produces a `CollaredDrawing K u_out v_out A B C` inside any positively oriented triangle
`Δ(A, B, C)`.
-/

public section

open SimpleGraph Complex Set EuclideanGeometry Equiv Equiv.Perm
open scoped Real InnerProductSpace EuclideanSpace unitInterval

namespace Papers.arxiv_2410_12083

universe u

/-- Outer face convex placement and Theorem 2 outside RAC Bézier pair setup for a `3`-connected
planar map `M_star` whose faces all have length `3` or `4`. -/
private lemma threeConn_outer_setup {V V' : Type u} [Finite V'] {H : SimpleGraph V'}
    (M_star : PlanarMap H) (ι : V → V') (u_out v_out : V)
    (h2H : H.IsVertexConnected 2) (hout_H : H.Adj (ι u_out) (ι v_out))
    (hlen34 : ∀ d : H.Dart, faceLen M_star d = 3 ∨ faceLen M_star d = 4)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < planarCross (B - A) (C - A)) :
    let d_out : H.Dart := ⟨(ι v_out, ι u_out), hout_H.symm⟩
    ∃ (ν₀ : V' → ℂ) (c_out1 c_out2 : CubicBezier) (t₀_out : ℝ),
      IsStrictConvexPoly ν₀ (outerCycle M_star d_out) ∧
      ν₀ (ι u_out) = planarToComplex A ∧
      ν₀ (ι v_out) = planarToComplex B ∧
      (∀ z ∈ polyClosed ν₀ (outerCycle M_star d_out), complexToPlanar z ∈ closedTriangle A B C) ∧
      (faceLen M_star d_out = 4 →
        c_out1.p0 = A ∧ c_out1.p3 = complexToPlanar (ν₀ ((M_star.facePerm ^ 3) d_out).fst) ∧
        c_out2.p0 = B ∧ c_out2.p3 = complexToPlanar (ν₀ ((M_star.facePerm ^ 2) d_out).fst) ∧
        c_out1.IsRegular ∧ c_out2.IsRegular ∧ c_out1.IsSimple ∧ c_out2.IsSimple ∧
        (∀ t ∈ Icc (0 : ℝ) 1, c_out1.eval t ∈ closedTriangle A B C) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, c_out2.eval t ∈ closedTriangle A B C) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          planarToComplex (c_out1.eval t) ∉ polyClosed ν₀ (outerCycle M_star d_out)) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          planarToComplex (c_out2.eval t) ∉ polyClosed ν₀ (outerCycle M_star d_out)) ∧
        t₀_out ∈ Ioo (0 : ℝ) 1 ∧
        CubicBezier.CrossAtRightAngle c_out1 c_out2 t₀_out t₀_out ∧
        (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
          c_out1.eval t₁ = c_out2.eval t₂ → t₁ = t₀_out ∧ t₂ = t₀_out)) := by
  classical
  intro d_out
  have hout_cyc : H.IsCycleList (outerCycle M_star d_out) := isCycleList_outerCycle h2H M_star d_out
  rcases hlen34 d_out with hlen3 | hlen4
  · have hoc := outerCycle_three_eq M_star d_out hlen3
    have hnd := hout_cyc.2.1; rw [hoc] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hwu, hwv⟩, huv, -⟩
    let w₂ := ((M_star.facePerm ^ 2) d_out).fst
    let ν₀ : V' → ℂ := fun z ↦
      if z = ι u_out then planarToComplex A
      else if z = ι v_out then planarToComplex B
      else planarToComplex C
    have hνu : ν₀ (ι u_out) = planarToComplex A := by simp [ν₀]
    have hνv : ν₀ (ι v_out) = planarToComplex B := by
      have hne : ι v_out ≠ ι u_out := fun h ↦ hout_H.ne h.symm
      simp [ν₀, hne]
    have hνw : ν₀ w₂ = planarToComplex C := by
      have h1 : w₂ ≠ ι u_out := hwu
      have h2 : w₂ ≠ ι v_out := hwv
      simp [ν₀, h1, h2]
    have hconv : IsStrictConvexPoly ν₀ (outerCycle M_star d_out) := by
      rw [hoc]
      have hpos' : 0 < cross2D (ν₀ d_out.snd - ν₀ w₂) (ν₀ d_out.fst - ν₀ w₂) := by
        change 0 < cross2D (ν₀ (ι u_out) - ν₀ w₂) (ν₀ (ι v_out) - ν₀ w₂)
        rw [hνu, hνv, hνw, ← planarToComplex_sub, ← planarToComplex_sub, cross2D_planarToComplex]
        have : planarCross (A - C) (B - C) = planarCross (B - A) (C - A) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        linarith
      exact isStrictConvexPoly_triangle hwu huv hwv hpos'
    refine ⟨ν₀, CubicBezier.line A B, CubicBezier.line A B, 1 / 2, hconv, hνu, hνv, ?_,
      fun h4 ↦ by omega⟩
    intro z hz
    rw [hoc] at hz
    have hconv' : IsStrictConvexPoly ν₀ [w₂, ι u_out, ι v_out] := by rwa [hoc] at hconv
    have hmem := (mem_polyClosed_triangle_iff hconv' (complexToPlanar z)).mp
      (by simpa [planarToComplex_complexToPlanar] using hz)
    rw [hνw, hνu, hνv, complexToPlanar_planarToComplex, complexToPlanar_planarToComplex,
      complexToPlanar_planarToComplex] at hmem
    have hset : ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by
      ext p; simp; tauto
    simpa [closedTriangle_eq_convexHull, hset] using hmem
  · have hoc := outerCycle_four_eq M_star d_out hlen4
    have hnd := hout_cyc.2.1; rw [hoc] at hnd
    have hnd_orig := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hw32, hw3u, hw3v⟩, ⟨hw2u, hw2v⟩, huv, -⟩
    let w₃ := ((M_star.facePerm ^ 3) d_out).fst
    let w₂ := ((M_star.facePerm ^ 2) d_out).fst
    obtain ⟨E, F, c₁, c₂, hquad_sub, hQ_pos, -, hc1p0, hc1p3, hc2p0, hc2p3,
      hc1reg, hc2reg, hc1simp, hc2simp, hc1tri, hc2tri, hc1out, hc2out,
      t₀, ht₀, hrac, huniq⟩ := exists_outside_bezier_pair hpos.ne'
    have hQ_ABEF : IsStrictConvexQuad A B E F := hQ_pos hpos
    have hQ_EFAB : IsStrictConvexQuad E F A B :=
      ⟨hQ_ABEF.2.2.1, hQ_ABEF.2.2.2, hQ_ABEF.1, hQ_ABEF.2.1⟩
    let ν₀ : V' → ℂ := fun z ↦
      if z = ι u_out then planarToComplex A
      else if z = ι v_out then planarToComplex B
      else if z = w₂ then planarToComplex F
      else planarToComplex E
    have hνu : ν₀ (ι u_out) = planarToComplex A := by simp [ν₀]
    have hνv : ν₀ (ι v_out) = planarToComplex B := by
      have hne : ι v_out ≠ ι u_out := fun h ↦ hout_H.ne h.symm
      simp [ν₀, hne]
    have hν2 : ν₀ w₂ = planarToComplex F := by
      have h1 : w₂ ≠ ι u_out := hw2u
      have h2 : w₂ ≠ ι v_out := hw2v
      simp [ν₀, h1, h2]
    have hν3 : ν₀ w₃ = planarToComplex E := by
      have h1 : w₃ ≠ ι u_out := hw3u
      have h2 : w₃ ≠ ι v_out := hw3v
      have h3 : w₃ ≠ w₂ := hw32
      simp [ν₀, h1, h2, h3]
    have hconv : IsStrictConvexPoly ν₀ (outerCycle M_star d_out) := by
      rw [hoc]
      have hQ' : IsStrictConvexQuad (complexToPlanar (ν₀ w₃)) (complexToPlanar (ν₀ w₂))
          (complexToPlanar (ν₀ d_out.snd)) (complexToPlanar (ν₀ d_out.fst)) := by
        change IsStrictConvexQuad (complexToPlanar (ν₀ w₃)) (complexToPlanar (ν₀ w₂))
          (complexToPlanar (ν₀ (ι u_out))) (complexToPlanar (ν₀ (ι v_out)))
        simpa [hν3, hν2, hνu, hνv, complexToPlanar_planarToComplex] using hQ_EFAB
      exact isStrictConvexPoly_quad_of_isStrictConvexQuad hnd_orig hQ'
    have hquad_eq : closedQuad E F A B = closedQuad A B E F := by
      simp only [closedQuad_eq_convexHull]; congr 1; ext p; simp; tauto
    have hpoly_iff : ∀ p : EuclideanSpace ℝ (Fin 2),
        planarToComplex p ∈ polyClosed ν₀ (outerCycle M_star d_out) ↔
          p ∈ closedQuad A B E F := fun p ↦ by
      rw [hoc]
      have hconv' : IsStrictConvexPoly ν₀ [w₃, w₂, ι u_out, ι v_out] := by rwa [hoc] at hconv
      rw [mem_polyClosed_quad_iff hconv' p, hν3, hν2, hνu, hνv,
        complexToPlanar_planarToComplex, complexToPlanar_planarToComplex,
        complexToPlanar_planarToComplex, complexToPlanar_planarToComplex, hquad_eq]
    refine ⟨ν₀, c₁, c₂, t₀, hconv, hνu, hνv, ?_, fun _ ↦ ?_⟩
    · intro z hz
      exact hquad_sub ((hpoly_iff (complexToPlanar z)).mp
        (by simpa [planarToComplex_complexToPlanar] using hz))
    · refine ⟨hc1p0, by rw [hc1p3, hν3, complexToPlanar_planarToComplex],
        hc2p0, by rw [hc2p3, hν2, complexToPlanar_planarToComplex],
        hc1reg, hc2reg, hc1simp, hc2simp, hc1tri, hc2tri,
        fun t ht hmem ↦ hc1out t ht ((hpoly_iff _).mp hmem),
        fun t ht hmem ↦ hc2out t ht ((hpoly_iff _).mp hmem),
        ht₀, hrac, huniq⟩

/-- **Three-Connected Base Theorem (`arXiv:2410.12083`, Section 3)**: any clean `3`-vertex-connected
`OnePlanarMap V X` with outer real edge `(u_out, v_out)` admits a `CollaredDrawing` inside any
positively oriented target triangle `Δ(A, B, C)`. -/
theorem collaredDrawing_of_threeConnected {V X : Type u} [Finite V] [Finite X]
    (K : OnePlanarMap V X) (u_out v_out : V) (hout : K.G.Adj (Sum.inl u_out) (Sum.inl v_out))
    (h3 : K.G.IsVertexConnected 3)
    (hkite3 : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x → faceLen K.M d = 3)
    (hnodup_unc : ∀ (x : X) (d : K.G.Dart), d.fst = Sum.inr x →
      ¬ K.G.Adj d.snd ((K.M.rot ^ 2) d).snd)
    (hnodup_cross : ∀ (x₁ x₂ : X) (d₁ d₂ : K.G.Dart),
      d₁.fst = Sum.inr x₁ → d₂.fst = Sum.inr x₂ →
      s(d₁.snd, ((K.M.rot ^ 2) d₁).snd) = s(d₂.snd, ((K.M.rot ^ 2) d₂).snd) → x₁ = x₂)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < planarCross (B - A) (C - A)) :
    Nonempty (CollaredDrawing K u_out v_out A B C) := by
  classical
  -- Step 1: Apply Bekos's Lemma 7 to obtain 3-connected planar map `M_star` on `V' ⊇ V`.
  obtain ⟨V', hfinV', ι, H, M_star, faceDart, hι_inj, h3H, hsub, hlen34, hfD_4, hfD_inj,
    h4_ex, hfD_match⟩ :=
    bekos_lemma7_delete_crossings K h3 hkite3 hnodup_unc hnodup_cross
  let _ : Fintype V' := Fintype.ofFinite V'
  have h2H : H.IsVertexConnected 2 := by
    rw [isVertexConnected_iff] at h3H ⊢
    exact ⟨le_trans (by decide) h3H.1, fun _ hs ↦ h3H.2 (lt_trans hs (by decide))⟩
  have hdeg : ∀ v : V', ∃ w : V', H.Adj v w := fun v ↦ by
    have hconn := h3H.connected (by decide)
    have hcard : 4 ≤ Fintype.card V' := by
      have h4 : 4 ≤ Nat.card V' := h3H.add_one_le_natCard
      rwa [Nat.card_eq_fintype_card] at h4
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V') v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hw rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  have hout_H : H.Adj (ι u_out) (ι v_out) := (hsub u_out v_out).mpr hout
  let d_out : H.Dart := ⟨(ι v_out, ι u_out), hout_H.symm⟩
  -- Step 2: Place `outerCycle M_star d_out` strictly convex CCW inside `Δ(A, B, C)`, plus
  -- outside RAC Bézier curves `c₁, c₂` (Theorem 2) when `faceLen M_star d_out = 4`.
  obtain ⟨ν₀, c_out1, c_out2, t₀_out, hout_conv, hν₀_u, hν₀_v, hpoly_sub, houter4⟩ :=
    threeConn_outer_setup M_star ι u_out v_out h2H hout_H hlen34 hpos
  -- Step 3: Run Tutte's convex embedding on `M_star` with boundary `ν₀`.
  obtain ⟨CD_H, -, hCD_outer, hCD_faces, hCD_ν_eq⟩ := tutte_convexDrawing h3H M_star d_out hout_conv
  have hpart := CD_H.partition hdeg
  have hν_u_out : CD_H.ν (ι u_out) = planarToComplex A := by
    rw [hCD_ν_eq (ι u_out) ((List.mem_reverse).mpr ((mem_faceCycle_iff M_star d_out _).mpr
      ⟨M_star.facePerm d_out, M_star.sameFace_symm ⟨1, by simp⟩, M_star.facePerm_fst d_out⟩)),
      hν₀_u]
  have hν_v_out : CD_H.ν (ι v_out) = planarToComplex B := by
    rw [hCD_ν_eq (ι v_out) ((List.mem_reverse).mpr ((mem_faceCycle_iff M_star d_out _).mpr
      ⟨d_out, M_star.sameFace_refl _, rfl⟩)), hν₀_v]
  have hpoly_outer_eq : polyClosed CD_H.ν CD_H.outer = polyClosed ν₀ (outerCycle M_star d_out) := by
    rw [hCD_outer]; ext z; simp only [mem_polyClosed_iff]
    constructor
    · intro h i; have hi := h i
      rwa [hCD_ν_eq _ (List.getElem_mem _), hCD_ν_eq _ (List.getElem_mem _)] at hi
    · intro h i
      rw [hCD_ν_eq _ (List.getElem_mem _), hCD_ν_eq _ (List.getElem_mem _)]
      exact h i
  have hCD_vert_sub : ∀ z : V', complexToPlanar (CD_H.ν z) ∈ closedTriangle A B C := fun z ↦
    hpoly_sub _ (hpoly_outer_eq ▸ CD_H.verts_in_outer z)
  have hCD_planar := (isPlanarDrawing_iff.mp CD_H.planar)
  have hν_inj : Function.Injective CD_H.ν := hCD_planar.1
  let hpos_def : V → EuclideanSpace ℝ (Fin 2) := fun v ↦ complexToPlanar (CD_H.ν (ι v))
  have hpos_inj : Function.Injective hpos_def := fun u v h ↦
    hι_inj (hν_inj (complexToPlanar_injective h))
  -- Step 4: Build interior 4-face and 3-face data for EVERY `F ∈ CD_H.faces`.
  have hfaces_len : ∀ F ∈ CD_H.faces, F.length = 3 ∨ F.length = 4 := by
    intro F hF; rw [hCD_faces, mem_interiorFaces_iff] at hF
    obtain ⟨q, -, rfl⟩ := hF; rw [faceCycle_length]; exact hlen34 q.out
  let getFace4 : ∀ (F : List V'), F ∈ CD_H.faces → (h4 : F.length = 4) →
      Face4Data CD_H.ν (F[0]'(by omega)) (F[1]'(by omega))
        (F[2]'(by omega)) (F[3]'(by omega)) := fun F hF h4 ↦
    (exists_face4Data (by
      have hEq : [F[0]'(by omega), F[1]'(by omega), F[2]'(by omega), F[3]'(by omega)] = F := by
        apply List.ext_getElem (by simp [h4])
        intro i hi _; have hi4 : i < 4 := by simpa using hi
        interval_cases i <;> rfl
      rw [hEq]; exact CD_H.faces_convex F hF)).some
  let getFace3 : ∀ (F : List V'), F ∈ CD_H.faces → (h3' : F.length = 3) →
      Face3Data CD_H.ν (F[0]'(by omega)) (F[1]'(by omega)) (F[2]'(by omega)) := fun F hF h3' ↦
    (exists_face3Data (by
      have hEq : [F[0]'(by omega), F[1]'(by omega), F[2]'(by omega)] = F := by
        apply List.ext_getElem (by simp [h3'])
        intro i hi _; have hi3 : i < 3 := by simpa using hi
        interval_cases i <;> rfl
      rw [hEq]; exact CD_H.faces_convex F hF)).some
  -- Step 5: Classify every crossed edge `K.realGraph.Adj u v` (`¬ K.G.Adj (inl u) (inl v)`) by its
  -- unique crossing `x : X`, and map it to either the outer 4-face or a unique interior 4-face `F`.
  have hcross_unique_x : ∀ ⦃u v : V⦄,
      (∃ x : X, ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v) →
      ∀ (x₁ x₂ : X) (d₁ d₂ : K.G.Dart),
        d₁.fst = Sum.inr x₁ → d₁.snd = Sum.inl u → ((K.M.rot ^ 2) d₁).snd = Sum.inl v →
        d₂.fst = Sum.inr x₂ → d₂.snd = Sum.inl u → ((K.M.rot ^ 2) d₂).snd = Sum.inl v →
        x₁ = x₂ := fun _ _ _ x₁ x₂ d₁ d₂ hf1 hs1 hr1 hf2 hs2 hr2 ↦
    hnodup_cross x₁ x₂ d₁ d₂ hf1 hf2 (by rw [hs1, hr1, hs2, hr2])
  have hcross_not_unc : ∀ ⦃u v : V⦄ (x : X) (d : K.G.Dart),
      d.fst = Sum.inr x → d.snd = Sum.inl u → ((K.M.rot ^ 2) d).snd = Sum.inl v →
      ¬ K.G.Adj (Sum.inl u) (Sum.inl v) := fun _ _ x d hf hs hr hadj ↦
    hnodup_unc x d hf (by rw [hs, hr]; exact hadj)
  -- Helper: match a crossing `(x, d)` onto ANY 4-dart `dF` in the same face as `faceDart x`!
  have hmatch_dart : ∀ (x : X) (d : K.G.Dart) (u v : V),
      d.fst = Sum.inr x → d.snd = Sum.inl u → ((K.M.rot ^ 2) d).snd = Sum.inl v →
      ∀ (dF : H.Dart), M_star.SameFace (faceDart x) dF →
      ∃ i < 4, ((M_star.facePerm ^ i) dF).fst = ι u ∧
        ((M_star.facePerm ^ ((i + 2) % 4)) dF).fst = ι v := by
    intro x d u v hf hs hr dF hsf
    obtain ⟨j, hj4, hu, hv⟩ := hfD_match x d hf u v hs hr
    obtain ⟨r, hr_len, hr_eq⟩ := (sameFace_iff_exists_pow_lt M_star).mp hsf.symm
    have hdF4 : faceLen M_star dF = 4 := (faceLen_of_sameFace M_star hsf.symm).trans (hfD_4 x)
    refine ⟨(j + r) % 4, Nat.mod_lt _ (by omega), ?_, ?_⟩
    · have hmod := facePerm_pow_mod_faceLen M_star dF (j + r)
      rw [hdF4] at hmod; rw [hmod, pow_add, Perm.mul_apply, hr_eq, hu]
    · have hmod2 : ((j + r) % 4 + 2) % 4 = ((j + 2) % 4 + r) % 4 := by omega
      have hmod3 := facePerm_pow_mod_faceLen M_star dF ((j + 2) % 4 + r)
      rw [hdF4] at hmod3
      rw [hmod2, hmod3, pow_add, Perm.mul_apply, hr_eq, hv]
  -- Helper: define curve for any crossed pair `(u, v)` at `x : X`.
  let crossCurve : ∀ (x : X) (u v : V)
      (_ : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v), CubicBezier := fun x u v hex ↦
    if hsf_out : M_star.SameFace (faceDart x) d_out then
      if ι u = ι u_out then c_out1
      else if ι v = ι u_out then c_out1.reverse
      else if ι u = ι v_out then c_out2
      else c_out2.reverse
    else
      let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
      let F := faceCycle M_star q.out
      have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hsf_out (Quotient.exact h)
      have hF_mem : F ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
      have hF4 : F.length = 4 := by
        rw [faceCycle_length]
        have hsf_q : M_star.SameFace q.out (faceDart x) := Quotient.exact (Quotient.out_eq q)
        exact (faceLen_of_sameFace M_star hsf_q).trans (hfD_4 x)
      let D4 := getFace4 F hF_mem hF4
      if ι u = F[0]'(by omega) then D4.c02
      else if ι v = F[0]'(by omega) then D4.c02.reverse
      else if ι u = F[1]'(by omega) then
        CubicBezier.line (complexToPlanar (CD_H.ν (F[1]'(by omega))))
          (complexToPlanar (CD_H.ν (F[3]'(by omega))))
      else
        CubicBezier.line (complexToPlanar (CD_H.ν (F[3]'(by omega))))
          (complexToPlanar (CD_H.ν (F[1]'(by omega))))
  -- Key specification of `crossCurve`: exact endpoints, symmetry, regularity, simplicity, and
  -- classification as outer (`c_out1`/`c_out2`) or interior (`D4.c02`/`line w₁ w₃`)!
  have hcross_out_cases : ∀ (x : X) (u v : V)
      (hex : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v)
      (hsf : M_star.SameFace (faceDart x) d_out),
      faceLen M_star d_out = 4 ∧
      ((ι u = ι u_out ∧ ι v = ((M_star.facePerm ^ 3) d_out).fst ∧
          crossCurve x u v hex = c_out1) ∨
       (ι u = ((M_star.facePerm ^ 3) d_out).fst ∧ ι v = ι u_out ∧
          crossCurve x u v hex = c_out1.reverse) ∨
       (ι u = ι v_out ∧ ι v = ((M_star.facePerm ^ 2) d_out).fst ∧
          crossCurve x u v hex = c_out2) ∨
       (ι u = ((M_star.facePerm ^ 2) d_out).fst ∧ ι v = ι v_out ∧
          crossCurve x u v hex = c_out2.reverse)) := by
    intro x u v hex hsf
    have h4 : faceLen M_star d_out = 4 := (faceLen_of_sameFace M_star hsf.symm).trans (hfD_4 x)
    refine ⟨h4, ?_⟩
    obtain ⟨d, hf, hs, hr⟩ := hex
    obtain ⟨i, hi4, hu, hv⟩ := hmatch_dart x d u v hf hs hr d_out hsf
    have hnd := (isCycleList_faceCycle h2H M_star d_out).2.1
    rw [faceCycle_four_eq M_star d_out h4] at hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hvu, hv2, hv3⟩, ⟨hu2, hu3⟩, h23, -⟩
    change ι v_out ≠ ι u_out at hvu
    have hd1 : (M_star.facePerm d_out).fst = ι u_out := M_star.facePerm_fst d_out
    have h0 : ((M_star.facePerm ^ 0) d_out).fst = ι v_out := rfl
    have h1 : ((M_star.facePerm ^ 1) d_out).fst = ι u_out := by simpa [pow_one] using hd1
    interval_cases i
    · rw [h0] at hu; simp only [Nat.reduceAdd, Nat.reduceMod] at hv
      have hne1 : ι u ≠ ι u_out := by rw [← hu]; exact hvu
      have hne2 : ι v ≠ ι u_out := by rw [← hv]; exact Ne.symm hu2
      refine Or.inr (Or.inr (Or.inl ⟨hu.symm, hv.symm, ?_⟩))
      dsimp only [crossCurve]
      simp only [hsf, ↓reduceDIte]
      simp only [hne1, ↓reduceIte]
      simp only [hne2, ↓reduceIte]
      simp only [hu.symm, ↓reduceIte]
    · rw [h1] at hu; simp only [Nat.reduceAdd, Nat.reduceMod] at hv
      refine Or.inl ⟨hu.symm, hv.symm, ?_⟩
      dsimp only [crossCurve]
      simp only [hsf, ↓reduceDIte]
      simp only [hu.symm, ↓reduceIte]
    · simp only [Nat.reduceAdd, Nat.reduceMod] at hv; rw [h0] at hv
      have hne1 : ι u ≠ ι u_out := by rw [← hu]; exact Ne.symm hu2
      have hne2 : ι v ≠ ι u_out := by rw [← hv]; exact hvu
      have hne3 : ι u ≠ ι v_out := by rw [← hu]; exact Ne.symm hv2
      refine Or.inr (Or.inr (Or.inr ⟨hu.symm, hv.symm, ?_⟩))
      dsimp only [crossCurve]
      simp only [hsf, ↓reduceDIte]
      simp only [hne1, ↓reduceIte]
      simp only [hne2, ↓reduceIte]
      simp only [hne3, ↓reduceIte]
    · simp only [Nat.reduceAdd, Nat.reduceMod] at hv; rw [h1] at hv
      have hne1 : ι u ≠ ι u_out := by rw [← hu]; exact Ne.symm hu3
      refine Or.inr (Or.inl ⟨hu.symm, hv.symm, ?_⟩)
      dsimp only [crossCurve]
      simp only [hsf, ↓reduceDIte]
      simp only [hne1, ↓reduceIte]
      simp only [hv.symm, ↓reduceIte]
  have hcross_in_cases : ∀ (x : X) (u v : V)
      (hex : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v)
      (hnsf : ¬ M_star.SameFace (faceDart x) d_out),
      let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
      let F := faceCycle M_star q.out
      have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hnsf (Quotient.exact h)
      have hF_mem : F ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
      have hF4 : F.length = 4 := by
        rw [faceCycle_length]
        exact (faceLen_of_sameFace M_star (Quotient.exact (Quotient.out_eq q))).trans (hfD_4 x)
      let D4 := getFace4 F hF_mem hF4
      (ι u = F[0]'(by omega) ∧ ι v = F[2]'(by omega) ∧ crossCurve x u v hex = D4.c02) ∨
      (ι u = F[2]'(by omega) ∧ ι v = F[0]'(by omega) ∧ crossCurve x u v hex = D4.c02.reverse) ∨
      (ι u = F[1]'(by omega) ∧ ι v = F[3]'(by omega) ∧
        crossCurve x u v hex = CubicBezier.line (complexToPlanar (CD_H.ν (F[1]'(by omega))))
          (complexToPlanar (CD_H.ν (F[3]'(by omega))))) ∨
      (ι u = F[3]'(by omega) ∧ ι v = F[1]'(by omega) ∧
        crossCurve x u v hex = CubicBezier.line (complexToPlanar (CD_H.ν (F[3]'(by omega))))
          (complexToPlanar (CD_H.ν (F[1]'(by omega))))) := by
    intro x u v hex hnsf q F hqne hF_mem hF4 D4
    have ⟨d, hf, hs, hr⟩ := hex
    have hsf_q : M_star.SameFace (faceDart x) q.out :=
      (Quotient.exact (Quotient.out_eq q)).symm
    obtain ⟨i, hi4, hu, hv⟩ := hmatch_dart x d u v hf hs hr q.out hsf_q
    have hF_get : ∀ k (hk : k < 4), F[k]'(by omega) = ((M_star.facePerm ^ k) q.out).fst :=
      fun k hk ↦ faceCycle_getElem M_star q.out k (by change k < F.length; omega)
    have hnd := (CD_H.faces_cycle F hF_mem).2.1
    have hne_get : ∀ a b : Fin 4, a ≠ b → F[a.val]'(by omega) ≠ F[b.val]'(by omega) := by
      intro a b hab hEq
      have hinj := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := a.cast hF4.symm) (a₂ := b.cast hF4.symm) hEq
      exact hab (Fin.ext (by simpa using congrArg Fin.val hinj))
    have hcross_eq : crossCurve x u v hex =
        if ι u = F[0]'(by omega) then D4.c02
        else if ι v = F[0]'(by omega) then D4.c02.reverse
        else if ι u = F[1]'(by omega) then
          CubicBezier.line (complexToPlanar (CD_H.ν (F[1]'(by omega))))
            (complexToPlanar (CD_H.ν (F[3]'(by omega))))
        else
          CubicBezier.line (complexToPlanar (CD_H.ν (F[3]'(by omega))))
            (complexToPlanar (CD_H.ν (F[1]'(by omega)))) := by
      dsimp only [crossCurve]; simp only [hnsf, ↓reduceDIte]; rfl
    interval_cases i
    · rw [← hF_get 0 (by omega)] at hu; rw [← hF_get 2 (by omega)] at hv
      refine Or.inl ⟨hu.symm, hv.symm, ?_⟩
      rw [hcross_eq]; simp only [hu.symm, ↓reduceIte]
    · rw [← hF_get 1 (by omega)] at hu; rw [← hF_get 3 (by omega)] at hv
      have h1 : ι u ≠ F[0]'(by omega) := by rw [← hu]; exact hne_get 1 0 (by decide)
      have h2 : ι v ≠ F[0]'(by omega) := by rw [← hv]; exact hne_get 3 0 (by decide)
      refine Or.inr (Or.inr (Or.inl ⟨hu.symm, hv.symm, ?_⟩))
      rw [hcross_eq]
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      simp only [hu.symm, ↓reduceIte]
    · rw [← hF_get 2 (by omega)] at hu; rw [← hF_get 0 (by omega)] at hv
      have h1 : ι u ≠ F[0]'(by omega) := by rw [← hu]; exact hne_get 2 0 (by decide)
      refine Or.inr (Or.inl ⟨hu.symm, hv.symm, ?_⟩)
      rw [hcross_eq]
      simp only [h1, ↓reduceIte]
      simp only [hv.symm, ↓reduceIte]
    · rw [← hF_get 3 (by omega)] at hu; rw [← hF_get 1 (by omega)] at hv
      have h1 : ι u ≠ F[0]'(by omega) := by rw [← hu]; exact hne_get 3 0 (by decide)
      have h2 : ι v ≠ F[0]'(by omega) := by rw [← hv]; exact hne_get 1 0 (by decide)
      have h3 : ι u ≠ F[1]'(by omega) := by rw [← hu]; exact hne_get 3 1 (by decide)
      refine Or.inr (Or.inr (Or.inr ⟨hu.symm, hv.symm, ?_⟩))
      rw [hcross_eq]
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      simp only [h3, ↓reduceIte]
  -- Step 6: Assemble `D : CubicBezierDrawing K.realGraph`!
  let edgeCurve : ∀ ⦃u v : V⦄, K.realGraph.Adj u v → CubicBezier := fun u v h ↦
    if hunc : K.G.Adj (Sum.inl u) (Sum.inl v) then
      CubicBezier.line (hpos_def u) (hpos_def v)
    else
      let hex := ((K.realGraph_adj u v).mp h).resolve_left hunc
      crossCurve hex.choose u v hex.choose_spec
  have hcur_unc : ∀ {u v : V} (h : K.realGraph.Adj u v),
      K.G.Adj (Sum.inl u) (Sum.inl v) →
      edgeCurve h = CubicBezier.line (hpos_def u) (hpos_def v) := fun {u v} h hunc ↦ by
    dsimp only [edgeCurve]; simp only [hunc, ↓reduceDIte]
  have hcur_cross : ∀ {u v : V} (h : K.realGraph.Adj u v) (x : X)
      (hex : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v),
      edgeCurve h = crossCurve x u v hex := by
    intro u v h x hex
    obtain ⟨d, hf, hs, hr⟩ := hex
    have hnunc : ¬ K.G.Adj (Sum.inl u) (Sum.inl v) := hcross_not_unc x d hf hs hr
    dsimp only [edgeCurve]; simp only [hnunc, ↓reduceDIte]
    have hex' := ((K.realGraph_adj u v).mp h).resolve_left hnunc
    obtain ⟨d', hf', hs', hr'⟩ := hex'.choose_spec
    have hx_eq : hex'.choose = x :=
      hcross_unique_x ⟨x, d, hf, hs, hr⟩ hex'.choose x d' d hf' hs' hr' hf hs hr
    cases hx_eq; rfl
  have hrev_line : ∀ p q : EuclideanSpace ℝ (Fin 2),
      (CubicBezier.line p q).reverse = CubicBezier.line q p := fun p q ↦
    CubicBezier.line_reverse p q
  have hcross_symm : ∀ (x : X) (u v : V)
      (hex : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v)
      (hex' : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl v ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl u),
      crossCurve x v u hex' = (crossCurve x u v hex).reverse := by
    intro x u v hex hex'
    by_cases hsf : M_star.SameFace (faceDart x) d_out
    · obtain ⟨h4, hc1⟩ := hcross_out_cases x u v hex hsf
      obtain ⟨-, hc2⟩ := hcross_out_cases x v u hex' hsf
      have hnd := (isCycleList_faceCycle h2H M_star d_out).2.1
      rw [faceCycle_four_eq M_star d_out h4] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hnd with ⟨⟨hvu, hv2, hv3⟩, ⟨hu2, hu3⟩, h23, -⟩
      change ι v_out ≠ ι u_out at hvu
      rcases hc1 with ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ <;>
        rcases hc2 with ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩
      all_goals first
        | (rw [he1, he2]; done)
        | (rw [he1, he2, CubicBezier.reverse_reverse]; done)
        | exact (hu3 (h1.symm.trans k2)).elim
        | exact (hvu (k2.symm.trans h1)).elim
        | exact (hu2 (h1.symm.trans k2)).elim
        | exact (hu3 (k2.symm.trans h1)).elim
        | exact (hv3 (k2.symm.trans h1)).elim
        | exact (h23 (k2.symm.trans h1)).elim
        | exact (hvu (h1.symm.trans k2)).elim
        | exact (hv3 (h1.symm.trans k2)).elim
        | exact (hv2 (h1.symm.trans k2)).elim
        | exact (hu2 (k2.symm.trans h1)).elim
        | exact (hv2 (k2.symm.trans h1)).elim
        | exact (h23 (h1.symm.trans k2)).elim
    · have hc1 := hcross_in_cases x u v hex hsf
      have hc2 := hcross_in_cases x v u hex' hsf
      let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
      let F := faceCycle M_star q.out
      have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hsf (Quotient.exact h)
      have hF_mem : F ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
      have hF4 : F.length = 4 := by
        rw [faceCycle_length]
        exact (faceLen_of_sameFace M_star (Quotient.exact (Quotient.out_eq q))).trans (hfD_4 x)
      have hnd := (CD_H.faces_cycle F hF_mem).2.1
      have hne_get : ∀ a b : Fin 4, a ≠ b → F[a.val]'(by omega) ≠ F[b.val]'(by omega) := by
        intro a b hab hEq
        exact hab (Fin.ext (by
          simpa using congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := a.cast hF4.symm) (a₂ := b.cast hF4.symm) hEq)))
      rcases hc1 with ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ <;>
        rcases hc2 with ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩
      all_goals first
        | (rw [he1, he2]; done)
        | (rw [he1, he2, CubicBezier.reverse_reverse]; done)
        | (rw [he1, he2, hrev_line]; done)
        | exact (hne_get 0 2 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 0 1 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 0 3 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 2 0 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 2 1 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 2 3 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 1 0 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 1 2 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 1 3 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 3 0 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 3 2 (by decide) (h1.symm.trans k2)).elim
        | exact (hne_get 3 1 (by decide) (h1.symm.trans k2)).elim
  have hcross_props : ∀ (x : X) (u v : V)
      (hex : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v),
      (crossCurve x u v hex).p0 = hpos_def u ∧
      (crossCurve x u v hex).p3 = hpos_def v ∧
      (crossCurve x u v hex).IsRegular ∧
      (crossCurve x u v hex).IsSimple ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (crossCurve x u v hex).eval t ∈ closedTriangle A B C) ∧
      ((M_star.SameFace (faceDart x) d_out ∧
          ∀ t ∈ Ioo (0 : ℝ) 1,
            planarToComplex ((crossCurve x u v hex).eval t) ∉ polyClosed CD_H.ν CD_H.outer) ∨
       (¬ M_star.SameFace (faceDart x) d_out ∧
          let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
          ∀ t ∈ Ioo (0 : ℝ) 1,
            planarToComplex ((crossCurve x u v hex).eval t) ∈
              polyOpen CD_H.ν (faceCycle M_star q.out))) := by
    intro x u v hex
    by_cases hsf : M_star.SameFace (faceDart x) d_out
    · obtain ⟨h4, hcases⟩ := hcross_out_cases x u v hex hsf
      obtain ⟨hp10, hp13, hp20, hp23, hr1, hr2, hs1, hs2, ht1, ht2, ho1, ho2, -, -, -⟩ := houter4 h4
      have hν_u' : hpos_def u_out = A := by
        simp only [hpos_def, hν_u_out, complexToPlanar_planarToComplex]
      have hν_v' : hpos_def v_out = B := by
        simp only [hpos_def, hν_v_out, complexToPlanar_planarToComplex]
      have hν3' : CD_H.ν ((M_star.facePerm ^ 3) d_out).fst =
          ν₀ ((M_star.facePerm ^ 3) d_out).fst :=
        hCD_ν_eq _ (by rw [outerCycle_four_eq M_star d_out h4]; simp)
      have hν2' : CD_H.ν ((M_star.facePerm ^ 2) d_out).fst =
          ν₀ ((M_star.facePerm ^ 2) d_out).fst :=
        hCD_ν_eq _ (by rw [outerCycle_four_eq M_star d_out h4]; simp)
      rcases hcases with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
      · rw [he]
        refine ⟨by dsimp only [hpos_def]; rw [hp10, ← hν_u']; dsimp only [hpos_def]; rw [h1],
          by dsimp only [hpos_def]; rw [hp13, h2, hν3'], hr1, hs1, ht1,
          Or.inl ⟨hsf, fun t ht ↦ by rw [hpoly_outer_eq]; exact ho1 t ht⟩⟩
      · rw [he]
        refine ⟨by change c_out1.p3 = _; dsimp only [hpos_def]; rw [hp13, h1, hν3'],
          by change c_out1.p0 = _; dsimp only [hpos_def]; rw [hp10, ← hν_u'];
             dsimp only [hpos_def]; rw [h2],
          hr1.reverse, hs1.reverse,
          fun t ht ↦ by
            rw [CubicBezier.eval_reverse]
            exact ht1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          Or.inl ⟨hsf, fun t ht ↦ by
            rw [CubicBezier.eval_reverse, hpoly_outer_eq]
            exact ho1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩⟩
      · rw [he]
        refine ⟨by dsimp only [hpos_def]; rw [hp20, ← hν_v']; dsimp only [hpos_def]; rw [h1],
          by dsimp only [hpos_def]; rw [hp23, h2, hν2'], hr2, hs2, ht2,
          Or.inl ⟨hsf, fun t ht ↦ by rw [hpoly_outer_eq]; exact ho2 t ht⟩⟩
      · rw [he]
        refine ⟨by change c_out2.p3 = _; dsimp only [hpos_def]; rw [hp23, h1, hν2'],
          by change c_out2.p0 = _; dsimp only [hpos_def]; rw [hp20, ← hν_v'];
             dsimp only [hpos_def]; rw [h2],
          hr2.reverse, hs2.reverse,
          fun t ht ↦ by
            rw [CubicBezier.eval_reverse]
            exact ht2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          Or.inl ⟨hsf, fun t ht ↦ by
            rw [CubicBezier.eval_reverse, hpoly_outer_eq]
            exact ho2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩⟩
    · have hcases := hcross_in_cases x u v hex hsf
      let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
      let F := faceCycle M_star q.out
      have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hsf (Quotient.exact h)
      have hF_mem : F ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
      have hF4 : F.length = 4 := by
        rw [faceCycle_length]
        exact (faceLen_of_sameFace M_star (Quotient.exact (Quotient.out_eq q))).trans (hfD_4 x)
      let D4 := getFace4 F hF_mem hF4
      have hF_list : [F[0]'(by omega), F[1]'(by omega), F[2]'(by omega), F[3]'(by omega)] = F := by
        apply List.ext_getElem (by simp [hF4])
        intro i hi _; have hi4 : i < 4 := by simpa using hi
        interval_cases i <;> rfl
      have hmem_tri : ∀ z : EuclideanSpace ℝ (Fin 2),
          planarToComplex z ∈ polyClosed CD_H.ν F → z ∈ closedTriangle A B C := fun z hz ↦ by
        have h1 := hpoly_sub (planarToComplex z) (hpoly_outer_eq ▸ hpart.1 F hF_mem hz)
        rwa [complexToPlanar_planarToComplex] at h1
      rcases hcases with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
      · rw [he]
        refine ⟨by dsimp only [hpos_def]; rw [D4.c02_p0, h1],
          by dsimp only [hpos_def]; rw [D4.c02_p3, h2],
          D4.c02_reg, D4.c02_simp,
          fun t ht ↦ hmem_tri _ (hF_list ▸ D4.c02_mem_closed t ht),
          Or.inr ⟨hsf, fun t ht ↦ by
            have hm := D4.c02_mem_open t ht; rwa [hF_list] at hm⟩⟩
      · rw [he]
        refine ⟨by change D4.c02.p3 = _; dsimp only [hpos_def]; rw [D4.c02_p3, h1],
          by change D4.c02.p0 = _; dsimp only [hpos_def]; rw [D4.c02_p0, h2],
          D4.c02_reg.reverse, D4.c02_simp.reverse,
          fun t ht ↦ by
            rw [CubicBezier.eval_reverse]
            exact hmem_tri _ (hF_list ▸
              D4.c02_mem_closed (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩),
          Or.inr ⟨hsf, fun t ht ↦ by
            rw [CubicBezier.eval_reverse]
            have hm := D4.c02_mem_open (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            rwa [hF_list] at hm⟩⟩
      · rw [he]
        refine ⟨by simp [hpos_def, h1],
          by simp [hpos_def, h2],
          D4.c13_reg, D4.c13_simp,
          fun t ht ↦ hmem_tri _ (hF_list ▸ D4.c13_mem_closed t ht),
          Or.inr ⟨hsf, fun t ht ↦ by
            have hm := D4.c13_mem_open t ht; rwa [hF_list] at hm⟩⟩
      · rw [he, ← hrev_line]
        refine ⟨by simp [hpos_def, h1],
          by simp [hpos_def, h2],
          D4.c13_reg.reverse, D4.c13_simp.reverse,
          fun t ht ↦ by
            rw [CubicBezier.eval_reverse]
            exact hmem_tri _ (hF_list ▸
              D4.c13_mem_closed (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩),
          Or.inr ⟨hsf, fun t ht ↦ by
            rw [CubicBezier.eval_reverse]
            have hm := D4.c13_mem_open (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
            rwa [hF_list] at hm⟩⟩
  let D : CubicBezierDrawing K.realGraph :=
    { pos := hpos_def
      edgeCurve := edgeCurve
      p0_eq := fun u v h ↦ by
        rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
        · rw [hcur_unc h hunc]; rfl
        · rw [hcur_cross h x ⟨d, hf, hs, hr⟩]; exact (hcross_props x u v ⟨d, hf, hs, hr⟩).1
      p3_eq := fun u v h ↦ by
        rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
        · rw [hcur_unc h hunc]; rfl
        · rw [hcur_cross h x ⟨d, hf, hs, hr⟩]; exact (hcross_props x u v ⟨d, hf, hs, hr⟩).2.1
      symm_curve := fun u v h ↦ by
        rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
        · rw [hcur_unc h hunc, hcur_unc h.symm hunc.symm, hrev_line]
        · have hex' : ∃ d' : K.G.Dart, d'.fst = Sum.inr x ∧ d'.snd = Sum.inl v ∧
              ((K.M.rot ^ 2) d').snd = Sum.inl u :=
            ⟨(K.M.rot ^ 2) d, by rw [pow_two, Perm.mul_apply, K.M.rot_fst, K.M.rot_fst, hf],
              hr, by rw [← Perm.mul_apply, ← pow_add, K.rot_pow_four hf]; exact hs⟩
          rw [hcur_cross h x ⟨d, hf, hs, hr⟩, hcur_cross h.symm x hex']
          exact hcross_symm x u v ⟨d, hf, hs, hr⟩ hex' }
  -- Step 7: Pairwise edge-crossing analysis (uncrossed edges never cross anything; two distinct
  -- crossed edges cross iff they belong to the same crossing `x`, and then uniquely & at 90°!).
  have hunc_open_mem : ∀ {u v : V} (h : K.G.Adj (Sum.inl u) (Sum.inl v)) (t : ℝ),
      t ∈ Ioo (0 : ℝ) 1 →
      planarToComplex ((CubicBezier.line (hpos_def u) (hpos_def v)).eval t) ∈
        openSegment ℝ (CD_H.ν (ι u)) (CD_H.ν (ι v)) := fun {u v} _ t ht ↦ by
    rw [CubicBezier.eval_line, planarToComplex_add, planarToComplex_smul, planarToComplex_smul]
    simp only [hpos_def, planarToComplex_complexToPlanar]
    exact ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, rfl⟩
  have hunc_in_outer : ∀ {u v : V} (h : K.G.Adj (Sum.inl u) (Sum.inl v)) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 →
      planarToComplex ((CubicBezier.line (hpos_def u) (hpos_def v)).eval t) ∈
        polyClosed CD_H.ν CD_H.outer := fun {u v} _ t ht ↦ by
    rw [CubicBezier.eval_line, planarToComplex_add, planarToComplex_smul, planarToComplex_smul]
    simp only [hpos_def, planarToComplex_complexToPlanar]
    exact convex_polyClosed CD_H.ν CD_H.outer (CD_H.verts_in_outer (ι u))
      (CD_H.verts_in_outer (ι v)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hunc_no_cross : ∀ ⦃u v c d : V⦄ (h : K.G.Adj (Sum.inl u) (Sum.inl v))
      (h' : K.realGraph.Adj c d), s(u, v) ≠ s(c, d) →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve ((K.realGraph_adj u v).mpr (Or.inl h))).eval t₁ ≠
          (D.edgeCurve h').eval t₂ := by
    intro u v c d h h' hne t₁ ht₁ t₂ ht₂ hEq
    change (edgeCurve ((K.realGraph_adj u v).mpr (Or.inl h))).eval t₁ =
      (edgeCurve h').eval t₂ at hEq
    rw [hcur_unc ((K.realGraph_adj u v).mpr (Or.inl h)) h] at hEq
    have hH1 : H.Adj (ι u) (ι v) := (hsub u v).mpr h
    have hm1 := hunc_open_mem h t₁ ht₁
    rcases (K.realGraph_adj c d).mp h' with hunc2 | ⟨x, dx, hfx, hsx, hrx⟩
    · rw [hcur_unc h' hunc2] at hEq
      have hH2 : H.Adj (ι c) (ι d) := (hsub c d).mpr hunc2
      have hm2 := hunc_open_mem hunc2 t₂ ht₂
      have hneH : s(ι u, ι v) ≠ s(ι c, ι d) := fun h0 ↦ hne (by
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hι_inj h1, hι_inj h2]
        · rw [hι_inj h1, hι_inj h2, Sym2.eq_swap])
      have hdisj := hCD_planar.2.2.2.2 hH1 hH2 hneH
      rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment] at hdisj
      exact Set.disjoint_left.mp hdisj hm1 (congrArg planarToComplex hEq ▸ hm2)
    · rw [hcur_cross h' x ⟨dx, hfx, hsx, hrx⟩] at hEq
      rcases (hcross_props x c d ⟨dx, hfx, hsx, hrx⟩).2.2.2.2.2 with ⟨_, hout'⟩ | ⟨hnsf, hin'⟩
      · exact hout' t₂ ht₂ (congrArg planarToComplex hEq ▸ hunc_in_outer h t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
      · let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
        have hqne : q ≠ Quotient.mk _ d_out := fun h0 ↦ hnsf (Quotient.exact h0)
        have hF_mem : faceCycle M_star q.out ∈ CD_H.faces := by
          rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
        exact Set.disjoint_left.mp (CD_H.edge_openSegment_disjoint_polyOpen hdeg hF_mem hH1)
          hm1 (congrArg planarToComplex hEq ▸ hin' t₂ ht₂)
  -- Two crossed edges at DIFFERENT crossings `x₁ ≠ x₂` never intersect on `(0, 1)`!
  have hcross_diff_x_disj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (x₁ x₂ : X)
      (hex1 : ∃ d : K.G.Dart, d.fst = Sum.inr x₁ ∧ d.snd = Sum.inl u₁ ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v₁)
      (hex2 : ∃ d : K.G.Dart, d.fst = Sum.inr x₂ ∧ d.snd = Sum.inl u₂ ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v₂),
      x₁ ≠ x₂ → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (crossCurve x₁ u₁ v₁ hex1).eval t₁ ≠ (crossCurve x₂ u₂ v₂ hex2).eval t₂ := by
    intro u₁ v₁ u₂ v₂ x₁ x₂ hex1 hex2 hne t₁ ht₁ t₂ ht₂ hEq
    rcases (hcross_props x₁ u₁ v₁ hex1).2.2.2.2.2 with ⟨hsf1, hout1⟩ | ⟨hnsf1, hin1⟩ <;>
    rcases (hcross_props x₂ u₂ v₂ hex2).2.2.2.2.2 with ⟨hsf2, hout2⟩ | ⟨hnsf2, hin2⟩
    · exact hne (hfD_inj x₁ x₂ (M_star.sameFace_trans hsf1 hsf2.symm))
    · let q₂ : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x₂)
      have hF₂ : faceCycle M_star q₂.out ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]
        exact ⟨q₂, fun h0 ↦ hnsf2 (Quotient.exact h0), rfl⟩
      have hcl2 : planarToComplex ((crossCurve x₂ u₂ v₂ hex2).eval t₂) ∈
          polyClosed CD_H.ν CD_H.outer :=
        hpart.1 _ hF₂ (polyOpen_subset_polyClosed _ _ (hin2 t₂ ht₂))
      exact hout1 t₁ ht₁ (congrArg planarToComplex hEq ▸ hcl2)
    · let q₁ : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x₁)
      have hF₁ : faceCycle M_star q₁.out ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]
        exact ⟨q₁, fun h0 ↦ hnsf1 (Quotient.exact h0), rfl⟩
      have hcl1 : planarToComplex ((crossCurve x₁ u₁ v₁ hex1).eval t₁) ∈
          polyClosed CD_H.ν CD_H.outer :=
        hpart.1 _ hF₁ (polyOpen_subset_polyClosed _ _ (hin1 t₁ ht₁))
      exact hout2 t₂ ht₂ (congrArg planarToComplex hEq.symm ▸ hcl1)
    · let q₁ : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x₁)
      let q₂ : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x₂)
      have hF₁ : faceCycle M_star q₁.out ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]
        exact ⟨q₁, fun h0 ↦ hnsf1 (Quotient.exact h0), rfl⟩
      have hF₂ : faceCycle M_star q₂.out ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]
        exact ⟨q₂, fun h0 ↦ hnsf2 (Quotient.exact h0), rfl⟩
      have hF_ne : faceCycle M_star q₁.out ≠ faceCycle M_star q₂.out := fun hEqF ↦ hne (by
        have hq : q₁ = q₂ := by
          have hd_mem : q₁.out.fst ∈ faceCycle M_star q₂.out := by
            rw [← hEqF, mem_faceCycle_iff]; exact ⟨q₁.out, M_star.sameFace_refl _, rfl⟩
          have hdir : hasDirEdge (faceCycle M_star q₂.out) q₁.out.fst q₁.out.snd := by
            rw [← hEqF, hasDirEdge_faceCycle_iff]; exact ⟨q₁.out, M_star.sameFace_refl _, rfl, rfl⟩
          obtain ⟨e, hsf_e, hf_e, hs_e⟩ := (hasDirEdge_faceCycle_iff M_star q₂.out _ _).mp hdir
          have heq_d : e = q₁.out := Dart.ext _ _ (Prod.ext hf_e hs_e)
          rw [heq_d] at hsf_e
          exact (Quotient.out_eq q₁).symm.trans ((Quotient.sound hsf_e).trans (Quotient.out_eq q₂))
        exact hfD_inj x₁ x₂ (Quotient.exact hq))
      exact Set.disjoint_left.mp (hpart.2.1 _ hF₁ _ hF₂ hF_ne)
        (hin1 t₁ ht₁) (congrArg planarToComplex hEq ▸ hin2 t₂ ht₂)
  -- Two distinct crossed edges at the SAME crossing `x` have disjoint endpoints, unique crossing
  -- point, and cross at a right angle!
  have hcross_same_x : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (x : X)
      (hex1 : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u₁ ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v₁)
      (hex2 : ∃ d : K.G.Dart, d.fst = Sum.inr x ∧ d.snd = Sum.inl u₂ ∧
        ((K.M.rot ^ 2) d).snd = Sum.inl v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      (¬ ∃ w, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂)) ∧
      (∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (crossCurve x u₁ v₁ hex1).eval t₁ = (crossCurve x u₂ v₂ hex2).eval t₂ →
        CubicBezier.CrossAtRightAngle (crossCurve x u₁ v₁ hex1) (crossCurve x u₂ v₂ hex2) t₁ t₂) ∧
      (∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
        (crossCurve x u₁ v₁ hex1).eval t₁ = (crossCurve x u₂ v₂ hex2).eval t₂ →
        (crossCurve x u₁ v₁ hex1).eval s₁ = (crossCurve x u₂ v₂ hex2).eval s₂ →
        (crossCurve x u₁ v₁ hex1).eval t₁ = (crossCurve x u₁ v₁ hex1).eval s₁) := by
    intro u₁ v₁ u₂ v₂ x hex1 hex2 hne
    -- Common helper for unique crossing point & right angle of two curves `(cA, cB)` or reverses!
    have hrac_uniq_pair := rac_unique_of_orientations
    have hrac_symm : ∀ {cA cB : CubicBezier} {ta tb : ℝ},
        CubicBezier.CrossAtRightAngle cA cB ta tb → CubicBezier.CrossAtRightAngle cB cA tb ta :=
      fun h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, by rw [real_inner_comm]; exact h.2.2.2⟩
    by_cases hsf : M_star.SameFace (faceDart x) d_out
    · obtain ⟨h4, hc1⟩ := hcross_out_cases x u₁ v₁ hex1 hsf
      obtain ⟨-, hc2⟩ := hcross_out_cases x u₂ v₂ hex2 hsf
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrac, huniq⟩ := houter4 h4
      have hnd := (isCycleList_faceCycle h2H M_star d_out).2.1
      rw [faceCycle_four_eq M_star d_out h4] at hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hnd with ⟨⟨hvu, hv2, hv3⟩, ⟨hu2, hu3⟩, h23, -⟩
      change ι v_out ≠ ι u_out at hvu
      have hne_s : s(ι u₁, ι v₁) ≠ s(ι u₂, ι v₂) := fun h0 ↦ hne (by
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hι_inj h1, hι_inj h2]
        · rw [hι_inj h1, hι_inj h2, Sym2.eq_swap])
      have hno_sh : ∀ {a b c d : V'}, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
          ι u₁ = a → ι v₁ = b → ι u₂ = c → ι v₂ = d →
          ¬ ∃ w, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂) := fun hac had hbc hbd h1 h2 k1 k2 ⟨w, hw1, hw2⟩ ↦ by
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h0 | h0
        · exact hac (h1.symm.trans (congrArg ι h0 |>.trans k1))
        · exact had (h1.symm.trans (congrArg ι h0 |>.trans k2))
        · exact hbc (h2.symm.trans (congrArg ι h0 |>.trans k1))
        · exact hbd (h2.symm.trans (congrArg ι h0 |>.trans k2))
      rcases hc1 with ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ <;>
        rcases hc2 with ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩
      all_goals
        try (exfalso; apply hne_s; rw [h1, h2, k1, k2]; done)
        try (exfalso; apply hne_s; rw [h1, h2, k1, k2, Sym2.eq_swap]; done)
      · refine ⟨hno_sh (Ne.symm hvu) hu2 (Ne.symm hv3) (Ne.symm h23) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [↓reduceIte] using
          hrac_uniq_pair c_out1 c_out2 t₀_out t₀_out hrac huniq true true
      · refine ⟨hno_sh hu2 (Ne.symm hvu) (Ne.symm h23) (Ne.symm hv3) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair c_out1 c_out2 t₀_out t₀_out hrac huniq true false
      · refine ⟨hno_sh (Ne.symm hv3) (Ne.symm h23) (Ne.symm hvu) hu2 h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair c_out1 c_out2 t₀_out t₀_out hrac huniq false true
      · refine ⟨hno_sh (Ne.symm h23) (Ne.symm hv3) hu2 (Ne.symm hvu) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair c_out1 c_out2 t₀_out t₀_out hrac huniq false false
      · refine ⟨hno_sh hvu hv3 (Ne.symm hu2) h23 h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [↓reduceIte] using hrac_uniq_pair c_out2 c_out1 t₀_out t₀_out (hrac_symm hrac)
          (fun t ht s hs hEq ↦ (huniq s hs t ht hEq.symm).symm) true true
      · refine ⟨hno_sh hv3 hvu h23 (Ne.symm hu2) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair c_out2 c_out1 t₀_out t₀_out (hrac_symm hrac)
            (fun t ht s hs hEq ↦ (huniq s hs t ht hEq.symm).symm) true false
      · refine ⟨hno_sh (Ne.symm hu2) h23 hvu hv3 h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair c_out2 c_out1 t₀_out t₀_out (hrac_symm hrac)
            (fun t ht s hs hEq ↦ (huniq s hs t ht hEq.symm).symm) false true
      · refine ⟨hno_sh h23 (Ne.symm hu2) hv3 hvu h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair c_out2 c_out1 t₀_out t₀_out (hrac_symm hrac)
            (fun t ht s hs hEq ↦ (huniq s hs t ht hEq.symm).symm) false false
    · have hc1 := hcross_in_cases x u₁ v₁ hex1 hsf
      have hc2 := hcross_in_cases x u₂ v₂ hex2 hsf
      let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
      let F := faceCycle M_star q.out
      have hqne : q ≠ Quotient.mk _ d_out := fun h ↦ hsf (Quotient.exact h)
      have hF_mem : F ∈ CD_H.faces := by
        rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
      have hF4 : F.length = 4 := by
        rw [faceCycle_length]
        exact (faceLen_of_sameFace M_star (Quotient.exact (Quotient.out_eq q))).trans (hfD_4 x)
      let D4 := getFace4 F hF_mem hF4
      let l13 := CubicBezier.line (complexToPlanar (CD_H.ν (F[1]'(by omega))))
        (complexToPlanar (CD_H.ν (F[3]'(by omega))))
      have hnd := (CD_H.faces_cycle F hF_mem).2.1
      have hne_get : ∀ a b : Fin 4, a ≠ b → F[a.val]'(by omega) ≠ F[b.val]'(by omega) := by
        intro a b hab hEq
        exact hab (Fin.ext (by
          simpa using congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := a.cast hF4.symm) (a₂ := b.cast hF4.symm) hEq)))
      have hne_s : s(ι u₁, ι v₁) ≠ s(ι u₂, ι v₂) := fun h0 ↦ hne (by
        rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hι_inj h1, hι_inj h2]
        · rw [hι_inj h1, hι_inj h2, Sym2.eq_swap])
      have hno_sh : ∀ {a b c d : Fin 4}, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
          ι u₁ = F[a.val]'(by omega) → ι v₁ = F[b.val]'(by omega) →
          ι u₂ = F[c.val]'(by omega) → ι v₂ = F[d.val]'(by omega) →
          ¬ ∃ w, w ∈ s(u₁, v₁) ∧ w ∈ s(u₂, v₂) := fun hac had hbc hbd h1 h2 k1 k2 ⟨w, hw1, hw2⟩ ↦ by
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h0 | h0
        · exact hne_get _ _ hac (h1.symm.trans (congrArg ι h0 |>.trans k1))
        · exact hne_get _ _ had (h1.symm.trans (congrArg ι h0 |>.trans k2))
        · exact hne_get _ _ hbc (h2.symm.trans (congrArg ι h0 |>.trans k1))
        · exact hne_get _ _ hbd (h2.symm.trans (congrArg ι h0 |>.trans k2))
      rcases hc1 with ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ | ⟨h1, h2, he1⟩ <;>
        rcases hc2 with ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩ | ⟨k1, k2, he2⟩
      all_goals
        try (exfalso; apply hne_s; rw [h1, h2, k1, k2]; done)
        try (exfalso; apply hne_s; rw [h1, h2, k1, k2, Sym2.eq_swap]; done)
      · refine ⟨hno_sh (a := 0) (b := 2) (c := 1) (d := 3) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [↓reduceIte] using hrac_uniq_pair D4.c02 l13 D4.t₀ D4.s₀ D4.rac D4.uniq true true
      · refine ⟨hno_sh (a := 0) (b := 2) (c := 3) (d := 1) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2, ← hrev_line]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair D4.c02 l13 D4.t₀ D4.s₀ D4.rac D4.uniq true false
      · refine ⟨hno_sh (a := 2) (b := 0) (c := 1) (d := 3) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair D4.c02 l13 D4.t₀ D4.s₀ D4.rac D4.uniq false true
      · refine ⟨hno_sh (a := 2) (b := 0) (c := 3) (d := 1) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2, ← hrev_line]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair D4.c02 l13 D4.t₀ D4.s₀ D4.rac D4.uniq false false
      · refine ⟨hno_sh (a := 1) (b := 3) (c := 0) (d := 2) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [↓reduceIte] using hrac_uniq_pair l13 D4.c02 D4.s₀ D4.t₀ (hrac_symm D4.rac)
          (fun t ht s hs hEq ↦ (D4.uniq s hs t ht hEq.symm).symm) true true
      · refine ⟨hno_sh (a := 1) (b := 3) (c := 2) (d := 0) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair l13 D4.c02 D4.s₀ D4.t₀ (hrac_symm D4.rac)
            (fun t ht s hs hEq ↦ (D4.uniq s hs t ht hEq.symm).symm) true false
      · refine ⟨hno_sh (a := 3) (b := 1) (c := 0) (d := 2) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2, ← hrev_line]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair l13 D4.c02 D4.s₀ D4.t₀ (hrac_symm D4.rac)
            (fun t ht s hs hEq ↦ (D4.uniq s hs t ht hEq.symm).symm) false true
      · refine ⟨hno_sh (a := 3) (b := 1) (c := 2) (d := 0) (by decide) (by decide)
          (by decide) (by decide) h1 h2 k1 k2, ?_⟩
        rw [he1, he2, ← hrev_line]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          hrac_uniq_pair l13 D4.c02 D4.s₀ D4.t₀ (hrac_symm D4.rac)
            (fun t ht s hs hEq ↦ (D4.uniq s hs t ht hEq.symm).symm) false false
  -- Step 8: Prove `D.IsOnePlanar`!
  have h1p : D.IsOnePlanar := isOnePlanar_of_at_most_one_crossing D hpos_inj
    (fun u v h ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
      · change (edgeCurve h).IsSimple; rw [hcur_unc h hunc]
        exact CubicBezier.isSimple_line (hpos_inj.ne h.ne)
      · change (edgeCurve h).IsSimple; rw [hcur_cross h x ⟨d, hf, hs, hr⟩]
        exact (hcross_props x u v ⟨d, hf, hs, hr⟩).2.2.2.1)
    (fun u v h w t ht hEq ↦ by
      change (edgeCurve h).eval t = hpos_def w at hEq
      rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
      · rw [hcur_unc h hunc] at hEq
        have hm := hunc_open_mem hunc t ht
        rw [hEq] at hm; dsimp only [hpos_def] at hm; rw [planarToComplex_complexToPlanar] at hm
        have hno := hCD_planar.2.2.2.1 ((hsub u v).mpr hunc) (ι w)
        rw [segment_image_Ioo_eq_openSegment] at hno; exact hno hm
      · rw [hcur_cross h x ⟨d, hf, hs, hr⟩] at hEq
        rcases (hcross_props x u v ⟨d, hf, hs, hr⟩).2.2.2.2.2 with ⟨_, hout'⟩ | ⟨hnsf, hin'⟩
        · have hm := hout' t ht
          rw [hEq] at hm; dsimp only [hpos_def] at hm; rw [planarToComplex_complexToPlanar] at hm
          exact hm (CD_H.verts_in_outer (ι w))
        · let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
          have hF_mem : faceCycle M_star q.out ∈ CD_H.faces := by
            rw [hCD_faces, mem_interiorFaces_iff]
            exact ⟨q, fun h0 ↦ hnsf (Quotient.exact h0), rfl⟩
          have hm := hin' t ht
          rw [hEq] at hm; dsimp only [hpos_def] at hm; rw [planarToComplex_complexToPlanar] at hm
          exact hpart.2.2.1 _ hF_mem (ι w) hm)
    (fun u v u' v' h h' hne hsh t₁ ht₁ t₂ ht₂ hEq ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc1 | ⟨x₁, d₁, hf1, hs1, hr1⟩
      · exact hunc_no_cross hunc1 h' hne t₁ ht₁ t₂ ht₂ hEq
      · rcases (K.realGraph_adj u' v').mp h' with hunc2 | ⟨x₂, d₂, hf2, hs2, hr2⟩
        · exact hunc_no_cross hunc2 h hne.symm t₂ ht₂ t₁ ht₁ hEq.symm
        · change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq
          rw [hcur_cross h x₁ ⟨d₁, hf1, hs1, hr1⟩, hcur_cross h' x₂ ⟨d₂, hf2, hs2, hr2⟩] at hEq
          by_cases hx : x₁ = x₂
          · subst hx
            exact (hcross_same_x x₁ ⟨d₁, hf1, hs1, hr1⟩ ⟨d₂, hf2, hs2, hr2⟩ hne).1 hsh
          · exact hcross_diff_x_disj x₁ x₂ ⟨d₁, hf1, hs1, hr1⟩ ⟨d₂, hf2, hs2, hr2⟩
              hx t₁ ht₁ t₂ ht₂ hEq)
    (fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2 ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc1 | ⟨x₁, d₁, hf1, hs1, hr1⟩
      · exact (hunc_no_cross hunc1 h' hne t₁ ht₁ t₂ ht₂ hEq1).elim
      · rcases (K.realGraph_adj u' v').mp h' with hunc2 | ⟨x₂, d₂, hf2, hs2, hr2⟩
        · exact (hunc_no_cross hunc2 h hne.symm t₂ ht₂ t₁ ht₁ hEq1.symm).elim
        · change (edgeCurve h).eval t₁ = (edgeCurve h).eval s₁
          change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq1
          change (edgeCurve h).eval s₁ = (edgeCurve h').eval s₂ at hEq2
          rw [hcur_cross h x₁ ⟨d₁, hf1, hs1, hr1⟩] at hEq1 hEq2 ⊢
          rw [hcur_cross h' x₂ ⟨d₂, hf2, hs2, hr2⟩] at hEq1 hEq2
          by_cases hx : x₁ = x₂
          · subst hx
            exact (hcross_same_x x₁ ⟨d₁, hf1, hs1, hr1⟩ ⟨d₂, hf2, hs2, hr2⟩ hne).2.2
              t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2
          · exact (hcross_diff_x_disj x₁ x₂ ⟨d₁, hf1, hs1, hr1⟩ ⟨d₂, hf2, hs2, hr2⟩
              hx t₁ ht₁ t₂ ht₂ hEq1).elim)
    (fun u v u₁ v₁ u₂ v₂ h h₁ h₂ hne1 hne2 ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩ ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs', hr⟩
      · exact (hunc_no_cross hunc h₁ hne1 t ht t₁ ht₁ hEq1).elim
      · rcases (K.realGraph_adj u₁ v₁).mp h₁ with hunc1 | ⟨x₁, d₁, hf1, hs1, hr1⟩
        · exact (hunc_no_cross hunc1 h hne1.symm t₁ ht₁ t ht hEq1.symm).elim
        · rcases (K.realGraph_adj u₂ v₂).mp h₂ with hunc2 | ⟨x₂, d₂, hf2, hs2, hr2⟩
          · exact (hunc_no_cross hunc2 h hne2.symm t₂ ht₂ s hs hEq2.symm).elim
          · change (edgeCurve h).eval t = (edgeCurve h₁).eval t₁ at hEq1
            change (edgeCurve h).eval s = (edgeCurve h₂).eval t₂ at hEq2
            rw [hcur_cross h x ⟨d, hf, hs', hr⟩, hcur_cross h₁ x₁ ⟨d₁, hf1, hs1, hr1⟩] at hEq1
            rw [hcur_cross h x ⟨d, hf, hs', hr⟩, hcur_cross h₂ x₂ ⟨d₂, hf2, hs2, hr2⟩] at hEq2
            have hx1 : x = x₁ := by
              by_contra hne'
              exact hcross_diff_x_disj x x₁ ⟨d, hf, hs', hr⟩ ⟨d₁, hf1, hs1, hr1⟩
                hne' t ht t₁ ht₁ hEq1
            have hx2 : x = x₂ := by
              by_contra hne'
              exact hcross_diff_x_disj x x₂ ⟨d, hf, hs', hr⟩ ⟨d₂, hf2, hs2, hr2⟩
                hne' s hs t₂ ht₂ hEq2
            subst hx1; subst hx2
            -- `s(u₁, v₁)` and `s(u₂, v₂)` are both opposite pairs at crossing `x` distinct from
            -- `s(u, v)`, so they must be equal (since `x` has only 2 opposite pairs)!
            have hpair_x : ∀ (a b : V) (da : K.G.Dart),
                da.fst = Sum.inr x → da.snd = Sum.inl a → ((K.M.rot ^ 2) da).snd = Sum.inl b →
                s(a, b) = s(u, v) ∨ s(a, b) = s(u₁, v₁) := by
              intro a b da hfa hsa hra
              obtain ⟨k, hk4, hk⟩ := K.exists_rot_pow_lt_four (d := d) (d' := da) hf hfa
              obtain ⟨k₁, hk14, hk₁⟩ := K.exists_rot_pow_lt_four (d := d) (d' := d₁) hf hf1
              have hrot_fst : ∀ r : ℕ, ((K.M.rot ^ r) d).fst = Sum.inr x := fun r ↦ by
                induction r with
                | zero => exact hf
                | succ n ih => rw [pow_succ', Perm.mul_apply, K.M.rot_fst, ih]
              have hk1_odd : k₁ = 1 ∨ k₁ = 3 := by
                have hc : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3 := by omega
                rcases hc with rfl | rfl | rfl | rfl
                · rw [pow_zero, Perm.one_apply] at hk₁
                  have hu_eq : u = u₁ := Sum.inl.inj (hs'.symm.trans (by rw [hk₁]; exact hs1))
                  have hv_eq : v = v₁ := Sum.inl.inj (hr.symm.trans (by rw [hk₁]; exact hr1))
                  exact (hne1 (by rw [hu_eq, hv_eq])).elim
                · exact Or.inl rfl
                · exfalso
                  have h22 : (K.M.rot ^ 2) d₁ = d := by
                    rw [← hk₁, ← Perm.mul_apply, ← pow_add]; exact K.rot_pow_four hf
                  have hv_eq : v = u₁ := Sum.inl.inj (hr.symm.trans (by rw [hk₁]; exact hs1))
                  have hu_eq : u = v₁ := Sum.inl.inj (hs'.symm.trans (by rw [← h22]; exact hr1))
                  exact hne1 (by rw [hu_eq, hv_eq, Sym2.eq_swap])
                · exact Or.inr rfl
              have hsame_pair : ∀ (r₁ r₂ : ℕ), r₁ < 4 → r₂ < 4 →
                  (r₁ = r₂ ∨ r₁ + 2 = r₂ ∨ r₂ + 2 = r₁) →
                  ∀ (e₁ e₂ : K.G.Dart) (a₁ b₁ a₂ b₂ : V),
                    (K.M.rot ^ r₁) d = e₁ → (K.M.rot ^ r₂) d = e₂ →
                    e₁.snd = Sum.inl a₁ → ((K.M.rot ^ 2) e₁).snd = Sum.inl b₁ →
                    e₂.snd = Sum.inl a₂ → ((K.M.rot ^ 2) e₂).snd = Sum.inl b₂ →
                    s(a₁, b₁) = s(a₂, b₂) := by
                intro r₁ r₂ _ _ hrel e₁ e₂ a₁ b₁ a₂ b₂ he₁ he₂ h1s h1r h2s h2r
                rcases hrel with rfl | rfl | rfl
                · have hdeq : e₁ = e₂ := he₁.symm.trans he₂
                  rw [Sum.inl.inj (h1s.symm.trans (hdeq ▸ h2s)),
                    Sum.inl.inj (h1r.symm.trans (hdeq ▸ h2r))]
                · have h1 : (K.M.rot ^ 2) e₁ = e₂ := by
                    rw [← he₁, ← he₂, ← Perm.mul_apply, ← pow_add, add_comm]
                  have h2 : (K.M.rot ^ 2) e₂ = e₁ := by
                    rw [← h1, ← Perm.mul_apply, ← pow_add]
                    exact K.rot_pow_four (he₁ ▸ hrot_fst r₁)
                  rw [Sum.inl.inj (h1r.symm.trans (h1 ▸ h2s)),
                    Sum.inl.inj (h1s.symm.trans (h2 ▸ h2r)), Sym2.eq_swap]
                · have h1 : (K.M.rot ^ 2) e₂ = e₁ := by
                    rw [← he₁, ← he₂, ← Perm.mul_apply, ← pow_add, add_comm]
                  have h2 : (K.M.rot ^ 2) e₁ = e₂ := by
                    rw [← h1, ← Perm.mul_apply, ← pow_add]
                    exact K.rot_pow_four (he₂ ▸ hrot_fst r₂)
                  rw [Sum.inl.inj (h1s.symm.trans (h1 ▸ h2r)),
                    Sum.inl.inj (h1r.symm.trans (h2 ▸ h2s)), Sym2.eq_swap]
              have hk_cases : k = 0 ∨ k = 2 ∨ k = 1 ∨ k = 3 := by omega
              rcases hk_cases with rfl | rfl | rfl | rfl
              · exact Or.inl (hsame_pair 0 0 (by omega) (by omega) (Or.inl rfl) da d a b u v
                  hk rfl hsa hra hs' hr)
              · exact Or.inl (hsame_pair 2 0 (by omega) (by omega) (Or.inr (Or.inr rfl))
                  da d a b u v hk rfl hsa hra hs' hr)
              · rcases hk1_odd with rfl | rfl
                · exact Or.inr (hsame_pair 1 1 (by omega) (by omega) (Or.inl rfl) da d₁ a b u₁ v₁
                    hk hk₁ hsa hra hs1 hr1)
                · exact Or.inr (hsame_pair 1 3 (by omega) (by omega) (Or.inr (Or.inl rfl))
                    da d₁ a b u₁ v₁ hk hk₁ hsa hra hs1 hr1)
              · rcases hk1_odd with rfl | rfl
                · exact Or.inr (hsame_pair 3 1 (by omega) (by omega) (Or.inr (Or.inr rfl))
                    da d₁ a b u₁ v₁ hk hk₁ hsa hra hs1 hr1)
                · exact Or.inr (hsame_pair 3 3 (by omega) (by omega) (Or.inl rfl) da d₁ a b u₁ v₁
                    hk hk₁ hsa hra hs1 hr1)
            exact ((hpair_x u₂ v₂ d₂ hf2 hs2 hr2).resolve_left hne2.symm).symm)
  -- Step 9: Assign an interior collar to EVERY uncrossed real edge `e = s(u, v)`!
  have hex_inc_face : ∀ (e : Sym2 V),
      (∃ u v : V, e = s(u, v) ∧ K.G.Adj (Sum.inl u) (Sum.inl v)) →
      ∃ (F : List V') (k : ℕ), F ∈ CD_H.faces ∧ ∃ hk : k < F.length,
        e.map ι = s(F[k]'hk, F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))) := by
    rintro e ⟨u, v, rfl, huv⟩
    have hH : H.Adj (ι u) (ι v) := (hsub u v).mpr huv
    have hdir_ex : ∃ F ∈ CD_H.faces, hasDirEdge F (ι u) (ι v) ∨ hasDirEdge F (ι v) (ι u) := by
      by_cases h1 : hasDirEdge CD_H.outer (ι u) (ι v)
      · obtain ⟨⟨F, ⟨hF, hd⟩, -⟩, -⟩ := CD_H.inc_outer (ι u) (ι v) h1
        exact ⟨F, hF, Or.inl hd⟩
      · by_cases h2 : hasDirEdge CD_H.outer (ι v) (ι u)
        · obtain ⟨⟨F, ⟨hF, hd⟩, -⟩, -⟩ := CD_H.inc_outer (ι v) (ι u) h2
          exact ⟨F, hF, Or.inr hd⟩
        · obtain ⟨⟨F, ⟨hF, hd⟩, -⟩, -⟩ := CD_H.inc_inner (ι u) (ι v) hH h1 h2
          exact ⟨F, hF, Or.inl hd⟩
    obtain ⟨F, hF, hdir⟩ := hdir_ex
    rcases hdir with ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩
    · exact ⟨F, k, hF, hk, by change s(ι u, ι v) = _; rw [h1, h2]⟩
    · exact ⟨F, k, hF, hk, by change s(ι u, ι v) = _; rw [h1, h2, Sym2.eq_swap]⟩
  -- Extract collar apex and all geometric properties for any `(F, k)` with `F ∈ CD_H.faces`!
  let faceEdgeApex : ∀ (F : List V'), F ∈ CD_H.faces → ∀ k < F.length, EuclideanSpace ℝ (Fin 2) :=
    fun F hF k hk ↦
      if h3' : F.length = 3 then (getFace3 F hF h3').M
      else
        have h4 : F.length = 4 := (hfaces_len F hF).resolve_left h3'
        (getFace4 F hF h4).apex ⟨k, by omega⟩
  have hfaceEdge_props : ∀ (F : List V') (hF : F ∈ CD_H.faces) (k : ℕ) (hk : k < F.length),
      let p := complexToPlanar (CD_H.ν (F[k]'hk))
      let q := complexToPlanar (CD_H.ν (F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))))
      let Q := faceEdgeApex F hF k hk
      IsNonDegenerateTriangle p q Q ∧
      (∀ z ∈ openTriangle p q Q, planarToComplex z ∈ polyOpen CD_H.ν F) ∧
      (∀ k' : ℕ, ∀ hk' : k' < F.length, k ≠ k' →
        let p' := complexToPlanar (CD_H.ν (F[k']'hk'))
        let q' := complexToPlanar (CD_H.ν (F[(k' + 1) % F.length]'(Nat.mod_lt _ (by omega))))
        Disjoint (openTriangle p q Q) (openTriangle p' q' (faceEdgeApex F hF k' hk'))) ∧
      (∀ (h4 : F.length = 4),
        let D4 := getFace4 F hF h4
        (∀ t ∈ Icc (0 : ℝ) 1, D4.c02.eval t ∉ openTriangle p q Q) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          (CubicBezier.line (complexToPlanar (CD_H.ν (F[1]'(by omega))))
            (complexToPlanar (CD_H.ν (F[3]'(by omega))))).eval t ∉ openTriangle p q Q)) := by
    intro F hF k hk
    dsimp only [faceEdgeApex]
    by_cases h3' : F.length = 3
    · simp only [h3', ↓reduceDIte]
      have hF_list : [F[0]'(by omega), F[1]'(by omega), F[2]'(by omega)] = F := by
        apply List.ext_getElem (by simp [h3'])
        intro i hi _; have hi3 : i < 3 := by simpa using hi
        interval_cases i <;> rfl
      let D3 := getFace3 F hF h3'
      have hget : ∀ j (hj : j < 3), ([F[0]'(by omega), F[1]'(by omega), F[2]'(by omega)])[j] =
          F[j]'(by omega) := fun j hj ↦ by interval_cases j <;> rfl
      have hnd := D3.col_nondeg ⟨k, by omega⟩
      have hop := D3.col_open ⟨k, by omega⟩
      simp only [hget] at hnd hop
      refine ⟨hnd, fun z hz ↦ hF_list ▸ hop z hz, fun k' hk' hne ↦ ?_, fun h4 ↦ by omega⟩
      have hd := D3.col_disj_col ⟨k, by omega⟩ ⟨k', by omega⟩ (fun h0 ↦ hne (congrArg Fin.val h0))
      simpa only [hget] using hd
    · simp only [h3', ↓reduceDIte]
      have h4 : F.length = 4 := (hfaces_len F hF).resolve_left h3'
      have hF_list : [F[0]'(by omega), F[1]'(by omega), F[2]'(by omega), F[3]'(by omega)] = F := by
        apply List.ext_getElem (by simp [h4])
        intro i hi _; have hi4 : i < 4 := by simpa using hi
        interval_cases i <;> rfl
      let D4 := getFace4 F hF h4
      have hget : ∀ j (hj : j < 4),
          ([F[0]'(by omega), F[1]'(by omega), F[2]'(by omega), F[3]'(by omega)])[j] =
          F[j]'(by omega) := fun j hj ↦ by interval_cases j <;> rfl
      have hnd := D4.col_nondeg ⟨k, by omega⟩
      have hop := D4.col_open ⟨k, by omega⟩
      have hc0 := D4.col_disj_c02 ⟨k, by omega⟩
      have hc1 := D4.col_disj_c13 ⟨k, by omega⟩
      simp only [hget, show (k + 1) % 4 = (k + 1) % F.length by rw [h4]] at hnd hop hc0 hc1
      refine ⟨hnd, fun z hz ↦ hF_list ▸ hop z hz, fun k' hk' hne ↦ ?_, fun _ ↦ ⟨hc0, hc1⟩⟩
      have hd := D4.col_disj_col ⟨k, by omega⟩ ⟨k', by omega⟩ (fun h0 ↦ hne (congrArg Fin.val h0))
      simpa only [hget, show (k + 1) % 4 = (k + 1) % F.length by rw [h4],
        show (k' + 1) % 4 = (k' + 1) % F.length by rw [h4]] using hd
  let collarApex : Sym2 V → EuclideanSpace ℝ (Fin 2) := fun e ↦
    if he : ∃ u v : V, e = s(u, v) ∧ K.G.Adj (Sum.inl u) (Sum.inl v) then
      let hinc := hex_inc_face e he
      faceEdgeApex hinc.choose hinc.choose_spec.choose_spec.1
        hinc.choose_spec.choose hinc.choose_spec.choose_spec.2.choose
    else A
  -- Unpack chosen `(F, k)` for any uncrossed edge `u, v`.
  have hcol_unpack : ∀ ⦃u v : V⦄ (h : K.G.Adj (Sum.inl u) (Sum.inl v)),
      ∃ (F : List V') (hF : F ∈ CD_H.faces) (k : ℕ) (hk : k < F.length),
        s(ι u, ι v) = s(F[k]'hk, F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))) ∧
        collarApex s(u, v) = faceEdgeApex F hF k hk ∧
        openTriangle (hpos_def u) (hpos_def v) (collarApex s(u, v)) =
          openTriangle (complexToPlanar (CD_H.ν (F[k]'hk)))
            (complexToPlanar (CD_H.ν (F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega)))))
            (faceEdgeApex F hF k hk) := by
    intro u v h
    have he : ∃ a b : V, s(u, v) = s(a, b) ∧ K.G.Adj (Sum.inl a) (Sum.inl b) := ⟨u, v, rfl, h⟩
    let hinc := hex_inc_face s(u, v) he
    have hap : collarApex s(u, v) =
        faceEdgeApex hinc.choose hinc.choose_spec.choose_spec.1
          hinc.choose_spec.choose hinc.choose_spec.choose_spec.2.choose := by
      dsimp only [collarApex]; simp only [he, ↓reduceDIte]
    have hs_eq : s(ι u, ι v) =
        s(hinc.choose[hinc.choose_spec.choose]'(hinc.choose_spec.choose_spec.2.choose),
        hinc.choose[(hinc.choose_spec.choose + 1) % hinc.choose.length]'(Nat.mod_lt _ (by
          have := hinc.choose_spec.choose_spec.2.choose; omega))) :=
      hinc.choose_spec.choose_spec.2.choose_spec
    refine ⟨hinc.choose, hinc.choose_spec.choose_spec.1, hinc.choose_spec.choose,
      hinc.choose_spec.choose_spec.2.choose, hs_eq, hap, ?_⟩
    rw [hap]
    rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [hpos_def]; rw [h1, h2]
    · dsimp only [hpos_def]; rw [h1, h2, openTriangle_swap]
  -- Helper: `polyOpen CD_H.ν F` is disjoint from `segment ℝ A B` for EVERY `F ∈ CD_H.faces`!
  have hpolyOpen_off_AB : ∀ F ∈ CD_H.faces, ∀ z : EuclideanSpace ℝ (Fin 2),
      planarToComplex z ∈ polyOpen CD_H.ν F → z ∉ segment ℝ A B := by
    intro F hF z hz hseg
    rcases mem_segment_iff_eq_or_openSegment.mp hseg with rfl | rfl | hop
    · exact hpart.2.2.1 F hF (ι u_out) (by rwa [hν_u_out])
    · exact hpart.2.2.1 F hF (ι v_out) (by rwa [hν_v_out])
    · have hop' : planarToComplex z ∈ openSegment ℝ (CD_H.ν (ι u_out)) (CD_H.ν (ι v_out)) := by
        rw [hν_u_out, hν_v_out, mem_openSegment_planarToComplex_iff]; exact hop
      exact Set.disjoint_left.mp (CD_H.edge_openSegment_disjoint_polyOpen hdeg hF hout_H) hop' hz
  -- Step 10: Construct the final `CollaredDrawing K u_out v_out A B C`!
  exact ⟨{
    D := D
    onePlanar := h1p
    rac := fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ hEq ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc1 | ⟨x₁, d₁, hf1, hs1, hr1⟩
      · exact (hunc_no_cross hunc1 h' hne t₁ ht₁ t₂ ht₂ hEq).elim
      · rcases (K.realGraph_adj u' v').mp h' with hunc2 | ⟨x₂, d₂, hf2, hs2, hr2⟩
        · exact (hunc_no_cross hunc2 h hne.symm t₂ ht₂ t₁ ht₁ hEq.symm).elim
        · change CubicBezier.CrossAtRightAngle (edgeCurve h) (edgeCurve h') t₁ t₂
          change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq
          rw [hcur_cross h x₁ ⟨d₁, hf1, hs1, hr1⟩, hcur_cross h' x₂ ⟨d₂, hf2, hs2, hr2⟩] at hEq ⊢
          by_cases hx : x₁ = x₂
          · subst hx
            exact (hcross_same_x x₁ ⟨d₁, hf1, hs1, hr1⟩ ⟨d₂, hf2, hs2, hr2⟩ hne).2.1
              t₁ ht₁ t₂ ht₂ hEq
          · exact (hcross_diff_x_disj x₁ x₂ ⟨d₁, hf1, hs1, hr1⟩ ⟨d₂, hf2, hs2, hr2⟩
              hx t₁ ht₁ t₂ ht₂ hEq).elim
    regular := fun u v h ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
      · change (edgeCurve h).IsRegular; rw [hcur_unc h hunc]
        exact CubicBezier.isRegular_line (hpos_inj.ne h.ne)
      · change (edgeCurve h).IsRegular; rw [hcur_cross h x ⟨d, hf, hs, hr⟩]
        exact (hcross_props x u v ⟨d, hf, hs, hr⟩).2.2.1
    pos_u_out := by
      change hpos_def u_out = A; simp [hpos_def, hν_u_out, complexToPlanar_planarToComplex]
    pos_v_out := by
      change hpos_def v_out = B; simp [hpos_def, hν_v_out, complexToPlanar_planarToComplex]
    pos_mem := fun v ↦ hCD_vert_sub (ι v)
    pos_off_outer := fun v h1 h2 hseg ↦ by
      change hpos_def v ∈ segment ℝ A B at hseg
      rcases mem_segment_iff_eq_or_openSegment.mp hseg with hEq | hEq | hop
      · exact h1 (hpos_inj (hEq.trans (by
          simp [hpos_def, hν_u_out, complexToPlanar_planarToComplex])))
      · exact h2 (hpos_inj (hEq.trans (by
          simp [hpos_def, hν_v_out, complexToPlanar_planarToComplex])))
      · have hop' : CD_H.ν (ι v) ∈ openSegment ℝ (CD_H.ν (ι u_out)) (CD_H.ν (ι v_out)) := by
          rw [hν_u_out, hν_v_out, ← planarToComplex_complexToPlanar (CD_H.ν (ι v)),
            mem_openSegment_planarToComplex_iff]; exact hop
        have hno := hCD_planar.2.2.2.1 hout_H (ι v)
        rw [segment_image_Ioo_eq_openSegment] at hno; exact hno hop'
    curve_mem := fun u v h t ht ↦ by
      rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
      · change (edgeCurve h).eval t ∈ closedTriangle A B C
        rw [hcur_unc h hunc, CubicBezier.eval_line]
        exact (convex_convexHull ℝ _) (hCD_vert_sub (ι u)) (hCD_vert_sub (ι v))
          (sub_nonneg.mpr ht.2) ht.1 (by ring)
      · change (edgeCurve h).eval t ∈ closedTriangle A B C
        rw [hcur_cross h x ⟨d, hf, hs, hr⟩]
        exact (hcross_props x u v ⟨d, hf, hs, hr⟩).2.2.2.2.1 t ht
    curve_off_outer := fun u v h hne t ht hseg ↦ by
      change (edgeCurve h).eval t ∈ segment ℝ A B at hseg
      have hseg_c : planarToComplex ((edgeCurve h).eval t) ∈
          segment ℝ (CD_H.ν (ι u_out)) (CD_H.ν (ι v_out)) := by
        rw [hν_u_out, hν_v_out, mem_segment_planarToComplex_iff]; exact hseg
      rcases (K.realGraph_adj u v).mp h with hunc | ⟨x, d, hf, hs, hr⟩
      · rw [hcur_unc h hunc] at hseg_c
        have hm := hunc_open_mem hunc t ht
        rcases mem_segment_iff_eq_or_openSegment.mp hseg with hEq | hEq | hop
        · rw [hcur_unc h hunc] at hEq
          have hno := hCD_planar.2.2.2.1 ((hsub u v).mpr hunc) (ι u_out)
          rw [segment_image_Ioo_eq_openSegment] at hno
          exact hno (by rw [hν_u_out, ← hEq]; exact hm)
        · rw [hcur_unc h hunc] at hEq
          have hno := hCD_planar.2.2.2.1 ((hsub u v).mpr hunc) (ι v_out)
          rw [segment_image_Ioo_eq_openSegment] at hno
          exact hno (by rw [hν_v_out, ← hEq]; exact hm)
        · have hop' : planarToComplex ((CubicBezier.line (hpos_def u) (hpos_def v)).eval t) ∈
              openSegment ℝ (CD_H.ν (ι u_out)) (CD_H.ν (ι v_out)) := by
            rw [hν_u_out, hν_v_out, mem_openSegment_planarToComplex_iff]
            rwa [hcur_unc h hunc] at hop
          have hneH : s(ι u, ι v) ≠ s(ι u_out, ι v_out) := fun h0 ↦ hne (by
            rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hι_inj h1, hι_inj h2]
            · rw [hι_inj h1, hι_inj h2, Sym2.eq_swap])
          have hdisj := hCD_planar.2.2.2.2 ((hsub u v).mpr hunc) hout_H hneH
          rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment] at hdisj
          exact Set.disjoint_left.mp hdisj hm hop'
      · rw [hcur_cross h x ⟨d, hf, hs, hr⟩] at hseg hseg_c
        rcases (hcross_props x u v ⟨d, hf, hs, hr⟩).2.2.2.2.2 with ⟨_, hout'⟩ | ⟨hnsf, hin'⟩
        · exact hout' t ht ((convex_polyClosed CD_H.ν CD_H.outer).segment_subset
            (CD_H.verts_in_outer (ι u_out)) (CD_H.verts_in_outer (ι v_out)) hseg_c)
        · let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
          have hF_mem : faceCycle M_star q.out ∈ CD_H.faces := by
            rw [hCD_faces, mem_interiorFaces_iff]
            exact ⟨q, fun h0 ↦ hnsf (Quotient.exact h0), rfl⟩
          exact hpolyOpen_off_AB _ hF_mem _ (hin' t ht) hseg
    uncrossed_line := fun u v h ↦ hcur_unc ((K.realGraph_adj u v).mpr (Or.inl h)) h
    uncrossed_no_cross := hunc_no_cross
    collarApex := collarApex
    collar_nondeg := fun u v h ↦ by
      obtain ⟨F, hF, k, hk, hs_eq, hap, -⟩ := hcol_unpack h
      have hnd := (hfaceEdge_props F hF k hk).1
      change IsNonDegenerateTriangle (hpos_def u) (hpos_def v) (collarApex s(u, v))
      rw [hap]
      rcases Sym2.eq_iff.mp hs_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa only [hpos_def, h1, h2] using hnd
      · simp only [hpos_def, h1, h2]
        intro h0; apply hnd
        have : planarCross (complexToPlanar
            (CD_H.ν (F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega)))) -
            complexToPlanar (CD_H.ν (F[k]'hk)))
            (faceEdgeApex F hF k hk - complexToPlanar (CD_H.ν (F[k]'hk))) =
            -planarCross (complexToPlanar (CD_H.ν (F[k]'hk)) -
              complexToPlanar (CD_H.ν (F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega)))))
            (faceEdgeApex F hF k hk -
              complexToPlanar (CD_H.ν (F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))))) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        linarith
    collar_sub := fun u v h z hz ↦ by
      obtain ⟨F, hF, k, hk, -, -, htri⟩ := hcol_unpack h
      rw [htri] at hz
      have hopen := (hfaceEdge_props F hF k hk).2.1 z hz
      have h1 := hpoly_sub (planarToComplex z) (hpoly_outer_eq ▸ hpart.1 F hF
        (polyOpen_subset_polyClosed _ _ hopen))
      rwa [complexToPlanar_planarToComplex] at h1
    collar_off_outer := fun u v h ↦ Set.disjoint_left.mpr fun z hz ↦ by
      obtain ⟨F, hF, k, hk, -, -, htri⟩ := hcol_unpack h
      rw [htri] at hz
      exact hpolyOpen_off_AB F hF z ((hfaceEdge_props F hF k hk).2.1 z hz)
    collar_disj_vert := fun u v h w hz ↦ by
      obtain ⟨F, hF, k, hk, -, -, htri⟩ := hcol_unpack h
      rw [htri] at hz
      have hopen := (hfaceEdge_props F hF k hk).2.1 _ hz
      dsimp only [D, hpos_def] at hopen; rw [planarToComplex_complexToPlanar] at hopen
      exact hpart.2.2.1 F hF (ι w) hopen
    collar_disj_curve := fun u v h c d h' t ht hz ↦ by
      obtain ⟨F, hF, k, hk, -, -, htri⟩ := hcol_unpack h
      rw [htri] at hz
      have hopen := (hfaceEdge_props F hF k hk).2.1 _ hz
      -- Check endpoints `t = 0` or `t = 1` first (vertex not in `polyOpen ν F`)!
      by_cases ht0 : t = 0
      · subst ht0
        rw [(D.edgeCurve h').eval_zero, D.p0_eq] at hopen
        dsimp only [D, hpos_def] at hopen; rw [planarToComplex_complexToPlanar] at hopen
        exact hpart.2.2.1 F hF (ι c) hopen
      · by_cases ht1 : t = 1
        · subst ht1
          rw [(D.edgeCurve h').eval_one, D.p3_eq] at hopen
          dsimp only [D, hpos_def] at hopen; rw [planarToComplex_complexToPlanar] at hopen
          exact hpart.2.2.1 F hF (ι d) hopen
        · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          rcases (K.realGraph_adj c d).mp h' with hunc | ⟨x, dx, hfx, hsx, hrx⟩
          · rw [show D.edgeCurve h' = _ from hcur_unc h' hunc] at hopen
            exact Set.disjoint_left.mp
              (CD_H.edge_openSegment_disjoint_polyOpen hdeg hF ((hsub c d).mpr hunc))
              (hunc_open_mem hunc t ht_oo) hopen
          · rw [show D.edgeCurve h' = _ from hcur_cross h' x ⟨dx, hfx, hsx, hrx⟩] at hz hopen
            rcases (hcross_props x c d ⟨dx, hfx, hsx, hrx⟩).2.2.2.2.2 with
                ⟨_, hout'⟩ | ⟨hnsf, hin'⟩
            · exact hout' t ht_oo (hpart.1 F hF (polyOpen_subset_polyClosed _ _ hopen))
            · let q : Quotient (SameCycle.setoid M_star.facePerm) := Quotient.mk _ (faceDart x)
              let Fx := faceCycle M_star q.out
              have hqne : q ≠ Quotient.mk _ d_out := fun h0 ↦ hnsf (Quotient.exact h0)
              have hFx_mem : Fx ∈ CD_H.faces := by
                rw [hCD_faces, mem_interiorFaces_iff]; exact ⟨q, hqne, rfl⟩
              by_cases hFxF : Fx = F
              · subst hFxF
                have hF4 : Fx.length = 4 := by
                  rw [faceCycle_length]
                  exact (faceLen_of_sameFace M_star
                    (Quotient.exact (Quotient.out_eq q))).trans (hfD_4 x)
                have hdisj4 := (hfaceEdge_props Fx hF k hk).2.2.2 hF4
                rcases hcross_in_cases x c d ⟨dx, hfx, hsx, hrx⟩ hnsf with
                  ⟨-, -, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩
                · rw [he] at hz; exact hdisj4.1 t ht hz
                · rw [he, CubicBezier.eval_reverse] at hz
                  exact hdisj4.1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hz
                · rw [he] at hz; exact hdisj4.2 t ht hz
                · rw [he, ← hrev_line, CubicBezier.eval_reverse] at hz
                  exact hdisj4.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hz
              · exact Set.disjoint_left.mp (hpart.2.1 F hF Fx hFx_mem (Ne.symm hFxF))
                  hopen (hin' t ht_oo)
    collar_disj_collar := fun u v u' v' h h' hne ↦ by
      obtain ⟨F₁, hF₁, k₁, hk₁, hs₁, -, htri₁⟩ := hcol_unpack h
      obtain ⟨F₂, hF₂, k₂, hk₂, hs₂, -, htri₂⟩ := hcol_unpack h'
      change Disjoint (openTriangle (hpos_def u) (hpos_def v) (collarApex s(u, v)))
        (openTriangle (hpos_def u') (hpos_def v') (collarApex s(u', v')))
      rw [htri₁, htri₂]
      by_cases hFeq : F₁ = F₂
      · subst hFeq
        have hk_ne : k₁ ≠ k₂ := fun hk_eq ↦ by
          subst hk_eq
          have hEq := hs₁.trans hs₂.symm
          exact hne (by
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hι_inj h1, hι_inj h2]
            · rw [hι_inj h1, hι_inj h2, Sym2.eq_swap])
        exact (hfaceEdge_props F₁ hF₁ k₁ hk₁).2.2.1 k₂ hk₂ hk_ne
      · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦
          Set.disjoint_left.mp (hpart.2.1 F₁ hF₁ F₂ hF₂ hFeq)
            ((hfaceEdge_props F₁ hF₁ k₁ hk₁).2.1 z hz1)
            ((hfaceEdge_props F₂ hF₂ k₂ hk₂).2.1 z hz2) }⟩

end Papers.arxiv_2410_12083
