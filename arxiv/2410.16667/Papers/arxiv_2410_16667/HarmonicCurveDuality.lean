module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Abreu, Javier Bracho, "Harmonic
   curves and the beauty of Projective Geometry", arXiv:2410.16667 (v1),
   https://arxiv.org/abs/2410.16667. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16667.HarmonicCurve

/-!
# Tangent Duality, the A-Construction, and Projection Invariance of Harmonic Curves

Formalizes the remainder of Section 3 of Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`, lines 197–218) under standard Lean axioms:

- `hcTangentLine`, `hcTangentLine_eq_planeHarmonicReflectionLine`, `hcPoint_mem_hcTangentLine`,
  `hcTangentLine_mem_tangentBundle`, `hcTangentLineEquiv`, `dualityEquiv`, `dualityLemma`:
  Lemma `Lemma_Dualidad` pairing points on `harmonicCurve π Q` bijectively with incident tangent
  lines in `tangentBundle π Q` via Klein's Triangle Lemma.
- `aConstruction`, `aConstruction_eq_harmonicCurve`, `quadrangle_of_aConstruction`:
  the A-construction (`Eq. 2`, lines 212–216) expressing `harmonicCurve π Q` from three points
  `A, C, B` and two tangents `a, b`.
- `perspLine`, `perspPoint_isHarmonicPencil_iff`, `perspQuadrangle`, `perspQuadrilateral`,
  `perspPoint_mem_harmonicCurve_iff`, `perspPoint_image_harmonicCurve`,
  `perspLine_mem_harmonicBundle_iff`:
  perspective projection invariance of harmonic pencils, harmonic curves, and harmonic bundles
  (`line 218`).

## Main declarations

- `Papers.«arxiv-2410.16667».hcTangentLine`, `hcTangentLineEquiv`
- `Papers.«arxiv-2410.16667».dualityEquiv`, `dualityLemma`
- `Papers.«arxiv-2410.16667».aConstruction`, `aConstruction_eq_harmonicCurve`,
  `quadrangle_of_aConstruction`
- `Papers.«arxiv-2410.16667».perspLine`, `perspQuadrangle`, `perspQuadrilateral`,
  `perspPoint_mem_harmonicCurve_iff`, `perspLine_mem_harmonicBundle_iff`

## Source correspondence

- Section 3, Lemma `Lemma_Dualidad`, lines 197–211
  (`HarmonicCurves.tex`):
  `hcTangentLine`, `hcTangentLine_eq_planeHarmonicReflectionLine`, `hcPoint_mem_hcTangentLine`,
  `hcTangentLine_mem_tangentBundle`, `hcTangentLineEquiv`, `dualityEquiv`, `dualityLemma`.
- Section 3, Eq. (2), lines 212–216:
  `aConstruction`, `aConstruction_eq_harmonicCurve`, `quadrangle_of_aConstruction`.
- Section 3, line 218:
  `perspLine`, `perspPoint_isHarmonicPencil_iff`, `perspQuadrangle`, `perspQuadrilateral`,
  `perspPoint_mem_harmonicCurve_iff`, `perspPoint_image_harmonicCurve`,
  `perspLine_mem_harmonicBundle_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_16667

section DualityLemma

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma project_harmonicSet_to_pencil [NonFano P L] {π : Plane P L} {a c b d l : L}
    {O A C B D : P} (hlπ : LineInPlane l π) (hOl : O ∉ l) (hOπ : O ∈ π)
    (hOa : O ∈ a) (hOc : O ∈ c) (hOb : O ∈ b) (hOd : O ∈ d)
    (hAl : A ∈ l) (hBl : B ∈ l) (hAa : A ∈ a) (hCc : C ∈ c) (hBb : B ∈ b) (hDd : D ∈ d)
    (hharm : IsHarmonicSet (L := L) A C B D) :
    IsHarmonicPencil π a c b d := by
  have hl_eq : l = join (L := L) hharm.ne := (join_eq_of_mem hharm.ne hAl hBl).symm
  have hproj := project_harmonicSet hharm hharm.ne (hl_eq ▸ hlπ) hOπ (hl_eq ▸ hOl)
  have ha_eq : join (L := L) (fun h1 : O = A ↦ (hl_eq ▸ hOl) (by rw [h1]; exact mem_join_left _)) =
      a := join_eq_of_mem _ hOa hAa
  have hc_eq : join (L := L) (fun h1 : O = C ↦ (hl_eq ▸ hOl) (by rw [h1]; exact hharm.mem_join.1)) =
      c := join_eq_of_mem _ hOc hCc
  have hb_eq : join (L := L) (fun h1 : O = B ↦ (hl_eq ▸ hOl) (by rw [h1]; exact mem_join_right _)) =
      b := join_eq_of_mem _ hOb hBb
  have hd_eq : join (L := L) (fun h1 : O = D ↦ (hl_eq ▸ hOl) (by rw [h1]; exact hharm.mem_join.2)) =
      d := join_eq_of_mem _ hOd hDd
  rwa [ha_eq, hc_eq, hb_eq, hd_eq] at hproj

private lemma tangentMeetAB_not_collinear [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X Y : P} (hX : X ∈ Q.diagAB) (hY : Y ∈ Q.diagAB) (hXY : X ≠ Y) :
    ¬ Collinear (L := L) Q.tangentMeetAB X Y := by
  rintro ⟨l, h1, h2, h3⟩
  exact Q.tangentMeetAB_not_mem_diagAB
    ((join_eq_of_mem hXY h2 h3).symm.trans (join_eq_of_mem hXY hX hY) ▸ h1)

lemma tangentMeetAB_ne_of_mem_diagAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : P} (hX : X ∈ Q.diagAB) : Q.tangentMeetAB ≠ X :=
  fun h ↦ Q.tangentMeetAB_not_mem_diagAB (h ▸ hX)

lemma join_tangentMeetAB_ne_tangentC [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {Y : P} (hY : Y ∈ Q.diagAB) :
    join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q hY) ≠ Q.tangentC :=
  fun h ↦ Q.tangentMeetAB_not_mem_tangentC (h ▸ mem_join_left _)

lemma join_tangentMeetAB_ne_tangentD [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : P} (hX : X ∈ Q.diagAB) :
    join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q hX) ≠ Q.tangentD :=
  fun h ↦ Q.tangentMeetAB_not_mem_tangentD (h ▸ mem_join_left _)

lemma hcTangentLine_meet_ne [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : P} (hX : X ∈ Q.diagAB) (hXA : X ≠ Q.vA) (hXB : X ≠ Q.vB) :
    let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X
    have hY : Y ∈ Q.diagAB := lineHarmonicReflection_mem Q.vA_ne_vB hX
    let x := join (L := L) (Q.reflection_ne_tangentMeetAB hX)
    let y := join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q hX)
    have hcx : Q.tangentC ≠ x := (join_tangentMeetAB_ne_tangentC Q hY).symm
    have hdy : Q.tangentD ≠ y := (join_tangentMeetAB_ne_tangentD Q hX).symm
    meetPoint hcx (Plane.lines_meet Q.tangentC_in_plane
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY) _)) ≠
    meetPoint hdy (Plane.lines_meet Q.tangentD_in_plane
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hX) _)) := by
  intro Y hY x y hcx hdy h
  have hp_cd : meetPoint hcx (Plane.lines_meet Q.tangentC_in_plane
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY) _)) =
      Q.tangentMeetCD :=
    Configuration.PartialLinear.eq_of_ne_line Q.tangentC_ne_tangentD
      (meetPoint_mem_left _ _) Q.tangentMeetCD_mem_tangentC
      (by rw [h]; exact meetPoint_mem_left _ _) Q.tangentMeetCD_mem_tangentD
  have hxy : x ≠ y := fun hxy ↦ Q.tangentMeetAB_not_mem_diagAB (by
    have hXY : X ≠ Y := (lineHarmonicReflection_ne_self Q.vA_ne_vB hX hXA hXB).symm
    have hYy : Y ∈ y := by rw [← hxy]; exact mem_join_right (Q.reflection_ne_tangentMeetAB hX)
    have h_eq : y = Q.diagAB :=
      (join_eq_of_mem hXY (mem_join_right _) hYy).symm.trans (join_eq_of_mem hXY hX hY)
    rw [← h_eq]; exact mem_join_left _)
  have hp_ab : meetPoint hcx (Plane.lines_meet Q.tangentC_in_plane
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY) _)) =
      Q.tangentMeetAB :=
    Configuration.PartialLinear.eq_of_ne_line hxy
      (meetPoint_mem_right _ _) (mem_join_left _)
      (by rw [h]; exact meetPoint_mem_right _ _) (mem_join_left _)
  exact Q.tangentMeetAB_not_mem_diagAB (hp_ab ▸ hp_cd ▸ Q.tangentMeetCD_mem_diagAB)

/-- **Dual tangent-line construction** (`HarmonicCurves.tex`, Section 3, proof of
`Lemma_Dualidad`, lines 201–211): maps `X ∈ Q.diagAB` to `Q.tangentA` at `Q.vA`, `Q.tangentB`
at `Q.vB`, and `(c ∧ x) ∨ (d ∧ y)` otherwise, where `Y = X · ρ_{Q.vA, Q.vB}`,
`x = Q_{ab} ∨ Y`, and `y = Q_{ab} ∨ X`. -/
noncomputable def hcTangentLine (π : Plane P L) [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : L := by
  classical
  exact if hXA : X.1 = Q.vA then Q.tangentA
  else if hXB : X.1 = Q.vB then Q.tangentB
  else join (hcTangentLine_meet_ne Q X.2 hXA hXB)

lemma hcTangentLine_def (π : Plane P L) [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) :
    hcTangentLine π Q X =
      @dite _ (X.1 = Q.vA) (Classical.propDecidable _) (fun _ ↦ Q.tangentA) (fun hXA ↦
        @dite _ (X.1 = Q.vB) (Classical.propDecidable _) (fun _ ↦ Q.tangentB) (fun hXB ↦
          join (hcTangentLine_meet_ne Q X.2 hXA hXB))) := by
  unfold hcTangentLine; congr

@[simp] lemma hcTangentLine_vA {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcTangentLine π Q ⟨Q.vA, Q.vA_mem_diagAB⟩ = Q.tangentA := by
  rw [hcTangentLine_def, dite_eq_left rfl]

@[simp] lemma hcTangentLine_vB {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcTangentLine π Q ⟨Q.vB, Q.vB_mem_diagAB⟩ = Q.tangentB := by
  rw [hcTangentLine_def, dite_eq_right Q.vA_ne_vB.symm, dite_eq_left rfl]

lemma hcTangentLine_apply_of_ne {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    hcTangentLine π Q X = join (hcTangentLine_meet_ne Q X.2 hXA hXB) := by
  rw [hcTangentLine_def, dite_eq_right hXA, dite_eq_right hXB]

lemma hcTangentLine_in_plane {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : LineInPlane (hcTangentLine π Q X) π := by
  by_cases hXA : X.1 = Q.vA
  · rw [show X = ⟨Q.vA, Q.vA_mem_diagAB⟩ from Subtype.ext hXA, hcTangentLine_vA]
    exact Q.tangentA_in_plane
  · by_cases hXB : X.1 = Q.vB
    · rw [show X = ⟨Q.vB, Q.vB_mem_diagAB⟩ from Subtype.ext hXB, hcTangentLine_vB]
      exact Q.tangentB_in_plane
    · rw [hcTangentLine_apply_of_ne Q hXA hXB]
      exact Plane.join_mem (Q.tangentC_in_plane _ (meetPoint_mem_left _ _))
        (Q.tangentD_in_plane _ (meetPoint_mem_left _ _)) _

@[simp] lemma hcTangentLine_tangentMeetCD {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcTangentLine π Q ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩ = Q.tangentC := by
  rw [hcTangentLine_apply_of_ne Q Q.tangentMeetCD_ne_vA Q.tangentMeetCD_ne_vB]
  have hQcd_y : Q.tangentMeetCD ∈
      join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q Q.tangentMeetCD_mem_diagAB) :=
    mem_join_right _
  have hdy : meetPoint (join_tangentMeetAB_ne_tangentD Q Q.tangentMeetCD_mem_diagAB).symm
      (Plane.lines_meet Q.tangentD_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.diagAB_in_plane _ Q.tangentMeetCD_mem_diagAB) _)) = Q.tangentMeetCD :=
    meetPoint_eq_of_mem _ _ Q.tangentMeetCD_mem_tangentD hQcd_y
  have hx_eq : join (L := L) (Q.reflection_ne_tangentMeetAB Q.tangentMeetCD_mem_diagAB) =
      Q.diagCD :=
    join_eq_of_mem _ Q.tangentMeetAB_mem_diagCD
      (lineHarmonicReflection_tangentMeetCD Q ▸ Q.center_mem_diagCD)
  have hcx : meetPoint (join_tangentMeetAB_ne_tangentC Q
        (lineHarmonicReflection_mem Q.vA_ne_vB Q.tangentMeetCD_mem_diagAB)).symm
      (Plane.lines_meet Q.tangentC_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.diagAB_in_plane _ (lineHarmonicReflection_mem _ Q.tangentMeetCD_mem_diagAB)) _)) =
      Q.vC :=
    meetPoint_eq_of_mem _ _ Q.vC_mem_tangentC (hx_eq ▸ Q.vC_mem_diagCD)
  exact join_eq_of_mem _ (by rw [hcx]; exact Q.vC_mem_tangentC)
    (by rw [hdy]; exact Q.tangentMeetCD_mem_tangentC)

@[simp] lemma hcTangentLine_center {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcTangentLine π Q ⟨Q.center, Q.center_mem_diagAB⟩ = Q.tangentD := by
  rw [hcTangentLine_apply_of_ne Q Q.center_ne_vA Q.center_ne_vB]
  have hY : lineHarmonicReflection (L := L) Q.vA_ne_vB Q.center = Q.tangentMeetCD := by
    rw [← lineHarmonicReflection_tangentMeetCD Q, lineHarmonicReflection_involutive]
  have hx_eq : join (L := L) (Q.reflection_ne_tangentMeetAB Q.center_mem_diagAB) =
      join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q Q.tangentMeetCD_mem_diagAB) :=
    join_eq_of_mem _ (mem_join_left _) (by rw [hY]; exact mem_join_right _)
  have hcx : meetPoint (join_tangentMeetAB_ne_tangentC Q
        (lineHarmonicReflection_mem Q.vA_ne_vB Q.center_mem_diagAB)).symm
      (Plane.lines_meet Q.tangentC_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.diagAB_in_plane _ (lineHarmonicReflection_mem _ Q.center_mem_diagAB)) _)) =
      Q.tangentMeetCD :=
    meetPoint_eq_of_mem _ _ Q.tangentMeetCD_mem_tangentC (hx_eq ▸ mem_join_right _)
  have hy_eq : join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q Q.center_mem_diagAB) = Q.diagCD :=
    join_eq_of_mem _ Q.tangentMeetAB_mem_diagCD Q.center_mem_diagCD
  have hdy : meetPoint (join_tangentMeetAB_ne_tangentD Q Q.center_mem_diagAB).symm
      (Plane.lines_meet Q.tangentD_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.diagAB_in_plane _ Q.center_mem_diagAB) _)) = Q.vD :=
    meetPoint_eq_of_mem _ _ Q.vD_mem_tangentD (hy_eq ▸ Q.vD_mem_diagCD)
  exact join_eq_of_mem _ (by rw [hcx]; exact Q.tangentMeetCD_mem_tangentD)
    (by rw [hdy]; exact Q.vD_mem_tangentD)

/-- Klein's Triangle characterization of `hcTangentLine` (`HarmonicCurves.tex`, lines 209–210):
`hcTangentLine π Q X = Q.tangentC · ρ_{X, x}` for `X ≠ Q.vA, Q.vB`. -/
theorem hcTangentLine_eq_planeHarmonicReflectionLine [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    hcTangentLine π Q X = planeHarmonicReflectionLine (Q.diagAB_in_plane _ X.2)
      (Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.diagAB_in_plane _ (lineHarmonicReflection_mem Q.vA_ne_vB X.2))
        (Q.reflection_ne_tangentMeetAB X.2))
      (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) Q.tangentC_in_plane := by
  let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X.1
  have hY : Y ∈ Q.diagAB := lineHarmonicReflection_mem Q.vA_ne_vB X.2
  have hXY : X.1 ≠ Y := (lineHarmonicReflection_ne_self Q.vA_ne_vB X.2 hXA hXB).symm
  have hnc := tangentMeetAB_not_collinear Q X.2 hY hXY
  let y := join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q X.2)
  let zc := planeHarmonicReflectionLine (Q.diagAB_in_plane _ X.2)
    (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
      (Q.reflection_ne_tangentMeetAB X.2))
    (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) Q.tangentC_in_plane
  have hY_not_y : Y ∉ y := not_mem_join_AB_of_not_collinear hnc
  have hy_in : LineInPlane y π := Plane.join_mem Q.tangentMeetAB_mem_plane
    (Q.diagAB_in_plane _ X.2) (tangentMeetAB_ne_of_mem_diagAB Q X.2)
  have hzc_eq_d : zc = planeHarmonicReflectionLine (Q.diagAB_in_plane _ hY) hy_in hY_not_y
      Q.tangentD_in_plane := by
    refine (eq_planeHarmonicReflectionLine_iff (Q.diagAB_in_plane _ hY) hy_in hY_not_y
      Q.tangentD_in_plane).mpr ⟨planeHarmonicReflectionLine_in_plane _ _ _ _, fun W hWπ ↦ ?_⟩
    let W' := planeHarmonicReflection Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
      Q.tangentMeetAB_not_mem_diagAB W
    have hW'π : W' ∈ π := planeHarmonicReflection_mem_plane _ _ _ hWπ
    have hWW' : W = planeHarmonicReflection Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
        Q.tangentMeetAB_not_mem_diagAB W' := (planeHarmonicReflection_involutive _ _ _ W).symm
    have hWd : W ∈ Q.tangentD ↔ W' ∈ Q.tangentC := by
      conv_lhs => rw [hWW', Q.tangentD_eq_planeHarmonicReflectionLine_tangentC]
      exact mem_planeHarmonicReflectionLine_iff _ _ _ Q.tangentC_in_plane hW'π
    have hW'c : W' ∈ Q.tangentC ↔ planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
        (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
          (Q.reflection_ne_tangentMeetAB X.2))
        (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) W' ∈ zc :=
      (mem_planeHarmonicReflectionLine_iff _ _ _ Q.tangentC_in_plane hW'π).symm
    have hcomp := kleinsTriangle_comp_ba Q.tangentMeetAB_mem_plane
      (Q.diagAB_in_plane _ X.2) (Q.diagAB_in_plane _ hY) hnc W
    have hcomp_inner := planeHarmonicReflection_mirror_congr Q.tangentMeetAB_mem_plane
      (Plane.join_mem (Q.diagAB_in_plane _ X.2) (Q.diagAB_in_plane _ hY)
        (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc) Q.diagAB_in_plane
      Q.tangentMeetAB_not_mem_diagAB (join_eq_of_mem _ X.2 hY) W
    have hcomp_outer := planeHarmonicReflection_mirror_congr (Q.diagAB_in_plane _ hY)
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ X.2)
        (ne_of_not_collinear hnc).1)
      (not_mem_join_AB_of_not_collinear hnc) hy_in hY_not_y rfl W
    have hcomp_rhs := planeHarmonicReflection_mirror_congr (Q.diagAB_in_plane _ X.2)
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
        (ne_of_not_collinear hnc).2.1)
      (not_mem_join_AC_of_not_collinear hnc)
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
        (Q.reflection_ne_tangentMeetAB X.2))
      (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) rfl W'
    have hW_eq : planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
        (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
          (Q.reflection_ne_tangentMeetAB X.2))
        (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) W' =
        planeHarmonicReflection (Q.diagAB_in_plane _ hY) hy_in hY_not_y W := by
      calc planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
            (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
              (Q.reflection_ne_tangentMeetAB X.2))
            (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) W'
        _ = planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
              (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
                (ne_of_not_collinear hnc).2.1)
              (not_mem_join_AC_of_not_collinear hnc) W' := hcomp_rhs.symm
        _ = planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
              (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
                (ne_of_not_collinear hnc).2.1)
              (not_mem_join_AC_of_not_collinear hnc)
              (planeHarmonicReflection Q.tangentMeetAB_mem_plane
                (Plane.join_mem (Q.diagAB_in_plane _ X.2) (Q.diagAB_in_plane _ hY)
                  (ne_of_not_collinear hnc).2.2)
                (not_mem_join_BC_of_not_collinear hnc) W) := by
          dsimp only [W']; rw [hcomp_inner]
        _ = planeHarmonicReflection (Q.diagAB_in_plane _ hY)
              (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ X.2)
                (ne_of_not_collinear hnc).1)
              (not_mem_join_AB_of_not_collinear hnc) W := hcomp
        _ = planeHarmonicReflection (Q.diagAB_in_plane _ hY) hy_in hY_not_y W := hcomp_outer
    exact hWd.trans (hW'c.trans (by rw [hW_eq]))
  have hcx_mem : meetPoint (join_tangentMeetAB_ne_tangentC Q hY).symm
      (Plane.lines_meet Q.tangentC_in_plane
        (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY) _)) ∈ zc := by
    have hfix := planeHarmonicReflection_of_mem_mirror (Q.diagAB_in_plane _ X.2)
      (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
        (Q.reflection_ne_tangentMeetAB X.2))
      (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB)
      (meetPoint_mem_right (join_tangentMeetAB_ne_tangentC Q hY).symm
        (Plane.lines_meet Q.tangentC_in_plane
          (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY) _)))
    rw [← hfix]
    exact (mem_planeHarmonicReflectionLine_iff _ _ _ Q.tangentC_in_plane
      (Q.tangentC_in_plane _ (meetPoint_mem_left _ _))).mpr (meetPoint_mem_left _ _)
  have hdy_mem : meetPoint (join_tangentMeetAB_ne_tangentD Q X.2).symm
      (Plane.lines_meet Q.tangentD_in_plane
        (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ X.2) _)) ∈ zc := by
    have hfix := planeHarmonicReflection_of_mem_mirror (Q.diagAB_in_plane _ hY) hy_in hY_not_y
      (meetPoint_mem_right (join_tangentMeetAB_ne_tangentD Q X.2).symm
        (Plane.lines_meet Q.tangentD_in_plane
          (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ X.2) _)))
    rw [hzc_eq_d, ← hfix]
    exact (mem_planeHarmonicReflectionLine_iff _ _ _ Q.tangentD_in_plane
      (Q.tangentD_in_plane _ (meetPoint_mem_left _ _))).mpr (meetPoint_mem_left _ _)
  rw [hcTangentLine_apply_of_ne Q hXA hXB]
  exact join_eq_of_mem _ hcx_mem hdy_mem

/-- Every point `hcPoint π Q X` lies on its dual line `hcTangentLine π Q X`. -/
theorem hcPoint_mem_hcTangentLine [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : hcPoint π Q X ∈ hcTangentLine π Q X := by
  by_cases hXA : X.1 = Q.vA
  · rw [show X = ⟨Q.vA, Q.vA_mem_diagAB⟩ from Subtype.ext hXA, hcPoint_vA, hcTangentLine_vA]
    exact Q.vA_mem_tangentA
  · by_cases hXB : X.1 = Q.vB
    · rw [show X = ⟨Q.vB, Q.vB_mem_diagAB⟩ from Subtype.ext hXB, hcPoint_vB, hcTangentLine_vB]
      exact Q.vB_mem_tangentB
    · rw [hcPoint_eq_planeHarmonicReflection Q hXA hXB,
        hcTangentLine_eq_planeHarmonicReflectionLine Q hXA hXB]
      exact (mem_planeHarmonicReflectionLine_iff _ _ _ Q.tangentC_in_plane Q.vC_mem).mpr
        Q.vC_mem_tangentC

private lemma hcTangentLine_ne_sides_of_ne [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB)
    (hXQcd : X.1 ≠ Q.tangentMeetCD) (hXcen : X.1 ≠ Q.center) :
    let l := hcTangentLine π Q X
    l ≠ Q.tangentA ∧ l ≠ Q.tangentC ∧ l ≠ Q.tangentB ∧ l ≠ Q.tangentD := by
  intro l
  have hZl : hcPoint π Q X ∈ l := hcPoint_mem_hcTangentLine Q X
  have hZC : hcPoint π Q X ∈ harmonicCurve π Q := hcPoint_mem_harmonicCurve Q X
  refine ⟨fun h ↦ hXA ?_, fun h ↦ hXQcd ?_, fun h ↦ hXB ?_, fun h ↦ hXcen ?_⟩
  · have hEq : hcPointEquiv π Q X = hcPointEquiv π Q ⟨Q.vA, Q.vA_mem_diagAB⟩ := Subtype.ext (by
      rw [hcPointEquiv_apply, hcPointEquiv_apply, hcPoint_vA]
      exact eq_vA_of_mem_harmonicCurve_mem_tangentA hZC (h ▸ hZl))
    exact congrArg Subtype.val ((hcPointEquiv π Q).injective hEq)
  · have hEq : hcPointEquiv π Q X =
        hcPointEquiv π Q ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩ :=
      Subtype.ext (by
        rw [hcPointEquiv_apply, hcPointEquiv_apply, hcPoint_tangentMeetCD]
        exact eq_vC_of_mem_harmonicCurve_mem_tangentC hZC (h ▸ hZl))
    exact congrArg Subtype.val ((hcPointEquiv π Q).injective hEq)
  · have hEq : hcPointEquiv π Q X = hcPointEquiv π Q ⟨Q.vB, Q.vB_mem_diagAB⟩ := Subtype.ext (by
      rw [hcPointEquiv_apply, hcPointEquiv_apply, hcPoint_vB]
      exact eq_vB_of_mem_harmonicCurve_mem_tangentB hZC (h ▸ hZl))
    exact congrArg Subtype.val ((hcPointEquiv π Q).injective hEq)
  · have hEq : hcPointEquiv π Q X = hcPointEquiv π Q ⟨Q.center, Q.center_mem_diagAB⟩ :=
      Subtype.ext (by
        rw [hcPointEquiv_apply, hcPointEquiv_apply, hcPoint_center]
        exact eq_vD_of_mem_harmonicCurve_mem_tangentD hZC (h ▸ hZl))
    exact congrArg Subtype.val ((hcPointEquiv π Q).injective hEq)

/-- Every line produced by `hcTangentLine` belongs to `tangentBundle π Q`. -/
theorem hcTangentLine_mem_tangentBundle [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : hcTangentLine π Q X ∈ tangentBundle π Q := by
  by_cases hXA : X.1 = Q.vA
  · rw [show X = ⟨Q.vA, Q.vA_mem_diagAB⟩ from Subtype.ext hXA, hcTangentLine_vA]
    exact (mem_tangentBundle_iff).mpr
      (Q.tangentQuadrilateral_sA ▸ sA_mem_harmonicBundle Q.tangentQuadrilateral)
  · by_cases hXB : X.1 = Q.vB
    · rw [show X = ⟨Q.vB, Q.vB_mem_diagAB⟩ from Subtype.ext hXB, hcTangentLine_vB]
      exact (mem_tangentBundle_iff).mpr
        (Q.tangentQuadrilateral_sB ▸ sB_mem_harmonicBundle Q.tangentQuadrilateral)
    · by_cases hXQcd : X.1 = Q.tangentMeetCD
      · rw [show X = ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩ from Subtype.ext hXQcd,
          hcTangentLine_tangentMeetCD]
        exact (mem_tangentBundle_iff).mpr
          (Q.tangentQuadrilateral_sC ▸ sC_mem_harmonicBundle Q.tangentQuadrilateral)
      · by_cases hXcen : X.1 = Q.center
        · rw [show X = ⟨Q.center, Q.center_mem_diagAB⟩ from Subtype.ext hXcen,
            hcTangentLine_center]
          exact (mem_tangentBundle_iff).mpr
            (Q.tangentQuadrilateral_sD ▸ sD_mem_harmonicBundle Q.tangentQuadrilateral)
        · have hlπ : LineInPlane (hcTangentLine π Q X) π := hcTangentLine_in_plane Q X
          rw [mem_tangentBundle_iff, mem_harmonicBundle_iff]
          refine ⟨hlπ, Or.inr (Or.inr (Or.inr (Or.inr fun hlA hlC hlB hlD ↦ ?_)))⟩
          let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X.1
          have hY : Y ∈ Q.diagAB := lineHarmonicReflection_mem Q.vA_ne_vB X.2
          let x := join (L := L) (Q.reflection_ne_tangentMeetAB X.2)
          let y := join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q X.2)
          have hQab_not_l : Q.tangentMeetAB ∉ hcTangentLine π Q X := by
            intro hQab
            rw [hcTangentLine_eq_planeHarmonicReflectionLine Q hXA hXB] at hQab
            have hmem := (mem_planeHarmonicReflectionLine_iff (Q.diagAB_in_plane _ X.2)
              (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
                (Q.reflection_ne_tangentMeetAB X.2))
              (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB)
              Q.tangentC_in_plane Q.tangentMeetAB_mem_plane).mp
            rw [planeHarmonicReflection_of_mem_mirror _ _ _ (mem_join_left _)] at hmem
            exact Q.tangentMeetAB_not_mem_tangentC (hmem hQab)
          have hpencil : IsHarmonicPencil π Q.tangentA x Q.tangentB y := by
            have hharm := isHarmonicSet_swap_second_pair.mp
              (isHarmonicSet_lineHarmonicReflection Q.vA_ne_vB X.2)
            exact project_harmonicSet_to_pencil Q.diagAB_in_plane Q.tangentMeetAB_not_mem_diagAB
              Q.tangentMeetAB_mem_plane Q.tangentMeetAB_mem_tangentA (mem_join_left _)
              Q.tangentMeetAB_mem_tangentB (mem_join_left _)
              Q.vA_mem_diagAB Q.vB_mem_diagAB Q.vA_mem_tangentA (mem_join_right _)
              Q.vB_mem_tangentB (mem_join_right _) hharm
          have hcut := cut_harmonicPencil hpencil hlπ Q.tangentMeetAB_mem_tangentA
            (mem_join_left _) Q.tangentMeetAB_mem_tangentB (mem_join_left _) hQab_not_l
          have hx_pt : meetPoint (fun h : hcTangentLine π Q X = x ↦
                hQab_not_l (by rw [h]; exact mem_join_left _)) (Plane.lines_meet hlπ hpencil.2.1) =
              meetPoint hlC (Plane.lines_meet hlπ Q.tangentQuadrilateral.sC_in_plane) := by
            have hcx_l : meetPoint (join_tangentMeetAB_ne_tangentC Q hY).symm
                (Plane.lines_meet Q.tangentC_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
                  (Q.diagAB_in_plane _ hY) _)) ∈ hcTangentLine π Q X := by
              rw [hcTangentLine_apply_of_ne Q hXA hXB]; exact mem_join_left _
            exact (meetPoint_eq_of_mem _ _ hcx_l (meetPoint_mem_right _ _)).trans
              (meetPoint_eq_of_mem hlC (Plane.lines_meet hlπ Q.tangentQuadrilateral.sC_in_plane)
                hcx_l (by
                  rw [Q.tangentQuadrilateral_sC]
                  exact meetPoint_mem_left (join_tangentMeetAB_ne_tangentC Q hY).symm _)).symm
          have hy_pt : meetPoint (fun h : hcTangentLine π Q X = y ↦
                hQab_not_l (by rw [h]; exact mem_join_left _))
                (Plane.lines_meet hlπ hpencil.2.2.2.1) =
              meetPoint hlD (Plane.lines_meet hlπ Q.tangentQuadrilateral.sD_in_plane) := by
            have hdy_l : meetPoint (join_tangentMeetAB_ne_tangentD Q X.2).symm
                (Plane.lines_meet Q.tangentD_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
                  (Q.diagAB_in_plane _ X.2) _)) ∈ hcTangentLine π Q X := by
              rw [hcTangentLine_apply_of_ne Q hXA hXB]; exact mem_join_right _
            exact (meetPoint_eq_of_mem _ _ hdy_l (meetPoint_mem_right _ _)).trans
              (meetPoint_eq_of_mem hlD (Plane.lines_meet hlπ Q.tangentQuadrilateral.sD_in_plane)
                hdy_l (by
                  rw [Q.tangentQuadrilateral_sD]
                  exact meetPoint_mem_left (join_tangentMeetAB_ne_tangentD Q X.2).symm _)).symm
          have ha_pt : meetPoint (fun h : hcTangentLine π Q X = Q.tangentA ↦
                hQab_not_l (by rw [h]; exact Q.tangentMeetAB_mem_tangentA))
                (Plane.lines_meet hlπ hpencil.1) =
              meetPoint hlA (Plane.lines_meet hlπ Q.tangentQuadrilateral.sA_in_plane) :=
            meetPoint_eq_of_mem _ _ (meetPoint_mem_left _ _)
              (Q.tangentQuadrilateral_sA ▸ meetPoint_mem_right _ _)
          have hb_pt : meetPoint (fun h : hcTangentLine π Q X = Q.tangentB ↦
                hQab_not_l (by rw [h]; exact Q.tangentMeetAB_mem_tangentB))
                (Plane.lines_meet hlπ hpencil.2.2.1) =
              meetPoint hlB (Plane.lines_meet hlπ Q.tangentQuadrilateral.sB_in_plane) :=
            meetPoint_eq_of_mem _ _ (meetPoint_mem_left _ _)
              (Q.tangentQuadrilateral_sB ▸ meetPoint_mem_right _ _)
          rwa [ha_pt, hx_pt, hb_pt, hy_pt] at hcut

private lemma harmonicBundle_cut_points_ne [NonFano P L] {π : Plane P L} {W : Quadrilateral π}
    {l : L} (hl : l ∈ harmonicBundle π W) (hlA : l ≠ W.sA) (hlC : l ≠ W.sC)
    (hlB : l ≠ W.sB) (hlD : l ≠ W.sD) :
    let hlπ := harmonicBundle_in_plane hl
    let pA := meetPoint hlA (Plane.lines_meet hlπ W.sA_in_plane)
    let pC := meetPoint hlC (Plane.lines_meet hlπ W.sC_in_plane)
    let pB := meetPoint hlB (Plane.lines_meet hlπ W.sB_in_plane)
    let pD := meetPoint hlD (Plane.lines_meet hlπ W.sD_in_plane)
    pA ≠ pB ∧ pC ≠ pA ∧ pC ≠ pB ∧ pD ≠ pA ∧ pD ≠ pB ∧ pC ≠ pD := by
  intro hlπ pA pC pB pD
  have hharm : IsHarmonicSet (L := L) pA pC pB pD := by
    rcases ((mem_harmonicBundle_iff).mp hl).2 with h | h | h | h | hp
    exacts [absurd h hlA, absurd h hlC, absurd h hlB, absurd h hlD, hp hlA hlC hlB hlD]
  have hCA : pC ≠ pA := fun h ↦ by
    have hD : pD = pA := harmonicSet_unique (h ▸ hharm) (isHarmonicSet_left hharm.ne)
    exact W.generalPosition.2.1 ⟨pA, meetPoint_mem_right _ _, h ▸ meetPoint_mem_right _ _,
      hD ▸ meetPoint_mem_right _ _⟩
  have hCB : pC ≠ pB := fun h ↦ by
    have hD : pD = pB := harmonicSet_unique (h ▸ hharm) (isHarmonicSet_right hharm.ne)
    exact W.generalPosition.2.2.2 ⟨pB, h ▸ meetPoint_mem_right _ _, meetPoint_mem_right _ _,
      hD ▸ meetPoint_mem_right _ _⟩
  have ⟨_, _, _, _, _, _, hcases⟩ := hharm
  rcases hcases with ⟨hleft, _⟩ | ⟨hright, _⟩ | ⟨_, _, hDA, hDB, _⟩
  · exact absurd hleft hCA
  · exact absurd hright hCB
  · exact ⟨hharm.ne, hCA, hCB, hDA, hDB, (hharm.ne_of_ne_endpoints hCA hCB).symm⟩

private lemma not_mem_of_mem_tangentBundle_ne [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {l : L} (hl : l ∈ tangentBundle π Q) (hlA : l ≠ Q.tangentA) (hlC : l ≠ Q.tangentC)
    (hlB : l ≠ Q.tangentB) (hlD : l ≠ Q.tangentD) : Q.tangentMeetAB ∉ l := by
  intro hQab
  have hl' : l ∈ harmonicBundle π Q.tangentQuadrilateral := (mem_tangentBundle_iff).mp hl
  have hne := harmonicBundle_cut_points_ne hl'
    (Q.tangentQuadrilateral_sA ▸ hlA) (Q.tangentQuadrilateral_sC ▸ hlC)
    (Q.tangentQuadrilateral_sB ▸ hlB) (Q.tangentQuadrilateral_sD ▸ hlD)
  have hlπ := harmonicBundle_in_plane hl'
  have h1 : meetPoint (Q.tangentQuadrilateral_sA ▸ hlA)
      (Plane.lines_meet hlπ Q.tangentQuadrilateral.sA_in_plane) = Q.tangentMeetAB :=
    meetPoint_eq_of_mem _ _ hQab (Q.tangentQuadrilateral_sA ▸ Q.tangentMeetAB_mem_tangentA)
  have h2 : meetPoint (Q.tangentQuadrilateral_sB ▸ hlB)
      (Plane.lines_meet hlπ Q.tangentQuadrilateral.sB_in_plane) = Q.tangentMeetAB :=
    meetPoint_eq_of_mem _ _ hQab (Q.tangentQuadrilateral_sB ▸ Q.tangentMeetAB_mem_tangentB)
  exact hne.1 (h1.trans h2.symm)

private noncomputable def hcTangentLineInv {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    (l : L) (hl : l ∈ tangentBundle π Q) : {X : P // X ∈ Q.diagAB} := by
  classical
  exact if hlA : l = Q.tangentA then ⟨Q.vA, Q.vA_mem_diagAB⟩
  else if hlB : l = Q.tangentB then ⟨Q.vB, Q.vB_mem_diagAB⟩
  else if hlC : l = Q.tangentC then ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩
  else if hlD : l = Q.tangentD then ⟨Q.center, Q.center_mem_diagAB⟩
  else
    have hlπ := harmonicBundle_in_plane ((mem_tangentBundle_iff).mp hl)
    let pD := meetPoint hlD (Plane.lines_meet hlπ Q.tangentD_in_plane)
    have hQab_pD : Q.tangentMeetAB ≠ pD := fun h ↦ Q.tangentMeetAB_not_mem_tangentD
      (h ▸ meetPoint_mem_right _ _)
    have hy_ne_q : join (L := L) hQab_pD ≠ Q.diagAB :=
      fun h ↦ Q.tangentMeetAB_not_mem_diagAB (h ▸ mem_join_left _)
    let hy_π := Plane.join_mem Q.tangentMeetAB_mem_plane
      (Q.tangentD_in_plane _ (meetPoint_mem_right _ _)) hQab_pD
    ⟨meetPoint hy_ne_q (Plane.lines_meet hy_π Q.diagAB_in_plane), meetPoint_mem_right _ _⟩

private lemma hcTangentLineInv_eq_vA {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {l : L} (hl : l ∈ tangentBundle π Q) (h : l = Q.tangentA) :
    hcTangentLineInv Q l hl = ⟨Q.vA, Q.vA_mem_diagAB⟩ := by
  unfold hcTangentLineInv; rw [dite_eq_left h]

private lemma hcTangentLineInv_eq_vB {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {l : L} (hl : l ∈ tangentBundle π Q) (h : l = Q.tangentB) :
    hcTangentLineInv Q l hl = ⟨Q.vB, Q.vB_mem_diagAB⟩ := by
  unfold hcTangentLineInv
  rw [dite_eq_right (fun hA ↦ Q.tangentA_ne_tangentB (hA.symm.trans h)), dite_eq_left h]

private lemma hcTangentLineInv_eq_vC {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {l : L} (hl : l ∈ tangentBundle π Q) (h : l = Q.tangentC) :
    hcTangentLineInv Q l hl = ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩ := by
  unfold hcTangentLineInv
  rw [dite_eq_right (fun hA ↦ Q.tangentMeetAB_not_mem_tangentC
        (by rw [← h, hA]; exact Q.tangentMeetAB_mem_tangentA)),
    dite_eq_right (fun hB ↦ Q.tangentMeetAB_not_mem_tangentC
      (by rw [← h, hB]; exact Q.tangentMeetAB_mem_tangentB)),
    dite_eq_left h]

private lemma hcTangentLineInv_eq_vD {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {l : L} (hl : l ∈ tangentBundle π Q) (h : l = Q.tangentD) :
    hcTangentLineInv Q l hl = ⟨Q.center, Q.center_mem_diagAB⟩ := by
  unfold hcTangentLineInv
  rw [dite_eq_right (fun hA ↦ Q.tangentMeetAB_not_mem_tangentD
        (by rw [← h, hA]; exact Q.tangentMeetAB_mem_tangentA)),
    dite_eq_right (fun hB ↦ Q.tangentMeetAB_not_mem_tangentD
      (by rw [← h, hB]; exact Q.tangentMeetAB_mem_tangentB)),
    dite_eq_right (fun hC ↦ Q.tangentC_ne_tangentD (hC.symm.trans h)), dite_eq_left h]

private lemma hcTangentLineInv_of_ne {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {l : L} (hl : l ∈ tangentBundle π Q) (hlA : l ≠ Q.tangentA) (hlB : l ≠ Q.tangentB)
    (hlC : l ≠ Q.tangentC) (hlD : l ≠ Q.tangentD) :
    hcTangentLineInv Q l hl =
      let hlπ := harmonicBundle_in_plane ((mem_tangentBundle_iff).mp hl)
      let pD := meetPoint hlD (Plane.lines_meet hlπ Q.tangentD_in_plane)
      have hQab_pD : Q.tangentMeetAB ≠ pD := fun h ↦ Q.tangentMeetAB_not_mem_tangentD
        (h ▸ meetPoint_mem_right _ _)
      have hy_ne_q : join (L := L) hQab_pD ≠ Q.diagAB :=
        fun h ↦ Q.tangentMeetAB_not_mem_diagAB (h ▸ mem_join_left _)
      let hy_π := Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.tangentD_in_plane _ (meetPoint_mem_right _ _)) hQab_pD
      ⟨meetPoint hy_ne_q (Plane.lines_meet hy_π Q.diagAB_in_plane), meetPoint_mem_right _ _⟩ := by
  unfold hcTangentLineInv
  rw [dite_eq_right hlA, dite_eq_right hlB, dite_eq_right hlC, dite_eq_right hlD]

/-- **Parametrization bijection for the tangent bundle** (`HarmonicCurves.tex`, lines 201–211):
`hcTangentLine` gives `{X : P // X ∈ Q.diagAB} ≃ {l : L // l ∈ tangentBundle π Q}`. -/
noncomputable def hcTangentLineEquiv (π : Plane P L) [NonFano P L] (Q : Quadrangle π) :
    {X : P // X ∈ Q.diagAB} ≃ {l : L // l ∈ tangentBundle π Q} := by
  refine
    { toFun := fun X ↦ ⟨hcTangentLine π Q X, hcTangentLine_mem_tangentBundle Q X⟩
      invFun := fun l ↦ hcTangentLineInv Q l.1 l.2
      left_inv := ?_
      right_inv := ?_ }
  · intro ⟨x, hx⟩; apply Subtype.ext; dsimp only
    by_cases hXA : x = Q.vA
    · subst hXA
      exact congrArg Subtype.val (hcTangentLineInv_eq_vA Q _ (hcTangentLine_vA Q))
    · by_cases hXB : x = Q.vB
      · subst hXB
        exact congrArg Subtype.val (hcTangentLineInv_eq_vB Q _ (hcTangentLine_vB Q))
      · by_cases hXQcd : x = Q.tangentMeetCD
        · subst hXQcd
          exact congrArg Subtype.val (hcTangentLineInv_eq_vC Q _ (hcTangentLine_tangentMeetCD Q))
        · by_cases hXcen : x = Q.center
          · subst hXcen
            exact congrArg Subtype.val (hcTangentLineInv_eq_vD Q _ (hcTangentLine_center Q))
          · have hne := hcTangentLine_ne_sides_of_ne Q (X := ⟨x, hx⟩) hXA hXB hXQcd hXcen
            rw [hcTangentLineInv_of_ne Q _ hne.1 hne.2.2.1 hne.2.1 hne.2.2.2]; dsimp only
            let y := join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q hx)
            have hdy_l : meetPoint (join_tangentMeetAB_ne_tangentD Q hx).symm
                (Plane.lines_meet Q.tangentD_in_plane
                  (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hx) _)) ∈
                hcTangentLine π Q ⟨x, hx⟩ := by
              rw [hcTangentLine_apply_of_ne Q hXA hXB]; exact mem_join_right _
            let pD := meetPoint hne.2.2.2
              (Plane.lines_meet (harmonicBundle_in_plane ((mem_tangentBundle_iff).mp
                (hcTangentLine_mem_tangentBundle Q ⟨x, hx⟩))) Q.tangentD_in_plane)
            have hpD_eq : pD =
                meetPoint (join_tangentMeetAB_ne_tangentD Q hx).symm
                  (Plane.lines_meet Q.tangentD_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
                    (Q.diagAB_in_plane _ hx) _)) :=
              meetPoint_eq_of_mem _ _ hdy_l (meetPoint_mem_left _ _)
            have hQab_pD : Q.tangentMeetAB ≠ pD :=
              fun h ↦ Q.tangentMeetAB_not_mem_tangentD (h ▸ meetPoint_mem_right _ _)
            have hy_eq : join (L := L) hQab_pD = y :=
              join_eq_of_mem _ (mem_join_left _)
                (hpD_eq ▸ meetPoint_mem_right (join_tangentMeetAB_ne_tangentD Q hx).symm
                  (Plane.lines_meet Q.tangentD_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
                    (Q.diagAB_in_plane _ hx) _)))
            exact meetPoint_eq_of_mem _ _
              (hy_eq ▸ mem_join_right (tangentMeetAB_ne_of_mem_diagAB Q hx)) hx
  · intro ⟨l, hl⟩; apply Subtype.ext; dsimp only
    by_cases hlA : l = Q.tangentA
    · rw [hcTangentLineInv_eq_vA Q _ hlA, hcTangentLine_vA, hlA]
    · by_cases hlB : l = Q.tangentB
      · rw [hcTangentLineInv_eq_vB Q _ hlB, hcTangentLine_vB, hlB]
      · by_cases hlC : l = Q.tangentC
        · rw [hcTangentLineInv_eq_vC Q _ hlC, hcTangentLine_tangentMeetCD, hlC]
        · by_cases hlD : l = Q.tangentD
          · rw [hcTangentLineInv_eq_vD Q _ hlD, hcTangentLine_center, hlD]
          · rw [hcTangentLineInv_of_ne Q _ hlA hlB hlC hlD]; dsimp only
            have hl' : l ∈ harmonicBundle π Q.tangentQuadrilateral :=
              (mem_tangentBundle_iff).mp hl
            have hlπ := harmonicBundle_in_plane hl'
            have hlA' : l ≠ Q.tangentQuadrilateral.sA := by rwa [Q.tangentQuadrilateral_sA]
            have hlC' : l ≠ Q.tangentQuadrilateral.sC := by rwa [Q.tangentQuadrilateral_sC]
            have hlB' : l ≠ Q.tangentQuadrilateral.sB := by rwa [Q.tangentQuadrilateral_sB]
            have hlD' : l ≠ Q.tangentQuadrilateral.sD := by rwa [Q.tangentQuadrilateral_sD]
            have hcut_ne' := harmonicBundle_cut_points_ne hl' hlA' hlC' hlB' hlD'
            have hQab_not_l := not_mem_of_mem_tangentBundle_ne Q hl hlA hlC hlB hlD
            let pA := meetPoint hlA (Plane.lines_meet hlπ Q.tangentA_in_plane)
            let pC := meetPoint hlC (Plane.lines_meet hlπ Q.tangentC_in_plane)
            let pB := meetPoint hlB (Plane.lines_meet hlπ Q.tangentB_in_plane)
            let pD := meetPoint hlD (Plane.lines_meet hlπ Q.tangentD_in_plane)
            have hpA_eq : pA = meetPoint hlA'
                (Plane.lines_meet hlπ Q.tangentQuadrilateral.sA_in_plane) :=
              (meetPoint_eq_of_mem hlA' _ (meetPoint_mem_left _ _)
                (by rw [Q.tangentQuadrilateral_sA]; exact meetPoint_mem_right _ _)).symm
            have hpC_eq : pC = meetPoint hlC'
                (Plane.lines_meet hlπ Q.tangentQuadrilateral.sC_in_plane) :=
              (meetPoint_eq_of_mem hlC' _ (meetPoint_mem_left _ _)
                (by rw [Q.tangentQuadrilateral_sC]; exact meetPoint_mem_right _ _)).symm
            have hpB_eq : pB = meetPoint hlB'
                (Plane.lines_meet hlπ Q.tangentQuadrilateral.sB_in_plane) :=
              (meetPoint_eq_of_mem hlB' _ (meetPoint_mem_left _ _)
                (by rw [Q.tangentQuadrilateral_sB]; exact meetPoint_mem_right _ _)).symm
            have hpD_eq : pD = meetPoint hlD'
                (Plane.lines_meet hlπ Q.tangentQuadrilateral.sD_in_plane) :=
              (meetPoint_eq_of_mem hlD' _ (meetPoint_mem_left _ _)
                (by rw [Q.tangentQuadrilateral_sD]; exact meetPoint_mem_right _ _)).symm
            have hcut_ne : pA ≠ pB ∧ pC ≠ pA ∧ pC ≠ pB ∧ pD ≠ pA ∧ pD ≠ pB ∧ pC ≠ pD := by
              simpa only [← hpA_eq, ← hpC_eq, ← hpB_eq, ← hpD_eq] using hcut_ne'
            have hharm_l : IsHarmonicSet (L := L) pA pC pB pD := by
              rw [hpA_eq, hpC_eq, hpB_eq, hpD_eq]
              rcases ((mem_harmonicBundle_iff).mp hl').2 with h | h | h | h | hp
              exacts [absurd h hlA', absurd h hlC', absurd h hlB', absurd h hlD',
                hp hlA' hlC' hlB' hlD']
            have hQab_pC : Q.tangentMeetAB ≠ pC :=
              fun h ↦ Q.tangentMeetAB_not_mem_tangentC (by rw [h]; exact meetPoint_mem_right _ _)
            have hQab_pD : Q.tangentMeetAB ≠ pD :=
              fun h ↦ Q.tangentMeetAB_not_mem_tangentD (by rw [h]; exact meetPoint_mem_right _ _)
            let x' := join (L := L) hQab_pC
            let y' := join (L := L) hQab_pD
            have hx'π : LineInPlane x' π := Plane.join_mem Q.tangentMeetAB_mem_plane
              (Q.tangentC_in_plane _ (meetPoint_mem_right _ _)) hQab_pC
            have hy'π : LineInPlane y' π := Plane.join_mem Q.tangentMeetAB_mem_plane
              (Q.tangentD_in_plane _ (meetPoint_mem_right _ _)) hQab_pD
            have hpencil : IsHarmonicPencil π Q.tangentA x' Q.tangentB y' :=
              project_harmonicSet_to_pencil hlπ hQab_not_l Q.tangentMeetAB_mem_plane
                Q.tangentMeetAB_mem_tangentA (mem_join_left _) Q.tangentMeetAB_mem_tangentB
                (mem_join_left _) (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)
                (meetPoint_mem_right _ _) (mem_join_right _) (meetPoint_mem_right _ _)
                (mem_join_right _) hharm_l
            have hcut_q := cut_harmonicPencil hpencil Q.diagAB_in_plane
              Q.tangentMeetAB_mem_tangentA (mem_join_left _) Q.tangentMeetAB_mem_tangentB
              (mem_join_left _) Q.tangentMeetAB_not_mem_diagAB
            have hqA : meetPoint (fun h : Q.diagAB = Q.tangentA ↦
                  Q.tangentMeetAB_not_mem_diagAB (h ▸ Q.tangentMeetAB_mem_tangentA))
                (Plane.lines_meet Q.diagAB_in_plane hpencil.1) = Q.vA :=
              meetPoint_eq_of_mem _ _ Q.vA_mem_diagAB Q.vA_mem_tangentA
            have hqB : meetPoint (fun h : Q.diagAB = Q.tangentB ↦
                  Q.tangentMeetAB_not_mem_diagAB (h ▸ Q.tangentMeetAB_mem_tangentB))
                (Plane.lines_meet Q.diagAB_in_plane hpencil.2.2.1) = Q.vB :=
              meetPoint_eq_of_mem _ _ Q.vB_mem_diagAB Q.vB_mem_tangentB
            let hy_ne_q : y' ≠ Q.diagAB :=
              fun h ↦ Q.tangentMeetAB_not_mem_diagAB (h ▸ mem_join_left _)
            let X := meetPoint hy_ne_q (Plane.lines_meet hy'π Q.diagAB_in_plane)
            have hX : X ∈ Q.diagAB := meetPoint_mem_right _ _
            have hY_q : meetPoint (fun h : Q.diagAB = x' ↦
                  Q.tangentMeetAB_not_mem_diagAB (h ▸ mem_join_left _))
                (Plane.lines_meet Q.diagAB_in_plane hpencil.2.1) =
                lineHarmonicReflection (L := L) Q.vA_ne_vB X := by
              have hX_eq : meetPoint (fun h : Q.diagAB = y' ↦
                    Q.tangentMeetAB_not_mem_diagAB (h ▸ mem_join_left _))
                  (Plane.lines_meet Q.diagAB_in_plane hpencil.2.2.2.1) = X :=
                meetPoint_eq_of_mem _ _ (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)
              rw [hqA, hqB, hX_eq] at hcut_q
              exact (eq_lineHarmonicReflection_iff Q.vA_ne_vB hX).mpr
                (isHarmonicSet_swap_second_pair.mp hcut_q)
            have hXA : X ≠ Q.vA := fun h ↦ hcut_ne.2.2.2.1 (by
              have hy_a : y' = Q.tangentA :=
                (join_eq_of_mem (tangentMeetAB_ne_of_mem_diagAB Q Q.vA_mem_diagAB)
                  (mem_join_left _) (h ▸ meetPoint_mem_left _ _)).symm.trans
                  (join_eq_of_mem (tangentMeetAB_ne_of_mem_diagAB Q Q.vA_mem_diagAB)
                    Q.tangentMeetAB_mem_tangentA Q.vA_mem_tangentA)
              exact (meetPoint_eq_of_mem hlA (Plane.lines_meet hlπ Q.tangentA_in_plane)
                (meetPoint_mem_left _ _) (hy_a ▸ mem_join_right _)).symm)
            have hXB : X ≠ Q.vB := fun h ↦ hcut_ne.2.2.2.2.1 (by
              have hy_b : y' = Q.tangentB :=
                (join_eq_of_mem (tangentMeetAB_ne_of_mem_diagAB Q Q.vB_mem_diagAB)
                  (mem_join_left _) (h ▸ meetPoint_mem_left _ _)).symm.trans
                  (join_eq_of_mem (tangentMeetAB_ne_of_mem_diagAB Q Q.vB_mem_diagAB)
                    Q.tangentMeetAB_mem_tangentB Q.vB_mem_tangentB)
              exact (meetPoint_eq_of_mem hlB (Plane.lines_meet hlπ Q.tangentB_in_plane)
                (meetPoint_mem_left _ _) (hy_b ▸ mem_join_right _)).symm)
            rw [hcTangentLine_apply_of_ne Q hXA hXB]
            have hx_eq : join (L := L) (Q.reflection_ne_tangentMeetAB hX) = x' :=
              join_eq_of_mem (Q.reflection_ne_tangentMeetAB hX) (mem_join_left _)
                (hY_q ▸ meetPoint_mem_right _ _)
            have hy_eq : join (L := L) (tangentMeetAB_ne_of_mem_diagAB Q hX) = y' :=
              join_eq_of_mem (tangentMeetAB_ne_of_mem_diagAB Q hX) (mem_join_left _)
                (meetPoint_mem_left _ _)
            have hpC_meet : meetPoint (join_tangentMeetAB_ne_tangentC Q
                  (lineHarmonicReflection_mem Q.vA_ne_vB hX)).symm
                (Plane.lines_meet Q.tangentC_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
                  (Q.diagAB_in_plane _ (lineHarmonicReflection_mem Q.vA_ne_vB hX)) _)) = pC :=
              meetPoint_eq_of_mem _ _ (meetPoint_mem_right _ _)
                (hx_eq.symm ▸ mem_join_right _)
            have hpD_meet : meetPoint (join_tangentMeetAB_ne_tangentD Q hX).symm
                (Plane.lines_meet Q.tangentD_in_plane (Plane.join_mem Q.tangentMeetAB_mem_plane
                  (Q.diagAB_in_plane _ hX) _)) = pD :=
              meetPoint_eq_of_mem _ _ (meetPoint_mem_right _ _)
                (hy_eq.symm ▸ mem_join_right _)
            refine Eq.trans ?_ (join_eq_of_mem hcut_ne.2.2.2.2.2
              (meetPoint_mem_left _ _) (meetPoint_mem_left _ _))
            refine (join_eq_of_mem hcut_ne.2.2.2.2.2 ?_ ?_).symm
            · rw [← hpC_meet]; exact mem_join_left _
            · rw [← hpD_meet]; exact mem_join_right _

@[simp] lemma hcTangentLineEquiv_apply {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : (hcTangentLineEquiv π Q X : L) = hcTangentLine π Q X := by
  unfold hcTangentLineEquiv; rfl

/-- **Duality bijection** (`HarmonicCurves.tex`, Lemma `Lemma_Dualidad`, lines 197–211):
pairs `{Z : P // Z ∈ harmonicCurve π Q}` with `{l : L // l ∈ tangentBundle π Q}` by
`(hcPointEquiv π Q).symm.trans (hcTangentLineEquiv π Q)`. -/
noncomputable def dualityEquiv (π : Plane P L) [NonFano P L] (Q : Quadrangle π) :
    {Z : P // Z ∈ harmonicCurve π Q} ≃ {l : L // l ∈ tangentBundle π Q} :=
  (hcPointEquiv π Q).symm.trans (hcTangentLineEquiv π Q)

lemma dualityEquiv_def (π : Plane P L) [NonFano P L] (Q : Quadrangle π) :
    dualityEquiv π Q = (hcPointEquiv π Q).symm.trans (hcTangentLineEquiv π Q) := by
  unfold dualityEquiv; rfl

lemma dualityEquiv_mem [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    (Z : {Z : P // Z ∈ harmonicCurve π Q}) : (Z : P) ∈ (dualityEquiv π Q Z : L) := by
  let X := (hcPointEquiv π Q).symm Z
  have hZ : (Z : P) = hcPoint π Q X := by
    have h1 := congrArg Subtype.val ((hcPointEquiv π Q).apply_symm_apply Z).symm
    rwa [hcPointEquiv_apply] at h1
  rw [dualityEquiv_def, Equiv.trans_apply, hcTangentLineEquiv_apply, hZ]
  exact hcPoint_mem_hcTangentLine Q X

@[simp] lemma dualityEquiv_vA {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (dualityEquiv π Q ⟨Q.vA, vA_mem_harmonicCurve Q⟩ : L) = Q.tangentA := by
  rw [dualityEquiv_def, Equiv.trans_apply, hcPointEquiv_symm_vA, hcTangentLineEquiv_apply,
    hcTangentLine_vA]

@[simp] lemma dualityEquiv_vB {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (dualityEquiv π Q ⟨Q.vB, vB_mem_harmonicCurve Q⟩ : L) = Q.tangentB := by
  rw [dualityEquiv_def, Equiv.trans_apply, hcPointEquiv_symm_vB, hcTangentLineEquiv_apply,
    hcTangentLine_vB]

@[simp] lemma dualityEquiv_vC {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (dualityEquiv π Q ⟨Q.vC, vC_mem_harmonicCurve Q⟩ : L) = Q.tangentC := by
  rw [dualityEquiv_def, Equiv.trans_apply, hcPointEquiv_symm_vC, hcTangentLineEquiv_apply,
    hcTangentLine_tangentMeetCD]

@[simp] lemma dualityEquiv_vD {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (dualityEquiv π Q ⟨Q.vD, vD_mem_harmonicCurve Q⟩ : L) = Q.tangentD := by
  rw [dualityEquiv_def, Equiv.trans_apply, hcPointEquiv_symm_vD, hcTangentLineEquiv_apply,
    hcTangentLine_center]

/-- **Duality Lemma (`Lemma_Dualidad`)** (`HarmonicCurves.tex`, Section 3, lines 197–211):
points of `harmonicCurve π Q` are paired bijectively by incidence with lines in its tangent
bundle `tangentBundle π Q`, sending the quadrangle vertices to the four generating tangents. -/
theorem dualityLemma [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    ∃ e : {Z : P // Z ∈ harmonicCurve π Q} ≃ {l : L // l ∈ tangentBundle π Q},
      (∀ Z, (Z : P) ∈ (e Z : L)) ∧
      (e ⟨Q.vA, vA_mem_harmonicCurve Q⟩ : L) = Q.tangentA ∧
      (e ⟨Q.vC, vC_mem_harmonicCurve Q⟩ : L) = Q.tangentC ∧
      (e ⟨Q.vB, vB_mem_harmonicCurve Q⟩ : L) = Q.tangentB ∧
      (e ⟨Q.vD, vD_mem_harmonicCurve Q⟩ : L) = Q.tangentD :=
  ⟨dualityEquiv π Q, dualityEquiv_mem Q, dualityEquiv_vA Q, dualityEquiv_vC Q,
    dualityEquiv_vB Q, dualityEquiv_vD Q⟩

end DualityLemma

section AConstruction

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

lemma aConstruction_not_mem_x [NonFano P L] {A B Q₀ X : P} {hAB : A ≠ B}
    (hQ₀_not : Q₀ ∉ join (L := L) hAB) (hX : X ∈ join (L := L) hAB) (hXA : X ≠ A) (hXB : X ≠ B)
    (hQ₀Y : Q₀ ≠ lineHarmonicReflection (L := L) hAB X) :
    X ∉ join (L := L) hQ₀Y := fun hXx ↦ by
  have hXY : X ≠ lineHarmonicReflection (L := L) hAB X :=
    (lineHarmonicReflection_ne_self hAB hX hXA hXB).symm
  have hx_q : join (L := L) hQ₀Y = join (L := L) hAB :=
    (join_eq_of_mem hXY hXx (mem_join_right hQ₀Y)).symm.trans
      (join_eq_of_mem hXY hX (lineHarmonicReflection_mem hAB hX))
  exact hQ₀_not (hx_q ▸ mem_join_left hQ₀Y)

/-- **A-construction** (`HarmonicCurves.tex`, Section 3, Eq. (2), lines 212–216):
the locus `{C · ρ_{X, x} | X ∈ (A ∨ B) \ {A, B}} ∪ {A, B}` where `x = (X · ρ_{A, B}) ∨ (a ∧ b)`,
depending only on three non-collinear points `A, C, B` and two tangent lines `a, b` at `A, B`. -/
noncomputable def aConstruction (π : Plane P L) [NonFano P L]
    {A C B : P} {a b : L} (hAπ : A ∈ π) (_hCπ : C ∈ π) (hBπ : B ∈ π)
    (hnc : ¬ Collinear (L := L) A C B) (haπ : LineInPlane a π) (hbπ : LineInPlane b π)
    (hab : a ≠ b)
    (hQ₀_not : meetPoint hab (Plane.lines_meet haπ hbπ) ∉
      join (L := L) (ne_of_not_collinear hnc).2.1) : Set P :=
  let hAB := (ne_of_not_collinear hnc).2.1
  let q := join (L := L) hAB
  let Q₀ := meetPoint hab (Plane.lines_meet haπ hbπ)
  have hQ₀π : Q₀ ∈ π := haπ _ (meetPoint_mem_left _ _)
  have hqπ : LineInPlane q π := Plane.join_mem hAπ hBπ hAB
  {Z : P | Z = A ∨ Z = B ∨ ∃ (X : P) (hX : X ∈ q) (hXA : X ≠ A) (hXB : X ≠ B),
    let Y := lineHarmonicReflection (L := L) hAB X
    have hQ₀Y : Q₀ ≠ Y := fun h ↦ hQ₀_not (by
      dsimp only [Q₀, Y] at h; rw [h]; exact lineHarmonicReflection_mem hAB hX)
    Z = planeHarmonicReflection (hqπ _ hX)
      (Plane.join_mem hQ₀π (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQ₀Y)
      (aConstruction_not_mem_x hQ₀_not hX hXA hXB hQ₀Y) C}

lemma aConstruction_def (π : Plane P L) [NonFano P L]
    {A C B : P} {a b : L} (hAπ : A ∈ π) (hCπ : C ∈ π) (hBπ : B ∈ π)
    (hnc : ¬ Collinear (L := L) A C B) (haπ : LineInPlane a π) (hbπ : LineInPlane b π)
    (hab : a ≠ b)
    (hQ₀_not : meetPoint hab (Plane.lines_meet haπ hbπ) ∉
      join (L := L) (ne_of_not_collinear hnc).2.1) :
    aConstruction π hAπ hCπ hBπ hnc haπ hbπ hab hQ₀_not =
      let hAB := (ne_of_not_collinear hnc).2.1
      let q := join (L := L) hAB
      let Q₀ := meetPoint hab (Plane.lines_meet haπ hbπ)
      have hQ₀π : Q₀ ∈ π := haπ _ (meetPoint_mem_left _ _)
      have hqπ : LineInPlane q π := Plane.join_mem hAπ hBπ hAB
      {Z : P | Z = A ∨ Z = B ∨ ∃ (X : P) (hX : X ∈ q) (hXA : X ≠ A) (hXB : X ≠ B),
        let Y := lineHarmonicReflection (L := L) hAB X
        have hQ₀Y : Q₀ ≠ Y := fun h ↦ hQ₀_not (by
          dsimp only [Q₀, Y] at h; rw [h]; exact lineHarmonicReflection_mem hAB hX)
        Z = planeHarmonicReflection (hqπ _ hX)
          (Plane.join_mem hQ₀π (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQ₀Y)
          (aConstruction_not_mem_x hQ₀_not hX hXA hXB hQ₀Y) C} := by
  unfold aConstruction; rfl

@[simp] lemma mem_aConstruction_iff (π : Plane P L) [NonFano P L]
    {A C B : P} {a b : L} (hAπ : A ∈ π) (hCπ : C ∈ π) (hBπ : B ∈ π)
    (hnc : ¬ Collinear (L := L) A C B) (haπ : LineInPlane a π) (hbπ : LineInPlane b π)
    (hab : a ≠ b)
    (hQ₀_not : meetPoint hab (Plane.lines_meet haπ hbπ) ∉
      join (L := L) (ne_of_not_collinear hnc).2.1) {Z : P} :
    Z ∈ aConstruction π hAπ hCπ hBπ hnc haπ hbπ hab hQ₀_not ↔
      let hAB := (ne_of_not_collinear hnc).2.1
      let q := join (L := L) hAB
      let Q₀ := meetPoint hab (Plane.lines_meet haπ hbπ)
      have hQ₀π : Q₀ ∈ π := haπ _ (meetPoint_mem_left _ _)
      have hqπ : LineInPlane q π := Plane.join_mem hAπ hBπ hAB
      Z = A ∨ Z = B ∨ ∃ (X : P) (hX : X ∈ q) (hXA : X ≠ A) (hXB : X ≠ B),
        let Y := lineHarmonicReflection (L := L) hAB X
        have hQ₀Y : Q₀ ≠ Y := fun h ↦ hQ₀_not (by
          dsimp only [Q₀, Y] at h; rw [h]; exact lineHarmonicReflection_mem hAB hX)
        Z = planeHarmonicReflection (hqπ _ hX)
          (Plane.join_mem hQ₀π (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQ₀Y)
          (aConstruction_not_mem_x hQ₀_not hX hXA hXB hQ₀Y) C := by
  unfold aConstruction; rfl

/-- The A-construction from `Q.vA, Q.vC, Q.vB` and `Q.tangentA, Q.tangentB` equals
`harmonicCurve π Q` (`HarmonicCurves.tex`, Eq. (2), lines 212–216). -/
theorem aConstruction_eq_harmonicCurve [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    aConstruction π Q.vA_mem Q.vC_mem Q.vB_mem Q.generalPosition.1
      Q.tangentA_in_plane Q.tangentB_in_plane Q.tangentA_ne_tangentB
      (Q.tangentMeetAB_def ▸ Q.tangentMeetAB_not_mem_diagAB) = harmonicCurve π Q := by
  ext Z
  rw [mem_aConstruction_iff]
  constructor
  · rintro (rfl | rfl | ⟨X, hX, hXA, hXB, rfl⟩)
    · exact vA_mem_harmonicCurve Q
    · exact vB_mem_harmonicCurve Q
    · have hX' : X ∈ Q.diagAB := Q.diagAB_def.symm ▸ hX
      have hm : join (L := L) (fun h : meetPoint Q.tangentA_ne_tangentB
            (Plane.lines_meet Q.tangentA_in_plane Q.tangentB_in_plane) =
            lineHarmonicReflection (L := L) (ne_of_not_collinear Q.generalPosition.1).2.1 X ↦
            (Q.tangentMeetAB_def ▸ Q.tangentMeetAB_not_mem_diagAB)
              (by rw [h]; exact lineHarmonicReflection_mem _ hX)) =
          join (L := L) (Q.reflection_ne_tangentMeetAB hX') :=
        join_eq_of_mem _ (Q.tangentMeetAB_def ▸ mem_join_left _) (mem_join_right _)
      rw [planeHarmonicReflection_mirror_congr _ _ _
            (Plane.join_mem Q.tangentMeetAB_mem_plane
              (Q.diagAB_in_plane _ (lineHarmonicReflection_mem Q.vA_ne_vB hX'))
              (Q.reflection_ne_tangentMeetAB hX'))
            (Q.not_mem_join_tangentMeetAB_reflection hX' hXA hXB) hm Q.vC,
        ← hcPoint_eq_planeHarmonicReflection Q (X := ⟨X, hX'⟩) hXA hXB]
      exact hcPoint_mem_harmonicCurve Q ⟨X, hX'⟩
  · intro hZ
    obtain ⟨⟨X, hX⟩, hXZ⟩ := (hcPointEquiv π Q).surjective ⟨Z, hZ⟩
    have hZ_eq : Z = hcPoint π Q ⟨X, hX⟩ := by
      have h1 := (congrArg Subtype.val hXZ).symm
      rwa [hcPointEquiv_apply] at h1
    subst hZ_eq
    by_cases hXA : X = Q.vA
    · left; rw [show (⟨X, hX⟩ : {x : P // x ∈ Q.diagAB}) = ⟨Q.vA, Q.vA_mem_diagAB⟩ from
        Subtype.ext hXA, hcPoint_vA]
    · by_cases hXB : X = Q.vB
      · right; left; rw [show (⟨X, hX⟩ : {x : P // x ∈ Q.diagAB}) = ⟨Q.vB, Q.vB_mem_diagAB⟩ from
          Subtype.ext hXB, hcPoint_vB]
      · right; right
        have hX' : X ∈ join (L := L) (ne_of_not_collinear Q.generalPosition.1).2.1 :=
          Q.diagAB_def ▸ hX
        have hne_right : meetPoint Q.tangentA_ne_tangentB
            (Plane.lines_meet Q.tangentA_in_plane Q.tangentB_in_plane) ≠
            lineHarmonicReflection (L := L) (ne_of_not_collinear Q.generalPosition.1).2.1 X :=
          fun h ↦ (Q.tangentMeetAB_def ▸ Q.tangentMeetAB_not_mem_diagAB)
            (by rw [h]; exact lineHarmonicReflection_mem _ hX')
        have hQab_mem : Q.tangentMeetAB ∈ join (L := L) hne_right :=
          Q.tangentMeetAB_def.symm ▸ mem_join_left hne_right
        have hm : join (L := L) (Q.reflection_ne_tangentMeetAB hX) = join (L := L) hne_right :=
          join_eq_of_mem _ hQab_mem (mem_join_right hne_right)
        exact ⟨X, hX', hXA, hXB, (hcPoint_eq_planeHarmonicReflection Q (X := ⟨X, hX⟩) hXA hXB).trans
          (planeHarmonicReflection_mirror_congr _ _ _ _ _ hm Q.vC)⟩

/-- Given three non-collinear points `A, C, B ∈ π` and two tangents `a, b ⊂ π` (`A ∈ a`,
`B ∈ b`, `a ≠ b`, `Q₀ := a ∧ b ∉ A ∨ B`, `C ∉ a`, `C ∉ b`), putting `D = C · ρ_{Q₀, A ∨ B}`
yields a quadrangle `Q` with `Q.tangentA = a`, `Q.tangentB = b`, and
`harmonicCurve π Q = aConstruction ...`. -/
theorem quadrangle_of_aConstruction [NonFano P L] {π : Plane P L}
    {A C B : P} {a b : L} (hAπ : A ∈ π) (hCπ : C ∈ π) (hBπ : B ∈ π)
    (hnc : ¬ Collinear (L := L) A C B) (haπ : LineInPlane a π) (hbπ : LineInPlane b π)
    (hAa : A ∈ a) (hBb : B ∈ b) (hab : a ≠ b)
    (hQ₀_not : meetPoint hab (Plane.lines_meet haπ hbπ) ∉
      join (L := L) (ne_of_not_collinear hnc).2.1)
    (hCa : C ∉ a) (hCb : C ∉ b) :
    let hAB := (ne_of_not_collinear hnc).2.1
    let D := planeHarmonicReflection (haπ _ (meetPoint_mem_left _ _))
      (Plane.join_mem hAπ hBπ hAB) hQ₀_not C
    ∃ Q : Quadrangle π, Q.vA = A ∧ Q.vC = C ∧ Q.vB = B ∧ Q.vD = D ∧
      Q.tangentA = a ∧ Q.tangentB = b ∧
      harmonicCurve π Q = aConstruction π hAπ hCπ hBπ hnc haπ hbπ hab hQ₀_not := by
  intro hAB D
  let Q₀ := meetPoint hab (Plane.lines_meet haπ hbπ)
  have hQ₀π : Q₀ ∈ π := haπ _ (meetPoint_mem_left _ _)
  have hqπ : LineInPlane (join (L := L) hAB) π := Plane.join_mem hAπ hBπ hAB
  have hDπ : D ∈ π := planeHarmonicReflection_mem_plane hQ₀π hqπ hQ₀_not hCπ
  have hCq : C ∉ join (L := L) hAB := not_mem_join_AC_of_not_collinear hnc
  have hCQ₀ : C ≠ Q₀ := fun h ↦ hCa (h ▸ meetPoint_mem_left _ _)
  have hDC : D ≠ C := by
    have hM := meetPoint_mem_right
      (fun h : join (L := L) hCQ₀ = join (L := L) hAB ↦ hCq (h ▸ mem_join_left _))
      (Plane.lines_meet (Plane.join_mem hCπ hQ₀π hCQ₀) hqπ)
    have hCM : C ≠ meetPoint _ (Plane.lines_meet (Plane.join_mem hCπ hQ₀π hCQ₀) hqπ) :=
      fun h ↦ hCq (h ▸ hM)
    dsimp only [D]
    exact (planeHarmonicReflection_isHarmonicSet hQ₀π hqπ hQ₀_not hCπ hCQ₀
      (meetPoint_mem_left _ _) hM).ne_of_ne_endpoints hCQ₀ hCM
  have hQ₀_mem_CD : Q₀ ∈ join (L := L) hDC := by
    have hD_join : D ∈ join (L := L) hCQ₀ := by
      dsimp only [D]; exact planeHarmonicReflection_mem_join hQ₀π hqπ hQ₀_not hCπ hCQ₀
    have hj : join (L := L) hDC = join (L := L) hCQ₀ :=
      join_eq_of_mem hDC hD_join (mem_join_left hCQ₀)
    rw [hj]; exact mem_join_right hCQ₀
  have hQ₀A : Q₀ ≠ A := fun h ↦ hQ₀_not (by dsimp only [Q₀] at h; rw [h]; exact mem_join_left hAB)
  have hQ₀B : Q₀ ≠ B := fun h ↦ hQ₀_not (by dsimp only [Q₀] at h; rw [h]; exact mem_join_right hAB)
  have ha_eq : a = join (L := L) hQ₀A := join_eq_of_mem hQ₀A (meetPoint_mem_left _ _) hAa |>.symm
  have hb_eq : b = join (L := L) hQ₀B := join_eq_of_mem hQ₀B (meetPoint_mem_right _ _) hBb |>.symm
  have hgp : GeneralPosition (L := L) A C B D := by
    refine ⟨hnc, ?_, ?_, ?_⟩
    · rintro ⟨l, hAl, hCl, hDl⟩
      have hQ₀_l : Q₀ ∈ l := (join_eq_of_mem hDC hDl hCl).symm ▸ hQ₀_mem_CD
      exact hCa (ha_eq ▸ mem_join_of_mem hQ₀A hQ₀_l hAl hCl)
    · rintro ⟨l, hAl, hBl, hDl⟩
      have hDl_q : D ∈ join (L := L) hAB := (join_eq_of_mem hAB hAl hBl).symm ▸ hDl
      exact hCq ((planeHarmonicReflection_involutive hQ₀π hqπ hQ₀_not C) ▸
        (planeHarmonicReflection_of_mem_mirror hQ₀π hqπ hQ₀_not hDl_q) ▸ hDl_q)
    · rintro ⟨l, hCl, hBl, hDl⟩
      have hQ₀_l : Q₀ ∈ l := (join_eq_of_mem hDC hDl hCl).symm ▸ hQ₀_mem_CD
      exact hCb (hb_eq ▸ mem_join_of_mem hQ₀B hQ₀_l hBl hCl)
  let Q : Quadrangle π := ⟨A, C, B, D, hAπ, hCπ, hBπ, hDπ, hgp⟩
  have hQ₀_not_AC : Q₀ ∉ Q.sideAC :=
    fun h ↦ hCa (ha_eq ▸ mem_join_of_mem hQ₀A h (mem_join_left Q.vA_ne_vC)
      (mem_join_right Q.vA_ne_vC))
  have hQ₀_not_CB : Q₀ ∉ Q.sideCB :=
    fun h ↦ hCb (hb_eq ▸ mem_join_of_mem hQ₀B h (mem_join_right Q.vC_ne_vB)
      (mem_join_left Q.vC_ne_vB))
  have hta : Q.tangentA = a := by
    have hp := planeHarmonicReflection_isHarmonicPencil_of_not_mem hQ₀π hqπ hQ₀_not
      Q.sideAC_in_plane (fun h ↦ (not_mem_join_AC_of_not_collinear hnc) (h ▸ mem_join_right _))
      hQ₀_not_AC
    have hmA : meetPoint (fun h : Q.sideAC = join (L := L) hAB ↦
          (not_mem_join_AC_of_not_collinear hnc) (h ▸ mem_join_right _))
        (Plane.lines_meet Q.sideAC_in_plane hqπ) = A :=
      meetPoint_eq_of_mem _ _ (mem_join_left _) (mem_join_left _)
    have hρAC : planeHarmonicReflectionLine hQ₀π hqπ hQ₀_not Q.sideAC_in_plane = Q.sideDA := by
      refine join_eq_of_mem Q.vD_ne_vA ?_ ?_ |>.symm
      · exact (mem_planeHarmonicReflectionLine_iff hQ₀π hqπ hQ₀_not Q.sideAC_in_plane hCπ).mpr
          (mem_join_right _)
      · have hfix := planeHarmonicReflection_of_mem_mirror hQ₀π hqπ hQ₀_not (mem_join_left hAB)
        have h1 := (mem_planeHarmonicReflectionLine_iff hQ₀π hqπ hQ₀_not Q.sideAC_in_plane hAπ).mpr
          (mem_join_left _)
        rwa [hfix] at h1
    rw [hρAC] at hp
    have hpen_a : IsHarmonicPencil π Q.sideAC Q.diagAB Q.sideDA a := by
      dsimp only at hp
      have hjoin_eq : join (L := L) (fun h : meetPoint (fun h : Q.sideAC = join (L := L) hAB ↦
            (not_mem_join_AC_of_not_collinear hnc) (h ▸ mem_join_right _))
          (Plane.lines_meet Q.sideAC_in_plane hqπ) = Q₀ ↦
          hQ₀_not (by dsimp only [Q₀] at h; rw [← h]; exact meetPoint_mem_right _ _)) = a := by
        refine join_eq_of_mem _ ?_ (meetPoint_mem_left _ _)
        rw [hmA]; exact hAa
      rw [hjoin_eq] at hp
      rwa [Q.diagAB_def]
    exact harmonicPencil_unique Q.isHarmonicPencil_tangentA hpen_a
  have htb : Q.tangentB = b := by
    have hp := planeHarmonicReflection_isHarmonicPencil_of_not_mem hQ₀π hqπ hQ₀_not
      Q.sideCB_in_plane (fun h ↦ (not_mem_join_AC_of_not_collinear hnc) (h ▸ mem_join_left _))
      hQ₀_not_CB
    have hmB : meetPoint (fun h : Q.sideCB = join (L := L) hAB ↦
          (not_mem_join_AC_of_not_collinear hnc) (h ▸ mem_join_left _))
        (Plane.lines_meet Q.sideCB_in_plane hqπ) = B :=
      meetPoint_eq_of_mem _ _ (mem_join_right _) (mem_join_right _)
    have hρCB : planeHarmonicReflectionLine hQ₀π hqπ hQ₀_not Q.sideCB_in_plane = Q.sideBD := by
      refine join_eq_of_mem Q.vB_ne_vD ?_ ?_ |>.symm
      · have hfix := planeHarmonicReflection_of_mem_mirror hQ₀π hqπ hQ₀_not (mem_join_right hAB)
        have h1 := (mem_planeHarmonicReflectionLine_iff hQ₀π hqπ hQ₀_not Q.sideCB_in_plane hBπ).mpr
          (mem_join_right _)
        rwa [hfix] at h1
      · exact (mem_planeHarmonicReflectionLine_iff hQ₀π hqπ hQ₀_not Q.sideCB_in_plane hCπ).mpr
          (mem_join_left _)
    rw [hρCB] at hp
    have hpen_b : IsHarmonicPencil π Q.sideCB Q.diagAB Q.sideBD b := by
      dsimp only at hp
      have hjoin_eq : join (L := L) (fun h : meetPoint (fun h : Q.sideCB = join (L := L) hAB ↦
            (not_mem_join_AC_of_not_collinear hnc) (h ▸ mem_join_left _))
          (Plane.lines_meet Q.sideCB_in_plane hqπ) = Q₀ ↦
          hQ₀_not (by dsimp only [Q₀] at h; rw [← h]; exact meetPoint_mem_right _ _)) = b := by
        refine join_eq_of_mem _ ?_ (meetPoint_mem_right _ _)
        rw [hmB]; exact hBb
      rw [hjoin_eq] at hp
      rwa [Q.diagAB_def]
    exact harmonicPencil_unique Q.isHarmonicPencil_tangentB hpen_b
  refine ⟨Q, rfl, rfl, rfl, rfl, hta, htb, ?_⟩
  ext Z
  rw [← aConstruction_eq_harmonicCurve Q, mem_aConstruction_iff, mem_aConstruction_iff]
  have hQ₀_eq : Q.tangentMeetAB = Q₀ :=
    (meetPoint_eq_of_mem hab (Plane.lines_meet haπ hbπ)
      (hta ▸ Q.tangentMeetAB_mem_tangentA) (htb ▸ Q.tangentMeetAB_mem_tangentB)).symm
  have hQab_eq : meetPoint Q.tangentA_ne_tangentB
      (Plane.lines_meet Q.tangentA_in_plane Q.tangentB_in_plane) = Q₀ :=
    Q.tangentMeetAB_def ▸ hQ₀_eq
  have hmirror : ∀ (X : P) (hX : X ∈ join (L := L) hAB) (hXA : X ≠ A) (hXB : X ≠ B),
      let Qab := meetPoint Q.tangentA_ne_tangentB
        (Plane.lines_meet Q.tangentA_in_plane Q.tangentB_in_plane)
      let Y := lineHarmonicReflection (L := L) hAB X
      have hQab_not : Qab ∉ join (L := L) hAB := by
        dsimp only [Qab]; rw [← Q.tangentMeetAB_def, ← Q.diagAB_def]
        exact Q.tangentMeetAB_not_mem_diagAB
      have hQabπ : Qab ∈ π := by
        dsimp only [Qab]; rw [← Q.tangentMeetAB_def]; exact Q.tangentMeetAB_mem_plane
      have hQabY : Qab ≠ Y := fun h ↦ hQab_not (by rw [h]; exact lineHarmonicReflection_mem hAB hX)
      have hQ₀Y : Q₀ ≠ Y := fun h ↦ hQ₀_not (by
        dsimp only [Q₀, Y] at h; rw [h]; exact lineHarmonicReflection_mem hAB hX)
      planeHarmonicReflection (hqπ _ hX)
        (Plane.join_mem hQabπ (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQabY)
        (aConstruction_not_mem_x hQab_not hX hXA hXB hQabY) C =
      planeHarmonicReflection (hqπ _ hX)
        (Plane.join_mem hQ₀π (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQ₀Y)
        (aConstruction_not_mem_x hQ₀_not hX hXA hXB hQ₀Y) C := by
    intro X hX hXA hXB Qab Y hQab_not hQabπ hQabY hQ₀Y
    exact planeHarmonicReflection_mirror_congr (hqπ _ hX)
      (Plane.join_mem hQabπ (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQabY)
      (aConstruction_not_mem_x hQab_not hX hXA hXB hQabY)
      (Plane.join_mem hQ₀π (hqπ _ (lineHarmonicReflection_mem hAB hX)) hQ₀Y)
      (aConstruction_not_mem_x hQ₀_not hX hXA hXB hQ₀Y)
      (join_eq_of_mem hQ₀Y (by rw [← hQab_eq]; exact mem_join_left _) (mem_join_right _)).symm C
  constructor
  · rintro (rfl | rfl | ⟨X, hX, hXA, hXB, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨X, hX, hXA, hXB, hmirror X hX hXA hXB⟩)
  · rintro (rfl | rfl | ⟨X, hX, hXA, hXB, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨X, hX, hXA, hXB, (hmirror X hX hXA hXB).symm⟩)

end AConstruction

section ProjectionInvariance

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

lemma perspPoint_ne {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x y : P} (hx : x ∈ π₁) (hy : y ∈ π₁) (hxy : x ≠ y) :
    perspPoint hO₁ hO₂ hx ≠ perspPoint hO₁ hO₂ hy :=
  fun h ↦ hxy (perspPoint_injective hO₁ hO₂ hx hy h)

lemma existsUnique_perspLine {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l : L} (hl₁ : LineInPlane l π₁) :
    ∃! l' : L, LineInPlane l' π₂ ∧
      ∀ X (hX : X ∈ π₁), X ∈ l ↔ perspPoint hO₁ hO₂ hX ∈ l' := by
  obtain ⟨A, B, _, hAB, _, _, hAl, hBl, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
  have hA₁ : A ∈ π₁ := hl₁ A hAl; have hB₁ : B ∈ π₁ := hl₁ B hBl
  have hA'B' := perspPoint_ne hO₁ hO₂ hA₁ hB₁ hAB
  let l' := join (L := L) hA'B'
  have hl'₂ : LineInPlane l' π₂ :=
    Plane.join_mem (perspPoint_mem_plane hO₁ hO₂ hA₁) (perspPoint_mem_plane hO₁ hO₂ hB₁) hA'B'
  have hiff : ∀ X (hX : X ∈ π₁), X ∈ l ↔ perspPoint hO₁ hO₂ hX ∈ l' := by
    intro X hX; constructor
    · intro hXl
      obtain ⟨_, h1, h2, h3⟩ := perspPoint_collinear hO₁ hO₂ hA₁ hB₁ hX ⟨l, hAl, hBl, hXl⟩
      exact mem_join_of_mem hA'B' h1 h2 h3
    · intro hX'l'
      obtain ⟨_, h1, h2, h3⟩ := perspPoint_collinear hO₂ hO₁ (perspPoint_mem_plane hO₁ hO₂ hA₁)
        (perspPoint_mem_plane hO₁ hO₂ hB₁) (perspPoint_mem_plane hO₁ hO₂ hX)
        ⟨l', mem_join_left hA'B', mem_join_right hA'B', hX'l'⟩
      rw [perspPoint_inv hO₁ hO₂ hA₁] at h1
      rw [perspPoint_inv hO₁ hO₂ hB₁] at h2
      rw [perspPoint_inv hO₁ hO₂ hX] at h3
      exact (join_eq_of_mem hAB hAl hBl).symm ▸ mem_join_of_mem hAB h1 h2 h3
  refine ⟨l', ⟨hl'₂, hiff⟩, fun l₁ ⟨_, hl₁_iff⟩ ↦ ?_⟩
  exact (join_eq_of_mem hA'B' ((hl₁_iff A hA₁).mp hAl) ((hl₁_iff B hB₁).mp hBl)).symm

/-- Perspective projection of a line `l ⊂ π₁` from `O ∉ π₁, π₂` onto `π₂`
(`HarmonicCurves.tex`, line 218). -/
noncomputable def perspLine {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l : L} (hl₁ : LineInPlane l π₁) : L :=
  (existsUnique_perspLine hO₁ hO₂ hl₁).choose

lemma perspLine_in_plane {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l : L} (hl₁ : LineInPlane l π₁) : LineInPlane (perspLine hO₁ hO₂ hl₁) π₂ :=
  (existsUnique_perspLine hO₁ hO₂ hl₁).choose_spec.1.1

@[simp] lemma mem_perspLine_iff {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l : L} (hl₁ : LineInPlane l π₁) {X : P} (hX : X ∈ π₁) :
    perspPoint hO₁ hO₂ hX ∈ perspLine hO₁ hO₂ hl₁ ↔ X ∈ l :=
  ((existsUnique_perspLine hO₁ hO₂ hl₁).choose_spec.1.2 X hX).symm

lemma eq_perspLine_iff {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l l' : L} (hl₁ : LineInPlane l π₁) :
    l' = perspLine hO₁ hO₂ hl₁ ↔ LineInPlane l' π₂ ∧
      ∀ X (hX : X ∈ π₁), X ∈ l ↔ perspPoint hO₁ hO₂ hX ∈ l' :=
  ⟨fun h ↦ h ▸ (existsUnique_perspLine hO₁ hO₂ hl₁).choose_spec.1,
    fun h ↦ (existsUnique_perspLine hO₁ hO₂ hl₁).choose_spec.2 l' h⟩

@[simp] lemma perspLine_inv {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l : L} (hl₁ : LineInPlane l π₁) :
    perspLine hO₂ hO₁ (perspLine_in_plane hO₁ hO₂ hl₁) = l := by
  symm; refine (eq_perspLine_iff hO₂ hO₁ _).mpr ⟨hl₁, fun Y hY ↦ ?_⟩
  conv_lhs => rw [← perspPoint_inv hO₂ hO₁ hY]
  exact mem_perspLine_iff hO₁ hO₂ hl₁ (perspPoint_mem_plane hO₂ hO₁ hY)

lemma perspLine_inj {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l₁ l₂ : L} (hl₁ : LineInPlane l₁ π₁) (hl₂ : LineInPlane l₂ π₁)
    (heq : perspLine hO₁ hO₂ hl₁ = perspLine hO₁ hO₂ hl₂) : l₁ = l₂ := by
  have hcongr : ∀ {m₁ m₂ : L} (hm₁ : LineInPlane m₁ π₂) (hm₂ : LineInPlane m₂ π₂),
      m₁ = m₂ → perspLine hO₂ hO₁ hm₁ = perspLine hO₂ hO₁ hm₂ := fun _ _ h ↦ by subst h; rfl
  rw [← perspLine_inv hO₁ hO₂ hl₁, ← perspLine_inv hO₁ hO₂ hl₂]
  exact hcongr (perspLine_in_plane hO₁ hO₂ hl₁) (perspLine_in_plane hO₁ hO₂ hl₂) heq

lemma perspLine_join {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {a b : P} (ha : a ∈ π₁) (hb : b ∈ π₁) (hab : a ≠ b) :
    perspLine hO₁ hO₂ (Plane.join_mem ha hb hab) =
      join (L := L) (perspPoint_ne hO₁ hO₂ ha hb hab) := by
  symm; refine join_eq_of_mem _ ?_ ?_
  · rw [mem_perspLine_iff hO₁ hO₂ _ ha]; exact mem_join_left hab
  · rw [mem_perspLine_iff hO₁ hO₂ _ hb]; exact mem_join_right hab

private lemma perspPoint_isHarmonicPencil_mp [NonFano P L] {O : P} {π₁ π₂ : Plane P L}
    (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂) {a c b d : L}
    (ha : LineInPlane a π₁) (hc : LineInPlane c π₁)
    (hb : LineInPlane b π₁) (hd : LineInPlane d π₁)
    (hp : IsHarmonicPencil π₁ a c b d) :
    IsHarmonicPencil π₂ (perspLine hO₁ hO₂ ha) (perspLine hO₁ hO₂ hc)
      (perspLine hO₁ hO₂ hb) (perspLine hO₁ hO₂ hd) := by
  have ⟨_, _, _, _, hab, ⟨C, hCa, hCc, hCb, hCd⟩, _⟩ := hp
  have hC₁ : C ∈ π₁ := ha C hCa
  obtain ⟨l, hl₁, hCl⟩ := exists_lineInPlane_not_mem π₁ C
  have hcut := cut_harmonicPencil hp hl₁ hCa hCc hCb hCd hCl
  let A₀ := meetPoint (fun h : l = a ↦ hCl (by rw [h]; exact hCa)) (Plane.lines_meet hl₁ ha)
  let C₀ := meetPoint (fun h : l = c ↦ hCl (by rw [h]; exact hCc)) (Plane.lines_meet hl₁ hc)
  let B₀ := meetPoint (fun h : l = b ↦ hCl (by rw [h]; exact hCb)) (Plane.lines_meet hl₁ hb)
  let D₀ := meetPoint (fun h : l = d ↦ hCl (by rw [h]; exact hCd)) (Plane.lines_meet hl₁ hd)
  have hharm' := perspPoint_isHarmonicSet hO₁ hO₂ (hl₁ A₀ (meetPoint_mem_left _ _))
    (hl₁ C₀ (meetPoint_mem_left _ _)) (hl₁ B₀ (meetPoint_mem_left _ _))
    (hl₁ D₀ (meetPoint_mem_left _ _)) hcut
  have hC'_not : perspPoint hO₁ hO₂ hC₁ ∉ perspLine hO₁ hO₂ hl₁ := by
    rw [mem_perspLine_iff hO₁ hO₂ hl₁ hC₁]; exact hCl
  exact project_harmonicSet_to_pencil (perspLine_in_plane hO₁ hO₂ hl₁) hC'_not
    (perspPoint_mem_plane hO₁ hO₂ hC₁)
    ((mem_perspLine_iff hO₁ hO₂ ha hC₁).mpr hCa) ((mem_perspLine_iff hO₁ hO₂ hc hC₁).mpr hCc)
    ((mem_perspLine_iff hO₁ hO₂ hb hC₁).mpr hCb) ((mem_perspLine_iff hO₁ hO₂ hd hC₁).mpr hCd)
    ((mem_perspLine_iff hO₁ hO₂ hl₁ _).mpr (meetPoint_mem_left _ _))
    ((mem_perspLine_iff hO₁ hO₂ hl₁ _).mpr (meetPoint_mem_left _ _))
    ((mem_perspLine_iff hO₁ hO₂ ha _).mpr (meetPoint_mem_right _ _))
    ((mem_perspLine_iff hO₁ hO₂ hc _).mpr (meetPoint_mem_right _ _))
    ((mem_perspLine_iff hO₁ hO₂ hb _).mpr (meetPoint_mem_right _ _))
    ((mem_perspLine_iff hO₁ hO₂ hd _).mpr (meetPoint_mem_right _ _)) hharm'

/-- Perspective projection between planes preserves harmonic pencils (`HarmonicCurves.tex`,
line 218). -/
theorem perspPoint_isHarmonicPencil_iff [NonFano P L] {O : P} {π₁ π₂ : Plane P L}
    (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂) {a c b d : L}
    (ha : LineInPlane a π₁) (hc : LineInPlane c π₁)
    (hb : LineInPlane b π₁) (hd : LineInPlane d π₁) :
    IsHarmonicPencil π₂ (perspLine hO₁ hO₂ ha) (perspLine hO₁ hO₂ hc)
      (perspLine hO₁ hO₂ hb) (perspLine hO₁ hO₂ hd) ↔
    IsHarmonicPencil π₁ a c b d := by
  refine ⟨fun hp ↦ ?_, perspPoint_isHarmonicPencil_mp hO₁ hO₂ ha hc hb hd⟩
  have hp' := perspPoint_isHarmonicPencil_mp hO₂ hO₁ (perspLine_in_plane hO₁ hO₂ ha)
    (perspLine_in_plane hO₁ hO₂ hc) (perspLine_in_plane hO₁ hO₂ hb)
    (perspLine_in_plane hO₁ hO₂ hd) hp
  rwa [perspLine_inv, perspLine_inv, perspLine_inv, perspLine_inv] at hp'

private lemma not_collinear_persp {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {a b c : P} (ha : a ∈ π₁) (hb : b ∈ π₁) (hc : c ∈ π₁) (hnc : ¬ Collinear (L := L) a b c) :
    ¬ Collinear (L := L) (perspPoint hO₁ hO₂ ha) (perspPoint hO₁ hO₂ hb)
      (perspPoint hO₁ hO₂ hc) := fun hcol ↦ by
  have h := perspPoint_collinear hO₂ hO₁ (perspPoint_mem_plane hO₁ hO₂ ha)
    (perspPoint_mem_plane hO₁ hO₂ hb) (perspPoint_mem_plane hO₁ hO₂ hc) hcol
  simp only [perspPoint_inv] at h
  exact hnc h

/-- Image of a quadrangle `Q : Quadrangle π₁` under perspective projection from `O ∉ π₁, π₂`. -/
noncomputable def perspQuadrangle {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (Q : Quadrangle π₁) : Quadrangle π₂ where
  vA := perspPoint hO₁ hO₂ Q.vA_mem
  vC := perspPoint hO₁ hO₂ Q.vC_mem
  vB := perspPoint hO₁ hO₂ Q.vB_mem
  vD := perspPoint hO₁ hO₂ Q.vD_mem
  vA_mem := perspPoint_mem_plane hO₁ hO₂ Q.vA_mem
  vC_mem := perspPoint_mem_plane hO₁ hO₂ Q.vC_mem
  vB_mem := perspPoint_mem_plane hO₁ hO₂ Q.vB_mem
  vD_mem := perspPoint_mem_plane hO₁ hO₂ Q.vD_mem
  generalPosition :=
    ⟨not_collinear_persp hO₁ hO₂ Q.vA_mem Q.vC_mem Q.vB_mem Q.generalPosition.1,
     not_collinear_persp hO₁ hO₂ Q.vA_mem Q.vC_mem Q.vD_mem Q.generalPosition.2.1,
     not_collinear_persp hO₁ hO₂ Q.vA_mem Q.vB_mem Q.vD_mem Q.generalPosition.2.2.1,
     not_collinear_persp hO₁ hO₂ Q.vC_mem Q.vB_mem Q.vD_mem Q.generalPosition.2.2.2⟩

@[simp] lemma perspQuadrangle_vA {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (Q : Quadrangle π₁) : (perspQuadrangle hO₁ hO₂ Q).vA = perspPoint hO₁ hO₂ Q.vA_mem := by
  unfold perspQuadrangle; rfl
@[simp] lemma perspQuadrangle_vC {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (Q : Quadrangle π₁) : (perspQuadrangle hO₁ hO₂ Q).vC = perspPoint hO₁ hO₂ Q.vC_mem := by
  unfold perspQuadrangle; rfl
@[simp] lemma perspQuadrangle_vB {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (Q : Quadrangle π₁) : (perspQuadrangle hO₁ hO₂ Q).vB = perspPoint hO₁ hO₂ Q.vB_mem := by
  unfold perspQuadrangle; rfl
@[simp] lemma perspQuadrangle_vD {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (Q : Quadrangle π₁) : (perspQuadrangle hO₁ hO₂ Q).vD = perspPoint hO₁ hO₂ Q.vD_mem := by
  unfold perspQuadrangle; rfl

/-- **Projection invariance of harmonic curves** (`HarmonicCurves.tex`, Section 3, line 218):
for `Z ∈ π₁`, `perspPoint hO₁ hO₂ hZ ∈ harmonicCurve π₂ (perspQuadrangle hO₁ hO₂ Q)` iff
`Z ∈ harmonicCurve π₁ Q`. -/
theorem perspPoint_mem_harmonicCurve_iff [NonFano P L] {O : P} {π₁ π₂ : Plane P L}
    (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂) (Q : Quadrangle π₁) {Z : P} (hZ : Z ∈ π₁) :
    perspPoint hO₁ hO₂ hZ ∈ harmonicCurve π₂ (perspQuadrangle hO₁ hO₂ Q) ↔
      Z ∈ harmonicCurve π₁ Q := by
  rw [mem_harmonicCurve_iff, mem_harmonicCurve_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hZ, ?_⟩, fun ⟨_, h⟩ ↦ ⟨perspPoint_mem_plane hO₁ hO₂ hZ, ?_⟩⟩
  · rcases h with hA | hC | hB | hD | hp
    · exact Or.inl (perspPoint_injective hO₁ hO₂ hZ Q.vA_mem hA)
    · exact Or.inr (Or.inl (perspPoint_injective hO₁ hO₂ hZ Q.vC_mem hC))
    · exact Or.inr (Or.inr (Or.inl (perspPoint_injective hO₁ hO₂ hZ Q.vB_mem hB)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (perspPoint_injective hO₁ hO₂ hZ Q.vD_mem hD))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr fun hZA hZC hZB hZD ↦ ?_)))
      have hp' : IsHarmonicPencil π₂ (join (L := L) (perspPoint_ne hO₁ hO₂ hZ Q.vA_mem hZA))
          (join (L := L) (perspPoint_ne hO₁ hO₂ hZ Q.vC_mem hZC))
          (join (L := L) (perspPoint_ne hO₁ hO₂ hZ Q.vB_mem hZB))
          (join (L := L) (perspPoint_ne hO₁ hO₂ hZ Q.vD_mem hZD)) := by
        have h0 := hp (perspQuadrangle_vA hO₁ hO₂ Q ▸ perspPoint_ne hO₁ hO₂ hZ Q.vA_mem hZA)
          (perspQuadrangle_vC hO₁ hO₂ Q ▸ perspPoint_ne hO₁ hO₂ hZ Q.vC_mem hZC)
          (perspQuadrangle_vB hO₁ hO₂ Q ▸ perspPoint_ne hO₁ hO₂ hZ Q.vB_mem hZB)
          (perspQuadrangle_vD hO₁ hO₂ Q ▸ perspPoint_ne hO₁ hO₂ hZ Q.vD_mem hZD)
        simpa only [perspQuadrangle_vA, perspQuadrangle_vC, perspQuadrangle_vB,
          perspQuadrangle_vD] using h0
      rw [← perspLine_join hO₁ hO₂ hZ Q.vA_mem hZA, ← perspLine_join hO₁ hO₂ hZ Q.vC_mem hZC,
        ← perspLine_join hO₁ hO₂ hZ Q.vB_mem hZB, ← perspLine_join hO₁ hO₂ hZ Q.vD_mem hZD] at hp'
      exact (perspPoint_isHarmonicPencil_iff hO₁ hO₂ _ _ _ _).mp hp'
  · rcases h with rfl | rfl | rfl | rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr fun hZA' hZC' hZB' hZD' ↦ ?_)))
      have hZA : Z ≠ Q.vA := fun h ↦ hZA' (by subst h; rfl)
      have hZC : Z ≠ Q.vC := fun h ↦ hZC' (by subst h; rfl)
      have hZB : Z ≠ Q.vB := fun h ↦ hZB' (by subst h; rfl)
      have hZD : Z ≠ Q.vD := fun h ↦ hZD' (by subst h; rfl)
      have hp' := (perspPoint_isHarmonicPencil_iff hO₁ hO₂ (Plane.join_mem hZ Q.vA_mem hZA)
        (Plane.join_mem hZ Q.vC_mem hZC) (Plane.join_mem hZ Q.vB_mem hZB)
        (Plane.join_mem hZ Q.vD_mem hZD)).mpr (hp hZA hZC hZB hZD)
      rw [perspLine_join hO₁ hO₂ hZ Q.vA_mem hZA, perspLine_join hO₁ hO₂ hZ Q.vC_mem hZC,
        perspLine_join hO₁ hO₂ hZ Q.vB_mem hZB, perspLine_join hO₁ hO₂ hZ Q.vD_mem hZD] at hp'
      simpa only [perspQuadrangle_vA, perspQuadrangle_vC, perspQuadrangle_vB,
        perspQuadrangle_vD] using hp'

/-- **Set-image formulation of projection invariance** (`HarmonicCurves.tex`, line 218):
perspective projection from `O ∉ π₁, π₂` maps `harmonicCurve π₁ Q` onto
`harmonicCurve π₂ (perspQuadrangle hO₁ hO₂ Q)`. -/
theorem perspPoint_image_harmonicCurve [NonFano P L] {O : P} {π₁ π₂ : Plane P L}
    (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂) (Q : Quadrangle π₁) :
    {Z' : P | ∃ (Z : P) (hZ : Z ∈ harmonicCurve π₁ Q),
      Z' = perspPoint hO₁ hO₂ (harmonicCurve_subset_plane hZ)} =
      harmonicCurve π₂ (perspQuadrangle hO₁ hO₂ Q) := by
  ext Z'; constructor
  · rintro ⟨Z, hZ, rfl⟩
    exact (perspPoint_mem_harmonicCurve_iff hO₁ hO₂ Q (harmonicCurve_subset_plane hZ)).mpr hZ
  · intro hZ'
    have hZ'_π₂ : Z' ∈ π₂ := harmonicCurve_subset_plane hZ'
    let Z := perspPoint hO₂ hO₁ hZ'_π₂
    have hZ_eq : perspPoint hO₁ hO₂ (perspPoint_mem_plane hO₂ hO₁ hZ'_π₂) = Z' :=
      perspPoint_inv hO₂ hO₁ hZ'_π₂
    have hZ : Z ∈ harmonicCurve π₁ Q :=
      (perspPoint_mem_harmonicCurve_iff hO₁ hO₂ Q (perspPoint_mem_plane hO₂ hO₁ hZ'_π₂)).mp
        (hZ_eq.symm ▸ hZ')
    exact ⟨Z, hZ, hZ_eq.symm⟩

private lemma perspLine_not_concurrent {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {a b c : L} (ha : LineInPlane a π₁) (hb : LineInPlane b π₁) (hc : LineInPlane c π₁)
    (hnc : ¬ Concurrent (P := P) a b c) :
    ¬ Concurrent (P := P) (perspLine hO₁ hO₂ ha) (perspLine hO₁ hO₂ hb)
      (perspLine hO₁ hO₂ hc) := by
  rintro ⟨p', hp'a, hp'b, hp'c⟩
  have hp'π₂ : p' ∈ π₂ := perspLine_in_plane hO₁ hO₂ ha _ hp'a
  let p := perspPoint hO₂ hO₁ hp'π₂
  have hp₁ : p ∈ π₁ := perspPoint_mem_plane hO₂ hO₁ hp'π₂
  have hpp' : perspPoint hO₁ hO₂ hp₁ = p' := perspPoint_inv hO₂ hO₁ hp'π₂
  exact hnc ⟨p, (mem_perspLine_iff hO₁ hO₂ ha hp₁).mp (hpp'.symm ▸ hp'a),
    (mem_perspLine_iff hO₁ hO₂ hb hp₁).mp (hpp'.symm ▸ hp'b),
    (mem_perspLine_iff hO₁ hO₂ hc hp₁).mp (hpp'.symm ▸ hp'c)⟩

/-- Image of a quadrilateral `W : Quadrilateral π₁` under perspective projection from
`O ∉ π₁, π₂`. -/
noncomputable def perspQuadrilateral {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (W : Quadrilateral π₁) : Quadrilateral π₂ where
  sA := perspLine hO₁ hO₂ W.sA_in_plane
  sC := perspLine hO₁ hO₂ W.sC_in_plane
  sB := perspLine hO₁ hO₂ W.sB_in_plane
  sD := perspLine hO₁ hO₂ W.sD_in_plane
  sA_in_plane := perspLine_in_plane hO₁ hO₂ W.sA_in_plane
  sC_in_plane := perspLine_in_plane hO₁ hO₂ W.sC_in_plane
  sB_in_plane := perspLine_in_plane hO₁ hO₂ W.sB_in_plane
  sD_in_plane := perspLine_in_plane hO₁ hO₂ W.sD_in_plane
  generalPosition :=
    ⟨perspLine_not_concurrent hO₁ hO₂ W.sA_in_plane W.sC_in_plane W.sB_in_plane
        W.generalPosition.1,
     perspLine_not_concurrent hO₁ hO₂ W.sA_in_plane W.sC_in_plane W.sD_in_plane
        W.generalPosition.2.1,
     perspLine_not_concurrent hO₁ hO₂ W.sA_in_plane W.sB_in_plane W.sD_in_plane
        W.generalPosition.2.2.1,
     perspLine_not_concurrent hO₁ hO₂ W.sC_in_plane W.sB_in_plane W.sD_in_plane
        W.generalPosition.2.2.2⟩

@[simp] lemma perspQuadrilateral_sA {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (W : Quadrilateral π₁) :
    (perspQuadrilateral hO₁ hO₂ W).sA = perspLine hO₁ hO₂ W.sA_in_plane := by
  unfold perspQuadrilateral; rfl
@[simp] lemma perspQuadrilateral_sC {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (W : Quadrilateral π₁) :
    (perspQuadrilateral hO₁ hO₂ W).sC = perspLine hO₁ hO₂ W.sC_in_plane := by
  unfold perspQuadrilateral; rfl
@[simp] lemma perspQuadrilateral_sB {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (W : Quadrilateral π₁) :
    (perspQuadrilateral hO₁ hO₂ W).sB = perspLine hO₁ hO₂ W.sB_in_plane := by
  unfold perspQuadrilateral; rfl
@[simp] lemma perspQuadrilateral_sD {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    (W : Quadrilateral π₁) :
    (perspQuadrilateral hO₁ hO₂ W).sD = perspLine hO₁ hO₂ W.sD_in_plane := by
  unfold perspQuadrilateral; rfl

private lemma perspPoint_meet_side {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l s s' : L} (hl : LineInPlane l π₁) (hs : LineInPlane s π₁) (hs' : LineInPlane s' π₂)
    (hl' : LineInPlane (perspLine hO₁ hO₂ hl) π₂)
    (hls : l ≠ s) (hl's' : perspLine hO₁ hO₂ hl ≠ s') (hs'_eq : s' = perspLine hO₁ hO₂ hs) :
    perspPoint hO₁ hO₂ (hl _ (meetPoint_mem_left hls (Plane.lines_meet hl hs))) =
      meetPoint hl's' (Plane.lines_meet hl' hs') :=
  (meetPoint_eq_of_mem hl's' _ ((mem_perspLine_iff hO₁ hO₂ hl _).mpr (meetPoint_mem_left _ _)) (by
    rw [hs'_eq]
    exact (mem_perspLine_iff hO₁ hO₂ hs _).mpr (meetPoint_mem_right _ _))).symm

/-- Perspective projection between planes preserves harmonic bundles. -/
theorem perspLine_mem_harmonicBundle_iff {O : P} {π₁ π₂ : Plane P L}
    (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂) (W : Quadrilateral π₁) {l : L} (hl : LineInPlane l π₁) :
    perspLine hO₁ hO₂ hl ∈ harmonicBundle π₂ (perspQuadrilateral hO₁ hO₂ W) ↔
      l ∈ harmonicBundle π₁ W := by
  let W' := perspQuadrilateral hO₁ hO₂ W
  rw [mem_harmonicBundle_iff, mem_harmonicBundle_iff]
  refine ⟨fun ⟨hl'₂, h⟩ ↦ ⟨hl, ?_⟩, fun ⟨_, h⟩ ↦ ⟨perspLine_in_plane hO₁ hO₂ hl, ?_⟩⟩
  · rcases h with hA | hC | hB | hD | hp
    · exact Or.inl (perspLine_inj hO₁ hO₂ hl W.sA_in_plane hA)
    · exact Or.inr (Or.inl (perspLine_inj hO₁ hO₂ hl W.sC_in_plane hC))
    · exact Or.inr (Or.inr (Or.inl (perspLine_inj hO₁ hO₂ hl W.sB_in_plane hB)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (perspLine_inj hO₁ hO₂ hl W.sD_in_plane hD))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr fun hlA hlC hlB hlD ↦ ?_)))
      have hlA' : perspLine hO₁ hO₂ hl ≠ W'.sA :=
        fun h ↦ hlA (perspLine_inj hO₁ hO₂ hl W.sA_in_plane h)
      have hlC' : perspLine hO₁ hO₂ hl ≠ W'.sC :=
        fun h ↦ hlC (perspLine_inj hO₁ hO₂ hl W.sC_in_plane h)
      have hlB' : perspLine hO₁ hO₂ hl ≠ W'.sB :=
        fun h ↦ hlB (perspLine_inj hO₁ hO₂ hl W.sB_in_plane h)
      have hlD' : perspLine hO₁ hO₂ hl ≠ W'.sD :=
        fun h ↦ hlD (perspLine_inj hO₁ hO₂ hl W.sD_in_plane h)
      have hptA := perspPoint_meet_side hO₁ hO₂ hl W.sA_in_plane W'.sA_in_plane hl'₂ hlA hlA'
        (perspQuadrilateral_sA _ _ W)
      have hptC := perspPoint_meet_side hO₁ hO₂ hl W.sC_in_plane W'.sC_in_plane hl'₂ hlC hlC'
        (perspQuadrilateral_sC _ _ W)
      have hptB := perspPoint_meet_side hO₁ hO₂ hl W.sB_in_plane W'.sB_in_plane hl'₂ hlB hlB'
        (perspQuadrilateral_sB _ _ W)
      have hptD := perspPoint_meet_side hO₁ hO₂ hl W.sD_in_plane W'.sD_in_plane hl'₂ hlD hlD'
        (perspQuadrilateral_sD _ _ W)
      have hp' := hp hlA' hlC' hlB' hlD'
      rw [← hptA, ← hptC, ← hptB, ← hptD] at hp'
      have hback := perspPoint_isHarmonicSet hO₂ hO₁
        (perspPoint_mem_plane hO₁ hO₂ _) (perspPoint_mem_plane hO₁ hO₂ _)
        (perspPoint_mem_plane hO₁ hO₂ _) (perspPoint_mem_plane hO₁ hO₂ _) hp'
      simpa only [perspPoint_inv] using hback
  · rcases h with rfl | rfl | rfl | rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr fun hlA' hlC' hlB' hlD' ↦ ?_)))
      have hlA : l ≠ W.sA := fun h ↦ hlA' (by subst h; rfl)
      have hlC : l ≠ W.sC := fun h ↦ hlC' (by subst h; rfl)
      have hlB : l ≠ W.sB := fun h ↦ hlB' (by subst h; rfl)
      have hlD : l ≠ W.sD := fun h ↦ hlD' (by subst h; rfl)
      let hl' := perspLine_in_plane hO₁ hO₂ hl
      have hptA := perspPoint_meet_side hO₁ hO₂ hl W.sA_in_plane W'.sA_in_plane hl' hlA hlA'
        (perspQuadrilateral_sA _ _ W)
      have hptC := perspPoint_meet_side hO₁ hO₂ hl W.sC_in_plane W'.sC_in_plane hl' hlC hlC'
        (perspQuadrilateral_sC _ _ W)
      have hptB := perspPoint_meet_side hO₁ hO₂ hl W.sB_in_plane W'.sB_in_plane hl' hlB hlB'
        (perspQuadrilateral_sB _ _ W)
      have hptD := perspPoint_meet_side hO₁ hO₂ hl W.sD_in_plane W'.sD_in_plane hl' hlD hlD'
        (perspQuadrilateral_sD _ _ W)
      have hp' := perspPoint_isHarmonicSet hO₁ hO₂ (hl _ (meetPoint_mem_left hlA _))
        (hl _ (meetPoint_mem_left hlC _)) (hl _ (meetPoint_mem_left hlB _))
        (hl _ (meetPoint_mem_left hlD _)) (hp hlA hlC hlB hlD)
      rwa [hptA, hptC, hptB, hptD] at hp'

end ProjectionInvariance

end Papers.arxiv_2410_16667
