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

public import Papers.arxiv_2410_16667.Polarity2D
public import Papers.arxiv_2410_16667.PappusEquipal

/-!
# Contact Quadrangles, Projected Rulings, and Pascal's Theorem

Formalizes the contact quadrangle of a quadrilateral, the projection of rulings of a doubly-ruled
surface, Theorem `teo:CH-SR`, and Dandelin's proof of Pascal's Hexagon Theorem on a harmonic curve
from Sections 3 and 5–6 of Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`, lines 189, 201, 394–396, 437–439, 450–454,
472–482).

All declarations are proved using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16667».Quadrilateral.contactPointA` .. `contactPointD`,
  `Quadrilateral.contactQuadrangle`, `Quadrilateral.contactQuadrangle_tangentQuadrilateral`,
  `exists_quadrangle_tangentBundle_eq`
- `Papers.«arxiv-2410.16667».ruleProjLine`, `ruling₁Proj`, `ruling₂Proj`,
  `ruling₁Proj_polarPoint3D_eq_tangentBundle`, `ruling₂Proj_polarPoint3D_eq_tangentBundle`,
  `ruling₁Proj_is_harmonicBundle`, `ruling₂Proj_is_harmonicBundle`,
  `harmonicBundle_eq_ruling₁Proj`, `harmonicBundle_eq_ruling₂Proj`,
  `harmonicCurves_and_ruledSurfaceSections`
- `Papers.«arxiv-2410.16667».harmonicCurve_chord_ne`, `pascals_theorem_harmonicCurve`
-/

public section

namespace Papers.arxiv_2410_16667

section ContactQuadrangle

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

lemma Quadrilateral.sA_ne_sB {π : Plane P L} (W : Quadrilateral π) : W.sA ≠ W.sB := fun h ↦ by
  obtain ⟨p, hp⟩ := Plane.lines_meet W.sA_in_plane W.sC_in_plane
  exact W.generalPosition.1 ⟨p, hp.1, hp.2, h ▸ hp.1⟩

lemma Quadrilateral.sC_ne_sD {π : Plane P L} (W : Quadrilateral π) : W.sC ≠ W.sD := fun h ↦ by
  obtain ⟨p, hp⟩ := Plane.lines_meet W.sA_in_plane W.sC_in_plane
  exact W.generalPosition.2.1 ⟨p, hp.1, hp.2, h ▸ hp.2⟩

lemma Quadrilateral.vertexAC_ne_vertexDA {π : Plane P L} (W : Quadrilateral π) :
    W.vertexAC ≠ W.vertexDA := W.toQuadrangle.vD_ne_vA.symm

lemma Quadrilateral.vertexAC_ne_vertexCB {π : Plane P L} (W : Quadrilateral π) :
    W.vertexAC ≠ W.vertexCB := W.toQuadrangle.vA_ne_vC

lemma Quadrilateral.vertexCB_ne_vertexBD {π : Plane P L} (W : Quadrilateral π) :
    W.vertexCB ≠ W.vertexBD := W.toQuadrangle.vC_ne_vB

lemma Quadrilateral.vertexBD_ne_vertexDA {π : Plane P L} (W : Quadrilateral π) :
    W.vertexBD ≠ W.vertexDA := W.toQuadrangle.vB_ne_vD

/-- Contact point on side `W.sA`: the harmonic fourth of `W.sA ∧ W.sB` with respect to the
vertices `W.vertexAC` and `W.vertexDA`. -/
noncomputable def Quadrilateral.contactPointA {π : Plane P L} (W : Quadrilateral π) : P :=
  lineHarmonicReflection (L := L) W.vertexAC_ne_vertexDA
    (meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane))

lemma Quadrilateral.contactPointA_def {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointA = lineHarmonicReflection (L := L) W.vertexAC_ne_vertexDA
      (meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane)) := by
  unfold Quadrilateral.contactPointA; rfl

/-- Contact point on side `W.sC`: the harmonic fourth of `W.sC ∧ W.sD` with respect to the
vertices `W.vertexAC` and `W.vertexCB`. -/
noncomputable def Quadrilateral.contactPointC {π : Plane P L} (W : Quadrilateral π) : P :=
  lineHarmonicReflection (L := L) W.vertexAC_ne_vertexCB
    (meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane))

lemma Quadrilateral.contactPointC_def {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointC = lineHarmonicReflection (L := L) W.vertexAC_ne_vertexCB
      (meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane)) := by
  unfold Quadrilateral.contactPointC; rfl

/-- Contact point on side `W.sB`: the harmonic fourth of `W.sA ∧ W.sB` with respect to the
vertices `W.vertexCB` and `W.vertexBD`. -/
noncomputable def Quadrilateral.contactPointB {π : Plane P L} (W : Quadrilateral π) : P :=
  lineHarmonicReflection (L := L) W.vertexCB_ne_vertexBD
    (meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane))

lemma Quadrilateral.contactPointB_def {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointB = lineHarmonicReflection (L := L) W.vertexCB_ne_vertexBD
      (meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane)) := by
  unfold Quadrilateral.contactPointB; rfl

/-- Contact point on side `W.sD`: the harmonic fourth of `W.sC ∧ W.sD` with respect to the
vertices `W.vertexBD` and `W.vertexDA`. -/
noncomputable def Quadrilateral.contactPointD {π : Plane P L} (W : Quadrilateral π) : P :=
  lineHarmonicReflection (L := L) W.vertexBD_ne_vertexDA
    (meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane))

lemma Quadrilateral.contactPointD_def {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointD = lineHarmonicReflection (L := L) W.vertexBD_ne_vertexDA
      (meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane)) := by
  unfold Quadrilateral.contactPointD; rfl

private lemma Quadrilateral.join_vertexAC_vertexDA {π : Plane P L} (W : Quadrilateral π) :
    join (L := L) W.vertexAC_ne_vertexDA = W.sA :=
  join_eq_of_mem W.vertexAC_ne_vertexDA (meetPoint_mem_left _ _) (meetPoint_mem_right _ _)

private lemma Quadrilateral.join_vertexAC_vertexCB {π : Plane P L} (W : Quadrilateral π) :
    join (L := L) W.vertexAC_ne_vertexCB = W.sC :=
  join_eq_of_mem W.vertexAC_ne_vertexCB (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)

private lemma Quadrilateral.join_vertexCB_vertexBD {π : Plane P L} (W : Quadrilateral π) :
    join (L := L) W.vertexCB_ne_vertexBD = W.sB :=
  join_eq_of_mem W.vertexCB_ne_vertexBD (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)

private lemma Quadrilateral.join_vertexBD_vertexDA {π : Plane P L} (W : Quadrilateral π) :
    join (L := L) W.vertexBD_ne_vertexDA = W.sD :=
  join_eq_of_mem W.vertexBD_ne_vertexDA (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)

lemma Quadrilateral.contactPointA_mem_sA {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointA ∈ W.sA := by
  have hm : meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane) ∈
      join (L := L) W.vertexAC_ne_vertexDA := by
    rw [W.join_vertexAC_vertexDA]; exact meetPoint_mem_left _ _
  have h := lineHarmonicReflection_mem W.vertexAC_ne_vertexDA hm
  rw [W.join_vertexAC_vertexDA] at h; rwa [W.contactPointA_def]

lemma Quadrilateral.contactPointC_mem_sC {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointC ∈ W.sC := by
  have hm : meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane) ∈
      join (L := L) W.vertexAC_ne_vertexCB := by
    rw [W.join_vertexAC_vertexCB]; exact meetPoint_mem_left _ _
  have h := lineHarmonicReflection_mem W.vertexAC_ne_vertexCB hm
  rw [W.join_vertexAC_vertexCB] at h; rwa [W.contactPointC_def]

lemma Quadrilateral.contactPointB_mem_sB {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointB ∈ W.sB := by
  have hm : meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane) ∈
      join (L := L) W.vertexCB_ne_vertexBD := by
    rw [W.join_vertexCB_vertexBD]; exact meetPoint_mem_right _ _
  have h := lineHarmonicReflection_mem W.vertexCB_ne_vertexBD hm
  rw [W.join_vertexCB_vertexBD] at h; rwa [W.contactPointB_def]

lemma Quadrilateral.contactPointD_mem_sD {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointD ∈ W.sD := by
  have hm : meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane) ∈
      join (L := L) W.vertexBD_ne_vertexDA := by
    rw [W.join_vertexBD_vertexDA]; exact meetPoint_mem_right _ _
  have h := lineHarmonicReflection_mem W.vertexBD_ne_vertexDA hm
  rw [W.join_vertexBD_vertexDA] at h; rwa [W.contactPointD_def]

lemma Quadrilateral.contactPointA_mem_plane {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointA ∈ π := W.sA_in_plane _ W.contactPointA_mem_sA

lemma Quadrilateral.contactPointC_mem_plane {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointC ∈ π := W.sC_in_plane _ W.contactPointC_mem_sC

lemma Quadrilateral.contactPointB_mem_plane {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointB ∈ π := W.sB_in_plane _ W.contactPointB_mem_sB

lemma Quadrilateral.contactPointD_mem_plane {π : Plane P L} (W : Quadrilateral π) :
    W.contactPointD ∈ π := W.sD_in_plane _ W.contactPointD_mem_sD

private lemma Quadrilateral.toQuadrangle_sides {π : Plane P L} (W : Quadrilateral π) :
    W.toQuadrangle.sideAC = W.sC ∧ W.toQuadrangle.sideCB = W.sB ∧
    W.toQuadrangle.sideBD = W.sD ∧ W.toQuadrangle.sideDA = W.sA :=
  ⟨W.join_vertexAC_vertexCB, W.join_vertexCB_vertexBD, W.join_vertexBD_vertexDA,
    (join_comm W.toQuadrangle.vD_ne_vA).trans W.join_vertexAC_vertexDA⟩

private lemma Quadrilateral.toQuadrangle_diagPoints {π : Plane P L} (W : Quadrilateral π) :
    W.toQuadrangle.diagPoint₁ =
      meetPoint W.sC_ne_sD (Plane.lines_meet W.sC_in_plane W.sD_in_plane) ∧
    W.toQuadrangle.diagPoint₂ =
      meetPoint W.sA_ne_sB (Plane.lines_meet W.sA_in_plane W.sB_in_plane) := by
  obtain ⟨hsC, hsB, hsD, hsA⟩ := W.toQuadrangle_sides
  refine ⟨(eq_meetPoint_iff W.sC_ne_sD _).mpr ⟨hsC ▸ meetPoint_mem_left _ _,
      hsD ▸ meetPoint_mem_right _ _⟩,
    (eq_meetPoint_iff W.sA_ne_sB _).mpr ⟨hsA ▸ meetPoint_mem_right _ _,
      hsB ▸ meetPoint_mem_left _ _⟩⟩

private lemma Quadrangle.center_not_mem_sideDA {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∉ Q.sideDA := fun h ↦ by
  have hne : Q.diagAB ≠ Q.sideDA := fun heq ↦
    Q.generalPosition.2.2.1 ⟨Q.sideDA, mem_join_right _, heq ▸ mem_join_right _, mem_join_left _⟩
  have hcA : Q.center = Q.vA :=
    Configuration.PartialLinear.eq_of_ne_line hne Q.center_mem_diagAB (mem_join_left _)
      h (mem_join_right _)
  exact Q.generalPosition.2.1 ⟨Q.diagCD, hcA ▸ Q.center_mem_diagCD,
    mem_join_left _, mem_join_right _⟩

private lemma Quadrangle.center_not_mem_sideAC {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∉ Q.sideAC := fun h ↦ by
  have hne : Q.diagAB ≠ Q.sideAC := fun heq ↦
    Q.generalPosition.1 ⟨Q.sideAC, mem_join_left _, mem_join_right _, heq ▸ mem_join_right _⟩
  have hcA : Q.center = Q.vA :=
    Configuration.PartialLinear.eq_of_ne_line hne Q.center_mem_diagAB (mem_join_left _)
      h (mem_join_left _)
  exact Q.generalPosition.2.1 ⟨Q.diagCD, hcA ▸ Q.center_mem_diagCD,
    mem_join_left _, mem_join_right _⟩

private lemma Quadrangle.center_not_mem_sideCB {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∉ Q.sideCB := fun h ↦ by
  have hne : Q.diagAB ≠ Q.sideCB := fun heq ↦
    Q.generalPosition.1 ⟨Q.sideCB, heq ▸ mem_join_left _, mem_join_left _, mem_join_right _⟩
  have hcB : Q.center = Q.vB :=
    Configuration.PartialLinear.eq_of_ne_line hne Q.center_mem_diagAB (mem_join_right _)
      h (mem_join_right _)
  exact Q.generalPosition.2.2.2 ⟨Q.diagCD, mem_join_left _, hcB ▸ Q.center_mem_diagCD,
    mem_join_right _⟩

private lemma Quadrangle.center_not_mem_sideBD {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∉ Q.sideBD := fun h ↦ by
  have hne : Q.diagAB ≠ Q.sideBD := fun heq ↦
    Q.generalPosition.2.2.1 ⟨Q.sideBD, heq ▸ mem_join_left _, mem_join_left _, mem_join_right _⟩
  have hcB : Q.center = Q.vB :=
    Configuration.PartialLinear.eq_of_ne_line hne Q.center_mem_diagAB (mem_join_right _)
      h (mem_join_left _)
  exact Q.generalPosition.2.2.2 ⟨Q.diagCD, mem_join_left _, hcB ▸ Q.center_mem_diagCD,
    mem_join_right _⟩

private lemma generalPosition_of_two_lines {l₁ l₂ : L} {O A B C D : P} (h12 : l₁ ≠ l₂)
    (hO1 : O ∈ l₁) (hO2 : O ∈ l₂) (hA1 : A ∈ l₁) (hB1 : B ∈ l₁) (hAB : A ≠ B)
    (hC2 : C ∈ l₂) (hD2 : D ∈ l₂) (hCD : C ≠ D) (hAO : A ≠ O) (hBO : B ≠ O)
    (hCO : C ≠ O) (hDO : D ≠ O) : GeneralPosition (L := L) A C B D := by
  have not_l1 : ∀ {X : P}, X ∈ l₂ → X ≠ O → X ∉ l₁ := fun hX2 hXO hX1 ↦
    hXO (Configuration.PartialLinear.eq_of_ne_line h12 hX1 hO1 hX2 hO2)
  have not_l2 : ∀ {X : P}, X ∈ l₁ → X ≠ O → X ∉ l₂ := fun hX1 hXO hX2 ↦
    hXO (Configuration.PartialLinear.eq_of_ne_line h12 hX1 hO1 hX2 hO2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨m, hAm, hCm, hBm⟩
    exact not_l1 hC2 hCO ((line_eq_of_two_mem hAB hAm hBm hA1 hB1) ▸ hCm)
  · rintro ⟨m, hAm, hCm, hDm⟩
    exact not_l2 hA1 hAO ((line_eq_of_two_mem hCD hCm hDm hC2 hD2) ▸ hAm)
  · rintro ⟨m, hAm, hBm, hDm⟩
    exact not_l1 hD2 hDO ((line_eq_of_two_mem hAB hAm hBm hA1 hB1) ▸ hDm)
  · rintro ⟨m, hCm, hBm, hDm⟩
    exact not_l2 hB1 hBO ((line_eq_of_two_mem hCD hCm hDm hC2 hD2) ▸ hBm)

private lemma project_harmonicSet_of_mem [NonFano P L] {π : Plane P L} {a c b d l : L}
    {O A C B D : P} (hlπ : LineInPlane l π) (hOl : O ∉ l) (hOπ : O ∈ π)
    (hOa : O ∈ a) (hOc : O ∈ c) (hOb : O ∈ b) (hOd : O ∈ d)
    (hAl : A ∈ l) (hBl : B ∈ l) (hAa : A ∈ a) (hCc : C ∈ c) (hBb : B ∈ b) (hDd : D ∈ d)
    (hharm : IsHarmonicSet (L := L) A C B D) : IsHarmonicPencil π a c b d := by
  have hl_eq : l = join (L := L) hharm.ne := (join_eq_of_mem hharm.ne hAl hBl).symm
  have hproj := project_harmonicSet hharm hharm.ne (hl_eq ▸ hlπ) hOπ (hl_eq ▸ hOl)
  have ha : join (L := L)
      (fun h : O = A ↦ (hl_eq ▸ hOl) (by rw [h]; exact mem_join_left _)) = a :=
    join_eq_of_mem _ hOa hAa
  have hc : join (L := L)
      (fun h : O = C ↦ (hl_eq ▸ hOl) (by rw [h]; exact hharm.mem_join.1)) = c :=
    join_eq_of_mem _ hOc hCc
  have hb : join (L := L)
      (fun h : O = B ↦ (hl_eq ▸ hOl) (by rw [h]; exact mem_join_right _)) = b :=
    join_eq_of_mem _ hOb hBb
  have hd : join (L := L)
      (fun h : O = D ↦ (hl_eq ▸ hOl) (by rw [h]; exact hharm.mem_join.2)) = d :=
    join_eq_of_mem _ hOd hDd
  rwa [ha, hc, hb, hd] at hproj

private lemma Quadrilateral.contactPoints_diagLines [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) :
    let Q₀ := W.toQuadrangle
    have hc₁ : Q₀.center ≠ Q₀.diagPoint₁ :=
      (ne_of_not_collinear Q₀.not_collinear_diagPoints_center).2.1.symm
    have hc₂ : Q₀.center ≠ Q₀.diagPoint₂ :=
      (ne_of_not_collinear Q₀.not_collinear_diagPoints_center).2.2.symm
    let lON := join (L := L) hc₁
    let lOM := join (L := L) hc₂
    lON ≠ lOM ∧
    W.contactPointA ∈ lON ∧ W.contactPointB ∈ lON ∧
    W.contactPointC ∈ lOM ∧ W.contactPointD ∈ lOM ∧
    W.contactPointA ≠ W.contactPointB ∧ W.contactPointC ≠ W.contactPointD ∧
    W.contactPointA ≠ Q₀.center ∧ W.contactPointB ≠ Q₀.center ∧
    W.contactPointC ≠ Q₀.center ∧ W.contactPointD ≠ Q₀.center := by
  intro Q₀ hc₁ hc₂ lON lOM
  obtain ⟨hsC, hsB, hsD, hsA⟩ := W.toQuadrangle_sides
  obtain ⟨hN, hM⟩ := W.toQuadrangle_diagPoints
  have hnc := Q₀.not_collinear_diagPoints_center
  have hlON_ne_lOM : lON ≠ lOM := fun h ↦
    hnc ⟨lON, mem_join_right hc₁, h ▸ mem_join_right hc₂, mem_join_left hc₁⟩
  have hpencil := Q₀.isHarmonicPencil_diags hc₁ hc₂
  have hON_in : LineInPlane lON π := Plane.join_mem Q₀.center_mem_plane Q₀.diagPoint₁_mem_plane hc₁
  have hOM_in : LineInPlane lOM π := Plane.join_mem Q₀.center_mem_plane Q₀.diagPoint₂_mem_plane hc₂
  have hO_not_sA : Q₀.center ∉ W.sA := hsA ▸ Q₀.center_not_mem_sideDA
  have hO_not_sB : Q₀.center ∉ W.sB := hsB ▸ Q₀.center_not_mem_sideCB
  have hO_not_sC : Q₀.center ∉ W.sC := hsC ▸ Q₀.center_not_mem_sideAC
  have hO_not_sD : Q₀.center ∉ W.sD := hsD ▸ Q₀.center_not_mem_sideBD
  have hPA : W.contactPointA ∈ lON := by
    have hcut := cut_harmonicPencil hpencil W.sA_in_plane Q₀.center_mem_diagAB (mem_join_left hc₁)
      Q₀.center_mem_diagCD (mem_join_left hc₂) hO_not_sA
    have h1 : meetPoint (fun h : W.sA = Q₀.diagAB ↦ hO_not_sA (h ▸ Q₀.center_mem_diagAB))
        (Plane.lines_meet W.sA_in_plane Q₀.diagAB_in_plane) = W.vertexAC :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_left _ _, mem_join_left _⟩).symm
    have h3 : meetPoint (fun h : W.sA = Q₀.diagCD ↦ hO_not_sA (h ▸ Q₀.center_mem_diagCD))
        (Plane.lines_meet W.sA_in_plane Q₀.diagCD_in_plane) = W.vertexDA :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_right _ _, mem_join_right _⟩).symm
    have h4 : meetPoint (fun h : W.sA = lOM ↦ hO_not_sA (h ▸ mem_join_left hc₂))
        (Plane.lines_meet W.sA_in_plane hOM_in) = Q₀.diagPoint₂ :=
      ((eq_meetPoint_iff _ _).mpr ⟨hM ▸ meetPoint_mem_left _ _, mem_join_right hc₂⟩).symm
    rw [h1, h3, h4] at hcut
    have hsw := isHarmonicSet_swap_second_pair.mp hcut
    have heq : meetPoint (fun h : W.sA = lON ↦ hO_not_sA (h ▸ mem_join_left hc₁))
        (Plane.lines_meet W.sA_in_plane hON_in) = W.contactPointA := by
      rw [W.contactPointA_def, ← hM]
      exact (eq_lineHarmonicReflection_iff W.vertexAC_ne_vertexDA
        (W.join_vertexAC_vertexDA.symm ▸ hM ▸ meetPoint_mem_left _ _)).mpr hsw
    rw [← heq]; exact meetPoint_mem_right _ _
  have hPB : W.contactPointB ∈ lON := by
    have hcut := cut_harmonicPencil hpencil W.sB_in_plane Q₀.center_mem_diagAB (mem_join_left hc₁)
      Q₀.center_mem_diagCD (mem_join_left hc₂) hO_not_sB
    have h1 : meetPoint (fun h : W.sB = Q₀.diagAB ↦ hO_not_sB (h ▸ Q₀.center_mem_diagAB))
        (Plane.lines_meet W.sB_in_plane Q₀.diagAB_in_plane) = W.vertexBD :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_left _ _, mem_join_right _⟩).symm
    have h3 : meetPoint (fun h : W.sB = Q₀.diagCD ↦ hO_not_sB (h ▸ Q₀.center_mem_diagCD))
        (Plane.lines_meet W.sB_in_plane Q₀.diagCD_in_plane) = W.vertexCB :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_right _ _, mem_join_left _⟩).symm
    have h4 : meetPoint (fun h : W.sB = lOM ↦ hO_not_sB (h ▸ mem_join_left hc₂))
        (Plane.lines_meet W.sB_in_plane hOM_in) = Q₀.diagPoint₂ :=
      ((eq_meetPoint_iff _ _).mpr ⟨hM ▸ meetPoint_mem_right _ _, mem_join_right hc₂⟩).symm
    rw [h1, h3, h4] at hcut
    have hsw := isHarmonicSet_swap_first_pair.mp (isHarmonicSet_swap_second_pair.mp hcut)
    have heq : meetPoint (fun h : W.sB = lON ↦ hO_not_sB (h ▸ mem_join_left hc₁))
        (Plane.lines_meet W.sB_in_plane hON_in) = W.contactPointB := by
      rw [W.contactPointB_def, ← hM]
      exact (eq_lineHarmonicReflection_iff W.vertexCB_ne_vertexBD
        (W.join_vertexCB_vertexBD.symm ▸ hM ▸ meetPoint_mem_right _ _)).mpr hsw
    rw [← heq]; exact meetPoint_mem_right _ _
  have hPC : W.contactPointC ∈ lOM := by
    have hcut := cut_harmonicPencil hpencil W.sC_in_plane Q₀.center_mem_diagAB (mem_join_left hc₁)
      Q₀.center_mem_diagCD (mem_join_left hc₂) hO_not_sC
    have h1 : meetPoint (fun h : W.sC = Q₀.diagAB ↦ hO_not_sC (h ▸ Q₀.center_mem_diagAB))
        (Plane.lines_meet W.sC_in_plane Q₀.diagAB_in_plane) = W.vertexAC :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_right _ _, mem_join_left _⟩).symm
    have h2 : meetPoint (fun h : W.sC = lON ↦ hO_not_sC (h ▸ mem_join_left hc₁))
        (Plane.lines_meet W.sC_in_plane hON_in) = Q₀.diagPoint₁ :=
      ((eq_meetPoint_iff _ _).mpr ⟨hN ▸ meetPoint_mem_left _ _, mem_join_right hc₁⟩).symm
    have h3 : meetPoint (fun h : W.sC = Q₀.diagCD ↦ hO_not_sC (h ▸ Q₀.center_mem_diagCD))
        (Plane.lines_meet W.sC_in_plane Q₀.diagCD_in_plane) = W.vertexCB :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_left _ _, mem_join_left _⟩).symm
    rw [h1, h2, h3] at hcut
    have heq : meetPoint (fun h : W.sC = lOM ↦ hO_not_sC (h ▸ mem_join_left hc₂))
        (Plane.lines_meet W.sC_in_plane hOM_in) = W.contactPointC := by
      rw [W.contactPointC_def, ← hN]
      exact (eq_lineHarmonicReflection_iff W.vertexAC_ne_vertexCB
        (W.join_vertexAC_vertexCB.symm ▸ hN ▸ meetPoint_mem_left _ _)).mpr hcut
    rw [← heq]; exact meetPoint_mem_right _ _
  have hPD : W.contactPointD ∈ lOM := by
    have hcut := cut_harmonicPencil hpencil W.sD_in_plane Q₀.center_mem_diagAB (mem_join_left hc₁)
      Q₀.center_mem_diagCD (mem_join_left hc₂) hO_not_sD
    have h1 : meetPoint (fun h : W.sD = Q₀.diagAB ↦ hO_not_sD (h ▸ Q₀.center_mem_diagAB))
        (Plane.lines_meet W.sD_in_plane Q₀.diagAB_in_plane) = W.vertexBD :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_right _ _, mem_join_right _⟩).symm
    have h2 : meetPoint (fun h : W.sD = lON ↦ hO_not_sD (h ▸ mem_join_left hc₁))
        (Plane.lines_meet W.sD_in_plane hON_in) = Q₀.diagPoint₁ :=
      ((eq_meetPoint_iff _ _).mpr ⟨hN ▸ meetPoint_mem_right _ _, mem_join_right hc₁⟩).symm
    have h3 : meetPoint (fun h : W.sD = Q₀.diagCD ↦ hO_not_sD (h ▸ Q₀.center_mem_diagCD))
        (Plane.lines_meet W.sD_in_plane Q₀.diagCD_in_plane) = W.vertexDA :=
      ((eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_left _ _, mem_join_right _⟩).symm
    rw [h1, h2, h3] at hcut
    have heq : meetPoint (fun h : W.sD = lOM ↦ hO_not_sD (h ▸ mem_join_left hc₂))
        (Plane.lines_meet W.sD_in_plane hOM_in) = W.contactPointD := by
      rw [W.contactPointD_def, ← hN]
      exact (eq_lineHarmonicReflection_iff W.vertexBD_ne_vertexDA
        (W.join_vertexBD_vertexDA.symm ▸ hN ▸ meetPoint_mem_right _ _)).mpr hcut
    rw [← heq]; exact meetPoint_mem_right _ _
  have hAB : W.contactPointA ≠ W.contactPointB := fun h ↦ by
    have hM_eq : W.contactPointA = Q₀.diagPoint₂ := by
      rw [hM]; exact (eq_meetPoint_iff W.sA_ne_sB _).mpr
        ⟨W.contactPointA_mem_sA, h ▸ W.contactPointB_mem_sB⟩
    exact hnc ⟨lON, mem_join_right hc₁, hM_eq ▸ hPA, mem_join_left hc₁⟩
  have hCD : W.contactPointC ≠ W.contactPointD := fun h ↦ by
    have hN_eq : W.contactPointC = Q₀.diagPoint₁ := by
      rw [hN]; exact (eq_meetPoint_iff W.sC_ne_sD _).mpr
        ⟨W.contactPointC_mem_sC, h ▸ W.contactPointD_mem_sD⟩
    exact hnc ⟨lOM, hN_eq ▸ hPC, mem_join_right hc₂, mem_join_left hc₂⟩
  exact ⟨hlON_ne_lOM, hPA, hPB, hPC, hPD, hAB, hCD,
    fun h ↦ hO_not_sA (h ▸ W.contactPointA_mem_sA),
    fun h ↦ hO_not_sB (h ▸ W.contactPointB_mem_sB),
    fun h ↦ hO_not_sC (h ▸ W.contactPointC_mem_sC),
    fun h ↦ hO_not_sD (h ▸ W.contactPointD_mem_sD)⟩

lemma Quadrilateral.generalPosition_contactPoints [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) :
    GeneralPosition (L := L) W.contactPointA W.contactPointC W.contactPointB W.contactPointD := by
  obtain ⟨hlne, hPA, hPB, hPC, hPD, hAB, hCD, hAO, hBO, hCO, hDO⟩ := W.contactPoints_diagLines
  exact generalPosition_of_two_lines hlne (mem_join_left _) (mem_join_left _)
    hPA hPB hAB hPC hPD hCD hAO hBO hCO hDO

/-- The **contact quadrangle** of a quadrilateral `W` (`HarmonicCurves.tex`, lines 189, 201),
whose vertices are the four contact points on the sides of `W` and whose tangent quadrilateral
recovers `W`. -/
noncomputable def Quadrilateral.contactQuadrangle [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : Quadrangle π where
  vA := W.contactPointA
  vC := W.contactPointC
  vB := W.contactPointB
  vD := W.contactPointD
  vA_mem := W.contactPointA_mem_plane
  vC_mem := W.contactPointC_mem_plane
  vB_mem := W.contactPointB_mem_plane
  vD_mem := W.contactPointD_mem_plane
  generalPosition := W.generalPosition_contactPoints

lemma Quadrilateral.contactQuadrangle_def [NonFano P L] {π : Plane P L} (W : Quadrilateral π) :
    W.contactQuadrangle =
      ⟨W.contactPointA, W.contactPointC, W.contactPointB, W.contactPointD,
        W.contactPointA_mem_plane, W.contactPointC_mem_plane,
        W.contactPointB_mem_plane, W.contactPointD_mem_plane,
        W.generalPosition_contactPoints⟩ := by
  unfold Quadrilateral.contactQuadrangle; rfl

@[simp] lemma Quadrilateral.contactQuadrangle_vA [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.vA = W.contactPointA := by
  unfold Quadrilateral.contactQuadrangle; rfl
@[simp] lemma Quadrilateral.contactQuadrangle_vC [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.vC = W.contactPointC := by
  unfold Quadrilateral.contactQuadrangle; rfl
@[simp] lemma Quadrilateral.contactQuadrangle_vB [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.vB = W.contactPointB := by
  unfold Quadrilateral.contactQuadrangle; rfl
@[simp] lemma Quadrilateral.contactQuadrangle_vD [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.vD = W.contactPointD := by
  unfold Quadrilateral.contactQuadrangle; rfl

private lemma Quadrilateral.contactQuadrangle_harm_CD_and_AB [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) :
    IsHarmonicSet (L := L) W.contactPointC W.toQuadrangle.center W.contactPointD
      W.toQuadrangle.diagPoint₂ ∧
    IsHarmonicSet (L := L) W.contactPointA W.toQuadrangle.center W.contactPointB
      W.toQuadrangle.diagPoint₁ := by
  let Q₀ := W.toQuadrangle
  have hnc := Q₀.not_collinear_diagPoints_center
  have hc₁ : Q₀.center ≠ Q₀.diagPoint₁ := (ne_of_not_collinear hnc).2.1.symm
  have hc₂ : Q₀.center ≠ Q₀.diagPoint₂ := (ne_of_not_collinear hnc).2.2.symm
  let lON := join (L := L) hc₁; let lOM := join (L := L) hc₂
  have hON_in : LineInPlane lON π := Plane.join_mem Q₀.center_mem_plane Q₀.diagPoint₁_mem_plane hc₁
  have hOM_in : LineInPlane lOM π := Plane.join_mem Q₀.center_mem_plane Q₀.diagPoint₂_mem_plane hc₂
  obtain ⟨_, hPA, hPB, hPC, hPD, _, _, _, _, _, _⟩ := W.contactPoints_diagLines
  obtain ⟨hN, hM⟩ := W.toQuadrangle_diagPoints
  have hN_not_sA : Q₀.diagPoint₁ ∉ W.sA := fun h ↦
    W.generalPosition.2.1 ⟨Q₀.diagPoint₁, h, hN ▸ meetPoint_mem_left _ _,
      hN ▸ meetPoint_mem_right _ _⟩
  have hM_not_sC : Q₀.diagPoint₂ ∉ W.sC := fun h ↦
    W.generalPosition.1 ⟨Q₀.diagPoint₂, hM ▸ meetPoint_mem_left _ _, h,
      hM ▸ meetPoint_mem_right _ _⟩
  have hN_not_lOM : Q₀.diagPoint₁ ∉ lOM := fun h ↦
    hnc ⟨lOM, h, mem_join_right hc₂, mem_join_left hc₂⟩
  have hM_not_lON : Q₀.diagPoint₂ ∉ lON := fun h ↦
    hnc ⟨lON, mem_join_right hc₁, h, mem_join_left hc₁⟩
  constructor
  · have hharmA : IsHarmonicSet (L := L) W.vertexAC W.contactPointA W.vertexDA Q₀.diagPoint₂ := by
      have h1 := isHarmonicSet_lineHarmonicReflection W.vertexAC_ne_vertexDA
        (W.join_vertexAC_vertexDA.symm ▸ hM ▸ meetPoint_mem_left _ _)
      have h2 : lineHarmonicReflection (L := L) W.vertexAC_ne_vertexDA Q₀.diagPoint₂ =
          W.contactPointA := by rw [W.contactPointA_def, hM]
      exact isHarmonicSet_swap_second_pair.mp (h2 ▸ h1)
    have hpenN := project_harmonicSet_of_mem W.sA_in_plane hN_not_sA Q₀.diagPoint₁_mem_plane
      (hN ▸ meetPoint_mem_left _ _) (mem_join_right hc₁) (hN ▸ meetPoint_mem_right _ _)
      Q₀.diagPoint₁_mem_horizon (meetPoint_mem_left _ _) (meetPoint_mem_right _ _)
      (meetPoint_mem_right _ _) hPA (meetPoint_mem_left _ _) Q₀.diagPoint₂_mem_horizon hharmA
    have hcut := cut_harmonicPencil hpenN hOM_in (hN ▸ meetPoint_mem_left _ _)
      (mem_join_right hc₁) (hN ▸ meetPoint_mem_right _ _) Q₀.diagPoint₁_mem_horizon hN_not_lOM
    have he1 : meetPoint (fun h : lOM = W.sC ↦ hN_not_lOM (h ▸ hN ▸ meetPoint_mem_left _ _))
        (Plane.lines_meet hOM_in W.sC_in_plane) = W.contactPointC :=
      ((eq_meetPoint_iff _ _).mpr ⟨hPC, W.contactPointC_mem_sC⟩).symm
    have he2 : meetPoint (fun h : lOM = lON ↦ hN_not_lOM (h ▸ mem_join_right hc₁))
        (Plane.lines_meet hOM_in hON_in) = Q₀.center :=
      ((eq_meetPoint_iff _ _).mpr ⟨mem_join_left hc₂, mem_join_left hc₁⟩).symm
    have he3 : meetPoint (fun h : lOM = W.sD ↦ hN_not_lOM (h ▸ hN ▸ meetPoint_mem_right _ _))
        (Plane.lines_meet hOM_in W.sD_in_plane) = W.contactPointD :=
      ((eq_meetPoint_iff _ _).mpr ⟨hPD, W.contactPointD_mem_sD⟩).symm
    have he4 : meetPoint (fun h : lOM = Q₀.horizon ↦ hN_not_lOM (h ▸ Q₀.diagPoint₁_mem_horizon))
        (Plane.lines_meet hOM_in Q₀.horizon_in_plane) = Q₀.diagPoint₂ :=
      ((eq_meetPoint_iff _ _).mpr ⟨mem_join_right hc₂, Q₀.diagPoint₂_mem_horizon⟩).symm
    rwa [he1, he2, he3, he4] at hcut
  · have hharmC : IsHarmonicSet (L := L) W.vertexAC W.contactPointC W.vertexCB Q₀.diagPoint₁ := by
      have h1 := isHarmonicSet_lineHarmonicReflection W.vertexAC_ne_vertexCB
        (W.join_vertexAC_vertexCB.symm ▸ hN ▸ meetPoint_mem_left _ _)
      have h2 : lineHarmonicReflection (L := L) W.vertexAC_ne_vertexCB Q₀.diagPoint₁ =
          W.contactPointC := by rw [W.contactPointC_def, hN]
      exact isHarmonicSet_swap_second_pair.mp (h2 ▸ h1)
    have hpenM := project_harmonicSet_of_mem W.sC_in_plane hM_not_sC Q₀.diagPoint₂_mem_plane
      (hM ▸ meetPoint_mem_left _ _) (mem_join_right hc₂) (hM ▸ meetPoint_mem_right _ _)
      Q₀.diagPoint₂_mem_horizon (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)
      (meetPoint_mem_left _ _) hPC (meetPoint_mem_right _ _) Q₀.diagPoint₁_mem_horizon hharmC
    have hcut := cut_harmonicPencil hpenM hON_in (hM ▸ meetPoint_mem_left _ _)
      (mem_join_right hc₂) (hM ▸ meetPoint_mem_right _ _) Q₀.diagPoint₂_mem_horizon hM_not_lON
    have he1 : meetPoint (fun h : lON = W.sA ↦ hM_not_lON (h ▸ hM ▸ meetPoint_mem_left _ _))
        (Plane.lines_meet hON_in W.sA_in_plane) = W.contactPointA :=
      ((eq_meetPoint_iff _ _).mpr ⟨hPA, W.contactPointA_mem_sA⟩).symm
    have he2 : meetPoint (fun h : lON = lOM ↦ hM_not_lON (h ▸ mem_join_right hc₂))
        (Plane.lines_meet hON_in hOM_in) = Q₀.center :=
      ((eq_meetPoint_iff _ _).mpr ⟨mem_join_left hc₁, mem_join_left hc₂⟩).symm
    have he3 : meetPoint (fun h : lON = W.sB ↦ hM_not_lON (h ▸ hM ▸ meetPoint_mem_right _ _))
        (Plane.lines_meet hON_in W.sB_in_plane) = W.contactPointB :=
      ((eq_meetPoint_iff _ _).mpr ⟨hPB, W.contactPointB_mem_sB⟩).symm
    have he4 : meetPoint (fun h : lON = Q₀.horizon ↦ hM_not_lON (h ▸ Q₀.diagPoint₂_mem_horizon))
        (Plane.lines_meet hON_in Q₀.horizon_in_plane) = Q₀.diagPoint₁ :=
      ((eq_meetPoint_iff _ _).mpr ⟨mem_join_right hc₁, Q₀.diagPoint₁_mem_horizon⟩).symm
    rwa [he1, he2, he3, he4] at hcut

private lemma Quadrilateral.contactQuadrangle_diag_facts [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) :
    let Q := W.contactQuadrangle; let Q₀ := W.toQuadrangle
    Q₀.center ∈ Q.diagAB ∧ Q₀.center ∈ Q.diagCD ∧
    Q₀.diagPoint₁ ∈ Q.diagAB ∧ Q₀.diagPoint₂ ∈ Q.diagCD ∧
    W.contactPointA ∉ Q.diagCD ∧ W.contactPointB ∉ Q.diagCD ∧
    W.contactPointC ∉ Q.diagAB ∧ W.contactPointD ∉ Q.diagAB := by
  intro Q Q₀
  have hc₁ : Q₀.center ≠ Q₀.diagPoint₁ :=
    (ne_of_not_collinear Q₀.not_collinear_diagPoints_center).2.1.symm
  have hc₂ : Q₀.center ≠ Q₀.diagPoint₂ :=
    (ne_of_not_collinear Q₀.not_collinear_diagPoints_center).2.2.symm
  obtain ⟨hlne, hPA, hPB, hPC, hPD, _, _, hAO, hBO, hCO, hDO⟩ := W.contactPoints_diagLines
  have hAB : Q.diagAB = join (L := L) hc₁ :=
    join_eq_of_mem Q.vA_ne_vB (W.contactQuadrangle_vA.symm ▸ hPA)
      (W.contactQuadrangle_vB.symm ▸ hPB)
  have hCD : Q.diagCD = join (L := L) hc₂ :=
    join_eq_of_mem Q.vC_ne_vD (W.contactQuadrangle_vC.symm ▸ hPC)
      (W.contactQuadrangle_vD.symm ▸ hPD)
  rw [hAB, hCD]
  exact ⟨mem_join_left hc₁, mem_join_left hc₂, mem_join_right hc₁, mem_join_right hc₂,
    fun h ↦ hAO (Configuration.PartialLinear.eq_of_ne_line hlne hPA (mem_join_left hc₁)
      h (mem_join_left hc₂)),
    fun h ↦ hBO (Configuration.PartialLinear.eq_of_ne_line hlne hPB (mem_join_left hc₁)
      h (mem_join_left hc₂)),
    fun h ↦ hCO (Configuration.PartialLinear.eq_of_ne_line hlne h (mem_join_left hc₁)
      hPC (mem_join_left hc₂)),
    fun h ↦ hDO (Configuration.PartialLinear.eq_of_ne_line hlne h (mem_join_left hc₁)
      hPD (mem_join_left hc₂))⟩

lemma Quadrilateral.contactQuadrangle_tangentA [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.tangentA = W.sA := by
  obtain ⟨hO_AB, _, _, _, hPA_not, _, _, _⟩ := W.contactQuadrangle_diag_facts
  have hM_sA : W.toQuadrangle.diagPoint₂ ∈ W.sA :=
    W.toQuadrangle_diagPoints.2 ▸ meetPoint_mem_left _ _
  have hp := project_harmonicSet_of_mem (a := W.contactQuadrangle.sideAC)
    (b := W.contactQuadrangle.sideDA) W.contactQuadrangle.diagCD_in_plane hPA_not
    W.contactPointA_mem_plane
    (by rw [← W.contactQuadrangle_vA]; exact mem_join_left _)
    (by rw [← W.contactQuadrangle_vA]; exact W.contactQuadrangle.vA_mem_diagAB)
    (by rw [← W.contactQuadrangle_vA]; exact mem_join_right _) W.contactPointA_mem_sA
    (by rw [← W.contactQuadrangle_vC]; exact W.contactQuadrangle.vC_mem_diagCD)
    (by rw [← W.contactQuadrangle_vD]; exact W.contactQuadrangle.vD_mem_diagCD)
    (by rw [← W.contactQuadrangle_vC]; exact mem_join_right _) hO_AB
    (by rw [← W.contactQuadrangle_vD]; exact mem_join_left _) hM_sA
    W.contactQuadrangle_harm_CD_and_AB.1
  exact harmonicPencil_unique W.contactQuadrangle.isHarmonicPencil_tangentA hp

lemma Quadrilateral.contactQuadrangle_tangentB [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.tangentB = W.sB := by
  obtain ⟨hO_AB, _, _, _, _, hPB_not, _, _⟩ := W.contactQuadrangle_diag_facts
  have hM_sB : W.toQuadrangle.diagPoint₂ ∈ W.sB :=
    W.toQuadrangle_diagPoints.2 ▸ meetPoint_mem_right _ _
  have hp := project_harmonicSet_of_mem (a := W.contactQuadrangle.sideCB)
    (b := W.contactQuadrangle.sideBD) W.contactQuadrangle.diagCD_in_plane hPB_not
    W.contactPointB_mem_plane
    (by rw [← W.contactQuadrangle_vB]; exact mem_join_right _)
    (by rw [← W.contactQuadrangle_vB]; exact W.contactQuadrangle.vB_mem_diagAB)
    (by rw [← W.contactQuadrangle_vB]; exact mem_join_left _) W.contactPointB_mem_sB
    (by rw [← W.contactQuadrangle_vC]; exact W.contactQuadrangle.vC_mem_diagCD)
    (by rw [← W.contactQuadrangle_vD]; exact W.contactQuadrangle.vD_mem_diagCD)
    (by rw [← W.contactQuadrangle_vC]; exact mem_join_left _) hO_AB
    (by rw [← W.contactQuadrangle_vD]; exact mem_join_right _) hM_sB
    W.contactQuadrangle_harm_CD_and_AB.1
  exact harmonicPencil_unique W.contactQuadrangle.isHarmonicPencil_tangentB hp

lemma Quadrilateral.contactQuadrangle_tangentC [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.tangentC = W.sC := by
  obtain ⟨_, hO_CD, _, _, _, _, hPC_not, _⟩ := W.contactQuadrangle_diag_facts
  have hN_sC : W.toQuadrangle.diagPoint₁ ∈ W.sC :=
    W.toQuadrangle_diagPoints.1 ▸ meetPoint_mem_left _ _
  have hp := project_harmonicSet_of_mem (a := W.contactQuadrangle.sideAC)
    (b := W.contactQuadrangle.sideCB) W.contactQuadrangle.diagAB_in_plane hPC_not
    W.contactPointC_mem_plane
    (by rw [← W.contactQuadrangle_vC]; exact mem_join_right _)
    (by rw [← W.contactQuadrangle_vC]; exact W.contactQuadrangle.vC_mem_diagCD)
    (by rw [← W.contactQuadrangle_vC]; exact mem_join_left _) W.contactPointC_mem_sC
    (by rw [← W.contactQuadrangle_vA]; exact W.contactQuadrangle.vA_mem_diagAB)
    (by rw [← W.contactQuadrangle_vB]; exact W.contactQuadrangle.vB_mem_diagAB)
    (by rw [← W.contactQuadrangle_vA]; exact mem_join_left _) hO_CD
    (by rw [← W.contactQuadrangle_vB]; exact mem_join_right _) hN_sC
    W.contactQuadrangle_harm_CD_and_AB.2
  exact harmonicPencil_unique W.contactQuadrangle.isHarmonicPencil_tangentC hp

lemma Quadrilateral.contactQuadrangle_tangentD [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.tangentD = W.sD := by
  obtain ⟨_, hO_CD, _, _, _, _, _, hPD_not⟩ := W.contactQuadrangle_diag_facts
  have hN_sD : W.toQuadrangle.diagPoint₁ ∈ W.sD :=
    W.toQuadrangle_diagPoints.1 ▸ meetPoint_mem_right _ _
  have hp := project_harmonicSet_of_mem (a := W.contactQuadrangle.sideDA)
    (b := W.contactQuadrangle.sideBD) W.contactQuadrangle.diagAB_in_plane hPD_not
    W.contactPointD_mem_plane
    (by rw [← W.contactQuadrangle_vD]; exact mem_join_left _)
    (by rw [← W.contactQuadrangle_vD]; exact W.contactQuadrangle.vD_mem_diagCD)
    (by rw [← W.contactQuadrangle_vD]; exact mem_join_right _) W.contactPointD_mem_sD
    (by rw [← W.contactQuadrangle_vA]; exact W.contactQuadrangle.vA_mem_diagAB)
    (by rw [← W.contactQuadrangle_vB]; exact W.contactQuadrangle.vB_mem_diagAB)
    (by rw [← W.contactQuadrangle_vA]; exact mem_join_right _) hO_CD
    (by rw [← W.contactQuadrangle_vB]; exact mem_join_left _) hN_sD
    W.contactQuadrangle_harm_CD_and_AB.2
  exact harmonicPencil_unique W.contactQuadrangle.isHarmonicPencil_tangentD
    (isHarmonicPencil_swap_first_pair.mp hp)

/-- The tangent quadrilateral of `W.contactQuadrangle` equals `W`. -/
theorem Quadrilateral.contactQuadrangle_tangentQuadrilateral [NonFano P L] {π : Plane P L}
    (W : Quadrilateral π) : W.contactQuadrangle.tangentQuadrilateral = W := by
  ext
  · exact W.contactQuadrangle.tangentQuadrilateral_sA.trans W.contactQuadrangle_tangentA
  · exact W.contactQuadrangle.tangentQuadrilateral_sC.trans W.contactQuadrangle_tangentC
  · exact W.contactQuadrangle.tangentQuadrilateral_sB.trans W.contactQuadrangle_tangentB
  · exact W.contactQuadrangle.tangentQuadrilateral_sD.trans W.contactQuadrangle_tangentD

/-- Every harmonic bundle is the tangent bundle of some harmonic curve. -/
theorem exists_quadrangle_tangentBundle_eq [NonFano P L] {π : Plane P L} (W : Quadrilateral π) :
    ∃ Q : Quadrangle π, tangentBundle π Q = harmonicBundle π W :=
  ⟨W.contactQuadrangle, by rw [tangentBundle_def, W.contactQuadrangle_tangentQuadrilateral]⟩

end ContactQuadrangle

section RulingProjections

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- A point outside a doubly-ruled surface does not lie on any rule of either ruling. -/
lemma not_mem_rule_of_not_mem [EquipalAxiom P L] {S : RuledSurface P L} {P₀ : P} (hP₀ : P₀ ∉ S)
    {r : L} (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) : P₀ ∉ r := fun h ↦
  hP₀ (hr.elim (fun h1 ↦ ⟨r, h1, h⟩) (fun h2 ↦ mem_ruledSurface_iff_exists_ruling₂.mpr ⟨r, h2, h⟩))

/-- Perspective projection of a rule `r` of `S` from an external point `P₀ ∉ S` onto a plane `π`
with `P₀ ∉ π`, defined as `(r ∨ P₀) ∧ π` (`HarmonicCurves.tex`, lines 394–396, 435–439). -/
noncomputable def ruleProjLine [EquipalAxiom P L] {S : RuledSurface P L} {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) {r : L} (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) : L :=
  planeMeetLine (show planeOfLinePoint r (not_mem_rule_of_not_mem hP₀S hr) ≠ π from
    fun h ↦ hP₀π (h ▸ point_mem_planeOfLinePoint r (not_mem_rule_of_not_mem hP₀S hr)))

lemma ruleProjLine_def [EquipalAxiom P L] {S : RuledSurface P L} {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) {r : L} (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) :
    ruleProjLine hP₀S hP₀π hr =
      planeMeetLine (show planeOfLinePoint r (not_mem_rule_of_not_mem hP₀S hr) ≠ π from
        fun h ↦ hP₀π (h ▸ point_mem_planeOfLinePoint r (not_mem_rule_of_not_mem hP₀S hr))) := by
  unfold ruleProjLine; rfl

lemma ruleProjLine_in_plane [EquipalAxiom P L] {S : RuledSurface P L} {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) {r : L} (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) :
    LineInPlane (ruleProjLine hP₀S hP₀π hr) π :=
  ruleProjLine_def hP₀S hP₀π hr ▸ planeMeetLine_lineInPlane_right _

@[simp] lemma mem_ruleProjLine_iff [EquipalAxiom P L] {S : RuledSurface P L} {P₀ : P}
    (hP₀S : P₀ ∉ S) {π : Plane P L} (hP₀π : P₀ ∉ π) {r : L}
    (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) {X : P} :
    X ∈ ruleProjLine hP₀S hP₀π hr ↔
      X ∈ planeOfLinePoint r (not_mem_rule_of_not_mem hP₀S hr) ∧ X ∈ π := by
  rw [ruleProjLine_def, mem_planeMeetLine_iff]

/-- Projection of the first ruling `S.ruling₁` from `P₀ ∉ S` onto `π` (`P₀ ∉ π`). -/
def ruling₁Proj [EquipalAxiom P L] (S : RuledSurface P L) {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) : Set L :=
  {l : L | ∃ (r : L) (hr : r ∈ S.ruling₁), l = ruleProjLine hP₀S hP₀π (Or.inl hr)}

lemma ruling₁Proj_def [EquipalAxiom P L] (S : RuledSurface P L) {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) :
    ruling₁Proj S hP₀S hP₀π =
      {l : L | ∃ (r : L) (hr : r ∈ S.ruling₁), l = ruleProjLine hP₀S hP₀π (Or.inl hr)} := by
  unfold ruling₁Proj; rfl

@[simp] lemma mem_ruling₁Proj_iff [EquipalAxiom P L] (S : RuledSurface P L) {P₀ : P}
    (hP₀S : P₀ ∉ S) {π : Plane P L} (hP₀π : P₀ ∉ π) {l : L} :
    l ∈ ruling₁Proj S hP₀S hP₀π ↔
      ∃ (r : L) (hr : r ∈ S.ruling₁), l = ruleProjLine hP₀S hP₀π (Or.inl hr) := by
  unfold ruling₁Proj; rfl

/-- Projection of the second ruling `S.ruling₂` from `P₀ ∉ S` onto `π` (`P₀ ∉ π`). -/
def ruling₂Proj [EquipalAxiom P L] (S : RuledSurface P L) {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) : Set L :=
  {l : L | ∃ (r : L) (hr : r ∈ S.ruling₂), l = ruleProjLine hP₀S hP₀π (Or.inr hr)}

lemma ruling₂Proj_def [EquipalAxiom P L] (S : RuledSurface P L) {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) :
    ruling₂Proj S hP₀S hP₀π =
      {l : L | ∃ (r : L) (hr : r ∈ S.ruling₂), l = ruleProjLine hP₀S hP₀π (Or.inr hr)} := by
  unfold ruling₂Proj; rfl

@[simp] lemma mem_ruling₂Proj_iff [EquipalAxiom P L] (S : RuledSurface P L) {P₀ : P}
    (hP₀S : P₀ ∉ S) {π : Plane P L} (hP₀π : P₀ ∉ π) {l : L} :
    l ∈ ruling₂Proj S hP₀S hP₀π ↔
      ∃ (r : L) (hr : r ∈ S.ruling₂), l = ruleProjLine hP₀S hP₀π (Or.inr hr) := by
  unfold ruling₂Proj; rfl

private lemma ruling₁Proj_congr_point [EquipalAxiom P L] (S : RuledSurface P L) {P₁ P₂ : P}
    (h : P₁ = P₂) (h1S : P₁ ∉ S) (h2S : P₂ ∉ S) {π : Plane P L} (h1π : P₁ ∉ π) (h2π : P₂ ∉ π) :
    ruling₁Proj S h1S h1π = ruling₁Proj S h2S h2π := by subst h; rfl

private lemma ruling₂Proj_congr_point [EquipalAxiom P L] (S : RuledSurface P L) {P₁ P₂ : P}
    (h : P₁ = P₂) (h1S : P₁ ∉ S) (h2S : P₂ ∉ S) {π : Plane P L} (h1π : P₁ ∉ π) (h2π : P₂ ∉ π) :
    ruling₂Proj S h1S h1π = ruling₂Proj S h2S h2π := by subst h; rfl

variable [NonFano P L] [EquipalAxiom P L]

/-- From the 3D pole of a non-tangent plane `π`, projecting `S.rule₁ hZS` (`Z ∈ S ∩ π`) onto `π`
yields `sectionPolarLine S hπ hZπ` (`HarmonicCurves.tex`, line 435). -/
theorem ruleProjLine_ruling₁_polarPoint3D (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {Z : P} (hZS : Z ∈ S) (hZπ : Z ∈ π) :
    ruleProjLine (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
      (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) (Or.inl (S.rule₁_mem_ruling₁ hZS)) =
      sectionPolarLine S hπ hZπ := by
  have hP₀_tan : polarPoint3D S π ∈ tangentPlane S hZS := by
    rw [← polarPlane3D_of_mem S hZS, mem_polarPlane3D_comm, polarPlane3D_polarPoint3D]; exact hZπ
  have hpl : planeOfLinePoint (S.rule₁ hZS) (not_mem_rule_of_not_mem
      (polarPoint3D_not_mem_of_not_isTangentPlane S hπ) (Or.inl (S.rule₁_mem_ruling₁ hZS))) =
      tangentPlane S hZS :=
    (Plane.eq_of_line_point (rule₁_lineInPlane_tangentPlane S hZS) hP₀_tan _).symm
  rw [sectionPolarLine_of_mem_ruledSurface S hπ hZπ hZS, eq_planeMeetLine_iff]
  intro Y; rw [mem_ruleProjLine_iff, hpl]

/-- From the 3D pole of a non-tangent plane `π`, projecting `S.rule₂ hZS` (`Z ∈ S ∩ π`) onto `π`
yields `sectionPolarLine S hπ hZπ` (`HarmonicCurves.tex`, line 435). -/
theorem ruleProjLine_ruling₂_polarPoint3D (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {Z : P} (hZS : Z ∈ S) (hZπ : Z ∈ π) :
    ruleProjLine (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
      (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) (Or.inr (S.rule₂_mem_ruling₂ hZS)) =
      sectionPolarLine S hπ hZπ := by
  have hP₀_tan : polarPoint3D S π ∈ tangentPlane S hZS := by
    rw [← polarPlane3D_of_mem S hZS, mem_polarPlane3D_comm, polarPlane3D_polarPoint3D]; exact hZπ
  have hpl : planeOfLinePoint (S.rule₂ hZS) (not_mem_rule_of_not_mem
      (polarPoint3D_not_mem_of_not_isTangentPlane S hπ) (Or.inr (S.rule₂_mem_ruling₂ hZS))) =
      tangentPlane S hZS :=
    (Plane.eq_of_line_point (rule₂_lineInPlane_tangentPlane S hZS) hP₀_tan _).symm
  rw [sectionPolarLine_of_mem_ruledSurface S hπ hZπ hZS, eq_planeMeetLine_iff]
  intro Y; rw [mem_ruleProjLine_iff, hpl]

private lemma sectionPolarLine_eq_dualityEquiv (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) (Q : Quadrangle π)
    (hsec : S.carrier ∩ π.carrier = harmonicCurve π Q) {Z : P} (hZ : Z ∈ harmonicCurve π Q) :
    sectionPolarLine S hπ (harmonicCurve_subset_plane hZ) = (dualityEquiv π Q ⟨Z, hZ⟩ : L) := by
  have hiso : ruledSurfaceSectionPolarityIso S hπ = harmonicCurvePolarityIso π Q :=
    planePolarity_eq_of_absolute_eq Q (ruledSurfaceSectionPolarityIso S hπ)
      (isPolarity_ruledSurfaceSectionPolarityIso S hπ)
      ((planePolarityAbsSet_ruledSurfaceSectionPolarityIso S hπ).trans hsec)
      fun X hX hXn hXx Y hY ↦ by
        rw [← hsec] at hXn ⊢
        have hXx' : X ∉ sectionPolarLine S hπ hX := by
          rwa [planePolarityLine_ruledSurfaceSectionPolarityIso] at hXx
        rw [planeHarmonicReflection_mirror_congr hX _ hXx (sectionPolarLine_in_plane S hπ hX)
          hXx' (planePolarityLine_ruledSurfaceSectionPolarityIso S hπ hX) Y]
        exact planeHarmonicReflection_mem_ruledSurface_section_iff S hπ hX hXn hXx' hY
  have hZπ := harmonicCurve_subset_plane hZ
  calc sectionPolarLine S hπ hZπ
      = planePolarityLine (ruledSurfaceSectionPolarityIso S hπ) hZπ :=
          (planePolarityLine_ruledSurfaceSectionPolarityIso S hπ hZπ).symm
    _ = polarLine2D π Q hZπ := by rw [hiso, planePolarityLine_harmonicCurvePolarityIso]
    _ = (dualityEquiv π Q ⟨Z, hZ⟩ : L) := polarLine2D_of_mem_harmonicCurve Q hZ

/-- The projection of `S.ruling₁` from `polarPoint3D S π` onto a non-tangent plane `π` cutting `S`
in `harmonicCurve π Q` equals `tangentBundle π Q` (`HarmonicCurves.tex`, lines 435–439). -/
theorem ruling₁Proj_polarPoint3D_eq_tangentBundle (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) (Q : Quadrangle π)
    (hsec : S.carrier ∩ π.carrier = harmonicCurve π Q) :
    ruling₁Proj S (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
      (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) = tangentBundle π Q := by
  ext l; rw [mem_ruling₁Proj_iff]; constructor
  · rintro ⟨r, hr, rfl⟩
    have hrπ := not_lineInPlane_ruling_of_not_isTangentPlane hπ (Or.inl hr)
    let Z := planeMeetPoint hrπ
    have hZS : Z ∈ S := ⟨r, hr, planeMeetPoint_mem_line hrπ⟩
    have hZπ : Z ∈ π := planeMeetPoint_mem_plane hrπ
    have hr_eq : S.rule₁ hZS = r := (existsUnique_ruling₁_through_point S hZS).unique
      ⟨S.rule₁_mem_ruling₁ hZS, S.mem_rule₁ hZS⟩ ⟨hr, planeMeetPoint_mem_line hrπ⟩
    have hZC : Z ∈ harmonicCurve π Q := hsec ▸ ⟨hZS, hZπ⟩
    have hproj : ruleProjLine (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
        (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) (Or.inl hr) =
        sectionPolarLine S hπ hZπ := by
      have h := ruleProjLine_ruling₁_polarPoint3D S hπ hZS hZπ
      simpa only [hr_eq] using h
    rw [hproj, sectionPolarLine_eq_dualityEquiv S hπ Q hsec hZC]
    exact (dualityEquiv π Q ⟨Z, hZC⟩).2
  · intro hl
    obtain ⟨⟨Z, hZC⟩, hZ_eq⟩ := (dualityEquiv π Q).surjective ⟨l, hl⟩
    have hZint : Z ∈ S.carrier ∩ π.carrier := hsec.symm ▸ hZC
    refine ⟨S.rule₁ hZint.1, S.rule₁_mem_ruling₁ hZint.1, ?_⟩
    rw [ruleProjLine_ruling₁_polarPoint3D S hπ hZint.1 hZint.2,
      sectionPolarLine_eq_dualityEquiv S hπ Q hsec hZC]
    exact (congrArg Subtype.val hZ_eq).symm

/-- The projection of `S.ruling₂` from `polarPoint3D S π` onto a non-tangent plane `π` cutting `S`
in `harmonicCurve π Q` equals `tangentBundle π Q` (`HarmonicCurves.tex`, lines 435–439). -/
theorem ruling₂Proj_polarPoint3D_eq_tangentBundle (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) (Q : Quadrangle π)
    (hsec : S.carrier ∩ π.carrier = harmonicCurve π Q) :
    ruling₂Proj S (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
      (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) = tangentBundle π Q := by
  ext l; rw [mem_ruling₂Proj_iff]; constructor
  · rintro ⟨r, hr, rfl⟩
    have hrπ := not_lineInPlane_ruling_of_not_isTangentPlane hπ (Or.inr hr)
    let Z := planeMeetPoint hrπ
    have hZS : Z ∈ S := mem_ruledSurface_iff_exists_ruling₂.mpr ⟨r, hr, planeMeetPoint_mem_line hrπ⟩
    have hZπ : Z ∈ π := planeMeetPoint_mem_plane hrπ
    have hr_eq : S.rule₂ hZS = r := (existsUnique_ruling₂_through_point S hZS).unique
      ⟨S.rule₂_mem_ruling₂ hZS, S.mem_rule₂ hZS⟩ ⟨hr, planeMeetPoint_mem_line hrπ⟩
    have hZC : Z ∈ harmonicCurve π Q := hsec ▸ ⟨hZS, hZπ⟩
    have hproj : ruleProjLine (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
        (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) (Or.inr hr) =
        sectionPolarLine S hπ hZπ := by
      have h := ruleProjLine_ruling₂_polarPoint3D S hπ hZS hZπ
      simpa only [hr_eq] using h
    rw [hproj, sectionPolarLine_eq_dualityEquiv S hπ Q hsec hZC]
    exact (dualityEquiv π Q ⟨Z, hZC⟩).2
  · intro hl
    obtain ⟨⟨Z, hZC⟩, hZ_eq⟩ := (dualityEquiv π Q).surjective ⟨l, hl⟩
    have hZint : Z ∈ S.carrier ∩ π.carrier := hsec.symm ▸ hZC
    refine ⟨S.rule₂ hZint.1, S.rule₂_mem_ruling₂ hZint.1, ?_⟩
    rw [ruleProjLine_ruling₂_polarPoint3D S hπ hZint.1 hZint.2,
      sectionPolarLine_eq_dualityEquiv S hπ Q hsec hZC]
    exact (congrArg Subtype.val hZ_eq).symm

/-- Projecting a rule of `S` from `P₀ ∉ S` onto an arbitrary plane `π` (`P₀ ∉ π`) is the
perspective image of its projection onto the polar plane `polarPlane3D S P₀`. -/
theorem ruleProjLine_eq_perspLine {S : RuledSurface P L} {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) {r : L} (hr : r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) :
    ruleProjLine hP₀S hP₀π hr = perspLine (not_mem_polarPlane3D_of_not_mem S hP₀S) hP₀π
      (ruleProjLine_in_plane hP₀S (not_mem_polarPlane3D_of_not_mem S hP₀S) hr) := by
  have hP₀π₀ := not_mem_polarPlane3D_of_not_mem S hP₀S
  let α := planeOfLinePoint r (not_mem_rule_of_not_mem hP₀S hr)
  have hP₀α : P₀ ∈ α := point_mem_planeOfLinePoint r _
  refine (eq_perspLine_iff hP₀π₀ hP₀π _).mpr ⟨ruleProjLine_in_plane hP₀S hP₀π hr, fun X hX ↦ ?_⟩
  rw [mem_ruleProjLine_iff, mem_ruleProjLine_iff, and_iff_left hX,
    and_iff_left (perspPoint_mem_plane hP₀π₀ hP₀π hX)]
  have hP₀X : P₀ ≠ X := fun h ↦ hP₀π₀ (h ▸ hX)
  have hX'_mem : perspPoint hP₀π₀ hP₀π hX ∈ join (L := L) hP₀X := perspPoint_mem_join hP₀π₀ hP₀π hX
  have hP₀X' : P₀ ≠ perspPoint hP₀π₀ hP₀π hX := fun h ↦
    hP₀π (h ▸ perspPoint_mem_plane hP₀π₀ hP₀π hX)
  exact ⟨fun hXα ↦ Plane.join_mem hP₀α hXα hP₀X _ hX'_mem,
    fun hX'α ↦ Plane.join_mem hP₀α hX'α hP₀X' X
      ((join_eq_of_mem hP₀X' (mem_join_left hP₀X) hX'_mem).symm ▸ mem_join_right hP₀X)⟩

omit [NonFano P L] [EquipalAxiom P L] in
private lemma perspLine_congr {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {l₁ l₂ : L} (hl₁ : LineInPlane l₁ π₁) (hl₂ : LineInPlane l₂ π₁) (h : l₁ = l₂) :
    perspLine hO₁ hO₂ hl₁ = perspLine hO₁ hO₂ hl₂ := by subst h; rfl

/-- Projecting `S.ruling₁` from any external point `P₀ ∉ S` onto any plane `π` (`P₀ ∉ π`) yields
a harmonic bundle in `π` (`HarmonicCurves.tex`, Theorem `teo:CH-SR`). -/
theorem ruling₁Proj_is_harmonicBundle (S : RuledSurface P L) {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) :
    ∃ W : Quadrilateral π, ruling₁Proj S hP₀S hP₀π = harmonicBundle π W := by
  have hπ₀_nt := not_isTangentPlane_polarPlane3D_of_not_mem S hP₀S
  have hP₀π₀ := not_mem_polarPlane3D_of_not_mem S hP₀S
  obtain ⟨Q₀, hsec₀⟩ := ruledSurface_section_is_harmonicCurve S hπ₀_nt
  have hproj₀ : ruling₁Proj S hP₀S hP₀π₀ = harmonicBundle (polarPlane3D S P₀)
      Q₀.tangentQuadrilateral := by
    have h1 := ruling₁Proj_congr_point S (polarPoint3D_polarPlane3D S P₀).symm hP₀S
      (polarPoint3D_not_mem_of_not_isTangentPlane S hπ₀_nt) hP₀π₀
      (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ₀_nt)
    exact h1.trans ((ruling₁Proj_polarPoint3D_eq_tangentBundle S hπ₀_nt Q₀ hsec₀).trans
      (tangentBundle_def _ _))
  refine ⟨perspQuadrilateral hP₀π₀ hP₀π Q₀.tangentQuadrilateral, ?_⟩
  ext l; constructor
  · rw [mem_ruling₁Proj_iff]; rintro ⟨r, hr, rfl⟩
    rw [ruleProjLine_eq_perspLine hP₀S hP₀π (Or.inl hr),
      perspLine_mem_harmonicBundle_iff hP₀π₀ hP₀π Q₀.tangentQuadrilateral]
    rw [← hproj₀, mem_ruling₁Proj_iff]; exact ⟨r, hr, rfl⟩
  · intro hl
    have hlπ : LineInPlane l π := (mem_harmonicBundle_iff.mp hl).1
    have hl₀ : perspLine hP₀π hP₀π₀ hlπ ∈
        harmonicBundle (polarPlane3D S P₀) Q₀.tangentQuadrilateral := by
      rw [← perspLine_mem_harmonicBundle_iff hP₀π₀ hP₀π Q₀.tangentQuadrilateral
        (perspLine_in_plane hP₀π hP₀π₀ hlπ), perspLine_inv]; exact hl
    rw [← hproj₀, mem_ruling₁Proj_iff] at hl₀
    obtain ⟨r, hr, hr_eq⟩ := hl₀
    rw [mem_ruling₁Proj_iff]; refine ⟨r, hr, ?_⟩
    rw [ruleProjLine_eq_perspLine hP₀S hP₀π (Or.inl hr)]
    exact (perspLine_inv hP₀π hP₀π₀ hlπ).symm.trans (perspLine_congr hP₀π₀ hP₀π _ _ hr_eq)

/-- Projecting `S.ruling₂` from any external point `P₀ ∉ S` onto any plane `π` (`P₀ ∉ π`) yields
a harmonic bundle in `π` (`HarmonicCurves.tex`, Theorem `teo:CH-SR`). -/
theorem ruling₂Proj_is_harmonicBundle (S : RuledSurface P L) {P₀ : P} (hP₀S : P₀ ∉ S)
    {π : Plane P L} (hP₀π : P₀ ∉ π) :
    ∃ W : Quadrilateral π, ruling₂Proj S hP₀S hP₀π = harmonicBundle π W := by
  have hπ₀_nt := not_isTangentPlane_polarPlane3D_of_not_mem S hP₀S
  have hP₀π₀ := not_mem_polarPlane3D_of_not_mem S hP₀S
  obtain ⟨Q₀, hsec₀⟩ := ruledSurface_section_is_harmonicCurve S hπ₀_nt
  have hproj₀ : ruling₂Proj S hP₀S hP₀π₀ = harmonicBundle (polarPlane3D S P₀)
      Q₀.tangentQuadrilateral := by
    have h1 := ruling₂Proj_congr_point S (polarPoint3D_polarPlane3D S P₀).symm hP₀S
      (polarPoint3D_not_mem_of_not_isTangentPlane S hπ₀_nt) hP₀π₀
      (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ₀_nt)
    exact h1.trans ((ruling₂Proj_polarPoint3D_eq_tangentBundle S hπ₀_nt Q₀ hsec₀).trans
      (tangentBundle_def _ _))
  refine ⟨perspQuadrilateral hP₀π₀ hP₀π Q₀.tangentQuadrilateral, ?_⟩
  ext l; constructor
  · rw [mem_ruling₂Proj_iff]; rintro ⟨r, hr, rfl⟩
    rw [ruleProjLine_eq_perspLine hP₀S hP₀π (Or.inr hr),
      perspLine_mem_harmonicBundle_iff hP₀π₀ hP₀π Q₀.tangentQuadrilateral]
    rw [← hproj₀, mem_ruling₂Proj_iff]; exact ⟨r, hr, rfl⟩
  · intro hl
    have hlπ : LineInPlane l π := (mem_harmonicBundle_iff.mp hl).1
    have hl₀ : perspLine hP₀π hP₀π₀ hlπ ∈
        harmonicBundle (polarPlane3D S P₀) Q₀.tangentQuadrilateral := by
      rw [← perspLine_mem_harmonicBundle_iff hP₀π₀ hP₀π Q₀.tangentQuadrilateral
        (perspLine_in_plane hP₀π hP₀π₀ hlπ), perspLine_inv]; exact hl
    rw [← hproj₀, mem_ruling₂Proj_iff] at hl₀
    obtain ⟨r, hr, hr_eq⟩ := hl₀
    rw [mem_ruling₂Proj_iff]; refine ⟨r, hr, ?_⟩
    rw [ruleProjLine_eq_perspLine hP₀S hP₀π (Or.inr hr)]
    exact (perspLine_inv hP₀π hP₀π₀ hlπ).symm.trans (perspLine_congr hP₀π₀ hP₀π _ _ hr_eq)

/-- Every harmonic bundle in `π` is the projection of the first ruling of some doubly-ruled
surface from an external point (`HarmonicCurves.tex`, Theorem `teo:CH-SR`). -/
theorem harmonicBundle_eq_ruling₁Proj {π : Plane P L} (W : Quadrilateral π) :
    ∃ (S : RuledSurface P L) (P₀ : P) (hP₀S : P₀ ∉ S) (hP₀π : P₀ ∉ π),
      ruling₁Proj S hP₀S hP₀π = harmonicBundle π W := by
  let Q := W.contactQuadrangle
  obtain ⟨S, _, _, _, _, hπ_nt, hsec⟩ := exists_ruledSurface_section_eq_harmonicCurve Q
  refine ⟨S, polarPoint3D S π, polarPoint3D_not_mem_of_not_isTangentPlane S hπ_nt,
    polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ_nt, ?_⟩
  rw [ruling₁Proj_polarPoint3D_eq_tangentBundle S hπ_nt Q hsec, tangentBundle_def,
    W.contactQuadrangle_tangentQuadrilateral]

/-- Every harmonic bundle in `π` is the projection of the second ruling of some doubly-ruled
surface from an external point (`HarmonicCurves.tex`, Theorem `teo:CH-SR`). -/
theorem harmonicBundle_eq_ruling₂Proj {π : Plane P L} (W : Quadrilateral π) :
    ∃ (S : RuledSurface P L) (P₀ : P) (hP₀S : P₀ ∉ S) (hP₀π : P₀ ∉ π),
      ruling₂Proj S hP₀S hP₀π = harmonicBundle π W := by
  let Q := W.contactQuadrangle
  obtain ⟨S, _, _, _, _, hπ_nt, hsec⟩ := exists_ruledSurface_section_eq_harmonicCurve Q
  refine ⟨S, polarPoint3D S π, polarPoint3D_not_mem_of_not_isTangentPlane S hπ_nt,
    polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ_nt, ?_⟩
  rw [ruling₂Proj_polarPoint3D_eq_tangentBundle S hπ_nt Q hsec, tangentBundle_def,
    W.contactQuadrangle_tangentQuadrilateral]

/-- **Theorem `teo:CH-SR`** (`HarmonicCurves.tex`, lines 437–439): harmonic curves are precisely
the non-tangent plane sections of doubly-ruled surfaces; harmonic bundles are precisely the
projections of rulings from external points; and the tangent bundle of a non-tangent section is
the projection from its 3D pole of either ruling. -/
theorem harmonicCurves_and_ruledSurfaceSections :
    (∀ (S : RuledSurface P L) (π : Plane P L), ¬ isTangentPlane S π →
      ∃ Q : Quadrangle π, S.carrier ∩ π.carrier = harmonicCurve π Q) ∧
    (∀ (π : Plane P L) (Q : Quadrangle π),
      ∃ (S : RuledSurface P L) (P₀ : P), P₀ ∉ π ∧ P₀ ∉ S ∧ polarPlane3D S P₀ = π ∧
        ¬ isTangentPlane S π ∧ S.carrier ∩ π.carrier = harmonicCurve π Q) ∧
    (∀ (S : RuledSurface P L) (P₀ : P) (hP₀S : P₀ ∉ S) (π : Plane P L) (hP₀π : P₀ ∉ π),
      (∃ W : Quadrilateral π, ruling₁Proj S hP₀S hP₀π = harmonicBundle π W) ∧
      (∃ W : Quadrilateral π, ruling₂Proj S hP₀S hP₀π = harmonicBundle π W)) ∧
    (∀ (π : Plane P L) (W : Quadrilateral π),
      ∃ (S : RuledSurface P L) (P₀ : P) (hP₀S : P₀ ∉ S) (hP₀π : P₀ ∉ π),
        ruling₁Proj S hP₀S hP₀π = harmonicBundle π W ∧
        ruling₂Proj S hP₀S hP₀π = harmonicBundle π W) ∧
    (∀ (S : RuledSurface P L) (π : Plane P L) (hπ : ¬ isTangentPlane S π) (Q : Quadrangle π),
      S.carrier ∩ π.carrier = harmonicCurve π Q →
      ruling₁Proj S (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
        (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) = tangentBundle π Q ∧
      ruling₂Proj S (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
        (polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ) = tangentBundle π Q) := by
  refine ⟨fun S _ hπ ↦ ruledSurface_section_is_harmonicCurve S hπ,
    fun _ Q ↦ exists_ruledSurface_section_eq_harmonicCurve Q,
    fun S _ hP₀S _ hP₀π ↦
      ⟨ruling₁Proj_is_harmonicBundle S hP₀S hP₀π, ruling₂Proj_is_harmonicBundle S hP₀S hP₀π⟩,
    fun _ W ↦ ?_,
    fun S _ hπ Q hsec ↦ ⟨ruling₁Proj_polarPoint3D_eq_tangentBundle S hπ Q hsec,
      ruling₂Proj_polarPoint3D_eq_tangentBundle S hπ Q hsec⟩⟩
  let Q := W.contactQuadrangle
  obtain ⟨S, _, _, _, _, hπ_nt, hsec⟩ := exists_ruledSurface_section_eq_harmonicCurve Q
  refine ⟨S, polarPoint3D S _, polarPoint3D_not_mem_of_not_isTangentPlane S hπ_nt,
    polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ_nt, ?_, ?_⟩
  · rw [ruling₁Proj_polarPoint3D_eq_tangentBundle S hπ_nt Q hsec, tangentBundle_def,
      W.contactQuadrangle_tangentQuadrilateral]
  · rw [ruling₂Proj_polarPoint3D_eq_tangentBundle S hπ_nt Q hsec, tangentBundle_def,
      W.contactQuadrangle_tangentQuadrilateral]

end RulingProjections

section PascalsTheorem

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- Two chords `X₁ ∨ Y₁` and `X₂ ∨ Y₂` of a harmonic curve are distinct whenever `X₂ ∉ {X₁, Y₁}`. -/
lemma harmonicCurve_chord_ne [NonFano P L] [EquipalAxiom P L] {π : Plane P L} (Q : Quadrangle π)
    {X₁ Y₁ X₂ Y₂ : P} (hX₁ : X₁ ∈ harmonicCurve π Q) (hY₁ : Y₁ ∈ harmonicCurve π Q)
    (hX₂ : X₂ ∈ harmonicCurve π Q)
    (hXY₁ : X₁ ≠ Y₁) (hXY₂ : X₂ ≠ Y₂) (hX₁₂ : X₁ ≠ X₂) (hY₁X₂ : Y₁ ≠ X₂) :
    join (L := L) hXY₁ ≠ join (L := L) hXY₂ := fun h ↦ by
  have hlπ : LineInPlane (join (L := L) hXY₁) π :=
    Plane.join_mem (harmonicCurve_subset_plane hX₁) (harmonicCurve_subset_plane hY₁) hXY₁
  rcases harmonicCurve_line_inter_le_two π Q hlπ (mem_join_left hXY₁) (mem_join_right hXY₁)
      (h ▸ mem_join_left hXY₂) hX₁ hY₁ hX₂ with h1 | h2 | h3
  exacts [hXY₁ h1, hX₁₂ h2, hY₁X₂ h3]

private lemma eq_planeMeetLine_of_mem_planes {π₁ π₂ : Plane P L} {l : L} (hne : π₁ ≠ π₂)
    (hl₁ : LineInPlane l π₁) (hl₂ : LineInPlane l π₂) : l = planeMeetLine hne :=
  (eq_planeMeetLine_iff hne).mpr fun x ↦
    ⟨fun hx ↦ ⟨hl₁ x hx, hl₂ x hx⟩, fun ⟨hx₁, hx₂⟩ ↦ by
      by_contra hxl
      exact hne ((Plane.eq_of_line_point hl₁ hx₁ hxl).trans
        (Plane.eq_of_line_point hl₂ hx₂ hxl).symm)⟩

private lemma pascal_diag_point_mem_pappusLine {π μ : Plane P L} (hμπ : μ ≠ π)
    {Aj Ak Bj Bk Mjj Mkk : P} (hAjπ : Aj ∈ π) (hAkπ : Ak ∈ π) (hBjπ : Bj ∈ π) (hBkπ : Bk ∈ π)
    (hAjBk : Aj ≠ Bk) (hAkBj : Ak ≠ Bj) (hAjBj : Aj ≠ Bj)
    {aj ak bj bk : L} (hajπ : ¬ LineInPlane aj π) (hakπ : ¬ LineInPlane ak π)
    (hbjπ : ¬ LineInPlane bj π)
    (hAjaj : Aj ∈ aj) (hAkak : Ak ∈ ak) (hBjbj : Bj ∈ bj) (hBkbk : Bk ∈ bk)
    (hMjj_aj : Mjj ∈ aj) (hMjj_bj : Mjj ∈ bj) (hMkk_ak : Mkk ∈ ak) (hMkk_bk : Mkk ∈ bk)
    (hMjjμ : Mjj ∈ μ) (hMkkμ : Mkk ∈ μ) (hM_ne : Mjj ≠ Mkk)
    (hm_jk : LinesMeet (P := P) aj bk) (hm_kj : LinesMeet (P := P) ak bj)
    (hside_ne : join (L := L) hAjBk ≠ join (L := L) hAkBj) :
    meetPoint hside_ne (Plane.lines_meet (Plane.join_mem hAjπ hBkπ hAjBk)
      (Plane.join_mem hAkπ hBjπ hAkBj)) ∈ planeMeetLine hμπ := by
  have hMjjπ : Mjj ∉ π := fun hMπ ↦ by
    have h1 : Mjj = Aj := by
      by_contra h; exact hajπ ((join_eq_of_mem h hMjj_aj hAjaj).symm ▸ Plane.join_mem hMπ hAjπ h)
    have h2 : Mjj = Bj := by
      by_contra h; exact hbjπ ((join_eq_of_mem h hMjj_bj hBjbj).symm ▸ Plane.join_mem hMπ hBjπ h)
    exact hAjBj (h1.symm.trans h2)
  have hdπ : ¬ LineInPlane (join (L := L) hM_ne) π := fun hd ↦ hMjjπ (hd Mjj (mem_join_left hM_ne))
  let W := planeMeetPoint hdπ
  have hWd : W ∈ join (L := L) hM_ne := planeMeetPoint_mem_line hdπ
  have hWπ : W ∈ π := planeMeetPoint_mem_plane hdπ
  have hWμ : W ∈ μ := Plane.join_mem hMjjμ hMkkμ hM_ne W hWd
  have haj_ne_bk : aj ≠ bk := fun h ↦
    hajπ ((join_eq_of_mem hAjBk hAjaj (h ▸ hBkbk)).symm ▸ Plane.join_mem hAjπ hBkπ hAjBk)
  have hak_ne_bj : ak ≠ bj := fun h ↦
    hakπ ((join_eq_of_mem hAkBj hAkak (h ▸ hBjbj)).symm ▸ Plane.join_mem hAkπ hBjπ hAkBj)
  have hW_jk : W ∈ join (L := L) hAjBk := by
    let σ := planeOfIntersectingLines haj_ne_bk hm_jk
    have hσπ : σ ≠ π := fun h ↦ hajπ (h ▸ left_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk)
    have hline : LineInPlane (join (L := L) hAjBk) σ := Plane.join_mem
      (left_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk Aj hAjaj)
      (right_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk Bk hBkbk) hAjBk
    have hdσ : LineInPlane (join (L := L) hM_ne) σ := Plane.join_mem
      (left_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk Mjj hMjj_aj)
      (right_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk Mkk hMkk_bk) hM_ne
    rw [eq_planeMeetLine_of_mem_planes hσπ hline (Plane.join_mem hAjπ hBkπ hAjBk)]
    exact (mem_planeMeetLine_iff hσπ).mpr ⟨hdσ W hWd, hWπ⟩
  have hW_kj : W ∈ join (L := L) hAkBj := by
    let σ := planeOfIntersectingLines hak_ne_bj hm_kj
    have hσπ : σ ≠ π := fun h ↦ hakπ (h ▸ left_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj)
    have hline : LineInPlane (join (L := L) hAkBj) σ := Plane.join_mem
      (left_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj Ak hAkak)
      (right_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj Bj hBjbj) hAkBj
    have hdσ : LineInPlane (join (L := L) hM_ne) σ := Plane.join_mem
      (right_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj Mjj hMjj_bj)
      (left_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj Mkk hMkk_ak) hM_ne
    rw [eq_planeMeetLine_of_mem_planes hσπ hline (Plane.join_mem hAkπ hBjπ hAkBj)]
    exact (mem_planeMeetLine_iff hσπ).mpr ⟨hdσ W hWd, hWπ⟩
  have hW_eq : W = meetPoint hside_ne (Plane.lines_meet (Plane.join_mem hAjπ hBkπ hAjBk)
      (Plane.join_mem hAkπ hBjπ hAkBj)) :=
    (eq_meetPoint_iff hside_ne _).mpr ⟨hW_jk, hW_kj⟩
  rw [← hW_eq, mem_planeMeetLine_iff]; exact ⟨hWμ, hWπ⟩

/-- **Pascal's Hexagon Theorem on a harmonic curve** (`HarmonicCurves.tex`, lines 450–454,
472–482), proved via Dandelin's 3D lift to a doubly-ruled surface: for six pairwise distinct
points `A₁, A₂, A₃, B₁, B₂, B₃ ∈ harmonicCurve π Q`, the three opposite-side intersections
`P₁ = (A₂ ∨ B₃) ∧ (A₃ ∨ B₂)`, `P₂ = (A₃ ∨ B₁) ∧ (A₁ ∨ B₃)`, and `P₃ = (A₁ ∨ B₂) ∧ (A₂ ∨ B₁)`
are collinear. -/
theorem pascals_theorem_harmonicCurve [NonFano P L] [EquipalAxiom P L] {π : Plane P L}
    (Q : Quadrangle π) {A₁ A₂ A₃ B₁ B₂ B₃ : P}
    (hA₁ : A₁ ∈ harmonicCurve π Q) (hA₂ : A₂ ∈ harmonicCurve π Q) (hA₃ : A₃ ∈ harmonicCurve π Q)
    (hB₁ : B₁ ∈ harmonicCurve π Q) (hB₂ : B₂ ∈ harmonicCurve π Q) (hB₃ : B₃ ∈ harmonicCurve π Q)
    (hA₁₂ : A₁ ≠ A₂) (hA₁₃ : A₁ ≠ A₃) (hA₂₃ : A₂ ≠ A₃) (hB₁₂ : B₁ ≠ B₂)
    (hA₁B₁ : A₁ ≠ B₁) (hA₁B₂ : A₁ ≠ B₂) (hA₁B₃ : A₁ ≠ B₃)
    (hA₂B₁ : A₂ ≠ B₁) (hA₂B₂ : A₂ ≠ B₂) (hA₂B₃ : A₂ ≠ B₃)
    (hA₃B₁ : A₃ ≠ B₁) (hA₃B₂ : A₃ ≠ B₂) (hA₃B₃ : A₃ ≠ B₃) :
    Collinear (L := L)
      (meetPoint (harmonicCurve_chord_ne Q hA₂ hB₃ hA₃ hA₂B₃ hA₃B₂ hA₂₃ hA₃B₃.symm)
        (Plane.lines_meet
          (Plane.join_mem (harmonicCurve_subset_plane hA₂) (harmonicCurve_subset_plane hB₃) hA₂B₃)
          (Plane.join_mem (harmonicCurve_subset_plane hA₃) (harmonicCurve_subset_plane hB₂) hA₃B₂)))
      (meetPoint (harmonicCurve_chord_ne Q hA₃ hB₁ hA₁ hA₃B₁ hA₁B₃ hA₁₃.symm hA₁B₁.symm)
        (Plane.lines_meet
          (Plane.join_mem (harmonicCurve_subset_plane hA₃) (harmonicCurve_subset_plane hB₁) hA₃B₁)
          (Plane.join_mem (harmonicCurve_subset_plane hA₁) (harmonicCurve_subset_plane hB₃) hA₁B₃)))
      (meetPoint (harmonicCurve_chord_ne Q hA₁ hB₂ hA₂ hA₁B₂ hA₂B₁ hA₁₂ hA₂B₂.symm)
        (Plane.lines_meet
          (Plane.join_mem (harmonicCurve_subset_plane hA₁) (harmonicCurve_subset_plane hB₂) hA₁B₂)
          (Plane.join_mem (harmonicCurve_subset_plane hA₂) (harmonicCurve_subset_plane hB₁)
            hA₂B₁))) := by
  obtain ⟨S, _, _, _, _, hπ_nt, hsec⟩ := exists_ruledSurface_section_eq_harmonicCurve Q
  have hA₁S : A₁ ∈ S := (hsec.symm ▸ hA₁).1; have hA₁π := harmonicCurve_subset_plane hA₁
  have hA₂S : A₂ ∈ S := (hsec.symm ▸ hA₂).1; have hA₂π := harmonicCurve_subset_plane hA₂
  have hA₃S : A₃ ∈ S := (hsec.symm ▸ hA₃).1; have hA₃π := harmonicCurve_subset_plane hA₃
  have hB₁S : B₁ ∈ S := (hsec.symm ▸ hB₁).1; have hB₁π := harmonicCurve_subset_plane hB₁
  have hB₂S : B₂ ∈ S := (hsec.symm ▸ hB₂).1; have hB₂π := harmonicCurve_subset_plane hB₂
  have hB₃S : B₃ ∈ S := (hsec.symm ▸ hB₃).1; have hB₃π := harmonicCurve_subset_plane hB₃
  let a₁ := S.rule₁ hA₁S; let a₂ := S.rule₁ hA₂S; let a₃ := S.rule₁ hA₃S
  let b₁ := S.rule₂ hB₁S; let b₂ := S.rule₂ hB₂S; let b₃ := S.rule₂ hB₃S
  have hA₁a₁ : A₁ ∈ a₁ := S.mem_rule₁ hA₁S; have hA₂a₂ : A₂ ∈ a₂ := S.mem_rule₁ hA₂S
  have hA₃a₃ : A₃ ∈ a₃ := S.mem_rule₁ hA₃S
  have hB₁b₁ : B₁ ∈ b₁ := S.mem_rule₂ hB₁S; have hB₂b₂ : B₂ ∈ b₂ := S.mem_rule₂ hB₂S
  have hB₃b₃ : B₃ ∈ b₃ := S.mem_rule₂ hB₃S
  have ha₁_in : a₁ ∈ S.ruling₁ := S.rule₁_mem_ruling₁ hA₁S
  have ha₂_in : a₂ ∈ S.ruling₁ := S.rule₁_mem_ruling₁ hA₂S
  have ha₃_in : a₃ ∈ S.ruling₁ := S.rule₁_mem_ruling₁ hA₃S
  have hb₁_in : b₁ ∈ S.ruling₂ := S.rule₂_mem_ruling₂ hB₁S
  have hb₂_in : b₂ ∈ S.ruling₂ := S.rule₂_mem_ruling₂ hB₂S
  have hb₃_in : b₃ ∈ S.ruling₂ := S.rule₂_mem_ruling₂ hB₃S
  have ha₁π : ¬ LineInPlane a₁ π :=
    not_lineInPlane_ruling_of_not_isTangentPlane hπ_nt (Or.inl ha₁_in)
  have ha₂π : ¬ LineInPlane a₂ π :=
    not_lineInPlane_ruling_of_not_isTangentPlane hπ_nt (Or.inl ha₂_in)
  have ha₃π : ¬ LineInPlane a₃ π :=
    not_lineInPlane_ruling_of_not_isTangentPlane hπ_nt (Or.inl ha₃_in)
  have hb₁π : ¬ LineInPlane b₁ π :=
    not_lineInPlane_ruling_of_not_isTangentPlane hπ_nt (Or.inr hb₁_in)
  have hb₂π : ¬ LineInPlane b₂ π :=
    not_lineInPlane_ruling_of_not_isTangentPlane hπ_nt (Or.inr hb₂_in)
  have hb₃π : ¬ LineInPlane b₃ π :=
    not_lineInPlane_ruling_of_not_isTangentPlane hπ_nt (Or.inr hb₃_in)
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ ha₁π ((join_eq_of_mem hA₁₂ hA₁a₁ (h ▸ hA₂a₂)).symm ▸
    Plane.join_mem hA₁π hA₂π hA₁₂)
  have ha₁₃ : a₁ ≠ a₃ := fun h ↦ ha₁π ((join_eq_of_mem hA₁₃ hA₁a₁ (h ▸ hA₃a₃)).symm ▸
    Plane.join_mem hA₁π hA₃π hA₁₃)
  have ha₂₃ : a₂ ≠ a₃ := fun h ↦ ha₂π ((join_eq_of_mem hA₂₃ hA₂a₂ (h ▸ hA₃a₃)).symm ▸
    Plane.join_mem hA₂π hA₃π hA₂₃)
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ hb₁π ((join_eq_of_mem hB₁₂ hB₁b₁ (h ▸ hB₂b₂)).symm ▸
    Plane.join_mem hB₁π hB₂π hB₁₂)
  have ha₁_ne_b₁ : a₁ ≠ b₁ := fun h ↦ ha₁π ((join_eq_of_mem hA₁B₁ hA₁a₁ (h ▸ hB₁b₁)).symm ▸
    Plane.join_mem hA₁π hB₁π hA₁B₁)
  have ha₂_ne_b₂ : a₂ ≠ b₂ := fun h ↦ ha₂π ((join_eq_of_mem hA₂B₂ hA₂a₂ (h ▸ hB₂b₂)).symm ▸
    Plane.join_mem hA₂π hB₂π hA₂B₂)
  have ha₃_ne_b₃ : a₃ ≠ b₃ := fun h ↦ ha₃π ((join_eq_of_mem hA₃B₃ hA₃a₃ (h ▸ hB₃b₃)).symm ▸
    Plane.join_mem hA₃π hB₃π hA₃B₃)
  let M₁ := meetPoint ha₁_ne_b₁ (S.opposite_meet a₁ ha₁_in b₁ hb₁_in)
  let M₂ := meetPoint ha₂_ne_b₂ (S.opposite_meet a₂ ha₂_in b₂ hb₂_in)
  let M₃ := meetPoint ha₃_ne_b₃ (S.opposite_meet a₃ ha₃_in b₃ hb₃_in)
  have hM₁a : M₁ ∈ a₁ := meetPoint_mem_left _ _; have hM₁b : M₁ ∈ b₁ := meetPoint_mem_right _ _
  have hM₂a : M₂ ∈ a₂ := meetPoint_mem_left _ _; have hM₂b : M₂ ∈ b₂ := meetPoint_mem_right _ _
  have hM₃a : M₃ ∈ a₃ := meetPoint_mem_left _ _; have hM₃b : M₃ ∈ b₃ := meetPoint_mem_right _ _
  have hM₁₂ : M₁ ≠ M₂ := fun h ↦ S.pairwise_skew_ruling₁ ha₁_in ha₂_in ha₁₂ M₁ ⟨hM₁a, h ▸ hM₂a⟩
  have hM₁₃ : M₁ ≠ M₃ := fun h ↦ S.pairwise_skew_ruling₁ ha₁_in ha₃_in ha₁₃ M₁ ⟨hM₁a, h ▸ hM₃a⟩
  have hM₂₃ : M₂ ≠ M₃ := fun h ↦ S.pairwise_skew_ruling₁ ha₂_in ha₃_in ha₂₃ M₂ ⟨hM₂a, h ▸ hM₃a⟩
  have hnc_M : ¬ Collinear (L := L) M₁ M₂ M₃ := fun ⟨m, hm1, hm2, hm3⟩ ↦ by
    rcases line_mem_ruling_of_three_points (S := S) hM₁₂ hM₁₃ hM₂₃ ⟨a₁, ha₁_in, hM₁a⟩
        ⟨a₂, ha₂_in, hM₂a⟩ ⟨a₃, ha₃_in, hM₃a⟩ hm1 hm2 hm3 with hm_r1 | hm_r2
    · have hm_eq : m = a₁ := by
        by_contra h; exact S.pairwise_skew_ruling₁ hm_r1 ha₁_in h M₁ ⟨hm1, hM₁a⟩
      exact S.pairwise_skew_ruling₁ ha₁_in ha₂_in ha₁₂ M₂ ⟨hm_eq ▸ hm2, hM₂a⟩
    · have hm_eq : m = b₁ := by
        by_contra h; exact S.pairwise_skew_ruling₂ hm_r2 hb₁_in h M₁ ⟨hm1, hM₁b⟩
      exact S.pairwise_skew_ruling₂ hb₁_in hb₂_in hb₁₂ M₂ ⟨hm_eq ▸ hm2, hM₂b⟩
  let μ := planeOfThreePoints hnc_M
  have hM₁π : M₁ ∉ π := fun hMπ ↦ by
    have h1 : M₁ = A₁ := by
      by_contra h; exact ha₁π ((join_eq_of_mem h hM₁a hA₁a₁).symm ▸ Plane.join_mem hMπ hA₁π h)
    have h2 : M₁ = B₁ := by
      by_contra h; exact hb₁π ((join_eq_of_mem h hM₁b hB₁b₁).symm ▸ Plane.join_mem hMπ hB₁π h)
    exact hA₁B₁ (h1.symm.trans h2)
  have hμπ : μ ≠ π := fun h ↦ hM₁π (h ▸ mem_planeOfThreePoints_first hnc_M)
  refine ⟨planeMeetLine hμπ, ?_, ?_, ?_⟩
  · exact pascal_diag_point_mem_pappusLine hμπ hA₂π hA₃π hB₂π hB₃π hA₂B₃ hA₃B₂ hA₂B₂
      ha₂π ha₃π hb₂π hA₂a₂ hA₃a₃ hB₂b₂ hB₃b₃ hM₂a hM₂b hM₃a hM₃b
      (mem_planeOfThreePoints_second hnc_M) (mem_planeOfThreePoints_third hnc_M) hM₂₃
      (S.opposite_meet a₂ ha₂_in b₃ hb₃_in) (S.opposite_meet a₃ ha₃_in b₂ hb₂_in) _
  · exact pascal_diag_point_mem_pappusLine hμπ hA₃π hA₁π hB₃π hB₁π hA₃B₁ hA₁B₃ hA₃B₃
      ha₃π ha₁π hb₃π hA₃a₃ hA₁a₁ hB₃b₃ hB₁b₁ hM₃a hM₃b hM₁a hM₁b
      (mem_planeOfThreePoints_third hnc_M) (mem_planeOfThreePoints_first hnc_M) hM₁₃.symm
      (S.opposite_meet a₃ ha₃_in b₁ hb₁_in) (S.opposite_meet a₁ ha₁_in b₃ hb₃_in) _
  · exact pascal_diag_point_mem_pappusLine hμπ hA₁π hA₂π hB₁π hB₂π hA₁B₂ hA₂B₁ hA₁B₁
      ha₁π ha₂π hb₁π hA₁a₁ hA₂a₂ hB₁b₁ hB₂b₂ hM₁a hM₁b hM₂a hM₂b
      (mem_planeOfThreePoints_first hnc_M) (mem_planeOfThreePoints_second hnc_M) hM₁₂
      (S.opposite_meet a₁ ha₁_in b₂ hb₂_in) (S.opposite_meet a₂ ha₂_in b₁ hb₁_in) _

end PascalsTheorem

end Papers.arxiv_2410_16667
