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

public import Papers.arxiv_2410_16667.Plane

/-!
# Quadrangles, Quadrilaterals, Diagonal Triangles, and Harmonic Sets

Formalizes the foundational quadrangle and harmonic-set definitions from Section 2 of Abreu and
Bracho (`arXiv:2410.16667v1`, `HarmonicCurves.tex`, lines 77–115):

- `GeneralPosition`, `Concurrent`, `LinesGeneralPosition`: non-collinearity and concurrency
  predicates.
- `Quadrangle`, `Quadrilateral`, `DiagonalTriangle`: planar quadrangles, dual quadrilaterals,
  sides, diagonals, centers, diagonal points, horizons, and diagonal triangles.
- `IsHarmonicSet`, `isHarmonicSet_swap_first_pair`, `isHarmonicSet_swap_second_pair`,
  `exists_quadrangle_of_collinear`: harmonic quadruples of collinear points, pair-swapping
  invariance, and auxiliary quadrangle existence.

## Main declarations

- `Papers.«arxiv-2410.16667».Quadrangle`, `Quadrilateral`, `DiagonalTriangle`
- `Papers.«arxiv-2410.16667».IsHarmonicSet`, `isHarmonicSet_swap_first_pair`,
  `isHarmonicSet_swap_second_pair`
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section GeneralPositionDefs

variable {P L : Type*} [Membership P L]

/-- Four points are in *general position* if no three of them are collinear. -/
def GeneralPosition (a b c d : P) : Prop :=
  ¬ Collinear (L := L) a b c ∧ ¬ Collinear (L := L) a b d ∧
  ¬ Collinear (L := L) a c d ∧ ¬ Collinear (L := L) b c d

lemma generalPosition_def (a b c d : P) :
    GeneralPosition (L := L) a b c d =
      (¬ Collinear (L := L) a b c ∧ ¬ Collinear (L := L) a b d ∧
       ¬ Collinear (L := L) a c d ∧ ¬ Collinear (L := L) b c d) := rfl

@[simp] lemma generalPosition_iff {a b c d : P} :
    GeneralPosition (L := L) a b c d ↔
      ¬ Collinear (L := L) a b c ∧ ¬ Collinear (L := L) a b d ∧
      ¬ Collinear (L := L) a c d ∧ ¬ Collinear (L := L) b c d := Iff.rfl

lemma collinear_perm132 {a b c : P} (h : Collinear (L := L) a b c) :
    Collinear (L := L) a c b := let ⟨l, ha, hb, hc⟩ := h; ⟨l, ha, hc, hb⟩

lemma collinear_perm213 {a b c : P} (h : Collinear (L := L) a b c) :
    Collinear (L := L) b a c := let ⟨l, ha, hb, hc⟩ := h; ⟨l, hb, ha, hc⟩

lemma collinear_perm321 {a b c : P} (h : Collinear (L := L) a b c) :
    Collinear (L := L) c b a := let ⟨l, ha, hb, hc⟩ := h; ⟨l, hc, hb, ha⟩

lemma GeneralPosition.swap_first_pair {a c b d : P}
    (h : GeneralPosition (L := L) a c b d) : GeneralPosition (L := L) b c a d :=
  ⟨fun h1 ↦ h.1 (collinear_perm321 h1), fun h1 ↦ h.2.2.2 (collinear_perm213 h1),
   fun h1 ↦ h.2.2.1 (collinear_perm213 h1), fun h1 ↦ h.2.1 (collinear_perm213 h1)⟩

lemma GeneralPosition.rotate_dihedral {a c b d : P}
    (h : GeneralPosition (L := L) a c b d) : GeneralPosition (L := L) c a d b :=
  ⟨fun h1 ↦ h.2.1 (collinear_perm213 h1), fun h1 ↦ h.1 (collinear_perm213 h1),
   fun h1 ↦ h.2.2.2 (collinear_perm132 h1), fun h1 ↦ h.2.2.1 (collinear_perm132 h1)⟩

lemma GeneralPosition.swap_second_pair {a c b d : P}
    (h : GeneralPosition (L := L) a c b d) : GeneralPosition (L := L) a d b c :=
  ⟨fun h1 ↦ h.2.2.1 (collinear_perm132 h1), fun h1 ↦ h.2.1 (collinear_perm132 h1),
   fun h1 ↦ h.1 (collinear_perm132 h1), fun h1 ↦ h.2.2.2 (collinear_perm321 h1)⟩

/-- Three lines are *concurrent* if they share a common point. -/
def Concurrent (l₁ l₂ l₃ : L) : Prop := ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃

lemma concurrent_def (l₁ l₂ l₃ : L) :
    Concurrent (P := P) l₁ l₂ l₃ = ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ := rfl

@[simp] lemma concurrent_iff {l₁ l₂ l₃ : L} :
    Concurrent (P := P) l₁ l₂ l₃ ↔ ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ := Iff.rfl

/-- Four lines are in *general position* if no three of them are concurrent. -/
def LinesGeneralPosition (l₁ l₂ l₃ l₄ : L) : Prop :=
  ¬ Concurrent (P := P) l₁ l₂ l₃ ∧ ¬ Concurrent (P := P) l₁ l₂ l₄ ∧
  ¬ Concurrent (P := P) l₁ l₃ l₄ ∧ ¬ Concurrent (P := P) l₂ l₃ l₄

lemma linesGeneralPosition_def (l₁ l₂ l₃ l₄ : L) :
    LinesGeneralPosition (P := P) l₁ l₂ l₃ l₄ =
      (¬ Concurrent (P := P) l₁ l₂ l₃ ∧ ¬ Concurrent (P := P) l₁ l₂ l₄ ∧
       ¬ Concurrent (P := P) l₁ l₃ l₄ ∧ ¬ Concurrent (P := P) l₂ l₃ l₄) := rfl

@[simp] lemma linesGeneralPosition_iff {l₁ l₂ l₃ l₄ : L} :
    LinesGeneralPosition (P := P) l₁ l₂ l₃ l₄ ↔
      ¬ Concurrent (P := P) l₁ l₂ l₃ ∧ ¬ Concurrent (P := P) l₁ l₂ l₄ ∧
      ¬ Concurrent (P := P) l₁ l₃ l₄ ∧ ¬ Concurrent (P := P) l₂ l₃ l₄ := Iff.rfl

end GeneralPositionDefs

/-- A *quadrangle* in a plane `π`: four points `vA, vC, vB, vD` in `π` in general position,
ordered dihedrally as `vA - vC - vB - vD - vA` with opposite vertex pairs `(vA, vB)` and
`(vC, vD)`. -/
@[ext]
structure Quadrangle {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    (π : Plane P L) where
  /-- First vertex in the dihedral cycle. -/
  vA : P
  /-- Second vertex in the dihedral cycle (adjacent to `vA` and `vB`). -/
  vC : P
  /-- Third vertex in the dihedral cycle (opposite to `vA`). -/
  vB : P
  /-- Fourth vertex in the dihedral cycle (opposite to `vC`). -/
  vD : P
  /-- `vA` lies in `π`. -/
  vA_mem : vA ∈ π
  /-- `vC` lies in `π`. -/
  vC_mem : vC ∈ π
  /-- `vB` lies in `π`. -/
  vB_mem : vB ∈ π
  /-- `vD` lies in `π`. -/
  vD_mem : vD ∈ π
  /-- No three vertices are collinear. -/
  generalPosition : GeneralPosition (L := L) vA vC vB vD

/-- A *quadrilateral* in a plane `π`: four lines `sA, sC, sB, sD` in `π` in general position
(no three concurrent), ordered dihedrally with opposite side pairs `(sA, sB)` and `(sC, sD)`. -/
@[ext]
structure Quadrilateral {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    (π : Plane P L) where
  /-- First side in the dihedral cycle. -/
  sA : L
  /-- Second side in the dihedral cycle. -/
  sC : L
  /-- Third side in the dihedral cycle (opposite to `sA`). -/
  sB : L
  /-- Fourth side in the dihedral cycle (opposite to `sC`). -/
  sD : L
  /-- `sA` lies in `π`. -/
  sA_in_plane : LineInPlane sA π
  /-- `sC` lies in `π`. -/
  sC_in_plane : LineInPlane sC π
  /-- `sB` lies in `π`. -/
  sB_in_plane : LineInPlane sB π
  /-- `sD` lies in `π`. -/
  sD_in_plane : LineInPlane sD π
  /-- No three sides are concurrent. -/
  generalPosition : LinesGeneralPosition (P := P) sA sC sB sD

/-- The *diagonal triangle* of a quadrangle (or four points in general position) in a plane `π`,
recording the three centers of the three quadrangles formed by the four points. -/
@[ext]
structure DiagonalTriangle {P L : Type*} [Membership P L] [Configuration.HasLines P L]
    (π : Plane P L) where
  /-- First diagonal center `(p₁ ∨ p₃) ∧ (p₂ ∨ p₄)`. -/
  v₁ : P
  /-- Second diagonal center `(p₁ ∨ p₂) ∧ (p₃ ∨ p₄)`. -/
  v₂ : P
  /-- Third diagonal center `(p₁ ∨ p₄) ∧ (p₂ ∨ p₃)`. -/
  v₃ : P
  /-- `v₁` lies in `π`. -/
  v₁_mem : v₁ ∈ π
  /-- `v₂` lies in `π`. -/
  v₂_mem : v₂ ∈ π
  /-- `v₃` lies in `π`. -/
  v₃_mem : v₃ ∈ π

section QuadrangleAPI

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

lemma Quadrangle.vA_ne_vC {π : Plane P L} (Q : Quadrangle π) : Q.vA ≠ Q.vC :=
  (ne_of_not_collinear Q.generalPosition.1).1
lemma Quadrangle.vC_ne_vB {π : Plane P L} (Q : Quadrangle π) : Q.vC ≠ Q.vB :=
  (ne_of_not_collinear Q.generalPosition.1).2.2
lemma Quadrangle.vB_ne_vD {π : Plane P L} (Q : Quadrangle π) : Q.vB ≠ Q.vD :=
  (ne_of_not_collinear Q.generalPosition.2.2.1).2.2
lemma Quadrangle.vD_ne_vA {π : Plane P L} (Q : Quadrangle π) : Q.vD ≠ Q.vA :=
  (ne_of_not_collinear Q.generalPosition.2.2.1).2.1.symm
lemma Quadrangle.vA_ne_vB {π : Plane P L} (Q : Quadrangle π) : Q.vA ≠ Q.vB :=
  (ne_of_not_collinear Q.generalPosition.1).2.1
lemma Quadrangle.vC_ne_vD {π : Plane P L} (Q : Quadrangle π) : Q.vC ≠ Q.vD :=
  (ne_of_not_collinear Q.generalPosition.2.1).2.2

/-- Side `vA ∨ vC` of a quadrangle. -/
noncomputable def Quadrangle.sideAC {π : Plane P L} (Q : Quadrangle π) : L := join Q.vA_ne_vC
/-- Side `vC ∨ vB` of a quadrangle. -/
noncomputable def Quadrangle.sideCB {π : Plane P L} (Q : Quadrangle π) : L := join Q.vC_ne_vB
/-- Side `vB ∨ vD` of a quadrangle. -/
noncomputable def Quadrangle.sideBD {π : Plane P L} (Q : Quadrangle π) : L := join Q.vB_ne_vD
/-- Side `vD ∨ vA` of a quadrangle. -/
noncomputable def Quadrangle.sideDA {π : Plane P L} (Q : Quadrangle π) : L := join Q.vD_ne_vA
/-- First diagonal line `vA ∨ vB` joining opposite vertices `vA` and `vB`. -/
noncomputable def Quadrangle.diagAB {π : Plane P L} (Q : Quadrangle π) : L := join Q.vA_ne_vB
/-- Definitional unfolding of `Quadrangle.diagAB`. -/
lemma Quadrangle.diagAB_def {π : Plane P L} (Q : Quadrangle π) :
    Q.diagAB = join Q.vA_ne_vB := rfl
/-- Second diagonal line `vC ∨ vD` joining opposite vertices `vC` and `vD`. -/
noncomputable def Quadrangle.diagCD {π : Plane P L} (Q : Quadrangle π) : L := join Q.vC_ne_vD
/-- Definitional unfolding of `Quadrangle.diagCD`. -/
lemma Quadrangle.diagCD_def {π : Plane P L} (Q : Quadrangle π) :
    Q.diagCD = join Q.vC_ne_vD := rfl

@[simp] lemma Quadrangle.vA_mem_diagAB {π : Plane P L} (Q : Quadrangle π) : Q.vA ∈ Q.diagAB :=
  mem_join_left Q.vA_ne_vB
@[simp] lemma Quadrangle.vB_mem_diagAB {π : Plane P L} (Q : Quadrangle π) : Q.vB ∈ Q.diagAB :=
  mem_join_right Q.vA_ne_vB
@[simp] lemma Quadrangle.vC_mem_diagCD {π : Plane P L} (Q : Quadrangle π) : Q.vC ∈ Q.diagCD :=
  mem_join_left Q.vC_ne_vD
@[simp] lemma Quadrangle.vD_mem_diagCD {π : Plane P L} (Q : Quadrangle π) : Q.vD ∈ Q.diagCD :=
  mem_join_right Q.vC_ne_vD

lemma Quadrangle.sideAC_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.sideAC π :=
  Plane.join_mem Q.vA_mem Q.vC_mem Q.vA_ne_vC
lemma Quadrangle.sideCB_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.sideCB π :=
  Plane.join_mem Q.vC_mem Q.vB_mem Q.vC_ne_vB
lemma Quadrangle.sideBD_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.sideBD π :=
  Plane.join_mem Q.vB_mem Q.vD_mem Q.vB_ne_vD
lemma Quadrangle.sideDA_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.sideDA π :=
  Plane.join_mem Q.vD_mem Q.vA_mem Q.vD_ne_vA
lemma Quadrangle.diagAB_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.diagAB π :=
  Plane.join_mem Q.vA_mem Q.vB_mem Q.vA_ne_vB
lemma Quadrangle.diagCD_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.diagCD π :=
  Plane.join_mem Q.vC_mem Q.vD_mem Q.vC_ne_vD

lemma Quadrangle.sideAC_ne_sideBD {π : Plane P L} (Q : Quadrangle π) : Q.sideAC ≠ Q.sideBD :=
  fun h ↦ Q.generalPosition.1
    ⟨Q.sideAC, mem_join_left Q.vA_ne_vC, mem_join_right Q.vA_ne_vC, h ▸ mem_join_left Q.vB_ne_vD⟩
lemma Quadrangle.sideCB_ne_sideDA {π : Plane P L} (Q : Quadrangle π) : Q.sideCB ≠ Q.sideDA :=
  fun h ↦ Q.generalPosition.1
    ⟨Q.sideCB, h ▸ mem_join_right Q.vD_ne_vA, mem_join_left Q.vC_ne_vB, mem_join_right Q.vC_ne_vB⟩
lemma Quadrangle.diagAB_ne_diagCD {π : Plane P L} (Q : Quadrangle π) : Q.diagAB ≠ Q.diagCD :=
  fun h ↦ Q.generalPosition.1
    ⟨Q.diagAB, mem_join_left Q.vA_ne_vB, h ▸ mem_join_left Q.vC_ne_vD, mem_join_right Q.vA_ne_vB⟩

/-- Center `diagAB ∧ diagCD` of a quadrangle. -/
noncomputable def Quadrangle.center {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.diagAB_ne_diagCD (Plane.lines_meet Q.diagAB_in_plane Q.diagCD_in_plane)

@[simp] lemma Quadrangle.center_mem_diagAB {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∈ Q.diagAB := meetPoint_mem_left _ _
@[simp] lemma Quadrangle.center_mem_diagCD {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∈ Q.diagCD := meetPoint_mem_right _ _
lemma Quadrangle.center_mem_plane {π : Plane P L} (Q : Quadrangle π) : Q.center ∈ π :=
  Q.diagAB_in_plane Q.center Q.center_mem_diagAB

/-- First diagonal point `sideAC ∧ sideBD` of a quadrangle. -/
noncomputable def Quadrangle.diagPoint₁ {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.sideAC_ne_sideBD (Plane.lines_meet Q.sideAC_in_plane Q.sideBD_in_plane)

@[simp] lemma Quadrangle.diagPoint₁_mem_sideAC {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₁ ∈ Q.sideAC := meetPoint_mem_left _ _
@[simp] lemma Quadrangle.diagPoint₁_mem_sideBD {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₁ ∈ Q.sideBD := meetPoint_mem_right _ _
lemma Quadrangle.diagPoint₁_mem_plane {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₁ ∈ π :=
  Q.sideAC_in_plane Q.diagPoint₁ Q.diagPoint₁_mem_sideAC

/-- Second diagonal point `sideCB ∧ sideDA` of a quadrangle. -/
noncomputable def Quadrangle.diagPoint₂ {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.sideCB_ne_sideDA (Plane.lines_meet Q.sideCB_in_plane Q.sideDA_in_plane)

@[simp] lemma Quadrangle.diagPoint₂_mem_sideCB {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₂ ∈ Q.sideCB := meetPoint_mem_left _ _
@[simp] lemma Quadrangle.diagPoint₂_mem_sideDA {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₂ ∈ Q.sideDA := meetPoint_mem_right _ _
lemma Quadrangle.diagPoint₂_mem_plane {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₂ ∈ π :=
  Q.sideCB_in_plane Q.diagPoint₂ Q.diagPoint₂_mem_sideCB

lemma Quadrangle.diagPoint₁_ne_vA {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₁ ≠ Q.vA :=
  fun h ↦ Q.generalPosition.2.2.1
    ⟨Q.sideBD, h ▸ Q.diagPoint₁_mem_sideBD, mem_join_left Q.vB_ne_vD, mem_join_right Q.vB_ne_vD⟩
lemma Quadrangle.diagPoint₁_ne_vC {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₁ ≠ Q.vC :=
  fun h ↦ Q.generalPosition.2.2.2
    ⟨Q.sideBD, h ▸ Q.diagPoint₁_mem_sideBD, mem_join_left Q.vB_ne_vD, mem_join_right Q.vB_ne_vD⟩
lemma Quadrangle.diagPoint₂_ne_vA {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₂ ≠ Q.vA :=
  fun h ↦ Q.generalPosition.1
    ⟨Q.sideCB, h ▸ Q.diagPoint₂_mem_sideCB, mem_join_left Q.vC_ne_vB, mem_join_right Q.vC_ne_vB⟩
lemma Quadrangle.diagPoint₂_ne_vC {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₂ ≠ Q.vC :=
  fun h ↦ Q.generalPosition.2.1
    ⟨Q.sideDA, mem_join_right Q.vD_ne_vA, h ▸ Q.diagPoint₂_mem_sideDA, mem_join_left Q.vD_ne_vA⟩
lemma Quadrangle.diagPoint₂_ne_vB {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₂ ≠ Q.vB :=
  fun h ↦ Q.generalPosition.2.2.1
    ⟨Q.sideDA, mem_join_right Q.vD_ne_vA, h ▸ Q.diagPoint₂_mem_sideDA, mem_join_left Q.vD_ne_vA⟩
lemma Quadrangle.diagPoint₂_ne_vD {π : Plane P L} (Q : Quadrangle π) : Q.diagPoint₂ ≠ Q.vD :=
  fun h ↦ Q.generalPosition.2.2.2
    ⟨Q.sideCB, mem_join_left Q.vC_ne_vB, mem_join_right Q.vC_ne_vB, h ▸ Q.diagPoint₂_mem_sideCB⟩

lemma Quadrangle.diagPoint₁_not_mem_diagAB {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₁ ∉ Q.diagAB := fun h ↦
  Q.generalPosition.1 ⟨Q.diagAB, mem_join_left Q.vA_ne_vB,
    (((join_eq_of_mem Q.diagPoint₁_ne_vA Q.diagPoint₁_mem_sideAC
      (mem_join_left Q.vA_ne_vC)).symm.trans
      (join_eq_of_mem Q.diagPoint₁_ne_vA h (mem_join_left Q.vA_ne_vB))) ▸
      mem_join_right Q.vA_ne_vC), mem_join_right Q.vA_ne_vB⟩

lemma Quadrangle.diagPoint₁_not_mem_diagCD {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₁ ∉ Q.diagCD := fun h ↦
  Q.generalPosition.2.1 ⟨Q.diagCD,
    (((join_eq_of_mem Q.diagPoint₁_ne_vC Q.diagPoint₁_mem_sideAC
      (mem_join_right Q.vA_ne_vC)).symm.trans
      (join_eq_of_mem Q.diagPoint₁_ne_vC h (mem_join_left Q.vC_ne_vD))) ▸
      mem_join_left Q.vA_ne_vC), mem_join_left Q.vC_ne_vD, mem_join_right Q.vC_ne_vD⟩

lemma Quadrangle.diagPoint₂_not_mem_diagAB {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₂ ∉ Q.diagAB := fun h ↦
  Q.generalPosition.2.2.1 ⟨Q.diagAB, mem_join_left Q.vA_ne_vB, mem_join_right Q.vA_ne_vB,
    (((join_eq_of_mem Q.diagPoint₂_ne_vA Q.diagPoint₂_mem_sideDA
      (mem_join_right Q.vD_ne_vA)).symm.trans
      (join_eq_of_mem Q.diagPoint₂_ne_vA h (mem_join_left Q.vA_ne_vB))) ▸
      mem_join_left Q.vD_ne_vA)⟩

lemma Quadrangle.diagPoint₂_not_mem_diagCD {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₂ ∉ Q.diagCD := by
  intro h
  have hside : Q.sideCB = Q.diagCD :=
    (join_eq_of_mem Q.diagPoint₂_ne_vC Q.diagPoint₂_mem_sideCB
      (mem_join_left Q.vC_ne_vB)).symm.trans
      (join_eq_of_mem Q.diagPoint₂_ne_vC h (mem_join_left Q.vC_ne_vD))
  exact Q.generalPosition.2.2.2 ⟨Q.diagCD, mem_join_left Q.vC_ne_vD,
    hside ▸ mem_join_right Q.vC_ne_vB, mem_join_right Q.vC_ne_vD⟩

lemma Quadrangle.diagPoint₁_ne_diagPoint₂ {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₁ ≠ Q.diagPoint₂ := by
  intro h
  have hside : Q.sideAC = Q.sideDA :=
    (join_eq_of_mem Q.diagPoint₁_ne_vA Q.diagPoint₁_mem_sideAC
      (mem_join_left Q.vA_ne_vC)).symm.trans
      (join_eq_of_mem Q.diagPoint₁_ne_vA (h ▸ Q.diagPoint₂_mem_sideDA)
        (mem_join_right Q.vD_ne_vA))
  exact Q.generalPosition.2.1 ⟨Q.sideDA, mem_join_right Q.vD_ne_vA,
    hside ▸ mem_join_right Q.vA_ne_vC, mem_join_left Q.vD_ne_vA⟩

/-- Horizon line `diagPoint₁ ∨ diagPoint₂` of a quadrangle. -/
noncomputable def Quadrangle.horizon {π : Plane P L} (Q : Quadrangle π) : L :=
  join Q.diagPoint₁_ne_diagPoint₂

lemma Quadrangle.horizon_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.horizon π :=
  Plane.join_mem Q.diagPoint₁_mem_plane Q.diagPoint₂_mem_plane Q.diagPoint₁_ne_diagPoint₂
@[simp] lemma Quadrangle.diagPoint₁_mem_horizon {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₁ ∈ Q.horizon := mem_join_left _
@[simp] lemma Quadrangle.diagPoint₂_mem_horizon {π : Plane P L} (Q : Quadrangle π) :
    Q.diagPoint₂ ∈ Q.horizon := mem_join_right _
lemma Quadrangle.diagAB_ne_horizon {π : Plane P L} (Q : Quadrangle π) : Q.diagAB ≠ Q.horizon :=
  fun h ↦ Q.diagPoint₁_not_mem_diagAB (h ▸ Q.diagPoint₁_mem_horizon)
lemma Quadrangle.diagCD_ne_horizon {π : Plane P L} (Q : Quadrangle π) : Q.diagCD ≠ Q.horizon :=
  fun h ↦ Q.diagPoint₁_not_mem_diagCD (h ▸ Q.diagPoint₁_mem_horizon)

/-- Intersection of the first diagonal `diagAB` with the horizon. -/
noncomputable def Quadrangle.diagMeetAB {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.diagAB_ne_horizon (Plane.lines_meet Q.diagAB_in_plane Q.horizon_in_plane)

@[simp] lemma Quadrangle.diagMeetAB_mem_diagAB {π : Plane P L} (Q : Quadrangle π) :
    Q.diagMeetAB ∈ Q.diagAB := meetPoint_mem_left _ _
@[simp] lemma Quadrangle.diagMeetAB_mem_horizon {π : Plane P L} (Q : Quadrangle π) :
    Q.diagMeetAB ∈ Q.horizon := meetPoint_mem_right _ _

/-- Intersection of the second diagonal `diagCD` with the horizon. -/
noncomputable def Quadrangle.diagMeetCD {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.diagCD_ne_horizon (Plane.lines_meet Q.diagCD_in_plane Q.horizon_in_plane)

@[simp] lemma Quadrangle.diagMeetCD_mem_diagCD {π : Plane P L} (Q : Quadrangle π) :
    Q.diagMeetCD ∈ Q.diagCD := meetPoint_mem_left _ _
@[simp] lemma Quadrangle.diagMeetCD_mem_horizon {π : Plane P L} (Q : Quadrangle π) :
    Q.diagMeetCD ∈ Q.horizon := meetPoint_mem_right _ _

lemma Quadrangle.vA_not_mem_horizon {π : Plane P L} (Q : Quadrangle π) : Q.vA ∉ Q.horizon := by
  intro h
  have heq : Q.sideAC = Q.horizon :=
    (join_eq_of_mem Q.diagPoint₁_ne_vA Q.diagPoint₁_mem_sideAC
      (mem_join_left Q.vA_ne_vC)).symm.trans
      (join_eq_of_mem Q.diagPoint₁_ne_vA Q.diagPoint₁_mem_horizon h)
  have hvC : Q.vC ∈ Q.horizon := heq ▸ mem_join_right Q.vA_ne_vC
  have heq2 : Q.sideCB = Q.horizon :=
    (join_eq_of_mem Q.diagPoint₂_ne_vC Q.diagPoint₂_mem_sideCB
      (mem_join_left Q.vC_ne_vB)).symm.trans
      (join_eq_of_mem Q.diagPoint₂_ne_vC Q.diagPoint₂_mem_horizon hvC)
  have hdiag_hor : Q.diagAB = Q.horizon :=
    join_eq_of_mem Q.vA_ne_vB h (heq2 ▸ mem_join_right Q.vC_ne_vB)
  exact Q.diagPoint₂_not_mem_diagAB (hdiag_hor ▸ Q.diagPoint₂_mem_horizon)

lemma Quadrangle.vC_not_mem_horizon {π : Plane P L} (Q : Quadrangle π) : Q.vC ∉ Q.horizon :=
  fun h ↦ Q.vA_not_mem_horizon ((((join_eq_of_mem Q.diagPoint₁_ne_vC Q.diagPoint₁_mem_sideAC
    (mem_join_right Q.vA_ne_vC)).symm.trans
      (join_eq_of_mem Q.diagPoint₁_ne_vC Q.diagPoint₁_mem_horizon h)).symm) ▸ mem_join_left _)
lemma Quadrangle.vB_not_mem_horizon {π : Plane P L} (Q : Quadrangle π) : Q.vB ∉ Q.horizon :=
  fun h ↦ Q.vC_not_mem_horizon ((((join_eq_of_mem Q.diagPoint₂_ne_vB Q.diagPoint₂_mem_sideCB
    (mem_join_right Q.vC_ne_vB)).symm.trans
      (join_eq_of_mem Q.diagPoint₂_ne_vB Q.diagPoint₂_mem_horizon h)).symm) ▸ mem_join_left _)
lemma Quadrangle.vD_not_mem_horizon {π : Plane P L} (Q : Quadrangle π) : Q.vD ∉ Q.horizon :=
  fun h ↦ Q.vA_not_mem_horizon ((((join_eq_of_mem Q.diagPoint₂_ne_vD Q.diagPoint₂_mem_sideDA
    (mem_join_left Q.vD_ne_vA)).symm.trans
      (join_eq_of_mem Q.diagPoint₂_ne_vD Q.diagPoint₂_mem_horizon h)).symm) ▸ mem_join_right _)

/-- Swap the first opposite pair `(vA, vB)` of a quadrangle. -/
def Quadrangle.swapFirstPair {π : Plane P L} (Q : Quadrangle π) : Quadrangle π :=
  ⟨Q.vB, Q.vC, Q.vA, Q.vD, Q.vB_mem, Q.vC_mem, Q.vA_mem, Q.vD_mem,
    Q.generalPosition.swap_first_pair⟩

lemma Quadrangle.diagPoint₁_swapFirstPair {π : Plane P L} (Q : Quadrangle π) :
    Q.swapFirstPair.diagPoint₁ = Q.diagPoint₂ := by
  symm; apply (eq_meetPoint_iff _ _).mpr
  have h1 : Q.swapFirstPair.sideAC = Q.sideCB := join_comm _
  have h2 : Q.swapFirstPair.sideBD = Q.sideDA := join_comm _
  exact ⟨h1 ▸ Q.diagPoint₂_mem_sideCB, h2 ▸ Q.diagPoint₂_mem_sideDA⟩

lemma Quadrangle.diagPoint₂_swapFirstPair {π : Plane P L} (Q : Quadrangle π) :
    Q.swapFirstPair.diagPoint₂ = Q.diagPoint₁ := by
  symm; apply (eq_meetPoint_iff _ _).mpr
  have h1 : Q.swapFirstPair.sideCB = Q.sideAC := join_comm _
  have h2 : Q.swapFirstPair.sideDA = Q.sideBD := join_comm _
  exact ⟨h1 ▸ Q.diagPoint₁_mem_sideAC, h2 ▸ Q.diagPoint₁_mem_sideBD⟩

lemma Quadrangle.diagAB_swapFirstPair {π : Plane P L} (Q : Quadrangle π) :
    Q.swapFirstPair.diagAB = Q.diagAB := join_comm _
lemma Quadrangle.diagCD_swapFirstPair {π : Plane P L} (Q : Quadrangle π) :
    Q.swapFirstPair.diagCD = Q.diagCD := rfl

/-- Dihedral quarter-turn `(vA, vC, vB, vD) ↦ (vC, vA, vD, vB)` preserving diagonal points and
swapping the two diagonal lines. -/
def Quadrangle.rotateDihedral {π : Plane P L} (Q : Quadrangle π) : Quadrangle π :=
  ⟨Q.vC, Q.vA, Q.vD, Q.vB, Q.vC_mem, Q.vA_mem, Q.vD_mem, Q.vB_mem,
    Q.generalPosition.rotate_dihedral⟩

lemma Quadrangle.diagPoint₁_rotateDihedral {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.diagPoint₁ = Q.diagPoint₁ := by
  symm; apply (eq_meetPoint_iff _ _).mpr
  have h1 : Q.rotateDihedral.sideAC = Q.sideAC := join_comm _
  have h2 : Q.rotateDihedral.sideBD = Q.sideBD := join_comm _
  exact ⟨h1 ▸ Q.diagPoint₁_mem_sideAC, h2 ▸ Q.diagPoint₁_mem_sideBD⟩

lemma Quadrangle.diagPoint₂_rotateDihedral {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.diagPoint₂ = Q.diagPoint₂ := by
  symm; apply (eq_meetPoint_iff _ _).mpr
  have h1 : Q.rotateDihedral.sideCB = Q.sideDA := join_comm _
  have h2 : Q.rotateDihedral.sideDA = Q.sideCB := join_comm _
  exact ⟨h1 ▸ Q.diagPoint₂_mem_sideDA, h2 ▸ Q.diagPoint₂_mem_sideCB⟩

lemma Quadrangle.diagAB_rotateDihedral {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.diagAB = Q.diagCD := rfl
lemma Quadrangle.diagCD_rotateDihedral {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.diagCD = Q.diagAB := rfl

/-- Construct a quadrangle in `π` from four points `vA, vC, vB, vD ∈ π` whose opposite sides
pass through two distinct points `X ≠ Y` on a line in `π` with `vA ∉ X ∨ Y`. -/
lemma Quadrangle.exists_ofSidesThroughDiagonalPoints {π : Plane P L} {X Y vA vC vB vD : P}
    (hXY : X ≠ Y) (hvA_not : vA ∉ join (L := L) hXY) (hvB_not : vB ∉ join (L := L) hXY)
    (hvAπ : vA ∈ π) (hvCπ : vC ∈ π) (hvBπ : vB ∈ π) (hvDπ : vD ∈ π)
    (hvAC : vA ≠ vC) (hX_AC : X ∈ join (L := L) hvAC)
    (hvBD : vB ≠ vD) (hX_BD : X ∈ join (L := L) hvBD)
    (hvCB : vC ≠ vB) (hY_CB : Y ∈ join (L := L) hvCB)
    (hvDA : vD ≠ vA) (hY_DA : Y ∈ join (L := L) hvDA) :
    ∃ Q : Quadrangle π, Q.diagPoint₁ = X ∧ Q.diagPoint₂ = Y ∧
      Q.vA = vA ∧ Q.vC = vC ∧ Q.vB = vB ∧ Q.vD = vD := by
  let l := join (L := L) hXY
  have hvC_not : vC ∉ l := fun hvC ↦ by
    have hXvC : X ≠ vC := fun h ↦ by
      have hvCY : vC ≠ Y := by rwa [← h]
      have hvC_l : vC ∈ l := by rw [← h]; exact mem_join_left hXY
      have hl_CB : l = join (L := L) hvCB :=
        (join_eq_of_mem hvCY hvC_l (mem_join_right hXY)).symm.trans
          (join_eq_of_mem hvCY (mem_join_left hvCB) hY_CB)
      have hvB_l : vB ∈ l := by rw [hl_CB]; exact mem_join_right hvCB
      exact hvB_not hvB_l
    have hl_eq : l = join (L := L) hvAC :=
      (join_eq_of_mem hXvC (mem_join_left hXY) hvC).symm.trans
        (join_eq_of_mem hXvC hX_AC (mem_join_right hvAC))
    have h1 : vA ∈ join (L := L) hvAC := mem_join_left hvAC
    rw [← hl_eq] at h1
    exact hvA_not h1
  have hvD_not : vD ∉ l := fun hvD ↦ by
    have hYvD : Y ≠ vD := fun h ↦ by
      have hXD : X ≠ vD := by rwa [← h]
      have hvD_l : vD ∈ l := by rw [← h]; exact mem_join_right hXY
      have hl_BD : l = join (L := L) hvBD :=
        (join_eq_of_mem hXD (mem_join_left hXY) hvD_l).symm.trans
          (join_eq_of_mem hXD hX_BD (mem_join_right hvBD))
      have hvB_l : vB ∈ l := by rw [hl_BD]; exact mem_join_left hvBD
      exact hvB_not hvB_l
    have hl_eq : l = join (L := L) hvDA :=
      (join_eq_of_mem hYvD (mem_join_right hXY) hvD).symm.trans
        (join_eq_of_mem hYvD hY_DA (mem_join_left hvDA))
    have h1 : vA ∈ join (L := L) hvDA := mem_join_right hvDA
    rw [← hl_eq] at h1
    exact hvA_not h1
  have hgp : GeneralPosition (L := L) vA vC vB vD := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨m, h1, h2, h3⟩
      have hm1 : join (L := L) hvAC = m := join_eq_of_mem hvAC h1 h2
      have hm2 : join (L := L) hvCB = m := join_eq_of_mem hvCB h2 h3
      have hl : l = m := join_eq_of_mem hXY (hm1 ▸ hX_AC) (hm2 ▸ hY_CB)
      rw [← hl] at h1
      exact hvA_not h1
    · rintro ⟨m, h1, h2, h3⟩
      have hm1 : join (L := L) hvAC = m := join_eq_of_mem hvAC h1 h2
      have hm2 : join (L := L) hvDA = m := join_eq_of_mem hvDA h3 h1
      have hl : l = m := join_eq_of_mem hXY (hm1 ▸ hX_AC) (hm2 ▸ hY_DA)
      rw [← hl] at h1
      exact hvA_not h1
    · rintro ⟨m, h1, h2, h3⟩
      have hm1 : join (L := L) hvBD = m := join_eq_of_mem hvBD h2 h3
      have hm2 : join (L := L) hvDA = m := join_eq_of_mem hvDA h3 h1
      have hl : l = m := join_eq_of_mem hXY (hm1 ▸ hX_BD) (hm2 ▸ hY_DA)
      rw [← hl] at h1
      exact hvA_not h1
    · rintro ⟨m, h1, h2, h3⟩
      have hm1 : join (L := L) hvBD = m := join_eq_of_mem hvBD h2 h3
      have hm2 : join (L := L) hvCB = m := join_eq_of_mem hvCB h1 h2
      have hl : l = m := join_eq_of_mem hXY (hm1 ▸ hX_BD) (hm2 ▸ hY_CB)
      rw [← hl] at h1
      exact hvC_not h1
  let Q : Quadrangle π := ⟨vA, vC, vB, vD, hvAπ, hvCπ, hvBπ, hvDπ, hgp⟩
  refine ⟨Q, ((eq_meetPoint_iff _ _).mpr ⟨hX_AC, hX_BD⟩).symm,
    ((eq_meetPoint_iff _ _).mpr ⟨hY_CB, hY_DA⟩).symm, rfl, rfl, rfl, rfl⟩

lemma Quadrilateral.sA_ne_sC {π : Plane P L} (W : Quadrilateral π) : W.sA ≠ W.sC := fun h ↦ by
  obtain ⟨p, hp⟩ := Plane.lines_meet W.sC_in_plane W.sB_in_plane
  exact W.generalPosition.1 ⟨p, h ▸ hp.1, hp.1, hp.2⟩

lemma Quadrilateral.sC_ne_sB {π : Plane P L} (W : Quadrilateral π) : W.sC ≠ W.sB := fun h ↦ by
  obtain ⟨p, hp⟩ := Plane.lines_meet W.sA_in_plane W.sC_in_plane
  exact W.generalPosition.1 ⟨p, hp.1, hp.2, h ▸ hp.2⟩

lemma Quadrilateral.sB_ne_sD {π : Plane P L} (W : Quadrilateral π) : W.sB ≠ W.sD := fun h ↦ by
  obtain ⟨p, hp⟩ := Plane.lines_meet W.sC_in_plane W.sB_in_plane
  exact W.generalPosition.2.2.2 ⟨p, hp.1, hp.2, h ▸ hp.2⟩

lemma Quadrilateral.sD_ne_sA {π : Plane P L} (W : Quadrilateral π) : W.sD ≠ W.sA := fun h ↦ by
  obtain ⟨p, hp⟩ := Plane.lines_meet W.sA_in_plane W.sC_in_plane
  exact W.generalPosition.2.1 ⟨p, hp.1, hp.2, h ▸ hp.1⟩

/-- Vertex `sA ∧ sC` of a quadrilateral. -/
noncomputable def Quadrilateral.vertexAC {π : Plane P L} (W : Quadrilateral π) : P :=
  meetPoint W.sA_ne_sC (Plane.lines_meet W.sA_in_plane W.sC_in_plane)

/-- Vertex `sC ∧ sB` of a quadrilateral. -/
noncomputable def Quadrilateral.vertexCB {π : Plane P L} (W : Quadrilateral π) : P :=
  meetPoint W.sC_ne_sB (Plane.lines_meet W.sC_in_plane W.sB_in_plane)

/-- Vertex `sB ∧ sD` of a quadrilateral. -/
noncomputable def Quadrilateral.vertexBD {π : Plane P L} (W : Quadrilateral π) : P :=
  meetPoint W.sB_ne_sD (Plane.lines_meet W.sB_in_plane W.sD_in_plane)

/-- Vertex `sD ∧ sA` of a quadrilateral. -/
noncomputable def Quadrilateral.vertexDA {π : Plane P L} (W : Quadrilateral π) : P :=
  meetPoint W.sD_ne_sA (Plane.lines_meet W.sD_in_plane W.sA_in_plane)

end QuadrangleAPI

section QuadrilateralAndTriangle

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

lemma meet_eq_of_mem_common {l₁ l₂ l₃ : L} (h₁₂ : l₁ ≠ l₂) (h₂₃ : l₂ ≠ l₃)
    (hm₁₂ : LinesMeet (P := P) l₁ l₂) (hm₂₃ : LinesMeet (P := P) l₂ l₃)
    (hnc : ¬ Concurrent (P := P) l₁ l₂ l₃) {m : L}
    (h1 : meetPoint h₁₂ hm₁₂ ∈ m) (h2 : meetPoint h₂₃ hm₂₃ ∈ m) : m = l₂ := by
  have hne : meetPoint h₁₂ hm₁₂ ≠ meetPoint h₂₃ hm₂₃ := fun h ↦
    hnc ⟨meetPoint h₁₂ hm₁₂, meetPoint_mem_left _ _, meetPoint_mem_right _ _,
      h ▸ meetPoint_mem_right _ _⟩
  exact (join_eq_of_mem hne h1 h2).symm.trans
    (join_eq_of_mem hne (meetPoint_mem_right _ _) (meetPoint_mem_left _ _))

/-- Underlying quadrangle formed by the four vertices of a quadrilateral. -/
noncomputable def Quadrilateral.toQuadrangle {π : Plane P L} (W : Quadrilateral π) :
    Quadrangle π := by
  refine ⟨W.vertexAC, W.vertexCB, W.vertexBD, W.vertexDA,
    W.sA_in_plane _ (meetPoint_mem_left _ _), W.sC_in_plane _ (meetPoint_mem_left _ _),
    W.sB_in_plane _ (meetPoint_mem_left _ _), W.sD_in_plane _ (meetPoint_mem_left _ _),
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, h1, h2, h3⟩
    have hm : m = W.sC := meet_eq_of_mem_common W.sA_ne_sC W.sC_ne_sB
      (Plane.lines_meet W.sA_in_plane W.sC_in_plane)
      (Plane.lines_meet W.sC_in_plane W.sB_in_plane) W.generalPosition.1 h1 h2
    rw [hm] at h3
    exact W.generalPosition.2.2.2 ⟨W.vertexBD, h3, meetPoint_mem_left _ _, meetPoint_mem_right _ _⟩
  · rintro ⟨m, h1, h2, h3⟩
    have hnc : ¬ Concurrent (P := P) W.sD W.sA W.sC :=
      fun ⟨p, hD, hA, hC⟩ ↦ W.generalPosition.2.1 ⟨p, hA, hC, hD⟩
    have hm : m = W.sA := meet_eq_of_mem_common W.sD_ne_sA W.sA_ne_sC
      (Plane.lines_meet W.sD_in_plane W.sA_in_plane)
      (Plane.lines_meet W.sA_in_plane W.sC_in_plane) hnc h3 h1
    rw [hm] at h2
    exact W.generalPosition.1 ⟨W.vertexCB, h2, meetPoint_mem_left _ _, meetPoint_mem_right _ _⟩
  · rintro ⟨m, h1, h2, h3⟩
    have hnc : ¬ Concurrent (P := P) W.sB W.sD W.sA :=
      fun ⟨p, hB, hD, hA⟩ ↦ W.generalPosition.2.2.1 ⟨p, hA, hB, hD⟩
    have hm : m = W.sD := meet_eq_of_mem_common W.sB_ne_sD W.sD_ne_sA
      (Plane.lines_meet W.sB_in_plane W.sD_in_plane)
      (Plane.lines_meet W.sD_in_plane W.sA_in_plane) hnc h2 h3
    rw [hm] at h1
    exact W.generalPosition.2.1 ⟨W.vertexAC, meetPoint_mem_left _ _, meetPoint_mem_right _ _, h1⟩
  · rintro ⟨m, h1, h2, h3⟩
    have hm : m = W.sB := meet_eq_of_mem_common W.sC_ne_sB W.sB_ne_sD
      (Plane.lines_meet W.sC_in_plane W.sB_in_plane)
      (Plane.lines_meet W.sB_in_plane W.sD_in_plane) W.generalPosition.2.2.2 h1 h2
    rw [hm] at h3
    exact W.generalPosition.2.2.1 ⟨W.vertexDA, meetPoint_mem_right _ _, h3, meetPoint_mem_left _ _⟩

/-- The diagonal triangle of a quadrangle, whose vertices are its two diagonal points and center. -/
noncomputable def Quadrangle.diagonalTriangle {π : Plane P L} (Q : Quadrangle π) :
    DiagonalTriangle π :=
  ⟨Q.diagPoint₁, Q.diagPoint₂, Q.center,
    Q.diagPoint₁_mem_plane, Q.diagPoint₂_mem_plane, Q.center_mem_plane⟩

/-- The diagonal triangle of four points in general position in `π`, formed by the centers of
the three quadrangles `(p₁, p₂, p₃, p₄)`, `(p₁, p₃, p₂, p₄)`, and `(p₁, p₂, p₄, p₃)`. -/
noncomputable def diagonalTriangleOfFourPoints {π : Plane P L} {p₁ p₂ p₃ p₄ : P}
    (hp₁ : p₁ ∈ π) (hp₂ : p₂ ∈ π) (hp₃ : p₃ ∈ π) (hp₄ : p₄ ∈ π)
    (hgp : GeneralPosition (L := L) p₁ p₂ p₃ p₄) : DiagonalTriangle π :=
  let Q₁ : Quadrangle π := ⟨p₁, p₂, p₃, p₄, hp₁, hp₂, hp₃, hp₄, hgp⟩
  let Q₂ : Quadrangle π := ⟨p₁, p₃, p₂, p₄, hp₁, hp₃, hp₂, hp₄,
    ⟨fun h ↦ hgp.1 (collinear_perm132 h), hgp.2.2.1,
     hgp.2.1, fun h ↦ hgp.2.2.2 (collinear_perm213 h)⟩⟩
  let Q₃ : Quadrangle π := ⟨p₁, p₂, p₄, p₃, hp₁, hp₂, hp₄, hp₃,
    ⟨hgp.2.1, hgp.1, fun h ↦ hgp.2.2.1 (collinear_perm132 h),
     fun h ↦ hgp.2.2.2 (collinear_perm132 h)⟩⟩
  ⟨Q₁.center, Q₂.center, Q₃.center, Q₁.center_mem_plane, Q₂.center_mem_plane, Q₃.center_mem_plane⟩

end QuadrilateralAndTriangle

section HarmonicSets

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

/-- Four collinear points `A, C, B, D` form a *harmonic set* (`IsHarmonicSet A C B D`) if
`A ≠ B`, `A, C, B, D` lie on a common line `l`, and either `(C = A ∧ D = A)` or `(C = B ∧ D = B)`
or (`C ≠ A ∧ C ≠ B ∧ D ≠ A ∧ D ≠ B` and there exists a quadrangle in some plane containing `l`
whose diagonal points are `A, B` and whose diagonal lines meet `l` at `C` and `D`). -/
def IsHarmonicSet (A C B D : P) : Prop :=
  A ≠ B ∧
  ∃ l : L, A ∈ l ∧ C ∈ l ∧ B ∈ l ∧ D ∈ l ∧
    ((C = A ∧ D = A) ∨ (C = B ∧ D = B) ∨
      (C ≠ A ∧ C ≠ B ∧ D ≠ A ∧ D ≠ B ∧
        ∃ (π : Plane P L) (Q : Quadrangle π),
          LineInPlane l π ∧ Q.diagPoint₁ = A ∧ Q.diagPoint₂ = B ∧
          C ∈ Q.diagAB ∧ D ∈ Q.diagCD))

/-- Definitional unfolding of `IsHarmonicSet`. -/
lemma isHarmonicSet_def (A C B D : P) :
    IsHarmonicSet (L := L) A C B D =
      (A ≠ B ∧
       ∃ l : L, A ∈ l ∧ C ∈ l ∧ B ∈ l ∧ D ∈ l ∧
         ((C = A ∧ D = A) ∨ (C = B ∧ D = B) ∨
           (C ≠ A ∧ C ≠ B ∧ D ≠ A ∧ D ≠ B ∧
             ∃ (π : Plane P L) (Q : Quadrangle π),
               LineInPlane l π ∧ Q.diagPoint₁ = A ∧ Q.diagPoint₂ = B ∧
               C ∈ Q.diagAB ∧ D ∈ Q.diagCD))) := rfl

/-- Explicit characterization of `IsHarmonicSet`. -/
@[simp] lemma isHarmonicSet_iff {A C B D : P} :
    IsHarmonicSet (L := L) A C B D ↔
      A ≠ B ∧
      ∃ l : L, A ∈ l ∧ C ∈ l ∧ B ∈ l ∧ D ∈ l ∧
        ((C = A ∧ D = A) ∨ (C = B ∧ D = B) ∨
          (C ≠ A ∧ C ≠ B ∧ D ≠ A ∧ D ≠ B ∧
            ∃ (π : Plane P L) (Q : Quadrangle π),
              LineInPlane l π ∧ Q.diagPoint₁ = A ∧ Q.diagPoint₂ = B ∧
              C ∈ Q.diagAB ∧ D ∈ Q.diagCD)) := Iff.rfl

lemma IsHarmonicSet.ne {A C B D : P} (h : IsHarmonicSet (L := L) A C B D) : A ≠ B := h.1

lemma IsHarmonicSet.mem_join {A C B D : P} (h : IsHarmonicSet (L := L) A C B D) :
    C ∈ join (L := L) h.ne ∧ D ∈ join (L := L) h.ne := by
  obtain ⟨hAB, l, ha, hc, hb, hd, _⟩ := h
  have hl : join (L := L) hAB = l := join_eq_of_mem hAB ha hb
  exact ⟨hl ▸ hc, hl ▸ hd⟩

/-- Singular harmonic set `IsHarmonicSet A A B A`. -/
lemma isHarmonicSet_left {A B : P} (hAB : A ≠ B) : IsHarmonicSet (L := L) A A B A :=
  ⟨hAB, join hAB, mem_join_left hAB, mem_join_left hAB, mem_join_right hAB, mem_join_left hAB,
    Or.inl ⟨rfl, rfl⟩⟩

/-- Singular harmonic set `IsHarmonicSet A B B B`. -/
lemma isHarmonicSet_right {A B : P} (hAB : A ≠ B) : IsHarmonicSet (L := L) A B B B :=
  ⟨hAB, join hAB, mem_join_left hAB, mem_join_right hAB, mem_join_right hAB, mem_join_right hAB,
    Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Any quadrangle induces a harmonic set on its horizon. -/
lemma Quadrangle.isHarmonicSet_diagHorizon {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicSet (L := L) Q.diagPoint₁ Q.diagMeetAB Q.diagPoint₂ Q.diagMeetCD :=
  ⟨Q.diagPoint₁_ne_diagPoint₂, Q.horizon, Q.diagPoint₁_mem_horizon,
    Q.diagMeetAB_mem_horizon, Q.diagPoint₂_mem_horizon, Q.diagMeetCD_mem_horizon,
    Or.inr (Or.inr ⟨fun h ↦ Q.diagPoint₁_not_mem_diagAB (h ▸ Q.diagMeetAB_mem_diagAB),
      fun h ↦ Q.diagPoint₂_not_mem_diagAB (h ▸ Q.diagMeetAB_mem_diagAB),
      fun h ↦ Q.diagPoint₁_not_mem_diagCD (h ▸ Q.diagMeetCD_mem_diagCD),
      fun h ↦ Q.diagPoint₂_not_mem_diagCD (h ▸ Q.diagMeetCD_mem_diagCD),
      π, Q, Q.horizon_in_plane, rfl, rfl, Q.diagMeetAB_mem_diagAB, Q.diagMeetCD_mem_diagCD⟩)⟩

/-- Swapping the first pair `(A, B)` preserves `IsHarmonicSet A C B D`. -/
theorem isHarmonicSet_swap_first_pair {A C B D : P} :
    IsHarmonicSet (L := L) A C B D ↔ IsHarmonicSet (L := L) B C A D := by
  suffices h : ∀ {X Y Z W : P}, IsHarmonicSet (L := L) X Y Z W → IsHarmonicSet (L := L) Z Y X W from
    ⟨h, h⟩
  rintro X Y Z W ⟨hXZ, l, hX, hY, hZ, hW, hcase⟩
  refine ⟨Ne.symm hXZ, l, hZ, hY, hX, hW, ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hYX, hYZ, hWX, hWZ, π, Q, hlπ, hdp₁, hdp₂, hAB, hCD⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨hYZ, hYX, hWZ, hWX, π, Q.swapFirstPair, hlπ,
      Q.diagPoint₁_swapFirstPair.trans hdp₂, Q.diagPoint₂_swapFirstPair.trans hdp₁,
      Q.diagAB_swapFirstPair ▸ hAB, Q.diagCD_swapFirstPair ▸ hCD⟩)

/-- Swapping the second pair `(C, D)` preserves `IsHarmonicSet A C B D`. -/
theorem isHarmonicSet_swap_second_pair {A C B D : P} :
    IsHarmonicSet (L := L) A C B D ↔ IsHarmonicSet (L := L) A D B C := by
  suffices h : ∀ {X Y Z W : P}, IsHarmonicSet (L := L) X Y Z W → IsHarmonicSet (L := L) X W Z Y from
    ⟨h, h⟩
  rintro X Y Z W ⟨hXZ, l, hX, hY, hZ, hW, hcase⟩
  refine ⟨hXZ, l, hX, hW, hZ, hY, ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hYX, hYZ, hWX, hWZ, π, Q, hlπ, hdp₁, hdp₂, hAB, hCD⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨hWX, hWZ, hYX, hYZ, π, Q.rotateDihedral, hlπ,
      Q.diagPoint₁_rotateDihedral.trans hdp₁, Q.diagPoint₂_rotateDihedral.trans hdp₂,
      Q.diagAB_rotateDihedral ▸ hCD, Q.diagCD_rotateDihedral ▸ hAB⟩)

lemma line_eq_of_two_mem {x y : P} (hxy : x ≠ y) {l₁ l₂ : L}
    (hx₁ : x ∈ l₁) (hy₁ : y ∈ l₁) (hx₂ : x ∈ l₂) (hy₂ : y ∈ l₂) : l₁ = l₂ :=
  (join_eq_of_mem hxy hx₁ hy₁).symm.trans (join_eq_of_mem hxy hx₂ hy₂)

lemma mem_join_of_mem {x y z : P} (hxy : x ≠ y) {l : L}
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) : z ∈ join (L := L) hxy := by
  rw [join_eq_of_mem hxy hx hy]; exact hz

lemma meetPoint_eq_of_mem {l₁ l₂ : L} (hne : l₁ ≠ l₂) (hm : LinesMeet (P := P) l₁ l₂)
    {p : P} (hp₁ : p ∈ l₁) (hp₂ : p ∈ l₂) : meetPoint hne hm = p :=
  ((eq_meetPoint_iff hne hm).mpr ⟨hp₁, hp₂⟩).symm

/-- Given collinear `A, C, B` with `A ≠ B`, `C ≠ A`, `C ≠ B` and a plane `π` containing `A ∨ B`,
constructs a quadrangle in `π` with diagonal points `A, B` and first diagonal through `C`,
yielding a harmonic fourth point `D ∈ A ∨ B`. -/
lemma exists_quadrangle_of_collinear {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB)
    (hCA : C ≠ A) (hCB : C ≠ B) {π : Plane P L} (hπ : LineInPlane (join (L := L) hAB) π) :
    ∃ (D : P) (Q : Quadrangle π),
      D ∈ join (L := L) hAB ∧ D ≠ A ∧ D ≠ B ∧
      Q.diagPoint₁ = A ∧ Q.diagPoint₂ = B ∧ C ∈ Q.diagAB ∧ D ∈ Q.diagCD := by
  obtain ⟨vA, hvAπ, hvA_not⟩ := Plane.exists_point_not_mem_line π (join (L := L) hAB)
  have hvAC : vA ≠ C := fun h ↦ hvA_not (by rw [h]; exact hC)
  have hm_ne_l : join (L := L) hvAC ≠ join (L := L) hAB :=
    fun h ↦ hvA_not (by rw [← h]; exact mem_join_left hvAC)
  obtain ⟨vB, hvBm, hvBvA, hvBC⟩ := exists_third_point_on_line (P := P) (join (L := L) hvAC) vA C
  have hvBπ : vB ∈ π := Plane.join_mem hvAπ (hπ C hC) hvAC vB hvBm
  have hvB_not : vB ∉ join (L := L) hAB :=
    fun hvBl ↦ hm_ne_l (line_eq_of_two_mem hvBC hvBm (mem_join_right hvAC) hvBl hC)
  have hAπ : A ∈ π := hπ A (mem_join_left hAB)
  have hBπ : B ∈ π := hπ B (mem_join_right hAB)
  have hvAA : vA ≠ A := fun h ↦ hvA_not (by rw [h]; exact mem_join_left hAB)
  have hvAB : vA ≠ B := fun h ↦ hvA_not (by rw [h]; exact mem_join_right hAB)
  have hvBA : vB ≠ A := fun h ↦ hvB_not (by rw [h]; exact mem_join_left hAB)
  have hvBB : vB ≠ B := fun h ↦ hvB_not (by rw [h]; exact mem_join_right hAB)
  have hlAA_ne_lBB : join (L := L) hvAA ≠ join (L := L) hvBB := fun h ↦ hvA_not
    (mem_join_of_mem hAB (mem_join_right hvAA) (by rw [h]; exact mem_join_right hvBB)
      (mem_join_left hvAA))
  have hlAB_ne_lBA : join (L := L) hvAB ≠ join (L := L) hvBA := fun h ↦ hvA_not
    (mem_join_of_mem hAB (by rw [h]; exact mem_join_right hvBA) (mem_join_right hvAB)
      (mem_join_left hvAB))
  let hmC := Plane.lines_meet (Plane.join_mem hvAπ hAπ hvAA) (Plane.join_mem hvBπ hBπ hvBB)
  let hmD := Plane.lines_meet (Plane.join_mem hvAπ hBπ hvAB) (Plane.join_mem hvBπ hAπ hvBA)
  let vC := meetPoint hlAA_ne_lBB hmC
  let vD := meetPoint hlAB_ne_lBA hmD
  have hline_v : join (L := L) hvBvA = join (L := L) hvAC :=
    join_eq_of_mem hvBvA hvBm (mem_join_left hvAC)
  have hCB_AB_line : join (L := L) hCB = join (L := L) hAB :=
    join_eq_of_mem hCB hC (mem_join_right hAB)
  have hCA_AB_line : join (L := L) hCA = join (L := L) hAB :=
    join_eq_of_mem hCA hC (mem_join_left hAB)
  have hvAvC : vA ≠ vC := fun h ↦ by
    have hvA_bb : vA ∈ join (L := L) hvBB := h ▸ meetPoint_mem_right _ _
    have hBvA_BB : join (L := L) hvBvA = join (L := L) hvBB :=
      join_eq_of_mem hvBvA (mem_join_left hvBB) hvA_bb
    have hC_BB : C ∈ join (L := L) hvBB := hBvA_BB ▸ hline_v ▸ mem_join_right hvAC
    have hCB_BB : join (L := L) hCB = join (L := L) hvBB :=
      join_eq_of_mem hCB hC_BB (mem_join_right hvBB)
    have hvA_CB : vA ∈ join (L := L) hCB := by
      rw [hCB_BB, ← hBvA_BB, hline_v]; exact mem_join_left hvAC
    rw [hCB_AB_line] at hvA_CB
    exact hvA_not hvA_CB
  have hvBvD : vB ≠ vD := fun h ↦ by
    have hvB_ab : vB ∈ join (L := L) hvAB := h ▸ meetPoint_mem_left _ _
    have hBvA_AB : join (L := L) hvBvA = join (L := L) hvAB :=
      join_eq_of_mem hvBvA hvB_ab (mem_join_left hvAB)
    have hC_AB : C ∈ join (L := L) hvAB := hBvA_AB ▸ hline_v ▸ mem_join_right hvAC
    have hCB_AB : join (L := L) hCB = join (L := L) hvAB :=
      join_eq_of_mem hCB hC_AB (mem_join_right hvAB)
    have hvA_CB : vA ∈ join (L := L) hCB := by
      rw [hCB_AB, ← hBvA_AB, hline_v]; exact mem_join_left hvAC
    rw [hCB_AB_line] at hvA_CB
    exact hvA_not hvA_CB
  have hvCvB : vC ≠ vB := fun h ↦ by
    have hvB_aa : vB ∈ join (L := L) hvAA := h ▸ meetPoint_mem_left _ _
    have hBvA_AA : join (L := L) hvBvA = join (L := L) hvAA :=
      join_eq_of_mem hvBvA hvB_aa (mem_join_left hvAA)
    have hC_AA : C ∈ join (L := L) hvAA := hBvA_AA ▸ hline_v ▸ mem_join_right hvAC
    have hCA_AA : join (L := L) hCA = join (L := L) hvAA :=
      join_eq_of_mem hCA hC_AA (mem_join_right hvAA)
    have hvB_CA : vB ∈ join (L := L) hCA := by
      rw [hCA_AA, ← hBvA_AA, hline_v]; exact hvBm
    rw [hCA_AB_line] at hvB_CA
    exact hvB_not hvB_CA
  have hvDvA : vD ≠ vA := fun h ↦ by
    have hvA_ba : vA ∈ join (L := L) hvBA := h ▸ meetPoint_mem_right _ _
    have hBvA_BA : join (L := L) hvBvA = join (L := L) hvBA :=
      join_eq_of_mem hvBvA (mem_join_left hvBA) hvA_ba
    have hC_BA : C ∈ join (L := L) hvBA := hBvA_BA ▸ hline_v ▸ mem_join_right hvAC
    have hCA_BA : join (L := L) hCA = join (L := L) hvBA :=
      join_eq_of_mem hCA hC_BA (mem_join_right hvBA)
    have hvB_CA : vB ∈ join (L := L) hCA := by
      rw [hCA_BA, ← hBvA_BA, hline_v]; exact hvBm
    rw [hCA_AB_line] at hvB_CA
    exact hvB_not hvB_CA
  obtain ⟨Q, hdp₁, hdp₂, hqA, _, hqB, _⟩ := Quadrangle.exists_ofSidesThroughDiagonalPoints
    hAB hvA_not hvB_not hvAπ (Plane.join_mem hvAπ hAπ hvAA vC (meetPoint_mem_left _ _))
    hvBπ (Plane.join_mem hvAπ hBπ hvAB vD (meetPoint_mem_left _ _))
    hvAvC (mem_join_of_mem hvAvC (mem_join_left hvAA) (meetPoint_mem_left _ _)
      (mem_join_right hvAA))
    hvBvD (mem_join_of_mem hvBvD (mem_join_left hvBA) (meetPoint_mem_right _ _)
      (mem_join_right hvBA))
    hvCvB (mem_join_of_mem hvCvB (meetPoint_mem_right _ _) (mem_join_left hvBB)
      (mem_join_right hvBB))
    hvDvA (mem_join_of_mem hvDvA (meetPoint_mem_left _ _) (mem_join_left hvAB)
      (mem_join_right hvAB))
  have hhor : Q.horizon = join (L := L) hAB := join_eq_of_mem Q.diagPoint₁_ne_diagPoint₂
    (hdp₁.symm ▸ mem_join_left hAB) (hdp₂.symm ▸ mem_join_right hAB)
  have hqA_mem : Q.vA ∈ join (L := L) hvAC := by rw [hqA]; exact mem_join_left hvAC
  have hqB_mem : Q.vB ∈ join (L := L) hvAC := by rw [hqB]; exact hvBm
  have hdiag : Q.diagAB = join (L := L) hvAC :=
    join_eq_of_mem Q.vA_ne_vB hqA_mem hqB_mem
  refine ⟨Q.diagMeetCD, Q, hhor ▸ Q.diagMeetCD_mem_horizon,
    fun h ↦ Q.diagPoint₁_not_mem_diagCD (hdp₁ ▸ h ▸ Q.diagMeetCD_mem_diagCD),
    fun h ↦ Q.diagPoint₂_not_mem_diagCD (hdp₂ ▸ h ▸ Q.diagMeetCD_mem_diagCD),
    hdp₁, hdp₂, hdiag ▸ mem_join_right hvAC, Q.diagMeetCD_mem_diagCD⟩

end HarmonicSets

end Papers.arxiv_2410_16667
