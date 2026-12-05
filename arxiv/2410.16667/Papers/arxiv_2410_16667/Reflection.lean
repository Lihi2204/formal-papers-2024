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

public import Papers.arxiv_2410_16667.HarmonicPencils
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Line and Planar Harmonic Reflections

Formalizes harmonic reflections on lines and projective planes and their collineation and
dual-pencil properties from Section 2 of Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`, lines 140–150):

- `lineHarmonicReflection`, `lineHarmonicReflectionEquiv`, `lineHarmonicReflectionPerm`:
  harmonic reflection $\rho_{A,B}$ on a line with respect to two distinct points `A, B`.
- `planeHarmonicReflection`, `planeHarmonicReflectionEquiv`, `planeHarmonicReflectionPerm`,
  `planeHarmonicReflectionLine`, `planeHarmonicReflection_isHarmonicPencil`: planar harmonic
  reflection $\rho_{C,m}$ with respect to center `C` and mirror line `m` (`C ∉ m`), proving it
  is an involutive collineation acting as a harmonic reflection on the dual pencil.

## Main declarations

- `Papers.«arxiv-2410.16667».lineHarmonicReflection`, `lineHarmonicReflectionEquiv`,
  `lineHarmonicReflectionPerm`
- `Papers.«arxiv-2410.16667».planeHarmonicReflection`, `planeHarmonicReflectionPerm`,
  `planeHarmonicReflectionLine`, `planeHarmonicReflection_isHarmonicPencil`

## Source correspondence

- Section 2, lines 140–143 (`HarmonicCurves.tex`):
  `lineHarmonicReflection`, `lineHarmonicReflectionEquiv`, `lineHarmonicReflectionPerm`.
- Section 2, lines 144–150 (`HarmonicCurves.tex`):
  `planeHarmonicReflection`, `planeHarmonicReflection_collinear`,
  `planeHarmonicReflectionLine`, `planeHarmonicReflection_isHarmonicPencil`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_16667

section IncidenceHelpers

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

private lemma collinear_of_eq_left {a b c : P} (h : a = b) : Collinear (L := L) a b c := by
  subst h
  by_cases hac : a = c
  · subst hac
    obtain ⟨l₀, _⟩ := ProjectiveSpace.exists_skew_lines (P := P) (L := L)
    obtain ⟨x, hx⟩ := exists_point_on_line (P := P) l₀
    by_cases hax : a = x
    · exact ⟨l₀, hax ▸ hx, hax ▸ hx, hax ▸ hx⟩
    · exact ⟨join hax, mem_join_left hax, mem_join_left hax, mem_join_left hax⟩
  · exact ⟨join hac, mem_join_left hac, mem_join_left hac, mem_join_right hac⟩

private lemma collinear_of_eq_mid {a b c : P} (h : a = c) : Collinear (L := L) a b c :=
  collinear_perm132 (collinear_of_eq_left h)

private lemma collinear_of_eq_right {a b c : P} (h : b = c) : Collinear (L := L) a b c := by
  subst h; exact collinear_perm321 (collinear_of_eq_left rfl)

lemma not_mem_join_BC_of_not_collinear {A B C : P} (hnc : ¬ Collinear (L := L) A B C) :
    A ∉ join (L := L) (ne_of_not_collinear hnc).2.2 :=
  (not_collinear_iff_not_mem_join (ne_of_not_collinear hnc).2.2).mp fun h ↦
    hnc (collinear_perm213 (collinear_perm132 h))

lemma not_mem_join_AC_of_not_collinear {A B C : P} (hnc : ¬ Collinear (L := L) A B C) :
    B ∉ join (L := L) (ne_of_not_collinear hnc).2.1 :=
  (not_collinear_iff_not_mem_join (ne_of_not_collinear hnc).2.1).mp fun h ↦
    hnc (collinear_perm132 h)

lemma not_mem_join_AB_of_not_collinear {A B C : P} (hnc : ¬ Collinear (L := L) A B C) :
    C ∉ join (L := L) (ne_of_not_collinear hnc).1 :=
  (not_collinear_iff_not_mem_join (ne_of_not_collinear hnc).1).mp hnc

end IncidenceHelpers

section LineHarmonicReflection

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- **Line harmonic reflection** $\rho_{A,B}$ (`HarmonicCurves.tex`, Section 2, lines 140–143):
maps each point `X ∈ A ∨ B` to its harmonic fourth `harmonicFourth hAB hX` with respect to `A`
and `B`, and fixes points outside `A ∨ B`. -/
noncomputable def lineHarmonicReflection {A B : P} (hAB : A ≠ B) (X : P) : P := by
  classical
  exact if hX : X ∈ join (L := L) hAB then harmonicFourth hAB hX else X

lemma lineHarmonicReflection_def {A B : P} (hAB : A ≠ B) (X : P) :
    lineHarmonicReflection (L := L) hAB X =
      @dite _ (X ∈ join (L := L) hAB) (Classical.propDecidable _)
        (fun hX ↦ harmonicFourth hAB hX) (fun _ ↦ X) := by
  unfold lineHarmonicReflection; congr

lemma lineHarmonicReflection_apply_of_mem {A B X : P} (hAB : A ≠ B) (hX : X ∈ join (L := L) hAB) :
    lineHarmonicReflection (L := L) hAB X = harmonicFourth hAB hX := by
  unfold lineHarmonicReflection; split_ifs; rfl

lemma lineHarmonicReflection_apply_of_not_mem {A B X : P} (hAB : A ≠ B)
    (hX : X ∉ join (L := L) hAB) : lineHarmonicReflection (L := L) hAB X = X := by
  unfold lineHarmonicReflection; rw [dite_eq_right hX]

lemma lineHarmonicReflection_mem {A B X : P} (hAB : A ≠ B) (hX : X ∈ join (L := L) hAB) :
    lineHarmonicReflection (L := L) hAB X ∈ join (L := L) hAB := by
  rw [lineHarmonicReflection_apply_of_mem hAB hX]; exact harmonicFourth_mem_join hAB hX

@[simp] lemma lineHarmonicReflection_left {A B : P} (hAB : A ≠ B) :
    lineHarmonicReflection (L := L) hAB A = A := by
  rw [lineHarmonicReflection_apply_of_mem hAB (mem_join_left hAB)]; exact harmonicFourth_left hAB

@[simp] lemma lineHarmonicReflection_right {A B : P} (hAB : A ≠ B) :
    lineHarmonicReflection (L := L) hAB B = B := by
  rw [lineHarmonicReflection_apply_of_mem hAB (mem_join_right hAB)]; exact harmonicFourth_right hAB

lemma isHarmonicSet_lineHarmonicReflection {A B X : P} (hAB : A ≠ B) (hX : X ∈ join (L := L) hAB) :
    IsHarmonicSet (L := L) A X B (lineHarmonicReflection (L := L) hAB X) := by
  rw [lineHarmonicReflection_apply_of_mem hAB hX]; exact isHarmonicSet_harmonicFourth hAB hX

lemma eq_lineHarmonicReflection_iff {A B X Y : P} (hAB : A ≠ B) (hX : X ∈ join (L := L) hAB) :
    Y = lineHarmonicReflection (L := L) hAB X ↔ IsHarmonicSet (L := L) A X B Y := by
  rw [lineHarmonicReflection_apply_of_mem hAB hX]; exact eq_harmonicFourth_iff hAB hX

theorem lineHarmonicReflection_involutive {A B : P} (hAB : A ≠ B) (X : P) :
    lineHarmonicReflection (L := L) hAB (lineHarmonicReflection (L := L) hAB X) = X := by
  by_cases hX : X ∈ join (L := L) hAB
  · have hX' := lineHarmonicReflection_mem hAB hX
    rw [lineHarmonicReflection_apply_of_mem hAB hX']
    exact ((eq_harmonicFourth_iff hAB hX').mpr
      (isHarmonicSet_swap_second_pair.mp (isHarmonicSet_lineHarmonicReflection hAB hX))).symm
  · rw [lineHarmonicReflection_apply_of_not_mem hAB hX,
      lineHarmonicReflection_apply_of_not_mem hAB hX]

theorem lineHarmonicReflection_symm {A B : P} (hAB : A ≠ B) :
    lineHarmonicReflection (L := L) (Ne.symm hAB) = lineHarmonicReflection (L := L) hAB := by
  funext X
  by_cases hX : X ∈ join (L := L) hAB
  · have hX' : X ∈ join (L := L) (Ne.symm hAB) := join_comm (L := L) hAB ▸ hX
    rw [lineHarmonicReflection_apply_of_mem (Ne.symm hAB) hX',
      lineHarmonicReflection_apply_of_mem hAB hX]
    exact harmonicFourth_swap_endpoints hAB hX
  · have hX' : X ∉ join (L := L) (Ne.symm hAB) := fun h ↦ hX (join_comm (L := L) hAB ▸ h)
    rw [lineHarmonicReflection_apply_of_not_mem (Ne.symm hAB) hX',
      lineHarmonicReflection_apply_of_not_mem hAB hX]

lemma lineHarmonicReflection_ne_self [NonFano P L] {A B X : P} (hAB : A ≠ B)
    (hX : X ∈ join (L := L) hAB) (hXA : X ≠ A) (hXB : X ≠ B) :
    lineHarmonicReflection (L := L) hAB X ≠ X :=
  (isHarmonicSet_lineHarmonicReflection hAB hX).ne_of_ne_endpoints hXA hXB

/-- Line harmonic reflection as a bijection on `{X : P // X ∈ join hAB}`. -/
noncomputable def lineHarmonicReflectionEquiv {A B : P} (hAB : A ≠ B) :
    {X : P // X ∈ join (L := L) hAB} ≃ {X : P // X ∈ join (L := L) hAB} where
  toFun X := ⟨lineHarmonicReflection (L := L) hAB X.1, lineHarmonicReflection_mem hAB X.2⟩
  invFun X := ⟨lineHarmonicReflection (L := L) hAB X.1, lineHarmonicReflection_mem hAB X.2⟩
  left_inv X := Subtype.ext (lineHarmonicReflection_involutive hAB X.1)
  right_inv X := Subtype.ext (lineHarmonicReflection_involutive hAB X.1)

/-- Line harmonic reflection as a permutation of `{X : P // X ∈ l}` for any line `l` containing
`A ≠ B`. -/
noncomputable def lineHarmonicReflectionPerm {l : L} {A B : P} (hAB : A ≠ B)
    (hA : A ∈ l) (hB : B ∈ l) : Equiv.Perm {X : P // X ∈ l} where
  toFun := fun ⟨x, hx⟩ ↦ ⟨lineHarmonicReflection (L := L) hAB x, by
    have hl : join (L := L) hAB = l := join_eq_of_mem hAB hA hB
    rw [← hl] at hx ⊢
    exact lineHarmonicReflection_mem hAB hx⟩
  invFun := fun ⟨x, hx⟩ ↦ ⟨lineHarmonicReflection (L := L) hAB x, by
    have hl : join (L := L) hAB = l := join_eq_of_mem hAB hA hB
    rw [← hl] at hx ⊢
    exact lineHarmonicReflection_mem hAB hx⟩
  left_inv X := Subtype.ext (lineHarmonicReflection_involutive hAB X.1)
  right_inv X := Subtype.ext (lineHarmonicReflection_involutive hAB X.1)

@[simp] lemma lineHarmonicReflectionPerm_apply {l : L} {A B : P} (hAB : A ≠ B)
    (hA : A ∈ l) (hB : B ∈ l) (X : {X : P // X ∈ l}) :
    (lineHarmonicReflectionPerm hAB hA hB X : P) = lineHarmonicReflection (L := L) hAB X.1 := by
  unfold lineHarmonicReflectionPerm; rfl

lemma lineHarmonicReflectionPerm_mul_self {l : L} {A B : P} (hAB : A ≠ B)
    (hA : A ∈ l) (hB : B ∈ l) :
    lineHarmonicReflectionPerm hAB hA hB * lineHarmonicReflectionPerm hAB hA hB = 1 := by
  ext X; exact lineHarmonicReflection_involutive hAB X.1

end LineHarmonicReflection

section PlaneHarmonicReflection

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma planeAxis_ne_mirror {C X : P} {m : L} (hCm : C ∉ m) (hXC : X ≠ C) :
    join (L := L) hXC ≠ m := fun h ↦ hCm (h ▸ mem_join_right hXC)

/-- **Planar harmonic reflection** $\rho_{C,m}$ (`HarmonicCurves.tex`, Section 2, lines 144–150):
given a plane `π`, center `C ∈ π`, and mirror line `m ⊂ π` with `C ∉ m`, fixes `C`, fixes `m`
pointwise, and on each line `X ∨ C` (`X ∈ π \ {C}`) acts as the harmonic reflection with respect
to `C` and `(X ∨ C) ∧ m`. -/
noncomputable def planeHarmonicReflection {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (X : P) : P := by
  classical
  exact if hXπ : X ∈ π then
    if hXC : X = C then C
    else
      let hlπ : LineInPlane (join (L := L) hXC) π := Plane.join_mem hXπ hCπ hXC
      let hne : join (L := L) hXC ≠ m := fun h ↦ hCm (h ▸ mem_join_right hXC)
      let hm := Plane.lines_meet hlπ hmπ
      let M := meetPoint hne hm
      let hCM : C ≠ M := fun h ↦ hCm (h ▸ meetPoint_mem_right hne hm)
      lineHarmonicReflection (L := L) hCM X
  else X

lemma planeHarmonicReflection_def {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (X : P) :
    planeHarmonicReflection hCπ hmπ hCm X =
      @dite _ (X ∈ π) (Classical.propDecidable _)
        (fun hXπ ↦ @dite _ (X = C) (Classical.propDecidable _) (fun _ ↦ C) fun hXC ↦
          let hlπ : LineInPlane (join (L := L) hXC) π := Plane.join_mem hXπ hCπ hXC
          let hne : join (L := L) hXC ≠ m := fun h ↦ hCm (h ▸ mem_join_right hXC)
          let hm := Plane.lines_meet hlπ hmπ
          let M := meetPoint hne hm
          let hCM : C ≠ M := fun h ↦ hCm (h ▸ meetPoint_mem_right hne hm)
          lineHarmonicReflection (L := L) hCM X)
        (fun _ ↦ X) := by
  unfold planeHarmonicReflection; congr

lemma planeHarmonicReflection_apply_of_not_mem {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) {X : P} (hXπ : X ∉ π) :
    planeHarmonicReflection hCπ hmπ hCm X = X := by
  unfold planeHarmonicReflection; rw [dite_eq_right hXπ]

@[simp] lemma planeHarmonicReflection_self {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) :
    planeHarmonicReflection hCπ hmπ hCm C = C := by
  unfold planeHarmonicReflection; rw [dite_eq_left hCπ, dite_eq_left rfl]

/-- Fundamental harmonicity property of `planeHarmonicReflection`: for `X ∈ π` with `X ≠ C` and
`M = (X ∨ C) ∧ m`, `C, X, M, planeHarmonicReflection hCπ hmπ hCm X` forms a harmonic set. -/
theorem planeHarmonicReflection_isHarmonicSet {π : Plane P L} {C X M : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hXπ : X ∈ π) (hXC : X ≠ C) (hM_join : M ∈ join (L := L) hXC) (hMm : M ∈ m) :
    IsHarmonicSet (L := L) C X M (planeHarmonicReflection hCπ hmπ hCm X) := by
  have hlπ : LineInPlane (join (L := L) hXC) π := Plane.join_mem hXπ hCπ hXC
  let hne := planeAxis_ne_mirror hCm hXC; let hm := Plane.lines_meet hlπ hmπ
  let M₀ := meetPoint hne hm
  have hM_eq : M = M₀ := (eq_meetPoint_iff hne hm).mpr ⟨hM_join, hMm⟩
  have hCM₀ : C ≠ M₀ := fun h ↦ hCm (h ▸ meetPoint_mem_right hne hm)
  have hX_join : X ∈ join (L := L) hCM₀ :=
    mem_join_of_mem hCM₀ (mem_join_right hXC) (meetPoint_mem_left hne hm) (mem_join_left hXC)
  have hval :
      planeHarmonicReflection hCπ hmπ hCm X = lineHarmonicReflection (L := L) hCM₀ X := by
    unfold planeHarmonicReflection; rw [dite_eq_left hXπ, dite_eq_right hXC]
  rw [hval, hM_eq]; exact isHarmonicSet_lineHarmonicReflection hCM₀ hX_join

theorem planeHarmonicReflection_eq_iff {π : Plane P L} {C X Y M : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hXπ : X ∈ π) (hXC : X ≠ C) (hM_join : M ∈ join (L := L) hXC) (hMm : M ∈ m) :
    Y = planeHarmonicReflection hCπ hmπ hCm X ↔ IsHarmonicSet (L := L) C X M Y := by
  have hharm := planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hXπ hXC hM_join hMm
  exact ⟨fun h ↦ h ▸ hharm, fun hY ↦ harmonicSet_unique hY hharm⟩

theorem planeHarmonicReflection_of_mem_mirror {π : Plane P L} {C X : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (hXm : X ∈ m) :
    planeHarmonicReflection hCπ hmπ hCm X = X := by
  have hXπ : X ∈ π := hmπ X hXm; have hXC : X ≠ C := fun h ↦ hCm (h ▸ hXm)
  exact ((planeHarmonicReflection_eq_iff hCπ hmπ hCm hXπ hXC
    (mem_join_left hXC) hXm).mpr (isHarmonicSet_right (Ne.symm hXC))).symm

theorem planeHarmonicReflection_mem_join {π : Plane P L} {C X : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (hXπ : X ∈ π) (hXC : X ≠ C) :
    planeHarmonicReflection hCπ hmπ hCm X ∈ join (L := L) hXC := by
  have hlπ : LineInPlane (join (L := L) hXC) π := Plane.join_mem hXπ hCπ hXC
  let hne := planeAxis_ne_mirror hCm hXC; let hm := Plane.lines_meet hlπ hmπ
  have hharm := planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hXπ hXC
    (meetPoint_mem_left hne hm) (meetPoint_mem_right hne hm)
  have hmem := (hharm.mem_join (L := L)).2
  exact (join_eq_of_mem hharm.ne (mem_join_right hXC) (meetPoint_mem_left hne hm)) ▸ hmem

theorem planeHarmonicReflection_mem_plane {π : Plane P L} {C X : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (hXπ : X ∈ π) :
    planeHarmonicReflection hCπ hmπ hCm X ∈ π := by
  by_cases hXC : X = C
  · subst hXC; rw [planeHarmonicReflection_self]; exact hCπ
  · exact Plane.join_mem hXπ hCπ hXC _ (planeHarmonicReflection_mem_join hCπ hmπ hCm hXπ hXC)

lemma planeHarmonicReflection_ne_center {π : Plane P L} {C X : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (hXπ : X ∈ π) (hXC : X ≠ C) :
    planeHarmonicReflection hCπ hmπ hCm X ≠ C := by
  have hlπ : LineInPlane (join (L := L) hXC) π := Plane.join_mem hXπ hCπ hXC
  let hne := planeAxis_ne_mirror hCm hXC; let hm := Plane.lines_meet hlπ hmπ
  let M := meetPoint hne hm
  have hCM : C ≠ M := fun h ↦ hCm (h ▸ meetPoint_mem_right hne hm)
  have hharm := planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hXπ hXC
    (meetPoint_mem_left hne hm) (meetPoint_mem_right hne hm)
  intro hC'; rw [hC'] at hharm
  exact hXC (harmonicSet_unique (isHarmonicSet_swap_second_pair.mp hharm) (isHarmonicSet_left hCM))

theorem planeHarmonicReflection_involutive {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (X : P) :
    planeHarmonicReflection hCπ hmπ hCm (planeHarmonicReflection hCπ hmπ hCm X) = X := by
  by_cases hXπ : X ∈ π
  · by_cases hXC : X = C
    · subst hXC; simp
    · let X' := planeHarmonicReflection hCπ hmπ hCm X
      have hX'π : X' ∈ π := planeHarmonicReflection_mem_plane hCπ hmπ hCm hXπ
      have hX'C : X' ≠ C := planeHarmonicReflection_ne_center hCπ hmπ hCm hXπ hXC
      have hX'_join : X' ∈ join (L := L) hXC :=
        planeHarmonicReflection_mem_join hCπ hmπ hCm hXπ hXC
      have hjoin_eq : join (L := L) hX'C = join (L := L) hXC :=
        join_eq_of_mem hX'C hX'_join (mem_join_right hXC)
      have hlπ : LineInPlane (join (L := L) hXC) π := Plane.join_mem hXπ hCπ hXC
      let hne := planeAxis_ne_mirror hCm hXC; let hm := Plane.lines_meet hlπ hmπ
      have hharm := planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hXπ hXC
        (meetPoint_mem_left hne hm) (meetPoint_mem_right hne hm)
      have hM_join : meetPoint hne hm ∈ join (L := L) hX'C := by
        rw [hjoin_eq]; exact meetPoint_mem_left hne hm
      exact ((planeHarmonicReflection_eq_iff hCπ hmπ hCm hX'π hX'C
        hM_join (meetPoint_mem_right hne hm)).mpr
        (isHarmonicSet_swap_second_pair.mp hharm)).symm
  · rw [planeHarmonicReflection_apply_of_not_mem hCπ hmπ hCm hXπ,
      planeHarmonicReflection_apply_of_not_mem hCπ hmπ hCm hXπ]

lemma planeHarmonicReflection_mirror_congr {π : Plane P L} {C : P} {m₁ m₂ : L}
    (hCπ : C ∈ π) (hm₁ : LineInPlane m₁ π) (hCm₁ : C ∉ m₁)
    (hm₂ : LineInPlane m₂ π) (hCm₂ : C ∉ m₂) (hm : m₁ = m₂) (X : P) :
    planeHarmonicReflection hCπ hm₁ hCm₁ X = planeHarmonicReflection hCπ hm₂ hCm₂ X := by
  subst hm; rfl

/-- Planar harmonic reflection as a bijection on `{X : P // X ∈ π}`. -/
noncomputable def planeHarmonicReflectionEquiv {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) :
    {X : P // X ∈ π} ≃ {X : P // X ∈ π} where
  toFun X :=
    ⟨planeHarmonicReflection hCπ hmπ hCm X.1, planeHarmonicReflection_mem_plane hCπ hmπ hCm X.2⟩
  invFun X :=
    ⟨planeHarmonicReflection hCπ hmπ hCm X.1, planeHarmonicReflection_mem_plane hCπ hmπ hCm X.2⟩
  left_inv X := Subtype.ext (planeHarmonicReflection_involutive hCπ hmπ hCm X.1)
  right_inv X := Subtype.ext (planeHarmonicReflection_involutive hCπ hmπ hCm X.1)

/-- Planar harmonic reflection as a permutation of `{X : P // X ∈ π}`. -/
noncomputable def planeHarmonicReflectionPerm {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) :
    Equiv.Perm {X : P // X ∈ π} := planeHarmonicReflectionEquiv hCπ hmπ hCm

@[simp] lemma planeHarmonicReflectionPerm_apply {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) (X : {X : P // X ∈ π}) :
    (planeHarmonicReflectionPerm hCπ hmπ hCm X : P) = planeHarmonicReflection hCπ hmπ hCm X.1 := by
  unfold planeHarmonicReflectionPerm planeHarmonicReflectionEquiv; rfl

lemma planeHarmonicReflectionPerm_mul_self {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) :
    planeHarmonicReflectionPerm hCπ hmπ hCm * planeHarmonicReflectionPerm hCπ hmπ hCm = 1 := by
  ext X; exact planeHarmonicReflection_involutive hCπ hmπ hCm X.1

private lemma planeHarmonicReflection_meet_invariant {π : Plane P L} {C U V O : P} {m l : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hlπ : LineInPlane l π) (hCl : C ∉ l) (hOl : O ∈ l) (hOm : O ∈ m)
    (hUl : U ∈ l) (hVl : V ∈ l) (hUV : U ≠ V) (hUO : U ≠ O) (hVO : V ≠ O) :
    O ∈ join (L := L) (fun h : planeHarmonicReflection hCπ hmπ hCm U =
        planeHarmonicReflection hCπ hmπ hCm V ↦ hUV (by
      have h1 := planeHarmonicReflection_involutive hCπ hmπ hCm U
      have h2 := planeHarmonicReflection_involutive hCπ hmπ hCm V
      rw [h] at h1; exact h1.symm.trans h2)) := by
  let ρ := planeHarmonicReflection hCπ hmπ hCm
  have hUC : U ≠ C := fun h ↦ hCl (h ▸ hUl)
  have hVC : V ≠ C := fun h ↦ hCl (h ▸ hVl)
  have hlU_π : LineInPlane (join (L := L) hUC) π := Plane.join_mem (hlπ U hUl) hCπ hUC
  have hlV_π : LineInPlane (join (L := L) hVC) π := Plane.join_mem (hlπ V hVl) hCπ hVC
  have hOlU : O ∉ join (L := L) hUC := fun hO_in ↦ hCl
    ((line_eq_of_two_mem hUO hUl hOl (mem_join_left hUC) hO_in).symm ▸ mem_join_right hUC)
  have hOlV : O ∉ join (L := L) hVC := fun hO_in ↦ hCl
    ((line_eq_of_two_mem hVO hVl hOl (mem_join_left hVC) hO_in).symm ▸ mem_join_right hVC)
  let hneU := planeAxis_ne_mirror hCm hUC; let hmU := Plane.lines_meet hlU_π hmπ
  let hneV := planeAxis_ne_mirror hCm hVC; let hmV := Plane.lines_meet hlV_π hmπ
  let MU := meetPoint hneU hmU; let MV := meetPoint hneV hmV
  have hU'_lU : ρ U ∈ join (L := L) hUC :=
    planeHarmonicReflection_mem_join hCπ hmπ hCm (hlπ U hUl) hUC
  have hV'_lV : ρ V ∈ join (L := L) hVC :=
    planeHarmonicReflection_mem_join hCπ hmπ hCm (hlπ V hVl) hVC
  have hOU' : O ≠ ρ U := fun h ↦ hOlU (h ▸ hU'_lU)
  have hlOU'_ne_lV : join (L := L) hOU' ≠ join (L := L) hVC :=
    fun h ↦ hOlV (by rw [← h]; exact mem_join_left hOU')
  let hmOU := Plane.lines_meet (Plane.join_mem (hlπ O hOl)
    (planeHarmonicReflection_mem_plane hCπ hmπ hCm (hlπ U hUl)) hOU') hlV_π
  let W := meetPoint hlOU'_ne_lV hmOU
  have hOMU : O ≠ MU := fun h ↦ hOlU (h ▸ meetPoint_mem_left hneU hmU)
  have hharm_U : IsHarmonicSet (L := L) C U MU (ρ U) :=
    planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm (hlπ U hUl) hUC
      (meetPoint_mem_left hneU hmU) (meetPoint_mem_right hneU hmU)
  have hharm_V : IsHarmonicSet (L := L) C V MV (ρ V) :=
    planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm (hlπ V hVl) hVC
      (meetPoint_mem_left hneV hmV) (meetPoint_mem_right hneV hmV)
  have hharm_W : IsHarmonicSet (L := L) C V MV W :=
    centralProj_preserves_harmonicSet hlU_π hlV_π (hlπ O hOl) hOlU hOlV
      (mem_join_right hUC) (mem_join_left hUC) (meetPoint_mem_left hneU hmU) hU'_lU
      (mem_join_right hVC) (mem_join_left hVC) (meetPoint_mem_left hneV hmV)
      (meetPoint_mem_right hlOU'_ne_lV hmOU) (mem_join_right _)
      (mem_join_of_mem hUO.symm hOl hUl hVl)
      (mem_join_of_mem hOMU hOm (meetPoint_mem_right hneU hmU) (meetPoint_mem_right hneV hmV))
      (meetPoint_mem_left hlOU'_ne_lV hmOU) hharm_U
  have hW_eq : W = ρ V := harmonicSet_unique hharm_W hharm_V
  have hW_in : W ∈ join (L := L) hOU' := meetPoint_mem_left hlOU'_ne_lV hmOU
  have hV'_in : ρ V ∈ join (L := L) hOU' := hW_eq ▸ hW_in
  have hU'V' : ρ U ≠ ρ V := fun h ↦ hUV (by
    have h1 := planeHarmonicReflection_involutive hCπ hmπ hCm U
    have h2 := planeHarmonicReflection_involutive hCπ hmπ hCm V
    dsimp only [ρ] at h
    rw [h] at h1; exact h1.symm.trans h2)
  exact mem_join_of_mem hU'V' (mem_join_right hOU') hV'_in (mem_join_left hOU')

/-- **Collineation property of planar harmonic reflection** (`HarmonicCurves.tex`, Section 2,
line 149): `planeHarmonicReflection` preserves collinearity of points in `π`. -/
theorem planeHarmonicReflection_collinear {π : Plane P L} {C X Y Z : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hXπ : X ∈ π) (hYπ : Y ∈ π) (hZπ : Z ∈ π) (hcol : Collinear (L := L) X Y Z) :
    Collinear (L := L) (planeHarmonicReflection hCπ hmπ hCm X)
      (planeHarmonicReflection hCπ hmπ hCm Y) (planeHarmonicReflection hCπ hmπ hCm Z) := by
  by_cases hXY : X = Y
  · exact collinear_of_eq_left (congrArg _ hXY)
  by_cases hXZ : X = Z
  · exact collinear_of_eq_mid (congrArg _ hXZ)
  by_cases hYZ : Y = Z
  · exact collinear_of_eq_right (congrArg _ hYZ)
  obtain ⟨l, hXl, hYl, hZl⟩ := hcol
  have hl_eq : l = join (L := L) hXY := (join_eq_of_mem hXY hXl hYl).symm
  have hlπ : LineInPlane l π := hl_eq ▸ Plane.join_mem hXπ hYπ hXY
  by_cases hCl : C ∈ l
  · have hmem : ∀ {W : P}, W ∈ π → W ∈ l → planeHarmonicReflection hCπ hmπ hCm W ∈ l := by
      intro W hWπ hWl
      by_cases hWC : W = C
      · subst hWC; rw [planeHarmonicReflection_self]; exact hCl
      · exact (join_eq_of_mem hWC hWl hCl) ▸
          planeHarmonicReflection_mem_join hCπ hmπ hCm hWπ hWC
    exact ⟨l, hmem hXπ hXl, hmem hYπ hYl, hmem hZπ hZl⟩
  · by_cases hlm : l = m
    · subst hlm
      rw [planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hXl,
        planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hYl,
        planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hZl]
      exact ⟨l, hXl, hYl, hZl⟩
    · let hm := Plane.lines_meet hlπ hmπ; let O := meetPoint hlm hm
      have hOl : O ∈ l := meetPoint_mem_left hlm hm; have hOm : O ∈ m := meetPoint_mem_right hlm hm
      have hρO : planeHarmonicReflection hCπ hmπ hCm O = O :=
        planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hOm
      have hρ_inj : ∀ {U V : P}, planeHarmonicReflection hCπ hmπ hCm U =
          planeHarmonicReflection hCπ hmπ hCm V → U = V := fun {U V} h ↦ by
        have h1 := planeHarmonicReflection_involutive hCπ hmπ hCm U
        have h2 := planeHarmonicReflection_involutive hCπ hmπ hCm V
        rw [h] at h1; exact h1.symm.trans h2
      by_cases hXO : X = O
      · subst hXO
        have hO_in := planeHarmonicReflection_meet_invariant hCπ hmπ hCm hlπ hCl hOl hOm
          hYl hZl hYZ (Ne.symm hXY) (Ne.symm hXZ)
        refine ⟨join (L := L) (fun h ↦ hYZ (hρ_inj h)), ?_, mem_join_left _, mem_join_right _⟩
        rw [hρO]; exact hO_in
      · by_cases hYO : Y = O
        · subst hYO
          have hO_in := planeHarmonicReflection_meet_invariant hCπ hmπ hCm hlπ hCl hOl hOm
            hXl hZl hXZ hXO (Ne.symm hYZ)
          refine ⟨join (L := L) (fun h ↦ hXZ (hρ_inj h)), mem_join_left _, ?_, mem_join_right _⟩
          rw [hρO]; exact hO_in
        · by_cases hZO : Z = O
          · subst hZO
            have hO_in := planeHarmonicReflection_meet_invariant hCπ hmπ hCm hlπ hCl hOl hOm
              hXl hYl hXY hXO hYO
            refine ⟨join (L := L) (fun h ↦ hXY (hρ_inj h)), mem_join_left _, mem_join_right _, ?_⟩
            rw [hρO]; exact hO_in
          · have hOX' : O ≠ planeHarmonicReflection hCπ hmπ hCm X :=
              fun h ↦ hXO (hρ_inj (h.symm.trans hρO.symm))
            have hO_X'Y' := planeHarmonicReflection_meet_invariant hCπ hmπ hCm hlπ hCl hOl hOm
              hXl hYl hXY hXO hYO
            have hO_X'Z' := planeHarmonicReflection_meet_invariant hCπ hmπ hCm hlπ hCl hOl hOm
              hXl hZl hXZ hXO hZO
            refine ⟨join (L := L) hOX', mem_join_right hOX', ?_, ?_⟩
            · rw [join_eq_of_mem hOX' hO_X'Y' (mem_join_left _)]; exact mem_join_right _
            · rw [join_eq_of_mem hOX' hO_X'Z' (mem_join_left _)]; exact mem_join_right _

theorem existsUnique_planeHarmonicReflection_line {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) {l : L} (hlπ : LineInPlane l π) :
    ∃! l' : L, LineInPlane l' π ∧
      ∀ X : P, X ∈ π → (X ∈ l ↔ planeHarmonicReflection hCπ hmπ hCm X ∈ l') := by
  obtain ⟨A, B, _, hAB, _, _, hAl, hBl, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
  have hAπ : A ∈ π := hlπ A hAl; have hBπ : B ∈ π := hlπ B hBl
  have hA'π : planeHarmonicReflection hCπ hmπ hCm A ∈ π :=
    planeHarmonicReflection_mem_plane hCπ hmπ hCm hAπ
  have hB'π : planeHarmonicReflection hCπ hmπ hCm B ∈ π :=
    planeHarmonicReflection_mem_plane hCπ hmπ hCm hBπ
  have hA'B' : planeHarmonicReflection hCπ hmπ hCm A ≠
      planeHarmonicReflection hCπ hmπ hCm B := fun h ↦ hAB (by
    have h1 := planeHarmonicReflection_involutive hCπ hmπ hCm A
    have h2 := planeHarmonicReflection_involutive hCπ hmπ hCm B
    rw [h] at h1; exact h1.symm.trans h2)
  let l' := join (L := L) hA'B'
  have hl'π : LineInPlane l' π := Plane.join_mem hA'π hB'π hA'B'
  have hiff : ∀ X : P, X ∈ π → (X ∈ l ↔ planeHarmonicReflection hCπ hmπ hCm X ∈ l') := by
    intro X hXπ
    refine ⟨fun hXl ↦ ?_, fun hX'l' ↦ ?_⟩
    · obtain ⟨_, h1, h2, h3⟩ := planeHarmonicReflection_collinear hCπ hmπ hCm hAπ hBπ hXπ
        ⟨l, hAl, hBl, hXl⟩
      exact mem_join_of_mem hA'B' h1 h2 h3
    · obtain ⟨_, h1, h2, h3⟩ := planeHarmonicReflection_collinear hCπ hmπ hCm
        hA'π hB'π (planeHarmonicReflection_mem_plane hCπ hmπ hCm hXπ)
        ⟨l', mem_join_left hA'B', mem_join_right hA'B', hX'l'⟩
      rw [planeHarmonicReflection_involutive hCπ hmπ hCm A] at h1
      rw [planeHarmonicReflection_involutive hCπ hmπ hCm B] at h2
      rw [planeHarmonicReflection_involutive hCπ hmπ hCm X] at h3
      exact (join_eq_of_mem hAB hAl hBl).symm ▸ mem_join_of_mem hAB h1 h2 h3
  refine ⟨l', ⟨hl'π, hiff⟩, fun l₁ ⟨_, hl₁⟩ ↦ ?_⟩
  exact (join_eq_of_mem hA'B' ((hl₁ A hAπ).mp hAl) ((hl₁ B hBπ).mp hBl)).symm

/-- Action of `planeHarmonicReflection` on lines in `π`. -/
noncomputable def planeHarmonicReflectionLine {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) {l : L} (hlπ : LineInPlane l π) : L :=
  (existsUnique_planeHarmonicReflection_line hCπ hmπ hCm hlπ).choose

lemma planeHarmonicReflectionLine_in_plane {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) {l : L} (hlπ : LineInPlane l π) :
    LineInPlane (planeHarmonicReflectionLine hCπ hmπ hCm hlπ) π :=
  (existsUnique_planeHarmonicReflection_line hCπ hmπ hCm hlπ).choose_spec.1.1

@[simp] lemma mem_planeHarmonicReflectionLine_iff {π : Plane P L} {C X : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    {l : L} (hlπ : LineInPlane l π) (hXπ : X ∈ π) :
    planeHarmonicReflection hCπ hmπ hCm X ∈ planeHarmonicReflectionLine hCπ hmπ hCm hlπ ↔
      X ∈ l :=
  ((existsUnique_planeHarmonicReflection_line hCπ hmπ hCm hlπ).choose_spec.1.2 X hXπ).symm

lemma eq_planeHarmonicReflectionLine_iff {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) {l l' : L} (hlπ : LineInPlane l π) :
    l' = planeHarmonicReflectionLine hCπ hmπ hCm hlπ ↔
      LineInPlane l' π ∧
        ∀ X : P, X ∈ π → (X ∈ l ↔ planeHarmonicReflection hCπ hmπ hCm X ∈ l') :=
  ⟨fun h ↦ h ▸ (existsUnique_planeHarmonicReflection_line hCπ hmπ hCm hlπ).choose_spec.1,
    fun h ↦ (existsUnique_planeHarmonicReflection_line hCπ hmπ hCm hlπ).choose_spec.2 l' h⟩

lemma planeHarmonicReflectionLine_involutive {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) {l : L} (hlπ : LineInPlane l π) :
    planeHarmonicReflectionLine hCπ hmπ hCm
      (planeHarmonicReflectionLine_in_plane hCπ hmπ hCm hlπ) = l := by
  symm; refine (eq_planeHarmonicReflectionLine_iff hCπ hmπ hCm _).mpr ⟨hlπ, fun X hXπ ↦ ?_⟩
  conv_lhs => rw [← planeHarmonicReflection_involutive hCπ hmπ hCm X]
  exact mem_planeHarmonicReflectionLine_iff hCπ hmπ hCm hlπ
    (planeHarmonicReflection_mem_plane hCπ hmπ hCm hXπ)

@[simp] lemma planeHarmonicReflectionLine_mirror {π : Plane P L} {C : P} {m : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m) :
    planeHarmonicReflectionLine hCπ hmπ hCm hmπ = m := by
  symm; refine (eq_planeHarmonicReflectionLine_iff hCπ hmπ hCm hmπ).mpr ⟨hmπ, fun X _ ↦ ?_⟩
  refine ⟨fun hXm ↦ ?_, fun hXm ↦ ?_⟩
  · rwa [planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hXm]
  · by_contra hX_not_m
    have hX' : planeHarmonicReflection hCπ hmπ hCm X ∈ m := hXm
    have hX'' := planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hX'
    rw [planeHarmonicReflection_involutive] at hX''
    exact hX_not_m (hX'' ▸ hX')

private lemma planeHarmonicReflection_pencil_of_not_mem_both [NonFano P L] {π : Plane P L}
    {C : P} {m l : L} (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hlπ : LineInPlane l π) (hlm : l ≠ m) (hCl : C ∉ l) :
    let O := meetPoint hlm (Plane.lines_meet hlπ hmπ)
    have hOC : O ≠ C := fun h ↦ hCm (h ▸ meetPoint_mem_right _ _)
    IsHarmonicPencil π l m (planeHarmonicReflectionLine hCπ hmπ hCm hlπ) (join (L := L) hOC) ∧
      IsHarmonicPencil π m l (join (L := L) hOC) (planeHarmonicReflectionLine hCπ hmπ hCm hlπ) := by
  intro O hOC
  let ρ := planeHarmonicReflection hCπ hmπ hCm
  let l' := planeHarmonicReflectionLine hCπ hmπ hCm hlπ
  have hOl : O ∈ l := meetPoint_mem_left _ _; have hOm : O ∈ m := meetPoint_mem_right _ _
  obtain ⟨A, hAl, hAO⟩ := exists_point_on_line_ne (P := P) l O
  have hAπ : A ∈ π := hlπ A hAl
  have hCA : C ≠ A := fun h ↦ hCl (h ▸ hAl)
  have hAm : A ∉ m := fun hAm ↦ hlm (line_eq_of_two_mem hAO hAl hOl hAm hOm)
  let lCA := join (L := L) hCA
  have hlCA_π : LineInPlane lCA π := Plane.join_mem hCπ hAπ hCA
  have hOlCA : O ∉ lCA := fun hO_in ↦ hCl
    ((line_eq_of_two_mem hAO hAl hOl (mem_join_right hCA) hO_in).symm ▸ mem_join_left hCA)
  let hne := planeAxis_ne_mirror hCm (Ne.symm hCA)
  let hm := Plane.lines_meet (Plane.join_mem hAπ hCπ (Ne.symm hCA)) hmπ
  let M := meetPoint hne hm
  have hMm : M ∈ m := meetPoint_mem_right hne hm; have hCM : C ≠ M := fun h ↦ hCm (h ▸ hMm)
  have hharm_CA : IsHarmonicSet (L := L) C A M (ρ A) :=
    planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hAπ (Ne.symm hCA)
      (meetPoint_mem_left hne hm) hMm
  have hMlCA : M ∈ lCA := by
    rw [show lCA = join (L := L) (Ne.symm hCA) from join_comm hCA]
    exact meetPoint_mem_left hne hm
  have hA'lCA : ρ A ∈ lCA := by
    rw [show lCA = join (L := L) (Ne.symm hCA) from join_comm hCA]
    exact planeHarmonicReflection_mem_join hCπ hmπ hCm hAπ (Ne.symm hCA)
  have hO_l' : O ∈ l' := by
    rw [← planeHarmonicReflection_of_mem_mirror hCπ hmπ hCm hOm]
    exact (mem_planeHarmonicReflectionLine_iff hCπ hmπ hCm hlπ (hlπ O hOl)).mpr hOl
  have hA'_l' : ρ A ∈ l' := (mem_planeHarmonicReflectionLine_iff hCπ hmπ hCm hlπ hAπ).mpr hAl
  refine ⟨?_, ?_⟩
  · have hharm_AM : IsHarmonicSet (L := L) A M (ρ A) C :=
      isHarmonicSet_swap_second_pair.mp
        ((isHarmonicSet_swap_pairs hCM (Ne.symm hCA) (fun h ↦ hAm (h ▸ hMm))).mp hharm_CA)
    have hA_ρA : A ≠ ρ A :=
      (hharm_CA.ne_of_ne_endpoints (Ne.symm hCA) (fun h ↦ hAm (h ▸ hMm))).symm
    have hl_eq : join (L := L) hA_ρA = lCA := join_eq_of_mem hA_ρA (mem_join_right hCA) hA'lCA
    have hproj := project_harmonicSet hharm_AM hA_ρA (hl_eq ▸ hlCA_π) (hlπ O hOl) (hl_eq ▸ hOlCA)
    have hOA_eq : join (L := L) (fun h : O = A ↦ (hl_eq ▸ hOlCA) (by
        rw [h]; exact mem_join_left _)) = l := join_eq_of_mem _ hOl hAl
    have hOM_eq : join (L := L) (fun h : O = M ↦ (hl_eq ▸ hOlCA) (by
        rw [h, hl_eq]; exact hMlCA)) = m := join_eq_of_mem _ hOm hMm
    have hOA'_eq : join (L := L) (fun h : O = ρ A ↦ (hl_eq ▸ hOlCA) (by
        rw [h]; exact mem_join_right _)) = l' := join_eq_of_mem _ hO_l' hA'_l'
    have hOC_eq : join (L := L) (fun h : O = C ↦ (hl_eq ▸ hOlCA) (by
        rw [h, hl_eq]; exact mem_join_left hCA)) = join (L := L) hOC := rfl
    rwa [hOA_eq, hOM_eq, hOA'_eq, hOC_eq] at hproj
  · have hharm_MC : IsHarmonicSet (L := L) M A C (ρ A) := isHarmonicSet_swap_first_pair.mp hharm_CA
    have hl_eq : join (L := L) hCM.symm = lCA := join_eq_of_mem hCM.symm hMlCA (mem_join_left hCA)
    have hproj :=
      project_harmonicSet hharm_MC hCM.symm (hl_eq ▸ hlCA_π) (hlπ O hOl) (hl_eq ▸ hOlCA)
    have hOM_eq : join (L := L) (fun h : O = M ↦ (hl_eq ▸ hOlCA) (by
        rw [h]; exact mem_join_left _)) = m := join_eq_of_mem _ hOm hMm
    have hOA_eq : join (L := L) (fun h : O = A ↦ (hl_eq ▸ hOlCA) (by
        rw [h, hl_eq]; exact mem_join_right hCA)) = l := join_eq_of_mem _ hOl hAl
    have hOC_eq : join (L := L) (fun h : O = C ↦ (hl_eq ▸ hOlCA) (by
        rw [h]; exact mem_join_right _)) = join (L := L) hOC := rfl
    have hOA'_eq : join (L := L) (fun h : O = ρ A ↦ (hl_eq ▸ hOlCA) (by
        rw [h, hl_eq]; exact hA'lCA)) = l' := join_eq_of_mem _ hO_l' hA'_l'
    rwa [hOM_eq, hOA_eq, hOC_eq, hOA'_eq] at hproj

/-- **Dual pencil action of planar harmonic reflection** (non-incident case, `C ∉ l`;
`HarmonicCurves.tex`, Section 2, line 149): for any line `l ⊂ π` with `l ≠ m` and `C ∉ l`,
the four concurrent lines `l, m, l · ρ_{C,m}, (l ∧ m) ∨ C` form a harmonic pencil centered at
`O = l ∧ m`. -/
theorem planeHarmonicReflection_isHarmonicPencil_of_not_mem [NonFano P L] {π : Plane P L}
    {C : P} {m l : L} (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hlπ : LineInPlane l π) (hlm : l ≠ m) (hCl : C ∉ l) :
    let O := meetPoint hlm (Plane.lines_meet hlπ hmπ)
    have hOC : O ≠ C := fun h ↦ hCm (h ▸ meetPoint_mem_right _ _)
    IsHarmonicPencil π l m (planeHarmonicReflectionLine hCπ hmπ hCm hlπ) (join (L := L) hOC) :=
  (planeHarmonicReflection_pencil_of_not_mem_both hCπ hmπ hCm hlπ hlm hCl).1

/-- **Dual pencil action of planar harmonic reflection** (`HarmonicCurves.tex`, Section 2,
line 149): for any line `l ⊂ π` with `l ≠ m`, the four concurrent lines
`m, l, (l ∧ m) ∨ C, l · ρ_{C,m}` form a harmonic pencil centered at `O = l ∧ m`
(collapsing to `(m, l, l, l)` when `C ∈ l`). -/
theorem planeHarmonicReflection_isHarmonicPencil [NonFano P L] {π : Plane P L} {C : P} {m l : L}
    (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hlπ : LineInPlane l π) (hlm : l ≠ m) :
    let O := meetPoint hlm (Plane.lines_meet hlπ hmπ)
    have hOC : O ≠ C := fun h ↦ hCm (h ▸ meetPoint_mem_right _ _)
    IsHarmonicPencil π m l (join (L := L) hOC) (planeHarmonicReflectionLine hCπ hmπ hCm hlπ) := by
  intro O hOC
  by_cases hCl : C ∈ l
  · have hOl : O ∈ l := meetPoint_mem_left _ _
    have hOm : O ∈ m := meetPoint_mem_right _ _
    have hjoin_eq : join (L := L) hOC = l := join_eq_of_mem hOC hOl hCl
    have hmem : ∀ {W : P}, W ∈ π → W ∈ l → planeHarmonicReflection hCπ hmπ hCm W ∈ l := by
      intro W hWπ hWl
      by_cases hWC : W = C
      · subst hWC; rw [planeHarmonicReflection_self]; exact hCl
      · exact (join_eq_of_mem hWC hWl hCl) ▸
          planeHarmonicReflection_mem_join hCπ hmπ hCm hWπ hWC
    have hl'_eq : planeHarmonicReflectionLine hCπ hmπ hCm hlπ = l := by
      symm
      refine (eq_planeHarmonicReflectionLine_iff hCπ hmπ hCm hlπ).mpr ⟨hlπ, fun X hXπ ↦ ?_⟩
      refine ⟨hmem hXπ, fun hX'l ↦ ?_⟩
      have hX'' := hmem (planeHarmonicReflection_mem_plane hCπ hmπ hCm hXπ) hX'l
      rwa [planeHarmonicReflection_involutive] at hX''
    rw [hjoin_eq, hl'_eq]
    exact ⟨hmπ, hlπ, hlπ, hlπ, hlm.symm, ⟨O, hOm, hOl, hOl, hOl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact (planeHarmonicReflection_pencil_of_not_mem_both hCπ hmπ hCm hlπ hlm hCl).2

end PlaneHarmonicReflection

end Papers.arxiv_2410_16667
