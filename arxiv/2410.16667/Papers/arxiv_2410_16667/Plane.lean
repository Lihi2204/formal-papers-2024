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

public import Papers.arxiv_2410_16667.Space

/-!
# Projective Planes, 3-Dimensional Projective Space, and Plane-Line Incidence

This module develops 2-flats (planes) inside a synthetic projective space `(P, L)` and formalizes
the 3-dimensional incidence calculus used in Sections 2 and 5 of Abreu and Bracho
(`arXiv:2410.16667v1`):

- `IsPlane`, `Plane`, `LineInPlane`, `planeOfLinePoint`, `planeOfThreePoints`,
  `planeOfIntersectingLines`: planes as 2-flats spanned by a line and an off-line point,
  uniqueness from a line and off-line point, three non-collinear points, or two intersecting lines,
  and `linesMeet_iff_coplanar`.
- `PlanePoint`, `PlaneLine`, `Plane.projectivePlane`: every plane carries a canonical
  `Configuration.ProjectivePlane` structure.
- `ProjectiveSpace3D`: 3-dimensional projective spaces (`plane_meets_line`), unique line-plane
  intersection `planeMeetPoint`, unique plane-plane intersection line `planeMeetLine`, and
  intersection of three planes `three_planes_meet`.

## Main declarations

- `Papers.«arxiv-2410.16667».IsPlane`, `Plane`, `LineInPlane`, `Plane.projectivePlane`,
  `linesMeet_iff_coplanar`
- `Papers.«arxiv-2410.16667».ProjectiveSpace3D`, `planeMeetPoint`, `planeMeetLine`,
  `three_planes_meet`

## Source correspondence

- Section 6 (`HarmonicCurves.tex`): `IsPlane`, `Plane`,
  `LineInPlane`, `Plane.projectivePlane`, `ProjectiveSpace3D`.
- Section 5 (`HarmonicCurves.tex`): `linesMeet_iff_coplanar`,
  `planeMeetPoint`, `planeMeetLine`, `three_planes_meet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section PlaneDefinitions

variable {P L : Type*} [Membership P L]

/-- A subset `π ⊆ P` is a *plane* (2-flat) if it is the plane carrier spanned by some line `l`
and a point `p ∉ l`. -/
def IsPlane [Configuration.HasLines P L] (π : Set P) : Prop :=
  ∃ (l : L) (p : P), p ∉ l ∧ π = planeCarrier l p

/-- Definitional unfolding of `IsPlane`. -/
lemma isPlane_def [Configuration.HasLines P L] (π : Set P) :
    IsPlane (L := L) π = ∃ (l : L) (p : P), p ∉ l ∧ π = planeCarrier l p := rfl

/-- Explicit characterization of `IsPlane`. -/
@[simp] lemma isPlane_iff [Configuration.HasLines P L] {π : Set P} :
    IsPlane (L := L) π ↔ ∃ (l : L) (p : P), p ∉ l ∧ π = planeCarrier l p := Iff.rfl

end PlaneDefinitions

/-- A *plane* (2-flat) in a projective space `(P, L)`. -/
@[ext]
structure Plane (P L : Type*) [Membership P L] [Configuration.HasLines P L] where
  /-- Underlying point set of the plane. -/
  carrier : Set P
  /-- Witness that `carrier` is spanned by a line and an off-line point. -/
  isPlane : IsPlane (L := L) carrier

section PlaneDefinitions

variable {P L : Type*} [Membership P L]

/-- Point incidence in a plane. -/
instance instMembershipPointPlane {P L : Type*} {instM : Membership P L}
    {instHL : Configuration.HasLines P L} : Membership P (Plane P L) where
  mem π p := p ∈ π.carrier

/-- Characterization of point incidence in a plane. -/
@[simp] lemma mem_plane_iff [Configuration.HasLines P L] {p : P} {π : Plane P L} :
    p ∈ π ↔ p ∈ π.carrier := Iff.rfl

/-- Containment of a line `l` in a plane `π` (`l ⊂ π`). -/
def LineInPlane [Configuration.HasLines P L] (l : L) (π : Plane P L) : Prop :=
  ∀ x : P, x ∈ l → x ∈ π

/-- Definitional unfolding of `LineInPlane`. -/
lemma lineInPlane_def [Configuration.HasLines P L] (l : L) (π : Plane P L) :
    LineInPlane l π = ∀ x : P, x ∈ l → x ∈ π := rfl

/-- Explicit characterization of `LineInPlane`. -/
@[simp] lemma lineInPlane_iff [Configuration.HasLines P L] {l : L} {π : Plane P L} :
    LineInPlane l π ↔ ∀ x : P, x ∈ l → x ∈ π := Iff.rfl

/-- Extensionality for planes via point incidence: two planes are equal iff they contain the same
points. -/
lemma Plane.ext_mem [Configuration.HasLines P L] {π₁ π₂ : Plane P L}
    (h : ∀ x : P, x ∈ π₁ ↔ x ∈ π₂) : π₁ = π₂ :=
  Plane.ext (Set.ext h)

/-- Plane spanned by a line `l` and a point `p ∉ l`. -/
def planeOfLinePoint [Configuration.HasLines P L] (l : L) {p : P} (hp : p ∉ l) : Plane P L :=
  ⟨planeCarrier l p, l, p, hp, rfl⟩

/-- Point membership in `planeOfLinePoint l hp`. -/
lemma mem_planeOfLinePoint_iff [Configuration.HasLines P L] {l : L} {p x : P}
    (hp : p ∉ l) : x ∈ planeOfLinePoint l hp ↔ x ∈ planeCarrier l p := Iff.rfl

/-- The generating line `l` lies in `planeOfLinePoint l hp`. -/
lemma lineInPlane_planeOfLinePoint [ProjectiveSpace P L] (l : L) {p : P} (hp : p ∉ l) :
    LineInPlane l (planeOfLinePoint l hp) :=
  fun _ hx ↦ mem_planeCarrier_of_mem p hx

/-- The generating off-line point `p` lies in `planeOfLinePoint l hp`. -/
lemma point_mem_planeOfLinePoint [ProjectiveSpace P L] (l : L) {p : P} (hp : p ∉ l) :
    p ∈ planeOfLinePoint l hp :=
  mem_planeCarrier_self hp

/-- Three points are *collinear* if there exists a line containing all three. -/
def Collinear (a b c : P) : Prop := ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l

/-- Definitional unfolding of `Collinear`. -/
lemma collinear_def (a b c : P) : Collinear (L := L) a b c = ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l := rfl

/-- Explicit characterization of `Collinear`. -/
@[simp] lemma collinear_iff {a b c : P} :
    Collinear (L := L) a b c ↔ ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l := Iff.rfl

end PlaneDefinitions

section PlaneProperties

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

/-- Every plane is a flat (closed under taking lines). -/
lemma Plane.isFlat (π : Plane P L) : IsFlat (P := P) (L := L) π.carrier := by
  obtain ⟨l, p, hp, hπ⟩ := π.isPlane
  rw [hπ]
  exact isFlat_planeCarrier hp

/-- The line joining two distinct points of a plane lies in that plane. -/
lemma Plane.join_mem {π : Plane P L} {a b : P} (ha : a ∈ π) (hb : b ∈ π) (hab : a ≠ b) :
    LineInPlane (join (L := L) hab) π :=
  fun x hx ↦ π.isFlat ha hb hab x hx

/-- Any two lines in the same plane intersect. -/
theorem Plane.lines_meet {π : Plane P L} {m₁ m₂ : L}
    (hm₁ : LineInPlane m₁ π) (hm₂ : LineInPlane m₂ π) :
    LinesMeet (P := P) m₁ m₂ := by
  obtain ⟨l, p, hp, hπ⟩ := π.isPlane
  have hm₁' : ∀ x : P, x ∈ m₁ → x ∈ planeCarrier l p := fun x hx ↦ hπ ▸ hm₁ x hx
  have hm₂' : ∀ x : P, x ∈ m₂ → x ∈ planeCarrier l p := fun x hx ↦ hπ ▸ hm₂ x hx
  exact lines_meet_in_planeCarrier hp hm₁' hm₂'

/-- Every plane contains a point outside any given line `m`. -/
lemma Plane.exists_point_not_mem_line (π : Plane P L) (m : L) : ∃ q : P, q ∈ π ∧ q ∉ m := by
  obtain ⟨l, p, hp, hπ⟩ := π.isPlane
  by_cases hpm : p ∈ m
  · obtain ⟨a, b, _, hab, _, _, ha, hb, _⟩ := ProjectiveSpace.three_points_on_line (P := P) l
    by_cases ham : a ∈ m
    · refine ⟨b, ?_, fun hbm ↦ ?_⟩
      · rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p hb
      · exact hp (((join_eq_of_mem hab ha hb).symm.trans (join_eq_of_mem hab ham hbm)) ▸ hpm)
    · refine ⟨a, ?_, ham⟩
      rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p ha
  · refine ⟨p, ?_, hpm⟩
    rw [mem_plane_iff, hπ]; exact mem_planeCarrier_self hp

/-- A plane containing a line `l` and an off-line point `p ∉ l` equals `planeOfLinePoint l hp`. -/
theorem Plane.eq_of_line_point {π : Plane P L} {l : L} {p : P} (hl : LineInPlane l π) (hp : p ∈ π)
    (hpl : p ∉ l) : π = planeOfLinePoint l hpl := by
  obtain ⟨l₀, p₀, hp₀, hπ⟩ := π.isPlane
  apply Plane.ext
  rw [hπ]
  have hl' : ∀ x : P, x ∈ l → x ∈ planeCarrier l₀ p₀ := fun x hx ↦ hπ ▸ hl x hx
  have hp' : p ∈ planeCarrier l₀ p₀ := hπ ▸ hp
  exact (planeCarrier_replace_line (l := l₀) hp₀ hl' hp' hpl).symm

private lemma collinear_self_left (a b : P) : Collinear (L := L) a a b := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨l₀, _⟩ := ProjectiveSpace.exists_skew_lines (P := P) (L := L)
    obtain ⟨x, hx⟩ := exists_point_on_line (P := P) l₀
    by_cases hax : a = x
    · exact ⟨l₀, hax ▸ hx, hax ▸ hx, hax ▸ hx⟩
    · exact ⟨join hax, mem_join_left hax, mem_join_left hax, mem_join_left hax⟩
  · exact ⟨join hab, mem_join_left hab, mem_join_left hab, mem_join_right hab⟩

/-- Non-collinear points are pairwise distinct. -/
lemma ne_of_not_collinear {a b c : P} (hnc : ¬ Collinear (L := L) a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hnc (collinear_self_left a c)
  · rintro rfl
    obtain ⟨l, ha, _, hb⟩ := collinear_self_left (L := L) a b
    exact hnc ⟨l, ha, hb, ha⟩
  · rintro rfl
    obtain ⟨l, hb, _, ha⟩ := collinear_self_left (L := L) b a
    exact hnc ⟨l, ha, hb, hb⟩

/-- Given `a ≠ b`, `a, b, c` are non-collinear iff `c ∉ join hab`. -/
lemma not_collinear_iff_not_mem_join {a b c : P} (hab : a ≠ b) :
    ¬ Collinear (L := L) a b c ↔ c ∉ join (L := L) hab := by
  constructor
  · intro hnc hc
    exact hnc ⟨join hab, mem_join_left hab, mem_join_right hab, hc⟩
  · intro hc ⟨l, ha, hb, hcl⟩
    exact hc ((join_eq_of_mem hab ha hb).symm ▸ hcl)

/-- Unique plane spanned by three non-collinear points `a, b, c`. -/
noncomputable def planeOfThreePoints {a b c : P} (hnc : ¬ Collinear (L := L) a b c) : Plane P L :=
  let hab := (ne_of_not_collinear hnc).1
  planeOfLinePoint (join hab) ((not_collinear_iff_not_mem_join hab).mp hnc)

/-- The first point lies in `planeOfThreePoints hnc`. -/
lemma mem_planeOfThreePoints_first {a b c : P} (hnc : ¬ Collinear (L := L) a b c) :
    a ∈ planeOfThreePoints hnc :=
  let hab := (ne_of_not_collinear hnc).1
  lineInPlane_planeOfLinePoint (join hab) ((not_collinear_iff_not_mem_join hab).mp hnc)
    a (mem_join_left hab)

/-- The second point lies in `planeOfThreePoints hnc`. -/
lemma mem_planeOfThreePoints_second {a b c : P} (hnc : ¬ Collinear (L := L) a b c) :
    b ∈ planeOfThreePoints hnc :=
  let hab := (ne_of_not_collinear hnc).1
  lineInPlane_planeOfLinePoint (join hab) ((not_collinear_iff_not_mem_join hab).mp hnc)
    b (mem_join_right hab)

/-- The third point lies in `planeOfThreePoints hnc`. -/
lemma mem_planeOfThreePoints_third {a b c : P} (hnc : ¬ Collinear (L := L) a b c) :
    c ∈ planeOfThreePoints hnc :=
  let hab := (ne_of_not_collinear hnc).1
  point_mem_planeOfLinePoint (join hab) ((not_collinear_iff_not_mem_join hab).mp hnc)

/-- Any plane containing three non-collinear points equals `planeOfThreePoints hnc`. -/
theorem Plane.eq_of_three_noncollinear {π : Plane P L} {a b c : P}
    (ha : a ∈ π) (hb : b ∈ π) (hc : c ∈ π) (hnc : ¬ Collinear (L := L) a b c) :
    π = planeOfThreePoints hnc := by
  let hab := (ne_of_not_collinear hnc).1
  exact Plane.eq_of_line_point (Plane.join_mem ha hb hab) hc
    ((not_collinear_iff_not_mem_join hab).mp hnc)

/-- Two distinct intersecting lines `l₁ ≠ l₂` contain a point on `l₂` outside `l₁`. -/
lemma exists_point_on_second_not_first {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : ∃ p : P, p ∈ l₂ ∧ p ∉ l₁ := by
  obtain ⟨w, hw₁, hw₂⟩ := hm
  obtain ⟨p, hp₂, hpw⟩ := exists_point_on_line_ne (P := P) l₂ w
  refine ⟨p, hp₂, fun hp₁ ↦ hne ((join_eq_of_mem hpw hp₁ hw₁).symm.trans
    (join_eq_of_mem hpw hp₂ hw₂))⟩

/-- Plane spanned by two distinct intersecting lines `l₁ ≠ l₂`. -/
noncomputable def planeOfIntersectingLines {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : Plane P L :=
  planeOfLinePoint l₁ (exists_point_on_second_not_first hne hm).choose_spec.2

/-- The first line lies in `planeOfIntersectingLines hne hm`. -/
lemma left_lineInPlane_planeOfIntersectingLines {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : LineInPlane l₁ (planeOfIntersectingLines hne hm) :=
  lineInPlane_planeOfLinePoint l₁ _

/-- The second line lies in `planeOfIntersectingLines hne hm`. -/
lemma right_lineInPlane_planeOfIntersectingLines {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (hm : LinesMeet (P := P) l₁ l₂) : LineInPlane l₂ (planeOfIntersectingLines hne hm) := by
  obtain ⟨w, hw₁, hw₂⟩ := hm
  let hex := exists_point_on_second_not_first hne ⟨w, hw₁, hw₂⟩
  let p := hex.choose
  have hp₂ : p ∈ l₂ := hex.choose_spec.1
  have hp₁ : p ∉ l₁ := hex.choose_spec.2
  have hpw : p ≠ w := fun h ↦ hp₁ (h ▸ hw₁)
  intro x hx
  have hx_join : x ∈ join hpw := (join_eq_of_mem hpw hp₂ hw₂).symm ▸ hx
  exact Plane.join_mem (point_mem_planeOfLinePoint l₁ hp₁)
    (lineInPlane_planeOfLinePoint l₁ hp₁ w hw₁) hpw x hx_join

/-- Any plane containing two distinct lines `l₁ ≠ l₂` equals `planeOfIntersectingLines`. -/
theorem Plane.eq_of_intersecting_lines {π : Plane P L} {l₁ l₂ : L}
    (hl₁ : LineInPlane l₁ π) (hl₂ : LineInPlane l₂ π) (hne : l₁ ≠ l₂) :
    π = planeOfIntersectingLines hne (Plane.lines_meet hl₁ hl₂) := by
  let hex := exists_point_on_second_not_first hne (Plane.lines_meet hl₁ hl₂)
  exact Plane.eq_of_line_point hl₁ (hl₂ _ hex.choose_spec.1) hex.choose_spec.2

/-- Two lines meet if and only if they are coplanar. -/
theorem linesMeet_iff_coplanar {l₁ l₂ : L} :
    LinesMeet (P := P) l₁ l₂ ↔ ∃ π : Plane P L, LineInPlane l₁ π ∧ LineInPlane l₂ π := by
  constructor
  · intro hm
    by_cases hne : l₁ = l₂
    · subst hne
      obtain ⟨p, hp⟩ := Configuration.Nondegenerate.exists_point (P := P) l₁
      exact ⟨planeOfLinePoint l₁ hp, lineInPlane_planeOfLinePoint l₁ hp,
        lineInPlane_planeOfLinePoint l₁ hp⟩
    · exact ⟨planeOfIntersectingLines hne hm,
        left_lineInPlane_planeOfIntersectingLines hne hm,
        right_lineInPlane_planeOfIntersectingLines hne hm⟩
  · rintro ⟨π, hl₁, hl₂⟩
    exact Plane.lines_meet hl₁ hl₂

end PlaneProperties

section InducedProjectivePlane

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

/-- Subtype of points lying in a plane `π`. -/
abbrev PlanePoint (π : Plane P L) := {x : P // x ∈ π}

/-- Subtype of lines contained in a plane `π`. -/
abbrev PlaneLine (π : Plane P L) := {m : L // LineInPlane m π}

/-- Incidence between points and lines in a plane `π`. -/
instance instMembershipPlanePointPlaneLine (π : Plane P L) :
    Membership (PlanePoint π) (PlaneLine π) where
  mem m x := (x : P) ∈ (m : L)

/-- Characterization of incidence inside a plane `π`. -/
@[simp] lemma mem_planeLine_iff {π : Plane P L} {x : PlanePoint π} {m : PlaneLine π} :
    x ∈ m ↔ (x : P) ∈ (m : L) := Iff.rfl

/-- Every plane in a `ProjectiveSpace` is a `Configuration.ProjectivePlane`. -/
@[instance_reducible]
noncomputable def Plane.projectivePlane (π : Plane P L) :
    Configuration.ProjectivePlane (PlanePoint π) (PlaneLine π) := by
  have h_eq_or_eq : ∀ {p₁ p₂ : PlanePoint π} {l₁ l₂ : PlaneLine π},
      p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂ := by
    intro p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
    rcases Configuration.PartialLinear.eq_or_eq (P := P) (L := L) h₁₁ h₂₁ h₁₂ h₂₂ with hp | hl
    · exact Or.inl (Subtype.ext hp)
    · exact Or.inr (Subtype.ext hl)
  have h_nd : Configuration.Nondegenerate (PlanePoint π) (PlaneLine π) :=
    { exists_point := fun m ↦ by
        obtain ⟨q, hqπ, hqm⟩ := Plane.exists_point_not_mem_line π m.1
        exact ⟨⟨q, hqπ⟩, hqm⟩
      exists_line := fun p ↦ by
        obtain ⟨l₀, p₀, hp₀, hπ⟩ := π.isPlane
        by_cases hpl₀ : p.1 ∈ l₀
        · obtain ⟨b, hb, hbp⟩ := exists_point_on_line_ne (P := P) l₀ p.1
          have hbp₀ : b ≠ p₀ := fun h ↦ hp₀ (h ▸ hb)
          have hbπ : b ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p₀ hb
          have hp₀π : p₀ ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_self hp₀
          refine ⟨⟨join hbp₀, Plane.join_mem hbπ hp₀π hbp₀⟩, ?_⟩
          intro hmem
          have hjeq := join_eq_of_mem hbp (mem_join_left hbp₀) hmem
          exact hp₀ ((join_eq_of_mem hbp hb hpl₀).symm.trans hjeq ▸ mem_join_right hbp₀)
        · have hl₀π : LineInPlane l₀ π := by
            intro x hx; rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p₀ hx
          exact ⟨⟨l₀, hl₀π⟩, hpl₀⟩
      eq_or_eq := h_eq_or_eq }
  have h_hl : Configuration.HasLines (PlanePoint π) (PlaneLine π) :=
    { toNondegenerate := h_nd
      mkLine := fun {p₁ p₂} hne ↦
        ⟨join (Subtype.coe_ne_coe.mpr hne),
          Plane.join_mem p₁.2 p₂.2 (Subtype.coe_ne_coe.mpr hne)⟩
      mkLine_ax := fun {p₁ p₂} hne ↦
        ⟨mem_join_left (Subtype.coe_ne_coe.mpr hne),
          mem_join_right (Subtype.coe_ne_coe.mpr hne)⟩ }
  have h_hp : Configuration.HasPoints (PlanePoint π) (PlaneLine π) :=
    { toNondegenerate := h_nd
      mkPoint := fun {m₁ m₂} hne ↦
        let hm := Plane.lines_meet m₁.2 m₂.2
        ⟨meetPoint (Subtype.coe_ne_coe.mpr hne) hm,
          m₁.2 _ (meetPoint_mem_left _ hm)⟩
      mkPoint_ax := fun {m₁ m₂} hne ↦
        ⟨meetPoint_mem_left (Subtype.coe_ne_coe.mpr hne) (Plane.lines_meet m₁.2 m₂.2),
          meetPoint_mem_right (Subtype.coe_ne_coe.mpr hne) (Plane.lines_meet m₁.2 m₂.2)⟩ }
  refine
    { toHasPoints := h_hp
      mkLine := h_hl.mkLine
      mkLine_ax := h_hl.mkLine_ax
      exists_config := by
        obtain ⟨l₀, p₀, hp₀, hπ⟩ := π.isPlane
        obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
          ProjectiveSpace.three_points_on_line (P := P) l₀
        have hap₀ : a ≠ p₀ := fun h ↦ hp₀ (h ▸ ha)
        have hbp₀ : b ≠ p₀ := fun h ↦ hp₀ (h ▸ hb)
        obtain ⟨e, he, hea, hep₀⟩ :=
          exists_third_point_on_line (P := P) (join (L := L) hap₀) a p₀
        have haπ : a ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p₀ ha
        have hbπ : b ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p₀ hb
        have hcπ : c ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p₀ hc
        have hp₀π : p₀ ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_self hp₀
        have heπ : e ∈ π := Plane.join_mem haπ hp₀π hap₀ e he
        have hel₀ : e ∉ l₀ := fun hel₀ ↦
          hp₀ ((join_eq_of_mem hea he (mem_join_left hap₀)).symm.trans
            (join_eq_of_mem hea hel₀ ha) ▸ mem_join_right hap₀)
        have hbe : b ≠ e := fun h ↦ hel₀ (h ▸ hb)
        have hce : c ≠ e := fun h ↦ hel₀ (h ▸ hc)
        have ha_not_bp₀ : a ∉ join hbp₀ := fun ha_bp₀ ↦
          hp₀ ((join_eq_of_mem hab ha hb).symm.trans
            (join_eq_of_mem hab ha_bp₀ (mem_join_left hbp₀)) ▸ mem_join_right hbp₀)
        refine ⟨⟨a, haπ⟩, ⟨b, hbπ⟩, ⟨p₀, hp₀π⟩,
          ⟨join hce, Plane.join_mem hcπ heπ hce⟩,
          ⟨join hbp₀, Plane.join_mem hbπ hp₀π hbp₀⟩,
          ⟨join hbe, Plane.join_mem hbπ heπ hbe⟩,
          ha_not_bp₀, ?_, ?_, mem_join_left hbp₀, mem_join_left hbe, ?_, mem_join_right hbp₀, ?_⟩
        · intro ha_be
          exact hel₀ ((join_eq_of_mem hab ha hb).symm.trans
            (join_eq_of_mem hab ha_be (mem_join_left hbe)) ▸ mem_join_right hbe)
        · intro hb_ce
          exact hel₀ ((join_eq_of_mem hbc hb hc).symm.trans
            (join_eq_of_mem hbc hb_ce (mem_join_left hce)) ▸ mem_join_right hce)
        · intro hp₀_ce
          have heq : join hce = join hap₀ :=
            (join_eq_of_mem (Ne.symm hep₀) hp₀_ce (mem_join_right hce)).symm.trans
              (join_eq_of_mem (Ne.symm hep₀) (mem_join_right hap₀) he)
          exact hp₀ ((join_eq_of_mem hac ha hc).symm.trans
            (join_eq_of_mem hac (mem_join_left hap₀) (heq ▸ mem_join_left hce)) ▸
              mem_join_right hap₀)
        · intro hp₀_be
          have heq : join hbe = join hap₀ :=
            (join_eq_of_mem (Ne.symm hep₀) hp₀_be (mem_join_right hbe)).symm.trans
              (join_eq_of_mem (Ne.symm hep₀) (mem_join_right hap₀) he)
          exact ha_not_bp₀ ((join_eq_of_mem hbp₀ (heq ▸ mem_join_left hbe)
            (mem_join_right hap₀)).symm ▸ mem_join_left hap₀) }

end InducedProjectivePlane

section Space3D

/-- A 3-dimensional synthetic projective space: satisfies Axioms 1–4 (`ProjectiveSpace`) and
every plane meets every line (`dim = 3`). -/
class ProjectiveSpace3D (P L : Type*) [Membership P L] extends ProjectiveSpace P L where
  /-- In a 3-dimensional projective space, every plane meets every line. -/
  plane_meets_line : ∀ (π : Plane P L) (l : L), ∃ x : P, x ∈ π ∧ x ∈ l

section Space3DProps

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- Any line not contained in a plane `π` meets `π` in a unique point. -/
theorem existsUnique_point_of_line_not_mem_plane {π : Plane P L} {l : L} (hl : ¬ LineInPlane l π) :
    ∃! x : P, x ∈ l ∧ x ∈ π := by
  obtain ⟨x, hxπ, hxl⟩ := ProjectiveSpace3D.plane_meets_line π l
  refine ⟨x, ⟨hxl, hxπ⟩, fun y ⟨hyl, hyπ⟩ ↦ ?_⟩
  by_contra hyx
  exact hl ((join_eq_of_mem hyx hyl hxl) ▸ Plane.join_mem hyπ hxπ hyx)

/-- Unique intersection point `l ∧ π` of a line `l` not in `π` with a plane `π`. -/
noncomputable def planeMeetPoint {π : Plane P L} {l : L} (hl : ¬ LineInPlane l π) : P :=
  (existsUnique_point_of_line_not_mem_plane hl).choose

/-- `planeMeetPoint hl` lies on `l`. -/
@[simp] lemma planeMeetPoint_mem_line {π : Plane P L} {l : L} (hl : ¬ LineInPlane l π) :
    planeMeetPoint hl ∈ l :=
  (existsUnique_point_of_line_not_mem_plane hl).choose_spec.1.1

/-- `planeMeetPoint hl` lies in `π`. -/
lemma planeMeetPoint_mem_plane {π : Plane P L} {l : L} (hl : ¬ LineInPlane l π) :
    planeMeetPoint hl ∈ π :=
  (existsUnique_point_of_line_not_mem_plane hl).choose_spec.1.2

/-- Characterization of equality with `planeMeetPoint hl`. -/
lemma eq_planeMeetPoint_iff {π : Plane P L} {l : L} (hl : ¬ LineInPlane l π) {x : P} :
    x = planeMeetPoint hl ↔ x ∈ l ∧ x ∈ π :=
  ⟨fun h ↦ h ▸ ⟨planeMeetPoint_mem_line hl, planeMeetPoint_mem_plane hl⟩,
    fun hx ↦ (existsUnique_point_of_line_not_mem_plane hl).choose_spec.2 x hx⟩

/-- Two distinct planes in 3-dimensional projective space intersect in a unique line. -/
theorem existsUnique_line_of_planes_ne {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) :
    ∃! l : L, ∀ x : P, x ∈ l ↔ x ∈ π₁ ∧ x ∈ π₂ := by
  obtain ⟨l₀, p₀, hp₀, hπ₁⟩ := π₁.isPlane
  have hl₀π₁ : LineInPlane l₀ π₁ := by
    intro x hx; rw [mem_plane_iff, hπ₁]; exact mem_planeCarrier_of_mem p₀ hx
  have hp₀π₁ : p₀ ∈ π₁ := by
    rw [mem_plane_iff, hπ₁]; exact mem_planeCarrier_self hp₀
  have hex_line : ∃ m : L, LineInPlane m π₁ ∧ ¬ LineInPlane m π₂ := by
    by_cases hl₀ : LineInPlane l₀ π₂
    · have hp₀_not_π₂ : p₀ ∉ π₂ := fun hp₀₂ ↦
        hne ((Plane.eq_of_line_point hl₀π₁ hp₀π₁ hp₀).trans
          (Plane.eq_of_line_point hl₀ hp₀₂ hp₀).symm)
      obtain ⟨a, ha⟩ := exists_point_on_line (P := P) l₀
      have hap₀ : a ≠ p₀ := fun h ↦ hp₀ (h ▸ ha)
      refine ⟨join hap₀, Plane.join_mem (hl₀π₁ a ha) hp₀π₁ hap₀,
        fun hm ↦ hp₀_not_π₂ (hm p₀ (mem_join_right hap₀))⟩
    · exact ⟨l₀, hl₀π₁, hl₀⟩
  obtain ⟨m₁, hm₁_π₁, hm₁_not_π₂⟩ := hex_line
  let a := planeMeetPoint hm₁_not_π₂
  have ha_m₁ : a ∈ m₁ := planeMeetPoint_mem_line hm₁_not_π₂
  have ha_π₁ : a ∈ π₁ := hm₁_π₁ a ha_m₁
  have ha_π₂ : a ∈ π₂ := planeMeetPoint_mem_plane hm₁_not_π₂
  obtain ⟨q, hq_π₁, hq_m₁⟩ := Plane.exists_point_not_mem_line π₁ m₁
  obtain ⟨r, hr_m₁, hra⟩ := exists_point_on_line_ne (P := P) m₁ a
  have hqr : q ≠ r := fun h ↦ hq_m₁ (h ▸ hr_m₁)
  let m₂ : L := join hqr
  have hm₂_π₁ : LineInPlane m₂ π₁ := Plane.join_mem hq_π₁ (hm₁_π₁ r hr_m₁) hqr
  have ha_not_m₂ : a ∉ m₂ := fun ha_m₂ ↦
    hq_m₁ (((join_eq_of_mem hra hr_m₁ ha_m₁).symm.trans
      (join_eq_of_mem hra (mem_join_right hqr) ha_m₂)) ▸ mem_join_left hqr)
  have hex_b : ∃ b : P, b ≠ a ∧ b ∈ π₁ ∧ b ∈ π₂ := by
    by_cases hm₂_π₂ : LineInPlane m₂ π₂
    · exact ⟨q, fun h ↦ hq_m₁ (h ▸ ha_m₁), hq_π₁, hm₂_π₂ q (mem_join_left hqr)⟩
    · let b := planeMeetPoint hm₂_π₂
      have hb_m₂ : b ∈ m₂ := planeMeetPoint_mem_line hm₂_π₂
      exact ⟨b, fun h ↦ ha_not_m₂ (h ▸ hb_m₂), hm₂_π₁ b hb_m₂, planeMeetPoint_mem_plane hm₂_π₂⟩
  obtain ⟨b, hba, hb_π₁, hb_π₂⟩ := hex_b
  let l : L := join hba
  have hl_π₁ : LineInPlane l π₁ := Plane.join_mem hb_π₁ ha_π₁ hba
  have hl_π₂ : LineInPlane l π₂ := Plane.join_mem hb_π₂ ha_π₂ hba
  have hl_char : ∀ x : P, x ∈ l ↔ x ∈ π₁ ∧ x ∈ π₂ := by
    intro x
    refine ⟨fun hxl ↦ ⟨hl_π₁ x hxl, hl_π₂ x hxl⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
    by_contra hxl
    exact hne ((Plane.eq_of_line_point hl_π₁ hx₁ hxl).trans
      (Plane.eq_of_line_point hl_π₂ hx₂ hxl).symm)
  refine ⟨l, hl_char, fun l' hl' ↦ ?_⟩
  have ha_l' : a ∈ l' := (hl' a).mpr ⟨ha_π₁, ha_π₂⟩
  have hb_l' : b ∈ l' := (hl' b).mpr ⟨hb_π₁, hb_π₂⟩
  exact (join_eq_of_mem hba hb_l' ha_l').symm

/-- Unique intersection line `π₁ ∧ π₂` of two distinct planes in 3D projective space. -/
noncomputable def planeMeetLine {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) : L :=
  (existsUnique_line_of_planes_ne hne).choose

/-- Characterization of point membership on `planeMeetLine hne`. -/
@[simp] lemma mem_planeMeetLine_iff {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) {x : P} :
    x ∈ planeMeetLine hne ↔ x ∈ π₁ ∧ x ∈ π₂ :=
  (existsUnique_line_of_planes_ne hne).choose_spec.1 x

/-- `planeMeetLine hne` lies in the first plane `π₁`. -/
lemma planeMeetLine_lineInPlane_left {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) :
    LineInPlane (planeMeetLine hne) π₁ :=
  fun _ hx ↦ ((mem_planeMeetLine_iff hne).mp hx).1

/-- `planeMeetLine hne` lies in the second plane `π₂`. -/
lemma planeMeetLine_lineInPlane_right {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) :
    LineInPlane (planeMeetLine hne) π₂ :=
  fun _ hx ↦ ((mem_planeMeetLine_iff hne).mp hx).2

/-- Characterization of equality with `planeMeetLine hne`. -/
lemma eq_planeMeetLine_iff {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) {l : L} :
    l = planeMeetLine hne ↔ ∀ x : P, x ∈ l ↔ x ∈ π₁ ∧ x ∈ π₂ :=
  ⟨fun h _ ↦ h ▸ mem_planeMeetLine_iff hne,
    fun hl ↦ (existsUnique_line_of_planes_ne hne).choose_spec.2 l hl⟩

/-- Any three planes in 3-dimensional projective space share at least one common point. -/
theorem three_planes_meet (π₁ π₂ π₃ : Plane P L) : ∃ x : P, x ∈ π₁ ∧ x ∈ π₂ ∧ x ∈ π₃ := by
  by_cases hne : π₁ = π₂
  · subst hne
    obtain ⟨l, p, hp, hπ⟩ := π₁.isPlane
    obtain ⟨x, hx₃, hxl⟩ := ProjectiveSpace3D.plane_meets_line π₃ l
    have hx₁ : x ∈ π₁ := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p hxl
    exact ⟨x, hx₁, hx₁, hx₃⟩
  · obtain ⟨x, hx₃, hxl⟩ := ProjectiveSpace3D.plane_meets_line π₃ (planeMeetLine hne)
    obtain ⟨hx₁, hx₂⟩ := (mem_planeMeetLine_iff hne).mp hxl
    exact ⟨x, hx₁, hx₂, hx₃⟩

/-- Three planes whose common line `planeMeetLine hne` does not lie in `π₃` meet in a unique
point. -/
theorem existsUnique_point_of_three_planes {π₁ π₂ π₃ : Plane P L} (hne : π₁ ≠ π₂)
    (hnot : ¬ LineInPlane (planeMeetLine hne) π₃) : ∃! x : P, x ∈ π₁ ∧ x ∈ π₂ ∧ x ∈ π₃ := by
  refine ⟨planeMeetPoint hnot, ?_, ?_⟩
  · have hm := (mem_planeMeetLine_iff hne).mp (planeMeetPoint_mem_line hnot)
    exact ⟨hm.1, hm.2, planeMeetPoint_mem_plane hnot⟩
  · intro y ⟨hy₁, hy₂, hy₃⟩
    exact (eq_planeMeetPoint_iff hnot).mpr
      ⟨(mem_planeMeetLine_iff hne).mpr ⟨hy₁, hy₂⟩, hy₃⟩

end Space3DProps

end Space3D

end Papers.arxiv_2410_16667
