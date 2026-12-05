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

public import Papers.arxiv_2410_16667.HarmonicCurveDuality
public import Papers.arxiv_2410_16667.Polarity3D

/-!
# Two-Dimensional Polarity of Harmonic Curves

Formalizes the 2D polarity of harmonic curves from Sections 4 and 5 of Abreu and Bracho
(`arXiv:2410.16667v1`, `HarmonicCurves.tex`, lines 224–250 and
399–433): von Staudt's characterization of harmonic curves (`vS_gives_HC_of_three`, `vS_gives_HC`),
restriction of the 3D ruled-surface polarity to a non-tangent plane
(`ruledSurfaceSectionPolarityIso`, `ruledSurface_section_is_harmonicCurve`), the Dandelin lift of a
harmonic curve to a doubly-ruled surface (`exists_ruledSurface_section_eq_harmonicCurve`), Theorem
`teo:Polaridad2D` (`harmonicCurvePolarityIso`, `polarLine2D`, `polarPoint2D`,
`harmonicCurve_polarity`), uniqueness and harmonic-reflection invariance of the 2D polarity, and
the characterization of generating quadrangles (`isGeneratingQuadrangle_iff`,
`exists_generatingQuadrangle_of_three`).

All declarations are proved using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_16667

local notation "PlanePolIso " π =>
  Configuration.Iso (PlanePoint π) (PlaneLine π)
    (Configuration.Dual (PlaneLine π)) (Configuration.Dual (PlanePoint π))

private lemma eq_of_le2 {P L : Type*} [Membership P L] {S : Set P} {l : L}
    (hle : ∀ X₁ X₂ X₃ : P, X₁ ∈ l → X₂ ∈ l → X₃ ∈ l → X₁ ∈ S → X₂ ∈ S → X₃ ∈ S →
      X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃)
    {A B Z : P} (hAB : A ≠ B) (hAZ : A ≠ Z) (hAl : A ∈ l) (hBl : B ∈ l) (hZl : Z ∈ l)
    (hAS : A ∈ S) (hBS : B ∈ S) (hZS : Z ∈ S) : Z = B := by
  rcases hle A B Z hAl hBl hZl hAS hBS hZS with h | h | h
  exacts [False.elim (hAB h), False.elim (hAZ h), h.symm]

section VonStaudtGivesHC

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- The set of absolute points of a planar polarity `iso` on a plane `π`. -/
def planePolarityAbsSet {π : Plane P L} (iso : PlanePolIso π) : Set P :=
  {X : P | ∃ hX : X ∈ π, Configuration.IsAbsolutePoint iso ⟨X, hX⟩}

/-- Definitional unfolding of `planePolarityAbsSet`. -/
lemma planePolarityAbsSet_def {π : Plane P L} (iso : PlanePolIso π) :
    planePolarityAbsSet iso = {X : P | ∃ hX : X ∈ π, Configuration.IsAbsolutePoint iso ⟨X, hX⟩} :=
  by unfold planePolarityAbsSet; rfl

/-- Membership in `planePolarityAbsSet iso`. -/
@[simp] lemma mem_planePolarityAbsSet_iff {π : Plane P L} (iso : PlanePolIso π) {X : P} :
    X ∈ planePolarityAbsSet iso ↔ ∃ hX : X ∈ π, Configuration.IsAbsolutePoint iso ⟨X, hX⟩ :=
  by unfold planePolarityAbsSet; rfl

/-- The polar line in `π` of a point `X ∈ π` under a planar polarity `iso`. -/
def planePolarityLine {π : Plane P L} (iso : PlanePolIso π) {X : P} (hX : X ∈ π) : L :=
  (Configuration.Dual.ofDual (iso.pointEquiv ⟨X, hX⟩) : PlaneLine π).1

/-- Definitional unfolding of `planePolarityLine`. -/
lemma planePolarityLine_def {π : Plane P L} (iso : PlanePolIso π) {X : P} (hX : X ∈ π) :
    planePolarityLine iso hX = (Configuration.Dual.ofDual (iso.pointEquiv ⟨X, hX⟩) :
      PlaneLine π).1 := by unfold planePolarityLine; rfl

/-- The polar line of `X ∈ π` lies in `π`. -/
lemma planePolarityLine_in_plane {π : Plane P L} (iso : PlanePolIso π) {X : P} (hX : X ∈ π) :
    LineInPlane (planePolarityLine iso hX) π :=
  (Configuration.Dual.ofDual (iso.pointEquiv ⟨X, hX⟩) : PlaneLine π).2

/-- The polar point (pole) in `π` of a line `l ⊂ π` under a planar polarity `iso`. -/
def planePolarityPoint {π : Plane P L} (iso : PlanePolIso π) {l : L} (hl : LineInPlane l π) : P :=
  (Configuration.Dual.ofDual (iso.lineEquiv ⟨l, hl⟩) : PlanePoint π).1

/-- Definitional unfolding of `planePolarityPoint`. -/
lemma planePolarityPoint_def {π : Plane P L} (iso : PlanePolIso π) {l : L} (hl : LineInPlane l π) :
    planePolarityPoint iso hl = (Configuration.Dual.ofDual (iso.lineEquiv ⟨l, hl⟩) :
      PlanePoint π).1 := by unfold planePolarityPoint; rfl

/-- The polar point of a line `l ⊂ π` lies in `π`. -/
lemma planePolarityPoint_mem_plane {π : Plane P L} (iso : PlanePolIso π)
    {l : L} (hl : LineInPlane l π) : planePolarityPoint iso hl ∈ π :=
  (Configuration.Dual.ofDual (iso.lineEquiv ⟨l, hl⟩) : PlanePoint π).2

private lemma mem_planePolarityAbsSet_of_mem {π : Plane P L} {iso : PlanePolIso π} {X : P}
    (hX : X ∈ π) : X ∈ planePolarityAbsSet iso ↔ X ∈ planePolarityLine iso hX :=
  ⟨fun h ↦ ((mem_planePolarityAbsSet_iff iso).mp h).2,
   fun h ↦ (mem_planePolarityAbsSet_iff iso).mpr ⟨hX, h⟩⟩
private lemma mem_planePolarityLine_comm {π : Plane P L} {iso : PlanePolIso π}
    (hpol : Configuration.IsPolarity iso) {X Y : P} (hX : X ∈ π) (hY : Y ∈ π) :
    Y ∈ planePolarityLine iso hX ↔ X ∈ planePolarityLine iso hY :=
  hpol.mem_pointEquiv_comm (p := ⟨X, hX⟩) (q := ⟨Y, hY⟩)
private lemma planePolarityPoint_planePolarityLine {π : Plane P L} {iso : PlanePolIso π}
    (hpol : Configuration.IsPolarity iso) {X : P} (hX : X ∈ π) :
    planePolarityPoint iso (planePolarityLine_in_plane iso hX) = X :=
  congrArg (fun p : Configuration.Dual (PlanePoint π) ↦
    (Configuration.Dual.ofDual p : PlanePoint π).1) (Configuration.isPolarity_iff.mp hpol ⟨X, hX⟩)
private lemma planePolarityLine_planePolarityPoint {π : Plane P L} {iso : PlanePolIso π}
    (hpol : Configuration.IsPolarity iso) {l : L} (hl : LineInPlane l π) :
    planePolarityLine iso (planePolarityPoint_mem_plane iso hl) = l :=
  congrArg (fun m : Configuration.Dual (PlaneLine π) ↦
    (Configuration.Dual.ofDual m : PlaneLine π).1) (hpol.pointEquiv_lineEquiv ⟨l, hl⟩)
private lemma eq_of_mem_planePolarityLine_abs {π : Plane P L} {iso : PlanePolIso π}
    (hpol : Configuration.IsPolarity iso) {A W : P} (hA : A ∈ planePolarityAbsSet iso)
    (hW : W ∈ planePolarityAbsSet iso)
    (hWa : W ∈ planePolarityLine iso ((mem_planePolarityAbsSet_iff iso).mp hA).1) : W = A := by
  let _ := Plane.projectivePlane π; obtain ⟨_, hAabs⟩ := (mem_planePolarityAbsSet_iff iso).mp hA
  obtain ⟨_, hWabs⟩ := (mem_planePolarityAbsSet_iff iso).mp hW
  exact congrArg Subtype.val ((hpol.existsUnique_absolutePoint_mem
    (hpol.isAbsoluteLine_pointEquiv_iff.mpr hAabs)).unique ⟨hWa, hWabs⟩ ⟨hAabs, hAabs⟩)
private lemma planeHarmonicReflection_ne_self_of_not_mem [NonFano P L] {π : Plane P L}
    {C X : P} {m : L} (hCπ : C ∈ π) (hmπ : LineInPlane m π) (hCm : C ∉ m)
    (hXπ : X ∈ π) (hXC : X ≠ C) (hXm : X ∉ m) :
    planeHarmonicReflection hCπ hmπ hCm X ≠ X := by
  have hne : join (L := L) hXC ≠ m := fun h ↦ hCm (h ▸ mem_join_right hXC)
  exact (planeHarmonicReflection_isHarmonicSet hCπ hmπ hCm hXπ hXC
    (meetPoint_mem_left hne (Plane.lines_meet (Plane.join_mem hXπ hCπ hXC) hmπ))
    (meetPoint_mem_right hne _)).ne_of_ne_endpoints hXC (fun h ↦ hXm (h ▸ meetPoint_mem_right _ _))

private lemma polarLine_join_eq_tangentMeet_reflection [NonFano P L] {π : Plane P L}
    (iso : PlanePolIso π) (hpol : Configuration.IsPolarity iso)
    (hrefl : ∀ (X : P) (hX : X ∈ π), X ∉ planePolarityAbsSet iso →
      ∀ (hXx : X ∉ planePolarityLine iso hX) (Y : P), Y ∈ π →
        (planeHarmonicReflection hX (planePolarityLine_in_plane iso hX) hXx Y ∈
          planePolarityAbsSet iso ↔ Y ∈ planePolarityAbsSet iso))
    (hle2 : ∀ l : L, LineInPlane l π → ∀ X₁ X₂ X₃ : P, X₁ ∈ l → X₂ ∈ l → X₃ ∈ l →
      X₁ ∈ planePolarityAbsSet iso → X₂ ∈ planePolarityAbsSet iso →
      X₃ ∈ planePolarityAbsSet iso → X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃)
    {A B Q₀ X : P} (hAB : A ≠ B) (hA : A ∈ planePolarityAbsSet iso)
    (hB : B ∈ planePolarityAbsSet iso) (hQ₀π : Q₀ ∈ π)
    (hpol_Q₀ : planePolarityLine iso hQ₀π = join (L := L) hAB) (hQ₀_not : Q₀ ∉ join (L := L) hAB)
    (hX : X ∈ join (L := L) hAB) (hXA : X ≠ A) (hXB : X ≠ B) : X ∉ planePolarityAbsSet iso ∧
      X ∉ planePolarityLine iso (Plane.join_mem ((mem_planePolarityAbsSet_iff iso).mp hA).1
        ((mem_planePolarityAbsSet_iff iso).mp hB).1 hAB X hX) ∧
      ∃ (hQ₀Y : Q₀ ≠ lineHarmonicReflection (L := L) hAB X),
        planePolarityLine iso (Plane.join_mem ((mem_planePolarityAbsSet_iff iso).mp hA).1
          ((mem_planePolarityAbsSet_iff iso).mp hB).1 hAB X hX) = join (L := L) hQ₀Y := by
  have hAπ := ((mem_planePolarityAbsSet_iff iso).mp hA).1
  have hBπ := ((mem_planePolarityAbsSet_iff iso).mp hB).1
  let q := join (L := L) hAB; have hqπ := Plane.join_mem hAπ hBπ hAB; have hXπ := hqπ X hX
  have hXn : X ∉ planePolarityAbsSet iso := fun hXabs ↦ hXB
    (eq_of_le2 (hle2 q hqπ) hAB hXA.symm (mem_join_left hAB) (mem_join_right hAB) hX hA hB hXabs)
  have hXx : X ∉ planePolarityLine iso hXπ :=
    fun h ↦ hXn ((mem_planePolarityAbsSet_of_mem hXπ).mpr h)
  let x := planePolarityLine iso hXπ; have hxπ := planePolarityLine_in_plane iso hXπ
  have hx_ne_q : x ≠ q := fun h ↦ hXx (by change X ∈ x; rw [h]; exact hX)
  let Y := meetPoint hx_ne_q (Plane.lines_meet hxπ hqπ)
  have hYx := meetPoint_mem_left hx_ne_q (Plane.lines_meet hxπ hqπ)
  have hYq := meetPoint_mem_right hx_ne_q (Plane.lines_meet hxπ hqπ)
  have hQ₀Y : Q₀ ≠ Y := fun h ↦ hQ₀_not (h ▸ hYq)
  have ha_ne_q : planePolarityLine iso hAπ ≠ q := fun h ↦ hAB (eq_of_mem_planePolarityLine_abs
    hpol hA hB (h.symm ▸ mem_join_right hAB)).symm
  have hAx : A ∉ x := fun hAx ↦ hXA (Configuration.PartialLinear.eq_of_ne_line ha_ne_q
    ((mem_planePolarityLine_comm hpol hXπ hAπ).mp hAx) ((mem_planePolarityAbsSet_of_mem hAπ).mp hA)
    hX (mem_join_left hAB))
  have hA'_q : planeHarmonicReflection hXπ hxπ hXx A ∈ q := by
    change planeHarmonicReflection hXπ hxπ hXx A ∈ join (L := L) hAB
    rw [← join_eq_of_mem hXA.symm (mem_join_left hAB) hX]
    exact planeHarmonicReflection_mem_join hXπ hxπ hXx hAπ hXA.symm
  have hA'_eq_B : planeHarmonicReflection hXπ hxπ hXx A = B := eq_of_le2 (hle2 q hqπ) hAB
    (planeHarmonicReflection_ne_self_of_not_mem hXπ hxπ hXx hAπ hXA.symm hAx).symm
    (mem_join_left hAB) (mem_join_right hAB) hA'_q hA hB ((hrefl X hXπ hXn hXx A hAπ).mpr hA)
  have hY_eq : Y = lineHarmonicReflection (L := L) hAB X :=
    (eq_lineHarmonicReflection_iff hAB hX).mpr ((isHarmonicSet_swap_pairs hAB hXA hXB).mpr
      (hA'_eq_B ▸ planeHarmonicReflection_isHarmonicSet hXπ hxπ hXx hAπ hXA.symm
        ((join_eq_of_mem hXA.symm (mem_join_left hAB) hX).symm ▸ hYq) hYx))
  have hQ₀Y' : Q₀ ≠ lineHarmonicReflection (L := L) hAB X := hY_eq ▸ hQ₀Y
  exact ⟨hXn, hXx, hQ₀Y', (join_eq_of_mem hQ₀Y
    ((mem_planePolarityLine_comm hpol hQ₀π hXπ).mp (hpol_Q₀.symm ▸ hX)) hYx).symm.trans
    (join_eq_of_mem hQ₀Y (mem_join_left hQ₀Y') (by rw [hY_eq]; exact mem_join_right hQ₀Y'))⟩

/-- **Von Staudt's characterization** (`HarmonicCurves.tex`, `vS_gives_HC`, lines 240–248). -/
theorem vS_gives_HC_of_three [NonFano P L] {π : Plane P L}
    (iso : PlanePolIso π) (hpol : Configuration.IsPolarity iso)
    (hrefl : ∀ (X : P) (hX : X ∈ π), X ∉ planePolarityAbsSet iso →
      ∀ (hXx : X ∉ planePolarityLine iso hX) (Y : P), Y ∈ π →
        (planeHarmonicReflection hX (planePolarityLine_in_plane iso hX) hXx Y ∈
          planePolarityAbsSet iso ↔ Y ∈ planePolarityAbsSet iso))
    (hle2 : ∀ l : L, LineInPlane l π → ∀ X₁ X₂ X₃ : P, X₁ ∈ l → X₂ ∈ l → X₃ ∈ l →
      X₁ ∈ planePolarityAbsSet iso → X₂ ∈ planePolarityAbsSet iso →
      X₃ ∈ planePolarityAbsSet iso → X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃)
    {A C₀ B : P} (hAC : A ≠ C₀) (hAB : A ≠ B) (hCB : C₀ ≠ B)
    (hA : A ∈ planePolarityAbsSet iso) (hC₀ : C₀ ∈ planePolarityAbsSet iso)
    (hB : B ∈ planePolarityAbsSet iso) :
    ∃ Q : Quadrangle π, Q.vA = A ∧ Q.vC = C₀ ∧ Q.vB = B ∧
      Q.tangentA = planePolarityLine iso ((mem_planePolarityAbsSet_iff iso).mp hA).1 ∧
      Q.tangentB = planePolarityLine iso ((mem_planePolarityAbsSet_iff iso).mp hB).1 ∧
      planePolarityAbsSet iso = harmonicCurve π Q := by
  have hAπ := ((mem_planePolarityAbsSet_iff iso).mp hA).1
  have hC₀π := ((mem_planePolarityAbsSet_iff iso).mp hC₀).1
  have hBπ := ((mem_planePolarityAbsSet_iff iso).mp hB).1
  have hnc : ¬ Collinear (L := L) A C₀ B := fun ⟨l, hAl, hC₀l, hBl⟩ ↦ hCB
    (eq_of_le2 (hle2 l ((join_eq_of_mem hAB hAl hBl) ▸ Plane.join_mem hAπ hBπ hAB))
      hAC hAB hAl hC₀l hBl hA hC₀ hB).symm
  let a := planePolarityLine iso hAπ; let b := planePolarityLine iso hBπ
  have haπ := planePolarityLine_in_plane iso hAπ; have hbπ := planePolarityLine_in_plane iso hBπ
  have hab : a ≠ b := fun h ↦ hAB (eq_of_mem_planePolarityLine_abs hpol hA hB
    (by change B ∈ a; rw [h]; exact (mem_planePolarityAbsSet_of_mem hBπ).mp hB)).symm
  let q := join (L := L) hAB; have hqπ := Plane.join_mem hAπ hBπ hAB
  let Q₀ := meetPoint hab (Plane.lines_meet haπ hbπ)
  have hQ₀a := meetPoint_mem_left hab (Plane.lines_meet haπ hbπ)
  have hQ₀b := meetPoint_mem_right hab (Plane.lines_meet haπ hbπ); have hQ₀π := haπ Q₀ hQ₀a
  have hpol_Q₀ : planePolarityLine iso hQ₀π = q := (join_eq_of_mem hAB
    ((mem_planePolarityLine_comm hpol hAπ hQ₀π).mp hQ₀a)
    ((mem_planePolarityLine_comm hpol hBπ hQ₀π).mp hQ₀b)).symm
  have hQ₀_not : Q₀ ∉ q := fun hQ₀q ↦ by
    have hQ₀abs := (mem_planePolarityAbsSet_of_mem hQ₀π).mpr (hpol_Q₀.symm ▸ hQ₀q)
    exact hAB ((eq_of_mem_planePolarityLine_abs hpol hA hQ₀abs hQ₀a).symm.trans
      (eq_of_mem_planePolarityLine_abs hpol hB hQ₀abs hQ₀b))
  obtain ⟨Q, hQA, hQC, hQB, _, hQta, hQtb, hQhc⟩ := quadrangle_of_aConstruction hAπ hC₀π hBπ hnc
    haπ hbπ ((mem_planePolarityAbsSet_of_mem hAπ).mp hA)
      ((mem_planePolarityAbsSet_of_mem hBπ).mp hB)
    hab hQ₀_not (fun h ↦ hAC (eq_of_mem_planePolarityLine_abs hpol hA hC₀ h).symm)
    (fun h ↦ hCB (eq_of_mem_planePolarityLine_abs hpol hB hC₀ h))
  refine ⟨Q, hQA, hQC, hQB, hQta, hQtb, ?_⟩; rw [hQhc]; ext Z; rw [mem_aConstruction_iff]
  constructor
  · intro hZ; by_cases hZA : Z = A; · exact Or.inl hZA
    by_cases hZB : Z = B; · exact Or.inr (Or.inl hZB)
    by_cases hZC : Z = C₀
    · rw [hZC]; exact (mem_aConstruction_iff π hAπ hC₀π hBπ hnc haπ hbπ hab hQ₀_not).mp
        (hQhc ▸ hQC ▸ vC_mem_harmonicCurve Q)
    right; right; have hZπ := ((mem_planePolarityAbsSet_iff iso).mp hZ).1
    let l := join (L := L) hZC; have hlπ := Plane.join_mem hZπ hC₀π hZC
    have hl_ne_q : l ≠ q := fun h ↦ not_mem_join_AC_of_not_collinear hnc
      (by dsimp only [l, q] at h; rw [← h]; exact mem_join_right hZC)
    let X := meetPoint hl_ne_q (Plane.lines_meet hlπ hqπ)
    have hXl := meetPoint_mem_left hl_ne_q (Plane.lines_meet hlπ hqπ)
    have hXq := meetPoint_mem_right hl_ne_q (Plane.lines_meet hlπ hqπ)
    have hXA : X ≠ A := fun h ↦ hAC (eq_of_le2 (hle2 l hlπ) hZC hZA
      (mem_join_left hZC) (mem_join_right hZC) (h ▸ hXl) hZ hC₀ hA)
    have hXB : X ≠ B := fun h ↦ hCB (eq_of_le2 (hle2 l hlπ) hZC hZB
      (mem_join_left hZC) (mem_join_right hZC) (h ▸ hXl) hZ hC₀ hB).symm
    obtain ⟨hXn, hXx, _, hx_eq⟩ := polarLine_join_eq_tangentMeet_reflection iso hpol hrefl hle2
      hAB hA hB hQ₀π hpol_Q₀ hQ₀_not hXq hXA hXB
    have hXπ := hqπ X hXq; have hxπ := planePolarityLine_in_plane iso hXπ
    have hC₀X : C₀ ≠ X := fun h ↦ hXn (by dsimp only [X] at h; exact h ▸ hC₀)
    have hC₀x : C₀ ∉ planePolarityLine iso hXπ := fun hC₀x ↦ hZC (eq_of_mem_planePolarityLine_abs
      hpol hC₀ hZ (((join_eq_of_mem hC₀X (mem_join_right hZC) hXl).symm.trans
        (join_eq_of_mem hC₀X ((mem_planePolarityAbsSet_of_mem hC₀π).mp hC₀)
          ((mem_planePolarityLine_comm hpol hXπ hC₀π).mp hC₀x))) ▸ mem_join_left hZC))
    let C' := planeHarmonicReflection hXπ hxπ hXx C₀; have hC'_l : C' ∈ l := by
      change C' ∈ join (L := L) hZC; rw [← join_eq_of_mem hC₀X (mem_join_right hZC) hXl]
      exact planeHarmonicReflection_mem_join hXπ hxπ hXx hC₀π hC₀X
    have hZ_eq : Z = C' := eq_of_le2 (hle2 l hlπ) (planeHarmonicReflection_ne_self_of_not_mem
      hXπ hxπ hXx hC₀π hC₀X hC₀x).symm (Ne.symm hZC) (mem_join_right hZC) hC'_l
      (mem_join_left hZC) hC₀ ((hrefl X hXπ hXn hXx C₀ hC₀π).mpr hC₀) hZ
    exact ⟨X, hXq, hXA, hXB, hZ_eq.trans
      (planeHarmonicReflection_mirror_congr hXπ hxπ hXx _ _ hx_eq C₀)⟩
  · rintro (rfl | rfl | ⟨X, hXq, hXA, hXB, rfl⟩); exacts [hA, hB, by
      obtain ⟨hXn, hXx, _, hx_eq⟩ := polarLine_join_eq_tangentMeet_reflection iso hpol hrefl hle2
        hAB hA hB hQ₀π hpol_Q₀ hQ₀_not hXq hXA hXB
      have hXπ := hqπ X hXq; rw [planeHarmonicReflection_mirror_congr hXπ _ _
        (planePolarityLine_in_plane iso hXπ) hXx hx_eq.symm C₀]
      exact (hrefl X hXπ hXn hXx C₀ hC₀π).mpr hC₀]

/-- **Lemma `vS_gives_HC`** (`HarmonicCurves.tex`, lines 240–242). -/
theorem vS_gives_HC [NonFano P L] {π : Plane P L}
    (iso : PlanePolIso π) (hpol : Configuration.IsPolarity iso)
    (hrefl : ∀ (X : P) (hX : X ∈ π), X ∉ planePolarityAbsSet iso →
      ∀ (hXx : X ∉ planePolarityLine iso hX) (Y : P), Y ∈ π →
        (planeHarmonicReflection hX (planePolarityLine_in_plane iso hX) hXx Y ∈
          planePolarityAbsSet iso ↔ Y ∈ planePolarityAbsSet iso))
    (hle2 : ∀ l : L, LineInPlane l π → ∀ X₁ X₂ X₃ : P, X₁ ∈ l → X₂ ∈ l → X₃ ∈ l →
      X₁ ∈ planePolarityAbsSet iso → X₂ ∈ planePolarityAbsSet iso →
      X₃ ∈ planePolarityAbsSet iso → X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃)
    (hthree : ∃ A B C₀ : P, A ≠ B ∧ A ≠ C₀ ∧ B ≠ C₀ ∧
      A ∈ planePolarityAbsSet iso ∧ B ∈ planePolarityAbsSet iso ∧ C₀ ∈ planePolarityAbsSet iso) :
    ∃ Q : Quadrangle π, planePolarityAbsSet iso = harmonicCurve π Q :=
  let ⟨_, _, _, hAB, hAC, hBC, hA, hB, hC₀⟩ := hthree
  ⟨_, (vS_gives_HC_of_three iso hpol hrefl hle2 hAC hAB hBC.symm hA hC₀ hB).choose_spec.2.2.2.2.2⟩

end VonStaudtGivesHC

section RuledSurfaceSectionPolarity

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

section NonFanoEquipal

variable [NonFano P L] [EquipalAxiom P L]

/-- The 3D pole of a non-tangent plane `π` lies outside `π`. -/
lemma polarPoint3D_not_mem_plane_of_not_isTangentPlane (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) : polarPoint3D S π ∉ π := by
  have h := not_mem_polarPlane3D_of_not_mem S (polarPoint3D_not_mem_of_not_isTangentPlane S hπ)
  rwa [polarPlane3D_polarPoint3D] at h

/-- For `X ∈ π` on a non-tangent plane `π`, `polarPlane3D S X ≠ π`. -/
lemma polarPlane3D_ne_of_mem_nonTangent (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {X : P} (hX : X ∈ π) : polarPlane3D S X ≠ π := fun heq ↦
  polarPlane3D_ne_of_ne S
    (fun h ↦ polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ (by rw [← h]; exact hX))
    (heq.trans (polarPlane3D_polarPoint3D S π).symm)

/-- The 3D pole of a non-tangent plane `π` does not lie on any line in `π`. -/
lemma polarPoint3D_not_mem_line_of_lineInPlane (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {l : L} (hl : LineInPlane l π) : polarPoint3D S π ∉ l :=
  fun h ↦ polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ (hl _ h)

/-- Polar line in `π` of `X ∈ π` via the 3D polarity of `S` (`HarmonicCurves.tex`, line 427). -/
noncomputable def sectionPolarLine (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {X : P} (hX : X ∈ π) : L :=
  planeMeetLine (polarPlane3D_ne_of_mem_nonTangent S hπ hX)

/-- Definitional unfolding of `sectionPolarLine`. -/
lemma sectionPolarLine_def (S : RuledSurface P L) {π : Plane P L} (hπ : ¬ isTangentPlane S π)
    {X : P} (hX : X ∈ π) :
    sectionPolarLine S hπ hX = planeMeetLine (polarPlane3D_ne_of_mem_nonTangent S hπ hX) :=
  by unfold sectionPolarLine; rfl

/-- `sectionPolarLine S hπ hX` lies in `π`. -/
lemma sectionPolarLine_in_plane (S : RuledSurface P L) {π : Plane P L} (hπ : ¬ isTangentPlane S π)
    {X : P} (hX : X ∈ π) : LineInPlane (sectionPolarLine S hπ hX) π :=
  planeMeetLine_lineInPlane_right (polarPlane3D_ne_of_mem_nonTangent S hπ hX)

/-- Point membership in `sectionPolarLine S hπ hX`. -/
@[simp] lemma mem_sectionPolarLine_iff (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {X Y : P} (hX : X ∈ π) :
    Y ∈ sectionPolarLine S hπ hX ↔ Y ∈ polarPlane3D S X ∧ Y ∈ π :=
  mem_planeMeetLine_iff (polarPlane3D_ne_of_mem_nonTangent S hπ hX)

/-- Polar point in `π` of `l ⊂ π` via the 3D polarity of `S` (`HarmonicCurves.tex`, line 427). -/
noncomputable def sectionPolarPoint (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {l : L} (hl : LineInPlane l π) : P :=
  polarPoint3D S (planeOfLinePoint l (polarPoint3D_not_mem_line_of_lineInPlane S hπ hl))

/-- Definitional unfolding of `sectionPolarPoint`. -/
lemma sectionPolarPoint_def (S : RuledSurface P L) {π : Plane P L} (hπ : ¬ isTangentPlane S π)
    {l : L} (hl : LineInPlane l π) :
    sectionPolarPoint S hπ hl = polarPoint3D S (planeOfLinePoint l
      (polarPoint3D_not_mem_line_of_lineInPlane S hπ hl)) := by unfold sectionPolarPoint; rfl

/-- `sectionPolarPoint S hπ hl` lies in `π`. -/
lemma sectionPolarPoint_mem_plane (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {l : L} (hl : LineInPlane l π) :
    sectionPolarPoint S hπ hl ∈ π := by
  have h : polarPoint3D S π ∈ polarPlane3D S (sectionPolarPoint S hπ hl) := by
    rw [sectionPolarPoint_def, polarPlane3D_polarPoint3D]; exact point_mem_planeOfLinePoint l _
  simpa only [mem_polarPlane3D_comm, polarPlane3D_polarPoint3D] using h

/-- Applying `sectionPolarPoint` to `sectionPolarLine` recovers `X`. -/
@[simp] lemma sectionPolarPoint_sectionPolarLine (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {X : P} (hX : X ∈ π) :
    sectionPolarPoint S hπ (sectionPolarLine_in_plane S hπ hX) = X := by
  rw [sectionPolarPoint_def]; have hP₀ : polarPoint3D S π ∈ polarPlane3D S X := by
    rw [mem_polarPlane3D_comm, polarPlane3D_polarPoint3D]; exact hX
  have hpl : planeOfLinePoint (sectionPolarLine S hπ hX)
      (polarPoint3D_not_mem_line_of_lineInPlane S hπ (sectionPolarLine_in_plane S hπ hX)) =
      polarPlane3D S X := (Plane.eq_of_line_point (planeMeetLine_lineInPlane_left _) hP₀ _).symm
  rw [hpl, polarPoint3D_polarPlane3D]

/-- Applying `sectionPolarLine` to `sectionPolarPoint` recovers `l`. -/
@[simp] lemma sectionPolarLine_sectionPolarPoint (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {l : L} (hl : LineInPlane l π) :
    sectionPolarLine S hπ (sectionPolarPoint_mem_plane S hπ hl) = l := by
  symm; rw [sectionPolarLine_def, eq_planeMeetLine_iff]; intro x
  rw [sectionPolarPoint_def, polarPlane3D_polarPoint3D]
  have hP₀l := polarPoint3D_not_mem_line_of_lineInPlane S hπ hl
  have hpl_ne : planeOfLinePoint l hP₀l ≠ π := fun h ↦ by
    have hm := point_mem_planeOfLinePoint l hP₀l; rw [h] at hm
    exact polarPoint3D_not_mem_plane_of_not_isTangentPlane S hπ hm
  refine ⟨fun hx ↦ ⟨lineInPlane_planeOfLinePoint l hP₀l x hx, hl x hx⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  by_contra hxl
  exact hpl_ne ((Plane.eq_of_line_point (lineInPlane_planeOfLinePoint l hP₀l) hx1 hxl).trans
    (Plane.eq_of_line_point hl hx2 hxl).symm)

/-- Planar polarity on non-tangent `π` from 3D polarity of `S` (`HarmonicCurves.tex`, l. 427). -/
noncomputable def ruledSurfaceSectionPolarityIso (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) : PlanePolIso π where
  pointEquiv := {
    toFun := fun p ↦ Configuration.Dual.toDual
      ⟨sectionPolarLine S hπ p.2, sectionPolarLine_in_plane S hπ p.2⟩
    invFun := fun m ↦ ⟨sectionPolarPoint S hπ (Configuration.Dual.ofDual m).2,
      sectionPolarPoint_mem_plane S hπ (Configuration.Dual.ofDual m).2⟩
    left_inv := fun p ↦ Subtype.ext (sectionPolarPoint_sectionPolarLine S hπ p.2)
    right_inv := fun m ↦ Configuration.Dual.ofDual.injective (by
      rw [Configuration.Dual.ofDual_toDual]; exact Subtype.ext
        (sectionPolarLine_sectionPolarPoint S hπ (Configuration.Dual.ofDual m).2)) }
  lineEquiv := {
    toFun := fun m ↦ Configuration.Dual.toDual
      ⟨sectionPolarPoint S hπ m.2, sectionPolarPoint_mem_plane S hπ m.2⟩
    invFun := fun p ↦ ⟨sectionPolarLine S hπ (Configuration.Dual.ofDual p).2,
      sectionPolarLine_in_plane S hπ (Configuration.Dual.ofDual p).2⟩
    left_inv := fun m ↦ Subtype.ext (sectionPolarLine_sectionPolarPoint S hπ m.2)
    right_inv := fun p ↦ Configuration.Dual.ofDual.injective (by
      rw [Configuration.Dual.ofDual_toDual]; exact Subtype.ext
        (sectionPolarPoint_sectionPolarLine S hπ (Configuration.Dual.ofDual p).2)) }
  mem_iff' := by
    intro p m; change sectionPolarPoint S hπ m.2 ∈ sectionPolarLine S hπ p.2 ↔ p.1 ∈ m.1
    rw [mem_sectionPolarLine_iff, and_iff_left (sectionPolarPoint_mem_plane S hπ m.2),
      mem_polarPlane3D_comm]
    have h := mem_sectionPolarLine_iff S hπ (sectionPolarPoint_mem_plane S hπ m.2) (Y := p.1)
    rw [sectionPolarLine_sectionPolarPoint S hπ m.2] at h
    exact (and_iff_left p.2).symm.trans h.symm

@[simp] lemma ruledSurfaceSectionPolarityIso_pointEquiv_apply (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) (p : PlanePoint π) :
    (ruledSurfaceSectionPolarityIso S hπ).pointEquiv p = Configuration.Dual.toDual
      ⟨sectionPolarLine S hπ p.2, sectionPolarLine_in_plane S hπ p.2⟩ :=
  by unfold ruledSurfaceSectionPolarityIso; rfl

@[simp] lemma ruledSurfaceSectionPolarityIso_lineEquiv_apply (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) (m : PlaneLine π) :
    (ruledSurfaceSectionPolarityIso S hπ).lineEquiv m = Configuration.Dual.toDual
      ⟨sectionPolarPoint S hπ m.2, sectionPolarPoint_mem_plane S hπ m.2⟩ :=
  by unfold ruledSurfaceSectionPolarityIso; rfl

@[simp] lemma planePolarityLine_ruledSurfaceSectionPolarityIso (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) {X : P} (hX : X ∈ π) :
    planePolarityLine (ruledSurfaceSectionPolarityIso S hπ) hX = sectionPolarLine S hπ hX :=
  by unfold planePolarityLine ruledSurfaceSectionPolarityIso; rfl

@[simp] lemma planePolarityPoint_ruledSurfaceSectionPolarityIso (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) {l : L} (hl : LineInPlane l π) :
    planePolarityPoint (ruledSurfaceSectionPolarityIso S hπ) hl = sectionPolarPoint S hπ hl :=
  by unfold planePolarityPoint ruledSurfaceSectionPolarityIso; rfl

/-- `ruledSurfaceSectionPolarityIso S hπ` is a polarity of `π`. -/
theorem isPolarity_ruledSurfaceSectionPolarityIso (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) : Configuration.IsPolarity (ruledSurfaceSectionPolarityIso S hπ) :=
  Configuration.isPolarity_iff.mpr fun p ↦ Subtype.ext (by
    change sectionPolarPoint S hπ (sectionPolarLine_in_plane S hπ p.2) = p.1
    exact sectionPolarPoint_sectionPolarLine S hπ p.2)

/-- A point `p : PlanePoint π` is absolute for `ruledSurfaceSectionPolarityIso S hπ` iff `p ∈ S`. -/
theorem isAbsolutePoint_ruledSurfaceSectionPolarityIso_iff (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) (p : PlanePoint π) :
    Configuration.IsAbsolutePoint (ruledSurfaceSectionPolarityIso S hπ) p ↔ (p : P) ∈ S := by
  rw [Configuration.isAbsolutePoint_iff, ruledSurfaceSectionPolarityIso_pointEquiv_apply,
    Configuration.Dual.ofDual_toDual]
  change p.1 ∈ sectionPolarLine S hπ p.2 ↔ p.1 ∈ S
  rw [mem_sectionPolarLine_iff, and_iff_left p.2, mem_polarPlane3D_self_iff]

/-- The absolute point set of `ruledSurfaceSectionPolarityIso S hπ` is `S.carrier ∩ π.carrier`. -/
@[simp] lemma planePolarityAbsSet_ruledSurfaceSectionPolarityIso (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) :
    planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ) = S.carrier ∩ π.carrier := by
  ext X; simp only [mem_planePolarityAbsSet_iff, isAbsolutePoint_ruledSurfaceSectionPolarityIso_iff,
    Set.mem_inter_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

/-- For `X ∈ S ∩ π`, `sectionPolarLine S hπ hX` is `tangentPlane S hXS ∧ π`. -/
theorem sectionPolarLine_of_mem_ruledSurface (S : RuledSurface P L) {π : Plane P L}
    (hπ : ¬ isTangentPlane S π) {X : P} (hXπ : X ∈ π) (hXS : X ∈ S) :
    sectionPolarLine S hπ hXπ =
      planeMeetLine (show tangentPlane S hXS ≠ π from fun h ↦ hπ ⟨X, hXS, h.symm⟩) := by
  rw [sectionPolarLine_def, eq_planeMeetLine_iff]; intro Y
  rw [mem_planeMeetLine_iff, polarPlane3D_of_mem S hXS]

/-- Harmonic-reflection invariance for `S.carrier ∩ π.carrier` (`HarmonicCurves.tex`, 429–430). -/
theorem planeHarmonicReflection_mem_ruledSurface_section_iff (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) {X : P} (hXπ : X ∈ π)
    (hXn : X ∉ S.carrier ∩ π.carrier) (hXx : X ∉ sectionPolarLine S hπ hXπ)
    {Y : P} (hYπ : Y ∈ π) :
    planeHarmonicReflection hXπ (sectionPolarLine_in_plane S hπ hXπ) hXx Y ∈
      S.carrier ∩ π.carrier ↔ Y ∈ S.carrier ∩ π.carrier := by
  have hXS : X ∉ S := fun h ↦ hXn ⟨h, hXπ⟩; have hXμ := not_mem_polarPlane3D_of_not_mem S hXS
  have hπμ := (polarPlane3D_ne_of_mem_nonTangent S hπ hXπ).symm
  have hline : sectionPolarLine S hπ hXπ = planeMeetLine hπμ :=
    (eq_planeMeetLine_iff hπμ).mpr fun Z ↦ (mem_sectionPolarLine_iff S hπ hXπ).trans and_comm
  have hrefl_eq : planeHarmonicReflection hXπ (sectionPolarLine_in_plane S hπ hXπ) hXx Y =
      spaceHarmonicReflection hXμ Y :=
    (planeHarmonicReflection_mirror_congr hXπ (sectionPolarLine_in_plane S hπ hXπ) hXx
      (planeMeetLine_lineInPlane_left hπμ) _ hline Y).trans
      (spaceHarmonicReflection_restrict_plane hXμ hXπ hπμ hYπ).symm
  change (planeHarmonicReflection hXπ _ hXx Y ∈ S ∧ planeHarmonicReflection hXπ _ hXx Y ∈ π) ↔
    (Y ∈ S ∧ Y ∈ π)
  rw [and_iff_left (planeHarmonicReflection_mem_plane hXπ _ hXx hYπ), and_iff_left hYπ, hrefl_eq]
  exact spaceHarmonicReflection_mem_ruledSurface_iff S hXS hXμ Y

end NonFanoEquipal

/-- Every line in a non-tangent plane `π` meets `S.carrier ∩ π.carrier` in at most two points. -/
theorem ruledSurface_section_line_inter_le_two [EquipalAxiom P L] (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) {l : L} (hl : LineInPlane l π)
    {X₁ X₂ X₃ : P} (h1 : X₁ ∈ l) (h2 : X₂ ∈ l) (h3 : X₃ ∈ l)
    (h1S : X₁ ∈ S.carrier ∩ π.carrier) (h2S : X₂ ∈ S.carrier ∩ π.carrier)
    (h3S : X₃ ∈ S.carrier ∩ π.carrier) : X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃ := by
  by_contra h; push Not at h; exact not_lineInPlane_ruling_of_not_isTangentPlane hπ
    (line_mem_ruling_of_three_points h.1 h.2.1 h.2.2 h1S.1 h2S.1 h3S.1 h1 h2 h3) hl

/-- Any non-tangent plane `π` meets `S` in at least three distinct points. -/
theorem ruledSurface_section_exists_three_points [EquipalAxiom P L] (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) :
    ∃ A B C₀ : P, A ≠ B ∧ A ≠ C₀ ∧ B ≠ C₀ ∧
      A ∈ S.carrier ∩ π.carrier ∧ B ∈ S.carrier ∩ π.carrier ∧ C₀ ∈ S.carrier ∩ π.carrier := by
  obtain ⟨a, b, c, hgp, ha, hb, hc, _⟩ := S.exists_gen₁
  have ha' := not_lineInPlane_ruling_of_not_isTangentPlane hπ (Or.inl ha)
  have hb' := not_lineInPlane_ruling_of_not_isTangentPlane hπ (Or.inl hb)
  have hc' := not_lineInPlane_ruling_of_not_isTangentPlane hπ (Or.inl hc)
  exact ⟨planeMeetPoint ha', planeMeetPoint hb', planeMeetPoint hc',
    fun h ↦ hgp.1 _ ⟨planeMeetPoint_mem_line ha', h ▸ planeMeetPoint_mem_line hb'⟩,
    fun h ↦ hgp.2.1 _ ⟨planeMeetPoint_mem_line ha', h ▸ planeMeetPoint_mem_line hc'⟩,
    fun h ↦ hgp.2.2 _ ⟨planeMeetPoint_mem_line hb', h ▸ planeMeetPoint_mem_line hc'⟩,
    ⟨⟨a, ha, planeMeetPoint_mem_line ha'⟩, planeMeetPoint_mem_plane ha'⟩,
    ⟨⟨b, hb, planeMeetPoint_mem_line hb'⟩, planeMeetPoint_mem_plane hb'⟩,
    ⟨⟨c, hc, planeMeetPoint_mem_line hc'⟩, planeMeetPoint_mem_plane hc'⟩⟩

private lemma ruledSurfaceSection_vS_refl [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) (X : P) (hX : X ∈ π)
    (hXn : X ∉ planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ))
    (hXx : X ∉ planePolarityLine (ruledSurfaceSectionPolarityIso S hπ) hX) (Y : P) (hY : Y ∈ π) :
    planeHarmonicReflection hX (planePolarityLine_in_plane (ruledSurfaceSectionPolarityIso S hπ) hX)
      hXx Y ∈ planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ) ↔
    Y ∈ planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ) := by
  rw [planePolarityAbsSet_ruledSurfaceSectionPolarityIso] at hXn ⊢
  exact planeHarmonicReflection_mem_ruledSurface_section_iff S hπ hX hXn
    (by rwa [planePolarityLine_ruledSurfaceSectionPolarityIso] at hXx) hY
private lemma ruledSurfaceSection_vS_le2 [NonFano P L] [EquipalAxiom P L] (S : RuledSurface P L)
    {π : Plane P L} (hπ : ¬ isTangentPlane S π) (l : L) (hl : LineInPlane l π) (X₁ X₂ X₃ : P)
    (h1 : X₁ ∈ l) (h2 : X₂ ∈ l) (h3 : X₃ ∈ l)
    (h1a : X₁ ∈ planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ))
    (h2a : X₂ ∈ planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ))
    (h3a : X₃ ∈ planePolarityAbsSet (ruledSurfaceSectionPolarityIso S hπ)) :
    X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃ := by
  rw [planePolarityAbsSet_ruledSurfaceSectionPolarityIso] at h1a h2a h3a
  exact ruledSurface_section_line_inter_le_two S hπ hl h1 h2 h3 h1a h2a h3a

/-- Non-tangent plane sections of doubly-ruled surfaces are harmonic curves. -/
theorem ruledSurface_section_is_harmonicCurve [NonFano P L] [EquipalAxiom P L]
    (S : RuledSurface P L) {π : Plane P L} (hπ : ¬ isTangentPlane S π) :
    ∃ Q : Quadrangle π, S.carrier ∩ π.carrier = harmonicCurve π Q := by
  have habs := planePolarityAbsSet_ruledSurfaceSectionPolarityIso S hπ
  have hres := vS_gives_HC (ruledSurfaceSectionPolarityIso S hπ)
    (isPolarity_ruledSurfaceSectionPolarityIso S hπ) (ruledSurfaceSection_vS_refl S hπ)
    (ruledSurfaceSection_vS_le2 S hπ) (habs ▸ ruledSurface_section_exists_three_points S hπ)
  rwa [habs] at hres

end RuledSurfaceSectionPolarity

section DandelinLift

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma eq_planeMeetLine_of_lineInPlane {α π : Plane P L} (hne : α ≠ π) {l : L}
    (hlα : LineInPlane l α) (hlπ : LineInPlane l π) : l = planeMeetLine hne :=
  (eq_planeMeetLine_iff hne).mpr fun Y ↦ ⟨fun hY ↦ ⟨hlα Y hY, hlπ Y hY⟩, fun ⟨h1, h2⟩ ↦ by
    by_contra hYl
    exact hne ((Plane.eq_of_line_point hlα h1 hYl).trans (Plane.eq_of_line_point hlπ h2 hYl).symm)⟩
private lemma not_mem_join_of_not_mem_plane {π : Plane P L} {C V S : P} (hS : S ∉ π)
    (hCπ : C ∈ π) (hVπ : V ∈ π) (hCV : C ≠ V) (hSV : S ≠ V) : C ∉ join (L := L) hSV := fun h ↦
  hS (Plane.join_mem hCπ hVπ hCV S
    ((join_eq_of_mem hCV h (mem_join_right hSV)) ▸ mem_join_left hSV))
private lemma dandelin_gen_skew {π : Plane P L} {A B Q₀ S₀ S₀' : P}
    (hAB : A ≠ B) (hQ₀_not : Q₀ ∉ join (L := L) hAB) (hS₀'A : S₀' ≠ A) (hS₀B : S₀ ≠ B)
    (hS₀S₀' : S₀ ≠ S₀') (hS₀_not : S₀ ∉ π) (hAπ : A ∈ π) (hBπ : B ∈ π) (hQ₀π : Q₀ ∈ π)
    (hQ₀_mem : Q₀ ∈ join (L := L) hS₀S₀') :
    GeneratingPair (P := P) (join (L := L) hS₀'A) (join (L := L) hS₀B) := fun X ⟨hX1, hX2⟩ ↦ by
  have hne : join (L := L) hS₀'A ≠ join (L := L) hS₀B := fun h ↦
    not_mem_join_of_not_mem_plane hS₀_not hAπ hBπ hAB hS₀B (h ▸ mem_join_right hS₀'A)
  have hr₁μ := left_lineInPlane_planeOfIntersectingLines hne ⟨X, hX1, hX2⟩
  have hr₂μ := right_lineInPlane_planeOfIntersectingLines hne ⟨X, hX1, hX2⟩
  have hμ_ne_π : planeOfIntersectingLines hne ⟨X, hX1, hX2⟩ ≠ π :=
    fun h ↦ hS₀_not (h ▸ hr₂μ S₀ (mem_join_left hS₀B))
  have hq_eq := eq_planeMeetLine_of_lineInPlane hμ_ne_π (Plane.join_mem
    (hr₁μ A (mem_join_right hS₀'A)) (hr₂μ B (mem_join_right hS₀B)) hAB) (Plane.join_mem hAπ hBπ hAB)
  exact hQ₀_not (hq_eq ▸ (mem_planeMeetLine_iff hμ_ne_π).mpr ⟨Plane.join_mem
    (hr₂μ S₀ (mem_join_left hS₀B)) (hr₁μ S₀' (mem_join_left hS₀'A)) hS₀S₀' Q₀ hQ₀_mem, hQ₀π⟩)
private lemma dandelin_third_skew {π : Plane P L} {A C B P₀ Q₀ S₀ S₀' : P}
    (hnc : ¬ Collinear (L := L) A C B) (hAπ : A ∈ π) (hCπ : C ∈ π) (hBπ : B ∈ π)
    (hQ₀π : Q₀ ∈ π) (hS₀π : S₀ ∉ π) (hS₀'π : S₀' ∉ π) (hS₀'A : S₀' ≠ A) (hS₀A : S₀ ≠ A)
    (hS₀'B : S₀' ≠ B) (hP₀Q₀ : P₀ ≠ Q₀) (hS₀_l₀ : S₀ ∈ join (L := L) hP₀Q₀)
    (hS₀'_l₀ : S₀' ∈ join (L := L) hP₀Q₀) (hQ₀A : Q₀ ≠ A) (hCa : C ∉ join (L := L) hQ₀A)
    (hgen_b : GeneratingPair (P := P) (join (L := L) hS₀A) (join (L := L) hS₀'B))
    (hCb₁ : C ∉ join (L := L) hS₀A) (hCb₂ : C ∉ join (L := L) hS₀'B) :
    GeneratingPair (P := P) (join (L := L) hS₀'A) (uniqueTransversal hgen_b hCb₁ hCb₂) := by
  let r₃ := uniqueTransversal hgen_b hCb₁ hCb₂; intro X ⟨hXr₁, hXr₃⟩
  obtain ⟨U₁, hU₁r₃, hU₁b₁⟩ := uniqueTransversal_linesMeet_left hgen_b hCb₁ hCb₂
  obtain ⟨U₂, hU₂r₃, hU₂b₂⟩ := uniqueTransversal_linesMeet_right hgen_b hCb₁ hCb₂
  have hCr₃ : C ∈ r₃ := mem_uniqueTransversal_self hgen_b hCb₁ hCb₂; by_cases hXA : X = A
  · have hr₃π : LineInPlane r₃ π := (join_eq_of_mem (ne_of_not_collinear hnc).1
      (hXA ▸ hXr₃) hCr₃).symm ▸ Plane.join_mem hAπ hCπ _
    have hU₂B : U₂ = B := by_contra fun h ↦ hS₀'π (Plane.join_mem (hr₃π U₂ hU₂r₃) hBπ h S₀'
      ((join_eq_of_mem h hU₂b₂ (mem_join_right hS₀'B)).symm ▸ mem_join_left hS₀'B))
    exact hnc ⟨r₃, hXA ▸ hXr₃, hCr₃, hU₂B ▸ hU₂r₃⟩
  · have hS₀S₀' : S₀ ≠ S₀' := fun heq ↦
      hgen_b S₀ ⟨mem_join_left hS₀A, by rw [heq]; exact mem_join_left hS₀'B⟩
    have hb₁_ne_r₁ : join (L := L) hS₀A ≠ join (L := L) hS₀'A := fun h ↦
      not_mem_join_of_not_mem_plane hS₀π hQ₀π hAπ hQ₀A hS₀A ((join_eq_of_mem hS₀S₀'
        (mem_join_left hS₀A) (h ▸ mem_join_left hS₀'A)) ▸
        (join_eq_of_mem hS₀S₀' hS₀_l₀ hS₀'_l₀).symm ▸ mem_join_right hP₀Q₀)
    have hmem : LinesMeet (P := P) (join (L := L) hS₀A) (join (L := L) hS₀'A) :=
      ⟨A, mem_join_right hS₀A, mem_join_right hS₀'A⟩
    have hb₁α := left_lineInPlane_planeOfIntersectingLines hb₁_ne_r₁ hmem
    have hr₁α := right_lineInPlane_planeOfIntersectingLines hb₁_ne_r₁ hmem
    have hXU₁ : X ≠ U₁ := fun h ↦ hXA (Configuration.PartialLinear.eq_of_ne_line hb₁_ne_r₁
      (h ▸ hU₁b₁) (mem_join_right hS₀A) hXr₁ (mem_join_right hS₀'A))
    have hXr₃' : X ∈ r₃ := hXr₃; have hU₁r₃' : U₁ ∈ r₃ := hU₁r₃
    have hr₃α : LineInPlane r₃ (planeOfIntersectingLines hb₁_ne_r₁ hmem) :=
      (join_eq_of_mem hXU₁ hXr₃' hU₁r₃') ▸ Plane.join_mem (hr₁α X hXr₁) (hb₁α U₁ hU₁b₁) hXU₁
    have hα_ne_π : planeOfIntersectingLines hb₁_ne_r₁ hmem ≠ π :=
      fun h ↦ hS₀π (h ▸ hb₁α S₀ (mem_join_left hS₀A))
    have hQ₀α := Plane.join_mem (hb₁α S₀ (mem_join_left hS₀A)) (hr₁α S₀' (mem_join_left hS₀'A))
      hS₀S₀' Q₀ ((join_eq_of_mem hS₀S₀' hS₀_l₀ hS₀'_l₀).symm ▸ mem_join_right hP₀Q₀)
    exact hCa (eq_planeMeetLine_of_lineInPlane hα_ne_π (Plane.join_mem hQ₀α
      (hr₁α A (mem_join_right hS₀'A)) hQ₀A) (Plane.join_mem hQ₀π hAπ hQ₀A) ▸
      (mem_planeMeetLine_iff hα_ne_π).mpr ⟨hr₃α C hCr₃, hCπ⟩)
private lemma spaceHarmonicReflectionLine_join_eq {π : Plane P L} {P₀ U V U' V' : P}
    (hP₀ : P₀ ∉ π) (hUV : U ≠ V) (hU'V' : U' ≠ V')
    (hU : spaceHarmonicReflection hP₀ U = U') (hV : spaceHarmonicReflection hP₀ V = V') :
    spaceHarmonicReflectionLine hP₀ (join hUV) = join hU'V' := by
  have hU' := hU ▸ spaceHarmonicReflection_involutive hP₀ U
  have hV' := hV ▸ spaceHarmonicReflection_involutive hP₀ V
  symm; refine (eq_spaceHarmonicReflectionLine_iff hP₀).mpr fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨_, h1, h2, h3⟩ := spaceHarmonicReflection_collinear hP₀
      ⟨join hUV, mem_join_left hUV, mem_join_right hUV, hX⟩
    exact mem_join_of_mem hU'V' (hU ▸ h1) (hV ▸ h2) h3
  · obtain ⟨_, h1, h2, h3⟩ := spaceHarmonicReflection_collinear hP₀
      ⟨join hU'V', mem_join_left hU'V', mem_join_right hU'V', hX⟩
    rw [hU'] at h1; rw [hV'] at h2; rw [spaceHarmonicReflection_involutive] at h3
    exact mem_join_of_mem hUV h1 h2 h3
private lemma dandelin_vertex_tangent [EquipalAxiom P L] (S : RuledSurface P L)
    {V S₁ S₂ P₀ Q₀ : P} (hS₁V : S₁ ≠ V) (hS₂V : S₂ ≠ V) (hS₁S₂ : S₁ ≠ S₂) (hP₀Q₀ : P₀ ≠ Q₀)
    (hQ₀V : Q₀ ≠ V) (hS₁_l₀ : S₁ ∈ join (L := L) hP₀Q₀) (hS₂_l₀ : S₂ ∈ join (L := L) hP₀Q₀)
    (hr : join (L := L) hS₁V ∈ S.ruling₁) (hb : join (L := L) hS₂V ∈ S.ruling₂) :
    ∃ hVS : V ∈ S, P₀ ∈ tangentPlane S hVS ∧
      LineInPlane (join (L := L) hQ₀V) (tangentPlane S hVS) := by
  have hVS : V ∈ S := ⟨join (L := L) hS₁V, hr, mem_join_right hS₁V⟩
  have hr_eq := (existsUnique_ruling₁_through_point S hVS).unique
    ⟨S.rule₁_mem_ruling₁ hVS, S.mem_rule₁ hVS⟩ ⟨hr, mem_join_right hS₁V⟩
  have hb_eq := (existsUnique_ruling₂_through_point S hVS).unique
    ⟨S.rule₂_mem_ruling₂ hVS, S.mem_rule₂ hVS⟩ ⟨hb, mem_join_right hS₂V⟩
  have hl₀_tan := join_eq_of_mem hS₁S₂ hS₁_l₀ hS₂_l₀ ▸ Plane.join_mem
    ((hr_eq ▸ rule₁_lineInPlane_tangentPlane S hVS) S₁ (mem_join_left hS₁V))
    ((hb_eq ▸ rule₂_lineInPlane_tangentPlane S hVS) S₂ (mem_join_left hS₂V)) hS₁S₂
  exact ⟨hVS, hl₀_tan P₀ (mem_join_left hP₀Q₀),
    Plane.join_mem (hl₀_tan Q₀ (mem_join_right hP₀Q₀)) (point_mem_tangentPlane S hVS) hQ₀V⟩
private lemma uniqueTransversal_swap {a b : L} (hgp : GeneratingPair (P := P) a b) {C : P}
    (hCa : C ∉ a) (hCb : C ∉ b) :
    uniqueTransversal hgp hCa hCb = uniqueTransversal hgp.symm hCb hCa :=
  (existsUnique_transversal hgp.symm hCb hCa).unique
    ⟨mem_uniqueTransversal_self hgp hCa hCb, uniqueTransversal_linesMeet_right hgp hCa hCb,
      uniqueTransversal_linesMeet_left hgp hCa hCb⟩
    ⟨mem_uniqueTransversal_self hgp.symm hCb hCa, uniqueTransversal_linesMeet_left hgp.symm hCb
      hCa, uniqueTransversal_linesMeet_right hgp.symm hCb hCa⟩

/-- **Dandelin lift of a harmonic curve** (`HarmonicCurves.tex`, lines 399–433). -/
theorem exists_ruledSurface_section_eq_harmonicCurve [NonFano P L] [EquipalAxiom P L]
    {π : Plane P L} (Q : Quadrangle π) :
    ∃ (S : RuledSurface P L) (P₀ : P), P₀ ∉ π ∧ P₀ ∉ S ∧ polarPlane3D S P₀ = π ∧
      ¬ isTangentPlane S π ∧ S.carrier ∩ π.carrier = harmonicCurve π Q := by
  let A := Q.vA; let C := Q.vC; let B := Q.vB; let Q₀ := Q.tangentMeetAB
  have hAπ := Q.vA_mem; have hCπ := Q.vC_mem; have hBπ := Q.vB_mem
  have hQ₀π := Q.tangentMeetAB_mem_plane; have hnc := Q.generalPosition.1
  have hAB := Q.vA_ne_vB; have hAC := Q.vA_ne_vC; have hCB := Q.vC_ne_vB
  obtain ⟨P₀, hP₀π⟩ := exists_point_not_mem_plane π
  have hP₀Q₀ : P₀ ≠ Q₀ := fun h ↦ hP₀π (h ▸ hQ₀π); let l₀ := join (L := L) hP₀Q₀
  obtain ⟨S₀, hS₀_l₀, hS₀P₀, hS₀Q₀⟩ := exists_third_point_on_line (P := P) l₀ P₀ Q₀
  have hS₀π : S₀ ∉ π := fun hS₀ ↦ hP₀π (Plane.join_mem hS₀ hQ₀π hS₀Q₀ P₀
    ((join_eq_of_mem hS₀Q₀ hS₀_l₀ (mem_join_right hP₀Q₀)).symm ▸ mem_join_left hP₀Q₀))
  let S₀' := lineHarmonicReflection (L := L) hP₀Q₀ S₀
  have hS₀'_l₀ := lineHarmonicReflection_mem hP₀Q₀ hS₀_l₀
  have hS₀'S₀ := lineHarmonicReflection_ne_self hP₀Q₀ hS₀_l₀ hS₀P₀ hS₀Q₀
  have hS₀'Q₀ : S₀' ≠ Q₀ := fun h ↦ hS₀Q₀ (harmonicSet_unique
    (isHarmonicSet_swap_second_pair.mp (isHarmonicSet_swap_first_pair.mp (by
      have h' := isHarmonicSet_lineHarmonicReflection hP₀Q₀ hS₀_l₀
      change IsHarmonicSet P₀ S₀ Q₀ S₀' at h'; rwa [h] at h'))) (isHarmonicSet_left hP₀Q₀.symm))
  have hS₀'π : S₀' ∉ π := fun hS₀' ↦ hP₀π (Plane.join_mem hS₀' hQ₀π hS₀'Q₀ P₀
    ((join_eq_of_mem hS₀'Q₀ hS₀'_l₀ (mem_join_right hP₀Q₀)).symm ▸ mem_join_left hP₀Q₀))
  have hS₀'A : S₀' ≠ A := fun h ↦ hS₀'π (h ▸ hAπ); have hS₀B : S₀ ≠ B := fun h ↦ hS₀π (h ▸ hBπ)
  have hS₀A : S₀ ≠ A := fun h ↦ hS₀π (h ▸ hAπ); have hS₀'B : S₀' ≠ B := fun h ↦ hS₀'π (h ▸ hBπ)
  let r₁ := join (L := L) hS₀'A; let r₂ := join (L := L) hS₀B
  let b₁ := join (L := L) hS₀A; let b₂ := join (L := L) hS₀'B
  have hQ₀_not_ab : Q₀ ∉ join (L := L) hAB := Q.diagAB_def ▸ Q.tangentMeetAB_not_mem_diagAB
  have hgen_r12 := dandelin_gen_skew hAB hQ₀_not_ab hS₀'A hS₀B hS₀'S₀.symm hS₀π hAπ hBπ hQ₀π
    ((join_eq_of_mem hS₀'S₀.symm hS₀_l₀ hS₀'_l₀).symm ▸ mem_join_right hP₀Q₀)
  have hgen_b12 := dandelin_gen_skew hAB hQ₀_not_ab hS₀A hS₀'B hS₀'S₀ hS₀'π hAπ hBπ hQ₀π
    ((join_eq_of_mem hS₀'S₀ hS₀'_l₀ hS₀_l₀).symm ▸ mem_join_right hP₀Q₀)
  have hCb₁ := not_mem_join_of_not_mem_plane hS₀π hCπ hAπ hAC.symm hS₀A
  have hCb₂ := not_mem_join_of_not_mem_plane hS₀'π hCπ hBπ hCB hS₀'B
  have hCr₁ := not_mem_join_of_not_mem_plane hS₀'π hCπ hAπ hAC.symm hS₀'A
  have hCr₂ := not_mem_join_of_not_mem_plane hS₀π hCπ hBπ hCB hS₀B
  let r₃ := uniqueTransversal hgen_b12 hCb₁ hCb₂; let b₃ := uniqueTransversal hgen_r12 hCr₁ hCr₂
  have hQ₀A : Q₀ ≠ A := fun h ↦ hQ₀_not_ab (h ▸ mem_join_left hAB)
  have hQ₀B : Q₀ ≠ B := fun h ↦ hQ₀_not_ab (h ▸ mem_join_right hAB)
  have ha_eq : Q.tangentA = join (L := L) hQ₀A :=
    (join_eq_of_mem hQ₀A Q.tangentMeetAB_mem_tangentA Q.vA_mem_tangentA).symm
  have hb_eq : Q.tangentB = join (L := L) hQ₀B :=
    (join_eq_of_mem hQ₀B Q.tangentMeetAB_mem_tangentB Q.vB_mem_tangentB).symm
  have hCa : C ∉ join (L := L) hQ₀A := ha_eq ▸ fun h ↦ Q.tangentA_ne_sideAC
    (line_eq_of_two_mem hAC Q.vA_mem_tangentA h (mem_join_left hAC) (mem_join_right hAC))
  have hCb : C ∉ join (L := L) hQ₀B := hb_eq ▸ fun h ↦ Q.tangentB_ne_sideCB
    (line_eq_of_two_mem hCB h Q.vB_mem_tangentB (mem_join_left hCB) (mem_join_right hCB))
  have hgen_r13 := dandelin_third_skew hnc hAπ hCπ hBπ hQ₀π
    hS₀π hS₀'π hS₀'A hS₀A hS₀'B hP₀Q₀ hS₀_l₀ hS₀'_l₀ hQ₀A hCa hgen_b12 hCb₁ hCb₂
  have hr₃_symm : r₃ = uniqueTransversal hgen_b12.symm hCb₂ hCb₁ :=
    uniqueTransversal_swap hgen_b12 hCb₁ hCb₂
  have hgen_r23 : GeneratingPair (P := P) r₂ r₃ := hr₃_symm ▸ dandelin_third_skew
    (fun ⟨l, h1, h2, h3⟩ ↦ hnc ⟨l, h3, h2, h1⟩) hBπ hCπ hAπ hQ₀π hS₀'π hS₀π hS₀B hS₀'B hS₀A
    hP₀Q₀ hS₀'_l₀ hS₀_l₀ hQ₀B hCb hgen_b12.symm hCb₂ hCb₁
  have hgp_r : InGeneralPosition3 (P := P) r₁ r₂ r₃ := ⟨hgen_r12, hgen_r13, hgen_r23⟩
  let S := ruledSurfaceOfThreeLines hgp_r
  have hb₁_mem : b₁ ∈ S.ruling₂ := ⟨⟨A, mem_join_right hS₀A, mem_join_right hS₀'A⟩,
    ⟨S₀, mem_join_left hS₀A, mem_join_left hS₀B⟩,
    (uniqueTransversal_linesMeet_left hgen_b12 hCb₁ hCb₂).symm⟩
  have hb₂_mem : b₂ ∈ S.ruling₂ := ⟨⟨S₀', mem_join_left hS₀'B, mem_join_left hS₀'A⟩,
    ⟨B, mem_join_right hS₀'B, mem_join_right hS₀B⟩,
    (uniqueTransversal_linesMeet_right hgen_b12 hCb₁ hCb₂).symm⟩
  have hb₃_mem : b₃ ∈ S.ruling₂ := ⟨uniqueTransversal_linesMeet_left hgen_r12 hCr₁ hCr₂,
    uniqueTransversal_linesMeet_right hgen_r12 hCr₁ hCr₂, ⟨C, mem_uniqueTransversal_self hgen_r12
      hCr₁ hCr₂, mem_uniqueTransversal_self hgen_b12 hCb₁ hCb₂⟩⟩
  obtain ⟨hAS, hP₀_tanA, ha_tanA⟩ := dandelin_vertex_tangent S hS₀'A hS₀A hS₀'S₀ hP₀Q₀ hQ₀A
    hS₀'_l₀ hS₀_l₀ (first_mem_ruledSurfaceOfThreeLines_ruling₁ hgp_r) hb₁_mem
  obtain ⟨hBS, hP₀_tanB, hb_tanB⟩ := dandelin_vertex_tangent S hS₀B hS₀'B hS₀'S₀.symm hP₀Q₀ hQ₀B
    hS₀_l₀ hS₀'_l₀ (second_mem_ruledSurfaceOfThreeLines_ruling₁ hgp_r) hb₂_mem
  have hCS : C ∈ S := ⟨r₃, third_mem_ruledSurfaceOfThreeLines_ruling₁ hgp_r,
    mem_uniqueTransversal_self hgen_b12 hCb₁ hCb₂⟩
  have hP₀_tanC : P₀ ∈ tangentPlane S hCS := by
    have hr3 := (existsUnique_ruling₁_through_point S hCS).unique ⟨S.rule₁_mem_ruling₁ hCS,
      S.mem_rule₁ hCS⟩ ⟨third_mem_ruledSurfaceOfThreeLines_ruling₁ hgp_r,
      mem_uniqueTransversal_self hgen_b12 hCb₁ hCb₂⟩
    have hb3 := (existsUnique_ruling₂_through_point S hCS).unique ⟨S.rule₂_mem_ruling₂ hCS,
      S.mem_rule₂ hCS⟩ ⟨hb₃_mem, mem_uniqueTransversal_self hgen_r12 hCr₁ hCr₂⟩
    have hρS₀ : spaceHarmonicReflection hP₀π S₀ = S₀' := (eq_lineHarmonicReflection_iff hP₀Q₀
      hS₀_l₀).mpr (spaceHarmonicReflection_isHarmonicSet hP₀π hS₀P₀
        (join_eq_of_mem hS₀P₀ hS₀_l₀ (mem_join_left hP₀Q₀) ▸ mem_join_right hP₀Q₀) hQ₀π)
    have hρb₁ := spaceHarmonicReflectionLine_join_eq hP₀π hS₀A hS₀'A hρS₀
      (spaceHarmonicReflection_of_mem_plane hP₀π hAπ)
    have hρb₂ := spaceHarmonicReflectionLine_join_eq hP₀π hS₀'B hS₀B
      (hρS₀ ▸ spaceHarmonicReflection_involutive hP₀π S₀)
      (spaceHarmonicReflection_of_mem_plane hP₀π hBπ)
    obtain ⟨U, hUr₃, hUb₁⟩ := uniqueTransversal_linesMeet_left hgen_b12 hCb₁ hCb₂
    obtain ⟨V, hVr₃, hVb₂⟩ := uniqueTransversal_linesMeet_right hgen_b12 hCb₁ hCb₂
    have hρr₃ : spaceHarmonicReflectionLine hP₀π r₃ = b₃ :=
      (existsUnique_transversal hgen_r12 hCr₁ hCr₂).unique
        ⟨by have h1 := (mem_spaceHarmonicReflectionLine_iff hP₀π r₃ (X := C)).mpr
              (mem_uniqueTransversal_self hgen_b12 hCb₁ hCb₂)
            rwa [spaceHarmonicReflection_of_mem_plane hP₀π hCπ] at h1,
          ⟨_, (mem_spaceHarmonicReflectionLine_iff hP₀π r₃).mpr hUr₃,
            hρb₁ ▸ (mem_spaceHarmonicReflectionLine_iff hP₀π b₁).mpr hUb₁⟩,
          ⟨_, (mem_spaceHarmonicReflectionLine_iff hP₀π r₃).mpr hVr₃,
            hρb₂ ▸ (mem_spaceHarmonicReflectionLine_iff hP₀π b₂).mpr hVb₂⟩⟩
        ⟨mem_uniqueTransversal_self hgen_r12 hCr₁ hCr₂,
          uniqueTransversal_linesMeet_left hgen_r12 hCr₁ hCr₂,
          uniqueTransversal_linesMeet_right hgen_r12 hCr₁ hCr₂⟩
    have hU_not_π : U ∉ π := fun hUπ ↦ by
      have hUA : U ≠ A := fun h ↦ by
        have hAr₃ : A ∈ r₃ := h ▸ hUr₃; have hr₃π : LineInPlane r₃ π := (join_eq_of_mem hAC hAr₃
          (mem_uniqueTransversal_self hgen_b12 hCb₁ hCb₂)).symm ▸ Plane.join_mem hAπ hCπ hAC
        have hVB : V = B := by_contra fun hne ↦ hS₀'π (Plane.join_mem (hr₃π V hVr₃) hBπ hne S₀'
          ((join_eq_of_mem hne hVb₂ (mem_join_right hS₀'B)).symm ▸ mem_join_left hS₀'B))
        have hBr₃ : B ∈ r₃ := hVB ▸ hVr₃
        exact hnc ⟨r₃, hAr₃, mem_uniqueTransversal_self hgen_b12 hCb₁ hCb₂, hBr₃⟩
      exact not_mem_join_of_not_mem_plane hS₀π hUπ hAπ hUA hS₀A hUb₁
    have hUP₀ : U ≠ P₀ := fun h ↦ hU_not_π (not_mem_join_of_not_mem_plane hS₀π hQ₀π hAπ hQ₀A hS₀A
      (((join_eq_of_mem hS₀P₀ hS₀_l₀ (mem_join_left hP₀Q₀)).symm.trans
        (join_eq_of_mem hS₀P₀ (mem_join_left hS₀A) (h ▸ hUb₁))) ▸ mem_join_right hP₀Q₀)
      |> False.elim)
    let U' := spaceHarmonicReflection hP₀π U; have hUU' : U ≠ U' := fun h ↦ by
      have hj : ¬ LineInPlane (join (L := L) hUP₀) π := fun hl ↦ hP₀π (hl P₀ (mem_join_right hUP₀))
      exact ((spaceHarmonicReflection_isHarmonicSet hP₀π hUP₀ (planeMeetPoint_mem_line hj)
        (planeMeetPoint_mem_plane hj)).ne_of_ne_endpoints hUP₀
        (fun heq ↦ hU_not_π (heq ▸ planeMeetPoint_mem_plane hj))) h.symm
    exact Plane.join_mem ((hr3 ▸ rule₁_lineInPlane_tangentPlane S hCS) U hUr₃)
      ((hb3 ▸ rule₂_lineInPlane_tangentPlane S hCS) U'
        (hρr₃ ▸ (mem_spaceHarmonicReflectionLine_iff hP₀π r₃).mpr hUr₃)) hUU' P₀
      ((join_eq_of_mem hUU' (mem_join_left hUP₀)
        (spaceHarmonicReflection_mem_join hP₀π hUP₀)).symm ▸ mem_join_right hUP₀)
  have hnc_ABC : ¬ Collinear (L := L) A B C := fun ⟨l, h1, h2, h3⟩ ↦ hnc ⟨l, h1, h3, h2⟩
  have hP₀_not_S : P₀ ∉ S := fun hP₀S ↦ hP₀π ((((mem_tangentPlane_ruledSurface_comm hAS
    hP₀S).mp hP₀_tanA |> fun h1 ↦ Plane.eq_of_three_noncollinear h1
      ((mem_tangentPlane_ruledSurface_comm hBS hP₀S).mp hP₀_tanB)
      ((mem_tangentPlane_ruledSurface_comm hCS hP₀S).mp hP₀_tanC) hnc_ABC) ▸
    Plane.eq_of_three_noncollinear hAπ hBπ hCπ hnc_ABC) ▸ point_mem_tangentPlane S hP₀S)
  have hpol_eq : polarPlane3D S P₀ = π := (polarPlane3D_eq_of_three_mem S hAS hBS hCS hnc_ABC
    hP₀_tanA hP₀_tanB hP₀_tanC).trans (Plane.eq_of_three_noncollinear hAπ hBπ hCπ hnc_ABC).symm
  have hπ_not_tan : ¬ isTangentPlane S π :=
    hpol_eq ▸ not_isTangentPlane_polarPlane3D_of_not_mem S hP₀_not_S
  have habs := planePolarityAbsSet_ruledSurfaceSectionPolarityIso S hπ_not_tan
  obtain ⟨Q', _, _, _, hQ'ta, hQ'tb, hQ'hc⟩ :=
    vS_gives_HC_of_three (ruledSurfaceSectionPolarityIso S hπ_not_tan)
      (isPolarity_ruledSurfaceSectionPolarityIso S hπ_not_tan)
      (ruledSurfaceSection_vS_refl S hπ_not_tan) (ruledSurfaceSection_vS_le2 S hπ_not_tan)
      hAC hAB hCB (habs ▸ ⟨hAS, hAπ⟩) (habs ▸ ⟨hCS, hCπ⟩) (habs ▸ ⟨hBS, hBπ⟩)
  have htan : ∀ {V : P} (hVS : V ∈ S) (hVπ : V ∈ π) {t₀ t : L}, t₀ = t →
      LineInPlane t (tangentPlane S hVS) → LineInPlane t₀ π →
      planePolarityLine (ruledSurfaceSectionPolarityIso S hπ_not_tan) hVπ = t₀ :=
    fun {V} hVS hVπ {t₀ t} ht₀ htan' htπ ↦ (planePolarityLine_ruledSurfaceSectionPolarityIso S
      hπ_not_tan hVπ).trans ((sectionPolarLine_of_mem_ruledSurface S hπ_not_tan hVπ hVS).trans
      (eq_planeMeetLine_of_lineInPlane (fun h ↦ hπ_not_tan ⟨V, hVS, h.symm⟩) (ht₀ ▸ htan')
        htπ).symm)
  have hta_eq := hQ'ta.trans (htan hAS hAπ ha_eq ha_tanA Q.tangentA_in_plane)
  have htb_eq := hQ'tb.trans (htan hBS hBπ hb_eq hb_tanB Q.tangentB_in_plane)
  have hc_eq : harmonicCurve π Q' = harmonicCurve π Q := by
    rw [← aConstruction_eq_harmonicCurve Q', ← aConstruction_eq_harmonicCurve Q]; congr 1
  exact ⟨S, P₀, hP₀π, hP₀_not_S, hpol_eq, hπ_not_tan, habs ▸ hQ'hc ▸ hc_eq⟩

private lemma spaceHarmonicReflection_maps_plane {C : P} {μ α β : Plane P L} (hCμ : C ∉ μ)
    {A B D : P} (hnc : ¬ Collinear (L := L) A B D) (hAα : A ∈ α) (hBα : B ∈ α) (hDα : D ∈ α)
    (hAβ : spaceHarmonicReflection hCμ A ∈ β) (hBβ : spaceHarmonicReflection hCμ B ∈ β)
    (hDβ : spaceHarmonicReflection hCμ D ∈ β) {W : P} (hWα : W ∈ α) :
    spaceHarmonicReflection hCμ W ∈ β := by
  let σ := spaceHarmonicReflection hCμ; have hσ_inj : Function.Injective σ := fun u v h ↦ by
    have h1 := congrArg σ h; dsimp only [σ] at h1
    rwa [spaceHarmonicReflection_involutive, spaceHarmonicReflection_involutive] at h1
  by_cases hWD : W = D; · exact hWD ▸ hDβ
  have hAB : A ≠ B := (ne_of_not_collinear hnc).1
  obtain ⟨M, hMWD, hMAB⟩ :=
    Plane.lines_meet (Plane.join_mem hWα hDα hWD) (Plane.join_mem hAα hBα hAB)
  have hσAB : σ A ≠ σ B := fun h ↦ hAB (hσ_inj h)
  have hMβ : σ M ∈ β := by
    obtain ⟨_, h1, h2, h3⟩ := spaceHarmonicReflection_collinear hCμ
      ⟨join hAB, mem_join_left hAB, mem_join_right hAB, hMAB⟩
    exact Plane.join_mem hAβ hBβ hσAB (σ M) (mem_join_of_mem hσAB h1 h2 h3)
  have hσDM : σ D ≠ σ M := fun h ↦ (not_collinear_iff_not_mem_join hAB).mp hnc ((hσ_inj h) ▸ hMAB)
  obtain ⟨_, h1, h2, h3⟩ := spaceHarmonicReflection_collinear hCμ
    ⟨join hWD, mem_join_left hWD, mem_join_right hWD, hMWD⟩
  exact Plane.join_mem hDβ hMβ hσDM (σ W) (mem_join_of_mem hσDM h2 h3 h1)

private lemma planeHarmonicReflection_congr {π : Plane P L} {C₁ C₂ X₁ X₂ : P} {m₁ m₂ : L}
    (hC₁ : C₁ ∈ π) (hm₁ : LineInPlane m₁ π) (hCm₁ : C₁ ∉ m₁) (hC₂ : C₂ ∈ π) (hm₂ : LineInPlane m₂ π)
    (hCm₂ : C₂ ∉ m₂) (hC : C₁ = C₂) (hm : m₁ = m₂) (hX : X₁ = X₂) :
    planeHarmonicReflection hC₁ hm₁ hCm₁ X₁ = planeHarmonicReflection hC₂ hm₂ hCm₂ X₂ :=
  by subst hC; subst hm; subst hX; rfl

end DandelinLift

section Polarity2D

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L] [NonFano P L] [EquipalAxiom P L]

private noncomputable def liftSurface (π : Plane P L) (Q : Quadrangle π) : RuledSurface P L :=
  (exists_ruledSurface_section_eq_harmonicCurve Q).choose
private lemma liftSurface_not_isTangentPlane (π : Plane P L) (Q : Quadrangle π) :
    ¬ isTangentPlane (liftSurface π Q) π :=
  (exists_ruledSurface_section_eq_harmonicCurve Q).choose_spec.choose_spec.2.2.2.1
private lemma liftSurface_section_eq (π : Plane P L) (Q : Quadrangle π) :
    (liftSurface π Q).carrier ∩ π.carrier = harmonicCurve π Q :=
  (exists_ruledSurface_section_eq_harmonicCurve Q).choose_spec.choose_spec.2.2.2.2

/-- Planar polarity of `π` induced by `harmonicCurve π Q` (`HarmonicCurves.tex`, ll. 224–230). -/
noncomputable def harmonicCurvePolarityIso (π : Plane P L) (Q : Quadrangle π) : PlanePolIso π :=
  ruledSurfaceSectionPolarityIso (liftSurface π Q) (liftSurface_not_isTangentPlane π Q)

/-- Definitional unfolding of `harmonicCurvePolarityIso`. -/
lemma harmonicCurvePolarityIso_def (π : Plane P L) (Q : Quadrangle π) :
    harmonicCurvePolarityIso π Q =
      let S := (exists_ruledSurface_section_eq_harmonicCurve Q).choose
      let hS := (exists_ruledSurface_section_eq_harmonicCurve Q).choose_spec.choose_spec.2.2.2.1
      ruledSurfaceSectionPolarityIso S hS := by unfold harmonicCurvePolarityIso liftSurface; rfl

/-- The polar line in `π` of `X ∈ π` with respect to `harmonicCurve π Q`. -/
noncomputable def polarLine2D (π : Plane P L) (Q : Quadrangle π) {X : P} (hX : X ∈ π) : L :=
  planePolarityLine (harmonicCurvePolarityIso π Q) hX

/-- Definitional unfolding of `polarLine2D`. -/
lemma polarLine2D_def (π : Plane P L) (Q : Quadrangle π) {X : P} (hX : X ∈ π) :
    polarLine2D π Q hX = planePolarityLine (harmonicCurvePolarityIso π Q) hX :=
  by unfold polarLine2D; rfl

/-- `polarLine2D π Q hX` lies in `π`. -/
lemma polarLine2D_in_plane (π : Plane P L) (Q : Quadrangle π) {X : P} (hX : X ∈ π) :
    LineInPlane (polarLine2D π Q hX) π :=
  planePolarityLine_in_plane (harmonicCurvePolarityIso π Q) hX

/-- The polar point in `π` of `l ⊂ π` with respect to `harmonicCurve π Q`. -/
noncomputable def polarPoint2D (π : Plane P L) (Q : Quadrangle π) {l : L} (hl : LineInPlane l π) :
    P := planePolarityPoint (harmonicCurvePolarityIso π Q) hl

/-- Definitional unfolding of `polarPoint2D`. -/
lemma polarPoint2D_def (π : Plane P L) (Q : Quadrangle π) {l : L} (hl : LineInPlane l π) :
    polarPoint2D π Q hl = planePolarityPoint (harmonicCurvePolarityIso π Q) hl :=
  by unfold polarPoint2D; rfl

/-- `polarPoint2D π Q hl` lies in `π`. -/
lemma polarPoint2D_mem_plane (π : Plane P L) (Q : Quadrangle π) {l : L} (hl : LineInPlane l π) :
    polarPoint2D π Q hl ∈ π := planePolarityPoint_mem_plane (harmonicCurvePolarityIso π Q) hl

@[simp] lemma harmonicCurvePolarityIso_pointEquiv_apply (π : Plane P L) (Q : Quadrangle π)
    (p : PlanePoint π) : (harmonicCurvePolarityIso π Q).pointEquiv p = Configuration.Dual.toDual
      ⟨polarLine2D π Q p.2, polarLine2D_in_plane π Q p.2⟩ := by
  unfold harmonicCurvePolarityIso polarLine2D planePolarityLine ruledSurfaceSectionPolarityIso; rfl

@[simp] lemma harmonicCurvePolarityIso_lineEquiv_apply (π : Plane P L) (Q : Quadrangle π)
    (m : PlaneLine π) : (harmonicCurvePolarityIso π Q).lineEquiv m = Configuration.Dual.toDual
      ⟨polarPoint2D π Q m.2, polarPoint2D_mem_plane π Q m.2⟩ := by
  unfold harmonicCurvePolarityIso polarPoint2D planePolarityPoint ruledSurfaceSectionPolarityIso
  rfl

@[simp] lemma planePolarityLine_harmonicCurvePolarityIso (π : Plane P L) (Q : Quadrangle π)
    {X : P} (hX : X ∈ π) :
    planePolarityLine (harmonicCurvePolarityIso π Q) hX = polarLine2D π Q hX :=
  by unfold polarLine2D; rfl

@[simp] lemma planePolarityPoint_harmonicCurvePolarityIso (π : Plane P L) (Q : Quadrangle π)
    {l : L} (hl : LineInPlane l π) :
    planePolarityPoint (harmonicCurvePolarityIso π Q) hl = polarPoint2D π Q hl :=
  by unfold polarPoint2D; rfl

/-- `harmonicCurvePolarityIso π Q` is a polarity of `π`. -/
theorem isPolarity_harmonicCurvePolarityIso (π : Plane P L) (Q : Quadrangle π) :
    Configuration.IsPolarity (harmonicCurvePolarityIso π Q) :=
  isPolarity_ruledSurfaceSectionPolarityIso (liftSurface π Q) (liftSurface_not_isTangentPlane π Q)

/-- The absolute point set of `harmonicCurvePolarityIso π Q` is `harmonicCurve π Q`. -/
@[simp] lemma planePolarityAbsSet_harmonicCurvePolarityIso (π : Plane P L) (Q : Quadrangle π) :
    planePolarityAbsSet (harmonicCurvePolarityIso π Q) = harmonicCurve π Q :=
  (planePolarityAbsSet_ruledSurfaceSectionPolarityIso
    (liftSurface π Q) (liftSurface_not_isTangentPlane π Q)).trans (liftSurface_section_eq π Q)

/-- **Item (i) of Theorem `teo:Polaridad2D`**: `X ∈ polarLine2D π Q hX ↔ X ∈ harmonicCurve π Q`. -/
@[simp] theorem mem_polarLine2D_self_iff (π : Plane P L) (Q : Quadrangle π) {X : P}
    (hX : X ∈ π) : X ∈ polarLine2D π Q hX ↔ X ∈ harmonicCurve π Q := by
  rw [← planePolarityAbsSet_harmonicCurvePolarityIso π Q]
  exact (mem_planePolarityAbsSet_of_mem hX).symm

/-- **Item (ii) of Theorem `teo:Polaridad2D`**: harmonic reflection preserves `harmonicCurve`. -/
theorem planeHarmonicReflection_mem_harmonicCurve_iff (π : Plane P L) (Q : Quadrangle π)
    {X : P} (hX : X ∈ π) (hXn : X ∉ harmonicCurve π Q) :
    ∃ hXx : X ∉ polarLine2D π Q hX, ∀ Y : P, Y ∈ π →
      (planeHarmonicReflection hX (polarLine2D_in_plane π Q hX) hXx Y ∈ harmonicCurve π Q ↔
        Y ∈ harmonicCurve π Q) := by
  have hXx : X ∉ polarLine2D π Q hX := fun h ↦ hXn ((mem_polarLine2D_self_iff π Q hX).mp h)
  refine ⟨hXx, fun Y hY ↦ ?_⟩; rw [← liftSurface_section_eq π Q]
  exact planeHarmonicReflection_mem_ruledSurface_section_iff (liftSurface π Q)
    (liftSurface_not_isTangentPlane π Q) hX (by rw [liftSurface_section_eq π Q]; exact hXn)
    (by unfold polarLine2D harmonicCurvePolarityIso
          planePolarityLine ruledSurfaceSectionPolarityIso at hXx; exact hXx) hY

/-- Every line in `π` meets `harmonicCurve π Q` in at most two points. -/
theorem harmonicCurve_line_inter_le_two (π : Plane P L) (Q : Quadrangle π) {l : L}
    (hl : LineInPlane l π) {X₁ X₂ X₃ : P} (h1 : X₁ ∈ l) (h2 : X₂ ∈ l) (h3 : X₃ ∈ l)
    (h1C : X₁ ∈ harmonicCurve π Q) (h2C : X₂ ∈ harmonicCurve π Q)
    (h3C : X₃ ∈ harmonicCurve π Q) : X₁ = X₂ ∨ X₁ = X₃ ∨ X₂ = X₃ := by
  rw [← liftSurface_section_eq π Q] at h1C h2C h3C
  exact ruledSurface_section_line_inter_le_two (liftSurface π Q)
    (liftSurface_not_isTangentPlane π Q) hl h1 h2 h3 h1C h2C h3C

private lemma polarLine2D_congr {π : Plane P L} (Q : Quadrangle π) {X Y : P} (hX : X ∈ π)
    (hY : Y ∈ π) (h : X = Y) : polarLine2D π Q hX = polarLine2D π Q hY := by subst h; rfl
private lemma mem_polarLine2D_comm {π : Plane P L} (Q : Quadrangle π) {X Y : P} (hX : X ∈ π)
    (hY : Y ∈ π) : Y ∈ polarLine2D π Q hX ↔ X ∈ polarLine2D π Q hY :=
  (isPolarity_harmonicCurvePolarityIso π Q).mem_pointEquiv_comm (p := ⟨X, hX⟩) (q := ⟨Y, hY⟩)
private lemma polarLine2D_polarPoint2D {π : Plane P L} (Q : Quadrangle π) {l : L}
    (hl : LineInPlane l π) : polarLine2D π Q (polarPoint2D_mem_plane π Q hl) = l :=
  planePolarityLine_planePolarityPoint (isPolarity_harmonicCurvePolarityIso π Q) hl
private lemma polarPoint2D_polarLine2D {π : Plane P L} (Q : Quadrangle π) {X : P} (hX : X ∈ π) :
    polarPoint2D π Q (polarLine2D_in_plane π Q hX) = X :=
  planePolarityPoint_planePolarityLine (isPolarity_harmonicCurvePolarityIso π Q) hX
private lemma eq_of_mem_polarLine2D {π : Plane P L} (Q : Quadrangle π) {A W : P}
    (hA : A ∈ harmonicCurve π Q) (hW : W ∈ harmonicCurve π Q)
    (hWa : W ∈ polarLine2D π Q (harmonicCurve_subset_plane hA)) : W = A :=
  eq_of_mem_planePolarityLine_abs (isPolarity_harmonicCurvePolarityIso π Q)
    ((planePolarityAbsSet_harmonicCurvePolarityIso π Q).symm ▸ hA)
    ((planePolarityAbsSet_harmonicCurvePolarityIso π Q).symm ▸ hW) hWa
private lemma harmonicCurvePolarityIso_refl {π : Plane P L} (Q : Quadrangle π) (X : P)
    (hX : X ∈ π) (hXn : X ∉ planePolarityAbsSet (harmonicCurvePolarityIso π Q))
    (hXx : X ∉ planePolarityLine (harmonicCurvePolarityIso π Q) hX) (Y : P) (hY : Y ∈ π) :
    planeHarmonicReflection hX (planePolarityLine_in_plane (harmonicCurvePolarityIso π Q) hX)
      hXx Y ∈ planePolarityAbsSet (harmonicCurvePolarityIso π Q) ↔
    Y ∈ planePolarityAbsSet (harmonicCurvePolarityIso π Q) := by
  rw [planePolarityAbsSet_harmonicCurvePolarityIso] at hXn ⊢
  obtain ⟨hXx', hiff⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q hX hXn
  rw [planeHarmonicReflection_mirror_congr hX _ hXx (polarLine2D_in_plane π Q hX) hXx' rfl Y]
  exact hiff Y hY

/-- Non-tangent lines through `Z ∈ harmonicCurve π Q` meet the curve in a unique second point. -/
theorem exists_second_point_of_ne_polarLine2D {π : Plane P L} (Q : Quadrangle π) {Z : P}
    (hZ : Z ∈ harmonicCurve π Q) {l : L} (hl : LineInPlane l π) (hZl : Z ∈ l)
    (hne : l ≠ polarLine2D π Q (harmonicCurve_subset_plane hZ)) :
    ∃! W : P, W ∈ harmonicCurve π Q ∧ W ≠ Z ∧ W ∈ l := by
  have hZπ := harmonicCurve_subset_plane hZ
  obtain ⟨X, hXl, hXZ⟩ := exists_point_on_line_ne (P := P) l Z
  have hXπ := hl X hXl; have hXt : X ∉ polarLine2D π Q hZπ :=
    fun h ↦ hne (line_eq_of_two_mem hXZ hXl hZl h ((mem_polarLine2D_self_iff π Q hZπ).mpr hZ))
  by_cases hXn : X ∈ harmonicCurve π Q
  · exact ⟨X, ⟨hXn, hXZ, hXl⟩, fun W' ⟨hW'C, hW'Z, hW'l⟩ ↦ eq_of_le2 (fun _ _ _ ↦
      harmonicCurve_line_inter_le_two π Q hl) hXZ.symm hW'Z.symm hZl hXl hW'l hZ hXn hW'C⟩
  · obtain ⟨hXx, hiff⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q hXπ hXn
    let W := planeHarmonicReflection hXπ (polarLine2D_in_plane π Q hXπ) hXx Z
    have hWl : W ∈ l := (join_eq_of_mem hXZ.symm hZl hXl) ▸
      planeHarmonicReflection_mem_join hXπ (polarLine2D_in_plane π Q hXπ) hXx hZπ hXZ.symm
    have hWZ : W ≠ Z := planeHarmonicReflection_ne_self_of_not_mem hXπ (polarLine2D_in_plane π Q
      hXπ) hXx hZπ hXZ.symm (fun h ↦ hXt ((mem_polarLine2D_comm Q hXπ hZπ).mp h))
    exact ⟨W, ⟨(hiff Z hZπ).mpr hZ, hWZ, hWl⟩, fun W' ⟨hW'C, hW'Z, hW'l⟩ ↦ eq_of_le2 (fun _ _ _ ↦
      harmonicCurve_line_inter_le_two π Q hl) hWZ.symm hW'Z.symm hZl hWl hW'l hZ
        ((hiff Z hZπ).mpr hZ) hW'C⟩

private lemma eq_polarLine2D_of_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π)
    (iso : PlanePolIso π) (hpol : Configuration.IsPolarity iso)
    (habs : planePolarityAbsSet iso = harmonicCurve π Q) {Z : P} (hZ : Z ∈ harmonicCurve π Q) :
    planePolarityLine iso (harmonicCurve_subset_plane hZ) =
      polarLine2D π Q (harmonicCurve_subset_plane hZ) := by
  by_contra hne; have hZπ := harmonicCurve_subset_plane hZ
  obtain ⟨W, ⟨hWC, hWZ, hWl⟩, _⟩ := exists_second_point_of_ne_polarLine2D Q hZ
    (planePolarityLine_in_plane iso hZπ) ((mem_planePolarityAbsSet_of_mem hZπ).mp (habs ▸ hZ)) hne
  exact hWZ (eq_of_mem_planePolarityLine_abs hpol (habs ▸ hZ) (habs ▸ hWC) hWl)

/-- **Uniqueness of 2D polarity**: any polarity with absolute set `harmonicCurve π Q`
satisfying item (ii) equals `harmonicCurvePolarityIso π Q`. -/
theorem planePolarity_eq_of_absolute_eq {π : Plane P L} (Q : Quadrangle π) (iso : PlanePolIso π)
    (hpol : Configuration.IsPolarity iso) (habs : planePolarityAbsSet iso = harmonicCurve π Q)
    (hrefl : ∀ (X : P) (hX : X ∈ π), X ∉ harmonicCurve π Q →
      ∀ (hXx : X ∉ planePolarityLine iso hX) (Y : P), Y ∈ π →
        (planeHarmonicReflection hX (planePolarityLine_in_plane iso hX) hXx Y ∈
          harmonicCurve π Q ↔ Y ∈ harmonicCurve π Q)) : iso = harmonicCurvePolarityIso π Q := by
  have hpol_C := fun {Z : P} (hZ : Z ∈ harmonicCurve π Q) ↦
    eq_polarLine2D_of_mem_harmonicCurve Q iso hpol habs hZ
  have hline_all : ∀ (X : P) (hX : X ∈ π), planePolarityLine iso hX = polarLine2D π Q hX := by
    intro X hX; by_cases hXC : X ∈ harmonicCurve π Q; · exact hpol_C hXC
    let m₁ := planePolarityLine iso hX; let m₂ := polarLine2D π Q hX
    have hm₁π := planePolarityLine_in_plane iso hX; have hm₂π := polarLine2D_in_plane π Q hX
    have hXm₁ : X ∉ m₁ := fun h ↦ hXC (habs ▸ (mem_planePolarityAbsSet_of_mem hX).mpr h)
    have hXm₂ : X ∉ m₂ := fun h ↦ hXC ((mem_polarLine2D_self_iff π Q hX).mp h)
    have hmem_C : ∀ {Z : P} (hZ : Z ∈ harmonicCurve π Q), Z ∈ m₁ ↔ Z ∈ m₂ := fun hZ ↦ by
      have hZπ := harmonicCurve_subset_plane hZ
      rw [mem_planePolarityLine_comm hpol hX hZπ, hpol_C hZ]
      exact mem_planePolarityLine_comm (isPolarity_harmonicCurvePolarityIso π Q) hZπ hX
    have hmeet_eq : ∀ {Z : P} (hZ : Z ∈ harmonicCurve π Q) {hXZ : X ≠ Z},
        let h1 : join (L := L) hXZ ≠ m₁ := fun h ↦ hXm₁ (h ▸ mem_join_left hXZ)
        let h2 : join (L := L) hXZ ≠ m₂ := fun h ↦ hXm₂ (h ▸ mem_join_left hXZ)
        meetPoint h1 (Plane.lines_meet (Plane.join_mem hX (harmonicCurve_subset_plane hZ) hXZ)
          hm₁π) = meetPoint h2 (Plane.lines_meet
            (Plane.join_mem hX (harmonicCurve_subset_plane hZ) hXZ) hm₂π) := by
      intro Z hZ hXZ h1 h2; have hZπ := harmonicCurve_subset_plane hZ; by_cases hZm₁ : Z ∈ m₁
      · exact (Configuration.PartialLinear.eq_of_ne_line h1 (meetPoint_mem_left h1 _)
          (mem_join_right hXZ) (meetPoint_mem_right h1 _) hZm₁).trans
          (Configuration.PartialLinear.eq_of_ne_line h2 (meetPoint_mem_left h2 _)
          (mem_join_right hXZ) (meetPoint_mem_right h2 _) ((hmem_C hZ).mp hZm₁)).symm
      · have hZm₂ : Z ∉ m₂ := fun h ↦ hZm₁ ((hmem_C hZ).mpr h)
        obtain ⟨hXm₂', hiff₂⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q hX hXC
        have hZ₁₂ := eq_of_le2 (fun _ _ _ ↦ harmonicCurve_line_inter_le_two π Q (Plane.join_mem hX
            hZπ hXZ))
          (Ne.symm (planeHarmonicReflection_ne_self_of_not_mem hX hm₂π hXm₂ hZπ hXZ.symm hZm₂))
          (Ne.symm (planeHarmonicReflection_ne_self_of_not_mem hX hm₁π hXm₁ hZπ hXZ.symm hZm₁))
          (mem_join_right hXZ)
          (join_comm (L := L) hXZ ▸ planeHarmonicReflection_mem_join hX hm₂π hXm₂ hZπ hXZ.symm)
          (join_comm (L := L) hXZ ▸ planeHarmonicReflection_mem_join hX hm₁π hXm₁ hZπ hXZ.symm)
          hZ ((planeHarmonicReflection_mirror_congr hX hm₂π hXm₂ _ hXm₂' rfl Z) ▸
            (hiff₂ Z hZπ).mpr hZ) ((hrefl X hX hXC hXm₁ Z hZπ).mpr hZ)
        have hsw : ∀ {m : L} (hmπ : LineInPlane m π) (hXm : X ∉ m) (hZm : Z ∉ m)
            (hjl : join (L := L) hXZ ≠ m), IsHarmonicSet Z X (planeHarmonicReflection hX hmπ
              hXm Z) (meetPoint hjl (Plane.lines_meet (Plane.join_mem hX hZπ hXZ) hmπ)) :=
          fun hmπ hXm hZm hjl ↦ (@isHarmonicSet_swap_pairs P L _ _ _ X Z _ _
            (fun h ↦ hXm (h ▸ meetPoint_mem_right hjl _)) hXZ.symm
            (fun h ↦ hZm (h ▸ meetPoint_mem_right hjl _))).mp
            (planeHarmonicReflection_isHarmonicSet hX hmπ hXm hZπ hXZ.symm
              (join_comm (L := L) hXZ ▸ meetPoint_mem_left hjl _) (meetPoint_mem_right hjl _))
        exact harmonicSet_unique (hZ₁₂ ▸ hsw hm₁π hXm₁ hZm₁ h1) (hsw hm₂π hXm₂ hZm₂ h2)
    have hXA : X ≠ Q.vA := fun h ↦ hXC (h ▸ vA_mem_harmonicCurve Q)
    have hXC' : X ≠ Q.vC := fun h ↦ hXC (h ▸ vC_mem_harmonicCurve Q)
    have hXB : X ≠ Q.vB := fun h ↦ hXC (h ▸ vB_mem_harmonicCurve Q)
    obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hXZ₁, hXZ₂, hlne⟩ :
        ∃ (Z₁ Z₂ : P) (hZ₁ : Z₁ ∈ harmonicCurve π Q) (hZ₂ : Z₂ ∈ harmonicCurve π Q)
          (hXZ₁ : X ≠ Z₁) (hXZ₂ : X ≠ Z₂), join (L := L) hXZ₁ ≠ join (L := L) hXZ₂ := by
      by_cases h1 : join (L := L) hXA = join (L := L) hXC'
      · exact ⟨Q.vA, Q.vB, vA_mem_harmonicCurve Q, vB_mem_harmonicCurve Q, hXA, hXB, fun h2 ↦
          Q.generalPosition.1 ⟨join (L := L) hXA, mem_join_right hXA, h1 ▸ mem_join_right hXC',
            h2 ▸ mem_join_right hXB⟩⟩
      · exact ⟨Q.vA, Q.vC, vA_mem_harmonicCurve Q, vC_mem_harmonicCurve Q, hXA, hXC', h1⟩
    have hl₁π := Plane.join_mem hX (harmonicCurve_subset_plane hZ₁) hXZ₁
    have hl₂π := Plane.join_mem hX (harmonicCurve_subset_plane hZ₂) hXZ₂
    have h1a : join (L := L) hXZ₁ ≠ m₁ := fun h ↦ hXm₁ (h ▸ mem_join_left hXZ₁)
    have h2a : join (L := L) hXZ₂ ≠ m₁ := fun h ↦ hXm₁ (h ▸ mem_join_left hXZ₂)
    let M₁ := meetPoint h1a (Plane.lines_meet hl₁π hm₁π)
    let M₂ := meetPoint h2a (Plane.lines_meet hl₂π hm₁π)
    have hM₁₂ : M₁ ≠ M₂ := fun h ↦ hXm₁ (Configuration.PartialLinear.eq_of_ne_line hlne
      (meetPoint_mem_left h1a _) (mem_join_left hXZ₁)
      (show M₁ ∈ join (L := L) hXZ₂ from h ▸ meetPoint_mem_left h2a _)
      (mem_join_left hXZ₂) ▸ meetPoint_mem_right h1a _)
    exact line_eq_of_two_mem hM₁₂ (meetPoint_mem_right h1a _) (meetPoint_mem_right h2a _)
      (by dsimp only [M₁]; rw [hmeet_eq hZ₁]; exact meetPoint_mem_right _ _)
      (by dsimp only [M₂]; rw [hmeet_eq hZ₂]; exact meetPoint_mem_right _ _)
  have hp_eq : iso.pointEquiv = (harmonicCurvePolarityIso π Q).pointEquiv := by
    ext p; exact Configuration.Dual.ofDual.injective (Subtype.ext
      ((hline_all p.1 p.2).trans (planePolarityLine_harmonicCurvePolarityIso π Q p.2).symm))
  have hl_eq : iso.lineEquiv = (harmonicCurvePolarityIso π Q).lineEquiv := by
    ext m; apply Configuration.Dual.ofDual.injective; apply Subtype.ext
    have hm_eq : m = ⟨polarLine2D π Q (planePolarityPoint_mem_plane iso m.2),
        polarLine2D_in_plane π Q _⟩ :=
      Subtype.ext ((planePolarityLine_planePolarityPoint hpol m.2).symm.trans (hline_all _ _))
    change planePolarityPoint iso m.2 = planePolarityPoint (harmonicCurvePolarityIso π Q) m.2
    rw [← planePolarityPoint_planePolarityLine (isPolarity_harmonicCurvePolarityIso π Q)
      (planePolarityPoint_mem_plane iso m.2)]
    exact congrArg (fun l : PlaneLine π ↦ planePolarityPoint (harmonicCurvePolarityIso π Q) l.2)
      hm_eq.symm
  cases iso; congr 1

private lemma spaceHarmonicReflection_mem_tangentPlane (S : RuledSurface P L) {X : P} (hXS : X ∉ S)
    (hXμ : X ∉ polarPlane3D S X) {Z : P} (hZ : Z ∈ S) {W : P} (hW : W ∈ tangentPlane S hZ) :
    spaceHarmonicReflection hXμ W ∈
      tangentPlane S ((spaceHarmonicReflection_mem_ruledSurface_iff S hXS hXμ Z).mpr hZ) := by
  let σ := spaceHarmonicReflection hXμ; have hσ_inj : Function.Injective σ := fun u v h ↦ by
    have h1 := congrArg σ h; dsimp only [σ] at h1
    rwa [spaceHarmonicReflection_involutive, spaceHarmonicReflection_involutive] at h1
  have hσZ := (spaceHarmonicReflection_mem_ruledSurface_iff S hXS hXμ Z).mpr hZ
  have hrule_tan : ∀ {r : L}, (r ∈ S.ruling₁ ∨ r ∈ S.ruling₂) → Z ∈ r →
      LineInPlane (spaceHarmonicReflectionLine hXμ r) (tangentPlane S hσZ) := fun {r} hr hZr ↦ by
    obtain ⟨A, B, C, hAB, hAC, hBC, hAr, hBr, hCr⟩ :=
      ProjectiveSpace.three_points_on_line (P := P) r
    have hσm : ∀ {u : P}, u ∈ r → σ u ∈ S ∧ σ u ∈ spaceHarmonicReflectionLine hXμ r := fun hu ↦
      ⟨(spaceHarmonicReflection_mem_ruledSurface_iff S hXS hXμ _).mpr
        (hr.elim (fun h1 ↦ ⟨r, h1, hu⟩) (fun h2 ↦ mem_ruledSurface_iff_exists_ruling₂.mpr
          ⟨r, h2, hu⟩)), (mem_spaceHarmonicReflectionLine_iff hXμ r).mpr hu⟩
    rcases line_mem_ruling_of_three_points (S := S) (fun h ↦ hAB (hσ_inj h))
        (fun h ↦ hAC (hσ_inj h)) (fun h ↦ hBC (hσ_inj h))
        (hσm hAr).1 (hσm hBr).1 (hσm hCr).1 (hσm hAr).2 (hσm hBr).2 (hσm hCr).2 with h1 | h2
    · rw [(existsUnique_ruling₁_through_point S hσZ).unique ⟨h1, (hσm hZr).2⟩
        ⟨S.rule₁_mem_ruling₁ hσZ, S.mem_rule₁ hσZ⟩]; exact rule₁_lineInPlane_tangentPlane S hσZ
    · rw [(existsUnique_ruling₂_through_point S hσZ).unique ⟨h2, (hσm hZr).2⟩
        ⟨S.rule₂_mem_ruling₂ hσZ, S.mem_rule₂ hσZ⟩]; exact rule₂_lineInPlane_tangentPlane S hσZ
  obtain ⟨U₁, hU₁r, hU₁Z⟩ := exists_point_on_line_ne (P := P) (S.rule₁ hZ) Z
  obtain ⟨U₂, hU₂r, hU₂Z⟩ := exists_point_on_line_ne (P := P) (S.rule₂ hZ) Z
  have hnc : ¬ Collinear (L := L) Z U₁ U₂ := fun ⟨l, hZl, hU₁l, hU₂l⟩ ↦ S.rule₁_ne_rule₂ hZ
    ((line_eq_of_two_mem hU₁Z.symm (S.mem_rule₁ hZ) hU₁r hZl hU₁l).trans
      (line_eq_of_two_mem hU₂Z.symm hZl hU₂l (S.mem_rule₂ hZ) hU₂r))
  exact spaceHarmonicReflection_maps_plane hXμ hnc (point_mem_tangentPlane S hZ)
    (rule₁_lineInPlane_tangentPlane S hZ U₁ hU₁r) (rule₂_lineInPlane_tangentPlane S hZ U₂ hU₂r)
    (point_mem_tangentPlane S hσZ) (hrule_tan (Or.inl (S.rule₁_mem_ruling₁ hZ)) (S.mem_rule₁ hZ) _
      ((mem_spaceHarmonicReflectionLine_iff hXμ _).mpr hU₁r))
    (hrule_tan (Or.inr (S.rule₂_mem_ruling₂ hZ)) (S.mem_rule₂ hZ) _
      ((mem_spaceHarmonicReflectionLine_iff hXμ _).mpr hU₂r)) hW

private lemma spaceHarmonicReflection_mem_polarPlane3D (S : RuledSurface P L) {X : P} (hXS : X ∉ S)
    (hXμ : X ∉ polarPlane3D S X) {Y W : P} (hW : W ∈ polarPlane3D S Y) :
    spaceHarmonicReflection hXμ W ∈ polarPlane3D S (spaceHarmonicReflection hXμ Y) := by
  by_cases hY : Y ∈ S
  · rw [polarPlane3D_of_mem S ((spaceHarmonicReflection_mem_ruledSurface_iff S hXS hXμ Y).mpr hY)]
    exact spaceHarmonicReflection_mem_tangentPlane S hXS hXμ hY (polarPlane3D_of_mem S hY ▸ hW)
  · have hnt := not_isTangentPlane_polarPlane3D_of_not_mem S hY
    obtain ⟨Z₁, Z₂, Z₃, h12, h13, h23, hZ₁, hZ₂, hZ₃⟩ :=
      ruledSurface_section_exists_three_points S hnt
    have hnc : ¬ Collinear (L := L) Z₁ Z₂ Z₃ := fun ⟨l, hl1, hl2, hl3⟩ ↦ h23
      (eq_of_le2 (fun _ _ _ ↦ ruledSurface_section_line_inter_le_two S hnt ((join_eq_of_mem h12
        hl1 hl2) ▸ Plane.join_mem hZ₁.2 hZ₂.2 h12)) h12 h13 hl1 hl2 hl3 hZ₁ hZ₂ hZ₃).symm
    have hmem : ∀ {Z : P}, Z ∈ S.carrier ∩ (polarPlane3D S Y).carrier →
        spaceHarmonicReflection hXμ Z ∈ polarPlane3D S (spaceHarmonicReflection hXμ Y) :=
      fun ⟨hZS, hZpol⟩ ↦ by
        rw [mem_polarPlane3D_comm, polarPlane3D_of_mem S
          ((spaceHarmonicReflection_mem_ruledSurface_iff S hXS hXμ _).mpr hZS)]
        exact spaceHarmonicReflection_mem_tangentPlane S hXS hXμ hZS
          (polarPlane3D_of_mem S hZS ▸ (mem_polarPlane3D_comm S).mp hZpol)
    exact spaceHarmonicReflection_maps_plane hXμ hnc hZ₁.2 hZ₂.2 hZ₃.2
      (hmem hZ₁) (hmem hZ₂) (hmem hZ₃) hW

/-- Conjugation by `ρ_{X, polarLine2D π Q hX}` (`X ∉ C`) preserves `polarLine2D π Q`. -/
theorem polarLine2D_planeHarmonicReflection {π : Plane P L} (Q : Quadrangle π) {X : P}
    (hX : X ∈ π) (hXn : X ∉ harmonicCurve π Q) (hXx : X ∉ polarLine2D π Q hX)
    {Y : P} (hY : Y ∈ π) :
    polarLine2D π Q (planeHarmonicReflection_mem_plane hX (polarLine2D_in_plane π Q hX) hXx hY) =
      planeHarmonicReflectionLine hX (polarLine2D_in_plane π Q hX) hXx
        (polarLine2D_in_plane π Q hY) := by
  let S := liftSurface π Q; have hπ := liftSurface_not_isTangentPlane π Q
  have hXS : X ∉ S := fun h ↦ hXn (liftSurface_section_eq π Q ▸ ⟨h, hX⟩)
  have hXμ := not_mem_polarPlane3D_of_not_mem S hXS
  have hπμ := (polarPlane3D_ne_of_mem_nonTangent S hπ hX).symm
  have hline : polarLine2D π Q hX = planeMeetLine hπμ := by
    unfold polarLine2D harmonicCurvePolarityIso planePolarityLine ruledSurfaceSectionPolarityIso
    exact (eq_planeMeetLine_iff hπμ).mpr fun Z ↦ (mem_sectionPolarLine_iff S hπ hX).trans and_comm
  have hρ_eq : ∀ {Z : P} (hZ : Z ∈ π), planeHarmonicReflection hX (polarLine2D_in_plane π Q hX)
      hXx Z = spaceHarmonicReflection hXμ Z := fun {Z} hZ ↦
    (planeHarmonicReflection_mirror_congr hX (polarLine2D_in_plane π Q hX) hXx
      (planeMeetLine_lineInPlane_left hπμ) _ hline Z).trans
      (spaceHarmonicReflection_restrict_plane hXμ hX hπμ hZ).symm
  refine (eq_planeHarmonicReflectionLine_iff hX (polarLine2D_in_plane π Q hX) hXx
    (polarLine2D_in_plane π Q hY)).mpr ⟨polarLine2D_in_plane π Q _, fun W hW ↦ ?_⟩
  have hW' := planeHarmonicReflection_mem_plane hX (polarLine2D_in_plane π Q hX) hXx hW
  have hY' := planeHarmonicReflection_mem_plane hX (polarLine2D_in_plane π Q hX) hXx hY
  rw [← planePolarityLine_harmonicCurvePolarityIso π Q hY,
    ← planePolarityLine_harmonicCurvePolarityIso π Q hY']
  change W ∈ sectionPolarLine S hπ hY ↔
    planeHarmonicReflection hX (polarLine2D_in_plane π Q hX) hXx W ∈ sectionPolarLine S hπ hY'
  rw [mem_sectionPolarLine_iff, mem_sectionPolarLine_iff, and_iff_left hW, and_iff_left hW',
    hρ_eq hW, hρ_eq hY]
  exact ⟨fun h ↦ spaceHarmonicReflection_mem_polarPlane3D S hXS hXμ h, fun h ↦ by
    have h2 := spaceHarmonicReflection_mem_polarPlane3D S hXS hXμ h
    rwa [spaceHarmonicReflection_involutive, spaceHarmonicReflection_involutive] at h2⟩

private lemma polarLine2D_of_vertex_aux {π : Plane P L} (Q : Quadrangle π) {V : P} {t : L}
    (hV : V ∈ harmonicCurve π Q) (htπ : LineInPlane t π) (hVt : V ∈ t)
    (huniq : ∀ Z ∈ harmonicCurve π Q, Z ∈ t → Z = V) :
    polarLine2D π Q (harmonicCurve_subset_plane hV) = t := by
  by_contra hne; obtain ⟨X, hXt, hXV⟩ := exists_point_on_line_ne (P := P) t V
  have hXπ := htπ X hXt; have hXn : X ∉ harmonicCurve π Q := fun h ↦ hXV (huniq X h hXt)
  have hVπ := harmonicCurve_subset_plane hV; have hXp : X ∉ polarLine2D π Q hVπ := fun h ↦
    hne (line_eq_of_two_mem hXV hXt hVt h ((mem_polarLine2D_self_iff π Q hVπ).mpr hV)).symm
  obtain ⟨hXx, hiff⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q hXπ hXn
  exact (planeHarmonicReflection_ne_self_of_not_mem hXπ (polarLine2D_in_plane π Q hXπ) hXx
    hVπ hXV.symm (fun h ↦ hXp ((mem_polarLine2D_comm Q hXπ hVπ).mp h)))
    (huniq _ ((hiff V hVπ).mpr hV) ((join_eq_of_mem hXV.symm hVt hXt) ▸
      planeHarmonicReflection_mem_join hXπ (polarLine2D_in_plane π Q hXπ) hXx hVπ hXV.symm))

private lemma polarLine2D_of_quadrangle_vertices {π : Plane P L} (Q : Quadrangle π) :
    polarLine2D π Q Q.vA_mem = Q.tangentA ∧ polarLine2D π Q Q.vB_mem = Q.tangentB ∧
    polarLine2D π Q Q.vC_mem = Q.tangentC ∧ polarLine2D π Q Q.vD_mem = Q.tangentD :=
  ⟨polarLine2D_of_vertex_aux Q (vA_mem_harmonicCurve Q) Q.tangentA_in_plane Q.vA_mem_tangentA
     fun _ ↦ eq_vA_of_mem_harmonicCurve_mem_tangentA,
   polarLine2D_of_vertex_aux Q (vB_mem_harmonicCurve Q) Q.tangentB_in_plane Q.vB_mem_tangentB
     fun _ ↦ eq_vB_of_mem_harmonicCurve_mem_tangentB,
   polarLine2D_of_vertex_aux Q (vC_mem_harmonicCurve Q) Q.tangentC_in_plane Q.vC_mem_tangentC
     fun _ ↦ eq_vC_of_mem_harmonicCurve_mem_tangentC,
   polarLine2D_of_vertex_aux Q (vD_mem_harmonicCurve Q) Q.tangentD_in_plane Q.vD_mem_tangentD
     fun _ ↦ eq_vD_of_mem_harmonicCurve_mem_tangentD⟩

private lemma polarLine2D_tangentMeetAB {π : Plane P L} (Q : Quadrangle π) :
    polarLine2D π Q Q.tangentMeetAB_mem_plane = Q.diagAB := by
  obtain ⟨ha, hb, _⟩ := polarLine2D_of_quadrangle_vertices Q
  exact (join_eq_of_mem Q.vA_ne_vB ((mem_polarLine2D_comm Q Q.tangentMeetAB_mem_plane Q.vA_mem).mpr
    (ha ▸ Q.tangentMeetAB_mem_tangentA)) ((mem_polarLine2D_comm Q Q.tangentMeetAB_mem_plane
      Q.vB_mem).mpr (hb ▸ Q.tangentMeetAB_mem_tangentB))).symm.trans Q.diagAB_def.symm

/-- For `Z ∈ harmonicCurve π Q`, `polarLine2D π Q` agrees with `dualityEquiv π Q`. -/
theorem polarLine2D_of_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π) {Z : P}
    (hZ : Z ∈ harmonicCurve π Q) :
    polarLine2D π Q (harmonicCurve_subset_plane hZ) = (dualityEquiv π Q ⟨Z, hZ⟩ : L) := by
  obtain ⟨ha_eq, hb_eq, hc_eq, _⟩ := polarLine2D_of_quadrangle_vertices Q
  obtain ⟨⟨X, hX⟩, hXZ⟩ := (hcPointEquiv π Q).surjective ⟨Z, hZ⟩
  have hZ_eq : Z = hcPoint π Q ⟨X, hX⟩ := by
    have h1 := (congrArg Subtype.val hXZ).symm; rwa [hcPointEquiv_apply] at h1
  rw [show (dualityEquiv π Q ⟨Z, hZ⟩ : L) = hcTangentLine π Q ⟨X, hX⟩ from by
    rw [dualityEquiv_def, Equiv.trans_apply, (hcPointEquiv π Q).symm_apply_eq.mpr hXZ.symm,
      hcTangentLineEquiv_apply]]
  by_cases hXA : X = Q.vA
  · rw [(congrArg (hcTangentLine π Q) (Subtype.ext hXA)).trans (hcTangentLine_vA Q)]
    exact (polarLine2D_congr Q _ Q.vA_mem (hZ_eq.trans (hXA ▸ hcPoint_vA Q))).trans ha_eq
  by_cases hXB : X = Q.vB
  · rw [(congrArg (hcTangentLine π Q) (Subtype.ext hXB)).trans (hcTangentLine_vB Q)]
    exact (polarLine2D_congr Q _ Q.vB_mem (hZ_eq.trans (hXB ▸ hcPoint_vB Q))).trans hb_eq
  have habs := planePolarityAbsSet_harmonicCurvePolarityIso π Q
  obtain ⟨hXn, hXx, _, hpol_X⟩ := polarLine_join_eq_tangentMeet_reflection
    (harmonicCurvePolarityIso π Q) (isPolarity_harmonicCurvePolarityIso π Q)
    (harmonicCurvePolarityIso_refl Q) (fun l hl X₁ X₂ X₃ h1 h2 h3 ha1 ha2 ha3 ↦ by
      rw [habs] at ha1 ha2 ha3; exact harmonicCurve_line_inter_le_two π Q hl h1 h2 h3 ha1 ha2 ha3)
    Q.vA_ne_vB (habs ▸ vA_mem_harmonicCurve Q) (habs ▸ vB_mem_harmonicCurve Q)
    Q.tangentMeetAB_mem_plane
    ((planePolarityLine_harmonicCurvePolarityIso π Q _).trans (polarLine2D_tangentMeetAB Q))
    (Q.diagAB_def ▸ Q.tangentMeetAB_not_mem_diagAB) (Q.diagAB_def ▸ hX) hXA hXB
  have hXπ := Q.diagAB_in_plane X hX
  have hpol_X' : polarLine2D π Q hXπ = join (L := L) (Q.reflection_ne_tangentMeetAB hX) :=
    (planePolarityLine_harmonicCurvePolarityIso π Q hXπ).symm.trans hpol_X
  have hXx' : X ∉ polarLine2D π Q hXπ := (planePolarityLine_harmonicCurvePolarityIso π Q hXπ) ▸ hXx
  let mx := join (L := L) (Q.reflection_ne_tangentMeetAB hX)
  have hmxπ := Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _
    (lineHarmonicReflection_mem Q.vA_ne_vB hX)) (Q.reflection_ne_tangentMeetAB hX)
  have hXmx := Q.not_mem_join_tangentMeetAB_reflection hX hXA hXB
  have hpt_eq : Z = planeHarmonicReflection hXπ (polarLine2D_in_plane π Q hXπ) hXx' Q.vC :=
    hZ_eq.trans ((hcPoint_eq_planeHarmonicReflection Q hXA hXB).trans
      (planeHarmonicReflection_mirror_congr hXπ hmxπ hXmx (polarLine2D_in_plane π Q hXπ) hXx'
        hpol_X'.symm Q.vC))
  have htl_eq : hcTangentLine π Q ⟨X, hX⟩ = planeHarmonicReflectionLine hXπ
      (polarLine2D_in_plane π Q hXπ) hXx' (polarLine2D_in_plane π Q Q.vC_mem) := by
    rw [hcTangentLine_eq_planeHarmonicReflectionLine Q hXA hXB]
    refine (eq_planeHarmonicReflectionLine_iff hXπ (polarLine2D_in_plane π Q hXπ) hXx'
      (polarLine2D_in_plane π Q Q.vC_mem)).mpr
      ⟨planeHarmonicReflectionLine_in_plane hXπ hmxπ hXmx Q.tangentC_in_plane, fun W hWπ ↦ ?_⟩
    rw [← planeHarmonicReflection_mirror_congr hXπ hmxπ hXmx (polarLine2D_in_plane π Q hXπ) hXx'
      hpol_X'.symm W]
    exact (by rw [hc_eq] : W ∈ polarLine2D π Q Q.vC_mem ↔ W ∈ Q.tangentC).trans
      (mem_planeHarmonicReflectionLine_iff hXπ hmxπ hXmx Q.tangentC_in_plane hWπ).symm
  rw [htl_eq]
  exact (polarLine2D_congr Q _ (planeHarmonicReflection_mem_plane hXπ (polarLine2D_in_plane π Q hXπ)
    hXx' Q.vC_mem) hpt_eq).trans (polarLine2D_planeHarmonicReflection Q hXπ (habs ▸ hXn) hXx'
      Q.vC_mem)

/-- **Theorem `teo:Polaridad2D`** (`HarmonicCurves.tex`, lines 224–230). -/
theorem harmonicCurve_polarity {π : Plane P L} (Q : Quadrangle π) :
    Configuration.IsPolarity (harmonicCurvePolarityIso π Q) ∧
      (∀ (P₀ : P) (hP₀ : P₀ ∈ π), P₀ ∈ harmonicCurve π Q ↔ P₀ ∈ polarLine2D π Q hP₀) ∧
      (∀ (P₀ : P) (hP₀ : P₀ ∈ harmonicCurve π Q),
        polarLine2D π Q (harmonicCurve_subset_plane hP₀) = (dualityEquiv π Q ⟨P₀, hP₀⟩ : L)) ∧
      (∀ (P₀ : P) (hP₀ : P₀ ∈ π), P₀ ∉ harmonicCurve π Q →
        ∃ hPp : P₀ ∉ polarLine2D π Q hP₀, ∀ Y : P, Y ∈ π →
          (planeHarmonicReflection hP₀ (polarLine2D_in_plane π Q hP₀) hPp Y ∈ harmonicCurve π Q ↔
            Y ∈ harmonicCurve π Q)) :=
  ⟨isPolarity_harmonicCurvePolarityIso π Q, fun _ hP₀ ↦ (mem_polarLine2D_self_iff π Q hP₀).symm,
   fun _ hP₀ ↦ polarLine2D_of_mem_harmonicCurve Q hP₀,
   fun _ hP₀ hPn ↦ planeHarmonicReflection_mem_harmonicCurve_iff π Q hP₀ hPn⟩

/-- Equal harmonic curves have identical 2D polarities, polar lines, points, and tangents. -/
theorem polarLine2D_eq_of_harmonicCurve_eq {π : Plane P L} {Q₁ Q₂ : Quadrangle π}
    (heq : harmonicCurve π Q₁ = harmonicCurve π Q₂) :
    harmonicCurvePolarityIso π Q₁ = harmonicCurvePolarityIso π Q₂ ∧
    (∀ (X : P) (hX : X ∈ π), polarLine2D π Q₁ hX = polarLine2D π Q₂ hX) ∧
    (∀ (l : L) (hl : LineInPlane l π), polarPoint2D π Q₁ hl = polarPoint2D π Q₂ hl) ∧
    tangentBundle π Q₁ = tangentBundle π Q₂ := by
  have hiso : harmonicCurvePolarityIso π Q₁ = harmonicCurvePolarityIso π Q₂ := by
    symm; refine planePolarity_eq_of_absolute_eq Q₁ (harmonicCurvePolarityIso π Q₂)
      (isPolarity_harmonicCurvePolarityIso π Q₂) ((planePolarityAbsSet_harmonicCurvePolarityIso π
        Q₂).trans heq.symm) fun X hX hXn hXx Y hY ↦ ?_
    obtain ⟨hXx', hiff⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q₂ hX (heq ▸ hXn)
    rw [planeHarmonicReflection_mirror_congr hX _ hXx (polarLine2D_in_plane π Q₂ hX) hXx' rfl Y,
      heq]; exact hiff Y hY
  have hline : ∀ (X : P) (hX : X ∈ π), polarLine2D π Q₁ hX = polarLine2D π Q₂ hX :=
    fun X hX ↦ by simp only [polarLine2D_def, hiso]
  refine ⟨hiso, hline, fun l hl ↦ by simp only [polarPoint2D_def, hiso], ?_⟩
  have h_sub : ∀ {Q_a Q_b : Quadrangle π} (heq' : harmonicCurve π Q_a = harmonicCurve π Q_b)
      (hl_eq : ∀ (X : P) (hX : X ∈ π), polarLine2D π Q_a hX = polarLine2D π Q_b hX),
      ∀ l ∈ tangentBundle π Q_a, l ∈ tangentBundle π Q_b := fun {Q_a Q_b} heq' hl_eq l hl ↦ by
    obtain ⟨⟨Z, hZ⟩, hZl⟩ := (dualityEquiv π Q_a).surjective ⟨l, hl⟩
    have hl' : l = (dualityEquiv π Q_a ⟨Z, hZ⟩ : L) := (congrArg Subtype.val hZl).symm
    rw [hl', ← polarLine2D_of_mem_harmonicCurve Q_a hZ, hl_eq Z (harmonicCurve_subset_plane hZ),
      polarLine2D_of_mem_harmonicCurve Q_b (heq' ▸ hZ)]
    exact (dualityEquiv π Q_b ⟨Z, heq' ▸ hZ⟩).2
  ext l; exact ⟨h_sub heq hline l, h_sub heq.symm (fun X hX ↦ (hline X hX).symm) l⟩

private lemma exists_quadrangle_of_three_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π)
    {A C₀ B : P} (hAC : A ≠ C₀) (hAB : A ≠ B) (hCB : C₀ ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hC₀ : C₀ ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    ∃ Q' : Quadrangle π, Q'.vA = A ∧ Q'.vC = C₀ ∧ Q'.vB = B ∧
      Q'.tangentA = polarLine2D π Q (harmonicCurve_subset_plane hA) ∧
      Q'.tangentB = polarLine2D π Q (harmonicCurve_subset_plane hB) ∧
      harmonicCurve π Q' = harmonicCurve π Q := by
  have habs := planePolarityAbsSet_harmonicCurvePolarityIso π Q
  obtain ⟨Q', hQ'A, hQ'C, hQ'B, hQ'ta, hQ'tb, hQ'hc⟩ :=
    vS_gives_HC_of_three (harmonicCurvePolarityIso π Q) (isPolarity_harmonicCurvePolarityIso π Q)
      (harmonicCurvePolarityIso_refl Q) (fun l hl X₁ X₂ X₃ h1 h2 h3 ha1 ha2 ha3 ↦ by
        rw [habs] at ha1 ha2 ha3; exact harmonicCurve_line_inter_le_two π Q hl h1 h2 h3 ha1 ha2 ha3)
      hAC hAB hCB (habs ▸ hA) (habs ▸ hC₀) (habs ▸ hB)
  exact ⟨Q', hQ'A, hQ'C, hQ'B, hQ'ta, hQ'tb, hQ'hc.symm.trans habs⟩
private lemma tangentMeetAB_eq_of_polarLines {π : Plane P L} (Q Q' : Quadrangle π) {l : L}
    (hl : LineInPlane l π) (hA : Q'.vA ∈ harmonicCurve π Q) (hB : Q'.vB ∈ harmonicCurve π Q)
    (hQta : Q'.tangentA = polarLine2D π Q (harmonicCurve_subset_plane hA))
    (hQtb : Q'.tangentB = polarLine2D π Q (harmonicCurve_subset_plane hB))
    (hAl : Q'.vA ∈ l) (hBl : Q'.vB ∈ l) : Q'.tangentMeetAB = polarPoint2D π Q hl := by
  have hQ₀π := polarPoint2D_mem_plane π Q hl; have hpol := polarLine2D_polarPoint2D Q hl
  exact Q'.tangentMeetAB_def.trans (meetPoint_eq_of_mem Q'.tangentA_ne_tangentB
    (Plane.lines_meet Q'.tangentA_in_plane Q'.tangentB_in_plane)
    (hQta.symm ▸ (mem_polarLine2D_comm Q (harmonicCurve_subset_plane hA) hQ₀π).mpr
      (hpol.symm ▸ hAl))
    (hQtb.symm ▸ (mem_polarLine2D_comm Q (harmonicCurve_subset_plane hB) hQ₀π).mpr
      (hpol.symm ▸ hBl)))
private lemma not_mem_join_of_polarPoint2D {π : Plane P L} (Q : Quadrangle π) {A B : P}
    (hAB : A ≠ B) (hA : A ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) {l : L}
    (hl : LineInPlane l π) (hAl : A ∈ l) (hBl : B ∈ l) : polarPoint2D π Q hl ∉ l := fun h ↦ by
  let Q₀ := polarPoint2D π Q hl; have hQ₀π := polarPoint2D_mem_plane π Q hl
  have hpol_Q₀ : polarLine2D π Q hQ₀π = l := polarLine2D_polarPoint2D Q hl
  have hQ₀C : Q₀ ∈ harmonicCurve π Q := (mem_polarLine2D_self_iff π Q hQ₀π).mp (hpol_Q₀.symm ▸ h)
  exact hAB ((eq_of_mem_polarLine2D Q hA hQ₀C ((mem_polarLine2D_comm Q (harmonicCurve_subset_plane
    hA) hQ₀π).mpr (hpol_Q₀.symm ▸ hAl))).symm.trans (eq_of_mem_polarLine2D Q hB hQ₀C
    ((mem_polarLine2D_comm Q (harmonicCurve_subset_plane hB) hQ₀π).mpr (hpol_Q₀.symm ▸ hBl))))
private lemma vD_eq_of_three_quadrangle {π : Plane P L} (Q Q' : Quadrangle π) {l : L}
    (hl : LineInPlane l π) (hQ'A : Q'.vA ∈ harmonicCurve π Q) (hQ'B : Q'.vB ∈ harmonicCurve π Q)
    (hQ'ta : Q'.tangentA = polarLine2D π Q (harmonicCurve_subset_plane hQ'A))
    (hQ'tb : Q'.tangentB = polarLine2D π Q (harmonicCurve_subset_plane hQ'B))
    (hAl : Q'.vA ∈ l) (hBl : Q'.vB ∈ l) {C₀ : P} (hC' : Q'.vC = C₀)
    (hQ₀_not : polarPoint2D π Q hl ∉ l) :
    Q'.vD = planeHarmonicReflection (polarPoint2D_mem_plane π Q hl) hl hQ₀_not C₀ :=
  Q'.vD_eq_planeHarmonicReflection_vC.trans (planeHarmonicReflection_congr _ _ _ _ _ _
    (tangentMeetAB_eq_of_polarLines Q Q' hl hQ'A hQ'B hQ'ta hQ'tb hAl hBl)
    (line_eq_of_two_mem Q'.vA_ne_vB Q'.vA_mem_diagAB Q'.vB_mem_diagAB hAl hBl) hC')

/-- **Generating quadrangle characterization** (`HarmonicCurves.tex`, line 250). -/
theorem isGeneratingQuadrangle_iff {π : Plane P L} (Q Q' : Quadrangle π)
    (hA : Q'.vA ∈ harmonicCurve π Q) (hC : Q'.vC ∈ harmonicCurve π Q)
    (hB : Q'.vB ∈ harmonicCurve π Q) (hD : Q'.vD ∈ harmonicCurve π Q) :
    harmonicCurve π Q' = harmonicCurve π Q ↔
      polarPoint2D π Q Q'.diagAB_in_plane ∈ Q'.diagCD := by
  constructor
  · intro heq; obtain ⟨_, _, hpole, _⟩ := polarLine2D_eq_of_harmonicCurve_eq heq
    rw [← hpole Q'.diagAB Q'.diagAB_in_plane]
    have hpole_eq : polarPoint2D π Q' Q'.diagAB_in_plane = Q'.tangentMeetAB := by
      rw [← polarPoint2D_polarLine2D Q' Q'.tangentMeetAB_mem_plane]
      exact congrArg (fun l : PlaneLine π ↦ polarPoint2D π Q' l.2)
        (Subtype.ext (show (⟨Q'.diagAB, Q'.diagAB_in_plane⟩ : PlaneLine π).1 =
          polarLine2D π Q' Q'.tangentMeetAB_mem_plane from (polarLine2D_tangentMeetAB Q').symm))
    exact hpole_eq ▸ Q'.tangentMeetAB_mem_diagCD
  · intro hQ₀_mem; let Q₀ := polarPoint2D π Q Q'.diagAB_in_plane
    have hQ₀π := polarPoint2D_mem_plane π Q Q'.diagAB_in_plane
    have hpol_Q₀ := polarLine2D_polarPoint2D Q Q'.diagAB_in_plane
    have hQ₀_not_AB : Q₀ ∉ Q'.diagAB := not_mem_join_of_polarPoint2D Q Q'.vA_ne_vB hA hB
      Q'.diagAB_in_plane Q'.vA_mem_diagAB Q'.vB_mem_diagAB
    have hQ₀C : Q₀ ≠ Q'.vC := fun h ↦ hQ₀_not_AB (hpol_Q₀ ▸ (mem_polarLine2D_self_iff π Q hQ₀π).mpr
      (by dsimp only [Q₀] at h ⊢; rw [h]; exact hC))
    obtain ⟨hQ₀x, hiff⟩ := planeHarmonicReflection_mem_harmonicCurve_iff π Q hQ₀π
      (fun h ↦ hQ₀_not_AB (hpol_Q₀ ▸ (mem_polarLine2D_self_iff π Q hQ₀π).mpr h))
    let C' := planeHarmonicReflection hQ₀π Q'.diagAB_in_plane hQ₀_not_AB Q'.vC
    have hC'_C : C' ∈ harmonicCurve π Q := by
      dsimp only [C']; rw [planeHarmonicReflection_mirror_congr hQ₀π Q'.diagAB_in_plane hQ₀_not_AB
        (polarLine2D_in_plane π Q hQ₀π) hQ₀x hpol_Q₀.symm Q'.vC]
      exact (hiff Q'.vC Q'.vC_mem).mpr hC
    have hC'_eq_D : C' = Q'.vD := eq_of_le2 (fun _ _ _ ↦ harmonicCurve_line_inter_le_two π Q
        Q'.diagCD_in_plane) Q'.vC_ne_vD
      (planeHarmonicReflection_ne_self_of_not_mem hQ₀π Q'.diagAB_in_plane hQ₀_not_AB Q'.vC_mem
        hQ₀C.symm Q'.vC_not_mem_diagAB).symm Q'.vC_mem_diagCD Q'.vD_mem_diagCD
      ((join_eq_of_mem hQ₀C.symm Q'.vC_mem_diagCD hQ₀_mem) ▸
        planeHarmonicReflection_mem_join hQ₀π Q'.diagAB_in_plane hQ₀_not_AB Q'.vC_mem hQ₀C.symm)
      hC hD hC'_C
    have hQ₀_eq : Q₀ = Q'.tangentMeetAB := harmonicSet_unique
      ((@isHarmonicSet_swap_pairs P L _ _ _ Q'.center Q'.vC Q₀ Q'.vD
        (fun h ↦ hQ₀_not_AB (h ▸ Q'.center_mem_diagAB))
        (fun h ↦ Q'.vC_not_mem_diagAB (h.symm ▸ Q'.center_mem_diagAB)) hQ₀C.symm).mp
        (isHarmonicSet_swap_first_pair.mp (hC'_eq_D ▸ planeHarmonicReflection_isHarmonicSet hQ₀π
          Q'.diagAB_in_plane hQ₀_not_AB Q'.vC_mem hQ₀C.symm ((join_eq_of_mem hQ₀C.symm
            Q'.vC_mem_diagCD hQ₀_mem).symm ▸ Q'.center_mem_diagCD) Q'.center_mem_diagAB)))
      Q'.isHarmonicSet_tangentMeetAB
    obtain ⟨Q'', hQ''A, hQ''C, hQ''B, hQ''ta, hQ''tb, hQ''hc⟩ :=
      exists_quadrangle_of_three_mem_harmonicCurve Q Q'.vA_ne_vC Q'.vA_ne_vB Q'.vC_ne_vB hA hC hB
    have hQ''D : Q''.vD = Q'.vD := (vD_eq_of_three_quadrangle Q Q'' Q'.diagAB_in_plane
      (hQ''A ▸ hA) (hQ''B ▸ hB) (hQ''ta.trans (polarLine2D_congr Q _ _ hQ''A.symm))
      (hQ''tb.trans (polarLine2D_congr Q _ _ hQ''B.symm)) (hQ''A ▸ Q'.vA_mem_diagAB)
      (hQ''B ▸ Q'.vB_mem_diagAB) hQ''C hQ₀_not_AB).trans (Q'.vD_eq_planeHarmonicReflection_vC.trans
        (planeHarmonicReflection_congr _ _ _ _ _ _ hQ₀_eq.symm rfl rfl)).symm
    exact (Quadrangle.ext hQ''A hQ''C hQ''B hQ''D) ▸ hQ''hc

/-- **Generating quadrangle from any three points** (`HarmonicCurves.tex`, line 250). -/
theorem exists_generatingQuadrangle_of_three {π : Plane P L} (Q : Quadrangle π) {A C₀ B : P}
    (hAC : A ≠ C₀) (hAB : A ≠ B) (hCB : C₀ ≠ B)
    (hA : A ∈ harmonicCurve π Q) (hC₀ : C₀ ∈ harmonicCurve π Q) (hB : B ∈ harmonicCurve π Q) :
    let hAπ := harmonicCurve_subset_plane hA; let hBπ := harmonicCurve_subset_plane hB
    let q := join (L := L) hAB; let hqπ : LineInPlane q π := Plane.join_mem hAπ hBπ hAB
    let Q₀ := polarPoint2D π Q hqπ; have hQ₀π : Q₀ ∈ π := polarPoint2D_mem_plane π Q hqπ
    have hQ₀_not : Q₀ ∉ q := fun h ↦ by
      have hpol_Q₀ := polarLine2D_polarPoint2D Q hqπ
      have hQ₀C : Q₀ ∈ harmonicCurve π Q := (mem_polarLine2D_self_iff π Q hQ₀π).mp
        (hpol_Q₀.symm ▸ h)
      exact hAB ((eq_of_mem_polarLine2D Q hA hQ₀C ((mem_polarLine2D_comm Q hAπ hQ₀π).mpr
        (hpol_Q₀.symm ▸ mem_join_left hAB))).symm.trans (eq_of_mem_polarLine2D Q hB hQ₀C
        ((mem_polarLine2D_comm Q hBπ hQ₀π).mpr (hpol_Q₀.symm ▸ mem_join_right hAB))))
    let D := planeHarmonicReflection hQ₀π hqπ hQ₀_not C₀
    ∃ Q' : Quadrangle π, Q'.vA = A ∧ Q'.vC = C₀ ∧ Q'.vB = B ∧ Q'.vD = D ∧
      harmonicCurve π Q' = harmonicCurve π Q := by
  intro hAπ hBπ q hqπ Q₀ hQ₀π hQ₀_not D
  obtain ⟨Q', hQ'A, hQ'C, hQ'B, hQ'ta, hQ'tb, hQ'hc⟩ :=
    exists_quadrangle_of_three_mem_harmonicCurve Q hAC hAB hCB hA hC₀ hB
  exact ⟨Q', hQ'A, hQ'C, hQ'B, vD_eq_of_three_quadrangle Q Q' hqπ (hQ'A.symm ▸ hA)
    (hQ'B.symm ▸ hB) (hQ'ta.trans (polarLine2D_congr Q _ _ hQ'A.symm))
    (hQ'tb.trans (polarLine2D_congr Q _ _ hQ'B.symm)) (hQ'A ▸ mem_join_left hAB)
    (hQ'B ▸ mem_join_right hAB) hQ'C hQ₀_not, hQ'hc⟩

end Polarity2D

end Papers.arxiv_2410_16667
