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

public import Papers.arxiv_2410_16667.RuledSurface

/-!
# Equivalence of the Equipal Axiom and Pappus' Theorem

This module formalizes Theorem `Papus_Equipal` from Section 5 of Abreu and Bracho
(`arXiv:2410.16667v1`, `HarmonicCurves.tex`, lines 443–491):

- `pappusSide`, `pappusPoint`, `PappusAxiom`: Pappus' hexagon theorem in a plane `π` of a
  3-dimensional projective space.
- `equipal_iff_pappus`: synthetic 3-dimensional Dandelin-configuration proof over a tangent plane
  establishing that the Equipal Axiom holds if and only if Pappus' Theorem holds.

## Main declarations

- `Papers.«arxiv-2410.16667».pappusSide`, `pappusPoint`, `PappusAxiom`, `equipal_iff_pappus`
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section PappusDefinitions

variable {P L : Type*} [Membership P L] [ProjectiveSpace P L]

/-- A point `A ∈ b₀ \ {O}` and a point `B ∈ a₀` on distinct coplanar lines `a₀, b₀` meeting at
`O = a₀ ∧ b₀` are distinct. -/
lemma pappus_point_ne {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A B : P} (hAb₀ : A ∈ b₀)
    (hAO : A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hBa₀ : B ∈ a₀) : A ≠ B :=
  fun heq ↦ hAO ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr ⟨heq ▸ hBa₀, hAb₀⟩)

/-- The joining line `A ∨ B` of `A ∈ b₀ \ {O}` and `B ∈ a₀`. -/
noncomputable def pappusSide {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A B : P} (hAb₀ : A ∈ b₀)
    (hAO : A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hBa₀ : B ∈ a₀) : L :=
  join (pappus_point_ne ha₀ hb₀ hab₀ hAb₀ hAO hBa₀)

/-- `pappusSide` lies in the ambient plane `π`. -/
lemma pappusSide_lineInPlane {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A B : P} (hAb₀ : A ∈ b₀)
    (hAO : A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hBa₀ : B ∈ a₀) :
    LineInPlane (pappusSide ha₀ hb₀ hab₀ hAb₀ hAO hBa₀) π :=
  Plane.join_mem (hb₀ A hAb₀) (ha₀ B hBa₀) _

/-- Opposite cross-joins `A₁ ∨ B₂` and `A₂ ∨ B₁` in a Pappus configuration are distinct. -/
lemma pappusSide_ne {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A₁ A₂ B₁ B₂ : P}
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hA₁₂ : A₁ ≠ A₂)
    (hB₁ : B₁ ∈ a₀) (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) :
    pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ ≠ pappusSide ha₀ hb₀ hab₀ hA₂ hA₂O hB₁ := by
  intro heq
  have hA₁_mem : A₁ ∈ pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ := mem_join_left _
  have hB₂_mem : B₂ ∈ pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ := mem_join_right _
  have hA₂_mem : A₂ ∈ pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ := heq ▸ mem_join_left _
  have hline : pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ = b₀ :=
    (join_eq_of_mem hA₁₂ hA₁_mem hA₂_mem).symm.trans (join_eq_of_mem hA₁₂ hA₁ hA₂)
  exact hB₂O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr ⟨hB₂, hline ▸ hB₂_mem⟩)

/-- The *Pappus intersection point* `(A₁ ∨ B₂) ∧ (A₂ ∨ B₁)` of a pair of opposite cross-joins. -/
noncomputable def pappusPoint {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A₁ A₂ B₁ B₂ : P}
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hA₁₂ : A₁ ≠ A₂)
    (hB₁ : B₁ ∈ a₀) (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) :
    P :=
  meetPoint (pappusSide_ne ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O)
    (Plane.lines_meet (pappusSide_lineInPlane ha₀ hb₀ hab₀ hA₁ hA₁O hB₂)
      (pappusSide_lineInPlane ha₀ hb₀ hab₀ hA₂ hA₂O hB₁))

/-- `pappusPoint` lies on the first cross-join `A₁ ∨ B₂`. -/
lemma pappusPoint_mem_left {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A₁ A₂ B₁ B₂ : P}
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hA₁₂ : A₁ ≠ A₂)
    (hB₁ : B₁ ∈ a₀) (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) :
    pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O ∈
      pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ := meetPoint_mem_left _ _

/-- `pappusPoint` lies on the second cross-join `A₂ ∨ B₁`. -/
lemma pappusPoint_mem_right {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A₁ A₂ B₁ B₂ : P}
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hA₁₂ : A₁ ≠ A₂)
    (hB₁ : B₁ ∈ a₀) (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) :
    pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O ∈
      pappusSide ha₀ hb₀ hab₀ hA₂ hA₂O hB₁ := meetPoint_mem_right _ _

/-- `pappusPoint` lies in the ambient plane `π`. -/
lemma pappusPoint_mem_plane {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A₁ A₂ B₁ B₂ : P}
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hA₁₂ : A₁ ≠ A₂)
    (hB₁ : B₁ ∈ a₀) (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) :
    pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O ∈ π :=
  pappusSide_lineInPlane ha₀ hb₀ hab₀ hA₁ hA₁O hB₂ _
    (pappusPoint_mem_left ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O)

end PappusDefinitions

/-- **Pappus' Theorem**: For any two distinct coplanar lines `a₀, b₀` in a plane `π` meeting at
`O = a₀ ∧ b₀`, and pairwise distinct points `B₁, B₂, B₃ ∈ a₀ \ {O}` and
`A₁, A₂, A₃ ∈ b₀ \ {O}`, the three Pappus points `P₁ = (A₂ ∨ B₃) ∧ (A₃ ∨ B₂)`,
`P₂ = (A₃ ∨ B₁) ∧ (A₁ ∨ B₃)`, and `P₃ = (A₁ ∨ B₂) ∧ (A₂ ∨ B₁)` are collinear. -/
class PappusAxiom (P L : Type*) [Membership P L] [ProjectiveSpace3D P L] : Prop where
  /-- Collinearity of the three Pappus intersection points `P₁, P₂, P₃`. -/
  pappus :
    ∀ {π : Plane P L} {a₀ b₀ : L}
      (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
      {B₁ B₂ B₃ A₁ A₂ A₃ : P}
      (hB₁ : B₁ ∈ a₀) (hB₁O : B₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
      (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
      (hB₃ : B₃ ∈ a₀) (hB₃O : B₃ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)),
      B₁ ≠ B₂ → B₁ ≠ B₃ → B₂ ≠ B₃ →
      ∀ (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
        (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
        (hA₃ : A₃ ∈ b₀) (hA₃O : A₃ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
        (hA₁₂ : A₁ ≠ A₂) (hA₁₃ : A₁ ≠ A₃) (hA₂₃ : A₂ ≠ A₃),
        Collinear (L := L)
          (pappusPoint ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O)
          (pappusPoint ha₀ hb₀ hab₀ hA₃ hA₃O hA₁ hA₁O (Ne.symm hA₁₃) hB₃ hB₁ hB₁O)
          (pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O)

section EquivalenceProof

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma exists_off_plane_point (π : Plane P L) : ∃ Q : P, Q ∉ π := by
  obtain ⟨m₁, m₂, hskew⟩ := ProjectiveSpace.exists_skew_lines (P := P) (L := L)
  by_cases hm₁ : LineInPlane m₁ π
  · by_cases hm₂ : LineInPlane m₂ π
    · obtain ⟨x, hx₁, hx₂⟩ := Plane.lines_meet hm₁ hm₂
      exact False.elim (hskew x ⟨hx₁, hx₂⟩)
    · obtain ⟨a, b, _, hab, _, _, ha, hb, _⟩ := ProjectiveSpace.three_points_on_line (P := P) m₂
      by_cases haπ : a ∈ π
      · exact ⟨b, fun hbπ ↦ hm₂ ((join_eq_of_mem hab ha hb).symm ▸ Plane.join_mem haπ hbπ hab)⟩
      · exact ⟨a, haπ⟩
  · obtain ⟨a, b, _, hab, _, _, ha, hb, _⟩ := ProjectiveSpace.three_points_on_line (P := P) m₁
    by_cases haπ : a ∈ π
    · exact ⟨b, fun hbπ ↦ hm₁ ((join_eq_of_mem hab ha hb).symm ▸ Plane.join_mem haπ hbπ hab)⟩
    · exact ⟨a, haπ⟩

private lemma exists_off_two_planes_point (π₁ π₂ : Plane P L) : ∃ Q : P, Q ∉ π₁ ∧ Q ∉ π₂ := by
  obtain ⟨R, hR₂⟩ := exists_off_plane_point (P := P) (L := L) π₂
  by_cases hR₁ : R ∈ π₁
  · obtain ⟨S, hS₁⟩ := exists_off_plane_point (P := P) (L := L) π₁
    by_cases hS₂ : S ∈ π₂
    · have hRS : R ≠ S := fun h ↦ hR₂ (h ▸ hS₂)
      obtain ⟨Q, hQ_mem, hQR, hQS⟩ :=
        exists_third_point_on_line (P := P) (join (L := L) hRS) R S
      refine ⟨Q, fun hQ₁ ↦ hS₁ ?_, fun hQ₂ ↦ hR₂ ?_⟩
      · have hQR_π₁ : LineInPlane (join (L := L) hQR) π₁ := Plane.join_mem hQ₁ hR₁ hQR
        exact hQR_π₁ S
          (join_eq_of_mem hQR hQ_mem (mem_join_left (L := L) hRS) ▸ mem_join_right (L := L) hRS)
      · have hQS_π₂ : LineInPlane (join (L := L) hQS) π₂ := Plane.join_mem hQ₂ hS₂ hQS
        exact hQS_π₂ R
          (join_eq_of_mem hQS hQ_mem (mem_join_right (L := L) hRS) ▸ mem_join_left (L := L) hRS)
    · exact ⟨S, hS₁, hS₂⟩
  · exact ⟨R, hR₁, hR₂⟩

private lemma line_skew_base_of_off_plane {π : Plane P L} {a₀ b₀ a : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A : P} (hAb₀ : A ∈ b₀) (hAO : A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (haπ : ¬ LineInPlane a π) (hAa : A ∈ a) : GeneratingPair (P := P) a₀ a := by
  intro X ⟨hXa₀, hXa⟩
  have hXA : X ≠ A := fun h ↦ hAO ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
    ⟨h ▸ hXa₀, hAb₀⟩)
  exact haπ ((join_eq_of_mem hXA hXa hAa).symm ▸ Plane.join_mem (ha₀ X hXa₀) (hb₀ A hAb₀) hXA)

private lemma exists_generating_triple_over_plane {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A₁ A₂ : P}
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hA₁₂ : A₁ ≠ A₂) :
    ∃ a₁ a₂ : L, InGeneralPosition3 (P := P) a₀ a₁ a₂ ∧
      ¬ LineInPlane a₁ π ∧ A₁ ∈ a₁ ∧ ¬ LineInPlane a₂ π ∧ A₂ ∈ a₂ := by
  obtain ⟨Q₁, hQ₁π⟩ := exists_off_plane_point (P := P) (L := L) π
  have hQ₁A₁ : Q₁ ≠ A₁ := fun h ↦ hQ₁π (h ▸ hb₀ A₁ hA₁)
  let a₁ := join (L := L) hQ₁A₁
  have hA₁a₁ : A₁ ∈ a₁ := mem_join_right hQ₁A₁
  have ha₁π : ¬ LineInPlane a₁ π := fun h ↦ hQ₁π (h Q₁ (mem_join_left hQ₁A₁))
  have ha₀₁ := line_skew_base_of_off_plane ha₀ hb₀ hab₀ hA₁ hA₁O ha₁π hA₁a₁
  have hA₂_not_a₁ : A₂ ∉ a₁ := fun hA₂a₁ ↦ ha₁π ((join_eq_of_mem hA₁₂ hA₁a₁ hA₂a₁).symm ▸
    Plane.join_mem (hb₀ A₁ hA₁) (hb₀ A₂ hA₂) hA₁₂)
  let α₁ := planeOfLinePoint a₁ hA₂_not_a₁
  obtain ⟨Q₂, hQ₂π, hQ₂α₁⟩ := exists_off_two_planes_point (P := P) (L := L) π α₁
  have hQ₂A₂ : Q₂ ≠ A₂ := fun h ↦ hQ₂π (h ▸ hb₀ A₂ hA₂)
  let a₂ := join (L := L) hQ₂A₂
  have hA₂a₂ : A₂ ∈ a₂ := mem_join_right hQ₂A₂
  have ha₂π : ¬ LineInPlane a₂ π := fun h ↦ hQ₂π (h Q₂ (mem_join_left hQ₂A₂))
  have ha₀₂ := line_skew_base_of_off_plane ha₀ hb₀ hab₀ hA₂ hA₂O ha₂π hA₂a₂
  have ha₁₂ : GeneratingPair (P := P) a₁ a₂ := by
    intro Y ⟨hYa₁, hYa₂⟩
    have hYA₂ : Y ≠ A₂ := fun h ↦ hA₂_not_a₁ (h ▸ hYa₁)
    have ha₂α₁ : LineInPlane a₂ α₁ := (join_eq_of_mem hYA₂ hYa₂ hA₂a₂).symm ▸
      Plane.join_mem (lineInPlane_planeOfLinePoint a₁ hA₂_not_a₁ Y hYa₁)
        (point_mem_planeOfLinePoint a₁ hA₂_not_a₁) hYA₂
    exact hQ₂α₁ (ha₂α₁ Q₂ (mem_join_left hQ₂A₂))
  exact ⟨a₁, a₂, ⟨ha₀₁, ha₀₂, ha₁₂⟩, ha₁π, hA₁a₁, ha₂π, hA₂a₂⟩

private lemma dandelin_line_ne {π : Plane P L} {a b : L} {A B : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hAB : A ≠ B)
    (haπ : ¬ LineInPlane a π) (hAa : A ∈ a) (hBb : B ∈ b) : a ≠ b :=
  fun heq ↦ haπ ((join_eq_of_mem hAB hAa (heq ▸ hBb)).symm ▸ Plane.join_mem hAπ hBπ hAB)

private lemma dandelin_point_not_mem_plane {π : Plane P L} {a b : L} {A B : P}
    (hAπ : A ∈ π) (hBπ : B ∈ π) (hAB : A ≠ B)
    (haπ : ¬ LineInPlane a π) (hbπ : ¬ LineInPlane b π)
    (hAa : A ∈ a) (hBb : B ∈ b) {D : P} (hDa : D ∈ a) (hDb : D ∈ b) : D ∉ π := by
  intro hDπ
  have hDA : D = A := by
    by_contra hne
    exact haπ ((join_eq_of_mem hne hDa hAa).symm ▸ Plane.join_mem hDπ hAπ hne)
  have hDB : D = B := by
    by_contra hne
    exact hbπ ((join_eq_of_mem hne hDb hBb).symm ▸ Plane.join_mem hDπ hBπ hne)
  exact hAB (hDA.symm.trans hDB)

private lemma eq_planeMeetLine_of_lineInPlane {π₁ π₂ : Plane P L} {l : L}
    (hπ : π₁ ≠ π₂) (hl₁ : LineInPlane l π₁) (hl₂ : LineInPlane l π₂) :
    l = planeMeetLine hπ :=
  (eq_planeMeetLine_iff hπ).mpr fun x ↦
    ⟨fun hx ↦ ⟨hl₁ x hx, hl₂ x hx⟩, fun ⟨hx₁, hx₂⟩ ↦ by
      by_contra hxl
      exact hπ ((Plane.eq_of_line_point hl₁ hx₁ hxl).trans
        (Plane.eq_of_line_point hl₂ hx₂ hxl).symm)⟩

private lemma mem_pappusSide_of_mem_dandelin_plane {π : Plane P L} {a₀ b₀ a b : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {A B : P} (hAb₀ : A ∈ b₀) (hAO : A ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hBa₀ : B ∈ a₀)
    (haπ : ¬ LineInPlane a π) (hAa : A ∈ a) (hBb : B ∈ b)
    (hab : a ≠ b) (hm : LinesMeet (P := P) a b)
    {W : P} (hWπ : W ∈ π) (hW_plane : W ∈ planeOfIntersectingLines hab hm) :
    W ∈ pappusSide ha₀ hb₀ hab₀ hAb₀ hAO hBa₀ := by
  let σ := planeOfIntersectingLines hab hm
  have hside_σ : LineInPlane (pappusSide ha₀ hb₀ hab₀ hAb₀ hAO hBa₀) σ :=
    Plane.join_mem (left_lineInPlane_planeOfIntersectingLines hab hm A hAa)
      (right_lineInPlane_planeOfIntersectingLines hab hm B hBb) _
  have hσπ : σ ≠ π := fun heq ↦ haπ (heq ▸ left_lineInPlane_planeOfIntersectingLines hab hm)
  rw [eq_planeMeetLine_of_lineInPlane hσπ hside_σ
    (pappusSide_lineInPlane ha₀ hb₀ hab₀ hAb₀ hAO hBa₀)]
  exact (mem_planeMeetLine_iff hσπ).mpr ⟨hW_plane, hWπ⟩

private lemma dandelin_diag_meet_eq_pappusPoint {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {Aj Ak Bj Bk : P}
    (hAj : Aj ∈ b₀) (hAjO : Aj ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hAk : Ak ∈ b₀) (hAkO : Ak ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hAjk : Aj ≠ Ak)
    (hBj : Bj ∈ a₀) (hBk : Bk ∈ a₀) (hBkO : Bk ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    {aj ak bj bk : L}
    (hajπ : ¬ LineInPlane aj π) (hakπ : ¬ LineInPlane ak π)
    (hbjπ : ¬ LineInPlane bj π) (hbkπ : ¬ LineInPlane bk π)
    (hAjaj : Aj ∈ aj) (hAkak : Ak ∈ ak) (hBjbj : Bj ∈ bj) (hBkbk : Bk ∈ bk)
    (hskew_a : GeneratingPair (P := P) aj ak)
    (hm_jj : LinesMeet (P := P) aj bj) (hm_kk : LinesMeet (P := P) ak bk)
    (hm_jk : LinesMeet (P := P) aj bk) (hm_kj : LinesMeet (P := P) ak bj) :
    ∃ (Djj Dkk : P) (hD : Djj ≠ Dkk) (hdπ : ¬ LineInPlane (join (L := L) hD) π),
      Djj ∈ aj ∧ Djj ∈ bj ∧ Dkk ∈ ak ∧ Dkk ∈ bk ∧
      planeMeetPoint hdπ = pappusPoint ha₀ hb₀ hab₀ hAj hAjO hAk hAkO hAjk hBj hBk hBkO := by
  have haj_ne_bj := dandelin_line_ne (hb₀ Aj hAj) (ha₀ Bj hBj)
    (pappus_point_ne ha₀ hb₀ hab₀ hAj hAjO hBj) hajπ hAjaj hBjbj
  have hak_ne_bk := dandelin_line_ne (hb₀ Ak hAk) (ha₀ Bk hBk)
    (pappus_point_ne ha₀ hb₀ hab₀ hAk hAkO hBk) hakπ hAkak hBkbk
  have haj_ne_bk := dandelin_line_ne (hb₀ Aj hAj) (ha₀ Bk hBk)
    (pappus_point_ne ha₀ hb₀ hab₀ hAj hAjO hBk) hajπ hAjaj hBkbk
  have hak_ne_bj := dandelin_line_ne (hb₀ Ak hAk) (ha₀ Bj hBj)
    (pappus_point_ne ha₀ hb₀ hab₀ hAk hAkO hBj) hakπ hAkak hBjbj
  let Djj := meetPoint haj_ne_bj hm_jj
  let Dkk := meetPoint hak_ne_bk hm_kk
  have hDjj_aj : Djj ∈ aj := meetPoint_mem_left _ _
  have hDjj_bj : Djj ∈ bj := meetPoint_mem_right _ _
  have hDkk_ak : Dkk ∈ ak := meetPoint_mem_left _ _
  have hDkk_bk : Dkk ∈ bk := meetPoint_mem_right _ _
  have hDjjπ : Djj ∉ π := dandelin_point_not_mem_plane (hb₀ Aj hAj) (ha₀ Bj hBj)
    (pappus_point_ne ha₀ hb₀ hab₀ hAj hAjO hBj) hajπ hbjπ hAjaj hBjbj hDjj_aj hDjj_bj
  have hDkkπ : Dkk ∉ π := dandelin_point_not_mem_plane (hb₀ Ak hAk) (ha₀ Bk hBk)
    (pappus_point_ne ha₀ hb₀ hab₀ hAk hAkO hBk) hakπ hbkπ hAkak hBkbk hDkk_ak hDkk_bk
  have hD : Djj ≠ Dkk := fun heq ↦ hskew_a Djj ⟨hDjj_aj, heq ▸ hDkk_ak⟩
  let d := join (L := L) hD
  have hdπ : ¬ LineInPlane d π := fun hd ↦ hDjjπ (hd Djj (mem_join_left hD))
  let W := planeMeetPoint hdπ
  have hWd : W ∈ d := planeMeetPoint_mem_line hdπ
  have hWπ : W ∈ π := planeMeetPoint_mem_plane hdπ
  have hd_jk : LineInPlane d (planeOfIntersectingLines haj_ne_bk hm_jk) := Plane.join_mem
    (left_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk Djj hDjj_aj)
    (right_lineInPlane_planeOfIntersectingLines haj_ne_bk hm_jk Dkk hDkk_bk) hD
  have hd_kj : LineInPlane d (planeOfIntersectingLines hak_ne_bj hm_kj) := Plane.join_mem
    (right_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj Djj hDjj_bj)
    (left_lineInPlane_planeOfIntersectingLines hak_ne_bj hm_kj Dkk hDkk_ak) hD
  refine ⟨Djj, Dkk, hD, hdπ, hDjj_aj, hDjj_bj, hDkk_ak, hDkk_bk,
    (eq_meetPoint_iff (pappusSide_ne ha₀ hb₀ hab₀ hAj hAjO hAk hAkO hAjk hBj hBk hBkO) _).mpr
      ⟨mem_pappusSide_of_mem_dandelin_plane ha₀ hb₀ hab₀ hAj hAjO hBk
          hajπ hAjaj hBkbk haj_ne_bk hm_jk hWπ (hd_jk W hWd),
        mem_pappusSide_of_mem_dandelin_plane ha₀ hb₀ hab₀ hAk hAkO hBj
          hakπ hAkak hBjbj hak_ne_bj hm_kj hWπ (hd_kj W hWd)⟩⟩

private theorem pappus_of_equipal [EquipalAxiom P L] : PappusAxiom P L where
  pappus {π a₀ b₀} ha₀ hb₀ hab₀ {B₁ B₂ B₃ A₁ A₂ A₃}
      hB₁ hB₁O hB₂ hB₂O hB₃ hB₃O hB₁₂ hB₁₃ hB₂₃
      hA₁ hA₁O hA₂ hA₂O hA₃ hA₃O hA₁₂ hA₁₃ hA₂₃ := by
    let O := meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)
    have hOa₀ : O ∈ a₀ := meetPoint_mem_left _ _
    have hOb₀ : O ∈ b₀ := meetPoint_mem_right _ _
    obtain ⟨a₁, a₂, hgp_a, ha₁π, hA₁a₁, ha₂π, hA₂a₂⟩ :=
      exists_generating_triple_over_plane ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂
    have hb₀_in : b₀ ∈ TransversalRuling (P := P) a₀ a₁ a₂ :=
      ⟨⟨O, hOb₀, hOa₀⟩, ⟨A₁, hA₁, hA₁a₁⟩, ⟨A₂, hA₂, hA₂a₂⟩⟩
    let b₁ := uniqueRuleThroughPoint hgp_a hB₁
    let b₂ := uniqueRuleThroughPoint hgp_a hB₂
    let b₃ := uniqueRuleThroughPoint hgp_a hB₃
    have hb₁_in := uniqueRuleThroughPoint_mem_transversalRuling hgp_a hB₁
    have hb₂_in := uniqueRuleThroughPoint_mem_transversalRuling hgp_a hB₂
    have hb₃_in := uniqueRuleThroughPoint_mem_transversalRuling hgp_a hB₃
    have hb₀_eq := (eq_uniqueRuleThroughPoint_iff hgp_a hOa₀).mpr ⟨hb₀_in, hOb₀⟩
    have hb₀₁ : b₀ ≠ b₁ := fun h ↦ hB₁O
      ((uniqueRuleThroughPoint_injective hgp_a hOa₀ hB₁ (hb₀_eq.symm.trans h)).symm)
    have hb₀₂ : b₀ ≠ b₂ := fun h ↦ hB₂O
      ((uniqueRuleThroughPoint_injective hgp_a hOa₀ hB₂ (hb₀_eq.symm.trans h)).symm)
    have hb₀₃ : b₀ ≠ b₃ := fun h ↦ hB₃O
      ((uniqueRuleThroughPoint_injective hgp_a hOa₀ hB₃ (hb₀_eq.symm.trans h)).symm)
    have hgp_b12 := inGeneralPosition3_of_mem_transversalRuling hgp_a hb₀_in hb₁_in hb₂_in
      hb₀₁ hb₀₂ (fun h ↦ hB₁₂ (uniqueRuleThroughPoint_injective hgp_a hB₁ hB₂ h))
    have hgp_b13 := inGeneralPosition3_of_mem_transversalRuling hgp_a hb₀_in hb₁_in hb₃_in
      hb₀₁ hb₀₃ (fun h ↦ hB₁₃ (uniqueRuleThroughPoint_injective hgp_a hB₁ hB₃ h))
    let a₃ := uniqueRuleThroughPoint hgp_b12 hA₃
    have ha₃_in := uniqueRuleThroughPoint_mem_transversalRuling hgp_b12 hA₃
    obtain ⟨ha₀_b, ha₁_b, ha₂_b⟩ := mem_transversalRuling_symm hb₀_in hb₁_in hb₂_in
    obtain ⟨ha₀_b', ha₁_b', ha₂_b'⟩ := mem_transversalRuling_symm hb₀_in hb₁_in hb₃_in
    have ha₀_eq := (eq_uniqueRuleThroughPoint_iff hgp_b12 hOb₀).mpr ⟨ha₀_b, hOa₀⟩
    have ha₁_eq := (eq_uniqueRuleThroughPoint_iff hgp_b12 hA₁).mpr ⟨ha₁_b, hA₁a₁⟩
    have ha₂_eq := (eq_uniqueRuleThroughPoint_iff hgp_b12 hA₂).mpr ⟨ha₂_b, hA₂a₂⟩
    have ha₁₃ : a₁ ≠ a₃ := fun h ↦ hA₁₃
      (uniqueRuleThroughPoint_injective hgp_b12 hA₁ hA₃ (ha₁_eq.symm.trans h))
    have ha₂₃ : a₂ ≠ a₃ := fun h ↦ hA₂₃
      (uniqueRuleThroughPoint_injective hgp_b12 hA₂ hA₃ (ha₂_eq.symm.trans h))
    have ha₃_in' : a₃ ∈ TransversalRuling (P := P) b₀ b₁ b₃ :=
      (EquipalAxiom.unique_ruling hgp_a hgp_b12 hgp_b13
        ha₀_b ha₁_b ha₂_b ha₀_b' ha₁_b' ha₂_b') ▸ ha₃_in
    have hb₁π : ¬ LineInPlane b₁ π := fun h ↦ hgp_b12.1.not_linesMeet (Plane.lines_meet hb₀ h)
    have hb₂π : ¬ LineInPlane b₂ π := fun h ↦ hgp_b12.2.1.not_linesMeet (Plane.lines_meet hb₀ h)
    have hb₃π : ¬ LineInPlane b₃ π := fun h ↦ hgp_b13.2.1.not_linesMeet (Plane.lines_meet hb₀ h)
    have ha₃π : ¬ LineInPlane a₃ π := fun h ↦
      (pairwise_skew_of_mem_transversalRuling hgp_b12 ha₀_b ha₃_in
        (fun heq ↦ hA₃O ((uniqueRuleThroughPoint_injective hgp_b12 hOb₀ hA₃
          (ha₀_eq.symm.trans heq)).symm))).not_linesMeet (Plane.lines_meet ha₀ h)
    have ha₁₃_skew := pairwise_skew_of_mem_transversalRuling hgp_b12 ha₁_b ha₃_in ha₁₃
    have ha₂₃_skew := pairwise_skew_of_mem_transversalRuling hgp_b12 ha₂_b ha₃_in ha₂₃
    obtain ⟨D₂₂, D₃₃, hD23, hd23π, hD22_a2, hD22_b2, hD33_a3, hD33_b3, hP1⟩ :=
      dandelin_diag_meet_eq_pappusPoint ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O
        ha₂π ha₃π hb₂π hb₃π hA₂a₂ (mem_uniqueRuleThroughPoint hgp_b12 hA₃)
        (mem_uniqueRuleThroughPoint hgp_a hB₂) (mem_uniqueRuleThroughPoint hgp_a hB₃) ha₂₃_skew
        hb₂_in.2.2.symm ha₃_in'.2.2 hb₃_in.2.2.symm ha₃_in.2.2
    obtain ⟨D₃₃', D₁₁, hD31, hd31π, hD33'_a3, hD33'_b3, hD11_a1, hD11_b1, hP2⟩ :=
      dandelin_diag_meet_eq_pappusPoint ha₀ hb₀ hab₀ hA₃ hA₃O hA₁ hA₁O (Ne.symm hA₁₃)
        hB₃ hB₁ hB₁O ha₃π ha₁π hb₃π hb₁π (mem_uniqueRuleThroughPoint hgp_b12 hA₃) hA₁a₁
        (mem_uniqueRuleThroughPoint hgp_a hB₃) (mem_uniqueRuleThroughPoint hgp_a hB₁)
        ha₁₃_skew.symm ha₃_in'.2.2 hb₁_in.2.1.symm ha₃_in.2.1 hb₃_in.2.1.symm
    obtain ⟨D₁₁', D₂₂', hD12, hd12π, hD11'_a1, hD11'_b1, hD22'_a2, hD22'_b2, hP3⟩ :=
      dandelin_diag_meet_eq_pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O
        ha₁π ha₂π hb₁π hb₂π hA₁a₁ hA₂a₂
        (mem_uniqueRuleThroughPoint hgp_a hB₁) (mem_uniqueRuleThroughPoint hgp_a hB₂) hgp_a.2.2
        hb₁_in.2.1.symm hb₂_in.2.2.symm hb₂_in.2.1.symm hb₁_in.2.2.symm
    have h11_eq : D₁₁' = D₁₁ := Configuration.PartialLinear.eq_of_ne_line
      (dandelin_line_ne (hb₀ A₁ hA₁) (ha₀ B₁ hB₁) (pappus_point_ne ha₀ hb₀ hab₀ hA₁ hA₁O hB₁)
        ha₁π hA₁a₁ (mem_uniqueRuleThroughPoint hgp_a hB₁)) hD11'_a1 hD11_a1 hD11'_b1 hD11_b1
    have h22_eq : D₂₂' = D₂₂ := Configuration.PartialLinear.eq_of_ne_line
      (dandelin_line_ne (hb₀ A₂ hA₂) (ha₀ B₂ hB₂) (pappus_point_ne ha₀ hb₀ hab₀ hA₂ hA₂O hB₂)
        ha₂π hA₂a₂ (mem_uniqueRuleThroughPoint hgp_a hB₂)) hD22'_a2 hD22_a2 hD22'_b2 hD22_b2
    have h33_eq : D₃₃' = D₃₃ := Configuration.PartialLinear.eq_of_ne_line
      (dandelin_line_ne (hb₀ A₃ hA₃) (ha₀ B₃ hB₃) (pappus_point_ne ha₀ hb₀ hab₀ hA₃ hA₃O hB₃)
        ha₃π (mem_uniqueRuleThroughPoint hgp_b12 hA₃) (mem_uniqueRuleThroughPoint hgp_a hB₃))
      hD33'_a3 hD33_a3 hD33'_b3 hD33_b3
    rw [← hP1, ← hP2, ← hP3]
    by_cases hcol : Collinear (L := L) D₁₁ D₂₂ D₃₃
    · obtain ⟨d, hd1, hd2, hd3⟩ := hcol
      refine ⟨d, (join_eq_of_mem hD23 hd2 hd3) ▸ planeMeetPoint_mem_line hd23π,
        (join_eq_of_mem hD31 (h33_eq ▸ hd3) hd1) ▸ planeMeetPoint_mem_line hd31π,
        (join_eq_of_mem hD12 (h11_eq ▸ hd1) (h22_eq ▸ hd2)) ▸ planeMeetPoint_mem_line hd12π⟩
    · let δ := planeOfThreePoints hcol
      have hδπ : δ ≠ π := fun h ↦ dandelin_point_not_mem_plane (hb₀ A₁ hA₁) (ha₀ B₁ hB₁)
        (pappus_point_ne ha₀ hb₀ hab₀ hA₁ hA₁O hB₁) ha₁π hb₁π hA₁a₁
        (mem_uniqueRuleThroughPoint hgp_a hB₁) hD11_a1 hD11_b1
        (h ▸ mem_planeOfThreePoints_first hcol)
      have hD33'δ : D₃₃' ∈ δ := by rw [h33_eq]; exact mem_planeOfThreePoints_third hcol
      have hD11'δ : D₁₁' ∈ δ := by rw [h11_eq]; exact mem_planeOfThreePoints_first hcol
      have hD22'δ : D₂₂' ∈ δ := by rw [h22_eq]; exact mem_planeOfThreePoints_second hcol
      refine ⟨planeMeetLine hδπ,
        (mem_planeMeetLine_iff hδπ).mpr ⟨Plane.join_mem (mem_planeOfThreePoints_second hcol)
          (mem_planeOfThreePoints_third hcol) hD23 _ (planeMeetPoint_mem_line hd23π),
          planeMeetPoint_mem_plane hd23π⟩,
        (mem_planeMeetLine_iff hδπ).mpr ⟨Plane.join_mem hD33'δ
          (mem_planeOfThreePoints_first hcol) hD31 _ (planeMeetPoint_mem_line hd31π),
          planeMeetPoint_mem_plane hd31π⟩,
        (mem_planeMeetLine_iff hδπ).mpr ⟨Plane.join_mem hD11'δ hD22'δ hD12 _
          (planeMeetPoint_mem_line hd12π), planeMeetPoint_mem_plane hd12π⟩⟩

private lemma pappusPoint_one_ne_three {π : Plane P L} {a₀ b₀ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {B₁ B₂ B₃ A₁ A₂ A₃ : P}
    (hB₁ : B₁ ∈ a₀) (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hB₃ : B₃ ∈ a₀) (hB₃O : B₃ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀)) (hB₂₃ : B₂ ≠ B₃)
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₃ : A₃ ∈ b₀) (hA₃O : A₃ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₁₂ : A₁ ≠ A₂) (hA₁₃ : A₁ ≠ A₃) (hA₂₃ : A₂ ≠ A₃) :
    pappusPoint ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O ≠
      pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O := by
  intro heq
  let P₁ := pappusPoint ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O
  let s₃₂ := pappusSide ha₀ hb₀ hab₀ hA₃ hA₃O hB₂
  let s₁₂ := pappusSide ha₀ hb₀ hab₀ hA₁ hA₁O hB₂
  have hP₁_s₃₂ := pappusPoint_mem_right ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O
  have hP₁_s₁₂ : P₁ ∈ s₁₂ := by
    change pappusPoint ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O ∈ s₁₂
    rw [heq]
    exact pappusPoint_mem_left ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O
  have hs_ne : s₃₂ ≠ s₁₂ := by
    intro hs_eq
    have hA₃_s₁₂ : A₃ ∈ s₁₂ := hs_eq ▸ mem_join_left _
    have hline : s₁₂ = b₀ :=
      (join_eq_of_mem (Ne.symm hA₁₃) hA₃_s₁₂ (mem_join_left _)).symm.trans
        (join_eq_of_mem (Ne.symm hA₁₃) hA₃ hA₁)
    exact hB₂O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨hB₂, hline ▸ mem_join_right _⟩)
  have hP₁_eq_B₂ : P₁ = B₂ :=
    Configuration.PartialLinear.eq_of_ne_line hs_ne hP₁_s₃₂ (mem_join_right _)
      hP₁_s₁₂ (mem_join_right _)
  have hB₂_s₂₃ : B₂ ∈ pappusSide ha₀ hb₀ hab₀ hA₂ hA₂O hB₃ :=
    hP₁_eq_B₂ ▸ pappusPoint_mem_left ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O
  have hline_a₀ : pappusSide ha₀ hb₀ hab₀ hA₂ hA₂O hB₃ = a₀ :=
    (join_eq_of_mem hB₂₃ hB₂_s₂₃ (mem_join_right _)).symm.trans (join_eq_of_mem hB₂₃ hB₂ hB₃)
  exact hA₂O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
    ⟨hline_a₀ ▸ mem_join_left _, hA₂⟩)

private lemma linesMeet_last_of_eight_line_pappus [PappusAxiom P L]
    {π : Plane P L} {a₀ b₀ a₁ a₂ a₃ b₁ b₂ b₃ : L}
    (ha₀ : LineInPlane a₀ π) (hb₀ : LineInPlane b₀ π) (hab₀ : a₀ ≠ b₀)
    {B₁ B₂ B₃ A₁ A₂ A₃ : P}
    (hB₁ : B₁ ∈ a₀) (hB₁O : B₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hB₂ : B₂ ∈ a₀) (hB₂O : B₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hB₃ : B₃ ∈ a₀) (hB₃O : B₃ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hB₁₂ : B₁ ≠ B₂) (hB₁₃ : B₁ ≠ B₃) (hB₂₃ : B₂ ≠ B₃)
    (hA₁ : A₁ ∈ b₀) (hA₁O : A₁ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₂ : A₂ ∈ b₀) (hA₂O : A₂ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₃ : A₃ ∈ b₀) (hA₃O : A₃ ≠ meetPoint hab₀ (Plane.lines_meet ha₀ hb₀))
    (hA₁₂ : A₁ ≠ A₂) (hA₁₃ : A₁ ≠ A₃) (hA₂₃ : A₂ ≠ A₃)
    (ha₁π : ¬ LineInPlane a₁ π) (ha₂π : ¬ LineInPlane a₂ π) (ha₃π : ¬ LineInPlane a₃ π)
    (hb₁π : ¬ LineInPlane b₁ π) (hb₂π : ¬ LineInPlane b₂ π)
    (hA₁a₁ : A₁ ∈ a₁) (hA₂a₂ : A₂ ∈ a₂) (hA₃a₃ : A₃ ∈ a₃)
    (hB₁b₁ : B₁ ∈ b₁) (hB₂b₂ : B₂ ∈ b₂) (hB₃b₃ : B₃ ∈ b₃)
    (ha₁₂_skew : GeneratingPair (P := P) a₁ a₂) (hb₁₂_skew : GeneratingPair (P := P) b₁ b₂)
    (hm₁₁ : LinesMeet (P := P) a₁ b₁) (hm₁₂ : LinesMeet (P := P) a₁ b₂)
    (hm₁₃ : LinesMeet (P := P) a₁ b₃) (hm₂₁ : LinesMeet (P := P) a₂ b₁)
    (hm₂₂ : LinesMeet (P := P) a₂ b₂) (hm₂₃ : LinesMeet (P := P) a₂ b₃)
    (hm₃₁ : LinesMeet (P := P) a₃ b₁) (hm₃₂ : LinesMeet (P := P) a₃ b₂) :
    LinesMeet (P := P) a₃ b₃ := by
  let P₁ := pappusPoint ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O
  let P₂ := pappusPoint ha₀ hb₀ hab₀ hA₃ hA₃O hA₁ hA₁O (Ne.symm hA₁₃) hB₃ hB₁ hB₁O
  let P₃ := pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O
  obtain ⟨p, hp1, hp2, hp3⟩ := PappusAxiom.pappus ha₀ hb₀ hab₀
    hB₁ hB₁O hB₂ hB₂O hB₃ hB₃O hB₁₂ hB₁₃ hB₂₃ hA₁ hA₁O hA₂ hA₂O hA₃ hA₃O hA₁₂ hA₁₃ hA₂₃
  have hP₁₃ : P₁ ≠ P₃ := pappusPoint_one_ne_three ha₀ hb₀ hab₀
    hB₁ hB₂ hB₂O hB₃ hB₃O hB₂₃ hA₁ hA₁O hA₂ hA₂O hA₃ hA₃O hA₁₂ hA₁₃ hA₂₃
  have hpπ : LineInPlane p π :=
    (join_eq_of_mem hP₁₃ hp1 hp3).symm ▸
      Plane.join_mem
        (pappusPoint_mem_plane ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O)
        (pappusPoint_mem_plane ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O) hP₁₃
  obtain ⟨D₁₁, D₂₂, hD12, hd12π, hD11_a1, hD11_b1, hD22_a2, hD22_b2, hP3_eq⟩ :=
    dandelin_diag_meet_eq_pappusPoint ha₀ hb₀ hab₀ hA₁ hA₁O hA₂ hA₂O hA₁₂ hB₁ hB₂ hB₂O
      ha₁π ha₂π hb₁π hb₂π hA₁a₁ hA₂a₂ hB₁b₁ hB₂b₂ ha₁₂_skew hm₁₁ hm₂₂ hm₁₂ hm₂₁
  let d₁₂ := join (L := L) hD12
  have hD₁₁π : D₁₁ ∉ π := dandelin_point_not_mem_plane (hb₀ A₁ hA₁) (ha₀ B₁ hB₁)
    (pappus_point_ne ha₀ hb₀ hab₀ hA₁ hA₁O hB₁) ha₁π hb₁π hA₁a₁ hB₁b₁ hD11_a1 hD11_b1
  have hD₂₂π : D₂₂ ∉ π := dandelin_point_not_mem_plane (hb₀ A₂ hA₂) (ha₀ B₂ hB₂)
    (pappus_point_ne ha₀ hb₀ hab₀ hA₂ hA₂O hB₂) ha₂π hb₂π hA₂a₂ hB₂b₂ hD22_a2 hD22_b2
  have hp_ne_d₁₂ : p ≠ d₁₂ := fun heq ↦ hd12π (by dsimp only [d₁₂] at heq; exact heq ▸ hpπ)
  let δ := planeOfIntersectingLines hp_ne_d₁₂
    ⟨P₃, hp3, by dsimp only [P₃, d₁₂]; rw [← hP3_eq]; exact planeMeetPoint_mem_line hd12π⟩
  have hpδ : LineInPlane p δ := left_lineInPlane_planeOfIntersectingLines _ _
  have hd₁₂δ : LineInPlane d₁₂ δ := right_lineInPlane_planeOfIntersectingLines _ _
  have hP₁_ne_D₂₂ : P₁ ≠ D₂₂ := fun h ↦ hD₂₂π
    (h ▸ pappusPoint_mem_plane ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O)
  have hP₂_ne_D₁₁ : P₂ ≠ D₁₁ := fun h ↦ hD₁₁π
    (h ▸ pappusPoint_mem_plane ha₀ hb₀ hab₀ hA₃ hA₃O hA₁ hA₁O (Ne.symm hA₁₃) hB₃ hB₁ hB₁O)
  let ℓ₁ := join (L := L) hP₁_ne_D₂₂
  let ℓ₂ := join (L := L) hP₂_ne_D₁₁
  have hℓ₁δ : LineInPlane ℓ₁ δ :=
    Plane.join_mem (hpδ P₁ hp1) (hd₁₂δ D₂₂ (mem_join_right hD12)) hP₁_ne_D₂₂
  have hℓ₂δ : LineInPlane ℓ₂ δ :=
    Plane.join_mem (hpδ P₂ hp2) (hd₁₂δ D₁₁ (mem_join_left hD12)) hP₂_ne_D₁₁
  have hℓ₁_ne_ℓ₂ : ℓ₁ ≠ ℓ₂ := by
    intro heq
    have hD₁₁_ℓ₁ : D₁₁ ∈ ℓ₁ := heq ▸ mem_join_right hP₂_ne_D₁₁
    have hℓ₁_d₁₂ : ℓ₁ = d₁₂ :=
      (join_eq_of_mem hD12 hD₁₁_ℓ₁ (mem_join_right hP₁_ne_D₂₂)).symm.trans
        (join_eq_of_mem hD12 (mem_join_left hD12) (mem_join_right hD12))
    have hP₁_d₁₂ : P₁ ∈ d₁₂ := by
      dsimp only [ℓ₁] at hℓ₁_d₁₂; rw [← hℓ₁_d₁₂]; exact mem_join_left hP₁_ne_D₂₂
    exact hP₁₃ (((eq_planeMeetPoint_iff hd12π).mpr ⟨hP₁_d₁₂,
      pappusPoint_mem_plane ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O⟩).trans hP3_eq)
  let W := meetPoint hℓ₁_ne_ℓ₂ (Plane.lines_meet hℓ₁δ hℓ₂δ)
  have hW_ℓ₁ : W ∈ ℓ₁ := meetPoint_mem_left _ _
  have hW_ℓ₂ : W ∈ ℓ₂ := meetPoint_mem_right _ _
  have hmem_join_plane : ∀ {i j : L} {A B Q D : P} {hQD : Q ≠ D}
      (hij : i ≠ j) (hm : LinesMeet (P := P) i j),
      A ∈ i → B ∈ j → (hAB : A ≠ B) → Q ∈ join (L := L) hAB → D ∈ i ∨ D ∈ j →
      W ∈ join (L := L) hQD → W ∈ planeOfIntersectingLines hij hm := by
    intro i j A B Q D hQD hij hm hAi hBj hAB hQ_AB hD_mem hW_QD
    exact Plane.join_mem
      (Plane.join_mem (left_lineInPlane_planeOfIntersectingLines hij hm A hAi)
        (right_lineInPlane_planeOfIntersectingLines hij hm B hBj) hAB Q hQ_AB)
      (hD_mem.elim (fun hDi ↦ left_lineInPlane_planeOfIntersectingLines hij hm D hDi)
        (fun hDj ↦ right_lineInPlane_planeOfIntersectingLines hij hm D hDj)) hQD W hW_QD
  have ha₃_ne_b₁ := dandelin_line_ne (hb₀ A₃ hA₃) (ha₀ B₁ hB₁)
    (pappus_point_ne ha₀ hb₀ hab₀ hA₃ hA₃O hB₁) ha₃π hA₃a₃ hB₁b₁
  have ha₃_ne_b₂ := dandelin_line_ne (hb₀ A₃ hA₃) (ha₀ B₂ hB₂)
    (pappus_point_ne ha₀ hb₀ hab₀ hA₃ hA₃O hB₂) ha₃π hA₃a₃ hB₂b₂
  have ha₁_ne_b₃ := dandelin_line_ne (hb₀ A₁ hA₁) (ha₀ B₃ hB₃)
    (pappus_point_ne ha₀ hb₀ hab₀ hA₁ hA₁O hB₃) ha₁π hA₁a₁ hB₃b₃
  have ha₂_ne_b₃ := dandelin_line_ne (hb₀ A₂ hA₂) (ha₀ B₃ hB₃)
    (pappus_point_ne ha₀ hb₀ hab₀ hA₂ hA₂O hB₃) ha₂π hA₂a₂ hB₃b₃
  have hW_31 := hmem_join_plane ha₃_ne_b₁ hm₃₁ hA₃a₃ hB₁b₁ _
    (pappusPoint_mem_left ha₀ hb₀ hab₀ hA₃ hA₃O hA₁ hA₁O (Ne.symm hA₁₃) hB₃ hB₁ hB₁O)
    (Or.inr hD11_b1) hW_ℓ₂
  have hW_32 := hmem_join_plane ha₃_ne_b₂ hm₃₂ hA₃a₃ hB₂b₂ _
    (pappusPoint_mem_right ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O)
    (Or.inr hD22_b2) hW_ℓ₁
  have hW_13 := hmem_join_plane ha₁_ne_b₃ hm₁₃ hA₁a₁ hB₃b₃ _
    (pappusPoint_mem_right ha₀ hb₀ hab₀ hA₃ hA₃O hA₁ hA₁O (Ne.symm hA₁₃) hB₃ hB₁ hB₁O)
    (Or.inl hD11_a1) hW_ℓ₂
  have hW_23 := hmem_join_plane ha₂_ne_b₃ hm₂₃ hA₂a₂ hB₃b₃ _
    (pappusPoint_mem_left ha₀ hb₀ hab₀ hA₂ hA₂O hA₃ hA₃O hA₂₃ hB₂ hB₃ hB₃O)
    (Or.inl hD22_a2) hW_ℓ₁
  have hplane_a₃ : planeOfIntersectingLines ha₃_ne_b₁ hm₃₁ ≠
      planeOfIntersectingLines ha₃_ne_b₂ hm₃₂ := fun heq ↦ hb₁₂_skew.not_linesMeet
    (Plane.lines_meet (heq ▸ right_lineInPlane_planeOfIntersectingLines ha₃_ne_b₁ hm₃₁)
      (right_lineInPlane_planeOfIntersectingLines ha₃_ne_b₂ hm₃₂))
  have hplane_b₃ : planeOfIntersectingLines ha₁_ne_b₃ hm₁₃ ≠
      planeOfIntersectingLines ha₂_ne_b₃ hm₂₃ := fun heq ↦ ha₁₂_skew.not_linesMeet
    (Plane.lines_meet (heq ▸ left_lineInPlane_planeOfIntersectingLines ha₁_ne_b₃ hm₁₃)
      (left_lineInPlane_planeOfIntersectingLines ha₂_ne_b₃ hm₂₃))
  have ha₃_eq := eq_planeMeetLine_of_lineInPlane hplane_a₃
    (left_lineInPlane_planeOfIntersectingLines ha₃_ne_b₁ hm₃₁)
    (left_lineInPlane_planeOfIntersectingLines ha₃_ne_b₂ hm₃₂)
  have hb₃_eq := eq_planeMeetLine_of_lineInPlane hplane_b₃
    (right_lineInPlane_planeOfIntersectingLines ha₁_ne_b₃ hm₁₃)
    (right_lineInPlane_planeOfIntersectingLines ha₂_ne_b₃ hm₂₃)
  exact ⟨W, ha₃_eq ▸ (mem_planeMeetLine_iff hplane_a₃).mpr ⟨hW_31, hW_32⟩,
    hb₃_eq ▸ (mem_planeMeetLine_iff hplane_b₃).mpr ⟨hW_13, hW_23⟩⟩

private lemma linesMeet_of_eight_line_config [PappusAxiom P L] {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : L}
    (hgp_a : InGeneralPosition3 (P := P) a₀ a₁ a₂)
    (hb₀ : b₀ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₁ : b₁ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₂ : b₂ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₃ : b₃ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₀₁ : b₀ ≠ b₁) (hb₀₂ : b₀ ≠ b₂) (hb₀₃ : b₀ ≠ b₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃)
    (ha₃ : a₃ ∈ TransversalRuling (P := P) b₀ b₁ b₂) : LinesMeet (P := P) a₃ b₃ := by
  by_cases ha₃₀ : a₃ = a₀
  · exact ha₃₀ ▸ hb₃.1.symm
  by_cases ha₃₁ : a₃ = a₁
  · exact ha₃₁ ▸ hb₃.2.1.symm
  by_cases ha₃₂ : a₃ = a₂
  · exact ha₃₂ ▸ hb₃.2.2.symm
  have hgp_b12 := inGeneralPosition3_of_mem_transversalRuling hgp_a hb₀ hb₁ hb₂ hb₀₁ hb₀₂ hb₁₂
  obtain ⟨ha₀_b, ha₁_b, ha₂_b⟩ := mem_transversalRuling_symm hb₀ hb₁ hb₂
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ not_mem_transversalRuling_first hgp_a (h ▸ hb₀)
  let π := planeOfIntersectingLines ha₀b₀ hb₀.1.symm
  have ha₀π : LineInPlane a₀ π := left_lineInPlane_planeOfIntersectingLines ha₀b₀ hb₀.1.symm
  have hb₀π : LineInPlane b₀ π := right_lineInPlane_planeOfIntersectingLines ha₀b₀ hb₀.1.symm
  let O := meetPoint ha₀b₀ (Plane.lines_meet ha₀π hb₀π)
  have hOa₀ : O ∈ a₀ := meetPoint_mem_left _ _
  have hOb₀ : O ∈ b₀ := meetPoint_mem_right _ _
  have ha₁π : ¬ LineInPlane a₁ π := fun h ↦ hgp_a.1.not_linesMeet (Plane.lines_meet ha₀π h)
  have ha₂π : ¬ LineInPlane a₂ π := fun h ↦ hgp_a.2.1.not_linesMeet (Plane.lines_meet ha₀π h)
  have ha₃π : ¬ LineInPlane a₃ π := fun h ↦
    (pairwise_skew_of_mem_transversalRuling hgp_b12 ha₀_b ha₃ (Ne.symm ha₃₀)).not_linesMeet
      (Plane.lines_meet ha₀π h)
  have hb₁π : ¬ LineInPlane b₁ π := fun h ↦ hgp_b12.1.not_linesMeet (Plane.lines_meet hb₀π h)
  have hb₂π : ¬ LineInPlane b₂ π := fun h ↦ hgp_b12.2.1.not_linesMeet (Plane.lines_meet hb₀π h)
  have hb₃π : ¬ LineInPlane b₃ π := fun h ↦
    (pairwise_skew_of_mem_transversalRuling hgp_a hb₀ hb₃ hb₀₃).not_linesMeet
      (Plane.lines_meet hb₀π h)
  have hmem_base : ∀ {l m : L} (hlπ : ¬ LineInPlane l π) (hmπ : LineInPlane m π),
      LinesMeet (P := P) l m → planeMeetPoint hlπ ∈ m := by
    intro l m hlπ hmπ ⟨x, hxl, hxm⟩
    exact ((eq_planeMeetPoint_iff hlπ).mpr ⟨hxl, hmπ x hxm⟩) ▸ hxm
  exact linesMeet_last_of_eight_line_pappus ha₀π hb₀π ha₀b₀
    (hmem_base hb₁π ha₀π hb₁.1)
    (fun h ↦ by
      have hm := planeMeetPoint_mem_line hb₁π; rw [h] at hm; exact hgp_b12.1 O ⟨hOb₀, hm⟩)
    (hmem_base hb₂π ha₀π hb₂.1)
    (fun h ↦ by
      have hm := planeMeetPoint_mem_line hb₂π; rw [h] at hm; exact hgp_b12.2.1 O ⟨hOb₀, hm⟩)
    (hmem_base hb₃π ha₀π hb₃.1)
    (fun h ↦ by
      have hm := planeMeetPoint_mem_line hb₃π; rw [h] at hm
      exact pairwise_skew_of_mem_transversalRuling hgp_a hb₀ hb₃ hb₀₃ O ⟨hOb₀, hm⟩)
    (fun h ↦ hgp_b12.2.2 _ ⟨planeMeetPoint_mem_line hb₁π, h ▸ planeMeetPoint_mem_line hb₂π⟩)
    (fun h ↦ pairwise_skew_of_mem_transversalRuling hgp_a hb₁ hb₃ hb₁₃ _
      ⟨planeMeetPoint_mem_line hb₁π, h ▸ planeMeetPoint_mem_line hb₃π⟩)
    (fun h ↦ pairwise_skew_of_mem_transversalRuling hgp_a hb₂ hb₃ hb₂₃ _
      ⟨planeMeetPoint_mem_line hb₂π, h ▸ planeMeetPoint_mem_line hb₃π⟩)
    (hmem_base ha₁π hb₀π ha₁_b.1)
    (fun h ↦ by
      have hm := planeMeetPoint_mem_line ha₁π; rw [h] at hm; exact hgp_a.1 O ⟨hOa₀, hm⟩)
    (hmem_base ha₂π hb₀π ha₂_b.1)
    (fun h ↦ by
      have hm := planeMeetPoint_mem_line ha₂π; rw [h] at hm; exact hgp_a.2.1 O ⟨hOa₀, hm⟩)
    (hmem_base ha₃π hb₀π ha₃.1)
    (fun h ↦ by
      have hm := planeMeetPoint_mem_line ha₃π; rw [h] at hm
      exact pairwise_skew_of_mem_transversalRuling hgp_b12 ha₀_b ha₃ (Ne.symm ha₃₀) O ⟨hOa₀, hm⟩)
    (fun h ↦ hgp_a.2.2 _ ⟨planeMeetPoint_mem_line ha₁π, h ▸ planeMeetPoint_mem_line ha₂π⟩)
    (fun h ↦ pairwise_skew_of_mem_transversalRuling hgp_b12 ha₁_b ha₃ (Ne.symm ha₃₁) _
      ⟨planeMeetPoint_mem_line ha₁π, h ▸ planeMeetPoint_mem_line ha₃π⟩)
    (fun h ↦ pairwise_skew_of_mem_transversalRuling hgp_b12 ha₂_b ha₃ (Ne.symm ha₃₂) _
      ⟨planeMeetPoint_mem_line ha₂π, h ▸ planeMeetPoint_mem_line ha₃π⟩)
    ha₁π ha₂π ha₃π hb₁π hb₂π
    (planeMeetPoint_mem_line ha₁π) (planeMeetPoint_mem_line ha₂π) (planeMeetPoint_mem_line ha₃π)
    (planeMeetPoint_mem_line hb₁π) (planeMeetPoint_mem_line hb₂π) (planeMeetPoint_mem_line hb₃π)
    hgp_a.2.2 hgp_b12.2.2
    hb₁.2.1.symm hb₂.2.1.symm hb₃.2.1.symm hb₁.2.2.symm hb₂.2.2.symm hb₃.2.2.symm
    ha₃.2.1 ha₃.2.2

private lemma transversalRuling_eq_replace_third [PappusAxiom P L] {a₀ a₁ a₂ b₀ b₁ b₂ b₃ : L}
    (hgp_a : InGeneralPosition3 (P := P) a₀ a₁ a₂)
    (hb₀ : b₀ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₁ : b₁ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₂ : b₂ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₃ : b₃ ∈ TransversalRuling (P := P) a₀ a₁ a₂)
    (hb₀₁ : b₀ ≠ b₁) (hb₀₂ : b₀ ≠ b₂) (hb₀₃ : b₀ ≠ b₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    TransversalRuling (P := P) b₀ b₁ b₂ = TransversalRuling (P := P) b₀ b₁ b₃ := by
  ext r
  simp only [mem_transversalRuling_iff]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, ?_⟩, fun ⟨h0, h1, h3⟩ ↦ ⟨h0, h1, ?_⟩⟩
  · exact linesMeet_of_eight_line_config hgp_a hb₀ hb₁ hb₂ hb₃
      hb₀₁ hb₀₂ hb₀₃ hb₁₂ hb₁₃ hb₂₃ ⟨h0, h1, h2⟩
  · exact linesMeet_of_eight_line_config hgp_a hb₀ hb₁ hb₃ hb₂
      hb₀₁ hb₀₃ hb₀₂ hb₁₃ hb₁₂ (Ne.symm hb₂₃) ⟨h0, h1, h3⟩

private theorem equipal_of_pappus [PappusAxiom P L] : EquipalAxiom P L where
  unique_ruling {a b c a₁ b₁ c₁ a₂ b₂ c₂} hgp hgp₁ hgp₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ := by
    obtain ⟨ha₁', hb₁', hc₁'⟩ := mem_transversalRuling_symm ha₁ hb₁ hc₁
    obtain ⟨ha₂', hb₂', hc₂'⟩ := mem_transversalRuling_symm ha₂ hb₂ hc₂
    obtain ⟨ha₁b₁, ha₁c₁, hb₁c₁⟩ : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁ :=
      ⟨hgp₁.ne_12, hgp₁.ne_13, hgp₁.ne_23⟩
    obtain ⟨ha₂b₂, ha₂c₂, hb₂c₂⟩ : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂ :=
      ⟨hgp₂.ne_12, hgp₂.ne_13, hgp₂.ne_23⟩
    have hstep1 : ∃ y₁ z₁ : L,
        y₁ ∈ TransversalRuling (P := P) a b c ∧ z₁ ∈ TransversalRuling (P := P) a b c ∧
        a₂ ≠ y₁ ∧ a₂ ≠ z₁ ∧ y₁ ≠ z₁ ∧
        TransversalRuling (P := P) a₁ b₁ c₁ = TransversalRuling (P := P) a₂ y₁ z₁ := by
      by_cases ha₂a₁ : a₂ = a₁
      · exact ⟨b₁, c₁, hb₁', hc₁', ha₂a₁ ▸ ha₁b₁, ha₂a₁ ▸ ha₁c₁, hb₁c₁, ha₂a₁ ▸ rfl⟩
      by_cases ha₂b₁ : a₂ = b₁
      · refine ⟨a₁, c₁, ha₁', hc₁', ha₂a₁, ha₂b₁ ▸ hb₁c₁, ha₁c₁, ?_⟩
        rw [transversalRuling_perm_bac, ha₂b₁]
      by_cases ha₂c₁ : a₂ = c₁
      · refine ⟨a₁, b₁, ha₁', hb₁', ha₂a₁, ha₂b₁, ha₁b₁, ?_⟩
        rw [transversalRuling_perm_bca, transversalRuling_perm_bca, ha₂c₁]
      refine ⟨b₁, c₁, hb₁', hc₁', ha₂b₁, ha₂c₁, hb₁c₁, ?_⟩
      rw [transversalRuling_perm_bca]
      have heq := transversalRuling_eq_replace_third hgp hb₁' hc₁' ha₁' ha₂'
        hb₁c₁ (Ne.symm ha₁b₁) (fun h ↦ ha₂b₁ h.symm)
        (Ne.symm ha₁c₁) (fun h ↦ ha₂c₁ h.symm) (fun h ↦ ha₂a₁ h.symm)
      rw [heq, transversalRuling_perm_bca, transversalRuling_perm_bca]
    obtain ⟨y₁, z₁, hy₁', hz₁', ha₂y₁, ha₂z₁, hy₁z₁, heq1⟩ := hstep1
    have hstep2 : ∃ z₂ : L,
        z₂ ∈ TransversalRuling (P := P) a b c ∧ a₂ ≠ z₂ ∧ b₂ ≠ z₂ ∧
        TransversalRuling (P := P) a₂ y₁ z₁ = TransversalRuling (P := P) a₂ b₂ z₂ := by
      by_cases hb₂y₁ : b₂ = y₁
      · exact ⟨z₁, hz₁', ha₂z₁, hb₂y₁ ▸ hy₁z₁, hb₂y₁ ▸ rfl⟩
      by_cases hb₂z₁ : b₂ = z₁
      · refine ⟨y₁, hy₁', ha₂y₁, hb₂y₁, ?_⟩
        rw [transversalRuling_perm_acb, hb₂z₁]
      refine ⟨z₁, hz₁', ha₂z₁, hb₂z₁, ?_⟩
      rw [transversalRuling_perm_acb]
      have heq := transversalRuling_eq_replace_third hgp ha₂' hz₁' hy₁' hb₂'
        ha₂z₁ ha₂y₁ ha₂b₂ (Ne.symm hy₁z₁) (fun h ↦ hb₂z₁ h.symm) (fun h ↦ hb₂y₁ h.symm)
      rw [heq, transversalRuling_perm_acb]
    obtain ⟨z₂, hz₂', ha₂z₂, hb₂z₂, heq2⟩ := hstep2
    rw [heq1, heq2]
    by_cases hc₂z₂ : c₂ = z₂
    · rw [hc₂z₂]
    · exact transversalRuling_eq_replace_third hgp ha₂' hb₂' hz₂' hc₂'
        ha₂b₂ ha₂z₂ ha₂c₂ hb₂z₂ hb₂c₂ (fun h ↦ hc₂z₂ h.symm)

/-- **Theorem (`Papus_Equipal`)**: In a 3-dimensional projective space, the Equipal Axiom
(Axiom 6) is equivalent to Pappus' Theorem. -/
theorem equipal_iff_pappus : EquipalAxiom P L ↔ PappusAxiom P L :=
  ⟨fun _ ↦ pappus_of_equipal, fun _ ↦ equipal_of_pappus⟩

end EquivalenceProof


end Papers.arxiv_2410_16667
