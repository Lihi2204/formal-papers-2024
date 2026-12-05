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

public import Papers.arxiv_2410_16667.Harmonic

/-!
# The Harmonic Theorem, Non-Fano Axiom, and Symmetry of Harmonic Pairs

Formalizes the Harmonic Theorem, Axiom 5 (`NonFano`), and the 2 × 2 perspective tiling proof of
pair symmetry from Section 2 and Section 6 of Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`, lines 114–137, 505, 511):

- `harmonicSet_unique_of_ne_planes`, `harmonicSet_unique`, `harmonicTheorem`, `harmonicFourth`:
  uniqueness and existence of the harmonic fourth point via the 3-dimensional perspective-triangles
  incidence proof.
- `NonFano`, `nonFano_iff_quadrangle_not_collinear`: Axiom 5 asserting that the harmonic fourth of
  three distinct collinear points is distinct from the middle point.
- `isHarmonicSet_swap_pairs`, `IsHarmonicSet.swap_pairs`: symmetry of the two pairs in a harmonic
  set under `NonFano`, proved via the 2 × 2 perspective tiling construction.

## Main declarations

- `Papers.«arxiv-2410.16667».harmonicTheorem`, `harmonicSet_unique`, `harmonicFourth`
- `Papers.«arxiv-2410.16667».NonFano`, `nonFano_iff_quadrangle_not_collinear`
- `Papers.«arxiv-2410.16667».isHarmonicSet_swap_pairs`
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section HarmonicTheoremSection

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- Every plane in a projective space misses at least one point of the space. -/
lemma exists_point_not_mem_plane (π : Plane P L) : ∃ p : P, p ∉ π := by
  obtain ⟨l₁, l₂, hskew⟩ := ProjectiveSpace.exists_skew_lines (P := P) (L := L)
  by_cases hl₁ : LineInPlane l₁ π
  · by_cases hl₂ : LineInPlane l₂ π
    · obtain ⟨p, hp₁, hp₂⟩ := Plane.lines_meet hl₁ hl₂
      exact absurd ⟨hp₁, hp₂⟩ (hskew p)
    · obtain ⟨p, hpπ, hpl₂⟩ := ProjectiveSpace3D.plane_meets_line π l₂
      obtain ⟨q, hql₂, hqp⟩ := exists_point_on_line_ne (P := P) l₂ p
      exact ⟨q, fun hqπ ↦ hl₂ (by
        rw [line_eq_of_two_mem hqp hql₂ hpl₂ (mem_join_left hqp) (mem_join_right hqp)]
        exact Plane.join_mem hqπ hpπ hqp)⟩
  · obtain ⟨p, hpπ, hpl₁⟩ := ProjectiveSpace3D.plane_meets_line π l₁
    obtain ⟨q, hql₁, hqp⟩ := exists_point_on_line_ne (P := P) l₁ p
    exact ⟨q, fun hqπ ↦ hl₁ (by
      rw [line_eq_of_two_mem hqp hql₁ hpl₁ (mem_join_left hqp) (mem_join_right hqp)]
      exact Plane.join_mem hqπ hpπ hqp)⟩

private lemma not_mem_other_plane_of_ne {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂) {l : L}
    (hl₁ : LineInPlane l π₁) (hl₂ : LineInPlane l π₂) {p : P} (hp₁ : p ∈ π₁) (hpl : p ∉ l) :
    p ∉ π₂ := fun hp₂ ↦
  hne ((Plane.eq_of_line_point hl₁ hp₁ hpl).trans (Plane.eq_of_line_point hl₂ hp₂ hpl).symm)

private lemma common_center_of_persp_vertex {π₁ : Plane P L}
    {P₁ O₁ R₁ P₂ O₂ R₂ A B V : P}
    (hP₁ : P₁ ∈ π₁) (hO₁ : O₁ ∈ π₁) (hR₁ : R₁ ∈ π₁)
    (hP₂_not : P₂ ∉ π₁) (hO₂_not : O₂ ∉ π₁)
    (hnc : ¬ Collinear (L := L) P₁ R₁ O₁)
    (hPP' : P₁ ≠ P₂) (hOO' : O₁ ≠ O₂) (hRR' : R₁ ≠ R₂)
    (hV_P : V ∈ join (L := L) hPP') (hV_O : V ∈ join (L := L) hOO')
    (hPR₁ : P₁ ≠ R₁) (hPR₂ : P₂ ≠ R₂) (hA₁ : A ∈ join (L := L) hPR₁) (hA₂ : A ∈ join (L := L) hPR₂)
    (hRO₁ : R₁ ≠ O₁) (hRO₂ : R₂ ≠ O₂)
    (hB₁ : B ∈ join (L := L) hRO₁) (hB₂ : B ∈ join (L := L) hRO₂) :
    V ∈ join (L := L) hRR' := by
  have hmPO : join (L := L) hPP' ≠ join (L := L) hOO' := fun h ↦ hP₂_not
    (Plane.join_mem hP₁ hO₁ (ne_of_not_collinear hnc).2.1 P₂
      (mem_join_of_mem (ne_of_not_collinear hnc).2.1 (mem_join_left hPP')
        (by rw [h]; exact mem_join_left hOO') (mem_join_right hPP')))
  have hmPR : join (L := L) hPP' ≠ join (L := L) hRR' := fun h ↦ hP₂_not
    (Plane.join_mem hP₁ hR₁ hPR₁ P₂
      (mem_join_of_mem hPR₁ (mem_join_left hPP')
        (by rw [h]; exact mem_join_left hRR') (mem_join_right hPP')))
  have hmRO : join (L := L) hRR' ≠ join (L := L) hOO' := fun h ↦ hO₂_not
    (Plane.join_mem hR₁ hO₁ hRO₁ O₂
      (mem_join_of_mem hRO₁ (by rw [← h]; exact mem_join_left hRR')
        (mem_join_left hOO') (mem_join_right hOO')))
  let V₁ := meetPoint hmPR (pasch hPR₁ hPR₂ hPP' hRR' ⟨A, hA₁, hA₂⟩)
  let V₂ := meetPoint hmRO (pasch hRO₁ hRO₂ hRR' hOO' ⟨B, hB₁, hB₂⟩)
  have hV₁₂ : V₁ = V₂ := by
    by_contra hneV
    let π_PO := planeOfIntersectingLines hmPO ⟨V, hV_P, hV_O⟩
    have hmR_sub : LineInPlane (join (L := L) hRR') π_PO :=
      (join_eq_of_mem hneV (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)) ▸
        Plane.join_mem
          (left_lineInPlane_planeOfIntersectingLines hmPO ⟨V, hV_P, hV_O⟩ V₁
            (meetPoint_mem_left _ _))
          (right_lineInPlane_planeOfIntersectingLines hmPO ⟨V, hV_P, hV_O⟩ V₂
            (meetPoint_mem_right _ _)) hneV
    have hπ₁_eq : π₁ = π_PO := (Plane.eq_of_three_noncollinear hP₁ hR₁ hO₁ hnc).trans
      (Plane.eq_of_three_noncollinear
        (left_lineInPlane_planeOfIntersectingLines hmPO ⟨V, hV_P, hV_O⟩ P₁ (mem_join_left hPP'))
        (hmR_sub R₁ (mem_join_left hRR'))
        (right_lineInPlane_planeOfIntersectingLines hmPO ⟨V, hV_P, hV_O⟩ O₁ (mem_join_left hOO'))
        hnc).symm
    exact hP₂_not (hπ₁_eq ▸ left_lineInPlane_planeOfIntersectingLines hmPO ⟨V, hV_P, hV_O⟩
      P₂ (mem_join_right hPP'))
  have hV_mp : meetPoint hmPO ⟨V, hV_P, hV_O⟩ = V :=
    meetPoint_eq_of_mem hmPO ⟨V, hV_P, hV_O⟩ hV_P hV_O
  have hV₁_eq_V : V₁ = V := by
    refine (meetPoint_eq_of_mem hmPO ⟨V, hV_P, hV_O⟩ (meetPoint_mem_left _ _) ?_).symm.trans hV_mp
    have hV₁_mem : V₁ ∈ join (L := L) hOO' := by
      rw [hV₁₂]
      exact meetPoint_mem_right _ _
    exact hV₁_mem
  rw [← hV₁_eq_V]; exact meetPoint_mem_right _ _

/-- 3D incidence core of the Harmonic Theorem (`HarmonicCurves.tex`, Figure `Harmonic_theorem.a`):
two quadrangles in distinct planes through `l = A ∨ B` with diagonal points `A, B` and first
diagonal through `C` determine the exact same harmonic fourth point `D₁ = D₂` on `l`. -/
lemma harmonicSet_unique_of_ne_planes {A C B D₁ D₂ : P} (hAB : A ≠ B)
    (hD₁ : D₁ ∈ join (L := L) hAB) (hD₂ : D₂ ∈ join (L := L) hAB)
    {π₁ π₂ : Plane P L} (hne : π₁ ≠ π₂)
    (hl₁ : LineInPlane (join (L := L) hAB) π₁) (hl₂ : LineInPlane (join (L := L) hAB) π₂)
    (Q₁ : Quadrangle π₁) (Q₂ : Quadrangle π₂)
    (hdp1₁ : Q₁.diagPoint₁ = A) (hdp2₁ : Q₁.diagPoint₂ = B)
    (hC₁ : C ∈ Q₁.diagAB) (hD₁_diag : D₁ ∈ Q₁.diagCD)
    (hdp1₂ : Q₂.diagPoint₁ = A) (hdp2₂ : Q₂.diagPoint₂ = B)
    (hC₂ : C ∈ Q₂.diagAB) (hD₂_diag : D₂ ∈ Q₂.diagCD) :
    D₁ = D₂ := by
  have hhor₁ : Q₁.horizon = join (L := L) hAB := join_eq_of_mem Q₁.diagPoint₁_ne_diagPoint₂
    (hdp1₁.symm ▸ mem_join_left hAB) (hdp2₁.symm ▸ mem_join_right hAB)
  have hhor₂ : Q₂.horizon = join (L := L) hAB := join_eq_of_mem Q₂.diagPoint₁_ne_diagPoint₂
    (hdp1₂.symm ▸ mem_join_left hAB) (hdp2₂.symm ▸ mem_join_right hAB)
  have hP₂_not : Q₂.vA ∉ π₁ :=
    not_mem_other_plane_of_ne hne.symm hl₂ hl₁ Q₂.vA_mem (hhor₂ ▸ Q₂.vA_not_mem_horizon)
  have hO₂_not : Q₂.vB ∉ π₁ :=
    not_mem_other_plane_of_ne hne.symm hl₂ hl₁ Q₂.vB_mem (hhor₂ ▸ Q₂.vB_not_mem_horizon)
  have hR₂_not : Q₂.vC ∉ π₁ :=
    not_mem_other_plane_of_ne hne.symm hl₂ hl₁ Q₂.vC_mem (hhor₂ ▸ Q₂.vC_not_mem_horizon)
  have hPP' : Q₁.vA ≠ Q₂.vA := fun h ↦ hP₂_not (h ▸ Q₁.vA_mem)
  have hOO' : Q₁.vB ≠ Q₂.vB := fun h ↦ hO₂_not (h ▸ Q₁.vB_mem)
  have hRR' : Q₁.vC ≠ Q₂.vC := fun h ↦ hR₂_not (h ▸ Q₁.vC_mem)
  have hSS' : Q₁.vD ≠ Q₂.vD := fun h ↦
    not_mem_other_plane_of_ne hne.symm hl₂ hl₁ Q₂.vD_mem (hhor₂ ▸ Q₂.vD_not_mem_horizon)
      (h ▸ Q₁.vD_mem)
  obtain ⟨V, hV_P, hV_O⟩ := pasch Q₁.vA_ne_vB Q₂.vA_ne_vB hPP' hOO' ⟨C, hC₁, hC₂⟩
  have hV_R : V ∈ join (L := L) hRR' := common_center_of_persp_vertex
    Q₁.vA_mem Q₁.vB_mem Q₁.vC_mem hP₂_not hO₂_not Q₁.generalPosition.1
    hPP' hOO' hRR' hV_P hV_O Q₁.vA_ne_vC Q₂.vA_ne_vC
    (hdp1₁ ▸ Q₁.diagPoint₁_mem_sideAC) (hdp1₂ ▸ Q₂.diagPoint₁_mem_sideAC)
    Q₁.vC_ne_vB Q₂.vC_ne_vB (hdp2₁ ▸ Q₁.diagPoint₂_mem_sideCB) (hdp2₂ ▸ Q₂.diagPoint₂_mem_sideCB)
  have hB_da₁ : B ∈ join (L := L) (Ne.symm Q₁.vD_ne_vA) := by
    rw [← join_comm (L := L) Q₁.vD_ne_vA]; exact hdp2₁ ▸ Q₁.diagPoint₂_mem_sideDA
  have hB_da₂ : B ∈ join (L := L) (Ne.symm Q₂.vD_ne_vA) := by
    rw [← join_comm (L := L) Q₂.vD_ne_vA]; exact hdp2₂ ▸ Q₂.diagPoint₂_mem_sideDA
  have hA_bd₁ : A ∈ join (L := L) (Ne.symm Q₁.vB_ne_vD) := by
    rw [← join_comm (L := L) Q₁.vB_ne_vD]; exact hdp1₁ ▸ Q₁.diagPoint₁_mem_sideBD
  have hA_bd₂ : A ∈ join (L := L) (Ne.symm Q₂.vB_ne_vD) := by
    rw [← join_comm (L := L) Q₂.vB_ne_vD]; exact hdp1₂ ▸ Q₂.diagPoint₁_mem_sideBD
  have hV_S : V ∈ join (L := L) hSS' := common_center_of_persp_vertex
    Q₁.vA_mem Q₁.vB_mem Q₁.vD_mem hP₂_not hO₂_not
    (fun h ↦ Q₁.generalPosition.2.2.1 (collinear_perm132 h))
    hPP' hOO' hSS' hV_P hV_O (Ne.symm Q₁.vD_ne_vA) (Ne.symm Q₂.vD_ne_vA)
    hB_da₁ hB_da₂
    (Ne.symm Q₁.vB_ne_vD) (Ne.symm Q₂.vB_ne_vD)
    hA_bd₁ hA_bd₂
  have hmRS : join (L := L) hRR' ≠ join (L := L) hSS' := fun h ↦ hR₂_not (Q₁.diagCD_in_plane Q₂.vC
    (mem_join_of_mem Q₁.vC_ne_vD (mem_join_left hRR')
      (by rw [h]; exact mem_join_left hSS') (mem_join_right hRR')))
  let π_RS := planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩
  have hD₁_π : D₁ ∈ π_RS := Plane.join_mem
    (left_lineInPlane_planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩ Q₁.vC (mem_join_left hRR'))
    (right_lineInPlane_planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩ Q₁.vD (mem_join_left hSS'))
    Q₁.vC_ne_vD D₁ hD₁_diag
  have hD₂_π : D₂ ∈ π_RS := Plane.join_mem
    (left_lineInPlane_planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩ Q₂.vC (mem_join_right hRR'))
    (right_lineInPlane_planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩ Q₂.vD (mem_join_right hSS'))
    Q₂.vC_ne_vD D₂ hD₂_diag
  have hl_not_πRS : ¬ LineInPlane (join (L := L) hAB) π_RS := by
    intro hl_sub
    have hR₁_not_l : Q₁.vC ∉ join (L := L) hAB := hhor₁ ▸ Q₁.vC_not_mem_horizon
    have hπ₁_eq : π₁ = π_RS := (Plane.eq_of_line_point hl₁ Q₁.vC_mem hR₁_not_l).trans
      (Plane.eq_of_line_point hl_sub
        (left_lineInPlane_planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩ Q₁.vC (mem_join_left hRR'))
        hR₁_not_l).symm
    have hV₁ : V ∈ π₁ := hπ₁_eq ▸ left_lineInPlane_planeOfIntersectingLines hmRS ⟨V, hV_R, hV_S⟩
      V hV_R
    have hP₁V : Q₁.vA ≠ V := fun h ↦ hO₂_not (Q₁.diagAB_in_plane Q₂.vB
      (mem_join_of_mem Q₁.vA_ne_vB (by rw [h]; exact hV_O)
        (mem_join_left hOO') (mem_join_right hOO')))
    exact hP₂_not (Plane.join_mem Q₁.vA_mem hV₁ hP₁V Q₂.vA
      (mem_join_of_mem hP₁V (mem_join_left hPP') hV_P (mem_join_right hPP')))
  exact ((eq_planeMeetPoint_iff (π := π_RS) hl_not_πRS).mpr ⟨hD₁, hD₁_π⟩).trans
    ((eq_planeMeetPoint_iff (π := π_RS) hl_not_πRS).mpr ⟨hD₂, hD₂_π⟩).symm

/-- Uniqueness of the harmonic fourth point (`D₁ = D₂` whenever `IsHarmonicSet A C B D₁` and
`IsHarmonicSet A C B D₂`). -/
theorem harmonicSet_unique {A C B D₁ D₂ : P}
    (h₁ : IsHarmonicSet (L := L) A C B D₁) (h₂ : IsHarmonicSet (L := L) A C B D₂) :
    D₁ = D₂ := by
  obtain ⟨hAB, l₁, hA₁, hC₁, hB₁, hD₁, hcase₁⟩ := h₁
  obtain ⟨_, l₂, hA₂, _, hB₂, hD₂, hcase₂⟩ := h₂
  have hl₁ : l₁ = join (L := L) hAB := (join_eq_of_mem hAB hA₁ hB₁).symm
  have hl₂ : l₂ = join (L := L) hAB := (join_eq_of_mem hAB hA₂ hB₂).symm
  subst hl₁ hl₂
  rcases hcase₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hCA, hCB, _, _, π₁, Q₁, hlπ₁, hdp1₁, hdp2₁,
      hC_diag₁, hD₁_diag⟩
  · rcases hcase₂ with ⟨_, rfl⟩ | ⟨hBA, _⟩ | ⟨hCA, _, _, _, _⟩
    · rfl
    · exact absurd hBA hAB
    · exact absurd rfl hCA
  · rcases hcase₂ with ⟨hAB', _⟩ | ⟨_, rfl⟩ | ⟨_, hCB, _, _, _⟩
    · exact absurd hAB'.symm hAB
    · rfl
    · exact absurd rfl hCB
  · rcases hcase₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, π₂, Q₂, hlπ₂, hdp1₂, hdp2₂,
        hC_diag₂, hD₂_diag⟩
    · exact absurd rfl hCA
    · exact absurd rfl hCB
    · by_cases hπ₁₂ : π₁ = π₂
      · obtain ⟨X, hX_not⟩ := exists_point_not_mem_plane π₁
        have hX_not_l : X ∉ join (L := L) hAB := fun hXl ↦ hX_not (hlπ₁ X hXl)
        let π₃ := planeOfLinePoint (join (L := L) hAB) hX_not_l
        have hπ₁₃ : π₁ ≠ π₃ := fun h ↦
          hX_not (h ▸ point_mem_planeOfLinePoint (join (L := L) hAB) hX_not_l)
        obtain ⟨D₃, Q₃, hD₃, _, _, hdp1₃, hdp2₃, hC_diag₃, hD₃_diag⟩ :=
          exists_quadrangle_of_collinear hAB hC₁ hCA hCB
            (lineInPlane_planeOfLinePoint (join (L := L) hAB) hX_not_l)
        exact (harmonicSet_unique_of_ne_planes hAB hD₁ hD₃ hπ₁₃ hlπ₁
          (lineInPlane_planeOfLinePoint _ _) Q₁ Q₃ hdp1₁ hdp2₁ hC_diag₁ hD₁_diag
          hdp1₃ hdp2₃ hC_diag₃ hD₃_diag).trans
          (harmonicSet_unique_of_ne_planes hAB hD₂ hD₃ (hπ₁₂ ▸ hπ₁₃) hlπ₂
            (lineInPlane_planeOfLinePoint _ _) Q₂ Q₃ hdp1₂ hdp2₂ hC_diag₂ hD₂_diag
            hdp1₃ hdp2₃ hC_diag₃ hD₃_diag).symm
      · exact harmonicSet_unique_of_ne_planes hAB hD₁ hD₂ hπ₁₂ hlπ₁ hlπ₂ Q₁ Q₂
          hdp1₁ hdp2₁ hC_diag₁ hD₁_diag hdp1₂ hdp2₂ hC_diag₂ hD₂_diag

/-- **Harmonic Theorem** (`HarmonicCurves.tex`, Section 2, line 116): for any collinear triple
`A, C, B` with `A ≠ B`, there exists a unique point `D` such that `IsHarmonicSet A C B D`,
independent of the choice of plane through `A ∨ B` and auxiliary quadrangle. -/
theorem harmonicTheorem {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    ∃! D : P, IsHarmonicSet (L := L) A C B D := by
  by_cases hCA : C = A
  · rw [hCA]
    exact ⟨A, isHarmonicSet_left hAB, fun _ hD ↦ harmonicSet_unique hD (isHarmonicSet_left hAB)⟩
  · by_cases hCB : C = B
    · rw [hCB]
      exact ⟨B, isHarmonicSet_right hAB, fun _ hD ↦ harmonicSet_unique hD (isHarmonicSet_right hAB)⟩
    · obtain ⟨p, hp⟩ := Configuration.Nondegenerate.exists_point (P := P) (join (L := L) hAB)
      let π := planeOfLinePoint (join (L := L) hAB) hp
      obtain ⟨D, Q, hD, hDA, hDB, hdp₁, hdp₂, hC_diag, hD_diag⟩ :=
        exists_quadrangle_of_collinear hAB hC hCA hCB
          (lineInPlane_planeOfLinePoint (join (L := L) hAB) hp)
      have hharm : IsHarmonicSet (L := L) A C B D :=
        ⟨hAB, join hAB, mem_join_left hAB, hC, mem_join_right hAB, hD,
          Or.inr (Or.inr ⟨hCA, hCB, hDA, hDB, π, Q,
            lineInPlane_planeOfLinePoint (join (L := L) hAB) hp,
            hdp₁, hdp₂, hC_diag, hD_diag⟩)⟩
      exact ⟨D, hharm, fun _ hD' ↦ harmonicSet_unique hD' hharm⟩

/-- The *harmonic fourth* (harmonic conjugate) of `C` with respect to `A` and `B`. -/
noncomputable def harmonicFourth {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) : P :=
  (harmonicTheorem hAB hC).choose

/-- Definitional unfolding of `harmonicFourth`. -/
lemma harmonicFourth_def {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    harmonicFourth hAB hC = (harmonicTheorem hAB hC).choose := rfl

/-- `harmonicFourth hAB hC` forms a harmonic set with `A, C, B`. -/
lemma isHarmonicSet_harmonicFourth {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    IsHarmonicSet (L := L) A C B (harmonicFourth hAB hC) :=
  (harmonicTheorem hAB hC).choose_spec.1

/-- `harmonicFourth hAB hC` lies on `join hAB`. -/
lemma harmonicFourth_mem_join {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    harmonicFourth hAB hC ∈ join (L := L) hAB :=
  (isHarmonicSet_harmonicFourth hAB hC).mem_join.2

/-- Characterization of equality with `harmonicFourth hAB hC`. -/
lemma eq_harmonicFourth_iff {A C B D : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    D = harmonicFourth hAB hC ↔ IsHarmonicSet (L := L) A C B D :=
  ⟨fun h ↦ h ▸ isHarmonicSet_harmonicFourth hAB hC,
    fun h ↦ (harmonicTheorem hAB hC).choose_spec.2 D h⟩

/-- Uniqueness application: if `IsHarmonicSet A C B D`, then `harmonicFourth hAB hC = D`. -/
lemma harmonicFourth_eq_of_isHarmonicSet {A C B D : P} (hAB : A ≠ B)
    (hC : C ∈ join (L := L) hAB) (h : IsHarmonicSet (L := L) A C B D) :
    harmonicFourth hAB hC = D :=
  ((eq_harmonicFourth_iff hAB hC).mpr h).symm

@[simp] lemma harmonicFourth_left {A B : P} (hAB : A ≠ B) :
    harmonicFourth hAB (mem_join_left (L := L) hAB) = A :=
  harmonicFourth_eq_of_isHarmonicSet hAB (mem_join_left hAB) (isHarmonicSet_left hAB)

@[simp] lemma harmonicFourth_right {A B : P} (hAB : A ≠ B) :
    harmonicFourth hAB (mem_join_right (L := L) hAB) = B :=
  harmonicFourth_eq_of_isHarmonicSet hAB (mem_join_right hAB) (isHarmonicSet_right hAB)

/-- Taking the harmonic fourth twice returns `C` (harmonic reflection is an involution). -/
lemma harmonicFourth_harmonicFourth {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    harmonicFourth hAB (harmonicFourth_mem_join hAB hC) = C :=
  harmonicFourth_eq_of_isHarmonicSet hAB (harmonicFourth_mem_join hAB hC)
    (isHarmonicSet_swap_second_pair.mp (isHarmonicSet_harmonicFourth hAB hC))

/-- Swapping the endpoints `A` and `B` leaves `harmonicFourth` unchanged. -/
lemma harmonicFourth_swap_endpoints {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB) :
    harmonicFourth (Ne.symm hAB) (join_comm (L := L) hAB ▸ hC) = harmonicFourth hAB hC :=
  harmonicFourth_eq_of_isHarmonicSet (Ne.symm hAB) (join_comm (L := L) hAB ▸ hC)
    (isHarmonicSet_swap_first_pair.mp (isHarmonicSet_harmonicFourth hAB hC))

end HarmonicTheoremSection

section NonFanoAndSymmetry

/-- **Axiom 5** (`HarmonicCurves.tex`, Section 6, lines 505 and 511): the harmonic fourth of
three distinct collinear points `A, C, B` is distinct from `C` (equivalently, the ground field
has characteristic not equal to `2` / no quadrangle has collinear diagonal points and center). -/
class NonFano (P L : Type*) [Membership P L] [ProjectiveSpace3D P L] : Prop where
  /-- For any distinct collinear points `A, C, B`, `harmonicFourth hAB hC ≠ C`. -/
  harmonicFourth_ne :
    ∀ {A C B : P} (hAB : A ≠ B) (hC : C ∈ join (L := L) hAB),
      C ≠ A → C ≠ B → harmonicFourth hAB hC ≠ C

section NonFanoProps

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

lemma IsHarmonicSet.ne_of_ne_endpoints [NonFano P L] {A C B D : P}
    (h : IsHarmonicSet (L := L) A C B D) (hCA : C ≠ A) (hCB : C ≠ B) : D ≠ C := by
  have hD : D = harmonicFourth h.ne h.mem_join.1 := (eq_harmonicFourth_iff h.ne h.mem_join.1).mpr h
  exact hD ▸ NonFano.harmonicFourth_ne h.ne h.mem_join.1 hCA hCB

lemma Quadrangle.diagMeetAB_ne_diagMeetCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.diagMeetAB ≠ Q.diagMeetCD :=
  (Q.isHarmonicSet_diagHorizon.ne_of_ne_endpoints
    (fun h ↦ Q.diagPoint₁_not_mem_diagAB (h ▸ Q.diagMeetAB_mem_diagAB))
    (fun h ↦ Q.diagPoint₂_not_mem_diagAB (h ▸ Q.diagMeetAB_mem_diagAB))).symm

lemma Quadrangle.center_not_mem_horizon [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.center ∉ Q.horizon := fun hc ↦
  Q.diagMeetAB_ne_diagMeetCD
    ((meetPoint_eq_of_mem _ _ Q.center_mem_diagAB hc).trans
      (meetPoint_eq_of_mem _ _ Q.center_mem_diagCD hc).symm)

/-- Under `NonFano`, the diagonal points and center of any quadrangle are not collinear. -/
theorem Quadrangle.not_collinear_diagPoints_center [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) :
    ¬ Collinear (L := L) Q.diagPoint₁ Q.diagPoint₂ Q.center :=
  (not_collinear_iff_not_mem_join Q.diagPoint₁_ne_diagPoint₂).mpr Q.center_not_mem_horizon

/-- `NonFano` holds if and only if no quadrangle has collinear diagonal points and center. -/
theorem nonFano_iff_quadrangle_not_collinear :
    NonFano P L ↔
      ∀ (π : Plane P L) (Q : Quadrangle π),
        ¬ Collinear (L := L) Q.diagPoint₁ Q.diagPoint₂ Q.center := by
  refine ⟨fun _ _ Q ↦ Q.not_collinear_diagPoints_center, fun h ↦ ⟨?_⟩⟩
  intro A C B hAB hC hCA hCB hDC
  obtain ⟨_, l, hA, _, hB, _, hcase⟩ := isHarmonicSet_harmonicFourth hAB hC
  have hl : l = join (L := L) hAB := (join_eq_of_mem hAB hA hB).symm
  subst hl
  rcases hcase with ⟨hCA', _⟩ | ⟨hCB', _⟩ | ⟨_, _, _, _, π, Q, _, hdp1, hdp2, hCab, hDcd⟩
  · exact hCA hCA'
  · exact hCB hCB'
  · have hc : Q.center = C := meetPoint_eq_of_mem _ _ hCab (hDC ▸ hDcd)
    have hhor : Q.horizon = join (L := L) hAB := join_eq_of_mem Q.diagPoint₁_ne_diagPoint₂
      (hdp1.symm ▸ mem_join_left hAB) (hdp2.symm ▸ mem_join_right hAB)
    have hc_hor : Q.center ∈ Q.horizon := by rw [hc, hhor]; exact hC
    exact h π Q ⟨Q.horizon, Q.diagPoint₁_mem_horizon, Q.diagPoint₂_mem_horizon, hc_hor⟩

private lemma grid_line_ne_of_endpoints {X Z : P} (hXZ : X ≠ Z) {u v : L}
    (hXu : X ∈ u) (hZv : Z ∈ v) (hu_ne : u ≠ join (L := L) hXZ) : u ≠ v :=
  fun h ↦ hu_ne (join_eq_of_mem hXZ hXu (h ▸ hZv)).symm

private lemma grid_meet_not_mem_base {π : Plane P L} {X Z : P} (hXZ : X ≠ Z)
    {u v : L} (hu : LineInPlane u π) (hv : LineInPlane v π)
    (hXu : X ∈ u) (hZv : Z ∈ v)
    (hu_ne : u ≠ join (L := L) hXZ) (hv_ne : v ≠ join (L := L) hXZ) :
    meetPoint (grid_line_ne_of_endpoints hXZ hXu hZv hu_ne) (Plane.lines_meet hu hv) ∉
      join (L := L) hXZ := by
  let p := meetPoint (grid_line_ne_of_endpoints hXZ hXu hZv hu_ne) (Plane.lines_meet hu hv)
  intro hpl
  by_cases hpX : p = X
  · exact hv_ne (join_eq_of_mem hXZ (hpX ▸ meetPoint_mem_right _ _) hZv).symm
  · exact hu_ne (line_eq_of_two_mem hpX (meetPoint_mem_left _ _) hXu hpl (mem_join_left hXZ))

private lemma grid_meet_ne_of_left_ne {π : Plane P L} {X Z : P} (hXZ : X ≠ Z)
    {u₁ u₂ v : L} (hu₁ : LineInPlane u₁ π) (hu₂ : LineInPlane u₂ π) (hv : LineInPlane v π)
    (hXu₁ : X ∈ u₁) (hXu₂ : X ∈ u₂) (hZv : Z ∈ v)
    (hu₁_ne : u₁ ≠ join (L := L) hXZ) (hu₂_ne : u₂ ≠ join (L := L) hXZ)
    (hv_ne : v ≠ join (L := L) hXZ) (hu₁₂ : u₁ ≠ u₂) :
    meetPoint (grid_line_ne_of_endpoints hXZ hXu₁ hZv hu₁_ne) (Plane.lines_meet hu₁ hv) ≠
      meetPoint (grid_line_ne_of_endpoints hXZ hXu₂ hZv hu₂_ne) (Plane.lines_meet hu₂ hv) := by
  intro h
  have hpX :
      meetPoint (grid_line_ne_of_endpoints hXZ hXu₁ hZv hu₁_ne) (Plane.lines_meet hu₁ hv) ≠ X :=
    fun hpX ↦ grid_meet_not_mem_base hXZ hu₁ hv hXu₁ hZv hu₁_ne hv_ne
      (by rw [hpX]; exact mem_join_left hXZ)
  exact hu₁₂ (line_eq_of_two_mem hpX (meetPoint_mem_left _ _) hXu₁
    (by rw [h]; exact meetPoint_mem_left _ _) hXu₂)

private lemma grid_meet_ne_of_right_ne {π : Plane P L} {X Z : P} (hXZ : X ≠ Z)
    {u v₁ v₂ : L} (hu : LineInPlane u π) (hv₁ : LineInPlane v₁ π) (hv₂ : LineInPlane v₂ π)
    (hXu : X ∈ u) (hZv₁ : Z ∈ v₁) (hZv₂ : Z ∈ v₂)
    (hu_ne : u ≠ join (L := L) hXZ) (hv₁_ne : v₁ ≠ join (L := L) hXZ)
    (_hv₂_ne : v₂ ≠ join (L := L) hXZ) (hv₁₂ : v₁ ≠ v₂) :
    meetPoint (grid_line_ne_of_endpoints hXZ hXu hZv₁ hu_ne) (Plane.lines_meet hu hv₁) ≠
      meetPoint (grid_line_ne_of_endpoints hXZ hXu hZv₂ hu_ne) (Plane.lines_meet hu hv₂) := by
  intro h
  have hpZ :
      meetPoint (grid_line_ne_of_endpoints hXZ hXu hZv₁ hu_ne) (Plane.lines_meet hu hv₁) ≠ Z :=
    fun hpZ ↦ grid_meet_not_mem_base hXZ hu hv₁ hXu hZv₁ hu_ne hv₁_ne
      (by rw [hpZ]; exact mem_join_right hXZ)
  exact hv₁₂ (line_eq_of_two_mem hpZ (meetPoint_mem_right _ _) hZv₁
    (by rw [h]; exact meetPoint_mem_right _ _) hZv₂)

private lemma Quadrangle.mem_diagCD_of_isHarmonicSet {π : Plane P L} (Q : Quadrangle π)
    {X Y Z W : P} (hXZ : X ≠ Z) (hlπ : LineInPlane (join (L := L) hXZ) π)
    (hdp1 : Q.diagPoint₁ = X) (hdp2 : Q.diagPoint₂ = Z)
    (hY_ab : Y ∈ Q.diagAB) (hharm : IsHarmonicSet (L := L) X Y Z W)
    (hYX : Y ≠ X) (hYZ : Y ≠ Z) : W ∈ Q.diagCD := by
  have hhor : Q.horizon = join (L := L) hXZ := join_eq_of_mem Q.diagPoint₁_ne_diagPoint₂
    (hdp1.symm ▸ mem_join_left hXZ) (hdp2.symm ▸ mem_join_right hXZ)
  have hharm2 : IsHarmonicSet (L := L) X Y Z Q.diagMeetCD :=
    ⟨hXZ, join (L := L) hXZ, mem_join_left hXZ, hharm.mem_join.1, mem_join_right hXZ,
      hhor ▸ Q.diagMeetCD_mem_horizon,
      Or.inr (Or.inr ⟨hYX, hYZ,
        fun h ↦ Q.diagPoint₁_not_mem_diagCD (hdp1 ▸ h ▸ Q.diagMeetCD_mem_diagCD),
        fun h ↦ Q.diagPoint₂_not_mem_diagCD (hdp2 ▸ h ▸ Q.diagMeetCD_mem_diagCD),
        π, Q, hlπ, hdp1, hdp2, hY_ab, Q.diagMeetCD_mem_diagCD⟩)⟩
  exact (harmonicSet_unique hharm hharm2) ▸ Q.diagMeetCD_mem_diagCD

/-- **Symmetry of harmonic pairs** (`HarmonicCurves.tex`, Section 2, line 136, Figure
`Harmonic_Theorem.b`): under `NonFano`, `IsHarmonicSet A C B D ↔ IsHarmonicSet C A D B`,
proved via the 2 × 2 perspective tiling construction. -/
theorem isHarmonicSet_swap_pairs [NonFano P L] {A C B D : P}
    (hAB : A ≠ B) (hCA : C ≠ A) (hCB : C ≠ B) :
    IsHarmonicSet (L := L) A C B D ↔ IsHarmonicSet (L := L) C A D B := by
  suffices h : ∀ {X Y Z W : P}, Y ≠ X → Y ≠ Z →
      IsHarmonicSet (L := L) X Y Z W → IsHarmonicSet (L := L) Y X W Z by
    refine ⟨h hCA hCB, fun h2 ↦ ?_⟩
    have hAD : A ≠ D := by
      rintro rfl
      obtain ⟨_, _, _, _, _, _, ⟨hAC, _⟩ | ⟨_, hBA⟩ | ⟨_, hAA, _⟩⟩ := h2
      · exact hCA hAC.symm
      · exact hAB hBA.symm
      · exact hAA rfl
    have hBD : B ≠ D := by
      rintro rfl
      obtain ⟨_, _, _, _, _, _, ⟨hAC, _⟩ | ⟨hAB', _⟩ | ⟨_, _, _, hBB, _⟩⟩ := h2
      · exact hCA hAC.symm
      · exact hAB hAB'
      · exact hBB rfl
    exact h hCA.symm hAD h2
  intro X Y Z W hYX hYZ hharm
  have hWY : W ≠ Y := hharm.ne_of_ne_endpoints hYX hYZ
  obtain ⟨hXZ, l₀, hX₀, hY₀, hZ₀, hW₀, hcase⟩ := hharm
  have hl₀ : l₀ = join (L := L) hXZ := (join_eq_of_mem hXZ hX₀ hZ₀).symm
  subst hl₀
  rcases hcase with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, hWX, hWZ, π, Q, hlπ, hdp1, hdp2, hY_ab, hW_cd⟩
  · exact absurd h1 hYX
  · exact absurd h2 hYZ
  have hhor : Q.horizon = join (L := L) hXZ := join_eq_of_mem Q.diagPoint₁_ne_diagPoint₂
    (hdp1.symm ▸ mem_join_left hXZ) (hdp2.symm ▸ mem_join_right hXZ)
  let hm_abh := Plane.lines_meet Q.diagAB_in_plane Q.horizon_in_plane
  have hW_not_ab : W ∉ Q.diagAB := fun hWab ↦ hWY
    ((meetPoint_eq_of_mem Q.diagAB_ne_horizon hm_abh hWab (hhor ▸ hW₀)).symm.trans
      (meetPoint_eq_of_mem Q.diagAB_ne_horizon hm_abh hY_ab (hhor ▸ hY₀)))
  let u0 := Q.sideAC; let u1 := Q.sideBD; let v0 := Q.sideDA; let v1 := Q.sideCB
  have hu0_π := Q.sideAC_in_plane; have hu1_π := Q.sideBD_in_plane
  have hv0_π := Q.sideDA_in_plane; have hv1_π := Q.sideCB_in_plane
  have hX_u0 : X ∈ u0 := hdp1 ▸ Q.diagPoint₁_mem_sideAC
  have hX_u1 : X ∈ u1 := hdp1 ▸ Q.diagPoint₁_mem_sideBD
  have hZ_v0 : Z ∈ v0 := hdp2 ▸ Q.diagPoint₂_mem_sideDA
  have hZ_v1 : Z ∈ v1 := hdp2 ▸ Q.diagPoint₂_mem_sideCB
  have hu0_ne_l : u0 ≠ join (L := L) hXZ :=
    fun h ↦ Q.vA_not_mem_horizon (by rw [hhor, ← h]; exact mem_join_left _)
  have hu1_ne_l : u1 ≠ join (L := L) hXZ :=
    fun h ↦ Q.vB_not_mem_horizon (by rw [hhor, ← h]; exact mem_join_left _)
  have hv0_ne_l : v0 ≠ join (L := L) hXZ :=
    fun h ↦ Q.vD_not_mem_horizon (by rw [hhor, ← h]; exact mem_join_left _)
  have hv1_ne_l : v1 ≠ join (L := L) hXZ :=
    fun h ↦ Q.vC_not_mem_horizon (by rw [hhor, ← h]; exact mem_join_left _)
  have hP11_W : Q.vB ≠ W := fun h ↦ Q.vB_not_mem_horizon (by rw [hhor, h]; exact hW₀)
  let d0 := join (L := L) hP11_W
  have hd0_π : LineInPlane d0 π := Plane.join_mem Q.vB_mem (hlπ W hW₀) hP11_W
  have hd0_ne_l : d0 ≠ join (L := L) hXZ :=
    fun h ↦ Q.vB_not_mem_horizon (by rw [hhor, ← h]; exact mem_join_left _)
  have hu0_ne_d0 : u0 ≠ d0 := fun h ↦ hd0_ne_l
    (line_eq_of_two_mem hWX (mem_join_right hP11_W) (by rw [← h]; exact hX_u0) hW₀ hX₀)
  have hv0_ne_d0 : v0 ≠ d0 := fun h ↦ hd0_ne_l
    (line_eq_of_two_mem hWZ (mem_join_right hP11_W) (by rw [← h]; exact hZ_v0) hW₀ hZ₀)
  let P20 := meetPoint hu0_ne_d0 (Plane.lines_meet hu0_π hd0_π)
  let P02 := meetPoint hv0_ne_d0 (Plane.lines_meet hv0_π hd0_π)
  have hP20_π : P20 ∈ π := hu0_π P20 (meetPoint_mem_left _ _)
  have hP02_π : P02 ∈ π := hv0_π P02 (meetPoint_mem_left _ _)
  have hP20_not_l : P20 ∉ join (L := L) hXZ := fun h ↦ by
    have hneX : P20 ≠ X := fun h2 ↦ hd0_ne_l
      (line_eq_of_two_mem hWX (mem_join_right hP11_W)
        (by rw [← h2]; exact meetPoint_mem_right _ _) hW₀ hX₀)
    exact hu0_ne_l (line_eq_of_two_mem hneX (meetPoint_mem_left _ _) hX_u0 h hX₀)
  have hP02_not_l : P02 ∉ join (L := L) hXZ := fun h ↦ by
    have hneZ : P02 ≠ Z := fun h2 ↦ hd0_ne_l
      (line_eq_of_two_mem hWZ (mem_join_right hP11_W)
        (by rw [← h2]; exact meetPoint_mem_right _ _) hW₀ hZ₀)
    exact hv0_ne_l (line_eq_of_two_mem hneZ (meetPoint_mem_left _ _) hZ_v0 h hZ₀)
  have hP20_Z : P20 ≠ Z := fun h ↦ hP20_not_l (by rw [h]; exact hZ₀)
  have hP02_X : P02 ≠ X := fun h ↦ hP02_not_l (by rw [h]; exact hX₀)
  let v2 := join (L := L) hP20_Z; let u2 := join (L := L) hP02_X
  have hv2_π : LineInPlane v2 π := Plane.join_mem hP20_π (hlπ Z hZ₀) hP20_Z
  have hu2_π : LineInPlane u2 π := Plane.join_mem hP02_π (hlπ X hX₀) hP02_X
  have hv2_ne_l : v2 ≠ join (L := L) hXZ :=
    fun h ↦ hP20_not_l (by rw [← h]; exact mem_join_left hP20_Z)
  have hu2_ne_l : u2 ≠ join (L := L) hXZ :=
    fun h ↦ hP02_not_l (by rw [← h]; exact mem_join_left hP02_X)
  have hu2_ne_u0 : u2 ≠ u0 := fun h ↦ by
    have hP02_eq : P02 = Q.vA := (meetPoint_eq_of_mem
      (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v0 hu0_ne_l) (Plane.lines_meet hu0_π hv0_π)
      (by rw [← h]; exact mem_join_left hP02_X) (meetPoint_mem_left _ _)).symm.trans
      (meetPoint_eq_of_mem (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v0 hu0_ne_l)
        (Plane.lines_meet hu0_π hv0_π)
        (mem_join_left Q.vA_ne_vC) (mem_join_right Q.vD_ne_vA))
    exact hW_not_ab (mem_join_of_mem Q.vA_ne_vB
      (by rw [← hP02_eq]; exact meetPoint_mem_right _ _)
      (mem_join_left hP11_W) (mem_join_right hP11_W))
  have hu2_ne_u1 : u2 ≠ u1 := fun h ↦ by
    have hP02_eq : P02 = Q.vD := (meetPoint_eq_of_mem
      (grid_line_ne_of_endpoints hXZ hX_u1 hZ_v0 hu1_ne_l) (Plane.lines_meet hu1_π hv0_π)
      (by rw [← h]; exact mem_join_left hP02_X) (meetPoint_mem_left _ _)).symm.trans
      (meetPoint_eq_of_mem (grid_line_ne_of_endpoints hXZ hX_u1 hZ_v0 hu1_ne_l)
        (Plane.lines_meet hu1_π hv0_π)
        (mem_join_right Q.vB_ne_vD) (mem_join_left Q.vD_ne_vA))
    have hu1_d0 : u1 = d0 := join_eq_of_mem Q.vB_ne_vD
      (mem_join_left hP11_W) (by rw [← hP02_eq]; exact meetPoint_mem_right _ _)
    exact hd0_ne_l (line_eq_of_two_mem hWX (mem_join_right hP11_W)
      (by rw [← hu1_d0]; exact hX_u1) hW₀ hX₀)
  have hv2_ne_v0 : v2 ≠ v0 := fun h ↦ by
    have hP20_eq : P20 = Q.vA := (meetPoint_eq_of_mem
      (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v0 hu0_ne_l) (Plane.lines_meet hu0_π hv0_π)
      (meetPoint_mem_left _ _) (by rw [← h]; exact mem_join_left hP20_Z)).symm.trans
      (meetPoint_eq_of_mem (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v0 hu0_ne_l)
        (Plane.lines_meet hu0_π hv0_π)
        (mem_join_left Q.vA_ne_vC) (mem_join_right Q.vD_ne_vA))
    exact hW_not_ab (mem_join_of_mem Q.vA_ne_vB
      (by rw [← hP20_eq]; exact meetPoint_mem_right _ _)
      (mem_join_left hP11_W) (mem_join_right hP11_W))
  have hv2_ne_v1 : v2 ≠ v1 := fun h ↦ by
    have hP20_eq : P20 = Q.vC := (meetPoint_eq_of_mem
      (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v1 hu0_ne_l) (Plane.lines_meet hu0_π hv1_π)
      (meetPoint_mem_left _ _) (by rw [← h]; exact mem_join_left hP20_Z)).symm.trans
      (meetPoint_eq_of_mem (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v1 hu0_ne_l)
        (Plane.lines_meet hu0_π hv1_π)
        (mem_join_right Q.vA_ne_vC) (mem_join_left Q.vC_ne_vB))
    have hv1_d0 : v1 = d0 := join_eq_of_mem Q.vC_ne_vB
      (by rw [← hP20_eq]; exact meetPoint_mem_right _ _) (mem_join_left hP11_W)
    exact hd0_ne_l (line_eq_of_two_mem hWZ (mem_join_right hP11_W)
      (by rw [← hv1_d0]; exact hZ_v1) hW₀ hZ₀)
  let P21 := meetPoint (grid_line_ne_of_endpoints hXZ hX_u1 (mem_join_right hP20_Z) hu1_ne_l)
    (Plane.lines_meet hu1_π hv2_π)
  let P12 := meetPoint (grid_line_ne_of_endpoints hXZ (mem_join_right hP02_X) hZ_v1 hu2_ne_l)
    (Plane.lines_meet hu2_π hv1_π)
  let P22 := meetPoint (grid_line_ne_of_endpoints hXZ (mem_join_right hP02_X)
    (mem_join_right hP20_Z) hu2_ne_l) (Plane.lines_meet hu2_π hv2_π)
  have hP21_π : P21 ∈ π := hu1_π P21 (meetPoint_mem_left _ _)
  have hP12_π : P12 ∈ π := hu2_π P12 (meetPoint_mem_left _ _)
  have hP22_π : P22 ∈ π := hu2_π P22 (meetPoint_mem_left _ _)
  have hP21_not_l : P21 ∉ join (L := L) hXZ :=
    grid_meet_not_mem_base hXZ hu1_π hv2_π hX_u1 (mem_join_right hP20_Z) hu1_ne_l hv2_ne_l
  have hP12_not_l : P12 ∉ join (L := L) hXZ :=
    grid_meet_not_mem_base hXZ hu2_π hv1_π (mem_join_right hP02_X) hZ_v1 hu2_ne_l hv1_ne_l
  have hP11_eq : Q.vB = meetPoint (grid_line_ne_of_endpoints hXZ hX_u1 hZ_v1 hu1_ne_l)
      (Plane.lines_meet hu1_π hv1_π) :=
    (eq_meetPoint_iff _ _).mpr ⟨mem_join_left Q.vB_ne_vD, mem_join_right Q.vC_ne_vB⟩
  have hP10_eq : Q.vC = meetPoint (grid_line_ne_of_endpoints hXZ hX_u0 hZ_v1 hu0_ne_l)
      (Plane.lines_meet hu0_π hv1_π) :=
    (eq_meetPoint_iff _ _).mpr ⟨mem_join_right Q.vA_ne_vC, mem_join_left Q.vC_ne_vB⟩
  have hP01_eq : Q.vD = meetPoint (grid_line_ne_of_endpoints hXZ hX_u1 hZ_v0 hu1_ne_l)
      (Plane.lines_meet hu1_π hv0_π) :=
    (eq_meetPoint_iff _ _).mpr ⟨mem_join_right Q.vB_ne_vD, mem_join_left Q.vD_ne_vA⟩
  have hP20_eq : P20 = meetPoint (grid_line_ne_of_endpoints hXZ hX_u0
      (mem_join_right hP20_Z) hu0_ne_l) (Plane.lines_meet hu0_π hv2_π) :=
    (eq_meetPoint_iff _ _).mpr ⟨meetPoint_mem_left _ _, mem_join_left hP20_Z⟩
  have hP02_eq : P02 = meetPoint (grid_line_ne_of_endpoints hXZ
      (mem_join_right hP02_X) hZ_v0 hu2_ne_l) (Plane.lines_meet hu2_π hv0_π) :=
    (eq_meetPoint_iff _ _).mpr ⟨mem_join_left hP02_X, meetPoint_mem_left _ _⟩
  have hP20_P21 : P20 ≠ P21 := by
    rw [hP20_eq]
    exact grid_meet_ne_of_left_ne hXZ hu0_π hu1_π hv2_π hX_u0 hX_u1 (mem_join_right hP20_Z)
      hu0_ne_l hu1_ne_l hv2_ne_l Q.sideAC_ne_sideBD
  have hP21_P11 : P21 ≠ Q.vB := by
    rw [hP11_eq]
    exact grid_meet_ne_of_right_ne hXZ hu1_π hv2_π hv1_π hX_u1 (mem_join_right hP20_Z) hZ_v1
      hu1_ne_l hv2_ne_l hv1_ne_l hv2_ne_v1
  have hP10_P20 : Q.vC ≠ P20 := by
    rw [hP10_eq, hP20_eq]
    exact grid_meet_ne_of_right_ne hXZ hu0_π hv1_π hv2_π hX_u0 hZ_v1 (mem_join_right hP20_Z)
      hu0_ne_l hv1_ne_l hv2_ne_l hv2_ne_v1.symm
  have hP11_P12 : Q.vB ≠ P12 := by
    rw [hP11_eq]
    exact grid_meet_ne_of_left_ne hXZ hu1_π hu2_π hv1_π hX_u1 (mem_join_right hP02_X) hZ_v1
      hu1_ne_l hu2_ne_l hv1_ne_l hu2_ne_u1.symm
  have hP12_P02 : P12 ≠ P02 := by
    rw [hP02_eq]
    exact grid_meet_ne_of_right_ne hXZ hu2_π hv1_π hv0_π (mem_join_right hP02_X) hZ_v1 hZ_v0
      hu2_ne_l hv1_ne_l hv0_ne_l Q.sideCB_ne_sideDA
  have hP02_P01 : P02 ≠ Q.vD := by
    rw [hP02_eq, hP01_eq]
    exact grid_meet_ne_of_left_ne hXZ hu2_π hu1_π hv0_π (mem_join_right hP02_X) hX_u1 hZ_v0
      hu2_ne_l hu1_ne_l hv0_ne_l hu2_ne_u1
  have hP21_P22 : P21 ≠ P22 := grid_meet_ne_of_left_ne hXZ hu1_π hu2_π hv2_π
    hX_u1 (mem_join_right hP02_X) (mem_join_right hP20_Z) hu1_ne_l hu2_ne_l hv2_ne_l hu2_ne_u1.symm
  have hP22_P12 : P22 ≠ P12 := grid_meet_ne_of_right_ne hXZ hu2_π hv2_π hv1_π
    (mem_join_right hP02_X) (mem_join_right hP20_Z) hZ_v1 hu2_ne_l hv2_ne_l hv1_ne_l hv2_ne_v1
  have hP20_P22 : P20 ≠ P22 := by
    rw [hP20_eq]
    exact grid_meet_ne_of_left_ne hXZ hu0_π hu2_π hv2_π hX_u0 (mem_join_right hP02_X)
      (mem_join_right hP20_Z) hu0_ne_l hu2_ne_l hv2_ne_l hu2_ne_u0.symm
  have hP22_P02 : P22 ≠ P02 := by
    rw [hP02_eq]
    exact grid_meet_ne_of_right_ne hXZ hu2_π hv2_π hv0_π (mem_join_right hP02_X)
      (mem_join_right hP20_Z) hZ_v0 hu2_ne_l hv2_ne_l hv0_ne_l hv2_ne_v0
  have hP10_P21 : Q.vC ≠ P21 := fun h ↦ Q.sideAC_ne_sideBD
    (line_eq_of_two_mem (fun h2 : P21 = X ↦ hP21_not_l (by rw [h2]; exact hX₀))
      (by rw [← h]; exact mem_join_right Q.vA_ne_vC) hX_u0 (meetPoint_mem_left _ _) hX_u1)
  have hP12_P01 : P12 ≠ Q.vD := fun h ↦ Q.sideCB_ne_sideDA
    (line_eq_of_two_mem (fun h2 : P12 = Z ↦ hP12_not_l (by rw [h2]; exact hZ₀))
      (meetPoint_mem_right _ _) hZ_v1 (by rw [h]; exact mem_join_left Q.vD_ne_vA) hZ_v0)
  have hP21_P12 : P21 ≠ P12 := fun h ↦ hu2_ne_u1
    (line_eq_of_two_mem (fun h2 : P21 = X ↦ hP21_not_l (by rw [h2]; exact hX₀))
      (by rw [h]; exact meetPoint_mem_left _ _) (mem_join_right hP02_X)
      (meetPoint_mem_left _ _) hX_u1)
  have hP00_P20 : Q.vA ≠ P20 := fun h ↦ hv2_ne_v0
    (line_eq_of_two_mem (fun h2 : Q.vA = Z ↦ Q.vA_not_mem_horizon (by rw [hhor, h2]; exact hZ₀))
      (by rw [h]; exact mem_join_left hP20_Z) (mem_join_right hP20_Z)
      (mem_join_right Q.vD_ne_vA) hZ_v0)
  have hP02_P00 : P02 ≠ Q.vA := fun h ↦ hu2_ne_u0
    (line_eq_of_two_mem (fun h2 : P02 = X ↦ hP02_not_l (by rw [h2]; exact hX₀))
      (mem_join_left hP02_X) (mem_join_right hP02_X)
      (by rw [h]; exact mem_join_left Q.vA_ne_vC) hX_u0)
  have hP11_P22 : Q.vB ≠ P22 := fun h ↦ hu2_ne_u1
    (line_eq_of_two_mem (fun h2 : Q.vB = X ↦ Q.vB_not_mem_horizon (by rw [hhor, h2]; exact hX₀))
      (by rw [h]; exact meetPoint_mem_left _ _) (mem_join_right hP02_X)
      (mem_join_left Q.vB_ne_vD) hX_u1)
  have hharm_orig : IsHarmonicSet (L := L) X Y Z W := ⟨hXZ, join (L := L) hXZ, hX₀, hY₀, hZ₀, hW₀,
    Or.inr (Or.inr ⟨hYX, hYZ, hWX, hWZ, π, Q, hlπ, hdp1, hdp2, hY_ab, hW_cd⟩)⟩
  have hP02_Z : P02 ≠ Z := fun h ↦ hP02_not_l (by rw [h]; exact hZ₀)
  have hP22_not_l : P22 ∉ join (L := L) hXZ :=
    grid_meet_not_mem_base hXZ hu2_π hv2_π (mem_join_right hP02_X) (mem_join_right hP20_Z)
      hu2_ne_l hv2_ne_l
  have hY_P10_P21 : Y ∈ join (L := L) hP10_P21 := by
    obtain ⟨Q_left, hdp1_l, hdp2_l, hqA, hqC, hqB, hqD⟩ :=
      Quadrangle.exists_ofSidesThroughDiagonalPoints
        (Ne.symm hXZ) (fun h ↦ hP20_not_l (join_comm (L := L) hXZ ▸ h))
        (fun h ↦ Q.vB_not_mem_horizon (by rw [hhor]; exact join_comm (L := L) hXZ ▸ h))
        hP20_π hP21_π Q.vB_mem Q.vC_mem
        hP20_P21 (mem_join_of_mem hP20_P21 (mem_join_left hP20_Z) (meetPoint_mem_right _ _)
          (mem_join_right hP20_Z))
        (Ne.symm Q.vC_ne_vB) (mem_join_of_mem (Ne.symm Q.vC_ne_vB) (mem_join_right Q.vC_ne_vB)
          (mem_join_left Q.vC_ne_vB) hZ_v1)
        hP21_P11 (mem_join_of_mem hP21_P11 (meetPoint_mem_left _ _)
          (mem_join_left Q.vB_ne_vD) hX_u1)
        hP10_P20 (mem_join_of_mem hP10_P20 (mem_join_right Q.vA_ne_vC)
          (meetPoint_mem_left _ _) hX_u0)
    have hW_ab_l : W ∈ Q_left.diagAB := by
      refine mem_join_of_mem Q_left.vA_ne_vB ?_ ?_ (mem_join_right hP11_W)
      · rw [hqA]; exact meetPoint_mem_right _ _
      · rw [hqB]; exact mem_join_left hP11_W
    have hY_cd := Q_left.mem_diagCD_of_isHarmonicSet (Ne.symm hXZ)
      (fun x hx ↦ hlπ x (join_comm (L := L) hXZ ▸ hx)) hdp1_l hdp2_l hW_ab_l
      (isHarmonicSet_swap_first_pair.mp (isHarmonicSet_swap_second_pair.mp hharm_orig))
      hWZ hWX
    have hdiag_l : Q_left.diagCD = join (L := L) hP10_P21 := by
      refine line_eq_of_two_mem hP10_P21 ?_ ?_ (mem_join_left hP10_P21) (mem_join_right hP10_P21)
      · rw [← hqD]; exact mem_join_right Q_left.vC_ne_vD
      · rw [← hqC]; exact mem_join_left Q_left.vC_ne_vD
    rw [← hdiag_l]; exact hY_cd
  have hY_P12_P01 : Y ∈ join (L := L) hP12_P01 := by
    obtain ⟨Q_bot, hdp1_b, hdp2_b, hqA, hqC, hqB, hqD⟩ :=
      Quadrangle.exists_ofSidesThroughDiagonalPoints
        (Ne.symm hXZ)
        (fun h ↦ Q.vB_not_mem_horizon (by rw [hhor]; exact join_comm (L := L) hXZ ▸ h))
        (fun h ↦ hP02_not_l (join_comm (L := L) hXZ ▸ h))
        Q.vB_mem hP12_π hP02_π Q.vD_mem
        hP11_P12 (mem_join_of_mem hP11_P12 (mem_join_right Q.vC_ne_vB)
          (meetPoint_mem_right _ _) hZ_v1)
        hP02_P01 (mem_join_of_mem hP02_P01 (meetPoint_mem_left _ _)
          (mem_join_left Q.vD_ne_vA) hZ_v0)
        hP12_P02 (mem_join_of_mem hP12_P02 (meetPoint_mem_left _ _)
          (mem_join_left hP02_X) (mem_join_right hP02_X))
        (Ne.symm Q.vB_ne_vD) (mem_join_of_mem (Ne.symm Q.vB_ne_vD) (mem_join_right Q.vB_ne_vD)
          (mem_join_left Q.vB_ne_vD) hX_u1)
    have hW_ab_b : W ∈ Q_bot.diagAB := by
      refine mem_join_of_mem Q_bot.vA_ne_vB ?_ ?_ (mem_join_right hP11_W)
      · rw [hqA]; exact mem_join_left hP11_W
      · rw [hqB]; exact meetPoint_mem_right _ _
    have hY_cd := Q_bot.mem_diagCD_of_isHarmonicSet (Ne.symm hXZ)
      (fun x hx ↦ hlπ x (join_comm (L := L) hXZ ▸ hx)) hdp1_b hdp2_b hW_ab_b
      (isHarmonicSet_swap_first_pair.mp (isHarmonicSet_swap_second_pair.mp hharm_orig))
      hWZ hWX
    have hdiag_b : Q_bot.diagCD = join (L := L) hP12_P01 := by
      refine line_eq_of_two_mem hP12_P01 ?_ ?_ (mem_join_left hP12_P01) (mem_join_right hP12_P01)
      · rw [← hqC]; exact mem_join_left Q_bot.vC_ne_vD
      · rw [← hqD]; exact mem_join_right Q_bot.vC_ne_vD
    rw [← hdiag_b]; exact hY_cd
  have hY_P11_P22 : Y ∈ join (L := L) hP11_P22 := by
    obtain ⟨Q_big, hdp1_big, hdp2_big, hqA, hqC, hqB, hqD⟩ :=
      Quadrangle.exists_ofSidesThroughDiagonalPoints (Ne.symm hXZ)
        (fun h ↦ hP20_not_l (join_comm (L := L) hXZ ▸ h))
        (fun h ↦ hP02_not_l (join_comm (L := L) hXZ ▸ h))
        hP20_π hP22_π hP02_π Q.vA_mem
        hP20_P22 (mem_join_of_mem hP20_P22 (mem_join_left hP20_Z) (meetPoint_mem_right _ _)
          (mem_join_right hP20_Z))
        hP02_P00 (mem_join_of_mem hP02_P00 (meetPoint_mem_left _ _)
          (mem_join_right Q.vD_ne_vA) hZ_v0)
        hP22_P02 (mem_join_of_mem hP22_P02 (meetPoint_mem_left _ _) (mem_join_left hP02_X)
          (mem_join_right hP02_X))
        hP00_P20 (mem_join_of_mem hP00_P20 (mem_join_left Q.vA_ne_vC)
          (meetPoint_mem_left _ _) hX_u0)
    have hP22_P00 : P22 ≠ Q.vA := fun h ↦ hv2_ne_v0
      (line_eq_of_two_mem (fun h2 : Q.vA = Z ↦ Q.vA_not_mem_horizon (by rw [hhor, h2]; exact hZ₀))
        (by rw [← h]; exact meetPoint_mem_right _ _) (mem_join_right hP20_Z)
        (mem_join_right Q.vD_ne_vA) hZ_v0)
    have hdiag_big : Q_big.diagCD = join (L := L) hP22_P00 := by
      refine line_eq_of_two_mem hP22_P00 ?_ ?_ (mem_join_left hP22_P00) (mem_join_right hP22_P00)
      · rw [← hqC]; exact mem_join_left Q_big.vC_ne_vD
      · rw [← hqD]; exact mem_join_right Q_big.vC_ne_vD
    have hW_ab_big : W ∈ Q_big.diagAB := by
      refine mem_join_of_mem Q_big.vA_ne_vB ?_ ?_ (mem_join_right hP11_W)
      · rw [hqA]; exact meetPoint_mem_right _ _
      · rw [hqB]; exact meetPoint_mem_right _ _
    have hY_22_00 : Y ∈ join (L := L) hP22_P00 := by
      rw [← hdiag_big]
      exact Q_big.mem_diagCD_of_isHarmonicSet
        (Ne.symm hXZ) (fun x hx ↦ hlπ x (join_comm (L := L) hXZ ▸ hx)) hdp1_big hdp2_big hW_ab_big
        (isHarmonicSet_swap_first_pair.mp (isHarmonicSet_swap_second_pair.mp hharm_orig))
        hWZ hWX
    have hP00_Y : Q.vA ≠ Y := fun h ↦ Q.vA_not_mem_horizon (by rw [hhor, h]; exact hY₀)
    have hP22_mem_00Y : P22 ∈ join (L := L) hP00_Y := by
      rw [join_eq_of_mem hP00_Y (mem_join_right hP22_P00) hY_22_00]
      exact mem_join_left hP22_P00
    have hP22_ab : P22 ∈ Q.diagAB := by
      rw [Quadrangle.diagAB_def, ← join_eq_of_mem (L := L) hP00_Y (mem_join_left Q.vA_ne_vB) hY_ab]
      exact hP22_mem_00Y
    exact mem_join_of_mem hP11_P22 (mem_join_right Q.vA_ne_vB) hP22_ab hY_ab
  have hW_P21_P12 : W ∈ join (L := L) hP21_P12 := by
    have hP12_P11 : P12 ≠ Q.vB := hP11_P12.symm
    obtain ⟨Q_tr, hdp1_tr, hdp2_tr, hqA, hqC, hqB, hqD⟩ :=
      Quadrangle.exists_ofSidesThroughDiagonalPoints hXZ
        (fun h ↦ Q.vB_not_mem_horizon (by rw [hhor]; exact h))
        hP22_not_l
        Q.vB_mem hP21_π hP22_π hP12_π
        hP21_P11.symm (mem_join_of_mem hP21_P11.symm (mem_join_left Q.vB_ne_vD)
          (meetPoint_mem_left _ _) hX_u1)
        hP22_P12 (mem_join_of_mem hP22_P12 (meetPoint_mem_left _ _)
          (meetPoint_mem_left _ _) (mem_join_right hP02_X))
        hP21_P22 (mem_join_of_mem hP21_P22 (meetPoint_mem_right _ _)
          (meetPoint_mem_right _ _) (mem_join_right hP20_Z))
        hP12_P11 (mem_join_of_mem hP12_P11 (meetPoint_mem_right _ _)
          (mem_join_right Q.vC_ne_vB) hZ_v1)
    have hY_ab_tr : Y ∈ Q_tr.diagAB := by
      refine mem_join_of_mem Q_tr.vA_ne_vB ?_ ?_ hY_P11_P22
      · rw [hqA]; exact mem_join_left hP11_P22
      · rw [hqB]; exact mem_join_right hP11_P22
    have hdiag_tr : Q_tr.diagCD = join (L := L) hP21_P12 := by
      refine line_eq_of_two_mem hP21_P12 ?_ ?_ (mem_join_left hP21_P12) (mem_join_right hP21_P12)
      · rw [← hqC]; exact mem_join_left Q_tr.vC_ne_vD
      · rw [← hqD]; exact mem_join_right Q_tr.vC_ne_vD
    rw [← hdiag_tr]
    exact Q_tr.mem_diagCD_of_isHarmonicSet hXZ hlπ hdp1_tr hdp2_tr
      hY_ab_tr hharm_orig hYX hYZ
  have hW_dc : W ∈ join (L := L) (Ne.symm Q.vC_ne_vD) := by
    rw [← join_comm (L := L) Q.vC_ne_vD]; exact hW_cd
  have hYW_eq_XZ : join (L := L) hXZ = join (L := L) hWY.symm :=
    (join_eq_of_mem (L := L) hWY.symm hY₀ hW₀).symm
  obtain ⟨Q_mid, hdp1_m, hdp2_m, hqA_m, hqC_m, hqB_m, hqD_m⟩ :=
    Quadrangle.exists_ofSidesThroughDiagonalPoints
      hWY.symm
      (fun h ↦ Q.vC_not_mem_horizon (by rw [hhor, hYW_eq_XZ]; exact h))
      (fun h ↦ hP12_not_l (by rw [hYW_eq_XZ]; exact h))
      Q.vC_mem hP21_π hP12_π Q.vD_mem
      hP10_P21 hY_P10_P21 hP12_P01 hY_P12_P01
      hP21_P12 hW_P21_P12 (Ne.symm Q.vC_ne_vD) hW_dc
  have hZ_ab_m : Z ∈ Q_mid.diagAB := by
    refine mem_join_of_mem Q_mid.vA_ne_vB ?_ ?_ hZ_v1
    · rw [hqA_m]; exact mem_join_left Q.vC_ne_vB
    · rw [hqB_m]; exact meetPoint_mem_right _ _
  have hX_cd_m : X ∈ Q_mid.diagCD := by
    refine mem_join_of_mem Q_mid.vC_ne_vD ?_ ?_ hX_u1
    · rw [hqC_m]; exact meetPoint_mem_left _ _
    · rw [hqD_m]; exact mem_join_right Q.vB_ne_vD
  exact isHarmonicSet_swap_second_pair.mp ⟨hWY.symm, join (L := L) hXZ, hY₀, hZ₀, hW₀, hX₀,
    Or.inr (Or.inr ⟨hYZ.symm, hWZ.symm, hYX.symm, hWX.symm,
      π, Q_mid, hlπ, hdp1_m, hdp2_m, hZ_ab_m, hX_cd_m⟩)⟩

/-- Variant of `isHarmonicSet_swap_pairs` when `C ≠ D` is known instead of `C ≠ A` and `C ≠ B`. -/
lemma IsHarmonicSet.swap_pairs [NonFano P L] {A C B D : P}
    (h : IsHarmonicSet (L := L) A C B D) (hCD : C ≠ D) :
    IsHarmonicSet (L := L) C A D B := by
  have hCA : C ≠ A := by
    rintro rfl
    obtain ⟨hAB, _, _, _, _, _, ⟨_, rfl⟩ | ⟨hBA, _⟩ | ⟨hAA, _⟩⟩ := h
    · exact hCD rfl
    · exact hAB hBA
    · exact hAA rfl
  have hCB : C ≠ B := by
    rintro rfl
    obtain ⟨hAB, _, _, _, _, _, ⟨hAB', _⟩ | ⟨_, rfl⟩ | ⟨_, hBB, _⟩⟩ := h
    · exact hAB hAB'.symm
    · exact hCD rfl
    · exact hBB rfl
  exact (isHarmonicSet_swap_pairs h.ne hCA hCB).mp h

end NonFanoProps

end NonFanoAndSymmetry

end Papers.arxiv_2410_16667
