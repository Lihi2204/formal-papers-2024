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

public import Papers.arxiv_2410_16667.HarmonicTheorem

/-!
# Harmonic Pencils, Projections, and Sections

Formalizes harmonic pencils and their invariance under central projections and planar sections from
Section 2 of Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`, lines 108–113, 138–139):

- `IsHarmonicPencil`, `Quadrangle.isHarmonicPencil_diags`: four concurrent lines forming a
  harmonic pencil via a quadrangle whose diagonal lines are the first pair and whose diagonal
  points lie on the second pair.
- `project_harmonicSet`, `perspPoint_isHarmonicSet`, `centralProj_preserves_harmonicSet`,
  `cut_harmonicPencil`: projecting a harmonic set from an external point produces a harmonic
  pencil, and cutting a harmonic pencil by a line not through its center produces a harmonic set.

## Main declarations

- `Papers.«arxiv-2410.16667».IsHarmonicPencil`, `project_harmonicSet`,
  `centralProj_preserves_harmonicSet`, `cut_harmonicPencil`
-/

@[expose] public section

namespace Papers.arxiv_2410_16667

section HarmonicPencils

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- Four concurrent lines `a, c, b, d` in a plane `π` form a *harmonic pencil*
(`IsHarmonicPencil π a c b d`) if `a ≠ b`, they share a common center `O`, and either
`(c = a ∧ d = a)` or `(c = b ∧ d = b)` or (`c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b` and there exists a
quadrangle in `π` whose diagonal lines are `a, b` and whose diagonal points lie on `c, d`). -/
def IsHarmonicPencil (π : Plane P L) (a c b d : L) : Prop :=
  LineInPlane a π ∧ LineInPlane c π ∧ LineInPlane b π ∧ LineInPlane d π ∧
  a ≠ b ∧
  (∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b ∧ O ∈ d) ∧
  ((c = a ∧ d = a) ∨ (c = b ∧ d = b) ∨
    (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
      ∃ Q : Quadrangle π, Q.diagAB = a ∧ Q.diagCD = b ∧ Q.diagPoint₁ ∈ c ∧ Q.diagPoint₂ ∈ d))

/-- Definitional unfolding of `IsHarmonicPencil`. -/
lemma isHarmonicPencil_def (π : Plane P L) (a c b d : L) :
    IsHarmonicPencil π a c b d =
      (LineInPlane a π ∧ LineInPlane c π ∧ LineInPlane b π ∧ LineInPlane d π ∧
       a ≠ b ∧
       (∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b ∧ O ∈ d) ∧
       ((c = a ∧ d = a) ∨ (c = b ∧ d = b) ∨
         (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
           ∃ Q : Quadrangle π, Q.diagAB = a ∧ Q.diagCD = b ∧
             Q.diagPoint₁ ∈ c ∧ Q.diagPoint₂ ∈ d))) := rfl

/-- Explicit characterization of `IsHarmonicPencil`. -/
@[simp] lemma isHarmonicPencil_iff {π : Plane P L} {a c b d : L} :
    IsHarmonicPencil π a c b d ↔
      LineInPlane a π ∧ LineInPlane c π ∧ LineInPlane b π ∧ LineInPlane d π ∧
      a ≠ b ∧
      (∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b ∧ O ∈ d) ∧
      ((c = a ∧ d = a) ∨ (c = b ∧ d = b) ∨
        (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
          ∃ Q : Quadrangle π, Q.diagAB = a ∧ Q.diagCD = b ∧
            Q.diagPoint₁ ∈ c ∧ Q.diagPoint₂ ∈ d)) := Iff.rfl

/-- Any quadrangle induces a harmonic pencil on its diagonal lines and lines from its center to
its diagonal points. -/
lemma Quadrangle.isHarmonicPencil_diags {π : Plane P L} (Q : Quadrangle π)
    (hc₁ : Q.center ≠ Q.diagPoint₁) (hc₂ : Q.center ≠ Q.diagPoint₂) :
    IsHarmonicPencil π Q.diagAB (join hc₁) Q.diagCD (join hc₂) :=
  ⟨Q.diagAB_in_plane, Plane.join_mem Q.center_mem_plane Q.diagPoint₁_mem_plane hc₁,
    Q.diagCD_in_plane, Plane.join_mem Q.center_mem_plane Q.diagPoint₂_mem_plane hc₂,
    Q.diagAB_ne_diagCD,
    ⟨Q.center, Q.center_mem_diagAB, mem_join_left hc₁, Q.center_mem_diagCD, mem_join_left hc₂⟩,
    Or.inr (Or.inr ⟨fun h ↦ Q.diagPoint₁_not_mem_diagAB (h ▸ mem_join_right hc₁),
      fun h ↦ Q.diagPoint₁_not_mem_diagCD (h ▸ mem_join_right hc₁),
      fun h ↦ Q.diagPoint₂_not_mem_diagAB (h ▸ mem_join_right hc₂),
      fun h ↦ Q.diagPoint₂_not_mem_diagCD (h ▸ mem_join_right hc₂),
      Q, rfl, rfl, mem_join_right hc₁, mem_join_right hc₂⟩)⟩

/-- **Projection of a harmonic set** (`HarmonicCurves.tex`, Section 2, line 138): any point
`O ∈ π` not on the support line of a harmonic set `A, C, B, D` projects them to a harmonic
pencil `O ∨ A, O ∨ C, O ∨ B, O ∨ D`. -/
theorem project_harmonicSet [NonFano P L] {π : Plane P L} {A C B D O : P}
    (hharm : IsHarmonicSet (L := L) A C B D) (hAB : A ≠ B)
    (hlπ : LineInPlane (join (L := L) hAB) π)
    (hOπ : O ∈ π) (hO_not : O ∉ join (L := L) hAB) :
    IsHarmonicPencil π
      (join (fun h : O = A ↦ hO_not (by rw [h]; exact mem_join_left hAB)))
      (join (fun h : O = C ↦ hO_not (by rw [h]; exact hharm.mem_join.1)))
      (join (fun h : O = B ↦ hO_not (by rw [h]; exact mem_join_right hAB)))
      (join (fun h : O = D ↦ hO_not (by rw [h]; exact hharm.mem_join.2))) := by
  have hOA : O ≠ A := fun h ↦ hO_not (by rw [h]; exact mem_join_left hAB)
  have hOC : O ≠ C := fun h ↦ hO_not (by rw [h]; exact hharm.mem_join.1)
  have hOB : O ≠ B := fun h ↦ hO_not (by rw [h]; exact mem_join_right hAB)
  have hOD : O ≠ D := fun h ↦ hO_not (by rw [h]; exact hharm.mem_join.2)
  have hab : join (L := L) hOA ≠ join (L := L) hOB := fun h ↦ hO_not
    (mem_join_of_mem hAB (mem_join_right hOA)
      (by rw [h]; exact mem_join_right hOB) (mem_join_left hOA))
  refine ⟨Plane.join_mem hOπ (hlπ A (mem_join_left hAB)) hOA,
    Plane.join_mem hOπ (hlπ C hharm.mem_join.1) hOC,
    Plane.join_mem hOπ (hlπ B (mem_join_right hAB)) hOB,
    Plane.join_mem hOπ (hlπ D hharm.mem_join.2) hOD, hab,
    ⟨O, mem_join_left hOA, mem_join_left hOC, mem_join_left hOB, mem_join_left hOD⟩, ?_⟩
  obtain ⟨_, l₀, hA₀, hC₀, hB₀, hD₀, hcase⟩ := hharm
  have hl₀ : l₀ = join (L := L) hAB := (join_eq_of_mem hAB hA₀ hB₀).symm
  subst hl₀
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hCA, hCB, hDA, hDB, π₀, Q₀, hlπ₀, hdp1, hdp2,
      hC_ab, hD_cd⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have hharm_orig : IsHarmonicSet (L := L) A C B D :=
      ⟨hAB, join (L := L) hAB, hA₀, hC₀, hB₀, hD₀, Or.inr (Or.inr ⟨hCA, hCB, hDA, hDB, π₀, Q₀, hlπ₀,
        hdp1, hdp2, hC_ab, hD_cd⟩)⟩
    have hCD : C ≠ D := (hharm_orig.ne_of_ne_endpoints hCA hCB).symm
    have hca : join (L := L) hOC ≠ join (L := L) hOA := fun h ↦ hO_not
      ((join_eq_of_mem hCA hC₀ hA₀) ▸ mem_join_of_mem hCA (mem_join_right hOC)
        (by rw [h]; exact mem_join_right hOA) (mem_join_left hOC))
    have hcb : join (L := L) hOC ≠ join (L := L) hOB := fun h ↦ hO_not
      ((join_eq_of_mem hCB hC₀ hB₀) ▸ mem_join_of_mem hCB (mem_join_right hOC)
        (by rw [h]; exact mem_join_right hOB) (mem_join_left hOC))
    have hda : join (L := L) hOD ≠ join (L := L) hOA := fun h ↦ hO_not
      ((join_eq_of_mem hDA hD₀ hA₀) ▸ mem_join_of_mem hDA (mem_join_right hOD)
        (by rw [h]; exact mem_join_right hOA) (mem_join_left hOD))
    have hdb : join (L := L) hOD ≠ join (L := L) hOB := fun h ↦ hO_not
      ((join_eq_of_mem hDB hD₀ hB₀) ▸ mem_join_of_mem hDB (mem_join_right hOD)
        (by rw [h]; exact mem_join_right hOB) (mem_join_left hOD))
    obtain ⟨vA, hvAa, hvAO, hvAA⟩ := exists_third_point_on_line (P := P) (join (L := L) hOA) O A
    have hvAπ : vA ∈ π := Plane.join_mem hOπ (hlπ A (mem_join_left hAB)) hOA vA hvAa
    have hvA_not_l : vA ∉ join (L := L) hAB := fun hvAl ↦ hO_not
      (line_eq_of_two_mem hvAA hvAa (mem_join_right hOA) hvAl (mem_join_left hAB) ▸
        mem_join_left hOA)
    have hvAC : vA ≠ C := fun h ↦ hvA_not_l (by rw [h]; exact hC₀)
    have hvAD : vA ≠ D := fun h ↦ hvA_not_l (by rw [h]; exact hD₀)
    let hbπ := Plane.join_mem hOπ (hlπ B (mem_join_right hAB)) hOB
    have hmAC_ne_b : join (L := L) hvAC ≠ join (L := L) hOB := fun h ↦ hO_not
      ((join_eq_of_mem hCB hC₀ hB₀) ▸ mem_join_of_mem hCB (by rw [← h]; exact mem_join_right hvAC)
        (mem_join_right hOB) (mem_join_left hOB))
    have hmAD_ne_b : join (L := L) hvAD ≠ join (L := L) hOB := fun h ↦ hO_not
      ((join_eq_of_mem hDB hD₀ hB₀) ▸ mem_join_of_mem hDB (by rw [← h]; exact mem_join_right hvAD)
        (mem_join_right hOB) (mem_join_left hOB))
    let vC := meetPoint hmAC_ne_b (Plane.lines_meet (Plane.join_mem hvAπ (hlπ C hC₀) hvAC) hbπ)
    let vD := meetPoint hmAD_ne_b (Plane.lines_meet (Plane.join_mem hvAπ (hlπ D hD₀) hvAD) hbπ)
    have hvCπ : vC ∈ π := hbπ vC (meetPoint_mem_right _ _)
    have hvDπ : vD ∈ π := hbπ vD (meetPoint_mem_right _ _)
    have hvC_not_l : vC ∉ join (L := L) hAB := fun hvCl ↦ by
      have hvCB : vC ≠ B := fun h ↦ hvA_not_l (by
        rw [← join_eq_of_mem hCB hC₀ hB₀,
          join_eq_of_mem hCB (mem_join_right hvAC) (h ▸ meetPoint_mem_left _ _)]
        exact mem_join_left hvAC)
      exact hO_not (by
        rw [← join_eq_of_mem hvCB hvCl (mem_join_right hAB),
          join_eq_of_mem hvCB (meetPoint_mem_right _ _) (mem_join_right hOB)]
        exact mem_join_left hOB)
    have hvD_not_l : vD ∉ join (L := L) hAB := fun hvDl ↦ by
      have hvDB : vD ≠ B := fun h ↦ hvA_not_l (by
        rw [← join_eq_of_mem hDB hD₀ hB₀,
          join_eq_of_mem hDB (mem_join_right hvAD) (h ▸ meetPoint_mem_left _ _)]
        exact mem_join_left hvAD)
      exact hO_not (by
        rw [← join_eq_of_mem hvDB hvDl (mem_join_right hAB),
          join_eq_of_mem hvDB (meetPoint_mem_right _ _) (mem_join_right hOB)]
        exact mem_join_left hOB)
    have hvCD : vC ≠ D := fun h ↦ hvC_not_l (by rw [h]; exact hD₀)
    have hvDC : vD ≠ C := fun h ↦ hvD_not_l (by rw [h]; exact hC₀)
    have hmBD_ne_mBC : join (L := L) hvCD ≠ join (L := L) hvDC := fun h ↦ hvC_not_l (by
      have hC_mCD : C ∈ join (L := L) hvCD := by rw [h]; exact mem_join_right hvDC
      have heq : join (L := L) hvCD = join (L := L) hCD :=
        line_eq_of_two_mem hCD hC_mCD (mem_join_right hvCD) (mem_join_left hCD) (mem_join_right hCD)
      rw [← join_eq_of_mem hCD hC₀ hD₀, ← heq]
      exact mem_join_left hvCD)
    let vB := meetPoint hmBD_ne_mBC (Plane.lines_meet
      (Plane.join_mem hvCπ (hlπ D hD₀) hvCD) (Plane.join_mem hvDπ (hlπ C hC₀) hvDC))
    have hvAvC : vA ≠ vC := fun h ↦ hab
      (line_eq_of_two_mem hvAO hvAa (mem_join_left hOA)
        (by rw [h]; exact meetPoint_mem_right _ _) (mem_join_left hOB))
    have hvDvA : vD ≠ vA := fun h ↦ hab
      (line_eq_of_two_mem hvAO hvAa (mem_join_left hOA)
        (by rw [← h]; exact meetPoint_mem_right _ _) (mem_join_left hOB))
    have hvBvD : vB ≠ vD := fun h ↦ hvA_not_l (by
      have hvDD : D ≠ vD := fun h2 ↦ hvD_not_l (by rw [← h2]; exact hD₀)
      have heq_cd_ad : join (L := L) hvCD = join (L := L) hvAD :=
        line_eq_of_two_mem hvDD (mem_join_right hvCD) (h ▸ meetPoint_mem_left _ _)
          (mem_join_right hvAD) (meetPoint_mem_left _ _)
      have hvA_cd : vA ∈ join (L := L) hvCD := heq_cd_ad ▸ mem_join_left hvAD
      have heq_ac_cd : join (L := L) hvAC = join (L := L) hvCD :=
        line_eq_of_two_mem hvAvC (mem_join_left hvAC) (meetPoint_mem_left _ _)
          hvA_cd (mem_join_left hvCD)
      have hC_cd : C ∈ join (L := L) hvCD := heq_ac_cd ▸ mem_join_right hvAC
      have heq_cd_ab : join (L := L) hvCD = join (L := L) hAB :=
        (join_eq_of_mem hCD hC_cd (mem_join_right hvCD)).symm.trans
          (join_eq_of_mem hCD hC₀ hD₀)
      exact heq_cd_ab ▸ hvA_cd)
    have hvCvB : vC ≠ vB := fun h ↦ hvA_not_l (by
      have hvCC : C ≠ vC := fun h2 ↦ hvC_not_l (by rw [← h2]; exact hC₀)
      have heq_dc_ac : join (L := L) hvDC = join (L := L) hvAC :=
        line_eq_of_two_mem hvCC (mem_join_right hvDC) (h.symm ▸ meetPoint_mem_right _ _)
          (mem_join_right hvAC) (meetPoint_mem_left _ _)
      have hvD_ac : vD ∈ join (L := L) hvAC := heq_dc_ac ▸ mem_join_left hvDC
      have heq_ac_ad : join (L := L) hvAC = join (L := L) hvAD :=
        line_eq_of_two_mem hvDvA.symm (mem_join_left hvAC) hvD_ac
          (mem_join_left hvAD) (meetPoint_mem_left _ _)
      have hD_ac : D ∈ join (L := L) hvAC := heq_ac_ad ▸ mem_join_right hvAD
      have heq_ac_ab : join (L := L) hvAC = join (L := L) hAB :=
        (join_eq_of_mem hCD (mem_join_right hvAC) hD_ac).symm.trans
          (join_eq_of_mem hCD hC₀ hD₀)
      exact heq_ac_ab ▸ mem_join_left hvAC)
    have hvA_not_cd : vA ∉ join (L := L) hCD := by rwa [join_eq_of_mem hCD hC₀ hD₀]
    obtain ⟨Q, hdp1_Q, hdp2_Q, hqA, hqC, _, hqD⟩ :=
      Quadrangle.exists_ofSidesThroughDiagonalPoints hCD hvA_not_cd
        (fun hvBl ↦ hvC_not_l (by
          have hvBD : vB ≠ D := fun h ↦ hvD_not_l (by
            have heq_dc_cd : join (L := L) hvDC = join (L := L) hCD :=
              line_eq_of_two_mem hCD (mem_join_right hvDC) (h ▸ meetPoint_mem_right _ _)
                (mem_join_left hCD) (mem_join_right hCD)
            rw [← join_eq_of_mem hCD hC₀ hD₀, ← heq_dc_cd]
            exact mem_join_left hvDC)
          have heq_cd_cd : join (L := L) hvCD = join (L := L) hCD :=
            (join_eq_of_mem hvBD (meetPoint_mem_left _ _) (mem_join_right hvCD)).symm.trans
              (join_eq_of_mem hvBD hvBl (mem_join_right hCD))
          rw [← join_eq_of_mem hCD hC₀ hD₀, ← heq_cd_cd]
          exact mem_join_left hvCD))
        hvAπ hvCπ
        (Plane.join_mem hvCπ (hlπ D hD₀) hvCD vB (meetPoint_mem_left _ _)) hvDπ
        hvAvC (mem_join_of_mem hvAvC (mem_join_left hvAC) (meetPoint_mem_left _ _)
          (mem_join_right hvAC))
        hvBvD (mem_join_of_mem hvBvD (meetPoint_mem_right _ _) (mem_join_left hvDC)
          (mem_join_right hvDC))
        hvCvB (mem_join_of_mem hvCvB (mem_join_left hvCD) (meetPoint_mem_left _ _)
          (mem_join_right hvCD))
        hvDvA (mem_join_of_mem hvDvA (meetPoint_mem_left _ _) (mem_join_left hvAD)
          (mem_join_right hvAD))
    have hB_cd : B ∈ Q.diagCD :=
      mem_join_of_mem Q.vC_ne_vD (hqC ▸ meetPoint_mem_right _ _) (hqD ▸ meetPoint_mem_right _ _)
        (mem_join_right hOB)
    have hA_ab : A ∈ Q.diagAB := by
      have hhor_Q : Q.horizon = join (L := L) hAB :=
        join_eq_of_mem Q.diagPoint₁_ne_diagPoint₂ (hdp1_Q.symm ▸ hC₀) (hdp2_Q.symm ▸ hD₀)
      have hB_eq : Q.diagMeetCD = B := meetPoint_eq_of_mem Q.diagCD_ne_horizon
        (Plane.lines_meet Q.diagCD_in_plane Q.horizon_in_plane) hB_cd (hhor_Q ▸ hB₀)
      have hharm_Q : IsHarmonicSet (L := L) C B D Q.diagMeetAB :=
        isHarmonicSet_swap_second_pair.mp
          (hdp1_Q ▸ hdp2_Q ▸ hB_eq ▸ Q.isHarmonicSet_diagHorizon)
      have hharm_orig' : IsHarmonicSet (L := L) C B D A :=
        isHarmonicSet_swap_second_pair.mp ((isHarmonicSet_swap_pairs hAB hCA hCB).mp hharm_orig)
      rw [harmonicSet_unique hharm_orig' hharm_Q]
      exact Q.diagMeetAB_mem_diagAB
    refine Or.inr (Or.inr ⟨hca, hcb, hda, hdb, Q, ?_, ?_,
      hdp1_Q.symm ▸ mem_join_right hOC, hdp2_Q.symm ▸ mem_join_right hOD⟩)
    · exact line_eq_of_two_mem hvAA (hqA ▸ mem_join_left Q.vA_ne_vB) hA_ab
        hvAa (mem_join_right hOA)
    · exact join_eq_of_mem Q.vC_ne_vD
        (hqC ▸ meetPoint_mem_right _ _) (hqD ▸ meetPoint_mem_right _ _)

/-- 3D perspective projection of a point `x ∈ π₁` from a center `O ∉ π₁, π₂` onto `π₂`. -/
noncomputable def perspPoint {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x : P} (hx₁ : x ∈ π₁) : P :=
  planeMeetPoint (l := join (L := L) (fun h : O = x ↦ hO₁ (by rw [h]; exact hx₁))) (π := π₂)
    (fun hl ↦ hO₂ (hl O (mem_join_left _)))

lemma perspPoint_mem_plane {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x : P} (hx₁ : x ∈ π₁) : perspPoint hO₁ hO₂ hx₁ ∈ π₂ :=
  planeMeetPoint_mem_plane _

lemma perspPoint_mem_join {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x : P} (hx₁ : x ∈ π₁) :
    perspPoint hO₁ hO₂ hx₁ ∈ join (L := L) (fun h : O = x ↦ hO₁ (by rw [h]; exact hx₁)) :=
  planeMeetPoint_mem_line _

private lemma perspPoint_congr {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x y : P} (hx₁ : x ∈ π₁) (hy₁ : y ∈ π₁) (hxy : x = y) :
    perspPoint hO₁ hO₂ hx₁ = perspPoint hO₁ hO₂ hy₁ := by
  subst hxy; rfl

lemma perspPoint_inv {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x : P} (hx₁ : x ∈ π₁) :
    perspPoint hO₂ hO₁ (perspPoint_mem_plane hO₁ hO₂ hx₁) = x := by
  have hOx : O ≠ x := fun h ↦ hO₁ (by rw [h]; exact hx₁)
  have hOx' : O ≠ perspPoint hO₁ hO₂ hx₁ :=
    fun h ↦ hO₂ (by rw [h]; exact perspPoint_mem_plane hO₁ hO₂ hx₁)
  have hj : join (L := L) hOx' = join (L := L) hOx :=
    join_eq_of_mem hOx' (mem_join_left hOx) (perspPoint_mem_join hO₁ hO₂ hx₁)
  exact ((eq_planeMeetPoint_iff _).mpr ⟨hj ▸ mem_join_right hOx, hx₁⟩).symm

lemma perspPoint_injective {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x y : P} (hx₁ : x ∈ π₁) (hy₁ : y ∈ π₁)
    (heq : perspPoint hO₁ hO₂ hx₁ = perspPoint hO₁ hO₂ hy₁) : x = y :=
  (perspPoint_inv hO₁ hO₂ hx₁).symm.trans
    ((perspPoint_congr hO₂ hO₁ _ _ heq).trans (perspPoint_inv hO₁ hO₂ hy₁))

lemma perspPoint_collinear {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {x y z : P} (hx₁ : x ∈ π₁) (hy₁ : y ∈ π₁) (hz₁ : z ∈ π₁)
    (hcol : Collinear (L := L) x y z) :
    Collinear (L := L) (perspPoint hO₁ hO₂ hx₁) (perspPoint hO₁ hO₂ hy₁)
      (perspPoint hO₁ hO₂ hz₁) := by
  obtain ⟨m, hxm, hym, hzm⟩ := hcol
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne x z with rfl | hxz
    · obtain ⟨l₀, _⟩ := ProjectiveSpace.exists_skew_lines (P := P) (L := L)
      obtain ⟨w, hw⟩ := exists_point_on_line (P := P) l₀
      by_cases hpw : perspPoint hO₁ hO₂ hx₁ = w
      · exact ⟨l₀, hpw ▸ hw, hpw ▸ hw, hpw ▸ hw⟩
      · exact ⟨join hpw, mem_join_left hpw, mem_join_left hpw, mem_join_left hpw⟩
    · have hne : perspPoint hO₁ hO₂ hx₁ ≠ perspPoint hO₁ hO₂ hz₁ :=
        fun h ↦ hxz (perspPoint_injective hO₁ hO₂ hx₁ hz₁ h)
      exact ⟨join hne, mem_join_left hne, mem_join_left hne, mem_join_right hne⟩
  · have hm_eq : m = join (L := L) hxy := (join_eq_of_mem hxy hxm hym).symm
    have hOm : O ∉ m := fun hOm ↦ hO₁ ((hm_eq ▸ Plane.join_mem hx₁ hy₁ hxy) O hOm)
    let π_O := planeOfLinePoint m hOm
    have hπ_ne : π_O ≠ π₂ := fun h ↦ hO₂ (h ▸ point_mem_planeOfLinePoint m hOm)
    have h_in : ∀ {w : P} (hw₁ : w ∈ π₁), w ∈ m →
        perspPoint hO₁ hO₂ hw₁ ∈ planeMeetLine hπ_ne := by
      intro w hw₁ hwm
      have hOw : O ≠ w := fun h ↦ hO₁ (by rw [h]; exact hw₁)
      exact (mem_planeMeetLine_iff hπ_ne).mpr
        ⟨Plane.join_mem (point_mem_planeOfLinePoint m hOm)
          (lineInPlane_planeOfLinePoint m hOm w hwm) hOw _ (perspPoint_mem_join hO₁ hO₂ hw₁),
         perspPoint_mem_plane hO₁ hO₂ hw₁⟩
    exact ⟨planeMeetLine hπ_ne, h_in hx₁ hxm, h_in hy₁ hym, h_in hz₁ hzm⟩

/-- 3D perspective projection between planes preserves harmonic sets. -/
lemma perspPoint_isHarmonicSet {O : P} {π₁ π₂ : Plane P L} (hO₁ : O ∉ π₁) (hO₂ : O ∉ π₂)
    {A C B D : P} (hA₁ : A ∈ π₁) (hC₁ : C ∈ π₁) (hB₁ : B ∈ π₁) (hD₁ : D ∈ π₁)
    (hharm : IsHarmonicSet (L := L) A C B D) :
    IsHarmonicSet (L := L) (perspPoint hO₁ hO₂ hA₁) (perspPoint hO₁ hO₂ hC₁)
      (perspPoint hO₁ hO₂ hB₁) (perspPoint hO₁ hO₂ hD₁) := by
  have hA'B' : perspPoint hO₁ hO₂ hA₁ ≠ perspPoint hO₁ hO₂ hB₁ :=
    fun h ↦ hharm.ne (perspPoint_injective hO₁ hO₂ hA₁ hB₁ h)
  obtain ⟨hAB, l₀, hA₀, hC₀, hB₀, hD₀, hcase⟩ := hharm
  have hl₀ : l₀ = join (L := L) hAB := (join_eq_of_mem hAB hA₀ hB₀).symm
  subst hl₀
  obtain ⟨m', hA'm', hC'm', hB'm'⟩ :=
    perspPoint_collinear hO₁ hO₂ hA₁ hC₁ hB₁ ⟨join (L := L) hAB, hA₀, hC₀, hB₀⟩
  have hm'_eq : m' = join (L := L) hA'B' := (join_eq_of_mem hA'B' hA'm' hB'm').symm
  subst hm'_eq
  have hD'l' : perspPoint hO₁ hO₂ hD₁ ∈ join (L := L) hA'B' := by
    obtain ⟨m₂, hA'm₂, hB'm₂, hD'm₂⟩ :=
      perspPoint_collinear hO₁ hO₂ hA₁ hB₁ hD₁ ⟨join (L := L) hAB, hA₀, hB₀, hD₀⟩
    exact mem_join_of_mem hA'B' hA'm₂ hB'm₂ hD'm₂
  have hl'π₂ : LineInPlane (join (L := L) hA'B') π₂ :=
    Plane.join_mem (perspPoint_mem_plane hO₁ hO₂ hA₁) (perspPoint_mem_plane hO₁ hO₂ hB₁) hA'B'
  refine ⟨hA'B', join (L := L) hA'B', mem_join_left hA'B', hC'm', mem_join_right hA'B', hD'l', ?_⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hCA, hCB, hDA, hDB, π₀, Q₀, hlπ₀, hdp1, hdp2,
      hC_ab, hD_cd⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have hC'A' : perspPoint hO₁ hO₂ hC₁ ≠ perspPoint hO₁ hO₂ hA₁ :=
      fun h ↦ hCA (perspPoint_injective hO₁ hO₂ hC₁ hA₁ h)
    have hC'B' : perspPoint hO₁ hO₂ hC₁ ≠ perspPoint hO₁ hO₂ hB₁ :=
      fun h ↦ hCB (perspPoint_injective hO₁ hO₂ hC₁ hB₁ h)
    have hD'A' : perspPoint hO₁ hO₂ hD₁ ≠ perspPoint hO₁ hO₂ hA₁ :=
      fun h ↦ hDA (perspPoint_injective hO₁ hO₂ hD₁ hA₁ h)
    have hD'B' : perspPoint hO₁ hO₂ hD₁ ≠ perspPoint hO₁ hO₂ hB₁ :=
      fun h ↦ hDB (perspPoint_injective hO₁ hO₂ hD₁ hB₁ h)
    obtain ⟨D'', Q', hD''l', hD''A', hD''B', hdp1', hdp2', hC'_ab, hD''_cd⟩ :=
      exists_quadrangle_of_collinear hA'B' hC'm' hC'A' hC'B' hl'π₂
    let D₁_back := perspPoint hO₂ hO₁ (hl'π₂ D'' hD''l')
    have h_mem_back : ∀ {u v w : P} (hu : u ∈ π₂) (hv : v ∈ π₂) (hw : w ∈ π₁)
        (huv : perspPoint hO₂ hO₁ hu ≠ perspPoint hO₂ hO₁ hv),
        Collinear (L := L) u v (perspPoint hO₁ hO₂ hw) → w ∈ join (L := L) huv := by
      intro u v w hu hv hw huv hcol
      obtain ⟨m₃, h1, h2, h3⟩ := perspPoint_collinear hO₂ hO₁ hu hv
        (perspPoint_mem_plane hO₁ hO₂ hw) hcol
      rw [perspPoint_inv hO₁ hO₂ hw] at h3
      exact mem_join_of_mem huv h1 h2 h3
    have hD₁_back_l : D₁_back ∈ join (L := L) hAB := by
      obtain ⟨m₃, h1, h2, h3⟩ := perspPoint_collinear hO₂ hO₁
        (perspPoint_mem_plane hO₁ hO₂ hA₁) (perspPoint_mem_plane hO₁ hO₂ hB₁)
        (hl'π₂ D'' hD''l')
        ⟨join (L := L) hA'B', mem_join_left hA'B', mem_join_right hA'B', hD''l'⟩
      simp only [perspPoint_inv] at h1 h2
      exact mem_join_of_mem hAB h1 h2 h3
    have hnot_col_back : ∀ {u v w : P} (hu : u ∈ π₂) (hv : v ∈ π₂) (hw : w ∈ π₂),
        ¬ Collinear (L := L) u v w →
        ¬ Collinear (L := L) (perspPoint hO₂ hO₁ hu) (perspPoint hO₂ hO₁ hv)
          (perspPoint hO₂ hO₁ hw) := by
      intro u v w hu hv hw hnc hcol
      have hcol' := perspPoint_collinear hO₁ hO₂ (perspPoint_mem_plane hO₂ hO₁ hu)
        (perspPoint_mem_plane hO₂ hO₁ hv) (perspPoint_mem_plane hO₂ hO₁ hw) hcol
      simp only [perspPoint_inv] at hcol'
      exact hnc hcol'
    let Q_back : Quadrangle π₁ :=
      ⟨perspPoint hO₂ hO₁ Q'.vA_mem, perspPoint hO₂ hO₁ Q'.vC_mem,
       perspPoint hO₂ hO₁ Q'.vB_mem, perspPoint hO₂ hO₁ Q'.vD_mem,
       perspPoint_mem_plane hO₂ hO₁ Q'.vA_mem, perspPoint_mem_plane hO₂ hO₁ Q'.vC_mem,
       perspPoint_mem_plane hO₂ hO₁ Q'.vB_mem, perspPoint_mem_plane hO₂ hO₁ Q'.vD_mem,
       hnot_col_back _ _ _ Q'.generalPosition.1, hnot_col_back _ _ _ Q'.generalPosition.2.1,
       hnot_col_back _ _ _ Q'.generalPosition.2.2.1, hnot_col_back _ _ _ Q'.generalPosition.2.2.2⟩
    have hdp1_b : Q_back.diagPoint₁ = A := meetPoint_eq_of_mem _ _
      (h_mem_back Q'.vA_mem Q'.vC_mem hA₁ Q_back.vA_ne_vC ⟨Q'.sideAC, mem_join_left _,
        mem_join_right _, hdp1' ▸ Q'.diagPoint₁_mem_sideAC⟩)
      (h_mem_back Q'.vB_mem Q'.vD_mem hA₁ Q_back.vB_ne_vD ⟨Q'.sideBD, mem_join_left _,
        mem_join_right _, hdp1' ▸ Q'.diagPoint₁_mem_sideBD⟩)
    have hdp2_b : Q_back.diagPoint₂ = B := meetPoint_eq_of_mem _ _
      (h_mem_back Q'.vC_mem Q'.vB_mem hB₁ Q_back.vC_ne_vB ⟨Q'.sideCB, mem_join_left _,
        mem_join_right _, hdp2' ▸ Q'.diagPoint₂_mem_sideCB⟩)
      (h_mem_back Q'.vD_mem Q'.vA_mem hB₁ Q_back.vD_ne_vA ⟨Q'.sideDA, mem_join_left _,
        mem_join_right _, hdp2' ▸ Q'.diagPoint₂_mem_sideDA⟩)
    have hD₁_eq : D₁_back = D := harmonicSet_unique
      ⟨hAB, join (L := L) hAB, hA₀, hC₀, hB₀, hD₁_back_l,
        Or.inr (Or.inr ⟨hCA, hCB,
          fun h : D₁_back = A ↦ hD''A'
            ((perspPoint_inv hO₂ hO₁ (hl'π₂ D'' hD''l')).symm.trans
              (perspPoint_congr hO₁ hO₂ (perspPoint_mem_plane _ _ _) hA₁ h)),
          fun h : D₁_back = B ↦ hD''B'
            ((perspPoint_inv hO₂ hO₁ (hl'π₂ D'' hD''l')).symm.trans
              (perspPoint_congr hO₁ hO₂ (perspPoint_mem_plane _ _ _) hB₁ h)),
          π₁, Q_back, Plane.join_mem hA₁ hB₁ hAB, hdp1_b, hdp2_b,
          h_mem_back Q'.vA_mem Q'.vB_mem hC₁ Q_back.vA_ne_vB
            ⟨Q'.diagAB, mem_join_left _, mem_join_right _, hC'_ab⟩,
          by
            obtain ⟨m₃, h1, h2, h3⟩ := perspPoint_collinear hO₂ hO₁ Q'.vC_mem Q'.vD_mem
              (hl'π₂ D'' hD''l') ⟨Q'.diagCD, mem_join_left _, mem_join_right _, hD''_cd⟩
            exact mem_join_of_mem Q_back.vC_ne_vD h1 h2 h3⟩)⟩
      ⟨hAB, join (L := L) hAB, hA₀, hC₀, hB₀, hD₀, Or.inr (Or.inr ⟨hCA, hCB, hDA, hDB, π₀, Q₀,
        hlπ₀, hdp1, hdp2, hC_ab, hD_cd⟩)⟩
    have hD''_eq_D' : D'' = perspPoint hO₁ hO₂ hD₁ :=
      (perspPoint_inv hO₂ hO₁ (hl'π₂ D'' hD''l')).symm.trans
        (perspPoint_congr hO₁ hO₂ (perspPoint_mem_plane _ _ _) hD₁ hD₁_eq)
    exact Or.inr (Or.inr ⟨hC'A', hC'B', hD'A', hD'B', π₂, Q', hl'π₂, hdp1', hdp2', hC'_ab,
      hD''_eq_D' ▸ hD''_cd⟩)

/-- **Central projection preserves harmonic sets** (`HarmonicCurves.tex`, Section 2, line 138):
given two lines `m₁, m₂` in a plane `π` and a center `O ∈ π \ (m₁ ∪ m₂)`, projecting a harmonic
set `A₁, C₁, B₁, D₁` on `m₁` from `O` onto `m₂` yields a harmonic set `A₂, C₂, B₂, D₂` on `m₂`. -/
theorem centralProj_preserves_harmonicSet {π : Plane P L} {m₁ m₂ : L}
    (hm₁ : LineInPlane m₁ π) (hm₂ : LineInPlane m₂ π)
    {O : P} (hOπ : O ∈ π) (hOm₁ : O ∉ m₁) (hOm₂ : O ∉ m₂)
    {A₁ C₁ B₁ D₁ A₂ C₂ B₂ D₂ : P}
    (hA₁ : A₁ ∈ m₁) (hC₁ : C₁ ∈ m₁) (hB₁ : B₁ ∈ m₁) (hD₁ : D₁ ∈ m₁)
    (hA₂ : A₂ ∈ m₂) (hC₂ : C₂ ∈ m₂) (hB₂ : B₂ ∈ m₂) (hD₂ : D₂ ∈ m₂)
    (hOA : A₂ ∈ join (L := L) (fun h : O = A₁ ↦ hOm₁ (by rw [h]; exact hA₁)))
    (hOC : C₂ ∈ join (L := L) (fun h : O = C₁ ↦ hOm₁ (by rw [h]; exact hC₁)))
    (hOB : B₂ ∈ join (L := L) (fun h : O = B₁ ↦ hOm₁ (by rw [h]; exact hB₁)))
    (hOD : D₂ ∈ join (L := L) (fun h : O = D₁ ↦ hOm₁ (by rw [h]; exact hD₁)))
    (hharm : IsHarmonicSet (L := L) A₁ C₁ B₁ D₁) :
    IsHarmonicSet (L := L) A₂ C₂ B₂ D₂ := by
  obtain ⟨O', hO'_not_π⟩ := exists_point_not_mem_plane π
  have hO'_not_m₂ : O' ∉ m₂ := fun h ↦ hO'_not_π (hm₂ O' h)
  let π' := planeOfLinePoint m₂ hO'_not_m₂
  have hO'π' : O' ∈ π' := point_mem_planeOfLinePoint m₂ hO'_not_m₂
  have hm₂π' : LineInPlane m₂ π' := lineInPlane_planeOfLinePoint m₂ hO'_not_m₂
  have hO_not_π' : O ∉ π' := fun hOπ' ↦
    hO'_not_π (((Plane.eq_of_line_point hm₂ hOπ hOm₂).trans
      (Plane.eq_of_line_point hm₂π' hOπ' hOm₂).symm) ▸ hO'π')
  have hOO' : O ≠ O' := fun h ↦ hO'_not_π (by rw [← h]; exact hOπ)
  obtain ⟨O'', hO''_line, hO''_O, hO''_O'⟩ :=
    exists_third_point_on_line (P := P) (join (L := L) hOO') O O'
  have hO''_not_π : O'' ∉ π := fun hO''π ↦ hO'_not_π (Plane.join_mem hOπ hO''π (Ne.symm hO''_O) O'
    (mem_join_of_mem (Ne.symm hO''_O) (mem_join_left hOO') hO''_line (mem_join_right hOO')))
  have hO''_not_π' : O'' ∉ π' := fun hO''π' ↦ hO_not_π' (Plane.join_mem hO'π' hO''π'
    (Ne.symm hO''_O') O
    (mem_join_of_mem (Ne.symm hO''_O') (mem_join_right hOO') hO''_line (mem_join_left hOO')))
  let A' := perspPoint hO''_not_π hO''_not_π' (hm₁ A₁ hA₁)
  let C' := perspPoint hO''_not_π hO''_not_π' (hm₁ C₁ hC₁)
  let B' := perspPoint hO''_not_π hO''_not_π' (hm₁ B₁ hB₁)
  let D' := perspPoint hO''_not_π hO''_not_π' (hm₁ D₁ hD₁)
  have hharm' : IsHarmonicSet (L := L) A' C' B' D' :=
    perspPoint_isHarmonicSet hO''_not_π hO''_not_π'
      (hm₁ A₁ hA₁) (hm₁ C₁ hC₁) (hm₁ B₁ hB₁) (hm₁ D₁ hD₁) hharm
  have hO'_not_l' : O' ∉ join (L := L) hharm'.ne := fun hO'_l' ↦ by
    have hO''_not_m₁ : O'' ∉ m₁ := fun h ↦ hO''_not_π (hm₁ O'' h)
    let π_O'' := planeOfLinePoint m₁ hO''_not_m₁
    have hA'_πO'' : A' ∈ π_O'' := Plane.join_mem
      (point_mem_planeOfLinePoint m₁ hO''_not_m₁)
      (lineInPlane_planeOfLinePoint m₁ hO''_not_m₁ A₁ hA₁)
      (fun h : O'' = A₁ ↦ hO''_not_π (by rw [h]; exact hm₁ A₁ hA₁)) A'
      (perspPoint_mem_join _ _ _)
    have hB'_πO'' : B' ∈ π_O'' := Plane.join_mem
      (point_mem_planeOfLinePoint m₁ hO''_not_m₁)
      (lineInPlane_planeOfLinePoint m₁ hO''_not_m₁ B₁ hB₁)
      (fun h : O'' = B₁ ↦ hO''_not_π (by rw [h]; exact hm₁ B₁ hB₁)) B'
      (perspPoint_mem_join _ _ _)
    have hO'_πO'' : O' ∈ π_O'' :=
      Plane.join_mem hA'_πO'' hB'_πO'' hharm'.ne O' hO'_l'
    have hO_πO'' : O ∈ π_O'' := Plane.join_mem
      (point_mem_planeOfLinePoint m₁ hO''_not_m₁) hO'_πO'' hO''_O' O
      (mem_join_of_mem hO''_O' hO''_line (mem_join_right hOO') (mem_join_left hOO'))
    exact hO''_not_π (((Plane.eq_of_line_point hm₁ hOπ hOm₁).trans
      (Plane.eq_of_line_point (lineInPlane_planeOfLinePoint m₁ hO''_not_m₁)
        hO_πO'' hOm₁).symm) ▸ point_mem_planeOfLinePoint m₁ hO''_not_m₁)
  have hl'π' : LineInPlane (join (L := L) hharm'.ne) π' :=
    Plane.join_mem (perspPoint_mem_plane _ _ _) (perspPoint_mem_plane _ _ _) hharm'.ne
  obtain ⟨W, hW_not_π'⟩ := exists_point_not_mem_plane π'
  have hW_not_l' : W ∉ join (L := L) hharm'.ne := fun h ↦ hW_not_π' (hl'π' W h)
  let π'' := planeOfLinePoint (join (L := L) hharm'.ne) hW_not_l'
  have hl'π'' : LineInPlane (join (L := L) hharm'.ne) π'' :=
    lineInPlane_planeOfLinePoint (join (L := L) hharm'.ne) hW_not_l'
  have hO'_not_π'' : O' ∉ π'' := fun hO'π'' ↦
    hW_not_π' (((Plane.eq_of_line_point hl'π' hO'π' hO'_not_l').trans
      (Plane.eq_of_line_point hl'π'' hO'π'' hO'_not_l').symm) ▸
      point_mem_planeOfLinePoint (join (L := L) hharm'.ne) hW_not_l')
  have hharm'' : IsHarmonicSet (L := L)
      (perspPoint hO'_not_π'' hO'_not_π (hl'π'' A' (mem_join_left hharm'.ne)))
      (perspPoint hO'_not_π'' hO'_not_π (hl'π'' C' hharm'.mem_join.1))
      (perspPoint hO'_not_π'' hO'_not_π (hl'π'' B' (mem_join_right hharm'.ne)))
      (perspPoint hO'_not_π'' hO'_not_π (hl'π'' D' hharm'.mem_join.2)) :=
    perspPoint_isHarmonicSet hO'_not_π'' hO'_not_π
      (hl'π'' A' (mem_join_left hharm'.ne)) (hl'π'' C' hharm'.mem_join.1)
      (hl'π'' B' (mem_join_right hharm'.ne)) (hl'π'' D' hharm'.mem_join.2) hharm'
  have h_pt : ∀ {X₁ X₂ : P} (hX₁ : X₁ ∈ m₁) (hX₂ : X₂ ∈ m₂)
      (hOX : X₂ ∈ join (L := L) (fun h : O = X₁ ↦ hOm₁ (by rw [h]; exact hX₁)))
      (hX'_in : perspPoint hO''_not_π hO''_not_π' (hm₁ X₁ hX₁) ∈ π''),
      perspPoint hO'_not_π'' hO'_not_π hX'_in = X₂ := by
    intro X₁ X₂ hX₁ hX₂ hOX hX'_in
    let X' := perspPoint hO''_not_π hO''_not_π' (hm₁ X₁ hX₁)
    have hO''X₁ : O'' ≠ X₁ := fun h ↦ hO''_not_π (by rw [h]; exact hm₁ X₁ hX₁)
    have hO_not_O''X₁ : O ∉ join (L := L) hO''X₁ := fun hO_in ↦ by
      have heq1 : join (L := L) hO''X₁ = join (L := L) hOO' :=
        (join_eq_of_mem hO''_O (mem_join_left hO''X₁) hO_in).symm.trans
          (join_eq_of_mem hO''_O hO''_line (mem_join_left hOO'))
      have heq2 : join (L := L) hO''X₁ =
          join (L := L) (fun h : O = X₁ ↦ hOm₁ (by rw [h]; exact hX₁)) :=
        (join_eq_of_mem (fun h : O = X₁ ↦ hOm₁ (by rw [h]; exact hX₁))
          hO_in (mem_join_right hO''X₁)).symm
      exact hO'_not_π (Plane.join_mem hOπ (hm₂ X₂ hX₂)
        (fun h : O = X₂ ↦ hOm₂ (by rw [h]; exact hX₂)) O'
        (by
          rw [join_eq_of_mem (fun h : O = X₂ ↦ hOm₂ (by rw [h]; exact hX₂))
            (mem_join_left _) hOX, ← heq2, heq1]
          exact mem_join_right hOO'))
    let π_X := planeOfLinePoint (join (L := L) hO''X₁) hO_not_O''X₁
    have hO_πX : O ∈ π_X := point_mem_planeOfLinePoint _ _
    have hO''_πX : O'' ∈ π_X := lineInPlane_planeOfLinePoint _ _ O'' (mem_join_left hO''X₁)
    have hX₁_πX : X₁ ∈ π_X := lineInPlane_planeOfLinePoint _ _ X₁ (mem_join_right hO''X₁)
    have hO'_πX : O' ∈ π_X := Plane.join_mem hO_πX hO''_πX (Ne.symm hO''_O) O'
      (mem_join_of_mem (Ne.symm hO''_O) (mem_join_left hOO') hO''_line (mem_join_right hOO'))
    have hX'_πX : X' ∈ π_X := lineInPlane_planeOfLinePoint _ _ X' (perspPoint_mem_join _ _ _)
    have hX₂_πX : X₂ ∈ π_X := Plane.join_mem hO_πX hX₁_πX
      (fun h : O = X₁ ↦ hOm₁ (by rw [h]; exact hX₁)) X₂ hOX
    have hO'X' : O' ≠ X' := fun h ↦ hO'_not_π'' (by rw [h]; exact hX'_in)
    have hX₂_in : X₂ ∈ join (L := L) hO'X' := by
      have hπX_ne_π' : π_X ≠ π' := fun h ↦ hO''_not_π' (by rw [← h]; exact hO''_πX)
      have heq_l : join (L := L) hO'X' = planeMeetLine hπX_ne_π' :=
        join_eq_of_mem hO'X'
          ((mem_planeMeetLine_iff hπX_ne_π').mpr ⟨hO'_πX, hO'π'⟩)
          ((mem_planeMeetLine_iff hπX_ne_π').mpr ⟨hX'_πX, perspPoint_mem_plane _ _ _⟩)
      rw [heq_l]
      exact (mem_planeMeetLine_iff hπX_ne_π').mpr ⟨hX₂_πX, hm₂π' X₂ hX₂⟩
    exact ((eq_planeMeetPoint_iff _).mpr ⟨hX₂_in, hm₂ X₂ hX₂⟩).symm
  rwa [h_pt hA₁ hA₂ hOA _, h_pt hC₁ hC₂ hOC _,
    h_pt hB₁ hB₂ hOB _, h_pt hD₁ hD₂ hOD _] at hharm''

/-- **Section of a harmonic pencil** (`HarmonicCurves.tex`, Section 2, line 138): any line `l`
in `π` not passing through the center `O` of a harmonic pencil `a, c, b, d` cuts it in a harmonic
set `l ∧ a, l ∧ c, l ∧ b, l ∧ d`. -/
theorem cut_harmonicPencil [NonFano P L] {π : Plane P L} {a c b d l : L}
    (hpencil : IsHarmonicPencil π a c b d) (hlπ : LineInPlane l π)
    {O : P} (hOa : O ∈ a) (hOc : O ∈ c) (hOb : O ∈ b) (hOd : O ∈ d) (hOl : O ∉ l) :
    IsHarmonicSet (L := L)
      (meetPoint (fun h : l = a ↦ hOl (by rw [h]; exact hOa)) (Plane.lines_meet hlπ hpencil.1))
      (meetPoint (fun h : l = c ↦ hOl (by rw [h]; exact hOc)) (Plane.lines_meet hlπ hpencil.2.1))
      (meetPoint (fun h : l = b ↦ hOl (by rw [h]; exact hOb)) (Plane.lines_meet hlπ hpencil.2.2.1))
      (meetPoint (fun h : l = d ↦ hOl (by rw [h]; exact hOd))
        (Plane.lines_meet hlπ hpencil.2.2.2.1)) := by
  obtain ⟨haπ, hcπ, hbπ, hdπ, hab, _, hcase⟩ := hpencil
  let A := meetPoint (fun h : l = a ↦ hOl (by rw [h]; exact hOa)) (Plane.lines_meet hlπ haπ)
  let C := meetPoint (fun h : l = c ↦ hOl (by rw [h]; exact hOc)) (Plane.lines_meet hlπ hcπ)
  let B := meetPoint (fun h : l = b ↦ hOl (by rw [h]; exact hOb)) (Plane.lines_meet hlπ hbπ)
  let D := meetPoint (fun h : l = d ↦ hOl (by rw [h]; exact hOd)) (Plane.lines_meet hlπ hdπ)
  have hA_l : A ∈ l := meetPoint_mem_left _ _; have hC_l : C ∈ l := meetPoint_mem_left _ _
  have hB_l : B ∈ l := meetPoint_mem_left _ _; have hD_l : D ∈ l := meetPoint_mem_left _ _
  have hA_a : A ∈ a := meetPoint_mem_right _ _; have hC_c : C ∈ c := meetPoint_mem_right _ _
  have hB_b : B ∈ b := meetPoint_mem_right _ _; have hD_d : D ∈ d := meetPoint_mem_right _ _
  have hAB : A ≠ B := fun h ↦ hab
    (line_eq_of_two_mem (fun h2 : O = A ↦ hOl (by rw [h2]; exact hA_l))
      hOa hA_a hOb (by rw [h]; exact hB_b))
  rcases hcase with ⟨hca, hda⟩ | ⟨hcb, hdb⟩ | ⟨hca, hcb, _, _, Q, hQa, hQb, hdp1_c, hdp2_d⟩
  · have hCA : C = A := (meetPoint_eq_of_mem (fun h : l = a ↦ hOl (by rw [h]; exact hOa))
      (Plane.lines_meet hlπ haπ) hC_l (by rw [← hca]; exact hC_c)).symm
    have hDA : D = A := (meetPoint_eq_of_mem (fun h : l = a ↦ hOl (by rw [h]; exact hOa))
      (Plane.lines_meet hlπ haπ) hD_l (by rw [← hda]; exact hD_d)).symm
    change IsHarmonicSet (L := L) A C B D
    rw [hCA, hDA]
    exact isHarmonicSet_left hAB
  · have hCB : C = B := (meetPoint_eq_of_mem (fun h : l = b ↦ hOl (by rw [h]; exact hOb))
      (Plane.lines_meet hlπ hbπ) hC_l (by rw [← hcb]; exact hC_c)).symm
    have hDB : D = B := (meetPoint_eq_of_mem (fun h : l = b ↦ hOl (by rw [h]; exact hOb))
      (Plane.lines_meet hlπ hbπ) hD_l (by rw [← hdb]; exact hD_d)).symm
    change IsHarmonicSet (L := L) A C B D
    rw [hCB, hDB]
    exact isHarmonicSet_right hAB
  · have hO_eq_center : O = Q.center :=
      (meetPoint_eq_of_mem Q.diagAB_ne_diagCD ⟨O, hQa ▸ hOa, hQb ▸ hOb⟩
        (hQa ▸ hOa) (hQb ▸ hOb)).symm
    have hO_not_hor : O ∉ Q.horizon := by rw [hO_eq_center]; exact Q.center_not_mem_horizon
    have hO_dp1 : O ≠ Q.diagPoint₁ := fun h ↦ hO_not_hor (by rw [h]; exact Q.diagPoint₁_mem_horizon)
    have hO_dp2 : O ≠ Q.diagPoint₂ := fun h ↦ hO_not_hor (by rw [h]; exact Q.diagPoint₂_mem_horizon)
    have hharm_proj := centralProj_preserves_harmonicSet Q.horizon_in_plane hlπ
      (by rw [hO_eq_center]; exact Q.center_mem_plane) hO_not_hor hOl
      Q.diagPoint₁_mem_horizon Q.diagMeetAB_mem_horizon Q.diagPoint₂_mem_horizon
      Q.diagMeetCD_mem_horizon hC_l hA_l hD_l hB_l
      (mem_join_of_mem hO_dp1 hOc hdp1_c hC_c)
      (mem_join_of_mem
        (fun h : O = Q.diagMeetAB ↦ hO_not_hor (by rw [h]; exact Q.diagMeetAB_mem_horizon))
        (hQa ▸ hOa) Q.diagMeetAB_mem_diagAB (hQa ▸ hA_a))
      (mem_join_of_mem hO_dp2 hOd hdp2_d hD_d)
      (mem_join_of_mem
        (fun h : O = Q.diagMeetCD ↦ hO_not_hor (by rw [h]; exact Q.diagMeetCD_mem_horizon))
        (hQb ▸ hOb) Q.diagMeetCD_mem_diagCD (hQb ▸ hB_b))
      Q.isHarmonicSet_diagHorizon
    have hCA : C ≠ A := fun h ↦ hca
      (line_eq_of_two_mem (fun h2 : O = C ↦ hOl (by rw [h2]; exact hC_l))
        hOc hC_c hOa (by rw [h]; exact hA_a))
    have hCB : C ≠ B := fun h ↦ hcb
      (line_eq_of_two_mem (fun h2 : O = C ↦ hOl (by rw [h2]; exact hC_l))
        hOc hC_c hOb (by rw [h]; exact hB_b))
    exact (isHarmonicSet_swap_pairs hAB hCA hCB).mpr hharm_proj

end HarmonicPencils


end Papers.arxiv_2410_16667
