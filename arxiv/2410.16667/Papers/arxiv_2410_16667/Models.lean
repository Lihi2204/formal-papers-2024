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
public import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# Coordinate Projective 3-Space Models over Division Rings

This module constructs the canonical coordinate projective 3-space `(ProjPoint D, ProjLine D)`
over any division ring `D` (`ℙ D (Fin 4 → D)`) and proves Axioms 1–4 (`ProjectiveSpace3D`)
together with the coordinate formulation `PappusHolds` of Pappus' Theorem (`arXiv:2410.16667v1`,
Section 6, lines 516–518).

## Main declarations

- `Papers.«arxiv-2410.16667».ProjPoint`, `ProjLine`, `projLineOfPoints`,
  `instProjectiveSpace3DProjPoint`, `PappusHolds`
-/

public section

namespace Papers.arxiv_2410_16667

open scoped LinearAlgebra.Projectivization

section CoordinateSpace3D

/-- Points of the coordinate projective 3-space `ℙ D (Fin 4 → D)` over a division ring `D`. -/
abbrev ProjPoint (D : Type*) [DivisionRing D] := ℙ D (Fin 4 → D)

/-- Lines of the coordinate projective 3-space `ℙ D (Fin 4 → D)`: projective subspaces whose
underlying `D`-submodule has dimension `2`. -/
@[ext]
structure ProjLine (D : Type*) [DivisionRing D] where
  /-- Underlying 2-dimensional projective subspace. -/
  subspace : Projectivization.Subspace D (Fin 4 → D)
  /-- The underlying `D`-submodule has dimension `2`. -/
  finrank_eq_two : Module.finrank D subspace.submodule = 2

/-- Incidence of a point `p : ProjPoint D` on a line `L : ProjLine D`. -/
instance instMembershipProjPointProjLine (D : Type*) [DivisionRing D] :
    Membership (ProjPoint D) (ProjLine D) where
  mem L p := p ∈ L.subspace

/-- Characterization of point incidence on a projective line. -/
@[simp] lemma mem_projLine_iff {D : Type*} [DivisionRing D] {p : ProjPoint D} {L : ProjLine D} :
    p ∈ L ↔ p ∈ L.subspace := Iff.rfl

/-- Homogeneous-vector criterion for point incidence on a projective line. -/
lemma mk_mem_projLine_iff {D : Type*} [DivisionRing D] {v : Fin 4 → D} (hv : v ≠ 0)
    {L : ProjLine D} :
    Projectivization.mk D v hv ∈ L ↔ v ∈ L.subspace.submodule :=
  (Projectivization.Subspace.mem_submodule_iff L.subspace hv).symm

/-- Line joining two distinct points `p ≠ q` in `ℙ D (Fin 4 → D)`. -/
@[expose] def projLineOfPoints {D : Type*} [DivisionRing D] {p q : ProjPoint D} (hpq : p ≠ q) :
    ProjLine D where
  subspace := Projectivization.joinLine p q
  finrank_eq_two := Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq

/-- Underlying projective subspace of `projLineOfPoints hpq`. -/
@[simp] lemma subspace_projLineOfPoints {D : Type*} [DivisionRing D] {p q : ProjPoint D}
    (hpq : p ≠ q) :
    (projLineOfPoints hpq).subspace = Projectivization.joinLine p q := rfl

/-- Characterization of point incidence on `projLineOfPoints hpq`. -/
lemma mem_projLineOfPoints_iff {D : Type*} [DivisionRing D] {p q x : ProjPoint D}
    (hpq : p ≠ q) :
    x ∈ projLineOfPoints hpq ↔ x ∈ Projectivization.joinLine p q := Iff.rfl

/-- Uniqueness of a projective line passing through two distinct points in `ProjPoint D`. -/
lemma projLine_unique_of_mem {D : Type*} [DivisionRing D] {a b : ProjPoint D}
    (hab : a ≠ b) {L : ProjLine D} (ha : a ∈ L) (hb : b ∈ L) :
    L = projLineOfPoints hab := by
  have ha' : a ∈ L.subspace.submodule.projectivization := by
    rwa [Projectivization.Subspace.submodule.symm_apply_apply]
  have hb' : b ∈ L.subspace.submodule.projectivization := by
    rwa [Projectivization.Subspace.submodule.symm_apply_apply]
  have haJ : a ∈ (projLineOfPoints hab).subspace.submodule.projectivization := by
    rw [Projectivization.Subspace.submodule.symm_apply_apply]
    exact Projectivization.mem_joinLine_left a b
  have hbJ : b ∈ (projLineOfPoints hab).subspace.submodule.projectivization := by
    rw [Projectivization.Subspace.submodule.symm_apply_apply]
    exact Projectivization.mem_joinLine_right a b
  have hsub := Projectivization.line_unique hab L.subspace.submodule
    (projLineOfPoints hab).subspace.submodule L.finrank_eq_two
    (projLineOfPoints hab).finrank_eq_two ha' hb' haJ hbJ
  exact ProjLine.ext (Projectivization.Subspace.submodule.injective hsub)

private lemma basisVec_ne_zero (D : Type*) [DivisionRing D] (i : Fin 4) :
    (Pi.single i (1 : D) : Fin 4 → D) ≠ 0 := by
  intro h
  have hi := congr_fun h i
  simp at hi

private lemma basisPoint_ne {D : Type*} [DivisionRing D] {i j : Fin 4} (hij : i ≠ j) :
    Projectivization.mk D (Pi.single i (1 : D) : Fin 4 → D) (basisVec_ne_zero D i) ≠
      Projectivization.mk D (Pi.single j (1 : D) : Fin 4 → D) (basisVec_ne_zero D j) := by
  intro h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ _ _).mp h
  have hi := congr_fun hc i
  simp [Pi.single_eq_of_ne hij] at hi

private lemma mem_joinLine_basis_coords {D : Type*} [DivisionRing D] {i j : Fin 4}
    {v : Fin 4 → D} (hv : v ≠ 0)
    (hmem : Projectivization.mk D v hv ∈
      Projectivization.joinLine
        (Projectivization.mk D (Pi.single i (1 : D) : Fin 4 → D) (basisVec_ne_zero D i))
        (Projectivization.mk D (Pi.single j (1 : D) : Fin 4 → D) (basisVec_ne_zero D j))) :
    ∀ k : Fin 4, k ≠ i → k ≠ j → v k = 0 := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk] at hmem
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
  intro k hki hkj
  simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- Existence of two skew lines in `ProjPoint D` (the opposite coordinate axes). -/
lemma projLine_exists_skew (D : Type*) [DivisionRing D] :
    ∃ l₁ l₂ : ProjLine D, ∀ p : ProjPoint D, ¬ (p ∈ l₁ ∧ p ∈ l₂) := by
  let p₀ : ProjPoint D :=
    Projectivization.mk D (Pi.single 0 (1 : D) : Fin 4 → D) (basisVec_ne_zero D 0)
  let p₁ : ProjPoint D :=
    Projectivization.mk D (Pi.single 1 (1 : D) : Fin 4 → D) (basisVec_ne_zero D 1)
  let p₂ : ProjPoint D :=
    Projectivization.mk D (Pi.single 2 (1 : D) : Fin 4 → D) (basisVec_ne_zero D 2)
  let p₃ : ProjPoint D :=
    Projectivization.mk D (Pi.single 3 (1 : D) : Fin 4 → D) (basisVec_ne_zero D 3)
  have h01 : p₀ ≠ p₁ := basisPoint_ne (by decide)
  have h23 : p₂ ≠ p₃ := basisPoint_ne (by decide)
  refine ⟨projLineOfPoints h01, projLineOfPoints h23, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
  induction p using Projectivization.ind with | h v hv =>
  have hv2 : v 2 = 0 := mem_joinLine_basis_coords hv hp1 2 (by decide) (by decide)
  have hv3 : v 3 = 0 := mem_joinLine_basis_coords hv hp1 3 (by decide) (by decide)
  have hv0 : v 0 = 0 := mem_joinLine_basis_coords hv hp2 0 (by decide) (by decide)
  have hv1 : v 1 = 0 := mem_joinLine_basis_coords hv hp2 1 (by decide) (by decide)
  apply hv
  ext k
  fin_cases k <;> simp [hv0, hv1, hv2, hv3]

/-- Every projective line in `ProjPoint D` contains at least three distinct points. -/
lemma projLine_three_points {D : Type*} [DivisionRing D] (L : ProjLine D) :
    ∃ a b c : ProjPoint D, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L := by
  have hne_bot : L.subspace.submodule ≠ ⊥ := by
    intro hb
    have h0 := L.finrank_eq_two
    rw [hb, finrank_bot] at h0
    omega
  obtain ⟨u, huL, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_le : (D ∙ u) ≤ L.subspace.submodule :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huL)
  have hspan_ne : (D ∙ u) ≠ L.subspace.submodule := by
    intro heq
    have h1 : Module.finrank D (D ∙ u) = 1 := finrank_span_singleton hu0
    rw [heq, L.finrank_eq_two] at h1
    omega
  obtain ⟨w, hwL, hw_not_span⟩ :=
    (IsConcreteLE.lt_iff_le_and_exists.mp (lt_of_le_of_ne hspan_le hspan_ne)).2
  have hw0 : w ≠ 0 := fun hwz ↦ hw_not_span (hwz ▸ Submodule.zero_mem _)
  have huw0 : u + w ≠ 0 := by
    intro huwz
    have hw_eq : w = (-1 : D) • u := by
      calc w = (u + w) - u := (add_sub_cancel_left u w).symm
      _ = 0 - u := by rw [huwz]
      _ = (-1 : D) • u := by rw [zero_sub, neg_one_smul]
    exact hw_not_span (Submodule.mem_span_singleton.mpr ⟨-1, hw_eq.symm⟩)
  let a := Projectivization.mk D u hu0
  let b := Projectivization.mk D w hw0
  let c := Projectivization.mk D (u + w) huw0
  refine ⟨a, b, c, ?_, ?_, ?_,
    (mk_mem_projLine_iff hu0).mpr huL,
    (mk_mem_projLine_iff hw0).mpr hwL,
    (mk_mem_projLine_iff huw0).mpr (L.subspace.submodule.add_mem huL hwL)⟩
  · intro hab
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff' D w u hw0 hu0).mp hab.symm
    exact hw_not_span (Submodule.mem_span_singleton.mpr ⟨α, hα⟩)
  · intro hac
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff' D (u + w) u huw0 hu0).mp hac.symm
    have hw_eq : (α - 1) • u = w := by
      calc (α - 1) • u = α • u - 1 • u := sub_smul α 1 u
      _ = (u + w) - u := by rw [hα, one_smul]
      _ = w := add_sub_cancel_left u w
    exact hw_not_span (Submodule.mem_span_singleton.mpr ⟨α - 1, hw_eq⟩)
  · intro hbc
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff' D (u + w) w huw0 hw0).mp hbc.symm
    have hu_eq : (α - 1) • w = u := by
      calc (α - 1) • w = α • w - 1 • w := sub_smul α 1 w
      _ = (u + w) - w := by rw [hα, one_smul]
      _ = u := add_sub_cancel_right u w
    have hα1 : α - 1 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hu_eq
      exact hu0 hu_eq.symm
    have hw_eq : (α - 1)⁻¹ • u = w := by
      rw [← hu_eq, inv_smul_smul₀ hα1]
    exact hw_not_span (Submodule.mem_span_singleton.mpr ⟨(α - 1)⁻¹, hw_eq⟩)

/-- Veblen–Young axiom in `(ProjPoint D, ProjLine D)` over any division ring `D`. -/
lemma projLine_veblen_young {D : Type*} [DivisionRing D]
    {a b c d : ProjPoint D} {lab lcd lac lbd : ProjLine D}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (_had : a ≠ d) (_hbc : b ≠ c) (hbd : b ≠ d)
    (ha_ab : a ∈ lab) (hb_ab : b ∈ lab) (hc_cd : c ∈ lcd) (hd_cd : d ∈ lcd)
    (ha_ac : a ∈ lac) (hc_ac : c ∈ lac) (hb_bd : b ∈ lbd) (hd_bd : d ∈ lbd)
    (hm : ∃ x : ProjPoint D, x ∈ lab ∧ x ∈ lcd) :
    ∃ y : ProjPoint D, y ∈ lac ∧ y ∈ lbd := by
  have hlab : lab = projLineOfPoints hab := projLine_unique_of_mem hab ha_ab hb_ab
  have hlcd : lcd = projLineOfPoints hcd := projLine_unique_of_mem hcd hc_cd hd_cd
  have hlac : lac = projLineOfPoints hac := projLine_unique_of_mem hac ha_ac hc_ac
  have hlbd : lbd = projLineOfPoints hbd := projLine_unique_of_mem hbd hb_bd hd_bd
  obtain ⟨x, hx_ab, hx_cd⟩ := hm
  by_cases hxb : x = b
  · subst hxb
    have hcd_eq_bd : lcd = lbd :=
      (projLine_unique_of_mem hbd hx_cd hd_cd).trans (projLine_unique_of_mem hbd hb_bd hd_bd).symm
    exact ⟨c, hc_ac, hcd_eq_bd ▸ hc_cd⟩
  · have hx_ab' : x ∈ Projectivization.joinLine a b := by
      rw [← mem_projLineOfPoints_iff hab, ← hlab]
      exact hx_ab
    have hx_cd' : x ∈ Projectivization.joinLine c d := by
      rw [← mem_projLineOfPoints_iff hcd, ← hlcd]
      exact hx_cd
    obtain ⟨y, hy_ac, hy_bd⟩ := Projectivization.veblen_young hac hx_ab' hx_cd' hxb
    refine ⟨y, ?_, ?_⟩
    · rw [hlac, mem_projLineOfPoints_iff]; exact hy_ac
    · rw [hlbd, mem_projLineOfPoints_iff]; exact hy_bd

/-- The coordinate projective 3-space `(ProjPoint D, ProjLine D)` over any division ring `D`
satisfies Axioms 1–4 (`ProjectiveSpace`). -/
noncomputable instance instProjectiveSpaceProjPoint (D : Type*) [DivisionRing D] :
    ProjectiveSpace (ProjPoint D) (ProjLine D) :=
  ProjectiveSpace.ofAxioms
    (fun {a b} hab ↦ ⟨projLineOfPoints hab,
      ⟨Projectivization.mem_joinLine_left a b, Projectivization.mem_joinLine_right a b⟩,
      fun _ ⟨ha, hb⟩ ↦ projLine_unique_of_mem hab ha hb⟩)
    projLine_veblen_young
    (projLine_exists_skew D)
    projLine_three_points

/-- The synthetic `join` in `(ProjPoint D, ProjLine D)` coincides with `projLineOfPoints`. -/
lemma join_eq_projLineOfPoints {D : Type*} [DivisionRing D] {a b : ProjPoint D} (hab : a ≠ b) :
    join (L := ProjLine D) hab = projLineOfPoints hab :=
  projLine_unique_of_mem hab (mem_join_left hab) (mem_join_right hab)

private lemma planeCarrier_eq_sup_subspace {D : Type*} [DivisionRing D] {l₀ : ProjLine D}
    {p₀ : ProjPoint D} (hp₀ : p₀ ∉ l₀) :
    planeCarrier l₀ p₀ =
      ((l₀.subspace ⊔ Projectivization.Subspace.span {p₀} :
          Projectivization.Subspace D (Fin 4 → D)) : Set (ProjPoint D)) := by
  let M : Projectivization.Subspace D (Fin 4 → D) :=
    l₀.subspace ⊔ Projectivization.Subspace.span {p₀}
  have hM_sub : M.submodule = l₀.subspace.submodule ⊔ p₀.submodule := by
    rw [Projectivization.Subspace.submodule.map_sup l₀.subspace
      (Projectivization.Subspace.span {p₀}), Projectivization.Subspace.submodule_span_singleton]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x (hxl | ⟨y, hyl, hyp, hxy⟩)
    · exact (le_sup_left : l₀.subspace ≤ l₀.subspace ⊔ Projectivization.Subspace.span {p₀}) hxl
    · rw [join_eq_projLineOfPoints hyp, mem_projLineOfPoints_iff,
        Projectivization.joinLine_eq_sup] at hxy
      have hy_le : Projectivization.Subspace.span {y} ≤ l₀.subspace :=
        (Projectivization.Subspace.span_le_subspace_iff).mpr (Set.singleton_subset_iff.mpr hyl)
      exact sup_le_sup_right hy_le _ hxy
  · intro x hxM
    induction x using Projectivization.ind with | h v hv =>
    have hvM : v ∈ l₀.subspace.submodule ⊔ p₀.submodule := by
      rw [← hM_sub]
      exact (Projectivization.Subspace.mem_submodule_iff M hv).mpr hxM
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hvM
    rw [Projectivization.submodule_eq] at hw
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
    by_cases hα : α = 0
    · subst hα
      have hu0 : u ≠ 0 := by simpa using hv
      have hx_eq : Projectivization.mk D (u + (0 : D) • p₀.rep) hv =
          Projectivization.mk D u hu0 := by
        refine (Projectivization.mk_eq_mk_iff' D _ _ hv hu0).mpr ⟨1, ?_⟩
        simp
      rw [hx_eq]
      exact Or.inl ((mk_mem_projLine_iff hu0).mpr hu)
    · by_cases hu0 : u = 0
      · subst hu0
        have hx_eq : Projectivization.mk D (0 + α • p₀.rep) hv = p₀ := by
          conv_rhs => rw [← p₀.mk_rep]
          refine (Projectivization.mk_eq_mk_iff' D _ _ hv p₀.rep_ne_zero).mpr ⟨α, ?_⟩
          simp
        rw [hx_eq]
        exact mem_planeCarrier_self hp₀
      · let y := Projectivization.mk D u hu0
        have hyl : y ∈ l₀ := (mk_mem_projLine_iff hu0).mpr hu
        have hyp : y ≠ p₀ := fun h ↦ hp₀ (h ▸ hyl)
        refine Or.inr ⟨y, hyl, hyp, ?_⟩
        rw [join_eq_projLineOfPoints hyp, mem_projLineOfPoints_iff,
          ← Projectivization.Subspace.mem_submodule_iff _ hv,
          Projectivization.submodule_joinLine, Projectivization.submodule_mk,
          Projectivization.submodule_eq]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self u)
          (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩)

/-- The coordinate projective 3-space `(ProjPoint D, ProjLine D)` over any division ring `D`
is 3-dimensional (`ProjectiveSpace3D`). -/
noncomputable instance instProjectiveSpace3DProjPoint (D : Type*) [DivisionRing D] :
    ProjectiveSpace3D (ProjPoint D) (ProjLine D) where
  plane_meets_line π L := by
    obtain ⟨l₀, p₀, hp₀, hπ⟩ := π.isPlane
    let M : Projectivization.Subspace D (Fin 4 → D) :=
      l₀.subspace ⊔ Projectivization.Subspace.span {p₀}
    have hM_sub : M.submodule = l₀.subspace.submodule ⊔ p₀.submodule := by
      rw [Projectivization.Subspace.submodule.map_sup l₀.subspace
        (Projectivization.Subspace.span {p₀}), Projectivization.Subspace.submodule_span_singleton]
    have hdisj : l₀.subspace.submodule ⊓ p₀.submodule = ⊥ := by
      by_contra hne
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hvp : Projectivization.mk D v hv0 = p₀ := by
        apply Projectivization.submodule_injective
        rw [Projectivization.submodule_mk]
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.2))
          ((finrank_span_singleton hv0).trans p₀.finrank_submodule.symm)
      exact hp₀ (hvp ▸ (mk_mem_projLine_iff hv0).mpr hv.1)
    have hM_rank : Module.finrank D M.submodule = 3 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l₀.subspace.submodule p₀.submodule
      rw [← hM_sub, hdisj, finrank_bot, l₀.finrank_eq_two, p₀.finrank_submodule] at hgrass
      omega
    have hV_rank : Module.finrank D (Fin 4 → D) = 4 := by
      simp
    have hlt : Module.finrank D (Fin 4 → D) <
        Module.finrank D M.submodule + Module.finrank D L.subspace.submodule := by
      rw [hV_rank, hM_rank, L.finrank_eq_two]
      omega
    obtain ⟨x, hxM, hxL⟩ := Projectivization.Subspace.nonempty_inter_of_finrank_lt_add hlt
    have hxπ : x ∈ π := by
      rw [mem_plane_iff, hπ, planeCarrier_eq_sup_subspace hp₀]
      exact hxM
    exact ⟨x, hxπ, hxL⟩

end CoordinateSpace3D

section PappusStatement

/-- *Pappus' Hexagon Theorem* in a projective space `(P, L)`: given coplanar distinct lines
`a₀ ≠ b₀`, pairwise distinct points `B₁, B₂, B₃ ∈ a₀ \ b₀`, and pairwise distinct points
`A₁, A₂, A₃ ∈ b₀ \ a₀`, the three Pappus intersection points `(A₂ ∨ B₃) ∧ (A₃ ∨ B₂)`,
`(A₃ ∨ B₁) ∧ (A₁ ∨ B₃)`, and `(A₁ ∨ B₂) ∧ (A₂ ∨ B₁)` are collinear. -/
@[expose] def PappusHolds (P L : Type*) [Membership P L] [ProjectiveSpace P L] : Prop :=
  ∀ (π : Plane P L) (a₀ b₀ : L),
    LineInPlane a₀ π → LineInPlane b₀ π → a₀ ≠ b₀ →
    ∀ (B₁ B₂ B₃ A₁ A₂ A₃ : P),
      B₁ ∈ a₀ → B₂ ∈ a₀ → B₃ ∈ a₀ →
      B₁ ∉ b₀ → B₂ ∉ b₀ → B₃ ∉ b₀ →
      B₁ ≠ B₂ → B₁ ≠ B₃ → B₂ ≠ B₃ →
      A₁ ∈ b₀ → A₂ ∈ b₀ → A₃ ∈ b₀ →
      A₁ ∉ a₀ → A₂ ∉ a₀ → A₃ ∉ a₀ →
      A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
      ∀ {l₂₃ l₃₂ l₃₁ l₁₃ l₁₂ l₂₁ : L},
        A₂ ∈ l₂₃ → B₃ ∈ l₂₃ → A₃ ∈ l₃₂ → B₂ ∈ l₃₂ →
        A₃ ∈ l₃₁ → B₁ ∈ l₃₁ → A₁ ∈ l₁₃ → B₃ ∈ l₁₃ →
        A₁ ∈ l₁₂ → B₂ ∈ l₁₂ → A₂ ∈ l₂₁ → B₁ ∈ l₂₁ →
        ∀ (P₁ P₂ P₃ : P),
          P₁ ∈ l₂₃ → P₁ ∈ l₃₂ →
          P₂ ∈ l₃₁ → P₂ ∈ l₁₃ →
          P₃ ∈ l₁₂ → P₃ ∈ l₂₁ →
          Collinear (L := L) P₁ P₂ P₃

/-- Definitional unfolding of `PappusHolds`. -/
lemma pappusHolds_def (P L : Type*) [Membership P L] [ProjectiveSpace P L] :
    PappusHolds P L =
      ∀ (π : Plane P L) (a₀ b₀ : L),
        LineInPlane a₀ π → LineInPlane b₀ π → a₀ ≠ b₀ →
        ∀ (B₁ B₂ B₃ A₁ A₂ A₃ : P),
          B₁ ∈ a₀ → B₂ ∈ a₀ → B₃ ∈ a₀ →
          B₁ ∉ b₀ → B₂ ∉ b₀ → B₃ ∉ b₀ →
          B₁ ≠ B₂ → B₁ ≠ B₃ → B₂ ≠ B₃ →
          A₁ ∈ b₀ → A₂ ∈ b₀ → A₃ ∈ b₀ →
          A₁ ∉ a₀ → A₂ ∉ a₀ → A₃ ∉ a₀ →
          A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
          ∀ {l₂₃ l₃₂ l₃₁ l₁₃ l₁₂ l₂₁ : L},
            A₂ ∈ l₂₃ → B₃ ∈ l₂₃ → A₃ ∈ l₃₂ → B₂ ∈ l₃₂ →
            A₃ ∈ l₃₁ → B₁ ∈ l₃₁ → A₁ ∈ l₁₃ → B₃ ∈ l₁₃ →
            A₁ ∈ l₁₂ → B₂ ∈ l₁₂ → A₂ ∈ l₂₁ → B₁ ∈ l₂₁ →
            ∀ (P₁ P₂ P₃ : P),
              P₁ ∈ l₂₃ → P₁ ∈ l₃₂ →
              P₂ ∈ l₃₁ → P₂ ∈ l₁₃ →
              P₃ ∈ l₁₂ → P₃ ∈ l₂₁ →
              Collinear (L := L) P₁ P₂ P₃ := rfl

/-- Explicit characterization of `PappusHolds`. -/
@[simp] lemma pappusHolds_iff {P L : Type*} [Membership P L] [ProjectiveSpace P L] :
    PappusHolds P L ↔
      ∀ (π : Plane P L) (a₀ b₀ : L),
        LineInPlane a₀ π → LineInPlane b₀ π → a₀ ≠ b₀ →
        ∀ (B₁ B₂ B₃ A₁ A₂ A₃ : P),
          B₁ ∈ a₀ → B₂ ∈ a₀ → B₃ ∈ a₀ →
          B₁ ∉ b₀ → B₂ ∉ b₀ → B₃ ∉ b₀ →
          B₁ ≠ B₂ → B₁ ≠ B₃ → B₂ ≠ B₃ →
          A₁ ∈ b₀ → A₂ ∈ b₀ → A₃ ∈ b₀ →
          A₁ ∉ a₀ → A₂ ∉ a₀ → A₃ ∉ a₀ →
          A₁ ≠ A₂ → A₁ ≠ A₃ → A₂ ≠ A₃ →
          ∀ {l₂₃ l₃₂ l₃₁ l₁₃ l₁₂ l₂₁ : L},
            A₂ ∈ l₂₃ → B₃ ∈ l₂₃ → A₃ ∈ l₃₂ → B₂ ∈ l₃₂ →
            A₃ ∈ l₃₁ → B₁ ∈ l₃₁ → A₁ ∈ l₁₃ → B₃ ∈ l₁₃ →
            A₁ ∈ l₁₂ → B₂ ∈ l₁₂ → A₂ ∈ l₂₁ → B₁ ∈ l₂₁ →
            ∀ (P₁ P₂ P₃ : P),
              P₁ ∈ l₂₃ → P₁ ∈ l₃₂ →
              P₂ ∈ l₃₁ → P₂ ∈ l₁₃ →
              P₃ ∈ l₁₂ → P₃ ∈ l₂₁ →
              Collinear (L := L) P₁ P₂ P₃ := Iff.rfl

end PappusStatement

end Papers.arxiv_2410_16667
