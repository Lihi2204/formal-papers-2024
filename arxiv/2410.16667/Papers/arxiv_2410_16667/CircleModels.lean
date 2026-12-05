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

public import Papers.arxiv_2410_16667.FieldAndQuaternionModels
public import Papers.arxiv_2410_16667.HarmonicPencils
public import Papers.arxiv_2410_16667.PappusEquipal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Non-Fano Coordinate Models and the Euclidean Unit Circle as a Harmonic Curve

This module formalizes the remaining model constructions from Sections 3 and 6 of Abreu and Bracho
(`arXiv:2410.16667v1`, `HarmonicCurves.tex`, lines 218, 505–518):

- **Non-Fano Axiom in Coordinate Models** (`instNonFanoProjPoint`): over any field `K` of
  characteristic not equal to `2` (`[NeZero (2 : K)]`), the harmonic fourth of three distinct
  collinear points `[u]`, `[u + w]`, `[w]` is `[u - w] ≠ [u + w]`, establishing `NonFano` in
  `(ProjPoint K, ProjLine K)` and providing joint model witnesses on `(ProjPoint ℚ, ProjLine ℚ)`
  and `(ProjPoint ℝ, ProjLine ℝ)` satisfying `ProjectiveSpace3D`, `NonFano`, `EquipalAxiom`, and
  `PappusAxiom`.
- **Euclidean Unit Circle as a Harmonic Curve** (`unitCircle_is_harmonic_pencil_locus`): in the
  real coordinate plane `coordPlane ℝ` (`x₃ = 0`), the four inscribed square vertices
  `A = [1, 0, 1]`, `C = [0, 1, 1]`, `B = [-1, 0, 1]`, `D = [0, -1, 1]` form a quadrangle whose
  harmonic curve is the unit circle `x² + y² = z²` (corresponding affinely to
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`).

## Main declarations

- `Papers.«arxiv-2410.16667».isHarmonicSet_mk_add_sub`, `instNonFanoProjPoint`,
  `instPappusAxiomProjPoint`, `instEquipalAxiomProjPoint`, `nonFano_of_equipal_and_field`,
  `joint_axioms_projPoint_rat`, `joint_axioms_projPoint_real`
- `Papers.«arxiv-2410.16667».unitCircleVA`, `unitCircleVC`, `unitCircleVB`, `unitCircleVD`,
  `unitCircleQuadrangle`, `unitCircleSet`, `affinePlaneEmbed`,
  `affinePlaneEmbed_mem_unitCircleSet_iff`, `unitCircle_is_harmonic_pencil_locus`
-/

public section

namespace Papers.arxiv_2410_16667

open scoped LinearAlgebra.Projectivization

section NonFanoCoordinateModels

private lemma exists_vec_not_mem_span_two {K : Type*} [Field K] (u w : Fin 4 → K) :
    ∃ e : Fin 4 → K, e ∉ Submodule.span K ({u, w} : Set (Fin 4 → K)) := by
  classical
  by_contra hall
  push Not at hall
  have htop : Submodule.span K ({u, w} : Set (Fin 4 → K)) = ⊤ :=
    Submodule.eq_top_iff'.mpr hall
  have hle : Module.finrank K (Submodule.span K ({u, w} : Set (Fin 4 → K))) ≤
      ({u, w} : Set (Fin 4 → K)).toFinset.card :=
    finrank_span_le_card ({u, w} : Set (Fin 4 → K))
  have hcard : ({u, w} : Set (Fin 4 → K)).toFinset.card ≤ 2 := by
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le u {w}).trans (by simp)
  rw [htop, finrank_top, Module.finrank_fin_fun] at hle
  omega

private lemma linearIndependent_three_of_not_mem_span_two {K : Type*} [Field K]
    {u w e : Fin 4 → K}
    (huw : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0)
    (he : e ∉ Submodule.span K ({u, w} : Set (Fin 4 → K))) :
    ∀ a b c : K, a • u + b • w + c • e = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c hlin
  have hc : c = 0 := by
    by_contra hc0
    have he_mem : e ∈ Submodule.span K ({u, w} : Set (Fin 4 → K)) := by
      have he_eq : e = (-c⁻¹ * a) • u + (-c⁻¹ * b) • w := by
        have h1 : c • e = (-a) • u + (-b) • w := by
          calc c • e = (a • u + b • w + c • e) - a • u - b • w := by module
          _ = (-a) • u + (-b) • w := by rw [hlin]; module
        calc e = c⁻¹ • (c • e) := (inv_smul_smul₀ hc0 e).symm
        _ = (-c⁻¹ * a) • u + (-c⁻¹ * b) • w := by rw [h1]; module
      rw [he_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    exact he he_mem
  rw [hc, zero_smul, add_zero] at hlin
  obtain ⟨ha, hb⟩ := huw a b hlin
  exact ⟨ha, hb, hc⟩

private lemma mk_ne_mk_of_linIndep2 {K : Type*} [Field K] {u w : Fin 4 → K}
    (hlin : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0)
    {a₁ b₁ a₂ b₂ : K}
    (h₁ : a₁ • u + b₁ • w ≠ 0) (h₂ : a₂ • u + b₂ • w ≠ 0)
    (hdet : a₁ * b₂ ≠ a₂ * b₁) :
    Projectivization.mk K (a₁ • u + b₁ • w) h₁ ≠ Projectivization.mk K (a₂ • u + b₂ • w) h₂ := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ h₁ h₂).mp heq
  have hcomb : (a₁ - c * a₂) • u + (b₁ - c * b₂) • w = 0 := by
    calc (a₁ - c * a₂) • u + (b₁ - c * b₂) • w
        = (a₁ • u + b₁ • w) - c • (a₂ • u + b₂ • w) := by module
    _ = 0 := sub_eq_zero.mpr hc.symm
  obtain ⟨ha, hb⟩ := hlin _ _ hcomb
  have ha' : a₁ = c * a₂ := sub_eq_zero.mp ha
  have hb' : b₁ = c * b₂ := sub_eq_zero.mp hb
  apply hdet
  calc a₁ * b₂ = (c * a₂) * b₂ := by rw [ha']
  _ = a₂ * (c * b₂) := by ring
  _ = a₂ * b₁ := by rw [hb']

private lemma not_collinear_of_linIndep3 {K : Type*} [Field K] {u w e : Fin 4 → K}
    (hlin3 : ∀ a b c : K, a • u + b • w + c • e = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : K)
    (hv₁ : a₁ • u + b₁ • w + c₁ • e ≠ 0)
    (hv₂ : a₂ • u + b₂ • w + c₂ • e ≠ 0)
    (hv₃ : a₃ • u + b₃ • w + c₃ • e ≠ 0)
    (hdet :
      a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂) ≠ 0) :
    ¬ Collinear (L := ProjLine K)
      (Projectivization.mk K (a₁ • u + b₁ • w + c₁ • e) hv₁)
      (Projectivization.mk K (a₂ • u + b₂ • w + c₂ • e) hv₂)
      (Projectivization.mk K (a₃ • u + b₃ • w + c₃ • e) hv₃) := by
  rintro ⟨L, hL₁, hL₂, hL₃⟩
  let P₁ := Projectivization.mk K (a₁ • u + b₁ • w + c₁ • e) hv₁
  let P₂ := Projectivization.mk K (a₂ • u + b₂ • w + c₂ • e) hv₂
  by_cases hP₁₂ : P₁ = P₂
  · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hv₁ hv₂).mp hP₁₂
    have hcomb : (a₁ - t * a₂) • u + (b₁ - t * b₂) • w + (c₁ - t * c₂) • e = 0 := by
      calc (a₁ - t * a₂) • u + (b₁ - t * b₂) • w + (c₁ - t * c₂) • e
          = (a₁ • u + b₁ • w + c₁ • e) - t • (a₂ • u + b₂ • w + c₂ • e) := by module
      _ = 0 := sub_eq_zero.mpr ht.symm
    obtain ⟨ha, hb, hc⟩ := hlin3 _ _ _ hcomb
    have ha' : a₁ = t * a₂ := sub_eq_zero.mp ha
    have hb' : b₁ = t * b₂ := sub_eq_zero.mp hb
    have hc' : c₁ = t * c₂ := sub_eq_zero.mp hc
    apply hdet
    rw [ha', hb', hc']
    ring
  · have hL_eq : L = projLineOfPoints hP₁₂ := projLine_unique_of_mem hP₁₂ hL₁ hL₂
    rw [hL_eq, mem_projLineOfPoints_iff, ← Projectivization.Subspace.mem_submodule_iff _ hv₃,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk] at hL₃
    obtain ⟨v_left, hvl, v_right, hvr, hsum⟩ := Submodule.mem_sup.mp hL₃
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hvl
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvr
    have hcomb :
        (s * a₁ + t * a₂ - a₃) • u + (s * b₁ + t * b₂ - b₃) • w +
          (s * c₁ + t * c₂ - c₃) • e = 0 := by
      calc (s * a₁ + t * a₂ - a₃) • u + (s * b₁ + t * b₂ - b₃) • w +
            (s * c₁ + t * c₂ - c₃) • e
          = (s • (a₁ • u + b₁ • w + c₁ • e) + t • (a₂ • u + b₂ • w + c₂ • e)) -
              (a₃ • u + b₃ • w + c₃ • e) := by module
      _ = 0 := sub_eq_zero.mpr hsum
    obtain ⟨ha, hb, hc⟩ := hlin3 _ _ _ hcomb
    have ha' : a₃ = s * a₁ + t * a₂ := (sub_eq_zero.mp ha).symm
    have hb' : b₃ = s * b₁ + t * b₂ := (sub_eq_zero.mp hb).symm
    have hc' : c₃ = s * c₁ + t * c₂ := (sub_eq_zero.mp hc).symm
    apply hdet
    rw [ha', hb', hc']
    ring

/-- Over any field `K`, if `u, w ∈ Fin 4 → K` are linearly independent, then the four collinear
points `[u]`, `[u + w]`, `[w]`, `[u - w]` form a harmonic set in `(ProjPoint K, ProjLine K)`. -/
theorem isHarmonicSet_mk_add_sub {K : Type*} [Field K] {u w : Fin 4 → K}
    (hlin : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (huw₁ : u + w ≠ 0) (huw₂ : u - w ≠ 0) :
    IsHarmonicSet (L := ProjLine K)
      (Projectivization.mk K u hu)
      (Projectivization.mk K (u + w) huw₁)
      (Projectivization.mk K w hw)
      (Projectivization.mk K (u - w) huw₂) := by
  let A := Projectivization.mk K u hu
  let C := Projectivization.mk K (u + w) huw₁
  let B := Projectivization.mk K w hw
  let D := Projectivization.mk K (u - w) huw₂
  have hAB : A ≠ B := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K u w hu hw).mp h
    have hcomb : (1 : K) • u + (-c) • w = 0 := by
      calc (1 : K) • u + (-c) • w = u - c • w := by module
      _ = 0 := sub_eq_zero.mpr hc.symm
    exact one_ne_zero (hlin 1 (-c) hcomb).1
  have hCA : C ≠ A := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (u + w) u huw₁ hu).mp h
    have hcomb : (1 - c) • u + (1 : K) • w = 0 := by
      calc (1 - c) • u + (1 : K) • w = (u + w) - c • u := by module
      _ = 0 := sub_eq_zero.mpr hc.symm
    exact one_ne_zero (hlin (1 - c) 1 hcomb).2
  have hCB : C ≠ B := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (u + w) w huw₁ hw).mp h
    have hcomb : (1 : K) • u + (1 - c) • w = 0 := by
      calc (1 : K) • u + (1 - c) • w = (u + w) - c • w := by module
      _ = 0 := sub_eq_zero.mpr hc.symm
    exact one_ne_zero (hlin 1 (1 - c) hcomb).1
  have hDA : D ≠ A := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (u - w) u huw₂ hu).mp h
    have hcomb : (1 - c) • u + (-1 : K) • w = 0 := by
      calc (1 - c) • u + (-1 : K) • w = (u - w) - c • u := by module
      _ = 0 := sub_eq_zero.mpr hc.symm
    exact neg_ne_zero.mpr one_ne_zero (hlin (1 - c) (-1) hcomb).2
  have hDB : D ≠ B := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (u - w) w huw₂ hw).mp h
    have hcomb : (1 : K) • u + (-1 - c) • w = 0 := by
      calc (1 : K) • u + (-1 - c) • w = (u - w) - c • w := by module
      _ = 0 := sub_eq_zero.mpr hc.symm
    exact one_ne_zero (hlin 1 (-1 - c) hcomb).1
  have hC_mem : C ∈ join (L := ProjLine K) hAB := by
    rw [join_eq_projLineOfPoints hAB, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ huw₁,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, one_smul K u⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, one_smul K w⟩)
  have hD_mem : D ∈ join (L := ProjLine K) hAB := by
    rw [join_eq_projLineOfPoints hAB, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ huw₂,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : u - w = (1 : K) • u + (-1 : K) • w := by module
    exact hvec ▸ Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩)
  obtain ⟨e, he_not_span⟩ := exists_vec_not_mem_span_two u w
  have hlin3 := linearIndependent_three_of_not_mem_span_two hlin he_not_span
  have hqA_v : (0 : K) • u + (0 : K) • w + (1 : K) • e ≠ 0 := by
    intro h
    exact one_ne_zero (hlin3 0 0 1 h).2.2
  have hqC_v : (1 : K) • u + (0 : K) • w + (1 : K) • e ≠ 0 := by
    intro h
    exact one_ne_zero (hlin3 1 0 1 h).1
  have hqB_v : (1 : K) • u + (1 : K) • w + (1 : K) • e ≠ 0 := by
    intro h
    exact one_ne_zero (hlin3 1 1 1 h).1
  have hqD_v : (0 : K) • u + (1 : K) • w + (1 : K) • e ≠ 0 := by
    intro h
    exact one_ne_zero (hlin3 0 1 1 h).2.1
  let qA := Projectivization.mk K ((0 : K) • u + (0 : K) • w + (1 : K) • e) hqA_v
  let qC := Projectivization.mk K ((1 : K) • u + (0 : K) • w + (1 : K) • e) hqC_v
  let qB := Projectivization.mk K ((1 : K) • u + (1 : K) • w + (1 : K) • e) hqB_v
  let qD := Projectivization.mk K ((0 : K) • u + (1 : K) • w + (1 : K) • e) hqD_v
  have hqA_not_AB : qA ∉ join (L := ProjLine K) hAB := by
    intro hmem
    rw [join_eq_projLineOfPoints hAB, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hqA_v,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk] at hmem
    obtain ⟨v₁, hv₁, v₂, hv₂, heq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hcomb : (-α) • u + (-β) • w + (1 : K) • e = 0 := by
      calc (-α) • u + (-β) • w + (1 : K) • e
          = ((0 : K) • u + (0 : K) • w + (1 : K) • e) - (α • u + β • w) := by module
      _ = 0 := sub_eq_zero.mpr heq.symm
    exact one_ne_zero (hlin3 (-α) (-β) 1 hcomb).2.2
  let π := planeOfLinePoint (join (L := ProjLine K) hAB) hqA_not_AB
  have hlπ : LineInPlane (join (L := ProjLine K) hAB) π :=
    lineInPlane_planeOfLinePoint (join (L := ProjLine K) hAB) hqA_not_AB
  have hqAπ : qA ∈ π := point_mem_planeOfLinePoint (join (L := ProjLine K) hAB) hqA_not_AB
  have hqA_ne_A : qA ≠ A := fun h ↦ hqA_not_AB (by rw [h]; exact mem_join_left hAB)
  have hqA_ne_B : qA ≠ B := fun h ↦ hqA_not_AB (by rw [h]; exact mem_join_right hAB)
  have hqA_ne_C : qA ≠ C := fun h ↦ hqA_not_AB (by rw [h]; exact hC_mem)
  have hqCπ : qC ∈ π := by
    refine Plane.join_mem hqAπ (hlπ A (mem_join_left hAB)) hqA_ne_A qC ?_
    rw [join_eq_projLineOfPoints hqA_ne_A, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hqC_v,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (1 : K) • u + (0 : K) • w + (1 : K) • e =
        (1 : K) • ((0 : K) • u + (0 : K) • w + (1 : K) • e) + (1 : K) • u := by module
    exact hvec ▸ Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  have hqDπ : qD ∈ π := by
    refine Plane.join_mem hqAπ (hlπ B (mem_join_right hAB)) hqA_ne_B qD ?_
    rw [join_eq_projLineOfPoints hqA_ne_B, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hqD_v,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (0 : K) • u + (1 : K) • w + (1 : K) • e =
        (1 : K) • ((0 : K) • u + (0 : K) • w + (1 : K) • e) + (1 : K) • w := by module
    exact hvec ▸ Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  have hqBπ : qB ∈ π := by
    refine Plane.join_mem hqAπ (hlπ C hC_mem) hqA_ne_C qB ?_
    rw [join_eq_projLineOfPoints hqA_ne_C, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hqB_v,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (1 : K) • u + (1 : K) • w + (1 : K) • e =
        (1 : K) • ((0 : K) • u + (0 : K) • w + (1 : K) • e) + (1 : K) • (u + w) := by module
    exact hvec ▸ Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  have hgp : GeneralPosition (L := ProjLine K) qA qC qB qD := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact not_collinear_of_linIndep3 hlin3 0 0 1 1 0 1 1 1 1 hqA_v hqC_v hqB_v (by norm_num)
    · exact not_collinear_of_linIndep3 hlin3 0 0 1 1 0 1 0 1 1 hqA_v hqC_v hqD_v (by norm_num)
    · exact not_collinear_of_linIndep3 hlin3 0 0 1 1 1 1 0 1 1 hqA_v hqB_v hqD_v (by norm_num)
    · exact not_collinear_of_linIndep3 hlin3 1 0 1 1 1 1 0 1 1 hqC_v hqB_v hqD_v (by norm_num)
  let Q : Quadrangle π := ⟨qA, qC, qB, qD, hqAπ, hqCπ, hqBπ, hqDπ, hgp⟩
  have hA_AC : A ∈ Q.sideAC := by
    change A ∈ join (L := ProjLine K) Q.vA_ne_vC
    rw [join_eq_projLineOfPoints Q.vA_ne_vC, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hu,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : u = (-1 : K) • ((0 : K) • u + (0 : K) • w + (1 : K) • e) +
        (1 : K) • ((1 : K) • u + (0 : K) • w + (1 : K) • e) := by module
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨-1, by module⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, by module⟩)
  have hA_BD : A ∈ Q.sideBD := by
    change A ∈ join (L := ProjLine K) Q.vB_ne_vD
    rw [join_eq_projLineOfPoints Q.vB_ne_vD, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hu,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : u = (1 : K) • ((1 : K) • u + (1 : K) • w + (1 : K) • e) +
        (-1 : K) • ((0 : K) • u + (1 : K) • w + (1 : K) • e) := by module
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, by module⟩)
      (Submodule.mem_span_singleton.mpr ⟨-1, by module⟩)
  have hB_CB : B ∈ Q.sideCB := by
    change B ∈ join (L := ProjLine K) Q.vC_ne_vB
    rw [join_eq_projLineOfPoints Q.vC_ne_vB, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hw,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : w = (-1 : K) • ((1 : K) • u + (0 : K) • w + (1 : K) • e) +
        (1 : K) • ((1 : K) • u + (1 : K) • w + (1 : K) • e) := by module
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨-1, by module⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, by module⟩)
  have hB_DA : B ∈ Q.sideDA := by
    change B ∈ join (L := ProjLine K) Q.vD_ne_vA
    rw [join_eq_projLineOfPoints Q.vD_ne_vA, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hw,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : w = (1 : K) • ((0 : K) • u + (1 : K) • w + (1 : K) • e) +
        (-1 : K) • ((0 : K) • u + (0 : K) • w + (1 : K) • e) := by module
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, by module⟩)
      (Submodule.mem_span_singleton.mpr ⟨-1, by module⟩)
  have hC_diagAB : C ∈ Q.diagAB := by
    rw [Quadrangle.diagAB_def, join_eq_projLineOfPoints Q.vA_ne_vB, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ huw₁,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : u + w = (-1 : K) • ((0 : K) • u + (0 : K) • w + (1 : K) • e) +
        (1 : K) • ((1 : K) • u + (1 : K) • w + (1 : K) • e) := by module
    exact hvec ▸ Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  have hD_diagCD : D ∈ Q.diagCD := by
    rw [Quadrangle.diagCD_def, join_eq_projLineOfPoints Q.vC_ne_vD, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ huw₂,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : u - w = (1 : K) • ((1 : K) • u + (0 : K) • w + (1 : K) • e) +
        (-1 : K) • ((0 : K) • u + (1 : K) • w + (1 : K) • e) := by module
    exact hvec ▸ Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩)
  exact ⟨hAB, join (L := ProjLine K) hAB, mem_join_left hAB, hC_mem, mem_join_right hAB, hD_mem,
    Or.inr (Or.inr ⟨hCA, hCB, hDA, hDB, π, Q, hlπ,
      meetPoint_eq_of_mem Q.sideAC_ne_sideBD _ hA_AC hA_BD,
      meetPoint_eq_of_mem Q.sideCB_ne_sideDA _ hB_CB hB_DA,
      hC_diagAB, hD_diagCD⟩)⟩

/-- **Axiom 5 (`NonFano`) in Coordinate Models over Fields of Characteristic `≠ 2`**: in
`(ProjPoint K, ProjLine K)` over any field `K` with `[NeZero (2 : K)]`, the harmonic fourth of
three distinct collinear points is distinct from the middle point. -/
instance instNonFanoProjPoint (K : Type*) [Field K] [NeZero (2 : K)] :
    NonFano (ProjPoint K) (ProjLine K) where
  harmonicFourth_ne {A C B} hAB hC hCA hCB := by
    have hrep_mem : C.rep ∈ (K ∙ A.rep) ⊔ (K ∙ B.rep) := by
      have hC' : C ∈ projLineOfPoints hAB := (join_eq_projLineOfPoints hAB) ▸ hC
      rw [mem_projLineOfPoints_iff, ← C.mk_rep,
        ← Projectivization.Subspace.mem_submodule_iff _ C.rep_ne_zero,
        Projectivization.submodule_joinLine, Projectivization.submodule_eq,
        Projectivization.submodule_eq] at hC'
      exact hC'
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := Submodule.mem_sup.mp hrep_mem
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hα : α ≠ 0 := by
      intro hα0
      rw [hα0, zero_smul, zero_add] at hsum
      apply hCB
      rw [← C.mk_rep, ← B.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' K C.rep B.rep C.rep_ne_zero B.rep_ne_zero).mpr
        ⟨β, hsum⟩
    have hβ : β ≠ 0 := by
      intro hβ0
      rw [hβ0, zero_smul, add_zero] at hsum
      apply hCA
      rw [← C.mk_rep, ← A.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' K C.rep A.rep C.rep_ne_zero A.rep_ne_zero).mpr
        ⟨α, hsum⟩
    let u := α • A.rep
    let w := β • B.rep
    have hu : u ≠ 0 := smul_ne_zero hα A.rep_ne_zero
    have hw : w ≠ 0 := smul_ne_zero hβ B.rep_ne_zero
    have hlin : ∀ a b : K, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
      intro a b hcomb
      have ha : a = 0 := by
        by_contra ha0
        apply hAB
        rw [← A.mk_rep, ← B.mk_rep]
        refine (Projectivization.mk_eq_mk_iff' K A.rep B.rep A.rep_ne_zero B.rep_ne_zero).mpr
          ⟨-(a * α)⁻¹ * (b * β), ?_⟩
        have h1 : (a * α) • A.rep = (-(b * β)) • B.rep := by
          calc (a * α) • A.rep = (a • u + b • w) - (b * β) • B.rep := by dsimp [u, w]; module
          _ = (-(b * β)) • B.rep := by rw [hcomb]; module
        have haα : a * α ≠ 0 := mul_ne_zero ha0 hα
        calc (-(a * α)⁻¹ * (b * β)) • B.rep = (a * α)⁻¹ • ((-(b * β)) • B.rep) := by module
        _ = (a * α)⁻¹ • ((a * α) • A.rep) := by rw [h1]
        _ = A.rep := inv_smul_smul₀ haα A.rep
      have hb : b = 0 := by
        rw [ha, zero_smul, zero_add] at hcomb
        exact (smul_eq_zero.mp hcomb).resolve_right hw
      exact ⟨ha, hb⟩
    have hsum' : u + w = C.rep := hsum
    have huw₁ : u + w ≠ 0 := by
      rw [hsum']
      exact C.rep_ne_zero
    have huw₂ : u - w ≠ 0 := by
      intro h0
      have hcomb : (1 : K) • u + (-1 : K) • w = 0 := by
        calc (1 : K) • u + (-1 : K) • w = u - w := by module
        _ = 0 := h0
      exact one_ne_zero (hlin 1 (-1) hcomb).1
    have hA_mk : Projectivization.mk K u hu = A := by
      conv_rhs => rw [← A.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' K u A.rep hu A.rep_ne_zero).mpr ⟨α, rfl⟩
    have hB_mk : Projectivization.mk K w hw = B := by
      conv_rhs => rw [← B.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' K w B.rep hw B.rep_ne_zero).mpr ⟨β, rfl⟩
    have hC_mk : Projectivization.mk K (u + w) huw₁ = C := by
      conv_rhs => rw [← C.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' K (u + w) C.rep huw₁ C.rep_ne_zero).mpr
        ⟨1, by rw [one_smul]; exact hsum'.symm⟩
    have hharm := isHarmonicSet_mk_add_sub hlin hu hw huw₁ huw₂
    rw [hA_mk, hB_mk, hC_mk] at hharm
    rw [harmonicFourth_eq_of_isHarmonicSet hAB hC hharm, ← hC_mk]
    intro heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (u - w) (u + w) huw₂ huw₁).mp heq
    have hcomb : (1 - c) • u + (-1 - c) • w = 0 := by
      calc (1 - c) • u + (-1 - c) • w = (u - w) - c • (u + w) := by module
      _ = 0 := sub_eq_zero.mpr hc.symm
    obtain ⟨h1c, h2c⟩ := hlin (1 - c) (-1 - c) hcomb
    have htwo : (2 : K) = 0 := by
      calc (2 : K) = (1 - c) - (-1 - c) := by ring
      _ = 0 - 0 := by rw [h1c, h2c]
      _ = 0 := sub_self 0
    exact NeZero.ne (2 : K) htwo

/-- Pappus' Axiom (`PappusAxiom`) holds in `(ProjPoint K, ProjLine K)` over every field `K`. -/
instance instPappusAxiomProjPoint (K : Type*) [Field K] :
    PappusAxiom (ProjPoint K) (ProjLine K) where
  pappus {π a₀ b₀} ha₀ hb₀ hab₀ {B₁ B₂ B₃ A₁ A₂ A₃}
      hB₁ hB₁O hB₂ hB₂O hB₃ hB₃O hB₁₂ hB₁₃ hB₂₃
      hA₁ hA₁O hA₂ hA₂O hA₃ hA₃O hA₁₂ hA₁₃ hA₂₃ := by
    have hB₁nb : B₁ ∉ b₀ := fun h ↦ hB₁O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨hB₁, h⟩)
    have hB₂nb : B₂ ∉ b₀ := fun h ↦ hB₂O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨hB₂, h⟩)
    have hB₃nb : B₃ ∉ b₀ := fun h ↦ hB₃O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨hB₃, h⟩)
    have hA₁na : A₁ ∉ a₀ := fun h ↦ hA₁O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨h, hA₁⟩)
    have hA₂na : A₂ ∉ a₀ := fun h ↦ hA₂O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨h, hA₂⟩)
    have hA₃na : A₃ ∉ a₀ := fun h ↦ hA₃O ((eq_meetPoint_iff hab₀ (Plane.lines_meet ha₀ hb₀)).mpr
      ⟨h, hA₃⟩)
    exact projSpace_pappus_of_field K π a₀ b₀ ha₀ hb₀ hab₀ B₁ B₂ B₃ A₁ A₂ A₃
      hB₁ hB₂ hB₃ hB₁nb hB₂nb hB₃nb hB₁₂ hB₁₃ hB₂₃
      hA₁ hA₂ hA₃ hA₁na hA₂na hA₃na hA₁₂ hA₁₃ hA₂₃
      (mem_join_left _) (mem_join_right _)
      (mem_join_left _) (mem_join_right _)
      (mem_join_left _) (mem_join_right _)
      (mem_join_left _) (mem_join_right _)
      (mem_join_left _) (mem_join_right _)
      (mem_join_left _) (mem_join_right _)
      _ _ _
      (pappusPoint_mem_left _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_right _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_left _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_right _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_left _ _ _ _ _ _ _ _ _ _ _)
      (pappusPoint_mem_right _ _ _ _ _ _ _ _ _ _ _)

/-- The Equipal Axiom (`EquipalAxiom`) holds in `(ProjPoint K, ProjLine K)` over every field `K`
by equivalence with Pappus' Theorem (`equipal_iff_pappus`). -/
instance instEquipalAxiomProjPoint (K : Type*) [Field K] :
    EquipalAxiom (ProjPoint K) (ProjLine K) :=
  equipal_iff_pappus.mpr (instPappusAxiomProjPoint K)

/-- Over any field `K` of characteristic `≠ 2`, `(ProjPoint K, ProjLine K)` simultaneously
satisfies Axioms 5 and 6 (`NonFano`, `EquipalAxiom`, and `PappusAxiom`). -/
theorem nonFano_of_equipal_and_field (K : Type*) [Field K] [NeZero (2 : K)] :
    NonFano (ProjPoint K) (ProjLine K) ∧
      EquipalAxiom (ProjPoint K) (ProjLine K) ∧
      PappusAxiom (ProjPoint K) (ProjLine K) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Joint non-vacuity witness on `(ProjPoint ℚ, ProjLine ℚ)` satisfying `ProjectiveSpace3D`,
`NonFano`, `EquipalAxiom`, and `PappusAxiom`. -/
theorem joint_axioms_projPoint_rat :
    NonFano (ProjPoint ℚ) (ProjLine ℚ) ∧
      EquipalAxiom (ProjPoint ℚ) (ProjLine ℚ) ∧
      PappusAxiom (ProjPoint ℚ) (ProjLine ℚ) :=
  nonFano_of_equipal_and_field ℚ

/-- Joint non-vacuity witness on `(ProjPoint ℝ, ProjLine ℝ)` satisfying `ProjectiveSpace3D`,
`NonFano`, `EquipalAxiom`, and `PappusAxiom`. -/
theorem joint_axioms_projPoint_real :
    NonFano (ProjPoint ℝ) (ProjLine ℝ) ∧
      EquipalAxiom (ProjPoint ℝ) (ProjLine ℝ) ∧
      PappusAxiom (ProjPoint ℝ) (ProjLine ℝ) :=
  nonFano_of_equipal_and_field ℝ

end NonFanoCoordinateModels

section UnitCircleHarmonicCurve

private lemma fin3_vec_ne_zero_of_zero {x y z : ℝ} (hx : x ≠ 0) :
    (![x, y, z] : Fin 3 → ℝ) ≠ 0 :=
  fun h ↦ hx (congr_fun h 0)

private lemma fin3_vec_ne_zero_of_one {x y z : ℝ} (hy : y ≠ 0) :
    (![x, y, z] : Fin 3 → ℝ) ≠ 0 :=
  fun h ↦ hy (congr_fun h 1)

private lemma fin3_vec_ne_zero_of_two {x y z : ℝ} (hz : z ≠ 0) :
    (![x, y, z] : Fin 3 → ℝ) ≠ 0 :=
  fun h ↦ hz (congr_fun h 2)

private lemma fin4_vec_ne_zero_of_zero {x y z w : ℝ} (hx : x ≠ 0) :
    (![x, y, z, w] : Fin 4 → ℝ) ≠ 0 :=
  fun h ↦ hx (congr_fun h 0)

private lemma fin4_vec_ne_zero_of_one {x y z w : ℝ} (hy : y ≠ 0) :
    (![x, y, z, w] : Fin 4 → ℝ) ≠ 0 :=
  fun h ↦ hy (congr_fun h 1)

private lemma fin4_vec_ne_zero_of_two {x y z w : ℝ} (hz : z ≠ 0) :
    (![x, y, z, w] : Fin 4 → ℝ) ≠ 0 :=
  fun h ↦ hz (congr_fun h 2)

private lemma coordPlanePoint_mk_eq_mk_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hv₁ : (![x₁, y₁, z₁] : Fin 3 → ℝ) ≠ 0) (hv₂ : (![x₂, y₂, z₂] : Fin 3 → ℝ) ≠ 0) :
    coordPlanePoint (Projectivization.mk ℝ ![x₁, y₁, z₁] hv₁) =
      coordPlanePoint (Projectivization.mk ℝ ![x₂, y₂, z₂] hv₂) ↔
      ∃ c : ℝ, x₁ = c * x₂ ∧ y₁ = c * y₂ ∧ z₁ = c * z₂ := by
  rw [(coordPlanePoint_injective ℝ).eq_iff,
    Projectivization.mk_eq_mk_iff' ℝ ![x₁, y₁, z₁] ![x₂, y₂, z₂] hv₁ hv₂]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, ?_, ?_⟩
    · exact (by simpa using congr_fun hc 0 : c * x₂ = x₁).symm
    · exact (by simpa using congr_fun hc 1 : c * y₂ = y₁).symm
    · exact (by simpa using congr_fun hc 2 : c * z₂ = z₁).symm
  · rintro ⟨c, hx, hy, hz⟩
    refine ⟨c, ?_⟩
    ext i
    fin_cases i <;> simp [hx, hy, hz]

private lemma coordPlanePoint_not_collinear_of_det_ne_zero {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    (hv₁ : (![x₁, y₁, z₁] : Fin 3 → ℝ) ≠ 0)
    (hv₂ : (![x₂, y₂, z₂] : Fin 3 → ℝ) ≠ 0)
    (hv₃ : (![x₃, y₃, z₃] : Fin 3 → ℝ) ≠ 0)
    (hdet :
      x₁ * (y₂ * z₃ - y₃ * z₂) - y₁ * (x₂ * z₃ - x₃ * z₂) + z₁ * (x₂ * y₃ - x₃ * y₂) ≠ 0) :
    ¬ Collinear (L := ProjLine ℝ)
      (coordPlanePoint (Projectivization.mk ℝ ![x₁, y₁, z₁] hv₁))
      (coordPlanePoint (Projectivization.mk ℝ ![x₂, y₂, z₂] hv₂))
      (coordPlanePoint (Projectivization.mk ℝ ![x₃, y₃, z₃] hv₃)) := by
  rintro ⟨L, hL₁, hL₂, hL₃⟩
  let P₁ := coordPlanePoint (Projectivization.mk ℝ ![x₁, y₁, z₁] hv₁)
  let P₂ := coordPlanePoint (Projectivization.mk ℝ ![x₂, y₂, z₂] hv₂)
  by_cases hP₁₂ : P₁ = P₂
  · obtain ⟨c, hx, hy, hz⟩ := (coordPlanePoint_mk_eq_mk_iff hv₁ hv₂).mp hP₁₂
    apply hdet
    rw [hx, hy, hz]
    ring
  · have hL_eq : L = projLineOfPoints hP₁₂ := projLine_unique_of_mem hP₁₂ hL₁ hL₂
    rw [hL_eq, mem_projLineOfPoints_iff] at hL₃
    simp only [P₁, P₂, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val] at hL₃
    rw [← Projectivization.Subspace.mem_submodule_iff _ _,
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk] at hL₃
    obtain ⟨v_l, hvl, v_r, hvr, heq⟩ := Submodule.mem_sup.mp hL₃
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hvl
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvr
    have hx : x₃ = s * x₁ + t * x₂ := (by simpa using congr_fun heq 0 : s * x₁ + t * x₂ = x₃).symm
    have hy : y₃ = s * y₁ + t * y₂ := (by simpa using congr_fun heq 1 : s * y₁ + t * y₂ = y₃).symm
    have hz : z₃ = s * z₁ + t * z₂ := (by simpa using congr_fun heq 2 : s * z₁ + t * z₂ = z₃).symm
    apply hdet
    rw [hx, hy, hz]
    ring

private lemma coordPlanePoint_mem_join_of_linComb {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ}
    {hv₁ : (![x₁, y₁, z₁] : Fin 3 → ℝ) ≠ 0}
    {hv₂ : (![x₂, y₂, z₂] : Fin 3 → ℝ) ≠ 0}
    {hv₃ : (![x₃, y₃, z₃] : Fin 3 → ℝ) ≠ 0}
    (hne : coordPlanePoint (Projectivization.mk ℝ ![x₁, y₁, z₁] hv₁) ≠
      coordPlanePoint (Projectivization.mk ℝ ![x₂, y₂, z₂] hv₂))
    (s t : ℝ) (hx : x₃ = s * x₁ + t * x₂) (hy : y₃ = s * y₁ + t * y₂)
    (hz : z₃ = s * z₁ + t * z₂) :
    coordPlanePoint (Projectivization.mk ℝ ![x₃, y₃, z₃] hv₃) ∈ join (L := ProjLine ℝ) hne := by
  rw [join_eq_projLineOfPoints hne, mem_projLineOfPoints_iff]
  simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
  rw [← Projectivization.Subspace.mem_submodule_iff _ _,
    Projectivization.submodule_joinLine, Projectivization.submodule_mk,
    Projectivization.submodule_mk]
  have hvec : (![x₃, y₃, z₃, 0] : Fin 4 → ℝ) =
      s • ![x₁, y₁, z₁, 0] + t • ![x₂, y₂, z₂, 0] := by
    ext i
    fin_cases i <;> simp [hx, hy, hz]
  rw [hvec]
  exact Submodule.add_mem_sup
    (Submodule.mem_span_singleton.mpr ⟨s, rfl⟩)
    (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)

/-- First inscribed-square vertex `A = [1, 0, 1, 0]` on the Euclidean unit circle in
`coordPlane ℝ`. -/
@[expose] noncomputable def unitCircleVA : ProjPoint ℝ :=
  coordPlanePoint (Projectivization.mk ℝ ![1, 0, 1] (fun h ↦ one_ne_zero (congr_fun h 0)))

/-- Definitional unfolding of `unitCircleVA`. -/
lemma unitCircleVA_def :
    unitCircleVA =
      coordPlanePoint (Projectivization.mk ℝ ![1, 0, 1] (fun h ↦ one_ne_zero (congr_fun h 0))) :=
  rfl

/-- Second inscribed-square vertex `C = [0, 1, 1, 0]` on the Euclidean unit circle in
`coordPlane ℝ`. -/
@[expose] noncomputable def unitCircleVC : ProjPoint ℝ :=
  coordPlanePoint (Projectivization.mk ℝ ![0, 1, 1] (fun h ↦ one_ne_zero (congr_fun h 1)))

/-- Definitional unfolding of `unitCircleVC`. -/
lemma unitCircleVC_def :
    unitCircleVC =
      coordPlanePoint (Projectivization.mk ℝ ![0, 1, 1] (fun h ↦ one_ne_zero (congr_fun h 1))) :=
  rfl

/-- Third inscribed-square vertex `B = [-1, 0, 1, 0]` on the Euclidean unit circle in
`coordPlane ℝ`. -/
@[expose] noncomputable def unitCircleVB : ProjPoint ℝ :=
  coordPlanePoint
    (Projectivization.mk ℝ ![-1, 0, 1] (fun h ↦ one_ne_zero (congr_fun h 2)))

/-- Definitional unfolding of `unitCircleVB`. -/
lemma unitCircleVB_def :
    unitCircleVB =
      coordPlanePoint
        (Projectivization.mk ℝ ![-1, 0, 1] (fun h ↦ one_ne_zero (congr_fun h 2))) :=
  rfl

/-- Fourth inscribed-square vertex `D = [0, -1, 1, 0]` on the Euclidean unit circle in
`coordPlane ℝ`. -/
@[expose] noncomputable def unitCircleVD : ProjPoint ℝ :=
  coordPlanePoint
    (Projectivization.mk ℝ ![0, -1, 1] (fun h ↦ one_ne_zero (congr_fun h 2)))

/-- Definitional unfolding of `unitCircleVD`. -/
lemma unitCircleVD_def :
    unitCircleVD =
      coordPlanePoint
        (Projectivization.mk ℝ ![0, -1, 1] (fun h ↦ one_ne_zero (congr_fun h 2))) :=
  rfl

lemma unitCircleVA_mem_coordPlane : unitCircleVA ∈ coordPlane ℝ :=
  coordPlanePoint_mem_coordPlane _

lemma unitCircleVC_mem_coordPlane : unitCircleVC ∈ coordPlane ℝ :=
  coordPlanePoint_mem_coordPlane _

lemma unitCircleVB_mem_coordPlane : unitCircleVB ∈ coordPlane ℝ :=
  coordPlanePoint_mem_coordPlane _

lemma unitCircleVD_mem_coordPlane : unitCircleVD ∈ coordPlane ℝ :=
  coordPlanePoint_mem_coordPlane _

/-- The four inscribed square vertices `A, C, B, D` of the Euclidean unit circle are in general
position. -/
theorem unitCircle_generalPosition :
    GeneralPosition (L := ProjLine ℝ) unitCircleVA unitCircleVC unitCircleVB unitCircleVD := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact coordPlanePoint_not_collinear_of_det_ne_zero _ _ _ (by norm_num)
  · exact coordPlanePoint_not_collinear_of_det_ne_zero _ _ _ (by norm_num)
  · exact coordPlanePoint_not_collinear_of_det_ne_zero _ _ _ (by norm_num)
  · exact coordPlanePoint_not_collinear_of_det_ne_zero _ _ _ (by norm_num)

/-- The inscribed square of the Euclidean unit circle as a quadrangle in `coordPlane ℝ`
(`HarmonicCurves.tex`, Section 3, line 218). -/
@[expose] noncomputable def unitCircleQuadrangle : Quadrangle (coordPlane ℝ) where
  vA := unitCircleVA
  vC := unitCircleVC
  vB := unitCircleVB
  vD := unitCircleVD
  vA_mem := unitCircleVA_mem_coordPlane
  vC_mem := unitCircleVC_mem_coordPlane
  vB_mem := unitCircleVB_mem_coordPlane
  vD_mem := unitCircleVD_mem_coordPlane
  generalPosition := unitCircle_generalPosition

@[simp] lemma unitCircleQuadrangle_vA : unitCircleQuadrangle.vA = unitCircleVA := rfl
@[simp] lemma unitCircleQuadrangle_vC : unitCircleQuadrangle.vC = unitCircleVC := rfl
@[simp] lemma unitCircleQuadrangle_vB : unitCircleQuadrangle.vB = unitCircleVB := rfl
@[simp] lemma unitCircleQuadrangle_vD : unitCircleQuadrangle.vD = unitCircleVD := rfl

private lemma coordPlane_real_rep_three_eq_zero {Z : ProjPoint ℝ} (hZ : Z ∈ coordPlane ℝ) :
    Z.rep 3 = 0 := by
  have hπ : coordPlane ℝ = planeOfThreePoints unitCircle_generalPosition.1 :=
    Plane.eq_of_three_noncollinear unitCircleVA_mem_coordPlane unitCircleVC_mem_coordPlane
      unitCircleVB_mem_coordPlane unitCircle_generalPosition.1
  rw [hπ] at hZ
  change Z ∈ planeCarrier (join (L := ProjLine ℝ) unitCircleQuadrangle.vA_ne_vC) unitCircleVB at hZ
  have hrep3_of_mk : ∀ {a b c : ℝ} (hv : (![a, b, c] : Fin 3 → ℝ) ≠ 0),
      (coordPlanePoint (Projectivization.mk ℝ ![a, b, c] hv)).rep 3 = 0 := by
    intro a b c hv
    simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ
      (Projectivization.mk ℝ ![a, b, c, 0] _).rep ![a, b, c, 0]
      (Projectivization.mk ℝ ![a, b, c, 0] _).rep_ne_zero _).mp
      (Projectivization.mk ℝ ![a, b, c, 0] _).mk_rep
    have h3 := congr_fun ht 3
    simp at h3
    exact h3.symm
  have hline3 : ∀ y : ProjPoint ℝ,
      y ∈ join (L := ProjLine ℝ) unitCircleQuadrangle.vA_ne_vC → y.rep 3 = 0 := by
    intro y hy
    rw [join_eq_projLineOfPoints unitCircleQuadrangle.vA_ne_vC, mem_projLineOfPoints_iff,
      ← y.mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ y.rep_ne_zero,
      Projectivization.submodule_joinLine] at hy
    have hvA_eq : unitCircleQuadrangle.vA =
        coordPlanePoint (Projectivization.mk ℝ ![1, 0, 1] _) := rfl
    have hvC_eq : unitCircleQuadrangle.vC =
        coordPlanePoint (Projectivization.mk ℝ ![0, 1, 1] _) := rfl
    rw [hvA_eq, hvC_eq] at hy
    simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val,
      Projectivization.submodule_mk] at hy
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hy
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h3 := congr_fun heq 3
    simp at h3
    exact h3.symm
  rcases hZ with hZl | ⟨y, hyl, hyB, hZy⟩
  · exact hline3 Z hZl
  · rw [join_eq_projLineOfPoints hyB, mem_projLineOfPoints_iff, ← Z.mk_rep,
      ← Projectivization.Subspace.mem_submodule_iff _ Z.rep_ne_zero,
      Projectivization.submodule_joinLine, Projectivization.submodule_eq,
      Projectivization.submodule_eq] at hZy
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hZy
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hB3 : unitCircleVB.rep 3 = 0 := hrep3_of_mk _
    have h3 := congr_fun heq 3
    simp [hline3 y hyl, hB3] at h3
    exact h3.symm

private lemma mem_coordPlane_real_iff_exists_coordPlanePoint {Z : ProjPoint ℝ} :
    Z ∈ coordPlane ℝ ↔ ∃ p : ℙ ℝ (Fin 3 → ℝ), coordPlanePoint p = Z := by
  refine ⟨fun hZ ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ coordPlanePoint_mem_coordPlane p⟩
  have h3 := coordPlane_real_rep_three_eq_zero hZ
  have hv3 : (![Z.rep 0, Z.rep 1, Z.rep 2] : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    apply Z.rep_ne_zero
    ext i
    fin_cases i
    · exact congr_fun h0 0
    · exact congr_fun h0 1
    · exact congr_fun h0 2
    · exact h3
  refine ⟨Projectivization.mk ℝ ![Z.rep 0, Z.rep 1, Z.rep 2] hv3, ?_⟩
  simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
  conv_rhs => rw [← Z.mk_rep]
  refine (Projectivization.mk_eq_mk_iff' ℝ _ Z.rep _ Z.rep_ne_zero).mpr ⟨1, ?_⟩
  ext i
  fin_cases i <;> simp [h3]

/-- The projective unit circle `{[x, y, z, 0] ∈ coordPlane ℝ | x² + y² = z²}` in `ProjPoint ℝ`. -/
@[expose] def unitCircleSet : Set (ProjPoint ℝ) :=
  {Z : ProjPoint ℝ | ∃ (x y z : ℝ) (hv : (![x, y, z, 0] : Fin 4 → ℝ) ≠ 0),
    Z = Projectivization.mk ℝ ![x, y, z, 0] hv ∧ x ^ 2 + y ^ 2 = z ^ 2}

/-- Definitional unfolding of `unitCircleSet`. -/
lemma unitCircleSet_def :
    unitCircleSet =
      {Z : ProjPoint ℝ | ∃ (x y z : ℝ) (hv : (![x, y, z, 0] : Fin 4 → ℝ) ≠ 0),
        Z = Projectivization.mk ℝ ![x, y, z, 0] hv ∧ x ^ 2 + y ^ 2 = z ^ 2} := rfl

/-- Characterization of membership in `unitCircleSet`. -/
@[simp] lemma mem_unitCircleSet_iff {Z : ProjPoint ℝ} :
    Z ∈ unitCircleSet ↔
      ∃ (x y z : ℝ) (hv : (![x, y, z, 0] : Fin 4 → ℝ) ≠ 0),
        Z = Projectivization.mk ℝ ![x, y, z, 0] hv ∧ x ^ 2 + y ^ 2 = z ^ 2 := Iff.rfl

private lemma coordPlanePoint_mk_mem_unitCircleSet {x y z : ℝ}
    (hv : (![x, y, z] : Fin 3 → ℝ) ≠ 0) (heq : x ^ 2 + y ^ 2 = z ^ 2) :
    coordPlanePoint (Projectivization.mk ℝ ![x, y, z] hv) ∈ unitCircleSet := by
  have hv4 : (![x, y, z, 0] : Fin 4 → ℝ) ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    · exact congr_fun h0 0
    · exact congr_fun h0 1
    · exact congr_fun h0 2
  refine ⟨x, y, z, hv4, ?_, heq⟩
  simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]

lemma unitCircleVA_mem_unitCircleSet : unitCircleVA ∈ unitCircleSet :=
  coordPlanePoint_mk_mem_unitCircleSet _ (by norm_num)

lemma unitCircleVC_mem_unitCircleSet : unitCircleVC ∈ unitCircleSet :=
  coordPlanePoint_mk_mem_unitCircleSet _ (by norm_num)

lemma unitCircleVB_mem_unitCircleSet : unitCircleVB ∈ unitCircleSet :=
  coordPlanePoint_mk_mem_unitCircleSet _ (by norm_num)

lemma unitCircleVD_mem_unitCircleSet : unitCircleVD ∈ unitCircleSet :=
  coordPlanePoint_mk_mem_unitCircleSet _ (by norm_num)

/-- Affine embedding `(x, y) ↦ [x, y, 1, 0]` of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`
into `coordPlane ℝ`. -/
@[expose] noncomputable def affinePlaneEmbed (p : EuclideanSpace ℝ (Fin 2)) : ProjPoint ℝ :=
  coordPlanePoint
    (Projectivization.mk ℝ ![p 0, p 1, 1] (fun h ↦ one_ne_zero (congr_fun h 2)))

/-- Definitional unfolding of `affinePlaneEmbed`. -/
lemma affinePlaneEmbed_def (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneEmbed p =
      coordPlanePoint
        (Projectivization.mk ℝ ![p 0, p 1, 1] (fun h ↦ one_ne_zero (congr_fun h 2))) := rfl

lemma affinePlaneEmbed_mem_coordPlane (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneEmbed p ∈ coordPlane ℝ :=
  coordPlanePoint_mem_coordPlane _

/-- Injectivity of `affinePlaneEmbed`. -/
lemma affinePlaneEmbed_injective : Function.Injective affinePlaneEmbed := by
  intro p q h
  obtain ⟨c, hx, hy, hz⟩ := (coordPlanePoint_mk_eq_mk_iff _ _).mp h
  have hc : c = 1 := by simpa using hz.symm
  ext i
  fin_cases i
  · simpa [hc] using hx
  · simpa [hc] using hy

/-- A point `p : EuclideanSpace ℝ (Fin 2)` maps into `unitCircleSet` under `affinePlaneEmbed` if and
only if `p` lies on the Euclidean unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem affinePlaneEmbed_mem_unitCircleSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    affinePlaneEmbed p ∈ unitCircleSet ↔ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hnorm_sq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  constructor
  · rintro ⟨x, y, z, hv, heq, hcirc⟩
    simp only [affinePlaneEmbed, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val] at heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).mp heq
    have hp0 : p 0 = c * x := (by simpa using congr_fun hc 0 : c * x = p 0).symm
    have hp1 : p 1 = c * y := (by simpa using congr_fun hc 1 : c * y = p 1).symm
    have hp2 : (1 : ℝ) = c * z := (by simpa using congr_fun hc 2 : c * z = 1).symm
    have hsq1 : ‖p‖ ^ 2 = 1 := by
      calc ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := hnorm_sq
      _ = c ^ 2 * (x ^ 2 + y ^ 2) := by rw [hp0, hp1]; ring
      _ = c ^ 2 * z ^ 2 := by rw [hcirc]
      _ = (c * z) ^ 2 := by ring
      _ = 1 := by rw [← hp2]; norm_num
    nlinarith [norm_nonneg p]
  · intro hnorm
    have hsq1 : (p 0) ^ 2 + (p 1) ^ 2 = 1 ^ 2 := by
      rw [← hnorm_sq, hnorm]
    exact coordPlanePoint_mk_mem_unitCircleSet _ hsq1

/-- Every point of `unitCircleSet` is the affine image of a unique point on the Euclidean unit
circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem mem_unitCircleSet_iff_exists_sphere {Z : ProjPoint ℝ} :
    Z ∈ unitCircleSet ↔
      ∃ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, affinePlaneEmbed p = Z := by
  refine ⟨?_, fun ⟨p, hp, hZ⟩ ↦ hZ ▸ (affinePlaneEmbed_mem_unitCircleSet_iff p).mpr hp⟩
  rintro ⟨x, y, z, hv, rfl, hcirc⟩
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0] at hcirc
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    apply hv
    ext i
    fin_cases i <;> simp [hx0, hy0, hz0]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[x / z, y / z]
  have hp_mem : affinePlaneEmbed p ∈ unitCircleSet := by
    refine coordPlanePoint_mk_mem_unitCircleSet _ ?_
    have hdiv : (x / z) ^ 2 + (y / z) ^ 2 = (x ^ 2 + y ^ 2) / z ^ 2 := by ring
    dsimp [p]
    rw [hdiv, hcirc, div_self (pow_ne_zero 2 hz), one_pow]
  refine ⟨p, (affinePlaneEmbed_mem_unitCircleSet_iff p).mp hp_mem, ?_⟩
  simp only [affinePlaneEmbed, p, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ hv).mpr ⟨z⁻¹, ?_⟩
  ext i
  fin_cases i <;> simp [div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hz]

private lemma unitCircle_harmonicPencil_of_circle {x y : ℝ}
    (hcirc : x ^ 2 + y ^ 2 = 1)
    {hZv : (![x, y, 1] : Fin 3 → ℝ) ≠ 0}
    (hZA : coordPlanePoint (Projectivization.mk ℝ ![x, y, 1] hZv) ≠ unitCircleVA)
    (hZC : coordPlanePoint (Projectivization.mk ℝ ![x, y, 1] hZv) ≠ unitCircleVC)
    (hZB : coordPlanePoint (Projectivization.mk ℝ ![x, y, 1] hZv) ≠ unitCircleVB)
    (hZD : coordPlanePoint (Projectivization.mk ℝ ![x, y, 1] hZv) ≠ unitCircleVD) :
    IsHarmonicPencil (coordPlane ℝ)
      (join (L := ProjLine ℝ) hZA) (join (L := ProjLine ℝ) hZC)
      (join (L := ProjLine ℝ) hZB) (join (L := ProjLine ℝ) hZD) := by
  let Z := coordPlanePoint (Projectivization.mk ℝ ![x, y, 1] hZv)
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at hcirc
    have hx1 : x = 1 ∨ x = -1 := by
      have : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases hx1 with rfl | rfl
    · exact hZA ((coordPlanePoint_mk_eq_mk_iff hZv _).mpr ⟨1, by simp [hy0]⟩)
    · exact hZB ((coordPlanePoint_mk_eq_mk_iff hZv _).mpr ⟨1, by simp [hy0]⟩)
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0] at hcirc
    have hy1 : y = 1 ∨ y = -1 := by
      have : (y - 1) * (y + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases hy1 with rfl | rfl
    · exact hZC ((coordPlanePoint_mk_eq_mk_iff hZv _).mpr ⟨1, by simp [hx0]⟩)
    · exact hZD ((coordPlanePoint_mk_eq_mk_iff hZv _).mpr ⟨1, by simp [hx0]⟩)
  let α : ℝ := x + y - 1
  let β : ℝ := x - y + 1
  have hα : α ≠ 0 := by
    intro hα0
    have hxy : y = 1 - x := by dsimp [α] at hα0; linarith
    rw [hxy] at hcirc
    have hx01 : x = 0 ∨ x = 1 := by
      have : x * (x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (sub_eq_zero.mp h2)
    rcases hx01 with hx0 | hx1
    · exact hx hx0
    · apply hy; rw [hxy, hx1]; ring
  have hβ : β ≠ 0 := by
    intro hβ0
    have hxy : y = x + 1 := by dsimp [β] at hβ0; linarith
    rw [hxy] at hcirc
    have hx01 : x = 0 ∨ x = -1 := by
      have : x * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases hx01 with hx0 | hx1
    · exact hx hx0
    · apply hy; rw [hxy, hx1]; ring
  have hqA_v : (![1 + α * x, α * y, 1 + α] : Fin 3 → ℝ) ≠ 0 :=
    fin3_vec_ne_zero_of_one (mul_ne_zero hα hy)
  have hqC_v : (![-1 + β * x, β * y, 1 + β] : Fin 3 → ℝ) ≠ 0 :=
    fin3_vec_ne_zero_of_one (mul_ne_zero hβ hy)
  have hqB_v : (![1 - α * x, -α * y, 1 - α] : Fin 3 → ℝ) ≠ 0 :=
    fin3_vec_ne_zero_of_one (mul_ne_zero (neg_ne_zero.mpr hα) hy)
  have hqD_v : (![-1 - β * x, -β * y, 1 - β] : Fin 3 → ℝ) ≠ 0 :=
    fin3_vec_ne_zero_of_one (mul_ne_zero (neg_ne_zero.mpr hβ) hy)
  let qA := coordPlanePoint (Projectivization.mk ℝ ![1 + α * x, α * y, 1 + α] hqA_v)
  let qC := coordPlanePoint (Projectivization.mk ℝ ![-1 + β * x, β * y, 1 + β] hqC_v)
  let qB := coordPlanePoint (Projectivization.mk ℝ ![1 - α * x, -α * y, 1 - α] hqB_v)
  let qD := coordPlanePoint (Projectivization.mk ℝ ![-1 - β * x, -β * y, 1 - β] hqD_v)
  have hgp : GeneralPosition (L := ProjLine ℝ) qA qC qB qD := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine coordPlanePoint_not_collinear_of_det_ne_zero hqA_v hqC_v hqB_v ?_
      have hdet :
          (1 + α * x) * (β * y * (1 - α) - -α * y * (1 + β)) -
          α * y * ((-1 + β * x) * (1 - α) - (1 - α * x) * (1 + β)) +
          (1 + α) * ((-1 + β * x) * (-α * y) - (1 - α * x) * (β * y)) =
          4 * α * y := by ring
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hα) hy
    · refine coordPlanePoint_not_collinear_of_det_ne_zero hqA_v hqC_v hqD_v ?_
      have hdet :
          (1 + α * x) * (β * y * (1 - β) - -β * y * (1 + β)) -
          α * y * ((-1 + β * x) * (1 - β) - (-1 - β * x) * (1 + β)) +
          (1 + α) * ((-1 + β * x) * (-β * y) - (-1 - β * x) * (β * y)) =
          4 * β * y := by ring
      rw [hdet]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hβ) hy
    · refine coordPlanePoint_not_collinear_of_det_ne_zero hqA_v hqB_v hqD_v ?_
      have hdet :
          (1 + α * x) * (-α * y * (1 - β) - -β * y * (1 - α)) -
          α * y * ((1 - α * x) * (1 - β) - (-1 - β * x) * (1 - α)) +
          (1 + α) * ((1 - α * x) * (-β * y) - (-1 - β * x) * (-α * y)) =
          -(4 * α * y) := by ring
      rw [hdet]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hα) hy)
    · refine coordPlanePoint_not_collinear_of_det_ne_zero hqC_v hqB_v hqD_v ?_
      have hdet :
          (-1 + β * x) * (-α * y * (1 - β) - -β * y * (1 - α)) -
          β * y * ((1 - α * x) * (1 - β) - (-1 - β * x) * (1 - α)) +
          (1 + β) * ((1 - α * x) * (-β * y) - (-1 - β * x) * (-α * y)) =
          -(4 * β * y) := by ring
      rw [hdet]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hβ) hy)
  let Q : Quadrangle (coordPlane ℝ) :=
    ⟨qA, qC, qB, qD,
      coordPlanePoint_mem_coordPlane _, coordPlanePoint_mem_coordPlane _,
      coordPlanePoint_mem_coordPlane _, coordPlanePoint_mem_coordPlane _, hgp⟩
  have hqA_lA : qA ∈ join (L := ProjLine ℝ) hZA :=
    coordPlanePoint_mem_join_of_linComb hZA α 1 (by ring) (by ring) (by ring)
  have hqB_lA : qB ∈ join (L := ProjLine ℝ) hZA :=
    coordPlanePoint_mem_join_of_linComb hZA (-α) 1 (by ring) (by ring) (by ring)
  have hdiagAB : Q.diagAB = join (L := ProjLine ℝ) hZA :=
    join_eq_of_mem Q.vA_ne_vB hqA_lA hqB_lA
  have hqC_lB : qC ∈ join (L := ProjLine ℝ) hZB :=
    coordPlanePoint_mem_join_of_linComb hZB β 1 (by ring) (by ring) (by ring)
  have hqD_lB : qD ∈ join (L := ProjLine ℝ) hZB :=
    coordPlanePoint_mem_join_of_linComb hZB (-β) 1 (by ring) (by ring) (by ring)
  have hdiagCD : Q.diagCD = join (L := ProjLine ℝ) hZB :=
    join_eq_of_mem Q.vC_ne_vD hqC_lB hqD_lB
  have hP₁_v : (![x, 0, 1 - y] : Fin 3 → ℝ) ≠ 0 := fin3_vec_ne_zero_of_zero hx
  let P₁ := coordPlanePoint (Projectivization.mk ℝ ![x, 0, 1 - y] hP₁_v)
  have hP₁_AC : P₁ ∈ Q.sideAC :=
    coordPlanePoint_mem_join_of_linComb Q.vA_ne_vC (β / 2) (-α / 2)
      (by dsimp [α, β]; ring) (by ring) (by dsimp [α, β]; ring)
  have hP₁_BD : P₁ ∈ Q.sideBD :=
    coordPlanePoint_mem_join_of_linComb Q.vB_ne_vD (β / 2) (-α / 2)
      (by dsimp [α, β]; ring) (by ring) (by dsimp [α, β]; ring)
  have hdp₁_eq : Q.diagPoint₁ = P₁ :=
    meetPoint_eq_of_mem Q.sideAC_ne_sideBD _ hP₁_AC hP₁_BD
  have hdp₁_lC : Q.diagPoint₁ ∈ join (L := ProjLine ℝ) hZC := by
    rw [hdp₁_eq]
    exact coordPlanePoint_mem_join_of_linComb hZC 1 (-y) (by ring) (by ring) (by ring)
  have h1my : 1 - y ≠ 0 := by
    intro h0
    have hy1 : y = 1 := (sub_eq_zero.mp h0).symm
    rw [hy1] at hcirc
    exact hx (by nlinarith)
  have hP₂_v : (![x, 0, 1 + y] : Fin 3 → ℝ) ≠ 0 := fin3_vec_ne_zero_of_zero hx
  let P₂ := coordPlanePoint (Projectivization.mk ℝ ![x, 0, 1 + y] hP₂_v)
  have hP₂_CB : P₂ ∈ Q.sideCB := by
    refine coordPlanePoint_mem_join_of_linComb Q.vC_ne_vB
      (α * x / (2 * (1 - y))) (β * x / (2 * (1 - y))) ?_ ?_ ?_
    · field_simp [h1my]; dsimp [α, β]; ring
    · ring
    · have h1 : (α * x / (2 * (1 - y))) * (1 + β) + (β * x / (2 * (1 - y))) * (1 - α) =
          x ^ 2 / (1 - y) := by field_simp [h1my]; dsimp [α, β]; ring
      rw [h1]
      field_simp [h1my]
      linarith
  have hP₂_DA : P₂ ∈ Q.sideDA := by
    refine coordPlanePoint_mem_join_of_linComb Q.vD_ne_vA
      (α * x / (2 * (1 - y))) (β * x / (2 * (1 - y))) ?_ ?_ ?_
    · field_simp [h1my]; dsimp [α, β]; ring
    · ring
    · have h1 : (α * x / (2 * (1 - y))) * (1 - β) + (β * x / (2 * (1 - y))) * (1 + α) =
          x ^ 2 / (1 - y) := by field_simp [h1my]; dsimp [α, β]; ring
      rw [h1]
      field_simp [h1my]
      linarith
  have hdp₂_eq : Q.diagPoint₂ = P₂ :=
    meetPoint_eq_of_mem Q.sideCB_ne_sideDA _ hP₂_CB hP₂_DA
  have hdp₂_lD : Q.diagPoint₂ ∈ join (L := ProjLine ℝ) hZD := by
    rw [hdp₂_eq]
    exact coordPlanePoint_mem_join_of_linComb hZD 1 y (by ring) (by ring) (by ring)
  have hlAB_ne : join (L := ProjLine ℝ) hZA ≠ join (L := ProjLine ℝ) hZB := by
    rw [← hdiagAB, ← hdiagCD]
    exact Q.diagAB_ne_diagCD
  have hlCA_ne : join (L := ProjLine ℝ) hZC ≠ join (L := ProjLine ℝ) hZA := by
    rw [← hdiagAB]
    exact fun h ↦ Q.diagPoint₁_not_mem_diagAB (h ▸ hdp₁_lC)
  have hlCB_ne : join (L := ProjLine ℝ) hZC ≠ join (L := ProjLine ℝ) hZB := by
    rw [← hdiagCD]
    exact fun h ↦ Q.diagPoint₁_not_mem_diagCD (h ▸ hdp₁_lC)
  have hlDA_ne : join (L := ProjLine ℝ) hZD ≠ join (L := ProjLine ℝ) hZA := by
    rw [← hdiagAB]
    exact fun h ↦ Q.diagPoint₂_not_mem_diagAB (h ▸ hdp₂_lD)
  have hlDB_ne : join (L := ProjLine ℝ) hZD ≠ join (L := ProjLine ℝ) hZB := by
    rw [← hdiagCD]
    exact fun h ↦ Q.diagPoint₂_not_mem_diagCD (h ▸ hdp₂_lD)
  refine ⟨Plane.join_mem (coordPlanePoint_mem_coordPlane _) unitCircleVA_mem_coordPlane hZA,
    Plane.join_mem (coordPlanePoint_mem_coordPlane _) unitCircleVC_mem_coordPlane hZC,
    Plane.join_mem (coordPlanePoint_mem_coordPlane _) unitCircleVB_mem_coordPlane hZB,
    Plane.join_mem (coordPlanePoint_mem_coordPlane _) unitCircleVD_mem_coordPlane hZD,
    hlAB_ne,
    ⟨Z, mem_join_left hZA, mem_join_left hZC, mem_join_left hZB, mem_join_left hZD⟩,
    Or.inr (Or.inr ⟨hlCA_ne, hlCB_ne, hlDA_ne, hlDB_ne, Q, hdiagAB, hdiagCD, hdp₁_lC, hdp₂_lD⟩)⟩

/-- **The Euclidean Unit Circle is a Harmonic Curve** (`HarmonicCurves.tex`, Section 3, line 218):
a point `Z ∈ coordPlane ℝ` distinct from the four inscribed square vertices
`A = [1, 0, 1]`, `C = [0, 1, 1]`, `B = [-1, 0, 1]`, `D = [0, -1, 1]` lies on the unit circle
`x² + y² = z²` if and only if the four lines `Z ∨ A`, `Z ∨ C`, `Z ∨ B`, `Z ∨ D` form a harmonic
pencil in `coordPlane ℝ`. -/
theorem unitCircle_is_harmonic_pencil_locus {Z : ProjPoint ℝ}
    (hZπ : Z ∈ coordPlane ℝ)
    (hZA : Z ≠ unitCircleVA) (hZC : Z ≠ unitCircleVC)
    (hZB : Z ≠ unitCircleVB) (hZD : Z ≠ unitCircleVD) :
    Z ∈ unitCircleSet ↔
      IsHarmonicPencil (coordPlane ℝ)
        (join (L := ProjLine ℝ) hZA) (join (L := ProjLine ℝ) hZC)
        (join (L := ProjLine ℝ) hZB) (join (L := ProjLine ℝ) hZD) := by
  constructor
  · rintro ⟨x, y, z, hv4, rfl, hcirc⟩
    have hz : z ≠ 0 := by
      intro hz0
      rw [hz0] at hcirc
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      apply hv4
      ext i
      fin_cases i <;> simp [hx0, hy0, hz0]
    have hZv : (![x / z, y / z, 1] : Fin 3 → ℝ) ≠ 0 := fin3_vec_ne_zero_of_two one_ne_zero
    have hZ_eq : Projectivization.mk ℝ ![x, y, z, 0] hv4 =
        coordPlanePoint (Projectivization.mk ℝ ![x / z, y / z, 1] hZv) := by
      simp only [coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ hv4 _).mpr ⟨z, ?_⟩
      ext i
      fin_cases i <;> simp [div_eq_mul_inv, mul_left_comm, hz]
    have hZA' : coordPlanePoint (Projectivization.mk ℝ ![x / z, y / z, 1] hZv) ≠ unitCircleVA :=
      hZ_eq ▸ hZA
    have hZC' : coordPlanePoint (Projectivization.mk ℝ ![x / z, y / z, 1] hZv) ≠ unitCircleVC :=
      hZ_eq ▸ hZC
    have hZB' : coordPlanePoint (Projectivization.mk ℝ ![x / z, y / z, 1] hZv) ≠ unitCircleVB :=
      hZ_eq ▸ hZB
    have hZD' : coordPlanePoint (Projectivization.mk ℝ ![x / z, y / z, 1] hZv) ≠ unitCircleVD :=
      hZ_eq ▸ hZD
    have hcirc' : (x / z) ^ 2 + (y / z) ^ 2 = 1 := by
      have hdiv : (x / z) ^ 2 + (y / z) ^ 2 = (x ^ 2 + y ^ 2) / z ^ 2 := by ring
      rw [hdiv, hcirc, div_self (pow_ne_zero 2 hz)]
    have hpencil := unitCircle_harmonicPencil_of_circle hcirc' hZA' hZC' hZB' hZD'
    revert hZA hZC hZB hZD
    rw [hZ_eq]
    intro _ _ _ _
    exact hpencil
  · intro hpencil
    obtain ⟨p, rfl⟩ := mem_coordPlane_real_iff_exists_coordPlanePoint.mp hZπ
    induction p using Projectivization.ind with | h v hv =>
    let x := v 0
    let y := v 1
    let z := v 2
    have hv_eq : v = ![x, y, z] := by
      ext i
      fin_cases i <;> rfl
    have hv' : (![x, y, z] : Fin 3 → ℝ) ≠ 0 := hv_eq ▸ hv
    have hp_eq : coordPlanePoint (Projectivization.mk ℝ v hv) =
        coordPlanePoint (Projectivization.mk ℝ ![x, y, z] hv') := by
      congr 1
      exact (Projectivization.mk_eq_mk_iff' ℝ v ![x, y, z] hv hv').mpr
        ⟨1, by rw [one_smul]; exact hv_eq.symm⟩
    revert hZA hZC hZB hZD hpencil
    rw [hp_eq]
    intro hZA hZC hZB hZD hpencil
    let Z := coordPlanePoint (Projectivization.mk ℝ ![x, y, z] hv')
    let L₀ := join (L := ProjLine ℝ) unitCircleQuadrangle.vA_ne_vB
    have hL₀π : LineInPlane L₀ (coordPlane ℝ) := unitCircleQuadrangle.diagAB_in_plane
    have hy : y ≠ 0 := by
      intro hy0
      have hZL₀ : Z ∈ L₀ := by
        refine coordPlanePoint_mem_join_of_linComb unitCircleQuadrangle.vA_ne_vB
          ((x + z) / 2) ((-x + z) / 2) ?_ ?_ ?_
        · ring
        · rw [hy0]; ring
        · ring
      have hlAB_eq : join (L := ProjLine ℝ) hZA = join (L := ProjLine ℝ) hZB :=
        (join_eq_of_mem hZA hZL₀ (mem_join_left unitCircleQuadrangle.vA_ne_vB)).trans
          (join_eq_of_mem hZB hZL₀ (mem_join_right unitCircleQuadrangle.vA_ne_vB)).symm
      exact hpencil.2.2.2.2.1 hlAB_eq
    have hZ_not_L₀ : Z ∉ L₀ := by
      intro hZL₀
      dsimp only [L₀] at hZL₀
      rw [join_eq_projLineOfPoints unitCircleQuadrangle.vA_ne_vB, mem_projLineOfPoints_iff] at hZL₀
      simp only [unitCircleQuadrangle_vA, unitCircleQuadrangle_vB, unitCircleVA, unitCircleVB,
        Z, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val] at hZL₀
      rw [← Projectivization.Subspace.mem_submodule_iff _ _,
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk] at hZL₀
      obtain ⟨v_l, hvl, v_r, hvr, heq⟩ := Submodule.mem_sup.mp hZL₀
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hvl
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvr
      have h1 := congr_fun heq 1
      simp at h1
      exact hy h1.symm
    have hcut := cut_harmonicPencil hpencil hL₀π
      (mem_join_left hZA) (mem_join_left hZC) (mem_join_left hZB) (mem_join_left hZD) hZ_not_L₀
    have hA_eq :
        meetPoint
          (fun h : L₀ = join (L := ProjLine ℝ) hZA ↦ hZ_not_L₀ (by rw [h]; exact mem_join_left hZA))
          (Plane.lines_meet hL₀π hpencil.1) = unitCircleVA :=
      meetPoint_eq_of_mem _ _ (mem_join_left unitCircleQuadrangle.vA_ne_vB) (mem_join_right hZA)
    have hB_eq :
        meetPoint
          (fun h : L₀ = join (L := ProjLine ℝ) hZB ↦ hZ_not_L₀ (by rw [h]; exact mem_join_left hZB))
          (Plane.lines_meet hL₀π hpencil.2.2.1) = unitCircleVB :=
      meetPoint_eq_of_mem _ _ (mem_join_right unitCircleQuadrangle.vA_ne_vB) (mem_join_right hZB)
    have hPC_v : (![x, 0, z - y] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have hx0 : x = 0 := congr_fun h0 0
      have hzy0 : z - y = 0 := congr_fun h0 2
      apply hZC
      exact (coordPlanePoint_mk_eq_mk_iff hv' _).mpr ⟨y, by simp [hx0], by simp, by linarith⟩
    let P_C := coordPlanePoint (Projectivization.mk ℝ ![x, 0, z - y] hPC_v)
    have hPC_L₀ : P_C ∈ L₀ :=
      coordPlanePoint_mem_join_of_linComb unitCircleQuadrangle.vA_ne_vB
        ((x + (z - y)) / 2) ((-x + (z - y)) / 2) (by ring) (by ring) (by ring)
    have hPC_lC : P_C ∈ join (L := ProjLine ℝ) hZC :=
      coordPlanePoint_mem_join_of_linComb hZC 1 (-y) (by ring) (by ring) (by ring)
    have hC_eq :
        meetPoint
          (fun h : L₀ = join (L := ProjLine ℝ) hZC ↦ hZ_not_L₀ (by rw [h]; exact mem_join_left hZC))
          (Plane.lines_meet hL₀π hpencil.2.1) = P_C :=
      meetPoint_eq_of_mem _ _ hPC_L₀ hPC_lC
    have hPD_v : (![x, 0, z + y] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have hx0 : x = 0 := congr_fun h0 0
      have hzy0 : z + y = 0 := congr_fun h0 2
      apply hZD
      exact (coordPlanePoint_mk_eq_mk_iff hv' _).mpr ⟨-y, by simp [hx0], by simp, by linarith⟩
    let P_D := coordPlanePoint (Projectivization.mk ℝ ![x, 0, z + y] hPD_v)
    have hPD_L₀ : P_D ∈ L₀ :=
      coordPlanePoint_mem_join_of_linComb unitCircleQuadrangle.vA_ne_vB
        ((x + (z + y)) / 2) ((-x + (z + y)) / 2) (by ring) (by ring) (by ring)
    have hPD_lD : P_D ∈ join (L := ProjLine ℝ) hZD :=
      coordPlanePoint_mem_join_of_linComb hZD 1 y (by ring) (by ring) (by ring)
    have hD_eq :
        meetPoint
          (fun h : L₀ = join (L := ProjLine ℝ) hZD ↦ hZ_not_L₀ (by rw [h]; exact mem_join_left hZD))
          (Plane.lines_meet hL₀π hpencil.2.2.2.1) = P_D :=
      meetPoint_eq_of_mem _ _ hPD_L₀ hPD_lD
    rw [hA_eq, hB_eq, hC_eq, hD_eq] at hcut
    let u : Fin 4 → ℝ := ![1, 0, 1, 0]
    let w : Fin 4 → ℝ := ![-1, 0, 1, 0]
    have hu : u ≠ 0 := fin4_vec_ne_zero_of_zero one_ne_zero
    have hw : w ≠ 0 := fin4_vec_ne_zero_of_zero (neg_ne_zero.mpr one_ne_zero)
    have hlin_uw : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0 := by
      intro a b hcomb
      have h0 : a + -b = 0 := by simpa [u, w] using congr_fun hcomb 0
      have h2 : a + b = 0 := by simpa [u, w] using congr_fun hcomb 2
      exact ⟨by linarith, by linarith⟩
    have hlCA_ne : join (L := ProjLine ℝ) hZC ≠ join (L := ProjLine ℝ) hZA := by
      rcases hpencil.2.2.2.2.2.2 with ⟨hca, hda⟩ | ⟨hcb, hdb⟩ | ⟨hca, _, _, _, _⟩
      · exact absurd ⟨join (L := ProjLine ℝ) hZA, mem_join_right (L := ProjLine ℝ) hZA,
          by rw [← hca]; exact mem_join_right (L := ProjLine ℝ) hZC,
          by rw [← hda]; exact mem_join_right (L := ProjLine ℝ) hZD⟩ unitCircle_generalPosition.2.1
      · exact absurd ⟨join (L := ProjLine ℝ) hZB,
          by rw [← hcb]; exact mem_join_right (L := ProjLine ℝ) hZC,
          mem_join_right (L := ProjLine ℝ) hZB,
          by rw [← hdb]; exact mem_join_right (L := ProjLine ℝ) hZD⟩
          unitCircle_generalPosition.2.2.2
      · exact hca
    have hlCB_ne : join (L := ProjLine ℝ) hZC ≠ join (L := ProjLine ℝ) hZB := by
      rcases hpencil.2.2.2.2.2.2 with ⟨hca, hda⟩ | ⟨hcb, hdb⟩ | ⟨_, hcb, _, _, _⟩
      · exact absurd ⟨join (L := ProjLine ℝ) hZA, mem_join_right (L := ProjLine ℝ) hZA,
          by rw [← hca]; exact mem_join_right (L := ProjLine ℝ) hZC,
          by rw [← hda]; exact mem_join_right (L := ProjLine ℝ) hZD⟩ unitCircle_generalPosition.2.1
      · exact absurd ⟨join (L := ProjLine ℝ) hZB,
          by rw [← hcb]; exact mem_join_right (L := ProjLine ℝ) hZC,
          mem_join_right (L := ProjLine ℝ) hZB,
          by rw [← hdb]; exact mem_join_right (L := ProjLine ℝ) hZD⟩
          unitCircle_generalPosition.2.2.2
      · exact hcb
    let α : ℝ := (x + (z - y)) / 2
    let β : ℝ := (-x + (z - y)) / 2
    have hα : α ≠ 0 := by
      intro hα0
      have hxz : z - y = -x := by dsimp [α] at hα0; linarith
      have hPC_B : P_C = unitCircleVB :=
        (coordPlanePoint_mk_eq_mk_iff hPC_v _).mpr ⟨-x, by ring, by ring, by rw [hxz]; ring⟩
      have hVB_lC : unitCircleVB ∈ join (L := ProjLine ℝ) hZC := hPC_B ▸ hPC_lC
      exact hlCB_ne (join_eq_of_mem hZB (mem_join_left hZC) hVB_lC).symm
    have hβ : β ≠ 0 := by
      intro hβ0
      have hxz : z - y = x := by dsimp [β] at hβ0; linarith
      have hPC_A : P_C = unitCircleVA :=
        (coordPlanePoint_mk_eq_mk_iff hPC_v _).mpr ⟨x, by ring, by ring, by rw [hxz]; ring⟩
      have hVA_lC : unitCircleVA ∈ join (L := ProjLine ℝ) hZC := hPC_A ▸ hPC_lC
      exact hlCA_ne (join_eq_of_mem hZA (mem_join_left hZC) hVA_lC).symm
    have hαu : α • u ≠ 0 := smul_ne_zero hα hu
    have hβw : β • w ≠ 0 := smul_ne_zero hβ hw
    have hlin_αβ : ∀ a b : ℝ, a • (α • u) + b • (β • w) = 0 → a = 0 ∧ b = 0 := by
      intro a b hcomb
      have hcomb' : (a * α) • u + (b * β) • w = 0 := by
        calc (a * α) • u + (b * β) • w = a • (α • u) + b • (β • w) := by module
        _ = 0 := hcomb
      obtain ⟨haα, hbβ⟩ := hlin_uw (a * α) (b * β) hcomb'
      exact ⟨(mul_eq_zero.mp haα).resolve_right hα, (mul_eq_zero.mp hbβ).resolve_right hβ⟩
    have hsum_vec : α • u + β • w = ![x, 0, z - y, 0] := by
      ext i
      fin_cases i <;> simp [α, β, u, w] <;> ring
    have hsub_vec : α • u - β • w = ![z - y, 0, x, 0] := by
      ext i
      fin_cases i <;> simp [α, β, u, w] <;> ring
    have hsum_ne : α • u + β • w ≠ 0 := by
      rw [hsum_vec]
      intro h0
      apply hPC_v
      ext i; fin_cases i
      · exact congr_fun h0 0
      · exact congr_fun h0 1
      · exact congr_fun h0 2
    have hsub_ne : α • u - β • w ≠ 0 := by
      intro h0
      have hcomb : (1 : ℝ) • (α • u) + (-1 : ℝ) • (β • w) = 0 := by
        calc (1 : ℝ) • (α • u) + (-1 : ℝ) • (β • w) = α • u - β • w := by module
        _ = 0 := h0
      exact one_ne_zero (hlin_αβ 1 (-1) hcomb).1
    have hharm_coord := isHarmonicSet_mk_add_sub hlin_αβ hαu hβw hsum_ne hsub_ne
    have hmk_A : Projectivization.mk ℝ (α • u) hαu = unitCircleVA := by
      simp only [unitCircleVA, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
      refine (Projectivization.mk_eq_mk_iff' ℝ (α • u) ![1, 0, 1, 0] hαu _).mpr ⟨α, ?_⟩
      rfl
    have hmk_B : Projectivization.mk ℝ (β • w) hβw = unitCircleVB := by
      simp only [unitCircleVB, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
      refine (Projectivization.mk_eq_mk_iff' ℝ (β • w) ![-1, 0, 1, 0] hβw _).mpr ⟨β, ?_⟩
      rfl
    have hmk_C : Projectivization.mk ℝ (α • u + β • w) hsum_ne = P_C := by
      simp only [P_C, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val]
      refine (Projectivization.mk_eq_mk_iff' ℝ (α • u + β • w) ![x, 0, z - y, 0] hsum_ne _).mpr
        ⟨1, by rw [one_smul]; exact hsum_vec.symm⟩
    rw [hmk_A, hmk_B, hmk_C] at hharm_coord
    have hPD_eq : P_D = Projectivization.mk ℝ (α • u - β • w) hsub_ne :=
      harmonicSet_unique hcut hharm_coord
    simp only [P_D, coordPlanePoint_mk, coordPlaneMap_apply, Matrix.cons_val] at hPD_eq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ ![x, 0, z + y, 0] (α • u - β • w)
      _ hsub_ne).mp hPD_eq
    rw [hsub_vec] at hc
    have hx_eq : x = c * (z - y) := (by simpa using congr_fun hc 0 : c * (z - y) = x).symm
    have hz_eq : z + y = c * x := (by simpa using congr_fun hc 2 : c * x = z + y).symm
    have hcirc : x ^ 2 + y ^ 2 = z ^ 2 := by
      have h1 : x ^ 2 = (z + y) * (z - y) := by
        calc x ^ 2 = x * x := by ring
        _ = (c * (z - y)) * x := by rw [hx_eq]
        _ = (c * x) * (z - y) := by ring
        _ = (z + y) * (z - y) := by rw [← hz_eq]
      linarith
    exact coordPlanePoint_mk_mem_unitCircleSet hv' hcirc

end UnitCircleHarmonicCurve

end Papers.arxiv_2410_16667
