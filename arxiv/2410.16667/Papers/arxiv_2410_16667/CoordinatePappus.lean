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

public import Papers.arxiv_2410_16667.Models

import Mathlib.Tactic.NoncommRing

/-!
# Coordinate Pappus Configuration over Division Rings

This module embeds `ℙ D (Fin 3 → D)` into the coordinate hyperplane `x₃ = 0` of `ProjPoint D`
and proves that the canonical coordinate Pappus points are collinear if and only if the parameters
`a, b ∈ D` commute (`coordPappus_collinear_iff_comm`), formalizing Section 6 of Abreu and Bracho
(`arXiv:2410.16667v1`, lines 516–518).

## Main declarations

- `Papers.«arxiv-2410.16667».coordPlaneMap`, `coordPlanePoint`, `coordPlane`,
  `pappusB₁_def`, `pappusB₂_def`, `pappusB₃_def`, `pappusA₁_def`, `pappusA₂_def`, `pappusA₃_def`,
  `coordPappus_isCollinear_iff_comm`, `coordPappus_collinear_iff_comm`
-/

public section

namespace Papers.arxiv_2410_16667

open scoped LinearAlgebra.Projectivization

section CoordinatePappusDivisionRing

/-- Linear embedding of `Fin 3 → D` into the coordinate hyperplane `x₃ = 0` of `Fin 4 → D`. -/
@[expose] def coordPlaneMap (D : Type*) [DivisionRing D] : (Fin 3 → D) →ₗ[D] (Fin 4 → D) where
  toFun v := ![v 0, v 1, v 2, 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Evaluation of `coordPlaneMap`. -/
@[simp] lemma coordPlaneMap_apply {D : Type*} [DivisionRing D] (v : Fin 3 → D) :
    coordPlaneMap D v = ![v 0, v 1, v 2, 0] := rfl

/-- Injectivity of `coordPlaneMap`. -/
lemma coordPlaneMap_injective (D : Type*) [DivisionRing D] :
    Function.Injective (coordPlaneMap D) := by
  intro v w h
  ext i
  fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 1
  · exact congr_fun h 2

/-- Projective embedding of `ℙ D (Fin 3 → D)` onto the coordinate plane `x₃ = 0` of
`ProjPoint D`. -/
@[expose] def coordPlanePoint {D : Type*} [DivisionRing D] : ℙ D (Fin 3 → D) → ProjPoint D :=
  Projectivization.map (coordPlaneMap D) (coordPlaneMap_injective D)

/-- Action of `coordPlanePoint` on homogeneous coordinates. -/
@[simp] lemma coordPlanePoint_mk {D : Type*} [DivisionRing D] (v : Fin 3 → D) (hv : v ≠ 0) :
    coordPlanePoint (Projectivization.mk D v hv) =
      Projectivization.mk D (coordPlaneMap D v)
        (map_zero (coordPlaneMap D) ▸ (coordPlaneMap_injective D).ne hv) :=
  Projectivization.map_mk _ _ v hv

/-- Injectivity of `coordPlanePoint`. -/
lemma coordPlanePoint_injective (D : Type*) [DivisionRing D] :
    Function.Injective (coordPlanePoint (D := D)) :=
  Projectivization.map_injective (coordPlaneMap D) (coordPlaneMap_injective D)

private lemma fin3_vec_ne_zero_of_zero {D : Type*} [DivisionRing D] {x y z : D} (hx : x ≠ 0) :
    (![x, y, z] : Fin 3 → D) ≠ 0 := by
  intro h
  exact hx (congr_fun h 0)

private lemma fin3_vec_ne_zero_of_one {D : Type*} [DivisionRing D] {x y z : D} (hy : y ≠ 0) :
    (![x, y, z] : Fin 3 → D) ≠ 0 := by
  intro h
  exact hy (congr_fun h 1)

private lemma fin4_vec_ne_zero_of_zero {D : Type*} [DivisionRing D] {x y z w : D} (hx : x ≠ 0) :
    (![x, y, z, w] : Fin 4 → D) ≠ 0 := by
  intro h
  exact hx (congr_fun h 0)

private lemma fin4_vec_ne_zero_of_one {D : Type*} [DivisionRing D] {x y z w : D} (hy : y ≠ 0) :
    (![x, y, z, w] : Fin 4 → D) ≠ 0 := by
  intro h
  exact hy (congr_fun h 1)

/-- Base coordinate line `x₁ = x₃ = 0` in `ProjPoint D`. -/
noncomputable def coordPlaneLine (D : Type*) [DivisionRing D] : ProjLine D :=
  let e₀ : ProjPoint D := Projectivization.mk D ![1, 0, 0, 0] (fin4_vec_ne_zero_of_zero one_ne_zero)
  let e₂ : ProjPoint D := Projectivization.mk D ![0, 0, 1, 0]
    (by intro h; exact one_ne_zero (congr_fun h 2))
  have h02 : e₀ ≠ e₂ := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ _ _).mp h
    have h0 := congr_fun hc 0
    simp at h0
  join (L := ProjLine D) h02

/-- Coordinate apex `[0, 1, 0, 0]` off `coordPlaneLine D` in `ProjPoint D`. -/
def coordPlaneApex (D : Type*) [DivisionRing D] : ProjPoint D :=
  Projectivization.mk D ![0, 1, 0, 0] (fin4_vec_ne_zero_of_one one_ne_zero)

private lemma coordPlaneApex_not_mem (D : Type*) [DivisionRing D] :
    coordPlaneApex D ∉ coordPlaneLine D := by
  dsimp only [coordPlaneLine, coordPlaneApex]
  rw [join_eq_projLineOfPoints, mem_projLineOfPoints_iff,
    ← Projectivization.Subspace.mem_submodule_iff _ (fin4_vec_ne_zero_of_one one_ne_zero),
    Projectivization.submodule_joinLine, Projectivization.submodule_mk,
    Projectivization.submodule_mk]
  intro hmem
  obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h1 := congr_fun heq 1
  simp at h1

/-- The canonical coordinate plane `x₃ = 0` in `ProjPoint D`, spanned by the line
`x₁ = x₃ = 0` and the point `[0, 1, 0, 0]`. -/
noncomputable def coordPlane (D : Type*) [DivisionRing D] : Plane (ProjPoint D) (ProjLine D) :=
  planeOfLinePoint (coordPlaneLine D) (coordPlaneApex_not_mem D)

/-- Every point of `ℙ D (Fin 3 → D)` embeds into `coordPlane D` (`x₃ = 0`). -/
lemma coordPlanePoint_mem_coordPlane {D : Type*} [DivisionRing D] (p : ℙ D (Fin 3 → D)) :
    coordPlanePoint p ∈ coordPlane D := by
  change coordPlanePoint p ∈ planeCarrier (coordPlaneLine D) (coordPlaneApex D)
  induction p using Projectivization.ind with | h v hv =>
  have hv' : (![v 0, v 1, v 2, 0] : Fin 4 → D) ≠ 0 :=
    map_zero (coordPlaneMap D) ▸ (coordPlaneMap_injective D).ne hv
  simp only [coordPlanePoint_mk, coordPlaneMap_apply]
  by_cases hv1 : v 1 = 0
  · refine Or.inl ?_
    dsimp only [coordPlaneLine]
    rw [join_eq_projLineOfPoints, mem_projLineOfPoints_iff,
      ← Projectivization.Subspace.mem_submodule_iff _ hv',
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![v 0, v 1, v 2, 0] : Fin 4 → D) =
        v 0 • ![1, 0, 0, 0] + v 2 • ![0, 0, 1, 0] := by
      ext i; fin_cases i <;> simp [hv1]
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨v 2, rfl⟩)
  · by_cases h02z : (![v 0, 0, v 2, 0] : Fin 4 → D) = 0
    · have hv0 : v 0 = 0 := congr_fun h02z 0
      have hv2 : v 2 = 0 := congr_fun h02z 2
      have hpeq : Projectivization.mk D ![v 0, v 1, v 2, 0] hv' = coordPlaneApex D := by
        refine (Projectivization.mk_eq_mk_iff' D _ _ hv'
          (fin4_vec_ne_zero_of_one one_ne_zero)).mpr ⟨v 1, ?_⟩
        ext i; fin_cases i <;> simp [hv0, hv2]
      rw [hpeq]
      exact mem_planeCarrier_self (coordPlaneApex_not_mem D)
    · let y := Projectivization.mk D ![v 0, 0, v 2, 0] h02z
      have hyl : y ∈ coordPlaneLine D := by
        dsimp only [coordPlaneLine]
        rw [join_eq_projLineOfPoints, mem_projLineOfPoints_iff,
          ← Projectivization.Subspace.mem_submodule_iff _ h02z,
          Projectivization.submodule_joinLine, Projectivization.submodule_mk,
          Projectivization.submodule_mk]
        have hvec : (![v 0, 0, v 2, 0] : Fin 4 → D) =
            v 0 • ![1, 0, 0, 0] + v 2 • ![0, 0, 1, 0] := by
          ext i; fin_cases i <;> simp
        rw [hvec]
        exact Submodule.add_mem_sup
          (Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩)
          (Submodule.mem_span_singleton.mpr ⟨v 2, rfl⟩)
      have hye₁ : y ≠ coordPlaneApex D := fun h ↦ coordPlaneApex_not_mem D (h ▸ hyl)
      refine Or.inr ⟨y, hyl, hye₁, ?_⟩
      rw [join_eq_projLineOfPoints hye₁, mem_projLineOfPoints_iff,
        ← Projectivization.Subspace.mem_submodule_iff _ hv',
        Projectivization.submodule_joinLine]
      dsimp only [y, coordPlaneApex]
      rw [Projectivization.submodule_mk, Projectivization.submodule_mk]
      have hvec : (![v 0, v 1, v 2, 0] : Fin 4 → D) =
          (1 : D) • ![v 0, 0, v 2, 0] + v 1 • ![0, 1, 0, 0] := by
        ext i; fin_cases i <;> simp
      rw [hvec]
      exact Submodule.add_mem_sup
        (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
        (Submodule.mem_span_singleton.mpr ⟨v 1, rfl⟩)

/-- First point `B₁ = [1, 0, 0]` on `a₀` in the coordinate Pappus configuration. -/
@[expose] def pappusB₁ (D : Type*) [DivisionRing D] : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![1, 0, 0] (fun h ↦ one_ne_zero (congr_fun h 0))

/-- Definitional unfolding of `pappusB₁`. -/
lemma pappusB₁_def (D : Type*) [DivisionRing D] :
    pappusB₁ D = Projectivization.mk D ![1, 0, 0] (fun h ↦ one_ne_zero (congr_fun h 0)) := rfl

/-- Second point `B₂ = [1, 0, 1]` on `a₀` in the coordinate Pappus configuration. -/
@[expose] def pappusB₂ (D : Type*) [DivisionRing D] : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![1, 0, 1] (fun h ↦ one_ne_zero (congr_fun h 0))

/-- Definitional unfolding of `pappusB₂`. -/
lemma pappusB₂_def (D : Type*) [DivisionRing D] :
    pappusB₂ D = Projectivization.mk D ![1, 0, 1] (fun h ↦ one_ne_zero (congr_fun h 0)) := rfl

/-- Third point `B₃(a) = [1, 0, a]` on `a₀` in the coordinate Pappus configuration. -/
@[expose] def pappusB₃ {D : Type*} [DivisionRing D] (a : D) : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![1, 0, a] (fun h ↦ one_ne_zero (congr_fun h 0))

/-- Definitional unfolding of `pappusB₃`. -/
lemma pappusB₃_def {D : Type*} [DivisionRing D] (a : D) :
    pappusB₃ a = Projectivization.mk D ![1, 0, a] (fun h ↦ one_ne_zero (congr_fun h 0)) := rfl

/-- First point `A₁ = [0, 1, 0]` on `b₀` in the coordinate Pappus configuration. -/
@[expose] def pappusA₁ (D : Type*) [DivisionRing D] : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![0, 1, 0] (fun h ↦ one_ne_zero (congr_fun h 1))

/-- Definitional unfolding of `pappusA₁`. -/
lemma pappusA₁_def (D : Type*) [DivisionRing D] :
    pappusA₁ D = Projectivization.mk D ![0, 1, 0] (fun h ↦ one_ne_zero (congr_fun h 1)) := rfl

/-- Second point `A₂ = [0, 1, 1]` on `b₀` in the coordinate Pappus configuration. -/
@[expose] def pappusA₂ (D : Type*) [DivisionRing D] : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![0, 1, 1] (fun h ↦ one_ne_zero (congr_fun h 1))

/-- Definitional unfolding of `pappusA₂`. -/
lemma pappusA₂_def (D : Type*) [DivisionRing D] :
    pappusA₂ D = Projectivization.mk D ![0, 1, 1] (fun h ↦ one_ne_zero (congr_fun h 1)) := rfl

/-- Third point `A₃(b) = [0, 1, b]` on `b₀` in the coordinate Pappus configuration. -/
@[expose] def pappusA₃ {D : Type*} [DivisionRing D] (b : D) : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![0, 1, b] (fun h ↦ one_ne_zero (congr_fun h 1))

/-- Definitional unfolding of `pappusA₃`. -/
lemma pappusA₃_def {D : Type*} [DivisionRing D] (b : D) :
    pappusA₃ b = Projectivization.mk D ![0, 1, b] (fun h ↦ one_ne_zero (congr_fun h 1)) := rfl

/-- First Pappus intersection point `P₁ = (A₂ ∨ B₃(a)) ∧ (A₃(b) ∨ B₂)` in `ℙ D (Fin 3 → D)`
(`b ≠ 1`). -/
@[expose] def pappusP₁ {D : Type*} [DivisionRing D] (a b : D) : ℙ D (Fin 3 → D) :=
  let α : D := (1 - a) * (1 - b)⁻¹
  Projectivization.mk D ![1, α, α + a] (fun h ↦ one_ne_zero (congr_fun h 0))

/-- Second Pappus intersection point `P₂ = (A₃(b) ∨ B₁) ∧ (A₁ ∨ B₃(a))` in `ℙ D (Fin 3 → D)`
(`b ≠ 0`). -/
@[expose] def pappusP₂ {D : Type*} [DivisionRing D] (a b : D) : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![1, a * b⁻¹, a] (fun h ↦ one_ne_zero (congr_fun h 0))

/-- Third Pappus intersection point `P₃ = (A₁ ∨ B₂) ∧ (A₂ ∨ B₁) = [1, 1, 1]` in
`ℙ D (Fin 3 → D)`. -/
@[expose] def pappusP₃ (D : Type*) [DivisionRing D] : ℙ D (Fin 3 → D) :=
  Projectivization.mk D ![1, 1, 1] (fun h ↦ one_ne_zero (congr_fun h 0))

/-- `pappusP₁ a b` lies on both cross-joins `A₂ ∨ B₃(a)` and `A₃(b) ∨ B₂` whenever `b ≠ 1`. -/
lemma pappusP₁_mem_joinLines {D : Type*} [DivisionRing D] {a b : D} (hb1 : b ≠ 1) :
    pappusP₁ a b ∈ Projectivization.joinLine (pappusA₂ D) (pappusB₃ a) ∧
      pappusP₁ a b ∈ Projectivization.joinLine (pappusA₃ b) (pappusB₂ D) := by
  let α : D := (1 - a) * (1 - b)⁻¹
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hα_rel : α * b + 1 = α + a := by
    have hmul : α * (1 - b) = 1 - a := inv_mul_cancel_right₀ h1b (1 - a)
    have hsub : α - α * b = 1 - a := by simpa only [mul_sub, mul_one] using hmul
    calc α * b + 1 = α - (α - α * b) + 1 := by abel
    _ = α - (1 - a) + 1 := by rw [hsub]
    _ = α + a := by abel
  refine ⟨?_, ?_⟩
  · dsimp only [pappusP₁, pappusA₂, pappusB₃]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, α, α + a] : Fin 3 → D) = α • ![0, 1, 1] + (1 : D) • ![1, 0, a] := by
      ext i; fin_cases i <;> simp [α]
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  · dsimp only [pappusP₁, pappusA₃, pappusB₂]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, α, α + a] : Fin 3 → D) = α • ![0, 1, b] + (1 : D) • ![1, 0, 1] := by
      ext i; fin_cases i <;> simp [α, hα_rel]
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨α, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)

/-- `pappusP₂ a b` lies on both cross-joins `A₃(b) ∨ B₁` and `A₁ ∨ B₃(a)` whenever `b ≠ 0`. -/
lemma pappusP₂_mem_joinLines {D : Type*} [DivisionRing D] {a b : D} (hb0 : b ≠ 0) :
    pappusP₂ a b ∈ Projectivization.joinLine (pappusA₃ b) (pappusB₁ D) ∧
      pappusP₂ a b ∈ Projectivization.joinLine (pappusA₁ D) (pappusB₃ a) := by
  refine ⟨?_, ?_⟩
  · dsimp only [pappusP₂, pappusA₃, pappusB₁]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, a * b⁻¹, a] : Fin 3 → D) =
        (a * b⁻¹) • ![0, 1, b] + (1 : D) • ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [inv_mul_cancel_right₀ hb0]
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨a * b⁻¹, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  · dsimp only [pappusP₂, pappusA₁, pappusB₃]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, a * b⁻¹, a] : Fin 3 → D) =
        (a * b⁻¹) • ![0, 1, 0] + (1 : D) • ![1, 0, a] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨a * b⁻¹, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)

/-- `pappusP₃ D` lies on both cross-joins `A₁ ∨ B₂` and `A₂ ∨ B₁`. -/
lemma pappusP₃_mem_joinLines (D : Type*) [DivisionRing D] :
    pappusP₃ D ∈ Projectivization.joinLine (pappusA₁ D) (pappusB₂ D) ∧
      pappusP₃ D ∈ Projectivization.joinLine (pappusA₂ D) (pappusB₁ D) := by
  refine ⟨?_, ?_⟩
  · dsimp only [pappusP₃, pappusA₁, pappusB₂]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, 1, 1] : Fin 3 → D) = (1 : D) • ![0, 1, 0] + (1 : D) • ![1, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
  · dsimp only [pappusP₃, pappusA₂, pappusB₁]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, 1, 1] : Fin 3 → D) = (1 : D) • ![0, 1, 1] + (1 : D) • ![1, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨1, rfl⟩)

private lemma coordPappus_eqs_iff_comm {D : Type*} [DivisionRing D] {a b : D}
    (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    (∃ s t : D,
      s + t = 1 ∧
      s + t * (a * b⁻¹) = (1 - a) * (1 - b)⁻¹ ∧
      s + t * a = (1 - a) * (1 - b)⁻¹ + a) ↔
    a * b = b * a := by
  let u : D := 1 - a
  let v : D := 1 - b
  have hu : u ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hb1.symm
  have hbv : v⁻¹ - 1 = b * v⁻¹ := by
    calc v⁻¹ - 1 = (1 - v) * v⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ hv]
    _ = b * v⁻¹ := by rw [sub_sub_cancel]
  constructor
  · rintro ⟨s, t, h1, h2, h3⟩
    have hs : s = 1 - t := eq_sub_of_add_eq h1
    have ht_u : -t * u = u * (b * v⁻¹) := by
      have h3' : (1 - t) + t * a = u * v⁻¹ + a := hs ▸ h3
      calc -t * u = ((1 - t) + t * a) - a - u := by simp only [u]; noncomm_ring
      _ = u * v⁻¹ - u := by rw [h3', add_sub_cancel_right]
      _ = u * (v⁻¹ - 1) := by noncomm_ring
      _ = u * (b * v⁻¹) := by rw [hbv]
    have hnt : -t = u * (b * v⁻¹) * u⁻¹ := by
      rw [← ht_u, mul_inv_cancel_right₀ hu]
    have h1_alpha : 1 - u * v⁻¹ = (-t) * ((a - b) * b⁻¹) := by
      have h2' : (1 - t) + t * (a * b⁻¹) = u * v⁻¹ := hs ▸ h2
      have hab_b : a * b⁻¹ - 1 = (a - b) * b⁻¹ := by
        calc a * b⁻¹ - 1 = a * b⁻¹ - b * b⁻¹ := by rw [mul_inv_cancel₀ hb0]
        _ = (a - b) * b⁻¹ := by rw [sub_mul]
      calc 1 - u * v⁻¹ = 1 - ((1 - t) + t * (a * b⁻¹)) := by rw [h2']
      _ = (-t) * (a * b⁻¹ - 1) := by noncomm_ring
      _ = (-t) * ((a - b) * b⁻¹) := by rw [hab_b]
    have h1_alpha_lhs : 1 - u * v⁻¹ = (v - u) * v⁻¹ := by
      calc 1 - u * v⁻¹ = v * v⁻¹ - u * v⁻¹ := by rw [mul_inv_cancel₀ hv]
      _ = (v - u) * v⁻¹ := by noncomm_ring
    have hkey : (v - u) * v⁻¹ = u * (b * v⁻¹) * u⁻¹ * ((v - u) * b⁻¹) := by
      have hvu : a - b = v - u := by simp only [u, v]; noncomm_ring
      rw [← h1_alpha_lhs, h1_alpha, hnt, hvu]
    have hkey2 : (u⁻¹ * v - 1) * (v⁻¹ - 1) = (v⁻¹ - 1) * (u⁻¹ * v - 1) := by
      have hu_vu : u⁻¹ * (v - u) = u⁻¹ * v - 1 := by
        calc u⁻¹ * (v - u) = u⁻¹ * v - u⁻¹ * u := by noncomm_ring
        _ = u⁻¹ * v - 1 := by rw [inv_mul_cancel₀ hu]
      have h_lhs : u⁻¹ * ((v - u) * v⁻¹) * b = (u⁻¹ * v - 1) * (v⁻¹ - 1) := by
        calc u⁻¹ * ((v - u) * v⁻¹) * b = (u⁻¹ * (v - u)) * (v⁻¹ * b) := by noncomm_ring
        _ = (u⁻¹ * v - 1) * (v⁻¹ * (1 - v)) := by
          rw [hu_vu, show b = 1 - v from (sub_sub_cancel 1 b).symm]
        _ = (u⁻¹ * v - 1) * (v⁻¹ - 1) := by
          congr 1
          calc v⁻¹ * (1 - v) = v⁻¹ - v⁻¹ * v := by noncomm_ring
          _ = v⁻¹ - 1 := by rw [inv_mul_cancel₀ hv]
      have h_rhs : u⁻¹ * (u * (b * v⁻¹) * u⁻¹ * ((v - u) * b⁻¹)) * b =
          (v⁻¹ - 1) * (u⁻¹ * v - 1) := by
        calc u⁻¹ * (u * (b * v⁻¹) * u⁻¹ * ((v - u) * b⁻¹)) * b
            = (u⁻¹ * u) * (b * v⁻¹) * (u⁻¹ * (v - u)) * (b⁻¹ * b) := by noncomm_ring
        _ = 1 * (v⁻¹ - 1) * (u⁻¹ * v - 1) * 1 := by
          rw [inv_mul_cancel₀ hu, hbv, hu_vu, inv_mul_cancel₀ hb0]
        _ = (v⁻¹ - 1) * (u⁻¹ * v - 1) := by noncomm_ring
      rw [← h_lhs, ← h_rhs, hkey]
    have hinv_comm : v⁻¹ * u⁻¹ * v = u⁻¹ := by
      have h1 : (u⁻¹ * v - 1) * (v⁻¹ - 1) = u⁻¹ - u⁻¹ * v - v⁻¹ + 1 := by
        calc (u⁻¹ * v - 1) * (v⁻¹ - 1)
            = u⁻¹ * (v * v⁻¹) - u⁻¹ * v - v⁻¹ + 1 := by noncomm_ring
        _ = u⁻¹ * 1 - u⁻¹ * v - v⁻¹ + 1 := by rw [mul_inv_cancel₀ hv]
        _ = u⁻¹ - u⁻¹ * v - v⁻¹ + 1 := by noncomm_ring
      have h2 : (v⁻¹ - 1) * (u⁻¹ * v - 1) = v⁻¹ * u⁻¹ * v - u⁻¹ * v - v⁻¹ + 1 := by
        noncomm_ring
      have hexp : u⁻¹ - u⁻¹ * v - v⁻¹ + 1 = v⁻¹ * u⁻¹ * v - u⁻¹ * v - v⁻¹ + 1 :=
        h1.symm.trans (hkey2.trans h2)
      calc v⁻¹ * u⁻¹ * v = (v⁻¹ * u⁻¹ * v - u⁻¹ * v - v⁻¹ + 1) + v⁻¹ - 1 + u⁻¹ * v := by
            noncomm_ring
      _ = (u⁻¹ - u⁻¹ * v - v⁻¹ + 1) + v⁻¹ - 1 + u⁻¹ * v := by rw [← hexp]
      _ = u⁻¹ := by noncomm_ring
    have huv_comm : u * v = v * u := by
      have h1' : u⁻¹ * v = v * u⁻¹ := by
        calc u⁻¹ * v = (v * v⁻¹) * u⁻¹ * v := by rw [mul_inv_cancel₀ hv, one_mul]
        _ = v * (v⁻¹ * u⁻¹ * v) := by noncomm_ring
        _ = v * u⁻¹ := by rw [hinv_comm]
      calc u * v = u * (v * (u⁻¹ * u)) := by rw [inv_mul_cancel₀ hu, mul_one]
      _ = u * ((v * u⁻¹) * u) := by noncomm_ring
      _ = u * ((u⁻¹ * v) * u) := by rw [← h1']
      _ = (u * u⁻¹) * v * u := by noncomm_ring
      _ = v * u := by rw [mul_inv_cancel₀ hu, one_mul]
    calc a * b = 1 - u - v + u * v := by simp only [u, v]; noncomm_ring
    _ = 1 - u - v + v * u := by rw [huv_comm]
    _ = b * a := by simp only [u, v]; noncomm_ring
  · intro hab_comm
    let t : D := -(b * v⁻¹)
    refine ⟨1 - t, t, sub_add_cancel 1 t, ?_, ?_⟩
    · have hcomm_bv : Commute b v⁻¹ := by
        have hbv_comm : Commute b v := by
          simp only [Commute, SemiconjBy, v]
          calc b * (1 - b) = b - b * b := by noncomm_ring
          _ = (1 - b) * b := by noncomm_ring
        exact hbv_comm.inv_right₀
      have h_ab : (a - b) * b⁻¹ = a * b⁻¹ - 1 := by
        calc (a - b) * b⁻¹ = a * b⁻¹ - b * b⁻¹ := by rw [sub_mul]
        _ = a * b⁻¹ - 1 := by rw [mul_inv_cancel₀ hb0]
      have h_prod : (b * v⁻¹) * ((a - b) * b⁻¹) = (a - b) * v⁻¹ := by
        calc (b * v⁻¹) * ((a - b) * b⁻¹) = (v⁻¹ * b) * ((a - b) * b⁻¹) := by rw [hcomm_bv.eq]
        _ = v⁻¹ * (b * a - b * b) * b⁻¹ := by noncomm_ring
        _ = v⁻¹ * (a * b - b * b) * b⁻¹ := by rw [hab_comm]
        _ = v⁻¹ * (a - b) * (b * b⁻¹) := by noncomm_ring
        _ = v⁻¹ * (a - b) := by rw [mul_inv_cancel₀ hb0, mul_one]
        _ = (a - b) * v⁻¹ := by
          have hav_comm : Commute (a - b) v := by
            simp only [Commute, SemiconjBy, v]
            calc (a - b) * (1 - b) = a - a * b - b + b * b := by noncomm_ring
            _ = a - b * a - b + b * b := by rw [hab_comm]
            _ = (1 - b) * (a - b) := by noncomm_ring
          exact hav_comm.inv_right₀.symm
      calc (1 - t) + t * (a * b⁻¹) = 1 - (b * v⁻¹) * (a * b⁻¹ - 1) := by
            simp only [t]; noncomm_ring
      _ = 1 - (b * v⁻¹) * ((a - b) * b⁻¹) := by rw [h_ab]
      _ = 1 - (a - b) * v⁻¹ := by rw [h_prod]
      _ = v * v⁻¹ - (a - b) * v⁻¹ := by rw [mul_inv_cancel₀ hv]
      _ = (v - (a - b)) * v⁻¹ := by rw [← sub_mul]
      _ = u * v⁻¹ := by
        congr 1; simp only [u, v]; noncomm_ring
    · have hu_comm : Commute u (b * v⁻¹) := by
        have hub : Commute u b := by
          simp only [Commute, SemiconjBy, u]
          calc (1 - a) * b = b - a * b := by noncomm_ring
          _ = b - b * a := by rw [hab_comm]
          _ = b * (1 - a) := by noncomm_ring
        have huv_c : Commute u v := by
          simp only [Commute, SemiconjBy, u, v]
          calc (1 - a) * (1 - b) = 1 - a - b + a * b := by noncomm_ring
          _ = 1 - a - b + b * a := by rw [hab_comm]
          _ = (1 - b) * (1 - a) := by noncomm_ring
        exact hub.mul_right huv_c.inv_right₀
      calc (1 - t) + t * a = 1 + (b * v⁻¹) * u := by simp only [t, u]; noncomm_ring
      _ = 1 + u * (b * v⁻¹) := by rw [hu_comm.eq]
      _ = 1 + u * (v⁻¹ - 1) := by rw [hbv]
      _ = u * v⁻¹ + a := by simp only [u]; noncomm_ring

/-- In the projective plane `ℙ D (Fin 3 → D)` over any division ring `D`, the three Pappus
intersection points `pappusP₁ a b`, `pappusP₂ a b`, `pappusP₃ D` (`b ∉ {0, 1}`, `a ≠ 1`) are
collinear if and only if `a` and `b` commute (`a * b = b * a`). -/
theorem coordPappus_isCollinear_iff_comm {D : Type*} [DivisionRing D] {a b : D}
    (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    Projectivization.IsCollinear {pappusP₁ a b, pappusP₂ a b, pappusP₃ D} ↔ a * b = b * a := by
  have hp23 : pappusP₂ a b ≠ pappusP₃ D := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ _ _).mp h
    have h0 : c * 1 = 1 := congr_fun hc 0
    have h2 : c * 1 = a := congr_fun hc 2
    exact ha1 (h2.symm.trans h0)
  have hcol_iff : Projectivization.IsCollinear {pappusP₁ a b, pappusP₂ a b, pappusP₃ D} ↔
      pappusP₁ a b ∈ Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b) := by
    constructor
    · intro hcol
      rw [Projectivization.IsCollinear_iff] at hcol
      obtain ⟨M, _, hM2, hsub⟩ := hcol
      have hJle : Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b) ≤ M :=
        Projectivization.joinLine_le_iff.mpr ⟨hsub (by simp), hsub (by simp)⟩
      have hJ2 :
          Module.finrank D (Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b)).submodule = 2 :=
        Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp23.symm
      have hJle_sub := Projectivization.Subspace.submodule.monotone hJle
      have hsub_eq : (Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b)).submodule =
          M.submodule :=
        Submodule.eq_of_le_of_finrank_eq hJle_sub
          (le_antisymm (Submodule.finrank_mono hJle_sub) (hJ2 ▸ hM2))
      have hJ_eq : Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b) = M :=
        Projectivization.Subspace.submodule.injective hsub_eq
      rw [hJ_eq]
      exact hsub (by simp)
    · intro hp1J
      rw [Projectivization.IsCollinear_iff]
      refine ⟨Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b), inferInstance, ?_, ?_⟩
      · exact le_of_eq (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp23.symm)
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact hp1J
        · exact Projectivization.mem_joinLine_right _ _
        · exact Projectivization.mem_joinLine_left _ _
  rw [hcol_iff, ← coordPappus_eqs_iff_comm hb0 ha1 hb1]
  let α : D := (1 - a) * (1 - b)⁻¹
  constructor
  · intro hp1
    dsimp only [pappusP₁, pappusP₃, pappusP₂] at hp1
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk] at hp1
    obtain ⟨u, hu, w, hw, heq⟩ := Submodule.mem_sup.mp hp1
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨s, t, ?_, ?_, ?_⟩
    · simpa using congr_fun heq 0
    · simpa [α] using congr_fun heq 1
    · simpa [α] using congr_fun heq 2
  · rintro ⟨s, t, h1, h2, h3⟩
    dsimp only [pappusP₁, pappusP₃, pappusP₂]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (fin3_vec_ne_zero_of_zero one_ne_zero),
      Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    have hvec : (![1, α, α + a] : Fin 3 → D) =
        s • ![1, 1, 1] + t • ![1, a * b⁻¹, a] := by
      ext i; fin_cases i <;> simp [α, h1, h2, h3]
    rw [hvec]
    exact Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨s, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩)

/-- `coordPlanePoint` maps projective lines `joinLine x y` into lines `join hxy`. -/
lemma coordPlanePoint_mem_join_of_mem_joinLine {D : Type*} [DivisionRing D]
    {x y p : ℙ D (Fin 3 → D)} (hxy : coordPlanePoint x ≠ coordPlanePoint y)
    (hp : p ∈ Projectivization.joinLine x y) :
    coordPlanePoint p ∈ join (L := ProjLine D) hxy := by
  rw [join_eq_projLineOfPoints hxy, mem_projLineOfPoints_iff]
  have hle : Projectivization.Subspace.map (coordPlaneMap D) (coordPlaneMap_injective D)
      (Projectivization.joinLine x y) ≤
      Projectivization.joinLine (coordPlanePoint x) (coordPlanePoint y) := by
    rw [Projectivization.Subspace.map_le_iff_le_comap, Projectivization.joinLine_le_iff]
    exact ⟨(Projectivization.Subspace.mem_comap_iff (coordPlaneMap D)
        (coordPlaneMap_injective D) _).mpr (Projectivization.mem_joinLine_left _ _),
      (Projectivization.Subspace.mem_comap_iff (coordPlaneMap D)
        (coordPlaneMap_injective D) _).mpr (Projectivization.mem_joinLine_right _ _)⟩
  exact hle ((Projectivization.Subspace.mem_map_iff (coordPlaneMap D)
    (coordPlaneMap_injective D) _).mpr ⟨p, hp, rfl⟩)

/-- Embedded into the coordinate plane `x₃ = 0` of `ProjPoint D`, the three Pappus intersection
points are collinear in `(ProjPoint D, ProjLine D)` if and only if `a * b = b * a`. -/
theorem coordPappus_collinear_iff_comm {D : Type*} [DivisionRing D] {a b : D}
    (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    Collinear (L := ProjLine D)
      (coordPlanePoint (pappusP₁ a b))
      (coordPlanePoint (pappusP₂ a b))
      (coordPlanePoint (pappusP₃ D)) ↔ a * b = b * a := by
  rw [← coordPappus_isCollinear_iff_comm hb0 ha1 hb1, Projectivization.IsCollinear_iff]
  constructor
  · rintro ⟨L, hP1, hP2, hP3⟩
    let C := Projectivization.Subspace.comap (coordPlaneMap D)
      (coordPlaneMap_injective D) L.subspace
    refine ⟨C, inferInstance, ?_, ?_⟩
    · have hle : C.submodule.map (coordPlaneMap D) ≤ L.subspace.submodule := by
        dsimp only [C]
        rw [Projectivization.Subspace.submodule_comap]
        exact Submodule.map_comap_le _ _
      have hfin_eq : Module.finrank D (C.submodule.map (coordPlaneMap D)) =
          Module.finrank D C.submodule :=
        (Submodule.equivMapOfInjective (coordPlaneMap D)
          (coordPlaneMap_injective D) C.submodule).finrank_eq.symm
      have hmono := Submodule.finrank_mono hle
      rw [hfin_eq, L.finrank_eq_two] at hmono
      exact hmono
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (Projectivization.Subspace.mem_comap_iff (coordPlaneMap D)
          (coordPlaneMap_injective D) L.subspace).mpr hP1
      · exact (Projectivization.Subspace.mem_comap_iff (coordPlaneMap D)
          (coordPlaneMap_injective D) L.subspace).mpr hP2
      · exact (Projectivization.Subspace.mem_comap_iff (coordPlaneMap D)
          (coordPlaneMap_injective D) L.subspace).mpr hP3
  · rintro ⟨M, _, hM2, hsub⟩
    have hp23 : coordPlanePoint (pappusP₂ a b) ≠ coordPlanePoint (pappusP₃ D) := by
      intro h
      have h' := coordPlanePoint_injective D h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ _ _).mp h'
      have h0 : c * 1 = 1 := congr_fun hc 0
      have h2 : c * 1 = a := congr_fun hc 2
      exact ha1 (h2.symm.trans h0)
    refine ⟨join (L := ProjLine D) hp23.symm,
      ?_, mem_join_right _, mem_join_left _⟩
    have hJle : Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b) ≤ M :=
      Projectivization.joinLine_le_iff.mpr ⟨hsub (by simp), hsub (by simp)⟩
    have hJ2 :
        Module.finrank D (Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b)).submodule = 2 := by
      refine Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr fun h ↦ hp23 ?_
      rw [h]
    have hJle_sub := Projectivization.Subspace.submodule.monotone hJle
    have hsub_eq : (Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b)).submodule =
        M.submodule :=
      Submodule.eq_of_le_of_finrank_eq hJle_sub
        (le_antisymm (Submodule.finrank_mono hJle_sub) (hJ2 ▸ hM2))
    have hp1J : pappusP₁ a b ∈ Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b) := by
      have heq : Projectivization.joinLine (pappusP₃ D) (pappusP₂ a b) = M :=
        Projectivization.Subspace.submodule.injective hsub_eq
      rw [heq]
      exact hsub (by simp)
    exact coordPlanePoint_mem_join_of_mem_joinLine hp23.symm hp1J

end CoordinatePappusDivisionRing

end Papers.arxiv_2410_16667
