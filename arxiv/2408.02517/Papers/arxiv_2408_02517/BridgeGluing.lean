module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.CobordismGluing

/-!
# Single-Triangle Pentagon Bridge Cobordism and Boundary Gluing

This module constructs the single-triangle orientable cobordism between the pentagon formed by
two unit rhombi meeting along two consecutive edges and the two unit rhombi themselves, and
proves that gluing any orientable cobordism from this pentagon to a third unit rhombus along
the shared pentagon boundary yields a genus-$3$ orientable dome over the three unit rhombi.

## Main declarations

* `glueTwoRhombiPentagon`: the length-$5$ integral curve obtained by gluing two unit rhombi
  along a shared vertex and unit chord.
* `hasOrientableDome_bridge`: single-triangle orientable dome between `glueTwoRhombiPentagon`
  and the two constituent unit rhombi.
* `glue_cobordism_with_bridge`: gluing an orientable cobordism `AreOrientablyCobordant γ ρ₃`
  (where `γ = glueTwoRhombiPentagon ρ₁ ρ₂' h0 h22`) with the bridge dome to obtain
  `HasOrientableDome ![ρ₁, ρ₂', ρ₃]`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 75–85`): pentagon cobordism from two unit rhombi
  glued along a single triangle and boundary gluing with a cobordism to a third unit rhombus.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

section BridgeConstruction

/-- Given two unit rhombi `ρ₁` and `ρ₂` sharing vertex `0` and satisfying
`dist (ρ₁.vertex 2) (ρ₂.vertex 2) = 1`, construct the length-$5$ integral curve
`[v₁, v₄, v₃, v₃', v₄']` obtained by gluing `ρ₁` and `ρ₂` along the unit triangle
`[v₂, v₃, v₃']`. -/
def glueTwoRhombiPentagon (ρ₁ ρ₂ : UnitRhombus)
    (h0 : ρ₁.vertex 0 = ρ₂.vertex 0)
    (h22 : dist (ρ₁.vertex 2) (ρ₂.vertex 2) = 1) : IntegralCurve 5 where
  vertex j := match j with
    | ⟨0, _⟩ => ρ₁.vertex 0
    | ⟨1, _⟩ => ρ₁.vertex 3
    | ⟨2, _⟩ => ρ₁.vertex 2
    | ⟨3, _⟩ => ρ₂.vertex 2
    | ⟨4, _⟩ => ρ₂.vertex 3
  unit_edge j := by
    fin_cases j
    · rw [dist_comm]
      exact ρ₁.unit_edge 3
    · rw [dist_comm]
      exact ρ₁.unit_edge 2
    · exact h22
    · exact ρ₂.unit_edge 2
    · rw [h0]
      exact ρ₂.unit_edge 3

private def bridgeSrc (e : Fin 16) : Fin 6 :=
  ![0, 1, 2, 3, 1, 4, 5, 2, 1, 2, 3, 0, 4, 5, 0, 4] e

private def bridgeDst (e : Fin 16) : Fin 6 :=
  ![1, 2, 3, 0, 4, 5, 0, 4, 0, 1, 2, 3, 1, 4, 5, 2] e

private def bridgeSurface : OrientedGraphSurface 3 where
  numVerts := 6
  numEdges := 16
  rev e := ⟨(e.1 + 8) % 16, Nat.mod_lt _ (by omega)⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src := bridgeSrc
  dst := bridgeDst
  src_rev e := by fin_cases e <;> decide
  numTris := 1
  tri _ k := ![1, 7, 12] k
  tri_closed t k := by fin_cases t; fin_cases k <;> decide
  bdry i := match i with
    | ⟨0, _⟩ => [11, 10, 7, 5, 6]
    | ⟨1, _⟩ => [0, 1, 2, 3]
    | ⟨2, _⟩ => [14, 13, 12, 8]
  bdry_nonempty i := by fin_cases i <;> decide
  bdry_closed i j := by fin_cases i <;> fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide

private def bridgeVerts (ρ₁ ρ₂ : UnitRhombus) (x : Fin 6) : E3 :=
  match x with
  | ⟨0, _⟩ => ρ₁.vertex 0
  | ⟨1, _⟩ => ρ₁.vertex 1
  | ⟨2, _⟩ => ρ₁.vertex 2
  | ⟨3, _⟩ => ρ₁.vertex 3
  | ⟨4, _⟩ => ρ₂.vertex 2
  | ⟨5, _⟩ => ρ₂.vertex 3

private theorem bridgeVerts_unit_edge (ρ₁ ρ₂ : UnitRhombus)
    (h0 : ρ₁.vertex 0 = ρ₂.vertex 0) (h1 : ρ₁.vertex 1 = ρ₂.vertex 1)
    (h22 : dist (ρ₁.vertex 2) (ρ₂.vertex 2) = 1) (e : Fin 16) :
    dist (bridgeVerts ρ₁ ρ₂ (bridgeSrc e)) (bridgeVerts ρ₁ ρ₂ (bridgeDst e)) = 1 := by
  fin_cases e
  · exact ρ₁.unit_edge 0
  · exact ρ₁.unit_edge 1
  · exact ρ₁.unit_edge 2
  · exact ρ₁.unit_edge 3
  · dsimp only [bridgeSrc, bridgeDst, bridgeVerts]
    rw [h1]
    exact ρ₂.unit_edge 1
  · exact ρ₂.unit_edge 2
  · dsimp only [bridgeSrc, bridgeDst, bridgeVerts]
    rw [h0]
    exact ρ₂.unit_edge 3
  · exact h22
  · rw [dist_comm]; exact ρ₁.unit_edge 0
  · rw [dist_comm]; exact ρ₁.unit_edge 1
  · rw [dist_comm]; exact ρ₁.unit_edge 2
  · rw [dist_comm]; exact ρ₁.unit_edge 3
  · dsimp only [bridgeSrc, bridgeDst, bridgeVerts]
    rw [h1, dist_comm]
    exact ρ₂.unit_edge 1
  · rw [dist_comm]; exact ρ₂.unit_edge 2
  · dsimp only [bridgeSrc, bridgeDst, bridgeVerts]
    rw [h0, dist_comm]
    exact ρ₂.unit_edge 3
  · rw [dist_comm]; exact h22

/-- The single-triangle cobordism between the pentagon `glueTwoRhombiPentagon ρ₁ ρ₂` and the
two unit rhombi `ρ₁` and `ρ₂` is orientable. -/
theorem hasOrientableDome_bridge (ρ₁ ρ₂ : UnitRhombus)
    (h0 : ρ₁.vertex 0 = ρ₂.vertex 0) (h1 : ρ₁.vertex 1 = ρ₂.vertex 1)
    (h22 : dist (ρ₁.vertex 2) (ρ₂.vertex 2) = 1) :
    HasOrientableDome (m := 3) (L := ![5, 4, 4])
      (fun i ↦ match i with
        | ⟨0, _⟩ => glueTwoRhombiPentagon ρ₁ ρ₂ h0 h22
        | ⟨1, _⟩ => ρ₁
        | ⟨2, _⟩ => ρ₂) := by
  refine ⟨bridgeSurface, bridgeVerts ρ₁ ρ₂, bridgeVerts_unit_edge ρ₁ ρ₂ h0 h1 h22, fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨rfl, false, fun j ↦ ?_⟩
    fin_cases j <;> rfl
  · refine ⟨rfl, false, fun j ↦ ?_⟩
    fin_cases j <;> rfl
  · refine ⟨rfl, true, fun j ↦ ?_⟩
    fin_cases j
    · exact h0
    · rfl
    · rfl
    · exact h1

private def rot3Equiv : Fin (1 + 2) ≃ Fin 3 where
  toFun i := ![2, 0, 1] i
  invFun i := ![1, 2, 0] i
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Gluing an orientable cobordism from `glueTwoRhombiPentagon ρ₁ ρ₂' h0 h22` to `ρ₃` with the
single-triangle bridge dome produces a genus-$3$ orientable dome over `![ρ₁, ρ₂', ρ₃]`. -/
theorem glue_cobordism_with_bridge {γ : IntegralCurve 5} {ρ₁ ρ₂' ρ₃ : UnitRhombus}
    (h0 : ρ₁.vertex 0 = ρ₂'.vertex 0) (h1 : ρ₁.vertex 1 = ρ₂'.vertex 1)
    (h22 : dist (ρ₁.vertex 2) (ρ₂'.vertex 2) = 1)
    (hγ : γ = glueTwoRhombiPentagon ρ₁ ρ₂' h0 h22)
    (hcob : AreOrientablyCobordant γ ρ₃) :
    HasOrientableDome ![ρ₁, ρ₂', ρ₃] := by
  subst hγ
  let γ₀ := glueTwoRhombiPentagon ρ₁ ρ₂' h0 h22
  have h₁ : HasOrientableDome (m := 1 + 1)
      (L := unionLengths (fun _ : Fin 1 ↦ 4) (fun _ : Fin 1 ↦ 5))
      (unionCurves (fun _ : Fin 1 ↦ ρ₃) (fun _ : Fin 1 ↦ γ₀)) := by
    refine HasOrientableDome.of_equiv Fin.revPerm (fun i ↦ ?_) (fun i j ↦ ?_) hcob
    · fin_cases i <;> decide
    · fin_cases i <;> rfl
  have hglued := HasOrientableDome.glueRightFamily (L₂ := fun _ : Fin 2 ↦ 4) (γ₂ := ![ρ₁, ρ₂'])
    (by decide : 1 ≤ 5) h₁
    (HasOrientableDome.of_equiv (Equiv.refl _)
      (fun i ↦ by fin_cases i <;> decide)
      (fun i j ↦ by fin_cases i <;> rfl)
      (hasOrientableDome_bridge ρ₁ ρ₂' h0 h1 h22))
  refine HasOrientableDome.of_equiv rot3Equiv (fun i ↦ ?_) (fun i j ↦ ?_) hglued
  · fin_cases i <;> decide
  · fin_cases i <;> rfl

end BridgeConstruction

end Papers.arxiv_2408_02517
