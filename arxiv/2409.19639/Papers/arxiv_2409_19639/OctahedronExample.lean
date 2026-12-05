module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19639.TetrahedronExample
public import Papers.arxiv_2409_19639.PlanarDecomposition

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Octahedron Witness and Backtracking Kac–Ward Counterexample

This module formalizes the regular octahedron witness and the backtracking Kac–Ward
counterexample for `arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections*
by Marcin Lis) under standard Lean axioms:

1. **Regular octahedron witness (`K_{2,2,2}` on `Fin 6`, `Q₃` dual)**:
   `octaGraph`, `octahedronSurfaceEmbedding`, `octahedronVertices`, `octahedronNormals`,
   `isHemisphereLinkEmbedding_octahedron`, exact dart weights
   `livineBonzomDartWeight_octahedron = (√2 + I) / 3`, the `Q₃` dual graph `cubeGraph` with its
   even-subgraph formula `cube_evenSubgraphPartition_eq` (reused in `BowtieCounterexample`),
   and `evenSubgraphPartition_octahedron = 0`.
2. **Displayed Kac–Ward matrix without non-backtracking (`3d.tex:256–260`)**:
   `backtrackingKacWardMatrix` and `exists_backtrackingKacWardMatrix_counterexample`, showing on
   `K₃` with unit weights that `det(I - T) = 20 ≠ 4 = Z_{K₃}(1)²`.

## Source correspondence

* `3d.tex`, lines 128–137: regular octahedron Livine–Bonzom zero
  witness and critical weight `y = (√2 + i) / 3`.
* `3d.tex`, lines 256–260: Kac–Ward matrix display missing the
  non-backtracking condition `e' ≠ -e`.
-/

public section

namespace Papers.arxiv_2409_19639

open Matrix Real SimpleGraph

/-! ### 1. Positive Witness 2: Regular Embedded Octahedron (`K_{2,2,2}`, `Q₃` dual) -/

/-- The 1-skeleton `K_{2,2,2}` of the regular octahedron on `Fin 6`, with antipodal pairs
`{0, 5}`, `{1, 3}`, and `{2, 4}` omitted. -/
@[expose] def octaGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ v ≠ ![5, 3, 4, 1, 2, 0] u
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

@[simp, grind =]
theorem octaGraph_adj_iff (u v : Fin 6) :
    octaGraph.Adj u v ↔ u ≠ v ∧ v ≠ ![5, 3, 4, 1, 2, 0] u := Iff.rfl

instance instDecidableRelOctaGraphAdj : DecidableRel octaGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ v ≠ ![5, 3, 4, 1, 2, 0] u))

theorem connected_octaGraph : octaGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 6, octaGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 6)) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

/-- Boundary dart table around each of the `8` triangular faces of the regular octahedron. -/
@[expose] def octaSideFn : Fin 8 → Fin 3 → octaGraph.Dart
  | 0, 0 => ⟨(0, 2), by decide⟩ | 0, 1 => ⟨(2, 1), by decide⟩ | 0, 2 => ⟨(1, 0), by decide⟩
  | 1, 0 => ⟨(0, 3), by decide⟩ | 1, 1 => ⟨(3, 2), by decide⟩ | 1, 2 => ⟨(2, 0), by decide⟩
  | 2, 0 => ⟨(0, 4), by decide⟩ | 2, 1 => ⟨(4, 3), by decide⟩ | 2, 2 => ⟨(3, 0), by decide⟩
  | 3, 0 => ⟨(0, 1), by decide⟩ | 3, 1 => ⟨(1, 4), by decide⟩ | 3, 2 => ⟨(4, 0), by decide⟩
  | 4, 0 => ⟨(5, 1), by decide⟩ | 4, 1 => ⟨(1, 2), by decide⟩ | 4, 2 => ⟨(2, 5), by decide⟩
  | 5, 0 => ⟨(5, 2), by decide⟩ | 5, 1 => ⟨(2, 3), by decide⟩ | 5, 2 => ⟨(3, 5), by decide⟩
  | 6, 0 => ⟨(5, 3), by decide⟩ | 6, 1 => ⟨(3, 4), by decide⟩ | 6, 2 => ⟨(4, 5), by decide⟩
  | 7, 0 => ⟨(5, 4), by decide⟩ | 7, 1 => ⟨(4, 1), by decide⟩ | 7, 2 => ⟨(1, 5), by decide⟩

/-- Inverse lookup from darts of `octaGraph` to `(face, cornerIndex)` in `octaSideFn`. -/
@[expose] def octaInvFn : octaGraph.Dart → Fin 8 × Fin 3
  | ⟨(0, 2), _⟩ => (0, 0) | ⟨(2, 1), _⟩ => (0, 1) | ⟨(1, 0), _⟩ => (0, 2)
  | ⟨(0, 3), _⟩ => (1, 0) | ⟨(3, 2), _⟩ => (1, 1) | ⟨(2, 0), _⟩ => (1, 2)
  | ⟨(0, 4), _⟩ => (2, 0) | ⟨(4, 3), _⟩ => (2, 1) | ⟨(3, 0), _⟩ => (2, 2)
  | ⟨(0, 1), _⟩ => (3, 0) | ⟨(1, 4), _⟩ => (3, 1) | ⟨(4, 0), _⟩ => (3, 2)
  | ⟨(5, 1), _⟩ => (4, 0) | ⟨(1, 2), _⟩ => (4, 1) | ⟨(2, 5), _⟩ => (4, 2)
  | ⟨(5, 2), _⟩ => (5, 0) | ⟨(2, 3), _⟩ => (5, 1) | ⟨(3, 5), _⟩ => (5, 2)
  | ⟨(5, 3), _⟩ => (6, 0) | ⟨(3, 4), _⟩ => (6, 1) | ⟨(4, 5), _⟩ => (6, 2)
  | ⟨(5, 4), _⟩ => (7, 0) | ⟨(4, 1), _⟩ => (7, 1) | ⟨(1, 5), _⟩ => (7, 2)
  | _ => (0, 0)

/-- Cyclic clockwise list of outgoing primal darts around each vertex of `octaGraph`. -/
@[expose] def octaRevCycle : Fin 6 → Fin 4 → octaGraph.Dart
  | 0, 0 => ⟨(0, 2), by decide⟩ | 0, 1 => ⟨(0, 1), by decide⟩
  | 0, 2 => ⟨(0, 4), by decide⟩ | 0, 3 => ⟨(0, 3), by decide⟩
  | 1, 0 => ⟨(1, 0), by decide⟩ | 1, 1 => ⟨(1, 2), by decide⟩
  | 1, 2 => ⟨(1, 5), by decide⟩ | 1, 3 => ⟨(1, 4), by decide⟩
  | 2, 0 => ⟨(2, 1), by decide⟩ | 2, 1 => ⟨(2, 0), by decide⟩
  | 2, 2 => ⟨(2, 3), by decide⟩ | 2, 3 => ⟨(2, 5), by decide⟩
  | 3, 0 => ⟨(3, 2), by decide⟩ | 3, 1 => ⟨(3, 0), by decide⟩
  | 3, 2 => ⟨(3, 4), by decide⟩ | 3, 3 => ⟨(3, 5), by decide⟩
  | 4, 0 => ⟨(4, 3), by decide⟩ | 4, 1 => ⟨(4, 0), by decide⟩
  | 4, 2 => ⟨(4, 1), by decide⟩ | 4, 3 => ⟨(4, 5), by decide⟩
  | 5, 0 => ⟨(5, 1), by decide⟩ | 5, 1 => ⟨(5, 2), by decide⟩
  | 5, 2 => ⟨(5, 3), by decide⟩ | 5, 3 => ⟨(5, 4), by decide⟩

theorem octa_rev_step :
    ∀ (v : Fin 6) (m : Fin 4), ∃ (f : Fin 8) (i : Fin 3),
      octaSideFn f i = octaRevCycle v m ∧
        (octaSideFn f ((finRotate 3).symm i)).symm = octaRevCycle v (finRotate 4 m) := by
  decide

/-- Canonical consistently oriented planar triangulation of the regular octahedron `octaGraph`
with `8` triangular faces indexed by `Fin 8`. -/
@[expose] def octahedronSurfaceEmbedding : octaGraph.SurfaceEmbedding.{0, 0} :=
  mkFiniteTriangulation octaGraph octaSideFn octaInvFn octaRevCycle
    (by decide) (by decide) (by decide) connected_octaGraph
    (by decide) octa_rev_step (by decide)

/-- `Equiv` identifying `octahedronSurfaceEmbedding.Face` with `Fin 8`. -/
@[expose] def octahedronFaceEquiv : octahedronSurfaceEmbedding.Face ≃ Fin 8 :=
  Equiv.refl (Fin 8)

theorem octahedronFaceEquiv_def :
    octahedronFaceEquiv = Equiv.refl (Fin 8) := by rfl

instance instFintypeOctahedronFace : Fintype octahedronSurfaceEmbedding.Face :=
  inferInstanceAs (Fintype (Fin 8))

instance instDecidableEqOctahedronFace : DecidableEq octahedronSurfaceEmbedding.Face :=
  inferInstanceAs (DecidableEq (Fin 8))

private lemma octa_sides_eq (u : Fin 8) :
    octahedronSurfaceEmbedding.sides (octahedronFaceEquiv.symm u) = 3 := rfl

private lemma octa_side_eq (u : Fin 8) (i : Fin 3) :
    octahedronSurfaceEmbedding.side (octahedronFaceEquiv.symm u)
      (Fin.cast (octa_sides_eq u).symm i) = octaSideFn u i := rfl

theorem isTriangulation_octahedron :
    octahedronSurfaceEmbedding.IsTriangulation := by
  have hfin : ∀ (u : Fin 8) (a b : Fin 3),
      (octaSideFn u a).fst = (octaSideFn u b).fst → a = b := by decide
  exact isTriangulation_of_side_inj (fun _ ↦ rfl) fun f i j hij ↦
    Fin.ext (congrArg Fin.val (hfin f ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩ hij))

theorem isConsistentOrientation_octahedron :
    octahedronSurfaceEmbedding.IsConsistentOrientation := by
  refine isConsistentOrientation_of_outgoing_inj fun c₁ c₂ heq ↦ ?_
  rcases c₁ with ⟨(f₁ : Fin 8), (i₁ : Fin 3)⟩
  rcases c₂ with ⟨(f₂ : Fin 8), (i₂ : Fin 3)⟩
  have heq' : octaSideFn f₁ i₁ = octaSideFn f₂ i₂ := by
    rw [TauCeti.PolygonalComplex.outgoing_def, TauCeti.PolygonalComplex.outgoing_def] at heq
    exact heq
  have h := congrArg octaInvFn heq'
  have hl : ∀ (u : Fin 8) (i : Fin 3), octaInvFn (octaSideFn u i) = (u, i) := by decide
  rw [hl f₁ i₁, hl f₂ i₂] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

theorem eulerChar_octahedron : octahedronSurfaceEmbedding.eulerChar = 2 :=
  eulerChar_eq_of_cards (G := octaGraph) (Φ := octahedronSurfaceEmbedding)
    (Fn := 8) (E := 12) (Nat.card_fin 8) (by decide)

theorem isOrientedPlanarTriangulation_octahedron :
    octahedronSurfaceEmbedding.IsOrientedPlanarTriangulation :=
  octahedronSurfaceEmbedding.isOrientedPlanarTriangulation_iff.mpr
    ⟨isTriangulation_octahedron, isConsistentOrientation_octahedron, eulerChar_octahedron⟩

theorem isSimpleDual_octahedron : octahedronSurfaceEmbedding.IsSimpleDual :=
  octahedronSurfaceEmbedding.isSimpleDual_of_four_le_card
    isTriangulation_octahedron (by rw [Nat.card_fin]; norm_num)

private lemma octa_triVert_eq (u : Fin 8) (i : Fin 3) :
    triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) i = (octaSideFn u i).fst := by
  rw [triVert_def, SimpleGraph.SurfaceEmbedding.faceVertex_def]
  exact congrArg (fun d : octaGraph.Dart ↦ d.fst) (octa_side_eq u i)

private lemma octa_exists_side_of_faceOfDart {d : octaGraph.Dart} {u : Fin 8}
    (h : octahedronSurfaceEmbedding.faceOfDart isConsistentOrientation_octahedron d =
      octahedronFaceEquiv.symm u) : ∃ i : Fin 3, octaSideFn u i = d := by
  refine ⟨(octaInvFn d).2, ?_⟩
  have hr_all : ∀ e : octaGraph.Dart, octaSideFn (octaInvFn e).1 (octaInvFn e).2 = e := by decide
  have hr := hr_all d
  have hf : octahedronSurfaceEmbedding.faceOfDart isConsistentOrientation_octahedron d =
      octahedronFaceEquiv.symm (octaInvFn d).1 := by
    conv_lhs => rw [← hr, ← octa_side_eq (octaInvFn d).1 (octaInvFn d).2]
    exact octahedronSurfaceEmbedding.faceOfDart_side _ _ _
  have heq : (octaInvFn d).1 = u := octahedronFaceEquiv.symm.injective (hf.symm.trans h)
  rwa [← heq]

/-- Vertex coordinates in `ℝ³` of the regular octahedron on the coordinate axes. -/
def octahedronVertices : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]]

theorem octahedronVertices_def :
    octahedronVertices =
      ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]] := by rfl

@[simp, grind =]
theorem octahedronVertices_apply (v : Fin 6) :
    octahedronVertices v =
      ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]] v := by rfl

/-- Unnormalized integer direction vectors `(±1, ±1, ±1)` for the `8` octahedron face normals. -/
def octaSignVec : Fin 8 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![-1, 1, 1], ![-1, -1, 1], ![1, -1, 1],
    ![1, 1, -1], ![-1, 1, -1], ![-1, -1, -1], ![1, -1, -1]]

theorem octaSignVec_def :
    octaSignVec =
      ![![1, 1, 1], ![-1, 1, 1], ![-1, -1, 1], ![1, -1, 1],
        ![1, 1, -1], ![-1, 1, -1], ![-1, -1, -1], ![1, -1, -1]] := by rfl

@[simp, grind =]
theorem octaSignVec_apply (u : Fin 8) :
    octaSignVec u =
      ![![1, 1, 1], ![-1, 1, 1], ![-1, -1, 1], ![1, -1, 1],
        ![1, 1, -1], ![-1, 1, -1], ![-1, -1, -1], ![1, -1, -1]] u := by rfl

private def octaVertInt : Fin 6 → Fin 3 → ℤ
  | 0 => ![0, 0, 1] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0]
  | 3 => ![-1, 0, 0] | 4 => ![0, -1, 0] | 5 => ![0, 0, -1]

private def octaSignInt : Fin 8 → Fin 3 → ℤ
  | 0 => ![1, 1, 1] | 1 => ![-1, 1, 1] | 2 => ![-1, -1, 1] | 3 => ![1, -1, 1]
  | 4 => ![1, 1, -1] | 5 => ![-1, 1, -1] | 6 => ![-1, -1, -1] | 7 => ![1, -1, -1]

private lemma octahedronVertices_eq_int (v : Fin 6) (j : Fin 3) :
    octahedronVertices v j = (octaVertInt v j : ℝ) := by
  fin_cases v <;> fin_cases j <;> simp [octahedronVertices, octaVertInt]

private lemma octaSignVec_eq_int (u : Fin 8) (j : Fin 3) :
    octaSignVec u j = (octaSignInt u j : ℝ) := by
  fin_cases u <;> fin_cases j <;> simp [octaSignVec, octaSignInt]

/-- Outward unit face normals `(±1, ±1, ±1) / √3` of the regular octahedron, matching
`IsOrientedImmersion` on `octahedronSurfaceEmbedding`. -/
noncomputable def octahedronNormals : octahedronSurfaceEmbedding.Face → Fin 3 → ℝ :=
  fun u ↦ (√3)⁻¹ • octaSignVec (octahedronFaceEquiv u)

theorem octahedronNormals_def :
    octahedronNormals = fun u ↦ (√3)⁻¹ • octaSignVec (octahedronFaceEquiv u) := by rfl

@[simp, grind =]
theorem octahedronNormals_apply (u : octahedronSurfaceEmbedding.Face) :
    octahedronNormals u = (√3)⁻¹ • octaSignVec (octahedronFaceEquiv u) := by rfl

theorem isOrientedImmersion_octahedron :
    IsOrientedImmersion octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron octahedronVertices octahedronNormals := by
  rw [isOrientedImmersion_iff]
  intro f
  obtain ⟨u, rfl⟩ := octahedronFaceEquiv.symm.surjective f
  have hcr : (octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 1) -
      octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 0)) ⨯₃
      (octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 2) -
      octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 0)) = -octaSignVec u := by
    fin_cases u <;> ext j <;> fin_cases j <;>
      simp [octa_triVert_eq, octaSideFn, octahedronVertices, octaSignVec, cross_apply]
  have hdot : octaSignVec u ⬝ᵥ octaSignVec u = 3 := by
    fin_cases u <;> simp [octaSignVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hne : (octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 1) -
      octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 0)) ⨯₃
      (octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 2) -
      octahedronVertices (triVert octahedronSurfaceEmbedding isTriangulation_octahedron
        (octahedronFaceEquiv.symm u) 0)) ≠ 0 := by
    rw [hcr]
    intro h0
    have := congrArg (· ⬝ᵥ octaSignVec u) h0
    simp only [neg_dotProduct, zero_dotProduct, hdot] at this
    norm_num at this
  refine ⟨hne, ?_⟩
  rw [EuclideanGeometry.unitVecCrossNorm_def, ← cross_anticomm, hcr, neg_neg, hdot,
    octahedronNormals_apply, Equiv.apply_symm_apply]

theorem isOpenTriangleDisjointEmbedding_octahedron :
    IsOpenTriangleDisjointEmbedding octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron octahedronVertices octahedronNormals := by
  refine isOpenTriangleDisjointEmbedding_iff.mpr ⟨isOrientedImmersion_octahedron, ?_⟩
  intro f f' hne
  obtain ⟨u, rfl⟩ := octahedronFaceEquiv.symm.surjective f
  obtain ⟨u', rfl⟩ := octahedronFaceEquiv.symm.surjective f'
  have hu_ne : u ≠ u' := fun h ↦ hne (congrArg octahedronFaceEquiv.symm h)
  have hcoord : ∀ (g : Fin 8) (j : Fin 3) (q : Fin 3 → ℝ),
      q ∈ faceTriangle octahedronSurfaceEmbedding isTriangulation_octahedron
        octahedronVertices (octahedronFaceEquiv.symm g) →
      0 < octaSignVec g j * q j := by
    intro g j q hq
    rw [mem_faceTriangle_iff, mem_openTriangle3D_iff] at hq
    rcases hq with ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, _, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases g <;> fin_cases j <;>
      simp [octa_triVert_eq, octaSideFn, octahedronVertices, octaSignVec] <;> linarith
  have hdiff_int : ∀ a b : Fin 8, a ≠ b → ∃ j : Fin 3, octaSignInt a j = -octaSignInt b j := by
    decide
  have hdiff : ∃ j : Fin 3, octaSignVec u j = -octaSignVec u' j := by
    obtain ⟨j, hj⟩ := hdiff_int u u' hu_ne
    refine ⟨j, ?_⟩
    rw [octaSignVec_eq_int, octaSignVec_eq_int, hj, Int.cast_neg]
  rw [Set.disjoint_left]
  intro q hqu hqu'
  obtain ⟨j, hj⟩ := hdiff
  have h1 := hcoord u j q hqu
  have h2 := hcoord u' j q hqu'
  rw [hj, neg_mul] at h1
  linarith

private def octaFrameMat : Fin 6 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]]
  | 1 => Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]
  | 2 => Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]]
  | 3 => Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  | 4 => Matrix.of ![![-1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  | 5 => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

private lemma octaFrameMat_mem_SO3 (v : Fin 6) :
    octaFrameMat v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  fin_cases v <;> refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [octaFrameMat, Matrix.mul_apply, Fin.sum_univ_three])
    | (change Matrix.det (octaFrameMat _) = 1
       simp [octaFrameMat, Matrix.det_fin_three])

private noncomputable def octaBaseRay (v : Fin 6) (m : Fin 4) : Fin 3 → ℝ :=
  let w := octahedronVertices (octaRevCycle v m).snd - octahedronVertices v
  (√(w ⬝ᵥ w))⁻¹ • w

theorem isHemisphereLinkEmbedding_octahedron :
    IsHemisphereLinkEmbedding octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron octahedronVertices octahedronNormals := by
  refine isHemisphereLinkEmbedding_iff.mpr ⟨isOpenTriangleDisjointEmbedding_octahedron, fun v ↦ ?_⟩
  obtain ⟨hlen, s, hshift⟩ := linkLen_and_revDart_shift
    isConsistentOrientation_octahedron octaRevCycle
    (by decide) (by decide) (by decide)
    (fun u m ↦ by
      obtain ⟨f, i, h1, h2⟩ := octa_rev_step u m
      exact ⟨octahedronFaceEquiv.symm f, i, h1, h2⟩) v
  let F : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨octaFrameMat v, octaFrameMat_mem_SO3 v⟩
  have hnorm_eq : ∀ (u : Fin 6) (k : Fin 4),
      ((octahedronVertices (octaRevCycle u k).snd - octahedronVertices u) ⬝ᵥ
        (octahedronVertices (octaRevCycle u k).snd - octahedronVertices u)) = 2 := by
    intro u k; fin_cases u <;> fin_cases k <;>
      simp [octaRevCycle, octahedronVertices, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hrot_vec : ∀ (u : Fin 6) (k : Fin 4),
      octaFrameMat u *ᵥ (octahedronVertices (octaRevCycle u k).snd - octahedronVertices u) =
        ![![1, 0, 1], ![0, 1, 1], ![-1, 0, 1], ![0, -1, 1]] k := by
    intro u k; fin_cases u <;> fin_cases k <;> ext j <;> fin_cases j <;>
      simp [octaFrameMat, octaRevCycle, octahedronVertices, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hz₀ : ∀ m : Fin 4, 0 < (F.1 *ᵥ octaBaseRay v m) 2 := fun m ↦ by
    have h2 : 0 < (√2 : ℝ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    rw [octaBaseRay, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hnorm_eq v m,
      show F.1 = octaFrameMat v from rfl, hrot_vec v m]
    fin_cases m <;> simp [h2]
  have hsimp₀ : (EuclideanGeometry.gnomonicPolygonZ
      (fun m ↦ F.1 *ᵥ octaBaseRay v m)).IsSimple ℝ := by
    have h2ne : (√2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpoly : EuclideanGeometry.gnomonicPolygonZ (fun m ↦ F.1 *ᵥ octaBaseRay v m) =
        (Polygon.mk ![1, -Complex.I, -1, Complex.I]).reverse := by
      cases h : EuclideanGeometry.gnomonicPolygonZ (fun m ↦ F.1 *ᵥ octaBaseRay v m) with
      | mk pts =>
        have hpts : pts = (Polygon.mk ![1, -Complex.I, -1, Complex.I]).reverse.vertices := by
          funext m
          have hm : pts m = EuclideanGeometry.gnomonicPolygonZ
              (fun k ↦ F.1 *ᵥ octaBaseRay v k) m := by rw [h]
          rw [hm, EuclideanGeometry.gnomonicPolygonZ_apply, octaBaseRay, hnorm_eq v m,
            Matrix.mulVec_smul, EuclideanGeometry.gnomonicProjZ_smul h2ne,
            show F.1 = octaFrameMat v from rfl, hrot_vec v m, Polygon.reverse_apply]
          fin_cases m <;> apply Complex.ext <;>
            simp [EuclideanGeometry.gnomonicProjZ_re, EuclideanGeometry.gnomonicProjZ_im]
        rw [hpts]
    rw [hpoly]
    exact (Polygon.isSimple_reverse_iff _).mpr isSimple_squareDiamond
  refine ⟨F, hemisphere_cond_of_shift (s := s.1) hlen (fun m ↦ ?_) hz₀ hsimp₀⟩
  rw [vertexFan_def]
  have hd := hshift m
  have hcomm : (finRotate 4)^[m.1] s = (finRotate 4)^[s.1] m := by
    fin_cases s <;> fin_cases m <;> decide
  dsimp only
  rw [hd, hcomm]; rfl

theorem livineBonzomDartWeight_octahedron (e : octahedronSurfaceEmbedding.dualGraph.Dart) :
    livineBonzomDartWeight octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron isSimpleDual_octahedron
      octahedronVertices octahedronNormals e =
      ((√2 : ℝ) + Complex.I) / 3 := by
  have htri := isTriangulation_octahedron
  have hstr := (octahedronSurfaceEmbedding.isTriangulation_iff.mp htri).1
  have ho := isConsistentOrientation_octahedron
  have hsd := isSimpleDual_octahedron
  have hori := isOrientedImmersion_octahedron
  set d := octahedronSurfaceEmbedding.dualDartEquiv hstr ho hsd e
  have hd_side : ∀ a b : Fin 6, octaGraph.Adj a b →
      (octahedronVertices a - octahedronVertices b) ⬝ᵥ
        (octahedronVertices a - octahedronVertices b) = 2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [octaGraph_adj_iff, octahedronVertices, dotProduct, Fin.sum_univ_three] at hab ⊢ <;>
      norm_num
  have hdot12_int : ∀ (a : Fin 8) (k : Fin 3),
      ∑ c : Fin 3,
        (octaVertInt (octaSideFn a k).fst c -
          octaVertInt (octaSideFn a (finRotate 3 (finRotate 3 k))).fst c) *
        (octaVertInt (octaSideFn a k).snd c -
          octaVertInt (octaSideFn a (finRotate 3 (finRotate 3 k))).fst c) = 1 := by decide
  have hadj1_int : ∀ (a : Fin 8) (k : Fin 3),
      octaGraph.Adj (octaSideFn a k).fst
        (octaSideFn a (finRotate 3 (finRotate 3 k))).fst := by decide
  have hadj2_int : ∀ (a : Fin 8) (k : Fin 3),
      octaGraph.Adj (octaSideFn a k).snd
        (octaSideFn a (finRotate 3 (finRotate 3 k))).fst := by decide
  have hphi_tan : ∀ e' : octahedronSurfaceEmbedding.dualGraph.Dart,
      Real.tan (oppositeFaceAngle octahedronSurfaceEmbedding htri ho hsd
        octahedronVertices e' / 2) = (√3 : ℝ)⁻¹ := by
    intro e'
    rw [oppositeFaceAngle_def]
    set d' := octahedronSurfaceEmbedding.dualDartEquiv hstr ho hsd e'
    set v₃ := oppositeVertex octahedronSurfaceEmbedding htri ho d'
    set u' : Fin 8 := octahedronFaceEquiv (octahedronSurfaceEmbedding.faceOfDart ho d')
    obtain ⟨i, hi⟩ := octa_exists_side_of_faceOfDart (d := d') (u := u')
      (octahedronFaceEquiv.symm_apply_apply _).symm
    have hd_fst : d'.fst = (octaSideFn u' i).fst :=
      congrArg (fun x : octaGraph.Dart ↦ x.fst) hi.symm
    have hd_snd : d'.snd = (octaSideFn u' i).snd :=
      congrArg (fun x : octaGraph.Dart ↦ x.snd) hi.symm
    have hv₃ : v₃ = (octaSideFn u' (finRotate 3 (finRotate 3 i))).fst := by
      dsimp only [v₃]
      rw [congrArg (oppositeVertex octahedronSurfaceEmbedding htri ho) hi.symm,
        ← octa_side_eq u' i, oppositeVertex_side_cast, octa_triVert_eq]
    have hdot12 : (octahedronVertices d'.fst - octahedronVertices v₃) ⬝ᵥ
        (octahedronVertices d'.snd - octahedronVertices v₃) = 1 := by
      rw [hd_fst, hd_snd, hv₃]
      simp only [dotProduct, Pi.sub_apply, octahedronVertices_eq_int]
      norm_cast
      exact hdot12_int u' i
    have h1 : octaGraph.Adj d'.fst v₃ := by rw [hd_fst, hv₃]; exact hadj1_int u' i
    have h2 : octaGraph.Adj d'.snd v₃ := by rw [hd_snd, hv₃]; exact hadj2_int u' i
    have hcos_eq :
        ((√((octahedronVertices d'.fst - octahedronVertices v₃) ⬝ᵥ
            (octahedronVertices d'.fst - octahedronVertices v₃)))⁻¹ •
          (octahedronVertices d'.fst - octahedronVertices v₃)) ⬝ᵥ
        ((√((octahedronVertices d'.snd - octahedronVertices v₃) ⬝ᵥ
            (octahedronVertices d'.snd - octahedronVertices v₃)))⁻¹ •
          (octahedronVertices d'.snd - octahedronVertices v₃)) = 1 / 2 := by
      rw [smul_dotProduct, dotProduct_smul, hd_side _ _ h1, hd_side _ _ h2, hdot12,
        smul_eq_mul, smul_eq_mul]
      have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2ne]; linarith
    dsimp only
    rw [show oppositeVertex octahedronSurfaceEmbedding htri ho d' = v₃ from rfl, hcos_eq]
    refine tan_half_arccos_eq (by norm_num) (by norm_num) (by positivity) ?_
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let u₁ : Fin 8 := octahedronFaceEquiv e.fst
  let u₂ : Fin 8 := octahedronFaceEquiv e.snd
  obtain ⟨i, hi⟩ := octa_exists_side_of_faceOfDart (d := d) (u := u₁)
    ((octahedronSurfaceEmbedding.faceOfDart_dualDartEquiv hstr ho hsd e).trans
      (octahedronFaceEquiv.symm_apply_apply e.fst).symm)
  obtain ⟨j, hj⟩ := octa_exists_side_of_faceOfDart (d := d.symm) (u := u₂)
    ((octahedronSurfaceEmbedding.faceOfDart_dualDartEquiv_symm hstr ho hsd e).trans
      (octahedronFaceEquiv.symm_apply_apply e.snd).symm)
  have hpair : (octaSideFn u₁ i).symm = octaSideFn u₂ j := by rw [hi, hj]
  have hdot_int : ∀ (a : Fin 8) (k : Fin 3) (b : Fin 8) (l : Fin 3),
      (octaSideFn a k).symm = octaSideFn b l →
      ∑ c : Fin 3, octaSignInt a c * octaSignInt b c = 1 := by decide
  have hcross_int : ∀ (a : Fin 8) (k : Fin 3) (b : Fin 8) (l : Fin 3),
      (octaSideFn a k).symm = octaSideFn b l →
      ((octaVertInt (octaSideFn a k).fst 1 - octaVertInt (octaSideFn a k).snd 1) *
          octaSignInt a 2 -
        (octaVertInt (octaSideFn a k).fst 2 - octaVertInt (octaSideFn a k).snd 2) *
          octaSignInt a 1) * octaSignInt b 0 +
      ((octaVertInt (octaSideFn a k).fst 2 - octaVertInt (octaSideFn a k).snd 2) *
          octaSignInt a 0 -
        (octaVertInt (octaSideFn a k).fst 0 - octaVertInt (octaSideFn a k).snd 0) *
          octaSignInt a 2) * octaSignInt b 1 +
      ((octaVertInt (octaSideFn a k).fst 0 - octaVertInt (octaSideFn a k).snd 0) *
          octaSignInt a 1 -
        (octaVertInt (octaSideFn a k).fst 1 - octaVertInt (octaSideFn a k).snd 1) *
          octaSignInt a 0) * octaSignInt b 2 = 4 := by decide
  have hsign_dot : octaSignVec u₁ ⬝ᵥ octaSignVec u₂ = 1 := by
    simp only [dotProduct, octaSignVec_eq_int]
    norm_cast
    exact hdot_int u₁ i u₂ j hpair
  have hcross_num : ((octahedronVertices d.fst - octahedronVertices d.snd) ⨯₃
      octaSignVec u₁) ⬝ᵥ octaSignVec u₂ = 4 := by
    have hd_fst : d.fst = (octaSideFn u₁ i).fst :=
      congrArg (fun x : octaGraph.Dart ↦ x.fst) hi.symm
    have hd_snd : d.snd = (octaSideFn u₁ i).snd :=
      congrArg (fun x : octaGraph.Dart ↦ x.snd) hi.symm
    rw [hd_fst, hd_snd]
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      octahedronVertices_eq_int, octaSignVec_eq_int]
    norm_cast
    exact hcross_int u₁ i u₂ j hpair
  have hndot : octahedronNormals e.fst ⬝ᵥ octahedronNormals e.snd = 1 / 3 := by
    rw [octahedronNormals_apply e.fst, octahedronNormals_apply e.snd, smul_dotProduct,
      dotProduct_smul, show octahedronFaceEquiv e.fst = u₁ from rfl,
      show octahedronFaceEquiv e.snd = u₂ from rfl, hsign_dot, smul_eq_mul, smul_eq_mul]
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3ne]; linarith
  have hcross_dot : (dualDartAxisVec octahedronSurfaceEmbedding hstr ho hsd
      octahedronVertices e ⨯₃ octahedronNormals e.fst) ⬝ᵥ octahedronNormals e.snd =
      2 * √2 / 3 := by
    rw [dualDartAxisVec_def]; dsimp only
    rw [show octahedronSurfaceEmbedding.dualDartEquiv hstr ho hsd e = d from rfl,
      hd_side d.fst d.snd d.adj, octahedronNormals_apply e.fst, octahedronNormals_apply e.snd,
      show octahedronFaceEquiv e.fst = u₁ from rfl, show octahedronFaceEquiv e.snd = u₂ from rfl,
      LinearMap.map_smul₂, map_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross_num]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h2ne, h3ne]; nlinarith [h2, h3]
  have hexp_eq : Complex.exp (Complex.I * (dihedralAngle octahedronSurfaceEmbedding hstr ho hsd
      octahedronVertices octahedronNormals e : ℂ) / 2) =
      ((√6 / 3 : ℝ) : ℂ) + Complex.I * ((√3 / 3 : ℝ) : ℂ) := by
    rw [dihedralAngle_def]
    exact exp_half_orientedDihedralAngle_eq (hori.dualDartAxisVec_dot_self hsd e)
      (hori.dot_self_normal e.fst) (hori.dot_self_normal e.snd)
      (hori.dualDartAxisVec_dot_normal_fst hsd e) (hori.dualDartAxisVec_dot_normal_snd hsd e)
      (a := √6 / 3) (b := √3 / 3) (by positivity)
      (by
        have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        rw [hndot, div_pow, div_pow, h3, h6]; norm_num)
      (by
        have h23 : √6 * √3 = 3 * √2 := by
          rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 3 = 3 ^ 2 * 2 by norm_num,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [hcross_dot]; linarith)
  rw [livineBonzomDartWeight_def, hexp_eq, hphi_tan e, hphi_tan e.symm,
    Real.sqrt_mul_self (by positivity)]
  have h3c : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6eq : ((√6 : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) := by
    norm_cast; rw [← Real.sqrt_mul (by norm_num)]; norm_num
  push_cast
  rw [h6eq]
  field_simp [h3c]

/-! #### 3-Cube Dual (`Q₃`) Even-Subgraph Parameterization (shared with `BowtieCounterexample`) -/

/-- The 3-cube graph `Q₃` on `Fin 8`, isomorphic to the dual graph of
`octahedronSurfaceEmbedding`. -/
@[expose] def cubeGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.1 / 4 = v.1 / 4 ∧ ((u.1 + 1) % 4 = v.1 % 4 ∨ (v.1 + 1) % 4 = u.1 % 4)) ∨
    (u.1 % 4 = v.1 % 4 ∧ u ≠ v)
  symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by intro u h; fin_cases u <;> simp_all⟩

theorem cubeGraph_def (u v : Fin 8) :
    cubeGraph.Adj u v =
      ((u.1 / 4 = v.1 / 4 ∧ ((u.1 + 1) % 4 = v.1 % 4 ∨ (v.1 + 1) % 4 = u.1 % 4)) ∨
        (u.1 % 4 = v.1 % 4 ∧ u ≠ v)) := by rfl

@[simp, grind =]
theorem cubeGraph_adj_iff (u v : Fin 8) :
    cubeGraph.Adj u v ↔
      (u.1 / 4 = v.1 / 4 ∧ ((u.1 + 1) % 4 = v.1 % 4 ∨ (v.1 + 1) % 4 = u.1 % 4)) ∨
        (u.1 % 4 = v.1 % 4 ∧ u ≠ v) := by rfl

instance instDecidableRelCubeGraphAdj : DecidableRel cubeGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u.1 / 4 = v.1 / 4 ∧ ((u.1 + 1) % 4 = v.1 % 4 ∨ (v.1 + 1) % 4 = u.1 % 4)) ∨
    (u.1 % 4 = v.1 % 4 ∧ u ≠ v)))

theorem octa_dual_adj_iff (u v : Fin 8) :
    octahedronSurfaceEmbedding.dualGraph.Adj (octahedronFaceEquiv.symm u)
      (octahedronFaceEquiv.symm v) ↔ cubeGraph.Adj u v := by
  rw [octahedronSurfaceEmbedding.dualGraph_adj_iff_exists_dart isConsistentOrientation_octahedron]
  constructor
  · rintro ⟨_, d, hd1, hd2⟩
    obtain ⟨i, hi⟩ := octa_exists_side_of_faceOfDart hd1
    obtain ⟨j, hj⟩ := octa_exists_side_of_faceOfDart hd2
    have hp : (octaSideFn u i).symm = octaSideFn v j := by rw [hi, hj]
    have hdec : ∀ (a b : Fin 8) (k l : Fin 3),
        (octaSideFn a k).symm = octaSideFn b l → cubeGraph.Adj a b := by decide
    exact hdec u v i j hp
  · intro huv
    have hne : u ≠ v := huv.ne
    refine ⟨fun h ↦ hne (octahedronFaceEquiv.symm.injective h), ?_⟩
    have hex : ∀ a b : Fin 8, cubeGraph.Adj a b →
        ∃ (i j : Fin 3), (octaSideFn a i).symm = octaSideFn b j := by decide
    obtain ⟨i, j, hij⟩ := hex u v huv
    refine ⟨octaSideFn u i, ?_, ?_⟩
    · rw [← octa_side_eq u i, octahedronSurfaceEmbedding.faceOfDart_side]
    · rw [hij, ← octa_side_eq v j, octahedronSurfaceEmbedding.faceOfDart_side]

/-- Explicit `5`-bit parameterization of the `32` even subgraphs of `cubeGraph` (`Q₃`). -/
def cubeEvenSub : Bool × Bool × Bool × Bool × Bool → Finset (Sym2 (Fin 8))
  | ⟨a, b, c, d, e⟩ =>
    (if a then {s((0 : Fin 8), 1)} else ∅) ∪
    ((if b then {s((1 : Fin 8), 2)} else ∅) ∪
     ((if c then {s((2 : Fin 8), 3)} else ∅) ∪
      ((if d then {s((3 : Fin 8), 0)} else ∅) ∪
       ((if xor a d then {s((0 : Fin 8), 4)} else ∅) ∪
        ((if xor a b then {s((1 : Fin 8), 5)} else ∅) ∪
         ((if xor b c then {s((2 : Fin 8), 6)} else ∅) ∪
          ((if xor c d then {s((3 : Fin 8), 7)} else ∅) ∪
           ((if e then {s((4 : Fin 8), 5)} else ∅) ∪
            ((if xor e (xor a b) then {s((5 : Fin 8), 6)} else ∅) ∪
             ((if xor e (xor a c) then {s((6 : Fin 8), 7)} else ∅) ∪
              (if xor e (xor a d) then {s((7 : Fin 8), 4)} else ∅)))))))))))


instance instDecidableRelOctahedronDualAdj :
    DecidableRel octahedronSurfaceEmbedding.dualGraph.Adj :=
  fun u v ↦ decidable_of_iff (cubeGraph.Adj (octahedronFaceEquiv u) (octahedronFaceEquiv v))
    (by simpa using (octa_dual_adj_iff (octahedronFaceEquiv u) (octahedronFaceEquiv v)).symm)

/-- Edge-weight product of the `cubeEvenSub` even subgraph on `cubeGraph`. -/
def cubeEvenProd {R : Type*} [CommSemiring R] (w : Sym2 (Fin 8) → R) :
    Bool × Bool × Bool × Bool × Bool → R
  | ⟨a, b, c, d, e⟩ =>
    (if a then w s(0, 1) else 1) * (if b then w s(1, 2) else 1) *
    (if c then w s(2, 3) else 1) * (if d then w s(3, 0) else 1) *
    (if xor a d then w s(0, 4) else 1) * (if xor a b then w s(1, 5) else 1) *
    (if xor b c then w s(2, 6) else 1) * (if xor c d then w s(3, 7) else 1) *
    (if e then w s(4, 5) else 1) * (if xor e (xor a b) then w s(5, 6) else 1) *
    (if xor e (xor a c) then w s(6, 7) else 1) * (if xor e (xor a d) then w s(7, 4) else 1)

theorem mem_cubeEvenSub_iff (a b c d e : Bool) (s : Sym2 (Fin 8)) :
    s ∈ cubeEvenSub (a, b, c, d, e) ↔
      (s = s(0, 1) ∧ a = true) ∨ (s = s(1, 2) ∧ b = true) ∨
      (s = s(2, 3) ∧ c = true) ∨ (s = s(3, 0) ∧ d = true) ∨
      (s = s(0, 4) ∧ xor a d = true) ∨ (s = s(1, 5) ∧ xor a b = true) ∨
      (s = s(2, 6) ∧ xor b c = true) ∨ (s = s(3, 7) ∧ xor c d = true) ∨
      (s = s(4, 5) ∧ e = true) ∨ (s = s(5, 6) ∧ xor e (xor a b) = true) ∨
      (s = s(6, 7) ∧ xor e (xor a c) = true) ∨ (s = s(7, 4) ∧ xor e (xor a d) = true) := by
  simp only [cubeEvenSub, Finset.mem_union]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h) <;>
      split_ifs at h with hx <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at h
    · exact Or.inl ⟨h, hx⟩
    · exact Or.inr (Or.inl ⟨h, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hx⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, hx⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, hx⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, hx⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h, hx⟩))))))))))
  · rintro (⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ |
      ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩)
    · left; simp [hx]
    · right; left; simp [hx]
    · right; right; left; simp [hx]
    · right; right; right; left; simp [hx]
    · right; right; right; right; left; simp [hx]
    · right; right; right; right; right; left; simp [hx]
    · right; right; right; right; right; right; left; simp [hx]
    · right; right; right; right; right; right; right; left; simp [hx]
    · right; right; right; right; right; right; right; right; left; simp [hx]
    · right; right; right; right; right; right; right; right; right; left; simp [hx]
    · right; right; right; right; right; right; right; right; right; right; left; simp [hx]
    · right; right; right; right; right; right; right; right; right; right; right; simp [hx]

private lemma prod_union_ite_singleton {α β : Type*} [DecidableEq α] [CommMonoid β]
    {p : Bool} {a : α} {S : Finset α} (ha : a ∉ S) (f : α → β) :
    (∏ x ∈ (if p then {a} else ∅) ∪ S, f x) = (if p then f a else 1) * ∏ x ∈ S, f x := by
  cases p <;> simp [ha]

private lemma notMem_union_ite {α : Type*} [DecidableEq α] {p : Bool} {a b : α} {S : Finset α}
    (hab : a ≠ b) (ha : a ∉ S) : a ∉ (if p then {b} else ∅) ∪ S := by
  cases p <;> simp [hab, ha]

private lemma cubeEvenSub_prod {R : Type*} [CommSemiring R] (w : Sym2 (Fin 8) → R)
    (x : Bool × Bool × Bool × Bool × Bool) :
    (∏ s ∈ cubeEvenSub x, w s) = cubeEvenProd w x := by
  rcases x with ⟨a, b, c, d, e⟩
  dsimp only [cubeEvenSub, cubeEvenProd]
  repeat' rw [prod_union_ite_singleton (by
    repeat' apply notMem_union_ite (by decide)
    cases xor e (xor a d) <;> simp)]
  have hlast : (∏ x ∈ (if xor e (xor a d) then {s((7 : Fin 8), 4)} else ∅), w x) =
      if xor e (xor a d) then w s(7, 4) else 1 := by
    cases xor e (xor a d) <;> simp
  rw [hlast]; ring

private lemma even_card_three_iff {α : Type*} [DecidableEq α]
    {T : Finset α} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hsub : T ⊆ {a, b, c}) :
    Even T.card ↔ decide (a ∈ T) = xor (decide (b ∈ T)) (decide (c ∈ T)) := by
  have h1 : T = (if a ∈ T then {a} else ∅) ∪
      ((if b ∈ T then {b} else ∅) ∪ (if c ∈ T then {c} else ∅)) := by
    ext x; simp only [Finset.mem_union]
    constructor
    · intro hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | h2
      · left; simp [hx]
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · right; left; simp [hx]
        · rw [Finset.mem_singleton.mp h3] at hx ⊢; right; right; simp [hx]
    · rintro (h | h | h) <;> split_ifs at h with hm <;>
        simp only [Finset.mem_singleton, Finset.notMem_empty] at h <;> rwa [h]
  have hc : T.card = (if a ∈ T then 1 else 0) +
      ((if b ∈ T then 1 else 0) + (if c ∈ T then 1 else 0)) := by
    nth_rw 1 [h1]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [hbc]
    · split_ifs <;> simp [hab, hac]
  rw [hc]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> by_cases hcc : c ∈ T <;>
    simp only [ha, hb, hcc, ite_true, ite_false] <;> decide

private lemma cube_edge_cases {s : Sym2 (Fin 8)} (hs : s ∈ cubeGraph.edgeFinset) :
    s = s(0, 1) ∨ s = s(1, 2) ∨ s = s(2, 3) ∨ s = s(3, 0) ∨
    s = s(0, 4) ∨ s = s(1, 5) ∨ s = s(2, 6) ∨ s = s(3, 7) ∨
    s = s(4, 5) ∨ s = s(5, 6) ∨ s = s(6, 7) ∨ s = s(7, 4) := by
  rw [SimpleGraph.mem_edgeFinset] at hs
  induction s using Sym2.ind with | _ u v =>
  revert u v hs; decide

private lemma cube_vertex_parity {T : Finset (Sym2 (Fin 8))}
    (hT : T ⊆ cubeGraph.edgeFinset) (u : Fin 8) {e₁ e₂ e₃ : Sym2 (Fin 8)}
    (hu1 : u ∈ e₁) (hu2 : u ∈ e₂) (hu3 : u ∈ e₃)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hinc : ∀ s ∈ cubeGraph.edgeFinset, u ∈ s → s = e₁ ∨ s = e₂ ∨ s = e₃) :
    Even (T.filter (u ∈ ·)).card ↔
      decide (e₁ ∈ T) = xor (decide (e₂ ∈ T)) (decide (e₃ ∈ T)) := by
  have hsub : T.filter (u ∈ ·) ⊆ {e₁, e₂, e₃} := fun s hs ↦ by
    rw [Finset.mem_filter] at hs
    rcases hinc s (hT hs.1) hs.2 with rfl | rfl | rfl <;> simp
  rw [even_card_three_iff h12 h23 h13 hsub]
  have hf1 : decide (e₁ ∈ T.filter (u ∈ ·)) = decide (e₁ ∈ T) := by simp [hu1]
  have hf2 : decide (e₂ ∈ T.filter (u ∈ ·)) = decide (e₂ ∈ T) := by simp [hu2]
  have hf3 : decide (e₃ ∈ T.filter (u ∈ ·)) = decide (e₃ ∈ T) := by simp [hu3]
  rw [hf1, hf2, hf3]

private lemma cube_vertex_inc_cases (v : Fin 8) (s : Sym2 (Fin 8))
    (hs : s ∈ cubeGraph.edgeFinset) (hv : v ∈ s) :
    (v = 0 → s = s(0, 4) ∨ s = s(0, 1) ∨ s = s(3, 0)) ∧
    (v = 1 → s = s(1, 5) ∨ s = s(0, 1) ∨ s = s(1, 2)) ∧
    (v = 2 → s = s(2, 6) ∨ s = s(1, 2) ∨ s = s(2, 3)) ∧
    (v = 3 → s = s(3, 7) ∨ s = s(2, 3) ∨ s = s(3, 0)) ∧
    (v = 4 → s = s(0, 4) ∨ s = s(4, 5) ∨ s = s(7, 4)) ∧
    (v = 5 → s = s(5, 6) ∨ s = s(4, 5) ∨ s = s(1, 5)) ∧
    (v = 6 → s = s(6, 7) ∨ s = s(5, 6) ∨ s = s(2, 6)) ∧
    (v = 7 → s = s(7, 4) ∨ s = s(6, 7) ∨ s = s(3, 7)) := by
  rcases cube_edge_cases hs with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;>
      simp only [Fin.reduceEq, false_implies, true_implies, or_true, true_or, and_self]

private lemma cube_edge_mem_iff_eq {x : Bool × Bool × Bool × Bool × Bool} (a b c d e : Bool)
    (hx : x = (a, b, c, d, e)) :
    (decide (s((0 : Fin 8), 1) ∈ cubeEvenSub x) = a) ∧
    (decide (s((1 : Fin 8), 2) ∈ cubeEvenSub x) = b) ∧
    (decide (s((2 : Fin 8), 3) ∈ cubeEvenSub x) = c) ∧
    (decide (s((3 : Fin 8), 0) ∈ cubeEvenSub x) = d) ∧
    (decide (s((0 : Fin 8), 4) ∈ cubeEvenSub x) = xor a d) ∧
    (decide (s((1 : Fin 8), 5) ∈ cubeEvenSub x) = xor a b) ∧
    (decide (s((2 : Fin 8), 6) ∈ cubeEvenSub x) = xor b c) ∧
    (decide (s((3 : Fin 8), 7) ∈ cubeEvenSub x) = xor c d) ∧
    (decide (s((4 : Fin 8), 5) ∈ cubeEvenSub x) = e) ∧
    (decide (s((5 : Fin 8), 6) ∈ cubeEvenSub x) = xor e (xor a b)) ∧
    (decide (s((6 : Fin 8), 7) ∈ cubeEvenSub x) = xor e (xor a c)) ∧
    (decide (s((7 : Fin 8), 4) ∈ cubeEvenSub x) = xor e (xor a d)) := by
  subst hx
  simp only [mem_cubeEvenSub_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem cube_evenSubgraphPartition_eq {R : Type*} [CommSemiring R] (w : Sym2 (Fin 8) → R) :
    cubeGraph.evenSubgraphPartition w =
      ∑ x : Bool × Bool × Bool × Bool × Bool, cubeEvenProd w x := by
  rw [evenSubgraphPartition_def]
  have hsub_mem : ∀ x : Bool × Bool × Bool × Bool × Bool,
      cubeEvenSub x ⊆ cubeGraph.edgeFinset := by
    rintro ⟨a, b, c, d, e⟩ s hs
    rcases (mem_cubeEvenSub_iff a b c d e s).mp hs with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hmem : ∀ x : Bool × Bool × Bool × Bool × Bool,
      cubeEvenSub x ∈ cubeGraph.evenSubgraphs := by
    rintro ⟨a, b, c, d, e⟩
    rw [mem_evenSubgraphs_iff]
    refine ⟨hsub_mem (a, b, c, d, e), fun v ↦ ?_⟩
    have hm := cube_edge_mem_iff_eq a b c d e rfl
    have h0 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 0
      (e₁ := s(0, 4)) (e₂ := s(0, 1)) (e₃ := s(3, 0))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 0 s hs hv).1 rfl
    have h1 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 1
      (e₁ := s(1, 5)) (e₂ := s(0, 1)) (e₃ := s(1, 2))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 1 s hs hv).2.1 rfl
    have h2 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 2
      (e₁ := s(2, 6)) (e₂ := s(1, 2)) (e₃ := s(2, 3))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 2 s hs hv).2.2.1 rfl
    have h3 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 3
      (e₁ := s(3, 7)) (e₂ := s(2, 3)) (e₃ := s(3, 0))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 3 s hs hv).2.2.2.1 rfl
    have h4 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 4
      (e₁ := s(0, 4)) (e₂ := s(4, 5)) (e₃ := s(7, 4))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 4 s hs hv).2.2.2.2.1 rfl
    have h5 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 5
      (e₁ := s(5, 6)) (e₂ := s(4, 5)) (e₃ := s(1, 5))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 5 s hs hv).2.2.2.2.2.1 rfl
    have h6 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 6
      (e₁ := s(6, 7)) (e₂ := s(5, 6)) (e₃ := s(2, 6))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 6 s hs hv).2.2.2.2.2.2.1 rfl
    have h7 := cube_vertex_parity (hsub_mem (a, b, c, d, e)) 7
      (e₁ := s(7, 4)) (e₂ := s(6, 7)) (e₃ := s(3, 7))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 7 s hs hv).2.2.2.2.2.2.2 rfl
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
      fin_cases v <;> simp [Fin.ext_iff]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0, hm.2.2.2.2.1, hm.1, hm.2.2.2.1]
    · rw [h1, hm.2.2.2.2.2.1, hm.1, hm.2.1]
    · rw [h2, hm.2.2.2.2.2.2.1, hm.2.1, hm.2.2.1]
    · rw [h3, hm.2.2.2.2.2.2.2.1, hm.2.2.1, hm.2.2.2.1]
    · rw [h4, hm.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2]
      cases a <;> cases d <;> cases e <;> rfl
    · rw [h5, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.1]
    · rw [h6, hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.1]
      cases a <;> cases b <;> cases c <;> cases e <;> rfl
    · rw [h7, hm.2.2.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]
      cases a <;> cases c <;> cases d <;> cases e <;> rfl
  refine (Finset.sum_bij (fun x _ ↦ cubeEvenSub x) (fun x _ ↦ hmem x) ?_ ?_
    (fun x _ ↦ (cubeEvenSub_prod w x).symm)).symm
  · rintro ⟨a₁, b₁, c₁, d₁, e₁⟩ _ ⟨a₂, b₂, c₂, d₂, e₂⟩ _ hab
    have hm1 := cube_edge_mem_iff_eq a₁ b₁ c₁ d₁ e₁ rfl
    have hm2 := cube_edge_mem_iff_eq a₂ b₂ c₂ d₂ e₂ rfl
    have ha : a₁ = a₂ := by rw [← hm1.1, ← hm2.1, hab]
    have hb : b₁ = b₂ := by rw [← hm1.2.1, ← hm2.2.1, hab]
    have hc : c₁ = c₂ := by rw [← hm1.2.2.1, ← hm2.2.2.1, hab]
    have hd : d₁ = d₂ := by rw [← hm1.2.2.2.1, ← hm2.2.2.2.1, hab]
    have he : e₁ = e₂ := by
      rw [← hm1.2.2.2.2.2.2.2.2.1, ← hm2.2.2.2.2.2.2.2.2.1, hab]
    subst ha; subst hb; subst hc; subst hd; subst he; rfl
  · intro ω hω
    rw [mem_evenSubgraphs_iff] at hω
    let a := decide (s((0 : Fin 8), 1) ∈ ω)
    let b := decide (s((1 : Fin 8), 2) ∈ ω)
    let c := decide (s((2 : Fin 8), 3) ∈ ω)
    let d := decide (s((3 : Fin 8), 0) ∈ ω)
    let e := decide (s((4 : Fin 8), 5) ∈ ω)
    refine ⟨(a, b, c, d, e), Finset.mem_univ _, ?_⟩
    have h0 := (cube_vertex_parity hω.1 0 (e₁ := s(0, 4)) (e₂ := s(0, 1)) (e₃ := s(3, 0))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 0 s hs hv).1 rfl).mp (hω.2 0)
    have h1 := (cube_vertex_parity hω.1 1 (e₁ := s(1, 5)) (e₂ := s(0, 1)) (e₃ := s(1, 2))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 1 s hs hv).2.1 rfl).mp (hω.2 1)
    have h2 := (cube_vertex_parity hω.1 2 (e₁ := s(2, 6)) (e₂ := s(1, 2)) (e₃ := s(2, 3))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 2 s hs hv).2.2.1 rfl).mp (hω.2 2)
    have h3 := (cube_vertex_parity hω.1 3 (e₁ := s(3, 7)) (e₂ := s(2, 3)) (e₃ := s(3, 0))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 3 s hs hv).2.2.2.1 rfl).mp (hω.2 3)
    have h5 := (cube_vertex_parity hω.1 5 (e₁ := s(5, 6)) (e₂ := s(4, 5)) (e₃ := s(1, 5))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 5 s hs hv).2.2.2.2.2.1 rfl).mp (hω.2 5)
    have h6 := (cube_vertex_parity hω.1 6 (e₁ := s(6, 7)) (e₂ := s(5, 6)) (e₃ := s(2, 6))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 6 s hs hv).2.2.2.2.2.2.1 rfl).mp (hω.2 6)
    have h7 := (cube_vertex_parity hω.1 7 (e₁ := s(7, 4)) (e₂ := s(6, 7)) (e₃ := s(3, 7))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      fun s hs hv ↦ (cube_vertex_inc_cases 7 s hs hv).2.2.2.2.2.2.2 rfl).mp (hω.2 7)
    change decide (s((0 : Fin 8), 4) ∈ ω) = xor a d at h0
    change decide (s((1 : Fin 8), 5) ∈ ω) = xor a b at h1
    change decide (s((2 : Fin 8), 6) ∈ ω) = xor b c at h2
    change decide (s((3 : Fin 8), 7) ∈ ω) = xor c d at h3
    change decide (s((5 : Fin 8), 6) ∈ ω) = xor e (decide (s((1 : Fin 8), 5) ∈ ω)) at h5
    rw [h1] at h5
    change decide (s((6 : Fin 8), 7) ∈ ω) =
      xor (decide (s((5 : Fin 8), 6) ∈ ω)) (decide (s((2 : Fin 8), 6) ∈ ω)) at h6
    rw [h5, h2] at h6
    have h6' : decide (s((6 : Fin 8), 7) ∈ ω) = xor e (xor a c) := by
      rw [h6]; cases a <;> cases b <;> cases c <;> cases e <;> rfl
    change decide (s((7 : Fin 8), 4) ∈ ω) =
      xor (decide (s((6 : Fin 8), 7) ∈ ω)) (decide (s((3 : Fin 8), 7) ∈ ω)) at h7
    rw [h6', h3] at h7
    have h7' : decide (s((7 : Fin 8), 4) ∈ ω) = xor e (xor a d) := by
      rw [h7]; cases a <;> cases c <;> cases d <;> cases e <;> rfl
    have hm := cube_edge_mem_iff_eq a b c d e rfl
    ext s
    by_cases hs : s ∈ cubeGraph.edgeFinset
    · have hid : ∀ s₀ : Sym2 (Fin 8),
          (s₀ ∈ cubeEvenSub (a, b, c, d, e) ↔ s₀ ∈ ω) ↔
          decide (s₀ ∈ cubeEvenSub (a, b, c, d, e)) = decide (s₀ ∈ ω) := fun _ ↦ by
        simp [decide_eq_decide]
      rcases cube_edge_cases hs with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hid, hm.1]
      · rw [hid, hm.2.1]
      · rw [hid, hm.2.2.1]
      · rw [hid, hm.2.2.2.1]
      · rw [hid, hm.2.2.2.2.1, h0]
      · rw [hid, hm.2.2.2.2.2.1, h1]
      · rw [hid, hm.2.2.2.2.2.2.1, h2]
      · rw [hid, hm.2.2.2.2.2.2.2.1, h3]
      · rw [hid, hm.2.2.2.2.2.2.2.2.1]
      · rw [hid, hm.2.2.2.2.2.2.2.2.2.1, h5]
      · rw [hid, hm.2.2.2.2.2.2.2.2.2.2.1, h6']
      · rw [hid, hm.2.2.2.2.2.2.2.2.2.2.2, h7']
    · constructor
      · intro hsc; exact absurd (hsub_mem _ hsc) hs
      · intro hso; exact absurd (hω.1 hso) hs

/-- Direct evaluation confirming the regular octahedron Livine–Bonzom partition function vanishes:
`Z_{Q₃}(y₀) = (y₀² + 1)² (9 y₀⁴ - 2 y₀² + 1) = 0` at `y₀ = (√2 + i) / 3`. -/
theorem evenSubgraphPartition_octahedron :
    octahedronSurfaceEmbedding.dualGraph.evenSubgraphPartition
      (livineBonzomWeight octahedronSurfaceEmbedding isTriangulation_octahedron
        isConsistentOrientation_octahedron isSimpleDual_octahedron
        octahedronVertices octahedronNormals) = 0 := by
  let y₀ : ℂ := ((√2 : ℝ) + Complex.I) / 3
  have hw_const : ∀ s ∈ octahedronSurfaceEmbedding.dualGraph.edgeFinset,
      livineBonzomWeight octahedronSurfaceEmbedding isTriangulation_octahedron
        isConsistentOrientation_octahedron isSimpleDual_octahedron
        octahedronVertices octahedronNormals s = y₀ := by
    intro s hs
    rw [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with | _ u v =>
    let e : octahedronSurfaceEmbedding.dualGraph.Dart := ⟨(u, v), hs⟩
    change livineBonzomWeight octahedronSurfaceEmbedding isTriangulation_octahedron
      isConsistentOrientation_octahedron isSimpleDual_octahedron
      octahedronVertices octahedronNormals e.edge = y₀
    rw [livineBonzomWeight_dart_edge, livineBonzomDartWeight_octahedron]
  rw [evenSubgraphPartition_congr _ hw_const]
  let iso : cubeGraph ≃g octahedronSurfaceEmbedding.dualGraph :=
    { toEquiv := octahedronFaceEquiv.symm
      map_rel_iff' := fun {a b} ↦ octa_dual_adj_iff a b }
  rw [evenSubgraphPartition_iso iso, cube_evenSubgraphPartition_eq]
  have hsum : (∑ x : Bool × Bool × Bool × Bool × Bool, cubeEvenProd (fun _ ↦ y₀) x) =
      (y₀ ^ 2 + 1) ^ 2 * (9 * y₀ ^ 4 - 2 * y₀ ^ 2 + 1) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, cubeEvenProd, Bool.true_xor,
      Bool.false_xor, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    ring
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have h1 : 3 * y₀ - ((√2 : ℝ) : ℂ) = Complex.I := by dsimp only [y₀]; ring
  have hsq : (3 * y₀ - ((√2 : ℝ) : ℂ)) ^ 2 = -1 := by rw [h1, Complex.I_sq]
  have hroot1 : 9 * y₀ ^ 2 - 6 * ((√2 : ℝ) : ℂ) * y₀ + 3 = 0 := by
    linear_combination hsq - h2
  have hroot : 9 * y₀ ^ 4 - 2 * y₀ ^ 2 + 1 = 0 := by
    linear_combination (y₀ ^ 2 + (2 / 3 : ℂ) * ((√2 : ℝ) : ℂ) * y₀ + 1 / 3) * hroot1 +
      (4 : ℂ) * y₀ ^ 2 * h2
  rw [hsum, hroot, mul_zero]

/-! ### 2. Displayed Kac–Ward Matrix Without Non-Backtracking (`3d.tex:256–260`) -/

/-- The Kac–Ward transition matrix without the non-backtracking condition `d₂ ≠ d₁.symm`,
matching the displayed equation in `3d.tex` lines 256–260. -/
noncomputable def backtrackingKacWardMatrix {W : Type*} (H : SimpleGraph W)
    (z : W → ℂ) (x : H.Dart → ℂ) : Matrix H.Dart H.Dart ℂ :=
  fun d₁ d₂ ↦
    @ite ℂ (d₁.snd = d₂.fst) (Classical.propDecidable _)
      (x d₁.symm * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁ d₂)) 0

theorem backtrackingKacWardMatrix_def {W : Type*} (H : SimpleGraph W)
    (z : W → ℂ) (x : H.Dart → ℂ) :
    backtrackingKacWardMatrix H z x = fun d₁ d₂ ↦
      @ite ℂ (d₁.snd = d₂.fst) (Classical.propDecidable _)
        (x d₁.symm * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁ d₂)) 0 := by rfl

@[simp, grind =]
theorem backtrackingKacWardMatrix_apply {W : Type*} (H : SimpleGraph W)
    (z : W → ℂ) (x : H.Dart → ℂ) (d₁ d₂ : H.Dart) :
    backtrackingKacWardMatrix H z x d₁ d₂ =
      @ite ℂ (d₁.snd = d₂.fst) (Classical.propDecidable _)
        (x d₁.symm * x d₂ * Complex.exp (Complex.I / 2 * turningAngle z d₁ d₂)) 0 := by rfl

private def k3DartEquiv : Fin 3 ⊕ Fin 3 ≃ (⊤ : SimpleGraph (Fin 3)).Dart where
  toFun
    | Sum.inl 0 => ⟨(0, 1), by decide⟩
    | Sum.inl 1 => ⟨(1, 2), by decide⟩
    | Sum.inl 2 => ⟨(2, 0), by decide⟩
    | Sum.inr 0 => ⟨(1, 0), by decide⟩
    | Sum.inr 1 => ⟨(2, 1), by decide⟩
    | Sum.inr 2 => ⟨(0, 2), by decide⟩
  invFun
    | ⟨(0, 1), _⟩ => Sum.inl 0 | ⟨(1, 2), _⟩ => Sum.inl 1 | ⟨(2, 0), _⟩ => Sum.inl 2
    | ⟨(1, 0), _⟩ => Sum.inr 0 | ⟨(2, 1), _⟩ => Sum.inr 1 | ⟨(0, 2), _⟩ => Sum.inr 2
    | ⟨(0, 0), h⟩ => (h rfl).elim | ⟨(1, 1), h⟩ => (h rfl).elim | ⟨(2, 2), h⟩ => (h rfl).elim
  left_inv := by intro x; rcases x with i | i <;> fin_cases i <;> rfl
  right_inv := by rintro ⟨⟨a, b⟩, h⟩; fin_cases a <;> fin_cases b <;> first | rfl | cases h rfl

theorem exists_backtrackingKacWardMatrix_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let z : Fin 3 → ℂ := ![0, 1, Complex.I]
    let x : G.Dart → ℂ := 1
    let xUndir : Sym2 (Fin 3) → ℂ := 1
    (∀ d : G.Dart, x d * x d.symm = xUndir d.edge) ∧
      (1 - backtrackingKacWardMatrix G z x).det = 20 ∧
      (G.evenSubgraphPartition xUndir) ^ 2 = 4 ∧
      (1 - backtrackingKacWardMatrix G z x).det ≠ (G.evenSubgraphPartition xUndir) ^ 2 := by
  intro G z x xUndir
  have hZ : G.evenSubgraphPartition xUndir ^ 2 = 4 := by
    rw [SimpleGraph.evenSubgraphPartition_completeGraph_fin3]
    simp [xUndir]; norm_num
  have hdet : (1 - backtrackingKacWardMatrix G z x).det = 20 := by
    set α : ℂ := Complex.exp (Complex.I / 2 * Complex.arg (-1 + Complex.I))
    set β : ℂ := Complex.exp (Complex.I / 2 * (π / 2))
    have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
    have hβ_ne : β ≠ 0 := Complex.exp_ne_zero _
    have harg_neg1 : Complex.exp (Complex.I / 2 * (Complex.arg (-1) : ℂ)) = Complex.I := by
      rw [Complex.arg_neg_one, show Complex.I / 2 * (π : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have harg_half : Complex.arg ((-1 + Complex.I) / 2) = Complex.arg (-1 + Complex.I) := by
      rw [div_eq_mul_inv, mul_comm, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
      exact Complex.arg_real_mul (-1 + Complex.I) (by positivity)
    have harg_conj : Complex.arg (-1 - Complex.I) = -Complex.arg (-1 + Complex.I) := by
      have hc : (-1 - Complex.I : ℂ) = starRingEnd ℂ (-1 + Complex.I) := by
        apply Complex.ext <;> simp
      have hne_pi : Complex.arg (-1 + Complex.I) ≠ π := by
        intro h; have := (Complex.arg_eq_pi_iff.mp h).2; simp at this
      rw [hc, Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi]
    have harg_conj_half : Complex.arg ((-1 - Complex.I) / 2) = -Complex.arg (-1 + Complex.I) := by
      rw [div_eq_mul_inv, mul_comm, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.arg_real_mul _ (by positivity), harg_conj]
    have hα_inv : Complex.exp (Complex.I / 2 * (-Complex.arg (-1 + Complex.I) : ℂ)) = α⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hβ_inv : Complex.exp (Complex.I / 2 * (-(π / 2 : ℝ) : ℂ)) = β⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have hα2β : α ^ 2 * β = -1 := by
      have hα2 : α ^ 2 = (-1 + Complex.I) / ((√2 : ℝ) : ℂ) := by
        have hnorm : ‖(-1 + Complex.I : ℂ)‖ = √2 := by
          rw [Complex.norm_def, Complex.normSq_apply]; norm_num
        have hmul := Complex.norm_mul_exp_arg_mul_I (-1 + Complex.I)
        rw [hnorm] at hmul
        have h2ne : ((√2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hexp : α ^ 2 = Complex.exp ((Complex.arg (-1 + Complex.I) : ℂ) * Complex.I) := by
          dsimp only [α]; rw [sq, ← Complex.exp_add]; congr 1; ring
        exact hexp.trans (eq_div_of_mul_eq h2ne (by rw [mul_comm]; exact hmul))
      have hβ_val : β = (1 + Complex.I) / ((√2 : ℝ) : ℂ) := by
        have hexp : β = Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := by
          dsimp only [β]; congr 1; push_cast; ring
        rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_four, Real.sin_pi_div_four]
        have h2ne : ((√2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
        have h2sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
        push_cast; field_simp [h2ne]; linear_combination (1 + Complex.I) * h2sq
      rw [hα2, hβ_val]
      have h2ne : ((√2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h2sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      field_simp [h2ne]
      calc (-1 + Complex.I) * (1 + Complex.I) = -2 := by ring_nf; rw [Complex.I_sq]; ring
        _ = -((√2 : ℝ) : ℂ) ^ 2 := by rw [h2sq]
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, -α, 0], ![0, 1, -α], ![-β, 0, 1]]
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, -β⁻¹], ![-α⁻¹, 1, 0], ![0, -α⁻¹, 1]]
    let B : Matrix (Fin 3) (Fin 3) ℂ := -Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    have hdiag : ∀ d : G.Dart, (1 - backtrackingKacWardMatrix G z x) d d = 1 := fun d ↦ by
      simp [backtrackingKacWardMatrix_apply, d.adj.ne.symm]
    have hzero : ∀ d₁ d₂ : G.Dart, d₁ ≠ d₂ → d₁.snd ≠ d₂.fst →
        (1 - backtrackingKacWardMatrix G z x) d₁ d₂ = 0 := fun d₁ d₂ hne hsf ↦ by
      simp [backtrackingKacWardMatrix_apply, hne, hsf]
    have hentry : ∀ d₁ d₂ : G.Dart, d₁ ≠ d₂ → d₁.snd = d₂.fst →
        (1 - backtrackingKacWardMatrix G z x) d₁ d₂ =
          -Complex.exp (Complex.I / 2 *
            (Complex.arg ((z d₂.snd - z d₂.fst) / (z d₁.snd - z d₁.fst)) : ℂ)) :=
      fun d₁ d₂ hne hsf ↦ by
        simp [backtrackingKacWardMatrix_apply, hne, hsf, x, SimpleGraph.turningAngle_def]
    have hz_inj : Function.Injective z := by
      intro a b h
      fin_cases a <;> fin_cases b
      all_goals first
        | rfl
        | (exfalso
           have hr := congrArg Complex.re h
           have hi := congrArg Complex.im h
           simp [z] at hr hi)
    have hback : ∀ d : G.Dart, (1 - backtrackingKacWardMatrix G z x) d d.symm = -Complex.I := by
      intro d
      have hne : d ≠ d.symm := fun h ↦ d.adj.ne (congrArg (fun q : G.Dart ↦ q.fst) h)
      have hzne : z d.snd - z d.fst ≠ 0 := sub_ne_zero.mpr (hz_inj.ne d.adj.ne.symm)
      have hq : (z d.symm.snd - z d.symm.fst) / (z d.snd - z d.fst) = -1 := by
        change (z d.fst - z d.snd) / (z d.snd - z d.fst) = -1
        exact div_eq_iff hzne |>.mpr (by ring)
      rw [hentry d d.symm hne rfl, hq, harg_neg1]
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by
      fin_cases k <;> simp [Fin.ext_iff]
    have hreidx : (1 - backtrackingKacWardMatrix G z x).submatrix k3DartEquiv k3DartEquiv =
        Matrix.fromBlocks A B B D := by
      ext r c
      rcases r with i | i <;> rcases c with j | j
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, k3DartEquiv,
          Equiv.coe_fn_mk]
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
          simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
        · exact hdiag _
        · rw [hentry _ _ (by simp [SimpleGraph.Dart.ext_iff]) rfl]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hq : ((Complex.I - 1) / (1 - 0) : ℂ) = -1 + Complex.I := by ring
          rw [hq]
        · exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · exact hdiag _
        · rw [hentry _ _ (by simp [SimpleGraph.Dart.ext_iff]) rfl]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hq : ((0 - Complex.I) / (Complex.I - 1) : ℂ) = (-1 + Complex.I) / 2 := by
            have hne : (Complex.I - 1 : ℂ) ≠ 0 := by
              intro h0; have := congrArg Complex.re h0; simp at this
            field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
          rw [hq, harg_half]
        · rw [hentry _ _ (by simp [SimpleGraph.Dart.ext_iff]) rfl]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hq : ((1 - 0) / (0 - Complex.I) : ℂ) = Complex.I := by
            field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
          rw [hq, Complex.arg_I]; dsimp only [β]; push_cast; rfl
        · exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · exact hdiag _
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, k3DartEquiv,
          Equiv.coe_fn_mk]
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
          exact hback ⟨(0, 1), by decide⟩
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
          exact hback ⟨(1, 2), by decide⟩
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
          exact hback ⟨(2, 0), by decide⟩
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, k3DartEquiv,
          Equiv.coe_fn_mk]
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
          exact hback ⟨(1, 0), by decide⟩
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
          exact hback ⟨(2, 1), by decide⟩
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero]
          exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · simp only [B, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
          exact hback ⟨(0, 2), by decide⟩
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, k3DartEquiv,
          Equiv.coe_fn_mk]
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
          simp only [D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
        · exact hdiag _
        · exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · rw [hentry _ _ (by simp [SimpleGraph.Dart.ext_iff]) rfl]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hq : ((Complex.I - 0) / (0 - 1) : ℂ) = -Complex.I := by ring
          rw [hq, Complex.arg_neg_I, Complex.ofReal_neg, hβ_inv]
        · rw [hentry _ _ (by simp [SimpleGraph.Dart.ext_iff]) rfl]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hq : ((0 - 1) / (1 - Complex.I) : ℂ) = (-1 - Complex.I) / 2 := by
            have hne : (1 - Complex.I : ℂ) ≠ 0 := by
              intro h0; have := congrArg Complex.re h0; simp at this
            field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
          rw [hq, harg_conj_half, Complex.ofReal_neg, hα_inv]
        · exact hdiag _
        · exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · exact hzero _ _ (by simp [SimpleGraph.Dart.ext_iff]) (by decide)
        · rw [hentry _ _ (by simp [SimpleGraph.Dart.ext_iff]) rfl]
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hq : ((1 - Complex.I) / (Complex.I - 0) : ℂ) = -1 - Complex.I := by
            field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
          rw [hq, harg_conj, Complex.ofReal_neg, hα_inv]
        · exact hdiag _
    have hdet_eq : (1 - backtrackingKacWardMatrix G z x).det = (Matrix.fromBlocks A B B D).det := by
      rw [← hreidx, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    let L : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
      Matrix.fromBlocks 1 (-Complex.I • A) 0 1
    let R : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
      Matrix.fromBlocks 0 (-1) 1 0
    have hLdet : L.det = 1 := by
      simp [L, Matrix.det_fromBlocks_zero₂₁]
    have hRdet : R.det = 1 := by
      have hfac : R = Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) (-1) 0 1 *
          Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks 1 (-1) 0 1 := by
        simp [R, Matrix.fromBlocks_multiply]
      rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_fromBlocks_zero₁₂]
      simp
    have hprod : L * Matrix.fromBlocks A B B D * R =
        Matrix.fromBlocks (-Complex.I • (1 + A * D)) 0 D (Complex.I • 1) := by
      have hB1 : (-Complex.I • A) * B = -A := by
        simp [B, smul_smul]
      have hBD : B + (-Complex.I • A) * D = -Complex.I • (1 + A * D) := by
        simp [B, smul_add]
      have hBneg : B * (-1) = Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        simp [B]
      simp only [L, R, Matrix.fromBlocks_multiply, one_mul, mul_one, zero_mul, mul_zero,
        add_zero, zero_add, hB1, add_neg_cancel, hBD, hBneg]
    have hdet_mul := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, hLdet, hRdet, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin] at hdet_mul
    have hIpow : (-Complex.I) ^ 3 * (Complex.I ^ 3 * 1) = 1 := by
      ring_nf; rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]; norm_num
    have hdet_red : (Matrix.fromBlocks A B B D).det = (1 + A * D).det := by
      calc (Matrix.fromBlocks A B B D).det
        _ = (-Complex.I) ^ 3 * (1 + A * D).det * (Complex.I ^ 3 * 1) := hdet_mul
        _ = ((-Complex.I) ^ 3 * (Complex.I ^ 3 * 1)) * (1 + A * D).det := by ring
        _ = (1 + A * D).det := by rw [hIpow, one_mul]
    rw [hdet_red]
    have hAD : 1 + A * D =
        Matrix.of ![![3, -α, -β⁻¹], ![-α⁻¹, 3, -α], ![-β, -α⁻¹, 3]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, D, mul_inv_cancel₀ hα_ne, mul_inv_cancel₀ hβ_ne] <;> norm_num
    rw [hAD, Matrix.det_fin_three]
    have hα2β_inv : α⁻¹ ^ 2 * β⁻¹ = -1 := by
      have : (α ^ 2 * β) * (α⁻¹ ^ 2 * β⁻¹) = 1 := by
        calc (α ^ 2 * β) * (α⁻¹ ^ 2 * β⁻¹)
          _ = (α * α⁻¹) ^ 2 * (β * β⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hα_ne, mul_inv_cancel₀ hβ_ne]; norm_num
      rw [hα2β] at this; linear_combination -this
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hα2β - hα2β_inv + (-3) * (mul_inv_cancel₀ hα_ne) +
      (-3) * (mul_inv_cancel₀ hα_ne) + (-3) * (mul_inv_cancel₀ hβ_ne)
  refine ⟨fun _ ↦ by simp [x, xUndir], hdet, hZ, ?_⟩
  rw [hdet, hZ]; norm_num

end Papers.arxiv_2409_19639
