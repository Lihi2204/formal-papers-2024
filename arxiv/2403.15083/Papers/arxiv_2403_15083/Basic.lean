module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Gonzalez-Diaz, Miguel A.
   Gutiérrez-Naranjo, Eduardo Paluzo-Hidalgo, "SIMAP: A simplicial-map layer for neural
   networks", arXiv:2403.15083 (v1), https://arxiv.org/abs/2403.15083v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

/-!
# Combinatorial Topology, Barycentric Coordinates, and Subdivisions

This module formalizes the topological and geometric background from Section 2 of Rocio
Gonzalez-Diaz, Miguel A. Gutiérrez-Naranjo, and Eduardo
Paluzo-Hidalgo, *"SIMAP: A simplicial-map layer for neural networks"* (`arXiv:2403.15083v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15083.simplexDim`, `Papers.arxiv_2403_15083.IsMaximalSimplex`:
  combinatorial dimension and maximality (facets) of simplices in an abstract simplicial complex.
- `Papers.arxiv_2403_15083.simplexCoords`: barycentric coordinate tuple of a point with respect
  to an ordered affine simplex `Affine.Simplex`.
- `Papers.arxiv_2403_15083.simplexBarycentricCoord`,
  `Papers.arxiv_2403_15083.simplexBarycentricCoord_unique`,
  `Papers.arxiv_2403_15083.simplexBarycentricCoord_eq_of_mem_faces`: barycentric coordinates on
  a face of a geometric simplicial complex, their uniqueness, and agreement across overlapping
  faces.
- `Papers.arxiv_2403_15083.complexBarycentricCoord`,
  `Papers.arxiv_2403_15083.indexedBarycentricCoord`: globally well-defined barycentric
  coordinates on the polyhedron `K.space` and their indexed vector representation with respect to
  an injective vertex enumeration.
- `Papers.arxiv_2403_15083.iterSubdivData`, `Papers.arxiv_2403_15083.SubdivVertex`,
  `Papers.arxiv_2403_15083.iterSubdivComplex`, `Papers.arxiv_2403_15083.iterSubdivHomeomorph`:
  iterated barycentric subdivision $\mathrm{Sd}^k K$ and its realization homeomorphism onto $|K|$.
- `Papers.arxiv_2403_15083.subdivVertexEmbed`,
  `Papers.arxiv_2403_15083.subdivVertexEmbed_succ_eq_smul_sum`,
  `Papers.arxiv_2403_15083.subdivGeomComplex`: geometric embedding of iterated subdivision
  vertices as face barycenters and the induced Euclidean geometric simplicial complex.
- `Papers.arxiv_2403_15083.simplicialEuclideanMap`,
  `Papers.arxiv_2403_15083.continuous_simplicialEuclideanMap`: continuous Euclidean realization
  of a simplicial vertex map and its facewise barycentric combination formula.
- `Papers.arxiv_2403_15083.exampleTriangleVertices`,
  `Papers.arxiv_2403_15083.exampleTriangleSimplex`,
  `Papers.arxiv_2403_15083.card_subdivVertex_fin_three_zero`,
  `Papers.arxiv_2403_15083.card_subdivVertex_fin_three_one`,
  `Papers.arxiv_2403_15083.card_subdivVertex_fin_three_two`: formalization of the planar
  triangle subdivision and barycentric coordinate computations in `\label{example:barycentric}`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:background}`, lines 130–255):
  - Abstract simplicial complexes, simplex dimension, faces, and maximal simplices (lines 136–144):
    `AbstractSimplicialComplex`, `simplexDim`, `IsMaximalSimplex`.
  - Geometric simplicial complexes, closed simplices $|\sigma|$, polyhedron $|K|$, and barycentric
    coordinates $b(x)$ and $\xi(x)$ (lines 145–159, 172–188):
    `Geometry.SimplicialComplex`, `simplexCoords`, `simplexBarycentricCoord`,
    `complexBarycentricCoord`, `indexedBarycentricCoord`.
  - Barycentric subdivision $\mathrm{Sd} K$, face barycenters $\mathrm{bar}\,\sigma$, and iterated
    subdivision $\mathrm{Sd}^k K$ (lines 160–170):
    `TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision`, `iterSubdivData`,
    `SubdivVertex`, `iterSubdivComplex`, `iterSubdivHomeomorph`, `subdivVertexEmbed`,
    `subdivGeomComplex`.
  - Worked triangle example (`\label{example:barycentric}`, lines 196–230):
    `exampleTriangleVertices`, `exampleTriangleSimplex`, `card_subdivVertex_fin_three_zero`,
    `card_subdivVertex_fin_three_one`, `card_subdivVertex_fin_three_two`,
    `card_realizationCell_subdiv_fin_three_zero`, `card_realizationCell_subdiv_fin_three_one`,
    `card_realizationCell_subdiv_fin_three_two`, `exampleSubdivVertices`,
    `exampleSubdivSimplex012`, `simplexCoords_examplePoint_triangle`,
    `simplexCoords_examplePoint_subdiv012`, `indexedBarycentricCoord_examplePoint_subdiv`.
  - Vertex maps and continuous simplicial maps (lines 232–243):
    `PreAbstractSimplicialComplex.SimplicialMap`, `simplicialEuclideanMap`,
    `continuous_simplicialEuclideanMap`, `simplicialEuclideanMap_faceInclusion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_15083

open Finset Set TauCeti TauCeti.SetLike

universe u

section CombinatorialSimplices

variable {V : Type u}

/-- The combinatorial dimension of a finite vertex set $\sigma$, defined as $|\sigma| - 1$. -/
def simplexDim (σ : Finset V) : ℕ := σ.card - 1

/-- Definitional unfolding of `simplexDim`. -/
theorem simplexDim_def (σ : Finset V) : simplexDim σ = σ.card - 1 := rfl

/-- A singleton vertex set has combinatorial dimension $0$. -/
@[simp, grind =]
theorem simplexDim_singleton (v : V) : simplexDim ({v} : Finset V) = 0 := by simp [simplexDim]

/-- For a nonempty simplex $\sigma$, its cardinality equals `simplexDim σ + 1`. -/
theorem card_eq_simplexDim_add_one {σ : Finset V} (hσ : σ.Nonempty) :
    σ.card = simplexDim σ + 1 := by
  have hpos : 0 < σ.card := hσ.card_pos; simp only [simplexDim]; omega

/-- A simplex $\sigma$ of an abstract simplicial complex $K$ is maximal (a facet) if it is not a
proper face of any simplex in $K$. -/
def IsMaximalSimplex (K : AbstractSimplicialComplex V) (σ : Finset V) : Prop :=
  σ ∈ K ∧ ∀ ⦃τ : Finset V⦄, τ ∈ K → σ ⊆ τ → σ = τ

/-- Definitional unfolding of `IsMaximalSimplex`. -/
theorem isMaximalSimplex_def (K : AbstractSimplicialComplex V) (σ : Finset V) :
    IsMaximalSimplex K σ ↔ σ ∈ K ∧ ∀ ⦃τ : Finset V⦄, τ ∈ K → σ ⊆ τ → σ = τ := Iff.rfl

/-- Characterization of `IsMaximalSimplex` in terms of strict subset inclusion. -/
theorem isMaximalSimplex_iff (K : AbstractSimplicialComplex V) (σ : Finset V) :
    IsMaximalSimplex K σ ↔ σ ∈ K ∧ ¬∃ τ ∈ K, σ ⊂ τ := by
  refine ⟨fun ⟨hσ, hmax⟩ ↦ ⟨hσ, fun ⟨τ, hτ, hlt⟩ ↦ hlt.ne (hmax hτ hlt.le)⟩,
    fun ⟨hσ, hno⟩ ↦ ⟨hσ, fun τ hτ hsub ↦ ?_⟩⟩
  by_contra hne; exact hno ⟨τ, hτ, lt_of_le_of_ne hsub hne⟩

/-- In the full abstract simplicial complex on a nonempty finite vertex type, `Finset.univ` is a
maximal simplex. -/
theorem isMaximalSimplex_top_univ [Fintype V] [Nonempty V] :
    IsMaximalSimplex (⊤ : AbstractSimplicialComplex V) Finset.univ :=
  ⟨Finset.univ_nonempty, fun _ _ hsub ↦ Finset.Subset.antisymm hsub (Finset.subset_univ _)⟩

end CombinatorialSimplices

section BarycentricCoordinates

/-- Barycentric coordinate vector $(b_0(x), \dots, b_d(x))$ of a point $x$ with respect to an
ordered affine $d$-simplex $s$, extended by $0$ outside `s.closedSimplex`. -/
noncomputable def simplexCoords {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) (x : V) (i : Fin (d + 1)) : ℝ := by
  classical
  exact if hx : x ∈ s.closedSimplex then (s.barycentricEquiv.symm ⟨x, hx⟩).1 i else 0

/-- Evaluation of `simplexCoords` for a point inside `s.closedSimplex`. -/
theorem simplexCoords_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) {x : V} (hx : x ∈ s.closedSimplex) (i : Fin (d + 1)) :
    simplexCoords s x i = (s.barycentricEquiv.symm ⟨x, hx⟩).1 i := by
  classical
  simp [simplexCoords, hx]

/-- Evaluation of `simplexCoords` for a point outside `s.closedSimplex`. -/
theorem simplexCoords_of_notMem {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) {x : V} (hx : x ∉ s.closedSimplex) (i : Fin (d + 1)) :
    simplexCoords s x i = 0 := by
  classical
  simp [simplexCoords, hx]

/-- Barycentric coordinates with respect to an affine simplex are always nonnegative. -/
theorem simplexCoords_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) (x : V) (i : Fin (d + 1)) : 0 ≤ simplexCoords s x i := by
  by_cases hx : x ∈ s.closedSimplex
  · rw [simplexCoords_of_mem s hx]; exact (s.barycentricEquiv.symm ⟨x, hx⟩).2.1 i
  · rw [simplexCoords_of_notMem s hx]

/-- For every point in the closed simplex $\Delta(s)$, its barycentric coordinates sum to $1$. -/
theorem sum_simplexCoords {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) {x : V} (hx : x ∈ s.closedSimplex) :
    ∑ i, simplexCoords s x i = 1 := by
  simp_rw [simplexCoords_of_mem s hx]; exact (s.barycentricEquiv.symm ⟨x, hx⟩).2.2

/-- Every point $x \in \Delta(s)$ is recovered as the convex combination of the vertices of $s$
weighted by `simplexCoords s x`. -/
theorem sum_simplexCoords_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) {x : V} (hx : x ∈ s.closedSimplex) :
    ∑ i, simplexCoords s x i • s.points i = x := by
  simp_rw [simplexCoords_of_mem s hx]; exact s.sum_barycentricEquiv_symm_smul ⟨x, hx⟩

/-- Any nonnegative weight tuple summing to $1$ whose vertex combination equals $x$ coincides with
`simplexCoords s x`. -/
theorem simplexCoords_eq_of_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (s : Affine.Simplex ℝ V d) {x : V} {α : Fin (d + 1) → ℝ}
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1) (hx : ∑ i, α i • s.points i = x) :
    simplexCoords s x = α := by
  have hxmem : x ∈ s.closedSimplex := s.mem_closedSimplex_iff.mpr ⟨α, h0, h1, hx⟩
  ext i; rw [simplexCoords_of_mem s hxmem]
  exact congrFun (congrArg Subtype.val
    ((s.barycentricEquiv_symm_apply_eq_iff ⟨x, hxmem⟩ ⟨α, h0, h1⟩).mpr hx)) i

variable {n : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin n)
local notation "GeomComplex" => Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))

/-- Canonical equivalence indexing the vertices of a face $\sigma \in K.\mathrm{faces}$ by
$\mathrm{Fin}((|\sigma| - 1) + 1)$. -/
noncomputable def faceSimplexEquiv (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces) :
    Fin ((σ.card - 1) + 1) ≃ σ :=
  (finCongr (Nat.sub_add_cancel (K.nonempty_of_mem_faces hσ).card_pos)).trans σ.equivFin.symm

/-- The affine $(|\sigma| - 1)$-simplex associated to a face $\sigma$ of a geometric simplicial
complex $K$ in $\mathbb{R}^n$. -/
noncomputable def faceSimplex (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces) :
    Affine.Simplex ℝ Euc (σ.card - 1) where
  points j := (faceSimplexEquiv K hσ j).1
  independent := (affineIndependent_equiv (faceSimplexEquiv K hσ)).mpr (K.indep hσ)

/-- The vertex range of `faceSimplex K hσ` is the underlying vertex set of $\sigma$. -/
theorem range_faceSimplex_points (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces) :
    Set.range (faceSimplex K hσ).points = (σ : Set Euc) := by
  ext w; simp only [faceSimplex, Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (faceSimplexEquiv K hσ j).2,
    fun hw ↦ ⟨(faceSimplexEquiv K hσ).symm ⟨w, hw⟩,
      congrArg Subtype.val ((faceSimplexEquiv K hσ).apply_symm_apply ⟨w, hw⟩)⟩⟩

/-- The closed simplex of `faceSimplex K hσ` coincides with the convex hull of $\sigma$. -/
theorem faceSimplex_closedSimplex (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces) :
    (faceSimplex K hσ).closedSimplex = convexHull ℝ (σ : Set Euc) := by
  rw [Affine.Simplex.closedSimplex_def, range_faceSimplex_points]

/-- Barycentric coordinate function of $x \in \mathbb{R}^n$ with respect to a face
$\sigma \in K.\mathrm{faces}$, returning $0$ if $w \notin \sigma$ or
$x \notin \mathrm{conv}(\sigma)$. -/
noncomputable def simplexBarycentricCoord (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    (x w : Euc) : ℝ := by
  classical
  exact if hx : x ∈ convexHull ℝ (σ : Set Euc) then
    if hw : w ∈ σ then
      simplexCoords (faceSimplex K hσ) x ((faceSimplexEquiv K hσ).symm ⟨w, hw⟩)
    else 0
  else 0

/-- Evaluation of `simplexBarycentricCoord` for $x \in \mathrm{conv}(\sigma)$ and $w \in \sigma$. -/
theorem simplexBarycentricCoord_of_mem (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) {w : Euc} (hw : w ∈ σ) :
    simplexBarycentricCoord K hσ x w =
      simplexCoords (faceSimplex K hσ) x ((faceSimplexEquiv K hσ).symm ⟨w, hw⟩) := by
  classical
  simp [simplexBarycentricCoord, hx, hw]

/-- Face barycentric coordinates vanish outside the face $\sigma$. -/
theorem simplexBarycentricCoord_eq_zero_of_notMem (K : GeomComplex) {σ : Finset Euc}
    (hσ : σ ∈ K.faces) (x : Euc) {w : Euc} (hw : w ∉ σ) :
    simplexBarycentricCoord K hσ x w = 0 := by
  classical
  simp [simplexBarycentricCoord, hw]

/-- Face barycentric coordinates vanish when $x \notin \mathrm{conv}(\sigma)$. -/
theorem simplexBarycentricCoord_eq_zero_of_notMem_convexHull (K : GeomComplex) {σ : Finset Euc}
    (hσ : σ ∈ K.faces) {x : Euc} (hx : x ∉ convexHull ℝ (σ : Set Euc)) (w : Euc) :
    simplexBarycentricCoord K hσ x w = 0 := by
  classical
  simp [simplexBarycentricCoord, hx]

/-- Face barycentric coordinates are always nonnegative. -/
theorem simplexBarycentricCoord_nonneg (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    (x w : Euc) : 0 ≤ simplexBarycentricCoord K hσ x w := by
  by_cases hx : x ∈ convexHull ℝ (σ : Set Euc)
  · by_cases hw : w ∈ σ
    · rw [simplexBarycentricCoord_of_mem K hσ hx hw]; exact simplexCoords_nonneg _ x _
    · rw [simplexBarycentricCoord_eq_zero_of_notMem K hσ x hw]
  · rw [simplexBarycentricCoord_eq_zero_of_notMem_convexHull K hσ hx w]

/-- For $x \in \mathrm{conv}(\sigma)$, its barycentric coordinates with respect to $\sigma$ sum to
$1$. -/
theorem sum_simplexBarycentricCoord (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) :
    ∑ w ∈ σ, simplexBarycentricCoord K hσ x w = 1 := by
  have hx' : x ∈ (faceSimplex K hσ).closedSimplex := (faceSimplex_closedSimplex K hσ).symm ▸ hx
  rw [← Finset.sum_coe_sort σ]
  exact (Fintype.sum_equiv (faceSimplexEquiv K hσ)
    (fun j ↦ simplexCoords (faceSimplex K hσ) x j)
    (fun w : σ ↦ simplexBarycentricCoord K hσ x w.1)
    (fun j ↦ by
      rw [simplexBarycentricCoord_of_mem K hσ hx (faceSimplexEquiv K hσ j).2,
        Equiv.symm_apply_apply])).symm.trans (sum_simplexCoords (faceSimplex K hσ) hx')

/-- For $x \in \mathrm{conv}(\sigma)$, the convex combination of the vertices of $\sigma$ with
weights `simplexBarycentricCoord K hσ x` recovers $x$. -/
theorem sum_simplexBarycentricCoord_smul (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) :
    ∑ w ∈ σ, simplexBarycentricCoord K hσ x w • w = x := by
  have hx' : x ∈ (faceSimplex K hσ).closedSimplex := (faceSimplex_closedSimplex K hσ).symm ▸ hx
  rw [← Finset.sum_coe_sort σ]
  exact (Fintype.sum_equiv (faceSimplexEquiv K hσ)
    (fun j ↦ simplexCoords (faceSimplex K hσ) x j • (faceSimplex K hσ).points j)
    (fun w : σ ↦ simplexBarycentricCoord K hσ x w.1 • w.1)
    (fun j ↦ by
      rw [simplexBarycentricCoord_of_mem K hσ hx (faceSimplexEquiv K hσ j).2,
        Equiv.symm_apply_apply]; rfl)).symm.trans (sum_simplexCoords_smul (faceSimplex K hσ) hx')

/-- Every face barycentric coordinate is at most $1$ when $x \in \mathrm{conv}(\sigma)$. -/
theorem simplexBarycentricCoord_le_one (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) (w : Euc) :
    simplexBarycentricCoord K hσ x w ≤ 1 := by
  by_cases hw : w ∈ σ
  · rw [← sum_simplexBarycentricCoord K hσ hx]
    exact Finset.single_le_sum (fun u _ ↦ simplexBarycentricCoord_nonneg K hσ x u) hw
  · rw [simplexBarycentricCoord_eq_zero_of_notMem K hσ x hw]; exact zero_le_one

/-- Uniqueness of barycentric coordinates on a face $\sigma \in K.\mathrm{faces}$. -/
theorem simplexBarycentricCoord_unique (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) {b : Euc → ℝ}
    (hb_supp : ∀ w ∉ σ, b w = 0) (hb_sum : ∑ w ∈ σ, b w = 1)
    (hb_comb : ∑ w ∈ σ, b w • w = x) : b = simplexBarycentricCoord K hσ x := by
  have hx' : x ∈ (faceSimplex K hσ).closedSimplex := (faceSimplex_closedSimplex K hσ).symm ▸ hx
  let β : Fin ((σ.card - 1) + 1) → ℝ := fun j ↦ b ((faceSimplex K hσ).points j)
  have hβ_sum : ∑ j, β j = 1 :=
    (Fintype.sum_equiv (faceSimplexEquiv K hσ) β (fun w : σ ↦ b w.1)
      (fun _ ↦ rfl)).trans ((Finset.sum_coe_sort σ b).trans hb_sum)
  have hβ_comb : ∑ j, β j • (faceSimplex K hσ).points j = x :=
    (Fintype.sum_equiv (faceSimplexEquiv K hσ)
      (fun j ↦ β j • (faceSimplex K hσ).points j) (fun w : σ ↦ b w.1 • w.1)
      (fun _ ↦ rfl)).trans ((Finset.sum_coe_sort σ (fun w ↦ b w • w)).trans hb_comb)
  have hcoords : β = simplexCoords (faceSimplex K hσ) x :=
    (faceSimplex K hσ).barycentric_coords_injective hβ_sum
      (sum_simplexCoords (faceSimplex K hσ) hx')
      (hβ_comb.trans (sum_simplexCoords_smul (faceSimplex K hσ) hx').symm)
  ext w; by_cases hw : w ∈ σ
  · have hbw : b w = β ((faceSimplexEquiv K hσ).symm ⟨w, hw⟩) := by simp [β, faceSimplex]
    rw [hbw, hcoords, simplexBarycentricCoord_of_mem K hσ hx hw]
  · rw [hb_supp w hw, simplexBarycentricCoord_eq_zero_of_notMem K hσ x hw]

private theorem simplexBarycentricCoord_eq_of_subset (K : GeomComplex) {ρ σ : Finset Euc}
    (hρ : ρ ∈ K.faces) (hσ : σ ∈ K.faces) (hρσ : ρ ⊆ σ) {x : Euc}
    (hxρ : x ∈ convexHull ℝ (ρ : Set Euc)) (hxσ : x ∈ convexHull ℝ (σ : Set Euc)) :
    simplexBarycentricCoord K hρ x = simplexBarycentricCoord K hσ x := by
  refine simplexBarycentricCoord_unique K hσ hxσ
    (fun w hw ↦ simplexBarycentricCoord_eq_zero_of_notMem K hρ x fun h ↦ hw (hρσ h))
    ((Finset.sum_subset hρσ fun w _ hw ↦
      simplexBarycentricCoord_eq_zero_of_notMem K hρ x hw).symm.trans
      (sum_simplexBarycentricCoord K hρ hxρ)) ?_
  refine (Finset.sum_subset hρσ fun w _ hw ↦ ?_).symm.trans
    (sum_simplexBarycentricCoord_smul K hρ hxρ)
  rw [simplexBarycentricCoord_eq_zero_of_notMem K hρ x hw, zero_smul]

/-- Overlap agreement of face barycentric coordinates across any two faces $\sigma, \tau$
whose convex hulls both contain $x$. -/
theorem simplexBarycentricCoord_eq_of_mem_faces (K : GeomComplex) {σ τ : Finset Euc}
    (hσ : σ ∈ K.faces) (hτ : τ ∈ K.faces) {x : Euc}
    (hxσ : x ∈ convexHull ℝ (σ : Set Euc)) (hxτ : x ∈ convexHull ℝ (τ : Set Euc)) :
    simplexBarycentricCoord K hσ x = simplexBarycentricCoord K hτ x := by
  classical
  have hx_inter : x ∈ convexHull ℝ ((σ ∩ τ : Finset Euc) : Set Euc) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hσ hτ]; exact ⟨hxσ, hxτ⟩
  have hne : (σ ∩ τ).Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨x, hx_inter⟩
  have hρ : σ ∩ τ ∈ K.faces := K.down_closed hσ Finset.inter_subset_left hne
  exact (simplexBarycentricCoord_eq_of_subset K hρ hσ
    Finset.inter_subset_left hx_inter hxσ).symm.trans
    (simplexBarycentricCoord_eq_of_subset K hρ hτ Finset.inter_subset_right hx_inter hxτ)

/-- Evaluating face barycentric coordinates at a vertex $w \in \sigma$ yields the Kronecker
indicator function at $w$. -/
theorem simplexBarycentricCoord_vertex (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {w : Euc} (hw : w ∈ σ) (w' : Euc) :
    simplexBarycentricCoord K hσ w w' = if w' = w then 1 else 0 := by
  classical
  exact (congrFun (simplexBarycentricCoord_unique K hσ
    (subset_convexHull ℝ (σ : Set Euc) hw) (b := fun u ↦ if u = w then (1 : ℝ) else 0)
    (fun u hu ↦ by by_cases h : u = w <;> simp [h, hw] at hu ⊢)
    (by simp [hw]) (by simp [hw])) w').symm

/-- Canonical barycentric coordinate function of $x \in \mathbb{R}^n$ with respect to the entire
geometric simplicial complex $K$, extended by $0$ outside $K.\mathrm{space}$. -/
noncomputable def complexBarycentricCoord (K : GeomComplex) (x : Euc) : Euc → ℝ := by
  classical
  exact if hx : x ∈ K.space then
    simplexBarycentricCoord K (K.mem_space_iff.mp hx).choose_spec.1 x
  else 0

/-- On any face $\sigma \in K.\mathrm{faces}$ whose convex hull contains $x$,
`complexBarycentricCoord K x` coincides with `simplexBarycentricCoord K hσ x`. -/
theorem complexBarycentricCoord_eq_simplexBarycentricCoord (K : GeomComplex) {σ : Finset Euc}
    (hσ : σ ∈ K.faces) {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) :
    complexBarycentricCoord K x = simplexBarycentricCoord K hσ x := by
  classical
  have hx_space : x ∈ K.space := K.convexHull_subset_space hσ hx
  have hdef : complexBarycentricCoord K x =
      simplexBarycentricCoord K (K.mem_space_iff.mp hx_space).choose_spec.1 x := by
    simp [complexBarycentricCoord, hx_space]
  rw [hdef]
  exact simplexBarycentricCoord_eq_of_mem_faces K
    (K.mem_space_iff.mp hx_space).choose_spec.1 hσ
    (K.mem_space_iff.mp hx_space).choose_spec.2 hx

/-- Complex barycentric coordinates vanish when $x \notin K.\mathrm{space}$. -/
theorem complexBarycentricCoord_eq_zero_of_notMem_space (K : GeomComplex) {x : Euc}
    (hx : x ∉ K.space) (w : Euc) : complexBarycentricCoord K x w = 0 := by
  classical
  simp [complexBarycentricCoord, hx]

/-- Complex barycentric coordinates are always nonnegative. -/
theorem complexBarycentricCoord_nonneg (K : GeomComplex) (x w : Euc) :
    0 ≤ complexBarycentricCoord K x w := by
  by_cases hx : x ∈ K.space
  · obtain ⟨σ, hσ, hxσ⟩ := K.mem_space_iff.mp hx
    rw [complexBarycentricCoord_eq_simplexBarycentricCoord K hσ hxσ]
    exact simplexBarycentricCoord_nonneg K hσ x w
  · rw [complexBarycentricCoord_eq_zero_of_notMem_space K hx w]

/-- For $x \in \mathrm{conv}(\sigma)$ with $\sigma \in K.\mathrm{faces}$, `complexBarycentricCoord`
vanishes outside $\sigma$. -/
theorem complexBarycentricCoord_eq_zero_of_notMem_face (K : GeomComplex) {σ : Finset Euc}
    (hσ : σ ∈ K.faces) {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) {w : Euc} (hw : w ∉ σ) :
    complexBarycentricCoord K x w = 0 := by
  rw [complexBarycentricCoord_eq_simplexBarycentricCoord K hσ hx]
  exact simplexBarycentricCoord_eq_zero_of_notMem K hσ x hw

/-- For $x \in \mathrm{conv}(\sigma)$ with $\sigma \in K.\mathrm{faces}$, the complex barycentric
coordinates sum to $1$ over $\sigma$. -/
theorem sum_complexBarycentricCoord_face (K : GeomComplex) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) :
    ∑ w ∈ σ, complexBarycentricCoord K x w = 1 := by
  rw [complexBarycentricCoord_eq_simplexBarycentricCoord K hσ hx]
  exact sum_simplexBarycentricCoord K hσ hx

/-- For $x \in \mathrm{conv}(\sigma)$ with $\sigma \in K.\mathrm{faces}$, the convex combination of
$\sigma$ weighted by `complexBarycentricCoord K x` recovers $x$. -/
theorem sum_complexBarycentricCoord_face_smul (K : GeomComplex) {σ : Finset Euc}
    (hσ : σ ∈ K.faces) {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) :
    ∑ w ∈ σ, complexBarycentricCoord K x w • w = x := by
  rw [complexBarycentricCoord_eq_simplexBarycentricCoord K hσ hx]
  exact sum_simplexBarycentricCoord_smul K hσ hx

/-- Every complex barycentric coordinate is at most $1$. -/
theorem complexBarycentricCoord_le_one (K : GeomComplex) (x w : Euc) :
    complexBarycentricCoord K x w ≤ 1 := by
  by_cases hx : x ∈ K.space
  · obtain ⟨σ, hσ, hxσ⟩ := K.mem_space_iff.mp hx
    rw [complexBarycentricCoord_eq_simplexBarycentricCoord K hσ hxσ]
    exact simplexBarycentricCoord_le_one K hσ hxσ w
  · rw [complexBarycentricCoord_eq_zero_of_notMem_space K hx w]; exact zero_le_one

/-- Evaluating `complexBarycentricCoord` at a vertex $w \in K.\mathrm{vertices}$ yields the
Kronecker indicator at $w$. -/
theorem complexBarycentricCoord_vertex (K : GeomComplex) {w : Euc} (hw : w ∈ K.vertices)
    (w' : Euc) : complexBarycentricCoord K w w' = if w' = w then 1 else 0 := by
  have hface : ({w} : Finset Euc) ∈ K.faces := K.mem_vertices.mp hw
  rw [complexBarycentricCoord_eq_simplexBarycentricCoord K hface
    (subset_convexHull ℝ _ (Finset.mem_singleton_self w))]
  exact simplexBarycentricCoord_vertex K hface (Finset.mem_singleton_self w) w'

/-- Barycentric coordinate vector $\xi(x) = (\xi_1(x), \dots, \xi_\beta(x)) \in \mathbb{R}^\beta$
of $x \in \mathbb{R}^n$ with respect to an injective vertex enumeration $v$. -/
noncomputable def indexedBarycentricCoord (K : GeomComplex) {β : ℕ} (v : Fin β → Euc)
    (hv : Function.Injective v) (x : Euc) (i : Fin β) : ℝ := by
  classical
  exact if hx : x ∈ K.space then
    if hi : i ∈ (K.mem_space_iff.mp hx).choose.preimage v hv.injOn then
      simplexBarycentricCoord K (K.mem_space_iff.mp hx).choose_spec.1 x (v i)
    else 0
  else 0

/-- `indexedBarycentricCoord K v hv x i` agrees with `complexBarycentricCoord K x (v i)`. -/
@[simp, grind =]
theorem indexedBarycentricCoord_eq_complexBarycentricCoord (K : GeomComplex) {β : ℕ}
    (v : Fin β → Euc) (hv : Function.Injective v) (x : Euc) (i : Fin β) :
    indexedBarycentricCoord K v hv x i = complexBarycentricCoord K x (v i) := by
  classical
  simp only [indexedBarycentricCoord, complexBarycentricCoord]
  split_ifs with hx hi
  · rfl
  · rw [Finset.mem_preimage] at hi; exact (simplexBarycentricCoord_eq_zero_of_notMem K _ x hi).symm
  · rfl

/-- Indexed barycentric coordinates are always nonnegative. -/
theorem indexedBarycentricCoord_nonneg (K : GeomComplex) {β : ℕ} (v : Fin β → Euc)
    (hv : Function.Injective v) (x : Euc) (i : Fin β) :
    0 ≤ indexedBarycentricCoord K v hv x i := by
  rw [indexedBarycentricCoord_eq_complexBarycentricCoord]
  exact complexBarycentricCoord_nonneg K x _

/-- Every indexed barycentric coordinate is at most $1$. -/
theorem indexedBarycentricCoord_le_one (K : GeomComplex) {β : ℕ} (v : Fin β → Euc)
    (hv : Function.Injective v) (x : Euc) (i : Fin β) :
    indexedBarycentricCoord K v hv x i ≤ 1 := by
  rw [indexedBarycentricCoord_eq_complexBarycentricCoord]
  exact complexBarycentricCoord_le_one K x _

/-- Indexed barycentric coordinates vanish at indices whose vertex lies outside a supporting face
$\sigma \in K.\mathrm{faces}$ containing $x$. -/
theorem indexedBarycentricCoord_eq_zero_of_notMem_face (K : GeomComplex) {β : ℕ}
    (v : Fin β → Euc) (hv : Function.Injective v) {σ : Finset Euc} (hσ : σ ∈ K.faces)
    {x : Euc} (hx : x ∈ convexHull ℝ (σ : Set Euc)) {i : Fin β} (hi : v i ∉ σ) :
    indexedBarycentricCoord K v hv x i = 0 := by
  rw [indexedBarycentricCoord_eq_complexBarycentricCoord]
  exact complexBarycentricCoord_eq_zero_of_notMem_face K hσ hx hi

private theorem sum_indexedBarycentricCoord_gen {M : Type*} [AddCommMonoid M] (K : GeomComplex)
    {β : ℕ} (v : Fin β → Euc) (hv : Function.Injective v) (hrange : Set.range v = K.vertices)
    {x : Euc} (hx : x ∈ K.space) (f : Euc → ℝ → M) (hf0 : ∀ w, f w 0 = 0) :
    ∃ σ ∈ K.faces, x ∈ convexHull ℝ (σ : Set Euc) ∧
      ∑ i, f (v i) (indexedBarycentricCoord K v hv x i) =
        ∑ w ∈ σ, f w (complexBarycentricCoord K x w) := by
  obtain ⟨σ, hσ, hxσ⟩ := K.mem_space_iff.mp hx
  refine ⟨σ, hσ, hxσ, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (σ.preimage v hv.injOn))]
  · simp_rw [indexedBarycentricCoord_eq_complexBarycentricCoord]
    rw [← Finset.sum_image (f := fun w ↦ f w (complexBarycentricCoord K x w)) hv.injOn]
    congr 1; ext w; simp only [Finset.mem_image, Finset.mem_preimage]
    refine ⟨fun ⟨i, hi, hvi⟩ ↦ hvi ▸ hi, fun hw ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hrange.symm ▸ (K.vertices_eq ▸ Set.mem_biUnion hσ hw); exact ⟨i, hw, rfl⟩
  · intro i _ hi
    rw [indexedBarycentricCoord_eq_zero_of_notMem_face K v hv hσ hxσ
      (fun hvi ↦ hi (Finset.mem_preimage.mpr hvi)), hf0]

/-- For an injective vertex enumeration $v$ of $K$ and any $x \in K.\mathrm{space}$, the indexed
barycentric coordinates sum to $1$. -/
theorem sum_indexedBarycentricCoord (K : GeomComplex) {β : ℕ} (v : Fin β → Euc)
    (hv : Function.Injective v) (hrange : Set.range v = K.vertices)
    {x : Euc} (hx : x ∈ K.space) : ∑ i, indexedBarycentricCoord K v hv x i = 1 := by
  obtain ⟨σ, hσ, hxσ, hsum⟩ :=
    sum_indexedBarycentricCoord_gen K v hv hrange hx (fun _ r ↦ r) (fun _ ↦ rfl)
  exact hsum.trans (sum_complexBarycentricCoord_face K hσ hxσ)

/-- For an injective vertex enumeration $v$ of $K$ and any $x \in K.\mathrm{space}$, the convex
combination $\sum_i \xi_i(x) v^i$ recovers $x$. -/
theorem sum_indexedBarycentricCoord_smul (K : GeomComplex) {β : ℕ} (v : Fin β → Euc)
    (hv : Function.Injective v) (hrange : Set.range v = K.vertices)
    {x : Euc} (hx : x ∈ K.space) : ∑ i, indexedBarycentricCoord K v hv x i • v i = x := by
  obtain ⟨σ, hσ, hxσ, hsum⟩ :=
    sum_indexedBarycentricCoord_gen K v hv hrange hx (fun w r ↦ r • w) (fun _ ↦ zero_smul _ _)
  exact hsum.trans (sum_complexBarycentricCoord_face_smul K hσ hxσ)

end BarycentricCoordinates

section IteratedSubdivision

/-- Recursive sigma-type sequence of vertex types and abstract simplicial complexes for the $k$-th
barycentric subdivision $\mathrm{Sd}^k K$. -/
noncomputable def iterSubdivData {V : Type u} (K : AbstractSimplicialComplex V) :
    ℕ → Σ W : Type u, AbstractSimplicialComplex W
  | 0 => ⟨V, K⟩
  | k + 1 =>
    let prev := iterSubdivData K k
    ⟨TauCeti.SetLike.Face prev.2,
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        prev.2.toPreAbstractSimplicialComplex⟩

/-- The vertex type of the $k$-th barycentric subdivision $\mathrm{Sd}^k K$. -/
abbrev SubdivVertex {V : Type u} (K : AbstractSimplicialComplex V) (k : ℕ) : Type u :=
  (iterSubdivData K k).1

/-- The $k$-th iterated barycentric subdivision $\mathrm{Sd}^k K$ as an abstract simplicial
complex on `SubdivVertex K k`. -/
noncomputable abbrev iterSubdivComplex {V : Type u} (K : AbstractSimplicialComplex V) (k : ℕ) :
    AbstractSimplicialComplex (SubdivVertex K k) := (iterSubdivData K k).2

/-- Base case of `iterSubdivData`. -/
@[simp]
theorem iterSubdivData_zero {V : Type u} (K : AbstractSimplicialComplex V) :
    iterSubdivData K 0 = ⟨V, K⟩ := rfl

/-- Recursive step of `iterSubdivData`. -/
@[simp]
theorem iterSubdivData_succ {V : Type u} (K : AbstractSimplicialComplex V) (k : ℕ) :
    iterSubdivData K (k + 1) =
      ⟨TauCeti.SetLike.Face (iterSubdivComplex K k),
        TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          (iterSubdivComplex K k).toPreAbstractSimplicialComplex⟩ := rfl

/-- Finiteness of `TauCeti.SetLike.Face K` when $V$ is finite. -/
noncomputable instance instFintypeFace {V : Type u}
    (K : AbstractSimplicialComplex V) [Fintype V] : Fintype (TauCeti.SetLike.Face K) := by
  classical
  exact inferInstanceAs (Fintype {σ : Finset V // σ ∈ K})

/-- Decidable equality on `TauCeti.SetLike.Face K` when $V$ has decidable equality. -/
instance instDecidableEqFace {V : Type u}
    (K : AbstractSimplicialComplex V) [DecidableEq V] : DecidableEq (TauCeti.SetLike.Face K) :=
  inferInstanceAs (DecidableEq {σ : Finset V // σ ∈ K})

/-- Finiteness of `SubdivVertex K k` at every subdivision depth $k$ when $V$ is finite. -/
noncomputable instance instFintypeSubdivVertex {V : Type u}
    (K : AbstractSimplicialComplex V) [Fintype V] (k : ℕ) : Fintype (SubdivVertex K k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype V)
  | succ k ih =>
    classical
    exact inferInstanceAs (Fintype {σ : Finset (SubdivVertex K k) // σ ∈ iterSubdivComplex K k})

/-- Decidable equality on `SubdivVertex K k` at every subdivision depth $k$ when $V$ has
decidable equality. -/
noncomputable instance instDecidableEqSubdivVertex {V : Type u}
    (K : AbstractSimplicialComplex V) [DecidableEq V] (k : ℕ) :
    DecidableEq (SubdivVertex K k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq V)
  | succ k ih =>
    exact inferInstanceAs
      (DecidableEq {σ : Finset (SubdivVertex K k) // σ ∈ iterSubdivComplex K k})

/-- Canonical realization homeomorphism from `Realization (iterSubdivComplex K k)` to
`Realization K`. -/
noncomputable def iterSubdivHomeomorph {V : Type u} (K : AbstractSimplicialComplex V) :
    (k : ℕ) → AbstractSimplicialComplex.Realization (iterSubdivComplex K k) ≃ₜ
      AbstractSimplicialComplex.Realization K
  | 0 => Homeomorph.refl _
  | k + 1 =>
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (iterSubdivComplex K k)).trans (iterSubdivHomeomorph K k)

/-- At depth $0$, `iterSubdivHomeomorph` is the identity homeomorphism. -/
@[simp]
theorem iterSubdivHomeomorph_zero {V : Type u} (K : AbstractSimplicialComplex V) :
    iterSubdivHomeomorph K 0 = Homeomorph.refl _ := rfl

/-- At depth $k + 1$, `iterSubdivHomeomorph` composes the single-step subdivision homeomorphism
with the depth-$k$ homeomorphism. -/
@[simp]
theorem iterSubdivHomeomorph_succ {V : Type u} (K : AbstractSimplicialComplex V) (k : ℕ) :
    iterSubdivHomeomorph K (k + 1) =
      (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
        (iterSubdivComplex K k)).trans (iterSubdivHomeomorph K k) := rfl

/-- Geometric embedding of the vertices of $\mathrm{Sd}^k K$ into $\mathbb{R}^n$, sending each
face $\tau$ at step $k + 1$ to the affine centroid (barycenter) of its vertices. -/
noncomputable def subdivVertexEmbed {V : Type u} {n : ℕ}
    (K : AbstractSimplicialComplex V) (emb : V → EuclideanSpace ℝ (Fin n)) :
    (k : ℕ) → SubdivVertex K k → EuclideanSpace ℝ (Fin n)
  | 0 => emb
  | k + 1 => fun τ ↦ Finset.centroid ℝ τ.1 (subdivVertexEmbed K emb k)

/-- At depth $0$, `subdivVertexEmbed` reduces to the base vertex embedding `emb`. -/
@[simp]
theorem subdivVertexEmbed_zero {V : Type u} {n : ℕ}
    (K : AbstractSimplicialComplex V) (emb : V → EuclideanSpace ℝ (Fin n)) :
    subdivVertexEmbed K emb 0 = emb := rfl

/-- At depth $k + 1$, `subdivVertexEmbed` evaluates to `Finset.centroid` over the face vertices. -/
@[simp]
theorem subdivVertexEmbed_succ {V : Type u} {n : ℕ}
    (K : AbstractSimplicialComplex V) (emb : V → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (τ : SubdivVertex K (k + 1)) :
    subdivVertexEmbed K emb (k + 1) τ = Finset.centroid ℝ τ.1 (subdivVertexEmbed K emb k) := rfl

/-- Explicit barycenter sum formula $\mathrm{bar}\,\tau = |\tau|^{-1} \sum_{\sigma \in \tau}
\mathrm{emb}_k(\sigma)$ for the geometric vertex embedding at subdivision depth $k + 1$. -/
theorem subdivVertexEmbed_succ_eq_smul_sum {V : Type u} {n : ℕ}
    (K : AbstractSimplicialComplex V) (emb : V → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (τ : SubdivVertex K (k + 1)) :
    subdivVertexEmbed K emb (k + 1) τ =
      (τ.1.card : ℝ)⁻¹ • ∑ σ ∈ τ.1, subdivVertexEmbed K emb k σ := by
  have hne : τ.1.Nonempty := (iterSubdivComplex K k).isRelLowerSet_faces.prop_of_mem τ.2
  rw [subdivVertexEmbed_succ, Finset.centroid_eq_centerMass τ.1 hne,
    Finset.centerMass_eq_of_sum_1 _ _ (τ.1.sum_centroidWeights_eq_one_of_nonempty ℝ hne)]
  simp only [Finset.centroidWeights_apply, ← Finset.smul_sum]

/-- On a singleton face $\{\sigma\}$ at depth $k + 1$, `subdivVertexEmbed` agrees with the depth-$k$
embedding at $\sigma$. -/
theorem subdivVertexEmbed_succ_singleton {V : Type u} {n : ℕ}
    (K : AbstractSimplicialComplex V) (emb : V → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (σ : SubdivVertex K k) :
    subdivVertexEmbed K emb (k + 1)
      ((⟨{σ}, (iterSubdivComplex K k).singleton_mem σ⟩ :
        TauCeti.SetLike.Face (iterSubdivComplex K k)) : SubdivVertex K (k + 1)) =
      subdivVertexEmbed K emb k σ := by
  let τ : SubdivVertex K (k + 1) :=
    (⟨{σ}, (iterSubdivComplex K k).singleton_mem σ⟩ : TauCeti.SetLike.Face (iterSubdivComplex K k))
  change subdivVertexEmbed K emb (k + 1) τ = subdivVertexEmbed K emb k σ
  rw [subdivVertexEmbed_succ_eq_smul_sum]; simp [τ]

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev TopSimplex (d : ℕ) : AbstractSimplicialComplex (Fin (d + 1)) := ⊤

private noncomputable def simplexRealizationEval {n d : ℕ} (s : Affine.Simplex ℝ (Euc n) d)
    (y : AbstractSimplicialComplex.Realization (TopSimplex d)) : Euc n :=
  ∑ i : Fin (d + 1), y.1 i • s.points i

private theorem simplexRealizationEval_injective {n d : ℕ} (s : Affine.Simplex ℝ (Euc n) d) :
    Function.Injective (simplexRealizationEval s) := by
  intro y y' hyy'
  have hy_sum : ∑ i : Fin (d + 1), y.1 i = 1 := by
    simpa [Finsupp.sum_fintype] using AbstractSimplicialComplex.Realization.sum_eq_one _ y
  have hy'_sum : ∑ i : Fin (d + 1), y'.1 i = 1 := by
    simpa [Finsupp.sum_fintype] using AbstractSimplicialComplex.Realization.sum_eq_one _ y'
  exact Subtype.ext (Finsupp.ext fun i ↦
    congrFun (s.barycentric_coords_injective hy_sum hy'_sum hyy') i)

private theorem linearCombination_subdivVertexEmbed_eq {n d : ℕ} (s : Affine.Simplex ℝ (Euc n) d)
    (k : ℕ) (z : AbstractSimplicialComplex.Realization (iterSubdivComplex (TopSimplex d) k)) :
    Finsupp.linearCombination ℝ (subdivVertexEmbed (TopSimplex d) s.points k) z.1 =
      simplexRealizationEval s (iterSubdivHomeomorph (TopSimplex d) k z) := by
  induction k with
  | zero =>
    rw [iterSubdivHomeomorph_zero]
    let z₀ : Fin (d + 1) →₀ ℝ := z.1
    change Finsupp.linearCombination ℝ s.points z₀ = ∑ i : Fin (d + 1), z₀ i • s.points i
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype z₀ (fun i r ↦ r • s.points i) (fun _ ↦ zero_smul _ _)]
  | succ k ih =>
    let Kk := iterSubdivComplex (TopSimplex d) k
    let emb_k := subdivVertexEmbed (TopSimplex d) s.points k
    let z' : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Kk.toPreAbstractSimplicialComplex).Realization := z
    let y : AbstractSimplicialComplex.Realization Kk :=
      AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph Kk z'
    have hy_val : y.1 = AbstractSimplicialComplex.barycentricSubdivisionLinearMap Kk z'.1 := by
      dsimp only [y]
      rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
        AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val]
    have hstep :
        Finsupp.linearCombination ℝ (subdivVertexEmbed (TopSimplex d) s.points (k + 1)) z.1 =
          Finsupp.linearCombination ℝ emb_k y.1 := by
      let f : TauCeti.SetLike.Face Kk → Euc n :=
        fun τ ↦ subdivVertexEmbed (TopSimplex d) s.points (k + 1) τ
      change Finsupp.linearCombination ℝ f z'.1 = Finsupp.linearCombination ℝ emb_k y.1
      have hinner : (Finsupp.linearCombination ℝ Kk.faceBarycenter) z'.1 =
          ∑ τ ∈ z'.1.support, z'.1 τ • Kk.faceBarycenter τ := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]; rfl
      rw [hy_val, AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination,
        hinner, map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul]; congr 1
      have hbary : AbstractSimplicialComplex.faceBarycenter Kk τ =
          (τ.1.card : ℝ)⁻¹ • ∑ σ ∈ τ.1, Finsupp.single σ (1 : ℝ) := by
        classical
        ext σ
        rw [AbstractSimplicialComplex.faceBarycenter_apply, Finsupp.smul_apply, Finset.sum_apply']
        simp only [Finsupp.single_apply, Finset.sum_ite_eq', smul_eq_mul]; split_ifs <;> simp
      rw [hbary, map_smul, map_sum]; simp_rw [Finsupp.linearCombination_single, one_smul]
      exact subdivVertexEmbed_succ_eq_smul_sum _ s.points k τ
    rw [hstep, ih y]; rfl

private theorem linearCombination_subdivVertexEmbed_injective {n d : ℕ}
    (s : Affine.Simplex ℝ (Euc n) d) (k : ℕ) :
    Function.Injective (fun z : AbstractSimplicialComplex.Realization
      (iterSubdivComplex (TopSimplex d) k) ↦
        Finsupp.linearCombination ℝ (subdivVertexEmbed (TopSimplex d) s.points k) z.1) := by
  intro z z' hzz'; dsimp only at hzz'
  rw [linearCombination_subdivVertexEmbed_eq s k z,
    linearCombination_subdivVertexEmbed_eq s k z'] at hzz'
  exact (iterSubdivHomeomorph _ k).injective (simplexRealizationEval_injective s hzz')

/-- The geometric vertex embedding of the $k$-th barycentric subdivision of an affine $d$-simplex
$s$ is injective on vertices. -/
theorem subdivVertexEmbed_top_injective {n d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) (k : ℕ) :
    Function.Injective
      (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (d + 1))) s.points k) := by
  intro σ τ hστ
  let Kk := iterSubdivComplex (TopSimplex d) k
  have hv : Finsupp.linearCombination ℝ (subdivVertexEmbed (TopSimplex d) s.points k)
      (AbstractSimplicialComplex.vertex Kk σ).1 =
      Finsupp.linearCombination ℝ (subdivVertexEmbed (TopSimplex d) s.points k)
        (AbstractSimplicialComplex.vertex Kk τ).1 := by simp [hστ]
  exact AbstractSimplicialComplex.vertex_injective Kk
    (linearCombination_subdivVertexEmbed_injective s k hv)

private noncomputable def mkFaceRealization {W : Type u} (K : AbstractSimplicialComplex W)
    (ρ : Finset W) (hρ : ρ ∈ K) (f : ρ → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) (hf1 : ∑ σ, f σ = 1) :
    AbstractSimplicialComplex.Realization K := by
  classical
  let g : W → ℝ := fun σ ↦ if h : σ ∈ ρ then f (@Subtype.mk _ (· ∈ ρ) σ h) else 0
  let a : W →₀ ℝ := Finsupp.onFinset ρ g fun σ hne ↦ by
    by_contra hmem; exact hne (by simp [g, hmem])
  have hg : ∀ σ : ρ, g σ.1 = f σ := fun σ ↦ by simp [g, σ.2]
  have ha_sum : a.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset a Finsupp.support_onFinset_subset
      (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    simp only [a, Finsupp.onFinset_apply]; rw [← Finset.sum_coe_sort ρ]; simp_rw [hg]; exact hf1
  exact ⟨a, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨fun σ ↦ by by_cases h : σ ∈ ρ <;> simp [a, g, h, hf0], ha_sum,
      K.isRelLowerSet_faces.mem_of_le hρ Finsupp.support_onFinset_subset
        (Finsupp.support_nonempty_iff.mpr fun h0 ↦ by rw [h0] at ha_sum; simp at ha_sum)⟩⟩

private theorem linearCombination_mkFaceRealization {W : Type u} {n : ℕ}
    (K : AbstractSimplicialComplex W) (emb : W → Euc n)
    (ρ : Finset W) (hρ : ρ ∈ K) (f : ρ → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) (hf1 : ∑ σ, f σ = 1) :
    Finsupp.linearCombination ℝ emb (mkFaceRealization K ρ hρ f hf0 hf1).1 =
      ∑ σ : ρ, f σ • emb σ.1 := by
  classical
  dsimp only [mkFaceRealization]
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset
      (fun σ r ↦ r • emb σ) (fun _ _ ↦ zero_smul _ _), ← Finset.sum_coe_sort ρ]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [σ.2]

private theorem affineIndependent_subdiv_face {n d : ℕ} (s : Affine.Simplex ℝ (Euc n) d) (k : ℕ)
    {ρ : Finset (SubdivVertex (TopSimplex d) k)} (hρ : ρ ∈ iterSubdivComplex (TopSimplex d) k) :
    AffineIndependent ℝ (fun σ : ρ ↦ subdivVertexEmbed (TopSimplex d) s.points k σ.1) := by
  classical
  let Kk := iterSubdivComplex (TopSimplex d) k
  let emb_k := subdivVertexEmbed (TopSimplex d) s.points k
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_comb σ₀
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Euc n),
    Finset.weightedVSubOfPoint_apply] at hw_comb
  simp only [vsub_eq_sub, sub_zero] at hw_comb
  have hne : ρ.Nonempty := Kk.isRelLowerSet_faces.prop_of_mem hρ
  have hcard_pos : (0 : ℝ) < ρ.card := Nat.cast_pos.mpr hne.card_pos
  let c : ℝ := (ρ.card : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hcard_pos
  let M : ℝ := ∑ σ : ρ, |w σ|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun σ _ ↦ abs_nonneg (w σ)
  let ε : ℝ := (2 * (ρ.card : ℝ) * (M + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  have ha0 : ∀ σ : ρ, 0 ≤ c + ε * w σ := fun σ ↦ by
    have hw_le : |w σ| ≤ M := Finset.single_le_sum (fun u _ ↦ abs_nonneg (w u)) (Finset.mem_univ σ)
    have hεw : |ε * w σ| < c := by
      rw [abs_mul, abs_of_pos hε_pos]
      have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw_le hε_pos.le)
        (mul_lt_mul_of_pos_left (lt_add_one M) hε_pos)
      have heq : ε * (M + 1) = c / 2 := by simp only [ε, c]; field_simp
      linarith
    linarith [neg_le_of_abs_le hεw.le]
  have ha1 : ∑ σ : ρ, (c + ε * w σ) = 1 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hb1 : ∑ _ : ρ, c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  let za := mkFaceRealization Kk ρ hρ (fun σ ↦ c + ε * w σ) ha0 ha1
  let zb := mkFaceRealization Kk ρ hρ (fun _ ↦ c) (fun _ ↦ hc_pos.le) hb1
  have hL : Finsupp.linearCombination ℝ emb_k za.1 = Finsupp.linearCombination ℝ emb_k zb.1 := by
    rw [linearCombination_mkFaceRealization, linearCombination_mkFaceRealization]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hzero : (∑ x : ρ, w x • emb_k x.1) = 0 := hw_comb
    rw [hzero, smul_zero, add_zero]
  have hcoeff := congrArg (fun z : AbstractSimplicialComplex.Realization Kk ↦ z.1 σ₀.1)
    (linearCombination_subdivVertexEmbed_injective s k hL)
  dsimp only [za, zb, mkFaceRealization] at hcoeff
  have hcoeff' : c + ε * w σ₀ = c := by simpa [σ₀.2] using hcoeff
  exact (mul_eq_zero.mp (add_left_cancel (hcoeff'.trans (add_zero c).symm))).resolve_left
    hε_pos.ne'

private theorem convexHull_image_eq_range_linearCombination {V : Type u} {n : ℕ}
    (emb : V → Euc n) (ρ : Finset V) :
    convexHull ℝ ((ρ.image emb : Finset (Euc n)) : Set (Euc n)) =
      Set.range (fun z : AbstractSimplicialComplex.StandardSimplex ρ ↦
        Finsupp.linearCombination ℝ emb z.1) := by
  classical
  have h1 := Finset.range_linearCombination_standardSimplex (fun σ : ρ ↦ emb σ.1)
  have hset : Set.range (fun σ : ρ ↦ emb σ.1) = ((ρ.image emb : Finset (Euc n)) : Set (Euc n)) := by
    ext w; simp
  rw [hset] at h1; rw [← h1]
  have heq : ∀ z : AbstractSimplicialComplex.StandardSimplex ρ,
      Finsupp.linearCombination ℝ emb z.1 =
        Fintype.linearCombination ℝ (fun σ : ρ ↦ emb σ.1) (fun σ ↦ z.1 σ.1) := fun z ↦ by
    rw [Finsupp.linearCombination_apply, Fintype.linearCombination_apply,
      Finsupp.sum_of_support_subset z.1
        (AbstractSimplicialComplex.StandardSimplex.support_subset z)
        (fun σ r ↦ r • emb σ) (fun _ _ ↦ zero_smul _ _), ← Finset.sum_coe_sort ρ]
  ext w; constructor <;> rintro ⟨z, rfl⟩
  · refine ⟨⟨z.1, by simpa only [Finset.coe_image] using z.2⟩, ?_⟩
    dsimp only; exact heq _
  · refine ⟨⟨z.1, by simpa only [Finset.coe_image] using z.2⟩, ?_⟩
    dsimp only; exact (heq z).symm

/-- The geometric simplicial complex $\mathrm{Sd}^k s$ in $\mathbb{R}^n$ obtained by embedding the
$k$-th barycentric subdivision of an affine $d$-simplex $s$ via `subdivVertexEmbed`. -/
noncomputable def subdivGeomComplex {n d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) (k : ℕ) :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)) where
  faces :=
    ((iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (d + 1)))
      k).toPreAbstractSimplicialComplex.map
      (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (d + 1))) s.points k)).faces
  isRelLowerSet_faces :=
    ((iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (d + 1)))
      k).toPreAbstractSimplicialComplex.map
      (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (d + 1)))
        s.points k)).isRelLowerSet_faces
  indep := by
    classical
    rintro τ ⟨ρ, hρ, rfl⟩
    let emb_k := subdivVertexEmbed (TopSimplex d) s.points k
    let S : Set (Euc n) := ↑(ρ.image emb_k)
    have hinj : Function.Injective emb_k := subdivVertexEmbed_top_injective s k
    let e : ρ ≃ S :=
      { toFun := fun σ ↦ ⟨emb_k σ.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem emb_k σ.2)⟩
        invFun := fun y ↦
          let h := Finset.mem_image.mp (Finset.mem_coe.mp y.2); ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun σ ↦ Subtype.ext (hinj (Finset.mem_image.mp (Finset.mem_coe.mp
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem emb_k σ.2)))).choose_spec.2)
        right_inv := fun y ↦
          Subtype.ext (Finset.mem_image.mp (Finset.mem_coe.mp y.2)).choose_spec.2 }
    exact (affineIndependent_equiv e).mp
      ((rfl : ((↑) : S → Euc n) ∘ e = fun σ : ρ ↦ emb_k σ.1) ▸ affineIndependent_subdiv_face s k hρ)
  inter_subset_convexHull := by
    classical
    rintro _ _ ⟨ρ₁, hρ₁, rfl⟩ ⟨ρ₂, hρ₂, rfl⟩ y ⟨hy₁, hy₂⟩
    let Kk := iterSubdivComplex (TopSimplex d) k
    let emb_k := subdivVertexEmbed (TopSimplex d) s.points k
    have hinj : Function.Injective emb_k := subdivVertexEmbed_top_injective s k
    change y ∈ convexHull ℝ ((ρ₁.image emb_k : Finset _) : Set _) at hy₁
    change y ∈ convexHull ℝ ((ρ₂.image emb_k : Finset _) : Set _) at hy₂
    rw [convexHull_image_eq_range_linearCombination] at hy₁ hy₂
    obtain ⟨z₁, rfl⟩ := hy₁; obtain ⟨z₂, hz₂⟩ := hy₂; dsimp only at hz₂
    let r₁ := AbstractSimplicialComplex.faceInclusion Kk ⟨ρ₁, hρ₁⟩ z₁
    let r₂ := AbstractSimplicialComplex.faceInclusion Kk ⟨ρ₂, hρ₂⟩ z₂
    have hr₁₂ : r₁ = r₂ :=
      linearCombination_subdivVertexEmbed_injective s k (by simpa [r₁, r₂] using hz₂.symm)
    have hz₁₂ : z₁.1 = z₂.1 := by
      simpa only [r₁, r₂, AbstractSimplicialComplex.faceInclusion_val]
        using congrArg Subtype.val hr₁₂
    have hsupp : z₁.1.support ⊆ ρ₁ ∩ ρ₂ := Finset.subset_inter
      (AbstractSimplicialComplex.StandardSimplex.support_subset z₁)
      (hz₁₂ ▸ AbstractSimplicialComplex.StandardSimplex.support_subset z₂)
    change (Finsupp.linearCombination ℝ emb_k) z₁.1 ∈
      convexHull ℝ ((ρ₁.image emb_k : Finset _) ∩ (ρ₂.image emb_k : Finset _) : Set _)
    rw [Finset.coe_image, Finset.coe_image, ← Set.image_inter hinj,
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine (convex_convexHull ℝ _).sum_mem
      (fun σ _ ↦ AbstractSimplicialComplex.StandardSimplex.nonneg z₁ σ)
      (AbstractSimplicialComplex.StandardSimplex.sum_eq_one z₁)
      fun σ hσ ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem emb_k
        ⟨Finset.mem_coe.mpr (Finset.mem_of_mem_inter_left (hsupp hσ)),
         Finset.mem_coe.mpr (Finset.mem_of_mem_inter_right (hsupp hσ))⟩)

/-- Characterization of the faces of `subdivGeomComplex s k`. -/
theorem subdivGeomComplex_faces {n d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) (k : ℕ)
    (τ : Finset (EuclideanSpace ℝ (Fin n))) :
    τ ∈ (subdivGeomComplex s k).faces ↔
      ∃ ρ ∈ iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin (d + 1))) k,
        ρ.image (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (d + 1))) s.points k) = τ :=
  Set.mem_image _ _ τ

/-- The vertex set of `subdivGeomComplex s k` is the range of `subdivVertexEmbed`. -/
theorem subdivGeomComplex_vertices {n d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) (k : ℕ) :
    (subdivGeomComplex s k).vertices =
      Set.range (subdivVertexEmbed (⊤ : AbstractSimplicialComplex (Fin (d + 1))) s.points k) := by
  classical
  ext w; rw [Geometry.SimplicialComplex.mem_vertices, subdivGeomComplex_faces]
  refine ⟨fun ⟨ρ, hρ, himg⟩ ↦ ?_,
    fun ⟨σ, hσ⟩ ↦ ⟨{σ}, (iterSubdivComplex _ k).singleton_mem σ, by simpa using hσ⟩⟩
  obtain ⟨σ, hσ⟩ := (iterSubdivComplex _ k).isRelLowerSet_faces.prop_of_mem hρ
  exact ⟨σ, Finset.mem_singleton.mp (himg ▸ Finset.mem_image_of_mem _ hσ)⟩

/-- The underlying polyhedron of `subdivGeomComplex s k` coincides with the closed simplex
$\Delta(s)$. -/
theorem subdivGeomComplex_space {n d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) d) (k : ℕ) :
    (subdivGeomComplex s k).space = s.closedSimplex := by
  classical
  let Kk := iterSubdivComplex (TopSimplex d) k
  let emb_k := subdivVertexEmbed (TopSimplex d) s.points k
  ext y; rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨τ, hτ, hy⟩
    obtain ⟨ρ, -, rfl⟩ := (subdivGeomComplex_faces s k τ).mp hτ
    refine convexHull_min ?_ s.convex_closedSimplex hy
    rintro w hw; obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    change emb_k σ ∈ s.closedSimplex
    have hmem : emb_k σ = simplexRealizationEval s (iterSubdivHomeomorph _ k
        (AbstractSimplicialComplex.vertex Kk σ)) := by
      simpa [emb_k] using linearCombination_subdivVertexEmbed_eq s k
        (AbstractSimplicialComplex.vertex Kk σ)
    rw [hmem]
    set r := iterSubdivHomeomorph (TopSimplex d) k (AbstractSimplicialComplex.vertex Kk σ)
    have hr1 : ∑ i : Fin (d + 1), r.1 i = 1 := by
      simpa [Finsupp.sum_fintype] using AbstractSimplicialComplex.Realization.sum_eq_one _ r
    exact s.mem_closedSimplex_iff.mpr
      ⟨fun i ↦ r.1 i, fun i ↦ AbstractSimplicialComplex.Realization.nonneg _ r i, hr1, rfl⟩
  · intro hy
    obtain ⟨α, hα0, hα1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
    have hsupp_ne : (Finsupp.equivFunOnFinite.symm α).support ∈ TopSimplex d := by
      rw [TauCeti.AbstractSimplicialComplex.mem_top_iff, Finsupp.support_nonempty_iff]
      intro h0; have hsum : (Finsupp.equivFunOnFinite.symm α).sum (fun _ r ↦ r) = 1 := by
        simpa [Finsupp.sum_fintype] using hα1
      rw [h0] at hsum; simp at hsum
    let w : AbstractSimplicialComplex.Realization (TopSimplex d) :=
      ⟨Finsupp.equivFunOnFinite.symm α, TauCeti.mem_standardGeometricComplex_space_iff.mpr
        ⟨fun i ↦ by simpa using hα0 i, by simpa [Finsupp.sum_fintype] using hα1, hsupp_ne⟩⟩
    let z := (iterSubdivHomeomorph (TopSimplex d) k).symm w
    let ρ := AbstractSimplicialComplex.carrier Kk z
    refine ⟨ρ.1.image emb_k, (subdivGeomComplex_faces s k _).mpr ⟨ρ.1, ρ.2, rfl⟩, ?_⟩
    have heval : ∑ i : Fin (d + 1), α i • s.points i = Finsupp.linearCombination ℝ emb_k z.1 := by
      have hw_eval : simplexRealizationEval s w = ∑ i : Fin (d + 1), α i • s.points i := by
        simp [simplexRealizationEval, w]
      rw [← hw_eval, ← (iterSubdivHomeomorph _ k).apply_symm_apply w]
      exact (linearCombination_subdivVertexEmbed_eq s k z).symm
    rw [heval, Finsupp.linearCombination_apply, Finsupp.sum]
    exact (convex_convexHull ℝ _).sum_mem
      (fun σ _ ↦ AbstractSimplicialComplex.Realization.nonneg Kk z σ)
      (AbstractSimplicialComplex.Realization.sum_eq_one Kk z)
      fun σ hσ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem emb_k
        (AbstractSimplicialComplex.carrier_val Kk z ▸ hσ)))

end IteratedSubdivision

section SimplicialMaps

variable {V W : Type*} [DecidableEq W]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-- The Euclidean realization $\varphi \colon |K| \to \mathbb{R}^m$ of a simplicial vertex map
$\varphi^{(0)} \colon K \to L$ with respect to a target vertex embedding $\mathrm{emb}_L$. -/
noncomputable def simplicialEuclideanMap
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m))
    (x : AbstractSimplicialComplex.Realization K) : EuclideanSpace ℝ (Fin m) :=
  Finsupp.linearCombination ℝ embL (φ₀.realizationMap x).1

/-- Definitional unfolding of `simplicialEuclideanMap`. -/
theorem simplicialEuclideanMap_def
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m))
    (x : AbstractSimplicialComplex.Realization K) :
    simplicialEuclideanMap φ₀ embL x = Finsupp.linearCombination ℝ embL (φ₀.realizationMap x).1 :=
  rfl

/-- `simplicialEuclideanMap` evaluates as the linear combination of `embL ∘ φ₀` against the
barycentric coordinates of $x$. -/
theorem simplicialEuclideanMap_eq_linearCombination
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m))
    (x : AbstractSimplicialComplex.Realization K) :
    simplicialEuclideanMap φ₀ embL x = Finsupp.linearCombination ℝ (embL ∘ φ₀) x.1 := by
  rw [simplicialEuclideanMap_def, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    Finsupp.linearCombination_mapDomain]

/-- Expansion of `simplicialEuclideanMap` over the barycentric support of $x$. -/
theorem simplicialEuclideanMap_eq_sum_support
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m))
    (x : AbstractSimplicialComplex.Realization K) :
    simplicialEuclideanMap φ₀ embL x = ∑ v ∈ x.1.support, x.1 v • embL (φ₀ v) := by
  rw [simplicialEuclideanMap_eq_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

/-- Barycentric combination formula $\varphi(x) = \sum_{v \in \sigma} b_v(x) \varphi^{(0)}(v)$ on
any finite vertex set $\sigma$ containing the support of $x$. -/
theorem simplicialEuclideanMap_eq_sum_of_support_subset
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m))
    (x : AbstractSimplicialComplex.Realization K) {σ : Finset V} (hσ : x.1.support ⊆ σ) :
    simplicialEuclideanMap φ₀ embL x = ∑ v ∈ σ, x.1 v • embL (φ₀ v) := by
  rw [simplicialEuclideanMap_eq_sum_support]
  refine Finset.sum_subset hσ fun v _ hv ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hv, zero_smul]

/-- Restriction of `simplicialEuclideanMap` to a closed face simplex `StandardSimplex σ.1` of
$K$. -/
theorem simplicialEuclideanMap_faceInclusion
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m))
    (σ : TauCeti.SetLike.Face K) (z : AbstractSimplicialComplex.StandardSimplex σ.1) :
    simplicialEuclideanMap φ₀ embL (AbstractSimplicialComplex.faceInclusion K σ z) =
      ∑ v ∈ σ.1, z.1 v • embL (φ₀ v) := by
  have hsupp : (AbstractSimplicialComplex.faceInclusion K σ z).1.support ⊆ σ.1 := by
    rw [AbstractSimplicialComplex.faceInclusion_val]
    exact AbstractSimplicialComplex.StandardSimplex.support_subset z
  rw [simplicialEuclideanMap_eq_sum_of_support_subset φ₀ embL _ hsupp]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [AbstractSimplicialComplex.faceInclusion_val]

/-- On a vertex of $K$, `simplicialEuclideanMap` evaluates to the target embedding of its image
vertex. -/
@[simp]
theorem simplicialEuclideanMap_vertex
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m)) (v : V) :
    simplicialEuclideanMap φ₀ embL (AbstractSimplicialComplex.vertex K v) = embL (φ₀ v) := by
  rw [simplicialEuclideanMap_def,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
    AbstractSimplicialComplex.vertex_val, Finsupp.linearCombination_single, one_smul]

/-- The Euclidean realization of a simplicial map is continuous with respect to the weak topology
on `AbstractSimplicialComplex.Realization K`. -/
theorem continuous_simplicialEuclideanMap
    (φ₀ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (embL : W → EuclideanSpace ℝ (Fin m)) :
    Continuous (simplicialEuclideanMap φ₀ embL) := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  have hfun : (simplicialEuclideanMap φ₀ embL ∘ AbstractSimplicialComplex.faceInclusion K σ) =
      fun z : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        ∑ v ∈ σ.1, z.1 v • embL (φ₀ v) := funext (simplicialEuclideanMap_faceInclusion φ₀ embL σ)
  rw [hfun]
  have hcoord : Continuous (fun z : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
      (z.1 : V → ℝ)) := continuous_induced_dom
  exact continuous_finsetSum σ.1 fun v _ ↦
    ((continuous_apply v).comp hcoord).smul continuous_const

end SimplicialMaps

section WorkedExample

/-- The three vertices $v^0 = (0,0)$, $v^1 = (2,0)$, $v^2 = (0,2)$ of the planar $2$-simplex in
$\mathbb{R}^2$. -/
noncomputable def exampleTriangleVertices : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![2, 0]
  | 2 => WithLp.toLp 2 ![0, 2]

/-- Evaluation of `exampleTriangleVertices` at index $0$: $v^0 = (0, 0)$. -/
@[simp] theorem exampleTriangleVertices_zero :
    exampleTriangleVertices 0 = WithLp.toLp 2 ![0, 0] := rfl

/-- Evaluation of `exampleTriangleVertices` at index $1$: $v^1 = (2, 0)$. -/
@[simp] theorem exampleTriangleVertices_one :
    exampleTriangleVertices 1 = WithLp.toLp 2 ![2, 0] := rfl

/-- Evaluation of `exampleTriangleVertices` at index $2$: $v^2 = (0, 2)$. -/
@[simp] theorem exampleTriangleVertices_two :
    exampleTriangleVertices 2 = WithLp.toLp 2 ![0, 2] := rfl

private theorem linearIndependent_planar_two {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : (v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 2 0 - v 0 0) * (v 1 1 - v 0 1) ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ v i.succ - v 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
  simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, PiLp.zero_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  fin_cases i
  · change g 0 = 0
    have hlin : g 0 *
        ((v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 2 0 - v 0 0) * (v 1 1 - v 0 1)) = 0 := by
      linear_combination (v 2 1 - v 0 1) * h0 - (v 2 0 - v 0 0) * h1
    exact (mul_eq_zero.mp hlin).resolve_right hdet
  · change g 1 = 0
    have hlin : g 1 *
        ((v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 2 0 - v 0 0) * (v 1 1 - v 0 1)) = 0 := by
      linear_combination -(v 1 1 - v 0 1) * h0 + (v 1 0 - v 0 0) * h1
    exact (mul_eq_zero.mp hlin).resolve_right hdet

/-- Linear independence of the edge vectors $v^1 - v^0 = (2, 0)$ and $v^2 - v^0 = (0, 2)$. -/
theorem linearIndependent_exampleTriangleVertices :
    LinearIndependent ℝ
      (fun i : Fin 2 ↦ exampleTriangleVertices i.succ - exampleTriangleVertices 0) :=
  linearIndependent_planar_two (by simp [exampleTriangleVertices])

/-- The planar $2$-simplex $K$ in $\mathbb{R}^2$ with vertices $v^0 = (0,0)$, $v^1 = (2,0)$,
$v^2 = (0,2)$. -/
noncomputable def exampleTriangleSimplex : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  Affine.Simplex.ofLinearIndependentSubZero exampleTriangleVertices
    linearIndependent_exampleTriangleVertices

/-- The vertex family of `exampleTriangleSimplex` is `exampleTriangleVertices`. -/
@[simp]
theorem exampleTriangleSimplex_points :
    exampleTriangleSimplex.points = exampleTriangleVertices := rfl

private abbrev Top3 : AbstractSimplicialComplex (Fin 3) := ⊤
private abbrev Fin3Face := {σ : Finset (Fin 3) // σ.Nonempty}

private def fin3NonemptyFaces : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty

private theorem card_fin3NonemptyFaces : fin3NonemptyFaces.card = 7 := by decide

private theorem mem_fin3NonemptyFaces_iff (σ : Finset (Fin 3)) :
    σ ∈ fin3NonemptyFaces ↔ σ ∈ Top3 := by
  simp [fin3NonemptyFaces, TauCeti.AbstractSimplicialComplex.mem_top_iff]

private theorem mem_fin3NonemptyFaces_cases :
    ∀ s ∈ fin3NonemptyFaces,
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = Finset.univ := by
  decide

private def fin3Chains : Finset (Finset Fin3Face) :=
  (Finset.univ : Finset Fin3Face).powerset.filter fun ρ ↦
    ρ.Nonempty ∧ ∀ a ∈ ρ, ∀ b ∈ ρ, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1

private theorem card_fin3Chains : fin3Chains.card = 25 := by decide

private theorem mem_fin3Chains_iff (ρ : Finset Fin3Face) :
    ρ ∈ fin3Chains ↔ (ρ : Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1 := by
  change _ ↔ ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    Top3.toPreAbstractSimplicialComplex
  rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
  simp only [fin3Chains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  rfl

/-- At subdivision depth $0$, the standard $2$-simplex complex on `Fin 3` has $3$ vertices. -/
theorem card_subdivVertex_fin_three_zero :
    Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 3)) 0) = 3 :=
  Fintype.card_fin 3

/-- At subdivision depth $1$, $\mathrm{Sd}\,K$ of the standard $2$-simplex on `Fin 3` has $7$
vertices. -/
theorem card_subdivVertex_fin_three_one :
    Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 3)) 1) = 7 := by
  have heq : Fintype.card (SubdivVertex Top3 1) = fin3NonemptyFaces.card := by
    rw [← Fintype.card_coe fin3NonemptyFaces]
    exact Fintype.card_congr
      { toFun := fun σ ↦ ⟨σ.1, (mem_fin3NonemptyFaces_iff σ.1).mpr σ.2⟩
        invFun := fun σ ↦ ⟨σ.1, (mem_fin3NonemptyFaces_iff σ.1).mp σ.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact heq.trans card_fin3NonemptyFaces

/-- At subdivision depth $2$, $\mathrm{Sd}^2 K$ of the standard $2$-simplex on `Fin 3` has $25$
vertices. -/
theorem card_subdivVertex_fin_three_two :
    Fintype.card (SubdivVertex (⊤ : AbstractSimplicialComplex (Fin 3)) 2) = 25 := by
  have heq : Fintype.card (SubdivVertex Top3 2) = fin3Chains.card := by
    rw [← Fintype.card_coe fin3Chains]
    exact Fintype.card_congr
      { toFun := fun ρ ↦ ⟨ρ.1, (mem_fin3Chains_iff ρ.1).mpr ρ.2⟩
        invFun := fun ρ ↦ ⟨ρ.1, (mem_fin3Chains_iff ρ.1).mp ρ.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact heq.trans card_fin3Chains

private theorem card_realizationCell_subdiv_fin_three (d : ℕ) :
    Fintype.card (AbstractSimplicialComplex.RealizationCell (iterSubdivComplex Top3 1) d) =
      (fin3Chains.filter fun ρ ↦ ρ.card = d + 1).card := by
  rw [← Fintype.card_coe (fin3Chains.filter fun ρ ↦ ρ.card = d + 1)]
  exact Fintype.card_congr
    { toFun := fun c ↦ ⟨c.1.1, Finset.mem_filter.mpr ⟨(mem_fin3Chains_iff c.1.1).mpr c.1.2, c.2⟩⟩
      invFun := fun ρ ↦ ⟨⟨ρ.1, (mem_fin3Chains_iff ρ.1).mp (Finset.mem_filter.mp ρ.2).1⟩,
        (Finset.mem_filter.mp ρ.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- $\mathrm{Sd}\,K$ of the standard $2$-simplex on `Fin 3` has $7$ zero-dimensional simplices. -/
theorem card_realizationCell_subdiv_fin_three_zero :
    Fintype.card (AbstractSimplicialComplex.RealizationCell
      (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin 3)) 1) 0) = 7 :=
  (card_realizationCell_subdiv_fin_three 0).trans (by decide)

/-- $\mathrm{Sd}\,K$ of the standard $2$-simplex on `Fin 3` has $12$ one-dimensional simplices. -/
theorem card_realizationCell_subdiv_fin_three_one :
    Fintype.card (AbstractSimplicialComplex.RealizationCell
      (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin 3)) 1) 1) = 12 :=
  (card_realizationCell_subdiv_fin_three 1).trans (by decide)

/-- $\mathrm{Sd}\,K$ of the standard $2$-simplex on `Fin 3` has $6$ two-dimensional simplices. -/
theorem card_realizationCell_subdiv_fin_three_two :
    Fintype.card (AbstractSimplicialComplex.RealizationCell
      (iterSubdivComplex (⊤ : AbstractSimplicialComplex (Fin 3)) 1) 2) = 6 :=
  (card_realizationCell_subdiv_fin_three 2).trans (by decide)

/-- Enumeration of the $7$ vertices $\{v^0, v^1, v^2, v^{01}, v^{02}, v^{12}, v^{012}\}$ of
$\mathrm{Sd}\,K$ for `exampleTriangleSimplex`. -/
noncomputable def exampleSubdivVertices : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![2, 0]
  | 2 => WithLp.toLp 2 ![0, 2]
  | 3 => WithLp.toLp 2 ![1, 0]
  | 4 => WithLp.toLp 2 ![0, 1]
  | 5 => WithLp.toLp 2 ![1, 1]
  | 6 => WithLp.toLp 2 ![2 / 3, 2 / 3]

/-- The $7$-vertex enumeration `exampleSubdivVertices` of $\mathrm{Sd}\,K$ is injective. -/
theorem exampleSubdivVertices_injective : Function.Injective exampleSubdivVertices := by
  intro i j hij
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;>
    simp only [exampleSubdivVertices, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1 <;>
    first | rfl | linarith

private theorem exampleSubdivVertices_eq_iff (i j : Fin 7) :
    exampleSubdivVertices i = exampleSubdivVertices j ↔ i = j :=
  exampleSubdivVertices_injective.eq_iff

private def mkSubdiv1 (σ : Finset (Fin 3)) (hσ : σ.Nonempty) : SubdivVertex Top3 1 :=
  (⟨σ, hσ⟩ : TauCeti.SetLike.Face Top3)

private def exampleSubdivFace : Fin 7 → SubdivVertex Top3 1
  | 0 => mkSubdiv1 {0} (Finset.singleton_nonempty 0)
  | 1 => mkSubdiv1 {1} (Finset.singleton_nonempty 1)
  | 2 => mkSubdiv1 {2} (Finset.singleton_nonempty 2)
  | 3 => mkSubdiv1 {0, 1} (by decide)
  | 4 => mkSubdiv1 {0, 2} (by decide)
  | 5 => mkSubdiv1 {1, 2} (by decide)
  | 6 => mkSubdiv1 Finset.univ Finset.univ_nonempty

private theorem subdivVertexEmbed_mkSubdiv1_pair (a b : Fin 3) (hab : a ≠ b) :
    subdivVertexEmbed Top3 exampleTriangleVertices 1
      (mkSubdiv1 {a, b} (Finset.insert_nonempty a {b})) =
      (2 : ℝ)⁻¹ • (exampleTriangleVertices a + exampleTriangleVertices b) := by
  rw [subdivVertexEmbed_succ_eq_smul_sum]
  change (({a, b} : Finset (Fin 3)).card : ℝ)⁻¹ •
    ∑ σ ∈ ({a, b} : Finset (Fin 3)), exampleTriangleVertices σ = _
  rw [Finset.sum_pair hab, Finset.card_pair hab]; norm_num

private theorem subdivVertexEmbed_pair_coords (a b : Fin 3) (hab : a ≠ b) (i : Fin 7)
    (hface : exampleSubdivFace i = mkSubdiv1 {a, b} (Finset.insert_nonempty a {b}))
    (h : ∀ j : Fin 2, (2 : ℝ)⁻¹ * (exampleTriangleVertices a j + exampleTriangleVertices b j) =
      exampleSubdivVertices i j) :
    subdivVertexEmbed Top3 exampleTriangleVertices 1 (exampleSubdivFace i) =
      exampleSubdivVertices i := by
  rw [hface, subdivVertexEmbed_mkSubdiv1_pair a b hab]
  refine PiLp.ext fun j ↦ ?_; simp [PiLp.smul_apply, PiLp.add_apply]; linarith [h j]

private theorem subdivVertexEmbed_exampleSubdivFace (i : Fin 7) :
    subdivVertexEmbed Top3 exampleTriangleVertices 1 (exampleSubdivFace i) =
      exampleSubdivVertices i := by
  fin_cases i
  · exact (subdivVertexEmbed_succ_singleton _ exampleTriangleVertices 0 (0 : Fin 3)).trans
      (by simp [exampleSubdivVertices])
  · exact (subdivVertexEmbed_succ_singleton _ exampleTriangleVertices 0 (1 : Fin 3)).trans
      (by simp [exampleSubdivVertices])
  · exact (subdivVertexEmbed_succ_singleton _ exampleTriangleVertices 0 (2 : Fin 3)).trans
      (by simp [exampleSubdivVertices])
  · exact subdivVertexEmbed_pair_coords 0 1 (by decide) 3 rfl
      (by intro j; fin_cases j <;> simp [exampleTriangleVertices, exampleSubdivVertices])
  · exact subdivVertexEmbed_pair_coords 0 2 (by decide) 4 rfl
      (by intro j; fin_cases j <;> simp [exampleTriangleVertices, exampleSubdivVertices])
  · exact subdivVertexEmbed_pair_coords 1 2 (by decide) 5 rfl
      (by intro j; fin_cases j <;> simp [exampleTriangleVertices, exampleSubdivVertices])
  · rw [subdivVertexEmbed_succ_eq_smul_sum]
    change ((Finset.univ : Finset (Fin 3)).card : ℝ)⁻¹ •
      ∑ σ : Fin 3, exampleTriangleVertices σ = _
    refine PiLp.ext fun j ↦ ?_; rw [Fin.sum_univ_three]
    have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by norm_num
    rw [hcard]; fin_cases j <;> simp [exampleSubdivVertices, PiLp.smul_apply, PiLp.add_apply] <;>
      norm_num

private theorem surj_exampleSubdivFace (σ : SubdivVertex Top3 1) :
    ∃ i : Fin 7, exampleSubdivFace i = σ := by
  rcases mem_fin3NonemptyFaces_cases σ.1 ((mem_fin3NonemptyFaces_iff σ.1).mpr σ.2) with
    h | h | h | h | h | h | h <;>
    first
    | exact ⟨0, Subtype.ext h.symm⟩ | exact ⟨1, Subtype.ext h.symm⟩ | exact ⟨2, Subtype.ext h.symm⟩
    | exact ⟨3, Subtype.ext h.symm⟩ | exact ⟨4, Subtype.ext h.symm⟩ | exact ⟨5, Subtype.ext h.symm⟩
    | exact ⟨6, Subtype.ext h.symm⟩

/-- The range of `exampleSubdivVertices` equals the vertex set of `subdivGeomComplex
exampleTriangleSimplex 1`. -/
theorem range_exampleSubdivVertices :
    Set.range exampleSubdivVertices = (subdivGeomComplex exampleTriangleSimplex 1).vertices := by
  rw [subdivGeomComplex_vertices]; ext w; simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨exampleSubdivFace i, hi ▸ subdivVertexEmbed_exampleSubdivFace i⟩,
    fun ⟨σ, hσ⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := surj_exampleSubdivFace σ
  exact ⟨i, (subdivVertexEmbed_exampleSubdivFace i).symm.trans hσ⟩

/-- Vertex family for the subdivision $2$-simplex $\{v^0, v^{01}, v^{012}\}$. -/
noncomputable def exampleSubdiv012Vertices : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![2 / 3, 2 / 3]

/-- Linear independence of the edge vectors $v^{01} - v^0 = (1, 0)$ and
$v^{012} - v^0 = (2/3, 2/3)$. -/
theorem linearIndependent_exampleSubdiv012Vertices :
    LinearIndependent ℝ
      (fun i : Fin 2 ↦ exampleSubdiv012Vertices i.succ - exampleSubdiv012Vertices 0) :=
  linearIndependent_planar_two (by simp [exampleSubdiv012Vertices])

/-- The subdivision $2$-simplex $\{v^0, v^{01}, v^{012}\}$ of $\mathrm{Sd}\,K$ with vertices
$(0, 0)$, $(1, 0)$, and $(2/3, 2/3)$. -/
noncomputable def exampleSubdivSimplex012 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  Affine.Simplex.ofLinearIndependentSubZero exampleSubdiv012Vertices
    linearIndependent_exampleSubdiv012Vertices

/-- The test point $x = (1/2, 1/2) \in \mathbb{R}^2$. -/
noncomputable def examplePoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Definitional unfolding of `examplePoint`. -/
theorem examplePoint_def : examplePoint = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl

private theorem examplePoint_pair_of_comb
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (α : Fin 3 → ℝ)
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1) (hcomb : ∑ i, α i • s.points i = examplePoint) :
    simplexCoords s examplePoint = α ∧ examplePoint ∈ s.closedSimplex :=
  ⟨simplexCoords_eq_of_sum_smul s h0 h1 hcomb, s.mem_closedSimplex_iff.mpr ⟨_, h0, h1, hcomb⟩⟩

private theorem examplePoint_pair_triangle :
    simplexCoords exampleTriangleSimplex examplePoint = ![1 / 2, 1 / 4, 1 / 4] ∧
      examplePoint ∈ exampleTriangleSimplex.closedSimplex :=
  examplePoint_pair_of_comb exampleTriangleSimplex ![1 / 2, 1 / 4, 1 / 4]
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
    (by refine PiLp.ext fun j ↦ ?_; rw [Fin.sum_univ_three]
        fin_cases j <;> simp [exampleTriangleSimplex, exampleTriangleVertices, examplePoint,
          PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> norm_num)

/-- The point $x = (1/2, 1/2)$ lies in `exampleTriangleSimplex.closedSimplex`. -/
theorem examplePoint_mem_exampleTriangleSimplex :
    examplePoint ∈ exampleTriangleSimplex.closedSimplex :=
  examplePoint_pair_triangle.2

/-- The barycentric coordinates of $x = (1/2, 1/2)$ with respect to `exampleTriangleSimplex` are
$(1/2, 1/4, 1/4)$. -/
theorem simplexCoords_examplePoint_triangle :
    simplexCoords exampleTriangleSimplex examplePoint = ![1 / 2, 1 / 4, 1 / 4] :=
  examplePoint_pair_triangle.1

private theorem examplePoint_pair_subdiv012 :
    simplexCoords exampleSubdivSimplex012 examplePoint = ![1 / 4, 0, 3 / 4] ∧
      examplePoint ∈ exampleSubdivSimplex012.closedSimplex :=
  examplePoint_pair_of_comb exampleSubdivSimplex012 ![1 / 4, 0, 3 / 4]
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
    (by refine PiLp.ext fun j ↦ ?_; rw [Fin.sum_univ_three]
        fin_cases j <;> simp [exampleSubdivSimplex012, exampleSubdiv012Vertices, examplePoint,
          PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> norm_num)

/-- The point $x = (1/2, 1/2)$ lies in `exampleSubdivSimplex012.closedSimplex`. -/
theorem examplePoint_mem_exampleSubdivSimplex012 :
    examplePoint ∈ exampleSubdivSimplex012.closedSimplex :=
  examplePoint_pair_subdiv012.2

/-- The barycentric coordinates of $x = (1/2, 1/2)$ with respect to $\{v^0, v^{01}, v^{012}\}$ are
$(1/4, 0, 3/4)$. -/
theorem simplexCoords_examplePoint_subdiv012 :
    simplexCoords exampleSubdivSimplex012 examplePoint = ![1 / 4, 0, 3 / 4] :=
  examplePoint_pair_subdiv012.1

/-- The point $x = (1/2, 1/2)$ lies in `(subdivGeomComplex exampleTriangleSimplex 1).space`. -/
theorem examplePoint_mem_subdivGeomComplex :
    examplePoint ∈ (subdivGeomComplex exampleTriangleSimplex 1).space := by
  rw [subdivGeomComplex_space]; exact examplePoint_mem_exampleTriangleSimplex

private theorem exampleRho_mem_iterSubdivComplex :
    ({exampleSubdivFace 0, exampleSubdivFace 3, exampleSubdivFace 6} :
      Finset (SubdivVertex Top3 1)) ∈ iterSubdivComplex Top3 1 :=
  (mem_fin3Chains_iff
    {exampleSubdivFace 0, exampleSubdivFace 3, exampleSubdivFace 6}).mp (by decide)

private theorem sum_triple_vertices {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ w ∈ ({exampleSubdivVertices 0, exampleSubdivVertices 3, exampleSubdivVertices 6} :
      Finset _), f w =
      f (exampleSubdivVertices 0) + f (exampleSubdivVertices 3) + f (exampleSubdivVertices 6) := by
  have hne : ∀ {a b : Fin 7}, a ≠ b → exampleSubdivVertices a ≠ exampleSubdivVertices b :=
    fun hab h ↦ hab (exampleSubdivVertices_injective h)
  rw [Finset.sum_insert (by simp [hne (by decide : (0 : Fin 7) ≠ 3),
    hne (by decide : (0 : Fin 7) ≠ 6)]),
    Finset.sum_insert (by simp [hne (by decide : (3 : Fin 7) ≠ 6)]),
    Finset.sum_singleton, add_assoc]

/-- With respect to the $7$-vertex enumeration $\{v^0, v^1, v^2, v^{01}, v^{02}, v^{12}, v^{012}\}$
of $\mathrm{Sd}\,K$, the barycentric coordinates of $x = (1/2, 1/2)$ are
$(1/4, 0, 0, 0, 0, 0, 3/4)$. -/
theorem indexedBarycentricCoord_examplePoint_subdiv :
    indexedBarycentricCoord (subdivGeomComplex exampleTriangleSimplex 1)
      exampleSubdivVertices exampleSubdivVertices_injective examplePoint =
      ![1 / 4, 0, 0, 0, 0, 0, 3 / 4] := by
  classical
  let K₁ := subdivGeomComplex exampleTriangleSimplex 1
  let ρ : Finset (SubdivVertex Top3 1) :=
    {exampleSubdivFace 0, exampleSubdivFace 3, exampleSubdivFace 6}
  let σ := ρ.image (subdivVertexEmbed Top3 exampleTriangleVertices 1)
  have hσ : σ ∈ K₁.faces :=
    (subdivGeomComplex_faces exampleTriangleSimplex 1 σ).mpr
      ⟨ρ, exampleRho_mem_iterSubdivComplex, rfl⟩
  have hσ_eq : σ = {exampleSubdivVertices 0, exampleSubdivVertices 3, exampleSubdivVertices 6} := by
    simp only [σ, ρ, Finset.image_insert, Finset.image_singleton,
      subdivVertexEmbed_exampleSubdivFace]
  have hxσ : examplePoint ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hx_sub := examplePoint_mem_exampleSubdivSimplex012
    rw [Affine.Simplex.closedSimplex_def] at hx_sub
    refine convexHull_mono (fun w hw ↦ ?_) hx_sub
    obtain ⟨i, rfl⟩ := hw; rw [hσ_eq]
    fin_cases i <;> simp [exampleSubdivSimplex012, exampleSubdiv012Vertices, exampleSubdivVertices]
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
    if w = exampleSubdivVertices 0 then (1 / 4 : ℝ)
    else if w = exampleSubdivVertices 6 then (3 / 4 : ℝ) else 0
  have hc0 : c (exampleSubdivVertices 0) = 1 / 4 := by simp [c]
  have hc3 : c (exampleSubdivVertices 3) = 0 := by simp [c, exampleSubdivVertices_eq_iff]
  have hc6 : c (exampleSubdivVertices 6) = 3 / 4 := by simp [c, exampleSubdivVertices_eq_iff]
  have hc_supp : ∀ w ∉ σ, c w = 0 := fun w hw ↦ by
    rw [hσ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    push Not at hw; simp [c, hw.1, hw.2.2]
  have hc_sum : ∑ w ∈ σ, c w = 1 := by
    rw [hσ_eq, sum_triple_vertices, hc0, hc3, hc6]; norm_num
  have hc_comb : ∑ w ∈ σ, c w • w = examplePoint := by
    rw [hσ_eq, sum_triple_vertices, hc0, hc3, hc6, zero_smul, add_zero]
    refine PiLp.ext fun j ↦ ?_
    fin_cases j <;> simp [exampleSubdivVertices, examplePoint, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num
  have huniq : c = simplexBarycentricCoord K₁ hσ examplePoint :=
    simplexBarycentricCoord_unique K₁ hσ hxσ hc_supp hc_sum hc_comb
  ext i
  rw [indexedBarycentricCoord_eq_complexBarycentricCoord,
    complexBarycentricCoord_eq_simplexBarycentricCoord K₁ hσ hxσ, ← huniq]
  simp only [c, exampleSubdivVertices_eq_iff]
  fin_cases i <;> simp

end WorkedExample

end Papers.arxiv_2403_15083
