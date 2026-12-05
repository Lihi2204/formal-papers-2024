module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyasu Koizumi, "Constrained Hamiltonian
   dynamics for electrons in magnetic field and additional forces besides the Lorentz force
   acting on electrons", arXiv:2404.18019 (v1), https://arxiv.org/abs/2404.18019, DOI:
   https://doi.org/10.1088/1751-8121/ad8199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flattened 3D Lattice Euler Relation and Discrete Hodge Uniqueness of $\nabla\chi$

This module formalizes the topological and discrete-Hodge foundations of the single-valuedness and
local charge-conservation constraints for the phase-gradient field $\nabla\chi$ in Sections 2.1–2.2
of Hiroyasu Koizumi, *Constrained Hamiltonian dynamics for electrons in magnetic field and
additional forces besides the Lorentz force acting on electrons* (`arXiv:2404.18019v1`).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `cuboidLatticeVertices`, `cuboidLatticeEdges`, `cuboidLatticeFaces`, `cuboidLatticeCells`,
  `flattenedCuboidPlaquettes`, `flattenedCuboid_euler_eq`: cell counts and the 2D Euler relation
  $N_b = N_p + N_v - 1$ obtained after removing one face per 3D cell to flatten
  a cuboid grid.
* `connected_edge_count_eq`, `connected_cyclomaticNumber_eq`: Euler / cyclomatic rank identity
  $|E| = \nu(G) + |V| - 1$ for an arbitrary finite connected graph.
* `graphIncidenceOp`, `adjoint_graphIncidenceOp_apply`, `graphCycleSpace`, `graphCutSpace`,
  `graphCycleSpace_orthogonal_graphCutSpace`, `graphCycleSpace_sup_graphCutSpace_eq_top`:
  discrete incidence operator, cycle space $\ker B$, cut/gradient space $\mathrm{im} B^T$,
  and orthogonal Hodge decomposition $\mathbb{R}^E = \ker B \oplus \mathrm{im} B^T$.
* `finrank_graphCutSpace_eq`, `finrank_graphCycleSpace_eq`: dimension counts
  $\dim \mathrm{im} B^T = N_v - 1$ and $\dim \ker B = \nu(G) = N_p$ on connected graphs.
* `sum_graphIncidenceOp_eq_zero`, `mem_range_graphIncidenceOp_iff`,
  `existsUnique_discrete_phase_grad`, `existsUnique_discrete_phase_grad_sourceless`: automatic
  total-charge conservation $\sum_v (B\,\delta\chi)_v = 0$ and unique reconstruction of the
  discrete phase-difference vector $\delta\chi$ from $N_p$ cycle winding conditions and $N_v - 1$
  independent vertex conservation equations.
-/

public section

namespace Papers.arxiv_2404_18019.LatticeHodge

open SimpleGraph PaperLib.SimpleGraph PaperLib.SimpleGraph.WeightedGraph
open scoped InnerProductSpace Matrix

/-! ### 1. Flattened 3D Cuboid Lattice Cell Counts and Euler Relation -/

/-- Number of vertices $N_v = (L_x + 1)(L_y + 1)(L_z + 1)$ of an $L_x \times L_y \times L_z$
3D cuboid lattice. -/
def cuboidLatticeVertices (Lx Ly Lz : ℕ) : ℕ :=
  (Lx + 1) * (Ly + 1) * (Lz + 1)

/-- Number of bonds (edges) $N_b$ of an $L_x \times L_y \times L_z$ 3D cuboid lattice. -/
def cuboidLatticeEdges (Lx Ly Lz : ℕ) : ℕ :=
  Lx * (Ly + 1) * (Lz + 1) + (Lx + 1) * Ly * (Lz + 1) + (Lx + 1) * (Ly + 1) * Lz

/-- Total number of 2D faces of an $L_x \times L_y \times L_z$ 3D cuboid lattice before
flattening. -/
def cuboidLatticeFaces (Lx Ly Lz : ℕ) : ℕ :=
  Lx * Ly * (Lz + 1) + Lx * (Ly + 1) * Lz + (Lx + 1) * Ly * Lz

/-- Number of 3D elementary cuboid cells $L_x L_y L_z$ of an $L_x \times L_y \times L_z$
lattice. -/
def cuboidLatticeCells (Lx Ly Lz : ℕ) : ℕ :=
  Lx * Ly * Lz

/-- Number of remaining plaquettes $N_p$ after flattening a 3D cuboid lattice by removing one
face per 3D cell so that every cell connects to the exterior. -/
def flattenedCuboidPlaquettes (Lx Ly Lz : ℕ) : ℕ :=
  cuboidLatticeFaces Lx Ly Lz - cuboidLatticeCells Lx Ly Lz

theorem cuboidLatticeCells_le_faces (Lx Ly Lz : ℕ) :
    cuboidLatticeCells Lx Ly Lz ≤ cuboidLatticeFaces Lx Ly Lz := by
  dsimp [cuboidLatticeCells, cuboidLatticeFaces]
  have h : Lx * Ly * Lz ≤ Lx * Ly * (Lz + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ Lz)
  omega

theorem one_le_cuboidLatticeVertices (Lx Ly Lz : ℕ) :
    1 ≤ cuboidLatticeVertices Lx Ly Lz := by
  dsimp [cuboidLatticeVertices]
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos Lx) (Nat.succ_pos Ly)) (Nat.succ_pos Lz)

/-- Euler's relation in additive form $N_p + N_v = N_b + 1$ for any flattened 3D cuboid
lattice. -/
theorem flattenedCuboid_euler_add_one (Lx Ly Lz : ℕ) :
    flattenedCuboidPlaquettes Lx Ly Lz + cuboidLatticeVertices Lx Ly Lz =
      cuboidLatticeEdges Lx Ly Lz + 1 := by
  have hle := cuboidLatticeCells_le_faces Lx Ly Lz
  zify [flattenedCuboidPlaquettes, hle]
  dsimp [cuboidLatticeFaces, cuboidLatticeCells, cuboidLatticeVertices, cuboidLatticeEdges]
  ring

/-- Euler's relation $N_b = N_p + N_v - 1$ for any flattened 3D cuboid lattice. -/
theorem flattenedCuboid_euler_eq (Lx Ly Lz : ℕ) :
    cuboidLatticeEdges Lx Ly Lz =
      flattenedCuboidPlaquettes Lx Ly Lz + cuboidLatticeVertices Lx Ly Lz - 1 := by
  have h := flattenedCuboid_euler_add_one Lx Ly Lz
  omega

/-- Vertex count $N_v = 18$ for the $2 \times 2 \times 1$ flattened cuboid lattice. -/
theorem cuboidLatticeVertices_2_2_1 : cuboidLatticeVertices 2 2 1 = 18 := by
  decide

/-- Bond count $N_b = 33$ for the $2 \times 2 \times 1$ flattened cuboid lattice. -/
theorem cuboidLatticeEdges_2_2_1 : cuboidLatticeEdges 2 2 1 = 33 := by
  decide

/-- Plaquette count $N_p = 16$ for the $2 \times 2 \times 1$ flattened cuboid lattice after
removing $4$ shaded faces. -/
theorem flattenedCuboidPlaquettes_2_2_1 : flattenedCuboidPlaquettes 2 2 1 = 16 := by
  decide

/-- Vertex count $N_v = 27$ for the $2 \times 2 \times 2$ flattened cuboid lattice. -/
theorem cuboidLatticeVertices_2_2_2 : cuboidLatticeVertices 2 2 2 = 27 := by
  decide

/-- Bond count $N_b = 54$ for the $2 \times 2 \times 2$ flattened cuboid lattice. -/
theorem cuboidLatticeEdges_2_2_2 : cuboidLatticeEdges 2 2 2 = 54 := by
  decide

/-- Plaquette count $N_p = 28$ for the $2 \times 2 \times 2$ flattened cuboid lattice after
removing $8$ shaded faces. -/
theorem flattenedCuboidPlaquettes_2_2_2 : flattenedCuboidPlaquettes 2 2 2 = 28 := by
  decide

/-! ### 2. Connected Graph Cyclomatic Euler Relation -/

/-- For any finite connected graph $G$, the edge count satisfies
$|E(G)| = \nu(G) + |V(G)| - 1$. -/
theorem connected_edge_count_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    G.edgeFinset.card = G.cyclomaticNumber + Fintype.card V - 1 := by
  have h := hG.cyclomaticNumber_add_card_verts
  omega

/-- For any finite connected graph $G$, the cyclomatic number satisfies
$\nu(G) = |E(G)| + 1 - |V(G)|$. -/
theorem connected_cyclomaticNumber_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    G.cyclomaticNumber = G.edgeFinset.card + 1 - Fintype.card V := by
  have h := hG.cyclomaticNumber_add_card_verts
  omega

/-! ### 3. Discrete Incidence Operator, Cycle Space, and Cut Space -/

section DiscreteHodge

/-- Equivalence between `G.edgeSet` and `(ofSimpleGraph G).graph.edgeSet`. -/
@[expose] noncomputable def edgeSetEquivOfSimpleGraph {V : Type*} (G : SimpleGraph V) :
    G.edgeSet ≃ (ofSimpleGraph G).graph.edgeSet :=
  Equiv.subtypeEquivRight fun e ↦ by rw [ofSimpleGraph_graph]

/-- Oriented vertex-edge incidence matrix $B \in \mathbb{R}^{V \times E(G)}$ of a simple graph
`G`, indexed directly by `V` and `G.edgeSet`. -/
@[expose] noncomputable def incidenceMat {V : Type*} (G : SimpleGraph V) : Matrix V G.edgeSet ℝ :=
  fun v e ↦ (ofSimpleGraph G).incidenceMatrix v (edgeSetEquivOfSimpleGraph G e)

theorem incidenceMat_def {V : Type*} (G : SimpleGraph V) :
    incidenceMat G =
      fun v e ↦ (ofSimpleGraph G).incidenceMatrix v (edgeSetEquivOfSimpleGraph G e) :=
  rfl

@[simp]
theorem incidenceMat_apply {V : Type*} (G : SimpleGraph V) (v : V) (e : G.edgeSet) :
    incidenceMat G v e =
      (ofSimpleGraph G).incidenceMatrix v (edgeSetEquivOfSimpleGraph G e) :=
  rfl

private lemma transpose_incidenceMat_mulVec_apply_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} (X : WeightedGraph V) (hG : X.graph = G) (φ : V → ℝ) (e : G.edgeSet) :
    (((fun (v : V) (e' : G.edgeSet) ↦
        X.incidenceMatrix v (Equiv.subtypeEquivRight (fun _ ↦ by rw [hG]) e')) :
        Matrix V G.edgeSet ℝ)ᵀ *ᵥ φ) e =
      Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2) *
        (φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2) := by
  subst hG
  exact X.transpose_incidenceMatrix_mulVec_apply φ e

private lemma transpose_incidenceMat_mulVec_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (φ : V → ℝ) (e : G.edgeSet) :
    ((incidenceMat G)ᵀ *ᵥ φ) e = φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2 := by
  simp only [incidenceMat_def, edgeSetEquivOfSimpleGraph]
  rw [transpose_incidenceMat_mulVec_apply_aux (ofSimpleGraph G) (ofSimpleGraph_graph G) φ e,
    ofSimpleGraph_weight_of_adj (edgeEndpoints_adj e), Real.sqrt_one, one_mul]

private lemma incidenceMat_mul_transpose_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} (X : WeightedGraph V) (hG : X.graph = G) [Fintype G.edgeSet] :
    let M : Matrix V G.edgeSet ℝ :=
      fun v e' ↦ X.incidenceMatrix v (Equiv.subtypeEquivRight (fun _ ↦ by rw [hG]) e')
    M * Mᵀ = X.laplacian := by
  subst hG
  exact X.incidenceMatrix_mul_transpose

private lemma incidenceMat_mul_transpose {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    incidenceMat G * (incidenceMat G)ᵀ = (ofSimpleGraph G).laplacian := by
  simp only [incidenceMat_def, edgeSetEquivOfSimpleGraph]
  exact incidenceMat_mul_transpose_aux (ofSimpleGraph G) (ofSimpleGraph_graph G)

private lemma vecMul_one_incidenceMat_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} (X : WeightedGraph V) (hG : X.graph = G) :
    let M : Matrix V G.edgeSet ℝ :=
      fun v e' ↦ X.incidenceMatrix v (Equiv.subtypeEquivRight (fun _ ↦ by rw [hG]) e')
    (1 : V → ℝ) ᵥ* M = 0 := by
  subst hG
  exact X.vecMul_one_incidenceMatrix

private lemma vecMul_one_incidenceMat {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (1 : V → ℝ) ᵥ* incidenceMat G = 0 := by
  simp only [incidenceMat_def, edgeSetEquivOfSimpleGraph]
  exact vecMul_one_incidenceMat_aux (ofSimpleGraph G) (ofSimpleGraph_graph G)

/-- Oriented vertex-edge incidence linear map $B : \mathbb{R}^{E(G)} \to \mathbb{R}^{V}$ on
Euclidean edge and vertex spaces. -/
@[expose] noncomputable def graphIncidenceOp {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun δχ := WithLp.toLp 2 (incidenceMat G *ᵥ δχ.ofLp)
  map_add' x y := by
    ext v
    change (incidenceMat G *ᵥ (x.ofLp + y.ofLp)) v =
      (incidenceMat G *ᵥ x.ofLp) v + (incidenceMat G *ᵥ y.ofLp) v
    rw [Matrix.mulVec_add, Pi.add_apply]
  map_smul' r x := by
    ext v
    change (incidenceMat G *ᵥ (r • x.ofLp)) v = r * (incidenceMat G *ᵥ x.ofLp) v
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem graphIncidenceOp_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (δχ : EuclideanSpace ℝ G.edgeSet) :
    graphIncidenceOp G δχ = WithLp.toLp 2 (incidenceMat G *ᵥ δχ.ofLp) :=
  rfl

@[simp]
theorem graphIncidenceOp_apply {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (δχ : EuclideanSpace ℝ G.edgeSet) (v : V) :
    graphIncidenceOp G δχ v = (incidenceMat G *ᵥ δχ.ofLp) v :=
  rfl

/-- Discrete gradient (coboundary) linear map $d_0 : \mathbb{R}^V \to \mathbb{R}^{E(G)}$ sending
a vertex potential $\varphi$ to the edge differences $(d_0 \varphi)_e = \varphi(u_e) - \varphi(v_e)$
along each oriented bond $e = (u_e, v_e)$. -/
@[expose] noncomputable def graphCoboundaryOp {V : Type*} (G : SimpleGraph V) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet where
  toFun φ := WithLp.toLp 2 fun e : G.edgeSet ↦ φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2
  map_add' φ ψ := by
    ext e
    change (φ (edgeEndpoints e).1 + ψ (edgeEndpoints e).1) -
      (φ (edgeEndpoints e).2 + ψ (edgeEndpoints e).2) =
      (φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2) +
        (ψ (edgeEndpoints e).1 - ψ (edgeEndpoints e).2)
    ring
  map_smul' r φ := by
    ext e
    change r * φ (edgeEndpoints e).1 - r * φ (edgeEndpoints e).2 =
      r * (φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2)
    ring

theorem graphCoboundaryOp_def {V : Type*} (G : SimpleGraph V) (φ : EuclideanSpace ℝ V) :
    graphCoboundaryOp G φ =
      WithLp.toLp 2 fun e : G.edgeSet ↦ φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2 :=
  rfl

@[simp]
theorem graphCoboundaryOp_apply {V : Type*} (G : SimpleGraph V) (φ : EuclideanSpace ℝ V)
    (e : G.edgeSet) :
    graphCoboundaryOp G φ e = φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2 :=
  rfl

private lemma adjoint_graphIncidenceOp_eq_toLp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (φ : EuclideanSpace ℝ V) :
    (graphIncidenceOp G).adjoint φ = WithLp.toLp 2 ((incidenceMat G)ᵀ *ᵥ φ.ofLp) := by
  apply ext_inner_left ℝ
  intro δχ
  rw [LinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, graphIncidenceOp_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- On any finite vertex set, the discrete coboundary operator $d_0$ coincides with the
Hilbert-space adjoint $B^*$ of the incidence operator $B$. -/
theorem graphCoboundaryOp_eq_adjoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphCoboundaryOp G = (graphIncidenceOp G).adjoint := by
  ext φ e
  rw [adjoint_graphIncidenceOp_eq_toLp]
  simp only [graphCoboundaryOp_apply]
  rw [transpose_incidenceMat_mulVec_apply]

/-- Explicit action of the adjoint incidence operator $B^* : \mathbb{R}^V \to \mathbb{R}^{E(G)}$:
on each oriented bond $e = (u_e, v_e)$, $(B^* \varphi)_e = \varphi(u_e) - \varphi(v_e)$. -/
theorem adjoint_graphIncidenceOp_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (φ : EuclideanSpace ℝ V) (e : G.edgeSet) :
    (graphIncidenceOp G).adjoint φ e =
      φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2 := by
  rw [← graphCoboundaryOp_eq_adjoint G, graphCoboundaryOp_apply]

/-- The discrete cycle space $\ker B \le \mathbb{R}^{E(G)}$ of sourceless edge circulations. -/
@[expose] noncomputable def graphCycleSpace {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
  LinearMap.ker (graphIncidenceOp G)

theorem graphCycleSpace_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    graphCycleSpace G = LinearMap.ker (graphIncidenceOp G) :=
  rfl

@[simp]
theorem mem_graphCycleSpace_iff {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (δχ : EuclideanSpace ℝ G.edgeSet) :
    δχ ∈ graphCycleSpace G ↔ graphIncidenceOp G δχ = 0 :=
  LinearMap.mem_ker

/-- The discrete cut (gradient) space $\mathrm{im} d_0 = \mathrm{im} B^* \le
\mathbb{R}^{E(G)}$ of exact bond differences $\varphi(u_e) - \varphi(v_e)$. -/
@[expose] noncomputable def graphCutSpace {V : Type*} (G : SimpleGraph V) :
    Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
  LinearMap.range (graphCoboundaryOp G)

theorem graphCutSpace_def {V : Type*} (G : SimpleGraph V) :
    graphCutSpace G = LinearMap.range (graphCoboundaryOp G) :=
  rfl

theorem graphCutSpace_eq_range_adjoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphCutSpace G = LinearMap.range (graphIncidenceOp G).adjoint := by
  rw [graphCutSpace_def, graphCoboundaryOp_eq_adjoint]

/-- An edge field belongs to `graphCutSpace G` if and only if it is the discrete gradient of a
vertex potential $\varphi : V \to \mathbb{R}$. -/
theorem mem_graphCutSpace_iff {V : Type*} (G : SimpleGraph V)
    (g : EuclideanSpace ℝ G.edgeSet) :
    g ∈ graphCutSpace G ↔
      ∃ φ : V → ℝ, ∀ e : G.edgeSet, g e = φ (edgeEndpoints e).1 - φ (edgeEndpoints e).2 := by
  simp only [graphCutSpace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.ofLp, fun e ↦ graphCoboundaryOp_apply G φ e⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨WithLp.toLp 2 φ, ?_⟩
    ext e
    rw [graphCoboundaryOp_apply]
    exact (hφ e).symm

/-- Every cycle vector in $\ker B$ is orthogonal to every gradient/cut vector in
$\mathrm{im} B^*$. -/
theorem graphCycleSpace_orthogonal_graphCutSpace {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∀ c ∈ graphCycleSpace G, ∀ g ∈ graphCutSpace G, ⟪c, g⟫_ℝ = 0 := by
  have : Fintype V := Fintype.ofFinite V
  intro c hc g hg
  rw [mem_graphCycleSpace_iff] at hc
  rw [graphCutSpace_eq_range_adjoint G, LinearMap.mem_range] at hg
  obtain ⟨φ, rfl⟩ := hg
  rw [LinearMap.adjoint_inner_right, hc, inner_zero_left]

/-- The orthogonal complement of the discrete cut space is the discrete cycle space. -/
theorem orthogonal_graphCutSpace_eq_graphCycleSpace {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (graphCutSpace G)ᗮ = graphCycleSpace G := by
  have : Fintype V := Fintype.ofFinite V
  ext x
  rw [Submodule.mem_orthogonal, mem_graphCycleSpace_iff]
  constructor
  · intro hx
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have hmem : (graphIncidenceOp G).adjoint (graphIncidenceOp G x) ∈ graphCutSpace G := by
      rw [graphCutSpace_eq_range_adjoint G]
      exact LinearMap.mem_range_self _ _
    have h0 := hx _ hmem
    rwa [LinearMap.adjoint_inner_left] at h0
  · intro hx g hg
    rw [real_inner_comm]
    exact graphCycleSpace_orthogonal_graphCutSpace G x
      ((mem_graphCycleSpace_iff G x).mpr hx) g hg

/-- The orthogonal complement of the discrete cycle space is the discrete cut space. -/
theorem orthogonal_graphCycleSpace_eq_graphCutSpace {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (graphCycleSpace G)ᗮ = graphCutSpace G := by
  rw [← orthogonal_graphCutSpace_eq_graphCycleSpace G, Submodule.orthogonal_orthogonal]

/-- Discrete Hodge / Kirchhoff orthogonal sum decomposition:
$\mathbb{R}^{E(G)} = \ker B \sqcup \mathrm{im} B^*$. -/
theorem graphCycleSpace_sup_graphCutSpace_eq_top {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphCycleSpace G ⊔ graphCutSpace G = ⊤ := by
  rw [← orthogonal_graphCutSpace_eq_graphCycleSpace G, sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- The discrete cycle space and cut space intersect trivially. -/
theorem graphCycleSpace_inf_graphCutSpace_eq_bot {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphCycleSpace G ⊓ graphCutSpace G = ⊥ := by
  rw [← orthogonal_graphCutSpace_eq_graphCycleSpace G, inf_comm]
  exact Submodule.inf_orthogonal_eq_bot (graphCutSpace G)

/-- The discrete cycle space and cut space are complementary subspaces of
$\mathbb{R}^{E(G)}$. -/
theorem isCompl_graphCycleSpace_graphCutSpace {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    IsCompl (graphCycleSpace G) (graphCutSpace G) :=
  isCompl_iff.mpr
    ⟨disjoint_iff.mpr (graphCycleSpace_inf_graphCutSpace_eq_bot G),
      codisjoint_iff.mpr (graphCycleSpace_sup_graphCutSpace_eq_top G)⟩

/-! ### 4. Dimensions of Cycle and Cut Spaces for Connected Graphs -/

private lemma ker_adjoint_graphIncidenceOp_iff_laplacian {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (φ : EuclideanSpace ℝ V) :
    (graphIncidenceOp G).adjoint φ = 0 ↔
      (ofSimpleGraph G).laplacian.toLin' φ.ofLp = 0 := by
  constructor
  · intro hφ
    have hcomp : graphIncidenceOp G ((graphIncidenceOp G).adjoint φ) = 0 := by
      rw [hφ, map_zero]
    rw [adjoint_graphIncidenceOp_eq_toLp] at hcomp
    have hmul : (ofSimpleGraph G).laplacian *ᵥ φ.ofLp = 0 := by
      rw [← incidenceMat_mul_transpose, ← Matrix.mulVec_mulVec]
      exact congrArg WithLp.ofLp hcomp
    simpa [Matrix.toLin'_apply] using hmul
  · intro hlap
    have hmul : (ofSimpleGraph G).laplacian *ᵥ φ.ofLp = 0 := by
      simpa [Matrix.toLin'_apply] using hlap
    have hcomp : graphIncidenceOp G ((graphIncidenceOp G).adjoint φ) = 0 := by
      rw [adjoint_graphIncidenceOp_eq_toLp]
      ext v
      simp only [graphIncidenceOp_apply, PiLp.zero_apply]
      have hv := congrFun hmul v
      rwa [← incidenceMat_mul_transpose, ← Matrix.mulVec_mulVec] at hv
    rw [← inner_self_eq_zero (𝕜 := ℝ), LinearMap.adjoint_inner_right, hcomp, inner_zero_left]

/-- For a finite connected graph $G$, the kernel of $B^*$ consists solely of constant vertex
potentials and therefore has dimension $1$. -/
theorem finrank_ker_adjoint_graphIncidenceOp_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.Connected) :
    Module.finrank ℝ (LinearMap.ker (graphIncidenceOp G).adjoint) = 1 := by
  classical
  let eV : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  let equivKer :
      LinearMap.ker (graphIncidenceOp G).adjoint ≃ₗ[ℝ]
        LinearMap.ker (ofSimpleGraph G).laplacian.toLin' :=
    { toFun := fun φ ↦
        ⟨eV φ.1, LinearMap.mem_ker.mpr
          ((ker_adjoint_graphIncidenceOp_iff_laplacian G φ.1).mp (LinearMap.mem_ker.mp φ.2))⟩
      invFun := fun ψ ↦
        ⟨eV.symm ψ.1, LinearMap.mem_ker.mpr
          ((ker_adjoint_graphIncidenceOp_iff_laplacian G (eV.symm ψ.1)).mpr
            (by
              change (ofSimpleGraph G).laplacian.toLin' ψ.1 = 0
              exact LinearMap.mem_ker.mp ψ.2))⟩
      left_inv := fun φ ↦ Subtype.ext (eV.symm_apply_apply φ.1)
      right_inv := fun ψ ↦ Subtype.ext (eV.apply_symm_apply ψ.1)
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext (eV.map_add φ₁.1 φ₂.1)
      map_smul' := fun r φ ↦ Subtype.ext (eV.map_smul r φ.1) }
  rw [equivKer.finrank_eq]
  exact finrank_ker_toLin'_laplacian_eq_one (ofSimpleGraph G) (by rwa [ofSimpleGraph_graph])

/-- For a finite connected graph $G$, the discrete cut (gradient) space has dimension
$N_v - 1$. -/
theorem finrank_graphCutSpace_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) :
    Module.finrank ℝ (graphCutSpace G) = Fintype.card V - 1 := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hrk := LinearMap.finrank_range_add_finrank_ker (graphIncidenceOp G).adjoint
  rw [finrank_ker_adjoint_graphIncidenceOp_eq_one G hG, finrank_euclideanSpace,
    ← graphCutSpace_eq_range_adjoint G] at hrk
  omega

/-- The dimensions of the discrete cycle space and cut space sum to the number of edges
$|E(G)|$. -/
theorem finrank_graphCycleSpace_add_finrank_graphCutSpace {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Module.finrank ℝ (graphCycleSpace G) + Module.finrank ℝ (graphCutSpace G) =
      G.edgeFinset.card := by
  have : Fintype V := Fintype.ofFinite V
  have hrk := LinearMap.finrank_range_add_finrank_ker (graphIncidenceOp G)
  rw [← LinearMap.finrank_range_adjoint, ← graphCutSpace_eq_range_adjoint G,
    finrank_euclideanSpace] at hrk
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card]
  change Module.finrank ℝ (graphCutSpace G) + Module.finrank ℝ (graphCycleSpace G) =
    Fintype.card G.edgeSet at hrk
  omega

/-- For a finite connected graph $G$, the discrete cycle space $\ker B$ has dimension equal to
the cyclomatic number $\nu(G) = |E(G)| + 1 - |V(G)|$. -/
theorem finrank_graphCycleSpace_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) :
    Module.finrank ℝ (graphCycleSpace G) = G.cyclomaticNumber := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hsum := finrank_graphCycleSpace_add_finrank_graphCutSpace G
  have hcut := finrank_graphCutSpace_eq G hG
  have heul := hG.cyclomaticNumber_add_card_verts
  omega

/-! ### 5. Total Charge Conservation and Unique Reconstruction of Discrete $\nabla \chi$ -/

/-- Total charge conservation across all vertices: for every edge flow $\delta\chi$, the sum of
all vertex divergences $\sum_{v \in V} (B\,\delta\chi)_v$ vanishes identically. -/
theorem sum_graphIncidenceOp_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (δχ : EuclideanSpace ℝ G.edgeSet) :
    ∑ v : V, graphIncidenceOp G δχ v = 0 := by
  have h1 : ∑ v : V, (incidenceMat G *ᵥ δχ.ofLp) v =
      ((1 : V → ℝ) ᵥ* incidenceMat G) ⬝ᵥ δχ.ofLp := by
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_mul]
  simp only [graphIncidenceOp_apply]
  rw [h1, vecMul_one_incidenceMat, zero_dotProduct]

private noncomputable def vertexSumFunctional (V : Type*) [Fintype V] :
    EuclideanSpace ℝ V →ₗ[ℝ] ℝ where
  toFun y := ∑ v : V, y v
  map_add' y₁ y₂ := by simp [Finset.sum_add_distrib]
  map_smul' r y := by simp [Finset.mul_sum]

private lemma finrank_ker_vertexSumFunctional {V : Type*} [Fintype V] [Nonempty V] :
    Module.finrank ℝ (LinearMap.ker (vertexSumFunctional V)) = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsurj : Function.Surjective (vertexSumFunctional V) := by
    intro r
    refine ⟨WithLp.toLp 2 (fun v ↦ if v = v₀ then r else 0), ?_⟩
    simp [vertexSumFunctional]
  have hrange : LinearMap.range (vertexSumFunctional V) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (vertexSumFunctional V)
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace] at hrk
  omega

/-- On a finite connected graph $G$, a vertex source vector $y \in \mathbb{R}^V$ lies in the
image of the incidence operator $B$ if and only if total charge is conserved:
$\sum_{v \in V} y_v = 0$. -/
theorem mem_range_graphIncidenceOp_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected) (y : EuclideanSpace ℝ V) :
    y ∈ LinearMap.range (graphIncidenceOp G) ↔ ∑ v : V, y v = 0 := by
  have : Nonempty V := hG.nonempty
  have hle : LinearMap.range (graphIncidenceOp G) ≤ LinearMap.ker (vertexSumFunctional V) := by
    rintro _ ⟨δχ, rfl⟩
    exact sum_graphIncidenceOp_eq_zero G δχ
  have hfin : Module.finrank ℝ (LinearMap.range (graphIncidenceOp G)) =
      Module.finrank ℝ (LinearMap.ker (vertexSumFunctional V)) := by
    rw [← LinearMap.finrank_range_adjoint, ← graphCutSpace_eq_range_adjoint G,
      finrank_ker_vertexSumFunctional]
    exact finrank_graphCutSpace_eq G hG
  have heq : LinearMap.range (graphIncidenceOp G) = LinearMap.ker (vertexSumFunctional V) :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  rw [heq, LinearMap.mem_ker]
  rfl

/-- **Uniqueness and existence of the discrete phase gradient $\nabla\chi$**:
On any finite connected graph $G$, given any prescribed cycle winding functional
$w : \ker B \to_{\mathbb{R}} \mathbb{R}$ encoding the $N_p$ single-valuedness loop conditions
and any balanced vertex charge source $s : V \to \mathbb{R}$ satisfying total charge conservation
$\sum_{v \in V} s(v) = 0$ (encoding the $N_v - 1$ independent vertex conservation equations),
there exists a **unique** edge phase-difference field $\delta\chi \in \mathbb{R}^{E(G)}$
satisfying both constraints simultaneously. -/
theorem existsUnique_discrete_phase_grad {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hG : G.Connected)
    (w : graphCycleSpace G →ₗ[ℝ] ℝ) (s : V → ℝ) (hs : ∑ v : V, s v = 0) :
    ∃! δχ : EuclideanSpace ℝ G.edgeSet,
      (∀ c : graphCycleSpace G, ⟪c.1, δχ⟫_ℝ = w c) ∧
        (∀ v : V, graphIncidenceOp G δχ v = s v) := by
  let wCont : StrongDual ℝ (graphCycleSpace G) := w.toContinuousLinearMap
  let c₀ : graphCycleSpace G := (InnerProductSpace.toDual ℝ (graphCycleSpace G)).symm wCont
  have hc₀ : ∀ c : graphCycleSpace G, ⟪c.1, c₀.1⟫_ℝ = w c := by
    intro c
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := c) (y := wCont)
    rw [real_inner_comm]
    exact h
  have hsMem : WithLp.toLp 2 s ∈ LinearMap.range (graphIncidenceOp G) :=
    (mem_range_graphIncidenceOp_iff G hG (WithLp.toLp 2 s)).mpr hs
  obtain ⟨δχ_part, hpart⟩ := hsMem
  let pCycle : graphCycleSpace G := (graphCycleSpace G).orthogonalProjectionOnto δχ_part
  let g₀ : EuclideanSpace ℝ G.edgeSet := δχ_part - (pCycle : EuclideanSpace ℝ G.edgeSet)
  have hg₀_orth : g₀ ∈ (graphCycleSpace G)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal δχ_part
  have hg₀_inc : graphIncidenceOp G g₀ = WithLp.toLp 2 s := by
    have hpKer : graphIncidenceOp G (pCycle : EuclideanSpace ℝ G.edgeSet) = 0 :=
      (mem_graphCycleSpace_iff G _).mp pCycle.2
    simp only [g₀, map_sub, hpart, hpKer, sub_zero]
  refine ⟨c₀.1 + g₀, ?_, ?_⟩
  · constructor
    · intro c
      rw [inner_add_right, hc₀ c, (Submodule.mem_orthogonal _ _).mp hg₀_orth c.1 c.2, add_zero]
    · intro v
      have hc₀Ker : graphIncidenceOp G c₀.1 = 0 :=
        (mem_graphCycleSpace_iff G _).mp c₀.2
      simp only [map_add, hc₀Ker, zero_add, hg₀_inc, WithLp.ofLp_toLp]
  · rintro δχ' ⟨hw', hs'⟩
    have hdKer : δχ' - (c₀.1 + g₀) ∈ graphCycleSpace G := by
      rw [mem_graphCycleSpace_iff]
      ext v
      have hc₀Ker : graphIncidenceOp G c₀.1 = 0 :=
        (mem_graphCycleSpace_iff G _).mp c₀.2
      simp only [map_sub, map_add, hc₀Ker, zero_add, hg₀_inc, PiLp.sub_apply, PiLp.zero_apply]
      linarith [hs' v]
    have hdOrth : ∀ c : graphCycleSpace G, ⟪c.1, δχ' - (c₀.1 + g₀)⟫_ℝ = 0 := by
      intro c
      rw [inner_sub_right, hw' c, inner_add_right, hc₀ c,
        (Submodule.mem_orthogonal _ _).mp hg₀_orth c.1 c.2]
      ring
    have hself := hdOrth ⟨δχ' - (c₀.1 + g₀), hdKer⟩
    rw [inner_self_eq_zero] at hself
    exact sub_eq_zero.mp hself

/-- Sourceless special case of `existsUnique_discrete_phase_grad`: for any prescribed cycle
winding functional $w : \ker B \to_{\mathbb{R}} \mathbb{R}$, there exists a unique circulation
$\delta\chi \in \ker B$ realizing $w$. -/
theorem existsUnique_discrete_phase_grad_sourceless {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : graphCycleSpace G →ₗ[ℝ] ℝ) :
    ∃! δχ : EuclideanSpace ℝ G.edgeSet,
      (∀ c : graphCycleSpace G, ⟪c.1, δχ⟫_ℝ = w c) ∧ δχ ∈ graphCycleSpace G := by
  let wCont : StrongDual ℝ (graphCycleSpace G) := w.toContinuousLinearMap
  let c₀ : graphCycleSpace G := (InnerProductSpace.toDual ℝ (graphCycleSpace G)).symm wCont
  have hc₀ : ∀ c : graphCycleSpace G, ⟪c.1, c₀.1⟫_ℝ = w c := by
    intro c
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := c) (y := wCont)
    rw [real_inner_comm]
    exact h
  refine ⟨c₀.1, ⟨hc₀, c₀.2⟩, ?_⟩
  rintro δχ' ⟨hw', hmem'⟩
  have hdKer : δχ' - c₀.1 ∈ graphCycleSpace G :=
    Submodule.sub_mem _ hmem' c₀.2
  have hdOrth : ∀ c : graphCycleSpace G, ⟪c.1, δχ' - c₀.1⟫_ℝ = 0 := by
    intro c
    rw [inner_sub_right, hw' c, hc₀ c, sub_self]
  have hself := hdOrth ⟨δχ' - c₀.1, hdKer⟩
  rw [inner_self_eq_zero] at hself
  exact sub_eq_zero.mp hself

end DiscreteHodge

end Papers.arxiv_2404_18019.LatticeHodge
