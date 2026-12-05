module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Wu, "Simulating Irregular Symmetry
   Breaking in Gut Cross Sections Using a Novel Energy-Optimization Approach in
   Growth-Elasticity", arXiv:2402.10923, https://arxiv.org/abs/2402.10923. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10923.ElementForce
public import Papers.arxiv_2402_10923.ElementHessian

/-!
# Planar Triangulation and Global Discretized Energy Definitions

This module defines planar finite-element triangulations with clamped Dirichlet boundary nodes and
free bulk/free-boundary nodes, the global free-node Euclidean vector $\boldsymbol{\varphi}$, and
the global uniform-strain discretized morphoelastic energy
$E(\boldsymbol{\varphi}) = \sum_\alpha E^\alpha$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_10923.PlanarTriangulation`: planar triangle mesh over vertex type `V` and
  element type `T` with vertex incidence `triVertices : T → Fin 3 → V`, Lagrangian reference
  positions `refCoord : V → EuclideanSpace ℝ (Fin 2)`, and free-node indicator
  `isFreeNode : V → Bool`.
- `Papers.arxiv_2402_10923.PlanarTriangulation.FreeNode`,
  `Papers.arxiv_2402_10923.PlanarTriangulation.fullNodalMap`,
  `Papers.arxiv_2402_10923.PlanarTriangulation.initialFreeVec`:
  type of free nodes, clamped-boundary nodal reconstruction map, and undeformed free-node vector.
- `Papers.arxiv_2402_10923.PlanarTriangulation.AllCounterclockwise`,
  `Papers.arxiv_2402_10923.PlanarTriangulation.IsNonsingularDeformation`:
  elementwise counterclockwise reference orientation and nonsingular deformed element orientation.
- `Papers.arxiv_2402_10923.globalEnergy`, `Papers.arxiv_2402_10923.globalNeoHookeanEnergy`:
  global discretized morphoelastic energy $E(\boldsymbol{\varphi}) = \sum_\alpha E^\alpha$ for
  general elementwise strain-energy densities and elementwise neo-Hookean moduli
  $(\mu^\alpha, K^\alpha)$.

## Source correspondence

Section 3.1 (`\label{Energy_d}`, lines 327–338) and Section 4 (line 426) of
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10923

open scoped InnerProductSpace Matrix

/-- A planar finite-element triangulation on node set `V` and triangle index set `T`, carrying
counterclockwise element vertex incidences `triVertices`, initial Lagrangian nodal coordinates
`refCoord`, and a Boolean indicator `isFreeNode` distinguishing free nodes (bulk and free boundary)
from clamped Dirichlet boundary nodes where $\varphi^k = \mathbf{X}^k$. -/
@[ext]
structure PlanarTriangulation (V T : Type*) where
  /-- Counterclockwise vertex incidence map `(0, 1, 2) ↦ (k, k^-, k^+)` of each triangle `α : T`. -/
  triVertices : T → Fin 3 → V
  /-- Initial Lagrangian nodal positions $\mathbf{X}^k = \varphi^k(t_0) \in \mathbb{R}^2$. -/
  refCoord : V → EuclideanSpace ℝ (Fin 2)
  /-- Indicator equal to `true` on free nodes and `false` on clamped Dirichlet boundary nodes. -/
  isFreeNode : V → Bool

namespace PlanarTriangulation

variable {V T : Type*}

/-- Subtype `{k : V // M.isFreeNode k = true}` of free bulk and free-boundary nodes in `M`. -/
abbrev FreeNode (M : PlanarTriangulation V T) : Type _ :=
  {k : V // M.isFreeNode k = true}

/-- Reference vertex triple `j ↦ M.refCoord (M.triVertices α j)` of triangle `α`. -/
def elemRefCoord (M : PlanarTriangulation V T) (α : T) (j : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  M.refCoord (M.triVertices α j)

@[simp, grind =]
lemma elemRefCoord_apply (M : PlanarTriangulation V T) (α : T) (j : Fin 3) :
    M.elemRefCoord α j = M.refCoord (M.triVertices α j) := by rfl

/-- Predicate asserting that every triangle `α : T` of `M` is strictly counterclockwise in the
Lagrangian reference configuration ($\det \mathbf{M}^\alpha > 0$). -/
def AllCounterclockwise (M : PlanarTriangulation V T) : Prop :=
  ∀ α : T, IsCounterclockwiseTri (M.elemRefCoord α)

@[simp, grind =]
lemma allCounterclockwise_iff {M : PlanarTriangulation V T} :
    M.AllCounterclockwise ↔ ∀ α : T, IsCounterclockwiseTri (M.elemRefCoord α) := by rfl

/-- On any mesh satisfying `AllCounterclockwise`, the three vertices of every triangle `α` are
pairwise distinct in `V`. -/
theorem AllCounterclockwise.injective_triVertices {M : PlanarTriangulation V T}
    (hM : M.AllCounterclockwise) (α : T) : Function.Injective (M.triVertices α) := by
  intro j₁ j₂ heq
  exact injective_of_det_triEdgeMat_ne_zero (isCounterclockwiseTri_iff.mp (hM α)).ne'
    (congrArg M.refCoord heq)

/-- Reconstructs the full nodal position map `V → EuclideanSpace ℝ (Fin 2)` from the concatenated
free-node Euclidean vector `u : EuclideanSpace ℝ (M.FreeNode × Fin 2)`, clamping fixed boundary
nodes (`M.isFreeNode k = false`) to their initial positions `M.refCoord k`. -/
def fullNodalMap (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) (k : V) : EuclideanSpace ℝ (Fin 2) :=
  if hk : M.isFreeNode k = true then
    WithLp.toLp 2 fun i ↦ u (⟨k, hk⟩, i)
  else
    M.refCoord k

/-- Definitional formula for `fullNodalMap`. -/
lemma fullNodalMap_def (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) (k : V) :
    M.fullNodalMap u k =
      if hk : M.isFreeNode k = true then
        WithLp.toLp 2 fun i ↦ u (⟨k, hk⟩, i)
      else
        M.refCoord k := by rfl

@[simp, grind =]
lemma fullNodalMap_free (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) (k : M.FreeNode) (i : Fin 2) :
    M.fullNodalMap u k.1 i = u (k, i) := by
  simp [fullNodalMap_def, k.2]

@[simp, grind =]
lemma fullNodalMap_clamped (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) {k : V} (hk : M.isFreeNode k = false) :
    M.fullNodalMap u k = M.refCoord k := by
  simp [fullNodalMap_def, hk]

/-- Undeformed initial free-node vector $\boldsymbol{\varphi}(t_0)$ extracted from `M.refCoord`. -/
def initialFreeVec (M : PlanarTriangulation V T) : EuclideanSpace ℝ (M.FreeNode × Fin 2) :=
  WithLp.toLp 2 fun p ↦ M.refCoord p.1.1 p.2

@[simp, grind =]
lemma initialFreeVec_apply (M : PlanarTriangulation V T) (k : M.FreeNode) (i : Fin 2) :
    M.initialFreeVec (k, i) = M.refCoord k.1 i := by rfl

/-- At `M.initialFreeVec`, `fullNodalMap` recovers `M.refCoord` at every node `k : V`. -/
@[simp, grind =]
theorem fullNodalMap_initialFreeVec (M : PlanarTriangulation V T) (k : V) :
    M.fullNodalMap M.initialFreeVec k = M.refCoord k := by
  rw [fullNodalMap_def]
  split_ifs with hk
  · ext i; rfl
  · rfl

/-- Deformed vertex triple `j ↦ M.fullNodalMap u (M.triVertices α j)` of triangle `α`. -/
def elemDeformedCoord (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) (α : T) (j : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  M.fullNodalMap u (M.triVertices α j)

@[simp, grind =]
lemma elemDeformedCoord_apply (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) (α : T) (j : Fin 3) :
    M.elemDeformedCoord u α j = M.fullNodalMap u (M.triVertices α j) := by rfl

@[simp]
lemma elemDeformedCoord_initialFreeVec (M : PlanarTriangulation V T) (α : T) :
    M.elemDeformedCoord M.initialFreeVec α = M.elemRefCoord α := by
  ext j i; simp

/-- Predicate asserting that every deformed element `α : T` is nonsingular
($\det \mathbf{m}^\alpha \neq 0$) at the free-node state `u`. -/
def IsNonsingularDeformation (M : PlanarTriangulation V T)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) : Prop :=
  ∀ α : T, (triEdgeMat (M.elemDeformedCoord u α) 0).det ≠ 0

@[simp, grind =]
lemma isNonsingularDeformation_iff {M : PlanarTriangulation V T}
    {u : EuclideanSpace ℝ (M.FreeNode × Fin 2)} :
    M.IsNonsingularDeformation u ↔
      ∀ α : T, (triEdgeMat (M.elemDeformedCoord u α) 0).det ≠ 0 := by rfl

/-- On any counterclockwise mesh `M`, `M.initialFreeVec` satisfies `IsNonsingularDeformation`. -/
theorem AllCounterclockwise.isNonsingularDeformation_initialFreeVec
    {M : PlanarTriangulation V T} (hM : M.AllCounterclockwise) :
    M.IsNonsingularDeformation M.initialFreeVec := fun α ↦ by
  rw [elemDeformedCoord_initialFreeVec]
  exact (isCounterclockwiseTri_iff.mp (hM α)).ne'

end PlanarTriangulation

/-- Global discretized morphoelastic energy $E(\boldsymbol{\varphi}) = \sum_\alpha E^\alpha$ over
all triangles `α : T` as a function of the concatenated free-node Euclidean vector `u`. -/
def globalEnergy {V T : Type*} [Fintype T]
    (M : PlanarTriangulation V T) (W : T → Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (G : T → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) : ℝ :=
  ∑ α : T, elemEnergy (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α)

/-- Definitional formula for `globalEnergy`. -/
lemma globalEnergy_def {V T : Type*} [Fintype T]
    (M : PlanarTriangulation V T) (W : T → Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (G : T → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) :
    globalEnergy M W G u =
      ∑ α : T, elemEnergy (W α) (M.elemRefCoord α) (G α) (M.elemDeformedCoord u α) := by rfl

/-- Global discretized compressible neo-Hookean morphoelastic energy with elementwise shear and bulk
moduli `μ K : T → ℝ` and elementwise growth tensors `G : T → Matrix (Fin 2) (Fin 2) ℝ`. -/
def globalNeoHookeanEnergy {V T : Type*} [Fintype T]
    (M : PlanarTriangulation V T) (μ K : T → ℝ) (G : T → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) : ℝ :=
  globalEnergy M (fun α ↦ neoHookeanEnergy (μ α) (K α)) G u

/-- Definitional formula for `globalNeoHookeanEnergy`. -/
lemma globalNeoHookeanEnergy_def {V T : Type*} [Fintype T]
    (M : PlanarTriangulation V T) (μ K : T → ℝ) (G : T → Matrix (Fin 2) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (M.FreeNode × Fin 2)) :
    globalNeoHookeanEnergy M μ K G u =
      globalEnergy M (fun α ↦ neoHookeanEnergy (μ α) (K α)) G u := by rfl

end Papers.arxiv_2402_10923
