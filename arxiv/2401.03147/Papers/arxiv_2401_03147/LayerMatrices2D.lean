module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2401_03147.DomainDecomp2D

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# 2D Assembled Layer Matrices, Directional Splitting, and Layer-System Equivalence

Formalizes 2D layer unknown vectors `β_s`, sparse layer matrices `B_s`, `D_s`, `A_s^+`, `A_s^-`,
half-range directional blocks `A_{s,out}^+`, `A_{s,in}^-`, `A_{s,in}^+`, `A_{s,out}^-`, Case II
invariance under `Ω_1` variations, exact equivalence between `Mesh2D.IsGlobalSolution` and the
assembled layer equations, and finite-dimensional dimension bijections implying unique solvability
from trivial homogeneous kernel for the global 2D system and Case II exterior subsystem of
`arXiv:2401.03147v1` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2401_03147.dirOutMatrix`, `dirInMatrix`,
  `matrixAt_mulVec_eq_iff_dirOut_and_dirIn`, `Mesh2D.sideMidX`, `Mesh2D.sideMidY`,
  `BoundaryInflow2D.sideValue`, `Mesh2D.existsUnique_isGlobalSolution_of_trivial_kernel`.
- `Papers.arxiv_2401_03147.LayerDecomp2D.packLayer`, `LayerDecomp2D.unpackLayers`,
  `LayerDecomp2D.matB`, `LayerDecomp2D.rhsB`, `LayerDecomp2D.matD`, `LayerDecomp2D.matAPlus`,
  `LayerDecomp2D.matAMinus`, `LayerDecomp2D.matAOutPlus`, `LayerDecomp2D.matAInMinus`,
  `LayerDecomp2D.inter_mulVec_eq_iff_out_and_in`, `LayerDecomp2D.caseII_layerMatrices_invariant`,
  `LayerDecomp2D.isGlobalSolution_iff_layerEquations`, `LayerDecomp2D.IsExteriorSolution`,
  `LayerDecomp2D.existsUnique_exteriorSolution_of_trivial_kernel`.

## Source correspondence
- Section 2.3 & Section 4.1 (`\label{bc2d}`, `main.tex:1136–1255`):
  `dirOutMatrix`, `dirInMatrix`, `LayerDecomp2D.packLayer`, `LayerDecomp2D.matB`,
  `LayerDecomp2D.matD`, `LayerDecomp2D.matAPlus`, `LayerDecomp2D.matAMinus`,
  `LayerDecomp2D.isGlobalSolution_iff_layerEquations`,
  `Mesh2D.existsUnique_isGlobalSolution_of_trivial_kernel`.
- Section 4.2 Case II (`\label{psicout}`, `main.tex:1329, 1352–1355`):
  `LayerDecomp2D.matAOutPlus`, `LayerDecomp2D.matAInMinus`,
  `LayerDecomp2D.inter_mulVec_eq_iff_out_and_in`, `LayerDecomp2D.caseII_layerMatrices_invariant`,
  `LayerDecomp2D.IsExteriorSolution`,
  `LayerDecomp2D.existsUnique_exteriorSolution_of_trivial_kernel`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open Finset

/-! ### 1. Directional Midpoint Evaluation Matrices, Side Midpoints, and Boundary Inflow -/
section DirectionalSubblocks
variable {q : ℕ} {C : Cell2D} (Q : BalancedQuad2D q) (B : CellBasis2D (2 * q) C Q.toQuad2D)
  (x y : ℝ)
/-- Outgoing `q × 4q` half-range directional evaluation submatrix of `B.matrixAt x y` at `sd`. -/
noncomputable def dirOutMatrix : Side2D → Matrix (Fin q) (Fin (2 * (2 * q))) ℝ
  | .right => posCMatrixAt Q B x y | .left => negCMatrixAt Q B x y
  | .top => posSMatrixAt Q B x y | .bottom => negSMatrixAt Q B x y
@[simp] theorem dirOutMatrix_right : dirOutMatrix Q B x y .right = posCMatrixAt Q B x y := rfl
@[simp] theorem dirOutMatrix_left : dirOutMatrix Q B x y .left = negCMatrixAt Q B x y := rfl
@[simp] theorem dirOutMatrix_top : dirOutMatrix Q B x y .top = posSMatrixAt Q B x y := rfl
@[simp] theorem dirOutMatrix_bottom : dirOutMatrix Q B x y .bottom = negSMatrixAt Q B x y := rfl
/-- Incoming `q × 4q` half-range directional evaluation submatrix `dirOutMatrix Q B x y sd.opp`. -/
noncomputable def dirInMatrix (sd : Side2D) : Matrix (Fin q) (Fin (2 * (2 * q))) ℝ :=
  dirOutMatrix Q B x y sd.opp
theorem dirInMatrix_def (sd : Side2D) : dirInMatrix Q B x y sd = dirOutMatrix Q B x y sd.opp := rfl
@[simp] theorem dirInMatrix_left : dirInMatrix Q B x y .left = posCMatrixAt Q B x y := rfl
@[simp] theorem dirInMatrix_right : dirInMatrix Q B x y .right = negCMatrixAt Q B x y := rfl
@[simp] theorem dirInMatrix_bottom : dirInMatrix Q B x y .bottom = posSMatrixAt Q B x y := rfl
@[simp] theorem dirInMatrix_top : dirInMatrix Q B x y .top = negSMatrixAt Q B x y := rfl
end DirectionalSubblocks

/-- Full interface matching `B₁.matrixAt x₁ y₁ *ᵥ α₁ = B₂.matrixAt x₂ y₂ *ᵥ α₂` is equivalent to
simultaneous matching of the outgoing (`dirOutMatrix`) and incoming (`dirInMatrix`) subblocks. -/
theorem matrixAt_mulVec_eq_iff_dirOut_and_dirIn {q : ℕ} {C₁ C₂ : Cell2D} (Q : BalancedQuad2D q)
    {B₁ : CellBasis2D (2 * q) C₁ Q.toQuad2D} {B₂ : CellBasis2D (2 * q) C₂ Q.toQuad2D}
    {x₁ y₁ x₂ y₂ : ℝ} {α₁ α₂ : Fin (2 * (2 * q)) → ℝ} (sd : Side2D) :
    B₁.matrixAt x₁ y₁ *ᵥ α₁ = B₂.matrixAt x₂ y₂ *ᵥ α₂ ↔
      dirOutMatrix Q B₁ x₁ y₁ sd *ᵥ α₁ = dirOutMatrix Q B₂ x₂ y₂ sd *ᵥ α₂ ∧
        dirInMatrix Q B₁ x₁ y₁ sd *ᵥ α₁ = dirInMatrix Q B₂ x₂ y₂ sd *ᵥ α₂ := by
  cases sd <;> simp only [dirOutMatrix_left, dirOutMatrix_right, dirOutMatrix_bottom,
    dirOutMatrix_top, dirInMatrix_left, dirInMatrix_right, dirInMatrix_bottom, dirInMatrix_top]
  · rw [matrixAt_mulVec_eq_iff_c Q, and_comm]
  · exact matrixAt_mulVec_eq_iff_c Q
  · rw [matrixAt_mulVec_eq_iff_s Q, and_comm]
  · exact matrixAt_mulVec_eq_iff_s Q

/-- Homogeneous zero exterior boundary inflow data on `(nx + 1) × (ny + 1)` cells. -/
instance instZeroBoundaryInflow2D {q nx ny : ℕ} : Zero (BoundaryInflow2D q nx ny) where
  zero := { psiL := 0, psiR := 0, psiB := 0, psiT := 0 }

namespace BoundaryInflow2D
section
variable {q nx ny : ℕ} (bdy : BoundaryInflow2D q nx ny) (p : Fin (nx + 1) × Fin (ny + 1))
/-- Boundary inflow vector evaluated at side `sd` of boundary cell `p`. -/
def sideValue : Side2D → Fin q → ℝ
  | .left => bdy.psiL p.2 | .right => bdy.psiR p.2
  | .bottom => bdy.psiB p.1 | .top => bdy.psiT p.1
@[simp] theorem sideValue_left : bdy.sideValue p .left = bdy.psiL p.2 := rfl
@[simp] theorem sideValue_right : bdy.sideValue p .right = bdy.psiR p.2 := rfl
@[simp] theorem sideValue_bottom : bdy.sideValue p .bottom = bdy.psiB p.1 := rfl
@[simp] theorem sideValue_top : bdy.sideValue p .top = bdy.psiT p.1 := rfl
@[simp] theorem zero_sideValue (sd : Side2D) :
    (0 : BoundaryInflow2D q nx ny).sideValue p sd = 0 := by cases sd <;> rfl
end
end BoundaryInflow2D

private lemma opp_right : Side2D.opp .right = .left := rfl
private lemma opp_top : Side2D.opp .top = .bottom := rfl
private lemma cellNeighbor?_left {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .left =
      if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none := rfl
private lemma cellNeighbor?_right {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .right =
      if h : p.1.val < nx then some (⟨p.1.val + 1, by omega⟩, p.2) else none := rfl
private lemma cellNeighbor?_bottom {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .bottom =
      if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none := rfl
private lemma cellNeighbor?_top {nx ny : ℕ} (p : Fin (nx + 1) × Fin (ny + 1)) :
    cellNeighbor? p .top =
      if h : p.2.val < ny then some (p.1, ⟨p.2.val + 1, by omega⟩) else none := rfl

private lemma existsUnique_of_linear_iff {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [Module.Finite ℝ U] [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {P : U → Prop}
    {P₀ : U → Prop} (T : U →ₗ[ℝ] V) (rhs : V) (hdim : Module.finrank ℝ U = Module.finrank ℝ V)
    (h0 : ∀ u, T u = 0 ↔ P₀ u) (hrhs : ∀ u, T u = rhs ↔ P u) (hker : ∀ u, P₀ u → u = 0) :
    ∃! u, P u := by
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; exact fun u hu ↦ hker u ((h0 u).mp hu)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj rhs
  exact ⟨u, (hrhs u).mp hu, fun u' hu' ↦ hinj (((hrhs u').mpr hu').trans hu.symm)⟩

namespace Mesh2D
section SideMidpoints
variable {q nx ny : ℕ} {Q : BalancedQuad2D q} (G : Mesh2D q nx ny Q)
/-- Horizontal coordinate of the midpoint of side `sd` of cell `p` via `G.xNodes`. -/
noncomputable def sideMidX (p : Fin (nx + 1) × Fin (ny + 1)) : Side2D → ℝ
  | .left => G.xNodes p.1.castSucc | .right => G.xNodes p.1.succ
  | .bottom | .top => (G.xNodes p.1.castSucc + G.xNodes p.1.succ) / 2
/-- Vertical coordinate of the midpoint of side `sd` of cell `p` via `G.yNodes`. -/
noncomputable def sideMidY (p : Fin (nx + 1) × Fin (ny + 1)) : Side2D → ℝ
  | .bottom => G.yNodes p.2.castSucc | .top => G.yNodes p.2.succ
  | .left | .right => (G.yNodes p.2.castSucc + G.yNodes p.2.succ) / 2
@[simp] theorem sideMidX_left (p) : G.sideMidX p .left = G.xNodes p.1.castSucc := rfl
@[simp] theorem sideMidX_right (p) : G.sideMidX p .right = G.xNodes p.1.succ := rfl
@[simp] theorem sideMidX_bottom (p) :
    G.sideMidX p .bottom = (G.xNodes p.1.castSucc + G.xNodes p.1.succ) / 2 := rfl
@[simp] theorem sideMidX_top (p) :
    G.sideMidX p .top = (G.xNodes p.1.castSucc + G.xNodes p.1.succ) / 2 := rfl
@[simp] theorem sideMidY_bottom (p) : G.sideMidY p .bottom = G.yNodes p.2.castSucc := rfl
@[simp] theorem sideMidY_top (p) : G.sideMidY p .top = G.yNodes p.2.succ := rfl
@[simp] theorem sideMidY_left (p) :
    G.sideMidY p .left = (G.yNodes p.2.castSucc + G.yNodes p.2.succ) / 2 := rfl
@[simp] theorem sideMidY_right (p) :
    G.sideMidY p .right = (G.yNodes p.2.castSucc + G.yNodes p.2.succ) / 2 := rfl
/-- Opposite sides of neighboring cells share the exact same midpoint coordinates. -/
theorem sideMid_eq_of_cellNeighbor? {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D}
    (h : cellNeighbor? p sd = some p') :
    G.sideMidX p' sd.opp = G.sideMidX p sd ∧ G.sideMidY p' sd.opp = G.sideMidY p sd := by
  cases sd <;> simp only [cellNeighbor?_left, cellNeighbor?_right, cellNeighbor?_bottom,
    cellNeighbor?_top] at h <;> split_ifs at h with hlt <;> injection h with hp' <;> subst hp'
  · exact ⟨congrArg G.xNodes (Fin.ext (by dsimp only [Fin.val_succ, Fin.val_castSucc]; omega)), rfl⟩
  · exact ⟨congrArg G.xNodes (Fin.ext rfl), rfl⟩
  · exact ⟨rfl, congrArg G.yNodes (Fin.ext (by dsimp only [Fin.val_succ, Fin.val_castSucc]; omega))⟩
  · exact ⟨rfl, congrArg G.yNodes (Fin.ext rfl)⟩
end SideMidpoints

/-! ### 2. Global 2D Linear System Bijection from Trivial Homogeneous Kernel -/
/-- Product codomain of boundary inflow and interior jump equations on the 2D Cartesian mesh. -/
abbrev GlobalEqSpace (q nx ny : ℕ) : Type :=
  (Fin (ny + 1) → Fin q → ℝ) × (Fin (ny + 1) → Fin q → ℝ) × (Fin (nx + 1) → Fin q → ℝ) ×
    (Fin (nx + 1) → Fin q → ℝ) × (Fin nx → Fin (ny + 1) → Fin (2 * q) → ℝ) ×
    (Fin (nx + 1) → Fin ny → Fin (2 * q) → ℝ)

section GlobalBijection
variable {q nx ny : ℕ} {Q : BalancedQuad2D q} (G : Mesh2D q nx ny Q)
/-- Global `ℝ`-linear operator mapping cellwise TFPM coefficients `α` to boundary evaluations and
interior vertical and horizontal interface jumps. -/
noncomputable def globalLinearMap :
    ((Fin (nx + 1) × Fin (ny + 1)) → Fin (2 * (2 * q)) → ℝ) →ₗ[ℝ] GlobalEqSpace q nx ny where
  toFun α :=
    let iN := Fin.last nx; let jN := Fin.last ny; let c := G.cells; let b := G.basis
    let xN := G.xNodes (Fin.last (nx + 1)); let yN := G.yNodes (Fin.last (ny + 1))
    (fun j ↦ posCMatrixAt Q (b (0, j)) (G.xNodes 0) (c (0, j)).midY *ᵥ α (0, j),
     fun j ↦ negCMatrixAt Q (b (iN, j)) xN (c (iN, j)).midY *ᵥ α (iN, j),
     fun i ↦ posSMatrixAt Q (b (i, 0)) (c (i, 0)).midX (G.yNodes 0) *ᵥ α (i, 0),
     fun i ↦ negSMatrixAt Q (b (i, jN)) (c (i, jN)).midX yN *ᵥ α (i, jN),
     fun i j ↦ (b (i.castSucc, j)).matrixAt (G.xNodes i.castSucc.succ) (c (i.castSucc, j)).midY *ᵥ
       α (i.castSucc, j) - (b (i.succ, j)).matrixAt (G.xNodes i.succ.castSucc)
         (c (i.succ, j)).midY *ᵥ α (i.succ, j),
     fun i j ↦ (b (i, j.castSucc)).matrixAt (c (i, j.castSucc)).midX (G.yNodes j.castSucc.succ) *ᵥ
       α (i, j.castSucc) - (b (i, j.succ)).matrixAt (c (i, j.succ)).midX
         (G.yNodes j.succ.castSucc) *ᵥ α (i, j.succ))
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_add] <;> ring
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_smul,
        RingHom.id_apply, smul_eq_mul] <;> ring
/-- Embed exterior inflow data `bdy : BoundaryInflow2D q nx ny` into `GlobalEqSpace q nx ny`. -/
def globalRhsLinear (_ : Mesh2D q nx ny Q) (bdy : BoundaryInflow2D q nx ny) :
    GlobalEqSpace q nx ny := (bdy.psiL, bdy.psiR, bdy.psiB, bdy.psiT, 0, 0)
/-- Equivalence between `G.globalLinearMap α = G.globalRhsLinear bdy` and `G.IsGlobalSolution`. -/
theorem globalLinearMap_eq_iff (bdy : BoundaryInflow2D q nx ny)
    (α : (Fin (nx + 1) × Fin (ny + 1)) → Fin (2 * (2 * q)) → ℝ) :
    G.globalLinearMap α = G.globalRhsLinear bdy ↔ G.IsGlobalSolution bdy α := by
  change _ = (bdy.psiL, bdy.psiR, bdy.psiB, bdy.psiT, 0, 0) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  simp only [globalLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, funext_iff,
    Pi.zero_apply, sub_eq_zero]
/-- Exact equality of finite dimensions between the global cellwise TFPM coefficient space and
`GlobalEqSpace q nx ny`, both equal to `(nx + 1) * (ny + 1) * (2 * (2 * q))`. -/
theorem finrank_globalDom_eq_globalEqSpace :
    Module.finrank ℝ ((Fin (nx + 1) × Fin (ny + 1)) → Fin (2 * (2 * q)) → ℝ) =
      Module.finrank ℝ (GlobalEqSpace q nx ny) := by
  simp only [GlobalEqSpace, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype,
    Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
/-- If the homogeneous 2D global TFPM problem `G.IsGlobalSolution 0 α` has only the trivial
solution `α = 0`, then every exterior inflow `bdy` admits a unique global TFPM solution `α`. -/
theorem existsUnique_isGlobalSolution_of_trivial_kernel
    (hker : ∀ α, G.IsGlobalSolution 0 α → α = 0) (bdy : BoundaryInflow2D q nx ny) :
    ∃! α, G.IsGlobalSolution bdy α :=
  existsUnique_of_linear_iff G.globalLinearMap (G.globalRhsLinear bdy)
    finrank_globalDom_eq_globalEqSpace (G.globalLinearMap_eq_iff 0)
    (G.globalLinearMap_eq_iff bdy) hker
end GlobalBijection
end Mesh2D

/-! ### 3. Concrete Layer Vectors, Assembled Layer Matrices, and Directional Splitting -/
namespace LayerDecomp2D
section Packing
variable {nx ny L : ℕ} (D : LayerDecomp2D nx ny L)
@[simp] theorem mem_bdySides_iff {s : Fin (L + 1)} {e : (Fin (nx + 1) × Fin (ny + 1)) × Side2D} :
    e ∈ D.bdySides s ↔ D.layerOf e.1 = s ∧ cellNeighbor? e.1 e.2 = none := by
  change e ∈ (D.cellsInLayer s ×ˢ Finset.univ).filter _ ↔ _; simp [D.mem_cellsInLayer]
@[simp] theorem mem_intraEdges_iff {s : Fin (L + 1)} {e : (Fin (nx + 1) × Fin (ny + 1)) × Side2D} :
    e ∈ D.intraEdges s ↔ (D.layerOf e.1 = s ∧ ∃ p', cellNeighbor? e.1 e.2 = some p' ∧
      D.layerOf p' = s) ∧ e.2.isPosDir = true := by
  change e ∈ ((D.cellsInLayer s ×ˢ Finset.univ).filter _).filter _ ↔ _; simp [D.mem_cellsInLayer]
@[simp] theorem mem_interEdges_iff {j : Fin L} {e : (Fin (nx + 1) × Fin (ny + 1)) × Side2D} :
    e ∈ D.interEdges j ↔ D.layerOf e.1 = j.castSucc ∧
      ∃ p', cellNeighbor? e.1 e.2 = some p' ∧ (D.layerOf p').val = j.val + 1 := by
  change e ∈ (D.cellsInLayer j.castSucc ×ˢ Finset.univ).filter _ ↔ _; simp [D.mem_cellsInLayer]

/-- Index equivalence `(D.cellsInLayer s) × Fin (2 * (2 * q)) ≃ Fin (D.lBeta q s)`. -/
noncomputable def betaEquiv (q : ℕ) (s : Fin (L + 1)) :
    D.cellsInLayer s × Fin (2 * (2 * q)) ≃ Fin (D.lBeta q s) :=
  ((D.cellsInLayer s).equivFin.prodCongr (Equiv.refl _)).trans finProdFinEquiv
/-- Row index equivalence `(D.bdySides s) × Fin q ≃ Fin (D.lB q s)` for `matB` and `rhsB`. -/
noncomputable def bdyRowEquiv (q : ℕ) (s : Fin (L + 1)) : D.bdySides s × Fin q ≃ Fin (D.lB q s) :=
  ((D.bdySides s).equivFin.prodCongr (Equiv.refl _)).trans finProdFinEquiv
/-- Row index equivalence `(D.intraEdges s) × Fin (2 * q) ≃ Fin (D.lD q s)` for `matD`. -/
noncomputable def intraRowEquiv (q : ℕ) (s : Fin (L + 1)) :
    D.intraEdges s × Fin (2 * q) ≃ Fin (D.lD q s) :=
  ((D.intraEdges s).equivFin.prodCongr (Equiv.refl _)).trans finProdFinEquiv
/-- Row index equivalence `(D.interEdges j) × Fin (2 * q) ≃ Fin (D.lInter q j)`. -/
noncomputable def interRowEquiv (q : ℕ) (j : Fin L) :
    D.interEdges j × Fin (2 * q) ≃ Fin (D.lInter q j) :=
  ((D.interEdges j).equivFin.prodCongr (Equiv.refl _)).trans finProdFinEquiv
/-- Row index equivalence `(D.interEdges j) × Fin q ≃ Fin (D.lHalfInter q j)`. -/
noncomputable def halfInterRowEquiv (q : ℕ) (j : Fin L) :
    D.interEdges j × Fin q ≃ Fin (D.lHalfInter q j) :=
  ((D.interEdges j).equivFin.prodCongr (Equiv.refl _)).trans finProdFinEquiv

variable {q : ℕ}
/-- Pack cellwise TFPM coefficients `α` on layer `s` into the layer unknown vector `β_s`. -/
noncomputable def packLayer (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (s : Fin (L + 1)) : Fin (D.lBeta q s) → ℝ :=
  fun col ↦ let pk := (D.betaEquiv q s).symm col; α pk.1.1 pk.2
theorem packLayer_def (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) (s : Fin (L + 1)) :
    D.packLayer α s = fun col ↦ let pk := (D.betaEquiv q s).symm col; α pk.1.1 pk.2 := rfl
@[simp] theorem packLayer_zero (s : Fin (L + 1)) :
    D.packLayer (0 : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) s = 0 := rfl
@[simp] theorem packLayer_add (α₁ α₂ : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (s : Fin (L + 1)) : D.packLayer (α₁ + α₂) s = D.packLayer α₁ s + D.packLayer α₂ s := rfl
@[simp] theorem packLayer_smul (c : ℝ) (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (s : Fin (L + 1)) : D.packLayer (c • α) s = c • D.packLayer α s := rfl
/-- Reassemble global cellwise TFPM coefficients `α` from layer vectors `β`. -/
noncomputable def unpackLayers (β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ)
    (p : Fin (nx + 1) × Fin (ny + 1)) (k : Fin (2 * (2 * q))) : ℝ :=
  β (D.layerOf p) (D.betaEquiv q (D.layerOf p) (⟨p, D.mem_cellsInLayer.mpr rfl⟩, k))
theorem unpackLayers_def (β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ) (p) (k) :
    D.unpackLayers β p k =
      β (D.layerOf p) (D.betaEquiv q (D.layerOf p) (⟨p, D.mem_cellsInLayer.mpr rfl⟩, k)) := rfl
@[simp] theorem unpackLayers_zero :
    D.unpackLayers (0 : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ) = 0 := rfl
@[simp] theorem unpackLayers_packLayer (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) :
    D.unpackLayers (D.packLayer α) = α := by ext p k; simp [unpackLayers_def, packLayer_def]
@[simp] theorem packLayer_unpackLayers (β : ∀ s : Fin (L + 1), Fin (D.lBeta q s) → ℝ) :
    D.packLayer (D.unpackLayers β) = β := by
  ext s col; obtain ⟨⟨⟨p, hp⟩, k⟩, rfl⟩ := (D.betaEquiv q s).surjective col
  cases D.mem_cellsInLayer.mp hp
  simp only [packLayer_def, Equiv.symm_apply_apply, unpackLayers_def]
/-- Extract the local `Fin (2 * (2 * q)) → ℝ` coefficient block of cell `p ∈ D.cellsInLayer s`. -/
noncomputable def extractCell {s : Fin (L + 1)} (β : Fin (D.lBeta q s) → ℝ) (p : D.cellsInLayer s)
    (k : Fin (2 * (2 * q))) : ℝ := β (D.betaEquiv q s (p, k))
theorem extractCell_def {s : Fin (L + 1)} (β : Fin (D.lBeta q s) → ℝ) (p : D.cellsInLayer s) (k) :
    D.extractCell β p k = β (D.betaEquiv q s (p, k)) := rfl
@[simp] theorem extractCell_packLayer (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ)
    (s : Fin (L + 1)) (p : D.cellsInLayer s) :
    D.extractCell (D.packLayer α s) p = α p.1 := by ext k; simp [extractCell_def, packLayer_def]

/-- Single-cell sparse row vector supported on `p ∈ D.cellsInLayer s` with local weights `w`. -/
noncomputable def cellBlockRow (s : Fin (L + 1)) (p : D.cellsInLayer s)
    (w : Fin (2 * (2 * q)) → ℝ) : Fin (D.lBeta q s) → ℝ :=
  fun col ↦ let pk := (D.betaEquiv q s).symm col; if pk.1 = p then w pk.2 else 0
private lemma dotProduct_cellBlockRow {s : Fin (L + 1)} (p : D.cellsInLayer s)
    (w : Fin (2 * (2 * q)) → ℝ) (β : Fin (D.lBeta q s) → ℝ) :
    dotProduct (D.cellBlockRow s p w) β = dotProduct w (D.extractCell β p) := by
  simp only [dotProduct]; rw [← (D.betaEquiv q s).sum_comp]
  simp only [cellBlockRow, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hite : ∀ p' : D.cellsInLayer s,
      (∑ k, (if p' = p then w k else 0) * β (D.betaEquiv q s (p', k))) =
        if p' = p then ∑ k, w k * D.extractCell β p k else 0 := fun p' ↦ by
    split_ifs with h; · subst h; rfl
    · simp
  simp_rw [hite]; simp
/-- Sparse layer matrix assembled from edge-indexed single-cell evaluation blocks. -/
noncomputable def cellBlockMat {α : Type*} {m n : ℕ} (s : Fin (L + 1)) (equiv : α × Fin m ≃ Fin n)
    (cell : α → D.cellsInLayer s) (M : α → Matrix (Fin m) (Fin (2 * (2 * q))) ℝ) :
    Matrix (Fin n) (Fin (D.lBeta q s)) ℝ :=
  Matrix.of fun row ↦ let ar := equiv.symm row; D.cellBlockRow s (cell ar.1) (M ar.1 ar.2)
private lemma mulVec_cellBlockMat_apply {α : Type*} {m n : ℕ} {s : Fin (L + 1)}
    (equiv : α × Fin m ≃ Fin n) (cell : α → D.cellsInLayer s)
    (M : α → Matrix (Fin m) (Fin (2 * (2 * q))) ℝ) (β : Fin (D.lBeta q s) → ℝ) (a : α)
    (r : Fin m) :
    (D.cellBlockMat s equiv cell M *ᵥ β) (equiv (a, r)) = (M a *ᵥ D.extractCell β (cell a)) r := by
  have hrow : D.cellBlockMat s equiv cell M (equiv (a, r)) = D.cellBlockRow s (cell a) (M a r) := by
    ext col; dsimp only [cellBlockMat, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
  change D.cellBlockMat s equiv cell M (equiv (a, r)) ⬝ᵥ β = _
  rw [hrow, D.dotProduct_cellBlockRow]; rfl
private lemma cellBlockMat_congr {α : Type*} {m n : ℕ} {s : Fin (L + 1)}
    (equiv : α × Fin m ≃ Fin n) (cell : α → D.cellsInLayer s)
    {M₁ M₂ : α → Matrix (Fin m) (Fin (2 * (2 * q))) ℝ} (hM : ∀ a, M₁ a = M₂ a) :
    D.cellBlockMat s equiv cell M₁ = D.cellBlockMat s equiv cell M₂ := by
  ext row col; simp [cellBlockMat, hM]

/-- Extract the neighboring cell in `D.cellsInLayer s` across `sd` from an existence witness. -/
def neighborInLayer (p : Fin (nx + 1) × Fin (ny + 1)) (sd : Side2D) {s : Fin (L + 1)}
    (h : ∃ p', cellNeighbor? p sd = some p' ∧ D.layerOf p' = s) : D.cellsInLayer s :=
  ⟨(cellNeighbor? p sd).get (by rcases h with ⟨p', hp', _⟩; simp [hp']), by
    rcases h with ⟨p', hp', hs⟩; simpa [hp', D.mem_cellsInLayer] using hs⟩
/-- Source cell `p ∈ D.cellsInLayer s` of a boundary side `e : D.bdySides s`. -/
def bdyCell {s : Fin (L + 1)} (e : D.bdySides s) : D.cellsInLayer s :=
  ⟨e.1.1, D.mem_cellsInLayer.mpr (D.mem_bdySides_iff.mp e.2).1⟩
/-- Primary cell `p ∈ D.cellsInLayer s` of an intra-layer edge `e : D.intraEdges s`. -/
def intraLeftCell {s : Fin (L + 1)} (e : D.intraEdges s) : D.cellsInLayer s :=
  ⟨e.1.1, D.mem_cellsInLayer.mpr (D.mem_intraEdges_iff.mp e.2).1.1⟩
/-- Neighboring cell `p' ∈ D.cellsInLayer s` across `e.1.2` of `e : D.intraEdges s`. -/
def intraRightCell {s : Fin (L + 1)} (e : D.intraEdges s) : D.cellsInLayer s :=
  D.neighborInLayer e.1.1 e.1.2 (D.mem_intraEdges_iff.mp e.2).1.2
/-- Cell `p ∈ D.cellsInLayer j.castSucc` on the `Ω_j` side of `e : D.interEdges j`. -/
def interCurrCell {j : Fin L} (e : D.interEdges j) : D.cellsInLayer j.castSucc :=
  ⟨e.1.1, D.mem_cellsInLayer.mpr (D.mem_interEdges_iff.mp e.2).1⟩
/-- Neighboring cell `p' ∈ D.cellsInLayer j.succ` on the `Ω_{j+1}` side of `e : D.interEdges j`. -/
def interNextCell {j : Fin L} (e : D.interEdges j) : D.cellsInLayer j.succ :=
  D.neighborInLayer e.1.1 e.1.2 (by
    rcases (D.mem_interEdges_iff.mp e.2).2 with ⟨p', hp', hv⟩; exact ⟨p', hp', Fin.ext hv⟩)
private lemma cellNeighbor?_intraLeftCell {s : Fin (L + 1)} (e : D.intraEdges s) :
    cellNeighbor? (D.intraLeftCell e).1 e.1.2 = some (D.intraRightCell e).1 := by
  rcases (D.mem_intraEdges_iff.mp e.2).1.2 with ⟨p', hp', _⟩
  simp [intraLeftCell, intraRightCell, neighborInLayer, hp']
private lemma cellNeighbor?_interCurrCell {j : Fin L} (e : D.interEdges j) :
    cellNeighbor? (D.interCurrCell e).1 e.1.2 = some (D.interNextCell e).1 := by
  rcases (D.mem_interEdges_iff.mp e.2).2 with ⟨p', hp', _⟩
  simp [interCurrCell, interNextCell, neighborInLayer, hp']
/-- Layer exterior inflow right-hand side vector `b_s^B : Fin (lB q s) → ℝ`. -/
noncomputable def rhsB (bdy : BoundaryInflow2D q nx ny) (s : Fin (L + 1)) : Fin (D.lB q s) → ℝ :=
  fun row ↦ let er := (D.bdyRowEquiv q s).symm row; bdy.sideValue er.1.1.1 er.1.1.2 er.2
theorem rhsB_def (bdy : BoundaryInflow2D q nx ny) (s : Fin (L + 1)) :
    D.rhsB bdy s = fun row ↦
      let er := (D.bdyRowEquiv q s).symm row; bdy.sideValue er.1.1.1 er.1.1.2 er.2 := rfl
@[simp] theorem rhsB_zero (s : Fin (L + 1)) :
    D.rhsB (0 : BoundaryInflow2D q nx ny) s = 0 := by ext row; simp [rhsB_def]
end Packing

section AssembledMatrices
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q)
/-- Layer exterior inflow matrix `B_s : Matrix (Fin (lB q s)) (Fin (lBeta q s)) ℝ`. -/
noncomputable def matB (s : Fin (L + 1)) : Matrix (Fin (D.lB q s)) (Fin (D.lBeta q s)) ℝ :=
  D.cellBlockMat s (D.bdyRowEquiv q s) D.bdyCell fun e ↦ let p := (D.bdyCell e).1
    dirInMatrix Q (G.basis p) (G.sideMidX p e.1.2) (G.sideMidY p e.1.2) e.1.2
/-- Layer intra-layer continuity matrix `D_s : Matrix (Fin (lD q s)) (Fin (lBeta q s)) ℝ`. -/
noncomputable def matD (s : Fin (L + 1)) : Matrix (Fin (D.lD q s)) (Fin (D.lBeta q s)) ℝ :=
  D.cellBlockMat s (D.intraRowEquiv q s) D.intraLeftCell (fun e ↦ let p := (D.intraLeftCell e).1
    (G.basis p).matrixAt (G.sideMidX p e.1.2) (G.sideMidY p e.1.2)) -
  D.cellBlockMat s (D.intraRowEquiv q s) D.intraRightCell (fun e ↦ let p := (D.intraLeftCell e).1
    (G.basis (D.intraRightCell e).1).matrixAt (G.sideMidX p e.1.2) (G.sideMidY p e.1.2))
/-- Full inter-layer evaluation matrix `A_j^+` on `Ω_j` at its shared edges with `Ω_{j+1}`. -/
noncomputable def matAPlus (j : Fin L) :
    Matrix (Fin (D.lInter q j)) (Fin (D.lBeta q j.castSucc)) ℝ :=
  D.cellBlockMat j.castSucc (D.interRowEquiv q j) D.interCurrCell fun e ↦
    let p := (D.interCurrCell e).1; (G.basis p).matrixAt (G.sideMidX p e.1.2) (G.sideMidY p e.1.2)
/-- Full inter-layer evaluation matrix `A_{j+1}^-` on `Ω_{j+1}` at its shared edges with `Ω_j`. -/
noncomputable def matAMinus (j : Fin L) :
    Matrix (Fin (D.lInter q j)) (Fin (D.lBeta q j.succ)) ℝ :=
  D.cellBlockMat j.succ (D.interRowEquiv q j) D.interNextCell fun e ↦ let p := (D.interNextCell e).1
    (G.basis p).matrixAt (G.sideMidX p e.1.2.opp) (G.sideMidY p e.1.2.opp)
/-- Outgoing half-range interface matrix `A_{j,out}^+` on `Ω_j`. -/
noncomputable def matAOutPlus (j : Fin L) :
    Matrix (Fin (D.lHalfInter q j)) (Fin (D.lBeta q j.castSucc)) ℝ :=
  D.cellBlockMat j.castSucc (D.halfInterRowEquiv q j) D.interCurrCell fun e ↦
    let p := (D.interCurrCell e).1
    dirOutMatrix Q (G.basis p) (G.sideMidX p e.1.2) (G.sideMidY p e.1.2) e.1.2
/-- Incoming half-range interface matrix `A_{j+1,in}^-` on `Ω_{j+1}`. -/
noncomputable def matAInMinus (j : Fin L) :
    Matrix (Fin (D.lHalfInter q j)) (Fin (D.lBeta q j.succ)) ℝ :=
  D.cellBlockMat j.succ (D.halfInterRowEquiv q j) D.interNextCell fun e ↦
    let p' := (D.interNextCell e).1
    dirOutMatrix Q (G.basis p') (G.sideMidX p' e.1.2.opp) (G.sideMidY p' e.1.2.opp) e.1.2
/-- Complementary incoming half-range interface matrix `A_{j,in}^+` on `Ω_j`. -/
noncomputable def matAInPlus (j : Fin L) :
    Matrix (Fin (D.lHalfInter q j)) (Fin (D.lBeta q j.castSucc)) ℝ :=
  D.cellBlockMat j.castSucc (D.halfInterRowEquiv q j) D.interCurrCell fun e ↦
    let p := (D.interCurrCell e).1
    dirInMatrix Q (G.basis p) (G.sideMidX p e.1.2) (G.sideMidY p e.1.2) e.1.2
/-- Complementary outgoing half-range interface matrix `A_{j+1,out}^-` on `Ω_{j+1}`. -/
noncomputable def matAOutMinus (j : Fin L) :
    Matrix (Fin (D.lHalfInter q j)) (Fin (D.lBeta q j.succ)) ℝ :=
  D.cellBlockMat j.succ (D.halfInterRowEquiv q j) D.interNextCell fun e ↦
    let p' := (D.interNextCell e).1
    dirInMatrix Q (G.basis p') (G.sideMidX p' e.1.2.opp) (G.sideMidY p' e.1.2.opp) e.1.2

private lemma prodEquiv_fun_eq_iff {α γ δ : Type*} (e : α × γ ≃ δ) (u v : δ → ℝ) :
    u = v ↔ ∀ a : α, (fun c ↦ u (e (a, c))) = (fun c ↦ v (e (a, c))) :=
  ⟨fun h a ↦ by simp [h], fun h ↦ by
    ext row; obtain ⟨⟨a, c⟩, rfl⟩ := e.surjective row; exact congrFun (h a) c⟩

/-- Full inter-layer interface continuity `A_j^+ β_j = A_{j+1}^- β_{j+1}` splits equivalently into
`A_{j,out}^+ β_j = A_{j+1,in}^- β_{j+1}` and `A_{j,in}^+ β_j = A_{j+1,out}^- β_{j+1}`. -/
theorem inter_mulVec_eq_iff_out_and_in (j : Fin L) (β₁ : Fin (D.lBeta q j.castSucc) → ℝ)
    (β₂ : Fin (D.lBeta q j.succ) → ℝ) :
    D.matAPlus G j *ᵥ β₁ = D.matAMinus G j *ᵥ β₂ ↔
      D.matAOutPlus G j *ᵥ β₁ = D.matAInMinus G j *ᵥ β₂ ∧
        D.matAInPlus G j *ᵥ β₁ = D.matAOutMinus G j *ᵥ β₂ := by
  rw [prodEquiv_fun_eq_iff (D.interRowEquiv q j), prodEquiv_fun_eq_iff (D.halfInterRowEquiv q j),
    prodEquiv_fun_eq_iff (D.halfInterRowEquiv q j), ← forall_and]
  refine forall_congr' fun e ↦ ?_
  dsimp only [matAPlus, matAMinus, matAOutPlus, matAInMinus, matAInPlus, matAOutMinus]
  simp only [D.mulVec_cellBlockMat_apply]; exact matrixAt_mulVec_eq_iff_dirOut_and_dirIn Q e.1.2
end AssembledMatrices

/-! ### 4. Layer-Locality and Case II `Ω_1`-Perturbation Invariance -/
section Locality
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} (D : LayerDecomp2D nx ny L)
  {G₁ G₂ : Mesh2D q nx ny Q}
private lemma basis_eval_congr {C₁ C₂ : Cell2D} {B₁ : CellBasis2D (2 * q) C₁ Q.toQuad2D}
    {B₂ : CellBasis2D (2 * q) C₂ Q.toQuad2D} (hC : C₁ = C₂) (hB : HEq B₁ B₂) (x y : ℝ)
    (sd : Side2D) : B₁.matrixAt x y = B₂.matrixAt x y ∧
      dirOutMatrix Q B₁ x y sd = dirOutMatrix Q B₂ x y sd := by subst hC; cases hB; exact ⟨rfl, rfl⟩
private lemma matrixAt_eq_of_layer {s : Fin (L + 1)} (hx : G₁.xNodes = G₂.xNodes)
    (hy : G₁.yNodes = G₂.yNodes)
    (hlayer : ∀ p, D.layerOf p = s → G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p))
    (c : D.cellsInLayer s) (p₀ : Fin (nx + 1) × Fin (ny + 1)) (sd sd' : Side2D) :
    (G₁.basis c.1).matrixAt (G₁.sideMidX p₀ sd) (G₁.sideMidY p₀ sd) =
      (G₂.basis c.1).matrixAt (G₂.sideMidX p₀ sd) (G₂.sideMidY p₀ sd) ∧
    dirOutMatrix Q (G₁.basis c.1) (G₁.sideMidX p₀ sd) (G₁.sideMidY p₀ sd) sd' =
      dirOutMatrix Q (G₂.basis c.1) (G₂.sideMidX p₀ sd) (G₂.sideMidY p₀ sd) sd' := by
  obtain ⟨hC, hB⟩ := hlayer c.1 (D.mem_cellsInLayer.mp c.2)
  have hmx : G₁.sideMidX p₀ sd = G₂.sideMidX p₀ sd := by cases sd <;> simp [hx]
  have hmy : G₁.sideMidY p₀ sd = G₂.sideMidY p₀ sd := by cases sd <;> simp [hy]
  rw [hmx, hmy]; exact basis_eval_congr hC hB _ _ sd'
/-- `matB G s` depends only on the grid coordinates and `G.cells`/`G.basis` on `Ω_s`. -/
theorem matB_congr {s : Fin (L + 1)} (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hlayer : ∀ p, D.layerOf p = s → G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    D.matB G₁ s = D.matB G₂ s := D.cellBlockMat_congr _ _ fun e ↦
  (D.matrixAt_eq_of_layer hx hy hlayer (D.bdyCell e) (D.bdyCell e).1 e.1.2 e.1.2.opp).2
/-- `matD G s` depends only on the grid coordinates and `G.cells`/`G.basis` on `Ω_s`. -/
theorem matD_congr {s : Fin (L + 1)} (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hlayer : ∀ p, D.layerOf p = s → G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    D.matD G₁ s = D.matD G₂ s := by
  dsimp only [matD]; congr 1 <;> exact D.cellBlockMat_congr _ _ fun e ↦
    (D.matrixAt_eq_of_layer hx hy hlayer _ (D.intraLeftCell e).1 e.1.2 .left).1
/-- `matAPlus G j` depends only on the grid coordinates and `G.cells`/`G.basis` on `Ω_j`. -/
theorem matAPlus_congr {j : Fin L} (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hlayer : ∀ p, D.layerOf p = j.castSucc →
      G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    D.matAPlus G₁ j = D.matAPlus G₂ j := D.cellBlockMat_congr _ _ fun e ↦
  (D.matrixAt_eq_of_layer hx hy hlayer (D.interCurrCell e) (D.interCurrCell e).1 e.1.2 .left).1
/-- `matAMinus G j` depends only on the grid coordinates and `G.cells`/`G.basis` on `Ω_{j+1}`. -/
theorem matAMinus_congr {j : Fin L} (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hlayer : ∀ p, D.layerOf p = j.succ →
      G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    D.matAMinus G₁ j = D.matAMinus G₂ j := D.cellBlockMat_congr _ _ fun e ↦
  (D.matrixAt_eq_of_layer hx hy hlayer (D.interNextCell e) (D.interNextCell e).1 e.1.2.opp .left).1
/-- `matAInMinus G j` depends only on the grid coordinates and `G.cells`/`G.basis` on `Ω_{j+1}`. -/
theorem matAInMinus_congr {j : Fin L} (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hlayer : ∀ p, D.layerOf p = j.succ →
      G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    D.matAInMinus G₁ j = D.matAInMinus G₂ j := D.cellBlockMat_congr _ _ fun e ↦
  (D.matrixAt_eq_of_layer hx hy hlayer (D.interNextCell e) (D.interNextCell e).1 e.1.2.opp e.1.2).2

/-- When two meshes `G₁` and `G₂` share the same grid nodes and agree on all cells outside `Ω_0`
(`D.layerOf p ≠ 0`), all exterior layer matrices `matB G s` (`s ≠ 0`), `matD G s` (`s ≠ 0`),
`matAMinus G j`, `matAInMinus G j`, and `matAPlus G j` (`0 < j.val`) are strictly invariant. -/
theorem caseII_layerMatrices_invariant (hx : G₁.xNodes = G₂.xNodes) (hy : G₁.yNodes = G₂.yNodes)
    (hout : ∀ p, D.layerOf p ≠ 0 → G₁.cells p = G₂.cells p ∧ HEq (G₁.basis p) (G₂.basis p)) :
    (∀ s : Fin (L + 1), s ≠ 0 → D.matB G₁ s = D.matB G₂ s ∧ D.matD G₁ s = D.matD G₂ s) ∧
    (∀ j : Fin L, D.matAMinus G₁ j = D.matAMinus G₂ j ∧
      D.matAInMinus G₁ j = D.matAInMinus G₂ j) ∧
    (∀ j : Fin L, 0 < j.val → D.matAPlus G₁ j = D.matAPlus G₂ j) :=
  ⟨fun s hs ↦ ⟨D.matB_congr (s := s) hx hy fun p hp ↦ hout p (hp ▸ hs),
      D.matD_congr (s := s) hx hy fun p hp ↦ hout p (hp ▸ hs)⟩,
   fun j ↦ ⟨D.matAMinus_congr hx hy fun p hp ↦ hout p (hp ▸ Fin.succ_ne_zero j),
      D.matAInMinus_congr hx hy fun p hp ↦ hout p (hp ▸ Fin.succ_ne_zero j)⟩,
   fun j hj ↦ D.matAPlus_congr (j := j) hx hy fun p hp ↦
      hout p (hp ▸ Fin.ne_of_gt (Fin.lt_def.mpr hj))⟩
end Locality

/-! ### 5. Global-to-Layer Equivalence and Exterior Subsystem Unique Solvability -/
section Equivalence
variable {nx ny L q : ℕ} {Q : BalancedQuad2D q} (D : LayerDecomp2D nx ny L) (G : Mesh2D q nx ny Q)
private lemma layer_bdy_iff (bdy : BoundaryInflow2D q nx ny)
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) :
    (∀ s, D.matB G s *ᵥ D.packLayer α s = D.rhsB bdy s) ↔
      ∀ (p : Fin (nx + 1) × Fin (ny + 1)) (sd : Side2D), cellNeighbor? p sd = none →
        dirInMatrix Q (G.basis p) (G.sideMidX p sd) (G.sideMidY p sd) sd *ᵥ α p =
          bdy.sideValue p sd := by
  refine ⟨fun hB p sd hnone ↦ ?_, fun hbdy s ↦ ?_⟩
  · have he : (p, sd) ∈ D.bdySides (D.layerOf p) := D.mem_bdySides_iff.mpr ⟨rfl, hnone⟩
    ext r; have hr := congrFun (hB (D.layerOf p)) (D.bdyRowEquiv q (D.layerOf p) (⟨(p, sd), he⟩, r))
    dsimp only [matB] at hr; rw [D.mulVec_cellBlockMat_apply] at hr
    simpa [rhsB_def, bdyCell] using hr
  · ext row; obtain ⟨⟨e, r⟩, rfl⟩ := (D.bdyRowEquiv q s).surjective row
    dsimp only [matB]; rw [D.mulVec_cellBlockMat_apply]
    simp only [rhsB_def, Equiv.symm_apply_apply, extractCell_packLayer]
    exact congrFun (hbdy (D.bdyCell e).1 e.1.2 (D.mem_bdySides_iff.mp e.2).2) r

private lemma inter_edge_eq_of_matAPlus_eq
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ}
    (hA : ∀ j : Fin L,
      D.matAPlus G j *ᵥ D.packLayer α j.castSucc = D.matAMinus G j *ᵥ D.packLayer α j.succ)
    {p p' : Fin (nx + 1) × Fin (ny + 1)} {sd : Side2D}
    (hnb : cellNeighbor? p sd = some p') (hup : (D.layerOf p').val = (D.layerOf p).val + 1) :
    (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
      (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p' := by
  let j : Fin L := ⟨(D.layerOf p).val, by have := (D.layerOf p').isLt; omega⟩
  have he : (p, sd) ∈ D.interEdges j :=
    D.mem_interEdges_iff.mpr ⟨Fin.ext rfl, p', hnb, by simpa [j] using hup⟩
  ext m; have hm := congrFun (hA j) (D.interRowEquiv q j (⟨(p, sd), he⟩, m))
  dsimp only [matAPlus, matAMinus] at hm
  rw [D.mulVec_cellBlockMat_apply, D.mulVec_cellBlockMat_apply] at hm
  have hp' : (D.interNextCell ⟨(p, sd), he⟩).1 = p' :=
    Option.some.inj ((D.cellNeighbor?_interCurrCell ⟨(p, sd), he⟩).symm.trans hnb)
  simp only [extractCell_packLayer, interCurrCell] at hm; rwa [hp'] at hm

private lemma layer_int_iff (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) :
    ((∀ s, D.matD G s *ᵥ D.packLayer α s = 0) ∧
      ∀ j : Fin L, D.matAPlus G j *ᵥ D.packLayer α j.castSucc =
        D.matAMinus G j *ᵥ D.packLayer α j.succ) ↔
      ∀ (p p' : Fin (nx + 1) × Fin (ny + 1)) (sd : Side2D),
        sd.isPosDir = true → cellNeighbor? p sd = some p' →
          (G.basis p).matrixAt (G.sideMidX p sd) (G.sideMidY p sd) *ᵥ α p =
            (G.basis p').matrixAt (G.sideMidX p' sd.opp) (G.sideMidY p' sd.opp) *ᵥ α p' := by
  refine ⟨?_, fun hint ↦ ⟨fun s ↦ ?_, fun j ↦ ?_⟩⟩
  · rintro ⟨hD, hA⟩ p p' sd hpos hnb
    obtain ⟨hmx, hmy⟩ := G.sideMid_eq_of_cellNeighbor? hnb
    have htri := D.adj_tridiag p p' (adjCell2D_of_cellNeighbor? hnb)
    by_cases hsame : (D.layerOf p).val = (D.layerOf p').val
    · have he : (p, sd) ∈ D.intraEdges (D.layerOf p) :=
        D.mem_intraEdges_iff.mpr ⟨⟨rfl, p', hnb, Fin.ext hsame.symm⟩, hpos⟩
      ext m; have hm := congrFun (hD (D.layerOf p))
        (D.intraRowEquiv q (D.layerOf p) (⟨(p, sd), he⟩, m))
      dsimp only [matD] at hm; simp only [Matrix.sub_mulVec, Pi.sub_apply,
        D.mulVec_cellBlockMat_apply, Pi.zero_apply, extractCell_packLayer, intraLeftCell] at hm
      have hp' : (D.intraRightCell ⟨(p, sd), he⟩).1 = p' :=
        Option.some.inj ((D.cellNeighbor?_intraLeftCell ⟨(p, sd), he⟩).symm.trans hnb)
      rw [hmx, hmy, ← hp']; exact sub_eq_zero.mp hm
    · by_cases hup : (D.layerOf p').val = (D.layerOf p).val + 1
      · exact D.inter_edge_eq_of_matAPlus_eq G hA hnb hup
      · simpa using (D.inter_edge_eq_of_matAPlus_eq G hA
          (cellNeighbor?_eq_some_iff_opp.mp hnb) (by omega)).symm
  · ext row; obtain ⟨⟨e, m⟩, rfl⟩ := (D.intraRowEquiv q s).surjective row; dsimp only [matD]
    simp only [Matrix.sub_mulVec, Pi.sub_apply, D.mulVec_cellBlockMat_apply, Pi.zero_apply,
      extractCell_packLayer]; have hnb := D.cellNeighbor?_intraLeftCell e
    obtain ⟨hmx, hmy⟩ := G.sideMid_eq_of_cellNeighbor? hnb
    have hmatch := congrFun (hint (D.intraLeftCell e).1 (D.intraRightCell e).1 e.1.2
      (D.mem_intraEdges_iff.mp e.2).2 hnb) m
    rw [hmx, hmy] at hmatch; exact sub_eq_zero.mpr hmatch
  · ext row; obtain ⟨⟨e, m⟩, rfl⟩ := (D.interRowEquiv q j).surjective row
    dsimp only [matAPlus, matAMinus]; rw [D.mulVec_cellBlockMat_apply, D.mulVec_cellBlockMat_apply]
    simp only [extractCell_packLayer]; have hnb := D.cellNeighbor?_interCurrCell e
    cases hpos : e.1.2.isPosDir
    · have hopp_pos : e.1.2.opp.isPosDir = true := by rw [Side2D.isPosDir_opp, hpos]; rfl
      simpa [Side2D.opp_opp] using (congrFun (hint (D.interNextCell e).1 (D.interCurrCell e).1
        e.1.2.opp hopp_pos (cellNeighbor?_eq_some_iff_opp.mp hnb)) m).symm
    · exact congrFun (hint (D.interCurrCell e).1 (D.interNextCell e).1 e.1.2 hpos hnb) m

/-- Exact equivalence between the global 2D TFPM boundary/interface system
`G.IsGlobalSolution bdy α` and the assembled layer equations `B_s β_s = b_s^B`, `D_s β_s = 0`, and
`A_j^+ β_j = A_{j+1}^- β_{j+1}` for `β_s = D.packLayer α s`. -/
theorem isGlobalSolution_iff_layerEquations (bdy : BoundaryInflow2D q nx ny)
    (α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ) :
    G.IsGlobalSolution bdy α ↔ (∀ s, D.matB G s *ᵥ D.packLayer α s = D.rhsB bdy s) ∧
      (∀ s, D.matD G s *ᵥ D.packLayer α s = 0) ∧ ∀ j : Fin L,
        D.matAPlus G j *ᵥ D.packLayer α j.castSucc = D.matAMinus G j *ᵥ D.packLayer α j.succ := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _; rw [D.layer_bdy_iff G bdy α, D.layer_int_iff G α]
  have hx0 : (0 : Fin (nx + 1)).castSucc = (0 : Fin (nx + 2)) := rfl
  have hy0 : (0 : Fin (ny + 1)).castSucc = (0 : Fin (ny + 2)) := rfl
  have hxN : (Fin.last nx).succ = Fin.last (nx + 1) := Fin.ext (by simp)
  have hyN : (Fin.last ny).succ = Fin.last (ny + 1) := Fin.ext (by simp)
  refine ⟨?_, fun ⟨hbdy, hint⟩ ↦ ⟨fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · rintro ⟨hL, hR, hB, hT, hV, hH⟩; refine ⟨fun ⟨i, j⟩ sd hnone ↦ ?_, fun p p' sd hpos hnb ↦ ?_⟩
    · cases sd <;> simp only [cellNeighbor?_left, cellNeighbor?_right, cellNeighbor?_bottom,
        cellNeighbor?_top, dite_eq_right_iff, reduceCtorEq, imp_false, not_lt] at hnone
      · obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hnone)
        simpa [hx0, ← G.cells_midY (0, j)] using hL j
      · obtain rfl : i = Fin.last nx := Fin.ext (by simp; omega)
        simpa [hxN, ← G.cells_midY (Fin.last nx, j)] using hR j
      · obtain rfl : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hnone)
        simpa [hy0, ← G.cells_midX (i, 0)] using hB i
      · obtain rfl : j = Fin.last ny := Fin.ext (by simp; omega)
        simpa [hyN, ← G.cells_midX (i, Fin.last ny)] using hT i
    · cases sd
      · cases hpos
      · simp only [cellNeighbor?_right] at hnb; split_ifs at hnb with hi
        injection hnb with hp'; let i : Fin nx := ⟨p.1.val, hi⟩
        have hp1 : p = (i.castSucc, p.2) := Prod.ext (Fin.ext rfl) rfl
        have hp2 : p' = (i.succ, p.2) := by subst hp'; exact Prod.ext (Fin.ext rfl) rfl
        rw [hp1, hp2]; simpa [opp_right, G.cells_midY] using hV i p.2
      · cases hpos
      · simp only [cellNeighbor?_top] at hnb; split_ifs at hnb with hj
        injection hnb with hp'; let j : Fin ny := ⟨p.2.val, hj⟩
        have hp1 : p = (p.1, j.castSucc) := Prod.ext rfl (Fin.ext rfl)
        have hp2 : p' = (p.1, j.succ) := by subst hp'; exact Prod.ext rfl (Fin.ext rfl)
        rw [hp1, hp2]; simpa [opp_top, G.cells_midX] using hH p.1 j
  · simpa [hx0, ← G.cells_midY (0, j)] using hbdy (0, j) .left (by simp [cellNeighbor?_left])
  · simpa [hxN, ← G.cells_midY (Fin.last nx, j)] using
      hbdy (Fin.last nx, j) .right (by simp [cellNeighbor?_right])
  · simpa [hy0, ← G.cells_midX (i, 0)] using hbdy (i, 0) .bottom (by simp [cellNeighbor?_bottom])
  · simpa [hyN, ← G.cells_midX (i, Fin.last ny)] using
      hbdy (i, Fin.last ny) .top (by simp [cellNeighbor?_top])
  · simpa [opp_right, G.cells_midY] using hint (i.castSucc, j) (i.succ, j) .right rfl
      (by simp only [cellNeighbor?_right, Fin.val_castSucc, i.isLt, dite_true]; rfl)
  · simpa [opp_top, G.cells_midX] using hint (i, j.castSucc) (i, j.succ) .top rfl
      (by simp only [cellNeighbor?_top, Fin.val_castSucc, j.isLt, dite_true]; rfl)
end Equivalence

/-! #### 5.1 Exterior Case II Subsystem Dimension Bijection and Unique Solvability -/
section Exterior
variable {nx ny L : ℕ} (D : LayerDecomp2D nx ny L)
/-- Unknown vector space on the exterior layers `{s : Fin (L + 1) // s ≠ 0}`. -/
abbrev ExteriorVec (q : ℕ) : Type := ∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lBeta q s.1) → ℝ
/-- Equation space of the Case II exterior subsystem across `{s : Fin (L + 1) // s ≠ 0}`. -/
abbrev ExteriorEqSpace (q : ℕ) (hL : 0 < L) : Type :=
  (∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lB q s.1) → ℝ) ×
    (∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lD q s.1) → ℝ) ×
    (Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ) × (∀ j : {j : Fin L // 0 < j.val}, Fin (D.lInter q j.1) → ℝ)

/-- Exact equality of finite dimensions between `D.ExteriorVec q` and `D.ExteriorEqSpace q hL`. -/
theorem finrank_exteriorVec_eq_exteriorEqSpace (q : ℕ) (hL : 0 < L) :
    Module.finrank ℝ (D.ExteriorVec q) = Module.finrank ℝ (D.ExteriorEqSpace q hL) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let eExt : Fin (m + 1) ≃ {s : Fin (m + 2) // s ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, invFun := fun s ↦ s.1.pred s.2
      left_inv j := Fin.pred_succ j, right_inv s := Subtype.ext (Fin.succ_pred s.1 s.2) }
  let ePos : Fin m ≃ {j : Fin (m + 1) // 0 < j.val} :=
    { toFun := fun i ↦ ⟨i.succ, Nat.succ_pos i.val⟩, left_inv := fun i ↦ Fin.pred_succ i
      invFun := fun j ↦ j.1.pred (Fin.ne_of_gt (Fin.lt_def.mpr j.2))
      right_inv := fun j ↦ Subtype.ext (Fin.succ_pred j.1 (Fin.ne_of_gt (Fin.lt_def.mpr j.2))) }
  simp only [ExteriorVec, ExteriorEqSpace, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi_fintype, Fintype.card_fin]
  rw [← eExt.sum_comp, ← eExt.sum_comp, ← eExt.sum_comp, ← ePos.sum_comp]
  change (∑ j : Fin (m + 1), D.lBeta q j.succ) = (∑ j : Fin (m + 1), D.lB q j.succ) +
    ((∑ j : Fin (m + 1), D.lD q j.succ) + (D.lHalfInter q ⟨0, hL⟩ + ∑ i : Fin m, D.lInter q i.succ))
  have hdof : ∀ j : Fin (m + 1), D.lBeta q j.succ =
      D.lB q j.succ + D.lD q j.succ + D.lHalfInter q j + D.lAPlus q j.succ / 2 := fun j ↦ by
    rw [D.proposition_4_1_dof_nat q j.succ, D.lAMinus_succ_div_two]
  simp_rw [hdof, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin (m + 1), D.lHalfInter q j) =
      D.lHalfInter q ⟨0, hL⟩ + ∑ i : Fin m, D.lHalfInter q i.succ := Fin.sum_univ_succ _
  have h2 : (∑ j : Fin (m + 1), D.lAPlus q j.succ / 2) = ∑ i : Fin m, D.lHalfInter q i.succ := by
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ i : Fin m, D.lAPlus q i.castSucc.succ / 2 = D.lHalfInter q i.succ := fun i ↦ by
      rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, D.lAPlus_castSucc_div_two]
    have hlast : D.lAPlus q (Fin.last m).succ / 2 = 0 := by rw [Fin.succ_last, D.lAPlus_last]
    simp_rw [hstep, hlast, add_zero]
  have h3 : (∑ i : Fin m, D.lInter q i.succ) =
      (∑ i : Fin m, D.lHalfInter q i.succ) + ∑ i : Fin m, D.lHalfInter q i.succ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (D.interEdges i.succ).card * (2 * q) =
      (D.interEdges i.succ).card * q + (D.interEdges i.succ).card * q; ring
  rw [h1, h2, h3]; omega

variable {q : ℕ} {Q : BalancedQuad2D q} (G : Mesh2D q nx ny Q) (hL : 0 < L)
/-- Solution predicate for the Case II exterior layer subsystem on `{s : Fin (L + 1) // s ≠ 0}`
with exterior boundary right-hand sides `bB` and outgoing `Ω_0` interface flux `g₀`. -/
def IsExteriorSolution (bB : ∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lB q s.1) → ℝ)
    (g₀ : Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ) (β : D.ExteriorVec q) : Prop :=
  (∀ s : {s : Fin (L + 1) // s ≠ 0}, D.matB G s.1 *ᵥ β s = bB s) ∧
    (∀ s : {s : Fin (L + 1) // s ≠ 0}, D.matD G s.1 *ᵥ β s = 0) ∧
    D.matAInMinus G ⟨0, hL⟩ *ᵥ β ⟨(⟨0, hL⟩ : Fin L).succ, Fin.succ_ne_zero _⟩ = g₀ ∧
    ∀ j : {j : Fin L // 0 < j.val},
      D.matAPlus G j.1 *ᵥ β ⟨j.1.castSucc, Fin.ne_of_gt (Fin.lt_def.mpr j.2)⟩ =
        D.matAMinus G j.1 *ᵥ β ⟨j.1.succ, Fin.succ_ne_zero j.1⟩
/-- Assemble the `ℝ`-linear operator of the Case II exterior layer subsystem. -/
noncomputable def exteriorLinearMap : D.ExteriorVec q →ₗ[ℝ] D.ExteriorEqSpace q hL where
  toFun β := (fun s ↦ D.matB G s.1 *ᵥ β s, fun s ↦ D.matD G s.1 *ᵥ β s,
    D.matAInMinus G ⟨0, hL⟩ *ᵥ β ⟨(⟨0, hL⟩ : Fin L).succ, Fin.succ_ne_zero _⟩,
    fun j ↦ D.matAPlus G j.1 *ᵥ β ⟨j.1.castSucc, Fin.ne_of_gt (Fin.lt_def.mpr j.2)⟩ -
      D.matAMinus G j.1 *ᵥ β ⟨j.1.succ, Fin.succ_ne_zero j.1⟩)
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_add]; ring
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.sub_apply, Matrix.mulVec_smul,
        RingHom.id_apply, smul_eq_mul]; ring
/-- Characterization of `D.IsExteriorSolution G hL bB g₀ β` via `D.exteriorLinearMap G hL`. -/
theorem exteriorLinearMap_eq_iff (bB : ∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lB q s.1) → ℝ)
    (g₀ : Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ) (β : D.ExteriorVec q) :
    D.exteriorLinearMap G hL β = (bB, 0, g₀, 0) ↔ D.IsExteriorSolution G hL bB g₀ β := by
  simp only [exteriorLinearMap, IsExteriorSolution, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
    funext_iff, Pi.zero_apply, sub_eq_zero]
/-- If the homogeneous Case II exterior subsystem (`bB = 0`, `g₀ = 0`) has trivial kernel, then
every exterior boundary inflow `bB` and outgoing `Ω_0` flux `g₀` admits a unique solution `β`. -/
theorem existsUnique_exteriorSolution_of_trivial_kernel
    (hker : ∀ β, D.IsExteriorSolution G hL 0 0 β → β = 0)
    (bB : ∀ s : {s : Fin (L + 1) // s ≠ 0}, Fin (D.lB q s.1) → ℝ)
    (g₀ : Fin (D.lHalfInter q ⟨0, hL⟩) → ℝ) : ∃! β, D.IsExteriorSolution G hL bB g₀ β :=
  existsUnique_of_linear_iff (D.exteriorLinearMap G hL) (bB, 0, g₀, 0)
    (D.finrank_exteriorVec_eq_exteriorEqSpace q hL) (D.exteriorLinearMap_eq_iff G hL 0 0)
    (D.exteriorLinearMap_eq_iff G hL bB g₀) hker
/-- Any global solution `G.IsGlobalSolution bdy α` restricts on `{s : Fin (L + 1) // s ≠ 0}` to an
exterior solution driven by `D.rhsB bdy` and the outgoing flux `D.matAOutPlus G ⟨0, hL⟩ *ᵥ β_0`. -/
theorem isExteriorSolution_of_isGlobalSolution {bdy : BoundaryInflow2D q nx ny}
    {α : Fin (nx + 1) × Fin (ny + 1) → Fin (2 * (2 * q)) → ℝ} (hsol : G.IsGlobalSolution bdy α) :
    D.IsExteriorSolution G hL (fun s ↦ D.rhsB bdy s.1)
      (D.matAOutPlus G ⟨0, hL⟩ *ᵥ D.packLayer α 0) (fun s ↦ D.packLayer α s.1) := by
  obtain ⟨hB, hD, hA⟩ := (D.isGlobalSolution_iff_layerEquations G bdy α).mp hsol
  exact ⟨fun s ↦ hB s.1, fun s ↦ hD s.1,
    ((D.inter_mulVec_eq_iff_out_and_in G ⟨0, hL⟩ _ _).mp (hA ⟨0, hL⟩)).1.symm, fun j ↦ hA j.1⟩
end Exterior
end LayerDecomp2D
end Papers.arxiv_2401_03147
