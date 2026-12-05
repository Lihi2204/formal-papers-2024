module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Operator-difference
   approximations on two-dimensional merged Voronoi-Delaunay grids", arXiv:2409.16151,
   https://arxiv.org/abs/2409.16151. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Two-Dimensional Merged Voronoi--Delaunay Grids and Weighted Grid Spaces

Formalizes Section 2 of Petr N. Vabishchevich, *Operator-difference approximations on
two-dimensional merged Voronoi-Delaunay grids* (`arXiv:2409.16151`):

* The two-dimensional merged Voronoi--Delaunay (MVD) grid $\omega = \omega^D \cup \omega^V$ on a
  bounded convex planar domain $\Omega \subset \mathbb{R}^2$, together with its cell-center
  auxiliary grid $\omega^*$ and orthodiagonal quadrilateral/triangle MVD cells $\Omega_m$.
* Control volume areas $S^D(x_i^D)$, $S^V(x_j^V)$, the merged weight $S(x) = \frac{1}{2} S^D(x)$
  on $\omega^D$ and $S(x) = \frac{1}{2} S^V(x)$ on $\omega^V$, and cell areas $S^*(x_m^*)$.
* Weighted discrete inner products and norms for the finite-dimensional Hilbert spaces
  $H(\omega^D)$, $H(\omega^V)$, $H(\omega)$, $H(\omega^*)$, and $\mathbf{H}(\omega^*)$.

## Main declarations

* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid`
* `MergedVoronoiDelaunayGrid.Node`, `MergedVoronoiDelaunayGrid.pos`,
  `MergedVoronoiDelaunayGrid.isBoundary`, `MergedVoronoiDelaunayGrid.weight`,
  `MergedVoronoiDelaunayGrid.controlArea`
* `MergedVoronoiDelaunayGrid.diagV`, `MergedVoronoiDelaunayGrid.diagD`,
  `MergedVoronoiDelaunayGrid.lenV`, `MergedVoronoiDelaunayGrid.lenD`,
  `MergedVoronoiDelaunayGrid.unitV`, `MergedVoronoiDelaunayGrid.unitD`
* `MergedVoronoiDelaunayGrid.sum_weight_eq_measOmega`,
  `MergedVoronoiDelaunayGrid.sum_areaStar_eq_measOmega`
* `MergedVoronoiDelaunayGrid.innerD`, `MergedVoronoiDelaunayGrid.innerV`,
  `MergedVoronoiDelaunayGrid.innerOmega`, `MergedVoronoiDelaunayGrid.innerStarScalar`,
  `MergedVoronoiDelaunayGrid.innerStarVec`
* `MergedVoronoiDelaunayGrid.ScalarGridFun`, `MergedVoronoiDelaunayGrid.VecGridFun`

## Source correspondence

* Section 2 (`mvd-2d.tex:67-205`): `MergedVoronoiDelaunayGrid`, `Node`, `weight`, `controlArea`,
  `sum_weight_eq_measOmega`, `innerD`, `innerV`, `innerOmega`, `innerStarScalar`, `innerStarVec`,
  `ScalarGridFun`, `VecGridFun`.
-/

@[expose] public section

noncomputable section

open Finset Metric Module Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_16151

/-- Two-dimensional Merged Voronoi--Delaunay (MVD) grid on a convex planar polygon
$\Omega \subset \mathbb{R}^2$.

The primary grid $\omega = \omega^D \cup \omega^V$ combines Delaunay triangulation nodes
$\omega^D$ and Voronoi vertices $\omega^V$ (including boundary midpoints where Voronoi rays meet
$\partial\Omega$). Each MVD cell $\Omega_m$ ($m \in \mathrm{Cell}$) is an orthodiagonal
quadrilateral (or boundary triangle with collinear fourth vertex at the boundary edge midpoint)
whose orthogonal diagonals connect $v^-(m), v^+(m) \in \omega^V$ and $d^-(m), d^+(m) \in \omega^D$
and intersect at the cell center $x_m^* \in \omega^*$. -/
structure MergedVoronoiDelaunayGrid where
  /-- Computational domain $\Omega \subset \mathbb{R}^2$. -/
  domain : Set (EuclideanSpace ℝ (Fin 2))
  /-- Convexity of the polygonal domain $\Omega$. -/
  domain_convex : Convex ℝ domain
  /-- Boundedness of $\Omega$. -/
  domain_isBounded : Bornology.IsBounded domain
  /-- Nonemptiness of $\Omega$. -/
  domain_nonempty : domain.Nonempty
  /-- Total area $\mathrm{meas}(\Omega) > 0$. -/
  measOmega : ℝ
  /-- Positivity of $\mathrm{meas}(\Omega)$. -/
  measOmega_pos : 0 < measOmega
  /-- Finite index type of Delaunay triangulation nodes $\omega^D$. -/
  NodeD : Type*
  /-- Finite index type of Voronoi partition vertices $\omega^V$. -/
  NodeV : Type*
  /-- Finite index type of MVD orthodiagonal cells $\Omega_m$ / cell centers $\omega^*$. -/
  Cell : Type*
  /-- `Fintype` instance on $\omega^D$. -/
  fintypeNodeD : Fintype NodeD
  /-- `Fintype` instance on $\omega^V$. -/
  fintypeNodeV : Fintype NodeV
  /-- `Fintype` instance on MVD cells. -/
  fintypeCell : Fintype Cell
  /-- Decidable equality on $\omega^D$. -/
  decidableEqNodeD : DecidableEq NodeD
  /-- Decidable equality on $\omega^V$. -/
  decidableEqNodeV : DecidableEq NodeV
  /-- Decidable equality on MVD cells. -/
  decidableEqCell : DecidableEq Cell
  /-- Nonemptiness of $\omega^D$. -/
  nonemptyNodeD : Nonempty NodeD
  /-- Nonemptiness of $\omega^V$. -/
  nonemptyNodeV : Nonempty NodeV
  /-- Nonemptiness of MVD cells. -/
  nonemptyCell : Nonempty Cell
  /-- Coordinates of Delaunay nodes $x_i^D \in \overline{\Omega}$. -/
  posD : NodeD → EuclideanSpace ℝ (Fin 2)
  /-- Coordinates of Voronoi nodes $x_j^V \in \overline{\Omega}$. -/
  posV : NodeV → EuclideanSpace ℝ (Fin 2)
  /-- Coordinates of MVD cell centers $x_m^* \in \overline{\Omega}$. -/
  posStar : Cell → EuclideanSpace ℝ (Fin 2)
  /-- All Delaunay nodes lie in $\overline{\Omega}$. -/
  posD_mem_closure : ∀ i, posD i ∈ closure domain
  /-- All Voronoi nodes lie in $\overline{\Omega}$. -/
  posV_mem_closure : ∀ j, posV j ∈ closure domain
  /-- All cell centers lie in $\overline{\Omega}$. -/
  posStar_mem_closure : ∀ m, posStar m ∈ closure domain
  /-- Boundary indicator for Delaunay nodes ($\omega^D \cap \partial\Omega$). -/
  isBoundaryD : NodeD → Prop
  /-- Boundary indicator for Voronoi nodes ($\omega^V \cap \partial\Omega$). -/
  isBoundaryV : NodeV → Prop
  /-- Boundary indicator for MVD cell centers ($\omega^* \cap \partial\Omega$). -/
  isBoundaryCell : Cell → Prop
  /-- Decidability of `isBoundaryD`. -/
  decidableBoundaryD : DecidablePred isBoundaryD
  /-- Decidability of `isBoundaryV`. -/
  decidableBoundaryV : DecidablePred isBoundaryV
  /-- Decidability of `isBoundaryCell`. -/
  decidableBoundaryCell : DecidablePred isBoundaryCell
  /-- Boundary Delaunay nodes lie on $\partial\Omega$. -/
  isBoundaryD_iff : ∀ i, isBoundaryD i ↔ posD i ∈ frontier domain
  /-- Boundary Voronoi nodes lie on $\partial\Omega$. -/
  isBoundaryV_iff : ∀ j, isBoundaryV j ↔ posV j ∈ frontier domain
  /-- Boundary cell centers lie on $\partial\Omega$. -/
  isBoundaryCell_iff : ∀ m, isBoundaryCell m ↔ posStar m ∈ frontier domain
  /-- Voronoi control volume area $S^D(x_i^D) = \mathrm{meas}(\Omega_i^D) > 0$. -/
  areaD : NodeD → ℝ
  /-- Delaunay control volume area $S^V(x_j^V) = \mathrm{meas}(\Omega_j^V) > 0$. -/
  areaV : NodeV → ℝ
  /-- MVD cell area $S^*(x_m^*) = \mathrm{meas}(\Omega_m) > 0$. -/
  areaStar : Cell → ℝ
  /-- Positivity of Voronoi control volumes $S^D$. -/
  areaD_pos : ∀ i, 0 < areaD i
  /-- Positivity of Delaunay control volumes $S^V$. -/
  areaV_pos : ∀ j, 0 < areaV j
  /-- Positivity of MVD cell areas $S^*$. -/
  areaStar_pos : ∀ m, 0 < areaStar m
  /-- Voronoi cells partition $\overline{\Omega}$:
  $\sum_{i \in \omega^D} S^D(x_i^D) = |\Omega|$. -/
  sum_areaD : ∑ i, areaD i = measOmega
  /-- Delaunay cells partition $\overline{\Omega}$:
  $\sum_{j \in \omega^V} S^V(x_j^V) = |\Omega|$. -/
  sum_areaV : ∑ j, areaV j = measOmega
  /-- MVD cells partition $\overline{\Omega}$:
  $\sum_{m \in \omega^*} S^*(x_m^*) = |\Omega|$. -/
  sum_areaStar : ∑ m, areaStar m = measOmega
  /-- Negative-oriented Voronoi endpoint $v^-(m)$ of the $V$-diagonal of cell $\Omega_m$. -/
  vMinus : Cell → NodeV
  /-- Positive-oriented Voronoi endpoint $v^+(m)$ of the $V$-diagonal of cell $\Omega_m$. -/
  vPlus : Cell → NodeV
  /-- Negative-oriented Delaunay endpoint $d^-(m)$ of the $D$-diagonal of cell $\Omega_m$. -/
  dMinus : Cell → NodeD
  /-- Positive-oriented Delaunay endpoint $d^+(m)$ of the $D$-diagonal of cell $\Omega_m$. -/
  dPlus : Cell → NodeD
  /-- Non-degeneracy of the $V$-diagonal $[v^-(m), v^+(m)]$. -/
  posV_vPlus_ne_vMinus : ∀ m, posV (vPlus m) ≠ posV (vMinus m)
  /-- Non-degeneracy of the $D$-diagonal $[d^-(m), d^+(m)]$. -/
  posD_dPlus_ne_dMinus : ∀ m, posD (dPlus m) ≠ posD (dMinus m)
  /-- Orthodiagonality of $\Omega_m$: $(x_{v^+}^V - x_{v^-}^V) \perp (x_{d^+}^D - x_{d^-}^D)$. -/
  orthodiagonal : ∀ m,
    ⟪posV (vPlus m) - posV (vMinus m), posD (dPlus m) - posD (dMinus m)⟫ = 0
  /-- Positive orientation of the local frame $(e_m^{(1)}, e_m^{(2)})$:
  $e_{m,1}^{(1)} e_{m,2}^{(2)} - e_{m,2}^{(1)} e_{m,1}^{(2)} > 0$. -/
  positive_orientation : ∀ m,
    0 < (posV (vPlus m) - posV (vMinus m)) 0 * (posD (dPlus m) - posD (dMinus m)) 1 -
        (posV (vPlus m) - posV (vMinus m)) 1 * (posD (dPlus m) - posD (dMinus m)) 0
  /-- Area formula for orthodiagonal cell $\Omega_m$:
  $S^*(x_m^*) = \frac{1}{2} |x_{v^+}^V - x_{v^-}^V| \, |x_{d^+}^D - x_{d^-}^D|$. -/
  areaStar_eq_half_diag : ∀ m,
    areaStar m = (1 / 2 : ℝ) * ‖posV (vPlus m) - posV (vMinus m)‖ *
      ‖posD (dPlus m) - posD (dMinus m)‖
  /-- On a boundary MVD cell ($x_m^* \in \partial\omega^*$), the boundary edge $[d^-(m), d^+(m)]$
  and its midpoint $v^+(m) = x_m^*$ lie on $\partial\omega$. -/
  boundary_cell_vertices : ∀ m, isBoundaryCell m →
    isBoundaryD (dMinus m) ∧ isBoundaryD (dPlus m) ∧ isBoundaryV (vPlus m)

namespace MergedVoronoiDelaunayGrid

section BasicAPI

variable (G : MergedVoronoiDelaunayGrid)

instance instFintypeNodeD : Fintype G.NodeD := G.fintypeNodeD
instance instFintypeNodeV : Fintype G.NodeV := G.fintypeNodeV
instance instFintypeCell : Fintype G.Cell := G.fintypeCell
instance instDecidableEqNodeD : DecidableEq G.NodeD := G.decidableEqNodeD
instance instDecidableEqNodeV : DecidableEq G.NodeV := G.decidableEqNodeV
instance instDecidableEqCell : DecidableEq G.Cell := G.decidableEqCell
instance instNonemptyNodeD : Nonempty G.NodeD := G.nonemptyNodeD
instance instNonemptyNodeV : Nonempty G.NodeV := G.nonemptyNodeV
instance instNonemptyCell : Nonempty G.Cell := G.nonemptyCell
instance instDecidablePredBoundaryD : DecidablePred G.isBoundaryD := G.decidableBoundaryD
instance instDecidablePredBoundaryV : DecidablePred G.isBoundaryV := G.decidableBoundaryV
instance instDecidablePredBoundaryCell : DecidablePred G.isBoundaryCell := G.decidableBoundaryCell

/-- Merged grid node type $\omega = \omega^D \sqcup \omega^V$. -/
abbrev Node : Type _ := G.NodeD ⊕ G.NodeV

/-- Spatial position of a merged grid node $x \in \omega$. -/
def pos : G.Node → EuclideanSpace ℝ (Fin 2)
  | Sum.inl i => G.posD i
  | Sum.inr j => G.posV j

@[simp]
theorem pos_inl (i : G.NodeD) : G.pos (Sum.inl i) = G.posD i := rfl

@[simp]
theorem pos_inr (j : G.NodeV) : G.pos (Sum.inr j) = G.posV j := rfl

/-- Boundary predicate $x \in \partial\omega = \omega \cap \partial\Omega$ for merged nodes. -/
def isBoundary : G.Node → Prop
  | Sum.inl i => G.isBoundaryD i
  | Sum.inr j => G.isBoundaryV j

@[simp]
theorem isBoundary_inl (i : G.NodeD) : G.isBoundary (Sum.inl i) ↔ G.isBoundaryD i := Iff.rfl

@[simp]
theorem isBoundary_inr (j : G.NodeV) : G.isBoundary (Sum.inr j) ↔ G.isBoundaryV j := Iff.rfl

instance instDecidablePredIsBoundary : DecidablePred G.isBoundary
  | Sum.inl i => G.decidableBoundaryD i
  | Sum.inr j => G.decidableBoundaryV j

/-- Physical control volume area $S_{\mathrm{cv}}(x)$ associated to $x \in \omega$:
$S^D(x_i^D)$ on $\omega^D$ and $S^V(x_j^V)$ on $\omega^V$. -/
def controlArea : G.Node → ℝ
  | Sum.inl i => G.areaD i
  | Sum.inr j => G.areaV j

@[simp]
theorem controlArea_inl (i : G.NodeD) : G.controlArea (Sum.inl i) = G.areaD i := rfl

@[simp]
theorem controlArea_inr (j : G.NodeV) : G.controlArea (Sum.inr j) = G.areaV j := rfl

theorem controlArea_pos (x : G.Node) : 0 < G.controlArea x := by
  cases x with
  | inl i => exact G.areaD_pos i
  | inr j => exact G.areaV_pos j

/-- Merged quadrature weight $S(x)$ on $\omega = \omega^D \cup \omega^V$:
$S(x) = \frac{1}{2} S^D(x)$ for $x \in \omega^D$ and $S(x) = \frac{1}{2} S^V(x)$ for
$x \in \omega^V$. -/
def weight : G.Node → ℝ
  | Sum.inl i => (1 / 2 : ℝ) * G.areaD i
  | Sum.inr j => (1 / 2 : ℝ) * G.areaV j

@[simp]
theorem weight_inl (i : G.NodeD) : G.weight (Sum.inl i) = (1 / 2 : ℝ) * G.areaD i := rfl

@[simp]
theorem weight_inr (j : G.NodeV) : G.weight (Sum.inr j) = (1 / 2 : ℝ) * G.areaV j := rfl

theorem weight_eq_half_controlArea (x : G.Node) : G.weight x = (1 / 2 : ℝ) * G.controlArea x := by
  cases x <;> rfl

theorem controlArea_eq_two_mul_weight (x : G.Node) : G.controlArea x = 2 * G.weight x := by
  rw [G.weight_eq_half_controlArea]; ring

theorem weight_pos (x : G.Node) : 0 < G.weight x := by
  rw [G.weight_eq_half_controlArea]; linarith [G.controlArea_pos x]

/-- Because $\omega^D$ and $\omega^V$ each partition $\Omega$, the halved merged weights sum to
$\mathrm{meas}(\Omega)$: $\sum_{x \in \omega} S(x) = \mathrm{meas}(\Omega)$. -/
theorem sum_weight_eq_measOmega : ∑ x : G.Node, G.weight x = G.measOmega := by
  rw [Fintype.sum_sum_type]
  simp only [weight_inl, weight_inr, ← Finset.mul_sum, G.sum_areaD, G.sum_areaV]
  ring

/-- The $V$-diagonal vector $x_{v^+(m)}^V - x_{v^-(m)}^V$ of cell $\Omega_m$. -/
def diagV (m : G.Cell) : EuclideanSpace ℝ (Fin 2) :=
  G.posV (G.vPlus m) - G.posV (G.vMinus m)

theorem diagV_def (m : G.Cell) : G.diagV m = G.posV (G.vPlus m) - G.posV (G.vMinus m) := rfl

/-- The $D$-diagonal vector $x_{d^+(m)}^D - x_{d^-(m)}^D$ of cell $\Omega_m$. -/
def diagD (m : G.Cell) : EuclideanSpace ℝ (Fin 2) :=
  G.posD (G.dPlus m) - G.posD (G.dMinus m)

theorem diagD_def (m : G.Cell) : G.diagD m = G.posD (G.dPlus m) - G.posD (G.dMinus m) := rfl

/-- Euclidean length $|x_{v^+(m)}^V - x_{v^-(m)}^V|$ of the $V$-diagonal of cell $\Omega_m$. -/
def lenV (m : G.Cell) : ℝ := ‖G.diagV m‖

theorem lenV_def (m : G.Cell) : G.lenV m = ‖G.diagV m‖ := rfl

/-- Euclidean length $|x_{d^+(m)}^D - x_{d^-(m)}^D|$ of the $D$-diagonal of cell $\Omega_m$. -/
def lenD (m : G.Cell) : ℝ := ‖G.diagD m‖

theorem lenD_def (m : G.Cell) : G.lenD m = ‖G.diagD m‖ := rfl

theorem lenV_pos (m : G.Cell) : 0 < G.lenV m :=
  norm_pos_iff.2 (sub_ne_zero.2 (G.posV_vPlus_ne_vMinus m))

theorem lenD_pos (m : G.Cell) : 0 < G.lenD m :=
  norm_pos_iff.2 (sub_ne_zero.2 (G.posD_dPlus_ne_dMinus m))

theorem inner_diagV_diagD (m : G.Cell) : ⟪G.diagV m, G.diagD m⟫ = 0 :=
  G.orthodiagonal m

theorem areaStar_eq_half_lenV_mul_lenD (m : G.Cell) :
    G.areaStar m = (1 / 2 : ℝ) * G.lenV m * G.lenD m :=
  G.areaStar_eq_half_diag m

/-- First local Cartesian basis vector $e_m^{(1)}$ along $[v^-(m), v^+(m)]$. -/
def unitV (m : G.Cell) : EuclideanSpace ℝ (Fin 2) :=
  (G.lenV m)⁻¹ • G.diagV m

theorem unitV_def (m : G.Cell) : G.unitV m = (G.lenV m)⁻¹ • G.diagV m := rfl

theorem lenV_smul_unitV (m : G.Cell) : G.lenV m • G.unitV m = G.diagV m := by
  rw [unitV_def, smul_smul, mul_inv_cancel₀ (G.lenV_pos m).ne', one_smul]

/-- Second local Cartesian basis vector $e_m^{(2)}$ along $[d^-(m), d^+(m)]$. -/
def unitD (m : G.Cell) : EuclideanSpace ℝ (Fin 2) :=
  (G.lenD m)⁻¹ • G.diagD m

theorem unitD_def (m : G.Cell) : G.unitD m = (G.lenD m)⁻¹ • G.diagD m := rfl

theorem lenD_smul_unitD (m : G.Cell) : G.lenD m • G.unitD m = G.diagD m := by
  rw [unitD_def, smul_smul, mul_inv_cancel₀ (G.lenD_pos m).ne', one_smul]

theorem norm_unitV (m : G.Cell) : ‖G.unitV m‖ = 1 := by
  rw [unitV, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (G.lenV_pos m)]
  exact inv_mul_cancel₀ (G.lenV_pos m).ne'

theorem norm_unitD (m : G.Cell) : ‖G.unitD m‖ = 1 := by
  rw [unitD, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (G.lenD_pos m)]
  exact inv_mul_cancel₀ (G.lenD_pos m).ne'

theorem inner_unitV_unitD (m : G.Cell) : ⟪G.unitV m, G.unitD m⟫ = 0 := by
  rw [unitV, unitD, real_inner_smul_left, real_inner_smul_right, G.inner_diagV_diagD]
  ring

theorem inner_unitD_unitV (m : G.Cell) : ⟪G.unitD m, G.unitV m⟫ = 0 := by
  rw [real_inner_comm, G.inner_unitV_unitD]

theorem inner_unitV_self (m : G.Cell) : ⟪G.unitV m, G.unitV m⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, G.norm_unitV, one_pow]

theorem inner_unitD_self (m : G.Cell) : ⟪G.unitD m, G.unitD m⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, G.norm_unitD, one_pow]

/-- Positive determinant of the local frame $(e_m^{(1)}, e_m^{(2)})$ of cell $\Omega_m$. -/
theorem unitV_unitD_det_pos (m : G.Cell) :
    0 < (G.unitV m) 0 * (G.unitD m) 1 - (G.unitV m) 1 * (G.unitD m) 0 := by
  have h1 : 0 < (G.lenV m)⁻¹ := inv_pos.2 (G.lenV_pos m)
  have h2 : 0 < (G.lenD m)⁻¹ := inv_pos.2 (G.lenD_pos m)
  have hdet := G.positive_orientation m
  have heq : (G.unitV m) 0 * (G.unitD m) 1 - (G.unitV m) 1 * (G.unitD m) 0 =
      ((G.lenV m)⁻¹ * (G.lenD m)⁻¹) *
        ((G.diagV m) 0 * (G.diagD m) 1 - (G.diagV m) 1 * (G.diagD m) 0) := by
    simp only [unitV, unitD, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact mul_pos (mul_pos h1 h2) hdet

/-- Orthonormal basis decomposition of any vector $v \in \mathbb{R}^2$ in the local frame
$(e_m^{(1)}, e_m^{(2)})$ of cell $\Omega_m$. -/
theorem vec_eq_inner_unitV_add_unitD (m : G.Cell) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, G.unitV m⟫ • G.unitV m + ⟪v, G.unitD m⟫ • G.unitD m := by
  set w : EuclideanSpace ℝ (Fin 2) := v - (⟪v, G.unitV m⟫ • G.unitV m + ⟪v, G.unitD m⟫ • G.unitD m)
  have hw1 : ⟪w, G.unitV m⟫ = 0 := by
    simp [w, inner_sub_left, inner_add_left, real_inner_smul_left,
      G.norm_unitV, G.inner_unitD_unitV]
  have hw2 : ⟪w, G.unitD m⟫ = 0 := by
    simp [w, inner_sub_left, inner_add_left, real_inner_smul_left,
      G.inner_unitV_unitD, G.norm_unitD]
  have hdot1 : w 0 * (G.unitV m) 0 + w 1 * (G.unitV m) 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, mul_comm] using hw1
  have hdot2 : w 0 * (G.unitD m) 0 + w 1 * (G.unitD m) 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, mul_comm] using hw2
  have hdet : (G.unitV m) 0 * (G.unitD m) 1 - (G.unitV m) 1 * (G.unitD m) 0 ≠ 0 :=
    (G.unitV_unitD_det_pos m).ne'
  have hw0 : w 0 = 0 := by
    have hlin : ((G.unitV m) 0 * (G.unitD m) 1 - (G.unitV m) 1 * (G.unitD m) 0) * w 0 = 0 := by
      linear_combination (G.unitD m) 1 * hdot1 - (G.unitV m) 1 * hdot2
    exact (mul_eq_zero.1 hlin).resolve_left hdet
  have hw1_coord : w 1 = 0 := by
    have hlin : ((G.unitV m) 0 * (G.unitD m) 1 - (G.unitV m) 1 * (G.unitD m) 0) * w 1 = 0 := by
      linear_combination -(G.unitD m) 0 * hdot1 + (G.unitV m) 0 * hdot2
    exact (mul_eq_zero.1 hlin).resolve_left hdet
  have hw_zero : w = 0 := by
    ext i
    fin_cases i
    · exact hw0
    · exact hw1_coord
  dsimp [w] at hw_zero
  rw [← sub_eq_zero]
  exact hw_zero

/-- Parseval identity in the local orthonormal frame $(e_m^{(1)}, e_m^{(2)})$ of cell $\Omega_m$. -/
theorem inner_eq_local_frame (m : G.Cell) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = ⟪u, G.unitV m⟫ * ⟪v, G.unitV m⟫ + ⟪u, G.unitD m⟫ * ⟪v, G.unitD m⟫ := by
  conv_lhs => rw [G.vec_eq_inner_unitV_add_unitD m u]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (G.unitV m) v, real_inner_comm (G.unitD m) v]

/-! ### Weighted Discrete Inner Products and Hilbert Space Carriers -/

/-- Weighted discrete inner product $(y, v)_D = \sum_{x \in \omega^D} y(x) v(x) S^D(x)$
on $H(\omega^D)$. -/
def innerD (y v : G.NodeD → ℝ) : ℝ :=
  ∑ i : G.NodeD, y i * v i * G.areaD i

theorem innerD_def (y v : G.NodeD → ℝ) :
    G.innerD y v = ∑ i : G.NodeD, y i * v i * G.areaD i := rfl

/-- Weighted discrete inner product $(y, v)_V = \sum_{x \in \omega^V} y(x) v(x) S^V(x)$
on $H(\omega^V)$. -/
def innerV (y v : G.NodeV → ℝ) : ℝ :=
  ∑ j : G.NodeV, y j * v j * G.areaV j

theorem innerV_def (y v : G.NodeV → ℝ) :
    G.innerV y v = ∑ j : G.NodeV, y j * v j * G.areaV j := rfl

/-- Weighted discrete inner product $(y, v) = \sum_{x \in \omega} y(x) v(x) S(x)$
on the merged grid space $H(\omega)$. -/
def innerOmega (y v : G.Node → ℝ) : ℝ :=
  ∑ x : G.Node, y x * v x * G.weight x

theorem innerOmega_def (y v : G.Node → ℝ) :
    G.innerOmega y v = ∑ x : G.Node, y x * v x * G.weight x := rfl

/-- Weighted discrete inner product $(y, v)_* = \sum_{x^* \in \omega^*} y(x^*) v(x^*) S^*(x^*)$
on the scalar cell-center space $H(\omega^*)$. -/
def innerStarScalar (y v : G.Cell → ℝ) : ℝ :=
  ∑ m : G.Cell, y m * v m * G.areaStar m

theorem innerStarScalar_def (y v : G.Cell → ℝ) :
    G.innerStarScalar y v = ∑ m : G.Cell, y m * v m * G.areaStar m := rfl

/-- Weighted discrete inner product
$(\mathbf{y}, \mathbf{v})_* = \sum_{x^* \in \omega^*}
\langle \mathbf{y}(x^*), \mathbf{v}(x^*) \rangle S^*(x^*)$
on the vector cell-center space $\mathbf{H}(\omega^*)$. -/
def innerStarVec (y v : G.Cell → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ m : G.Cell, ⟪y m, v m⟫ * G.areaStar m

theorem innerStarVec_def (y v : G.Cell → EuclideanSpace ℝ (Fin 2)) :
    G.innerStarVec y v = ∑ m : G.Cell, ⟪y m, v m⟫ * G.areaStar m := rfl

theorem innerOmega_eq_half_innerD_add_innerV (y v : G.Node → ℝ) :
    G.innerOmega y v =
      (1 / 2 : ℝ) * (G.innerD (fun i ↦ y (Sum.inl i)) (fun i ↦ v (Sum.inl i)) +
        G.innerV (fun j ↦ y (Sum.inr j)) (fun j ↦ v (Sum.inr j))) := by
  simp only [innerOmega, innerD, innerV, Fintype.sum_sum_type, weight_inl, weight_inr]
  have h1 : ∀ i : G.NodeD, y (Sum.inl i) * v (Sum.inl i) * ((1 / 2 : ℝ) * G.areaD i) =
      (1 / 2 : ℝ) * (y (Sum.inl i) * v (Sum.inl i) * G.areaD i) := fun _ ↦ by ring
  have h2 : ∀ j : G.NodeV, y (Sum.inr j) * v (Sum.inr j) * ((1 / 2 : ℝ) * G.areaV j) =
      (1 / 2 : ℝ) * (y (Sum.inr j) * v (Sum.inr j) * G.areaV j) := fun _ ↦ by ring
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

theorem innerOmega_comm (y v : G.Node → ℝ) : G.innerOmega y v = G.innerOmega v y := by
  simp only [innerOmega]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem innerOmega_self_nonneg (y : G.Node → ℝ) : 0 ≤ G.innerOmega y y := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  exact mul_nonneg (mul_self_nonneg (y x)) (G.weight_pos x).le

theorem innerOmega_self_eq_zero_iff (y : G.Node → ℝ) : G.innerOmega y y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by simp [innerOmega, h]⟩
  have hterm : y x * y x * G.weight x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (mul_self_nonneg (y z)) (G.weight_pos z).le).1 h x (Finset.mem_univ x)
  rcases mul_eq_zero.1 hterm with hsq | hw
  · exact mul_self_eq_zero.1 hsq
  · exact absurd hw (G.weight_pos x).ne'

theorem innerStarVec_comm (y v : G.Cell → EuclideanSpace ℝ (Fin 2)) :
    G.innerStarVec y v = G.innerStarVec v y := by
  simp only [innerStarVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_comm]

theorem innerStarVec_self_nonneg (y : G.Cell → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ G.innerStarVec y y := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg real_inner_self_nonneg (G.areaStar_pos m).le

theorem innerStarVec_self_eq_zero_iff (y : G.Cell → EuclideanSpace ℝ (Fin 2)) :
    G.innerStarVec y y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ by simp [innerStarVec, h]⟩
  have hterm : ⟪y m, y m⟫ * G.areaStar m = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      mul_nonneg real_inner_self_nonneg (G.areaStar_pos c).le).1 h m (Finset.mem_univ m)
  rcases mul_eq_zero.1 hterm with hsq | ha
  · exact inner_self_eq_zero.1 hsq
  · exact absurd ha (G.areaStar_pos m).ne'

/-- Wrapper type equipping scalar grid functions on $\omega$ with the weighted Hilbert space
inner product $(y, v) = \sum_{x \in \omega} y(x) v(x) S(x)$ (`H(ω)` in Section 2). -/
@[ext]
structure ScalarGridFun (G : MergedVoronoiDelaunayGrid) where
  /-- Pointwise value at each merged grid node $x \in \omega$. -/
  val : G.Node → ℝ

namespace ScalarGridFun

theorem val_injective : Function.Injective (ScalarGridFun.val (G := G)) :=
  fun _ _ h ↦ ScalarGridFun.ext h

instance instZero : Zero (ScalarGridFun G) := ⟨⟨0⟩⟩
instance instAdd : Add (ScalarGridFun G) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance instNeg : Neg (ScalarGridFun G) := ⟨fun u ↦ ⟨-u.val⟩⟩
instance instSub : Sub (ScalarGridFun G) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance instSMulNat : SMul ℕ (ScalarGridFun G) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMulInt : SMul ℤ (ScalarGridFun G) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMulReal : SMul ℝ (ScalarGridFun G) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

instance instAddCommGroup : AddCommGroup (ScalarGridFun G) :=
  Function.Injective.addCommGroup ScalarGridFun.val (val_injective G)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (ScalarGridFun G) :=
  Function.Injective.module ℝ
    { toFun := ScalarGridFun.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (val_injective G) (fun _ _ ↦ rfl)

@[simp] theorem val_add (u v : ScalarGridFun G) (x : G.Node) : (u + v).val x = u.val x + v.val x :=
  rfl

@[simp] theorem val_zero (x : G.Node) : (0 : ScalarGridFun G).val x = 0 := rfl

@[simp] theorem val_neg (u : ScalarGridFun G) (x : G.Node) : (-u).val x = -u.val x := rfl

@[simp] theorem val_sub (u v : ScalarGridFun G) (x : G.Node) : (u - v).val x = u.val x - v.val x :=
  rfl

@[simp] theorem val_smul (c : ℝ) (u : ScalarGridFun G) (x : G.Node) : (c • u).val x = c * u.val x :=
  rfl

/-- `InnerProductSpace.Core` for the weighted space $H(\omega)$. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (ScalarGridFun G) where
  inner u v := G.innerOmega u.val v.val
  conj_inner_symm u v := by simp [G.innerOmega_comm]
  re_inner_nonneg u := G.innerOmega_self_nonneg u.val
  definite u h := ScalarGridFun.ext ((G.innerOmega_self_eq_zero_iff u.val).1 h)
  add_left u v w := by
    simp only [innerOmega, val_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  smul_left u v c := by
    simp only [innerOmega, val_smul, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Normed additive commutative group structure induced by `innerCore` on `ScalarGridFun G`. -/
@[instance_reducible]
def normedAddCommGroup : NormedAddCommGroup (ScalarGridFun G) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore G)

attribute [local instance] normedAddCommGroup

instance instNormedAddCommGroup : NormedAddCommGroup (ScalarGridFun G) :=
  normedAddCommGroup G

instance instInnerProductSpace : InnerProductSpace ℝ (ScalarGridFun G) :=
  InnerProductSpace.ofCore (innerCore G).toCore

@[simp]
theorem inner_eq (u v : ScalarGridFun G) : ⟪u, v⟫ = G.innerOmega u.val v.val := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (ScalarGridFun G) :=
  Module.Finite.of_injective
    ({ toFun := ScalarGridFun.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      ScalarGridFun G →ₗ[ℝ] (G.Node → ℝ))
    (val_injective G)

end ScalarGridFun

/-- Wrapper type equipping cell-center vector grid functions on $\omega^*$ with the weighted
Hilbert space inner product
$(\mathbf{y}, \mathbf{v})_* = \sum_{x^* \in \omega^*}
\langle \mathbf{y}(x^*), \mathbf{v}(x^*) \rangle S^*(x^*)$
(`H(ω^*)` in Section 3). -/
@[ext]
structure VecGridFun (G : MergedVoronoiDelaunayGrid) where
  /-- Vector value $\mathbf{y}(x_m^*) \in \mathbb{R}^2$ at each cell center $x_m^* \in \omega^*$. -/
  val : G.Cell → EuclideanSpace ℝ (Fin 2)

namespace VecGridFun

theorem val_injective : Function.Injective (VecGridFun.val (G := G)) :=
  fun _ _ h ↦ VecGridFun.ext h

instance instZero : Zero (VecGridFun G) := ⟨⟨0⟩⟩
instance instAdd : Add (VecGridFun G) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩
instance instNeg : Neg (VecGridFun G) := ⟨fun u ↦ ⟨-u.val⟩⟩
instance instSub : Sub (VecGridFun G) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩
instance instSMulNat : SMul ℕ (VecGridFun G) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMulInt : SMul ℤ (VecGridFun G) := ⟨fun n u ↦ ⟨n • u.val⟩⟩
instance instSMulReal : SMul ℝ (VecGridFun G) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

instance instAddCommGroup : AddCommGroup (VecGridFun G) :=
  Function.Injective.addCommGroup VecGridFun.val (val_injective G)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (VecGridFun G) :=
  Function.Injective.module ℝ
    { toFun := VecGridFun.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (val_injective G) (fun _ _ ↦ rfl)

@[simp] theorem val_add (u v : VecGridFun G) (m : G.Cell) : (u + v).val m = u.val m + v.val m :=
  rfl

@[simp] theorem val_zero (m : G.Cell) : (0 : VecGridFun G).val m = 0 := rfl

@[simp] theorem val_neg (u : VecGridFun G) (m : G.Cell) : (-u).val m = -u.val m := rfl

@[simp] theorem val_sub (u v : VecGridFun G) (m : G.Cell) : (u - v).val m = u.val m - v.val m :=
  rfl

@[simp] theorem val_smul (c : ℝ) (u : VecGridFun G) (m : G.Cell) : (c • u).val m = c • u.val m :=
  rfl

/-- `InnerProductSpace.Core` for the weighted vector space $\mathbf{H}(\omega^*)$. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (VecGridFun G) where
  inner u v := G.innerStarVec u.val v.val
  conj_inner_symm u v := by simp [G.innerStarVec_comm]
  re_inner_nonneg u := G.innerStarVec_self_nonneg u.val
  definite u h := VecGridFun.ext ((G.innerStarVec_self_eq_zero_iff u.val).1 h)
  add_left u v w := by
    simp only [innerStarVec, val_add, inner_add_left, add_mul]
    exact Finset.sum_add_distrib
  smul_left u v c := by
    simp only [innerStarVec, val_smul, real_inner_smul_left, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Normed additive commutative group structure induced by `innerCore` on `VecGridFun G`. -/
@[instance_reducible]
def normedAddCommGroup : NormedAddCommGroup (VecGridFun G) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore G)

attribute [local instance] normedAddCommGroup

instance instNormedAddCommGroup : NormedAddCommGroup (VecGridFun G) :=
  normedAddCommGroup G

instance instInnerProductSpace : InnerProductSpace ℝ (VecGridFun G) :=
  InnerProductSpace.ofCore (innerCore G).toCore

@[simp]
theorem inner_eq (u v : VecGridFun G) : ⟪u, v⟫ = G.innerStarVec u.val v.val := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (VecGridFun G) :=
  Module.Finite.of_injective
    ({ toFun := VecGridFun.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      VecGridFun G →ₗ[ℝ] (G.Cell → EuclideanSpace ℝ (Fin 2)))
    (val_injective G)

end VecGridFun

end BasicAPI

end MergedVoronoiDelaunayGrid

end Papers.arxiv_2409_16151
