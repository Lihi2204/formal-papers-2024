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

public import Papers.arxiv_2409_16151.Operators

import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Operator-Difference Boundary Value Problems on Merged Voronoi--Delaunay Grids

Formalizes Section 4 (`\label{sec:4}`, `mvd-2d.tex:361-470`) of Petr N. Vabishchevich,
*Operator-difference approximations on two-dimensional merged Voronoi-Delaunay grids*
(`arXiv:2409.16151`):

* Boundary-constrained discrete Hilbert subspaces:
  - $H_0(\omega) \le H(\omega)$ of scalar grid functions vanishing on $\partial\omega$
    (Eqs. 17, 26),
  - $\mathbf{H}_n(\omega^*) \le \mathbf{H}(\omega^*)$ of vector grid functions with vanishing
    normal component $\mathbf{y}\cdot\mathbf{n} = 0$ on $\partial\omega^*$ (Eq. 21),
  - $\mathbf{H}_\tau(\omega^*) \le \mathbf{H}(\omega^*)$ of vector grid functions with vanishing
    tangential component $\mathbf{y}\times\mathbf{n} = 0$ on $\partial\omega^*$ (Eq. 27).
* Self-adjointness (`LinearMap.IsSymmetric`, $A = A^*$), coercivity, strict positive definiteness
  ($A > 0$), and unique solvability (`Function.Bijective`) for all four operator-difference
  boundary value problems in Section 4:
  1. Scalar elliptic Dirichlet problem $-\mathrm{div}_h(k\,\mathrm{grad}_h y) + c\,y = \varphi$
     on $H_0(\omega)$ (Eqs. 15--19).
  2. Vector div-grad normal-boundary problem
     $-\mathrm{grad}_h(k\,\mathrm{div}_h \mathbf{y}) + c\,\mathbf{y} = \boldsymbol{\varphi}$
     on $\mathbf{H}_n(\omega^*)$ (Eqs. 20--22).
  3. Out-of-plane scalar rot-rot Dirichlet problem
     $\mathrm{rot2D}_h^{\mathrm{vec}}(k\,\mathrm{rot2D}_h y) + c\,y = \varphi$
     on $H_0(\omega)$ (Eqs. 25--26).
  4. In-plane vector rot-rot tangential-boundary problem
     $\mathrm{rot2D}_h(k\,\mathrm{rot2D}_h^{\mathrm{vec}} \mathbf{y}) + c\,\mathbf{y} =
     \boldsymbol{\varphi}$ on $\mathbf{H}_\tau(\omega^*)$ (Eqs. 23--24, 27).

## Main declarations

* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.H0Omega`,
  `MergedVoronoiDelaunayGrid.HnStar`, `MergedVoronoiDelaunayGrid.HtauStar`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.ellipticDirichletOp`,
  `MergedVoronoiDelaunayGrid.isSymmetric_ellipticDirichletOp`,
  `MergedVoronoiDelaunayGrid.ellipticDirichletOp_posDef`,
  `MergedVoronoiDelaunayGrid.ellipticDirichletOp_bijective`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.gradDivNormalOp`,
  `MergedVoronoiDelaunayGrid.isSymmetric_gradDivNormalOp`,
  `MergedVoronoiDelaunayGrid.gradDivNormalOp_posDef`,
  `MergedVoronoiDelaunayGrid.gradDivNormalOp_bijective`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.rotRotScalarOp`,
  `MergedVoronoiDelaunayGrid.isSymmetric_rotRotScalarOp`,
  `MergedVoronoiDelaunayGrid.rotRotScalarOp_posDef`,
  `MergedVoronoiDelaunayGrid.rotRotScalarOp_bijective`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.rotRotVecOp`,
  `MergedVoronoiDelaunayGrid.isSymmetric_rotRotVecOp`,
  `MergedVoronoiDelaunayGrid.rotRotVecOp_posDef`,
  `MergedVoronoiDelaunayGrid.rotRotVecOp_bijective`

## Source correspondence

* Section 4 (`\label{sec:4}`, `mvd-2d.tex:361-470`): Eqs. (15)--(19) (`ellipticDirichletOp`),
  Eqs. (20)--(22) (`gradDivNormalOp`), Eqs. (25)--(26) (`rotRotScalarOp`), and Eq. (27)
  (`rotRotVecOp`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Module Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_16151

namespace MergedVoronoiDelaunayGrid

section BoundarySpaces

variable (G : MergedVoronoiDelaunayGrid)

/-- Homogeneous Dirichlet subspace $H_0(\omega) = \{y \in H(\omega) : y(x) = 0 \text{ on }
\partial\omega\}$ (Eqs. 17, 26). -/
def H0Omega : Submodule ℝ G.ScalarGridFun where
  carrier := {y : G.ScalarGridFun | ∀ x : G.Node, G.isBoundary x → y.val x = 0}
  zero_mem' _ _ := rfl
  add_mem' hy hz x hx := by
    rw [ScalarGridFun.val_add, hy x hx, hz x hx, add_zero]
  smul_mem' c {y} hy x hx := by
    rw [ScalarGridFun.val_smul, hy x hx, mul_zero]

theorem mem_H0Omega_iff (y : G.ScalarGridFun) :
    y ∈ G.H0Omega ↔ ∀ x : G.Node, G.isBoundary x → y.val x = 0 := Iff.rfl

/-- Homogeneous normal-component subspace
$\mathbf{H}_n(\omega^*) = \{\mathbf{y} \in \mathbf{H}(\omega^*) :
(\mathbf{y}\cdot\mathbf{n})(x_m^*) = 0 \text{ on } \partial\omega^*\}$ (Eq. 21). -/
def HnStar : Submodule ℝ G.VecGridFun where
  carrier := {v : G.VecGridFun | ∀ m : G.Cell, G.isBoundaryCell m → ⟪v.val m, G.unitV m⟫ = 0}
  zero_mem' _ _ := by simp
  add_mem' hu hv m hm := by
    rw [VecGridFun.val_add, inner_add_left, hu m hm, hv m hm, add_zero]
  smul_mem' c {v} hv m hm := by
    rw [VecGridFun.val_smul, real_inner_smul_left, hv m hm, mul_zero]

theorem mem_HnStar_iff (v : G.VecGridFun) :
    v ∈ G.HnStar ↔ ∀ m : G.Cell, G.isBoundaryCell m → ⟪v.val m, G.unitV m⟫ = 0 := Iff.rfl

/-- Homogeneous tangential-component subspace
$\mathbf{H}_\tau(\omega^*) = \{\mathbf{y} \in \mathbf{H}(\omega^*) :
(\mathbf{y}\times\mathbf{n})(x_m^*) = 0 \text{ on } \partial\omega^*\}$ (Eq. 27). -/
def HtauStar : Submodule ℝ G.VecGridFun where
  carrier := {v : G.VecGridFun | ∀ m : G.Cell, G.isBoundaryCell m → ⟪v.val m, G.unitD m⟫ = 0}
  zero_mem' _ _ := by simp
  add_mem' hu hv m hm := by
    rw [VecGridFun.val_add, inner_add_left, hu m hm, hv m hm, add_zero]
  smul_mem' c {v} hv m hm := by
    rw [VecGridFun.val_smul, real_inner_smul_left, hv m hm, mul_zero]

theorem mem_HtauStar_iff (v : G.VecGridFun) :
    v ∈ G.HtauStar ↔ ∀ m : G.Cell, G.isBoundaryCell m → ⟪v.val m, G.unitD m⟫ = 0 := Iff.rfl

/-- Orthogonal projection of $H(\omega)$ onto $H_0(\omega)$ zeroing boundary nodes
$x \in \partial\omega$ and preserving interior nodes $x \in \omega \setminus \partial\omega$. -/
def restrictInteriorNode : G.ScalarGridFun →ₗ[ℝ] G.H0Omega where
  toFun y :=
    ⟨{ val := fun x ↦ if G.isBoundary x then 0 else y.val x },
      fun x hx ↦ by simp [hx]⟩
  map_add' y z := by
    ext x
    by_cases hx : G.isBoundary x <;> simp [hx]
  map_smul' c y := by
    ext x
    by_cases hx : G.isBoundary x <;> simp [hx]

@[simp]
theorem restrictInteriorNode_val_apply (y : G.ScalarGridFun) (x : G.Node) :
    ((G.restrictInteriorNode y : G.H0Omega) : G.ScalarGridFun).val x =
      if G.isBoundary x then 0 else y.val x := rfl

theorem inner_restrictInteriorNode_eq (y : G.ScalarGridFun) (w : G.H0Omega) :
    ⟪G.restrictInteriorNode y, w⟫ = ⟪y, (w : G.ScalarGridFun)⟫ := by
  change ⟪(G.restrictInteriorNode y : G.ScalarGridFun), (w : G.ScalarGridFun)⟫ =
    ⟪y, (w : G.ScalarGridFun)⟫
  simp only [ScalarGridFun.inner_eq, innerOmega_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : G.isBoundary x
  · have hw : (w : G.ScalarGridFun).val x = 0 := w.2 x hx
    simp [hx, hw]
  · simp [hx]

/-- Orthogonal projection of $\mathbf{H}(\omega^*)$ onto $\mathbf{H}_n(\omega^*)$ removing the
normal component along $e_m^{(1)}$ on boundary cells $x_m^* \in \partial\omega^*$. -/
def projectHnStar : G.VecGridFun →ₗ[ℝ] G.HnStar where
  toFun v :=
    ⟨{ val := fun m ↦
        if G.isBoundaryCell m then ⟪v.val m, G.unitD m⟫ • G.unitD m else v.val m },
      fun m hm ↦ by
        simp only [hm, ↓reduceIte, real_inner_smul_left, G.inner_unitD_unitV, mul_zero]⟩
  map_add' u v := by
    refine Subtype.ext (VecGridFun.ext (funext fun m ↦ ?_))
    simp only [Submodule.coe_add, VecGridFun.val_add]
    by_cases hm : G.isBoundaryCell m
    · simp only [hm, ↓reduceIte, inner_add_left, add_smul]
    · simp [hm]
  map_smul' c v := by
    refine Subtype.ext (VecGridFun.ext (funext fun m ↦ ?_))
    simp only [Submodule.coe_smul, VecGridFun.val_smul, RingHom.id_apply]
    by_cases hm : G.isBoundaryCell m
    · simp only [hm, ↓reduceIte, real_inner_smul_left, mul_smul]
    · simp [hm]

@[simp]
theorem projectHnStar_val_apply (v : G.VecGridFun) (m : G.Cell) :
    ((G.projectHnStar v : G.HnStar) : G.VecGridFun).val m =
      if G.isBoundaryCell m then ⟪v.val m, G.unitD m⟫ • G.unitD m else v.val m := rfl

theorem inner_projectHnStar_eq (v : G.VecGridFun) (w : G.HnStar) :
    ⟪G.projectHnStar v, w⟫ = ⟪v, (w : G.VecGridFun)⟫ := by
  change ⟪(G.projectHnStar v : G.VecGridFun), (w : G.VecGridFun)⟫ = ⟪v, (w : G.VecGridFun)⟫
  simp only [VecGridFun.inner_eq, innerStarVec_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : G.isBoundaryCell m
  · have hw : ⟪(w : G.VecGridFun).val m, G.unitV m⟫ = 0 := w.2 m hm
    simp only [projectHnStar_val_apply, hm, ↓reduceIte, real_inner_smul_left,
      real_inner_comm ((w : G.VecGridFun).val m) (G.unitD m)]
    rw [G.inner_eq_local_frame m (v.val m) ((w : G.VecGridFun).val m), hw, mul_zero, zero_add]
  · simp [hm]

/-- Orthogonal projection of $\mathbf{H}(\omega^*)$ onto $\mathbf{H}_\tau(\omega^*)$ removing the
tangential component along $e_m^{(2)}$ on boundary cells $x_m^* \in \partial\omega^*$. -/
def projectHtauStar : G.VecGridFun →ₗ[ℝ] G.HtauStar where
  toFun v :=
    ⟨{ val := fun m ↦
        if G.isBoundaryCell m then ⟪v.val m, G.unitV m⟫ • G.unitV m else v.val m },
      fun m hm ↦ by
        simp only [hm, ↓reduceIte, real_inner_smul_left, G.inner_unitV_unitD, mul_zero]⟩
  map_add' u v := by
    refine Subtype.ext (VecGridFun.ext (funext fun m ↦ ?_))
    simp only [Submodule.coe_add, VecGridFun.val_add]
    by_cases hm : G.isBoundaryCell m
    · simp only [hm, ↓reduceIte, inner_add_left, add_smul]
    · simp [hm]
  map_smul' c v := by
    refine Subtype.ext (VecGridFun.ext (funext fun m ↦ ?_))
    simp only [Submodule.coe_smul, VecGridFun.val_smul, RingHom.id_apply]
    by_cases hm : G.isBoundaryCell m
    · simp only [hm, ↓reduceIte, real_inner_smul_left, mul_smul]
    · simp [hm]

@[simp]
theorem projectHtauStar_val_apply (v : G.VecGridFun) (m : G.Cell) :
    ((G.projectHtauStar v : G.HtauStar) : G.VecGridFun).val m =
      if G.isBoundaryCell m then ⟪v.val m, G.unitV m⟫ • G.unitV m else v.val m := rfl

theorem inner_projectHtauStar_eq (v : G.VecGridFun) (w : G.HtauStar) :
    ⟪G.projectHtauStar v, w⟫ = ⟪v, (w : G.VecGridFun)⟫ := by
  change ⟪(G.projectHtauStar v : G.VecGridFun), (w : G.VecGridFun)⟫ = ⟪v, (w : G.VecGridFun)⟫
  simp only [VecGridFun.inner_eq, innerStarVec_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : G.isBoundaryCell m
  · have hw : ⟪(w : G.VecGridFun).val m, G.unitD m⟫ = 0 := w.2 m hm
    simp only [projectHtauStar_val_apply, hm, ↓reduceIte, real_inner_smul_left,
      real_inner_comm ((w : G.VecGridFun).val m) (G.unitV m)]
    rw [G.inner_eq_local_frame m (v.val m) ((w : G.VecGridFun).val m), hw, mul_zero, add_zero]
  · simp [hm]

/-! ### Diagonal Coefficient Multiplication Operators -/

/-- Cellwise scalar coefficient multiplication $\mathbf{v}(x_m^*) \mapsto k(x_m^*)\mathbf{v}(x_m^*)$
on $\mathbf{H}(\omega^*)$. -/
def mulCellCoeff (k : G.Cell → ℝ) : G.VecGridFun →ₗ[ℝ] G.VecGridFun where
  toFun v := { val := fun m ↦ k m • v.val m }
  map_add' u v := by
    refine VecGridFun.ext (funext fun m ↦ ?_)
    simp [smul_add]
  map_smul' c v := by
    refine VecGridFun.ext (funext fun m ↦ ?_)
    simp [smul_smul, mul_comm]

@[simp]
theorem mulCellCoeff_apply (k : G.Cell → ℝ) (v : G.VecGridFun) (m : G.Cell) :
    (G.mulCellCoeff k v).val m = k m • v.val m := rfl

theorem inner_mulCellCoeff_comm (k : G.Cell → ℝ) (u v : G.VecGridFun) :
    ⟪G.mulCellCoeff k u, v⟫ = ⟪u, G.mulCellCoeff k v⟫ := by
  simp only [VecGridFun.inner_eq, innerStarVec_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [mulCellCoeff_apply, real_inner_smul_left, real_inner_smul_right]

theorem inner_mulCellCoeff_self_nonneg {k : G.Cell → ℝ} (hk : ∀ m, 0 ≤ k m) (v : G.VecGridFun) :
    0 ≤ ⟪G.mulCellCoeff k v, v⟫ := by
  simp only [VecGridFun.inner_eq, innerStarVec_def]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  simp only [mulCellCoeff_apply, real_inner_smul_left]
  exact mul_nonneg (mul_nonneg (hk m) real_inner_self_nonneg) (G.areaStar_pos m).le

/-- Nodewise scalar coefficient multiplication $y(x) \mapsto c(x) y(x)$ on $H(\omega)$. -/
def mulNodeCoeff (c : G.Node → ℝ) : G.ScalarGridFun →ₗ[ℝ] G.ScalarGridFun where
  toFun y := { val := fun x ↦ c x * y.val x }
  map_add' y z := by
    ext x
    simp [mul_add]
  map_smul' r y := by
    ext x
    simp only [ScalarGridFun.val_smul, RingHom.id_apply]
    ring

@[simp]
theorem mulNodeCoeff_apply (c : G.Node → ℝ) (y : G.ScalarGridFun) (x : G.Node) :
    (G.mulNodeCoeff c y).val x = c x * y.val x := rfl

theorem inner_mulNodeCoeff_comm (c : G.Node → ℝ) (y w : G.ScalarGridFun) :
    ⟪G.mulNodeCoeff c y, w⟫ = ⟪y, G.mulNodeCoeff c w⟫ := by
  simp only [ScalarGridFun.inner_eq, innerOmega_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mulNodeCoeff_apply]
  ring

theorem inner_mulNodeCoeff_self_nonneg {c : G.Node → ℝ} (hc : ∀ x, 0 ≤ c x)
    (y : G.ScalarGridFun) : 0 ≤ ⟪G.mulNodeCoeff c y, y⟫ := by
  simp only [ScalarGridFun.inner_eq, innerOmega_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  simp only [mulNodeCoeff_apply]
  have h1 : 0 ≤ c x * y.val x * y.val x := by
    rw [mul_assoc]
    exact mul_nonneg (hc x) (mul_self_nonneg (y.val x))
  exact mul_nonneg h1 (G.weight_pos x).le

theorem inner_mulNodeCoeff_self_ge {c : G.Node → ℝ} {c0 : ℝ} (hc : ∀ x, c0 ≤ c x)
    (y : G.ScalarGridFun) : c0 * ⟪y, y⟫ ≤ ⟪G.mulNodeCoeff c y, y⟫ := by
  simp only [ScalarGridFun.inner_eq, innerOmega_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simp only [mulNodeCoeff_apply]
  have hw : 0 ≤ y.val x * y.val x * G.weight x :=
    mul_nonneg (mul_self_nonneg (y.val x)) (G.weight_pos x).le
  calc c0 * (y.val x * y.val x * G.weight x)
      ≤ c x * (y.val x * y.val x * G.weight x) := mul_le_mul_of_nonneg_right (hc x) hw
    _ = c x * y.val x * y.val x * G.weight x := by ring

theorem inner_mulCellCoeff_self_ge {c : G.Cell → ℝ} {c0 : ℝ} (hc : ∀ m, c0 ≤ c m)
    (v : G.VecGridFun) : c0 * ⟪v, v⟫ ≤ ⟪G.mulCellCoeff c v, v⟫ := by
  simp only [VecGridFun.inner_eq, innerStarVec_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  simp only [mulCellCoeff_apply, real_inner_smul_left]
  have hw : 0 ≤ ⟪v.val m, v.val m⟫ * G.areaStar m :=
    mul_nonneg real_inner_self_nonneg (G.areaStar_pos m).le
  calc c0 * (⟪v.val m, v.val m⟫ * G.areaStar m)
      ≤ c m * (⟪v.val m, v.val m⟫ * G.areaStar m) := mul_le_mul_of_nonneg_right (hc m) hw
    _ = c m * ⟪v.val m, v.val m⟫ * G.areaStar m := by ring

/-! ### 1. Scalar Elliptic Dirichlet BVP Operator (Eqs. 15--19) -/

/-- Discrete elliptic Dirichlet operator
$A_1 y = -\mathrm{div}_h(k\,\mathrm{grad}_h y) + c\,y$ on $H_0(\omega)$ (Eqs. 15--19). -/
def ellipticDirichletOp (k : G.Cell → ℝ) (c : G.Node → ℝ) : G.H0Omega →ₗ[ℝ] G.H0Omega :=
  G.restrictInteriorNode.comp
    ((-(G.divH.comp ((G.mulCellCoeff k).comp G.gradH)) + G.mulNodeCoeff c).comp
      G.H0Omega.subtype)

/-- Energy identity for $A_1 = -\mathrm{div}_h(k\,\mathrm{grad}_h) + c$:
$(A_1 y, w) = (k\,\mathrm{grad}_h y, \mathrm{grad}_h w)_* + (c\,y, w)$ on $H_0(\omega)$. -/
theorem inner_ellipticDirichletOp (k : G.Cell → ℝ) (c : G.Node → ℝ) (y w : G.H0Omega) :
    ⟪G.ellipticDirichletOp k c y, w⟫ =
      ⟪G.mulCellCoeff k (G.gradH (y : G.ScalarGridFun)),
        G.gradH (w : G.ScalarGridFun)⟫ +
      ⟪G.mulNodeCoeff c (y : G.ScalarGridFun), (w : G.ScalarGridFun)⟫ := by
  dsimp only [ellipticDirichletOp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
    Submodule.subtype_apply]
  rw [G.inner_restrictInteriorNode_eq]
  change ⟪-(G.divH (G.mulCellCoeff k (G.gradH (y : G.ScalarGridFun)))) +
      G.mulNodeCoeff c (y : G.ScalarGridFun), (w : G.ScalarGridFun)⟫ = _
  rw [inner_add_left, inner_neg_left,
    real_inner_comm (w : G.ScalarGridFun)
      (G.divH (G.mulCellCoeff k (G.gradH (y : G.ScalarGridFun)))),
    real_inner_comm (G.gradH (w : G.ScalarGridFun))
      (G.mulCellCoeff k (G.gradH (y : G.ScalarGridFun)))]
  have hsbp := G.inner_gradH_add_inner_divH (w : G.ScalarGridFun)
    (G.mulCellCoeff k (G.gradH (y : G.ScalarGridFun)))
  linarith

/-- Self-adjointness $A_1 = A_1^*$ of the discrete elliptic Dirichlet operator (Eq. 19). -/
theorem isSymmetric_ellipticDirichletOp (k : G.Cell → ℝ) (c : G.Node → ℝ) :
    (G.ellipticDirichletOp k c).IsSymmetric := by
  intro y w
  rw [G.inner_ellipticDirichletOp k c y w,
    real_inner_comm ((G.ellipticDirichletOp k c) w) y,
    G.inner_ellipticDirichletOp k c w y,
    G.inner_mulCellCoeff_comm k, G.inner_mulNodeCoeff_comm c,
    real_inner_comm (G.mulCellCoeff k (G.gradH (w : G.ScalarGridFun)))
      (G.gradH (y : G.ScalarGridFun)),
    real_inner_comm (G.mulNodeCoeff c (w : G.ScalarGridFun)) (y : G.ScalarGridFun)]

/-- Coercivity $(A_1 y, y) \ge c_0 \|y\|^2$ when $k \ge 0$ and $c \ge c_0$. -/
theorem ellipticDirichletOp_coercive {k : G.Cell → ℝ} {c : G.Node → ℝ} {c0 : ℝ}
    (hk : ∀ m, 0 ≤ k m) (hc : ∀ x, c0 ≤ c x) (y : G.H0Omega) :
    c0 * ⟪y, y⟫ ≤ ⟪G.ellipticDirichletOp k c y, y⟫ := by
  rw [G.inner_ellipticDirichletOp]
  have h1 := G.inner_mulCellCoeff_self_nonneg hk (G.gradH (y : G.ScalarGridFun))
  have h2 := G.inner_mulNodeCoeff_self_ge hc (y : G.ScalarGridFun)
  change c0 * ⟪(y : G.ScalarGridFun), (y : G.ScalarGridFun)⟫ ≤ _
  linarith

/-- Strict positive definiteness $A_1 > 0$ on $H_0(\omega)$ when $k \ge 0$ and $c \ge c_0 > 0$
(Eq. 19). -/
theorem ellipticDirichletOp_posDef {k : G.Cell → ℝ} {c : G.Node → ℝ} {c0 : ℝ}
    (hk : ∀ m, 0 ≤ k m) (hc0 : 0 < c0) (hc : ∀ x, c0 ≤ c x)
    {y : G.H0Omega} (hy : y ≠ 0) :
    0 < ⟪G.ellipticDirichletOp k c y, y⟫ := by
  have hy_pos : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have hcoerc := G.ellipticDirichletOp_coercive hk hc y
  nlinarith

/-- Unique solvability (`Function.Bijective`) of $A_1 y = \varphi$ on $H_0(\omega)$. -/
theorem ellipticDirichletOp_bijective {k : G.Cell → ℝ} {c : G.Node → ℝ} {c0 : ℝ}
    (hk : ∀ m, 0 ≤ k m) (hc0 : 0 < c0) (hc : ∀ x, c0 ≤ c x) :
    Function.Bijective (G.ellipticDirichletOp k c) := by
  have hinj : Function.Injective (G.ellipticDirichletOp k c) := by
    intro y z hyz
    rw [← sub_eq_zero] at hyz ⊢
    rw [← map_sub] at hyz
    by_contra hne
    have hpos := G.ellipticDirichletOp_posDef hk hc0 hc hne
    rw [hyz, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-! ### 2. Vector Div--Grad Normal-Boundary BVP Operator (Eqs. 20--22) -/

/-- Discrete vector div-grad operator
$A_2 \mathbf{y} = -\mathrm{grad}_h(k\,\mathrm{div}_h \mathbf{y}) + c\,\mathbf{y}$ on
$\mathbf{H}_n(\omega^*)$ (Eqs. 20--22). -/
def gradDivNormalOp (k : G.Node → ℝ) (c : G.Cell → ℝ) : G.HnStar →ₗ[ℝ] G.HnStar :=
  G.projectHnStar.comp
    ((-(G.gradH.comp ((G.mulNodeCoeff k).comp G.divH)) + G.mulCellCoeff c).comp
      G.HnStar.subtype)

/-- Energy identity for $A_2 = -\mathrm{grad}_h(k\,\mathrm{div}_h) + c$:
$(A_2 \mathbf{y}, \mathbf{w})_* = (k\,\mathrm{div}_h \mathbf{y}, \mathrm{div}_h \mathbf{w}) +
(c\,\mathbf{y}, \mathbf{w})_*$ on $\mathbf{H}_n(\omega^*)$. -/
theorem inner_gradDivNormalOp (k : G.Node → ℝ) (c : G.Cell → ℝ) (y w : G.HnStar) :
    ⟪G.gradDivNormalOp k c y, w⟫ =
      ⟪G.mulNodeCoeff k (G.divH (y : G.VecGridFun)), G.divH (w : G.VecGridFun)⟫ +
      ⟪G.mulCellCoeff c (y : G.VecGridFun), (w : G.VecGridFun)⟫ := by
  dsimp only [gradDivNormalOp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
    Submodule.subtype_apply]
  rw [G.inner_projectHnStar_eq]
  change ⟪-(G.gradH (G.mulNodeCoeff k (G.divH (y : G.VecGridFun)))) +
      G.mulCellCoeff c (y : G.VecGridFun), (w : G.VecGridFun)⟫ = _
  rw [inner_add_left, inner_neg_left]
  have hsbp := G.inner_gradH_add_inner_divH
    (G.mulNodeCoeff k (G.divH (y : G.VecGridFun))) (w : G.VecGridFun)
  linarith

/-- Self-adjointness $A_2 = A_2^*$ of the discrete vector div-grad operator (Eq. 22). -/
theorem isSymmetric_gradDivNormalOp (k : G.Node → ℝ) (c : G.Cell → ℝ) :
    (G.gradDivNormalOp k c).IsSymmetric := by
  intro y w
  rw [G.inner_gradDivNormalOp k c y w,
    real_inner_comm ((G.gradDivNormalOp k c) w) y,
    G.inner_gradDivNormalOp k c w y,
    G.inner_mulNodeCoeff_comm k, G.inner_mulCellCoeff_comm c,
    real_inner_comm (G.mulNodeCoeff k (G.divH (w : G.VecGridFun)))
      (G.divH (y : G.VecGridFun)),
    real_inner_comm (G.mulCellCoeff c (w : G.VecGridFun)) (y : G.VecGridFun)]

/-- Coercivity $(A_2 \mathbf{y}, \mathbf{y})_* \ge c_0 \|\mathbf{y}\|_*^2$ when $k \ge 0$ and
$c \ge c_0$. -/
theorem gradDivNormalOp_coercive {k : G.Node → ℝ} {c : G.Cell → ℝ} {c0 : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hc : ∀ m, c0 ≤ c m) (y : G.HnStar) :
    c0 * ⟪y, y⟫ ≤ ⟪G.gradDivNormalOp k c y, y⟫ := by
  rw [G.inner_gradDivNormalOp]
  have h1 := G.inner_mulNodeCoeff_self_nonneg hk (G.divH (y : G.VecGridFun))
  have h2 := G.inner_mulCellCoeff_self_ge hc (y : G.VecGridFun)
  change c0 * ⟪(y : G.VecGridFun), (y : G.VecGridFun)⟫ ≤ _
  linarith

/-- Strict positive definiteness $A_2 > 0$ on $\mathbf{H}_n(\omega^*)$ when $k \ge 0$ and
$c \ge c_0 > 0$ (Eq. 22). -/
theorem gradDivNormalOp_posDef {k : G.Node → ℝ} {c : G.Cell → ℝ} {c0 : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hc0 : 0 < c0) (hc : ∀ m, c0 ≤ c m)
    {y : G.HnStar} (hy : y ≠ 0) :
    0 < ⟪G.gradDivNormalOp k c y, y⟫ := by
  have hy_pos : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have hcoerc := G.gradDivNormalOp_coercive hk hc y
  nlinarith

/-- Unique solvability (`Function.Bijective`) of $A_2 \mathbf{y} = \boldsymbol{\varphi}$ on
$\mathbf{H}_n(\omega^*)$. -/
theorem gradDivNormalOp_bijective {k : G.Node → ℝ} {c : G.Cell → ℝ} {c0 : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hc0 : 0 < c0) (hc : ∀ m, c0 ≤ c m) :
    Function.Bijective (G.gradDivNormalOp k c) := by
  have hinj : Function.Injective (G.gradDivNormalOp k c) := by
    intro y z hyz
    rw [← sub_eq_zero] at hyz ⊢
    rw [← map_sub] at hyz
    by_contra hne
    have hpos := G.gradDivNormalOp_posDef hk hc0 hc hne
    rw [hyz, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-! ### 3a. Scalar Out-of-Plane Rot--Rot Dirichlet BVP Operator (Eqs. 25--26) -/

/-- Discrete scalar rot-rot operator
$A_{3a} y = \mathrm{rot2D}_h^{\mathrm{vec}}(k\,\mathrm{rot2D}_h y) + c\,y$ on $H_0(\omega)$
(Eqs. 25--26). -/
def rotRotScalarOp (k : G.Cell → ℝ) (c : G.Node → ℝ) : G.H0Omega →ₗ[ℝ] G.H0Omega :=
  G.restrictInteriorNode.comp
    ((G.rot2DHVec.comp ((G.mulCellCoeff k).comp G.rot2DH) + G.mulNodeCoeff c).comp
      G.H0Omega.subtype)

/-- Energy identity for $A_{3a} = \mathrm{rot2D}_h^{\mathrm{vec}}(k\,\mathrm{rot2D}_h) + c$:
$(A_{3a} y, w) = (k\,\mathrm{rot2D}_h y, \mathrm{rot2D}_h w)_* + (c\,y, w)$ on $H_0(\omega)$. -/
theorem inner_rotRotScalarOp (k : G.Cell → ℝ) (c : G.Node → ℝ) (y w : G.H0Omega) :
    ⟪G.rotRotScalarOp k c y, w⟫ =
      ⟪G.mulCellCoeff k (G.rot2DH (y : G.ScalarGridFun)),
        G.rot2DH (w : G.ScalarGridFun)⟫ +
      ⟪G.mulNodeCoeff c (y : G.ScalarGridFun), (w : G.ScalarGridFun)⟫ := by
  dsimp only [rotRotScalarOp, LinearMap.comp_apply, LinearMap.add_apply, Submodule.subtype_apply]
  rw [G.inner_restrictInteriorNode_eq]
  change ⟪G.rot2DHVec (G.mulCellCoeff k (G.rot2DH (y : G.ScalarGridFun))) +
      G.mulNodeCoeff c (y : G.ScalarGridFun), (w : G.ScalarGridFun)⟫ = _
  rw [inner_add_left,
    real_inner_comm (w : G.ScalarGridFun)
      (G.rot2DHVec (G.mulCellCoeff k (G.rot2DH (y : G.ScalarGridFun)))),
    real_inner_comm (G.rot2DH (w : G.ScalarGridFun))
      (G.mulCellCoeff k (G.rot2DH (y : G.ScalarGridFun)))]
  have hsbp := G.inner_rot2DH_sub_inner_rot2DHVec (w : G.ScalarGridFun)
    (G.mulCellCoeff k (G.rot2DH (y : G.ScalarGridFun)))
  linarith

/-- Self-adjointness $A_{3a} = A_{3a}^*$ of the discrete scalar rot-rot operator
(`mvd-2d.tex:449-453`). -/
theorem isSymmetric_rotRotScalarOp (k : G.Cell → ℝ) (c : G.Node → ℝ) :
    (G.rotRotScalarOp k c).IsSymmetric := by
  intro y w
  rw [G.inner_rotRotScalarOp k c y w,
    real_inner_comm ((G.rotRotScalarOp k c) w) y,
    G.inner_rotRotScalarOp k c w y,
    G.inner_mulCellCoeff_comm k, G.inner_mulNodeCoeff_comm c,
    real_inner_comm (G.mulCellCoeff k (G.rot2DH (w : G.ScalarGridFun)))
      (G.rot2DH (y : G.ScalarGridFun)),
    real_inner_comm (G.mulNodeCoeff c (w : G.ScalarGridFun)) (y : G.ScalarGridFun)]

/-- Coercivity $(A_{3a} y, y) \ge c_0 \|y\|^2$ when $k \ge 0$ and $c \ge c_0$. -/
theorem rotRotScalarOp_coercive {k : G.Cell → ℝ} {c : G.Node → ℝ} {c0 : ℝ}
    (hk : ∀ m, 0 ≤ k m) (hc : ∀ x, c0 ≤ c x) (y : G.H0Omega) :
    c0 * ⟪y, y⟫ ≤ ⟪G.rotRotScalarOp k c y, y⟫ := by
  rw [G.inner_rotRotScalarOp]
  have h1 := G.inner_mulCellCoeff_self_nonneg hk (G.rot2DH (y : G.ScalarGridFun))
  have h2 := G.inner_mulNodeCoeff_self_ge hc (y : G.ScalarGridFun)
  change c0 * ⟪(y : G.ScalarGridFun), (y : G.ScalarGridFun)⟫ ≤ _
  linarith

/-- Strict positive definiteness $A_{3a} > 0$ on $H_0(\omega)$ when $k \ge 0$ and
$c \ge c_0 > 0$. -/
theorem rotRotScalarOp_posDef {k : G.Cell → ℝ} {c : G.Node → ℝ} {c0 : ℝ}
    (hk : ∀ m, 0 ≤ k m) (hc0 : 0 < c0) (hc : ∀ x, c0 ≤ c x)
    {y : G.H0Omega} (hy : y ≠ 0) :
    0 < ⟪G.rotRotScalarOp k c y, y⟫ := by
  have hy_pos : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have hcoerc := G.rotRotScalarOp_coercive hk hc y
  nlinarith

/-- Unique solvability (`Function.Bijective`) of $A_{3a} y = \varphi$ on $H_0(\omega)$. -/
theorem rotRotScalarOp_bijective {k : G.Cell → ℝ} {c : G.Node → ℝ} {c0 : ℝ}
    (hk : ∀ m, 0 ≤ k m) (hc0 : 0 < c0) (hc : ∀ x, c0 ≤ c x) :
    Function.Bijective (G.rotRotScalarOp k c) := by
  have hinj : Function.Injective (G.rotRotScalarOp k c) := by
    intro y z hyz
    rw [← sub_eq_zero] at hyz ⊢
    rw [← map_sub] at hyz
    by_contra hne
    have hpos := G.rotRotScalarOp_posDef hk hc0 hc hne
    rw [hyz, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-! ### 3b. In-Plane Vector Rot--Rot Tangential-Boundary BVP Operator (Eq. 27) -/

/-- Discrete in-plane vector rot-rot operator
$A_{3b} \mathbf{y} =
\mathrm{rot2D}_h(k\,\mathrm{rot2D}_h^{\mathrm{vec}} \mathbf{y}) + c\,\mathbf{y}$
on $\mathbf{H}_\tau(\omega^*)$ (Eq. 27, `mvd-2d.tex:460-469`). -/
def rotRotVecOp (k : G.Node → ℝ) (c : G.Cell → ℝ) : G.HtauStar →ₗ[ℝ] G.HtauStar :=
  G.projectHtauStar.comp
    ((G.rot2DH.comp ((G.mulNodeCoeff k).comp G.rot2DHVec) + G.mulCellCoeff c).comp
      G.HtauStar.subtype)

/-- Energy identity for $A_{3b} = \mathrm{rot2D}_h(k\,\mathrm{rot2D}_h^{\mathrm{vec}}) + c$:
$(A_{3b} \mathbf{y}, \mathbf{w})_* =
(k\,\mathrm{rot2D}_h^{\mathrm{vec}} \mathbf{y}, \mathrm{rot2D}_h^{\mathrm{vec}} \mathbf{w}) +
(c\,\mathbf{y}, \mathbf{w})_*$ on $\mathbf{H}_\tau(\omega^*)$. -/
theorem inner_rotRotVecOp (k : G.Node → ℝ) (c : G.Cell → ℝ) (y w : G.HtauStar) :
    ⟪G.rotRotVecOp k c y, w⟫ =
      ⟪G.mulNodeCoeff k (G.rot2DHVec (y : G.VecGridFun)),
        G.rot2DHVec (w : G.VecGridFun)⟫ +
      ⟪G.mulCellCoeff c (y : G.VecGridFun), (w : G.VecGridFun)⟫ := by
  dsimp only [rotRotVecOp, LinearMap.comp_apply, LinearMap.add_apply, Submodule.subtype_apply]
  rw [G.inner_projectHtauStar_eq]
  change ⟪G.rot2DH (G.mulNodeCoeff k (G.rot2DHVec (y : G.VecGridFun))) +
      G.mulCellCoeff c (y : G.VecGridFun), (w : G.VecGridFun)⟫ = _
  rw [inner_add_left]
  have hsbp := G.inner_rot2DH_sub_inner_rot2DHVec
    (G.mulNodeCoeff k (G.rot2DHVec (y : G.VecGridFun))) (w : G.VecGridFun)
  linarith

/-- Self-adjointness $A_{3b} = A_{3b}^*$ of the discrete vector rot-rot operator (Eq. 22). -/
theorem isSymmetric_rotRotVecOp (k : G.Node → ℝ) (c : G.Cell → ℝ) :
    (G.rotRotVecOp k c).IsSymmetric := by
  intro y w
  rw [G.inner_rotRotVecOp k c y w,
    real_inner_comm ((G.rotRotVecOp k c) w) y,
    G.inner_rotRotVecOp k c w y,
    G.inner_mulNodeCoeff_comm k, G.inner_mulCellCoeff_comm c,
    real_inner_comm (G.mulNodeCoeff k (G.rot2DHVec (w : G.VecGridFun)))
      (G.rot2DHVec (y : G.VecGridFun)),
    real_inner_comm (G.mulCellCoeff c (w : G.VecGridFun)) (y : G.VecGridFun)]

/-- Coercivity $(A_{3b} \mathbf{y}, \mathbf{y})_* \ge c_0 \|\mathbf{y}\|_*^2$ when $k \ge 0$ and
$c \ge c_0$. -/
theorem rotRotVecOp_coercive {k : G.Node → ℝ} {c : G.Cell → ℝ} {c0 : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hc : ∀ m, c0 ≤ c m) (y : G.HtauStar) :
    c0 * ⟪y, y⟫ ≤ ⟪G.rotRotVecOp k c y, y⟫ := by
  rw [G.inner_rotRotVecOp]
  have h1 := G.inner_mulNodeCoeff_self_nonneg hk (G.rot2DHVec (y : G.VecGridFun))
  have h2 := G.inner_mulCellCoeff_self_ge hc (y : G.VecGridFun)
  change c0 * ⟪(y : G.VecGridFun), (y : G.VecGridFun)⟫ ≤ _
  linarith

/-- Strict positive definiteness $A_{3b} > 0$ on $\mathbf{H}_\tau(\omega^*)$ when $k \ge 0$ and
$c \ge c_0 > 0$ (Eq. 22). -/
theorem rotRotVecOp_posDef {k : G.Node → ℝ} {c : G.Cell → ℝ} {c0 : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hc0 : 0 < c0) (hc : ∀ m, c0 ≤ c m)
    {y : G.HtauStar} (hy : y ≠ 0) :
    0 < ⟪G.rotRotVecOp k c y, y⟫ := by
  have hy_pos : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have hcoerc := G.rotRotVecOp_coercive hk hc y
  nlinarith

/-- Unique solvability (`Function.Bijective`) of $A_{3b} \mathbf{y} = \boldsymbol{\varphi}$ on
$\mathbf{H}_\tau(\omega^*)$. -/
theorem rotRotVecOp_bijective {k : G.Node → ℝ} {c : G.Cell → ℝ} {c0 : ℝ}
    (hk : ∀ x, 0 ≤ k x) (hc0 : 0 < c0) (hc : ∀ m, c0 ≤ c m) :
    Function.Bijective (G.rotRotVecOp k c) := by
  have hinj : Function.Injective (G.rotRotVecOp k c) := by
    intro y z hyz
    rw [← sub_eq_zero] at hyz ⊢
    rw [← map_sub] at hyz
    by_contra hne
    have hpos := G.rotRotVecOp_posDef hk hc0 hc hne
    rw [hyz, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end BoundarySpaces

end MergedVoronoiDelaunayGrid

end Papers.arxiv_2409_16151
