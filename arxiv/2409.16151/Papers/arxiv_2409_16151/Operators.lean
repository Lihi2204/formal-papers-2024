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

public import Papers.arxiv_2409_16151.Grid

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Discrete Vector Analysis Operators on Merged Voronoi--Delaunay Grids

Formalizes Section 3 (`mvd-2d.tex:206-360`) of Petr N. Vabishchevich, *Operator-difference
approximations on two-dimensional merged Voronoi-Delaunay grids* (`arXiv:2409.16151`):

* The two-dimensional $90^\circ$ counterclockwise rotation operator `rot90` and its action on the
  local cell basis $(e_m^{(1)}, e_m^{(2)})$.
* The discrete gradient operator $\mathrm{grad}_h : H(\omega) \to \mathbf{H}(\omega^*)$
  (Eqs. 1--2) and its trapezoidal boundary quadrature identity (Eq. 4).
* The discrete divergence operator $\mathrm{div}_h : \mathbf{H}(\omega^*) \to H(\omega)$
  (Eqs. 5--7) normalized by the true control volume area $S_{\mathrm{cv}}(x) = 2 S(x)$,
  its three-face triangular Voronoi specialization (Eq. 7), and the verbatim $1/S(x)$ variant
  `divHRaw` ($\mathrm{div}_h^{\mathrm{raw}} = 2\,\mathrm{div}_h$).
* The discrete planar rotor operators $\mathrm{rot2D}_h : H(\omega) \to \mathbf{H}(\omega^*)$
  (Eqs. 10--11) and $\mathrm{rot2D}_h^{\mathrm{vec}} : \mathbf{H}(\omega^*) \to H(\omega)$
  (Eqs. 12--14), together with their rotational duality $\mathrm{rot2D}_h y = -J\,\mathrm{grad}_h y$
  and $\mathrm{rot2D}_h^{\mathrm{vec}} \mathbf{v} = \mathrm{div}_h(-J\mathbf{v})$.
* Discrete summation-by-parts / integration-by-parts identities for
  $(\mathrm{grad}_h, \mathrm{div}_h)$ and $(\mathrm{rot2D}_h, \mathrm{rot2D}_h^{\mathrm{vec}})$.

## Main declarations

* `Papers.arxiv_2409_16151.rot90`, `Papers.arxiv_2409_16151.negRot90Vec`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.gradH`,
  `MergedVoronoiDelaunayGrid.trapezoidalBoundaryGrad`,
  `MergedVoronoiDelaunayGrid.trapezoidalBoundaryGrad_eq_gradH`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.cellBoundaryFlux`,
  `MergedVoronoiDelaunayGrid.divH`, `MergedVoronoiDelaunayGrid.divHRaw`,
  `MergedVoronoiDelaunayGrid.divHRaw_apply`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.rot2DH`,
  `MergedVoronoiDelaunayGrid.rot2DHVec`,
  `MergedVoronoiDelaunayGrid.rot2DH_eq_neg_rot90_gradH`,
  `MergedVoronoiDelaunayGrid.rot2DHVec_eq_divH_neg_rot90`
* `Papers.arxiv_2409_16151.MergedVoronoiDelaunayGrid.inner_gradH_add_inner_divH`,
  `MergedVoronoiDelaunayGrid.inner_gradH_add_half_inner_divHRaw`,
  `MergedVoronoiDelaunayGrid.inner_rot2DH_sub_inner_rot2DHVec`

## Source correspondence

* Section 3 (`mvd-2d.tex:206-360`): Eqs. (1)--(2) (`gradH`), Eq. (4)
  (`trapezoidalBoundaryGrad_eq_gradH`), Eqs. (5)--(7) (`divH`, `divH_inr_of_three_faces`),
  Eqs. (10)--(11) (`rot2DH`), Eqs. (12)--(14) (`rot2DHVec`, `rot2DHVec_inr_of_three_faces`),
  and Section 4 (`mvd-2d.tex:390, 451`) (`inner_gradH_add_inner_divH`,
  `inner_rot2DH_sub_inner_rot2DHVec`).

## Formalization Notes

See `README.md#formalization-notes` regarding the control-volume factor $S(x) = \frac{1}{2}
S^{D,V}(x)$ in Eqs. (6)--(7) and (14), formalized via `divHRaw_apply` and
`inner_gradH_add_half_inner_divHRaw`.
-/

@[expose] public section

noncomputable section

open Finset Module Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_16151

/-- Counterclockwise $90^\circ$ rotation $J(x_1, x_2) = (-x_2, x_1)$ on $\mathbb{R}^2$. -/
def rot90 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

@[simp]
theorem rot90_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90 x 0 = -x 1 := rfl

@[simp]
theorem rot90_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90 x 1 = x 0 := rfl

@[simp]
theorem rot90_rot90 (x : EuclideanSpace ℝ (Fin 2)) : rot90 (rot90 x) = -x := by
  ext i
  fin_cases i <;> simp

theorem inner_rot90_self (x : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 x, x⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    rot90_apply_zero, rot90_apply_one, star_trivial]
  ring

theorem inner_rot90_rot90 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 u, rot90 v⟫ = ⟪u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    rot90_apply_zero, rot90_apply_one, star_trivial]
  ring

theorem inner_rot90_left (u v : EuclideanSpace ℝ (Fin 2)) : ⟪rot90 u, v⟫ = -⟪u, rot90 v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    rot90_apply_zero, rot90_apply_one, star_trivial]
  ring

theorem inner_neg_rot90_left (u v : EuclideanSpace ℝ (Fin 2)) : ⟪-rot90 u, v⟫ = ⟪u, rot90 v⟫ := by
  rw [inner_neg_left, inner_rot90_left, neg_neg]

namespace MergedVoronoiDelaunayGrid

section Operators

variable (G : MergedVoronoiDelaunayGrid)

/-- In the positively oriented orthonormal cell frame $(e_m^{(1)}, e_m^{(2)})$,
$J(e_m^{(1)}) = e_m^{(2)}$. -/
theorem rot90_unitV (m : G.Cell) : rot90 (G.unitV m) = G.unitD m := by
  have h1 : ⟪rot90 (G.unitV m), G.unitV m⟫ = 0 := inner_rot90_self (G.unitV m)
  have hpos : 0 < ⟪rot90 (G.unitV m), G.unitD m⟫ := by
    have hdet := G.unitV_unitD_det_pos m
    have heq : ⟪rot90 (G.unitV m), G.unitD m⟫ =
        (G.unitV m) 0 * (G.unitD m) 1 - (G.unitV m) 1 * (G.unitD m) 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        rot90_apply_zero, rot90_apply_one, star_trivial]
      ring
    rwa [heq]
  have hnorm : ⟪rot90 (G.unitV m), rot90 (G.unitV m)⟫ = 1 := by
    rw [inner_rot90_rot90, G.inner_unitV_self]
  have hdecomp := G.vec_eq_inner_unitV_add_unitD m (rot90 (G.unitV m))
  rw [h1, zero_smul, zero_add] at hdecomp
  have hsq : ⟪rot90 (G.unitV m), G.unitD m⟫ ^ 2 = 1 := by
    calc ⟪rot90 (G.unitV m), G.unitD m⟫ ^ 2
        = ⟪⟪rot90 (G.unitV m), G.unitD m⟫ • G.unitD m,
            ⟪rot90 (G.unitV m), G.unitD m⟫ • G.unitD m⟫ := by
          rw [real_inner_smul_left, real_inner_smul_right, G.inner_unitD_self]
          ring
      _ = ⟪rot90 (G.unitV m), rot90 (G.unitV m)⟫ := by rw [← hdecomp]
      _ = 1 := hnorm
  have hcoeff : ⟪rot90 (G.unitV m), G.unitD m⟫ = 1 := by
    rcases sq_eq_one_iff.1 hsq with h | h
    · exact h
    · linarith
  rw [hcoeff, one_smul] at hdecomp
  exact hdecomp

/-- In the positively oriented orthonormal cell frame $(e_m^{(1)}, e_m^{(2)})$,
$J(e_m^{(2)}) = -e_m^{(1)}$. -/
theorem rot90_unitD (m : G.Cell) : rot90 (G.unitD m) = -G.unitV m := by
  rw [← G.rot90_unitV m, rot90_rot90]

/-! ### Discrete Gradient Operator $\mathrm{grad}_h$ (Eqs. 1--4) -/

/-- Discrete gradient operator $\mathrm{grad}_h : H(\omega) \to \mathbf{H}(\omega^*)$
(Eqs. 1--2):
$$(\mathrm{grad}_h y)(x_m^*) = \frac{y(x_{j^+}^V) - y(x_j^V)}{|x_{j^+}^V - x_j^V|} e_m^{(1)}
  + \frac{y(x_{i^+}^D) - y(x_i^D)}{|x_{i^+}^D - x_i^D|} e_m^{(2)}.$$ -/
def gradH : G.ScalarGridFun →ₗ[ℝ] G.VecGridFun where
  toFun y :=
    { val := fun m ↦
        ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m) • G.unitV m +
        ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m) • G.unitD m }
  map_add' y z := by
    refine VecGridFun.ext (funext fun m ↦ ?_)
    simp only [ScalarGridFun.val_add, VecGridFun.val_add]
    have h1 : (y.val (Sum.inr (G.vPlus m)) + z.val (Sum.inr (G.vPlus m)) -
        (y.val (Sum.inr (G.vMinus m)) + z.val (Sum.inr (G.vMinus m)))) / G.lenV m =
        (y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m +
        (z.val (Sum.inr (G.vPlus m)) - z.val (Sum.inr (G.vMinus m))) / G.lenV m := by ring
    have h2 : (y.val (Sum.inl (G.dPlus m)) + z.val (Sum.inl (G.dPlus m)) -
        (y.val (Sum.inl (G.dMinus m)) + z.val (Sum.inl (G.dMinus m)))) / G.lenD m =
        (y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m +
        (z.val (Sum.inl (G.dPlus m)) - z.val (Sum.inl (G.dMinus m))) / G.lenD m := by ring
    rw [h1, h2, add_smul, add_smul]
    module
  map_smul' c y := by
    refine VecGridFun.ext (funext fun m ↦ ?_)
    simp only [ScalarGridFun.val_smul, VecGridFun.val_smul, RingHom.id_apply]
    have h1 : (c * y.val (Sum.inr (G.vPlus m)) - c * y.val (Sum.inr (G.vMinus m))) / G.lenV m =
        c * ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m) := by ring
    have h2 : (c * y.val (Sum.inl (G.dPlus m)) - c * y.val (Sum.inl (G.dMinus m))) / G.lenD m =
        c * ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m) := by ring
    rw [h1, h2, smul_add, mul_smul, mul_smul]

@[simp]
theorem gradH_apply (y : G.ScalarGridFun) (m : G.Cell) :
    (G.gradH y).val m =
      ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m) • G.unitV m +
      ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m) • G.unitD m :=
  rfl

theorem inner_gradH_unitV (y : G.ScalarGridFun) (m : G.Cell) :
    ⟪(G.gradH y).val m, G.unitV m⟫ =
      (y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m := by
  rw [gradH_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    G.inner_unitV_self, G.inner_unitD_unitV]
  ring

theorem inner_gradH_unitD (y : G.ScalarGridFun) (m : G.Cell) :
    ⟪(G.gradH y).val m, G.unitD m⟫ =
      (y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m := by
  rw [gradH_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    G.inner_unitV_unitD, G.inner_unitD_self]
  ring

/-- Trapezoidal contour quadrature $\frac{1}{S^*(x_m^*)} \int_{\partial\Omega_m} \widetilde{y}\,
\mathbf{n}\,ds$ around the counterclockwise boundary $(v^+(m), d^+(m), v^-(m), d^-(m))$ of the
orthodiagonal cell $\Omega_m$ (Eq. 4). -/
def trapezoidalBoundaryGrad (y : G.ScalarGridFun) (m : G.Cell) : EuclideanSpace ℝ (Fin 2) :=
  let xvP := G.posV (G.vPlus m)
  let xvM := G.posV (G.vMinus m)
  let xdP := G.posD (G.dPlus m)
  let xdM := G.posD (G.dMinus m)
  let yvP := y.val (Sum.inr (G.vPlus m))
  let yvM := y.val (Sum.inr (G.vMinus m))
  let ydP := y.val (Sum.inl (G.dPlus m))
  let ydM := y.val (Sum.inl (G.dMinus m))
  (G.areaStar m)⁻¹ •
    (((yvP + ydP) / 2) • (-rot90 (xdP - xvP)) +
     ((ydP + yvM) / 2) • (-rot90 (xvM - xdP)) +
     ((yvM + ydM) / 2) • (-rot90 (xdM - xvM)) +
     ((ydM + yvP) / 2) • (-rot90 (xvP - xdM)))

/-- Trapezoidal boundary quadrature on $\partial\Omega_m$ reproduces $(\mathrm{grad}_h y)(x_m^*)$
identically (Eq. 4 $\implies$ Eq. 2). -/
theorem trapezoidalBoundaryGrad_eq_gradH (y : G.ScalarGridFun) (m : G.Cell) :
    G.trapezoidalBoundaryGrad y m = (G.gradH y).val m := by
  dsimp only [trapezoidalBoundaryGrad]
  have hrotD : -rot90 (G.diagD m) = G.lenD m • G.unitV m := by
    rw [← G.lenD_smul_unitD m, map_smul, G.rot90_unitD, smul_neg, neg_neg]
  have hrotV : -rot90 (G.diagV m) = -(G.lenV m • G.unitD m) := by
    rw [← G.lenV_smul_unitV m, map_smul, G.rot90_unitV]
  have hlin :
      ((y.val (Sum.inr (G.vPlus m)) + y.val (Sum.inl (G.dPlus m))) / 2) •
          (-rot90 (G.posD (G.dPlus m) - G.posV (G.vPlus m))) +
        ((y.val (Sum.inl (G.dPlus m)) + y.val (Sum.inr (G.vMinus m))) / 2) •
          (-rot90 (G.posV (G.vMinus m) - G.posD (G.dPlus m))) +
        ((y.val (Sum.inr (G.vMinus m)) + y.val (Sum.inl (G.dMinus m))) / 2) •
          (-rot90 (G.posD (G.dMinus m) - G.posV (G.vMinus m))) +
        ((y.val (Sum.inl (G.dMinus m)) + y.val (Sum.inr (G.vPlus m))) / 2) •
          (-rot90 (G.posV (G.vPlus m) - G.posD (G.dMinus m))) =
      ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / 2) •
          (-rot90 (G.diagD m)) -
        ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / 2) •
          (-rot90 (G.diagV m)) := by
    rw [diagD_def, diagV_def]
    simp only [map_sub]
    module
  rw [hlin, hrotD, hrotV, smul_neg, sub_neg_eq_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, G.areaStar_eq_half_lenV_mul_lenD, gradH_apply]
  congr 2
  · field_simp [(G.lenV_pos m).ne', (G.lenD_pos m).ne']
  · field_simp [(G.lenV_pos m).ne', (G.lenD_pos m).ne']

/-! ### Discrete Divergence Operator $\mathrm{div}_h$ (Eqs. 5--7) -/

/-- Net outward boundary flux $\int_{\partial\Omega_x} \widetilde{\mathbf{v}}\cdot\mathbf{n}\,ds$
for a vector grid function $\mathbf{v} \in \mathbf{H}(\omega^*)$ across all MVD cells incident to
$x \in \omega$. -/
def cellBoundaryFlux (v : G.VecGridFun) : G.Node → ℝ
  | Sum.inl i =>
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.dMinus m = i), ⟪v.val m, G.unitD m⟫ * G.lenV m) -
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.dPlus m = i), ⟪v.val m, G.unitD m⟫ * G.lenV m)
  | Sum.inr j =>
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.vMinus m = j), ⟪v.val m, G.unitV m⟫ * G.lenD m) -
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.vPlus m = j), ⟪v.val m, G.unitV m⟫ * G.lenD m)

theorem cellBoundaryFlux_inl (v : G.VecGridFun) (i : G.NodeD) :
    G.cellBoundaryFlux v (Sum.inl i) =
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.dMinus m = i), ⟪v.val m, G.unitD m⟫ * G.lenV m) -
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.dPlus m = i), ⟪v.val m, G.unitD m⟫ * G.lenV m) := rfl

theorem cellBoundaryFlux_inr (v : G.VecGridFun) (j : G.NodeV) :
    G.cellBoundaryFlux v (Sum.inr j) =
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.vMinus m = j), ⟪v.val m, G.unitV m⟫ * G.lenD m) -
      (∑ m ∈ Finset.univ.filter (fun m ↦ G.vPlus m = j), ⟪v.val m, G.unitV m⟫ * G.lenD m) := rfl

theorem cellBoundaryFlux_add (u v : G.VecGridFun) (x : G.Node) :
    G.cellBoundaryFlux (u + v) x = G.cellBoundaryFlux u x + G.cellBoundaryFlux v x := by
  cases x with
  | inl i =>
    simp only [cellBoundaryFlux_inl, VecGridFun.val_add, inner_add_left, add_mul,
      Finset.sum_add_distrib]
    ring
  | inr j =>
    simp only [cellBoundaryFlux_inr, VecGridFun.val_add, inner_add_left, add_mul,
      Finset.sum_add_distrib]
    ring

theorem cellBoundaryFlux_smul (c : ℝ) (v : G.VecGridFun) (x : G.Node) :
    G.cellBoundaryFlux (c • v) x = c * G.cellBoundaryFlux v x := by
  cases x with
  | inl i =>
    simp only [cellBoundaryFlux_inl, VecGridFun.val_smul, real_inner_smul_left, mul_assoc,
      ← Finset.mul_sum]
    ring
  | inr j =>
    simp only [cellBoundaryFlux_inr, VecGridFun.val_smul, real_inner_smul_left, mul_assoc,
      ← Finset.mul_sum]
    ring

/-- Discrete divergence operator $\mathrm{div}_h : \mathbf{H}(\omega^*) \to H(\omega)$
normalized by the physical control volume area $S_{\mathrm{cv}}(x) \in \{S^D(x), S^V(x)\}$:
$$(\mathrm{div}_h \mathbf{v})(x) = \frac{1}{S_{\mathrm{cv}}(x)}
  \int_{\partial\Omega_x} \widetilde{\mathbf{v}}\cdot\mathbf{n}\,ds.$$ -/
def divH : G.VecGridFun →ₗ[ℝ] G.ScalarGridFun where
  toFun v := { val := fun x ↦ G.cellBoundaryFlux v x / G.controlArea x }
  map_add' u v := by
    ext x
    simp only [ScalarGridFun.val_add, G.cellBoundaryFlux_add, add_div]
  map_smul' c v := by
    ext x
    simp only [ScalarGridFun.val_smul, RingHom.id_apply, G.cellBoundaryFlux_smul, mul_div_assoc]

@[simp]
theorem divH_apply (v : G.VecGridFun) (x : G.Node) :
    (G.divH v).val x = G.cellBoundaryFlux v x / G.controlArea x := rfl

/-- Raw discrete divergence $\mathrm{div}_h^{\mathrm{raw}} : \mathbf{H}(\omega^*) \to H(\omega)$
using the halved merged weight $S(x) = \frac{1}{2} S_{\mathrm{cv}}(x)$ in the denominator as written
literally in Eqs. (6)--(7). -/
def divHRaw : G.VecGridFun →ₗ[ℝ] G.ScalarGridFun where
  toFun v := { val := fun x ↦ G.cellBoundaryFlux v x / G.weight x }
  map_add' u v := by
    ext x
    simp only [ScalarGridFun.val_add, G.cellBoundaryFlux_add, add_div]
  map_smul' c v := by
    ext x
    simp only [ScalarGridFun.val_smul, RingHom.id_apply, G.cellBoundaryFlux_smul, mul_div_assoc]

@[simp]
theorem divHRaw_apply (v : G.VecGridFun) (x : G.Node) :
    (G.divHRaw v).val x = G.cellBoundaryFlux v x / G.weight x := rfl

/-- Because $S(x) = \frac{1}{2} S_{\mathrm{cv}}(x)$, the literal $1/S(x)$ divergence formula
equals twice the control-volume divergence: $\mathrm{div}_h^{\mathrm{raw}} = 2\,\mathrm{div}_h$. -/
theorem divHRaw_eq_two_mul_divH (v : G.VecGridFun) (x : G.Node) :
    (G.divHRaw v).val x = 2 * (G.divH v).val x := by
  rw [divHRaw_apply, divH_apply, G.controlArea_eq_two_mul_weight]
  field_simp [(G.weight_pos x).ne']

/-- Three-face Delaunay triangle specialization of $\mathrm{div}_h$ at a Voronoi vertex
$x_j^V \in \omega^V$ (Eq. 7): when $\Omega_j^V$ has three incident MVD cells
$m, m^+, m^-$ oriented outward ($v^-(m) = v^-(m^+) = v^-(m^-) = j$ and no cell has $v^+ = j$),
$(\mathrm{div}_h \mathbf{v})(x_j^V)$ reduces to the three-edge normal flux sum. -/
theorem divH_inr_of_three_faces (v : G.VecGridFun) (j : G.NodeV)
    (m mPlus mMinus : G.Cell) (h12 : m ≠ mPlus) (h13 : m ≠ mMinus) (h23 : mPlus ≠ mMinus)
    (hminus : Finset.univ.filter (fun c ↦ G.vMinus c = j) = {m, mPlus, mMinus})
    (hplus : Finset.univ.filter (fun c ↦ G.vPlus c = j) = ∅) :
    (G.divH v).val (Sum.inr j) =
      (⟪v.val m, G.unitV m⟫ * G.lenD m +
       ⟪v.val mPlus, G.unitV mPlus⟫ * G.lenD mPlus +
       ⟪v.val mMinus, G.unitV mMinus⟫ * G.lenD mMinus) / G.areaV j := by
  rw [divH_apply, cellBoundaryFlux_inr, controlArea_inr, hminus, hplus, Finset.sum_empty, sub_zero]
  have h1 : m ∉ ({mPlus, mMinus} : Finset G.Cell) := by simp [h12, h13]
  have h2 : mPlus ∉ ({mMinus} : Finset G.Cell) := by simp [h23]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

/-! ### Discrete Planar Rotor Operators $\mathrm{rot2D}_h$ and $\mathrm{rot2D}_h^{\mathrm{vec}}$
(Eqs. 8--14) -/

/-- Discrete scalar-to-vector planar rotor $\mathrm{rot2D}_h : H(\omega) \to \mathbf{H}(\omega^*)$
(Eqs. 10--11):
$$(\mathrm{rot2D}_h y)(x_m^*) = \frac{y(x_{i^+}^D) - y(x_i^D)}{|x_{i^+}^D - x_i^D|} e_m^{(1)}
  - \frac{y(x_{j^+}^V) - y(x_j^V)}{|x_{j^+}^V - x_j^V|} e_m^{(2)}.$$ -/
def rot2DH : G.ScalarGridFun →ₗ[ℝ] G.VecGridFun where
  toFun y :=
    { val := fun m ↦
        ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m) • G.unitV m -
        ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m) • G.unitD m }
  map_add' y z := by
    refine VecGridFun.ext (funext fun m ↦ ?_)
    simp only [ScalarGridFun.val_add, VecGridFun.val_add]
    have h1 : (y.val (Sum.inl (G.dPlus m)) + z.val (Sum.inl (G.dPlus m)) -
        (y.val (Sum.inl (G.dMinus m)) + z.val (Sum.inl (G.dMinus m)))) / G.lenD m =
        (y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m +
        (z.val (Sum.inl (G.dPlus m)) - z.val (Sum.inl (G.dMinus m))) / G.lenD m := by ring
    have h2 : (y.val (Sum.inr (G.vPlus m)) + z.val (Sum.inr (G.vPlus m)) -
        (y.val (Sum.inr (G.vMinus m)) + z.val (Sum.inr (G.vMinus m)))) / G.lenV m =
        (y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m +
        (z.val (Sum.inr (G.vPlus m)) - z.val (Sum.inr (G.vMinus m))) / G.lenV m := by ring
    rw [h1, h2, add_smul, add_smul]
    module
  map_smul' c y := by
    refine VecGridFun.ext (funext fun m ↦ ?_)
    simp only [ScalarGridFun.val_smul, VecGridFun.val_smul, RingHom.id_apply]
    have h1 : (c * y.val (Sum.inl (G.dPlus m)) - c * y.val (Sum.inl (G.dMinus m))) / G.lenD m =
        c * ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m) := by ring
    have h2 : (c * y.val (Sum.inr (G.vPlus m)) - c * y.val (Sum.inr (G.vMinus m))) / G.lenV m =
        c * ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m) := by ring
    rw [h1, h2, smul_sub, mul_smul, mul_smul]

@[simp]
theorem rot2DH_apply (y : G.ScalarGridFun) (m : G.Cell) :
    (G.rot2DH y).val m =
      ((y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) / G.lenD m) • G.unitV m -
      ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) / G.lenV m) • G.unitD m :=
  rfl

/-- Exact rotational identity $\mathrm{rot2D}_h y = -J(\mathrm{grad}_h y)$ (Eq. 11 vs Eq. 2). -/
theorem rot2DH_eq_neg_rot90_gradH (y : G.ScalarGridFun) (m : G.Cell) :
    (G.rot2DH y).val m = -rot90 ((G.gradH y).val m) := by
  rw [rot2DH_apply, gradH_apply, map_add, map_smul, map_smul, G.rot90_unitV, G.rot90_unitD]
  module

/-- Pointwise $-J$ rotation on cell-center vector grid functions $\mathbf{H}(\omega^*)$. -/
def negRot90Vec : G.VecGridFun →ₗ[ℝ] G.VecGridFun where
  toFun v := { val := fun m ↦ -rot90 (v.val m) }
  map_add' u v := by
    ext m
    simp [map_add, add_comm]
  map_smul' c v := by
    ext m
    simp [map_smul]

@[simp]
theorem negRot90Vec_apply (v : G.VecGridFun) (m : G.Cell) :
    (G.negRot90Vec v).val m = -rot90 (v.val m) := rfl

/-- Discrete vector-to-scalar planar rotor $\mathrm{rot2D}_h^{\mathrm{vec}} :
\mathbf{H}(\omega^*) \to H(\omega)$ (Eqs. 12--14), defined by counterclockwise tangential
circulation $\frac{1}{S_{\mathrm{cv}}(x)} \oint_{\partial\Omega_x}
(\mathbf{v}\cdot\boldsymbol{\tau})\,ds$
with $\boldsymbol{\tau} = J\mathbf{n}$, equivalently $\mathrm{div}_h(-J\mathbf{v})$. -/
def rot2DHVec : G.VecGridFun →ₗ[ℝ] G.ScalarGridFun :=
  G.divH.comp G.negRot90Vec

theorem rot2DHVec_eq_divH_neg_rot90 (v : G.VecGridFun) :
    G.rot2DHVec v = G.divH (G.negRot90Vec v) := rfl

@[simp]
theorem rot2DHVec_apply (v : G.VecGridFun) (x : G.Node) :
    (G.rot2DHVec v).val x = (G.divH (G.negRot90Vec v)).val x := rfl

/-- Tangential circulation formula for $\mathrm{rot2D}_h^{\mathrm{vec}}$ at a Voronoi vertex
$x_j^V \in \omega^V$ using $\boldsymbol{\tau} = J e_m^{(1)} = e_m^{(2)}$. -/
theorem rot2DHVec_inr (v : G.VecGridFun) (j : G.NodeV) :
    (G.rot2DHVec v).val (Sum.inr j) =
      ((∑ m ∈ Finset.univ.filter (fun m ↦ G.vMinus m = j),
          ⟪v.val m, rot90 (G.unitV m)⟫ * G.lenD m) -
       (∑ m ∈ Finset.univ.filter (fun m ↦ G.vPlus m = j),
          ⟪v.val m, rot90 (G.unitV m)⟫ * G.lenD m)) / G.areaV j := by
  simp only [rot2DHVec_apply, divH_apply, cellBoundaryFlux_inr, negRot90Vec_apply,
    controlArea_inr, inner_neg_rot90_left]

/-- Three-face Delaunay triangle specialization of $\mathrm{rot2D}_h^{\mathrm{vec}}$ at a Voronoi
vertex $x_j^V \in \omega^V$ (Eq. 14). -/
theorem rot2DHVec_inr_of_three_faces (v : G.VecGridFun) (j : G.NodeV)
    (m mPlus mMinus : G.Cell) (h12 : m ≠ mPlus) (h13 : m ≠ mMinus) (h23 : mPlus ≠ mMinus)
    (hminus : Finset.univ.filter (fun c ↦ G.vMinus c = j) = {m, mPlus, mMinus})
    (hplus : Finset.univ.filter (fun c ↦ G.vPlus c = j) = ∅) :
    (G.rot2DHVec v).val (Sum.inr j) =
      (⟪v.val m, rot90 (G.unitV m)⟫ * G.lenD m +
       ⟪v.val mPlus, rot90 (G.unitV mPlus)⟫ * G.lenD mPlus +
       ⟪v.val mMinus, rot90 (G.unitV mMinus)⟫ * G.lenD mMinus) / G.areaV j := by
  rw [rot2DHVec_apply, G.divH_inr_of_three_faces (G.negRot90Vec v) j m mPlus mMinus
    h12 h13 h23 hminus hplus]
  simp only [negRot90Vec_apply, inner_neg_rot90_left]

/-! ### Discrete Integration-by-Parts / Summation-by-Parts Identities -/

/-- Cellwise expansion of $\langle \mathrm{grad}_h y, \mathbf{v} \rangle_*$:
$$(\mathrm{grad}_h y, \mathbf{v})_* = \frac{1}{2} \sum_{m \in \omega^*} \Big(
  (y(x_{v^+}^V) - y(x_{v^-}^V)) \langle \mathbf{v}(x_m^*), e_m^{(1)} \rangle d_D(m) +
  (y(x_{d^+}^D) - y(x_{d^-}^D)) \langle \mathbf{v}(x_m^*), e_m^{(2)} \rangle d_V(m) \Big).$$ -/
theorem inner_gradH_eq_half_sum_cells (y : G.ScalarGridFun) (v : G.VecGridFun) :
    ⟪G.gradH y, v⟫ =
      (1 / 2 : ℝ) * ∑ m : G.Cell,
        ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) *
            ⟪v.val m, G.unitV m⟫ * G.lenD m +
         (y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) *
            ⟪v.val m, G.unitD m⟫ * G.lenV m) := by
  simp only [VecGridFun.inner_eq, innerStarVec_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [G.inner_eq_local_frame m ((G.gradH y).val m) (v.val m),
    G.inner_gradH_unitV, G.inner_gradH_unitD, G.areaStar_eq_half_lenV_mul_lenD]
  field_simp [(G.lenV_pos m).ne', (G.lenD_pos m).ne']

/-- Nodewise pairing $(y, \mathrm{div}_h \mathbf{v})$ expands as one-half the cellwise flux
pairing across $\omega^*$. -/
theorem inner_divH_eq_half_sum_cells (y : G.ScalarGridFun) (v : G.VecGridFun) :
    ⟪y, G.divH v⟫ =
      (1 / 2 : ℝ) * ∑ m : G.Cell,
        ((y.val (Sum.inr (G.vMinus m)) - y.val (Sum.inr (G.vPlus m))) *
            ⟪v.val m, G.unitV m⟫ * G.lenD m +
         (y.val (Sum.inl (G.dMinus m)) - y.val (Sum.inl (G.dPlus m))) *
            ⟪v.val m, G.unitD m⟫ * G.lenV m) := by
  simp only [ScalarGridFun.inner_eq, innerOmega_def, divH_apply]
  have hterm : ∀ x : G.Node, y.val x * (G.cellBoundaryFlux v x / G.controlArea x) * G.weight x =
      (1 / 2 : ℝ) * (y.val x * G.cellBoundaryFlux v x) := by
    intro x
    rw [G.controlArea_eq_two_mul_weight]
    field_simp [(G.weight_pos x).ne']
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [cellBoundaryFlux_inl, cellBoundaryFlux_inr, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  have hdM : ∑ i : G.NodeD, ∑ m ∈ Finset.univ.filter (fun m ↦ G.dMinus m = i),
      y.val (Sum.inl i) * (⟪v.val m, G.unitD m⟫ * G.lenV m) =
      ∑ m : G.Cell, y.val (Sum.inl (G.dMinus m)) * (⟪v.val m, G.unitD m⟫ * G.lenV m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.dMinus) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(Finset.mem_filter.1 hm).2]
  have hdP : ∑ i : G.NodeD, ∑ m ∈ Finset.univ.filter (fun m ↦ G.dPlus m = i),
      y.val (Sum.inl i) * (⟪v.val m, G.unitD m⟫ * G.lenV m) =
      ∑ m : G.Cell, y.val (Sum.inl (G.dPlus m)) * (⟪v.val m, G.unitD m⟫ * G.lenV m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.dPlus) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(Finset.mem_filter.1 hm).2]
  have hvM : ∑ j : G.NodeV, ∑ m ∈ Finset.univ.filter (fun m ↦ G.vMinus m = j),
      y.val (Sum.inr j) * (⟪v.val m, G.unitV m⟫ * G.lenD m) =
      ∑ m : G.Cell, y.val (Sum.inr (G.vMinus m)) * (⟪v.val m, G.unitV m⟫ * G.lenD m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.vMinus) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(Finset.mem_filter.1 hm).2]
  have hvP : ∑ j : G.NodeV, ∑ m ∈ Finset.univ.filter (fun m ↦ G.vPlus m = j),
      y.val (Sum.inr j) * (⟪v.val m, G.unitV m⟫ * G.lenD m) =
      ∑ m : G.Cell, y.val (Sum.inr (G.vPlus m)) * (⟪v.val m, G.unitV m⟫ * G.lenD m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.vPlus) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(Finset.mem_filter.1 hm).2]
  rw [hdM, hdP, hvM, hvP]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Discrete Gradient--Divergence Summation-by-Parts Identity** (`mvd-2d.tex:390`):
$$(\mathrm{grad}_h y, \mathbf{v})_* + (y, \mathrm{div}_h \mathbf{v}) = 0.$$ -/
theorem inner_gradH_add_inner_divH (y : G.ScalarGridFun) (v : G.VecGridFun) :
    ⟪G.gradH y, v⟫ + ⟪y, G.divH v⟫ = 0 := by
  rw [G.inner_gradH_eq_half_sum_cells, G.inner_divH_eq_half_sum_cells, ← mul_add,
    ← Finset.sum_add_distrib]
  have hzero : ∀ m ∈ (Finset.univ : Finset G.Cell),
      ((y.val (Sum.inr (G.vPlus m)) - y.val (Sum.inr (G.vMinus m))) *
          ⟪v.val m, G.unitV m⟫ * G.lenD m +
       (y.val (Sum.inl (G.dPlus m)) - y.val (Sum.inl (G.dMinus m))) *
          ⟪v.val m, G.unitD m⟫ * G.lenV m) +
      ((y.val (Sum.inr (G.vMinus m)) - y.val (Sum.inr (G.vPlus m))) *
          ⟪v.val m, G.unitV m⟫ * G.lenD m +
       (y.val (Sum.inl (G.dMinus m)) - y.val (Sum.inl (G.dPlus m))) *
          ⟪v.val m, G.unitD m⟫ * G.lenV m) = 0 := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]

/-- With the raw $1/S(x)$ denominator in Eqs. (6)--(7),
$(\mathrm{grad}_h y, \mathbf{v})_* + \frac{1}{2}(y, \mathrm{div}_h^{\mathrm{raw}} \mathbf{v})
= 0$. -/
theorem inner_gradH_add_half_inner_divHRaw (y : G.ScalarGridFun) (v : G.VecGridFun) :
    ⟪G.gradH y, v⟫ + (1 / 2 : ℝ) * ⟪y, G.divHRaw v⟫ = 0 := by
  have hraw : ⟪y, G.divHRaw v⟫ = 2 * ⟪y, G.divH v⟫ := by
    simp only [ScalarGridFun.inner_eq, innerOmega_def, G.divHRaw_eq_two_mul_divH, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hraw]
  linarith [G.inner_gradH_add_inner_divH y v]

/-- **Discrete Planar Rotor Summation-by-Parts Identity** (`mvd-2d.tex:451`):
$$(\mathrm{rot2D}_h y, \mathbf{v})_* - (y, \mathrm{rot2D}_h^{\mathrm{vec}} \mathbf{v}) = 0.$$ -/
theorem inner_rot2DH_sub_inner_rot2DHVec (y : G.ScalarGridFun) (v : G.VecGridFun) :
    ⟪G.rot2DH y, v⟫ - ⟪y, G.rot2DHVec v⟫ = 0 := by
  have hrot : ⟪G.rot2DH y, v⟫ = -⟪G.gradH y, G.negRot90Vec v⟫ := by
    simp only [VecGridFun.inner_eq, innerStarVec_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [G.rot2DH_eq_neg_rot90_gradH, negRot90Vec_apply, inner_neg_left, inner_neg_right,
      inner_rot90_left]
    ring
  rw [hrot, rot2DHVec_eq_divH_neg_rot90]
  linarith [G.inner_gradH_add_inner_divH y (G.negRot90Vec v)]

end Operators

end MergedVoronoiDelaunayGrid

end Papers.arxiv_2409_16151
