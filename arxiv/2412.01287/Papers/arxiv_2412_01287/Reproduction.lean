module

/- Source paper attribution (adapted work):
Title: Linear minimum-variance approximants for noisy data
Authors: Sergio López-Ureña and Dionisio F. Yáñez
Copyright © 2024–2025 Sergio López-Ureña and Dionisio F. Yáñez (retained under CC BY 4.0)
Source: arXiv:2412.01287 (https://arxiv.org/abs/2412.01287); DOI 10.1016/j.apnum.2025.12.002
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Modifications: AI-generated Lean 4 formalization adapted from the source TeX manuscript.
Disclaimer: Provided without warranties (CC BY 4.0 Section 5); no endorsement is implied. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Matrix.LDL

/-!
# Polynomial Reproduction, Approximation Order, and Variance Decomposition

This module formalizes the foundational definitions, approximation-order bound, noise mean and
variance decomposition, constrained optimization problem, and Vandermonde reproduction theory from
Sections 1 and 2 (`millorLPR.tex`, lines 139–238) of Sergio López-Ureña and Dionisio F. Yáñez,
*Linear minimum-variance approximants for noisy data* (`arXiv:2412.01287`).

## Main declarations

* Carriers: `Papers.arxiv_2412_01287.polyEvalVec`, `Papers.arxiv_2412_01287.dotProductLin`,
  `Papers.arxiv_2412_01287.linearMap_eq_dotProductLin`,
  `Papers.arxiv_2412_01287.polyEvalSubspaceMap`, `Papers.arxiv_2412_01287.polyEvalSubspace`,
  `Papers.arxiv_2412_01287.finrank_degreeLT_real`,
  `Papers.arxiv_2412_01287.polyEvalSubspaceMap_injective`,
  `Papers.arxiv_2412_01287.finrank_polyEvalSubspace`.
* Reproduction & approximation order: `Papers.arxiv_2412_01287.ReproducesPoly`,
  `Papers.arxiv_2412_01287.ReproducesPolyOrder`, `Papers.arxiv_2412_01287.scaledGrid`,
  `Papers.arxiv_2412_01287.HasApproxOrder`,
  `Papers.arxiv_2412_01287.hasApproxOrder_of_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.hasApproxOrder_succ_of_reproducesPoly`.
* Variance & optimization: `Papers.arxiv_2412_01287.exists_upperTriangular_mul_self_of_posSemidef`,
  `Papers.arxiv_2412_01287.exists_upperTriangular_posDiag_of_posDef`,
  `Papers.arxiv_2412_01287.dotProduct_mulVec_eq_norm_sq`,
  `Papers.arxiv_2412_01287.expectation_dotProduct_eq_zero`,
  `Papers.arxiv_2412_01287.variance_dotProduct_eq_covMatrix`,
  `Papers.arxiv_2412_01287.exists_upperTriangular_variance_eq`,
  `Papers.arxiv_2412_01287.IsMinVarCoeffs`.
* Vandermonde reproduction: `Papers.arxiv_2412_01287.vandermondeRect`,
  `Papers.arxiv_2412_01287.reproducesPolyOrder_iff_vandermonde`,
  `Papers.arxiv_2412_01287.surjective_mulVec_vandermondeRect`,
  `Papers.arxiv_2412_01287.exists_reproducesPolyOrder_of_le`,
  `Papers.arxiv_2412_01287.existsUnique_reproducesPolyOrder_of_eq`,
  `Papers.arxiv_2412_01287.reproducingAffineSpace`,
  `Papers.arxiv_2412_01287.finrank_direction_reproducingAffineSpace`,
  `Papers.arxiv_2412_01287.contDiff_vandermonde_transpose_inv_mulVec`,
  `Papers.arxiv_2412_01287.contDiff_uniqueReproducingCoeffs`.

## Source correspondence

`millorLPR.tex` (Sections 1 and 2, lines 139–238):
* Definition 1 (`millorLPR.tex:156-159`): `Papers.arxiv_2412_01287.ReproducesPoly`,
  `Papers.arxiv_2412_01287.ReproducesPolyOrder`,
  `Papers.arxiv_2412_01287.reproducesPoly_iff_reproducesPolyOrder_succ`.
* Affine scaling (`millorLPR.tex:161-166`): `Papers.arxiv_2412_01287.scaledGrid`,
  `Papers.arxiv_2412_01287.ReproducesPoly.scaledGrid`,
  `Papers.arxiv_2412_01287.ReproducesPolyOrder.scaledGrid`.
* Definition 2 & Lemma 3 (`millorLPR.tex:168-173`): `Papers.arxiv_2412_01287.HasApproxOrder`,
  `Papers.arxiv_2412_01287.HasApproxOrder.isBigO`,
  `Papers.arxiv_2412_01287.hasApproxOrder_of_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.hasApproxOrder_succ_of_reproducesPoly`.
* Lemma 4 (`millorLPR.tex:179-197`, Equation (1)):
  `Papers.arxiv_2412_01287.expectation_dotProduct_eq_zero`,
  `Papers.arxiv_2412_01287.variance_dotProduct_eq_covMatrix`,
  `Papers.arxiv_2412_01287.exists_upperTriangular_variance_eq`.
* Optimization Equation (2), Remark 5 (`millorLPR.tex:208-211`), &
  Definition 6 (`millorLPR.tex:201-216`): `Papers.arxiv_2412_01287.IsMinVarCoeffs`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_iff_norm_sq_le`.
* Lemma 7 (Equation (3), `millorLPR.tex:220-235`): `Papers.arxiv_2412_01287.vandermondeRect`,
  `Papers.arxiv_2412_01287.reproducesPolyOrder_iff_vandermonde`,
  `Papers.arxiv_2412_01287.surjective_mulVec_vandermondeRect`,
  `Papers.arxiv_2412_01287.exists_reproducesPolyOrder_of_le`,
  `Papers.arxiv_2412_01287.existsUnique_reproducesPolyOrder_of_eq`,
  `Papers.arxiv_2412_01287.reproducingAffineSpace`,
  `Papers.arxiv_2412_01287.nonempty_reproducingAffineSpace`,
  `Papers.arxiv_2412_01287.direction_reproducingAffineSpace`,
  `Papers.arxiv_2412_01287.finrank_direction_reproducingAffineSpace`.
* Remark 8 (`millorLPR.tex:236-238`):
  `Papers.arxiv_2412_01287.contDiff_vandermonde_transpose_inv_mulVec`,
  `Papers.arxiv_2412_01287.contDiff_vandermonde_transpose_inv_mulVec_dotProduct`,
  `Papers.arxiv_2412_01287.contDiff_uniqueReproducingCoeffs`,
  `Papers.arxiv_2412_01287.contDiff_uniqueReproducingCoeffs_dotProduct`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Asymptotics InnerProductSpace Matrix Nat Polynomial Topology

namespace Papers.arxiv_2412_01287

/-! ### Grid and Polynomial Evaluation Carriers -/

section GridAndPolynomials

/-- Evaluation vector `P|_x` of a real polynomial `P` on a finite grid `x : Fin N → ℝ`. -/
def polyEvalVec {N : ℕ} (x : Fin N → ℝ) (P : ℝ[X]) : Fin N → ℝ :=
  fun i ↦ P.eval (x i)

/-- Definitional equation for `Papers.arxiv_2412_01287.polyEvalVec`. -/
theorem polyEvalVec_def {N : ℕ} (x : Fin N → ℝ) (P : ℝ[X]) :
    polyEvalVec x P = fun i ↦ P.eval (x i) := rfl

/-- Entrywise evaluation of `polyEvalVec x P` at grid index `i`. -/
@[simp, grind =]
theorem polyEvalVec_apply {N : ℕ} (x : Fin N → ℝ) (P : ℝ[X]) (i : Fin N) :
    polyEvalVec x P i = P.eval (x i) := rfl

/-- Polynomial evaluation on a grid preserves addition. -/
theorem polyEvalVec_add {N : ℕ} (x : Fin N → ℝ) (P Q : ℝ[X]) :
    polyEvalVec x (P + Q) = polyEvalVec x P + polyEvalVec x Q := by ext i; simp

/-- Polynomial evaluation on a grid preserves scalar multiplication. -/
theorem polyEvalVec_smul {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (P : ℝ[X]) :
    polyEvalVec x (c • P) = c • polyEvalVec x P := by ext i; simp

/-- Constant polynomials evaluate to constant vectors on any grid. -/
theorem polyEvalVec_C {N : ℕ} (x : Fin N → ℝ) (c : ℝ) :
    polyEvalVec x (Polynomial.C c) = fun _ ↦ c := by ext i; simp

/-- Monomials `X ^ k` evaluate entrywise to `x i ^ k`. -/
theorem polyEvalVec_X_pow {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    polyEvalVec x (Polynomial.X ^ k) = fun i ↦ x i ^ k := by ext i; simp

/-- Linear functional `f ↦ a ⬝ᵥ f` on `Fin N → ℝ` associated with coefficient vector `a`. -/
def dotProductLin {N : ℕ} (a : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun f := a ⬝ᵥ f
  map_add' f g := dotProduct_add a f g
  map_smul' c f := by simp [dotProduct_smul]

/-- Definitional characterization of `Papers.arxiv_2412_01287.dotProductLin`. -/
theorem dotProductLin_def {N : ℕ} (a : Fin N → ℝ) :
    dotProductLin a =
      { toFun := fun f ↦ a ⬝ᵥ f
        map_add' := fun f g ↦ dotProduct_add a f g
        map_smul' := fun c f ↦ by simp [dotProduct_smul] } := rfl

/-- Application formula `dotProductLin a f = a ⬝ᵥ f`. -/
@[simp, grind =]
theorem dotProductLin_apply {N : ℕ} (a f : Fin N → ℝ) : dotProductLin a f = a ⬝ᵥ f := rfl

/-- Every `ℝ`-linear functional `Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ` is `dotProductLin` for the coefficient
vector `i ↦ Ψ (Pi.single i 1)`. -/
theorem linearMap_eq_dotProductLin {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) :
    Ψ = dotProductLin (fun i ↦ Ψ (Pi.single i 1)) := by
  apply LinearMap.ext; intro f
  have hf : f = ∑ i : Fin N, f i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]; simp_rw [map_smul, smul_eq_mul]; simp [dotProduct, mul_comm]

/-- Linear map evaluating polynomials of degree `< d` on the grid `x : Fin N → ℝ`. -/
def polyEvalSubspaceMap {N : ℕ} (d : ℕ) (x : Fin N → ℝ) :
    ↥(Polynomial.degreeLT ℝ d) →ₗ[ℝ] (Fin N → ℝ) where
  toFun P := polyEvalVec x P.1
  map_add' P Q := polyEvalVec_add x P.1 Q.1
  map_smul' c P := polyEvalVec_smul x c P.1

/-- Definitional characterization of `Papers.arxiv_2412_01287.polyEvalSubspaceMap`. -/
theorem polyEvalSubspaceMap_def {N : ℕ} (d : ℕ) (x : Fin N → ℝ) :
    polyEvalSubspaceMap d x =
      { toFun := fun P ↦ polyEvalVec x P.1
        map_add' := fun P Q ↦ polyEvalVec_add x P.1 Q.1
        map_smul' := fun c P ↦ polyEvalVec_smul x c P.1 } := rfl

/-- Evaluation of `polyEvalSubspaceMap d x P` returns `polyEvalVec x P.1`. -/
@[simp, grind =]
theorem polyEvalSubspaceMap_apply {N : ℕ} (d : ℕ) (x : Fin N → ℝ)
    (P : ↥(Polynomial.degreeLT ℝ d)) :
    polyEvalSubspaceMap d x P = polyEvalVec x P.1 := rfl

/-- The linear subspace `Π_{d-1}|_x` of grid evaluations of polynomials of degree `< d`. -/
noncomputable def polyEvalSubspace {N : ℕ} (d : ℕ) (x : Fin N → ℝ) :
    Submodule ℝ (Fin N → ℝ) :=
  LinearMap.range (polyEvalSubspaceMap d x)

/-- Definitional equation for `Papers.arxiv_2412_01287.polyEvalSubspace`. -/
theorem polyEvalSubspace_def {N : ℕ} (d : ℕ) (x : Fin N → ℝ) :
    polyEvalSubspace d x = LinearMap.range (polyEvalSubspaceMap d x) := rfl

/-- Membership characterization for `Papers.arxiv_2412_01287.polyEvalSubspace`. -/
theorem mem_polyEvalSubspace_iff {N d : ℕ} {x : Fin N → ℝ} {v : Fin N → ℝ} :
    v ∈ polyEvalSubspace d x ↔ ∃ P ∈ Polynomial.degreeLT ℝ d, polyEvalVec x P = v := by
  simp [polyEvalSubspace_def]

/-- The subspace `Polynomial.degreeLT ℝ d` has real dimension `d`. -/
theorem finrank_degreeLT_real (d : ℕ) : Module.finrank ℝ ↥(Polynomial.degreeLT ℝ d) = d :=
  (Polynomial.degreeLTEquiv ℝ d).finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- On an injective grid `x : Fin N → ℝ` with `d ≤ N`, grid evaluation on `degreeLT ℝ d` is
injective. -/
theorem polyEvalSubspaceMap_injective {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) :
    Function.Injective (polyEvalSubspaceMap d x) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hx' : Function.Injective (x ∘ Fin.castLE hd) := hx.comp (Fin.castLE_injective hd)
  have hev : ∀ j : Fin d,
      ∑ i : Fin d, (x ∘ Fin.castLE hd) j ^ (i : ℕ) * Polynomial.degreeLTEquiv ℝ d P i = 0 := by
    intro j
    have hj : P.1.eval (x (Fin.castLE hd j)) = 0 := by
      simpa using congrFun hP (Fin.castLE hd j)
    rw [Polynomial.eval_eq_sum_degreeLTEquiv P.2] at hj
    simpa [mul_comm] using hj
  exact (Polynomial.degreeLTEquiv ℝ d).injective
    (by simpa using Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hx' hev)

/-- On an injective grid `x : Fin N → ℝ` with `d ≤ N`, the evaluation subspace
`polyEvalSubspace d x` has dimension `d`. -/
theorem finrank_polyEvalSubspace {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) : Module.finrank ℝ (polyEvalSubspace d x) = d := by
  rw [polyEvalSubspace_def, LinearMap.finrank_range_of_inj (polyEvalSubspaceMap_injective hd hx),
    finrank_degreeLT_real]

end GridAndPolynomials

/-! ### Polynomial Reproduction, Scaling Invariance, and Approximation Order -/

section ReproductionAndApproxOrder

/-- A linear functional `Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ` reproduces `Π_d` with setting `(x, t₀)` if
`Ψ (polyEvalVec x P) = P.eval t₀` for every polynomial `P ∈ Polynomial.degreeLE ℝ d`. -/
def ReproducesPoly {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) : Prop :=
  ∀ P ∈ Polynomial.degreeLE ℝ d, Ψ (polyEvalVec x P) = P.eval t₀

/-- Definitional equation for `Papers.arxiv_2412_01287.ReproducesPoly`. -/
theorem reproducesPoly_def {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    ReproducesPoly Ψ d x t₀ =
      ∀ P ∈ Polynomial.degreeLE ℝ d, Ψ (polyEvalVec x P) = P.eval t₀ := rfl

/-- Characterization of `Papers.arxiv_2412_01287.ReproducesPoly`. -/
@[simp, grind =]
theorem reproducesPoly_iff {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    ReproducesPoly Ψ d x t₀ ↔
      ∀ P ∈ Polynomial.degreeLE ℝ d, Ψ (polyEvalVec x P) = P.eval t₀ := Iff.rfl

/-- A linear functional `Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ` reproduces `Π_{d-1}` (polynomials of degree
`< d`) with setting `(x, t₀)` if `Ψ (polyEvalVec x P) = P.eval t₀` for all
`P ∈ Polynomial.degreeLT ℝ d`. -/
def ReproducesPolyOrder {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) : Prop :=
  ∀ P ∈ Polynomial.degreeLT ℝ d, Ψ (polyEvalVec x P) = P.eval t₀

/-- Definitional equation for `Papers.arxiv_2412_01287.ReproducesPolyOrder`. -/
theorem reproducesPolyOrder_def {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    ReproducesPolyOrder Ψ d x t₀ =
      ∀ P ∈ Polynomial.degreeLT ℝ d, Ψ (polyEvalVec x P) = P.eval t₀ := rfl

/-- Characterization of `Papers.arxiv_2412_01287.ReproducesPolyOrder`. -/
theorem reproducesPolyOrder_iff {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    ReproducesPolyOrder Ψ d x t₀ ↔
      ∀ P ∈ Polynomial.degreeLT ℝ d, Ψ (polyEvalVec x P) = P.eval t₀ := Iff.rfl

/-- Reproducing polynomials of degree `≤ d` is equivalent to reproducing polynomials of degree
`< d + 1`. -/
theorem reproducesPoly_iff_reproducesPolyOrder_succ {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ)
    (d : ℕ) (x : Fin N → ℝ) (t₀ : ℝ) :
    ReproducesPoly Ψ d x t₀ ↔ ReproducesPolyOrder Ψ (d + 1) x t₀ := by
  simp only [ReproducesPoly, ReproducesPolyOrder, Polynomial.degreeLT_succ_eq_degreeLE]

/-- Rescaled grid `x^h := t₀ + h (x - t₀)` centered at `t₀` with step scale `h`. -/
def scaledGrid {N : ℕ} (x : Fin N → ℝ) (t₀ h : ℝ) : Fin N → ℝ :=
  fun i ↦ t₀ + h * (x i - t₀)

/-- Definitional equation for `Papers.arxiv_2412_01287.scaledGrid`. -/
theorem scaledGrid_def {N : ℕ} (x : Fin N → ℝ) (t₀ h : ℝ) :
    scaledGrid x t₀ h = fun i ↦ t₀ + h * (x i - t₀) := rfl

/-- Entrywise evaluation of `scaledGrid x t₀ h`. -/
@[simp, grind =]
theorem scaledGrid_apply {N : ℕ} (x : Fin N → ℝ) (t₀ h : ℝ) (i : Fin N) :
    scaledGrid x t₀ h i = t₀ + h * (x i - t₀) := rfl

private lemma degree_comp_affine_le (P : ℝ[X]) (h a : ℝ) :
    (P.comp (Polynomial.C h * Polynomial.X + Polynomial.C a)).degree ≤ P.degree := by
  by_cases hP : P.comp (Polynomial.C h * Polynomial.X + Polynomial.C a) = 0
  · simp [hP]
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP
  have hL : (Polynomial.C h * Polynomial.X + Polynomial.C a).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  rw [Polynomial.degree_eq_natDegree hP, Polynomial.degree_eq_natDegree hP0]
  exact_mod_cast Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left _ hL).trans (mul_one _).le)

private lemma polyEvalVec_scaledGrid_eq_comp {N : ℕ} (x : Fin N → ℝ) (t₀ h : ℝ) (P : ℝ[X]) :
    polyEvalVec (scaledGrid x t₀ h) P =
      polyEvalVec x (P.comp (Polynomial.C h * Polynomial.X + Polynomial.C (t₀ - h * t₀))) := by
  ext i; simp; ring_nf

private lemma eval_comp_affine_self (P : ℝ[X]) (t₀ h : ℝ) :
    (P.comp (Polynomial.C h * Polynomial.X + Polynomial.C (t₀ - h * t₀))).eval t₀ = P.eval t₀ := by
  simp

/-- Affine scaling invariance of `ReproducesPolyOrder` for any scale factor `h : ℝ`. -/
theorem ReproducesPolyOrder.scaledGrid {N : ℕ} {Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ} {d : ℕ}
    {x : Fin N → ℝ} {t₀ : ℝ} (hΨ : ReproducesPolyOrder Ψ d x t₀) (h : ℝ) :
    ReproducesPolyOrder Ψ d (scaledGrid x t₀ h) t₀ := by
  intro P hP
  let L : ℝ[X] := Polynomial.C h * Polynomial.X + Polynomial.C (t₀ - h * t₀)
  have hQ : P.comp L ∈ Polynomial.degreeLT ℝ d :=
    Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt (degree_comp_affine_le P h _)
      (Polynomial.mem_degreeLT.mp hP))
  rw [polyEvalVec_scaledGrid_eq_comp, hΨ (P.comp L) hQ, eval_comp_affine_self]

/-- Affine scaling invariance of `ReproducesPoly` for any scale factor `h : ℝ`. -/
theorem ReproducesPoly.scaledGrid {N : ℕ} {Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ} {d : ℕ}
    {x : Fin N → ℝ} {t₀ : ℝ} (hΨ : ReproducesPoly Ψ d x t₀) (h : ℝ) :
    ReproducesPoly Ψ d (scaledGrid x t₀ h) t₀ := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ] at hΨ ⊢
  exact hΨ.scaledGrid h

/-- A linear approximant `Ψ` has approximation order `d` with setting `(x, t₀)` if for every
`C^d` function `G : ℝ → ℝ`, `|Ψ (G|_{x^h}) - G t₀| ≤ C * h ^ d` for sufficiently small
`h > 0`. -/
def HasApproxOrder {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) : Prop :=
  ∀ G : ℝ → ℝ, ContDiff ℝ d G →
    ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
      |Ψ (fun i ↦ G (scaledGrid x t₀ h i)) - G t₀| ≤ C * h ^ d

/-- Definitional equation for `Papers.arxiv_2412_01287.HasApproxOrder`. -/
theorem hasApproxOrder_def {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    HasApproxOrder Ψ d x t₀ =
      ∀ G : ℝ → ℝ, ContDiff ℝ d G →
        ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
          |Ψ (fun i ↦ G (scaledGrid x t₀ h i)) - G t₀| ≤ C * h ^ d := rfl

/-- Characterization of `Papers.arxiv_2412_01287.HasApproxOrder`. -/
theorem hasApproxOrder_iff {N : ℕ} (Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ) (d : ℕ)
    (x : Fin N → ℝ) (t₀ : ℝ) :
    HasApproxOrder Ψ d x t₀ ↔
      ∀ G : ℝ → ℝ, ContDiff ℝ d G →
        ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀,
          |Ψ (fun i ↦ G (scaledGrid x t₀ h i)) - G t₀| ≤ C * h ^ d := Iff.rfl

/-- Approximation order `d` yields the asymptotic bound `Ψ (G|_{x^h}) - G t₀ = O(h ^ d)` as
`h → 0⁺`. -/
theorem HasApproxOrder.isBigO {N : ℕ} {Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ} {d : ℕ}
    {x : Fin N → ℝ} {t₀ : ℝ} (hΨ : HasApproxOrder Ψ d x t₀)
    {G : ℝ → ℝ} (hG : ContDiff ℝ d G) :
    (fun h ↦ Ψ (fun i ↦ G (scaledGrid x t₀ h i)) - G t₀) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ d) := by
  obtain ⟨C, _, h₀, hh₀, hbound⟩ := hΨ G hG
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.1.le d)] using hbound h hh

private lemma abs_dotProduct_le_sum_abs_mul {N : ℕ} (a v : Fin N → ℝ) {B : ℝ}
    (hv : ∀ i, |v i| ≤ B) : |a ⬝ᵥ v| ≤ (∑ i : Fin N, |a i|) * B := by
  calc |a ⬝ᵥ v| = |∑ i : Fin N, a i * v i| := rfl
    _ ≤ ∑ i : Fin N, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |a i| * |v i| := by simp only [abs_mul]
    _ ≤ ∑ i : Fin N, |a i| * B :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = (∑ i : Fin N, |a i|) * B := by rw [Finset.sum_mul]

private lemma scaledGrid_mem_Icc {N : ℕ} (x : Fin N → ℝ) (t₀ : ℝ) {h : ℝ}
    (hh : h ∈ Set.Ioo 0 1) (i : Fin N) :
    scaledGrid x t₀ h i ∈ Set.Icc (t₀ - ((∑ j : Fin N, |x j - t₀|) + 1))
      (t₀ + ((∑ j : Fin N, |x j - t₀|) + 1)) := by
  have hle : |x i - t₀| ≤ (∑ j : Fin N, |x j - t₀|) + 1 :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - t₀)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have habs : |scaledGrid x t₀ h i - t₀| ≤ (∑ j : Fin N, |x j - t₀|) + 1 := by
    rw [scaledGrid_apply, add_sub_cancel_left, abs_mul, abs_of_pos hh.1]
    exact (mul_le_mul_of_nonneg_right hh.2.le (abs_nonneg _)).trans ((one_mul _).trans_le hle)
  rw [abs_sub_le_iff] at habs
  exact ⟨by linarith, by linarith⟩

private noncomputable def taylorPoly (G : ℝ → ℝ) (k : ℕ) (t₀ : ℝ) : ℝ[X] :=
  ∑ m ∈ Finset.range (k + 1),
    Polynomial.C (iteratedDeriv m G t₀ / (m ! : ℝ)) * (Polynomial.X - Polynomial.C t₀) ^ m

private lemma taylorPoly_mem_degreeLT (G : ℝ → ℝ) (k : ℕ) (t₀ : ℝ) :
    taylorPoly G k t₀ ∈ Polynomial.degreeLT ℝ (k + 1) := by
  refine Submodule.sum_mem _ fun m hm ↦ Polynomial.mem_degreeLT.mpr ?_
  have h1 : (Polynomial.C (iteratedDeriv m G t₀ / (m ! : ℝ))).degree +
      ((Polynomial.X - Polynomial.C t₀) ^ m).degree ≤ 0 + (m : WithBot ℕ) :=
    add_le_add Polynomial.degree_C_le ((Polynomial.degree_pow_le _ _).trans
      ((nsmul_le_nsmul_right (Polynomial.degree_X_sub_C_le t₀) m).trans (by simp)))
  have h2 : (0 : WithBot ℕ) + (m : WithBot ℕ) < ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [zero_add]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hm)
  exact (Polynomial.degree_mul_le _ _).trans_lt (h1.trans_lt h2)

private lemma taylorPoly_eval_self (G : ℝ → ℝ) (k : ℕ) (t₀ : ℝ) :
    (taylorPoly G k t₀).eval t₀ = G t₀ := by
  rw [taylorPoly, Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [hm0]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

private lemma taylorPoly_eval_eq_taylorWithinEval {G : ℝ → ℝ} {k : ℕ} {t₀ y : ℝ}
    (hG : ContDiff ℝ ((k + 1 : ℕ)) G) (hne : t₀ ≠ y) :
    (taylorPoly G k t₀).eval y = taylorWithinEval G k (Set.uIcc t₀ y) t₀ y := by
  rw [taylor_within_apply, taylorPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : ((m : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Nat.le_succ k)
  have hwithin : iteratedDerivWithin m G (Set.uIcc t₀ y) t₀ = iteratedDeriv m G t₀ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hG.contDiffAt.of_le hm_le) Set.left_mem_uIcc
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, smul_eq_mul, hwithin]
  ring

/-- If a linear approximant `Ψ` reproduces polynomials of degree `< d` with setting `(x, t₀)`, then
it has approximation order `d` with setting `(x, t₀)`. -/
theorem hasApproxOrder_of_reproducesPolyOrder {N : ℕ} {Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ} {d : ℕ}
    {x : Fin N → ℝ} {t₀ : ℝ} (hΨ : ReproducesPolyOrder Ψ d x t₀) :
    HasApproxOrder Ψ d x t₀ := by
  let a : Fin N → ℝ := fun i ↦ Ψ (Pi.single i 1)
  have hΨ_eq : Ψ = dotProductLin a := linearMap_eq_dotProductLin Ψ
  let R : ℝ := (∑ i : Fin N, |x i - t₀|) + 1
  have ht₀_mem : t₀ ∈ Set.Icc (t₀ - R) (t₀ + R) := by
    have hR : 0 < R := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
    exact ⟨by linarith, by linarith⟩
  have hcmp : IsCompact (Set.Icc (t₀ - R) (t₀ + R)) := isCompact_Icc
  cases d with
  | zero =>
    intro G hG
    obtain ⟨B, hB⟩ := hcmp.exists_bound_of_continuousOn (contDiff_zero.mp hG).continuousOn
    have hB0 : 0 ≤ B := (abs_nonneg (G t₀)).trans (hB t₀ ht₀_mem)
    refine ⟨(∑ i : Fin N, |a i| + 1) * B + 1, by positivity, 1, zero_lt_one, fun h hh ↦ ?_⟩
    have hval : |Ψ (fun i ↦ G (scaledGrid x t₀ h i))| ≤ (∑ i : Fin N, |a i|) * B := by
      rw [hΨ_eq, dotProductLin_apply]
      exact abs_dotProduct_le_sum_abs_mul a _ fun i ↦
        hB (scaledGrid x t₀ h i) (scaledGrid_mem_Icc x t₀ hh i)
    have hGt₀ : |G t₀| ≤ B := hB t₀ ht₀_mem
    have hsub := (abs_sub (Ψ fun i ↦ G (scaledGrid x t₀ h i)) (G t₀)).trans (add_le_add hval hGt₀)
    simp only [pow_zero, mul_one]; linarith
  | succ k =>
    intro G hG
    obtain ⟨K, hK⟩ := hcmp.exists_bound_of_continuousOn
      (hG.continuous_iteratedDeriv' (k + 1)).continuousOn
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK t₀ ht₀_mem)
    let P : ℝ[X] := taylorPoly G k t₀
    have hP_t₀ : P.eval t₀ = G t₀ := taylorPoly_eval_self G k t₀
    let M : ℝ := K * R ^ (k + 1) / ((k + 1)! : ℝ)
    refine ⟨(∑ i : Fin N, |a i|) * M + 1, by positivity, 1, zero_lt_one, fun h hh ↦ ?_⟩
    have hrepro : Ψ (polyEvalVec (scaledGrid x t₀ h) P) = G t₀ := by
      rw [hΨ.scaledGrid h P (taylorPoly_mem_degreeLT G k t₀), hP_t₀]
    have herr : Ψ (fun i ↦ G (scaledGrid x t₀ h i)) - G t₀ =
        dotProductLin a (fun i ↦ G (scaledGrid x t₀ h i) - P.eval (scaledGrid x t₀ h i)) := by
      rw [← hrepro, ← map_sub, hΨ_eq]; rfl
    have hpt : ∀ i : Fin N,
        |G (scaledGrid x t₀ h i) - P.eval (scaledGrid x t₀ h i)| ≤ M * h ^ (k + 1) := by
      intro i
      by_cases hxi : x i = t₀
      · simp only [scaledGrid_apply, hxi, sub_self, mul_zero, add_zero, hP_t₀, abs_zero]
        exact mul_nonneg (by positivity) (pow_nonneg hh.1.le _)
      · have hne : t₀ ≠ scaledGrid x t₀ h i := fun heq ↦ by
          have hmul : h * (x i - t₀) = 0 := by simpa [scaledGrid_apply] using congrArg (· - t₀) heq
          exact (mul_eq_zero.mp hmul).elim hh.1.ne' (fun hxt ↦ hxi (sub_eq_zero.mp hxt))
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv hne hG.contDiffOn
        have hKξ := hK ξ (Set.uIcc_subset_Icc ht₀_mem (scaledGrid_mem_Icc x t₀ hh i)
          (Set.uIoo_subset_uIcc_self hξ_mem))
        have hdiff_eq : G (scaledGrid x t₀ h i) - P.eval (scaledGrid x t₀ h i) =
            iteratedDeriv (k + 1) G ξ * (scaledGrid x t₀ h i - t₀) ^ (k + 1) / ((k + 1)! : ℝ) := by
          dsimp only [P]; rw [taylorPoly_eval_eq_taylorWithinEval hG hne]; exact hξ_eq
        have hxi_le : |x i - t₀| ≤ R :=
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - t₀)) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_right zero_le_one)
        rw [hdiff_eq, scaledGrid_apply, add_sub_cancel_left, abs_div, abs_mul, abs_pow,
          abs_mul, abs_of_pos hh.1, mul_pow, Nat.abs_cast]
        have hnum : |iteratedDeriv (k + 1) G ξ| * (h ^ (k + 1) * |x i - t₀| ^ (k + 1)) ≤
            K * (h ^ (k + 1) * R ^ (k + 1)) :=
          mul_le_mul hKξ
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxi_le _)
              (pow_nonneg hh.1.le _))
            (mul_nonneg (pow_nonneg hh.1.le _) (pow_nonneg (abs_nonneg _) _)) hK0
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by simp [M]; ring)
    rw [herr, dotProductLin_apply]
    exact (abs_dotProduct_le_sum_abs_mul a _ hpt).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hh.1.le _)

/-- If `Ψ` reproduces `Π_d` with setting `(x, t₀)`, then `Ψ` has approximation order `d + 1`
with setting `(x, t₀)`. -/
theorem hasApproxOrder_succ_of_reproducesPoly {N : ℕ} {Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ} {d : ℕ}
    {x : Fin N → ℝ} {t₀ : ℝ} (hΨ : ReproducesPoly Ψ d x t₀) :
    HasApproxOrder Ψ (d + 1) x t₀ :=
  hasApproxOrder_of_reproducesPolyOrder
    ((reproducesPoly_iff_reproducesPolyOrder_succ Ψ d x t₀).mp hΨ)

end ReproductionAndApproxOrder

/-! ### Cholesky Factorization and Noise Expectancy / Variance Formula -/

section VarianceDecomposition

/-- Every real positive semidefinite matrix `Ωhat` admits an upper-triangular Cholesky factor `Ω`
with nonnegative diagonal such that `Ωᵀ * Ω = Ωhat`. -/
theorem exists_upperTriangular_mul_self_of_posSemidef {N : ℕ}
    {Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosSemidef) :
    ∃ Ω : Matrix (Fin N) (Fin N) ℝ,
      Ω.IsUpperTriangular ∧ (∀ i, 0 ≤ Ω i i) ∧ Ωᵀ * Ω = Ωhat := by
  obtain ⟨Ω, htri, hdiag, heq⟩ := hΩhat.exists_isUpperTriangular_transpose_mul_self
  exact ⟨Ω, htri, hdiag, heq.symm⟩

/-- Every real positive definite matrix `Ωhat` admits an invertible upper-triangular Cholesky
factor `Ω` with strictly positive diagonal such that `Ωᵀ * Ω = Ωhat`. -/
theorem exists_upperTriangular_posDiag_of_posDef {N : ℕ}
    {Ωhat : Matrix (Fin N) (Fin N) ℝ} (hΩhat : Ωhat.PosDef) :
    ∃ Ω : Matrix (Fin N) (Fin N) ℝ,
      Ω.IsUpperTriangular ∧ (∀ i, 0 < Ω i i) ∧ IsUnit Ω ∧ Ωᵀ * Ω = Ωhat := by
  obtain ⟨Ω, htri, hdiag, heq⟩ := hΩhat.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hdet_ne : Ω.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).ne'
  have hunit : IsUnit Ω := (Matrix.isUnit_iff_isUnit_det Ω).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  exact ⟨Ω, htri, hdiag, hunit,
    by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using heq⟩

/-- Quadratic-form Euclidean norm identity: if `Ωᵀ * Ω = Ωhat`, then
`a ⬝ᵥ (Ωhat *ᵥ a) = ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2`. -/
theorem dotProduct_mulVec_eq_norm_sq {N : ℕ} {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ωᵀ * Ω = Ωhat) (a : Fin N → ℝ) :
    a ⬝ᵥ (Ωhat *ᵥ a) = ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 := by
  have hid := Matrix.inner_transpose_mul_self_toEuclideanLin Ω (WithLp.toLp 2 a)
  rw [hΩ] at hid
  have hlhs :
      ⟪WithLp.toLp 2 a, Ωhat.toEuclideanLin (WithLp.toLp 2 a)⟫_ℝ = a ⬝ᵥ (Ωhat *ᵥ a) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hrhs : Ω.toEuclideanLin (WithLp.toLp 2 a) = WithLp.toLp 2 (Ω *ᵥ a) := by
    ext i; simp [Matrix.toLpLin_apply]
  rw [hlhs, hrhs] at hid
  exact hid

private lemma inner_toLp_eq_dotProduct {N : ℕ} (a : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ (v : Fin N → ℝ) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]

/-- For a square-integrable zero-mean noise vector `E : Ω₀ → EuclideanSpace ℝ (Fin N)`, every
linear combination `ω ↦ a ⬝ᵥ (E ω : Fin N → ℝ)` has zero expectation. -/
theorem expectation_dotProduct_eq_zero {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {E : Ω₀ → EuclideanSpace ℝ (Fin N)}
    (hE : MemLp E 2 P) (hmean : ∫ ω, E ω ∂P = 0) (a : Fin N → ℝ) :
    ∫ ω, a ⬝ᵥ (E ω : Fin N → ℝ) ∂P = 0 := by
  simp_rw [← inner_toLp_eq_dotProduct a]
  rw [integral_inner (hE.integrable one_le_two), hmean, inner_zero_right]

/-- For a square-integrable noise vector `E : Ω₀ → EuclideanSpace ℝ (Fin N)` on a probability
space, the variance of `ω ↦ a ⬝ᵥ (E ω : Fin N → ℝ)` equals the quadratic form
`a ⬝ᵥ (TauCeti.covMatrix (P.map E) *ᵥ a)`. -/
theorem variance_dotProduct_eq_covMatrix {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {E : Ω₀ → EuclideanSpace ℝ (Fin N)}
    (hE : MemLp E 2 P) (a : Fin N → ℝ) :
    variance (fun ω ↦ a ⬝ᵥ (E ω : Fin N → ℝ)) P =
      a ⬝ᵥ (TauCeti.covMatrix (P.map E) *ᵥ a) := by
  have hEm : AEMeasurable E P := hE.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map E) := (memLp_map_measure_iff aestronglyMeasurable_id hEm).2 hE
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 a
  have hlin_meas : AEMeasurable (fun u : EuclideanSpace ℝ (Fin N) ↦ ⟪x, u⟫_ℝ) (P.map E) :=
    (Continuous.measurable (continuous_const.inner continuous_id)).aemeasurable
  have hvar : variance (fun ω ↦ a ⬝ᵥ (E ω : Fin N → ℝ)) P =
      variance (fun u : EuclideanSpace ℝ (Fin N) ↦ ⟪x, u⟫_ℝ) (P.map E) := by
    rw [variance_map hlin_meas hEm]
    congr 1; ext ω; exact (inner_toLp_eq_dotProduct a (E ω)).symm
  rw [hvar, ← covarianceBilin_self hmap x, TauCeti.covarianceBilin_eq_covMatrix (P.map E) hmap x x]
  simp [x, PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- For any square-integrable noise vector `E : Ω₀ → EuclideanSpace ℝ (Fin N)` on a probability
space, there exists an upper-triangular matrix `Ω` with nonnegative diagonal such that
`Ωᵀ * Ω = TauCeti.covMatrix (P.map E)` and for every coefficient vector `a`, the variance of
`ω ↦ a ⬝ᵥ (E ω : Fin N → ℝ)` equals `‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2`. -/
theorem exists_upperTriangular_variance_eq {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {E : Ω₀ → EuclideanSpace ℝ (Fin N)}
    (hE : MemLp E 2 P) :
    ∃ Ω : Matrix (Fin N) (Fin N) ℝ,
      Ω.IsUpperTriangular ∧ (∀ i, 0 ≤ Ω i i) ∧
      Ωᵀ * Ω = TauCeti.covMatrix (P.map E) ∧
      ∀ a : Fin N → ℝ,
        variance (fun ω ↦ a ⬝ᵥ (E ω : Fin N → ℝ)) P = ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 := by
  have hEm : AEMeasurable E P := hE.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map E) := (memLp_map_measure_iff aestronglyMeasurable_id hEm).2 hE
  obtain ⟨Ω, htri, hdiag, hgram⟩ :=
    exists_upperTriangular_mul_self_of_posSemidef (TauCeti.posSemidef_covMatrix (P.map E) hmap)
  refine ⟨Ω, htri, hdiag, hgram, fun a ↦ ?_⟩
  rw [variance_dotProduct_eq_covMatrix hE a, dotProduct_mulVec_eq_norm_sq hgram a]

end VarianceDecomposition

/-! ### Constrained Optimization Problem and Minimum-Variance Coefficients -/

section MinVarianceOptimization

/-- Coefficient vector `a : Fin N → ℝ` is minimum-variance for covariance matrix `Ωhat`, grid
`x`, target `t₀`, and polynomial order `d` (`Π_{d-1}`) if `dotProductLin a` reproduces `Π_{d-1}`
at `(x, t₀)` and minimizes `b ⬝ᵥ (Ωhat *ᵥ b)` among all such reproducing coefficient vectors
`b`. -/
def IsMinVarCoeffs {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (t₀ : ℝ) (d : ℕ) (a : Fin N → ℝ) : Prop :=
  ReproducesPolyOrder (dotProductLin a) d x t₀ ∧
    ∀ b : Fin N → ℝ, ReproducesPolyOrder (dotProductLin b) d x t₀ →
      a ⬝ᵥ (Ωhat *ᵥ a) ≤ b ⬝ᵥ (Ωhat *ᵥ b)

/-- Definitional equation for `Papers.arxiv_2412_01287.IsMinVarCoeffs`. -/
theorem isMinVarCoeffs_def {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (t₀ : ℝ) (d : ℕ) (a : Fin N → ℝ) :
    IsMinVarCoeffs Ωhat x t₀ d a =
      (ReproducesPolyOrder (dotProductLin a) d x t₀ ∧
        ∀ b : Fin N → ℝ, ReproducesPolyOrder (dotProductLin b) d x t₀ →
          a ⬝ᵥ (Ωhat *ᵥ a) ≤ b ⬝ᵥ (Ωhat *ᵥ b)) := rfl

/-- Characterization of `Papers.arxiv_2412_01287.IsMinVarCoeffs`. -/
@[simp, grind =]
theorem isMinVarCoeffs_iff {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (t₀ : ℝ) (d : ℕ) (a : Fin N → ℝ) :
    IsMinVarCoeffs Ωhat x t₀ d a ↔
      ReproducesPolyOrder (dotProductLin a) d x t₀ ∧
        ∀ b : Fin N → ℝ, ReproducesPolyOrder (dotProductLin b) d x t₀ →
          a ⬝ᵥ (Ωhat *ᵥ a) ≤ b ⬝ᵥ (Ωhat *ᵥ b) := Iff.rfl

/-- Reformulation of `IsMinVarCoeffs` in terms of the Cholesky Euclidean norm `‖Ω a‖₂²` when
`Ωᵀ * Ω = Ωhat`. -/
theorem isMinVarCoeffs_iff_norm_sq_le {N : ℕ} {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ωᵀ * Ω = Ωhat) (x : Fin N → ℝ) (t₀ : ℝ) (d : ℕ) (a : Fin N → ℝ) :
    IsMinVarCoeffs Ωhat x t₀ d a ↔
      ReproducesPolyOrder (dotProductLin a) d x t₀ ∧
        ∀ b : Fin N → ℝ, ReproducesPolyOrder (dotProductLin b) d x t₀ →
          ‖WithLp.toLp 2 (Ω *ᵥ a)‖ ^ 2 ≤ ‖WithLp.toLp 2 (Ω *ᵥ b)‖ ^ 2 := by
  simp only [isMinVarCoeffs_iff, dotProduct_mulVec_eq_norm_sq hΩ]

end MinVarianceOptimization

/-! ### Vandermonde Reproduction Characterization and Smoothness -/

section VandermondeReproduction

/-- Rectangular `d × N` Vandermonde matrix with `(s, i)` entry `x i ^ s`. -/
def vandermondeRect {N : ℕ} (d : ℕ) (x : Fin N → ℝ) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun s i ↦ x i ^ (s : ℕ)

/-- Definitional equation for `Papers.arxiv_2412_01287.vandermondeRect`. -/
theorem vandermondeRect_def {N : ℕ} (d : ℕ) (x : Fin N → ℝ) :
    vandermondeRect d x = Matrix.of fun (s : Fin d) i ↦ x i ^ (s : ℕ) := rfl

/-- Entrywise evaluation of `vandermondeRect d x`. -/
@[simp, grind =]
theorem vandermondeRect_apply {N : ℕ} (d : ℕ) (x : Fin N → ℝ) (s : Fin d) (i : Fin N) :
    vandermondeRect d x s i = x i ^ (s : ℕ) := rfl

private lemma dotProduct_polyEvalVec_eq_sum_degreeLT {N d : ℕ} (a x : Fin N → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLT ℝ d) :
    a ⬝ᵥ polyEvalVec x P =
      ∑ s : Fin d, Polynomial.degreeLTEquiv ℝ d ⟨P, hP⟩ s * (vandermondeRect d x *ᵥ a) s := by
  have hsum : ∀ i : Fin N, a i * P.eval (x i) =
      ∑ s : Fin d, Polynomial.degreeLTEquiv ℝ d ⟨P, hP⟩ s * (x i ^ (s : ℕ) * a i) := by
    intro i
    rw [Polynomial.eval_eq_sum_degreeLTEquiv hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [dotProduct, polyEvalVec_apply, hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum]
  rfl

/-- `dotProductLin a` reproduces `Π_{d-1}` at `(x, t₀)` if and only if
`vandermondeRect d x *ᵥ a = fun s ↦ t₀ ^ (s : ℕ)`. -/
theorem reproducesPolyOrder_iff_vandermonde {N d : ℕ} {a x : Fin N → ℝ} {t₀ : ℝ} :
    ReproducesPolyOrder (dotProductLin a) d x t₀ ↔
      vandermondeRect d x *ᵥ a = fun s : Fin d ↦ t₀ ^ (s : ℕ) := by
  constructor
  · intro h
    ext s
    have hmem : (Polynomial.X ^ (s : ℕ) : ℝ[X]) ∈ Polynomial.degreeLT ℝ d := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr s.isLt
    simpa [dotProductLin_apply, dotProduct, Matrix.mulVec, vandermondeRect_apply, mul_comm] using
      h (Polynomial.X ^ (s : ℕ)) hmem
  · intro h P hP
    rw [dotProductLin_apply, dotProduct_polyEvalVec_eq_sum_degreeLT a x hP, h,
      Polynomial.eval_eq_sum_degreeLTEquiv hP]

/-- On an injective grid `x : Fin N → ℝ` with `d ≤ N`, multiplication by `vandermondeRect d x`
is surjective. -/
theorem surjective_mulVec_vandermondeRect {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) :
    Function.Surjective (vandermondeRect d x).mulVec := by
  intro y
  let x' : Fin d → ℝ := x ∘ Fin.castLE hd
  have hunit : IsUnit (Matrix.vandermonde x')ᵀ.det := isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hx.comp (Fin.castLE_injective hd))
  let u : Fin d → ℝ := (Matrix.vandermonde x')ᵀ⁻¹ *ᵥ y
  have hu : (Matrix.vandermonde x')ᵀ *ᵥ u = y := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let a : Fin N → ℝ := fun i ↦ if hi : (i : ℕ) < d then u ⟨i, hi⟩ else 0
  refine ⟨a, funext fun s ↦ ?_⟩
  let S : Finset (Fin N) := Finset.univ.image (Fin.castLE hd)
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ∉ S →
      vandermondeRect d x s i * a i = 0 := fun i _ hiS ↦ by
    have hnot : ¬ (i : ℕ) < d := fun hlt ↦
      hiS (Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [a, hnot]
  calc (vandermondeRect d x *ᵥ a) s = ∑ i : Fin N, vandermondeRect d x s i * a i := rfl
    _ = ∑ i ∈ S, vandermondeRect d x s i * a i :=
        (Finset.sum_subset (Finset.subset_univ S) hzero).symm
    _ = ∑ j : Fin d, (Matrix.vandermonde x')ᵀ s j * u j := by
        rw [Finset.sum_image fun j₁ _ j₂ _ hj ↦ Fin.castLE_injective hd hj]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [a, x']
    _ = y s := congrFun hu s

/-- When `d ≤ N` and `x` is injective, there exists a coefficient vector `a : Fin N → ℝ`
reproducing `Π_{d-1}` at `(x, t₀)`. -/
theorem exists_reproducesPolyOrder_of_le {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    ∃ a : Fin N → ℝ, ReproducesPolyOrder (dotProductLin a) d x t₀ := by
  obtain ⟨a, ha⟩ := surjective_mulVec_vandermondeRect hd hx (fun s : Fin d ↦ t₀ ^ (s : ℕ))
  exact ⟨a, reproducesPolyOrder_iff_vandermonde.mpr ha⟩

private lemma vandermondeRect_eq_transpose {d : ℕ} (x : Fin d → ℝ) :
    vandermondeRect d x = (Matrix.vandermonde x)ᵀ := by
  ext s i; simp

private lemma isUnit_det_vandermonde_transpose {d : ℕ} {x : Fin d → ℝ}
    (hx : Function.Injective x) : IsUnit (Matrix.vandermonde x)ᵀ.det :=
  isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

/-- When `d = N` and `x : Fin d → ℝ` is injective, `(Matrix.vandermonde x)ᵀ⁻¹ *ᵥ (t₀ ^ ·)`
reproduces `Π_{d-1}` at `(x, t₀)`. -/
theorem reproducesPolyOrder_vandermonde_transpose_inv_mulVec {d : ℕ} {x : Fin d → ℝ}
    (hx : Function.Injective x) (t₀ : ℝ) :
    ReproducesPolyOrder
      (dotProductLin ((Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ))) d x t₀ := by
  rw [reproducesPolyOrder_iff_vandermonde, vandermondeRect_eq_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_vandermonde_transpose hx), Matrix.one_mulVec]

/-- On an injective `d`-node grid `x : Fin d → ℝ`, any coefficient vector reproducing `Π_{d-1}` at
`(x, t₀)` equals `(Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s ↦ t₀ ^ (s : ℕ)`. -/
theorem eq_vandermonde_transpose_inv_mulVec_of_reproducesPolyOrder {d : ℕ} {x : Fin d → ℝ}
    (hx : Function.Injective x) {t₀ : ℝ} {a : Fin d → ℝ}
    (ha : ReproducesPolyOrder (dotProductLin a) d x t₀) :
    a = (Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ) := by
  rw [reproducesPolyOrder_iff_vandermonde, vandermondeRect_eq_transpose] at ha
  calc a = 1 *ᵥ a := (Matrix.one_mulVec a).symm
    _ = ((Matrix.vandermonde x)ᵀ⁻¹ * (Matrix.vandermonde x)ᵀ) *ᵥ a := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_det_vandermonde_transpose hx)]
    _ = (Matrix.vandermonde x)ᵀ⁻¹ *ᵥ ((Matrix.vandermonde x)ᵀ *ᵥ a) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ) := by rw [ha]

/-- When `N = d` and `x` is injective, there is a unique coefficient vector `a : Fin N → ℝ`
reproducing `Π_{d-1}` at `(x, t₀)`. -/
theorem existsUnique_reproducesPolyOrder_of_eq {N d : ℕ} {x : Fin N → ℝ}
    (hd : N = d) (hx : Function.Injective x) (t₀ : ℝ) :
    ∃! a : Fin N → ℝ, ReproducesPolyOrder (dotProductLin a) d x t₀ := by
  subst hd
  exact ⟨(Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin N ↦ t₀ ^ (s : ℕ),
    reproducesPolyOrder_vandermonde_transpose_inv_mulVec hx t₀,
    fun _ ha ↦ eq_vandermonde_transpose_inv_mulVec_of_reproducesPolyOrder hx ha⟩

/-- The affine subspace of coefficient vectors `a : Fin N → ℝ` whose linear functional
`dotProductLin a` reproduces `Π_{d-1}` at `(x, t₀)`. -/
def reproducingAffineSpace {N : ℕ} (d : ℕ) (x : Fin N → ℝ) (t₀ : ℝ) :
    AffineSubspace ℝ (Fin N → ℝ) where
  carrier := { a | ReproducesPolyOrder (dotProductLin a) d x t₀ }
  smul_vsub_vadd_mem' c a₁ a₂ a₃ ha₁ ha₂ ha₃ := by
    rw [Set.mem_ofPred_eq, reproducesPolyOrder_iff_vandermonde] at ha₁ ha₂ ha₃ ⊢
    change vandermondeRect d x *ᵥ (c • (a₁ - a₂) + a₃) = fun s : Fin d ↦ t₀ ^ (s : ℕ)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, ha₁, ha₂, ha₃, sub_self,
      smul_zero, zero_add]

/-- Definitional equation for `Papers.arxiv_2412_01287.reproducingAffineSpace`. -/
theorem reproducingAffineSpace_def {N : ℕ} (d : ℕ) (x : Fin N → ℝ) (t₀ : ℝ) :
    reproducingAffineSpace d x t₀ =
      { carrier := { a | ReproducesPolyOrder (dotProductLin a) d x t₀ }
        smul_vsub_vadd_mem' := fun c a₁ a₂ a₃ ha₁ ha₂ ha₃ ↦ by
          rw [Set.mem_ofPred_eq, reproducesPolyOrder_iff_vandermonde] at ha₁ ha₂ ha₃ ⊢
          change vandermondeRect d x *ᵥ (c • (a₁ - a₂) + a₃) = fun s : Fin d ↦ t₀ ^ (s : ℕ)
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, ha₁, ha₂, ha₃, sub_self,
            smul_zero, zero_add] } := rfl

/-- Membership in `reproducingAffineSpace d x t₀` holds iff `dotProductLin a` reproduces
`Π_{d-1}` at `(x, t₀)`. -/
@[simp, grind =]
theorem mem_reproducingAffineSpace_iff {N d : ℕ} {x : Fin N → ℝ} {t₀ : ℝ} {a : Fin N → ℝ} :
    a ∈ reproducingAffineSpace d x t₀ ↔ ReproducesPolyOrder (dotProductLin a) d x t₀ := Iff.rfl

/-- When `d ≤ N` and `x` is injective, `reproducingAffineSpace d x t₀` is nonempty. -/
theorem nonempty_reproducingAffineSpace {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    (reproducingAffineSpace d x t₀ : Set (Fin N → ℝ)).Nonempty :=
  exists_reproducesPolyOrder_of_le hd hx t₀

/-- Whenever `reproducingAffineSpace d x t₀` is nonempty, its direction submodule equals
`LinearMap.ker (vandermondeRect d x).mulVecLin`. -/
theorem direction_reproducingAffineSpace_of_nonempty {N d : ℕ} {x : Fin N → ℝ} {t₀ : ℝ}
    (hne : (reproducingAffineSpace d x t₀ : Set (Fin N → ℝ)).Nonempty) :
    (reproducingAffineSpace d x t₀).direction = LinearMap.ker (vandermondeRect d x).mulVecLin := by
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀_eq : vandermondeRect d x *ᵥ a₀ = fun s : Fin d ↦ t₀ ^ (s : ℕ) :=
    reproducesPolyOrder_iff_vandermonde.mp ha₀
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v ha₀, mem_reproducingAffineSpace_iff,
    reproducesPolyOrder_iff_vandermonde, LinearMap.mem_ker, Matrix.mulVecLin_apply, vadd_eq_add,
    Matrix.mulVec_add, ha₀_eq]
  exact ⟨fun h ↦ add_eq_right.mp h, fun h ↦ by rw [h, zero_add]⟩

/-- When `d ≤ N` and `x` is injective, the direction of `reproducingAffineSpace d x t₀` is
`LinearMap.ker (vandermondeRect d x).mulVecLin`. -/
theorem direction_reproducingAffineSpace {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    (reproducingAffineSpace d x t₀).direction = LinearMap.ker (vandermondeRect d x).mulVecLin :=
  direction_reproducingAffineSpace_of_nonempty (nonempty_reproducingAffineSpace hd hx t₀)

/-- Kernel vectors of `(vandermondeRect d x).mulVecLin` are precisely vectors orthogonal to the
evaluation subspace `polyEvalSubspace d x`. -/
theorem mem_ker_vandermondeRect_iff_forall_dotProduct_eq_zero {N d : ℕ} {x : Fin N → ℝ}
    {v : Fin N → ℝ} :
    v ∈ LinearMap.ker (vandermondeRect d x).mulVecLin ↔
      ∀ u ∈ polyEvalSubspace d x, v ⬝ᵥ u = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv u hu
    obtain ⟨P, hP, rfl⟩ := mem_polyEvalSubspace_iff.mp hu
    rw [dotProduct_polyEvalVec_eq_sum_degreeLT v x hP, hv]; simp
  · intro h; ext s
    have hs : polyEvalVec x (Polynomial.X ^ (s : ℕ)) ∈ polyEvalSubspace d x :=
      mem_polyEvalSubspace_iff.mpr ⟨Polynomial.X ^ (s : ℕ),
        Polynomial.mem_degreeLT.mpr (by simp), rfl⟩
    simpa [Matrix.mulVec, dotProduct, vandermondeRect_apply, mul_comm] using h _ hs

/-- When `d ≤ N` and `x : Fin N → ℝ` is injective, the affine space of coefficient vectors
reproducing `Π_{d-1}` has direction of dimension `N - d`. -/
theorem finrank_direction_reproducingAffineSpace {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    Module.finrank ℝ (reproducingAffineSpace d x t₀).direction = N - d := by
  rw [direction_reproducingAffineSpace hd hx t₀]
  have hrn := LinearMap.finrank_range_add_finrank_ker (vandermondeRect d x).mulVecLin
  have hrange : LinearMap.range (vandermondeRect d x).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_mulVec_vandermondeRect hd hx)
  rw [hrange, finrank_top, Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hrn
  omega

/-- The explicit Vandermonde inverse coefficient map `t₀ ↦ (Matrix.vandermonde x)ᵀ⁻¹ *ᵥ (t₀ ^ ·)`
is `C^∞` in `t₀`. -/
theorem contDiff_vandermonde_transpose_inv_mulVec {d : ℕ} (x : Fin d → ℝ) :
    ContDiff ℝ ⊤ fun t₀ : ℝ ↦
      (Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ) := by
  rw [contDiff_pi]; intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_id.pow (s : ℕ))

/-- For any fixed data vector `f : Fin d → ℝ`, the explicit Vandermonde approximant
`t₀ ↦ ((Matrix.vandermonde x)ᵀ⁻¹ *ᵥ (t₀ ^ ·)) ⬝ᵥ f` is `C^∞` in `t₀`. -/
theorem contDiff_vandermonde_transpose_inv_mulVec_dotProduct {d : ℕ} (x f : Fin d → ℝ) :
    ContDiff ℝ ⊤ fun t₀ : ℝ ↦
      ((Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ)) ⬝ᵥ f := by
  simp only [dotProduct]
  exact ContDiff.sum fun i _ ↦
    ((contDiff_pi.mp (contDiff_vandermonde_transpose_inv_mulVec x)) i).mul contDiff_const

/-- When `x : Fin d → ℝ` is injective, the unique reproducing coefficient vector `a(t₀)` is
`C^∞` as a function of `t₀`. -/
theorem contDiff_uniqueReproducingCoeffs {d : ℕ} {x : Fin d → ℝ} (hx : Function.Injective x)
    {a : ℝ → Fin d → ℝ}
    (ha : ∀ t₀ : ℝ, ReproducesPolyOrder (dotProductLin (a t₀)) d x t₀) :
    ContDiff ℝ ⊤ a := by
  have heq : a = fun t₀ : ℝ ↦ (Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ) :=
    funext fun t₀ ↦ eq_vandermonde_transpose_inv_mulVec_of_reproducesPolyOrder hx (ha t₀)
  exact heq ▸ contDiff_vandermonde_transpose_inv_mulVec x

/-- For any data vector `f : Fin d → ℝ` on an injective grid `x : Fin d → ℝ`, the unique
reproducing linear approximant `t₀ ↦ a(t₀) ⬝ᵥ f` is `C^∞` as a function of `t₀`. -/
theorem contDiff_uniqueReproducingCoeffs_dotProduct {d : ℕ} {x : Fin d → ℝ}
    (hx : Function.Injective x) {a : ℝ → Fin d → ℝ}
    (ha : ∀ t₀ : ℝ, ReproducesPolyOrder (dotProductLin (a t₀)) d x t₀) (f : Fin d → ℝ) :
    ContDiff ℝ ⊤ fun t₀ : ℝ ↦ a t₀ ⬝ᵥ f := by
  have heq : (fun t₀ : ℝ ↦ a t₀ ⬝ᵥ f) =
      fun t₀ : ℝ ↦ ((Matrix.vandermonde x)ᵀ⁻¹ *ᵥ fun s : Fin d ↦ t₀ ^ (s : ℕ)) ⬝ᵥ f :=
    funext fun t₀ ↦ by rw [eq_vandermonde_transpose_inv_mulVec_of_reproducesPolyOrder hx (ha t₀)]
  exact heq ▸ contDiff_vandermonde_transpose_inv_mulVec_dotProduct x f

end VandermondeReproduction

end Papers.arxiv_2412_01287
