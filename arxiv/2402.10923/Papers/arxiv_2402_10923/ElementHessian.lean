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

public import Papers.arxiv_2402_10923.ElementDefs
public import Papers.arxiv_2402_10923.OptimizationStep

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Analytical $2 \times 2$ Neo-Hookean Element Hessian Blocks and Spectral Stability

This module formalizes under standard Lean axioms the analytical second-order derivative blocks
of the planar uniform-strain triangular element energy for the compressible neo-Hookean law:
- Deformed-position orientation sign (`deformedVertexEpsilon`) and `triVertexEpsilon` equivalence.
- Shear/bulk energy split (`elemMuEnergy`, `elemKEnergy`, `elemEnergy_neoHookean_eq`) and 6-DOF
  Euclidean packaging (`elemVecToNodes`, `nodesToElemVec`, `elemEnergyVec`).
- $C^2$ regularity (`contDiffAt_elemEnergyVec_neoHookean`), gradient
  (`gradient_elemEnergyVec_neoHookean`), nodal Fréchet derivative
  (`fderiv_elemNodalGradFormula_neoHookean`), and `hessianMat_elemEnergyVec_neoHookean`.
- Block symmetry, translational nullspace, $\mathrm{SO}(2)$ covariance
  (`elemHessianBlock_comp_isSO2`), and `posSemidef_hessianMat_elemEnergyVec_neoHookean`.

## Main declarations

- `Papers.arxiv_2402_10923.deformedVertexEpsilon`,
  `Papers.arxiv_2402_10923.deformedVertexEpsilon_def`,
  `Papers.arxiv_2402_10923.deformedVertexEpsilon_self`,
  `Papers.arxiv_2402_10923.deformedVertexEpsilon_eq_triVertexEpsilon`:
  deformed-position orientation sign $\epsilon(\varphi^{k_1}, \varphi^{k_2})$ and equality with
  `triVertexEpsilon` on nondegenerate triangles.
- `Papers.arxiv_2402_10923.elemMuEnergy`, `Papers.arxiv_2402_10923.elemMuEnergy_def`,
  `Papers.arxiv_2402_10923.elemKEnergy`, `Papers.arxiv_2402_10923.elemKEnergy_def`,
  `Papers.arxiv_2402_10923.elemEnergy_neoHookean_eq`:
  isochoric shear and volumetric bulk split of `elemEnergy (neoHookeanEnergy μ K)`.
- `Papers.arxiv_2402_10923.elemVecToNodes`, `Papers.arxiv_2402_10923.elemVecToNodes_apply`,
  `Papers.arxiv_2402_10923.nodesToElemVec`, `Papers.arxiv_2402_10923.nodesToElemVec_apply`,
  `Papers.arxiv_2402_10923.elemVecToNodes_nodesToElemVec`,
  `Papers.arxiv_2402_10923.nodesToElemVec_elemVecToNodes`,
  `Papers.arxiv_2402_10923.inner_nodesToElemVec`,
  `Papers.arxiv_2402_10923.norm_nodesToElemVec_sq`,
  `Papers.arxiv_2402_10923.elemEnergyVec`, `Papers.arxiv_2402_10923.elemEnergyVec_def`,
  `Papers.arxiv_2402_10923.elemEnergyVec_nodesToElemVec`:
  6-DOF Euclidean packaging and inner-product/norm preservation.
- `Papers.arxiv_2402_10923.contDiffAt_elemEnergyVec_neoHookean`,
  `Papers.arxiv_2402_10923.gradient_elemEnergyVec_neoHookean`,
  `Papers.arxiv_2402_10923.fderiv_elemNodalGradFormula_neoHookean`,
  `Papers.arxiv_2402_10923.hessianMat_elemEnergyVec_neoHookean`:
  $C^2$ regularity, Euclidean gradient, nodal Fréchet derivative, and entrywise identification of
  `Optimization.hessianMat` with `elemHessianBlock`.
- `Papers.arxiv_2402_10923.transpose_elemHessianMuBlock`,
  `Papers.arxiv_2402_10923.transpose_elemHessianKBlock`,
  `Papers.arxiv_2402_10923.transpose_elemHessianBlock`,
  `Papers.arxiv_2402_10923.sum_elemHessianBlock_right`,
  `Papers.arxiv_2402_10923.sum_elemHessianBlock_left`,
  `Papers.arxiv_2402_10923.elemHessianBlock_comp_isSO2`,
  `Papers.arxiv_2402_10923.posSemidef_hessianMat_elemEnergyVec_neoHookean`:
  block symmetry, translational nullspace, $\mathrm{SO}(2)$ conjugation covariance, and
  positive semidefiniteness at any stress-free $\mathrm{SO}(2)$ state.

## Source correspondence
Section 3.2 (`\label{total_H}`, lines 352–378) of
`elsarticle-template-harv_hidden.tex` (`arXiv:2402.10923`).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_10923

open Filter Function InnerProductSpace Set
open scoped ContDiff Gradient Matrix Topology

/-! ### 1. Deformed-Position Orientation Sign and Equivalence on Nondegenerate Triangles -/

/-- Deformed-position orientation sign $\epsilon(\varphi^{k_1}, \varphi^{k_2})$. -/
def deformedVertexEpsilon (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) : ℝ :=
  if φ k₁ = φ k₂ then 0 else if φ k₁ = φ (triVertexPlus k₂) then -1 else 1
/-- Definitional expansion of `deformedVertexEpsilon`. -/
lemma deformedVertexEpsilon_def (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    deformedVertexEpsilon φ k₁ k₂ =
      if φ k₁ = φ k₂ then 0 else if φ k₁ = φ (triVertexPlus k₂) then -1 else 1 := by rfl
/-- At coinciding vertex indices, `deformedVertexEpsilon` vanishes identically. -/
@[simp, grind =] lemma deformedVertexEpsilon_self (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 3) : deformedVertexEpsilon φ k k = 0 := by simp [deformedVertexEpsilon]
/-- On nondegenerate deformed triangles, `deformedVertexEpsilon` equals `triVertexEpsilon`. -/
theorem deformedVertexEpsilon_eq_triVertexEpsilon {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hφ : (triEdgeMat φ 0).det ≠ 0) (k₁ k₂ : Fin 3) :
    deformedVertexEpsilon φ k₁ k₂ = triVertexEpsilon k₁ k₂ := by
  simp only [deformedVertexEpsilon_def, triVertexEpsilon_def,
    (injective_of_det_triEdgeMat_ne_zero hφ).eq_iff]

/-! ### 2. Shear and Bulk Element Energies and 6-DOF Coordinate Packaging -/

/-- Isochoric shear element energy factor $E_\mu^\alpha$. -/
def elemMuEnergy (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  growthJacobian G * (((elemElasticDeformation X φ G).det)⁻¹ *
    ((elemElasticDeformation X φ G)ᵀ * elemElasticDeformation X φ G).trace - 2) * triSignedArea X
/-- Definitional formula for `elemMuEnergy`. -/
lemma elemMuEnergy_def (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : elemMuEnergy X G φ = growthJacobian G *
      (((elemElasticDeformation X φ G).det)⁻¹ * ((elemElasticDeformation X φ G)ᵀ *
        elemElasticDeformation X φ G).trace - 2) * triSignedArea X := by rfl
/-- Volumetric bulk element energy factor $E_K^\alpha$. -/
def elemKEnergy (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  growthJacobian G * ((elemElasticDeformation X φ G).det - 1) ^ 2 * triSignedArea X
/-- Definitional formula for `elemKEnergy`. -/
lemma elemKEnergy_def (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : elemKEnergy X G φ =
      growthJacobian G * ((elemElasticDeformation X φ G).det - 1) ^ 2 * triSignedArea X := by rfl
/-- Additive split of neo-Hookean element energy into shear and bulk terms. -/
theorem elemEnergy_neoHookean_eq (μ K : ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    elemEnergy (neoHookeanEnergy μ K) X G φ =
      (μ / 2) * elemMuEnergy X G φ + (K / 2) * elemKEnergy X G φ := by
  rw [elemEnergy_def, neoHookeanEnergy_def, elemMuEnergy_def, elemKEnergy_def]; ring

/-- Unpacks `v : EuclideanSpace ℝ (Fin 3 × Fin 2)` into three planar nodal position vectors. -/
def elemVecToNodes (v : EuclideanSpace ℝ (Fin 3 × Fin 2)) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ v (k, i)
/-- Coordinate evaluation of `elemVecToNodes`. -/
@[simp, grind =] lemma elemVecToNodes_apply (v : EuclideanSpace ℝ (Fin 3 × Fin 2)) (k : Fin 3)
    (i : Fin 2) : elemVecToNodes v k i = v (k, i) := by rfl
/-- Packs three planar nodal position vectors into `EuclideanSpace ℝ (Fin 3 × Fin 2)`. -/
def nodesToElemVec (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3 × Fin 2) := WithLp.toLp 2 fun p ↦ φ p.1 p.2
/-- Coordinate evaluation of `nodesToElemVec`. -/
@[simp, grind =] lemma nodesToElemVec_apply (φ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (p : Fin 3 × Fin 2) : nodesToElemVec φ p = φ p.1 p.2 := by rfl
/-- `elemVecToNodes` is a left inverse of `nodesToElemVec`. -/
@[simp, grind =] lemma elemVecToNodes_nodesToElemVec (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    elemVecToNodes (nodesToElemVec φ) = φ := by ext k i; rfl
/-- `nodesToElemVec` is a right inverse of `elemVecToNodes`. -/
@[simp, grind =] lemma nodesToElemVec_elemVecToNodes (v : EuclideanSpace ℝ (Fin 3 × Fin 2)) :
    nodesToElemVec (elemVecToNodes v) = v := by ext ⟨k, i⟩; rfl
/-- Euclidean inner-product preservation under `nodesToElemVec`. -/
theorem inner_nodesToElemVec (φ ψ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ⟪nodesToElemVec φ, nodesToElemVec ψ⟫_ℝ = ∑ k : Fin 3, ⟪φ k, ψ k⟫_ℝ := by
  simp only [PiLp.inner_apply, nodesToElemVec_apply, Fintype.sum_prod_type]
/-- Squared Euclidean norm identity `‖nodesToElemVec φ‖ ^ 2 = ∑ k, ‖φ k‖ ^ 2`. -/
theorem norm_nodesToElemVec_sq (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    ‖nodesToElemVec φ‖ ^ 2 = ∑ k : Fin 3, ‖φ k‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_nodesToElemVec]

/-- Element energy viewed as a scalar function on `EuclideanSpace ℝ (Fin 3 × Fin 2)`. -/
def elemEnergyVec (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 3 × Fin 2)) : ℝ :=
  elemEnergy W X G (elemVecToNodes v)
/-- Definitional formula for `elemEnergyVec`. -/
lemma elemEnergyVec_def (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 3 × Fin 2)) :
    elemEnergyVec W X G v = elemEnergy W X G (elemVecToNodes v) := by rfl
/-- Evaluating `elemEnergyVec` on `nodesToElemVec φ` recovers `elemEnergy W X G φ`. -/
@[simp, grind =] lemma elemEnergyVec_nodesToElemVec (W : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    elemEnergyVec W X G (nodesToElemVec φ) = elemEnergy W X G φ := by
  rw [elemEnergyVec_def, elemVecToNodes_nodesToElemVec]

/-! ### 3. Exact Fréchet Derivatives and $2 \times 2$ Neo-Hookean Element Hessian Blocks -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E6 := EuclideanSpace ℝ (Fin 3 × Fin 2)
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
@[simp] private lemma inner_nodesToElemVec_left (u : Fin 3 → E2) (w : E6) :
    ⟪nodesToElemVec u, w⟫_ℝ = ∑ k : Fin 3, ⟪u k, elemVecToNodes w k⟫_ℝ := by
  conv_lhs => rw [← nodesToElemVec_elemVecToNodes w, inner_nodesToElemVec]
private lemma toEuclideanLin_mul (A B : Mat2) (u : E2) :
    Matrix.toEuclideanLin (A * B) u = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
private def refEdgeCoord : Fin 3 → E2
  | 0 => WithLp.toLp 2 ![-1, -1] | 1 => WithLp.toLp 2 ![1, 0] | 2 => WithLp.toLp 2 ![0, 1]
private lemma triEdgeMat_eq_sum_vecMulVec (ψ : Fin 3 → E2) :
    triEdgeMat ψ 0 = ∑ k : Fin 3, Matrix.vecMulVec (ψ k).ofLp (refEdgeCoord k).ofLp := by
  ext i j; rw [Matrix.sum_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [refEdgeCoord, Matrix.vecMulVec_apply] <;> ring
private lemma transpose_triEdgeMat_mulVec_oppEdgePerp (φ : Fin 3 → E2) (k : Fin 3) :
    Matrix.toEuclideanLin (triEdgeMat φ 0)ᵀ (oppEdgePerp φ k) =
      (triEdgeMat φ 0).det • refEdgeCoord k := by
  ext i; fin_cases k <;> fin_cases i <;> simp [refEdgeCoord, Matrix.det_fin_two,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] <;> ring
private lemma triEdgeMat_mul_inv_transpose_refEdgeCoord (X : Fin 3 → E2) (G : Mat2)
    (φ : Fin 3 → E2) (k : Fin 3) :
    (triEdgeMat φ 0).det • Matrix.toEuclideanLin (triEdgeMat φ 0) (Matrix.toEuclideanLin
      (((triEdgeMat X 0)⁻¹ * G⁻¹) * ((triEdgeMat X 0)⁻¹ * G⁻¹)ᵀ) (refEdgeCoord k)) =
      Matrix.toEuclideanLin (leftCauchyGreen (elemElasticDeformation X φ G))
        (oppEdgePerp φ k) := by
  set C := (triEdgeMat X 0)⁻¹ * G⁻¹
  rw [show leftCauchyGreen (elemElasticDeformation X φ G) = triEdgeMat φ 0 * ((C * Cᵀ) *
    (triEdgeMat φ 0)ᵀ) by simp [leftCauchyGreen_def, elemElasticDeformation_def, C,
      Matrix.transpose_mul, Matrix.mul_assoc], toEuclideanLin_mul _ ((C * Cᵀ) * _),
    toEuclideanLin_mul (C * Cᵀ), transpose_triEdgeMat_mulVec_oppEdgePerp, map_smul, map_smul]
private lemma oppEdgePerp_eq_sum_rotQuarterFinTwo (ψ : Fin 3 → E2) (k₁ : Fin 3) :
    oppEdgePerp ψ k₁ = ∑ k₂ : Fin 3,
      triVertexEpsilon k₁ k₂ • Matrix.toEuclideanLin Matrix.rotQuarterFinTwo (ψ k₂) := by
  ext i; rw [Fin.sum_univ_three]; fin_cases k₁ <;> fin_cases i <;>
    simp [triVertexEpsilon_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] <;> ring
private lemma frobInner_vecMulVec (A : Mat2) (u v : E2) :
    Matrix.frobInner A (Matrix.vecMulVec u.ofLp v.ofLp) =
      ⟪Matrix.toEuclideanLin A v, u⟫_ℝ := by
  rw [Matrix.frobInner_fin_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
private lemma toEuclideanLin_vecMulVec (u v w : E2) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp v.ofLp) w = ⟪v, w⟫_ℝ • u := by
  ext i; rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;>
    simp [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] <;> ring
private lemma symm_fin_two_adjugate_identity {B : Mat2} (hB : B.IsSymm) (u v : E2) :
    ⟪u, Matrix.toEuclideanLin B v⟫_ℝ • (1 : Mat2) -
        Matrix.vecMulVec (Matrix.toEuclideanLin B u).ofLp v.ofLp -
        Matrix.vecMulVec u.ofLp (Matrix.toEuclideanLin B v).ofLp +
        B.trace • Matrix.vecMulVec u.ofLp v.ofLp =
      ⟪u, v⟫_ℝ • B.adjugate := by
  have h10 : B 1 0 = B 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hB 0) 1
  rw [show B.adjugate = (Matrix.cofactorFinTwo B)ᵀ by
    rw [Matrix.cofactorFinTwo_eq_transpose_adjugate, Matrix.transpose_transpose]]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, h10] <;> ring
private def nodeProjCLM (k : Fin 3) : E6 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ elemVecToNodes v k
      map_add' := fun _ _ ↦ by ext i; rfl, map_smul' := fun _ _ ↦ by ext i; rfl }
@[simp] private lemma nodeProjCLM_apply (k : Fin 3) (v : E6) :
    nodeProjCLM k v = elemVecToNodes v k := by rfl
private def nodeEmbedCLM (k : Fin 3) : E2 →L[ℝ] E6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ nodesToElemVec fun j ↦ if j = k then u else 0
      map_add' := fun _ _ ↦ by ext ⟨j, i⟩; by_cases hj : j = k <;> simp [hj]
      map_smul' := fun _ _ ↦ by ext ⟨j, i⟩; by_cases hj : j = k <;> simp [hj] }
@[simp] private lemma elemVecToNodes_nodeEmbedCLM (k j : Fin 3) (u : E2) :
    elemVecToNodes (nodeEmbedCLM k u) j = if j = k then u else 0 := by
  ext i; by_cases hj : j = k <;> simp [nodeEmbedCLM, hj]
private lemma sum_nodeEmbedCLM (φ : Fin 3 → E2) :
    ∑ k : Fin 3, nodeEmbedCLM k (φ k) = nodesToElemVec φ := by
  ext ⟨j, i⟩; rw [Fin.sum_univ_three]; fin_cases j <;> simp [nodeEmbedCLM]
private def oppEdgePerpCLM (k₁ : Fin 3) : E6 →L[ℝ] E2 :=
  ∑ k₂ : Fin 3, triVertexEpsilon k₁ k₂ •
    (Matrix.toEuclideanLin Matrix.rotQuarterFinTwo).toContinuousLinearMap.comp (nodeProjCLM k₂)
@[simp] private lemma oppEdgePerpCLM_apply (k₁ : Fin 3) (v : E6) :
    oppEdgePerpCLM k₁ v = oppEdgePerp (elemVecToNodes v) k₁ := by
  simpa [oppEdgePerpCLM] using (oppEdgePerp_eq_sum_rotQuarterFinTwo (elemVecToNodes v) k₁).symm
private def triEdgeMatEvalCLM (u : E2) : E6 →L[ℝ] E2 :=
  ∑ k₂ : Fin 3, ⟪refEdgeCoord k₂, u⟫_ℝ • nodeProjCLM k₂
@[simp] private lemma triEdgeMatEvalCLM_apply (u : E2) (v : E6) :
    triEdgeMatEvalCLM u v = Matrix.toEuclideanLin (triEdgeMat (elemVecToNodes v) 0) u := by
  rw [triEdgeMat_eq_sum_vecMulVec (elemVecToNodes v), Fin.sum_univ_three]
  simp [triEdgeMatEvalCLM, Fin.sum_univ_three, toEuclideanLin_vecMulVec]
private def edgeEntryCLM (i j : Fin 2) : E6 →L[ℝ] ℝ :=
  if j = 0 then EuclideanSpace.proj (𝕜 := ℝ) (1, i) - EuclideanSpace.proj (𝕜 := ℝ) (0, i)
  else EuclideanSpace.proj (𝕜 := ℝ) (2, i) - EuclideanSpace.proj (𝕜 := ℝ) (0, i)
@[simp] private lemma edgeEntryCLM_apply (i j : Fin 2) (v : E6) :
    edgeEntryCLM i j v = triEdgeMat (elemVecToNodes v) 0 i j := by
  fin_cases j <;> simp [edgeEntryCLM]
private def feEntryCLM (X : Fin 3 → E2) (G : Mat2) (i j : Fin 2) : E6 →L[ℝ] ℝ :=
  ((triEdgeMat X 0)⁻¹ * G⁻¹) 0 j • edgeEntryCLM i 0 +
    ((triEdgeMat X 0)⁻¹ * G⁻¹) 1 j • edgeEntryCLM i 1
@[simp] private lemma feEntryCLM_apply (X : Fin 3 → E2) (G : Mat2) (i j : Fin 2) (v : E6) :
    feEntryCLM X G i j v = elemElasticDeformation X (elemVecToNodes v) G i j := by
  simp [feEntryCLM, elemElasticDeformation_def, Matrix.mul_apply, Fin.sum_univ_two]; ring
private lemma contDiff_det_triEdgeMat_vec :
    ContDiff ℝ ∞ (fun y : E6 ↦ (triEdgeMat (elemVecToNodes y) 0).det) := by
  rw [show (fun y : E6 ↦ (triEdgeMat (elemVecToNodes y) 0).det) = fun y ↦
    edgeEntryCLM 0 0 y * edgeEntryCLM 1 1 y - edgeEntryCLM 0 1 y * edgeEntryCLM 1 0 y from
      funext fun y ↦ by simp [Matrix.det_fin_two]]
  exact ((edgeEntryCLM 0 0).contDiff.mul (edgeEntryCLM 1 1).contDiff).sub
    ((edgeEntryCLM 0 1).contDiff.mul (edgeEntryCLM 1 0).contDiff)
private lemma hasFDerivAt_det_triEdgeMat (φ : Fin 3 → E2) :
    HasFDerivAt (fun y ↦ (triEdgeMat (elemVecToNodes y) 0).det)
      (toDual ℝ E6 (nodesToElemVec (oppEdgePerp φ))) (nodesToElemVec φ) := by
  rw [show (fun y ↦ (triEdgeMat (elemVecToNodes y) 0).det) = fun y ↦
    edgeEntryCLM 0 0 y * edgeEntryCLM 1 1 y - edgeEntryCLM 0 1 y * edgeEntryCLM 1 0 y from
      funext fun y ↦ by simp [Matrix.det_fin_two]]
  refine (((edgeEntryCLM 0 0).hasFDerivAt.fun_mul (edgeEntryCLM 1 1).hasFDerivAt).fun_sub
    ((edgeEntryCLM 0 1).hasFDerivAt.fun_mul (edgeEntryCLM 1 0).hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by
        simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
        ring)
private lemma hasFDerivAt_trace_elemElasticDeformation
    (X : Fin 3 → E2) (G : Mat2) {φ : Fin 3 → E2} (hφ : (triEdgeMat φ 0).det ≠ 0) :
    HasFDerivAt (fun y ↦ ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
        elemElasticDeformation X (elemVecToNodes y) G).trace)
      (toDual ℝ E6 (nodesToElemVec fun k ↦ (2 / (triEdgeMat φ 0).det) • Matrix.toEuclideanLin
        (leftCauchyGreen (elemElasticDeformation X φ G)) (oppEdgePerp φ k)))
      (nodesToElemVec φ) := by
  let f := feEntryCLM X G
  rw [show (fun y ↦ ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
      elemElasticDeformation X (elemVecToNodes y) G).trace) =
    fun y ↦ f 0 0 y ^ 2 + f 0 1 y ^ 2 + f 1 0 y ^ 2 + f 1 1 y ^ 2 from funext fun y ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.frobInner_def, Matrix.frobInner_self_fin_two]; simp [f]]
  refine (((((f 0 0).hasFDerivAt.pow 2).fun_add ((f 0 1).hasFDerivAt.pow 2)).fun_add
    ((f 1 0).hasFDerivAt.pow 2)).fun_add ((f 1 1).hasFDerivAt.pow 2)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
  set ψ := elemVecToNodes w; set C := (triEdgeMat X 0)⁻¹ * G⁻¹
  have hterm : ∀ k : Fin 3,
      Matrix.frobInner (triEdgeMat φ 0 * (C * Cᵀ))
          (Matrix.vecMulVec (ψ k).ofLp (refEdgeCoord k).ofLp) =
        ((triEdgeMat φ 0).det)⁻¹ * ⟪Matrix.toEuclideanLin
          (leftCauchyGreen (elemElasticDeformation X φ G)) (oppEdgePerp φ k), ψ k⟫_ℝ := fun k ↦ by
    rw [frobInner_vecMulVec, toEuclideanLin_mul,
      ← inv_smul_smul₀ hφ (Matrix.toEuclideanLin (triEdgeMat φ 0) _),
      triEdgeMat_mul_inv_transpose_refEdgeCoord, real_inner_smul_left]
  suffices h : 2 * Matrix.frobInner (elemElasticDeformation X φ G)
      (elemElasticDeformation X ψ G) = ∑ k : Fin 3, ⟪(2 / (triEdgeMat φ 0).det) •
        Matrix.toEuclideanLin (leftCauchyGreen (elemElasticDeformation X φ G))
          (oppEdgePerp φ k), ψ k⟫_ℝ by
    simp only [f, add_apply, smul_apply, feEntryCLM_apply, elemVecToNodes_nodesToElemVec,
      toDual_apply_apply, inner_nodesToElemVec_left, show elemVecToNodes w = ψ from rfl, ← h,
      Matrix.frobInner_fin_two, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      smul_eq_mul]; ring
  rw [show Matrix.frobInner (elemElasticDeformation X φ G) (elemElasticDeformation X ψ G) =
      Matrix.frobInner (triEdgeMat φ 0 * (C * Cᵀ)) (triEdgeMat ψ 0) by
    simp only [Matrix.frobInner_def, elemElasticDeformation_def, C, Matrix.transpose_mul,
      Matrix.mul_assoc], triEdgeMat_eq_sum_vecMulVec ψ, Fin.sum_univ_three,
    Fin.sum_univ_three, Matrix.frobInner_add_right, Matrix.frobInner_add_right, hterm 0, hterm 1,
    hterm 2]
  simp only [real_inner_smul_left]; field_simp [hφ]

/-- $C^2$ regularity of `elemEnergyVec (neoHookeanEnergy μ K) X G` on nonsingular states. -/
theorem contDiffAt_elemEnergyVec_neoHookean (μ K : ℝ) {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0) :
    ContDiffAt ℝ 2 (elemEnergyVec (neoHookeanEnergy μ K) X G) (nodesToElemVec φ) := by
  have hJg : growthJacobian G ≠ 0 := by rwa [growthJacobian_def]
  have hFe_det : (elemElasticDeformation X φ G).det ≠ 0 :=
    (det_elemElasticDeformation hX hG φ).symm ▸ div_ne_zero hφ (mul_ne_zero hJg hX)
  let f := feEntryCLM X G
  have hdet_s : ContDiff ℝ ∞ (fun y ↦ (elemElasticDeformation X (elemVecToNodes y) G).det) := by
    rw [funext fun y ↦ det_elemElasticDeformation hX hG (elemVecToNodes y)]
    exact contDiff_det_triEdgeMat_vec.div_const _
  have htr_s : ContDiff ℝ ∞ (fun y ↦ ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
      elemElasticDeformation X (elemVecToNodes y) G).trace) := by
    rw [show (fun y ↦ ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
        elemElasticDeformation X (elemVecToNodes y) G).trace) =
      fun y ↦ f 0 0 y ^ 2 + f 0 1 y ^ 2 + f 1 0 y ^ 2 + f 1 1 y ^ 2 from funext fun y ↦ by
        rw [Matrix.trace_mul_comm, ← Matrix.frobInner_def, Matrix.frobInner_self_fin_two]
        simp [f]]
    exact ((((f 0 0).contDiff.pow 2).add ((f 0 1).contDiff.pow 2)).add
      ((f 1 0).contDiff.pow 2)).add ((f 1 1).contDiff.pow 2)
  have hinv_at := hdet_s.contDiffAt.inv (x := nodesToElemVec φ) (by simpa using hFe_det)
  rw [show elemEnergyVec (neoHookeanEnergy μ K) X G = fun y ↦ growthJacobian G *
    ((μ / 2) * (((elemElasticDeformation X (elemVecToNodes y) G).det)⁻¹ *
      ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
        elemElasticDeformation X (elemVecToNodes y) G).trace - 2) +
      (K / 2) * ((elemElasticDeformation X (elemVecToNodes y) G).det - 1) ^ 2) * triSignedArea X
    from funext fun y ↦ by rw [elemEnergyVec_def, elemEnergy_def, neoHookeanEnergy_def]]
  exact ((contDiffAt_const.mul ((contDiffAt_const.mul ((hinv_at.mul htr_s.contDiffAt).sub
    contDiffAt_const)).add (contDiffAt_const.mul ((hdet_s.contDiffAt.sub contDiffAt_const).pow
      2)))).mul contDiffAt_const).of_le (by simp)

/-- Closed-form Euclidean gradient of `elemEnergyVec (neoHookeanEnergy μ K) X G`. -/
theorem gradient_elemEnergyVec_neoHookean (μ K : ℝ) {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0) :
    gradient (elemEnergyVec (neoHookeanEnergy μ K) X G) (nodesToElemVec φ) =
      nodesToElemVec (elemNodalGradFormula (neoHookeanEnergy μ K) X G φ) := by
  have hJg : growthJacobian G ≠ 0 := by rwa [growthJacobian_def]
  set c₀ := (growthJacobian G * (triEdgeMat X 0).det)⁻¹; set Fe := elemElasticDeformation X φ G
  have hFe_eq : Fe.det = c₀ * (triEdgeMat φ 0).det := by
    rw [det_elemElasticDeformation hX hG, div_eq_inv_mul ((triEdgeMat φ 0).det)]
  have hFe_ne : Fe.det ≠ 0 := hFe_eq ▸ mul_ne_zero (inv_ne_zero (mul_ne_zero hJg hX)) hφ
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [show elemEnergyVec (neoHookeanEnergy μ K) X G = fun y ↦ growthJacobian G *
    ((μ / 2) * (((c₀ * (triEdgeMat (elemVecToNodes y) 0).det)⁻¹ *
      ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
        elemElasticDeformation X (elemVecToNodes y) G).trace) - 2) +
      (K / 2) * (c₀ * (triEdgeMat (elemVecToNodes y) 0).det - 1) ^ 2) * triSignedArea X from
    funext fun y ↦ by rw [elemEnergyVec_def, elemEnergy_def, neoHookeanEnergy_def,
      det_elemElasticDeformation hX hG, div_eq_inv_mul ((triEdgeMat _ 0).det)]]
  have hd_j := (hasFDerivAt_det_triEdgeMat φ).const_mul c₀
  have hd_inv := (hasDerivAt_inv (by simpa [← hFe_eq] using hFe_ne)).comp_hasFDerivAt
    (nodesToElemVec φ) hd_j
  refine ((((((hd_inv.fun_mul (hasFDerivAt_trace_elemElasticDeformation X G hφ)).sub_const 2
    |>.const_mul (μ / 2)).fun_add (((hd_j.sub_const 1).pow 2).const_mul (K / 2))).const_mul
      (growthJacobian G)).mul_const (triSignedArea X))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, toDual_apply_apply, Function.comp_apply,
    elemVecToNodes_nodesToElemVec, inner_nodesToElemVec_left, Fin.sum_univ_three,
    elemNodalGradFormula_def, cauchyStress_neoHookeanEnergy μ K hFe_ne,
    show elemElasticDeformation X φ G = Fe from rfl, Matrix.trace_mul_comm Feᵀ Fe, hFe_eq,
    leftCauchyGreen_def, triSignedArea_def, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, c₀]
  field_simp [hφ, hJg, hX]; ring

private def elemNodalHessianRowCLM (μ K : ℝ) (X : Fin 3 → E2) (G : Mat2) (φ : Fin 3 → E2)
    (k₁ : Fin 3) : E6 →L[ℝ] E2 :=
  ∑ k₂ : Fin 3, (Matrix.toEuclideanLin
    (elemHessianBlock μ K X G φ k₁ k₂)).toContinuousLinearMap.comp (nodeProjCLM k₂)
@[simp] private lemma elemNodalHessianRowCLM_apply (μ K : ℝ) (X : Fin 3 → E2) (G : Mat2)
    (φ : Fin 3 → E2) (k₁ : Fin 3) (w : E6) : elemNodalHessianRowCLM μ K X G φ k₁ w =
      ∑ k₂ : Fin 3, Matrix.toEuclideanLin (elemHessianBlock μ K X G φ k₁ k₂)
        (elemVecToNodes w k₂) := by simp [elemNodalHessianRowCLM]
private lemma hasFDerivAt_elemNodalGradFormula_neoHookean_vec (μ K : ℝ)
    {X : Fin 3 → E2} (hX : (triEdgeMat X 0).det ≠ 0) {G : Mat2} (hG : G.det ≠ 0)
    {φ : Fin 3 → E2} (hφ : (triEdgeMat φ 0).det ≠ 0) (k₁ : Fin 3) :
    HasFDerivAt (fun y : E6 ↦
        elemNodalGradFormula (neoHookeanEnergy μ K) X G (elemVecToNodes y) k₁)
      (elemNodalHessianRowCLM μ K X G φ k₁) (nodesToElemVec φ) := by
  have hJg : growthJacobian G ≠ 0 := by rwa [growthJacobian_def]
  set C := (triEdgeMat X 0)⁻¹ * G⁻¹; set S := C * Cᵀ
  set m := triEdgeMat φ 0; set Fe := elemElasticDeformation X φ G; set B := leftCauchyGreen Fe
  have hC_det : C.det = (growthJacobian G * (triEdgeMat X 0).det)⁻¹ := by
    simp only [C, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, growthJacobian_def]
    field_simp [hX, hG]
  have hC_ne : C.det ≠ 0 := hC_det ▸ inv_ne_zero (mul_ne_zero hJg hX)
  have hS_det : S.det = C.det ^ 2 := by simp [S, Matrix.det_mul, Matrix.det_transpose, sq]
  have hS_ne : S.det ≠ 0 := hS_det ▸ pow_ne_zero 2 hC_ne
  have hB_eq : B = m * (S * mᵀ) := by
    simp [B, Fe, m, S, C, leftCauchyGreen_def, elemElasticDeformation_def, Matrix.transpose_mul,
      Matrix.mul_assoc]
  have hB_det : B.det = m.det ^ 2 * S.det := by
    rw [hB_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hev_ne := contDiff_det_triEdgeMat_vec.continuous.continuousAt.eventually_ne
    (x := nodesToElemVec φ) (by simpa [m] using hφ)
  let linSe := triEdgeMatEvalCLM (Matrix.toEuclideanLin S (refEdgeCoord k₁))
  have hev_eq : (fun y ↦ elemNodalGradFormula (neoHookeanEnergy μ K) X G (elemVecToNodes y) k₁)
      =ᶠ[𝓝 (nodesToElemVec φ)] fun y ↦
        (μ / 2) • ((S.det)⁻¹ • (((triEdgeMat (elemVecToNodes y) 0).det)⁻¹ • linSe y -
          ((1 / 2 : ℝ) * (((triEdgeMat (elemVecToNodes y) 0).det ^ 2)⁻¹ *
            ((elemElasticDeformation X (elemVecToNodes y) G)ᵀ *
              elemElasticDeformation X (elemVecToNodes y) G).trace)) • oppEdgePerpCLM k₁ y)) +
        (K / 2) • (((growthJacobian G * (triEdgeMat X 0).det)⁻¹ *
            (triEdgeMat (elemVecToNodes y) 0).det - 1) • oppEdgePerpCLM k₁ y) := by
    filter_upwards [hev_ne] with y hy
    set ψy := elemVecToNodes y; set Fey := elemElasticDeformation X ψy G
    have hFey_det : Fey.det = (triEdgeMat ψy 0).det * C.det := by
      simp [Fey, C, elemElasticDeformation_def, Matrix.mul_assoc, Matrix.det_mul]
    have hBm : Matrix.toEuclideanLin (Fey * Feyᵀ) (oppEdgePerp ψy k₁) =
        (triEdgeMat ψy 0).det • linSe y := by
      simpa [Fey, linSe, S, C, leftCauchyGreen_def] using
        (triEdgeMat_mul_inv_transpose_refEdgeCoord X G ψy k₁).symm
    rw [elemNodalGradFormula_def,
      cauchyStress_neoHookeanEnergy μ K (hFey_det ▸ mul_ne_zero hy hC_ne)]; ext i
    simp only [oppEdgePerpCLM_apply, show elemVecToNodes y = ψy from rfl,
      show elemElasticDeformation X ψy G = Fey from rfl, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, hBm, Matrix.trace_mul_comm Fey Feyᵀ, hFey_det, hS_det, hC_det,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hy, hJg, hX]
  have hd_det := hasFDerivAt_det_triEdgeMat φ
  have hd_inv := (hasDerivAt_inv (by simpa [m] using hφ)).comp_hasFDerivAt
    (nodesToElemVec φ) hd_det
  have hd_sq_inv := (hasDerivAt_inv (pow_ne_zero 2 (by simpa [m] using hφ))).comp_hasFDerivAt
    (nodesToElemVec φ) (hd_det.pow 2)
  have hd_opp := (oppEdgePerpCLM k₁).hasFDerivAt (x := nodesToElemVec φ)
  have hd_mu := (((hd_inv.smul (linSe.hasFDerivAt (x := nodesToElemVec φ))).sub
    (((hd_sq_inv.fun_mul (hasFDerivAt_trace_elemElasticDeformation X G hφ)).const_mul
      (1 / 2)).smul hd_opp)).const_smul (S.det)⁻¹).const_smul (μ / 2)
  have hd_K := (((hd_det.const_mul (growthJacobian G * (triEdgeMat X 0).det)⁻¹).sub_const 1).smul
    hd_opp).const_smul (K / 2)
  refine ((hd_mu.add hd_K).congr_of_eventuallyEq hev_eq).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  set ψ := elemVecToNodes w
  have hlinSe_w : linSe w = (m.det ^ 2)⁻¹ • ∑ k₂ : Fin 3,
      ⟪oppEdgePerp φ k₁, Matrix.toEuclideanLin B (oppEdgePerp φ k₂)⟫_ℝ • ψ k₂ := by
    have hterm : ∀ k₂ : Fin 3, ⟪refEdgeCoord k₂, Matrix.toEuclideanLin S (refEdgeCoord k₁)⟫_ℝ =
        (m.det ^ 2)⁻¹ * ⟪oppEdgePerp φ k₁, Matrix.toEuclideanLin B (oppEdgePerp φ k₂)⟫_ℝ :=
      fun k₂ ↦ by
        have he : ∀ k, refEdgeCoord k = (m.det)⁻¹ • Matrix.toEuclideanLin mᵀ (oppEdgePerp φ k) :=
          fun k ↦ by rw [transpose_triEdgeMat_mulVec_oppEdgePerp, inv_smul_smul₀ hφ]
        rw [he k₁, he k₂, hB_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
        simp only [S, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
        ring
    simp only [linSe, triEdgeMatEvalCLM, Fin.sum_univ_three, add_apply, FunLike.coe_smul,
      Pi.smul_apply, nodeProjCLM_apply, show elemVecToNodes w = ψ from rfl, hterm 0, hterm 1,
      hterm 2, mul_smul, smul_add]
  have htr_B : (Feᵀ * Fe).trace = B.trace := by
    rw [show B = Fe * Feᵀ from leftCauchyGreen_def Fe, Matrix.trace_mul_comm]
  have hmSe1 : linSe (nodesToElemVec φ) =
      (m.det)⁻¹ • Matrix.toEuclideanLin B (oppEdgePerp φ k₁) := by
    rw [triEdgeMatEvalCLM_apply, elemVecToNodes_nodesToElemVec,
      ← inv_smul_smul₀ hφ (Matrix.toEuclideanLin m _), triEdgeMat_mul_inv_transpose_refEdgeCoord]
  ext i
  have hadj_coord : ∀ k₂ : Fin 3, 2 * ⟪oppEdgePerp φ k₁, oppEdgePerp φ k₂⟫_ℝ *
      (Matrix.toEuclideanLin B.adjugate (ψ k₂)) i = 2 *
        (⟪oppEdgePerp φ k₁, Matrix.toEuclideanLin B (oppEdgePerp φ k₂)⟫_ℝ * ψ k₂ i -
          ⟪oppEdgePerp φ k₂, ψ k₂⟫_ℝ * (Matrix.toEuclideanLin B (oppEdgePerp φ k₁)) i -
          ⟪Matrix.toEuclideanLin B (oppEdgePerp φ k₂), ψ k₂⟫_ℝ * oppEdgePerp φ k₁ i +
          B.trace * ⟪oppEdgePerp φ k₂, ψ k₂⟫_ℝ * oppEdgePerp φ k₁ i) := fun k₂ ↦ by
    simpa only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, toEuclideanLin_vecMulVec,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc] using congrArg
        (fun M ↦ 2 * (Matrix.toEuclideanLin M (ψ k₂)) i) (symm_fin_two_adjugate_identity
          (isSymm_leftCauchyGreen Fe) (oppEdgePerp φ k₁) (oppEdgePerp φ k₂)).symm
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, toDual_apply_apply, inner_nodesToElemVec_left,
    elemNodalHessianRowCLM_apply, oppEdgePerpCLM_apply, elemVecToNodes_nodesToElemVec]
  rw [show elemVecToNodes w = ψ from rfl, hlinSe_w, hmSe1, show elemElasticDeformation X φ G = Fe
    from rfl, htr_B, oppEdgePerp_eq_sum_rotQuarterFinTwo ψ k₁]
  change _ = (∑ k₂ : Fin 3, Matrix.toEuclideanLin (elemHessianBlock μ K X G φ k₁ k₂) (ψ k₂)) i
  simp only [elemHessianBlock_def, elemHessianMuBlock_def, elemHessianKBlock_def,
    show elemElasticDeformation X φ G = Fe from rfl, show Fe.det = m.det / (growthJacobian G *
      (triEdgeMat X 0).det) from det_elemElasticDeformation hX hG φ,
    show leftCauchyGreen Fe = B from rfl, show triEdgeMat φ 0 = m from rfl, Matrix.inv_def,
    Ring.inverse_eq_inv, hB_det, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, real_inner_smul_left, toEuclideanLin_vecMulVec, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  field_simp [hφ, hS_ne, hJg, hX]; rw [hadj_coord 0, hadj_coord 1, hadj_coord 2]; ring

/-- Partial Fréchet derivative of `elemNodalGradFormula` with respect to $\varphi^{k_2}$. -/
theorem fderiv_elemNodalGradFormula_neoHookean (μ K : ℝ) {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0) (k₁ k₂ : Fin 3) :
    HasFDerivAt (fun ψ : EuclideanSpace ℝ (Fin 2) ↦
        elemNodalGradFormula (neoHookeanEnergy μ K) X G (Function.update φ k₂ ψ) k₁)
      (Matrix.toEuclideanLin (elemHessianBlock μ K X G φ k₁ k₂)).toContinuousLinearMap
      (φ k₂) := by
  have hupd : HasFDerivAt (fun ψ : E2 ↦ nodesToElemVec (Function.update φ k₂ ψ))
      (nodeEmbedCLM k₂) (φ k₂) := by
    set c := nodesToElemVec φ - nodeEmbedCLM k₂ (φ k₂)
    rw [funext fun ψ ↦ show nodesToElemVec (Function.update φ k₂ ψ) = c + nodeEmbedCLM k₂ ψ by
      ext ⟨j, i⟩; by_cases hj : j = k₂ <;> simp [c, nodeEmbedCLM, Function.update, hj]]
    simpa using (nodeEmbedCLM k₂).hasFDerivAt.const_add c
  have hpt : nodesToElemVec (Function.update φ k₂ (φ k₂)) = nodesToElemVec φ := by simp
  refine (((hpt ▸ hasFDerivAt_elemNodalGradFormula_neoHookean_vec μ K hX hG hφ k₁).comp (φ k₂)
    hupd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ψ ↦ by simp)).congr_fderiv
    (ContinuousLinearMap.ext fun δψ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, elemNodalHessianRowCLM_apply,
    elemVecToNodes_nodeEmbedCLM, Fin.sum_univ_three]; fin_cases k₂ <;> simp

/-- Entrywise identification of `Optimization.hessianMat` of `elemEnergyVec` with
`elemHessianBlock`. -/
theorem hessianMat_elemEnergyVec_neoHookean (μ K : ℝ) {X : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hX : (triEdgeMat X 0).det ≠ 0) {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hφ : (triEdgeMat φ 0).det ≠ 0)
    (k₁ k₂ : Fin 3) (i j : Fin 2) :
    Optimization.hessianMat (elemEnergyVec (neoHookeanEnergy μ K) X G) (nodesToElemVec φ)
        (k₁, i) (k₂, j) =
      elemHessianBlock μ K X G φ k₁ k₂ i j := by
  have hgrad_ev : gradient (elemEnergyVec (neoHookeanEnergy μ K) X G) =ᶠ[𝓝 (nodesToElemVec φ)]
      fun y ↦ ∑ k : Fin 3, nodeEmbedCLM k
        (elemNodalGradFormula (neoHookeanEnergy μ K) X G (elemVecToNodes y) k) := by
    filter_upwards [contDiff_det_triEdgeMat_vec.continuous.continuousAt.eventually_ne
      (by simpa using hφ)] with y hy
    have hgrad_y := gradient_elemEnergyVec_neoHookean μ K hX hG hy
    rw [nodesToElemVec_elemVecToNodes] at hgrad_y; rw [hgrad_y, ← sum_nodeEmbedCLM]
  have hfderiv_sum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (nodeEmbedCLM k).hasFDerivAt.comp (nodesToElemVec φ)
      (hasFDerivAt_elemNodalGradFormula_neoHookean_vec μ K hX hG hφ k)
  rw [Optimization.hessianMat_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
    ← TauCeti.fderiv_gradient, (hfderiv_sum.congr_of_eventuallyEq hgrad_ev).fderiv,
    EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul, sum_apply, ContinuousLinearMap.comp_apply, sum_nodeEmbedCLM,
    nodesToElemVec_apply, elemNodalHessianRowCLM_apply]
  have hsingle : ∀ k : Fin 3, elemVecToNodes (EuclideanSpace.single (k₂, j) (1 : ℝ)) k =
      if k = k₂ then EuclideanSpace.single j (1 : ℝ) else 0 := fun k ↦ by
    ext l; simp [PiLp.single_apply, Prod.ext_iff]; split_ifs with h1 h2 <;> simp_all
  simp only [hsingle, Fin.sum_univ_three, PiLp.add_apply]; fin_cases k₂ <;>
    simp [Matrix.toLpLin_apply]

/-! ### 4. Symmetry, Translational Nullspace, $\mathrm{SO}(2)$ Covariance, and Stability -/

private lemma transpose_rotQuarterFinTwo :
    Matrix.rotQuarterFinTwoᵀ = -Matrix.rotQuarterFinTwo := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Block-transpose symmetry of `elemHessianMuBlock`. -/
theorem transpose_elemHessianMuBlock (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    (elemHessianMuBlock X G φ k₁ k₂)ᵀ = elemHessianMuBlock X G φ k₂ k₁ := by
  rw [elemHessianMuBlock_def, elemHessianMuBlock_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_nonsing_inv, isSymm_leftCauchyGreen,
    transpose_rotQuarterFinTwo, real_inner_comm (oppEdgePerp φ k₂), triVertexEpsilon_swap k₁ k₂]
  ext i j; simp; ring
/-- Block-transpose symmetry of `elemHessianKBlock`. -/
theorem transpose_elemHessianKBlock (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    (elemHessianKBlock X G φ k₁ k₂)ᵀ = elemHessianKBlock X G φ k₂ k₁ := by
  rw [elemHessianKBlock_def, elemHessianKBlock_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, transpose_rotQuarterFinTwo,
    triVertexEpsilon_swap k₁ k₂]; ext i j; simp
/-- Block-transpose symmetry of the total neo-Hookean element Hessian block `elemHessianBlock`. -/
theorem transpose_elemHessianBlock (μ K : ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    (elemHessianBlock μ K X G φ k₁ k₂)ᵀ = elemHessianBlock μ K X G φ k₂ k₁ := by
  rw [elemHessianBlock_def, elemHessianBlock_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, transpose_elemHessianMuBlock, transpose_elemHessianKBlock]

/-- Right translational nullspace identity for `elemHessianBlock`. -/
@[simp] theorem sum_elemHessianBlock_right (μ K : ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ : Fin 3) :
    ∑ k₂ : Fin 3, elemHessianBlock μ K X G φ k₁ k₂ = 0 := by
  have hinn : ∑ k₂ : Fin 3, ⟪oppEdgePerp φ k₁, oppEdgePerp φ k₂⟫_ℝ = 0 := by
    rw [← inner_sum, sum_oppEdgePerp, inner_zero_right]
  have hopp : ∀ j : Fin 2, ∑ k₂ : Fin 3, oppEdgePerp φ k₂ j = 0 := fun j ↦ by
    have h : (∑ k₂ : Fin 3, oppEdgePerp φ k₂) j = 0 := by rw [sum_oppEdgePerp]; rfl
    rw [Fin.sum_univ_three] at h ⊢; simpa only [PiLp.add_apply] using h
  have heps : ∑ k₂ : Fin 3, triVertexEpsilon k₁ k₂ = 0 := by
    fin_cases k₁ <;> simp [Fin.sum_univ_three, triVertexEpsilon_def]
  have hv : ∑ k₂ : Fin 3,
      Matrix.vecMulVec (oppEdgePerp φ k₁).ofLp (oppEdgePerp φ k₂).ofLp = 0 := by
    ext i j; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.zero_apply,
      ← Finset.mul_sum, hopp j, mul_zero]
  simp only [elemHessianBlock_def, elemHessianMuBlock_def, elemHessianKBlock_def,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
    ← Finset.sum_div, ← Finset.mul_sum, hinn, heps, hv, mul_zero, zero_div, smul_zero, zero_smul,
    sub_zero, add_zero]
/-- Left translational nullspace identity for `elemHessianBlock`. -/
@[simp] theorem sum_elemHessianBlock_left (μ K : ℝ) (X : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₂ : Fin 3) :
    ∑ k₁ : Fin 3, elemHessianBlock μ K X G φ k₁ k₂ = 0 := by
  apply Matrix.transpose_inj.mp; simp [Matrix.transpose_sum, transpose_elemHessianBlock]

private lemma isSO2_conj_rotQuarterFinTwo {R : Mat2} (hR : R.IsSO2) :
    R * Matrix.rotQuarterFinTwo * Rᵀ = Matrix.rotQuarterFinTwo := by
  have hdet := hR.det_eq_one; rw [Matrix.det_fin_two] at hdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
private lemma rotQuarterFinTwo_mul_isSO2 {R : Mat2} (hR : R.IsSO2) :
    Matrix.rotQuarterFinTwo * R = R * Matrix.rotQuarterFinTwo := by
  conv_lhs => rw [← isSO2_conj_rotQuarterFinTwo hR]
  rw [Matrix.mul_assoc, hR.transpose_mul_self, Matrix.mul_one]
private lemma oppEdgePerp_comp_isSO2 {R : Mat2} (hR : R.IsSO2) (φ : Fin 3 → E2) (k : Fin 3) :
    oppEdgePerp (fun j ↦ Matrix.toEuclideanLin R (φ j)) k =
      Matrix.toEuclideanLin R (oppEdgePerp φ k) := by
  simp only [oppEdgePerp_def, ← map_sub, ← toEuclideanLin_mul, rotQuarterFinTwo_mul_isSO2 hR]
private lemma inv_conj_isSO2 {R : Mat2} (hR : R.IsSO2) (B : Mat2) :
    (R * B * Rᵀ)⁻¹ = R * B⁻¹ * Rᵀ := by
  by_cases hB : B.det = 0
  · simp [Matrix.inv_def, hB, hR.det_eq_one]
  · refine Matrix.inv_eq_left_inv ?_; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ, hR.transpose_mul_self, Matrix.one_mul, ← Matrix.mul_assoc B⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), Matrix.one_mul, hR.mul_transpose_self]

/-- Spatial $\mathrm{SO}(2)$ conjugation covariance of `elemHessianBlock`. -/
theorem elemHessianBlock_comp_isSO2 (μ K : ℝ) {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.IsSO2)
    (X : Fin 3 → EuclideanSpace ℝ (Fin 2)) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : Fin 3) :
    elemHessianBlock μ K X G (fun k ↦ Matrix.toEuclideanLin R (φ k)) k₁ k₂ =
      R * elemHessianBlock μ K X G φ k₁ k₂ * Rᵀ := by
  set φR := fun k ↦ Matrix.toEuclideanLin R (φ k)
  set Fe := elemElasticDeformation X φ G; set B := leftCauchyGreen Fe
  have hmR : (triEdgeMat φR 0).det = (triEdgeMat φ 0).det := by
    rw [triEdgeMat_comp_toEuclideanLin, Matrix.det_mul, hR.det_eq_one, one_mul]
  have hFeR : elemElasticDeformation X φR G = R * Fe := by
    simp [φR, Fe, elemElasticDeformation_def, triEdgeMat_comp_toEuclideanLin, Matrix.mul_assoc]
  have hBR : leftCauchyGreen (elemElasticDeformation X φR G) = R * B * Rᵀ := by
    simp [hFeR, B, leftCauchyGreen_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hinn : ⟪oppEdgePerp φR k₁, oppEdgePerp φR k₂⟫_ℝ = ⟪oppEdgePerp φ k₁, oppEdgePerp φ k₂⟫_ℝ :=
    calc ⟪oppEdgePerp φR k₁, oppEdgePerp φR k₂⟫_ℝ
        = ⟪oppEdgePerp φ k₁, Matrix.toEuclideanLin (Rᵀ * R) (oppEdgePerp φ k₂)⟫_ℝ := by
          rw [oppEdgePerp_comp_isSO2 hR, oppEdgePerp_comp_isSO2 hR]
          simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Matrix.mul_apply]; ring
      _ = ⟪oppEdgePerp φ k₁, oppEdgePerp φ k₂⟫_ℝ := by rw [hR.transpose_mul_self]; simp
  have houter : Matrix.vecMulVec (oppEdgePerp φR k₁).ofLp (oppEdgePerp φR k₂).ofLp =
      R * Matrix.vecMulVec (oppEdgePerp φ k₁).ofLp (oppEdgePerp φ k₂).ofLp * Rᵀ := by
    rw [oppEdgePerp_comp_isSO2 hR, oppEdgePerp_comp_isSO2 hR]; ext i j; fin_cases i <;>
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] <;> ring
  have hB_tr : (R * B * Rᵀ).trace = B.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR.transpose_mul_self, Matrix.one_mul]
  have hB_det : (R * B * Rᵀ).det = B.det := by simp [Matrix.det_mul, hR.det_eq_one]
  have hFe_det : (elemElasticDeformation X φR G).det = Fe.det := by simp [hFeR, hR.det_eq_one]
  simp only [elemHessianBlock_def, elemHessianMuBlock_def, elemHessianKBlock_def,
    show elemElasticDeformation X φ G = Fe from rfl, show leftCauchyGreen Fe = B from rfl, hmR,
    hBR, hB_tr, hB_det, hFe_det, inv_conj_isSO2 hR, hinn, houter, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    isSO2_conj_rotQuarterFinTwo hR]

/-- Positive semidefiniteness of `Optimization.hessianMat` at any stress-free state
$\mathbf{F}_e^\alpha \in \mathrm{SO}(2)$ on a counterclockwise triangle with
$J_g^\alpha > 0$, $\mu \ge 0$, $K \ge 0$. -/
theorem posSemidef_hessianMat_elemEnergyVec_neoHookean {μ K : ℝ} (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    {X : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hX : IsCounterclockwiseTri X)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : 0 < growthJacobian G)
    {φ : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hFe : (elemElasticDeformation X φ G).IsSO2) :
    (Optimization.hessianMat (elemEnergyVec (neoHookeanEnergy μ K) X G)
      (nodesToElemVec φ)).PosSemidef := by
  set E := elemEnergyVec (neoHookeanEnergy μ K) X G; set v₀ := nodesToElemVec φ
  have hX_det : 0 < (triEdgeMat X 0).det := isCounterclockwiseTri_iff.mp hX
  have hG_det : 0 < G.det := by rwa [← growthJacobian_def]
  have hm_pos : 0 < (triEdgeMat φ 0).det := by
    have hd := det_elemElasticDeformation hX_det.ne' hG_det.ne' φ
    rw [hFe.det_eq_one, eq_div_iff (mul_pos hG hX_det).ne', one_mul] at hd
    exact hd.symm ▸ mul_pos hG hX_det
  have hC2 := contDiffAt_elemEnergyVec_neoHookean μ K hX_det.ne' hG_det.ne' hm_pos.ne'
  have hH : (Optimization.hessianMat E v₀).IsSymm := Optimization.isSymm_hessianMat hC2
  have hmin_nonneg : 0 ≤ hH.minEigenvalue := by
    by_contra! hneg
    obtain ⟨c, hc_dot, hc_eig⟩ := hH.exists_unit_eigenvector_minEigenvalue
    let w : E6 := WithLp.toLp 2 c
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hc0 : c = 0 := congrArg WithLp.ofLp h0
      simp [hc0] at hc_dot
    have hw_eig : TauCeti.hessianOperator E v₀ w = hH.minEigenvalue • w := by
      have hlin : Matrix.toEuclideanLin (Optimization.hessianMat E v₀) w =
          TauCeti.hessianOperator E v₀ w :=
        WithLp.ofLp_injective 2 (Optimization.hessianMat_mulVec E v₀ w)
      rw [← hlin]; apply WithLp.ofLp_injective 2
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, w] using hc_eig
    have hσ0 : cauchyStress (neoHookeanEnergy μ K) (elemElasticDeformation X φ G) = 0 := by
      rw [cauchyStress_neoHookeanEnergy μ K (by rw [hFe.det_eq_one]; exact one_ne_zero),
        hFe.mul_transpose_self, hFe.det_eq_one]; simp [Matrix.trace_one, Fintype.card_fin]
    have hcrit : gradient E v₀ = 0 := by
      rw [gradient_elemEnergyVec_neoHookean μ K hX_det.ne' hG_det.ne' hm_pos.ne']
      ext ⟨k, i⟩; simp [elemNodalGradFormula_def, hσ0]
    obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ :=
      exists_energy_lt_along_neg_eigenvector hC2 hcrit hw_ne hw_eig hneg
    have hE0 : E v₀ = 0 := by
      simp only [E, v₀, elemEnergyVec_nodesToElemVec, elemEnergy_def, neoHookeanEnergy_def,
        hFe.det_eq_one, hFe.transpose_mul_self, Matrix.trace_one, Fintype.card_fin]; norm_num
    have hcont : Continuous (fun γ : ℝ ↦ (triEdgeMat (elemVecToNodes (v₀ + γ • w)) 0).det) :=
      contDiff_det_triEdgeMat_vec.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp
      (((hcont.continuousAt (x := 0)).eventually (lt_mem_nhds (by simpa [v₀] using hm_pos))).and
        ((continuous_abs.continuousAt (x := (0 : ℝ))).eventually
          (gt_mem_nhds (by simpa using hγ₀_pos))))
    obtain ⟨hm_δ, hlt_γ₀⟩ := hδ (δ / 2) (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos)
    have hFe_γ : 0 < (elemElasticDeformation X (elemVecToNodes (v₀ + (δ / 2) • w)) G).det := by
      rw [det_elemElasticDeformation hX_det.ne' hG_det.ne']
      exact div_pos hm_δ (mul_pos hG hX_det)
    have hE_nn : 0 ≤ E (v₀ + (δ / 2) • w) := by
      dsimp only [E]; rw [elemEnergyVec_def, elemEnergy_def]
      exact mul_nonneg (mul_nonneg hG.le (neoHookeanEnergy_nonneg hμ hK hFe_γ))
        hX.triSignedArea_pos.le
    linarith [hγ₀ (δ / 2) (abs_pos.mpr (half_pos hδ_pos).ne') hlt_γ₀]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hH, fun x ↦ ?_⟩
  rw [star_trivial]
  have hx : 0 ≤ dotProduct x x := by simpa only [star_trivial] using dotProduct_self_star_nonneg x
  exact (mul_nonneg hmin_nonneg hx).trans (hH.minEigenvalue_mul_dotProduct_le x)

end Papers.arxiv_2402_10923
