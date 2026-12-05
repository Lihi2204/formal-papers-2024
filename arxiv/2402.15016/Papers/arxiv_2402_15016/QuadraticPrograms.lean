/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v1), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2402_15016.Problem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# QCQP Applications and Multiple Kernel Learning in SVM

This module formalizes the convex quadratically constrained quadratic program (QCQP) family and
the Multiple Kernel Learning Support Vector Machine (MKL-SVM) models studied in Sections 1 and 5
of the paper, connecting their quadratic objectives, quadratic constraints, and feasibility sets
directly to the SMBA framework (`IsStrongSubgradOn`, `IsSmoothConstraint`,
`feasibleSet`).

## Main declarations

- `qcqpQuad`, `qcqpObj`, `qcqpConstraint`, `qcqpGrad`,
  `qcqpFeasibleSet`: general quadratic function `(1/2) xᵀ Q x + qᵀ x - b`, gradient
  `Q x + q`, and feasible set `Y ∩ ⋂ i, {x | (1/2) xᵀ Q_i x + q_iᵀ x - b_i ≤ 0}`.
- `hasFDerivAt_qcqpQuad`, `lipschitz_qcqpGrad`, `isSmoothConstraint_qcqp`:
  exact Fréchet derivative, operator-norm Lipschitz bound on gradients, and Assumption 2
  verification for symmetric QCQPs.
- `convexOn_qcqpQuad`, `isStrongSubgradOn_qcqpQuad_zero`,
  `isStrongSubgradOn_qcqpQuad_of_posDef`: convexity when `Q.PosSemidef` and explicit
  positive strong-convexity modulus (minimum eigenvalue) when `Q.PosDef`, verifying Assumption 1.
- `posSemidef_transpose_mul_diagonal_mul`, `posDef_transpose_mul_diagonal_mul`,
  `mem_qcqpFeasibleSet_of_slack`, `zero_mem_qcqpFeasibleSet`: symmetric-diagonal congruence
  construction `Q = Yᵀ D Y` and synthetic feasibility scenarios from Section 5.1.
- `linearKernel`, `polyKernel`, `gaussianKernel`, `gramMatrix`,
  `svmKernelMatrix`: SVM kernel functions and label-modulated kernel matrices `G_i(K_{i,tr})`.
- `mklDomain`, `mklObjMatrix`, `mklObjVec`, `mklConstraintMatrix`,
  `mklConstraintVec`, `mklSvm_mem_feasibleSet_iff`, `mklSvm_unitTrace_spec`,
  `mklDiscriminant`: exact QCQP embedding of MKL-SVM `\eqref{MuliSVM}`, unit-trace normalization,
  and test discriminant `\eqref{descri_func}`.
- `singleKernelSvmDomain`, `singleKernelSvmObj`: single-kernel SVM QP `\eqref{s-SVM}`.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Sections 1 and 5:

- `\eqref{qcqp}`: `qcqpQuad`, `qcqpObj`, `qcqpConstraint`, `qcqpFeasibleSet`,
  `isSmoothConstraint_qcqp`, `isStrongSubgradOn_qcqpQuad_of_posDef`.
- Section 5.1 synthetic QCQP construction and feasibility scenarios:
  `posSemidef_transpose_mul_diagonal_mul`, `posDef_transpose_mul_diagonal_mul`,
  `mem_qcqpFeasibleSet_of_slack`, `zero_mem_qcqpFeasibleSet`.
- Section 5.2 kernels (`\kappa_LIN`, `\kappa_POL`, `\kappa_GAU`), `\eqref{MuliSVM}`,
  `\eqref{descri_func}`, `\eqref{s-SVM}`: `linearKernel`, `polyKernel`,
  `gaussianKernel`, `svmKernelMatrix`, `mklDomain`, `mklSvmObjective_eq`,
  `mklSvm_mem_feasibleSet_iff`, `mklSvm_unitTrace_spec`, `mklDiscriminant`,
  `singleKernelSvmDomain`, `singleKernelSvmObj`.
-/

@[expose] public section

noncomputable section

open Matrix Metric Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Quadratically constrained quadratic programs (`\eqref{qcqp}`) -/

section QCQP

variable {n m : ℕ}

/-- Matrix-vector action on `EuclideanSpace ℝ (Fin n)` as a continuous linear map. -/
def qcqpLin (Q : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin Q).toContinuousLinearMap

/-- Evaluation formula for `qcqpLin`. -/
theorem qcqpLin_apply (Q : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpLin Q x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := by
  change Matrix.toEuclideanLin Q x = _
  exact Matrix.toLpLin_apply 2 2 Q x

/-- Inner product identity `⟪x, qcqpLin Q y⟫ = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)` on real Euclidean
space. -/
theorem inner_qcqpLin_eq_dotProduct (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, qcqpLin Q y⟫ = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) := by
  rw [qcqpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
    dotProduct_comm]

/-- Symmetry of `⟪·, qcqpLin Q ·⟫` when `Q.IsHermitian`. -/
theorem inner_qcqpLin_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, qcqpLin Q x⟫ = ⟪x, qcqpLin Q y⟫ := by
  rw [inner_qcqpLin_eq_dotProduct, inner_qcqpLin_eq_dotProduct, dotProduct_mulVec]
  have hQT : Qᵀ = Q := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ
  conv_lhs => rw [← hQT, vecMul_transpose]
  rw [dotProduct_comm]

/-- Quadratic function `(1 / 2) xᵀ Q x + qᵀ x - b` on `EuclideanSpace ℝ (Fin n)`. -/
def qcqpQuad (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, qcqpLin Q x⟫ + ⟪q, x⟫ - b

/-- Definitional equality for `qcqpQuad`. -/
theorem qcqpQuad_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    qcqpQuad Q q b x = (1 / 2 : ℝ) * ⟪x, qcqpLin Q x⟫ + ⟪q, x⟫ - b :=
  rfl

/-- Coordinate dot-product formula for `qcqpQuad`. -/
theorem qcqpQuad_eq_dotProduct (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpQuad Q q b x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) + q.ofLp ⬝ᵥ x.ofLp - b := by
  rw [qcqpQuad_def, inner_qcqpLin_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm q.ofLp]

/-- Quadratic objective `(1 / 2) xᵀ Q_f x + q_fᵀ x`. -/
def qcqpObj (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  qcqpQuad Q q 0 x

/-- Definitional equality for `qcqpObj`. -/
theorem qcqpObj_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : qcqpObj Q q x = qcqpQuad Q q 0 x :=
  rfl

/-- Evaluation formula for `qcqpObj`. -/
@[simp, grind =]
theorem qcqpObj_apply (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    qcqpObj Q q x = (1 / 2 : ℝ) * ⟪x, qcqpLin Q x⟫ + ⟪q, x⟫ := by
  rw [qcqpObj_def, qcqpQuad_def, sub_zero]

/-- Quadratic constraint `(1 / 2) xᵀ Q_i x + q_iᵀ x - b_i`. -/
def qcqpConstraint (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  qcqpQuad Q q b x

/-- Definitional equality for `qcqpConstraint`. -/
theorem qcqpConstraint_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : qcqpConstraint Q q b x = qcqpQuad Q q b x :=
  rfl

/-- Evaluation formula for `qcqpConstraint`. -/
@[simp, grind =]
theorem qcqpConstraint_apply (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    qcqpConstraint Q q b x = (1 / 2 : ℝ) * ⟪x, qcqpLin Q x⟫ + ⟪q, x⟫ - b :=
  rfl

/-- Feasible set `Y ∩ ⋂ i, {x | (1 / 2) xᵀ Q_i x + q_iᵀ x - b_i ≤ 0}` for a finite family of
quadratic constraints. -/
def qcqpFeasibleSet {ι : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (Q : ι → Matrix (Fin n) (Fin n) ℝ) (q : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  feasibleSet Y (fun x i ↦ qcqpConstraint (Q i) (q i) (b i) x)

/-- Definitional equality for `qcqpFeasibleSet`. -/
theorem qcqpFeasibleSet_def {ι : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (Q : ι → Matrix (Fin n) (Fin n) ℝ) (q : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    qcqpFeasibleSet Y Q q b = feasibleSet Y (fun x i ↦ qcqpConstraint (Q i) (q i) (b i) x) :=
  rfl

/-- Membership characterization for `qcqpFeasibleSet`. -/
@[simp, grind =]
theorem mem_qcqpFeasibleSet_iff {ι : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {q : ι → EuclideanSpace ℝ (Fin n)} {b : ι → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ qcqpFeasibleSet Y Q q b ↔ x ∈ Y ∧ ∀ i, qcqpConstraint (Q i) (q i) (b i) x ≤ 0 :=
  mem_feasibleSet_iff

/-- Gradient `Q x + q` of `qcqpQuad Q q b` for symmetric `Q`. -/
def qcqpGrad (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  qcqpLin Q x + q

/-- Definitional equality for `qcqpGrad`. -/
theorem qcqpGrad_def (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : qcqpGrad Q q x = qcqpLin Q x + q :=
  rfl

/-- Exact Fréchet derivative of `qcqpQuad Q q b` at any `x` when `Q.IsHermitian`. -/
theorem hasFDerivAt_qcqpQuad {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (qcqpQuad Q q b) (innerSL ℝ (qcqpGrad Q q x)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, qcqpLin Q y⟫)
      (2 • innerSL ℝ (qcqpLin Q x)) x := by
    have hraw := (hasFDerivAt_id x).inner ℝ (qcqpLin Q).hasFDerivAt
    refine hraw.congr_fderiv ?_
    ext y
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, two_smul,
      add_apply, innerSL_apply_apply, id_eq]
    have hsym1 : ⟪x, qcqpLin Q y⟫ = ⟪qcqpLin Q x, y⟫ := by
      rw [← inner_qcqpLin_symm hQ x y]
      exact real_inner_comm _ _
    have hsym2 : ⟪y, qcqpLin Q x⟫ = ⟪qcqpLin Q x, y⟫ :=
      real_inner_comm _ _
    rw [hsym1, hsym2]
  have h1half : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, qcqpLin Q y⟫)
      (innerSL ℝ (qcqpLin Q x)) x := by
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext y
    simp only [two_smul, smul_apply, add_apply, smul_eq_mul, one_div]
    ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪q, y⟫) (innerSL ℝ q) x :=
    (innerSL ℝ q).hasFDerivAt
  have hadd : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, qcqpLin Q y⟫ + ⟪q, y⟫ - b)
      (innerSL ℝ (qcqpGrad Q q x)) x := by
    refine ((h1half.add h2).sub (hasFDerivAt_const b x)).congr_fderiv ?_
    ext y
    simp [qcqpGrad_def]
  exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ rfl)

/-- Exact quadratic expansion identity for `qcqpQuad Q q b` when `Q.IsHermitian`:
`q(y) = q(x) + ⟪qcqpGrad Q q x, y - x⟫ + (1 / 2) * ⟪y - x, qcqpLin Q (y - x)⟫`. -/
theorem qcqpQuad_expansion {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    qcqpQuad Q q b y =
      qcqpQuad Q q b x + ⟪qcqpGrad Q q x, y - x⟫ +
        (1 / 2 : ℝ) * ⟪y - x, qcqpLin Q (y - x)⟫ := by
  have hsplit : y = x + (y - x) := by abel
  have hquad : ⟪y, qcqpLin Q y⟫ =
      ⟪x, qcqpLin Q x⟫ + 2 * ⟪qcqpLin Q x, y - x⟫ + ⟪y - x, qcqpLin Q (y - x)⟫ := by
    conv_lhs => rw [hsplit]
    simp only [map_add, inner_add_left, inner_add_right]
    rw [inner_qcqpLin_symm hQ (y - x) x, real_inner_comm (y - x) (qcqpLin Q x)]
    ring
  have hlin : ⟪q, y⟫ = ⟪q, x⟫ + ⟪q, y - x⟫ := by
    conv_lhs => rw [hsplit, inner_add_right]
  rw [qcqpQuad_def, qcqpQuad_def, qcqpGrad_def, inner_add_left, hquad, hlin]
  ring

/-- Operator-norm Lipschitz bound `‖qcqpGrad Q q x - qcqpGrad Q q y‖ ≤ ‖qcqpLin Q‖ * ‖x - y‖`. -/
theorem lipschitz_qcqpGrad (Q : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖qcqpGrad Q q x - qcqpGrad Q q y‖ ≤ ‖qcqpLin Q‖ * ‖x - y‖ := by
  have hsub : qcqpGrad Q q x - qcqpGrad Q q y = qcqpLin Q (x - y) := by
    rw [qcqpGrad_def, qcqpGrad_def, map_sub]
    abel
  rw [hsub]
  exact (qcqpLin Q).le_opNorm (x - y)

/-- A family of symmetric quadratic constraints satisfies `IsSmoothConstraint Y` whenever
each `L i` dominates `‖qcqpLin (Q i)‖` and `0 < L i`. -/
theorem isSmoothConstraint_qcqp {ι : Type*} (Y : Set (EuclideanSpace ℝ (Fin n)))
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsHermitian)
    (q : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) {L : ι → ℝ}
    (hLpos : ∀ i, 0 < L i) (hLdom : ∀ i, ‖qcqpLin (Q i)‖ ≤ L i) :
    IsSmoothConstraint Y (fun x i ↦ qcqpConstraint (Q i) (q i) (b i) x)
      (fun x i ↦ qcqpGrad (Q i) (q i) x) L := by
  refine ⟨hLpos, fun i x _ ↦ hasFDerivAt_qcqpQuad (hQ i) (q i) (b i) x, ?_⟩
  intro i x _ y _
  exact (lipschitz_qcqpGrad (Q i) (q i) x y).trans
    (mul_le_mul_of_nonneg_right (hLdom i) (norm_nonneg _))

/-- If `Q.IsHermitian` and `(Q - μ • 1).PosSemidef` with `0 ≤ μ`, then
`(qcqpQuad Q q b, qcqpGrad Q q)` satisfies `IsStrongSubgradOn` with modulus `μ` on any `Y`. -/
theorem isStrongSubgradOn_qcqpQuad {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (q : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (hPSD : (Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    IsStrongSubgradOn Y μ (qcqpQuad Q q b) (qcqpGrad Q q) := by
  refine ⟨hμ, fun x _ y _ ↦ ?_⟩
  rw [qcqpQuad_expansion hQ q b x y]
  have hnonneg : 0 ≤ (y - x).ofLp ⬝ᵥ ((Q - μ • 1) *ᵥ (y - x).ofLp) := by
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (y - x).ofLp
  have hnorm : (y - x).ofLp ⬝ᵥ (y - x).ofLp = ‖y - x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, star_trivial] using
      (EuclideanSpace.inner_eq_star_dotProduct (y - x) (y - x)).symm
  have hsplit : (y - x).ofLp ⬝ᵥ ((Q - μ • 1) *ᵥ (y - x).ofLp) =
      (y - x).ofLp ⬝ᵥ (Q *ᵥ (y - x).ofLp) - μ * ‖y - x‖ ^ 2 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm]
  rw [inner_qcqpLin_eq_dotProduct]
  linarith

/-- If `Q.PosSemidef`, then `(qcqpQuad Q q b, qcqpGrad Q q)` satisfies convex `IsStrongSubgradOn`
(`μ = 0`) on any set `Y`. -/
theorem isStrongSubgradOn_qcqpQuad_zero {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsStrongSubgradOn Y 0 (qcqpQuad Q q b) (qcqpGrad Q q) := by
  refine isStrongSubgradOn_qcqpQuad hQ.isHermitian q b le_rfl ?_
  simpa only [zero_smul, sub_zero] using hQ

/-- Convexity of `qcqpQuad Q q b` on any convex set `Y` when `Q.PosSemidef`. -/
theorem convexOn_qcqpQuad {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : Convex ℝ Y)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ConvexOn ℝ Y (qcqpQuad Q q b) :=
  (isStrongSubgradOn_qcqpQuad_zero hQ q b).convexOn hY

/-- Convexity of `qcqpFeasibleSet Y Q q b` when `Y` is convex and every `Q i` is positive
semidefinite. -/
theorem convex_qcqpFeasibleSet {ι : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : Convex ℝ Y)
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).PosSemidef)
    (q : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) : Convex ℝ (qcqpFeasibleSet Y Q q b) :=
  convex_feasibleSet hY fun i ↦ convexOn_qcqpQuad hY (hQ i) (q i) (b i)

/-- Closedness of `qcqpFeasibleSet Y Q q b` when `Y` is closed and every `Q i` is Hermitian. -/
theorem isClosed_qcqpFeasibleSet {ι : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))} (hY : IsClosed Y)
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsHermitian)
    (q : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) : IsClosed (qcqpFeasibleSet Y Q q b) :=
  isClosed_feasibleSet hY fun i x _ ↦
    (hasFDerivAt_qcqpQuad (hQ i) (q i) (b i) x).continuousAt.continuousWithinAt

/-- Minimum eigenvalue of a positive definite matrix on `Fin n` (`[NeZero n]`) provides an explicit
strong-convexity modulus `μ > 0` for `qcqpQuad Q q b`. -/
theorem isStrongSubgradOn_qcqpQuad_of_posDef [NeZero n]
    {Y : Set (EuclideanSpace ℝ (Fin n))} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    let μ := Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues
    0 < μ ∧ IsStrongSubgradOn Y μ (qcqpQuad Q q b) (qcqpGrad Q q) := by
  intro μ
  have hμpos : 0 < μ := by
    rw [show μ = Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues from rfl,
      Finset.lt_inf'_iff]
    intro i _
    exact hQ.eigenvalues_pos i
  have hPSD : (Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    set U : Matrix (Fin n) (Fin n) ℝ := ↑hQ.isHermitian.eigenvectorUnitary
    have hspec : Q = U * diagonal hQ.isHermitian.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hQ.isHermitian.spectral_theorem
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
    have hdiag :
        Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * diagonal (fun i ↦ hQ.isHermitian.eigenvalues i - μ) * star U := by
      have hsub : diagonal (fun i ↦ hQ.isHermitian.eigenvalues i - μ) =
          diagonal hQ.isHermitian.eigenvalues - μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hsub, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      conv_rhs => rw [← hspec]
    rw [hdiag]
    have hdiag_psd : (diagonal (fun i ↦ hQ.isHermitian.eigenvalues i - μ)).PosSemidef := by
      rw [posSemidef_diagonal_iff]
      intro i
      exact sub_nonneg.mpr (Finset.inf'_le hQ.isHermitian.eigenvalues (Finset.mem_univ i))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      hdiag_psd.mul_mul_conjTranspose_same U
  exact ⟨hμpos, isStrongSubgradOn_qcqpQuad hQ.isHermitian q b hμpos.le hPSD⟩

/-- Matrix congruence `Q = Yᵀ D Y`: when all diagonal entries satisfy `0 ≤ d j`,
`Yᵀ * diagonal d * Y` is positive semidefinite. -/
theorem posSemidef_transpose_mul_diagonal_mul (Y : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin n → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (Yᵀ * Matrix.diagonal d * Y).PosSemidef := by
  have hd' : (Matrix.diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr hd
  simpa only [conjTranspose_eq_transpose_of_trivial] using hd'.conjTranspose_mul_mul_same Y

/-- Matrix congruence `Q = Yᵀ D Y`: when `Y` is invertible (e.g. orthogonal) and
every diagonal entry satisfies `0 < d j`, `Yᵀ * diagonal d * Y` is positive definite. -/
theorem posDef_transpose_mul_diagonal_mul {Y : Matrix (Fin n) (Fin n) ℝ} (hY : IsUnit Y)
    {d : Fin n → ℝ} (hd : ∀ j, 0 < d j) :
    (Yᵀ * Matrix.diagonal d * Y).PosDef := by
  have hd' : (Matrix.diagonal d).PosDef := posDef_diagonal_iff.mpr hd
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hd'.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hY)

/-- Synthetic feasible-point construction: choosing
`b i = (1 / 2) ⟪x₀, qcqpLin (Q i) x₀⟫ + ⟪q i, x₀⟫ + δ i` with `0 ≤ δ i` guarantees
`x₀ ∈ qcqpFeasibleSet Y Q q b` whenever `x₀ ∈ Y`. -/
theorem mem_qcqpFeasibleSet_of_slack {ι : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {Q : ι → Matrix (Fin n) (Fin n) ℝ} {q : ι → EuclideanSpace ℝ (Fin n)}
    {b δ : ι → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Y)
    (hb : ∀ i, b i = (1 / 2 : ℝ) * ⟪x₀, qcqpLin (Q i) x₀⟫ + ⟪q i, x₀⟫ + δ i)
    (hδ : ∀ i, 0 ≤ δ i) :
    x₀ ∈ qcqpFeasibleSet Y Q q b := by
  rw [mem_qcqpFeasibleSet_iff]
  refine ⟨hx₀, fun i ↦ ?_⟩
  rw [qcqpConstraint_apply, hb i]
  linarith [hδ i]

/-- Zero-point QCQP feasibility: when `0 ∈ Y` and `0 ≤ b i` for every constraint index `i`,
the origin belongs to `qcqpFeasibleSet Y Q q b`. -/
theorem zero_mem_qcqpFeasibleSet {ι : Type*} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Y)
    (Q : ι → Matrix (Fin n) (Fin n) ℝ) (q : ι → EuclideanSpace ℝ (Fin n))
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ qcqpFeasibleSet Y Q q b := by
  rw [mem_qcqpFeasibleSet_iff]
  refine ⟨h0, fun i ↦ ?_⟩
  rw [qcqpConstraint_apply]
  simp [hb i]

end QCQP

/-! ### Section 5.2: Multiple Kernel Learning in SVM -/

section MKLSvm

/-- Linear kernel `κ_LIN(a, b) = ⟪a, b⟫`. -/
def linearKernel {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪a, b⟫

/-- Definitional equality for `linearKernel`. -/
theorem linearKernel_def {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    linearKernel a b = ⟪a, b⟫ :=
  rfl

/-- Polynomial kernel `κ_POL(a, b) = (1 + ⟪a, b⟫) ^ r` for real exponent `r`. -/
def polyKernel {d : ℕ} (r : ℝ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ⟪a, b⟫) ^ r

/-- Definitional equality for `polyKernel`. -/
theorem polyKernel_def {d : ℕ} (r : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    polyKernel r a b = (1 + ⟪a, b⟫) ^ r :=
  rfl

/-- Gaussian RBF kernel `κ_GAU(a, b) = exp (- ‖a - b‖ ^ 2 / (2 σ ^ 2))`. -/
def gaussianKernel {d : ℕ} (σ : ℝ) (a b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(‖a - b‖ ^ 2 / (2 * σ ^ 2)))

/-- Definitional equality for `gaussianKernel`. -/
theorem gaussianKernel_def {d : ℕ} (σ : ℝ) (a b : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ a b = Real.exp (-(‖a - b‖ ^ 2 / (2 * σ ^ 2))) :=
  rfl

/-- Gram matrix `[κ(a_j, a_{j'})]` on sample points `a : Fin N → X`. -/
def gramMatrix {X : Type*} {N : ℕ} (κ : X → X → ℝ) (a : Fin N → X) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j j' ↦ κ (a j) (a j')

/-- Entry formula for `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply {X : Type*} {N : ℕ} (κ : X → X → ℝ) (a : Fin N → X) (j j' : Fin N) :
    gramMatrix κ a j j' = κ (a j) (a j') :=
  rfl

/-- The linear-kernel Gram matrix is always positive semidefinite. -/
theorem posSemidef_gramMatrix_linearKernel {d N : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix linearKernel a).PosSemidef := by
  let A : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun j k ↦ (a j) k
  have hEq : gramMatrix linearKernel a = A * Aᴴ := by
    ext j j'
    simp only [gramMatrix_apply, linearKernel_def, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, A]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hEq]
  exact posSemidef_self_mul_conjTranspose A

/-- The Gaussian-kernel Gram matrix is symmetric. -/
theorem isHermitian_gramMatrix_gaussianKernel {d N : ℕ} (σ : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix (gaussianKernel σ) a).IsHermitian := by
  ext j j'
  simp only [conjTranspose_apply, star_trivial, gramMatrix_apply, gaussianKernel_def,
    norm_sub_rev]

/-- Label-modulated SVM kernel matrix `[G(K)]_{jj'} = y_j y_{j'} K_{jj'}`. -/
def svmKernelMatrix {N : ℕ} (y : Fin N → ℝ) (K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j j' ↦ y j * y j' * K j j'

/-- Entry formula for `svmKernelMatrix`. -/
@[simp, grind =]
theorem svmKernelMatrix_apply {N : ℕ} (y : Fin N → ℝ) (K : Matrix (Fin N) (Fin N) ℝ)
    (j j' : Fin N) : svmKernelMatrix y K j j' = y j * y j' * K j j' :=
  rfl

/-- `svmKernelMatrix y K` equals `diagonal y * K * diagonal y`, hence is positive semidefinite
whenever `K.PosSemidef`. -/
theorem posSemidef_svmKernelMatrix {N : ℕ} (y : Fin N → ℝ) {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) : (svmKernelMatrix y K).PosSemidef := by
  have hEq : svmKernelMatrix y K = Matrix.diagonal y * K * Matrix.diagonal y := by
    ext j j'
    simp only [svmKernelMatrix_apply, mul_diagonal, diagonal_mul]
    ring
  have hdiagH : (Matrix.diagonal y)ᴴ = Matrix.diagonal y := by
    ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hEq]
  have hpos := hK.conjTranspose_mul_mul_same (Matrix.diagonal y)
  rwa [hdiagH] at hpos

/-- Embedding an `(N + 1)`-vector `x = (α, d)` via first `N` coordinates `α` and last scalar
`d = x (Fin.last N)`. -/
def mklAlpha {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ x (Fin.castSucc j)

/-- Scalar bias/margin variable `d = x (Fin.last N)` in the MKL-SVM parameterization. -/
def mklD {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  x (Fin.last N)

/-- Coordinate access for `mklAlpha`. -/
@[simp, grind =]
theorem mklAlpha_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) (j : Fin N) :
    mklAlpha x j = x (Fin.castSucc j) :=
  rfl

/-- Coordinate access for `mklD`. -/
@[simp, grind =]
theorem mklD_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin (N + 1))) :
    mklD x = x (Fin.last N) :=
  rfl

/-- Domain `Y = {(α, d) ∈ ℝ₊^{N} × ℝ | ∑ j, y_j α_j = 0}` for MKL-SVM. -/
def mklDomain (N : ℕ) (y : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {x | (∀ j : Fin N, 0 ≤ x (Fin.castSucc j)) ∧ ∑ j : Fin N, y j * x (Fin.castSucc j) = 0}

/-- Membership characterization for `mklDomain`. -/
@[simp, grind =]
theorem mem_mklDomain_iff {N : ℕ} {y : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))} :
    x ∈ mklDomain N y ↔
      (∀ j : Fin N, 0 ≤ x (Fin.castSucc j)) ∧ ∑ j : Fin N, y j * x (Fin.castSucc j) = 0 :=
  Iff.rfl

/-- Zero belongs to `mklDomain`, so `mklDomain N y` is always nonempty. -/
theorem zero_mem_mklDomain (N : ℕ) (y : Fin N → ℝ) :
    (0 : EuclideanSpace ℝ (Fin (N + 1))) ∈ mklDomain N y := by
  simp [mklDomain]

/-- Convexity of `mklDomain`. -/
theorem convex_mklDomain (N : ℕ) (y : Fin N → ℝ) : Convex ℝ (mklDomain N y) := by
  intro x hx z hz a b ha hb _
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hxj := hx.1 j
    have hzj := hz.1 j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hxsum : ∑ j : Fin N, y j * (a * x (Fin.castSucc j)) = 0 := by
      have h1 : (∑ j : Fin N, y j * (a * x (Fin.castSucc j))) =
          a * ∑ j : Fin N, y j * x (Fin.castSucc j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, hx.2, mul_zero]
    have hzsum : ∑ j : Fin N, y j * (b * z (Fin.castSucc j)) = 0 := by
      have h1 : (∑ j : Fin N, y j * (b * z (Fin.castSucc j))) =
          b * ∑ j : Fin N, y j * z (Fin.castSucc j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, hz.2, mul_zero]
    rw [hxsum, hzsum, add_zero]

/-- Closedness of `mklDomain`. -/
theorem isClosed_mklDomain (N : ℕ) (y : Fin N → ℝ) : IsClosed (mklDomain N y) := by
  have heq : mklDomain N y =
      (⋂ j : Fin N, {x : EuclideanSpace ℝ (Fin (N + 1)) | 0 ≤ x (Fin.castSucc j)}) ∩
      {x : EuclideanSpace ℝ (Fin (N + 1)) | ∑ j : Fin N, y j * x (Fin.castSucc j) = 0} := by
    ext x
    simp [mklDomain]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) ?_
  · exact isClosed_Ici.preimage ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.castSucc j)))
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
        ∑ j : Fin N, y j * x (Fin.castSucc j)) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.castSucc j))
    exact isClosed_singleton.preimage hcont

/-- Objective Hessian matrix `Q_f = C⁻¹ diag(I_N, 0)` for MKL-SVM. -/
def mklObjMatrix (N : ℕ) (C : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin N ↦ C⁻¹) 0)

/-- Objective linear vector `q_f = (-e, R)` for MKL-SVM. -/
def mklObjVec (N : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun _ : Fin N ↦ (-1 : ℝ)) R)

/-- Constraint Hessian matrix `Q_i = diag(G_i, 0)` for MKL-SVM. -/
def mklConstraintMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun a b ↦
    Fin.lastCases (0 : ℝ) (fun ja ↦ Fin.lastCases (0 : ℝ) (fun jb ↦ G ja jb) b) a

/-- Entry formula for `mklConstraintMatrix`. -/
theorem mklConstraintMatrix_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (a b : Fin (N + 1)) :
    mklConstraintMatrix G a b =
      Fin.lastCases (0 : ℝ) (fun ja ↦ Fin.lastCases (0 : ℝ) (fun jb ↦ G ja jb) b) a :=
  rfl

/-- Constraint linear vector `q_i = (0, -R_i)` for MKL-SVM. -/
def mklConstraintVec (N : ℕ) (R_i : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun _ : Fin N ↦ (0 : ℝ)) (-R_i))

/-- `mklObjMatrix N C` is positive semidefinite whenever `0 ≤ C`. -/
theorem posSemidef_mklObjMatrix (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (mklObjMatrix N C).PosSemidef := by
  rw [mklObjMatrix, posSemidef_diagonal_iff]
  intro i
  cases i using Fin.lastCases <;> simp [inv_nonneg, hC]

/-- `mklConstraintMatrix G` is positive semidefinite whenever `G.PosSemidef`. -/
theorem posSemidef_mklConstraintMatrix {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) : (mklConstraintMatrix G).PosSemidef := by
  have hSym : (mklConstraintMatrix G).IsHermitian := by
    ext a b
    simp only [conjTranspose_apply, star_trivial, mklConstraintMatrix_apply]
    cases b using Fin.lastCases <;> cases a using Fin.lastCases <;>
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact hG.isHermitian.apply _ _
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hSym, fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ (mklConstraintMatrix G *ᵥ x) =
      (fun j ↦ x (Fin.castSucc j)) ⬝ᵥ (G *ᵥ (fun j ↦ x (Fin.castSucc j))) := by
    simp only [star_trivial, dotProduct, mulVec, mklConstraintMatrix_apply,
      Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
  rw [hsum]
  simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp hG).2 _

/-- Exact agreement between the QCQP objective `qcqpObj (mklObjMatrix N C) (mklObjVec N R)`
and the MKL-SVM objective `(1 / (2 C)) ‖α‖^2 - ∑ α_j + R d`. -/
theorem mklSvmObjective_eq (N : ℕ) (C R : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    qcqpObj (mklObjMatrix N C) (mklObjVec N R) x =
      (1 / (2 * C)) * ‖mklAlpha x‖ ^ 2 - (∑ j : Fin N, mklAlpha x j) + R * mklD x := by
  rw [qcqpObj_def, qcqpQuad_eq_dotProduct, sub_zero]
  have hquad : x.ofLp ⬝ᵥ (mklObjMatrix N C *ᵥ x.ofLp) = C⁻¹ * ‖mklAlpha x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, mulVec, mklObjMatrix, diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, mul_zero, add_zero, mklAlpha_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (mklObjVec N R).ofLp ⬝ᵥ x.ofLp = -(∑ j : Fin N, mklAlpha x j) + R * mklD x := by
    simp only [dotProduct, mklObjVec, WithLp.ofLp_toLp, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, neg_one_mul, Finset.sum_neg_distrib, mklAlpha_apply, mklD_apply]
  rw [hquad, hlin]
  ring

/-- Exact agreement (up to the positive factor `R_i > 0`) between the QCQP constraint
`qcqpConstraint (mklConstraintMatrix G_i) (mklConstraintVec N R_i) 0 x ≤ 0` and the MKL-SVM
constraint `(1 / (2 R_i)) αᵀ G_i α - d ≤ 0`. -/
theorem mklSvm_constraint_iff {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) {R_i : ℝ} (hR : 0 < R_i)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    qcqpConstraint (mklConstraintMatrix G) (mklConstraintVec N R_i) 0 x ≤ 0 ↔
      (1 / (2 * R_i)) * ((mklAlpha x).ofLp ⬝ᵥ (G *ᵥ (mklAlpha x).ofLp)) - mklD x ≤ 0 := by
  rw [qcqpConstraint_def, qcqpQuad_eq_dotProduct, sub_zero]
  have hquad : x.ofLp ⬝ᵥ (mklConstraintMatrix G *ᵥ x.ofLp) =
      (mklAlpha x).ofLp ⬝ᵥ (G *ᵥ (mklAlpha x).ofLp) := by
    simp only [dotProduct, mulVec, mklConstraintMatrix_apply, Fin.sum_univ_castSucc,
      Fin.lastCases_last, Fin.lastCases_castSucc, mklAlpha, WithLp.ofLp_toLp]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, mul_zero]
  have hlin : (mklConstraintVec N R_i).ofLp ⬝ᵥ x.ofLp = -R_i * mklD x := by
    simp [dotProduct, mklConstraintVec, Fin.sum_univ_castSucc, mklD_apply]
  rw [hquad, hlin]
  have hscale :
      (1 / 2 : ℝ) * ((mklAlpha x).ofLp ⬝ᵥ (G *ᵥ (mklAlpha x).ofLp)) + (-R_i * mklD x) =
        R_i * ((1 / (2 * R_i)) * ((mklAlpha x).ofLp ⬝ᵥ (G *ᵥ (mklAlpha x).ofLp)) - mklD x) := by
    field_simp [hR.ne']
    ring
  rw [hscale]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hR.le h⟩

/-- Equivalence between feasibility in the MKL-SVM problem and `qcqpFeasibleSet`. -/
theorem mklSvm_mem_feasibleSet_iff {N m : ℕ} (y : Fin N → ℝ)
    (G : Fin m → Matrix (Fin N) (Fin N) ℝ) {R : Fin m → ℝ} (hR : ∀ i, 0 < R i)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    x ∈ qcqpFeasibleSet (mklDomain N y) (fun i ↦ mklConstraintMatrix (G i))
        (fun i ↦ mklConstraintVec N (R i)) (fun _ ↦ 0) ↔
      x ∈ mklDomain N y ∧
        ∀ i, (1 / (2 * R i)) * ((mklAlpha x).ofLp ⬝ᵥ (G i *ᵥ (mklAlpha x).ofLp)) - mklD x ≤ 0 := by
  rw [mem_qcqpFeasibleSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ mklSvm_constraint_iff (G i) (hR i) x

/-- Unit-trace kernel normalization for MKL-SVM: when `R_i = (K i).trace = 1` for every `i : Fin m`
and `R = ∑ i : Fin m, (K i).trace`, the total trace weight equals `m`, reducing the MKL-SVM
objective to `(1 / (2 C)) ‖α‖^2 - ∑ α_j + m d` and each quadratic constraint to
`(1 / 2) αᵀ G_i α - d ≤ 0`. -/
theorem mklSvm_unitTrace_spec {N Ntot m : ℕ} (C : ℝ) (y : Fin N → ℝ)
    (G : Fin m → Matrix (Fin N) (Fin N) ℝ)
    {K : Fin m → Matrix (Fin Ntot) (Fin Ntot) ℝ} (hK : ∀ i : Fin m, (K i).trace = 1)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    (∑ i : Fin m, (K i).trace) = (m : ℝ) ∧
      qcqpObj (mklObjMatrix N C) (mklObjVec N (∑ i : Fin m, (K i).trace)) x =
        (1 / (2 * C)) * ‖mklAlpha x‖ ^ 2 - (∑ j : Fin N, mklAlpha x j) + (m : ℝ) * mklD x ∧
      (x ∈ qcqpFeasibleSet (mklDomain N y) (fun i ↦ mklConstraintMatrix (G i))
          (fun i ↦ mklConstraintVec N (K i).trace) (fun _ ↦ 0) ↔
        x ∈ mklDomain N y ∧
          ∀ i, (1 / 2 : ℝ) * ((mklAlpha x).ofLp ⬝ᵥ (G i *ᵥ (mklAlpha x).ofLp)) - mklD x ≤ 0) := by
  have hsum : (∑ i : Fin m, (K i).trace) = (m : ℝ) := by simp [hK]
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum, mklSvmObjective_eq]
  · rw [mklSvm_mem_feasibleSet_iff y G (fun i ↦ by rw [hK i]; exact one_pos) x]
    simp [hK]

/-- MKL-SVM discriminant function evaluating
`Real.sign (∑ j, y_j α_j^* (∑ i, λ_i^* κ_i(a_j, a)) + d^*)`. -/
def mklDiscriminant {N m : ℕ} {X : Type*} (y : Fin N → ℝ) (aTrain : Fin N → X)
    (κ : Fin m → X → X → ℝ) (αStar : Fin N → ℝ) (dStar : ℝ) (lamStar : Fin m → ℝ)
    (a : X) : ℝ :=
  Real.sign (∑ j : Fin N, y j * αStar j * (∑ i : Fin m, lamStar i * κ i (aTrain j) a) + dStar)

/-- Definitional equality for `mklDiscriminant`. -/
theorem mklDiscriminant_def {N m : ℕ} {X : Type*} (y : Fin N → ℝ) (aTrain : Fin N → X)
    (κ : Fin m → X → X → ℝ) (αStar : Fin N → ℝ) (dStar : ℝ) (lamStar : Fin m → ℝ) (a : X) :
    mklDiscriminant y aTrain κ αStar dStar lamStar a =
      Real.sign
        (∑ j : Fin N, y j * αStar j * (∑ i : Fin m, lamStar i * κ i (aTrain j) a) + dStar) :=
  rfl

/-- Feasible domain `{α ∈ ℝ^N | (∀ j, 0 ≤ α_j ∧ α_j ≤ C) ∧ ∑ j, y_j α_j = 0}` for the
single-kernel SVM quadratic program. -/
def singleKernelSvmDomain (N : ℕ) (C : ℝ) (y : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {α | (∀ j : Fin N, 0 ≤ α j ∧ α j ≤ C) ∧ ∑ j : Fin N, y j * α j = 0}

/-- Membership characterization for `singleKernelSvmDomain`. -/
@[simp, grind =]
theorem mem_singleKernelSvmDomain_iff {N : ℕ} {C : ℝ} {y : Fin N → ℝ}
    {α : EuclideanSpace ℝ (Fin N)} :
    α ∈ singleKernelSvmDomain N C y ↔
      (∀ j : Fin N, 0 ≤ α j ∧ α j ≤ C) ∧ ∑ j : Fin N, y j * α j = 0 :=
  Iff.rfl

/-- Objective `(1 / 2) αᵀ G α - eᵀ α` of the single-kernel SVM quadratic program. -/
def singleKernelSvmObj {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (α : EuclideanSpace ℝ (Fin N)) : ℝ :=
  qcqpObj G (WithLp.toLp 2 (fun _ : Fin N ↦ (-1 : ℝ))) α

/-- Definitional equality for `singleKernelSvmObj`. -/
theorem singleKernelSvmObj_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (α : EuclideanSpace ℝ (Fin N)) :
    singleKernelSvmObj G α = qcqpObj G (WithLp.toLp 2 (fun _ : Fin N ↦ (-1 : ℝ))) α :=
  rfl

/-- Convexity of `singleKernelSvmDomain N C y`. -/
theorem convex_singleKernelSvmDomain (N : ℕ) (C : ℝ) (y : Fin N → ℝ) :
    Convex ℝ (singleKernelSvmDomain N C y) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hαj := hα.1 j
    have hβj := hβ.1 j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin N, y j * (a * α j)) = a * ∑ j : Fin N, y j * α j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ j : Fin N, y j * (b * β j)) = b * ∑ j : Fin N, y j * β j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hα.2, hβ.2, mul_zero, mul_zero, add_zero]

/-- Closedness of `singleKernelSvmDomain N C y`. -/
theorem isClosed_singleKernelSvmDomain (N : ℕ) (C : ℝ) (y : Fin N → ℝ) :
    IsClosed (singleKernelSvmDomain N C y) := by
  have heq : singleKernelSvmDomain N C y =
      (⋂ j : Fin N, {α : EuclideanSpace ℝ (Fin N) | 0 ≤ α j ∧ α j ≤ C}) ∩
      {α : EuclideanSpace ℝ (Fin N) | ∑ j : Fin N, y j * α j = 0} := by
    ext α
    simp [singleKernelSvmDomain]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) ?_
  · exact isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)
  · have hcont : Continuous (fun α : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin N, y j * α j) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)
    exact isClosed_singleton.preimage hcont

/-- Convexity of `singleKernelSvmObj G` on `singleKernelSvmDomain N C y` when `G.PosSemidef`. -/
theorem convexOn_singleKernelSvmObj {N : ℕ} (C : ℝ) (y : Fin N → ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosSemidef) :
    ConvexOn ℝ (singleKernelSvmDomain N C y) (singleKernelSvmObj G) :=
  convexOn_qcqpQuad (convex_singleKernelSvmDomain N C y) hG _ 0

end MKLSvm

end Papers.arxiv_2402_15016

end
