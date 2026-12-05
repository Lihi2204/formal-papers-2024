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

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2402_15016.ConvexRates
public import Papers.arxiv_2402_15016.QuadraticPrograms
public import Papers.arxiv_2402_15016.StrongConvexConvergence

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Concrete Instances, Kernel PSD Verification, and Intended-Domain Non-Vacuity

This module instantiates the SMBA framework and problem models on non-degenerate finite-dimensional
examples:

1. Constructive positive-semidefiniteness of the Gaussian RBF and natural-exponent polynomial SVM
   kernel Gram matrices (`Section 5.2`) together with an explicit Frobenius operator-norm bound for
   `qcqpLin`.
2. A concrete non-degenerate two-point, two-kernel MKL-SVM (`\eqref{MuliSVM}`) and test-point
   discriminant (`\eqref{descri_func}`) instantiation verifying convexity, smoothness, PSD kernel
   matrices, and nontrivial feasibility separation (`Section 5.2`).
3. A continuous-index, 2D Euclidean constrained stochastic optimization witness over the infinite
   product of `TauCeti.Probability.rademacherMeasure` with nontrivial feasible box
   `[-1/2, 1/2]^2 ⊊ closedBall 0 2`, satisfying all standing assumptions simultaneously and invoking
   every headline convex and strongly convex SMBA convergence theorem.

## Main declarations

- `posSemidef_gramMatrix_gaussianKernel`, `posSemidef_gramMatrix_polyKernel_nat`:
  PSD verification for Gaussian RBF (`∀ σ : ℝ`) and natural-degree polynomial SVM Gram matrices.
- `norm_qcqpLin_le_frob`: Hilbert–Schmidt / Frobenius upper bound on `‖qcqpLin Q‖`.
- `mklEx_valid`: non-degenerate MKL-SVM problem instantiation (`N = 2`, `m = 2`) with
  Gaussian and quadratic kernels, feasible non-zero dual vector, and infeasible domain point.
- `witness_convex_nonvacuous`, `witness_strconvex_nonvacuous`: simultaneous
  verification of all hypotheses and headline convergence theorems (`th_convex_case2SMBA`,
  `th_convex_case2SMBA_sqrtLog_rate`, `th_convex_case2SMBA_invSqrt_rate`,
  `lemma_main_recc_strconvSMBA`, `th_strconvex_caseSMBA`, `th_strconvex_caseSMBA_isBigO`) on a
  non-degenerate 2D Rademacher instance.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Sections 2–5:

- Sections 5.1–5.2 kernels and MKL-SVM (`\eqref{qcqp}`, `\eqref{MuliSVM}`, `\eqref{descri_func}`):
  `posSemidef_gramMatrix_gaussianKernel`, `posSemidef_gramMatrix_polyKernel_nat`,
  `norm_qcqpLin_le_frob`, `mklEx_valid`.
- Sections 2–4 standing assumptions (`\label{assumption1smooth}`–`\label{assumption3smooth}`,
  `\eqref{eq:bound_xksmooth}`, `\label{Th:convex_case2SMBA}`,
  `\label{lemma_main_recc_strconvSMBA}`, `\label{Th:strconvex_caseSMBA}`):
  `witness_convex_nonvacuous`, `witness_strconvex_nonvacuous`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Kernel Gram-matrix PSD proofs and QCQP operator-norm bound -/

section KernelPSD

/-- The Gaussian RBF kernel Gram matrix `[exp(-‖a_j - a_{j'}‖^2 / (2 σ^2))]` is positive
semidefinite for any `σ : ℝ` and any finite sample family in `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_gramMatrix_gaussianKernel {d N : ℕ} (σ : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix (gaussianKernel σ) a).PosSemidef := by
  let u : Fin N → ℝ := fun j ↦ Real.exp (-(‖a j‖ ^ 2 / (2 * σ ^ 2)))
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j j' ↦ u j * u j'
  let K : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun j j' ↦ Real.exp (gramMatrix linearKernel (fun k ↦ σ⁻¹ • a k) j j')
  have hA : A.PosSemidef := by
    have h1 := TauCeti.posSemidef_rankOne u
    have heq : (fun j j' : Fin N ↦ star (u j) * u j') = A := by
      ext j j'
      simp [A]
    exact heq ▸ h1
  have hK : K.PosSemidef :=
    (posSemidef_gramMatrix_linearKernel (fun k ↦ σ⁻¹ • a k)).real_exp
  have hEq : gramMatrix (gaussianKernel σ) a = A ⊙ K := by
    ext j j'
    simp only [gramMatrix_apply, gaussianKernel_def, linearKernel_def, Matrix.hadamard_apply,
      Matrix.of_apply, A, K, u]
    by_cases hσ : σ = 0
    · subst hσ
      simp [div_zero, _root_.inv_zero, Real.exp_zero]
    · have hnorm :
          ‖a j - a j'‖ ^ 2 = ‖a j‖ ^ 2 - 2 * ⟪a j, a j'⟫ + ‖a j'‖ ^ 2 :=
        norm_sub_sq_real (a j) (a j')
      have hinn : ⟪σ⁻¹ • a j, σ⁻¹ • a j'⟫ = ⟪a j, a j'⟫ / σ ^ 2 := by
        rw [real_inner_smul_left, real_inner_smul_right]
        field_simp [hσ]
      have hexp :
          -(‖a j - a j'‖ ^ 2 / (2 * σ ^ 2)) =
            -(‖a j‖ ^ 2 / (2 * σ ^ 2)) + -(‖a j'‖ ^ 2 / (2 * σ ^ 2)) +
              ⟪σ⁻¹ • a j, σ⁻¹ • a j'⟫ := by
        rw [hnorm, hinn]
        field_simp [hσ]
        ring
      rw [hexp, Real.exp_add, Real.exp_add, mul_assoc]
  rw [hEq]
  exact hA.hadamard hK

/-- The polynomial kernel Gram matrix `[(1 + ⟪a_j, a_{j'}⟫) ^ r]` is positive semidefinite for any
natural degree `r : ℕ`. -/
theorem posSemidef_gramMatrix_polyKernel_nat {d N : ℕ} (r : ℕ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gramMatrix (polyKernel (r : ℝ)) a).PosSemidef := by
  let K : Matrix (Fin N) (Fin N) ℝ :=
    (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) + gramMatrix linearKernel a
  have hK : K.PosSemidef :=
    TauCeti.posSemidef_const_one.add (posSemidef_gramMatrix_linearKernel a)
  have hpow : Matrix.of (fun j j' : Fin N ↦ K j j' ^ r) =
      gramMatrix (polyKernel (r : ℝ)) a := by
    ext j j'
    simp [K, gramMatrix_apply, linearKernel_def, polyKernel_def, Real.rpow_natCast]
  rw [← hpow]
  exact hK.hadamard_pow r

/-- Frobenius upper bound on the operator norm of `qcqpLin Q`:
`‖qcqpLin Q‖ ≤ Real.sqrt (∑ i, ∑ j, Q i j ^ 2)`. -/
theorem norm_qcqpLin_le_frob {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ‖qcqpLin Q‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖qcqpLin Q x‖ ^ 2 ≤ (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2) * ‖x‖ ^ 2 := by
    rw [qcqpLin_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Matrix.mulVec, dotProduct]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, Q i j * x j) ^ 2 ≤
          (∑ j : Fin n, Q i j ^ 2) * ∑ j : Fin n, x j ^ 2 :=
      fun i ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Q i j) (fun j ↦ x j)
    calc
      ∑ i : Fin n, (∑ j : Fin n, Q i j * x j) ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin n, Q i j ^ 2) * ∑ j : Fin n, x j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2) * ∑ j : Fin n, x j ^ 2 := by
          rw [← Finset.sum_mul]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_sq :
      (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2) * ‖x‖) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
  have hle : ‖qcqpLin Q x‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, Q i j ^ 2) * ‖x‖) ^ 2 :=
    hsq.trans_eq hrhs_sq.symm
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hle

end KernelPSD

/-! ### Non-degenerate MKL-SVM instantiation (`Section 5.2`) -/

section MKLExample

/-- Two orthogonal labeled feature vectors `e₀, e₁` in `ℝ²` for a concrete MKL-SVM example. -/
def mklExPoints : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- Binary class labels `[1, -1]` for `mklExPoints`. -/
def mklExLabels : Fin 2 → ℝ :=
  ![1, -1]

/-- Kernel family consisting of the unit-width Gaussian RBF kernel and the quadratic polynomial
kernel. -/
def mklExKernels : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![gaussianKernel 1, polyKernel (2 : ℝ)]

/-- Sample Gram matrices for `mklExKernels` on `mklExPoints`. -/
def mklExGrams (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  gramMatrix (mklExKernels i) mklExPoints

/-- Label-modulated SVM matrices `G_i` for the two kernels. -/
def mklExG (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  svmKernelMatrix mklExLabels (mklExGrams i)

/-- Constraint smoothness bounds exceeding `‖qcqpLin (mklConstraintMatrix (mklExG i))‖`. -/
def mklExLip (i : Fin 2) : ℝ :=
  Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, mklConstraintMatrix (mklExG i) a b ^ 2) + 1

/-- Non-zero feasible dual/bias point `α = (1/2, 1/2), d = 3`. -/
def mklExFeasPt : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2, 3]

/-- Dual-feasible but constraint-infeasible point `α = (1/2, 1/2), d = 0`. -/
def mklExInfeasPt : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2, 0]

/-- Non-degenerate `N = 2, m = 2` MKL-SVM instantiation: verifies PSD objective and constraint
Hessians, convex subgradient (`μ = 0`) and smooth constraint (`IsSmoothConstraint`) conditions,
nontrivial feasibility of `mklExFeasPt`, constraint violation of `mklExInfeasPt`, exact objective
value, and test discriminant evaluation. -/
theorem mklEx_valid :
    let Y := mklDomain 2 mklExLabels
    let Qf := mklObjMatrix 2 1
    let qf := mklObjVec 2 2
    let Qi : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ mklConstraintMatrix (mklExG i)
    let qi : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ mklConstraintVec 2 1
    let X := qcqpFeasibleSet Y Qi qi (fun _ ↦ 0)
    Qf.PosSemidef ∧ (∀ i, (Qi i).PosSemidef) ∧ Convex ℝ Y ∧ IsClosed Y ∧
      IsStrongSubgradOn Y 0 (qcqpObj Qf qf) (qcqpGrad Qf qf) ∧
      IsSmoothConstraint Y (fun x i ↦ qcqpConstraint (Qi i) (qi i) 0 x)
        (fun x i ↦ qcqpGrad (Qi i) (qi i) x) mklExLip ∧
      mklExFeasPt ∈ X ∧ mklExInfeasPt ∈ Y ∧ mklExInfeasPt ∉ X ∧
      qcqpObj Qf qf mklExFeasPt = 21 / 4 ∧
      mklDiscriminant mklExLabels mklExPoints mklExKernels ![1 / 2, 1 / 2] 3 ![1, 0]
        (WithLp.toLp 2 ![1, 0]) = 1 := by
  intro Y Qf qf Qi qi X
  have hGram : ∀ i : Fin 2, (mklExGrams i).PosSemidef := fun i ↦ by
    fin_cases i
    · change (gramMatrix (gaussianKernel 1) mklExPoints).PosSemidef
      exact posSemidef_gramMatrix_gaussianKernel 1 mklExPoints
    · change (gramMatrix (polyKernel ((2 : ℕ) : ℝ)) mklExPoints).PosSemidef
      exact posSemidef_gramMatrix_polyKernel_nat 2 mklExPoints
  have hG : ∀ i : Fin 2, (mklExG i).PosSemidef := fun i ↦
    posSemidef_svmKernelMatrix mklExLabels (hGram i)
  have hQi : ∀ i : Fin 2, (Qi i).PosSemidef := fun i ↦ posSemidef_mklConstraintMatrix (hG i)
  have hQf : Qf.PosSemidef := posSemidef_mklObjMatrix 2 zero_le_one
  have hSmooth : IsSmoothConstraint Y (fun x i ↦ qcqpConstraint (Qi i) (qi i) 0 x)
      (fun x i ↦ qcqpGrad (Qi i) (qi i) x) mklExLip := by
    refine isSmoothConstraint_qcqp Y (fun i ↦ (hQi i).isHermitian) qi (fun _ ↦ 0)
      (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp only [mklExLip]
      positivity
    · exact (norm_qcqpLin_le_frob (Qi i)).trans (le_add_of_nonneg_right zero_le_one)
  have hFeasDom : mklExFeasPt ∈ Y := by
    rw [mem_mklDomain_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [mklExFeasPt]
    · simp only [Fin.sum_univ_two, mklExLabels, mklExFeasPt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hInfeasDom : mklExInfeasPt ∈ Y := by
    rw [mem_mklDomain_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [mklExInfeasPt]
    · simp only [Fin.sum_univ_two, mklExLabels, mklExInfeasPt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hQuad1 : (mklAlpha mklExFeasPt).ofLp ⬝ᵥ (mklExG 1 *ᵥ (mklAlpha mklExFeasPt).ofLp) =
      3 / 2 := by
    have h00 : ⟪mklExPoints 0, mklExPoints 0⟫ = (1 : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [mklExPoints, dotProduct, Fin.sum_univ_two]
    have h11 : ⟪mklExPoints 1, mklExPoints 1⟫ = (1 : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [mklExPoints, dotProduct, Fin.sum_univ_two]
    have h01 : ⟪mklExPoints 0, mklExPoints 1⟫ = (0 : ℝ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [mklExPoints, dotProduct, Fin.sum_univ_two]
    have h10 : ⟪mklExPoints 1, mklExPoints 0⟫ = (0 : ℝ) := by
      rw [real_inner_comm, h01]
    simp only [mklExG, mklExGrams, mklExKernels, mklExLabels, mklExFeasPt,
      mklAlpha_apply, dotProduct, mulVec, Fin.sum_univ_two, svmKernelMatrix_apply,
      gramMatrix_apply, polyKernel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h00, h11, h01, h10]
    norm_num
  have hQuad0 : (mklAlpha mklExFeasPt).ofLp ⬝ᵥ (mklExG 0 *ᵥ (mklAlpha mklExFeasPt).ofLp) =
      (1 / 2 : ℝ) * (1 - Real.exp (-1)) := by
    have hnorm00 : ‖mklExPoints 0 - mklExPoints 0‖ = 0 := by simp
    have hnorm11 : ‖mklExPoints 1 - mklExPoints 1‖ = 0 := by simp
    have hnorm01 : ‖mklExPoints 0 - mklExPoints 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [mklExPoints, Fin.sum_univ_two]
      norm_num
    have hnorm10 : ‖mklExPoints 1 - mklExPoints 0‖ ^ 2 = 2 := by
      rw [norm_sub_rev]
      exact hnorm01
    simp only [mklExG, mklExGrams, mklExKernels, mklExLabels, mklExFeasPt, mklAlpha_apply,
      dotProduct, mulVec, Fin.sum_univ_two, svmKernelMatrix_apply, gramMatrix_apply,
      gaussianKernel_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hnorm00, hnorm11, hnorm01, hnorm10]
    norm_num
    ring
  have hFeas : mklExFeasPt ∈ X := by
    dsimp only [X, Qi, qi]
    rw [mklSvm_mem_feasibleSet_iff mklExLabels mklExG (fun _ ↦ zero_lt_one)]
    refine ⟨hFeasDom, fun i ↦ ?_⟩
    fin_cases i
    · change (1 / (2 * 1)) *
          ((mklAlpha mklExFeasPt).ofLp ⬝ᵥ (mklExG 0 *ᵥ (mklAlpha mklExFeasPt).ofLp)) -
          mklD mklExFeasPt ≤ 0
      have hexp : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
      have hd : mklD mklExFeasPt = 3 := by simp [mklExFeasPt]
      rw [hQuad0, hd]
      linarith
    · change (1 / (2 * 1)) *
          ((mklAlpha mklExFeasPt).ofLp ⬝ᵥ (mklExG 1 *ᵥ (mklAlpha mklExFeasPt).ofLp)) -
          mklD mklExFeasPt ≤ 0
      have hd : mklD mklExFeasPt = 3 := by simp [mklExFeasPt]
      rw [hQuad1, hd]
      norm_num
  have hInfeas : mklExInfeasPt ∉ X := by
    intro hmem
    dsimp only [X, Qi, qi] at hmem
    rw [mklSvm_mem_feasibleSet_iff mklExLabels mklExG (fun _ ↦ zero_lt_one)] at hmem
    have hcon := hmem.2 1
    have halpha : mklAlpha mklExInfeasPt = mklAlpha mklExFeasPt := by
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [mklExInfeasPt, mklExFeasPt]
    have hd : mklD mklExInfeasPt = 0 := by simp [mklExInfeasPt]
    rw [halpha, hQuad1, hd] at hcon
    norm_num at hcon
  have hObj : qcqpObj Qf qf mklExFeasPt = 21 / 4 := by
    dsimp only [Qf, qf]
    rw [mklSvmObjective_eq]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, mklAlpha_apply, mklD_apply, mklExFeasPt]
    norm_num
  have hDisc :
      mklDiscriminant mklExLabels mklExPoints mklExKernels ![1 / 2, 1 / 2] 3 ![1, 0]
        (WithLp.toLp 2 ![1, 0]) = 1 := by
    rw [mklDiscriminant_def]
    have hpos :
        0 < ∑ j : Fin 2, mklExLabels j * (![1 / 2, 1 / 2] : Fin 2 → ℝ) j *
            (∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i *
              mklExKernels i (mklExPoints j) (WithLp.toLp 2 ![1, 0])) + 3 := by
      have h0 : gaussianKernel 1 (mklExPoints 0) (WithLp.toLp 2 ![1, 0]) = 1 := by
        simp [gaussianKernel_def, mklExPoints]
      have h1 : 0 ≤ gaussianKernel 1 (mklExPoints 1) (WithLp.toLp 2 ![1, 0]) ∧
          gaussianKernel 1 (mklExPoints 1) (WithLp.toLp 2 ![1, 0]) ≤ 1 := by
        rw [gaussianKernel_def]
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
      simp only [Fin.sum_univ_two, mklExLabels, mklExKernels, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      rw [h0]
      linarith [h1.1, h1.2]
    exact Real.sign_of_pos hpos
  refine ⟨hQf, hQi, convex_mklDomain 2 mklExLabels, isClosed_mklDomain 2 mklExLabels, ?_,
    hSmooth, hFeas, hInfeasDom, hInfeas, hObj, hDisc⟩
  change IsStrongSubgradOn Y 0 (qcqpQuad Qf qf 0) (qcqpGrad Qf qf)
  exact isStrongSubgradOn_qcqpQuad_zero hQf qf 0

end MKLExample

/-! ### Joint intended-domain non-vacuity witness (Sections 2–4) -/

section Witness2D

/-- First convex-combination weight `w₀(η) = 1/2 + η / (1 + η^2)` in `[0, 1]`. -/
def exW0 (η : ℝ) : ℝ := 1 / 2 + η / (1 + η ^ 2)

/-- Second convex-combination weight `w₁(η) = 1/2 - η / (1 + η^2)` in `[0, 1]`. -/
def exW1 (η : ℝ) : ℝ := 1 / 2 - η / (1 + η ^ 2)

private lemma exW_bounds (η : ℝ) :
    0 ≤ exW0 η ∧ exW0 η ≤ 1 ∧ 0 ≤ exW1 η ∧ exW1 η ≤ 1 ∧ exW0 η + exW1 η = 1 := by
  have hden : 0 < 1 + η ^ 2 := by positivity
  have hle1 : -(1 + η ^ 2) ≤ 2 * η := by nlinarith [sq_nonneg (η + 1)]
  have hle2 : 2 * η ≤ 1 + η ^ 2 := by nlinarith [sq_nonneg (η - 1)]
  have hdiv_bounds : -(1 / 2 : ℝ) ≤ η / (1 + η ^ 2) ∧ η / (1 + η ^ 2) ≤ 1 / 2 := by
    rw [le_div_iff₀ hden, div_le_iff₀ hden]
    exact ⟨by nlinarith, by nlinarith⟩
  dsimp only [exW0, exW1]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩

private lemma exW_one : exW0 1 = 1 ∧ exW1 1 = 0 := by
  dsimp only [exW0, exW1]
  norm_num

private lemma exW_neg_one : exW0 (-1) = 0 ∧ exW1 (-1) = 1 := by
  dsimp only [exW0, exW1]
  norm_num

/-- Simple projection set `Y = closedBall 0 2 ⊆ ℝ²`. -/
def exY : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 2

/-- Functional constraint family `h(x, η) = (1/2) (w₀(η) x₀² + w₁(η) x₁²) - 1/8` over `η : ℝ`. -/
def exH (x : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (exW0 η * x 0 ^ 2 + exW1 η * x 1 ^ 2) - 1 / 8

/-- Exact gradient `∇_x h(x, η) = (w₀(η) x₀, w₁(η) x₁)` in `ℝ²`. -/
def exGH (x : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![exW0 η * x 0, exW1 η * x 1]

/-- Constraint Lipschitz gradient constant `L(η) = 1`. -/
def exL (_ : ℝ) : ℝ :=
  1

/-- Quadratic objective `f(x) = (1/2) ‖x - (1, 0)‖²` on `ℝ²`. -/
def exF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x - WithLp.toLp 2 ![1, 0]‖ ^ 2

/-- Gradient `∇f(x) = x - (1, 0)` in `ℝ²`. -/
def exGF (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - WithLp.toLp 2 ![1, 0]

/-- Unique constrained minimizer `x^* = (1/2, 0)` on the square `[-1/2, 1/2]²`. -/
def exStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 0]

/-- Infeasible starting point `x₀ = (1, 1) ∈ closedBall 0 2 \ [-1/2, 1/2]²`. -/
def exX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Basic topological and convexity properties (`Nonempty`, `IsClosed`, `Convex`) of `exY`. -/
theorem exY_props : exY.Nonempty ∧ IsClosed exY ∧ Convex ℝ exY :=
  ⟨⟨0, by simp [exY]⟩, Metric.isClosed_closedBall, convex_closedBall 0 2⟩

private lemma exH_mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ feasibleSet exY exH ↔ |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2 := by
  rw [mem_feasibleSet_iff]
  constructor
  · rintro ⟨_, hh⟩
    have h1 := hh 1
    have h2 := hh (-1)
    simp only [exH, exW_one.1, exW_one.2, exW_neg_one.1, exW_neg_one.2, one_mul, zero_mul,
      add_zero, zero_add] at h1 h2
    have hsq0 : x 0 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    have hsq1 : x 1 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hsq0 (by norm_num)),
      abs_le.mpr (abs_le_of_sq_le_sq' hsq1 (by norm_num))⟩
  · rintro ⟨hx0, hx1⟩
    have hx0_sq : x 0 ^ 2 ≤ 1 / 4 := by
      nlinarith [abs_le.mp hx0]
    have hx1_sq : x 1 ^ 2 ≤ 1 / 4 := by
      nlinarith [abs_le.mp hx1]
    refine ⟨?_, fun η ↦ ?_⟩
    · rw [exY, Metric.mem_closedBall, dist_zero_right]
      have hn : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        linarith
      nlinarith [norm_nonneg x]
    · obtain ⟨hw00, _, hw10, _, hsum⟩ := exW_bounds η
      have hcomb : exW0 η * x 0 ^ 2 + exW1 η * x 1 ^ 2 ≤ 1 / 4 := by nlinarith
      dsimp only [exH]
      linarith

/-- Nonemptiness, closedness, and convexity of the feasible square `feasibleSet exY exH`. -/
theorem exX_props :
    (feasibleSet exY exH).Nonempty ∧ IsClosed (feasibleSet exY exH) ∧
      Convex ℝ (feasibleSet exY exH) := by
  refine ⟨⟨0, (exH_mem_feasibleSet_iff 0).mpr (by norm_num)⟩, ?_, ?_⟩
  · have hEq : feasibleSet exY exH =
        {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 / 2} ∩
          {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1 / 2} := by
      ext x
      exact exH_mem_feasibleSet_iff x
    rw [hEq]
    exact (isClosed_Iic.preimage (continuous_abs.comp
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).inter
      (isClosed_Iic.preimage (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)))
  · refine convex_feasibleSet (convex_closedBall 0 2) fun η ↦ ⟨convex_closedBall 0 2, ?_⟩
    intro x _ y _ a b ha hb hab
    obtain ⟨hw00, _, hw10, _, _⟩ := exW_bounds η
    have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha (by linarith : 0 ≤ 1 - a)]
    have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg ha (by linarith : 0 ≤ 1 - a)]
    simp only [exH, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith

private lemma exH_smooth : IsSmoothConstraint exY exH exGH exL := by
  refine ⟨fun _ ↦ zero_lt_one, fun η x _ ↦ ?_, fun η x _ y _ ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    obtain ⟨hw00, hw01, hw10, hw11, _⟩ := exW_bounds η
    have hlin :
        (innerSL ℝ (exGH x η)) h = exW0 η * x 0 * h 0 + exW1 η * x 1 * h 1 := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, exGH, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hdiff :
        exH (x + h) η - exH x η - (innerSL ℝ (exGH x η)) h =
          (1 / 2 : ℝ) * (exW0 η * h 0 ^ 2 + exW1 η * h 1 ^ 2) := by
      rw [hlin]
      simp only [exH, PiLp.add_apply]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hquad : (1 / 2 : ℝ) * (exW0 η * h 0 ^ 2 + exW1 η * h 1 ^ 2) ≤ ‖h‖ ^ 2 := by
      have hsq : ‖h‖ ^ 2 = h 0 ^ 2 + h 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
    calc
      (1 / 2 : ℝ) * (exW0 η * h 0 ^ 2 + exW1 η * h 1 ^ 2) ≤ ‖h‖ ^ 2 := hquad
      _ = ‖h‖ * ‖h‖ := sq ‖h‖
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  · obtain ⟨hw00, hw01, hw10, hw11, _⟩ := exW_bounds η
    have hsq : ‖exGH x η - exGH y η‖ ^ 2 ≤ (exL η * ‖x - y‖) ^ 2 := by
      rw [exL, one_mul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, exGH, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc0 : (exW0 η * x 0 - exW0 η * y 0) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
        have h1 : (exW0 η * x 0 - exW0 η * y 0) ^ 2 = exW0 η ^ 2 * (x 0 - y 0) ^ 2 := by ring
        rw [h1]
        have hsqw : exW0 η ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (x 0 - y 0)]
      have hc1 : (exW1 η * x 1 - exW1 η * y 1) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
        have h1 : (exW1 η * x 1 - exW1 η * y 1) ^ 2 = exW1 η ^ 2 * (x 1 - y 1) ^ 2 := by ring
        rw [h1]
        have hsqw : exW1 η ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (x 1 - y 1)]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_one (norm_nonneg _)) hsq

private lemma exH_convex : ∀ η : ℝ, ConvexOn ℝ exY (fun z ↦ exH z η) := by
  intro η
  refine ⟨convex_closedBall 0 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨hw00, _, hw10, _, _⟩ := exW_bounds η
  have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    nlinarith [sq_nonneg (x 0 - y 0), mul_nonneg ha (by linarith : 0 ≤ 1 - a)]
  have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg ha (by linarith : 0 ≤ 1 - a)]
  simp only [exH, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

private lemma coord_clamp_dist_sq (t : ℝ) :
    (t - max (-1 / 2) (min (1 / 2) t)) ^ 2 ≤
      4 * (max ((1 / 2 : ℝ) * t ^ 2 - 1 / 8) 0) ^ 2 := by
  by_cases hhi : 1 / 2 < t
  · have hm : max (-1 / 2 : ℝ) (min (1 / 2) t) = 1 / 2 := by
      rw [min_eq_left hhi.le, max_eq_right (by norm_num)]
    have hp : 0 ≤ (1 / 2 : ℝ) * t ^ 2 - 1 / 8 := by nlinarith
    rw [hm, max_eq_left hp]
    have hlin : t - 1 / 2 ≤ 2 * ((1 / 2 : ℝ) * t ^ 2 - 1 / 8) := by nlinarith
    have hnonneg : 0 ≤ t - 1 / 2 := by linarith
    nlinarith [sq_nonneg (2 * ((1 / 2 : ℝ) * t ^ 2 - 1 / 8) - (t - 1 / 2))]
  · by_cases hlo : t < -1 / 2
    · have hm : max (-1 / 2 : ℝ) (min (1 / 2) t) = -1 / 2 := by
        rw [min_eq_right (by linarith), max_eq_left hlo.le]
      have hp : 0 ≤ (1 / 2 : ℝ) * t ^ 2 - 1 / 8 := by nlinarith
      rw [hm, max_eq_left hp]
      have hlin : -(1 / 2 : ℝ) - t ≤ 2 * ((1 / 2 : ℝ) * t ^ 2 - 1 / 8) := by nlinarith
      nlinarith [sq_nonneg (2 * ((1 / 2 : ℝ) * t ^ 2 - 1 / 8) - (-(1 / 2 : ℝ) - t))]
    · have hm : max (-1 / 2 : ℝ) (min (1 / 2) t) = t := by
        rw [min_eq_right (not_lt.mp hhi), max_eq_right (not_lt.mp hlo)]
      rw [hm, sub_self, zero_pow two_ne_zero]
      positivity

private lemma ex_linearRegular :
    IsLinearRegular exY (feasibleSet exY exH) TauCeti.Probability.rademacherMeasure exH 8 := by
  refine ⟨by norm_num, fun y _ ↦ TauCeti.Probability.integrable_rademacherMeasure _, fun y _ ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![max (-1 / 2) (min (1 / 2) (y 0)), max (-1 / 2) (min (1 / 2) (y 1))]
  have hw_mem : w ∈ feasibleSet exY exH := by
    rw [exH_mem_feasibleSet_iff]
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · simp only [w, Matrix.cons_val_zero]
      exact le_trans (by norm_num) (le_max_left _ _)
    · simp only [w, Matrix.cons_val_zero]
      exact max_le (by norm_num) (min_le_left _ _)
    · simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact le_trans (by norm_num) (le_max_left _ _)
    · simp only [w, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact max_le (by norm_num) (min_le_left _ _)
  have hdist : Metric.infDist y (feasibleSet exY exH) ^ 2 ≤ ‖y - w‖ ^ 2 := by
    have hle := Metric.infDist_le_dist_of_mem (x := y) hw_mem
    rw [dist_eq_norm] at hle
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hw0_eq : w 0 = max (-1 / 2) (min (1 / 2) (y 0)) := rfl
  have hw1_eq : w 1 = max (-1 / 2) (min (1 / 2) (y 1)) := rfl
  have hint :
      8 * ∫ η, (max (exH y η) 0) ^ 2 ∂TauCeti.Probability.rademacherMeasure =
        4 * (max (exH y (-1)) 0) ^ 2 + 4 * (max (exH y 1) 0) ^ 2 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul]
    ring
  have h1 : exH y 1 = (1 / 2 : ℝ) * y 0 ^ 2 - 1 / 8 := by
    simp [exH, exW_one.1, exW_one.2]
  have hn1 : exH y (-1) = (1 / 2 : ℝ) * y 1 ^ 2 - 1 / 8 := by
    simp [exH, exW_neg_one.1, exW_neg_one.2]
  have hnorm_eq : ‖y - w‖ ^ 2 = (y 0 - w 0) ^ 2 + (y 1 - w 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [hint]
  rw [hnorm_eq, hw0_eq, hw1_eq] at hdist
  have hc0 := coord_clamp_dist_sq (y 0)
  have hc1 := coord_clamp_dist_sq (y 1)
  rw [← h1] at hc0
  rw [← hn1] at hc1
  linarith

/-- The quadratic objective `(exF, exGF)` is `1`-strongly convex on `exY`. -/
theorem exF_strong : IsStrongSubgradOn exY 1 exF exGF := by
  refine ⟨zero_le_one, fun x _ y _ ↦ ?_⟩
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hsplit : y - t = (x - t) + (y - x) := by abel
  have hexp : ‖y - t‖ ^ 2 = ‖x - t‖ ^ 2 + 2 * ⟪x - t, y - x⟫ + ‖y - x‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  dsimp only [exF, exGF]
  change (1 / 2 : ℝ) * ‖x - t‖ ^ 2 + ⟪x - t, y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖y - t‖ ^ 2
  linarith

/-- Exact global optimality of `exStar = (1/2, 0)` on `feasibleSet exY exH` for `exF`. -/
theorem exStar_opt : exStar ∈ optSet (feasibleSet exY exH) exF := by
  rw [mem_optSet_iff]
  refine ⟨(exH_mem_feasibleSet_iff exStar).mpr (by simp [exStar]), fun y hy ↦ ?_⟩
  rw [exH_mem_feasibleSet_iff] at hy
  have hy0 : y 0 ≤ 1 / 2 := (abs_le.mp hy.1).2
  have hval : exF exStar = 1 / 8 := by
    dsimp only [exF, exStar]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hlo : 1 / 8 ≤ exF y := by
    dsimp only [exF]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero]
    have hx0_sq : 1 / 4 ≤ (y 0 - 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (y 1)]
  exact hval.trans_le hlo

private lemma ex_measurability :
    Measurable exF ∧ Measurable exGF ∧ Measurable (Function.uncurry exH) ∧
      Measurable (Function.uncurry exGH) ∧ Measurable exL := by
  have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
  have hw0c : Continuous exW0 :=
    continuous_const.add (continuous_id.div (continuous_const.add (continuous_id.pow 2))
      fun x ↦ by positivity)
  have hw1c : Continuous exW1 :=
    continuous_const.sub (continuous_id.div (continuous_const.add (continuous_id.pow 2))
      fun x ↦ by positivity)
  have hf_cont : Continuous exF :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hgf_cont : Continuous exGF := continuous_id.sub continuous_const
  have hh_cont : Continuous (Function.uncurry exH) := by
    refine (continuous_const.mul ?_).sub continuous_const
    exact ((hw0c.comp continuous_snd).mul ((hc0.comp continuous_fst).pow 2)).add
      ((hw1c.comp continuous_snd).mul ((hc1.comp continuous_fst).pow 2))
  have hgh_cont : Continuous (Function.uncurry exGH) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (hw0c.comp continuous_snd).mul (hc0.comp continuous_fst)
    · exact (hw1c.comp continuous_snd).mul (hc1.comp continuous_fst)
  exact ⟨hf_cont.measurable, hgf_cont.measurable, hh_cont.measurable, hgh_cont.measurable,
    measurable_const⟩

private lemma exX0_mem_exY : exX0 ∈ exY := by
  rw [exY, Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖exX0‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [exX0]
    norm_num
  nlinarith [norm_nonneg exX0]

private lemma ex_isBoundedSMBA (α : ℕ → ℝ) (β : ℝ) :
    IsBoundedSMBA exY (feasibleSet exY exH) exX_props.1 exX_props.2.1 exX_props.2.2
      exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL α β exX0
      (fun k (s : ℕ → ℝ) ↦ s k) 3 3 2 2 := by
  have hx0Y : exX0 ∈ exY := exX0_mem_exY
  have hgf_bd : ∀ z ∈ exY, ‖exGF z‖ ≤ 3 := fun z hz ↦ by
    rw [exY, Metric.mem_closedBall, dist_zero_right] at hz
    have ht : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ≤ 1 := by
      have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))]
    calc
      ‖exGF z‖ = ‖z - WithLp.toLp 2 ![1, 0]‖ := rfl
      _ ≤ ‖z‖ + ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := add_le_add hz ht
      _ = 3 := by norm_num
  have hgh_bd : ∀ z ∈ exY, ∀ η : ℝ, ‖exGH z η‖ ≤ 2 := fun z hz η ↦ by
    rw [exY, Metric.mem_closedBall, dist_zero_right] at hz
    obtain ⟨hw00, hw01, hw10, hw11, _⟩ := exW_bounds η
    have hsq : ‖exGH z η‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [exGH, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hzn : ‖z‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hzn
      have hw0sq : exW0 η ^ 2 ≤ 1 := by nlinarith
      have hw1sq : exW1 η ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), hw0sq, hw1sq]
    nlinarith [norm_nonneg (exGH z η)]
  have hh_bd : ∀ z ∈ exY, ∀ η : ℝ, |exH z η| ≤ 2 := fun z hz η ↦ by
    rw [exY, Metric.mem_closedBall, dist_zero_right] at hz
    obtain ⟨hw00, hw01, hw10, hw11, hsum⟩ := exW_bounds η
    have hzn : ‖z‖ ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
      linarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hzn
    have hcomb_nn : 0 ≤ exW0 η * z 0 ^ 2 + exW1 η * z 1 ^ 2 := by positivity
    have hcomb_le : exW0 η * z 0 ^ 2 + exW1 η * z 1 ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    dsimp only [exH]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro s k
  refine ⟨hgf_bd _ (feasibleSet_subset_left exY exH (hilbertProj_mem (feasibleSet exY exH)
      exX_props.1 exX_props.2.1 exX_props.2.2 _)),
    hgf_bd _ (smbaSeqX_mem exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL α β
      hx0Y _ k),
    fun η ↦ hgh_bd _ (smbaSeqV_mem exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
      α β exX0 _ k) η,
    fun η ↦ hh_bd _ (smbaSeqV_mem exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
      α β exX0 _ k) η⟩

/-- Non-vacuity witness for the convex-objective SMBA theory: on the 2D Rademacher constrained
minimization instance `(exY, exH, exF)` starting from the infeasible point `exX0 = (1, 1) ∈ exY`,
every hypothesis of `th_convex_case2SMBA`, `th_convex_case2SMBA_sqrtLog_rate`, and
`th_convex_case2SMBA_invSqrt_rate` holds simultaneously with `X = [-1/2, 1/2]^2`, `β = 1/2`, and
`L_max = 1`. -/
theorem witness_convex_nonvacuous (k : ℕ) (hk : 1 ≤ k) :
    let X := feasibleSet exY exH
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ P)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun t s ↦ s t
    exX0 ∈ exY ∧ exX0 ∉ X ∧
      ((fun n : ℕ ↦ max (∫ s, (exF (smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2
          exGF exH exGH exL (smbaStepSqrtLogShift 1) (1 / 2) (smbaStepSqrtLogShift 1) exX0
          (fun t ↦ ξ t s) n) - optVal X exF) ∂μ) 0)
        =O[atTop] (fun n : ℕ ↦ Real.log ((n : ℝ) + 3) / Real.sqrt ((n : ℝ) + 1))) ∧
      ((fun n : ℕ ↦ ∫ s, Metric.infDist (smbaWeightedAvgX exY exY_props.1 exY_props.2.1
          exY_props.2.2 exGF exH exGH exL (smbaStepSqrtLogShift 1) (1 / 2)
          (smbaStepSqrtLogShift 1) exX0 (fun t ↦ ξ t s) n) X ^ 2 ∂μ)
        =O[atTop] (fun n : ℕ ↦ Real.log ((n : ℝ) + 3) / Real.sqrt ((n : ℝ) + 1))) ∧
      ((fun n : ℕ ↦ max (∫ s, (exF (smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2
          exGF exH exGH exL (smbaStepInvSqrtShift 1) (1 / 2) (smbaStepInvSqrtShift 1) exX0
          (fun t ↦ ξ t s) n) - optVal X exF) ∂μ) 0)
        =O[atTop] (fun n : ℕ ↦
          1 / Real.sqrt ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1))) ∧
      ((fun n : ℕ ↦ ∫ s, Metric.infDist (smbaWeightedAvgX exY exY_props.1 exY_props.2.1
          exY_props.2.2 exGF exH exGH exL (smbaStepInvSqrtShift 1) (1 / 2)
          (smbaStepInvSqrtShift 1) exX0 (fun t ↦ ξ t s) n) X ^ 2 ∂μ)
        =O[atTop] (fun n : ℕ ↦
          1 / Real.sqrt ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1))) ∧
      ∫ s, (exF (smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
          (smbaStepInvSqrtShift 1) (1 / 2) (smbaStepInvSqrtShift 1) exX0
          (fun t ↦ ξ t s) k) - optVal X exF) ∂μ ≤
        ‖exX0 - hilbertProj (optSet X exF) ⟨exStar, exStar_opt⟩
            (isClosed_optSet_feasible exX_props.2.1 (feasibleSet_subset_left exY exH)
              exF_strong.zero ⟨exStar, exStar_opt⟩)
            (convex_optSet_feasible exY_props.2.2 exX_props.2.2 (feasibleSet_subset_left exY exH)
              exF_strong.zero)
            exX0‖ ^ 2 / (2 * smbaWeightSum (smbaStepInvSqrtShift 1) k) +
          smbaConvConst 8 2 2 1 (1 / 2) * 3 ^ 2 *
            (smbaWeightSqSum (smbaStepInvSqrtShift 1) k /
              (2 * smbaWeightSum (smbaStepInvSqrtShift 1) k)) ∧
      ∫ s, Metric.infDist (smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH
          exGH exL (smbaStepInvSqrtShift 1) (1 / 2) (smbaStepInvSqrtShift 1) exX0
          (fun t ↦ ξ t s) k) X ^ 2 ∂μ ≤
        (2 * smbaStepInvSqrtShift 1 0 * 8 * smbaBhSq 2 2 1 / ((1 / 2) * (1 - 1 / 2))) *
          (‖exX0 - hilbertProj (optSet X exF) ⟨exStar, exStar_opt⟩
              (isClosed_optSet_feasible exX_props.2.1 (feasibleSet_subset_left exY exH)
                exF_strong.zero ⟨exStar, exStar_opt⟩)
              (convex_optSet_feasible exY_props.2.2 exX_props.2.2 (feasibleSet_subset_left exY exH)
                exF_strong.zero)
              exX0‖ ^ 2 / smbaWeightSum (smbaStepInvSqrtShift 1) k +
            smbaHatConst 8 2 2 1 3 3 (1 / 2) *
              (smbaWeightSqSum (smbaStepInvSqrtShift 1) k /
                smbaWeightSum (smbaStepInvSqrtShift 1) k)) := by
  intro X P μ ξ
  have hx0Y : exX0 ∈ exY := exX0_mem_exY
  have hx0nX : exX0 ∉ X := by
    dsimp only [X]
    rw [exH_mem_feasibleSet_iff]
    simp [exX0]
    norm_num
  have hmeas := ex_measurability
  have hBh : 0 < smbaBhSq 2 2 1 := smbaBhSq_pos_of_ne_zero (by norm_num) 2 1
  have hS1 := th_convex_case2SMBA_sqrtLog_rate (hneX := exX_props.1) (hclX := exX_props.2.1)
    (hconvX := exX_props.2.2) exY_props.1 exY_props.2.1 exY_props.2.2 ⟨exStar, exStar_opt⟩
    exF_strong.zero one_pos hx0Y isIIDSample_eval_rademacherMeasure rfl exH_smooth
    exH_convex ex_linearRegular (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hmeas.1 hmeas.2.1 hmeas.2.2.1 hmeas.2.2.2.1 hmeas.2.2.2.2
    (ex_isBoundedSMBA (smbaStepSqrtLogShift 1) (1 / 2)) (fun _ ↦ le_rfl) hBh
  have hS2 := th_convex_case2SMBA_invSqrt_rate (hneX := exX_props.1) (hclX := exX_props.2.1)
    (hconvX := exX_props.2.2) exY_props.1 exY_props.2.1 exY_props.2.2 ⟨exStar, exStar_opt⟩
    exF_strong.zero one_pos hx0Y isIIDSample_eval_rademacherMeasure rfl exH_smooth
    exH_convex ex_linearRegular (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hmeas.1 hmeas.2.1 hmeas.2.2.1 hmeas.2.2.2.1 hmeas.2.2.2.2
    (ex_isBoundedSMBA (smbaStepInvSqrtShift 1) (1 / 2)) (fun _ ↦ le_rfl) hBh
  have hConv := th_convex_case2SMBA (hneX := exX_props.1) (hclX := exX_props.2.1)
    (hconvX := exX_props.2.2) exY_props.1 exY_props.2.1 exY_props.2.2 ⟨exStar, exStar_opt⟩
    exF_strong.zero hx0Y isIIDSample_eval_rademacherMeasure rfl exH_smooth
    exH_convex ex_linearRegular (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (smbaStepInvSqrtShift_pos one_pos) (smbaStepInvSqrtShift_antitone one_pos) hmeas.1 hmeas.2.1
    hmeas.2.2.1 hmeas.2.2.2.1 hmeas.2.2.2.2 (ex_isBoundedSMBA (smbaStepInvSqrtShift 1) (1 / 2))
    (fun _ ↦ le_rfl) hBh hk
  exact ⟨hx0Y, hx0nX, hS1.1, hS1.2, hS2.1, hS2.2, hConv.1, hConv.2⟩

/-- Non-vacuity witness for the strongly convex SMBA theory (`μ = 1`): on the same 2D Rademacher
constrained minimization instance `(exY, exH, exF)` starting from the infeasible point
`exX0 ∈ exY \ X`, every hypothesis of `lemma_main_recc_strconvSMBA`, `th_strconvex_caseSMBA`, and
`th_strconvex_caseSMBA_isBigO` holds simultaneously. -/
theorem witness_strconvex_nonvacuous (k : ℕ) (hk : 1 ≤ k) :
    let X := feasibleSet exY exH
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ_meas : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ P)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun t s ↦ s t
    let Bsq : ℝ := smbaBhSq 2 2 1
    let Chat : ℝ := smbaHatConst 8 2 2 1 3 3 (1 / 2)
    exStar ∈ optSet X exF ∧
      ((k : ℝ) + 1) ^ 2 *
          ∫ s, ‖smbaSeqX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
            (smbaStrongStep 1) (1 / 2) exX0 (fun t ↦ ξ t s) (k + 1) - exStar‖ ^ 2 ∂μ_meas ≤
        (k : ℝ) ^ 2 *
            ∫ s, ‖smbaSeqX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
              (smbaStrongStep 1) (1 / 2) exX0 (fun t ↦ ξ t s) k - exStar‖ ^ 2 ∂μ_meas +
          4 / 1 ^ 2 * Chat -
          2 * ((k : ℝ) + 1) *
            ∫ s, ‖hilbertProj X exX_props.1 exX_props.2.1 exX_props.2.2
              (smbaSeqX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
                (smbaStrongStep 1) (1 / 2) exX0 (fun t ↦ ξ t s) k) - exStar‖ ^ 2 ∂μ_meas -
          ((1 / 2) * (1 - 1 / 2) * ((k : ℝ) + 1) ^ 2 / (2 * 8 * Bsq)) *
            ∫ s, Metric.infDist
              (smbaSeqX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
                (smbaStrongStep 1) (1 / 2) exX0 (fun t ↦ ξ t s) k) X ^ 2 ∂μ_meas ∧
      ((fun n : ℕ ↦ ∫ s, ‖smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH
          exGH exL (smbaStrongStep 1) (1 / 2) smbaStrongWeight exX0 (fun t ↦ ξ t s) n -
          exStar‖ ^ 2 ∂μ_meas)
        =O[atTop] (fun n : ℕ ↦
          Chat / (1 ^ 2 * ((n : ℝ) + 1)) +
            8 * Bsq * Chat / ((1 / 2) * (1 - 1 / 2) * 1 ^ 2 * ((n : ℝ) + 1) ^ 2))) ∧
      ((fun n : ℕ ↦ ∫ s, Metric.infDist (smbaWeightedAvgX exY exY_props.1 exY_props.2.1
          exY_props.2.2 exGF exH exGH exL (smbaStrongStep 1) (1 / 2) smbaStrongWeight exX0
          (fun t ↦ ξ t s) n) X ^ 2 ∂μ_meas)
        =O[atTop] (fun n : ℕ ↦
          8 * Bsq * Chat / ((1 / 2) * (1 - 1 / 2) * 1 ^ 2 * ((n : ℝ) + 1) ^ 2))) ∧
      ∫ s, ‖smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH exGH exL
          (smbaStrongStep 1) (1 / 2) smbaStrongWeight exX0 (fun t ↦ ξ t s) k - exStar‖ ^ 2
          ∂μ_meas ≤
        16 * Chat / (1 ^ 2 * ((k : ℝ) + 1)) +
          64 * 8 * Bsq * Chat / ((1 / 2) * (1 - 1 / 2) * 1 ^ 2 * ((k : ℝ) + 1) ^ 2) ∧
      ∫ s, Metric.infDist (smbaWeightedAvgX exY exY_props.1 exY_props.2.1 exY_props.2.2 exGF exH
          exGH exL (smbaStrongStep 1) (1 / 2) smbaStrongWeight exX0 (fun t ↦ ξ t s) k) X ^ 2
          ∂μ_meas ≤
        32 * 8 * Bsq * Chat / ((1 / 2) * (1 - 1 / 2) * 1 ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  intro X P μ_meas ξ Bsq Chat
  have hx0Y : exX0 ∈ exY := exX0_mem_exY
  have hmeas := ex_measurability
  have hBh : 0 < smbaBhSq 2 2 1 := smbaBhSq_pos_of_ne_zero (by norm_num) 2 1
  have hRecc := lemma_main_recc_strconvSMBA (hneX := exX_props.1) (hclX := exX_props.2.1)
    (hconvX := exX_props.2.2) exY_props.1 exY_props.2.1 exY_props.2.2 one_pos exStar_opt
    exF_strong hx0Y isIIDSample_eval_rademacherMeasure rfl exH_smooth exH_convex ex_linearRegular
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hmeas.2.1 hmeas.2.2.1
    hmeas.2.2.2.1 hmeas.2.2.2.2 (ex_isBoundedSMBA (smbaStrongStep 1) (1 / 2)) (fun _ ↦ le_rfl)
    hBh k
  have hAsymp := th_strconvex_caseSMBA_isBigO (hneX := exX_props.1) (hclX := exX_props.2.1)
    (hconvX := exX_props.2.2) exY_props.1 exY_props.2.1 exY_props.2.2 one_pos exStar_opt
    exF_strong hx0Y isIIDSample_eval_rademacherMeasure rfl exH_smooth exH_convex ex_linearRegular
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hmeas.2.1 hmeas.2.2.1
    hmeas.2.2.2.1 hmeas.2.2.2.2 (ex_isBoundedSMBA (smbaStrongStep 1) (1 / 2)) (fun _ ↦ le_rfl) hBh
  have hExp := th_strconvex_caseSMBA (hneX := exX_props.1) (hclX := exX_props.2.1)
    (hconvX := exX_props.2.2) exY_props.1 exY_props.2.1 exY_props.2.2 one_pos exStar_opt
    exF_strong hx0Y isIIDSample_eval_rademacherMeasure rfl exH_smooth exH_convex ex_linearRegular
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hmeas.2.1 hmeas.2.2.1
    hmeas.2.2.2.1 hmeas.2.2.2.2 (ex_isBoundedSMBA (smbaStrongStep 1) (1 / 2)) (fun _ ↦ le_rfl) hBh
    hk
  exact ⟨exStar_opt, hRecc, hAsymp.1, hAsymp.2, hExp.1, hExp.2⟩

end Witness2D

end Papers.arxiv_2402_15016

end
