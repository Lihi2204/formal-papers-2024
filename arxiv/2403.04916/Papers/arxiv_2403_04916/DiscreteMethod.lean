module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "Numerical solution of FDE-IVPs by using Fractional HBVMs: the fhbvm code",
   arXiv:2403.04916 (v1), https://arxiv.org/abs/2403.04916, DOI:
   https://doi.org/10.1007/s11075-024-01884-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2403_04916.QuasiPolynomial

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Discrete FHBVM(k, s) Method, Butcher Tableau, and Fixed-Point Convergence

Formalizes Section 2.2 and Section 3.4 Part 1 of L. Brugnano, G. Gurioli, and F. Iavernaro,
*Numerical solution of FDE-IVPs by using Fractional HBVMs: the `fhbvm` code*
(`arXiv:2403.04916v1`, `fhbvm_code1.tex`):

1. **Discrete `FHBVM(k, s)` method, Butcher tableau, and `α = 1` reduction (Section 2.2)**:
   `blockMatrixMul`, `norm_blockMatrixMul_le`, `discreteFourierCoeff`, `fhbvmPiecewiseApprox`,
   `fhbvmStepUpdate`, `fhbvmStageVec`, `fhbvmFixedPointMap`, `fhbvmFixedPointMapNonauto`,
   `IsFHBVMFourierSolution`, `IsFHBVMStageSolution`, `fhbvmFourierSolutionEquivStageSolution`,
   `fhbvmButcherTableau`, and the `α = 1` reduction to `HBVM(k, s)`.
2. **Fixed-point iteration and convergence (Section 3.4 Part 1, Theorem 2)**:
   `fhbvmFixedPointIter`, `fhbvmFixedPointIterNonauto`,
   `contractingWith_fhbvmFixedPointMapNonauto`, `tendsto_fhbvmFixedPointIterNonauto`,
   `tendsto_fhbvmFixedPointIter`, linear test barrier, and `k = s = 2, α = 1/2, m = 2` witness.

## Main declarations

- `Papers.arxiv_2403_04916.blockMatrixMul`, `Papers.arxiv_2403_04916.norm_blockMatrixMul_le`,
  `Papers.arxiv_2403_04916.discreteFourierCoeff`,
  `Papers.arxiv_2403_04916.fhbvmPiecewiseApprox`, `Papers.arxiv_2403_04916.fhbvmStepUpdate`.
- `Papers.arxiv_2403_04916.fhbvmStageVec`, `Papers.arxiv_2403_04916.fhbvmFixedPointMap`,
  `Papers.arxiv_2403_04916.fhbvmFixedPointMapNonauto`,
  `Papers.arxiv_2403_04916.IsFHBVMFourierSolution`,
  `Papers.arxiv_2403_04916.IsFHBVMStageSolution`,
  `Papers.arxiv_2403_04916.fhbvmFourierSolutionEquivStageSolution`,
  `Papers.arxiv_2403_04916.fhbvmButcherTableau`,
  `Papers.arxiv_2403_04916.isFHBVMStageSolution_alpha_one_iff`,
  `Papers.arxiv_2403_04916.fhbvmStepUpdate_alpha_one_eq_stageOut`.
- `Papers.arxiv_2403_04916.fhbvmFixedPointIter`,
  `Papers.arxiv_2403_04916.fhbvmFixedPointIterNonauto`,
  `Papers.arxiv_2403_04916.contractingWith_fhbvmFixedPointMapNonauto`,
  `Papers.arxiv_2403_04916.tendsto_fhbvmFixedPointIterNonauto`,
  `Papers.arxiv_2403_04916.tendsto_fhbvmFixedPointIter`,
  `Papers.arxiv_2403_04916.linearTest_matrix_spectralRadius_lt_one_iff`.

## Source correspondence

* `fhbvm_code1.tex`:
  - Section 2.2 (`\label{fhbvms}`–`\label{fhbvmks}`, Remark 3, Definition 1): lines 470–530.
  - Section 3.4 Part 1 (`\label{vformell}`, Theorem 2, linear barrier):
    lines 686–702.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04916

open Filter MeasureTheory Set
open scoped Interval Kronecker Topology ENNReal NNReal Pointwise

/-! ### 1. Fully Discrete FHBVM(k, s) Method, Butcher Tableau, and α = 1 Reduction (Section 2.2) -/

section DiscreteFHBVM

section BlockAlgebra

/-- Block-matrix action of `A : Matrix (Fin r) (Fin c) ℝ` (`A ⊗ I_m`) on `PiLp 2` block vectors
`x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))`. -/
noncomputable def blockMatrixMul {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin c, A i j • x.ofLp j

theorem blockMatrixMul_def {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul A x = WithLp.toLp 2 fun i ↦ ∑ j : Fin c, A i j • x.ofLp j := rfl

@[simp, grind =] theorem blockMatrixMul_apply {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) (i : Fin r) :
    (blockMatrixMul A x).ofLp i = ∑ j : Fin c, A i j • x.ofLp j := rfl

@[simp, grind =] theorem blockMatrixMul_zero_matrix {r c m : ℕ}
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul (0 : Matrix (Fin r) (Fin c) ℝ) x = 0 := by ext i k; simp

@[simp, grind =] theorem blockMatrixMul_zero_vec {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    blockMatrixMul A (0 : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) = 0 := by ext i k; simp

@[simp, grind =] theorem blockMatrixMul_one {r m : ℕ}
    (x : PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul (1 : Matrix (Fin r) (Fin r) ℝ) x = x := by ext i k; simp [Matrix.one_apply]

theorem blockMatrixMul_add_vec {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x y : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul A (x + y) = blockMatrixMul A x + blockMatrixMul A y := by
  ext i k; simp [smul_add, Finset.sum_add_distrib]

theorem blockMatrixMul_sub_vec {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x y : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul A (x - y) = blockMatrixMul A x - blockMatrixMul A y := by
  ext i k; simp [smul_sub, Finset.sum_sub_distrib]

theorem blockMatrixMul_smul_vec {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (a : ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul A (a • x) = a • blockMatrixMul A x := by
  ext i k; simp [Finset.mul_sum, mul_left_comm]

/-- Associativity of `blockMatrixMul` with matrix multiplication:
`blockMatrixMul (A * B) x = blockMatrixMul A (blockMatrixMul B x)`. -/
theorem blockMatrixMul_mul {r d c m : ℕ} (A : Matrix (Fin r) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin c) ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    blockMatrixMul (A * B) x = blockMatrixMul A (blockMatrixMul B x) := by
  ext i l; simp only [blockMatrixMul_apply, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ j : Fin c, (∑ t : Fin d, A i t * B t j) * (x.ofLp j).ofLp l
      = ∑ j : Fin c, ∑ t : Fin d, A i t * (B t j * (x.ofLp j).ofLp l) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ = ∑ t : Fin d, ∑ j : Fin c, A i t * (B t j * (x.ofLp j).ofLp l) := Finset.sum_comm
    _ = ∑ t : Fin d, A i t * ∑ j : Fin c, B t j * (x.ofLp j).ofLp l :=
          Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm

/-- Kronecker-product bridge: entry `(i, a)` of
`((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec fun p ↦ (x.ofLp p.1).ofLp p.2)` equals entry `a`
of block `i` of `blockMatrixMul A x`. -/
theorem kronecker_one_mulVec_eq_blockMatrixMul {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) (i : Fin r) (a : Fin m) :
    ((A ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec
        fun p : Fin c × Fin m ↦ (x.ofLp p.1).ofLp p.2) (i, a) =
      ((blockMatrixMul A x).ofLp i).ofLp a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [blockMatrixMul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Euclidean operator norm bound for Kronecker block action `A ⊗ I_m`:
`‖blockMatrixMul A x‖ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖x‖`. -/
theorem norm_blockMatrixMul_le {r c m : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
    (x : PiLp 2 (fun _ : Fin c ↦ EuclideanSpace ℝ (Fin m))) :
    ‖blockMatrixMul A x‖ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖x‖ := by
  have hsq : ‖blockMatrixMul A x‖ ^ 2 ≤
      (‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ * ‖x‖) ^ 2 := by
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    let col : Fin m → EuclideanSpace ℝ (Fin c) := fun a ↦ WithLp.toLp 2 fun j ↦ (x.ofLp j).ofLp a
    have hnorm_sum : ∑ a : Fin m, ‖col a‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp_rw [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
    have hcol_bound : ∀ a : Fin m, ∑ i : Fin r, ((blockMatrixMul A x).ofLp i).ofLp a ^ 2 ≤
        ‖T‖ ^ 2 * ‖col a‖ ^ 2 := fun a ↦ by
      have hTi : ∀ i : Fin r, (T (col a)).ofLp i = ((blockMatrixMul A x).ofLp i).ofLp a := fun i ↦
        by simp [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, col]
      calc ∑ i : Fin r, ((blockMatrixMul A x).ofLp i).ofLp a ^ 2
          = ∑ i : Fin r, ‖(T (col a)).ofLp i‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hTi i, Real.norm_eq_abs, sq_abs]
        _ = ‖T (col a)‖ ^ 2 := (EuclideanSpace.norm_sq_eq (T (col a))).symm
        _ ≤ (‖T‖ * ‖col a‖) ^ 2 := by gcongr; exact T.le_opNorm (col a)
        _ = ‖T‖ ^ 2 * ‖col a‖ ^ 2 := by ring
    calc ‖blockMatrixMul A x‖ ^ 2
        = ∑ i : Fin r, ‖(blockMatrixMul A x).ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2
            (β := fun _ : Fin r ↦ EuclideanSpace ℝ (Fin m)) (blockMatrixMul A x)
      _ = ∑ i : Fin r, ∑ a : Fin m, ((blockMatrixMul A x).ofLp i).ofLp a ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
      _ = ∑ a : Fin m, ∑ i : Fin r, ((blockMatrixMul A x).ofLp i).ofLp a ^ 2 := Finset.sum_comm
      _ ≤ ∑ a : Fin m, ‖T‖ ^ 2 * ‖col a‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ hcol_bound a
      _ = ‖T‖ ^ 2 * ∑ a : Fin m, ‖col a‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (‖T‖ * ‖x‖) ^ 2 := by rw [hnorm_sum]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

end BlockAlgebra

section DiscreteDefsAndEquiv

section EModuleVars

variable {E : Type*}

/-- Discrete Fourier–Jacobi coefficient $\gamma_j^n = \sum_{i=1}^k b_i P_j(c_i) g(c_i h)$. -/
noncomputable def discreteFourierCoeff [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (k : ℕ) (j : ℕ) (g : ℝ → E) (h : ℝ) : E :=
  ∑ i : Fin k, (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)) •
    g (fhbvmNode α k i * h)

theorem discreteFourierCoeff_def [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (k : ℕ) (j : ℕ) (g : ℝ → E) (h : ℝ) :
    discreteFourierCoeff α k j g h =
      ∑ i : Fin k, (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)) •
        g (fhbvmNode α k i * h) := rfl

/-- Exact quadrature coincidence: for $\alpha > 0$, `discreteFourierCoeff` recovers the exact
coefficients $\gamma_j$ of any polynomial combination
$\tau \mapsto \sum_{m=0}^{s-1} P_m(\tau) \gamma_m$ whenever $s \le k$ and $h \ne 0$. -/
theorem discreteFourierCoeff_sum_fhbvmJacobiPoly [AddCommGroup E] [Module ℝ E]
    {α h : ℝ} {k s : ℕ} (hα : 0 < α) (hh : h ≠ 0) (hsk : s ≤ k) (γ : Fin s → E) (j : Fin s) :
    discreteFourierCoeff α k j
        (fun x ↦ ∑ m : Fin s, (fhbvmJacobiPoly α m).eval (x / h) • γ m) h = γ j := by
  rw [discreteFourierCoeff_def]
  have hexp : ∀ i : Fin k,
      (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)) •
          ∑ m : Fin s, (fhbvmJacobiPoly α m).eval (fhbvmNode α k i * h / h) • γ m =
        ∑ m : Fin s, (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i) *
          (fhbvmJacobiPoly α m).eval (fhbvmNode α k i)) • γ m := fun i ↦ by
    rw [mul_div_cancel_right₀ _ hh, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ smul_smul _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [← Finset.sum_smul, sum_fhbvmQuadWeight_mul_fhbvmJacobiPoly hα (by have := j.2; omega)]
    simp
  · intro m _ hmj
    rw [← Finset.sum_smul, sum_fhbvmQuadWeight_mul_fhbvmJacobiPoly hα
      (by have := j.2; have := m.2; omega)]
    simp [Fin.val_ne_of_ne hmj.symm]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Fully discrete local quasi-polynomial approximation $\sigma_n(c h_n)$. -/
noncomputable def fhbvmPiecewiseApprox [AddCommGroup E] [Module ℝ E]
    (α h_n : ℝ) {s : ℕ} (φ : ℝ → E) (γ : Fin s → E) (c : ℝ) : E :=
  φ c + h_n ^ α • ∑ j : Fin s, localFracIntegral α j c • γ j

theorem fhbvmPiecewiseApprox_def [AddCommGroup E] [Module ℝ E]
    (α h_n : ℝ) {s : ℕ} (φ : ℝ → E) (γ : Fin s → E) (c : ℝ) :
    fhbvmPiecewiseApprox α h_n φ γ c =
      φ c + h_n ^ α • ∑ j : Fin s, localFracIntegral α j c • γ j := rfl

/-- Fully discrete endpoint step update $\bar{y}_n = \phi(1) + \frac{h_n^\alpha}{\Gamma(\alpha + 1)}
\gamma_0^n$. -/
noncomputable def fhbvmStepUpdate [AddCommGroup E] [Module ℝ E]
    (α h_n : ℝ) {s : ℕ} (hs : 0 < s) (φ_end : E) (γ : Fin s → E) : E :=
  φ_end + (h_n ^ α / Real.Gamma (α + 1)) • γ ⟨0, hs⟩

theorem fhbvmStepUpdate_def [AddCommGroup E] [Module ℝ E]
    (α h_n : ℝ) {s : ℕ} (hs : 0 < s) (φ_end : E) (γ : Fin s → E) :
    fhbvmStepUpdate α h_n hs φ_end γ = φ_end + (h_n ^ α / Real.Gamma (α + 1)) • γ ⟨0, hs⟩ := rfl

/-- Evaluation at $c = 1$ of `fhbvmPiecewiseApprox` coincides with `fhbvmStepUpdate` when
$0 < \alpha$ and $0 < s$. -/
theorem fhbvmPiecewiseApprox_one [AddCommGroup E] [Module ℝ E]
    {α : ℝ} (hα : 0 < α) (h_n : ℝ) {s : ℕ} (hs : 0 < s) (φ : ℝ → E) (γ : Fin s → E) :
    fhbvmPiecewiseApprox α h_n φ γ 1 = fhbvmStepUpdate α h_n hs (φ 1) γ := by
  rw [fhbvmPiecewiseApprox_def, fhbvmStepUpdate_def, sum_localFracIntegral_one_smul hα hs,
    smul_smul, div_eq_mul_inv]

end EModuleVars

section ExplicitStageVars

variable (α : ℝ) (k s m : ℕ)

/-- Stage block vector $Y = \boldsymbol{\phi} + (h^\alpha \mathcal{I}_s^\alpha \otimes I_m)\gamma$
in `PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))`. -/
noncomputable def fhbvmStageVec (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)) :=
  φ + h ^ α • blockMatrixMul (fhbvmIntegralMatrix α k s) γ

theorem fhbvmStageVec_def (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    fhbvmStageVec α k s m φ h γ = φ + h ^ α • blockMatrixMul (fhbvmIntegralMatrix α k s) γ := rfl

@[simp, grind =] theorem fhbvmStageVec_apply
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) (i : Fin k) :
    (fhbvmStageVec α k s m φ h γ).ofLp i =
      φ.ofLp i + h ^ α • ∑ j : Fin s, fhbvmIntegralMatrix α k s i j • γ.ofLp j := rfl

end ExplicitStageVars

/-- Blockwise evaluation of a vector field $f$ across a `PiLp 2` stage vector. -/
noncomputable def blockEval {k m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 fun i ↦ f (Y.ofLp i)

theorem blockEval_def {k m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) :
    blockEval f Y = WithLp.toLp 2 fun i ↦ f (Y.ofLp i) := rfl

@[simp, grind =] theorem blockEval_apply {k m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (i : Fin k) :
    (blockEval f Y).ofLp i = f (Y.ofLp i) := rfl

/-- Blockwise evaluation of a time-dependent vector field $f(t_{\mathrm{prev}} + c_i h, Y_i)$. -/
noncomputable def blockEvalNonauto (α : ℝ) (k m : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (t_prev h : ℝ)
    (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 fun i ↦ f (t_prev + fhbvmNode α k i * h) (Y.ofLp i)

theorem blockEvalNonauto_def (α : ℝ) (k m : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (t_prev h : ℝ)
    (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) :
    blockEvalNonauto α k m f t_prev h Y =
      WithLp.toLp 2 fun i ↦ f (t_prev + fhbvmNode α k i * h) (Y.ofLp i) := rfl

@[simp, grind =] theorem blockEvalNonauto_apply (α : ℝ) (k m : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (t_prev h : ℝ)
    (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (i : Fin k) :
    (blockEvalNonauto α k m f t_prev h Y).ofLp i = f (t_prev + fhbvmNode α k i * h) (Y.ofLp i) :=
  rfl

section ExplicitAutoMapVars

variable (α : ℝ) (k s m : ℕ) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
  (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)

/-- Autonomous FHBVM Fourier fixed-point map:
$\gamma \mapsto (\mathcal{P}_s^\top \Omega \otimes I_m)
f(\boldsymbol{\phi} + (h^\alpha \mathcal{I}_s^\alpha \otimes I_m) \gamma)$. -/
noncomputable def fhbvmFixedPointMap (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)) :=
  blockMatrixMul ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
    (blockEval f (fhbvmStageVec α k s m φ h γ))

theorem fhbvmFixedPointMap_def (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    fhbvmFixedPointMap α k s m f φ h γ = blockMatrixMul
      ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
      (blockEval f (fhbvmStageVec α k s m φ h γ)) := rfl

@[simp, grind =] theorem fhbvmFixedPointMap_apply
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) (j : Fin s) :
    (fhbvmFixedPointMap α k s m f φ h γ).ofLp j =
      ∑ i : Fin k, (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)) •
        f (φ.ofLp i + h ^ α • ∑ l : Fin s, localFracIntegral α l (fhbvmNode α k i) • γ.ofLp l) := by
  rw [fhbvmFixedPointMap_def, blockMatrixMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, fhbvmBasisMatrix_apply, fhbvmOmegaMatrix_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, blockEval_apply,
    fhbvmStageVec_apply, fhbvmIntegralMatrix_apply, mul_comm _ (fhbvmQuadWeight α k i)]

/-- Predicate characterizing fixed points of the autonomous discrete Fourier formulation. -/
def IsFHBVMFourierSolution (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) : Prop :=
  γ = fhbvmFixedPointMap α k s m f φ h γ

theorem isFHBVMFourierSolution_def (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    IsFHBVMFourierSolution α k s m f φ h γ = (γ = fhbvmFixedPointMap α k s m f φ h γ) := rfl

/-- Predicate characterizing solutions to the Runge–Kutta stage formulation:
$Y_i = \phi_i + h^\alpha \sum_{r=0}^{k-1} (\mathcal{I}_s^\alpha \mathcal{P}_s^\top \Omega)_{ir}
f(Y_r)$. -/
def IsFHBVMStageSolution (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) : Prop :=
  Y = φ + h ^ α • blockMatrixMul
    (fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
    (blockEval f Y)

theorem isFHBVMStageSolution_def (Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) :
    IsFHBVMStageSolution α k s m f φ h Y = (Y = φ + h ^ α • blockMatrixMul
      (fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
      (blockEval f Y)) := rfl

/-- Explicit 1-to-1 equivalence between solutions $\gamma \in \mathbb{R}^{sm}$ of the Fourier
formulation and stage solutions $Y \in \mathbb{R}^{km}$ of the Runge–Kutta stage formulation.
The forward map sends $\gamma$ to $Y = \boldsymbol{\phi} + (h^\alpha \mathcal{I}_s^\alpha \otimes
I_m) \gamma$, while the inverse sends $Y$ to $\gamma = (\mathcal{P}_s^\top \Omega \otimes I_m)
f(Y)$. -/
noncomputable def fhbvmFourierSolutionEquivStageSolution :
    {γ // IsFHBVMFourierSolution α k s m f φ h γ} ≃
      {Y // IsFHBVMStageSolution α k s m f φ h Y} where
  toFun γ := ⟨fhbvmStageVec α k s m φ h γ.1, by
    have hγ : γ.1 = fhbvmFixedPointMap α k s m f φ h γ.1 := γ.2
    rw [IsFHBVMStageSolution, fhbvmStageVec_def]; conv_lhs => rw [hγ]
    rw [fhbvmFixedPointMap_def, ← blockMatrixMul_mul, Matrix.mul_assoc, fhbvmStageVec_def]⟩
  invFun Y :=
    ⟨blockMatrixMul ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
      (blockEval f Y.1), by
    have hY : Y.1 = φ + h ^ α • blockMatrixMul
        (fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
        (blockEval f Y.1) := Y.2
    rw [IsFHBVMFourierSolution, fhbvmFixedPointMap_def, fhbvmStageVec_def,
      ← blockMatrixMul_mul, ← Matrix.mul_assoc, ← hY]⟩
  left_inv γ := by ext j a; exact congrFun (congrArg (fun v ↦ (v.ofLp j).ofLp) γ.2.symm) a
  right_inv Y := by
    ext i a
    have hY : Y.1 = φ + h ^ α • blockMatrixMul
        (fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
        (blockEval f Y.1) := Y.2
    have hst : fhbvmStageVec α k s m φ h (blockMatrixMul ((fhbvmBasisMatrix α k s).transpose *
        fhbvmOmegaMatrix α k) (blockEval f Y.1)) = Y.1 := by
      rw [fhbvmStageVec_def, ← blockMatrixMul_mul, ← Matrix.mul_assoc]; exact hY.symm
    exact congrFun (congrArg (fun v ↦ (v.ofLp i).ofLp) hst) a

@[simp, grind =] theorem fhbvmFourierSolutionEquivStageSolution_apply
    (γ : {γ // IsFHBVMFourierSolution α k s m f φ h γ}) :
    (fhbvmFourierSolutionEquivStageSolution α k s m f φ h γ).1 =
      fhbvmStageVec α k s m φ h γ.1 := rfl

@[simp, grind =] theorem fhbvmFourierSolutionEquivStageSolution_symm_apply
    (Y : {Y // IsFHBVMStageSolution α k s m f φ h Y}) :
    ((fhbvmFourierSolutionEquivStageSolution α k s m f φ h).symm Y).1 =
      blockMatrixMul ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
        (blockEval f Y.1) := rfl

end ExplicitAutoMapVars

section ExplicitNonautoMapVars

variable (α : ℝ) (k s m : ℕ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (t_prev : ℝ)
  (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)

/-- Non-autonomous FHBVM Fourier fixed-point map: evaluates $f$ at
$t_{\mathrm{prev}} + c_i h$. -/
noncomputable def fhbvmFixedPointMapNonauto
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)) :=
  blockMatrixMul ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
    (blockEvalNonauto α k m f t_prev h (fhbvmStageVec α k s m φ h γ))

theorem fhbvmFixedPointMapNonauto_def (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) :
    fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ = blockMatrixMul
      ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
      (blockEvalNonauto α k m f t_prev h (fhbvmStageVec α k s m φ h γ)) := rfl

@[simp, grind =] theorem fhbvmFixedPointMapNonauto_apply
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))) (j : Fin s) :
    (fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ).ofLp j =
      ∑ i : Fin k, (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)) •
        f (t_prev + fhbvmNode α k i * h) (φ.ofLp i + h ^ α • ∑ l : Fin s,
          localFracIntegral α l (fhbvmNode α k i) • γ.ofLp l) := by
  rw [fhbvmFixedPointMapNonauto_def, blockMatrixMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, fhbvmBasisMatrix_apply, fhbvmOmegaMatrix_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, blockEvalNonauto_apply,
    fhbvmStageVec_apply, fhbvmIntegralMatrix_apply, mul_comm _ (fhbvmQuadWeight α k i)]

end ExplicitNonautoMapVars

section ImplicitMapVars

variable {α : ℝ} {k s m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))} {h : ℝ}

@[simp, grind =] theorem isFHBVMFourierSolution_iff
    {γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))} :
    IsFHBVMFourierSolution α k s m f φ h γ ↔ γ = fhbvmFixedPointMap α k s m f φ h γ := Iff.rfl

/-- Componentwise equivalence between `IsFHBVMFourierSolution` and the componentwise
discrete Fourier equation. -/
theorem isFHBVMFourierSolution_iff_forall
    {γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))} :
    IsFHBVMFourierSolution α k s m f φ h γ ↔ ∀ j : Fin s, γ.ofLp j =
      ∑ i : Fin k, (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i)) •
        f (φ.ofLp i + h ^ α • ∑ l : Fin s, localFracIntegral α l (fhbvmNode α k i) • γ.ofLp l) := by
  rw [isFHBVMFourierSolution_iff, PiLp.ext_iff]; simp_rw [fhbvmFixedPointMap_apply]

@[simp, grind =] theorem isFHBVMStageSolution_iff
    {Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))} :
    IsFHBVMStageSolution α k s m f φ h Y ↔ Y = φ + h ^ α • blockMatrixMul
      (fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
      (blockEval f Y) := Iff.rfl

/-- Componentwise characterization of `IsFHBVMStageSolution`. -/
theorem isFHBVMStageSolution_iff_forall
    {Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))} :
    IsFHBVMStageSolution α k s m f φ h Y ↔
      ∀ i : Fin k, Y.ofLp i = φ.ofLp i + h ^ α • ∑ r : Fin k, (fhbvmIntegralMatrix α k s *
        (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k) i r • f (Y.ofLp r) := by
  rw [isFHBVMStageSolution_iff, PiLp.ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, blockMatrixMul_apply, blockEval_apply]

end ImplicitMapVars

/-- The $k$-stage Runge–Kutta Butcher tableau associated with $\mathrm{FHBVM}(k, s)$:
$A = \mathcal{I}_s^\alpha \mathcal{P}_s^\top \Omega$, $b = (b_1, \dots, b_k)^\top$, and
$c = (c_1, \dots, c_k)^\top$. -/
noncomputable def fhbvmButcherTableau (α : ℝ) (k s : ℕ) : ButcherTableau k where
  matrix := fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k
  weights := fhbvmQuadWeight α k
  nodes := fhbvmNode α k

theorem fhbvmButcherTableau_def (α : ℝ) (k s : ℕ) :
    fhbvmButcherTableau α k s =
      ⟨fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k,
        fhbvmQuadWeight α k, fhbvmNode α k⟩ := rfl

@[simp, grind =] theorem fhbvmButcherTableau_matrix (α : ℝ) (k s : ℕ) :
    (fhbvmButcherTableau α k s).matrix =
      fhbvmIntegralMatrix α k s * (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k := rfl

@[simp, grind =] theorem fhbvmButcherTableau_weights (α : ℝ) (k s : ℕ) :
    (fhbvmButcherTableau α k s).weights = fhbvmQuadWeight α k := rfl

@[simp, grind =] theorem fhbvmButcherTableau_nodes (α : ℝ) (k s : ℕ) :
    (fhbvmButcherTableau α k s).nodes = fhbvmNode α k := rfl

/-- Classical ODE ($\alpha = 1$) history invariance on graded meshes: for $0 < s$,
`quasiPolyGradedHistory 1 h₁ r y₀ γ n c` is independent of $c$ and collapses to
$y_0 + \sum_{\nu < n} h_1 r^\nu \gamma_{\nu, 0}$. -/
theorem quasiPolyGradedHistory_alpha_one (h₁ r : ℝ) {N s m : ℕ} (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin m)) (γ : Fin N → Fin s → EuclideanSpace ℝ (Fin m))
    (n : Fin N) (c : ℝ) :
    quasiPolyGradedHistory 1 h₁ r y₀ γ n c =
      y₀ + ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n),
        (h₁ * r ^ (ν : ℕ)) • γ ν ⟨0, hs⟩ := by
  rw [quasiPolyGradedHistory_def]; congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Real.rpow_one, one_mul, Real.rpow_natCast, Finset.sum_eq_single ⟨0, hs⟩]
  · simp [historyFracIntegral_alpha_one]
  · intro j _ hj; rw [historyFracIntegral_alpha_one,
      ite_eq_right (fun h0 ↦ absurd (Fin.ext h0) hj), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Classical ODE ($\alpha = 1$) history invariance on uniform meshes: for $0 < s$,
`quasiPolyUniformHistory 1 h₁ y₀ γ n c` is independent of $c$ and collapses to
$y_0 + \sum_{\nu < n} h_1 \gamma_{\nu, 0}$. -/
theorem quasiPolyUniformHistory_alpha_one (h₁ : ℝ) {N s m : ℕ} (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin m)) (γ : Fin N → Fin s → EuclideanSpace ℝ (Fin m))
    (n : Fin N) (c : ℝ) :
    quasiPolyUniformHistory 1 h₁ y₀ γ n c =
      y₀ + ∑ ν ∈ Finset.univ.filter (fun ν : Fin N ↦ ν < n), h₁ • γ ν ⟨0, hs⟩ := by
  rw [quasiPolyUniformHistory_def]; congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Real.rpow_one, Finset.sum_eq_single ⟨0, hs⟩]
  · simp [historyFracIntegral_alpha_one]
  · intro j _ hj; rw [historyFracIntegral_alpha_one,
      ite_eq_right (fun h0 ↦ absurd (Fin.ext h0) hj), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Classical ODE ($\alpha = 1$) stage equivalence: with constant history
$\phi_i = y_{\mathrm{prev}}$, `IsFHBVMStageSolution 1 k s m f (fun _ ↦ y_prev) h Y` coincides
with `(fhbvmButcherTableau 1 k s).IsStageSolution f h y_prev Y.ofLp`. -/
theorem isFHBVMStageSolution_alpha_one_iff {k s m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y_prev : EuclideanSpace ℝ (Fin m)} {h : ℝ}
    {Y : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))} :
    IsFHBVMStageSolution 1 k s m f (WithLp.toLp 2 fun _ ↦ y_prev) h Y ↔
      (fhbvmButcherTableau 1 k s).IsStageSolution f h y_prev Y.ofLp := by
  rw [isFHBVMStageSolution_iff_forall, ButcherTableau.isStageSolution_iff_forall]
  simp only [Real.rpow_one, fhbvmButcherTableau_matrix]
  exact ⟨fun H i ↦ (H i).symm, fun H i ↦ (H i).symm⟩

/-- Classical ODE ($\alpha = 1$) step update reduction to `HBVM(k, s)`: when $0 < s$ and
$(Y, \gamma)$ correspond under the Fourier–stage equivalence at $\alpha = 1$ with constant history
$y_{\mathrm{prev}}$, the endpoint update `fhbvmStepUpdate 1 h hs y_prev γ.ofLp` equals the
Runge–Kutta readout `(fhbvmButcherTableau 1 k s).stageOut f h y_prev Y.ofLp`. -/
theorem fhbvmStepUpdate_alpha_one_eq_stageOut {k s m : ℕ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y_prev : EuclideanSpace ℝ (Fin m)) (h : ℝ)
    (Y : {Y // IsFHBVMStageSolution 1 k s m f (WithLp.toLp 2 fun _ ↦ y_prev) h Y}) :
    let γ := ((fhbvmFourierSolutionEquivStageSolution 1 k s m f
      (WithLp.toLp 2 fun _ ↦ y_prev) h).symm Y).1
    fhbvmStepUpdate 1 h hs y_prev γ.ofLp =
      (fhbvmButcherTableau 1 k s).stageOut f h y_prev Y.1.ofLp := by
  dsimp only; rw [fhbvmStepUpdate_def, fhbvmFourierSolutionEquivStageSolution_symm_apply,
    ButcherTableau.stageOut_apply, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
    div_one, blockMatrixMul_apply]
  have hrow : ∀ i : Fin k, ((fhbvmBasisMatrix 1 k s).transpose * fhbvmOmegaMatrix 1 k) ⟨0, hs⟩ i =
      fhbvmQuadWeight 1 k i := fun i ↦ by
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, fhbvmBasisMatrix_apply,
      fhbvmOmegaMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [fhbvmJacobiPoly_zero one_pos, Polynomial.eval_one, one_mul]
  congr 1; rw [Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [blockEval_apply, fhbvmButcherTableau_weights, smul_smul, smul_smul, hrow i]

end DiscreteDefsAndEquiv

end DiscreteFHBVM

/-! ### 2. Fixed-Point Iteration, Theorem 2, and Linear Stepsize Barrier (Section 3.4 Part 1) -/

section FixedPointConvergence

section IteratesAndBounds

section IterVars

variable (α : ℝ) (k s m : ℕ)

section IterAuto

variable (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
  (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)
  (γ₀ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)))

/-- Fixed-point iteration
$\boldsymbol{\gamma}^{n,\ell} = (\text{map})^{[\ell]}(\boldsymbol{\gamma}_0)$ for the
autonomous formulation. -/
noncomputable def fhbvmFixedPointIter (ℓ : ℕ) :
    PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)) := (fhbvmFixedPointMap α k s m f φ h)^[ℓ] γ₀

theorem fhbvmFixedPointIter_def (ℓ : ℕ) :
    fhbvmFixedPointIter α k s m f φ h γ₀ ℓ = (fhbvmFixedPointMap α k s m f φ h)^[ℓ] γ₀ := rfl

@[simp, grind =] theorem fhbvmFixedPointIter_zero :
    fhbvmFixedPointIter α k s m f φ h γ₀ 0 = γ₀ := rfl

@[simp, grind =] theorem fhbvmFixedPointIter_succ (ℓ : ℕ) :
    fhbvmFixedPointIter α k s m f φ h γ₀ (ℓ + 1) =
      fhbvmFixedPointMap α k s m f φ h (fhbvmFixedPointIter α k s m f φ h γ₀ ℓ) :=
  Function.iterate_succ_apply' _ _ _

end IterAuto

section IterNonauto

variable (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (t_prev : ℝ)
  (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) (h : ℝ)
  (γ₀ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)))

/-- Fixed-point iteration for the non-autonomous formulation. -/
noncomputable def fhbvmFixedPointIterNonauto (ℓ : ℕ) :
    PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)) :=
  (fhbvmFixedPointMapNonauto α k s m f t_prev φ h)^[ℓ] γ₀

theorem fhbvmFixedPointIterNonauto_def (ℓ : ℕ) :
    fhbvmFixedPointIterNonauto α k s m f t_prev φ h γ₀ ℓ =
      (fhbvmFixedPointMapNonauto α k s m f t_prev φ h)^[ℓ] γ₀ := rfl

@[simp, grind =] theorem fhbvmFixedPointIterNonauto_zero :
    fhbvmFixedPointIterNonauto α k s m f t_prev φ h γ₀ 0 = γ₀ := rfl

@[simp, grind =] theorem fhbvmFixedPointIterNonauto_succ (ℓ : ℕ) :
    fhbvmFixedPointIterNonauto α k s m f t_prev φ h γ₀ (ℓ + 1) =
      fhbvmFixedPointMapNonauto α k s m f t_prev φ h
        (fhbvmFixedPointIterNonauto α k s m f t_prev φ h γ₀ ℓ) :=
  Function.iterate_succ_apply' _ _ _

end IterNonauto

end IterVars

private lemma norm_blockEvalNonauto_sub_le {α L t_prev h : ℝ} {k m : ℕ}
    (hα : 0 < α) (hh : 0 < h) (hL : 0 ≤ L)
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t ∈ Icc t_prev (t_prev + h), ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (Y Z : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m))) :
    ‖blockEvalNonauto α k m f t_prev h Y - blockEvalNonauto α k m f t_prev h Z‖ ≤ L * ‖Y - Z‖ := by
  have hsq : ‖blockEvalNonauto α k m f t_prev h Y - blockEvalNonauto α k m f t_prev h Z‖ ^ 2 ≤
      (L * ‖Y - Z‖) ^ 2 := by
    have hcomp : ∀ i : Fin k, ‖f (t_prev + fhbvmNode α k i * h) (Y.ofLp i) -
          f (t_prev + fhbvmNode α k i * h) (Z.ofLp i)‖ ^ 2 ≤ L ^ 2 * ‖Y.ofLp i - Z.ofLp i‖ ^ 2 :=
      fun i ↦ by
        have hci := fhbvmNode_mem_Ioo hα i
        have ht : t_prev + fhbvmNode α k i * h ∈ Icc t_prev (t_prev + h) :=
          ⟨by linarith [mul_nonneg hci.1.le hh.le], by nlinarith [hci.2.le, hh.le]⟩
        calc _ ≤ (L * ‖Y.ofLp i - Z.ofLp i‖) ^ 2 := by gcongr; exact hf _ ht (Y.ofLp i) (Z.ofLp i)
          _ = _ := by ring
    calc ‖blockEvalNonauto α k m f t_prev h Y - blockEvalNonauto α k m f t_prev h Z‖ ^ 2
        = ∑ i : Fin k, ‖f (t_prev + fhbvmNode α k i * h) (Y.ofLp i) -
            f (t_prev + fhbvmNode α k i * h) (Z.ofLp i)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp
      _ ≤ ∑ i : Fin k, L ^ 2 * ‖Y.ofLp i - Z.ofLp i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcomp i
      _ = L ^ 2 * ∑ i : Fin k, ‖Y.ofLp i - Z.ofLp i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (L * ‖Y - Z‖) ^ 2 := by rw [mul_pow, PiLp.norm_sq_eq_of_L2
          (β := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)) (Y - Z)]; simp [PiLp.sub_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hsq

/-- For $\alpha > 0$, $h > 0$, $L \ge 0$, if $f$ is $L$-Lipschitz on
$[t_{\mathrm{prev}}, t_{\mathrm{prev}} + h]$ and
$h^\alpha L \|\mathcal{P}_s^\top \Omega\| \|\mathcal{I}_s^\alpha\| < 1$, then
`fhbvmFixedPointMapNonauto α k s m f t_prev φ h` is a contraction on
`PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m))`. -/
theorem contractingWith_fhbvmFixedPointMapNonauto {α L t_prev h : ℝ} {k s m : ℕ}
    (hα : 0 < α) (hh : 0 < h) (hL : 0 ≤ L)
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t ∈ Icc t_prev (t_prev + h), ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)))
    (hbound : h ^ α * L *
      ‖(Matrix.toEuclideanLin
        ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖ < 1) :
    let K : NNReal := ⟨h ^ α * L * ‖(Matrix.toEuclideanLin
      ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖, by positivity⟩
    ContractingWith K (fhbvmFixedPointMapNonauto α k s m f t_prev φ h) := by
  intro K; refine ⟨by exact_mod_cast hbound, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_⟩
  change dist (fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ₁)
      (fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ₂) ≤ (K : ℝ) * dist γ₁ γ₂
  rw [dist_eq_norm, dist_eq_norm]
  let A := (fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k
  let B := fhbvmIntegralMatrix α k s
  have hdiff : fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ₁ -
        fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ₂ =
      blockMatrixMul A (blockEvalNonauto α k m f t_prev h (fhbvmStageVec α k s m φ h γ₁) -
        blockEvalNonauto α k m f t_prev h (fhbvmStageVec α k s m φ h γ₂)) := by
    rw [fhbvmFixedPointMapNonauto_def, fhbvmFixedPointMapNonauto_def, blockMatrixMul_sub_vec]
  have hst : fhbvmStageVec α k s m φ h γ₁ - fhbvmStageVec α k s m φ h γ₂ =
      h ^ α • blockMatrixMul B (γ₁ - γ₂) := by
    rw [fhbvmStageVec_def, fhbvmStageVec_def, add_sub_add_left_eq_sub, ← smul_sub,
      blockMatrixMul_sub_vec]
  calc ‖fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ₁ -
          fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ₂‖
      ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ *
          ‖blockEvalNonauto α k m f t_prev h (fhbvmStageVec α k s m φ h γ₁) -
            blockEvalNonauto α k m f t_prev h (fhbvmStageVec α k s m φ h γ₂)‖ :=
        hdiff ▸ norm_blockMatrixMul_le A _
    _ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ *
          (L * ‖fhbvmStageVec α k s m φ h γ₁ - fhbvmStageVec α k s m φ h γ₂‖) :=
        mul_le_mul_of_nonneg_left (norm_blockEvalNonauto_sub_le hα hh hL hf _ _) (norm_nonneg _)
    _ = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ *
          (L * (h ^ α * ‖blockMatrixMul B (γ₁ - γ₂)‖)) := by
        rw [hst, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hh α)]
    _ ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ *
          (L * (h ^ α * (‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖γ₁ - γ₂‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_blockMatrixMul_le B (γ₁ - γ₂)) (Real.rpow_nonneg hh.le α)) hL) (norm_nonneg _)
    _ = (K : ℝ) * ‖γ₁ - γ₂‖ := by
        change _ = (h ^ α * L * ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ *
          ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖) * ‖γ₁ - γ₂‖; ring

/-- **Theorem 2 (`\label{fpit}`, non-autonomous)**: for $\alpha > 0$ and $h > 0$, if $f$ is
$L$-Lipschitz on $[t_{\mathrm{prev}}, t_{\mathrm{prev}} + h]$ and
$h^\alpha L \|\mathcal{P}_s^\top \Omega\| \|\mathcal{I}_s^\alpha\| < 1$, there exists a unique fixed
point $\gamma^*$ of `fhbvmFixedPointMapNonauto α k s m f t_prev φ h`, and for every starting vector
$\gamma_0$, the iteration `fhbvmFixedPointIterNonauto α k s m f t_prev φ h γ₀ ℓ` converges to
$\gamma^*$ as $\ell \to \infty$. -/
theorem tendsto_fhbvmFixedPointIterNonauto {α L t_prev h : ℝ} {k s m : ℕ}
    (hα : 0 < α) (hh : 0 < h)
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t ∈ Icc t_prev (t_prev + h), ∀ u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)))
    (hbound : h ^ α * L *
      ‖(Matrix.toEuclideanLin
        ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖ < 1) :
    ∃! γ_star : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)),
      fhbvmFixedPointMapNonauto α k s m f t_prev φ h γ_star = γ_star ∧
      ∀ γ₀, Tendsto (fhbvmFixedPointIterNonauto α k s m f t_prev φ h γ₀) atTop (𝓝 γ_star) := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · have : Subsingleton (PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin 0))) := by
      refine ⟨fun x y ↦ ?_⟩; ext j a; exact Fin.elim0 a
    refine ⟨0, ⟨Subsingleton.elim _ _, fun γ₀ ↦ ?_⟩, fun γ' _ ↦ Subsingleton.elim _ _⟩
    exact tendsto_const_nhds.congr fun ℓ ↦ Subsingleton.elim _ _
  · have hL : 0 ≤ L := by
      let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have hu_ne : u ≠ 0 := fun h0 ↦
        one_ne_zero (α := ℝ) (by simpa [u] using congrFun (congrArg WithLp.ofLp h0) ⟨0, hm⟩)
      have h0 : 0 ≤ L * ‖u - 0‖ :=
        (norm_nonneg _).trans (hf t_prev ⟨le_rfl, by linarith⟩ u 0)
      rw [sub_zero] at h0
      exact nonneg_of_mul_nonneg_left h0 (norm_pos_iff.mpr hu_ne)
    have hc := contractingWith_fhbvmFixedPointMapNonauto hα hh hL hf φ hbound
    refine ⟨hc.fixedPoint _, ⟨hc.fixedPoint_isFixedPt, fun γ₀ ↦ ?_⟩, fun γ' ⟨hfix, _⟩ ↦
      hc.fixedPoint_unique hfix⟩
    exact hc.tendsto_iterate_fixedPoint γ₀

/-- **Theorem 2 (`\label{fpit}`, autonomous)**: fixed-point contraction and global convergence for
autonomous FHBVM Fourier coefficients. -/
theorem tendsto_fhbvmFixedPointIter {α L h : ℝ} {k s m : ℕ}
    (hα : 0 < α) (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ u v, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin m)))
    (hbound : h ^ α * L *
      ‖(Matrix.toEuclideanLin
        ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α k s)).toContinuousLinearMap‖ < 1) :
    ∃! γ_star : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin m)),
      IsFHBVMFourierSolution α k s m f φ h γ_star ∧
      ∀ γ₀, Tendsto (fhbvmFixedPointIter α k s m f φ h γ₀) atTop (𝓝 γ_star) := by
  obtain ⟨γ_star, ⟨hfix, htend⟩, huniq⟩ := tendsto_fhbvmFixedPointIterNonauto (t_prev := 0) hα hh
    (fun _ _ u v ↦ hf u v) φ hbound
  have hmap_eq : fhbvmFixedPointMap α k s m f φ h =
      fhbvmFixedPointMapNonauto α k s m (fun _ ↦ f) 0 φ h := rfl
  refine ⟨γ_star, ⟨?_, fun γ₀ ↦ ?_⟩, fun γ' ⟨hsol, ht'⟩ ↦ ?_⟩
  · rw [IsFHBVMFourierSolution, hmap_eq]; exact hfix.symm
  · change Tendsto (fun ℓ ↦ (fhbvmFixedPointMap α k s m f φ h)^[ℓ] γ₀) atTop (𝓝 γ_star)
    rw [hmap_eq]; exact htend γ₀
  · exact huniq γ' ⟨by rw [← hmap_eq]; exact hsol.symm, fun γ₀ ↦ by
      change Tendsto (fun ℓ ↦ (fhbvmFixedPointMapNonauto α k s m (fun _ ↦ f) 0 φ h)^[ℓ] γ₀)
        atTop (𝓝 γ'); rw [← hmap_eq]; exact ht' γ₀⟩

end IteratesAndBounds

section LinearStepsizeBarrier

/-- Linear test problem $f(y) = -\lambda y$ ($m = 1$): the autonomous fixed-point map acts linearly
via the iteration matrix $-(h^\alpha \lambda) X_s^\alpha$. -/
theorem fhbvmFixedPointMap_linear_test {α lam h : ℝ} {k s : ℕ}
    (φ : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 1)))
    (γ : PiLp 2 (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin 1))) :
    fhbvmFixedPointMap α k s 1 (fun y ↦ -lam • y) φ h γ =
      -lam • blockMatrixMul ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
        (WithLp.toLp 2 fun i ↦ φ.ofLp i) +
      blockMatrixMul (-(h ^ α * lam) • fhbvmXMatrix α k s) γ := by
  ext j a; have ha : a = 0 := Subsingleton.elim a 0; subst ha; rw [fhbvmFixedPointMap_apply]
  have hrhs : ((-lam • blockMatrixMul ((fhbvmBasisMatrix α k s).transpose * fhbvmOmegaMatrix α k)
        (WithLp.toLp 2 fun i ↦ φ.ofLp i) +
      blockMatrixMul (-(h ^ α * lam) • fhbvmXMatrix α k s) γ).ofLp j).ofLp 0 =
      (-lam * ∑ i : Fin k, fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval
          (fhbvmNode α k i) * (φ.ofLp i).ofLp 0) +
        ∑ l : Fin s, (-(h ^ α * lam) * ∑ i : Fin k, fhbvmQuadWeight α k i *
          (fhbvmJacobiPoly α j).eval (fhbvmNode α k i) *
          localFracIntegral α l (fhbvmNode α k i)) * (γ.ofLp l).ofLp 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, blockMatrixMul_apply, neg_smul,
      PiLp.neg_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      Matrix.neg_apply]
    congr 1
    · rw [← neg_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, fhbvmBasisMatrix_apply,
        fhbvmOmegaMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, fhbvmXMatrix_apply]
      ring
  rw [hrhs]
  have h1 : ∀ i : Fin k, ((fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval
      (fhbvmNode α k i)) • (-lam • (φ.ofLp i + h ^ α • ∑ l : Fin s,
        localFracIntegral α l (fhbvmNode α k i) • γ.ofLp l))).ofLp 0 =
      -(lam * (fhbvmQuadWeight α k i * (fhbvmJacobiPoly α j).eval (fhbvmNode α k i) *
          (φ.ofLp i).ofLp 0)) + ∑ l : Fin s, -(h ^ α * lam) * (fhbvmQuadWeight α k i *
        (fhbvmJacobiPoly α j).eval (fhbvmNode α k i) * localFracIntegral α l (fhbvmNode α k i)) *
        (γ.ofLp l).ofLp 0 := fun i ↦ by
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
    rw [mul_neg, mul_add, Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum,
      neg_add_rev, add_comm, ← Finset.sum_neg_distrib]
    congr 1; · ring
    · exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  · rw [← Finset.mul_sum]; ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Stepsize barrier for the linear test equation $y^{(\alpha)} = -\lambda y$ ($\alpha > 0$,
$\lambda > 0$, $\rho > 0$): the spectral radius bound $(h^\alpha \lambda) \rho < 1$ holds if and
only if $h < (\lambda \rho)^{-1 / \alpha}$. -/
theorem linearTest_spectralRadius_lt_one_iff {α lam h ρ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hh : 0 < h) (hρ : 0 < ρ) :
    h ^ α * lam * ρ < 1 ↔ h < (lam * ρ) ^ (-(1 / α)) := by
  have hlρ : 0 < lam * ρ := mul_pos hlam hρ
  have hrew : h ^ α * lam * ρ < 1 ↔ h ^ α < (lam * ρ)⁻¹ := by
    rw [mul_assoc, ← lt_div_iff₀ hlρ, one_div]
  have hrpow : (lam * ρ)⁻¹ = ((lam * ρ) ^ (-(1 / α))) ^ α := by
    rw [← Real.rpow_mul hlρ.le, neg_mul, one_div_mul_cancel hα.ne', Real.rpow_neg_one]
  rw [hrew, hrpow]
  have hbase : 0 < (lam * ρ) ^ (-(1 / α)) := Real.rpow_pos_of_pos hlρ _
  constructor
  · intro H; by_contra hge; push Not at hge
    exact not_lt_of_ge (Real.rpow_le_rpow hbase.le hge hα.le) H
  · intro H; exact Real.rpow_lt_rpow hh.le H hα

/-- Spectrum-level form of the linear test stepsize barrier (`spectrum.spectralRadius`): for
$\alpha > 0$, $\lambda > 0$, $h > 0$, and $X_s^\alpha$ with positive real spectral radius $\rho =
(\mathrm{spectralRadius}\,\mathbb{C}\,
((X_s^\alpha).\mathrm{map}\,\mathbb{R}\to\mathbb{C})).\mathrm{toReal} > 0$,
the iteration matrix $-(h^\alpha \lambda) X_s^\alpha$ has spectral radius $< 1$ iff
$h < (\lambda \rho)^{-1/\alpha}$. -/
theorem linearTest_matrix_spectralRadius_lt_one_iff {α lam h : ℝ} {k s : ℕ}
    (hα : 0 < α) (hlam : 0 < lam) (hh : 0 < h)
    (hspec_pos : 0 < (spectralRadius ℂ ((fhbvmXMatrix α k s).map Complex.ofRealHom)).toReal) :
    spectralRadius ℂ ((-(h ^ α * lam) • fhbvmXMatrix α k s).map Complex.ofRealHom) < 1 ↔
      h < (lam *
        (spectralRadius ℂ ((fhbvmXMatrix α k s).map Complex.ofRealHom)).toReal) ^ (-(1 / α)) := by
  let Xℂ : Matrix (Fin s) (Fin s) ℂ := (fhbvmXMatrix α k s).map Complex.ofRealHom
  let c : ℝ := -(h ^ α * lam)
  have hs_pos : 0 < s := by
    by_contra hs0; have h0 : s = 0 := Nat.eq_zero_of_not_pos hs0; subst h0
    rw [spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero] at hspec_pos
    exact lt_irrefl 0 hspec_pos
  have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  have : Nontrivial (Matrix (Fin s) (Fin s) ℂ) := inferInstance
  let : NormedRing (Matrix (Fin s) (Fin s) ℂ) := Matrix.instL2OpNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin s) (Fin s) ℂ) := Matrix.instL2OpNormedAlgebra
  have hne : (spectrum ℂ Xℂ).Nonempty := spectrum.nonempty Xℂ
  have htop : spectralRadius ℂ Xℂ < ⊤ :=
    lt_of_le_of_lt (spectrum.spectralRadius_le_pow_nnNorm_pow_one_div ℂ Xℂ 0)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top))
  have hmap_smul : (c • fhbvmXMatrix α k s).map Complex.ofRealHom = (c : ℂ) • Xℂ := by
    ext i j; simp [Xℂ]
  have hsr_smul : spectralRadius ℂ ((c : ℂ) • Xℂ) = (‖(c : ℂ)‖₊ : ℝ≥0∞) * spectralRadius ℂ Xℂ := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
      spectrum.smul_eq_smul (c : ℂ) Xℂ hne, ENNReal.mul_iSup]
    apply le_antisymm
    · refine iSup₂_le fun z hz ↦ ?_
      rcases Set.mem_smul_set.mp hz with ⟨w, hw, rfl⟩
      rw [smul_eq_mul, nnNorm_mul, ENNReal.coe_mul, ← ENNReal.mul_iSup]
      exact mul_le_mul_right (le_iSup₂ (α := ℝ≥0∞) (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) w hw) _
    · refine iSup_le fun w ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun hw ↦ ?_
      have hmem : (c : ℂ) * w ∈ (c : ℂ) • spectrum ℂ Xℂ := Set.smul_mem_smul_set hw
      calc (‖(c : ℂ)‖₊ : ℝ≥0∞) * (‖w‖₊ : ℝ≥0∞) = (‖(c : ℂ) * w‖₊ : ℝ≥0∞) := by
            rw [← ENNReal.coe_mul, ← nnNorm_mul]
        _ ≤ ⨆ (_ : (c : ℂ) * w ∈ (c : ℂ) • spectrum ℂ Xℂ), (‖(c : ℂ) * w‖₊ : ℝ≥0∞) :=
            le_iSup (fun _ ↦ (‖(c : ℂ) * w‖₊ : ℝ≥0∞)) hmem
        _ ≤ ⨆ k ∈ (c : ℂ) • spectrum ℂ Xℂ, (‖k‖₊ : ℝ≥0∞) :=
            le_iSup (fun k ↦ ⨆ (_ : k ∈ (c : ℂ) • spectrum ℂ Xℂ), (‖k‖₊ : ℝ≥0∞)) ((c : ℂ) * w)
  rw [hmap_smul, hsr_smul]
  have hpos_val : 0 ≤ h ^ α * lam := mul_nonneg (Real.rpow_nonneg hh.le α) hlam.le
  have hnorm_c : (‖(c : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (h ^ α * lam) := by
    rw [Complex.nnNorm_real, show c = -(h ^ α * lam) from rfl, nnNorm_neg,
      Real.nnNorm_of_nonneg hpos_val, ENNReal.ofReal_eq_coe_nnreal hpos_val]
  have hX_eq : spectralRadius ℂ Xℂ = ENNReal.ofReal (spectralRadius ℂ Xℂ).toReal :=
    (ENNReal.ofReal_toReal htop.ne).symm
  conv_lhs => rw [hnorm_c, hX_eq, ← ENNReal.ofReal_mul hpos_val]
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  exact linearTest_spectralRadius_lt_one_iff hα hlam hh hspec_pos

end LinearStepsizeBarrier

section NonVacuitySanityCheck

/-- Concrete 2-stage fractional benchmark: instantiating `tendsto_fhbvmFixedPointIter` on
`k = 2, s = 2, α = 1/2, m = 2` with the linear contracting vector field `f(y) = (1/4) • y` and
`L = 1/4` at sufficiently small positive step size `h > 0` yields a genuine `∃!` fixed point and
globally convergent iterates. -/
theorem exists_nonvacuous_fhbvmFixedPointIter_two_two_half :
    ∃ h : ℝ, 0 < h ∧
      let α : ℝ := 1 / 2
      let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (1 / 4 : ℝ) • y
      let φ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) := 0
      ∃! γ_star : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)),
        IsFHBVMFourierSolution α 2 2 2 f φ h γ_star ∧
        ∀ γ₀, Tendsto (fhbvmFixedPointIter α 2 2 2 f φ h γ₀) atTop (𝓝 γ_star) := by
  let α : ℝ := 1 / 2; let L : ℝ := 1 / 4
  let C : ℝ := L * ‖(Matrix.toEuclideanLin
    ((fhbvmBasisMatrix α 2 2).transpose * fhbvmOmegaMatrix α 2)).toContinuousLinearMap‖ *
    ‖(Matrix.toEuclideanLin (fhbvmIntegralMatrix α 2 2)).toContinuousLinearMap‖
  let h : ℝ := (2 * (C + 1))⁻¹ ^ 2
  have hC0 : 0 ≤ C := by positivity
  have hh : 0 < h := by positivity
  have hbound : h ^ α * C < 1 := by
    have h2 : (0 : ℝ) < 2 * (C + 1) := by linarith
    have hh_rpow : h ^ α = (2 * (C + 1))⁻¹ := by
      dsimp only [h, α]
      rw [← Real.rpow_natCast ((2 * (C + 1))⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr h2.le)]; norm_num
    rw [hh_rpow]; calc (2 * (C + 1))⁻¹ * C = C / (2 * (C + 1)) := by rw [inv_mul_eq_div]
      _ < 1 := by rw [div_lt_one h2]; linarith
  refine ⟨h, hh, ?_⟩
  have hf : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖(1 / 4 : ℝ) • u - (1 / 4 : ℝ) • v‖ ≤ L * ‖u - v‖ :=
    fun u v ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  exact tendsto_fhbvmFixedPointIter (α := α) (L := L) (h := h) (k := 2) (s := 2) (m := 2)
    (by norm_num : 0 < α) hh hf 0 (by simpa [C, mul_assoc] using hbound)

end NonVacuitySanityCheck

end FixedPointConvergence

end Papers.arxiv_2403_04916
