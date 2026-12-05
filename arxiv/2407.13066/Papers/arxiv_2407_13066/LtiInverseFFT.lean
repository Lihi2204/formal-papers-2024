module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeram Venkat, Milinda Fernando, Stefan
   Henneking, Omar Ghattas, "Fast and Scalable FFT-Based GPU-Accelerated Algorithms for
   Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by
   Autonomous Dynamical Systems", arXiv:2407.13066, https://arxiv.org/abs/2407.13066, DOI:
   https://doi.org/10.1137/24m1683172. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13066.BlockToeplitzFFT
public import Papers.arxiv_2407_13066.DiscreteLTI
public import Papers.arxiv_2407_13066.ProcessorGridFFT
public import Papers.arxiv_2407_13066.RegularizedInverseProblem

import Mathlib.Algebra.Order.Star.Real

/-!
# End-to-End LTI Block-Toeplitz FFT Hessian Bridge (`arXiv:2407.13066`)

Connects the discrete LTI parameter-to-observable maps (`Papers.arxiv_2407_13066.DiscreteLTI`),
the block lower-triangular Toeplitz FFT forward/adjoint algorithms
(`Papers.arxiv_2407_13066.BlockToeplitzFFT`), the distributed 2D processor-grid FFT reductions
(`Papers.arxiv_2407_13066.ProcessorGridFFT`), and the Tikhonov-regularized Gauss-Newton
Hessian and effective-rank theory (`Papers.arxiv_2407_13066.RegularizedInverseProblem`) for
Sreeram Venkat, Milinda Fernando, Stefan Henneking, and Omar Ghattas, *Fast And Scalable FFT-Based
GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices With Application to Linear
Inverse Problems Governed by Autonomous Dynamical Systems* (`arXiv:2407.13066`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_13066`:
- **LTI to `Matrix.blockLowerToeplitz` identification**:
  `ltiP2O_eq_blockLowerToeplitz`, `ltiFeedthroughP2O_eq_blockLowerToeplitz`,
  `sotiKernelBlock_ltiKernel_eq_prodSwap`.
- **FFT forward, adjoint, trajectory, and distributed matvecs for LTI systems**:
  `p2oFFTForwardVec_ltiP2O_eq_mulVec`, `p2oFFTAdjointVec_ltiP2O_eq_conjTranspose_mulVec`,
  `ofReal_ltiP2O_mulVec_eq_p2oFFTForwardVec`, `ofReal_transpose_ltiP2O_mulVec_eq_p2oFFTAdjointVec`,
  `ofReal_ltiFeedthroughP2O_mulVec_eq_p2oFFTForwardVec`,
  `ofReal_controlTrajectory_zero_eq_p2oFFTForwardVec`, `procLocalData_ltiP2O_fft_forward`,
  `procLocalParam_ltiP2O_fft_adjoint`.
- **FFT-accelerated LTI regularized Hessian, normal equations, and effective rank**:
  `ofReal_regHessian_ltiP2O_mulVec`, `ofReal_regNormalRHS_ltiP2O`,
  `regMinimizer_ltiP2O_iff_fft_normalEq`, `rank_precondMisfitHessian_ltiP2O_le`,
  and `ltiInverseFFT_fin2_witness`.

## Source correspondence

- `background.tex`: Sections 2.1–2.3.
- `methods.tex`: Sections 3.1–3.5.

## Formalization Notes

See `README.md#formalization-notes` for verified errata in `eq:FFTMatrixVectorProduct`,
`eq:AdjointFFTMatvec`, and `tab:ComputationalCost`.
-/

@[expose] public section

namespace Papers.arxiv_2407_13066

open Matrix PaperLib.Matrix

/-! ### 1. LTI Parameter-to-Observable Operator as `Matrix.blockLowerToeplitz` -/

section LTIToeplitzBridge

variable {R ι μ δ : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- `ltiP2O N_t A B C` coincides definitionally with `Matrix.blockLowerToeplitz` applied to
the finite impulse-response kernel `fun k : Fin N_t ↦ ltiKernel A B C k.1`. -/
theorem ltiP2O_eq_blockLowerToeplitz (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) :
    ltiP2O N_t A B C = blockLowerToeplitz (fun k : Fin N_t ↦ ltiKernel A B C k.1) := rfl

/-- Direct-feedthrough `ltiFeedthroughP2O N_t A B C D` coincides definitionally with
`Matrix.blockLowerToeplitz` with lag-`0` block `D` and causal lag-`k` (`1 ≤ k`) block
`ltiKernel A B C (k - 1)`. -/
theorem ltiFeedthroughP2O_eq_blockLowerToeplitz (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (D : Matrix δ μ R) :
    ltiFeedthroughP2O N_t A B C D =
      blockLowerToeplitz
        (fun k : Fin (N_t + 1) ↦ if k.1 = 0 then D else ltiKernel A B C (k.1 - 1)) := rfl

/-- Each spatial `(a, b)` block of `prodSwap (ltiP2O N_t A B C)` equals
`sotiKernelBlock (fun k : Fin N_t ↦ ltiKernel A B C k.1) a b`. -/
theorem sotiKernelBlock_ltiKernel_eq_prodSwap (N_t : ℕ) (A : Matrix ι ι R) (B : Matrix δ ι R)
    (C : Matrix ι μ R) (a : δ) (b : μ) :
    sotiKernelBlock (fun k : Fin N_t ↦ ltiKernel A B C k.1) a b =
      Matrix.of fun i j : Fin N_t ↦ prodSwap (ltiP2O N_t A B C) (a, i) (b, j) := by
  rw [ltiP2O_eq_blockLowerToeplitz, prodSwap_blockLowerToeplitz_block]

end LTIToeplitzBridge

/-! ### 2. FFT Forward, Adjoint, Trajectory, and Distributed LTI Matvecs -/

section LTIFFTAction

/-- Complex LTI forward FFT-accelerated block-Toeplitz matvec agreement. -/
theorem p2oFFTForwardVec_ltiP2O_eq_mulVec {ι δ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ]
    (N_t : ℕ) (A : Matrix ι ι ℂ) (B : Matrix δ ι ℂ) (C : Matrix ι μ ℂ) (m : Fin N_t × μ → ℂ) :
    p2oFFTForwardVec N_t (p2oBlockSpectrum (fun k : Fin N_t ↦ ltiKernel A B C k.1)) m =
      ltiP2O N_t A B C *ᵥ m := by
  rw [ltiP2O_eq_blockLowerToeplitz, p2oFFTForwardVec_eq_mulVec]

/-- Complex LTI adjoint FFT-accelerated block-Toeplitz matvec agreement reusing the forward
spectral kernel blocks. -/
theorem p2oFFTAdjointVec_ltiP2O_eq_conjTranspose_mulVec {ι δ μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype δ] (N_t : ℕ) (A : Matrix ι ι ℂ) (B : Matrix δ ι ℂ)
    (C : Matrix ι μ ℂ) (d : Fin N_t × δ → ℂ) :
    p2oFFTAdjointVec N_t (p2oBlockSpectrum (fun k : Fin N_t ↦ ltiKernel A B C k.1)) d =
      (ltiP2O N_t A B C)ᴴ *ᵥ d := by
  rw [ltiP2O_eq_blockLowerToeplitz, p2oFFTAdjointVec_eq_conjTranspose_mulVec]

/-- Real LTI forward FFT matvec agreement over `ℂ`. -/
theorem ofReal_ltiP2O_mulVec_eq_p2oFFTForwardVec {ι δ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype μ] (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ) (C : Matrix ι μ ℝ)
    (m : Fin N_t × μ → ℝ) :
    (fun p ↦ ((ltiP2O N_t A B C *ᵥ m) p : ℂ)) =
      p2oFFTForwardVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
        (fun q ↦ (m q : ℂ)) := by
  rw [ltiP2O_eq_blockLowerToeplitz]
  exact ofReal_blockLowerToeplitz_mulVec_eq_p2oFFTForwardVec
    (fun k : Fin N_t ↦ ltiKernel A B C k.1) m

/-- Real LTI transpose/adjoint FFT matvec agreement over `ℂ`. -/
theorem ofReal_transpose_ltiP2O_mulVec_eq_p2oFFTAdjointVec {ι δ μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype δ] (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ)
    (C : Matrix ι μ ℝ) (d : Fin N_t × δ → ℝ) :
    (fun q ↦ (((ltiP2O N_t A B C)ᵀ *ᵥ d) q : ℂ)) =
      p2oFFTAdjointVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
        (fun p ↦ (d p : ℂ)) := by
  rw [ltiP2O_eq_blockLowerToeplitz]
  exact ofReal_transpose_blockLowerToeplitz_mulVec_eq_p2oFFTAdjointVec
    (fun k : Fin N_t ↦ ltiKernel A B C k.1) d

/-- Direct-feedthrough real LTI forward FFT matvec agreement over `ℂ` on `N_t + 1` steps. -/
theorem ofReal_ltiFeedthroughP2O_mulVec_eq_p2oFFTForwardVec {ι δ μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype μ] (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ)
    (C : Matrix ι μ ℝ) (D : Matrix δ μ ℝ) (m : Fin (N_t + 1) × μ → ℝ) :
    (fun p ↦ ((ltiFeedthroughP2O N_t A B C D *ᵥ m) p : ℂ)) =
      p2oFFTForwardVec (N_t + 1)
        (p2oBlockSpectrumReal
          (fun k : Fin (N_t + 1) ↦ if k.1 = 0 then D else ltiKernel A B C (k.1 - 1)))
        (fun q ↦ (m q : ℂ)) := by
  rw [ltiFeedthroughP2O_eq_blockLowerToeplitz]
  exact ofReal_blockLowerToeplitz_mulVec_eq_p2oFFTForwardVec _ m

/-- Direct agreement between homogeneous discrete-time LTI observations via
`Matrix.controlTrajectory` and the FFT-based block-Toeplitz forward matvec. -/
theorem ofReal_controlTrajectory_zero_eq_p2oFFTForwardVec {ι δ μ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype μ] (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ)
    (C : Matrix ι μ ℝ) (m : Fin N_t × μ → ℝ) (k : Fin N_t) :
    (fun a ↦ ((B *ᵥ Matrix.controlTrajectory A C 0
        (fun j b ↦ if hj : j < N_t then m (⟨j, hj⟩, b) else 0) (k.1 + 1)) a : ℂ)) =
      fun a ↦ p2oFFTForwardVec N_t
        (p2oBlockSpectrumReal (fun t : Fin N_t ↦ ltiKernel A B C t.1))
        (fun q ↦ (m q : ℂ)) (k, a) := by
  ext a
  have htraj := congrFun (mulVec_ltiP2O_eq_controlTrajectory_zero N_t A B C m k) a
  have hfft := congrFun (ofReal_ltiP2O_mulVec_eq_p2oFFTForwardVec N_t A B C m) (k, a)
  exact congrArg Complex.ofReal htraj.symm |>.trans hfft

/-- Distributed 2D processor-grid forward FFT matvec for `ltiP2O N_t A B C` over `ℂ`. -/
theorem procLocalData_ltiP2O_fft_forward {N_d N_m N_t r c : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hc : 0 < c) (A : Matrix ι ι ℂ) (B : Matrix (Fin N_d) ι ℂ)
    (C : Matrix ι (Fin N_m) ℂ) (m : Fin N_t × Fin N_m → ℂ) (i : Fin r) :
    ∑ j : Fin c,
        (p2oFFTForwardVec N_t
          (p2oBlockSpectrum (procLocalKernel N_d N_m r c
            (fun k : Fin N_t ↦ ltiKernel A B C k.1) i j))
          (procLocalParam c (m ∘ Prod.swap) j ∘ Prod.swap)) ∘ Prod.swap =
      procLocalData r ((ltiP2O N_t A B C *ᵥ m) ∘ Prod.swap) i := by
  rw [ltiP2O_eq_blockLowerToeplitz]
  exact procLocalData_blockLowerToeplitz_fft_forward hc
    (fun k : Fin N_t ↦ ltiKernel A B C k.1) m i

/-- Distributed 2D processor-grid adjoint FFT matvec for `ltiP2O N_t A B C` over `ℂ`. -/
theorem procLocalParam_ltiP2O_fft_adjoint {N_d N_m N_t r c : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hr : 0 < r) (A : Matrix ι ι ℂ) (B : Matrix (Fin N_d) ι ℂ)
    (C : Matrix ι (Fin N_m) ℂ) (d : Fin N_t × Fin N_d → ℂ) (j : Fin c) :
    ∑ i : Fin r,
        (p2oFFTAdjointVec N_t
          (p2oBlockSpectrum (procLocalKernel N_d N_m r c
            (fun k : Fin N_t ↦ ltiKernel A B C k.1) i j))
          (procLocalData r (d ∘ Prod.swap) i ∘ Prod.swap)) ∘ Prod.swap =
      procLocalParam c (((ltiP2O N_t A B C)ᴴ *ᵥ d) ∘ Prod.swap) j := by
  rw [ltiP2O_eq_blockLowerToeplitz]
  exact procLocalParam_blockLowerToeplitz_fft_adjoint hr
    (fun k : Fin N_t ↦ ltiKernel A B C k.1) d j

end LTIFFTAction

/-! ### 3. Matrix-Free FFT Regularized LTI Hessian and Effective Rank -/

section LTIInverseHessian

/-- Matrix-free FFT representation of the regularized LTI Gauss-Newton Hessian action:
`regHessian (ltiP2O N_t A B C) R α *ᵥ m` embeds into `ℂ` as an FFT forward evaluation followed
by an FFT adjoint evaluation reusing
`p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1)`, plus `α • (R *ᵥ m)`. -/
theorem ofReal_regHessian_ltiP2O_mulVec {ι δ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ]
    [Fintype μ] (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ) (C : Matrix ι μ ℝ)
    (R : Matrix (Fin N_t × μ) (Fin N_t × μ) ℝ) (α : ℝ) (m : Fin N_t × μ → ℝ) :
    (fun q ↦ ((regHessian (ltiP2O N_t A B C) R α *ᵥ m) q : ℂ)) =
      p2oFFTAdjointVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
        (p2oFFTForwardVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
          (fun p ↦ (m p : ℂ))) +
        fun q ↦ ((α • (R *ᵥ m)) q : ℂ) := by
  ext q
  rw [regHessian_mulVec, Pi.add_apply, Complex.ofReal_add, Pi.add_apply]
  congr 1
  have hf := ofReal_ltiP2O_mulVec_eq_p2oFFTForwardVec N_t A B C m
  have ha := congrFun
    (ofReal_transpose_ltiP2O_mulVec_eq_p2oFFTAdjointVec N_t A B C (ltiP2O N_t A B C *ᵥ m)) q
  rw [← hf]
  exact ha

/-- Complex embedding of the LTI inverse-problem normal-equation right-hand side
`regNormalRHS (ltiP2O N_t A B C) dObs` via `p2oFFTAdjointVec`. -/
theorem ofReal_regNormalRHS_ltiP2O {ι δ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype δ]
    (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ) (C : Matrix ι μ ℝ)
    (dObs : EuclideanSpace ℝ (Fin N_t × δ)) :
    (fun q ↦ (regNormalRHS (ltiP2O N_t A B C) dObs q : ℂ)) =
      p2oFFTAdjointVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
        (fun p ↦ (dObs p : ℂ)) := by
  rw [regNormalRHS_def]
  exact ofReal_transpose_ltiP2O_mulVec_eq_p2oFFTAdjointVec N_t A B C dObs.ofLp

/-- Variational equivalence for LTI inverse problems in FFT form: for `R.PosDef` and `0 ≤ α`,
`u` minimizes `regMisfitFunctional (ltiP2O N_t A B C) dObs R α` globally if and only if it
solves the matrix-free FFT forward-adjoint normal equation. -/
theorem regMinimizer_ltiP2O_iff_fft_normalEq {ι δ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype δ] [Fintype μ] [DecidableEq μ] (N_t : ℕ) (A : Matrix ι ι ℝ) (B : Matrix δ ι ℝ)
    (C : Matrix ι μ ℝ) (dObs : EuclideanSpace ℝ (Fin N_t × δ))
    {R : Matrix (Fin N_t × μ) (Fin N_t × μ) ℝ} (hR : R.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (u : EuclideanSpace ℝ (Fin N_t × μ)) :
    (∀ m, regMisfitFunctional (ltiP2O N_t A B C) dObs R α u ≤
        regMisfitFunctional (ltiP2O N_t A B C) dObs R α m) ↔
      p2oFFTAdjointVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
          (p2oFFTForwardVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
            (fun q ↦ (u q : ℂ))) +
          (fun q ↦ ((α • (R *ᵥ u.ofLp)) q : ℂ)) =
        p2oFFTAdjointVec N_t (p2oBlockSpectrumReal (fun k : Fin N_t ↦ ltiKernel A B C k.1))
          (fun p ↦ (dObs p : ℂ)) := by
  rw [regMisfitFunctional_le_iff_normalEq _ dObs hR hα u]
  have hEq :
      (regHessian (ltiP2O N_t A B C) R α *ᵥ u.ofLp = (ltiP2O N_t A B C)ᵀ *ᵥ dObs.ofLp) ↔
        ((fun q ↦ ((regHessian (ltiP2O N_t A B C) R α *ᵥ u.ofLp) q : ℂ)) =
          fun q ↦ (((ltiP2O N_t A B C)ᵀ *ᵥ dObs.ofLp) q : ℂ)) := by
    constructor
    · intro h
      rw [h]
    · intro h
      ext q
      exact Complex.ofReal_injective (congrFun h q)
  rw [hEq, ofReal_regHessian_ltiP2O_mulVec,
    ofReal_transpose_ltiP2O_mulVec_eq_p2oFFTAdjointVec]

/-- Effective-rank bound for the preconditioned data-misfit Hessian of an LTI parameter-to-
observable map over `N_t` steps and `Fintype.card δ` spatial sensors: rank is at most
`Fintype.card δ * N_t`. -/
theorem rank_precondMisfitHessian_ltiP2O_le {ι δ μ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype δ] [Fintype μ] [DecidableEq μ] (N_t : ℕ) (A : Matrix ι ι ℝ)
    (B : Matrix δ ι ℝ) (C : Matrix ι μ ℝ) (R : Matrix (Fin N_t × μ) (Fin N_t × μ) ℝ) (α : ℝ) :
    (precondMisfitHessian (ltiP2O N_t A B C) R α).rank ≤ Fintype.card δ * N_t :=
  (rank_precondMisfitHessian_le (ltiP2O N_t A B C) R α).trans_eq
    (by rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm])

/-- End-to-end active nontrivial `[Nontrivial]` LTI inverse-problem FFT witness (`N_t = 2`,
state `Fin 2`, spatial sensors `N_d = 1`, spatial parameters `N_m = 2`): exhibits a nonzero
`ltiP2O` whose `(0, 0)` SOTI time block is non-symmetric Toeplitz, non-identity `R.PosDef`,
data-sparse preconditioned Hessian rank `≤ 2 < 4`, exact control-trajectory vs FFT agreement,
and unique global minimizer solving the matrix-free FFT normal equations. -/
theorem ltiInverseFFT_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.diagonal fun p ↦ ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ)
    let dObs : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 fun p ↦ ((p.1.1 + 1 : ℕ) : ℝ)
    let mStar := regMinimizer (ltiP2O 2 A B C) dObs R 1
    R.PosDef ∧ R ≠ 1 ∧
      ltiP2O 2 A B C = blockLowerToeplitz (fun k : Fin 2 ↦ ltiKernel A B C k.1) ∧
      ltiP2O 2 A B C ≠ 0 ∧
      ¬ (Matrix.of fun i j : Fin 2 ↦ prodSwap (ltiP2O 2 A B C) (0, i) (0, j)).IsSymm ∧
      (precondMisfitHessian (ltiP2O 2 A B C) R 1).rank ≤ 1 * 2 ∧
      (precondMisfitHessian (ltiP2O 2 A B C) R 1).rank < Fintype.card (Fin 2 × Fin 2) ∧
      (∀ m, regMisfitFunctional (ltiP2O 2 A B C) dObs R 1 mStar ≤
        regMisfitFunctional (ltiP2O 2 A B C) dObs R 1 m) ∧
      (p2oFFTAdjointVec 2 (p2oBlockSpectrumReal (fun k : Fin 2 ↦ ltiKernel A B C k.1))
          (p2oFFTForwardVec 2 (p2oBlockSpectrumReal (fun k : Fin 2 ↦ ltiKernel A B C k.1))
            (fun q ↦ (mStar q : ℂ))) +
          (fun q ↦ (((1 : ℝ) • (R *ᵥ mStar.ofLp)) q : ℂ)) =
        p2oFFTAdjointVec 2 (p2oBlockSpectrumReal (fun k : Fin 2 ↦ ltiKernel A B C k.1))
          (fun p ↦ (dObs p : ℂ))) ∧
      (∀ k : Fin 2,
        (fun a ↦ ((B *ᵥ Matrix.controlTrajectory A C 0
            (fun j b ↦ if hj : j < 2 then mStar (⟨j, hj⟩, b) else 0) (k.1 + 1)) a : ℂ)) =
          fun a ↦ p2oFFTForwardVec 2
            (p2oBlockSpectrumReal (fun t : Fin 2 ↦ ltiKernel A B C t.1))
            (fun q ↦ (mStar q : ℂ)) (k, a)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 ≤ j.1 then 1 else 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.diagonal fun p ↦ ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ)
  let dObs : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun p ↦ ((p.1.1 + 1 : ℕ) : ℝ)
  let mStar := regMinimizer (ltiP2O 2 A B C) dObs R 1
  have hR_pos : R.PosDef := PosDef.diagonal fun p ↦ by positivity
  have hR_ne : R ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h (0, 0)) (0, 0)
    simp [R] at h00
  have hF_ne : ltiP2O 2 A B C ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [A, B, C] at h
  have hNotSymm :
      ¬ (Matrix.of fun i j : Fin 2 ↦ prodSwap (ltiP2O 2 A B C) (0, i) (0, j)).IsSymm := by
    intro hsym
    have h := congrFun (congrFun hsym 0) 1
    have h01 : ltiP2O 2 A B C (0, 0) (1, 0) = 0 := ltiP2O_eq_zero_of_lt (by decide)
    have h10 : ltiP2O 2 A B C (1, 0) (0, 0) = 1 := by
      rw [ltiP2O_apply_of_le (by decide)]
      simp [ltiKernel_def, A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, Matrix.of_apply, prodSwap_apply, h01, h10] at h
    norm_num at h
  have hrank : (precondMisfitHessian (ltiP2O 2 A B C) R 1).rank ≤ 1 * 2 := by
    simpa only [Fintype.card_fin] using rank_precondMisfitHessian_ltiP2O_le 2 A B C R 1
  have hrank_lt :
      (precondMisfitHessian (ltiP2O 2 A B C) R 1).rank < Fintype.card (Fin 2 × Fin 2) :=
    lt_of_le_of_lt hrank (by simp [Fintype.card_prod])
  have hmin : ∀ m, regMisfitFunctional (ltiP2O 2 A B C) dObs R 1 mStar ≤
      regMisfitFunctional (ltiP2O 2 A B C) dObs R 1 m :=
    (regMisfitFunctional_le_iff_eq_regMinimizer _ dObs hR_pos zero_lt_one mStar).mpr rfl
  have hfft :
      p2oFFTAdjointVec 2 (p2oBlockSpectrumReal (fun k : Fin 2 ↦ ltiKernel A B C k.1))
          (p2oFFTForwardVec 2 (p2oBlockSpectrumReal (fun k : Fin 2 ↦ ltiKernel A B C k.1))
            (fun q ↦ (mStar q : ℂ))) +
          (fun q ↦ (((1 : ℝ) • (R *ᵥ mStar.ofLp)) q : ℂ)) =
        p2oFFTAdjointVec 2 (p2oBlockSpectrumReal (fun k : Fin 2 ↦ ltiKernel A B C k.1))
          (fun p ↦ (dObs p : ℂ)) :=
    (regMinimizer_ltiP2O_iff_fft_normalEq 2 A B C dObs hR_pos zero_le_one mStar).mp hmin
  refine ⟨hR_pos, hR_ne, ltiP2O_eq_blockLowerToeplitz 2 A B C, hF_ne, hNotSymm, hrank, hrank_lt,
    hmin, hfft, fun k ↦ ?_⟩
  exact ofReal_controlTrajectory_zero_eq_p2oFFTForwardVec 2 A B C mStar.ofLp k

end LTIInverseHessian

end Papers.arxiv_2407_13066
