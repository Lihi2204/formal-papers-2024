module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin,
   Chen Jiang, Dongyeop Kang, "BBScoreV2: Learning Time-Evolution and Latent Alignment from
   Stochastic Representation", arXiv:2405.17764 (v4), https://arxiv.org/abs/2405.17764. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Papers.arxiv_2405_17764.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Brownian-Bridge / SP Sequence Encoder (`arXiv:2405.17764v4`, Section 5.4 and Appendix A)

This module formalizes the multi-domain Brownian-Bridge / SP sequence encoder objective, triplet
sub-matrix sampling loss, shrinkage covariance regularization, and multi-domain global MLE
optimality from Zhang, Sheng, Lin, Jiang, and Kang (`arXiv:2405.17764v4`, Section 5.4 and
Appendix A `SP Encoder`), proved under standard Lean axioms:

1. **Raw-to-latent trajectory map and domain objectives (`encodeSeq`, `bbDomainScatter`,
   `bbDomainNLL`, `bbBatchLoss`)**: raw-to-latent trajectory mapping `encodeSeq f x = fun t ↦
   f (x t)`, single-domain negative log-likelihood `bbDomainNLL` (equivalent to
   `ProbabilityTheory.matrixNormalNegLogObj`), and nonnegative within-batch loss `bbBatchLoss`.
2. **Triplet sub-matrix loss (`bbTripletSubMatrix`, `bbTripletMeanSubMatrix`, `bbTripletSubCov`,
   `bbTripletLoss`, `bbBatchTripletLoss`)**: extraction on strictly increasing interior grids
   `idx : Fin 3 → Fin (T - 1)`, proving positive definiteness of `bbTripletSubCov`, nonnegativity
   of `bbTripletLoss` and `bbBatchTripletLoss`, and the `d × 3` matrix-normal law under
   `bridgeSeqProcess`.
3. **Shrinkage covariance update and multi-domain NLL optimality (`bbDomainCovMLE`,
   `bbShrinkageVar`, `bbShrinkageCov`, `bbTotalNLL`, `bbEncodedTotalNLL`)**: closed-form domain
   MLE `bbDomainCovMLE`, pooled isotropic variance `bbShrinkageVar`, strict positive definiteness
   of `bbShrinkageCov` for `0 < ε ≤ 1` whenever at least one centered sequence residual is
   nonzero, and global minimization of `bbTotalNLL` and `bbEncodedTotalNLL` at the domain MLEs.
4. **Concrete two-dimensional witnesses**: rank-1 singular MLE `!![2, 0; 0, 0]` regularized into
   strict positive definiteness by `bbShrinkageCov`, and a `Fin 2` triplet witness on `T = 5`.

## Main declarations

* `Papers.«arxiv-2405.17764».encodeSeq`, `Papers.«arxiv-2405.17764».bbDomainScatter`,
  `Papers.«arxiv-2405.17764».bbDomainNLL`, `Papers.«arxiv-2405.17764».bbBatchLoss`
* `Papers.«arxiv-2405.17764».bbTripletSubMatrix`, `Papers.«arxiv-2405.17764».bbTripletSubCov`,
  `Papers.«arxiv-2405.17764».posDef_bbTripletSubCov`, `Papers.«arxiv-2405.17764».bbTripletLoss`,
  `Papers.«arxiv-2405.17764».bbBatchTripletLoss`,
  `Papers.«arxiv-2405.17764».hasLaw_bbTripletSubMatrix`
* `Papers.«arxiv-2405.17764».bbDomainCovMLE`, `Papers.«arxiv-2405.17764».bbShrinkageVar`,
  `Papers.«arxiv-2405.17764».bbShrinkageCov`, `Papers.«arxiv-2405.17764».posDef_bbShrinkageCov`
* `Papers.«arxiv-2405.17764».bbTotalNLL`, `Papers.«arxiv-2405.17764».isGlobalMinOn_bbTotalNLL`,
  `Papers.«arxiv-2405.17764».bbEncodedTotalNLL`,
  `Papers.«arxiv-2405.17764».isGlobalMinOn_bbEncodedTotalNLL`,
  `Papers.«arxiv-2405.17764».exists_fin2_bbShrinkageCov_posDef_of_singular_mle`,
  `Papers.«arxiv-2405.17764».exists_fin2_bbTripletSubCov_witness`

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 5.4 and Appendix A `SP Encoder`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_17764

/-! ### Raw-to-Latent Trajectory Encoding and Domain Objectives -/

section BBEncoder

/-- Raw-to-latent sequence encoder mapping a discrete raw input trajectory `x : Fin (T + 1) → X`
to the latent sequence `t ↦ f (x t)` in `ℝ^d`. -/
def encodeSeq {X : Type*} {T d : ℕ} (f : X → Fin d → ℝ) (x : Fin (T + 1) → X) :
    Fin (T + 1) → Fin d → ℝ := fun t ↦ f (x t)

/-- Unfolding lemma for `encodeSeq`. -/
theorem encodeSeq_def {X : Type*} {T d : ℕ} (f : X → Fin d → ℝ) (x : Fin (T + 1) → X) :
    encodeSeq f x = fun t ↦ f (x t) := by rfl

/-- Time-slice evaluation of `encodeSeq`. -/
@[simp, grind =]
theorem encodeSeq_apply {X : Type*} {T d : ℕ} (f : X → Fin d → ℝ) (x : Fin (T + 1) → X)
    (t : Fin (T + 1)) : encodeSeq f x t = f (x t) := by rfl

private lemma trace_mul_mul_transpose_posSemidef {p q : ℕ} {V : Matrix (Fin q) (Fin q) ℝ}
    (hV : V.PosSemidef) (Y : Matrix (Fin p) (Fin q) ℝ) : (Y * V⁻¹ * Yᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hV.inv.mul_mul_conjTranspose_same Y

private lemma trace_posSemidef_nonneg {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  simpa [Matrix.diag_apply, dotProduct, Matrix.mulVec, Pi.single_apply] using
    hM.dotProduct_mulVec_nonneg (Pi.single r (1 : ℝ))

private lemma trace_inv_mul_posSemidef_nonneg {p : ℕ} {A M : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (A⁻¹ * M).trace := by
  let R : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt A⁻¹
  have hR_sq : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.nonneg
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have htr : (A⁻¹ * M).trace = (Rᴴ * M * R).trace := by
    calc
      (A⁻¹ * M).trace = (R * R * M).trace := by rw [hR_sq]
      _ = (R * M * R).trace := (Matrix.trace_mul_cycle R M R).symm
      _ = (Rᴴ * M * R).trace := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR_psd.isHermitian.isSymm.eq]
  rw [htr]
  exact trace_posSemidef_nonneg (hM.conjTranspose_mul_mul_same R)

private lemma trace_mul_inv_mul_transpose_pos_of_ne {p q : ℕ} {V : Matrix (Fin q) (Fin q) ℝ}
    (hV : V.PosDef) {Y : Matrix (Fin p) (Fin q) ℝ} (hY : Y ≠ 0) :
    0 < (Y * V⁻¹ * Yᵀ).trace := by
  have hex : ∃ r₀ : Fin p, Y r₀ ≠ 0 := by
    by_contra! hall
    exact hY (Matrix.ext fun r c ↦ congrFun (hall r) c)
  obtain ⟨r₀, hr₀⟩ := hex
  have hdiag (r : Fin p) : (Y * V⁻¹ * Yᵀ) r r = Y r ⬝ᵥ (V⁻¹ *ᵥ Y r) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [Matrix.trace]
  refine Finset.sum_pos' (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
  · rw [Matrix.diag_apply, hdiag r]
    simpa only [star_trivial] using hV.inv.posSemidef.dotProduct_mulVec_nonneg (Y r)
  · rw [Matrix.diag_apply, hdiag r₀]
    simpa only [star_trivial] using hV.inv.dotProduct_mulVec_pos hr₀

/-- Pooled domain spatial scatter matrix
`∑ i, (s_i - μ_i) * Σ_{T_i}⁻¹ * (s_i - μ_i)ᵀ` across a domain of `n` trajectories in `ℝ^d`. -/
def bbDomainScatter {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin n,
    seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ * (seqCenteredMatrix (barS i))ᵀ

/-- Unfolding lemma for `bbDomainScatter`. -/
theorem bbDomainScatter_def {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) :
    bbDomainScatter T barS = ∑ i : Fin n, seqCenteredMatrix (barS i) *
      (bridgeCovMatrix (T i))⁻¹ * (seqCenteredMatrix (barS i))ᵀ := by rfl

/-- Identification of `bbDomainScatter` with `ProbabilityTheory.matrixNormalScatter`. -/
theorem bbDomainScatter_eq_matrixNormalScatter {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) :
    bbDomainScatter T barS =
      matrixNormalScatter (fun i : Fin n ↦ seqInteriorMatrix (barS i))
        (fun i : Fin n ↦ seqMeanMatrix (barS i)) (fun i : Fin n ↦ bridgeCovMatrix (T i)) := by
  rfl

/-- `bbDomainScatter T barS` is positive semidefinite for all `T` and `barS`. -/
theorem posSemidef_bbDomainScatter {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) : (bbDomainScatter T barS).PosSemidef := by
  rw [bbDomainScatter_eq_matrixNormalScatter]
  exact posSemidef_matrixNormalScatter _ _ _ fun i ↦ posSemidef_bridgeCovMatrix (T i)

/-- Single-domain negative log-likelihood objective
`∑ i, (T_i - 1) * log |Σ| + ∑ i, tr(Σ⁻¹ (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ)`. -/
def bbDomainNLL {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ) * Real.log Sigma.det) +
    ∑ i : Fin n, (Sigma⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
      (seqCenteredMatrix (barS i))ᵀ).trace

/-- Unfolding lemma for `bbDomainNLL`. -/
theorem bbDomainNLL_def {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    bbDomainNLL T barS Sigma = (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ) * Real.log Sigma.det) +
      ∑ i : Fin n, (Sigma⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ).trace := by rfl

/-- Exact equivalence of `bbDomainNLL` with `ProbabilityTheory.matrixNormalNegLogObj`. -/
theorem bbDomainNLL_eq_matrixNormalNegLogObj {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    bbDomainNLL T barS Sigma =
      matrixNormalNegLogObj (matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) : ℝ)
        (matrixNormalScatter (fun i : Fin n ↦ seqInteriorMatrix (barS i))
          (fun i : Fin n ↦ seqMeanMatrix (barS i)) (fun i : Fin n ↦ bridgeCovMatrix (T i)))
        Sigma := by
  have hN : (matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) : ℝ) * Real.log Sigma.det =
      ∑ i : Fin n, ((T i - 1 : ℕ) : ℝ) * Real.log Sigma.det := by
    simp [matrixNormalSampleSize_def, Finset.sum_mul]
  have htr :
      (Sigma⁻¹ * matrixNormalScatter (fun i : Fin n ↦ seqInteriorMatrix (barS i))
        (fun i : Fin n ↦ seqMeanMatrix (barS i))
        (fun i : Fin n ↦ bridgeCovMatrix (T i))).trace =
      ∑ i : Fin n, (Sigma⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ).trace := by
    rw [matrixNormalScatter_def, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [seqCenteredMatrix_def, Matrix.mul_assoc]
  rw [bbDomainNLL_def, matrixNormalNegLogObj_def, hN, htr]

/-- Within-batch trace loss `∑_{i ∈ B} tr(SigmaHat⁻¹ (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ)`
over a finite batch `B : Finset (Fin n)`. -/
def bbBatchLoss {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ)
    (SigmaHat : Matrix (Fin d) (Fin d) ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ B, (SigmaHat⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
    (seqCenteredMatrix (barS i))ᵀ).trace

/-- Unfolding lemma for `bbBatchLoss`. -/
theorem bbBatchLoss_def {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ)
    (SigmaHat : Matrix (Fin d) (Fin d) ℝ) (B : Finset (Fin n)) :
    bbBatchLoss T barS SigmaHat B = ∑ i ∈ B, (SigmaHat⁻¹ * seqCenteredMatrix (barS i) *
      (bridgeCovMatrix (T i))⁻¹ * (seqCenteredMatrix (barS i))ᵀ).trace := by rfl

/-- Nonnegativity of `bbBatchLoss` when `SigmaHat.PosDef` and `∀ i ∈ B, 2 ≤ T i`. -/
theorem bbBatchLoss_nonneg {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) {SigmaHat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaHat.PosDef) {B : Finset (Fin n)} (hT : ∀ i ∈ B, 2 ≤ T i) :
    0 ≤ bbBatchLoss T barS SigmaHat B := by
  rw [bbBatchLoss_def]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hcov : (bridgeCovMatrix (T i)).PosSemidef := (bridgeCovMatrix_posDef (hT i hi)).posSemidef
  have hassoc :
      SigmaHat⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ =
      SigmaHat⁻¹ * (seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ) := by simp only [Matrix.mul_assoc]
  rw [hassoc]
  exact trace_inv_mul_posSemidef_nonneg hSigma.posSemidef
    (trace_mul_mul_transpose_posSemidef hcov (seqCenteredMatrix (barS i)))

/-! #### Triplet Sub-Matrix Loss for Long Sequences -/

/-- `d × 3` interior trajectory sub-matrix `[s]_t` extracted at `idx : Fin 3 → Fin (T - 1)`. -/
def bbTripletSubMatrix {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (idx : Fin 3 → Fin (T - 1)) : Matrix (Fin d) (Fin 3) ℝ :=
  (seqInteriorMatrix barS).submatrix id idx

/-- Unfolding lemma for `bbTripletSubMatrix`. -/
theorem bbTripletSubMatrix_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (idx : Fin 3 → Fin (T - 1)) :
    bbTripletSubMatrix barS idx = (seqInteriorMatrix barS).submatrix id idx := by rfl

/-- Entrywise evaluation of `bbTripletSubMatrix`. -/
@[simp, grind =]
theorem bbTripletSubMatrix_apply {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (idx : Fin 3 → Fin (T - 1)) (r : Fin d) (k : Fin 3) :
    bbTripletSubMatrix barS idx r k = barS ⟨(idx k).1 + 1, by omega⟩ r := by rfl

/-- `d × 3` interior mean sub-matrix `[μ]_t` extracted at `idx : Fin 3 → Fin (T - 1)`. -/
def bbTripletMeanSubMatrix {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (idx : Fin 3 → Fin (T - 1)) : Matrix (Fin d) (Fin 3) ℝ :=
  (seqMeanMatrix barS).submatrix id idx

/-- Unfolding lemma for `bbTripletMeanSubMatrix`. -/
theorem bbTripletMeanSubMatrix_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (idx : Fin 3 → Fin (T - 1)) :
    bbTripletMeanSubMatrix barS idx = (seqMeanMatrix barS).submatrix id idx := by rfl

/-- Entrywise evaluation of `bbTripletMeanSubMatrix`. -/
@[simp, grind =]
theorem bbTripletMeanSubMatrix_apply {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (idx : Fin 3 → Fin (T - 1)) (r : Fin d) (k : Fin 3) :
    bbTripletMeanSubMatrix barS idx r k =
      seqMeanAt (barS 0) (barS (Fin.last T)) T ((idx k).1 + 1 : ℕ) r := by rfl

/-- `3 × 3` principal sub-covariance matrix `[Σ_T]_t` extracted at `idx : Fin 3 → Fin (T - 1)`. -/
def bbTripletSubCov (T : ℕ) (idx : Fin 3 → Fin (T - 1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (bridgeCovMatrix T).submatrix idx idx

/-- Unfolding lemma for `bbTripletSubCov`. -/
theorem bbTripletSubCov_def (T : ℕ) (idx : Fin 3 → Fin (T - 1)) :
    bbTripletSubCov T idx = (bridgeCovMatrix T).submatrix idx idx := by rfl

/-- Entrywise evaluation of `bbTripletSubCov`. -/
@[simp, grind =]
theorem bbTripletSubCov_apply (T : ℕ) (idx : Fin 3 → Fin (T - 1)) (k l : Fin 3) :
    bbTripletSubCov T idx k l = bridgeCovMatrix T (idx k) (idx l) := by rfl

/-- `bbTripletSubCov T idx` is positive semidefinite for any `T` and `idx`. -/
theorem posSemidef_bbTripletSubCov (T : ℕ) (idx : Fin 3 → Fin (T - 1)) :
    (bbTripletSubCov T idx).PosSemidef := by
  rw [bbTripletSubCov_def]
  exact (posSemidef_bridgeCovMatrix T).submatrix idx

/-- For `2 ≤ T` and any strictly increasing triplet `idx : Fin 3 → Fin (T - 1)`
(corresponding to `1 ≤ t₁ < t₂ < t₃ ≤ T - 1`), `bbTripletSubCov T idx` is positive definite. -/
theorem posDef_bbTripletSubCov {T : ℕ} (hT : 2 ≤ T) {idx : Fin 3 → Fin (T - 1)}
    (hidx : StrictMono idx) : (bbTripletSubCov T idx).PosDef := by
  rw [bbTripletSubCov_def]
  exact posDef_bridgeCovMatrix_submatrix_of_strictMono hT hidx

/-- Triplet sub-matrix trace loss
`tr(SigmaHat⁻¹ ([s]_t - [μ]_t) [Σ_T]_t⁻¹ ([s]_t - [μ]_t)ᵀ)`. -/
def bbTripletLoss {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (SigmaHat : Matrix (Fin d) (Fin d) ℝ) (idx : Fin 3 → Fin (T - 1)) : ℝ :=
  (SigmaHat⁻¹ * (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx) *
    (bbTripletSubCov T idx)⁻¹ *
    (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx)ᵀ).trace

/-- Unfolding lemma for `bbTripletLoss`. -/
theorem bbTripletLoss_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (SigmaHat : Matrix (Fin d) (Fin d) ℝ) (idx : Fin 3 → Fin (T - 1)) :
    bbTripletLoss barS SigmaHat idx =
      (SigmaHat⁻¹ * (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx) *
        (bbTripletSubCov T idx)⁻¹ *
        (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx)ᵀ).trace := by rfl

/-- Nonnegativity of `bbTripletLoss` for `SigmaHat.PosDef`, `2 ≤ T`, and `StrictMono idx`. -/
theorem bbTripletLoss_nonneg {T d : ℕ} (hT : 2 ≤ T) (barS : Fin (T + 1) → Fin d → ℝ)
    {SigmaHat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaHat.PosDef)
    {idx : Fin 3 → Fin (T - 1)} (hidx : StrictMono idx) :
    0 ≤ bbTripletLoss barS SigmaHat idx := by
  have hcov : (bbTripletSubCov T idx).PosSemidef := (posDef_bbTripletSubCov hT hidx).posSemidef
  have hassoc :
      SigmaHat⁻¹ * (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx) *
        (bbTripletSubCov T idx)⁻¹ *
        (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx)ᵀ =
      SigmaHat⁻¹ * ((bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx) *
        (bbTripletSubCov T idx)⁻¹ *
        (bbTripletSubMatrix barS idx - bbTripletMeanSubMatrix barS idx)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [bbTripletLoss_def, hassoc]
  exact trace_inv_mul_posSemidef_nonneg hSigma.posSemidef
    (trace_mul_mul_transpose_posSemidef hcov _)

/-- Within-batch triplet sub-matrix loss `∑_{i ∈ B} bbTripletLoss (barS i) SigmaHat (idx i)`. -/
def bbBatchTripletLoss {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ)
    (SigmaHat : Matrix (Fin d) (Fin d) ℝ) (idx : ∀ i : Fin n, Fin 3 → Fin (T i - 1))
    (B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ B, bbTripletLoss (barS i) SigmaHat (idx i)

/-- Unfolding lemma for `bbBatchTripletLoss`. -/
theorem bbBatchTripletLoss_def {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (idx : ∀ i : Fin n, Fin 3 → Fin (T i - 1)) (B : Finset (Fin n)) :
    bbBatchTripletLoss T barS SigmaHat idx B =
      ∑ i ∈ B, bbTripletLoss (barS i) SigmaHat (idx i) := by rfl

/-- Nonnegativity of `bbBatchTripletLoss` when `SigmaHat.PosDef`, `∀ i ∈ B, 2 ≤ T i`, and
`∀ i ∈ B, StrictMono (idx i)`. -/
theorem bbBatchTripletLoss_nonneg {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) {SigmaHat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaHat.PosDef) (idx : ∀ i : Fin n, Fin 3 → Fin (T i - 1))
    {B : Finset (Fin n)} (hT : ∀ i ∈ B, 2 ≤ T i) (hidx : ∀ i ∈ B, StrictMono (idx i)) :
    0 ≤ bbBatchTripletLoss T barS SigmaHat idx B := by
  rw [bbBatchTripletLoss_def]
  exact Finset.sum_nonneg fun i hi ↦ bbTripletLoss_nonneg (hT i hi) (barS i) hSigma (hidx i hi)

private def tripletSelectMatrix {m : ℕ} (idx : Fin 3 → Fin m) : Matrix (Fin m) (Fin 3) ℝ :=
  fun j k ↦ if j = idx k then 1 else 0

private lemma submatrix_id_eq_mul_tripletSelect {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℝ)
    (idx : Fin 3 → Fin m) : M.submatrix id idx = M * tripletSelectMatrix idx := by
  ext r k
  rw [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Finset.sum_eq_single (idx k)]
  · simp [tripletSelectMatrix]
  · intro j _ hj; simp [tripletSelectMatrix, hj]
  · intro hmem; exact absurd (Finset.mem_univ (idx k)) hmem

private lemma tripletSelect_transpose_mul_mul {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (idx : Fin 3 → Fin m) :
    (tripletSelectMatrix idx)ᵀ * V * tripletSelectMatrix idx = V.submatrix idx idx := by
  ext k l
  rw [Matrix.mul_apply]
  have hinner (j₂ : Fin m) :
      ((tripletSelectMatrix idx)ᵀ * V) k j₂ * tripletSelectMatrix idx j₂ l =
        if j₂ = idx l then V (idx k) j₂ else 0 := by
    rw [Matrix.mul_apply]
    have hrow : (∑ j₁ : Fin m, (tripletSelectMatrix idx)ᵀ k j₁ * V j₁ j₂) = V (idx k) j₂ := by
      rw [Finset.sum_eq_single (idx k)]
      · simp [tripletSelectMatrix]
      · intro j₁ _ hj₁; simp [tripletSelectMatrix, hj₁]
      · intro hmem; exact absurd (Finset.mem_univ (idx k)) hmem
    rw [hrow]
    by_cases hjl : j₂ = idx l
    · subst hjl; simp [tripletSelectMatrix]
    · simp [tripletSelectMatrix, hjl]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (idx l)]
  simp

/-- **Matrix-normal law of the `d × 3` triplet sub-matrix**: under `IsIndepPreBrownian W P` and
`2 ≤ T`, `bbTripletSubMatrix (bridgeSeqProcess T d s₀ sT Wmat W) idx` has law
`matrixNormalMeasure ((seqMeanMatrixOf s₀ sT T).submatrix id idx) (Wmat * Wmatᵀ)
  (bbTripletSubCov T idx)`. -/
theorem hasLaw_bbTripletSubMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) (idx : Fin 3 → Fin (T - 1)) :
    HasLaw (fun ω ↦ bbTripletSubMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) idx)
      (matrixNormalMeasure ((seqMeanMatrixOf s₀ sT T).submatrix id idx)
        (Wmat * Wmatᵀ) (bbTripletSubCov T idx)) P := by
  have hmat := hasLaw_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat
  let B : Matrix (Fin (T - 1)) (Fin 3) ℝ := tripletSelectMatrix idx
  have hW_psd : (Wmat * Wmatᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same Wmat
  have hcov_psd : (bridgeCovMatrix T).PosSemidef := (bridgeCovMatrix_posDef hT).posSemidef
  have hmap_meas : Measurable (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
      (1 : Matrix (Fin d) (Fin d) ℝ) * X * B + 0) := by fun_prop
  have hmap_law : HasLaw (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
        (1 : Matrix (Fin d) (Fin d) ℝ) * X * B + 0)
      (matrixNormalMeasure ((seqMeanMatrixOf s₀ sT T).submatrix id idx)
        (Wmat * Wmatᵀ) (bbTripletSubCov T idx))
      (matrixNormalMeasure (seqMeanMatrixOf s₀ sT T) (Wmat * Wmatᵀ) (bridgeCovMatrix T)) := by
    refine ⟨hmap_meas.aemeasurable, ?_⟩
    rw [map_mul_mul_add_matrixNormalMeasure (seqMeanMatrixOf s₀ sT T) hW_psd hcov_psd 1 B 0]
    have hmean : (1 : Matrix (Fin d) (Fin d) ℝ) * seqMeanMatrixOf s₀ sT T * B + 0 =
        (seqMeanMatrixOf s₀ sT T).submatrix id idx := by
      rw [Matrix.one_mul, add_zero]
      exact (submatrix_id_eq_mul_tripletSelect (seqMeanMatrixOf s₀ sT T) idx).symm
    have hrow : (1 : Matrix (Fin d) (Fin d) ℝ) * (Wmat * Wmatᵀ) *
        (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = Wmat * Wmatᵀ := by simp
    rw [hmean, hrow, tripletSelect_transpose_mul_mul (bridgeCovMatrix T) idx, ← bbTripletSubCov_def]
  have hcomp := hmap_law.fun_comp hmat
  have heq : (fun ω ↦ (1 : Matrix (Fin d) (Fin d) ℝ) *
        seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) * B + 0) =
      fun ω ↦ bbTripletSubMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) idx := by
    ext ω r k
    rw [Matrix.one_mul, add_zero, ← submatrix_id_eq_mul_tripletSelect, ← bbTripletSubMatrix_def]
  rwa [heq] at hcomp

/-! #### Shrinkage Covariance Update -/

/-- Closed-form maximum likelihood estimator
`Σ̂_j^{MLE} = (∑ i, (T_i - 1))⁻¹ • (∑ i, (s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ)`. -/
def bbDomainCovMLE {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ))⁻¹ •
    ∑ i : Fin n,
      seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ * (seqCenteredMatrix (barS i))ᵀ

/-- Unfolding lemma for `bbDomainCovMLE`. -/
theorem bbDomainCovMLE_def {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) :
    bbDomainCovMLE T barS = (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ))⁻¹ • ∑ i : Fin n,
      seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ := by rfl

/-- Identification of `bbDomainCovMLE` with `ProbabilityTheory.matrixNormalCovMLE`. -/
theorem bbDomainCovMLE_eq_matrixNormalCovMLE {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) :
    bbDomainCovMLE T barS =
      matrixNormalCovMLE (fun i : Fin n ↦ seqInteriorMatrix (barS i))
        (fun i : Fin n ↦ seqMeanMatrix (barS i)) (fun i : Fin n ↦ bridgeCovMatrix (T i)) := by
  have hN : (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ)) =
      (matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) : ℝ) := by
    simp [matrixNormalSampleSize_def]
  rw [bbDomainCovMLE_def, matrixNormalCovMLE_def, hN,
    ← bbDomainScatter_eq_matrixNormalScatter, bbDomainScatter_def]

/-- `bbDomainCovMLE T barS` is positive semidefinite for all `T` and `barS`. -/
theorem posSemidef_bbDomainCovMLE {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) : (bbDomainCovMLE T barS).PosSemidef := by
  rw [bbDomainCovMLE_eq_matrixNormalCovMLE]
  exact posSemidef_matrixNormalCovMLE _ _ _ fun i ↦ posSemidef_bridgeCovMatrix (T i)

/-- Pooled isotropic variance target
`σ̂_j² = (∑ i, (T_i - 1) * d)⁻¹ * ∑ i, tr((s_i - μ_i) Σ_{T_i}⁻¹ (s_i - μ_i)ᵀ)`. -/
def bbShrinkageVar {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) : ℝ :=
  (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ) * (d : ℝ))⁻¹ *
    ∑ i : Fin n, (seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
      (seqCenteredMatrix (barS i))ᵀ).trace

/-- Unfolding lemma for `bbShrinkageVar`. -/
theorem bbShrinkageVar_def {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) :
    bbShrinkageVar T barS = (∑ i : Fin n, ((T i - 1 : ℕ) : ℝ) * (d : ℝ))⁻¹ *
      ∑ i : Fin n, (seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ).trace := by rfl

/-- Regularized domain covariance shrinkage update
`Σ̂_j = (1 - ε) • Σ̂_j^{MLE} + ε • (σ̂_j² • I_d)`. -/
def bbShrinkageCov {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - ε) • bbDomainCovMLE T barS + ε • (bbShrinkageVar T barS • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Unfolding lemma for `bbShrinkageCov`. -/
theorem bbShrinkageCov_def {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (ε : ℝ) :
    bbShrinkageCov T barS ε = (1 - ε) • bbDomainCovMLE T barS +
      ε • (bbShrinkageVar T barS • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Exact identification of `bbShrinkageCov` with `ProbabilityTheory.covShrinkage`. -/
theorem bbShrinkageCov_eq_covShrinkage {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (ε : ℝ) :
    bbShrinkageCov T barS ε = covShrinkage ε (bbDomainCovMLE T barS)
      (bbShrinkageVar T barS • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- `bbShrinkageVar` equals the normalized trace `tr(Σ̂_j^{MLE}) / d`. -/
theorem bbShrinkageVar_eq_trace_div_dim {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) :
    bbShrinkageVar T barS = (bbDomainCovMLE T barS).trace / (d : ℝ) := by
  rw [bbShrinkageVar_def, bbDomainCovMLE_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    ← Finset.sum_mul, mul_inv, div_eq_mul_inv]
  ring

/-- Nonnegativity of `bbShrinkageVar T barS` for all `T` and `barS`. -/
theorem bbShrinkageVar_nonneg {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) : 0 ≤ bbShrinkageVar T barS := by
  rw [bbShrinkageVar_def]
  refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ by positivity)) ?_
  exact Finset.sum_nonneg fun i _ ↦
    trace_posSemidef_nonneg
      (trace_mul_mul_transpose_posSemidef (posSemidef_bridgeCovMatrix (T i)) _)

/-- Strict positivity of `bbShrinkageVar T barS` whenever `0 < d`, `∀ i, 2 ≤ T i`, and at least
one centered sequence matrix `seqCenteredMatrix (barS i)` is nonzero. -/
theorem bbShrinkageVar_pos_of_ne {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (hd : 0 < d) (hT : ∀ i : Fin n, 2 ≤ T i)
    (hne : ∃ i : Fin n, seqCenteredMatrix (barS i) ≠ 0) : 0 < bbShrinkageVar T barS := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < ∑ i : Fin n, ((T i - 1 : ℕ) : ℝ) * (d : ℝ) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (Nat.cast_pos.mpr (by have := hT i; omega)) hd_pos)
      ⟨i₀, Finset.mem_univ i₀⟩
  have hnum_pos : 0 < ∑ i : Fin n, (seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
      (seqCenteredMatrix (barS i))ᵀ).trace := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact trace_posSemidef_nonneg
        (trace_mul_mul_transpose_posSemidef (posSemidef_bridgeCovMatrix (T i)) _)
    · exact trace_mul_inv_mul_transpose_pos_of_ne (bridgeCovMatrix_posDef (hT i₀)) hi₀
  rw [bbShrinkageVar_def]
  exact mul_pos (inv_pos.mpr hden_pos) hnum_pos

/-- Positive semidefiniteness of `bbShrinkageCov T barS ε` for any shrinkage weight `0 ≤ ε ≤ 1`. -/
theorem posSemidef_bbShrinkageCov {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bbShrinkageCov T barS ε).PosSemidef := by
  rw [bbShrinkageCov_eq_covShrinkage]
  exact PosSemidef.covShrinkage hε0 hε1 (posSemidef_bbDomainCovMLE T barS)
    (Matrix.PosSemidef.one.smul (bbShrinkageVar_nonneg T barS))

/-- **Strict positive definiteness of `bbShrinkageCov`**: for `0 < ε ≤ 1`, `0 < d`,
`∀ i, 2 ≤ T i`, and any domain with at least one nonzero centered sequence matrix
`seqCenteredMatrix (barS i) ≠ 0`, `bbShrinkageCov T barS ε` is strictly positive definite, even
when `bbDomainCovMLE T barS` is singular. -/
theorem posDef_bbShrinkageCov {n d : ℕ} (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 < d) (hT : ∀ i : Fin n, 2 ≤ T i)
    (hne : ∃ i : Fin n, seqCenteredMatrix (barS i) ≠ 0) : (bbShrinkageCov T barS ε).PosDef := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [bbShrinkageCov_eq_covShrinkage]
  exact PosSemidef.posDef_covShrinkage_right hε0 hε1 (posSemidef_bbDomainCovMLE T barS)
    (Matrix.PosDef.one.smul (bbShrinkageVar_pos_of_ne T barS hd hT hne))

/-! #### Multi-Domain Empirical NLL, Raw-Input Encoded NLL, and Global Optimality -/

/-- Total multi-domain negative log-likelihood objective `L_{NLL}` across `m` domains. -/
def bbTotalNLL {m d : ℕ} (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (barS : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → Fin d → ℝ)
    (Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ j : Fin m, ∑ i : Fin (n j), ((T j i - 1 : ℕ) : ℝ) * Real.log (Sigma j).det) +
    ∑ j : Fin m, ∑ i : Fin (n j), ((Sigma j)⁻¹ * seqCenteredMatrix (barS j i) *
      (bridgeCovMatrix (T j i))⁻¹ * (seqCenteredMatrix (barS j i))ᵀ).trace

/-- Unfolding lemma for `bbTotalNLL`. -/
theorem bbTotalNLL_def {m d : ℕ} (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (barS : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → Fin d → ℝ)
    (Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    bbTotalNLL n T barS Sigma =
      (∑ j : Fin m, ∑ i : Fin (n j), ((T j i - 1 : ℕ) : ℝ) * Real.log (Sigma j).det) +
        ∑ j : Fin m, ∑ i : Fin (n j), ((Sigma j)⁻¹ * seqCenteredMatrix (barS j i) *
          (bridgeCovMatrix (T j i))⁻¹ * (seqCenteredMatrix (barS j i))ᵀ).trace := by rfl

/-- Decomposition of `bbTotalNLL` as the sum of single-domain objectives `bbDomainNLL`. -/
theorem bbTotalNLL_eq_sum_bbDomainNLL {m d : ℕ} (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (barS : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → Fin d → ℝ)
    (Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    bbTotalNLL n T barS Sigma = ∑ j : Fin m, bbDomainNLL (T j) (barS j) (Sigma j) := by
  simp only [bbTotalNLL_def, bbDomainNLL_def, Finset.sum_add_distrib]

private lemma sampleSize_pos_of_posDef_scatter {n d : ℕ} (hd : 0 < d) (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (hS : (bbDomainScatter T barS).PosDef) :
    0 < matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) := by
  by_contra! hzero
  have h0 : matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) = 0 := Nat.le_zero.mp hzero
  have hall : ∀ i : Fin n, T i - 1 = 0 := fun i ↦ by
    have hsum : ∑ k : Fin n, (T k - 1) = 0 := by simpa [matrixNormalSampleSize_def] using h0
    exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
  have hS0 : bbDomainScatter T barS = 0 := by
    rw [bbDomainScatter_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hempty : IsEmpty (Fin (T i - 1)) := by rw [hall i]; exact Fin.isEmpty
    have hcen0 : seqCenteredMatrix (barS i) = 0 := Matrix.ext fun _ c ↦ isEmptyElim c
    simp [hcen0]
  rw [hS0] at hS
  have hpos := hS.dotProduct_mulVec_pos (x := fun _ : Fin d ↦ (1 : ℝ))
    (fun hv0 ↦ by simpa using congrFun hv0 ⟨0, hd⟩)
  simp at hpos

/-- Global minimization of `bbDomainNLL T barS` at `bbDomainCovMLE T barS` over positive-definite
matrices when `bbDomainScatter T barS` is positive definite. -/
theorem bbDomainNLL_le {n d : ℕ} (T : Fin n → ℕ) (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ)
    (hS : (bbDomainScatter T barS).PosDef) {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosDef) :
    bbDomainNLL T barS (bbDomainCovMLE T barS) ≤ bbDomainNLL T barS Sigma := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (bbDomainCovMLE T barS) Sigma]
  · have hN_pos : (0 : ℝ) < (matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) : ℝ) :=
      Nat.cast_pos.mpr (sampleSize_pos_of_posDef_scatter hd T barS hS)
    rw [bbDomainNLL_eq_matrixNormalNegLogObj, bbDomainNLL_eq_matrixNormalNegLogObj,
      bbDomainCovMLE_eq_matrixNormalCovMLE, matrixNormalCovMLE_def,
      ← bbDomainScatter_eq_matrixNormalScatter]
    exact matrixNormalNegLogObj_le hN_pos hSigma hS

/-- Uniqueness of the positive-definite global minimizer of `bbDomainNLL T barS` when `0 < d` and
`bbDomainScatter T barS` is positive definite. -/
theorem bbDomainNLL_eq_iff {n d : ℕ} (hd : 0 < d) (T : Fin n → ℕ)
    (barS : ∀ i : Fin n, Fin (T i + 1) → Fin d → ℝ) (hS : (bbDomainScatter T barS).PosDef)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef) :
    bbDomainNLL T barS Sigma = bbDomainNLL T barS (bbDomainCovMLE T barS) ↔
      Sigma = bbDomainCovMLE T barS := by
  have hN_pos : (0 : ℝ) < (matrixNormalSampleSize (fun i : Fin n ↦ Fin (T i - 1)) : ℝ) :=
    Nat.cast_pos.mpr (sampleSize_pos_of_posDef_scatter hd T barS hS)
  rw [bbDomainNLL_eq_matrixNormalNegLogObj, bbDomainNLL_eq_matrixNormalNegLogObj,
    bbDomainCovMLE_eq_matrixNormalCovMLE, matrixNormalCovMLE_def,
    ← bbDomainScatter_eq_matrixNormalScatter]
  exact matrixNormalNegLogObj_eq_iff hN_pos hSigma hS

/-- **Global minimization of `bbTotalNLL`**: when each domain scatter matrix
`bbDomainScatter (T j) (barS j)` is positive definite, the tuple of domain MLEs
`fun j ↦ bbDomainCovMLE (T j) (barS j)` globally minimizes `bbTotalNLL n T barS` over all tuples
of positive-definite domain covariance matrices. -/
theorem bbTotalNLL_le {m d : ℕ} (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (barS : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → Fin d → ℝ)
    (hS : ∀ j : Fin m, (bbDomainScatter (T j) (barS j)).PosDef)
    {Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ j : Fin m, (Sigma j).PosDef) :
    bbTotalNLL n T barS (fun j ↦ bbDomainCovMLE (T j) (barS j)) ≤ bbTotalNLL n T barS Sigma := by
  rw [bbTotalNLL_eq_sum_bbDomainNLL, bbTotalNLL_eq_sum_bbDomainNLL]
  exact Finset.sum_le_sum fun j _ ↦ bbDomainNLL_le (T j) (barS j) (hS j) (hSigma j)

/-- `IsMinOn` formulation of global minimization of `bbTotalNLL` at the tuple of domain MLEs. -/
theorem isGlobalMinOn_bbTotalNLL {m d : ℕ} (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (barS : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → Fin d → ℝ)
    (hS : ∀ j : Fin m, (bbDomainScatter (T j) (barS j)).PosDef) :
    IsMinOn (bbTotalNLL n T barS)
      {Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ | ∀ j : Fin m, (Sigma j).PosDef}
      (fun j ↦ bbDomainCovMLE (T j) (barS j)) :=
  isMinOn_iff.mpr fun _ hSigma ↦ bbTotalNLL_le n T barS hS hSigma

/-- Uniqueness of the positive-definite global minimizer tuple of `bbTotalNLL` when `0 < d` and
each domain scatter matrix is positive definite. -/
theorem bbTotalNLL_eq_iff {m d : ℕ} (hd : 0 < d) (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (barS : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → Fin d → ℝ)
    (hS : ∀ j : Fin m, (bbDomainScatter (T j) (barS j)).PosDef)
    {Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ j : Fin m, (Sigma j).PosDef) :
    bbTotalNLL n T barS Sigma =
      bbTotalNLL n T barS (fun j ↦ bbDomainCovMLE (T j) (barS j)) ↔
      Sigma = fun j ↦ bbDomainCovMLE (T j) (barS j) := by
  rw [bbTotalNLL_eq_sum_bbDomainNLL, bbTotalNLL_eq_sum_bbDomainNLL, eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun j _ ↦ bbDomainNLL_le (T j) (barS j) (hS j) (hSigma j))]
  simp only [Finset.mem_univ, forall_true_left, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [eq_comm, bbDomainNLL_eq_iff hd (T j) (barS j) (hS j) (hSigma j)]

/-- Multi-domain encoded negative log-likelihood objective `L_{NLL}` induced by applying an
encoder `f : X → Fin d → ℝ` to raw domain input trajectories `x`. -/
def bbEncodedTotalNLL {X : Type*} {m d : ℕ} (f : X → Fin d → ℝ) (n : Fin m → ℕ)
    (T : ∀ j : Fin m, Fin (n j) → ℕ) (x : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → X)
    (Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  bbTotalNLL n T (fun j i ↦ encodeSeq f (x j i)) Sigma

/-- Unfolding lemma for `bbEncodedTotalNLL`. -/
theorem bbEncodedTotalNLL_def {X : Type*} {m d : ℕ} (f : X → Fin d → ℝ) (n : Fin m → ℕ)
    (T : ∀ j : Fin m, Fin (n j) → ℕ) (x : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → X)
    (Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    bbEncodedTotalNLL f n T x Sigma =
      bbTotalNLL n T (fun j i ↦ encodeSeq f (x j i)) Sigma := by rfl

/-- Decomposition of `bbEncodedTotalNLL` into single-domain objectives on encoded sequences. -/
theorem bbEncodedTotalNLL_eq_sum_bbDomainNLL {X : Type*} {m d : ℕ} (f : X → Fin d → ℝ)
    (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (x : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → X)
    (Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    bbEncodedTotalNLL f n T x Sigma =
      ∑ j : Fin m, bbDomainNLL (T j) (fun i ↦ encodeSeq f (x j i)) (Sigma j) := by
  rw [bbEncodedTotalNLL_def]
  exact bbTotalNLL_eq_sum_bbDomainNLL n T (fun j i ↦ encodeSeq f (x j i)) Sigma

/-- Global minimization of `bbEncodedTotalNLL` at the tuple of encoded domain covariance MLEs
when each encoded domain scatter matrix is positive definite. -/
theorem bbEncodedTotalNLL_le {X : Type*} {m d : ℕ} (f : X → Fin d → ℝ) (n : Fin m → ℕ)
    (T : ∀ j : Fin m, Fin (n j) → ℕ) (x : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → X)
    (hS : ∀ j : Fin m, (bbDomainScatter (T j) (fun i ↦ encodeSeq f (x j i))).PosDef)
    {Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ j : Fin m, (Sigma j).PosDef) :
    bbEncodedTotalNLL f n T x (fun j ↦ bbDomainCovMLE (T j) (fun i ↦ encodeSeq f (x j i))) ≤
      bbEncodedTotalNLL f n T x Sigma := by
  rw [bbEncodedTotalNLL_def, bbEncodedTotalNLL_def]
  exact bbTotalNLL_le n T (fun j i ↦ encodeSeq f (x j i)) hS hSigma

/-- `IsMinOn` formulation of global minimization of `bbEncodedTotalNLL` over tuples of
positive-definite domain covariance matrices. -/
theorem isGlobalMinOn_bbEncodedTotalNLL {X : Type*} {m d : ℕ} (f : X → Fin d → ℝ)
    (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (x : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → X)
    (hS : ∀ j : Fin m, (bbDomainScatter (T j) (fun i ↦ encodeSeq f (x j i))).PosDef) :
    IsMinOn (bbEncodedTotalNLL f n T x)
      {Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ | ∀ j : Fin m, (Sigma j).PosDef}
      (fun j ↦ bbDomainCovMLE (T j) (fun i ↦ encodeSeq f (x j i))) :=
  isMinOn_iff.mpr fun _ hSigma ↦ bbEncodedTotalNLL_le f n T x hS hSigma

/-- Uniqueness of the positive-definite global minimizer tuple of `bbEncodedTotalNLL` when `0 < d`
and each encoded domain scatter matrix is positive definite. -/
theorem bbEncodedTotalNLL_eq_iff {X : Type*} {m d : ℕ} (hd : 0 < d) (f : X → Fin d → ℝ)
    (n : Fin m → ℕ) (T : ∀ j : Fin m, Fin (n j) → ℕ)
    (x : ∀ j : Fin m, ∀ i : Fin (n j), Fin (T j i + 1) → X)
    (hS : ∀ j : Fin m, (bbDomainScatter (T j) (fun i ↦ encodeSeq f (x j i))).PosDef)
    {Sigma : Fin m → Matrix (Fin d) (Fin d) ℝ} (hSigma : ∀ j : Fin m, (Sigma j).PosDef) :
    bbEncodedTotalNLL f n T x Sigma =
      bbEncodedTotalNLL f n T x (fun j ↦ bbDomainCovMLE (T j) (fun i ↦ encodeSeq f (x j i))) ↔
      Sigma = fun j ↦ bbDomainCovMLE (T j) (fun i ↦ encodeSeq f (x j i)) := by
  rw [bbEncodedTotalNLL_def, bbEncodedTotalNLL_def]
  exact bbTotalNLL_eq_iff hd n T (fun j i ↦ encodeSeq f (x j i)) hS hSigma

end BBEncoder

/-! ### Concrete Two-Dimensional Non-Vacuity Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` shrinkage regularization witness**: in `ℝ²` (`d = 2`) with a single
trajectory `barS 0 = (![0, 0], ![1, 0], ![0, 0])` of horizon `T 0 = 2`, `bbDomainCovMLE T barS =
!![2, 0; 0, 0]` is singular (`det = 0`, not `PosDef`), while `bbShrinkageVar T barS = 1` and
`bbShrinkageCov T barS ε` is strictly positive definite for all `0 < ε ≤ 1`. -/
theorem exists_fin2_bbShrinkageCov_posDef_of_singular_mle :
    Nontrivial (Fin 2) ∧
      ∃ (T : Fin 1 → ℕ) (barS : ∀ i : Fin 1, Fin (T i + 1) → Fin 2 → ℝ),
        (∀ i, 2 ≤ T i) ∧ (∃ i, seqCenteredMatrix (barS i) ≠ 0) ∧
        bbDomainCovMLE T barS = !![(2 : ℝ), 0; 0, 0] ∧ (bbDomainCovMLE T barS).PosSemidef ∧
        (bbDomainCovMLE T barS).det = 0 ∧ ¬ (bbDomainCovMLE T barS).PosDef ∧
        bbShrinkageVar T barS = 1 ∧
        bbShrinkageCov T barS (1 / 2) = !![(3 : ℝ) / 2, 0; 0, 1 / 2] ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (bbShrinkageCov T barS ε).PosDef := by
  let T : Fin 1 → ℕ := fun _ ↦ 2
  let sSeq : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 0]]
  let barS : ∀ i : Fin 1, Fin (T i + 1) → Fin 2 → ℝ := fun _ ↦ sSeq
  have hT : ∀ i : Fin 1, 2 ≤ T i := fun _ ↦ le_rfl
  have hcen_eq :
      seqCenteredMatrix (barS 0) = Matrix.of (fun r _ ↦ if r = 0 then (1 : ℝ) else 0) := by
    ext r j
    fin_cases r <;> fin_cases j <;> simp [T, barS, sSeq, seqCenteredMatrix_apply,
      seqInteriorMatrix_apply, seqMeanMatrix_apply, seqMeanAt_apply]
  have hne : ∃ i : Fin 1, seqCenteredMatrix (barS i) ≠ 0 := ⟨0, fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) ⟨0, by simp [T]⟩
    rw [hcen_eq] at h00; norm_num at h00⟩
  have hcov_inv : (bridgeCovMatrix 2)⁻¹ = !![(2 : ℝ)] := by
    rw [bridgeCovMatrix_inv (by omega)]
    ext i j; fin_cases i; fin_cases j; norm_num [bridgePrecisionMatrix_apply]
  have hmle_eq : bbDomainCovMLE T barS = !![(2 : ℝ), 0; 0, 0] := by
    rw [bbDomainCovMLE_def]; dsimp only [T]
    have hsum : (∑ i : Fin 1, seqCenteredMatrix (barS i) * (bridgeCovMatrix 2)⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ) =
        seqCenteredMatrix (barS 0) * (bridgeCovMatrix 2)⁻¹ * (seqCenteredMatrix (barS 0))ᵀ := by
      simp
    rw [hsum, hcen_eq, hcov_inv]
    ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.mul_apply]
  have hmle_det : (bbDomainCovMLE T barS).det = 0 := by rw [hmle_eq, Matrix.det_fin_two]; norm_num
  have hvar_eq : bbShrinkageVar T barS = 1 := by
    rw [bbShrinkageVar_eq_trace_div_dim, hmle_eq]; norm_num [Matrix.trace, Fin.sum_univ_two]
  have hhalf_eq : bbShrinkageCov T barS (1 / 2) = !![(3 : ℝ) / 2, 0; 0, 1 / 2] := by
    rw [bbShrinkageCov_def, hmle_eq, hvar_eq]
    ext r c; fin_cases r <;> fin_cases c <;> norm_num [Matrix.one_apply]
  exact ⟨inferInstance, T, barS, hT, hne, hmle_eq, posSemidef_bbDomainCovMLE T barS, hmle_det,
    fun hpd ↦ by linarith [hpd.det_pos, hmle_det], hvar_eq, hhalf_eq,
    fun ε hε0 hε1 ↦ posDef_bbShrinkageCov T barS hε0 hε1 (by omega) hT hne⟩

/-- **Concrete `Fin 2` triplet sub-matrix witness**: on horizon `T = 5` (`Fin 4` interior grid)
with strictly increasing triplet `idx = ![0, 2, 3]` (times `t = (1, 3, 4)`), `bbTripletSubCov 5 idx`
is positive definite and `bbTripletLoss` is nonnegative. -/
theorem exists_fin2_bbTripletSubCov_witness :
    Nontrivial (Fin 2) ∧
      ∃ (idx : Fin 3 → Fin (5 - 1)) (barS : Fin (5 + 1) → Fin 2 → ℝ),
        StrictMono idx ∧ (bbTripletSubCov 5 idx).PosDef ∧
        0 ≤ bbTripletLoss barS (1 : Matrix (Fin 2) (Fin 2) ℝ) idx := by
  let idx : Fin 3 → Fin (5 - 1) := ![0, 2, 3]
  have hidx : StrictMono idx := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [idx, Fin.lt_def]
  let barS : Fin (5 + 1) → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1], ![0, 1], ![0, 0]]
  exact ⟨inferInstance, idx, barS, hidx, posDef_bbTripletSubCov (by omega) hidx,
    bbTripletLoss_nonneg (by omega) barS Matrix.PosDef.one hidx⟩

end Witnesses

end Papers.arxiv_2405_17764

end
