module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Alfio Borzì, Denis Janković,
   Jean-Gabriel Hartmann, Paul-Antoine Hervieux, "Full- and Low-Rank Exponential Euler
   Integrators for the Lindblad Equation", arXiv:2408.13601, https://arxiv.org/abs/2408.13601,
   DOI: https://doi.org/10.1137/24m1690795. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Matrix.SchattenDuhamel
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Modulus Inequalities, Frobenius Bridges, and Truncated SVD Column Compression

This module develops the matrix-analytic and low-rank linear-algebraic foundations for full- and
low-rank exponential Euler integrators for the Lindblad master equation in Lean 4 under standard
Lean axioms:

1. **Matrix modulus and trace-norm congruence bounds**: the operator modulus
   `matrixModulus ϱ = √(ϱᴴ * ϱ)`, its identification with `CFC.abs ϱ`, trace-norm spectral
   identities, the Hermitian congruence inequality `‖B ϱ Bᴴ‖₁ ≤ ‖B |ϱ| Bᴴ‖₁`, rectangular
   submultiplicativity of `Matrix.traceNorm`, and Bochner interval-integral subadditivity.
2. **Frobenius norm and Gram trace bridges**: `frobeniusNorm` on rectangular complex matrices,
   identifications with `Matrix.schattenNorm 2`, singular-value squares, and Gram traces
   `Tr(Z * Zᴴ) = ‖Z‖_F²` and `‖Z * Zᴴ‖₁ = ‖Z‖_F²`.
3. **Tolerance-truncated SVD column compression**: singular-value tail energy `svdTailEnergy`,
   minimal tolerance rank `truncSvdRank`, full-size Eckart–Young–Mirsky Frobenius approximant
   `bestRankApprox`, and thin column-compressed factor `colCompressSVD` satisfying
   `colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ = bestRankApprox Z r * (bestRankApprox Z r)ᴴ`
   and `‖Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ‖₁ = svdTailEnergy Z r ≤ tol₂`.
4. **Horizontal block concatenation**: the low-rank Kraus-step factor
   `lreeConcatFactor γ L τ V = [V, √(γ₁ τ) L₁ V, …, √(γ_K τ) L_K V]` and its exact Gram expansion
   `Z̃ * Z̃ᴴ = V * Vᴴ + τ • ∑ k, γ k • (L k * (V * Vᴴ) * (L k)ᴴ)`.

## Main declarations

* `Papers.arxiv_2408_13601.matrixModulus`,
  `Papers.arxiv_2408_13601.traceNorm_mul_conjTranspose_le_matrixModulus`,
  `Papers.arxiv_2408_13601.traceNorm_mul_le`,
  `Papers.arxiv_2408_13601.traceNorm_conj_le`,
  `Papers.arxiv_2408_13601.traceNorm_intervalIntegral_le`.
* `Papers.arxiv_2408_13601.frobeniusNorm`,
  `Papers.arxiv_2408_13601.trace_mul_conjTranspose_eq_frobeniusNorm_sq`,
  `Papers.arxiv_2408_13601.traceNorm_mul_conjTranspose_eq_frobeniusNorm_sq`,
  `Papers.arxiv_2408_13601.frobeniusNorm_sq_eq_sum_singularValues_sq`.
* `Papers.arxiv_2408_13601.svdTailEnergy`,
  `Papers.arxiv_2408_13601.truncSvdRank`,
  `Papers.arxiv_2408_13601.bestRankApprox`,
  `Papers.arxiv_2408_13601.frobeniusNorm_sub_bestRankApprox_le`,
  `Papers.arxiv_2408_13601.colCompressSVD`,
  `Papers.arxiv_2408_13601.traceNorm_sub_colCompressSVD_gram`,
  `Papers.arxiv_2408_13601.traceNorm_sub_colCompressSVD_gram_le`.
* `Papers.arxiv_2408_13601.lreeConcatFactor`,
  `Papers.arxiv_2408_13601.lreeConcatFactor_mul_conjTranspose`.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`:
* Section 3 notation (lines 212–216): `matrixModulus`, `re_trace_matrixModulus_eq_traceNorm`,
  `trace_matrixModulus_eq_traceNorm`, `frobeniusNorm`, `frobeniusNorm_sq_eq_sum_singularValues_sq`.
* Section 4, `\label{lem4.2}` (lines 285–307): `traceNorm_mul_conjTranspose_le_matrixModulus`,
  `traceNorm_mul_conjTranspose_le_abs`, `exists_gt_traceNorm_mul_conjTranspose_matrixModulus`.
* Section 4 trace-norm calculus (lines 339–408): `traceNorm_eq_schattenNorm_one`,
  `traceNorm_mul_le`, `traceNorm_mul_le_l2_opNorm_mul`, `traceNorm_mul_le_mul_l2_opNorm`,
  `traceNorm_conj_le`, `traceNorm_intervalIntegral_le`.
* Section 5, `\label{equ5.4b}` (lines 450–457, 471): `lreeConcatFactor`, `lreeConcatFactor_def`,
  `lreeConcatFactor_apply`, `lreeConcatFactor_mul_conjTranspose`.
* Section 5, `\label{equ5.7b}` (lines 460–485, 529–533):
  `frobeniusNorm_inv_smul_self`, `traceNorm_mul_conjTranspose_inv_frobeniusNorm_smul`,
  `svdTailEnergy`, `truncSvdRank`, `bestRankApprox`, `frobeniusNorm_sub_bestRankApprox_le`,
  `colCompressSVD`, `colCompressSVD_mul_conjTranspose`, `frobeniusNorm_colCompressSVD`,
  `posSemidef_sub_colCompressSVD_gram`, `traceNorm_sub_colCompressSVD_gram`,
  `traceNorm_sub_colCompressSVD_gram_le`, `exists_nontrivial_colCompressSVD_fin_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2408_13601

/-! ### 1. Matrix Modulus, Trace-Norm Inequalities, and Bochner Integral Subadditivity -/

section MatrixModulusAndTraceNorm

open scoped Matrix.Norms.L2Operator

/-- Matrix modulus `|ϱ| = √(ϱᴴ * ϱ)` of a complex square matrix `ϱ`, defined via the continuous
functional calculus square root on positive-semidefinite matrices. -/
def matrixModulus {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt (ϱᴴ * ϱ)

/-- Definitional expansion of `matrixModulus` as `CFC.sqrt (ϱᴴ * ϱ)`. -/
theorem matrixModulus_def {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) :
    matrixModulus ϱ = CFC.sqrt (ϱᴴ * ϱ) := by rfl

/-- The matrix modulus `matrixModulus ϱ = √(ϱᴴ * ϱ)` agrees with `CFC.abs ϱ`. -/
theorem matrixModulus_eq_cfc_abs {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) :
    matrixModulus ϱ = CFC.abs ϱ := by
  rw [matrixModulus_def, CFC.abs, Matrix.star_eq_conjTranspose]

/-- The matrix modulus of zero is zero. -/
@[simp, grind =]
theorem matrixModulus_zero {n : Type*} [Fintype n] [DecidableEq n] :
    matrixModulus (0 : Matrix n n ℂ) = 0 := by
  simp [matrixModulus_eq_cfc_abs]

/-- The matrix modulus `matrixModulus ϱ` is positive semidefinite for every complex matrix `ϱ`. -/
theorem posSemidef_matrixModulus {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) :
    (matrixModulus ϱ).PosSemidef := by
  rw [matrixModulus_eq_cfc_abs]
  exact Matrix.posSemidef_abs ϱ

/-- The matrix modulus `matrixModulus ϱ` is Hermitian for every complex matrix `ϱ`. -/
theorem isHermitian_matrixModulus {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) :
    (matrixModulus ϱ).IsHermitian :=
  (posSemidef_matrixModulus ϱ).isHermitian

/-- A positive-semidefinite complex matrix equals its own matrix modulus. -/
theorem matrixModulus_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.PosSemidef) : matrixModulus ϱ = ϱ := by
  rw [matrixModulus_eq_cfc_abs]
  exact Matrix.abs_of_posSemidef hϱ

/-- Squaring `matrixModulus ϱ` recovers `ϱᴴ * ϱ`. -/
theorem matrixModulus_mul_self {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) :
    matrixModulus ϱ * matrixModulus ϱ = ϱᴴ * ϱ := by
  rw [matrixModulus_eq_cfc_abs]
  exact Matrix.abs_mul_self ϱ

/-- The matrix modulus preserves the trace norm: `‖|ϱ|‖₁ = ‖ϱ‖₁`. -/
@[simp, grind =]
theorem traceNorm_matrixModulus {n : Type*} [Fintype n] [DecidableEq n] (ϱ : Matrix n n ℂ) :
    (matrixModulus ϱ).traceNorm = ϱ.traceNorm := by
  rw [matrixModulus_eq_cfc_abs, Matrix.traceNorm_eq_sum_singularValues,
    Matrix.traceNorm_eq_sum_singularValues,
    LinearMap.singularValues_eq_of_norm_apply_eq (Matrix.norm_toEuclideanLin_abs ϱ)]

/-- For a positive-semidefinite complex matrix `ϱ`, its complex trace equals `(ϱ.traceNorm : ℂ)`. -/
theorem trace_eq_traceNorm_of_posSemidef {n : Type*} [Fintype n] {ϱ : Matrix n n ℂ}
    (hϱ : ϱ.PosSemidef) : ϱ.trace = (ϱ.traceNorm : ℂ) := by
  have him : ϱ.trace.im = 0 := by
    have hle := RCLike.le_iff_re_im.mp hϱ.trace_nonneg
    simpa using hle.2.symm
  exact Complex.ext (by simpa using hϱ.traceNorm_eq_re_trace.symm) (by simp [him])

/-- The real part of `Tr(|ϱ|)` equals the trace norm `ϱ.traceNorm`. -/
theorem re_trace_matrixModulus_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (ϱ : Matrix n n ℂ) : (matrixModulus ϱ).trace.re = ϱ.traceNorm := by
  calc (matrixModulus ϱ).trace.re
      = (matrixModulus ϱ).traceNorm := (posSemidef_matrixModulus ϱ).traceNorm_eq_re_trace.symm
    _ = ϱ.traceNorm := traceNorm_matrixModulus ϱ

/-- The complex trace `Tr(|ϱ|)` equals `(ϱ.traceNorm : ℂ)`. -/
theorem trace_matrixModulus_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (ϱ : Matrix n n ℂ) : (matrixModulus ϱ).trace = (ϱ.traceNorm : ℂ) := by
  rw [trace_eq_traceNorm_of_posSemidef (posSemidef_matrixModulus ϱ), traceNorm_matrixModulus]

private lemma posSemidef_conj {m n : Type*} [Finite m] [Fintype n]
    (B : Matrix m n ℂ) {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    (B * P * Bᴴ).PosSemidef := by
  cases nonempty_fintype m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq, Matrix.mul_assoc])
    fun x ↦ ?_
  simpa only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.conjTranspose_conjTranspose] using hP.dotProduct_mulVec_nonneg (Bᴴ *ᵥ x)

private lemma matrixModulus_eq_cfc_real_abs_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) :
    matrixModulus ϱ = cfc (abs : ℝ → ℝ) ϱ := by
  have hb_psd : (cfc (abs : ℝ → ℝ) ϱ).PosSemidef :=
    Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ abs_nonneg t
  have hsq : cfc (abs : ℝ → ℝ) ϱ * cfc (abs : ℝ → ℝ) ϱ = ϱᴴ * ϱ := by
    have hcont_abs : ContinuousOn (abs : ℝ → ℝ) (spectrum ℝ ϱ) := continuous_abs.continuousOn
    have hcont_id : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ ϱ) := continuous_id.continuousOn
    calc cfc (abs : ℝ → ℝ) ϱ * cfc (abs : ℝ → ℝ) ϱ
        = cfc (fun x : ℝ ↦ |x| * |x|) ϱ :=
            (_root_.cfc_mul (abs : ℝ → ℝ) (abs : ℝ → ℝ) ϱ hcont_abs hcont_abs).symm
      _ = cfc (fun x : ℝ ↦ x * x) ϱ := cfc_congr fun x _ ↦ abs_mul_abs_self x
      _ = cfc (fun x : ℝ ↦ x) ϱ * cfc (fun x : ℝ ↦ x) ϱ :=
          _root_.cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) ϱ hcont_id hcont_id
      _ = ϱ * ϱ := by rw [cfc_id' ℝ ϱ hϱ.isSelfAdjoint]
      _ = ϱᴴ * ϱ := by rw [hϱ.eq]
  rw [matrixModulus_def, ← hsq]
  exact CFC.sqrt_mul_self (cfc (abs : ℝ → ℝ) ϱ) hb_psd.nonneg

/-- **Hermitian congruence inequality for the trace norm**: for every complex square matrix `B` and
every Hermitian matrix `ϱ`, `(B * ϱ * Bᴴ).traceNorm ≤ (B * matrixModulus ϱ * Bᴴ).traceNorm`. -/
theorem traceNorm_mul_conjTranspose_le_matrixModulus {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) :
    (B * ϱ * Bᴴ).traceNorm ≤ (B * matrixModulus ϱ * Bᴴ).traceNorm := by
  let fpos : ℝ → ℝ := fun x ↦ max x 0
  let fneg : ℝ → ℝ := fun x ↦ max (-x) 0
  let ϱ_pos : Matrix n n ℂ := cfc fpos ϱ
  let ϱ_neg : Matrix n n ℂ := cfc fneg ϱ
  have hfpos_cont : ContinuousOn fpos (spectrum ℝ ϱ) :=
    (continuous_id.max continuous_const).continuousOn
  have hfneg_cont : ContinuousOn fneg (spectrum ℝ ϱ) :=
    (continuous_neg.max continuous_const).continuousOn
  have hpos_psd : ϱ_pos.PosSemidef :=
    Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right t 0
  have hneg_psd : ϱ_neg.PosSemidef :=
    Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right (-t) 0
  have hϱ_add : ϱ + ϱ_neg = ϱ_pos := by
    have hid_cont : ContinuousOn (fun x : ℝ ↦ x) (spectrum ℝ ϱ) := continuous_id.continuousOn
    calc ϱ + ϱ_neg
        = cfc (fun x : ℝ ↦ x) ϱ + cfc fneg ϱ := by rw [cfc_id' ℝ ϱ hϱ.isSelfAdjoint]
      _ = cfc (fun x : ℝ ↦ x + fneg x) ϱ :=
            (cfc_add ϱ (fun x : ℝ ↦ x) fneg hid_cont hfneg_cont).symm
      _ = ϱ_pos := cfc_congr fun x _ ↦ by
          dsimp only [fpos, fneg]
          rcases le_total 0 x with hx | hx
          · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
          · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), add_neg_cancel]
  have hϱ_decomp : ϱ = ϱ_pos - ϱ_neg := eq_sub_of_add_eq hϱ_add
  have hmod_decomp : matrixModulus ϱ = ϱ_pos + ϱ_neg := by
    calc matrixModulus ϱ = cfc (abs : ℝ → ℝ) ϱ := matrixModulus_eq_cfc_real_abs_of_isHermitian hϱ
      _ = cfc (fun x : ℝ ↦ fpos x + fneg x) ϱ := cfc_congr fun x _ ↦ by
          dsimp only [fpos, fneg]
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
          · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]
      _ = ϱ_pos + ϱ_neg := cfc_add ϱ fpos fneg hfpos_cont hfneg_cont
  let P_pos : Matrix n n ℂ := B * ϱ_pos * Bᴴ
  let P_neg : Matrix n n ℂ := B * ϱ_neg * Bᴴ
  have hP_pos : P_pos.PosSemidef := posSemidef_conj B hpos_psd
  have hP_neg : P_neg.PosSemidef := posSemidef_conj B hneg_psd
  have hP_sum : (P_pos + P_neg).PosSemidef := hP_pos.add hP_neg
  have hsub : B * ϱ * Bᴴ = P_pos + (-P_neg) := by
    rw [hϱ_decomp, mul_sub, sub_mul, sub_eq_add_neg]
  have hadd : B * matrixModulus ϱ * Bᴴ = P_pos + P_neg := by
    rw [hmod_decomp, mul_add, add_mul]
  calc (B * ϱ * Bᴴ).traceNorm
      = (P_pos + (-P_neg)).traceNorm := by rw [hsub]
    _ ≤ P_pos.traceNorm + (-P_neg).traceNorm := Matrix.traceNorm_add_le P_pos (-P_neg)
    _ = P_pos.traceNorm + P_neg.traceNorm := by rw [Matrix.traceNorm_neg]
    _ = P_pos.trace.re + P_neg.trace.re := by
        rw [hP_pos.traceNorm_eq_re_trace, hP_neg.traceNorm_eq_re_trace]
        rfl
    _ = (P_pos + P_neg).trace.re := by rw [← Complex.add_re, ← Matrix.trace_add]
    _ = (P_pos + P_neg).traceNorm := hP_sum.traceNorm_eq_re_trace.symm
    _ = (B * matrixModulus ϱ * Bᴴ).traceNorm := by rw [hadd]

section AbsCorollary

attribute [local instance] Classical.decEq

/-- Formulation of `traceNorm_mul_conjTranspose_le_matrixModulus` in terms of `CFC.abs ϱ`. -/
theorem traceNorm_mul_conjTranspose_le_abs {n : Type*} [Fintype n]
    (B : Matrix n n ℂ) {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) :
    (B * ϱ * Bᴴ).traceNorm ≤ (B * CFC.abs ϱ * Bᴴ).traceNorm := by
  simpa only [matrixModulus_eq_cfc_abs] using traceNorm_mul_conjTranspose_le_matrixModulus B hϱ

end AbsCorollary

/-- The matrix trace norm agrees with the Schatten `1`-norm on any rectangular complex matrix. -/
theorem traceNorm_eq_schattenNorm_one {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q]
    (X : Matrix m q ℂ) : X.traceNorm = X.schattenNorm 1 := by
  rw [Matrix.traceNorm_eq_sum_singularValues, Matrix.schattenNorm_one]

/-- Left Euclidean operator-norm ideal inequality for the matrix trace norm on rectangular complex
matrices: `(X * Y).traceNorm ≤ ‖X‖ * Y.traceNorm` (with `‖X‖` the `ℓ²` operator norm). -/
theorem traceNorm_mul_le_l2_opNorm_mul {m l q : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    [Fintype q] (X : Matrix m l ℂ) (Y : Matrix l q ℂ) :
    (X * Y).traceNorm ≤ ‖X‖ * Y.traceNorm := by
  classical
  rw [traceNorm_eq_schattenNorm_one, traceNorm_eq_schattenNorm_one]
  exact Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one X Y

/-- Right Euclidean operator-norm ideal inequality for the matrix trace norm on rectangular complex
matrices: `(X * Y).traceNorm ≤ X.traceNorm * ‖Y‖` (with `‖Y‖` the `ℓ²` operator norm). -/
theorem traceNorm_mul_le_mul_l2_opNorm {m l q : Type*} [Fintype m] [Fintype l]
    [Fintype q] [DecidableEq q] (X : Matrix m l ℂ) (Y : Matrix l q ℂ) :
    (X * Y).traceNorm ≤ X.traceNorm * ‖Y‖ := by
  classical
  rw [traceNorm_eq_schattenNorm_one, traceNorm_eq_schattenNorm_one]
  exact Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one X Y

/-- Specialization of `traceNorm_mul_le_l2_opNorm_mul` to a square left factor written with
`Matrix.toEuclideanCLM`. -/
theorem traceNorm_mul_le_toEuclideanCLM_mul {l q : Type*} [Fintype l] [DecidableEq l] [Fintype q]
    (X : Matrix l l ℂ) (Y : Matrix l q ℂ) :
    (X * Y).traceNorm ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖ * Y.traceNorm :=
  traceNorm_mul_le_l2_opNorm_mul X Y

/-- Specialization of `traceNorm_mul_le_mul_l2_opNorm` to a square right factor written with
`Matrix.toEuclideanCLM`. -/
theorem traceNorm_mul_le_mul_toEuclideanCLM {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (X : Matrix m l ℂ) (Y : Matrix l l ℂ) :
    (X * Y).traceNorm ≤ X.traceNorm * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y‖ :=
  traceNorm_mul_le_mul_l2_opNorm X Y

/-- The Euclidean operator norm of any rectangular complex matrix is bounded above by its trace
norm. -/
theorem l2_opNorm_le_traceNorm {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q]
    (X : Matrix m q ℂ) : ‖X‖ ≤ X.traceNorm := by
  rw [traceNorm_eq_schattenNorm_one]
  exact Matrix.l2_opNorm_le_schattenNorm zero_lt_one X

/-- Submultiplicativity of the matrix trace norm across arbitrary rectangular matrix products:
`(X * Y).traceNorm ≤ X.traceNorm * Y.traceNorm`. -/
theorem traceNorm_mul_le {m l q : Type*} [Fintype m] [Fintype l] [Fintype q]
    (X : Matrix m l ℂ) (Y : Matrix l q ℂ) :
    (X * Y).traceNorm ≤ X.traceNorm * Y.traceNorm := by
  classical
  calc (X * Y).traceNorm
      ≤ ‖X‖ * Y.traceNorm := traceNorm_mul_le_l2_opNorm_mul X Y
    _ ≤ X.traceNorm * Y.traceNorm :=
        mul_le_mul_of_nonneg_right (l2_opNorm_le_traceNorm X) Y.traceNorm_nonneg

/-- Quadratic trace-norm bound under congruence by a rectangular matrix `B`:
`(B * X * Bᴴ).traceNorm ≤ B.traceNorm ^ 2 * X.traceNorm`. -/
theorem traceNorm_conj_le {m l : Type*} [Fintype m] [Fintype l]
    (B : Matrix m l ℂ) (X : Matrix l l ℂ) :
    (B * X * Bᴴ).traceNorm ≤ B.traceNorm ^ 2 * X.traceNorm := by
  calc (B * X * Bᴴ).traceNorm
      ≤ (B * X).traceNorm * Bᴴ.traceNorm := traceNorm_mul_le (B * X) Bᴴ
    _ ≤ (B.traceNorm * X.traceNorm) * B.traceNorm := by
        rw [Matrix.traceNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (traceNorm_mul_le B X) B.traceNorm_nonneg
    _ = B.traceNorm ^ 2 * X.traceNorm := by ring

/-- Continuity of `Matrix.traceNorm` on rectangular complex matrices. -/
@[fun_prop]
theorem continuous_traceNorm {m q : Type*} [Fintype m] [Fintype q] :
    Continuous (fun X : Matrix m q ℂ ↦ X.traceNorm) := by
  classical
  let e : Matrix m q ℂ ≃L[ℂ] (EuclideanSpace ℂ q →L[ℂ] EuclideanSpace ℂ m) :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := q)).trans
      LinearMap.toContinuousLinearMap |>.toContinuousLinearEquiv
  have hfn : (fun X : Matrix m q ℂ ↦ X.traceNorm) =
      fun X ↦ ∑ i : Fin (Fintype.card q), ((e X).singularValue i : ℝ) := by
    ext X
    rw [Matrix.traceNorm_eq_sum_singularValues]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (ContinuousLinearMap.singularValue_eq_linearMap_singularValues (e X) i).symm
  rw [hfn]
  exact continuous_finsetSum _ fun i _ ↦
    NNReal.continuous_coe.comp ((ContinuousLinearMap.continuous_singularValue i).comp e.continuous)

/-- **Bochner interval-integral triangle inequality for `Matrix.traceNorm`**: for `a ≤ b` and a
matrix-valued integrand `F : ℝ → Matrix n n ℂ` continuous on `Set.Icc a b`,
`(∫ s in a..b, F s).traceNorm ≤ ∫ s in a..b, (F s).traceNorm`. -/
theorem traceNorm_intervalIntegral_le {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Set.Icc a b)) :
    (∫ s in a..b, F s).traceNorm ≤ ∫ s in a..b, (F s).traceNorm := by
  let M : Matrix n n ℂ := ∫ s in a..b, F s
  obtain ⟨U, hU, hUM⟩ := Matrix.exists_unitary_mul_posSemidef M
  let uReTr : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (U * X).trace.re
      map_add' := fun X Y ↦ by rw [mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun c X ↦ by
        rw [mul_smul_comm, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
          smul_eq_mul] }
  let L : Matrix n n ℂ →L[ℝ] ℝ := uReTr.toContinuousLinearMap
  have hL_apply (X : Matrix n n ℂ) : L X = (U * X).trace.re := rfl
  have hF_int : IntervalIntegrable F volume a b := hF.intervalIntegrable_of_Icc hab
  have hLF_int : IntervalIntegrable (fun s ↦ L (F s)) volume a b :=
    (L.continuous.comp_continuousOn hF).intervalIntegrable_of_Icc hab
  have htn_int : IntervalIntegrable (fun s ↦ (F s).traceNorm) volume a b :=
    (continuous_traceNorm.comp_continuousOn hF).intervalIntegrable_of_Icc hab
  calc M.traceNorm
      = (U * M).traceNorm := (Matrix.traceNorm_unitary_mul ⟨U, hU⟩ M).symm
    _ = (U * M).trace.re := hUM.traceNorm_eq_re_trace
    _ = L (∫ s in a..b, F s) := rfl
    _ = ∫ s in a..b, L (F s) := (L.intervalIntegral_comp_comm hF_int).symm
    _ ≤ ∫ s in a..b, (F s).traceNorm := by
        refine intervalIntegral.integral_mono_on hab hLF_int htn_int fun s _ ↦ ?_
        rw [hL_apply]
        exact Matrix.re_trace_unitary_mul_le_traceNorm (F s) hU

/-- Specialization of `traceNorm_intervalIntegral_le` to globally continuous matrix-valued maps. -/
theorem traceNorm_intervalIntegral_le_of_continuous {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b) (hF : Continuous F) :
    (∫ s in a..b, F s).traceNorm ≤ ∫ s in a..b, (F s).traceNorm :=
  traceNorm_intervalIntegral_le hab hF.continuousOn

end MatrixModulusAndTraceNorm

/-! ### 2. Frobenius Norm and Gram Trace Bridges -/

section FrobeniusNorm

/-- Frobenius norm `‖Z‖_F = (∑ᵢ ∑ⱼ ‖Zᵢⱼ‖²)^(1 / 2)` of a rectangular complex matrix `Z`, wrapped
from `Matrix.frobeniusSeminormedAddCommGroup` without activating global norm-instance diamonds. -/
def frobeniusNorm {m q : Type*} [Fintype m] [Fintype q] (Z : Matrix m q ℂ) : ℝ :=
  @norm (Matrix m q ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z

/-- Definitional characterization of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m q : Type*} [Fintype m] [Fintype q] (Z : Matrix m q ℂ) :
    frobeniusNorm Z = @norm (Matrix m q ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z := by
  rfl

/-- The Frobenius norm of the zero matrix vanishes. -/
@[simp, grind =]
theorem frobeniusNorm_zero {m q : Type*} [Fintype m] [Fintype q] :
    frobeniusNorm (0 : Matrix m q ℂ) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_zero

/-- Negation preserves the Frobenius norm. -/
@[simp, grind =]
theorem frobeniusNorm_neg {m q : Type*} [Fintype m] [Fintype q] (Z : Matrix m q ℂ) :
    frobeniusNorm (-Z) = frobeniusNorm Z := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_neg Z

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {m q : Type*} [Fintype m] [Fintype q] (Z : Matrix m q ℂ) :
    0 ≤ frobeniusNorm Z := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg Z

/-- Triangle inequality for `frobeniusNorm`. -/
theorem frobeniusNorm_add_le {m q : Type*} [Fintype m] [Fintype q] (Z W : Matrix m q ℂ) :
    frobeniusNorm (Z + W) ≤ frobeniusNorm Z + frobeniusNorm W := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_add_le Z W

/-- Definiteness of `frobeniusNorm`: `frobeniusNorm Z = 0 ↔ Z = 0`. -/
@[simp, grind =]
theorem frobeniusNorm_eq_zero_iff {m q : Type*} [Fintype m] [Fintype q] {Z : Matrix m q ℂ} :
    frobeniusNorm Z = 0 ↔ Z = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_eq_zero

/-- Strict positivity of `frobeniusNorm` on nonzero matrices. -/
theorem frobeniusNorm_pos_iff_ne_zero {m q : Type*} [Fintype m] [Fintype q] {Z : Matrix m q ℂ} :
    0 < frobeniusNorm Z ↔ Z ≠ 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_pos_iff

/-- Complex scalar homogeneity of `frobeniusNorm`. -/
@[simp, grind =]
theorem frobeniusNorm_smul {m q : Type*} [Fintype m] [Fintype q] (c : ℂ) (Z : Matrix m q ℂ) :
    frobeniusNorm (c • Z) = ‖c‖ * frobeniusNorm Z := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_smul c Z

/-- Conjugate transposition preserves `frobeniusNorm`. -/
@[simp, grind =]
theorem frobeniusNorm_conjTranspose {m q : Type*} [Fintype m] [Fintype q] (Z : Matrix m q ℂ) :
    frobeniusNorm Zᴴ = frobeniusNorm Z := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_conjTranspose Z

/-- Entrywise sum-of-squares formula for `frobeniusNorm Z ^ 2`. -/
theorem frobeniusNorm_sq {m q : Type*} [Fintype m] [Fintype q] (Z : Matrix m q ℂ) :
    frobeniusNorm Z ^ 2 = ∑ i : m, ∑ j : q, ‖Z i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hdef : frobeniusNorm Z = (∑ i : m, ∑ j : q, ‖Z i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Matrix.frobenius_norm_def Z
  have hnn : 0 ≤ ∑ i : m, ∑ j : q, ‖Z i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg (Z i j)) 2
  rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Exact complex Gram trace identity: `(Z * Zᴴ).trace = (frobeniusNorm Z ^ 2 : ℂ)`. -/
theorem trace_mul_conjTranspose_eq_frobeniusNorm_sq {m q : Type*} [Fintype m] [Fintype q]
    (Z : Matrix m q ℂ) : (Z * Zᴴ).trace = (frobeniusNorm Z ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, frobeniusNorm_sq, Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Real-part Gram trace identity: `frobeniusNorm Z ^ 2 = (Z * Zᴴ).trace.re`. -/
theorem frobeniusNorm_sq_eq_re_trace_mul_conjTranspose {m q : Type*} [Fintype m] [Fintype q]
    (Z : Matrix m q ℂ) : frobeniusNorm Z ^ 2 = (Z * Zᴴ).trace.re := by
  rw [trace_mul_conjTranspose_eq_frobeniusNorm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Trace-norm Gram identity: `(Z * Zᴴ).traceNorm = frobeniusNorm Z ^ 2`. -/
theorem traceNorm_mul_conjTranspose_eq_frobeniusNorm_sq {m q : Type*} [Fintype m] [Fintype q]
    (Z : Matrix m q ℂ) : (Z * Zᴴ).traceNorm = frobeniusNorm Z ^ 2 := by
  have hpsd : (Z * Zᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  rw [hpsd.traceNorm_eq_re_trace, RCLike.re_to_complex,
    frobeniusNorm_sq_eq_re_trace_mul_conjTranspose]

/-- Normalizing a nonzero rectangular matrix `Z` by `(frobeniusNorm Z : ℂ)⁻¹` yields unit
Frobenius norm. -/
theorem frobeniusNorm_inv_smul_self {m q : Type*} [Fintype m] [Fintype q] {Z : Matrix m q ℂ}
    (hZ : Z ≠ 0) : frobeniusNorm ((frobeniusNorm Z : ℂ)⁻¹ • Z) = 1 := by
  have hpos : 0 < frobeniusNorm Z := frobeniusNorm_pos_iff_ne_zero.mpr hZ
  rw [frobeniusNorm_smul, norm_inv, Complex.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

/-- The Gram density matrix `Z' * Z'ᴴ` of `Z' = (frobeniusNorm Z : ℂ)⁻¹ • Z` for `Z ≠ 0` has unit
trace norm and unit complex trace. -/
theorem traceNorm_mul_conjTranspose_inv_frobeniusNorm_smul {m q : Type*} [Fintype m] [Fintype q]
    {Z : Matrix m q ℂ} (hZ : Z ≠ 0) :
    (((frobeniusNorm Z : ℂ)⁻¹ • Z) * ((frobeniusNorm Z : ℂ)⁻¹ • Z)ᴴ).traceNorm = 1 ∧
      (((frobeniusNorm Z : ℂ)⁻¹ • Z) * ((frobeniusNorm Z : ℂ)⁻¹ • Z)ᴴ).trace = 1 := by
  rw [traceNorm_mul_conjTranspose_eq_frobeniusNorm_sq,
    trace_mul_conjTranspose_eq_frobeniusNorm_sq, frobeniusNorm_inv_smul_self hZ]
  simp

/-- Left unitary invariance of `frobeniusNorm`. -/
@[simp, grind =]
theorem frobeniusNorm_unitary_mul {m q : Type*} [Fintype m] [DecidableEq m] [Fintype q]
    (U : Matrix.unitaryGroup m ℂ) (Z : Matrix m q ℂ) :
    frobeniusNorm ((U : Matrix m m ℂ) * Z) = frobeniusNorm Z := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_sq_eq_re_trace_mul_conjTranspose,
    frobeniusNorm_sq_eq_re_trace_mul_conjTranspose]
  have htr : ((U : Matrix m m ℂ) * Z * ((U : Matrix m m ℂ) * Z)ᴴ).trace = (Z * Zᴴ).trace := by
    calc ((U : Matrix m m ℂ) * Z * ((U : Matrix m m ℂ) * Z)ᴴ).trace
        = ((U : Matrix m m ℂ) * (Z * Zᴴ * (U : Matrix m m ℂ)ᴴ)).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Z * Zᴴ * ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ))).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Z * Zᴴ).trace := by
            rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2, Matrix.mul_one]
  rw [htr]

/-- Right unitary invariance of `frobeniusNorm`. -/
@[simp, grind =]
theorem frobeniusNorm_mul_unitary {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q]
    (Z : Matrix m q ℂ) (V : Matrix.unitaryGroup q ℂ) :
    frobeniusNorm (Z * (V : Matrix q q ℂ)) = frobeniusNorm Z := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_sq_eq_re_trace_mul_conjTranspose,
    frobeniusNorm_sq_eq_re_trace_mul_conjTranspose]
  have hmul : Z * (V : Matrix q q ℂ) * (Z * (V : Matrix q q ℂ))ᴴ = Z * Zᴴ := by
    calc Z * (V : Matrix q q ℂ) * (Z * (V : Matrix q q ℂ))ᴴ
        = Z * ((V : Matrix q q ℂ) * (V : Matrix q q ℂ)ᴴ) * Zᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Z * Zᴴ := by
            rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2, Matrix.mul_one]
  rw [hmul]

/-- The Frobenius norm coincides with the Schatten `2`-norm `Z.schattenNorm 2`. -/
theorem frobeniusNorm_eq_schattenNorm_two {m q : Type*} [Fintype m] [Fintype q] [DecidableEq q]
    (Z : Matrix m q ℂ) : frobeniusNorm Z = Z.schattenNorm 2 := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg Z) (Matrix.schattenNorm_nonneg 2 Z)).mp ?_
  rw [frobeniusNorm_sq_eq_re_trace_mul_conjTranspose,
    Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.trace_mul_comm,
    RCLike.re_to_complex]

/-- The squared Frobenius norm equals the sum of squared singular values of `Z.toEuclideanLin`. -/
theorem frobeniusNorm_sq_eq_sum_singularValues_sq {m q : Type*} [Fintype m] [Fintype q]
    [DecidableEq q] (Z : Matrix m q ℂ) :
    frobeniusNorm Z ^ 2 =
      ∑ j : Fin (Fintype.card q), (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  rw [frobeniusNorm_eq_schattenNorm_two, Matrix.schattenNorm_two_sq]

/-- `Fin`-indexed specialization of `frobeniusNorm_sq_eq_sum_singularValues_sq`. -/
theorem frobeniusNorm_sq_eq_sum_singularValues_sq_fin {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    frobeniusNorm Z ^ 2 = ∑ j : Fin q, (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_singularValues_sq]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin q)) _ _ fun j ↦ rfl

end FrobeniusNorm

/-! ### 3. Tolerance-Truncated SVD Column Compression and Eckart–Young–Mirsky -/

section TruncatedSVD

private lemma singularValues_eq_zero_of_min_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {j : ℕ}
    (hj : min m q ≤ j) : (Matrix.toEuclideanLin Z).singularValues j = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin Z]
  have hrank : Z.rank ≤ min m q :=
    le_min (by simpa using Z.rank_le_card_height) (by simpa using Z.rank_le_card_width)
  exact hrank.trans hj

/-- Squared singular-value tail energy `∑_{j = r}^{q - 1} σⱼ(Z)²` discarded when truncating an
`m × q` complex matrix `Z` to rank `r`. -/
def svdTailEnergy {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico r q, (Matrix.toEuclideanLin Z).singularValues j ^ 2

/-- Definitional expansion of `svdTailEnergy`. -/
theorem svdTailEnergy_def {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    svdTailEnergy Z r = ∑ j ∈ Finset.Ico r q, (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  rfl

/-- The singular-value tail energy is always nonnegative. -/
theorem svdTailEnergy_nonneg {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    0 ≤ svdTailEnergy Z r :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When `q ≤ r`, the singular-value tail energy vanishes. -/
theorem svdTailEnergy_of_ge {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {r : ℕ} (hr : q ≤ r) :
    svdTailEnergy Z r = 0 := by
  rw [svdTailEnergy_def, Finset.Ico_eq_empty_of_le hr, Finset.sum_empty]

/-- When `min m q ≤ r`, all singular values at indices `j ≥ r` vanish and `svdTailEnergy Z r = 0`.
-/
theorem svdTailEnergy_of_min_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {r : ℕ}
    (hr : min m q ≤ r) : svdTailEnergy Z r = 0 := by
  rw [svdTailEnergy_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [singularValues_eq_zero_of_min_le Z (hr.trans (Finset.mem_Ico.mp hj).1), sq, mul_zero]

/-- At `r = 0`, `svdTailEnergy Z 0` equals the full squared Frobenius norm `frobeniusNorm Z ^ 2`. -/
@[simp, grind =]
theorem svdTailEnergy_zero_right {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    svdTailEnergy Z 0 = frobeniusNorm Z ^ 2 := by
  rw [svdTailEnergy_def, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range,
    frobeniusNorm_sq_eq_sum_singularValues_sq_fin]

/-- Increasing the truncation rank decreases `svdTailEnergy`. -/
theorem antitone_svdTailEnergy {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    Antitone (svdTailEnergy Z) := by
  intro r₁ r₂ hr
  rw [svdTailEnergy_def, svdTailEnergy_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hr)
    fun _ _ _ ↦ sq_nonneg _

private lemma svdTailEnergy_eq_sum_Ico_min {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    svdTailEnergy Z r =
      ∑ j ∈ Finset.Ico r (min m q), (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  rw [svdTailEnergy_def]
  symm
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_right m q)) fun j hj hnot ↦ ?_
  have hge : min m q ≤ j := by
    have hj1 := (Finset.mem_Ico.mp hj).1
    by_contra hlt
    exact hnot (Finset.mem_Ico.mpr ⟨hj1, Nat.lt_of_not_le hlt⟩)
  rw [singularValues_eq_zero_of_min_le Z hge, sq, mul_zero]

private lemma exists_svdTailEnergy_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {tol₂ : ℝ}
    (htol : 0 ≤ tol₂) : ∃ r : ℕ, svdTailEnergy Z r ≤ tol₂ :=
  ⟨q, by rw [svdTailEnergy_of_ge Z le_rfl]; exact htol⟩

/-- Minimal truncation rank `r ≤ q` satisfying `svdTailEnergy Z r ≤ tol₂` when `0 ≤ tol₂`,
totalized to `q` when `tol₂ < 0`. -/
def truncSvdRank {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) : ℕ :=
  let := Classical.propDecidable
  if h : 0 ≤ tol₂ then @Nat.find _ (Classical.decPred _) (exists_svdTailEnergy_le Z h) else q

/-- The tolerance-truncated SVD rank never exceeds the column count `q`. -/
theorem truncSvdRank_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    truncSvdRank Z tol₂ ≤ q := by
  unfold truncSvdRank
  split_ifs with h
  · exact @Nat.find_min' _ (Classical.decPred _) (exists_svdTailEnergy_le Z h) q
      (by rw [svdTailEnergy_of_ge Z le_rfl]; exact h)
  · exact le_rfl

/-- For `0 ≤ tol₂`, `truncSvdRank Z tol₂` never exceeds `min m q`. -/
theorem truncSvdRank_le_min {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {tol₂ : ℝ}
    (htol : 0 ≤ tol₂) : truncSvdRank Z tol₂ ≤ min m q := by
  unfold truncSvdRank
  rw [dite_eq_left htol]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_svdTailEnergy_le Z htol) (min m q)
    (by rw [svdTailEnergy_of_min_le Z le_rfl]; exact htol)

/-- For `0 ≤ tol₂`, the tail singular-value energy at `truncSvdRank Z tol₂` is at most `tol₂`. -/
theorem svdTailEnergy_truncSvdRank_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {tol₂ : ℝ}
    (htol : 0 ≤ tol₂) : svdTailEnergy Z (truncSvdRank Z tol₂) ≤ tol₂ := by
  unfold truncSvdRank
  rw [dite_eq_left htol]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_svdTailEnergy_le Z htol)

/-- Minimality of `truncSvdRank`: for `0 ≤ tol₂` and every `r < truncSvdRank Z tol₂`, the discarded
tail energy strictly exceeds `tol₂`. -/
theorem lt_svdTailEnergy_of_lt_truncSvdRank {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {tol₂ : ℝ}
    (htol : 0 ≤ tol₂) {r : ℕ} (hr : r < truncSvdRank Z tol₂) :
    tol₂ < svdTailEnergy Z r := by
  unfold truncSvdRank at hr
  rw [dite_eq_left htol] at hr
  exact not_le.mp (@Nat.find_min _ (Classical.decPred _) (exists_svdTailEnergy_le Z htol) r hr)

/-- Exact threshold characterization of `truncSvdRank` for nonnegative tolerances. -/
theorem truncSvdRank_le_iff {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {tol₂ : ℝ}
    (htol : 0 ≤ tol₂) {r : ℕ} :
    truncSvdRank Z tol₂ ≤ r ↔ svdTailEnergy Z r ≤ tol₂ := by
  refine ⟨fun hr ↦ (antitone_svdTailEnergy Z hr).trans (svdTailEnergy_truncSvdRank_le Z htol),
    fun hr ↦ ?_⟩
  unfold truncSvdRank
  rw [dite_eq_left htol]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_svdTailEnergy_le Z htol) r hr

/-- Canonical left unitary factor `U ∈ U(m)` chosen from `Matrix.exists_unitary_full_svd Z`. -/
def svdLeftUnitary {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    Matrix.unitaryGroup (Fin m) ℂ :=
  (Matrix.exists_unitary_full_svd Z).choose

/-- Canonical right unitary factor `V ∈ U(q)` chosen from `Matrix.exists_unitary_full_svd Z`. -/
def svdRightUnitary {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    Matrix.unitaryGroup (Fin q) ℂ :=
  (Matrix.exists_unitary_full_svd Z).choose_spec.choose

/-- `(svdLeftUnitary Z, (toEuclideanLin Z).singularValues, svdRightUnitary Z)` forms a full unitary
singular value decomposition of `Z`. -/
theorem isUnitaryFullSVD_svdUnitary {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    Matrix.IsUnitaryFullSVD Z (svdLeftUnitary Z)
      (fun i : Fin (min m q) ↦ (Matrix.toEuclideanLin Z).singularValues i) (svdRightUnitary Z) := by
  obtain ⟨σ, hSVD, hσ⟩ := (Matrix.exists_unitary_full_svd Z).choose_spec.choose_spec
  have hfun : σ = fun i : Fin (min m q) ↦ (Matrix.toEuclideanLin Z).singularValues i := funext hσ
  exact hfun ▸ hSVD

private lemma svd_decomp_eq {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) :
    Z = (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
      Matrix.rectDiagMatrix
        (fun i : Fin (min m q) ↦ ((Matrix.toEuclideanLin Z).singularValues i : ℂ)) *
      (svdRightUnitary Z : Matrix (Fin q) (Fin q) ℂ)ᴴ :=
  ((Matrix.isUnitaryFullSVD_def Z _ _ _).mp (isUnitaryFullSVD_svdUnitary Z)).2.2

/-- Full-size best rank-`r` Frobenius approximant `U * Σ_r * Vᴴ ∈ ℂ^{m × q}` obtained by zeroing
all singular values at `0`-based indices `j ≥ r`. -/
def bestRankApprox {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    Matrix (Fin m) (Fin q) ℂ :=
  (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
    Matrix.rectDiagMatrix
      (fun i : Fin (min m q) ↦
        if (i : ℕ) < r then ((Matrix.toEuclideanLin Z).singularValues i : ℂ) else 0) *
    (svdRightUnitary Z : Matrix (Fin q) (Fin q) ℂ)ᴴ

/-- Definitional expansion of `bestRankApprox`. -/
theorem bestRankApprox_def {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    bestRankApprox Z r =
      (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.rectDiagMatrix
          (fun i : Fin (min m q) ↦
            if (i : ℕ) < r then ((Matrix.toEuclideanLin Z).singularValues i : ℂ) else 0) *
        (svdRightUnitary Z : Matrix (Fin q) (Fin q) ℂ)ᴴ := by
  rfl

private lemma rank_rectDiagMatrix_trunc_le {m q : ℕ} (d : Fin (min m q) → ℂ) (r : ℕ) :
    (Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ if (i : ℕ) < r then d i else 0)).rank ≤ r := by
  let S := Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ if (i : ℕ) < r then d i else 0)
  let k := min r m
  let A₁ : Matrix (Fin m) (Fin k) ℂ :=
    Matrix.of fun i t ↦ if (i : ℕ) = (t : ℕ) then 1 else 0
  let A₂ : Matrix (Fin k) (Fin q) ℂ :=
    Matrix.of fun t j ↦ S (Fin.castLE (min_le_right r m) t) j
  have hfact : S = A₁ * A₂ := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hir : (i : ℕ) < r
    · have hik : (i : ℕ) < k := Nat.lt_min.mpr ⟨hir, i.2⟩
      rw [Finset.sum_eq_single ⟨i, hik⟩]
      · simp [A₁, A₂]
      · intro t _ ht
        have hne : (i : ℕ) ≠ (t : ℕ) := fun h ↦ ht (Fin.ext h.symm)
        simp [A₁, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hS0 : S i j = 0 := by
        simp only [S, Matrix.rectDiagMatrix_apply]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · rw [dite_eq_left hij]
          simp [hir]
        · rw [dite_eq_right hij]
      rw [hS0]
      symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have htk : (t : ℕ) < r := lt_of_lt_of_le t.2 (min_le_left r m)
      have hne : (i : ℕ) ≠ (t : ℕ) := fun h ↦ hir (h ▸ htk)
      simp [A₁, hne]
  calc S.rank = (A₁ * A₂).rank := by rw [hfact]
    _ ≤ A₁.rank := Matrix.rank_mul_le_left A₁ A₂
    _ ≤ Fintype.card (Fin k) := A₁.rank_le_card_width
    _ = min r m := Fintype.card_fin k
    _ ≤ r := min_le_left r m

/-- The truncated SVD approximant `bestRankApprox Z r` has rank at most `r`. -/
theorem rank_bestRankApprox_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    (bestRankApprox Z r).rank ≤ r := by
  rw [bestRankApprox_def]
  calc ((svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.rectDiagMatrix
            (fun i : Fin (min m q) ↦
              if (i : ℕ) < r then ((Matrix.toEuclideanLin Z).singularValues i : ℂ) else 0) *
          (svdRightUnitary Z : Matrix (Fin q) (Fin q) ℂ)ᴴ).rank
      ≤ ((svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.rectDiagMatrix
            (fun i : Fin (min m q) ↦
              if (i : ℕ) < r then ((Matrix.toEuclideanLin Z).singularValues i : ℂ) else 0)).rank :=
        Matrix.rank_mul_le_left _ _
    _ ≤ (Matrix.rectDiagMatrix
          (fun i : Fin (min m q) ↦
            if (i : ℕ) < r then ((Matrix.toEuclideanLin Z).singularValues i : ℂ) else 0)).rank :=
        Matrix.rank_mul_le_right _ _
    _ ≤ r := rank_rectDiagMatrix_trunc_le _ r

private lemma frobeniusNorm_rectDiagMatrix_sq {m q : ℕ} (d : Fin (min m q) → ℝ) :
    frobeniusNorm (Matrix.rectDiagMatrix (fun i ↦ (d i : ℂ))) ^ 2 =
      ∑ i : Fin (min m q), d i ^ 2 := by
  rw [frobeniusNorm_sq_eq_re_trace_mul_conjTranspose, Matrix.rectDiagMatrix_mul_conjTranspose,
    Matrix.trace_diagonal, Complex.re_sum]
  have hterm : ∑ i : Fin m,
      (if h : (i : ℕ) < min m q then
        ((d ⟨i, h⟩ : ℂ) * star (d ⟨i, h⟩ : ℂ)) else 0).re =
      ∑ k ∈ Finset.range m, (if h : k < min m q then d ⟨k, h⟩ ^ 2 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · simp [← sq, ← Complex.ofReal_pow]
    · simp
  rw [hterm]
  have hsub : Finset.range (min m q) ⊆ Finset.range m :=
    Finset.range_mono (min_le_left m q)
  rw [← Finset.sum_subset hsub]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.2]
  · intro k _ hk
    have hnot : ¬ k < min m q := by simpa [Finset.mem_range] using hk
    simp [hnot]

/-- The squared Frobenius approximation error `frobeniusNorm (Z - bestRankApprox Z r) ^ 2` equals
`svdTailEnergy Z r`. -/
theorem frobeniusNorm_sub_bestRankApprox_sq {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ) :
    frobeniusNorm (Z - bestRankApprox Z r) ^ 2 = svdTailEnergy Z r := by
  let U := svdLeftUnitary Z
  let V := svdRightUnitary Z
  let σ : Fin (min m q) → ℝ := fun i ↦ (Matrix.toEuclideanLin Z).singularValues i
  let d : Fin (min m q) → ℝ := fun i ↦ if (i : ℕ) < r then 0 else σ i
  have hdiff_diag :
      Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ (σ i : ℂ)) -
        Matrix.rectDiagMatrix
          (fun i : Fin (min m q) ↦ if (i : ℕ) < r then (σ i : ℂ) else 0) =
        Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ (d i : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.rectDiagMatrix_apply, d]
    split_ifs <;> simp
  have hVstar : (V : Matrix (Fin q) (Fin q) ℂ)ᴴ =
      ((star V : Matrix.unitaryGroup (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose]
  have hsub : Z - bestRankApprox Z r =
      (U : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ (d i : ℂ)) *
        ((star V : Matrix.unitaryGroup (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ) := by
    calc Z - bestRankApprox Z r
        = (U : Matrix (Fin m) (Fin m) ℂ) *
            Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ (σ i : ℂ)) *
            (V : Matrix (Fin q) (Fin q) ℂ)ᴴ -
          (U : Matrix (Fin m) (Fin m) ℂ) *
            Matrix.rectDiagMatrix
              (fun i : Fin (min m q) ↦ if (i : ℕ) < r then (σ i : ℂ) else 0) *
            (V : Matrix (Fin q) (Fin q) ℂ)ᴴ :=
          congrArg₂ (· - ·) (svd_decomp_eq Z) (bestRankApprox_def Z r)
      _ = (U : Matrix (Fin m) (Fin m) ℂ) *
            Matrix.rectDiagMatrix (fun i : Fin (min m q) ↦ (d i : ℂ)) *
            ((star V : Matrix.unitaryGroup (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ) := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff_diag, hVstar]
  rw [hsub, frobeniusNorm_mul_unitary, frobeniusNorm_unitary_mul,
    frobeniusNorm_rectDiagMatrix_sq, svdTailEnergy_eq_sum_Ico_min]
  have hd_range : ∑ i : Fin (min m q), d i ^ 2 =
      ∑ k ∈ Finset.range (min m q),
        (if k < r then (0 : ℝ) else (Matrix.toEuclideanLin Z).singularValues k) ^ 2 := by
    dsimp only [d, σ]
    exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ (if k < r then (0 : ℝ) else (Matrix.toEuclideanLin Z).singularValues k) ^ 2)
      (min m q)
  rw [hd_range]
  have hIco : Finset.Ico r (min m q) ⊆ Finset.range (min m q) :=
    fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  rw [← Finset.sum_subset hIco]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hge : ¬ k < r := not_lt.mpr (Finset.mem_Ico.mp hk).1
    simp [hge]
  · intro k hk hnot
    have hk_lt : k < min m q := Finset.mem_range.mp hk
    have hlt : k < r := by
      by_contra hge
      exact hnot (Finset.mem_Ico.mpr ⟨not_lt.mp hge, hk_lt⟩)
    simp [hlt]

/-- **Eckart–Young–Mirsky theorem in Frobenius norm**: for every `m × q` complex matrix `W` with
`W.rank ≤ r`, `frobeniusNorm (Z - bestRankApprox Z r) ≤ frobeniusNorm (Z - W)`. -/
theorem frobeniusNorm_sub_bestRankApprox_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (r : ℕ)
    (W : Matrix (Fin m) (Fin q) ℂ) (hW : W.rank ≤ r) :
    frobeniusNorm (Z - bestRankApprox Z r) ≤ frobeniusNorm (Z - W) := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  have hZW_range : ∑ j : Fin q, (Matrix.toEuclideanLin (Z - W)).singularValues j ^ 2 =
      ∑ i ∈ Finset.range q, (Matrix.toEuclideanLin (Z - W)).singularValues i ^ 2 :=
    Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ (Matrix.toEuclideanLin (Z - W)).singularValues i ^ 2) q
  rw [frobeniusNorm_sub_bestRankApprox_sq, frobeniusNorm_sq_eq_sum_singularValues_sq_fin,
    hZW_range, svdTailEnergy_def, Finset.sum_Ico_eq_sum_range]
  let TZ := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Z)
  let TZW := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Z - W))
  let TW := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)
  have hsum_clm : TZ = TZW + TW := by
    ext1 x
    simp [TZ, TZW, TW, sub_add_cancel]
  have hTW_zero : (TW.singularValue r : ℝ) = 0 := by
    rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
    change (Matrix.toEuclideanLin W).singularValues r = 0
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin W]
    exact hW
  have hpt (i : ℕ) :
      (Matrix.toEuclideanLin Z).singularValues (r + i) ^ 2 ≤
        (Matrix.toEuclideanLin (Z - W)).singularValues i ^ 2 := by
    have hle_nn := ContinuousLinearMap.singularValue_add_index_le TZW TW i r
    rw [← hsum_clm, add_comm i r] at hle_nn
    have hle_real : (TZ.singularValue (r + i) : ℝ) ≤
        (TZW.singularValue i : ℝ) + (TW.singularValue r : ℝ) := by
      exact_mod_cast hle_nn
    rw [hTW_zero, add_zero, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at hle_real
    exact pow_le_pow_left₀ ((Matrix.toEuclideanLin Z).singularValues_nonneg (r + i)) hle_real 2
  calc ∑ i ∈ Finset.range (q - r), (Matrix.toEuclideanLin Z).singularValues (r + i) ^ 2
      ≤ ∑ i ∈ Finset.range (q - r), (Matrix.toEuclideanLin (Z - W)).singularValues i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ ≤ ∑ i ∈ Finset.range q, (Matrix.toEuclideanLin (Z - W)).singularValues i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le q r))
          fun _ _ _ ↦ sq_nonneg _

/-- Column-compressed thin SVD factor `colCompressSVD Z tol₂ ∈ ℂ^{m × truncSvdRank Z tol₂}`
retaining the leading `truncSvdRank Z tol₂` left singular columns of `Z` scaled by their singular
values. -/
def colCompressSVD {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    Matrix (Fin m) (Fin (truncSvdRank Z tol₂)) ℂ :=
  (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
    Matrix.rectDiagMatrix
      (fun k : Fin (min m (truncSvdRank Z tol₂)) ↦
        ((Matrix.toEuclideanLin Z).singularValues k : ℂ))

/-- Definitional expansion of `colCompressSVD`. -/
theorem colCompressSVD_def {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    colCompressSVD Z tol₂ =
      (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.rectDiagMatrix
          (fun k : Fin (min m (truncSvdRank Z tol₂)) ↦
            ((Matrix.toEuclideanLin Z).singularValues k : ℂ)) := by
  rfl

/-- Explicit entrywise column-scaling formula for `colCompressSVD Z tol₂`. -/
theorem colCompressSVD_apply {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ)
    (i : Fin m) (j : Fin (truncSvdRank Z tol₂)) :
    colCompressSVD Z tol₂ i j =
      if hj : (j : ℕ) < min m q then
        (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) i ⟨j, (Nat.lt_min.mp hj).1⟩ *
          ((Matrix.toEuclideanLin Z).singularValues j : ℂ)
      else 0 := by
  have hrq : (j : ℕ) < q := lt_of_lt_of_le j.2 (truncSvdRank_le Z tol₂)
  rw [colCompressSVD_def, Matrix.mul_apply]
  by_cases hj : (j : ℕ) < min m q
  · have hjm : (j : ℕ) < m := (Nat.lt_min.mp hj).1
    rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hjm⟩]
    · simp [Matrix.rectDiagMatrix_apply]
    · intro t _ ht
      have hne : (t : ℕ) ≠ (j : ℕ) := fun h ↦ ht (Fin.ext h)
      simp [Matrix.rectDiagMatrix_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hjm : ¬ (j : ℕ) < m := fun hm ↦ hj (Nat.lt_min.mpr ⟨hm, hrq⟩)
    have hne : (t : ℕ) ≠ (j : ℕ) := fun h ↦ hjm (h ▸ t.2)
    simp [Matrix.rectDiagMatrix_apply, hne]

/-- The rank of `colCompressSVD Z tol₂` is at most `truncSvdRank Z tol₂`. -/
theorem rank_colCompressSVD_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    (colCompressSVD Z tol₂).rank ≤ truncSvdRank Z tol₂ := by
  simpa using (colCompressSVD Z tol₂).rank_le_card_width

/-- Left Gram equivalence between thin column compression and full-size truncated SVD:
`colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ = bestRankApprox Z r * (bestRankApprox Z r)ᴴ`
for `r = truncSvdRank Z tol₂`. -/
theorem colCompressSVD_mul_conjTranspose {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ =
      bestRankApprox Z (truncSvdRank Z tol₂) * (bestRankApprox Z (truncSvdRank Z tol₂))ᴴ := by
  set r := truncSvdRank Z tol₂
  have hrq : r ≤ q := truncSvdRank_le Z tol₂
  let U := (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ)
  let V := (svdRightUnitary Z : Matrix (Fin q) (Fin q) ℂ)
  let C := Matrix.rectDiagMatrix
    (fun k : Fin (min m r) ↦ ((Matrix.toEuclideanLin Z).singularValues k : ℂ))
  let Sr := Matrix.rectDiagMatrix
    (fun k : Fin (min m q) ↦
      if (k : ℕ) < r then ((Matrix.toEuclideanLin Z).singularValues k : ℂ) else 0)
  have hVV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem (svdRightUnitary Z).2]
  have hbest : bestRankApprox Z r * (bestRankApprox Z r)ᴴ = U * (Sr * Srᴴ) * Uᴴ := by
    calc (U * Sr * Vᴴ) * (U * Sr * Vᴴ)ᴴ
        = U * Sr * (Vᴴ * V) * Srᴴ * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = U * (Sr * Srᴴ) * Uᴴ := by
            rw [hVV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hcol : colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ = U * (C * Cᴴ) * Uᴴ := by
    change (U * C) * (U * C)ᴴ = U * (C * Cᴴ) * Uᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hcol, hbest]
  suffices hCC : C * Cᴴ = Sr * Srᴴ by rw [hCC]
  rw [Matrix.rectDiagMatrix_mul_conjTranspose, Matrix.rectDiagMatrix_mul_conjTranspose]
  congr 1
  funext i
  by_cases hir : (i : ℕ) < r
  · have hmin_r : (i : ℕ) < min m r := Nat.lt_min.mpr ⟨i.2, hir⟩
    have hmin_q : (i : ℕ) < min m q := Nat.lt_min.mpr ⟨i.2, lt_of_lt_of_le hir hrq⟩
    simp [hmin_r, hmin_q, hir]
  · have hmin_r : ¬ (i : ℕ) < min m r := fun h ↦ hir (Nat.lt_min.mp h).2
    by_cases hmin_q : (i : ℕ) < min m q
    · simp [hmin_r, hmin_q, hir]
    · simp [hmin_r, hmin_q]

/-- The thin column-compressed factor `colCompressSVD Z tol₂` has the same Frobenius norm as the
full-size truncated SVD `bestRankApprox Z (truncSvdRank Z tol₂)`. -/
theorem frobeniusNorm_colCompressSVD {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    frobeniusNorm (colCompressSVD Z tol₂) =
      frobeniusNorm (bestRankApprox Z (truncSvdRank Z tol₂)) := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_sq_eq_re_trace_mul_conjTranspose,
    frobeniusNorm_sq_eq_re_trace_mul_conjTranspose, colCompressSVD_mul_conjTranspose]

private lemma sub_colCompressSVD_gram_eq {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ =
      (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal
          (fun i : Fin m ↦
            if (i : ℕ) < min m q ∧ ¬ (i : ℕ) < truncSvdRank Z tol₂ then
              (((Matrix.toEuclideanLin Z).singularValues i ^ 2 : ℝ) : ℂ)
            else 0) *
        (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  set r := truncSvdRank Z tol₂
  have hrq : r ≤ q := truncSvdRank_le Z tol₂
  let U := (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ)
  let V := (svdRightUnitary Z : Matrix (Fin q) (Fin q) ℂ)
  let S := Matrix.rectDiagMatrix
    (fun k : Fin (min m q) ↦ ((Matrix.toEuclideanLin Z).singularValues k : ℂ))
  let C := Matrix.rectDiagMatrix
    (fun k : Fin (min m r) ↦ ((Matrix.toEuclideanLin Z).singularValues k : ℂ))
  have hVV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem (svdRightUnitary Z).2]
  have hZZ : Z * Zᴴ = U * (S * Sᴴ) * Uᴴ := by
    calc Z * Zᴴ = (U * S * Vᴴ) * (U * S * Vᴴ)ᴴ := by rw [← svd_decomp_eq Z]
      _ = U * S * (Vᴴ * V) * Sᴴ * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U * (S * Sᴴ) * Uᴴ := by
          rw [hVV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have hCC : colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ = U * (C * Cᴴ) * Uᴴ := by
    change (U * C) * (U * C)ᴴ = U * (C * Cᴴ) * Uᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hZZ, hCC, ← sub_mul, ← mul_sub]
  congr 2
  rw [Matrix.rectDiagMatrix_mul_conjTranspose, Matrix.rectDiagMatrix_mul_conjTranspose]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    by_cases hmq : (i : ℕ) < min m q
    · by_cases hir : (i : ℕ) < truncSvdRank Z tol₂
      · have hmr : (i : ℕ) < min m r := Nat.lt_min.mpr ⟨i.2, hir⟩
        simp [hmq, hir, hmr]
      · have hmr : ¬ (i : ℕ) < min m r := fun h ↦ hir (Nat.lt_min.mp h).2
        simp [hmq, hir, hmr, ← sq, Complex.ofReal_pow]
    · have hmr : ¬ (i : ℕ) < min m r :=
        fun h ↦ hmq (Nat.lt_min.mpr ⟨i.2, lt_of_lt_of_le (Nat.lt_min.mp h).2 hrq⟩)
      simp [hmq, hmr]
  · simp [hij]

/-- The Gram residual `Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ` is positive
semidefinite. -/
theorem posSemidef_sub_colCompressSVD_gram {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    (Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ).PosSemidef := by
  rw [sub_colCompressSVD_gram_eq]
  have hD : (Matrix.diagonal fun i : Fin m ↦
      if (i : ℕ) < min m q ∧ ¬ (i : ℕ) < truncSvdRank Z tol₂ then
        (((Matrix.toEuclideanLin Z).singularValues i ^ 2 : ℝ) : ℂ)
      else 0).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    split_ifs
    · exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
    · exact le_rfl
  exact posSemidef_conj (svdLeftUnitary Z : Matrix (Fin m) (Fin m) ℂ) hD

/-- **Exact column-compression Gram residual identity**: the trace norm of
`Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ` equals
`svdTailEnergy Z (truncSvdRank Z tol₂)`. -/
theorem traceNorm_sub_colCompressSVD_gram {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) (tol₂ : ℝ) :
    (Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ).traceNorm =
      svdTailEnergy Z (truncSvdRank Z tol₂) := by
  set r := truncSvdRank Z tol₂
  let U := svdLeftUnitary Z
  have hUstar : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ =
      ((star U : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose]
  rw [sub_colCompressSVD_gram_eq, hUstar, Matrix.traceNorm_mul_unitary,
    Matrix.traceNorm_unitary_mul, Matrix.traceNorm_diagonal, svdTailEnergy_eq_sum_Ico_min]
  have hterm : ∑ i : Fin m,
      ‖(if (i : ℕ) < min m q ∧ ¬ (i : ℕ) < r then
          (((Matrix.toEuclideanLin Z).singularValues i ^ 2 : ℝ) : ℂ)
        else 0)‖ =
      ∑ k ∈ Finset.range m,
        (if k < min m q ∧ ¬ k < r then (Matrix.toEuclideanLin Z).singularValues k ^ 2 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [Complex.norm_of_nonneg (sq_nonneg _)]
    · simp
  rw [hterm]
  have hsub : Finset.Ico r (min m q) ⊆ Finset.range m :=
    fun k hk ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (min_le_left m q))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h1 : ¬ k < r := not_lt.mpr (Finset.mem_Ico.mp hk).1
    have h2 : k < min m q := (Finset.mem_Ico.mp hk).2
    simp [h1, h2]
  · intro k _ hk
    by_cases hmq : k < min m q
    · have hkr : k < r := by
        by_contra hnot
        exact hk (Finset.mem_Ico.mpr ⟨not_lt.mp hnot, hmq⟩)
      simp [hmq, hkr]
    · simp [hmq]

/-- **Tolerance bound for SVD column compression**: for every `0 ≤ tol₂`,
`(Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ).traceNorm ≤ tol₂`. -/
theorem traceNorm_sub_colCompressSVD_gram_le {m q : ℕ} (Z : Matrix (Fin m) (Fin q) ℂ) {tol₂ : ℝ}
    (htol : 0 ≤ tol₂) :
    (Z * Zᴴ - colCompressSVD Z tol₂ * (colCompressSVD Z tol₂)ᴴ).traceNorm ≤ tol₂ := by
  rw [traceNorm_sub_colCompressSVD_gram]
  exact svdTailEnergy_truncSvdRank_le Z htol

end TruncatedSVD

/-! ### 4. Horizontal Block Concatenation for Low-Rank Lindblad Steps -/

section HorizontalConcatenation

/-- Horizontal block-concatenated low-rank factor
`[V, √(γ₁ τ) L₁ V, …, √(γ_K τ) L_K V] ∈ ℂ^{m × ((K + 1) r)}` indexed along `finProdFinEquiv`. -/
def lreeConcatFactor {m K r : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (V : Matrix (Fin m) (Fin r) ℂ) : Matrix (Fin m) (Fin ((K + 1) * r)) ℂ :=
  Matrix.of fun (i : Fin m) (j : Fin ((K + 1) * r)) ↦
    (Fin.cases (motive := fun _ ↦ Matrix (Fin m) (Fin r) ℂ) V
      (fun k : Fin K ↦ (Real.sqrt (γ k * τ) : ℂ) • (L k * V))
      (finProdFinEquiv.symm j).1) i (finProdFinEquiv.symm j).2

/-- Definitional expansion of `lreeConcatFactor`. -/
theorem lreeConcatFactor_def {m K r : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (V : Matrix (Fin m) (Fin r) ℂ) :
    lreeConcatFactor γ L τ V =
      Matrix.of fun (i : Fin m) (j : Fin ((K + 1) * r)) ↦
        (Fin.cases (motive := fun _ ↦ Matrix (Fin m) (Fin r) ℂ) V
          (fun k : Fin K ↦ (Real.sqrt (γ k * τ) : ℂ) • (L k * V))
          (finProdFinEquiv.symm j).1) i (finProdFinEquiv.symm j).2 := by
  rfl

/-- Entrywise evaluation of `lreeConcatFactor` at `(i, j)`. -/
@[simp, grind =]
theorem lreeConcatFactor_apply {m K r : ℕ} (γ : Fin K → ℝ) (L : Fin K → Matrix (Fin m) (Fin m) ℂ)
    (τ : ℝ) (V : Matrix (Fin m) (Fin r) ℂ) (i : Fin m) (j : Fin ((K + 1) * r)) :
    lreeConcatFactor γ L τ V i j =
      (Fin.cases (motive := fun _ ↦ Matrix (Fin m) (Fin r) ℂ) V
        (fun k : Fin K ↦ (Real.sqrt (γ k * τ) : ℂ) • (L k * V))
        (finProdFinEquiv.symm j).1) i (finProdFinEquiv.symm j).2 := by
  rfl

/-- Evaluation of `lreeConcatFactor` on the leading `V` block `finProdFinEquiv (0, c)`. -/
theorem lreeConcatFactor_apply_zero {m K r : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (V : Matrix (Fin m) (Fin r) ℂ)
    (i : Fin m) (c : Fin r) :
    lreeConcatFactor γ L τ V i (finProdFinEquiv ((0 : Fin (K + 1)), c)) = V i c := by
  rw [lreeConcatFactor_apply, Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `lreeConcatFactor` on the `k`-th jump block `finProdFinEquiv (k.succ, c)`. -/
theorem lreeConcatFactor_apply_succ {m K r : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (V : Matrix (Fin m) (Fin r) ℂ)
    (k : Fin K) (i : Fin m) (c : Fin r) :
    lreeConcatFactor γ L τ V i (finProdFinEquiv (k.succ, c)) =
      (Real.sqrt (γ k * τ) : ℂ) * (L k * V) i c := by
  rw [lreeConcatFactor_apply, Equiv.symm_apply_apply]
  rfl

/-- **Exact Gram identity for horizontal low-rank Kraus concatenation**: when `∀ k, 0 ≤ γ k` and
`0 ≤ τ`, `lreeConcatFactor γ L τ V * (lreeConcatFactor γ L τ V)ᴴ` equals
`V * Vᴴ + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * (V * Vᴴ) * (L k)ᴴ)`. -/
theorem lreeConcatFactor_mul_conjTranspose {m K r : ℕ} (γ : Fin K → ℝ)
    (L : Fin K → Matrix (Fin m) (Fin m) ℂ) (τ : ℝ) (V : Matrix (Fin m) (Fin r) ℂ)
    (hγ : ∀ k, 0 ≤ γ k) (hτ : 0 ≤ τ) :
    lreeConcatFactor γ L τ V * (lreeConcatFactor γ L τ V)ᴴ =
      V * Vᴴ + (τ : ℂ) • ∑ k : Fin K, (γ k : ℂ) • (L k * (V * Vᴴ) * (L k)ᴴ) := by
  let B : Fin (K + 1) → Matrix (Fin m) (Fin r) ℂ :=
    Fin.cases (motive := fun _ ↦ Matrix (Fin m) (Fin r) ℂ) V
      fun k : Fin K ↦ (Real.sqrt (γ k * τ) : ℂ) • (L k * V)
  have hblock_sum :
      lreeConcatFactor γ L τ V * (lreeConcatFactor γ L τ V)ᴴ =
        ∑ b : Fin (K + 1), B b * (B b)ᴴ := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.sum_apply, ← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [lreeConcatFactor_apply, B]
  rw [hblock_sum, Fin.sum_univ_succ]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : Real.sqrt (γ k * τ) * Real.sqrt (γ k * τ) = τ * γ k := by
    rw [← sq, Real.sq_sqrt (mul_nonneg (hγ k) hτ), mul_comm]
  dsimp only [B]
  rw [Fin.cases_succ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_smul, Matrix.mul_assoc]
  congr 1
  exact_mod_cast hsq

end HorizontalConcatenation

/-! ### 5. Concrete `Fin 2` Benchmarks and Hypothesis-Sharpness Witnesses -/

section Benchmarks

/-- Hypothesis-sharpness counterexample for `traceNorm_mul_conjTranspose_le_matrixModulus`: there
exist `2 × 2` complex matrices `B` and `ϱ` (with `ϱ` non-Hermitian) such that
`(B * matrixModulus ϱ * Bᴴ).traceNorm < (B * ϱ * Bᴴ).traceNorm`. -/
theorem exists_gt_traceNorm_mul_conjTranspose_matrixModulus :
    ∃ (B ϱ : Matrix (Fin 2) (Fin 2) ℂ),
      (B * matrixModulus ϱ * Bᴴ).traceNorm < (B * ϱ * Bᴴ).traceNorm := by
  let ϱ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  refine ⟨B, ϱ, ?_⟩
  have hgram : ϱᴴ * ϱ = Matrix.diagonal ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ϱ, Matrix.mul_apply, Fin.sum_univ_two]
  have hproj_psd : (Matrix.diagonal ![0, (1 : ℂ)]).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hproj_sq : Matrix.diagonal ![0, (1 : ℂ)] * Matrix.diagonal ![0, (1 : ℂ)] =
      Matrix.diagonal ![0, (1 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmod : matrixModulus ϱ = Matrix.diagonal ![0, 1] := by
    open scoped Matrix.Norms.L2Operator in
    rw [matrixModulus_def, hgram]
    nth_rw 1 [← hproj_sq]
    exact CFC.sqrt_mul_self _ hproj_psd.nonneg
  have hrhs_mat : B * matrixModulus ϱ * Bᴴ = Matrix.diagonal ![0, 1] := by
    rw [hmod]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hrhs : (B * matrixModulus ϱ * Bᴴ).traceNorm = 1 := by
    rw [hrhs_mat, Matrix.traceNorm_diagonal, Fin.sum_univ_two]
    norm_num
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hS_mem : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hlhs_mat : B * ϱ * Bᴴ * S = Matrix.diagonal ![2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, ϱ, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hlhs : (B * ϱ * Bᴴ).traceNorm = 2 := by
    calc (B * ϱ * Bᴴ).traceNorm
        = (B * ϱ * Bᴴ * (⟨S, hS_mem⟩ : Matrix.unitaryGroup (Fin 2) ℂ)).traceNorm :=
            (Matrix.traceNorm_mul_unitary (B * ϱ * Bᴴ) ⟨S, hS_mem⟩).symm
      _ = (Matrix.diagonal ![(2 : ℂ), 0]).traceNorm := by rw [hlhs_mat]
      _ = 2 := by
          rw [Matrix.traceNorm_diagonal, Fin.sum_univ_two]
          norm_num
  linarith

/-- Non-vacuity witness on `Fin 2`: a rank-`2` complex matrix compressed at tolerance `tol₂ = 1`
achieves genuine rank reduction `truncSvdRank Z 1 = 1 < 2` with exact Gram residual trace norm
equal to `1`. -/
theorem exists_nontrivial_colCompressSVD_fin_two :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      Z.rank = 2 ∧ truncSvdRank Z 1 = 1 ∧
        (Z * Zᴴ - colCompressSVD Z 1 * (colCompressSVD Z 1)ᴴ).traceNorm = 1 := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  have hZZ : Z * Zᴴ = Matrix.diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htn : Z.traceNorm = 3 := by
    rw [Matrix.traceNorm_diagonal, Fin.sum_univ_two]
    norm_num
  have hfn : frobeniusNorm Z ^ 2 = 5 := by
    rw [frobeniusNorm_sq_eq_re_trace_mul_conjTranspose, hZZ, Matrix.trace_diagonal,
      Fin.sum_univ_two]
    norm_num
  have hσ_sum : (Matrix.toEuclideanLin Z).singularValues 0 +
      (Matrix.toEuclideanLin Z).singularValues 1 = 3 := by
    simpa [Fin.sum_univ_two] using (Matrix.traceNorm_eq_sum_singularValues_fin Z).symm.trans htn
  have hσ_sq : (Matrix.toEuclideanLin Z).singularValues 0 ^ 2 +
      (Matrix.toEuclideanLin Z).singularValues 1 ^ 2 = 5 := by
    simpa [Fin.sum_univ_two] using
      (frobeniusNorm_sq_eq_sum_singularValues_sq_fin Z).symm.trans hfn
  have hanti : (Matrix.toEuclideanLin Z).singularValues 1 ≤
      (Matrix.toEuclideanLin Z).singularValues 0 :=
    (Matrix.toEuclideanLin Z).singularValues_antitone (by decide)
  have hσ1 : (Matrix.toEuclideanLin Z).singularValues 1 = 1 := by
    nlinarith
  have htail0 : svdTailEnergy Z 0 = 5 := by
    rw [svdTailEnergy_zero_right, hfn]
  have htail1 : svdTailEnergy Z 1 = 1 := by
    simp [svdTailEnergy_def, hσ1]
  have hrk : truncSvdRank Z 1 = 1 := by
    refine le_antisymm ((truncSvdRank_le_iff Z zero_le_one).mpr (by linarith)) ?_
    by_contra hlt
    have hr0 : truncSvdRank Z 1 = 0 := by omega
    have hle := svdTailEnergy_truncSvdRank_le Z zero_le_one
    rw [hr0, htail0] at hle
    linarith
  refine ⟨Z, ?_, hrk, ?_⟩
  · let Zinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2⁻¹, 1]
    have hmul : Z * Zinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Z, Zinv]
    refine le_antisymm (by simpa using Z.rank_le_card_width) ?_
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := Matrix.rank_one.symm
      _ = (Z * Zinv).rank := by rw [hmul]
      _ ≤ Z.rank := Matrix.rank_mul_le_left Z Zinv
  · rw [traceNorm_sub_colCompressSVD_gram, hrk, htail1]

end Benchmarks

end Papers.arxiv_2408_13601
