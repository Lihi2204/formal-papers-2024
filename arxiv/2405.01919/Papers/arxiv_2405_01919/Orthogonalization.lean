module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Ove Edfors, "Channel
   Orthogonalization in Panel-Based LIS", arXiv:2405.01919 (v1),
   https://arxiv.org/abs/2405.01919v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2405_01919.SystemModel
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Null-Space Channel Orthogonalization and RRTx Frobenius Power Objective

This module formalizes the null-space receive-and-retransmit (RRTx) channel orthogonalization
scheme, the rank and channel-gain solvability conditions ($M \ge 2K$ and
$\beta \ge \lambda_{0,\max}$), the complex Stiefel manifold (`Matrix.semiUnitarySet`)
parameterization of all orthogonalizing RRTx processing matrices, the Frobenius-norm RRTx power
objective simplification, canonical Moore-Penrose pseudoinverse (`Matrix.pinv`) optimality, and
positive-definiteness of the reduced Gram factors $\widecheck{\boldsymbol{G}}_1$ and
$\widecheck{\boldsymbol{G}}_2$ from Juan Vidal Alegría and Ove Edfors, *"Channel
Orthogonalization in Panel-Based LIS"*, `arXiv:2405.01919v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01919.directChannelFromSVD` and
  `Papers.arxiv_2405_01919.directChannelFromSVDRaw`: Repaired SVD convention
  $\boldsymbol{H}_0 = \boldsymbol{U}_0 \begin{bmatrix} \boldsymbol{\Lambda}_0^{1/2} \\ \mathbf{0}
  \end{bmatrix} \boldsymbol{V}_0^{\mathrm{H}}$ and literal convention without conjugate transpose
  on $\boldsymbol{V}_0$.
- `Papers.arxiv_2405_01919.erratum_eq10_eq15_counterexample`: Concrete counterexample ($M = 6$,
  $K = 3$, $\beta = 4$) showing that pairing the un-conjugated SVD convention in Eq. (10) with
  Eq. (15) fails to solve the spatial Gram orthogonality equation.
- `Papers.arxiv_2405_01919.tildeHNull`, `Papers.arxiv_2405_01919.isiCrossZ_tildeHNull_eq_zero`,
  and `Papers.arxiv_2405_01919.isiCrossZ_directChannelFromSVD_eq_zero_iff`: Complete
  characterization of $\boldsymbol{Z} = \boldsymbol{H}_0^{\mathrm{H}} \widetilde{\boldsymbol{H}} =
  \mathbf{0}$.
- `Papers.arxiv_2405_01919.thetaS`, `Papers.arxiv_2405_01919.matrixB`,
  `Papers.arxiv_2405_01919.thetaSU`, `Papers.arxiv_2405_01919.rrtxAggregateChannel_thetaS`,
  `Papers.arxiv_2405_01919.rrtxAggregateChannel_thetaSU`, and
  `Papers.arxiv_2405_01919.exists_mem_semiUnitarySet_matrixB_eq_of_orth_eq`: Cascade inversion
  and complete `Matrix.semiUnitarySet` RRTx processing parameterization.
- `Papers.arxiv_2405_01919.two_mul_le_of_orth_eq_rank`,
  `Papers.arxiv_2405_01919.orderedEigenvalues_le_beta_of_orth_eq`,
  `Papers.arxiv_2405_01919.orth_solvable_iff`, and
  `Papers.arxiv_2405_01919.orth_solvable_iff_of_matrix`: Necessary and sufficient rank and
  eigenvalue conditions ($M \ge 2K$ and $\beta \ge \lambda_{0,\max}$) for arbitrary
  $\boldsymbol{H}_0$ and SVD form.
- `Papers.arxiv_2405_01919.isiChannelMatrix_orth_thetaSU` and
  `Papers.arxiv_2405_01919.mrc_stackedReceivedVector_thetaSU`: End-to-end space-time ISI channel
  orthogonalization and interference-free MRC decoupling.
- `Papers.arxiv_2405_01919.checkH1`, `Papers.arxiv_2405_01919.checkH2`,
  `Papers.arxiv_2405_01919.checkG1`, `Papers.arxiv_2405_01919.checkG2`,
  `Papers.arxiv_2405_01919.pinv_mul_self_of_injective`,
  `Papers.arxiv_2405_01919.frobenius_norm_sq_thetaSU`,
  `Papers.arxiv_2405_01919.frobenius_norm_sq_thetaSU_eq_re_trace_checkG`,
  `Papers.arxiv_2405_01919.frobenius_norm_sq_thetaSU_pinv_le`,
  `Papers.arxiv_2405_01919.checkG1_posDef`, and `Papers.arxiv_2405_01919.checkG2_posDef`:
  RRTx Frobenius power objective reformulation, canonical `Matrix.pinv` optimality, and
  positive-definiteness of the reduced Gram factors.

## Source correspondence

- Section III.B, Eq. (10): `directChannelFromSVD`,
  `directChannelFromSVDRaw`, `directChannelFromSVD_conjTranspose_mul_self`,
  `beta_sub_directChannelFromSVD_gram`, `erratum_eq10_eq15_counterexample`.
- Section III.B, Eq. (11): `tildeHNull`,
  `isiCrossZ_tildeHNull_eq_zero`, `eq_tildeHNull_of_isiCrossZ_eq_zero`,
  `isiCrossZ_directChannelFromSVD_eq_zero_iff`.
- Section III.B, Eq. (12): `thetaS`,
  `rrtxAggregateChannel_thetaS`, `rrtxAggregateChannel_thetaSU`.
- Section III.B, Eq. (13):
  `tildeHNull_conjTranspose_mul_self`, `spatialGramG_tildeHNull`,
  `spatialGramG_tildeHNull_eq_beta_iff`, `spatialGramG_tildeHNull_eq_diagonal_iff`.
- Section III.B, Eq. (14):
  `rank_conjTranspose_mul_self_le_min`, `two_mul_le_of_orth_eq_rank`,
  `exists_mem_semiUnitarySet_matrixB_eq_of_orth_eq`, `two_mul_le_of_orth_eq`.
- Section III.B, Eq. (15): `matrixB`, `thetaSU`,
  `matrixB_conjTranspose_mul_self_eq_V0`, `matrixB_conjTranspose_mul_self`,
  `exists_mem_semiUnitarySet_matrixB_eq_of_orth_eq`, `isiCrossZ_thetaSU_eq_zero`,
  `spatialGramG_thetaSU_eq_beta`, `isiChannelMatrix_orth_thetaSU`,
  `mrc_stackedReceivedVector_thetaSU`.
- Section III.B, Eq. (16):
  `orderedEigenvalues_le_beta_of_orth_eq`, `lambda0_le_beta_of_orth_eq`, `orth_solvable_iff`,
  `orth_solvable_iff_of_matrix`.
- Section IV.A, Eqs. (17)–(19): `checkH1`, `checkH2`, `checkG1`, `checkG2`,
  `thetaS_eq_checkH1_mul`, `thetaSU_eq_checkH1_mul_checkH2`, `frobenius_norm_sq_thetaSU`,
  `frobenius_norm_sq_thetaSU_eq_re_trace_checkG`, `posDef_conjTranspose_mul_self_of_injective`,
  `isUnit_det_conjTranspose_mul_self_of_injective`, `pinv_mul_self_of_injective`,
  `frobenius_norm_sq_mul_leftInv_eq_add`, `frobenius_norm_sq_mul_pinv_le`,
  `frobenius_norm_sq_thetaSU_leftInv_eq_add`, `frobenius_norm_sq_thetaSU_pinv_le`,
  `checkG1_posDef`, `checkG2_posSemidef`, `checkG2_posDef`.

## Formalization Notes

- Section III.B, Eq. (10) writes the SVD of $\boldsymbol{H}_0$ with $\boldsymbol{V}_0$ instead of
  $\boldsymbol{V}_0^{\mathrm{H}}$ while Eq. (15) writes $\boldsymbol{V}_0^{\mathrm{H}}$. The
  counterexample `erratum_eq10_eq15_counterexample` refutes the literal pairing and
  `directChannelFromSVD` implements the repaired convention.
-/

public section

open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

namespace Papers.arxiv_2405_01919

/-! ### Part 1: Core Definitions for Null-Space Orthogonalization & Power Minimization -/

/-- Direct channel matrix $\boldsymbol{H}_0 =
\boldsymbol{U}_0 \begin{bmatrix} \boldsymbol{\Lambda}_0^{1/2} \\ \mathbf{0} \end{bmatrix}
\boldsymbol{V}_0^{\mathrm{H}}$ in the repaired right-singular-vector convention where
$\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0 =
\boldsymbol{V}_0 \boldsymbol{\Lambda}_0 \boldsymbol{V}_0^{\mathrm{H}}$. -/
noncomputable def directChannelFromSVD {M K : ℕ} (U0 : Matrix (Fin M) (Fin M) ℂ)
    (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  U0 * stackVert (sqrtLambda0 lambda0) 0 * V0ᴴ

/-- Definitional unfolding lemma for `directChannelFromSVD`. -/
theorem directChannelFromSVD_def {M K : ℕ} (U0 : Matrix (Fin M) (Fin M) ℂ)
    (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ) :
    directChannelFromSVD U0 lambda0 V0 =
      U0 * stackVert (sqrtLambda0 lambda0) 0 * V0ᴴ := by rfl

/-- Literal Eq. (10) direct channel matrix $\boldsymbol{H}_0 =
\boldsymbol{U}_0 \begin{bmatrix} \boldsymbol{\Lambda}_0^{1/2} \\ \mathbf{0} \end{bmatrix}
\boldsymbol{V}_0$ without conjugate transpose on the right unitary factor. -/
noncomputable def directChannelFromSVDRaw {M K : ℕ} (U0 : Matrix (Fin M) (Fin M) ℂ)
    (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  U0 * stackVert (sqrtLambda0 lambda0) 0 * V0

/-- Definitional unfolding lemma for `directChannelFromSVDRaw`. -/
theorem directChannelFromSVDRaw_def {M K : ℕ} (U0 : Matrix (Fin M) (Fin M) ℂ)
    (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ) :
    directChannelFromSVDRaw U0 lambda0 V0 =
      U0 * stackVert (sqrtLambda0 lambda0) 0 * V0 := by rfl

/-- Null-space aggregate RRTx channel parameterization
$\widetilde{\boldsymbol{H}}(\boldsymbol{B}) =
\boldsymbol{U}_0 \begin{bmatrix} \mathbf{0}_{K \times K} \\ \boldsymbol{B} \end{bmatrix}$
whose columns lie in $\ker(\boldsymbol{H}_0^{\mathrm{H}})$. -/
def tildeHNull {M K : ℕ} (U0 : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  U0 * stackVert 0 B

/-- Definitional unfolding lemma for `tildeHNull`. -/
theorem tildeHNull_def {M K : ℕ} (U0 : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) : tildeHNull U0 B = U0 * stackVert 0 B := by rfl

/-- RRTx baseband processing matrix
$\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B}) =
\boldsymbol{H}_1^{-1} \widetilde{\boldsymbol{H}}(\boldsymbol{B}) \boldsymbol{H}_2^{\dagger}$
realizing the null-space aggregate channel $\widetilde{\boldsymbol{H}}(\boldsymbol{B})$. -/
noncomputable def thetaS {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  H1⁻¹ * tildeHNull U0 B * H2_pinv

/-- Definitional unfolding lemma for `thetaS`. -/
theorem thetaS_def {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ) :
    thetaS H1 U0 H2_pinv B = H1⁻¹ * tildeHNull U0 B * H2_pinv := by rfl

/-- Semi-unitary parameterization of the $(M - K) \times K$ block
$\boldsymbol{B}(\widetilde{\boldsymbol{U}}) =
\widetilde{\boldsymbol{U}} (\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0)^{1/2}
\boldsymbol{V}_0^{\mathrm{H}}$ solving
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$. -/
noncomputable def matrixB {M K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) : Matrix (Fin (M - K)) (Fin K) ℂ :=
  U_tilde * sqrtBetaSubLambda0 beta lambda0 * V0ᴴ

/-- Definitional unfolding lemma for `matrixB`. -/
theorem matrixB_def {M K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) :
    matrixB beta lambda0 V0 U_tilde =
      U_tilde * sqrtBetaSubLambda0 beta lambda0 * V0ᴴ := by rfl

/-- Composite orthogonalizing RRTx processing matrix
$\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}}) =
\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B}(\widetilde{\boldsymbol{U}}))$ parameterized by a
semi-unitary matrix $\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$. -/
noncomputable def thetaSU {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  thetaS H1 U0 H2_pinv (matrixB beta lambda0 V0 U_tilde)

/-- Definitional unfolding lemma for `thetaSU`. -/
theorem thetaSU_def {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) :
    thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde =
      thetaS H1 U0 H2_pinv (matrixB beta lambda0 V0 U_tilde) := by rfl

/-- Reduced left channel factor
$\widecheck{\boldsymbol{H}}_1 = \boldsymbol{H}_1^{-1} \boldsymbol{U}_0
\begin{bmatrix} \mathbf{0}_{K \times (M-K)} \\ \mathbf{I}_{M-K} \end{bmatrix}$ in the RRTx
Frobenius norm objective. -/
noncomputable def checkH1 {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin (M - K)) ℂ :=
  H1⁻¹ * U0 *
    stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ)

/-- Definitional unfolding lemma for `checkH1`. -/
theorem checkH1_def {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ) :
    checkH1 (K := K) H1 U0 =
      H1⁻¹ * U0 *
        stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
          (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ) := by rfl

/-- Reduced right channel factor
$\widecheck{\boldsymbol{H}}_2 =
(\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0)^{1/2} \boldsymbol{V}_0^{\mathrm{H}}
\boldsymbol{H}_2^{\dagger}$ in the RRTx Frobenius norm objective. -/
noncomputable def checkH2 {M K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ) :
    Matrix (Fin K) (Fin M) ℂ :=
  sqrtBetaSubLambda0 beta lambda0 * V0ᴴ * H2_pinv

/-- Definitional unfolding lemma for `checkH2`. -/
theorem checkH2_def {M K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ) :
    checkH2 beta lambda0 V0 H2_pinv =
      sqrtBetaSubLambda0 beta lambda0 * V0ᴴ * H2_pinv := by rfl

/-- Left positive-definite / Hermitian Gram factor
$\widecheck{\boldsymbol{G}}_1 = \widecheck{\boldsymbol{H}}_1^{\mathrm{H}}
\widecheck{\boldsymbol{H}}_1$ of dimension $(M - K) \times (M - K)$. -/
def checkG1 {M K : ℕ} (H1_check : Matrix (Fin M) (Fin (M - K)) ℂ) :
    Matrix (Fin (M - K)) (Fin (M - K)) ℂ :=
  H1_checkᴴ * H1_check

/-- Definitional unfolding lemma for `checkG1`. -/
theorem checkG1_def {M K : ℕ} (H1_check : Matrix (Fin M) (Fin (M - K)) ℂ) :
    checkG1 H1_check = H1_checkᴴ * H1_check := by rfl

/-- $\widecheck{\boldsymbol{G}}_1$ is Hermitian. -/
@[simp]
theorem checkG1_conjTranspose {M K : ℕ} (H1_check : Matrix (Fin M) (Fin (M - K)) ℂ) :
    (checkG1 H1_check)ᴴ = checkG1 H1_check := by
  rw [checkG1_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Right positive-definite / Hermitian Gram factor
$\widecheck{\boldsymbol{G}}_2 = \widecheck{\boldsymbol{H}}_2
\widecheck{\boldsymbol{H}}_2^{\mathrm{H}}$ of dimension $K \times K$. -/
def checkG2 {M K : ℕ} (H2_check : Matrix (Fin K) (Fin M) ℂ) :
    Matrix (Fin K) (Fin K) ℂ :=
  H2_check * H2_checkᴴ

/-- Definitional unfolding lemma for `checkG2`. -/
theorem checkG2_def {M K : ℕ} (H2_check : Matrix (Fin K) (Fin M) ℂ) :
    checkG2 H2_check = H2_check * H2_checkᴴ := by rfl

/-- $\widecheck{\boldsymbol{G}}_2$ is Hermitian. -/
@[simp]
theorem checkG2_conjTranspose {M K : ℕ} (H2_check : Matrix (Fin K) (Fin M) ℂ) :
    (checkG2 H2_check)ᴴ = checkG2 H2_check := by
  rw [checkG2_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-! ### Part 2: Direct Channel SVD Gram Identities and Source Erratum Counterexample -/

private theorem stackVert_sqrtLambda0_conjTranspose_mul_self {M K : ℕ} (hKM : K ≤ M)
    (lambda0 : Fin K → ℝ) (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) :
    (stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ *
      stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ) =
      realDiag lambda0 := by
  rw [stackVert_conjTranspose_mul_stackVert hKM, sqrtLambda0_conjTranspose,
    sqrtLambda0_mul_self lambda0 h_nonneg, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero]

/-- Direct channel Gram matrix eigendecomposition in the standard SVD convention
$\boldsymbol{H}_0 = \boldsymbol{U}_0 \begin{bmatrix} \boldsymbol{\Lambda}_0^{1/2} \\ \mathbf{0}
\end{bmatrix} \boldsymbol{V}_0^{\mathrm{H}}$: when $K \le M$, $\boldsymbol{U}_0$ is unitary, and
$\lambda_{0,i} \ge 0$,
$\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0 =
\boldsymbol{V}_0 \boldsymbol{\Lambda}_0 \boldsymbol{V}_0^{\mathrm{H}}$. -/
theorem directChannelFromSVD_conjTranspose_mul_self {M K : ℕ} (hKM : K ≤ M)
    (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) :
    (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0 =
      V0 * realDiag lambda0 * V0ᴴ := by
  rw [directChannelFromSVD_def]
  have hMid :
      (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ *
        (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ)) =
        realDiag lambda0 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ U0ᴴ U0,
      unitaryGroup_conjTranspose_mul_self hU0, Matrix.mul_one,
      stackVert_sqrtLambda0_conjTranspose_mul_self hKM lambda0 h_nonneg]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    V0 * (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ *
        (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ) * V0ᴴ) =
      V0 * ((U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ *
        (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))) * V0ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = V0 * realDiag lambda0 * V0ᴴ := by rw [hMid]

/-- Direct channel Gram matrix identity in the literal un-conjugated SVD convention
`directChannelFromSVDRaw`. -/
theorem directChannelFromSVDRaw_conjTranspose_mul_self {M K : ℕ} (hKM : K ≤ M)
    (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) :
    (directChannelFromSVDRaw U0 lambda0 V0)ᴴ * directChannelFromSVDRaw U0 lambda0 V0 =
      V0ᴴ * realDiag lambda0 * V0 := by
  have h := directChannelFromSVD_conjTranspose_mul_self hKM U0 lambda0 V0ᴴ hU0 h_nonneg
  simpa [directChannelFromSVD_def, directChannelFromSVDRaw_def] using h

/-- Spectral decomposition of the residual Gram target
$\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0 =
\boldsymbol{V}_0 (\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0) \boldsymbol{V}_0^{\mathrm{H}}$
when $\boldsymbol{U}_0 \in \mathcal{U}(M)$ and $\boldsymbol{V}_0 \in \mathcal{U}(K)$. -/
theorem beta_sub_directChannelFromSVD_gram {M K : ℕ} (hKM : K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) :
    (beta : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) -
      (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0 =
      V0 * ((beta : ℂ) • 1 - realDiag lambda0) * V0ᴴ := by
  rw [directChannelFromSVD_conjTranspose_mul_self hKM U0 lambda0 V0 hU0 h_nonneg,
    Matrix.mul_sub, Matrix.sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Matrix.mul_one, unitaryGroup_mul_conjTranspose_self hV0]

/-- Gram matrix of the semi-unitary parameterized block
$\boldsymbol{B}(\widetilde{\boldsymbol{U}}) =
\widetilde{\boldsymbol{U}} (\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0)^{1/2}
\boldsymbol{V}_0^{\mathrm{H}}$: when $\widetilde{\boldsymbol{U}}$ is semi-unitary and
$\lambda_{0,i} \le \beta$,
$\boldsymbol{B}(\widetilde{\boldsymbol{U}})^{\mathrm{H}}
\boldsymbol{B}(\widetilde{\boldsymbol{U}}) =
\boldsymbol{V}_0 (\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0) \boldsymbol{V}_0^{\mathrm{H}}$. -/
theorem matrixB_conjTranspose_mul_self_eq_V0 {M K : ℕ}
    (beta : ℝ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (h_beta : ∀ i : Fin K, lambda0 i ≤ beta)
    (hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K)) :
    (matrixB beta lambda0 V0 U_tilde)ᴴ * matrixB beta lambda0 V0 U_tilde =
      V0 * ((beta : ℂ) • 1 - realDiag lambda0) * V0ᴴ := by
  rw [matrixB_def]
  have hMid :
      (U_tilde * sqrtBetaSubLambda0 beta lambda0)ᴴ *
        (U_tilde * sqrtBetaSubLambda0 beta lambda0) =
        (beta : ℂ) • 1 - realDiag lambda0 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ U_tildeᴴ U_tilde, Matrix.mem_semiUnitarySet_iff.mp hUt, Matrix.mul_one,
      sqrtBetaSubLambda0_conjTranspose, sqrtBetaSubLambda0_mul_self beta lambda0 h_beta]
  calc
    (U_tilde * sqrtBetaSubLambda0 beta lambda0 * V0ᴴ)ᴴ *
        (U_tilde * sqrtBetaSubLambda0 beta lambda0 * V0ᴴ) =
      V0 * ((U_tilde * sqrtBetaSubLambda0 beta lambda0)ᴴ *
        (U_tilde * sqrtBetaSubLambda0 beta lambda0)) * V0ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = V0 * ((beta : ℂ) • 1 - realDiag lambda0) * V0ᴴ := by rw [hMid]

/-! ### Part 3: Null-Space Parameterization (`tildeHNull`) and Cascade Inversion (`thetaS`) -/

private theorem stackVert_top_conjTranspose_mul_stackVert_bot {M K n₁ n₂ : ℕ} (hKM : K ≤ M)
    (A : Matrix (Fin K) (Fin n₁) ℂ) (B : Matrix (Fin (M - K)) (Fin n₂) ℂ) :
    (stackVert A (0 : Matrix (Fin (M - K)) (Fin n₁) ℂ))ᴴ *
      stackVert (0 : Matrix (Fin K) (Fin n₂) ℂ) B = 0 := by
  rw [stackVert_conjTranspose_mul_stackVert hKM, Matrix.mul_zero, Matrix.conjTranspose_zero,
    Matrix.zero_mul, add_zero]

/-- Selecting $\widetilde{\boldsymbol{H}}(\boldsymbol{B}) =
\boldsymbol{U}_0 \begin{bmatrix} \mathbf{0}_{K \times K} \\ \boldsymbol{B} \end{bmatrix}$
annihilates the inter-slot ISI cross-term matrix
$\boldsymbol{Z} = \boldsymbol{H}_0^{\mathrm{H}} \widetilde{\boldsymbol{H}}(\boldsymbol{B}) =
\mathbf{0}_{K \times K}$ for any $(M - K) \times K$ matrix $\boldsymbol{B}$. -/
theorem isiCrossZ_tildeHNull_eq_zero {M K : ℕ} (hKM : K ≤ M)
    (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    isiCrossZ (directChannelFromSVD U0 lambda0 V0) (tildeHNull U0 B) = 0 := by
  rw [isiCrossZ_def, directChannelFromSVD_def, tildeHNull_def]
  have hMid :
      (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ *
        (U0 * stackVert (0 : Matrix (Fin K) (Fin K) ℂ) B) = 0 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ U0ᴴ U0,
      unitaryGroup_conjTranspose_mul_self hU0, Matrix.mul_one,
      stackVert_top_conjTranspose_mul_stackVert_bot hKM]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hMid,
    Matrix.mul_zero]

/-- Every $M \times K$ matrix $\widetilde{\boldsymbol{H}}$ falling in the null-space of
$\boldsymbol{H}_0^{\mathrm{H}}$ (when $\boldsymbol{H}_0$ has full column rank, i.e.,
$\lambda_{0,i} > 0$) is uniquely of the form
$\widetilde{\boldsymbol{H}}(\boldsymbol{B}) =
\boldsymbol{U}_0 \begin{bmatrix} \mathbf{0}_{K \times K} \\ \boldsymbol{B} \end{bmatrix}$ with
$\boldsymbol{B} = \begin{bmatrix} \mathbf{0} \\ \mathbf{I}_{M-K} \end{bmatrix}^{\mathrm{H}}
\boldsymbol{U}_0^{\mathrm{H}} \widetilde{\boldsymbol{H}}$. -/
theorem eq_tildeHNull_of_isiCrossZ_eq_zero {M K : ℕ} (hKM : K ≤ M)
    (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_pos : ∀ i : Fin K, 0 < lambda0 i)
    (hZ : isiCrossZ (directChannelFromSVD U0 lambda0 V0) H_tilde = 0) :
    H_tilde = tildeHNull U0
      ((stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
        (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ))ᴴ * U0ᴴ * H_tilde) := by
  let C : Matrix (Fin M) (Fin K) ℂ := U0ᴴ * H_tilde
  let C_top : Matrix (Fin K) (Fin K) ℂ :=
    (stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ * C
  let C_bot : Matrix (Fin (M - K)) (Fin K) ℂ :=
    (stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ))ᴴ * C
  have hStack :
      (stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ =
        sqrtLambda0 lambda0 *
          (stackVert (1 : Matrix (Fin K) (Fin K) ℂ)
            (0 : Matrix (Fin (M - K)) (Fin K) ℂ))ᴴ := by
    rw [← stackVert_one_zero_mul (sqrtLambda0 lambda0), Matrix.conjTranspose_mul,
      sqrtLambda0_conjTranspose]
  have hZ' : V0 * (sqrtLambda0 lambda0 * C_top) = 0 := by
    calc
      V0 * (sqrtLambda0 lambda0 * C_top) =
        (U0 * stackVert (sqrtLambda0 lambda0) (0 : Matrix (Fin (M - K)) (Fin K) ℂ) * V0ᴴ)ᴴ *
          H_tilde := by
        dsimp [C_top, C]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hStack,
          Matrix.mul_assoc]
      _ = 0 := by rwa [isiCrossZ_def, directChannelFromSVD_def] at hZ
  have hDiag : sqrtLambda0 lambda0 * C_top = 0 := by
    calc
      sqrtLambda0 lambda0 * C_top = 1 * (sqrtLambda0 lambda0 * C_top) := by rw [Matrix.one_mul]
      _ = (V0ᴴ * V0) * (sqrtLambda0 lambda0 * C_top) := by
        rw [unitaryGroup_conjTranspose_mul_self hV0]
      _ = V0ᴴ * (V0 * (sqrtLambda0 lambda0 * C_top)) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hZ', Matrix.mul_zero]
  have hTop : C_top = 0 := by
    ext i j
    have hEntry := congrFun (congrFun hDiag i) j
    simp only [sqrtLambda0_def, Matrix.diagonal_mul, Matrix.zero_apply] at hEntry
    have hne : (Real.sqrt (lambda0 i) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (h_pos i)
    exact (mul_eq_zero.mp hEntry).resolve_left hne
  have hC : C = stackVert 0 C_bot := by
    calc
      C = stackVert C_top C_bot := (stackVert_top_bot_eq_self hKM C).symm
      _ = stackVert 0 C_bot := by rw [hTop]
  calc
    H_tilde = (U0 * U0ᴴ) * H_tilde := by
      rw [unitaryGroup_mul_conjTranspose_self hU0, Matrix.one_mul]
    _ = U0 * C := by rw [Matrix.mul_assoc]
    _ = U0 * stackVert 0 C_bot := by rw [hC]
    _ = tildeHNull U0
          ((stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
            (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ))ᴴ * U0ᴴ * H_tilde) := by
      simp [tildeHNull_def, C_bot, C, Matrix.mul_assoc]

/-- Complete characterization of the null-space orthogonality condition
$\boldsymbol{Z} = \boldsymbol{H}_0^{\mathrm{H}} \widetilde{\boldsymbol{H}} = \mathbf{0}$ when
$K \le M$ and $\lambda_{0,i} > 0$: $\boldsymbol{Z} = \mathbf{0}$ holds if and only if
$\widetilde{\boldsymbol{H}} = \widetilde{\boldsymbol{H}}(\boldsymbol{B})$ for some
$(M - K) \times K$ matrix $\boldsymbol{B}$. -/
theorem isiCrossZ_directChannelFromSVD_eq_zero_iff {M K : ℕ} (hKM : K ≤ M)
    (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (H_tilde : Matrix (Fin M) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_pos : ∀ i : Fin K, 0 < lambda0 i) :
    isiCrossZ (directChannelFromSVD U0 lambda0 V0) H_tilde = 0 ↔
      ∃ B : Matrix (Fin (M - K)) (Fin K) ℂ, H_tilde = tildeHNull U0 B := by
  constructor
  · intro hZ
    exact ⟨(stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ))ᴴ * U0ᴴ * H_tilde,
      eq_tildeHNull_of_isiCrossZ_eq_zero hKM U0 lambda0 V0 H_tilde hU0 hV0 h_pos hZ⟩
  · rintro ⟨B, rfl⟩
    exact isiCrossZ_tildeHNull_eq_zero hKM U0 lambda0 V0 B hU0

/-- Cascade inversion identity: when $\det(\boldsymbol{H}_1)$ is a unit and
$\boldsymbol{H}_2^{\dagger} \boldsymbol{H}_2 = \mathbf{I}_K$, the RRTx processing matrix
$\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B}) =
\boldsymbol{H}_1^{-1} \widetilde{\boldsymbol{H}}(\boldsymbol{B}) \boldsymbol{H}_2^{\dagger}$
produces the aggregate RRTx channel
$\widetilde{\boldsymbol{H}}(\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B})) =
\widetilde{\boldsymbol{H}}(\boldsymbol{B})$. -/
theorem rrtxAggregateChannel_thetaS {M K : ℕ}
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1) :
    rrtxAggregateChannel H1 (thetaS H1 U0 H2_pinv B) H2 = tildeHNull U0 B := by
  rw [rrtxAggregateChannel_def, thetaS_def]
  calc
    H1 * (H1⁻¹ * tildeHNull U0 B * H2_pinv) * H2 =
      (H1 * H1⁻¹) * tildeHNull U0 B * (H2_pinv * H2) := by
      simp only [Matrix.mul_assoc]
    _ = tildeHNull U0 B := by
      rw [Matrix.mul_nonsing_inv H1 hH1, hH2, Matrix.one_mul, Matrix.mul_one]

/-- Cascade inversion identity for the semi-unitary parameterized RRTx processing matrix
$\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$. -/
theorem rrtxAggregateChannel_thetaSU {M K : ℕ}
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1) :
    rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2 =
      tildeHNull U0 (matrixB beta lambda0 V0 U_tilde) :=
  rrtxAggregateChannel_thetaS H1 U0 H2 H2_pinv (matrixB beta lambda0 V0 U_tilde) hH1 hH2

/-! ### Part 4: Spatial Gram Reduction and Source Erratum Counterexample -/

/-- The Gram matrix of the null-space aggregate channel $\widetilde{\boldsymbol{H}}(\boldsymbol{B})$
equals $\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B}$ when $K \le M$ and
$\boldsymbol{U}_0 \in \mathcal{U}(M)$. -/
theorem tildeHNull_conjTranspose_mul_self {M K : ℕ} (hKM : K ≤ M)
    (U0 : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    (tildeHNull U0 B)ᴴ * tildeHNull U0 B = Bᴴ * B := by
  rw [tildeHNull_def]
  calc
    (U0 * stackVert 0 B)ᴴ * (U0 * stackVert 0 B) =
      (stackVert 0 B)ᴴ * (U0ᴴ * U0) * stackVert 0 B := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (stackVert 0 B)ᴴ * stackVert 0 B := by
      rw [unitaryGroup_conjTranspose_mul_self hU0, Matrix.mul_one]
    _ = Bᴴ * B := by
      rw [stackVert_conjTranspose_mul_stackVert hKM]
      simp

/-- Under the null-space parameterization $\widetilde{\boldsymbol{H}}(\boldsymbol{B})$, the spatial
Gram matrix $\boldsymbol{G}$ simplifies to
$\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0 + \boldsymbol{B}^{\mathrm{H}} \boldsymbol{B}$. -/
theorem spatialGramG_tildeHNull {M K : ℕ} (hKM : K ≤ M)
    (H0 : Matrix (Fin M) (Fin K) ℂ) (U0 : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    spatialGramG H0 (tildeHNull U0 B) = H0ᴴ * H0 + Bᴴ * B := by
  rw [spatialGramG_def, tildeHNull_conjTranspose_mul_self hKM U0 B hU0]

/-- Spatial Gram orthogonality $\boldsymbol{G}(\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B})) =
\beta \mathbf{I}_K$ holds if and only if
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$. -/
theorem spatialGramG_tildeHNull_eq_beta_iff {M K : ℕ} (hKM : K ≤ M)
    (H0 : Matrix (Fin M) (Fin K) ℂ) (U0 : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) (beta : ℝ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    spatialGramG H0 (tildeHNull U0 B) = (beta : ℂ) • 1 ↔
      Bᴴ * B = (beta : ℂ) • 1 - H0ᴴ * H0 := by
  rw [spatialGramG_tildeHNull hKM H0 U0 B hU0, add_comm, ← eq_sub_iff_add_eq]

/-- Relaxed diagonal spatial Gram orthogonality
$\boldsymbol{G}(\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B})) = \mathrm{diag}(\boldsymbol{d})$
holds if and only if
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\mathrm{diag}(\boldsymbol{d}) - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$. -/
theorem spatialGramG_tildeHNull_eq_diagonal_iff {M K : ℕ} (hKM : K ≤ M)
    (H0 : Matrix (Fin M) (Fin K) ℂ) (U0 : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (M - K)) (Fin K) ℂ) (d : Fin K → ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    spatialGramG H0 (tildeHNull U0 B) = Matrix.diagonal d ↔
      Bᴴ * B = Matrix.diagonal d - H0ᴴ * H0 := by
  rw [spatialGramG_tildeHNull hKM H0 U0 B hU0, add_comm, ← eq_sub_iff_add_eq]

/-- Case-1 source erratum counterexample: pairing the literal un-conjugated SVD convention
`directChannelFromSVDRaw` (Eq. (10)) with `matrixB` (Eq. (15)) fails to solve the spatial Gram
orthogonality equation for a non-symmetric unitary right-singular-vector matrix $\boldsymbol{V}_0$
($M = 6$, $K = 3$, $\beta = 4$, $\lambda_0 = (1, 2, 3)$, $\boldsymbol{V}_0$ a $3$-cycle permutation
matrix). -/
theorem erratum_eq10_eq15_counterexample :
    let lambda0 : Fin 3 → ℝ := ![1, 2, 3]
    let U0 : Matrix (Fin 6) (Fin 6) ℂ := 1
    let V0 : Matrix (Fin 3) (Fin 3) ℂ := (finRotate 3).permMatrix ℂ
    let U_tilde : Matrix (Fin (6 - 3)) (Fin 3) ℂ := 1
    U0 ∈ Matrix.unitaryGroup (Fin 6) ℂ ∧
      V0 ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      (∀ i : Fin 3, 0 < lambda0 i) ∧
      (∀ i : Fin 3, lambda0 i < 4) ∧
      U_tilde ∈ Matrix.semiUnitarySet (Fin (6 - 3)) (Fin 3) ∧
      (matrixB 4 lambda0 V0 U_tilde)ᴴ * matrixB 4 lambda0 V0 U_tilde ≠
        (4 : ℂ) • 1 -
          (directChannelFromSVDRaw U0 lambda0 V0)ᴴ * directChannelFromSVDRaw U0 lambda0 V0 ∧
      spatialGramG (directChannelFromSVDRaw U0 lambda0 V0)
        (tildeHNull U0 (matrixB 4 lambda0 V0 U_tilde)) ≠ (4 : ℂ) • 1 := by
  intro lambda0 U0 V0 U_tilde
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin 6) ℂ := one_mem _
  have hV0 : V0 ∈ Matrix.unitaryGroup (Fin 3) ℂ := permMatrix_mem_unitary (finRotate 3)
  have hPos : ∀ i : Fin 3, 0 < lambda0 i := fun i ↦ by fin_cases i <;> norm_num [lambda0]
  have hLt : ∀ i : Fin 3, lambda0 i < 4 := fun i ↦ by fin_cases i <;> norm_num [lambda0]
  have hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin (6 - 3)) (Fin 3) :=
    one_mem_semiUnitarySet (Fin (6 - 3))
  have hSubDiag : ((4 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - realDiag lambda0 =
      realDiag (fun i ↦ 4 - lambda0 i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [realDiag_def]
    · simp [realDiag_def, hij]
  have hBGram : (matrixB 4 lambda0 V0 U_tilde)ᴴ * matrixB 4 lambda0 V0 U_tilde =
      realDiag ((fun i ↦ 4 - lambda0 i) ∘ finRotate 3) := by
    rw [matrixB_conjTranspose_mul_self_eq_V0 4 lambda0 V0 U_tilde (fun i ↦ le_of_lt (hLt i)) hUt,
      hSubDiag, permMatrix_mul_realDiag_mul_conjTranspose]
  have hH0Gram : (directChannelFromSVDRaw U0 lambda0 V0)ᴴ *
      directChannelFromSVDRaw U0 lambda0 V0 =
      realDiag (lambda0 ∘ ⇑((finRotate 3)⁻¹ : Equiv.Perm (Fin 3))) := by
    rw [directChannelFromSVDRaw_conjTranspose_mul_self (by decide : 3 ≤ 6) U0 lambda0 V0 hU0
      (fun i ↦ le_of_lt (hPos i))]
    have hV0_inv : V0ᴴ = (finRotate 3)⁻¹.permMatrix ℂ := Matrix.conjTranspose_permMatrix _
    have hV0_eq : V0 = ((finRotate 3)⁻¹.permMatrix ℂ)ᴴ := by
      rw [← hV0_inv, Matrix.conjTranspose_conjTranspose]
    conv_lhs => rw [hV0_inv, hV0_eq]
    exact permMatrix_mul_realDiag_mul_conjTranspose (finRotate 3)⁻¹ lambda0
  have hRot0 : finRotate 3 0 = 1 := by decide
  have hRotInv0 : ((finRotate 3)⁻¹ : Equiv.Perm (Fin 3)) 0 = 2 := by decide
  have hNeB : (matrixB 4 lambda0 V0 U_tilde)ᴴ * matrixB 4 lambda0 V0 U_tilde ≠
      (4 : ℂ) • 1 -
        (directChannelFromSVDRaw U0 lambda0 V0)ᴴ * directChannelFromSVDRaw U0 lambda0 V0 := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hBGram, hH0Gram] at h00
    simp only [realDiag_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, Function.comp_apply, smul_eq_mul, mul_one, hRot0, hRotInv0,
      lambda0] at h00
    norm_num at h00
  have hNeG : spatialGramG (directChannelFromSVDRaw U0 lambda0 V0)
      (tildeHNull U0 (matrixB 4 lambda0 V0 U_tilde)) ≠ (4 : ℂ) • 1 := by
    intro hEq
    exact hNeB ((spatialGramG_tildeHNull_eq_beta_iff (by decide : 3 ≤ 6) _ U0 _ 4 hU0).mp hEq)
  exact ⟨hU0, hV0, hPos, hLt, hUt, hNeB, hNeG⟩

/-! ### Part 5: Rank and Eigenvalue Conditions ($M \ge 2K$, $\beta \ge \lambda_{0,\max}$) -/

private theorem conjTranspose_mul_self_diag_re {m k : Type*} [Fintype m]
    (C : Matrix m k ℂ) (i : k) :
    ((Cᴴ * C) i i).re = ∑ r : m, Complex.normSq (C r i) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change ((starRingEnd ℂ) (C r i) * C r i).re = Complex.normSq (C r i)
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem conjTranspose_mul_self_diag_re_nonneg {m k : Type*} [Fintype m]
    (C : Matrix m k ℂ) (i : k) :
    0 ≤ ((Cᴴ * C) i i).re := by
  rw [conjTranspose_mul_self_diag_re]
  exact Finset.sum_nonneg fun r _ ↦ Complex.normSq_nonneg (C r i)

/-- Rank upper bound for a Gram matrix $\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B}$:
$\mathrm{rank}(\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B}) \le \min(m, n)$. -/
theorem rank_conjTranspose_mul_self_le_min {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    (Bᴴ * B).rank ≤ min m n := by
  rw [Matrix.rank_conjTranspose_mul_self]
  exact le_min (Matrix.rank_le_height B) (Matrix.rank_le_width B)

/-- General rank-based necessity of $M \ge 2K$ for an arbitrary $M \times K$ channel matrix
$\boldsymbol{H}_0$: if $K \le M$, $\mathrm{rank}(\beta \mathbf{I}_K -
\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0) = K$, and
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$, then $2K \le M$. -/
theorem two_mul_le_of_orth_eq_rank {M K : ℕ} (hKM : K ≤ M) (beta : ℝ)
    (H0 : Matrix (Fin M) (Fin K) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hRank : ((beta : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - H0ᴴ * H0).rank = K)
    (hB : Bᴴ * B = (beta : ℂ) • 1 - H0ᴴ * H0) :
    2 * K ≤ M := by
  have hle : K ≤ M - K := by
    calc K = ((beta : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - H0ᴴ * H0).rank := hRank.symm
      _ = (Bᴴ * B).rank := by rw [hB]
      _ ≤ min (M - K) K := rank_conjTranspose_mul_self_le_min B
      _ ≤ M - K := min_le_left _ _
  omega

private theorem mul_V0_conjTranspose_mul_self_of_orth_eq {M K : ℕ} (hKM : K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i)
    (hB : Bᴴ * B = (beta : ℂ) • 1 -
      (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0) :
    (B * V0)ᴴ * (B * V0) = (beta : ℂ) • 1 - realDiag lambda0 := by
  calc
    (B * V0)ᴴ * (B * V0) = V0ᴴ * (Bᴴ * B) * V0 := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = V0ᴴ * (V0 * ((beta : ℂ) • 1 - realDiag lambda0) * V0ᴴ) * V0 := by
      rw [hB, beta_sub_directChannelFromSVD_gram hKM beta U0 lambda0 V0 hU0 hV0 h_nonneg]
    _ = (V0ᴴ * V0) * ((beta : ℂ) • 1 - realDiag lambda0) * (V0ᴴ * V0) := by
      simp only [Matrix.mul_assoc]
    _ = (beta : ℂ) • 1 - realDiag lambda0 := by
      rw [unitaryGroup_conjTranspose_mul_self hV0, Matrix.one_mul, Matrix.mul_one]

/-- Completeness of the semi-unitary parameterization of $\boldsymbol{B}$: when $K \le M$,
$\boldsymbol{U}_0 \in \mathcal{U}(M)$, $\boldsymbol{V}_0 \in \mathcal{U}(K)$,
$0 \le \lambda_{0,i} < \beta$ for all $i$, and
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$, there exists a semi-unitary
matrix $\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$ such that
$\boldsymbol{B} = \widetilde{\boldsymbol{U}} (\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0)^{1/2}
\boldsymbol{V}_0^{\mathrm{H}}$. -/
theorem exists_mem_semiUnitarySet_matrixB_eq_of_orth_eq {M K : ℕ} (hKM : K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_lt : ∀ i : Fin K, lambda0 i < beta)
    (hB : Bᴴ * B = (beta : ℂ) • 1 -
      (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0) :
    ∃ U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K),
      B = matrixB beta lambda0 V0 U_tilde := by
  let D_inv : Matrix (Fin K) (Fin K) ℂ :=
    realDiag fun i ↦ (Real.sqrt (beta - lambda0 i))⁻¹
  have hD_herm : D_invᴴ = D_inv :=
    realDiag_conjTranspose fun i ↦ (Real.sqrt (beta - lambda0 i))⁻¹
  let W : Matrix (Fin (M - K)) (Fin K) ℂ := B * V0 * D_inv
  have hW : W ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K) := by
    rw [Matrix.mem_semiUnitarySet_iff]
    dsimp [W]
    calc
      (B * V0 * D_inv)ᴴ * (B * V0 * D_inv) =
        D_invᴴ * ((B * V0)ᴴ * (B * V0)) * D_inv := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D_inv * ((beta : ℂ) • 1 - realDiag lambda0) * D_inv := by
        rw [hD_herm,
          mul_V0_conjTranspose_mul_self_of_orth_eq hKM beta U0 lambda0 V0 B hU0 hV0 h_nonneg hB]
      _ = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have hpos : 0 < beta - lambda0 i := sub_pos.mpr (h_lt i)
          have hsq :
              Real.sqrt (beta - lambda0 i) * Real.sqrt (beta - lambda0 i) = beta - lambda0 i :=
            Real.mul_self_sqrt (le_of_lt hpos)
          simp only [D_inv, realDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
            smul_eq_mul, mul_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
          norm_cast
          calc
            (Real.sqrt (beta - lambda0 i))⁻¹ * (beta - lambda0 i) *
                (Real.sqrt (beta - lambda0 i))⁻¹ =
              (Real.sqrt (beta - lambda0 i) * Real.sqrt (beta - lambda0 i))⁻¹ *
                (beta - lambda0 i) := by
              rw [mul_inv]; ring
            _ = 1 := by
              rw [hsq, inv_mul_cancel₀ (ne_of_gt hpos)]
        · simp [D_inv, realDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal, hij]
  have hD_mul : D_inv * sqrtBetaSubLambda0 beta lambda0 = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (beta - lambda0 i) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (sub_pos.mpr (h_lt i))
      simp only [D_inv, realDiag_def, sqrtBetaSubLambda0_def, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      exact_mod_cast inv_mul_cancel₀ hne
    · simp [D_inv, realDiag_def, sqrtBetaSubLambda0_def, hij]
  refine ⟨W, hW, ?_⟩
  rw [matrixB_def]
  calc
    B = B * (V0 * V0ᴴ) := by rw [unitaryGroup_mul_conjTranspose_self hV0, Matrix.mul_one]
    _ = B * V0 * (D_inv * sqrtBetaSubLambda0 beta lambda0) * V0ᴴ := by
      rw [hD_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = W * sqrtBetaSubLambda0 beta lambda0 * V0ᴴ := by simp only [W, Matrix.mul_assoc]

/-- SVD corollary of $M \ge 2K$: when $K \le M$, $\boldsymbol{U}_0 \in \mathcal{U}(M)$,
$\boldsymbol{V}_0 \in \mathcal{U}(K)$, $0 \le \lambda_{0,i} < \beta$ for all $i$, and
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$, then $2K \le M$. -/
theorem two_mul_le_of_orth_eq {M K : ℕ} (hKM : K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_lt : ∀ i : Fin K, lambda0 i < beta)
    (hB : Bᴴ * B = (beta : ℂ) • 1 -
      (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0) :
    2 * K ≤ M := by
  obtain ⟨W, hW, _⟩ := exists_mem_semiUnitarySet_matrixB_eq_of_orth_eq hKM beta U0 lambda0 V0 B
    hU0 hV0 h_nonneg h_lt hB
  have hK : K ≤ M - K := le_of_mem_semiUnitarySet_fin hW
  omega

/-- General necessity of the channel gain threshold $\beta \ge \lambda_{0,i}$ for an arbitrary
$M \times K$ matrix $\boldsymbol{H}_0$: if
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$ has a solution
$\boldsymbol{B}$, then every ordered eigenvalue of $\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$
satisfies $\lambda_{0,i} \le \beta$. -/
theorem orderedEigenvalues_le_beta_of_orth_eq {M K : ℕ} (beta : ℝ)
    (H0 : Matrix (Fin M) (Fin K) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hB : Bᴴ * B = (beta : ℂ) • 1 - H0ᴴ * H0) :
    ∀ i : Fin K, orderedEigenvalues (Matrix.isHermitian_conjTranspose_mul_self H0) i ≤ beta := by
  let hGram := Matrix.isHermitian_conjTranspose_mul_self H0
  let V0 := orderedEigenvectorUnitary hGram
  let lambda0 := orderedEigenvalues hGram
  have hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ := orderedEigenvectorUnitary_mem_unitaryGroup hGram
  have hSpec : H0ᴴ * H0 = V0 * realDiag lambda0 * V0ᴴ := spectral_theorem_antitone hGram
  have hDiag : (B * V0)ᴴ * (B * V0) = (beta : ℂ) • 1 - realDiag lambda0 := by
    calc (B * V0)ᴴ * (B * V0)
      _ = V0ᴴ * (Bᴴ * B) * V0 := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V0ᴴ * ((beta : ℂ) • 1 - V0 * realDiag lambda0 * V0ᴴ) * V0 := by rw [hB, hSpec]
      _ = (beta : ℂ) • (V0ᴴ * V0) - (V0ᴴ * V0) * realDiag lambda0 * (V0ᴴ * V0) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Matrix.mul_one, Matrix.mul_assoc]
      _ = (beta : ℂ) • 1 - realDiag lambda0 := by
        rw [unitaryGroup_conjTranspose_mul_self hV0, Matrix.one_mul, Matrix.mul_one]
  intro i
  have hEntry := congrArg Complex.re (congrFun (congrFun hDiag i) i)
  have hNonneg := conjTranspose_mul_self_diag_re_nonneg (B * V0) i
  rw [hEntry] at hNonneg
  simp only [realDiag_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hNonneg
  linarith

/-- Necessity of the channel gain threshold $\beta \ge \lambda_{0,i}$ in SVD form. -/
theorem lambda0_le_beta_of_orth_eq {M K : ℕ} (hKM : K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i)
    (hB : Bᴴ * B = (beta : ℂ) • 1 -
      (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0) :
    ∀ i : Fin K, lambda0 i ≤ beta := by
  intro i
  have hDiag := mul_V0_conjTranspose_mul_self_of_orth_eq hKM beta U0 lambda0 V0 B hU0 hV0
    h_nonneg hB
  have hEntry := congrArg Complex.re (congrFun (congrFun hDiag i) i)
  have hNonneg := conjTranspose_mul_self_diag_re_nonneg (B * V0) i
  rw [hEntry] at hNonneg
  simp only [realDiag_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.diagonal_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hNonneg
  linarith

/-- The semi-unitary parameterization
$\boldsymbol{B}(\widetilde{\boldsymbol{U}}) =
\widetilde{\boldsymbol{U}} (\beta \mathbf{I}_K - \boldsymbol{\Lambda}_0)^{1/2}
\boldsymbol{V}_0^{\mathrm{H}}$ solves the orthogonality equation
$\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$ whenever $K \le M$,
$\boldsymbol{U}_0 \in \mathcal{U}(M)$, $\boldsymbol{V}_0 \in \mathcal{U}(K)$,
$0 \le \lambda_{0,i} \le \beta$, and $\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$. -/
theorem matrixB_conjTranspose_mul_self {M K : ℕ} (hKM : K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_beta : ∀ i : Fin K, lambda0 i ≤ beta)
    (hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K)) :
    (matrixB beta lambda0 V0 U_tilde)ᴴ * matrixB beta lambda0 V0 U_tilde =
      (beta : ℂ) • 1 -
        (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0 := by
  rw [matrixB_conjTranspose_mul_self_eq_V0 beta lambda0 V0 U_tilde h_beta hUt,
    beta_sub_directChannelFromSVD_gram hKM beta U0 lambda0 V0 hU0 hV0 h_nonneg]

/-- Necessary and sufficient solvability equivalence in SVD form when $2K \le M$: a solution
$\boldsymbol{B}$ to $\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$ exists if and only if
$\lambda_{0,i} \le \beta$ for all $i \in \{1, \dots, K\}$. -/
theorem orth_solvable_iff {M K : ℕ} (h2KM : 2 * K ≤ M)
    (beta : ℝ) (U0 : Matrix (Fin M) (Fin M) ℂ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) :
    (∃ B : Matrix (Fin (M - K)) (Fin K) ℂ,
      Bᴴ * B = (beta : ℂ) • 1 -
        (directChannelFromSVD U0 lambda0 V0)ᴴ * directChannelFromSVD U0 lambda0 V0) ↔
      ∀ i : Fin K, lambda0 i ≤ beta := by
  have hKM : K ≤ M := by omega
  have hKMK : K ≤ M - K := by omega
  constructor
  · rintro ⟨B, hB⟩
    exact lambda0_le_beta_of_orth_eq hKM beta U0 lambda0 V0 B hU0 hV0 h_nonneg hB
  · intro h_beta
    let U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ :=
      stackVert (1 : Matrix (Fin K) (Fin K) ℂ) (0 : Matrix (Fin ((M - K) - K)) (Fin K) ℂ)
    exact ⟨matrixB beta lambda0 V0 U_tilde,
      matrixB_conjTranspose_mul_self hKM beta U0 lambda0 V0 U_tilde hU0 hV0 h_nonneg h_beta
        (stackVert_one_zero_mem_semiUnitarySet hKMK)⟩

/-- General necessary and sufficient solvability equivalence for any $M \times K$ channel matrix
$\boldsymbol{H}_0$ when $2K \le M$: there exists $\boldsymbol{B} \in \mathbb{C}^{(M-K) \times K}$
with $\boldsymbol{B}^{\mathrm{H}} \boldsymbol{B} =
\beta \mathbf{I}_K - \boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$ if and only if every ordered
eigenvalue of $\boldsymbol{H}_0^{\mathrm{H}} \boldsymbol{H}_0$ is at most $\beta$. -/
theorem orth_solvable_iff_of_matrix {M K : ℕ} (h2KM : 2 * K ≤ M)
    (beta : ℝ) (H0 : Matrix (Fin M) (Fin K) ℂ) :
    (∃ B : Matrix (Fin (M - K)) (Fin K) ℂ,
      Bᴴ * B = (beta : ℂ) • 1 - H0ᴴ * H0) ↔
      ∀ i : Fin K, orderedEigenvalues (Matrix.isHermitian_conjTranspose_mul_self H0) i ≤ beta := by
  constructor
  · rintro ⟨B, hB⟩
    exact orderedEigenvalues_le_beta_of_orth_eq beta H0 B hB
  · intro h_beta
    obtain ⟨U0, V0, hU0, hV0, hNonneg, _, hH0⟩ := exists_complex_svd (by omega : K ≤ M) H0
    have hH0' : H0 = directChannelFromSVD U0
        (orderedEigenvalues (Matrix.isHermitian_conjTranspose_mul_self H0)) V0 := hH0
    rw [hH0']
    exact (orth_solvable_iff h2KM beta U0 _ V0 hU0 hV0 hNonneg).mpr h_beta

/-! ### Part 6: End-to-End Space-Time ISI Channel Orthogonalization -/

/-- For any semi-unitary $\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$, the composite
RRTx processing matrix $\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$ forces the
inter-slot ISI cross-term matrix $\boldsymbol{Z}(\boldsymbol{\Theta}_{\mathrm{s}}
(\widetilde{\boldsymbol{U}}))$ to vanish. -/
theorem isiCrossZ_thetaSU_eq_zero {M K : ℕ} (hKM : K ≤ M)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1) :
    isiCrossZ (directChannelFromSVD U0 lambda0 V0)
      (rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2) = 0 := by
  rw [rrtxAggregateChannel_thetaSU H1 U0 H2 H2_pinv beta lambda0 V0 U_tilde hH1 hH2]
  exact isiCrossZ_tildeHNull_eq_zero hKM U0 lambda0 V0 (matrixB beta lambda0 V0 U_tilde) hU0

/-- For any semi-unitary $\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$, the composite
RRTx processing matrix $\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$ achieves the
scaled-identity spatial Gram matrix
$\boldsymbol{G}(\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})) =
\beta \mathbf{I}_K$. -/
theorem spatialGramG_thetaSU_eq_beta {M K : ℕ} (hKM : K ≤ M)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_beta : ∀ i : Fin K, lambda0 i ≤ beta)
    (hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K)) :
    spatialGramG (directChannelFromSVD U0 lambda0 V0)
      (rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2) =
      (beta : ℂ) • 1 := by
  rw [rrtxAggregateChannel_thetaSU H1 U0 H2 H2_pinv beta lambda0 V0 U_tilde hH1 hH2,
    spatialGramG_tildeHNull_eq_beta_iff hKM _ U0 _ beta hU0]
  exact matrixB_conjTranspose_mul_self hKM beta U0 lambda0 V0 U_tilde hU0 hV0 h_nonneg h_beta hUt

/-- End-to-end space-time ISI channel orthogonalization theorem: when $K \le M$,
$\boldsymbol{U}_0 \in \mathcal{U}(M)$, $\boldsymbol{V}_0 \in \mathcal{U}(K)$,
$\det(\boldsymbol{H}_1)$ is a unit, $\boldsymbol{H}_2^{\dagger} \boldsymbol{H}_2 = \mathbf{I}_K$,
$0 \le \lambda_{0,i} \le \beta$, and $\widetilde{\boldsymbol{U}} \in \mathcal{S}(M - K, K)$,
the RRTx processing matrix $\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$
simultaneously satisfies $\boldsymbol{Z} = \mathbf{0}$, $\boldsymbol{G} = \beta \mathbf{I}_K$, and
$\boldsymbol{\mathcal{H}}^{\mathrm{H}} \boldsymbol{\mathcal{H}} = \beta \mathbf{I}_{TK}$ for
every transmission block length $T$. -/
theorem isiChannelMatrix_orth_thetaSU {T M K : ℕ} (hKM : K ≤ M)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_beta : ∀ i : Fin K, lambda0 i ≤ beta)
    (hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K)) :
    isiCrossZ (directChannelFromSVD U0 lambda0 V0)
        (rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2) = 0 ∧
      spatialGramG (directChannelFromSVD U0 lambda0 V0)
        (rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2) =
        (beta : ℂ) • 1 ∧
      (isiChannelMatrix (T := T) (directChannelFromSVD U0 lambda0 V0)
        (rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2))ᴴ *
        isiChannelMatrix (T := T) (directChannelFromSVD U0 lambda0 V0)
          (rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2) =
        (beta : ℂ) • 1 := by
  have hZ := isiCrossZ_thetaSU_eq_zero hKM H1 U0 H2 H2_pinv beta lambda0 V0 U_tilde hU0 hH1 hH2
  have hG := spatialGramG_thetaSU_eq_beta hKM H1 U0 H2 H2_pinv beta lambda0 V0 U_tilde
    hU0 hV0 hH1 hH2 h_nonneg h_beta hUt
  exact ⟨hZ, hG, isiChannelMatrix_orth_of_spatialGramG_and_isiCrossZ _ _ beta hG hZ⟩

/-- Applying maximum ratio combining (MRC) $\boldsymbol{\mathcal{H}}^{\mathrm{H}}$ to the stacked
received signal vector under the orthogonalizing RRTx matrix
$\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$ decouples all $TK$ space-time symbol
streams into parallel interferenceless AWGN channels with uniform channel gain $\beta$. -/
theorem mrc_stackedReceivedVector_thetaSU {T M K : ℕ} (hKM : K ≤ M)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (s_C : Fin T × Fin K → ℂ) (n_C : Fin (T + 1) × Fin M → ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (hH1 : IsUnit H1.det) (hH2 : H2_pinv * H2 = 1)
    (h_nonneg : ∀ i : Fin K, 0 ≤ lambda0 i) (h_beta : ∀ i : Fin K, lambda0 i ≤ beta)
    (hUt : U_tilde ∈ Matrix.semiUnitarySet (Fin (M - K)) (Fin K)) :
    let H0 := directChannelFromSVD U0 lambda0 V0
    let H_tilde := rrtxAggregateChannel H1 (thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde) H2
    (isiChannelMatrix (T := T) H0 H_tilde)ᴴ.mulVec (stackedReceivedVector H0 H_tilde s_C n_C) =
      (beta : ℂ) • s_C + (isiChannelMatrix (T := T) H0 H_tilde)ᴴ.mulVec n_C := by
  intro H0 H_tilde
  exact mrc_stackedReceivedVector_of_orth H0 H_tilde beta s_C n_C
    (isiChannelMatrix_orth_thetaSU hKM H1 U0 H2 H2_pinv beta lambda0 V0 U_tilde
      hU0 hV0 hH1 hH2 h_nonneg h_beta hUt).2.2

/-! ### Part 7: RRTx Frobenius Power Objective, Moore-Penrose Optimality, and `PosDef` Factors -/

/-- Factorization of $\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B})$ through
$\widecheck{\boldsymbol{H}}_1$:
$\boldsymbol{\Theta}_{\mathrm{s}}(\boldsymbol{B}) =
\widecheck{\boldsymbol{H}}_1 \boldsymbol{B} \boldsymbol{H}_2^{\dagger}$. -/
theorem thetaS_eq_checkH1_mul {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (B : Matrix (Fin (M - K)) (Fin K) ℂ) :
    thetaS H1 U0 H2_pinv B = checkH1 H1 U0 * B * H2_pinv := by
  rw [thetaS_def, tildeHNull_def, checkH1_def, ← stackVert_zero_one_mul B]
  simp only [Matrix.mul_assoc]

/-- Factorization of $\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$ into
$\widecheck{\boldsymbol{H}}_1 \widetilde{\boldsymbol{U}} \widecheck{\boldsymbol{H}}_2$. -/
theorem thetaSU_eq_checkH1_mul_checkH2 {M K : ℕ} (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (H2_pinv : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) :
    thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde =
      checkH1 H1 U0 * U_tilde * checkH2 beta lambda0 V0 H2_pinv := by
  rw [thetaSU_def, thetaS_eq_checkH1_mul, matrixB_def, checkH2_def]
  simp only [Matrix.mul_assoc]

/-- Real squared Frobenius norm of the orthogonalizing RRTx processing matrix
$\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$:
$\|\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})\|_{\mathrm{F}}^2 =
\mathrm{Re}(\mathrm{tr}(\widecheck{\boldsymbol{H}}_1 \widetilde{\boldsymbol{U}}
\widecheck{\boldsymbol{H}}_2 \widecheck{\boldsymbol{H}}_2^{\mathrm{H}}
\widetilde{\boldsymbol{U}}^{\mathrm{H}} \widecheck{\boldsymbol{H}}_1^{\mathrm{H}}))$. -/
theorem frobenius_norm_sq_thetaSU {M K : ℕ}
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ)
    (beta : ℝ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) :
    ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde‖ ^ 2 =
      (Matrix.trace (checkH1 H1 U0 * U_tilde * checkH2 beta lambda0 V0 H2_pinv *
        (checkH2 beta lambda0 V0 H2_pinv)ᴴ * U_tildeᴴ * (checkH1 H1 U0)ᴴ)).re := by
  rw [frobenius_norm_sq_eq_re_trace, thetaSU_eq_checkH1_mul_checkH2, Matrix.trace_mul_comm]
  congr 2
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Real squared Frobenius norm of $\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})$
in terms of $\widecheck{\boldsymbol{G}}_1$ and $\widecheck{\boldsymbol{G}}_2$:
$\|\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})\|_{\mathrm{F}}^2 =
\mathrm{Re}(\mathrm{tr}(\widecheck{\boldsymbol{G}}_1 \widetilde{\boldsymbol{U}}
\widecheck{\boldsymbol{G}}_2 \widetilde{\boldsymbol{U}}^{\mathrm{H}}))$. -/
theorem frobenius_norm_sq_thetaSU_eq_re_trace_checkG {M K : ℕ}
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ)
    (beta : ℝ) (lambda0 : Fin K → ℝ) (V0 : Matrix (Fin K) (Fin K) ℂ)
    (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ) :
    ‖thetaSU H1 U0 H2_pinv beta lambda0 V0 U_tilde‖ ^ 2 =
      (Matrix.trace (checkG1 (checkH1 (K := K) H1 U0) * U_tilde *
        checkG2 (checkH2 beta lambda0 V0 H2_pinv) * U_tildeᴴ)).re := by
  rw [frobenius_norm_sq_thetaSU, Matrix.trace_mul_comm, checkG1_def, checkG2_def]
  congr 2
  simp only [Matrix.mul_assoc]

/-- If $\boldsymbol{H}_2$ has full column rank (`Function.Injective H2.mulVec`), then its Gram
matrix $\boldsymbol{H}_2^{\mathrm{H}} \boldsymbol{H}_2$ is positive-definite. -/
theorem posDef_conjTranspose_mul_self_of_injective {M K : ℕ}
    (H2 : Matrix (Fin M) (Fin K) ℂ) (hH2 : Function.Injective H2.mulVec) :
    (H2ᴴ * H2).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self H2 hH2

/-- If $\boldsymbol{H}_2$ has full column rank (`Function.Injective H2.mulVec`), then
$\det(\boldsymbol{H}_2^{\mathrm{H}} \boldsymbol{H}_2)$ is a unit. -/
theorem isUnit_det_conjTranspose_mul_self_of_injective {M K : ℕ}
    (H2 : Matrix (Fin M) (Fin K) ℂ) (hH2 : Function.Injective H2.mulVec) :
    IsUnit (H2ᴴ * H2).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_self_of_injective H2 hH2).isUnit

/-- When $\boldsymbol{H}_2$ has full column rank, the canonical Moore-Penrose pseudoinverse
$\boldsymbol{H}_2^{\dagger}$ (`Matrix.pinv`) is a valid left inverse of $\boldsymbol{H}_2$:
$\boldsymbol{H}_2^{\dagger} \boldsymbol{H}_2 = \mathbf{I}_K$. -/
theorem pinv_mul_self_of_injective {M K : ℕ}
    (H2 : Matrix (Fin M) (Fin K) ℂ) (hH2 : Function.Injective H2.mulVec) :
    H2.pinv * H2 = 1 := by
  rw [Matrix.pinv_eq_of_mulVec_injective hH2, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_conjTranspose_mul_self_of_injective H2 hH2)]

private theorem pinv_mul_sub_conjTranspose_eq_zero {M K : ℕ}
    (H2 : Matrix (Fin M) (Fin K) ℂ) (L : Matrix (Fin K) (Fin M) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hL : L * H2 = 1) :
    H2.pinv * (L - H2.pinv)ᴴ = 0 := by
  have hDiff : (L - H2.pinv) * H2 = 0 := by
    rw [Matrix.sub_mul, hL, pinv_mul_self_of_injective H2 hH2, sub_self]
  have h1 : H2.pinv * (L - H2.pinv)ᴴ =
      (H2ᴴ * H2)⁻¹ * ((L - H2.pinv) * H2)ᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hH2]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, hDiff, Matrix.conjTranspose_zero, Matrix.mul_zero]

private theorem mul_leftInv_mul_conjTranspose_eq_add {n M K : ℕ}
    (A : Matrix (Fin n) (Fin K) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (L : Matrix (Fin K) (Fin M) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hL : L * H2 = 1) :
    (A * L) * (A * L)ᴴ =
      (A * H2.pinv) * (A * H2.pinv)ᴴ +
        (A * (L - H2.pinv)) * (A * (L - H2.pinv))ᴴ := by
  let P := H2.pinv
  let D := L - P
  have hLD : L = P + D := (add_sub_cancel P L).symm
  have hPD : P * Dᴴ = 0 := pinv_mul_sub_conjTranspose_eq_zero H2 L hH2 hL
  have hDP : D * Pᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hPD
    simpa [Matrix.conjTranspose_mul] using h
  have hLL : L * Lᴴ = P * Pᴴ + D * Dᴴ := by
    rw [hLD, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      hPD, hDP, add_zero, zero_add]
  calc
    (A * L) * (A * L)ᴴ = A * (L * Lᴴ) * Aᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A * (P * Pᴴ + D * Dᴴ) * Aᴴ := by rw [hLL]
    _ = (A * P) * (A * P)ᴴ + (A * D) * (A * D)ᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact Pythagorean Frobenius-norm decomposition for any left inverse $\boldsymbol{L}$ of
$\boldsymbol{H}_2$ ($\boldsymbol{L} \boldsymbol{H}_2 = \mathbf{I}_K$):
$\|\boldsymbol{A} \boldsymbol{L}\|_{\mathrm{F}}^2 =
\|\boldsymbol{A} \boldsymbol{H}_2^{\dagger}\|_{\mathrm{F}}^2 +
\|\boldsymbol{A} (\boldsymbol{L} - \boldsymbol{H}_2^{\dagger})\|_{\mathrm{F}}^2$. -/
theorem frobenius_norm_sq_mul_leftInv_eq_add {n M K : ℕ}
    (A : Matrix (Fin n) (Fin K) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (L : Matrix (Fin K) (Fin M) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hL : L * H2 = 1) :
    ‖A * L‖ ^ 2 =
      ‖A * H2.pinv‖ ^ 2 + ‖A * (L - H2.pinv)‖ ^ 2 := by
  have hTrace : ∀ X : Matrix (Fin n) (Fin M) ℂ, ‖X‖ ^ 2 = (Matrix.trace (X * Xᴴ)).re := fun X ↦ by
    rw [frobenius_norm_sq_eq_re_trace, Matrix.trace_mul_comm]
  rw [hTrace (A * L), hTrace (A * H2.pinv),
    hTrace (A * (L - H2.pinv)),
    mul_leftInv_mul_conjTranspose_eq_add A H2 L hH2 hL, Matrix.trace_add, Complex.add_re]

/-- The canonical Moore-Penrose pseudoinverse $\boldsymbol{H}_2^{\dagger}$ (`Matrix.pinv`)
minimizes $\|\boldsymbol{A} \boldsymbol{L}\|_{\mathrm{F}}^2$ over all left inverses
$\boldsymbol{L}$ of $\boldsymbol{H}_2$. -/
theorem frobenius_norm_sq_mul_pinv_le {n M K : ℕ}
    (A : Matrix (Fin n) (Fin K) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (L : Matrix (Fin K) (Fin M) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hL : L * H2 = 1) :
    ‖A * H2.pinv‖ ^ 2 ≤ ‖A * L‖ ^ 2 := by
  rw [frobenius_norm_sq_mul_leftInv_eq_add A H2 L hH2 hL]
  linarith [sq_nonneg ‖A * (L - H2.pinv)‖]

/-- Exact Pythagorean decomposition of the RRTx Frobenius power objective
$\|\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})\|_{\mathrm{F}}^2$ for any left
inverse $\boldsymbol{L}$ of $\boldsymbol{H}_2$. -/
theorem frobenius_norm_sq_thetaSU_leftInv_eq_add {M K : ℕ}
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (L : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hL : L * H2 = 1) :
    ‖thetaSU H1 U0 L beta lambda0 V0 U_tilde‖ ^ 2 =
      ‖thetaSU H1 U0 H2.pinv beta lambda0 V0 U_tilde‖ ^ 2 +
        ‖thetaSU H1 U0 (L - H2.pinv) beta lambda0 V0 U_tilde‖ ^ 2 := by
  let A : Matrix (Fin M) (Fin K) ℂ :=
    H1⁻¹ * tildeHNull U0 (matrixB beta lambda0 V0 U_tilde)
  simpa [thetaSU_def, thetaS_def, A] using
    frobenius_norm_sq_mul_leftInv_eq_add A H2 L hH2 hL

/-- Selecting the canonical Moore-Penrose pseudoinverse $\boldsymbol{H}_2^{\dagger}$
(`Matrix.pinv`) minimizes the RRTx Frobenius power objective
$\|\boldsymbol{\Theta}_{\mathrm{s}}(\widetilde{\boldsymbol{U}})\|_{\mathrm{F}}^2$ among all left
inverses $\boldsymbol{L}$ of $\boldsymbol{H}_2$. -/
theorem frobenius_norm_sq_thetaSU_pinv_le {M K : ℕ}
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (L : Matrix (Fin K) (Fin M) ℂ) (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (U_tilde : Matrix (Fin (M - K)) (Fin K) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hL : L * H2 = 1) :
    ‖thetaSU H1 U0 H2.pinv beta lambda0 V0 U_tilde‖ ^ 2 ≤
      ‖thetaSU H1 U0 L beta lambda0 V0 U_tilde‖ ^ 2 := by
  rw [frobenius_norm_sq_thetaSU_leftInv_eq_add H1 U0 H2 L beta lambda0 V0 U_tilde hH2 hL]
  linarith [sq_nonneg ‖thetaSU H1 U0 (L - H2.pinv) beta lambda0 V0 U_tilde‖]

/-- Positive-definiteness of $\widecheck{\boldsymbol{G}}_1 =
\widecheck{\boldsymbol{H}}_1^{\mathrm{H}} \widecheck{\boldsymbol{H}}_1$ when $K \le M$,
$\det(\boldsymbol{H}_1)$ is a unit, and $\boldsymbol{U}_0 \in \mathcal{U}(M)$. -/
theorem checkG1_posDef {M K : ℕ} (hKM : K ≤ M)
    (H1 U0 : Matrix (Fin M) (Fin M) ℂ)
    (hH1 : IsUnit H1.det) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    (checkG1 (checkH1 (K := K) H1 U0)).PosDef := by
  rw [checkG1_def]
  refine Matrix.PosDef.conjTranspose_mul_self (checkH1 (K := K) H1 U0) ?_
  intro x y hxy
  let E : Matrix (Fin M) (Fin (M - K)) ℂ :=
    stackVert (0 : Matrix (Fin K) (Fin (M - K)) ℂ)
      (1 : Matrix (Fin (M - K)) (Fin (M - K)) ℂ)
  have hE : Eᴴ * E = 1 :=
    Matrix.mem_semiUnitarySet_iff.mp (stackVert_zero_one_mem_semiUnitarySet hKM)
  have hLeft : (Eᴴ * U0ᴴ * H1) * checkH1 (K := K) H1 U0 = 1 := by
    rw [checkH1_def]
    calc
      Eᴴ * U0ᴴ * H1 * (H1⁻¹ * U0 * E) =
        Eᴴ * U0ᴴ * (H1 * H1⁻¹) * U0 * E := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * (U0ᴴ * U0) * E := by
        rw [Matrix.mul_nonsing_inv H1 hH1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unitaryGroup_conjTranspose_mul_self hU0, Matrix.mul_one, hE]
  have hApp := congrArg (Eᴴ * U0ᴴ * H1).mulVec hxy
  simpa [Matrix.mulVec_mulVec, hLeft] using hApp

/-- Positive semi-definiteness of $\widecheck{\boldsymbol{G}}_2 =
\widecheck{\boldsymbol{H}}_2 \widecheck{\boldsymbol{H}}_2^{\mathrm{H}}$ for any choice of
parameters. -/
theorem checkG2_posSemidef {M K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (H2_pinv : Matrix (Fin K) (Fin M) ℂ) :
    (checkG2 (checkH2 beta lambda0 V0 H2_pinv)).PosSemidef := by
  rw [checkG2_def]
  have hEq : checkH2 beta lambda0 V0 H2_pinv * (checkH2 beta lambda0 V0 H2_pinv)ᴴ =
      ((checkH2 beta lambda0 V0 H2_pinv)ᴴ)ᴴ * (checkH2 beta lambda0 V0 H2_pinv)ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Positive-definiteness of $\widecheck{\boldsymbol{G}}_2 =
\widecheck{\boldsymbol{H}}_2 \widecheck{\boldsymbol{H}}_2^{\mathrm{H}}$ under the canonical
Moore-Penrose pseudoinverse $\boldsymbol{H}_2^{\dagger}$ (`Matrix.pinv`) when $\boldsymbol{H}_2$
has full column rank, $\boldsymbol{V}_0 \in \mathcal{U}(K)$, and $\lambda_{0,i} < \beta$ for all
$i$. -/
theorem checkG2_posDef {M K : ℕ} (beta : ℝ) (lambda0 : Fin K → ℝ)
    (V0 : Matrix (Fin K) (Fin K) ℂ) (H2 : Matrix (Fin M) (Fin K) ℂ)
    (hH2 : Function.Injective H2.mulVec) (hV0 : V0 ∈ Matrix.unitaryGroup (Fin K) ℂ)
    (h_lt : ∀ i : Fin K, lambda0 i < beta) :
    (checkG2 (checkH2 beta lambda0 V0 H2.pinv)).PosDef := by
  have hG2_pd : (H2ᴴ * H2).PosDef := posDef_conjTranspose_mul_self_of_injective H2 hH2
  have hG2_inv_pd : (H2ᴴ * H2)⁻¹.PosDef := hG2_pd.inv
  have hG2_inv_herm : ((H2ᴴ * H2)⁻¹)ᴴ = (H2ᴴ * H2)⁻¹ := hG2_inv_pd.isHermitian
  have hG2_det : IsUnit (H2ᴴ * H2).det := isUnit_det_conjTranspose_mul_self_of_injective H2 hH2
  let D : Matrix (Fin K) (Fin K) ℂ := sqrtBetaSubLambda0 beta lambda0
  have hD_herm : Dᴴ = D := sqrtBetaSubLambda0_conjTranspose beta lambda0
  let W : Matrix (Fin K) (Fin K) ℂ := V0 * D
  have hEq : checkG2 (checkH2 beta lambda0 V0 H2.pinv) =
      Wᴴ * (H2ᴴ * H2)⁻¹ * W := by
    rw [checkG2_def, checkH2_def, Matrix.pinv_eq_of_mulVec_injective hH2]
    calc
      D * V0ᴴ * ((H2ᴴ * H2)⁻¹ * H2ᴴ) * (D * V0ᴴ * ((H2ᴴ * H2)⁻¹ * H2ᴴ))ᴴ =
        D * V0ᴴ * ((H2ᴴ * H2)⁻¹ * (H2ᴴ * H2)) * ((H2ᴴ * H2)⁻¹)ᴴ * V0 * Dᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = D * V0ᴴ * (H2ᴴ * H2)⁻¹ * V0 * D := by
        rw [Matrix.nonsing_inv_mul _ hG2_det, Matrix.mul_one, hG2_inv_herm, hD_herm]
      _ = Wᴴ * (H2ᴴ * H2)⁻¹ * W := by
        simp only [W, Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
  rw [hEq]
  refine Matrix.PosDef.conjTranspose_mul_mul_same hG2_inv_pd ?_
  intro x y hxy
  have hV_eq : D.mulVec x = D.mulVec y := by
    have hApp := congrArg V0ᴴ.mulVec hxy
    simpa [W, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      unitaryGroup_conjTranspose_mul_self hV0] using hApp
  ext i
  have hi := congrFun hV_eq i
  simp only [D, sqrtBetaSubLambda0_def, Matrix.mulVec_diagonal] at hi
  have hne : (Real.sqrt (beta - lambda0 i) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (sub_pos.mpr (h_lt i))
  exact mul_left_cancel₀ hne hi

end Papers.arxiv_2405_01919
