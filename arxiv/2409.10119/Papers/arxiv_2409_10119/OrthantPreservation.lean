module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Paolo Giudici, Giuseppe
   Toscani, "Extending the Gini Index to Higher Dimensions via Whitening Processes",
   arXiv:2409.10119, https://arxiv.org/abs/2409.10119, DOI: https://doi.org/10.4171/rlm/1050.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10119.ScaleStableWhitening
import Mathlib.Analysis.Analytic.Binomial

/-!
# Orthant Preservation and Correlation Whitening

Exact matrix and probability-law characterizations of non-negative orthant preservation under
correlation whitening $W^{\mathrm{ZCA\text{-}cor}} = P^{-1/2} V^{-1/2}$, sufficient conditions for
correlation matrices with non-positive off-diagonal entries, and rational bivariate probability laws
demonstrating the boundary of orthant preservation.

## Main declarations

- `Papers.arxiv_2409_10119.zcaCorrWhiten_one`,
  `Papers.arxiv_2409_10119.zcaCorrWhiten_covMatrix_of_eq_one`,
  `Papers.arxiv_2409_10119.linearWhitenLaw_zcaCorrWhiten_of_covMatrix_eq_one`,
  `Papers.arxiv_2409_10119.linearWhitenVec_zcaCorrWhiten_of_covMatrix_eq_one`: identity-covariance
  reduction $W^{\mathrm{ZCA\text{-}cor}}(I) = I$.
- `Papers.arxiv_2409_10119.corr2425`, `Papers.arxiv_2409_10119.negCorr2425`,
  `Papers.arxiv_2409_10119.posDef_corr2425`, `Papers.arxiv_2409_10119.posDef_negCorr2425`,
  `Papers.arxiv_2409_10119.covSqrt_corr2425`, `Papers.arxiv_2409_10119.posDefInvSqrt_corr2425`,
  `Papers.arxiv_2409_10119.zcaCorrWhiten_corr2425`,
  `Papers.arxiv_2409_10119.covSqrt_negCorr2425`,
  `Papers.arxiv_2409_10119.posDefInvSqrt_negCorr2425`,
  `Papers.arxiv_2409_10119.zcaCorrWhiten_negCorr2425`: closed-form rational square roots and
  inverse square roots
  for $\begin{pmatrix} 1 & \pm 24/25 \\ \pm 24/25 & 1 \end{pmatrix}$.
- `Papers.arxiv_2409_10119.zcaCorrWhiten_maps_nonneg_iff`,
  `Papers.arxiv_2409_10119.zcaCorrWhiten_nonneg_iff_nonneg_iff_covToCorr_eq_one`,
  `Papers.arxiv_2409_10119.posDefInvSqrt_nonneg_of_nonpos_offDiag`,
  `Papers.arxiv_2409_10119.posDefInvSqrt_nonneg_iff_apply_zero_one_nonpos`: sharp forward
  orthant-preservation
  characterization ($P^{-1/2}_{ij} \ge 0$), two-sided orthant equivalence ($P = I$), entrywise
  non-negativity of $P^{-1/2}$ for positive-definite correlation matrices with non-positive
  off-diagonal entries in arbitrary finite dimension, and the two-dimensional sign characterization
  $P_{01} \le 0$.
- Almost-sure non-negativity of ZCA-cor whitened laws and random vectors under entrywise
  non-negative $P^{-1/2}$ or non-positively correlated coordinates (in
  `Papers.arxiv_2409_10119`):
  `ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg`,
  `ae_nonneg_linearWhitenVec_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg`,
  `ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_nonpos_offDiag`,
  `ae_nonneg_linearWhitenVec_zcaCorrWhiten_of_nonpos_offDiag`.
- `Papers.arxiv_2409_10119.posCorrFourPointLaw`, `Papers.arxiv_2409_10119.negCorrFourPointLaw`,
  `Papers.arxiv_2409_10119.signedSupportNegCorrLaw`,
  `Papers.arxiv_2409_10119.giniExceedsOneLaw`: concrete discrete Borel probability measures on
  $\mathbb{R}^2$ with strictly positive means and positive-definite covariance matrices illustrating
  failure of forward and converse orthant preservation when $P \ne I$, together with closed-form
  moments and product-measure integrals.

## Source correspondence

- `main.tex` (`arXiv:2409.10119v1`, Section 3, lines 502–572):
  `\label{sec:Gini}`, and the identity-covariance remark on line 571.

## Formalization Notes

- `arXiv:2409.10119v1`, Section 3, lines 534–560:
  1. Line 538 writes $P^{-1} = O \Lambda O^T$ with $\Lambda$ containing the eigenvalues of $P^{-1}$,
     under which $O \Lambda^{-1/2} O^T = P^{1/2}$, whereas the proof and `\label{eq:Wcorr}` (lines
     551–567) take $\lambda_i$ to be the eigenvalues of $P$, giving the correlation whitening factor
     $O \Lambda^{-1/2} O^T = P^{-1/2}$.
  2. Step 3 of the proof (line 557) states that diagonal scaling by $\Lambda^{-1/2}$ maps the
     rotated cone $O^T(\mathbb{R}_+^n)$ into itself. Non-uniform positive diagonal scaling does not
     preserve rotated orthants in general: `Papers.arxiv_2409_10119.posCorrFourPointLaw` and
     `Papers.arxiv_2409_10119.giniExceedsOneLaw` refute almost-sure non-negativity of
     $P^{-1/2} V^{-1/2} \mathbf{X}$ for positively correlated non-negative $\mathbf{X}$,
     `Papers.arxiv_2409_10119.negCorrFourPointLaw` refutes almost-sure non-negativity of
     $P^{1/2} V^{-1/2} \mathbf{X}$ under the literal line-538 eigenvalue convention, and
     `Papers.arxiv_2409_10119.signedSupportNegCorrLaw` refutes the converse implication even when
     every
     entry of $P^{-1/2}$ is strictly positive.
  3. Repaired statements: $P^{-1/2} V^{-1/2}$ maps $\mathbb{R}_+^\iota$ into itself if and only if
     $P^{-1/2}_{ij} \ge 0$ for all $i, j$
     (`Papers.arxiv_2409_10119.zcaCorrWhiten_maps_nonneg_iff`), which holds for
     all positive-definite correlation matrices with non-positive off-diagonal entries
     (`Papers.arxiv_2409_10119.posDefInvSqrt_nonneg_of_nonpos_offDiag`); the two-sided equivalence
     $W^{\mathrm{ZCA\text{-}cor}} x \ge 0 \iff x \ge 0$ holds on $\mathbb{R}^\iota$ if and only if
     $P = I$ (`Papers.arxiv_2409_10119.zcaCorrWhiten_nonneg_iff_nonneg_iff_covToCorr_eq_one`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal NNReal RealInnerProductSpace

/-! ### 1. Identity covariance, standardized matrices, and rational $2 \times 2$ correlations -/

namespace Papers.arxiv_2409_10119

section VarDiagStandardized

variable {ι : Type*} [DecidableEq ι]

/-- For a matrix `P` with unit diagonal (`∀ i, P i i = 1`), `varDiagInvSqrt P = 1`. -/
theorem varDiagInvSqrt_eq_one_of_diag_eq_one {P : Matrix ι ι ℝ} (h : ∀ i, P i i = 1) :
    varDiagInvSqrt P = 1 := by
  rw [varDiagInvSqrt_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [h i]
  · simp [hij]

end VarDiagStandardized

section IdentityAndStandardized

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a matrix `P` with unit diagonal (`∀ i, P i i = 1`), `covToCorr P = P`. -/
theorem covToCorr_eq_self_of_diag_eq_one {P : Matrix ι ι ℝ} (h : ∀ i, P i i = 1) :
    covToCorr P = P := by
  rw [covToCorr_def, varDiagInvSqrt_eq_one_of_diag_eq_one h, one_mul, mul_one]

/-- For a matrix `P` with unit diagonal (`∀ i, P i i = 1`), `zcaCorrWhiten P = posDefInvSqrt P`. -/
theorem zcaCorrWhiten_eq_posDefInvSqrt_of_diag_eq_one {P : Matrix ι ι ℝ} (h : ∀ i, P i i = 1) :
    zcaCorrWhiten P = posDefInvSqrt P := by
  rw [zcaCorrWhiten_def, covToCorr_eq_self_of_diag_eq_one h,
    varDiagInvSqrt_eq_one_of_diag_eq_one h, mul_one]

@[simp, grind =]
theorem covSqrt_one : covSqrt (1 : Matrix ι ι ℝ) = 1 :=
  (((PosDef.one (n := ι)).posSemidef.eq_covSqrt_iff (PosDef.one (n := ι)).posSemidef).mpr
    (one_mul 1)).symm

@[simp, grind =]
theorem posDefInvSqrt_one : posDefInvSqrt (1 : Matrix ι ι ℝ) = 1 := by
  rw [posDefInvSqrt_def, covSqrt_one, inv_one]

@[simp, grind =]
theorem covToCorr_one : covToCorr (1 : Matrix ι ι ℝ) = 1 :=
  covToCorr_eq_self_of_diag_eq_one fun _ ↦ Matrix.one_apply_eq _

/-- The ZCA-cor whitening matrix of the identity covariance matrix is the identity matrix. -/
@[simp, grind =]
theorem zcaCorrWhiten_one : zcaCorrWhiten (1 : Matrix ι ι ℝ) = 1 := by
  rw [zcaCorrWhiten_def, covToCorr_one, posDefInvSqrt_one,
    varDiagInvSqrt_eq_one_of_diag_eq_one fun _ ↦ Matrix.one_apply_eq _, one_mul]

end IdentityAndStandardized

section RationalFinTwoCorrelations

/-- The positive-correlation $2 \times 2$ rational correlation matrix
$\begin{pmatrix} 1 & 24/25 \\ 24/25 & 1 \end{pmatrix}$. -/
noncomputable def corr2425 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 24 / 25], ![24 / 25, 1]]

/-- Explicit definition of `corr2425`. -/
theorem corr2425_def : corr2425 = Matrix.of ![![1, 24 / 25], ![24 / 25, 1]] := rfl

@[simp, grind =] theorem corr2425_apply_zero_zero : corr2425 0 0 = 1 := rfl
@[simp, grind =] theorem corr2425_apply_zero_one : corr2425 0 1 = 24 / 25 := rfl
@[simp, grind =] theorem corr2425_apply_one_zero : corr2425 1 0 = 24 / 25 := rfl
@[simp, grind =] theorem corr2425_apply_one_one : corr2425 1 1 = 1 := rfl

/-- The negative-correlation $2 \times 2$ rational correlation matrix
$\begin{pmatrix} 1 & -24/25 \\ -24/25 & 1 \end{pmatrix}$. -/
noncomputable def negCorr2425 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -(24 / 25)], ![-(24 / 25), 1]]

/-- Explicit definition of `negCorr2425`. -/
theorem negCorr2425_def : negCorr2425 = Matrix.of ![![1, -(24 / 25)], ![-(24 / 25), 1]] := rfl

@[simp, grind =] theorem negCorr2425_apply_zero_zero : negCorr2425 0 0 = 1 := rfl
@[simp, grind =] theorem negCorr2425_apply_zero_one : negCorr2425 0 1 = -(24 / 25) := rfl
@[simp, grind =] theorem negCorr2425_apply_one_zero : negCorr2425 1 0 = -(24 / 25) := rfl
@[simp, grind =] theorem negCorr2425_apply_one_one : negCorr2425 1 1 = 1 := rfl

private lemma posDef_of_symm_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : M 0 1 = M 1 0) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  have hsymm : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hquad : M 0 0 * (star x ⬝ᵥ M *ᵥ x) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * (x 1) ^ 2 := by
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, ← h01]; ring
  have hpos : 0 < M 0 0 * (star x ⬝ᵥ M *ᵥ x) := by
    rw [hquad]
    rcases hne with h0 | h1
    · by_cases h1' : x 1 = 0
      · rw [h1']; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' h0)
      · nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  nlinarith

/-- `corr2425` is positive definite. -/
theorem posDef_corr2425 : corr2425.PosDef :=
  posDef_of_symm_fin_two rfl (by norm_num) (by norm_num)

/-- `negCorr2425` is positive definite. -/
theorem posDef_negCorr2425 : negCorr2425.PosDef :=
  posDef_of_symm_fin_two rfl (by norm_num) (by norm_num)

/-- Exact rational symmetric square root of `corr2425`:
`covSqrt corr2425 = ![![4 / 5, 3 / 5], ![3 / 5, 4 / 5]]`. -/
@[simp, grind =]
theorem covSqrt_corr2425 :
    covSqrt corr2425 = Matrix.of ![![4 / 5, 3 / 5], ![3 / 5, 4 / 5]] := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, 3 / 5], ![3 / 5, 4 / 5]]
  have hB : B.PosDef := posDef_of_symm_fin_two (M := B) rfl (by norm_num [B]) (by norm_num [B])
  refine ((posDef_corr2425.posSemidef.eq_covSqrt_iff hB.posSemidef).mpr ?_).symm
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, corr2425, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact rational inverse square root of `corr2425`:
`posDefInvSqrt corr2425 = ![![20 / 7, -(15 / 7)], ![-(15 / 7), 20 / 7]]`. -/
@[simp, grind =]
theorem posDefInvSqrt_corr2425 :
    posDefInvSqrt corr2425 = Matrix.of ![![20 / 7, -(15 / 7)], ![-(15 / 7), 20 / 7]] := by
  rw [posDefInvSqrt_def]
  refine inv_eq_right_inv ?_
  rw [covSqrt_corr2425]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact rational ZCA-cor whitening matrix of `corr2425`. -/
@[simp, grind =]
theorem zcaCorrWhiten_corr2425 :
    zcaCorrWhiten corr2425 = Matrix.of ![![20 / 7, -(15 / 7)], ![-(15 / 7), 20 / 7]] := by
  rw [zcaCorrWhiten_eq_posDefInvSqrt_of_diag_eq_one (fun i ↦ by fin_cases i <;> rfl),
    posDefInvSqrt_corr2425]

/-- Exact rational symmetric square root of `negCorr2425`:
`covSqrt negCorr2425 = ![![4 / 5, -(3 / 5)], ![-(3 / 5), 4 / 5]]`. -/
@[simp, grind =]
theorem covSqrt_negCorr2425 :
    covSqrt negCorr2425 = Matrix.of ![![4 / 5, -(3 / 5)], ![-(3 / 5), 4 / 5]] := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4 / 5, -(3 / 5)], ![-(3 / 5), 4 / 5]]
  have hB : B.PosDef := posDef_of_symm_fin_two (M := B) rfl (by norm_num [B]) (by norm_num [B])
  refine ((posDef_negCorr2425.posSemidef.eq_covSqrt_iff hB.posSemidef).mpr ?_).symm
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B, negCorr2425, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact rational inverse square root of `negCorr2425`:
`posDefInvSqrt negCorr2425 = ![![20 / 7, 15 / 7], ![15 / 7, 20 / 7]]`. -/
@[simp, grind =]
theorem posDefInvSqrt_negCorr2425 :
    posDefInvSqrt negCorr2425 = Matrix.of ![![20 / 7, 15 / 7], ![15 / 7, 20 / 7]] := by
  rw [posDefInvSqrt_def]
  refine inv_eq_right_inv ?_
  rw [covSqrt_negCorr2425]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact rational ZCA-cor whitening matrix of `negCorr2425`. -/
@[simp, grind =]
theorem zcaCorrWhiten_negCorr2425 :
    zcaCorrWhiten negCorr2425 = Matrix.of ![![20 / 7, 15 / 7], ![15 / 7, 20 / 7]] := by
  rw [zcaCorrWhiten_eq_posDefInvSqrt_of_diag_eq_one (fun i ↦ by fin_cases i <;> rfl),
    posDefInvSqrt_negCorr2425]

end RationalFinTwoCorrelations

/-! ### 2. Sharp orthant-preservation characterizations and Stieltjes correlation positivity -/

section OrthantCharacterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Euclidean linear operator `A.toEuclideanLin` maps the non-negative orthant into itself if and
only if every entry of `A` is non-negative. -/
theorem toEuclideanLin_maps_nonneg_iff {A : Matrix ι ι ℝ} :
    (∀ x : EuclideanSpace ℝ ι, (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ (A.toEuclideanLin x) i) ↔
      ∀ i j, 0 ≤ A i j := by
  constructor
  · intro h i j
    have hej : ∀ k, 0 ≤ (EuclideanSpace.single j (1 : ℝ)) k := fun k ↦ by
      rw [EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> norm_num
    have hij := h (EuclideanSpace.single j 1) hej i
    simpa [Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.mulVec_single_one] using hij
  · intro hA x hx i
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j)

/-- For positive-definite `S`, entrywise non-negativity of `zcaCorrWhiten S` is equivalent to
entrywise non-negativity of `posDefInvSqrt (covToCorr S)`. -/
theorem PosDef.zcaCorrWhiten_nonneg_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∀ i j, 0 ≤ zcaCorrWhiten S i j) ↔ ∀ i j, 0 ≤ posDefInvSqrt (covToCorr S) i j := by
  constructor <;> intro h i j
  · have hpos : 0 < (Real.sqrt (S j j))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hS.diag_pos)
    have hij : 0 ≤ posDefInvSqrt (covToCorr S) i j * (Real.sqrt (S j j))⁻¹ := by
      simpa [zcaCorrWhiten_def, varDiagInvSqrt_def, Matrix.mul_diagonal] using h i j
    exact nonneg_of_mul_nonneg_left hij hpos
  · have hpos : 0 ≤ (Real.sqrt (S j j))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simpa [zcaCorrWhiten_def, varDiagInvSqrt_def, Matrix.mul_diagonal] using
      mul_nonneg (h i j) hpos

/-- Exact forward orthant-preservation characterization: for a positive-definite covariance matrix
`S`, the ZCA-cor whitening operator `zcaCorrWhiten S` maps the non-negative orthant of `ℝ^ι` into
itself if and only if every entry of `posDefInvSqrt (covToCorr S)` is non-negative. -/
theorem zcaCorrWhiten_maps_nonneg_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∀ x : EuclideanSpace ℝ ι,
      (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ ((zcaCorrWhiten S).toEuclideanLin x) i) ↔
      ∀ i j, 0 ≤ posDefInvSqrt (covToCorr S) i j :=
  toEuclideanLin_maps_nonneg_iff.trans (PosDef.zcaCorrWhiten_nonneg_iff hS)

/-- Exact two-sided orthant equivalence: for a positive-definite covariance matrix `S`, a vector
`x ∈ ℝ^ι` has non-negative ZCA-cor whitened coordinates if and only if `x` itself is non-negative
(uniformly over all `x ∈ ℝ^ι`) if and only if the correlation matrix `covToCorr S` is the identity
matrix `1`. -/
theorem zcaCorrWhiten_nonneg_iff_nonneg_iff_covToCorr_eq_one {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (∀ x : EuclideanSpace ℝ ι,
      (∀ i, 0 ≤ ((zcaCorrWhiten S).toEuclideanLin x) i) ↔ (∀ i, 0 ≤ x i)) ↔
      covToCorr S = 1 := by
  constructor
  · intro hiff
    let P := covToCorr S
    have hP : P.PosDef := hS.posDef_covToCorr
    let A := posDefInvSqrt P
    let B := covSqrt P
    have hA_nn : ∀ i j, 0 ≤ A i j :=
      (zcaCorrWhiten_maps_nonneg_iff hS).mp fun x hx ↦ (hiff x).mpr hx
    let M := varDiagSqrt S * B
    have hWM : zcaCorrWhiten S * M = 1 := by
      calc zcaCorrWhiten S * M
        _ = A * (varDiagInvSqrt S * varDiagSqrt S) * B := by
            simp only [zcaCorrWhiten_def, P, A, M, Matrix.mul_assoc]
        _ = 1 := by rw [hS.varDiagInvSqrt_mul_varDiagSqrt, mul_one, hP.posDefInvSqrt_mul_covSqrt]
    have hM_maps : ∀ y : EuclideanSpace ℝ ι, (∀ i, 0 ≤ y i) → ∀ i, 0 ≤ (M.toEuclideanLin y) i := by
      intro y hy
      refine (hiff (M.toEuclideanLin y)).mp ?_
      have hcomp : (zcaCorrWhiten S).toEuclideanLin (M.toEuclideanLin y) = y := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hWM]
      rwa [hcomp]
    have hM_nn : ∀ i j, 0 ≤ M i j := toEuclideanLin_maps_nonneg_iff.mp hM_maps
    have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
      have hpos : 0 < Real.sqrt (S i i) := Real.sqrt_pos.mpr hS.diag_pos
      have hij : 0 ≤ Real.sqrt (S i i) * B i j := by
        simpa [M, varDiagSqrt_def, Matrix.diagonal_mul] using hM_nn i j
      exact nonneg_of_mul_nonneg_right hij hpos
    have hA_off : ∀ i j, i ≠ j → A i j = 0 := fun i j hij ↦ by
      have hAB := congrArg (fun N : Matrix ι ι ℝ ↦ N i j) hP.posDefInvSqrt_mul_covSqrt
      simp only [Matrix.mul_apply, Matrix.one_apply_ne hij] at hAB
      have hle : A i j * B j j ≤ ∑ k, A i k * B k j :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA_nn i k) (hB_nn k j)) (Finset.mem_univ j)
      have hBjj : 0 < B j j := hP.posDef_covSqrt.diag_pos
      nlinarith [hA_nn i j]
    have hAd : A = Matrix.diagonal A.diag := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hA_off i j hij]
    have hPinv : P⁻¹ = Matrix.diagonal (fun i ↦ A i i * A i i) := by
      rw [← hP.posDefInvSqrt_mul_self]
      change A * A = _
      rw [hAd, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; simp
    have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [P] using hS.covToCorr_apply_same i
    · have h0 := congrArg (fun N : Matrix ι ι ℝ ↦ N i j) hPPinv
      rw [hPinv, Matrix.mul_diagonal, Matrix.one_apply_ne hij] at h0
      have hAjj : 0 < A j j := hP.posDef_posDefInvSqrt.diag_pos
      rw [Matrix.one_apply_ne hij]
      exact (mul_eq_zero.mp h0).resolve_right (mul_pos hAjj hAjj).ne'
  · intro hP1 x
    have hW : zcaCorrWhiten S = varDiagInvSqrt S := by
      rw [zcaCorrWhiten_def, hP1, posDefInvSqrt_one, one_mul]
    rw [hW]
    refine forall_congr' fun i ↦ ?_
    have hpos : 0 < (Real.sqrt (S i i))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hS.diag_pos)
    have happ : ((varDiagInvSqrt S).toEuclideanLin x) i = (Real.sqrt (S i i))⁻¹ * x i := by
      simp [varDiagInvSqrt_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [happ]
    exact mul_nonneg_iff_of_pos_left hpos

end OrthantCharacterizations

section StieltjesPositivity

private lemma choose_half_add_sub_one_nonneg (n : ℕ) :
    0 ≤ Ring.choose ((1 / 2 : ℝ) + n - 1) n := by
  rw [← Ring.multichoose_eq]
  have heval_nn : ∀ m : ℕ, 0 ≤ (ascPochhammer ℝ m).eval (1 / 2 : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
      exact mul_nonneg ih (by positivity)
  have hfac : (n.factorial : ℝ) * Ring.multichoose (1 / 2 : ℝ) n =
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  have hfpos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  nlinarith [heval_nn n]

private lemma hasSum_inv_sqrt_one_sub {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose ((1 / 2 : ℝ) + n - 1) n * t ^ n) (Real.sqrt (1 - t))⁻¹ := by
  have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq] using ht
  have hser := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hmem
  have hval : 1 / (1 - (0 + t)) ^ (1 / 2 : ℝ) = (Real.sqrt (1 - t))⁻¹ := by
    rw [zero_add, ← Real.sqrt_eq_rpow, one_div]
  rw [hval] at hser
  refine hser.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

section ArbitraryDim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_apply_nonneg_of_nonneg {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    ∀ (n : ℕ) (i j : ι), 0 ≤ (B ^ n) i j
  | 0, i, j => by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  | n + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_apply_nonneg_of_nonneg hB n i k) (hB k j)

private lemma abs_one_sub_eigenvalues_lt_one {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (hdiag : ∀ i, P i i = 1) (hoff : ∀ i j, i ≠ j → P i j ≤ 0) (k : ι) :
    |1 - hP.isHermitian.eigenvalues k| < 1 := by
  let B : Matrix ι ι ℝ := 1 - P
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [B, hdiag i]
    · simp only [B, Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, Left.nonneg_neg_iff]
      exact hoff i j hij
  let v : ι → ℝ := ⇑(hP.isHermitian.eigenvectorBasis k)
  have hv_norm : ∑ i, v i ^ 2 = 1 := by
    have hn : ‖hP.isHermitian.eigenvectorBasis k‖ = 1 :=
      hP.isHermitian.eigenvectorBasis.orthonormal.1 k
    have hsq : ‖hP.isHermitian.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hn, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq] at hsq
  have hv_dot_v : v ⬝ᵥ v = 1 := by
    simpa [dotProduct, sq] using hv_norm
  have hPv : P *ᵥ v = hP.isHermitian.eigenvalues k • v :=
    hP.isHermitian.mulVec_eigenvectorBasis k
  have hBv_quad : v ⬝ᵥ B *ᵥ v = 1 - hP.isHermitian.eigenvalues k := by
    calc v ⬝ᵥ B *ᵥ v
      _ = v ⬝ᵥ v - v ⬝ᵥ (P *ᵥ v) := by simp [B, sub_mulVec, dotProduct_sub]
      _ = 1 - hP.isHermitian.eigenvalues k * (v ⬝ᵥ v) := by
          rw [hPv, dotProduct_smul, smul_eq_mul, hv_dot_v]
      _ = 1 - hP.isHermitian.eigenvalues k := by rw [hv_dot_v, mul_one]
  let u : ι → ℝ := fun i ↦ |v i|
  have hu_dot_u : u ⬝ᵥ u = 1 := by
    simpa [u, dotProduct, sq] using hv_norm
  have hu_ne : u ≠ 0 := by
    intro hu0
    have : u ⬝ᵥ u = 0 := by simp [hu0]
    linarith
  have habs_le : |1 - hP.isHermitian.eigenvalues k| ≤ u ⬝ᵥ B *ᵥ u := by
    rw [← hBv_quad]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hB_nn i j)]
  have huPu_pos : 0 < u ⬝ᵥ P *ᵥ u := by
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hu_ne
  have huBu : u ⬝ᵥ B *ᵥ u = 1 - u ⬝ᵥ P *ᵥ u := by
    calc u ⬝ᵥ B *ᵥ u
      _ = u ⬝ᵥ u - u ⬝ᵥ (P *ᵥ u) := by simp [B, sub_mulVec, dotProduct_sub]
      _ = 1 - u ⬝ᵥ P *ᵥ u := by rw [hu_dot_u]
  linarith

/-- For every finite index type `ι` and every positive-definite correlation matrix
`P : Matrix ι ι ℝ` with unit diagonal and non-positive off-diagonal entries, every entry of the
symmetric inverse square root `posDefInvSqrt P` is non-negative. -/
theorem posDefInvSqrt_nonneg_of_nonpos_offDiag {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (hdiag : ∀ i, P i i = 1) (hoff : ∀ i j, i ≠ j → P i j ≤ 0) (i j : ι) :
    0 ≤ posDefInvSqrt P i j := by
  let B : Matrix ι ι ℝ := 1 - P
  have hB_nn : ∀ a b, 0 ≤ B a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [B, hdiag a]
    · simp only [B, Matrix.sub_apply, Matrix.one_apply_ne hab, zero_sub, Left.nonneg_neg_iff]
      exact hoff a b hab
  let U : Matrix ι ι ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam : ι → ℝ := hP.isHermitian.eigenvalues
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hP_spec : P = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.spectral_theorem
  have hlam_pos : ∀ k, 0 < lam k := hP.eigenvalues_pos
  let Q : Matrix ι ι ℝ := U * Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹) * Uᵀ
  have hQ_psd : Q.PosSemidef := by
    have hd : (Matrix.diagonal fun k ↦ (Real.sqrt (lam k))⁻¹).PosSemidef :=
      PosSemidef.diagonal fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    simpa [Q, conjTranspose_eq_transpose_of_trivial] using hd.mul_mul_conjTranspose_same U
  have hQ_sq : Q * Q = P⁻¹ := by
    have hd2 : Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹) *
        Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹) = Matrix.diagonal (fun k ↦ (lam k)⁻¹) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [← mul_inv, Real.mul_self_sqrt (hlam_pos a).le]
      · simp [hab]
    have hQQ : Q * Q = U * Matrix.diagonal (fun k ↦ (lam k)⁻¹) * Uᵀ := by
      calc Q * Q
        _ = U * (Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹) * (Uᵀ * U) *
              Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹)) * Uᵀ := by simp [Q, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ (lam k)⁻¹) * Uᵀ := by rw [hUtU, mul_one, hd2]
    have hdl : Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (lam k)⁻¹) = 1 := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [(hlam_pos a).ne']
      · simp [hab]
    refine (inv_eq_right_inv ?_).symm
    calc P * (Q * Q)
      _ = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun k ↦ (lam k)⁻¹)) * Uᵀ := by
          rw [hP_spec, hQQ]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, mul_one, hdl, mul_one, hUUt]
  have hQ_eq : posDefInvSqrt P = Q := ((hP.eq_posDefInvSqrt_iff hQ_psd).mpr hQ_sq).symm
  have hB_spec : B = U * Matrix.diagonal (fun k ↦ 1 - lam k) * Uᵀ := by
    have h1 : (1 : Matrix ι ι ℝ) - Matrix.diagonal lam = Matrix.diagonal (fun k ↦ 1 - lam k) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    calc B
      _ = U * 1 * Uᵀ - U * Matrix.diagonal lam * Uᵀ := by rw [mul_one, hUUt, ← hP_spec]
      _ = U * ((1 : Matrix ι ι ℝ) - Matrix.diagonal lam) * Uᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun k ↦ 1 - lam k) * Uᵀ := by rw [h1]
  have hBn_spec : ∀ n : ℕ, B ^ n = U * Matrix.diagonal (fun k ↦ (1 - lam k) ^ n) * Uᵀ := fun n ↦ by
    induction n with
    | zero =>
      have hd0 : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := by
        ext a b; by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      simp [hd0, hUUt]
    | succ n ih =>
      have hdn : Matrix.diagonal (fun k ↦ (1 - lam k) ^ n) *
          Matrix.diagonal (fun k ↦ 1 - lam k) =
          Matrix.diagonal (fun k ↦ (1 - lam k) ^ (n + 1)) := by
        ext a b; by_cases hab : a = b
        · subst hab; simp [pow_succ]
        · simp [hab]
      calc B ^ (n + 1)
        _ = (U * Matrix.diagonal (fun k ↦ (1 - lam k) ^ n) * Uᵀ) *
              (U * Matrix.diagonal (fun k ↦ 1 - lam k) * Uᵀ) := by rw [pow_succ, ih, hB_spec]
        _ = U * (Matrix.diagonal (fun k ↦ (1 - lam k) ^ n) * (Uᵀ * U) *
              Matrix.diagonal (fun k ↦ 1 - lam k)) * Uᵀ := by simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ (1 - lam k) ^ (n + 1)) * Uᵀ := by rw [hUtU, mul_one, hdn]
  let c : ℕ → ℝ := fun n ↦ Ring.choose ((1 / 2 : ℝ) + n - 1) n
  have hsum_k : ∀ k : ι,
      HasSum (fun n : ℕ ↦ U i k * (c n * (1 - lam k) ^ n) * U j k)
        (U i k * (Real.sqrt (lam k))⁻¹ * U j k) := fun k ↦ by
    have hk := hasSum_inv_sqrt_one_sub (abs_one_sub_eigenvalues_lt_one hP hdiag hoff k)
    have hsub : 1 - (1 - lam k) = lam k := by ring
    rw [hsub] at hk
    simpa [c, mul_assoc, mul_left_comm, mul_comm] using hk.mul_left (U i k * U j k)
  have hsum_tot : HasSum (fun n : ℕ ↦ c n * (B ^ n) i j) (posDefInvSqrt P i j) := by
    have hsum_fin := hasSum_sum (s := Finset.univ) fun k _ ↦ hsum_k k
    have htarget : (∑ k : ι, U i k * (Real.sqrt (lam k))⁻¹ * U j k) = posDefInvSqrt P i j := by
      rw [hQ_eq]; dsimp only [Q]
      rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, transpose_apply]
    rw [htarget] at hsum_fin
    refine hsum_fin.congr_fun fun n ↦ ?_
    rw [hBn_spec n, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_diagonal, transpose_apply]; ring
  exact hsum_tot.nonneg fun n ↦
    mul_nonneg (choose_half_add_sub_one_nonneg n) (pow_apply_nonneg_of_nonneg hB_nn n i j)

/-- For a positive-definite covariance matrix `S` with non-positive off-diagonal covariances, every
entry of `posDefInvSqrt (covToCorr S)` is non-negative. -/
theorem PosDef.posDefInvSqrt_covToCorr_nonneg_of_nonpos_offDiag {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hoff : ∀ i j, i ≠ j → S i j ≤ 0) (i j : ι) :
    0 ≤ posDefInvSqrt (covToCorr S) i j := by
  refine posDefInvSqrt_nonneg_of_nonpos_offDiag hS.posDef_covToCorr hS.covToCorr_apply_same
    (fun a b hab ↦ ?_) i j
  rw [covToCorr_apply]
  have ha : 0 ≤ (Real.sqrt (S a a))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb : 0 ≤ (Real.sqrt (S b b))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha (hoff a b hab)) hb

/-- For a positive-definite covariance matrix `S` with non-positive off-diagonal covariances, every
entry of `zcaCorrWhiten S` is non-negative. -/
theorem PosDef.zcaCorrWhiten_nonneg_of_nonpos_offDiag {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hoff : ∀ i j, i ≠ j → S i j ≤ 0) (i j : ι) :
    0 ≤ zcaCorrWhiten S i j :=
  (PosDef.zcaCorrWhiten_nonneg_iff hS).mpr
    (PosDef.posDefInvSqrt_covToCorr_nonneg_of_nonpos_offDiag hS hoff) i j

/-- For a positive-definite covariance matrix `S` with non-positive off-diagonal covariances,
`zcaCorrWhiten S` maps every vector in the non-negative orthant of `ℝ^ι` into the non-negative
orthant. -/
theorem PosDef.zcaCorrWhiten_maps_nonneg_of_nonpos_offDiag {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hoff : ∀ i j, i ≠ j → S i j ≤ 0) {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ ((zcaCorrWhiten S).toEuclideanLin x) i :=
  (zcaCorrWhiten_maps_nonneg_iff hS).mpr
    (PosDef.posDefInvSqrt_covToCorr_nonneg_of_nonpos_offDiag hS hoff) x hx i

end ArbitraryDim

section FinTwoCharacterization

/-- On `Fin 2`, a positive-definite standardized correlation matrix `P` has entrywise non-negative
inverse square root `posDefInvSqrt P` if and only if its off-diagonal correlation `P 0 1` is
non-positive. -/
theorem posDefInvSqrt_nonneg_iff_apply_zero_one_nonpos {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.PosDef) (h00 : P 0 0 = 1) (h11 : P 1 1 = 1) :
    (∀ i j, 0 ≤ posDefInvSqrt P i j) ↔ P 0 1 ≤ 0 := by
  constructor
  · intro hA
    have hPinv_01 : 0 ≤ P⁻¹ 0 1 := by
      rw [← hP.posDefInvSqrt_mul_self, Matrix.mul_apply, Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg (hA 0 0) (hA 0 1)) (mul_nonneg (hA 0 1) (hA 1 1))
    have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hPPinv
    rw [Matrix.mul_apply, Fin.sum_univ_two, h00, one_mul,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    have hPinv_11 : 0 < P⁻¹ 1 1 := hP.inv.diag_pos
    nlinarith
  · intro h01
    have hdiag : ∀ i : Fin 2, P i i = 1 := fun i ↦ by fin_cases i <;> assumption
    have hsymm : P 1 0 = P 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hP.isHermitian
    have hoff : ∀ i j : Fin 2, i ≠ j → P i j ≤ 0 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
      · exact (hij rfl).elim
      · exact h01
      · rwa [hsymm]
      · exact (hij rfl).elim
    exact posDefInvSqrt_nonneg_of_nonpos_offDiag hP hdiag hoff

/-- On `Fin 2`, ZCA-cor whitening of a positive-definite covariance matrix `S` preserves the
non-negative orthant if and only if `S 0 1 ≤ 0`. -/
theorem zcaCorrWhiten_maps_nonneg_iff_apply_zero_one_nonpos {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      (∀ i, 0 ≤ x i) → ∀ i, 0 ≤ ((zcaCorrWhiten S).toEuclideanLin x) i) ↔ S 0 1 ≤ 0 := by
  rw [zcaCorrWhiten_maps_nonneg_iff hS,
    posDefInvSqrt_nonneg_iff_apply_zero_one_nonpos hS.posDef_covToCorr
      (hS.covToCorr_apply_same 0) (hS.covToCorr_apply_same 1),
    covToCorr_apply]
  have h0 : 0 < (Real.sqrt (S 0 0))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hS.diag_pos)
  have h1 : 0 < (Real.sqrt (S 1 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hS.diag_pos)
  constructor <;> intro h
  · nlinarith [mul_pos h0 h1]
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0.le h) h1.le

end FinTwoCharacterization

end StieltjesPositivity

/-! ### 3. Measure-level orthant preservation, identity covariance, and rational counterexamples -/

/-! #### 3.1 Identity covariance remark and measure/random-vector orthant preservation -/

section MeasureOrthantPreservation

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- If a probability measure `μ` has identity covariance matrix (`TauCeti.covMatrix μ = 1`), its
ZCA-cor whitening matrix is the identity matrix. -/
theorem zcaCorrWhiten_covMatrix_of_eq_one {μ : Measure (EuclideanSpace ℝ ι)}
    (hcov : TauCeti.covMatrix μ = 1) :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix μ) = 1 := by
  rw [hcov, zcaCorrWhiten_one]

/-- If `TauCeti.covMatrix μ = 1`, ZCA-cor whitening leaves the law `μ` unchanged. -/
theorem linearWhitenLaw_zcaCorrWhiten_of_covMatrix_eq_one {μ : Measure (EuclideanSpace ℝ ι)}
    (hcov : TauCeti.covMatrix μ = 1) :
    linearWhitenLaw Matrix.zcaCorrWhiten μ = μ := by
  rw [linearWhitenLaw_def, zcaCorrWhiten_covMatrix_of_eq_one hcov]
  have hid :
      (⇑(1 : Matrix ι ι ℝ).toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = id := by
    funext x; simp
  rw [hid, Measure.map_id]

/-- If the law `P.map X` has identity covariance matrix, `linearWhitenVec Matrix.zcaCorrWhiten P X`
coincides pointwise with `X`. -/
theorem linearWhitenVec_zcaCorrWhiten_of_covMatrix_eq_one {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hcov : TauCeti.covMatrix (P.map X) = 1) :
    linearWhitenVec Matrix.zcaCorrWhiten P X = X := by
  funext ω
  rw [linearWhitenVec_apply, zcaCorrWhiten_covMatrix_of_eq_one hcov]
  simp

/-- Pointwise almost-everywhere orthant preservation under `μ` when `posDefInvSqrt (covToCorr Σ)`
is entrywise non-negative. -/
theorem ae_zcaCorrWhiten_nonneg_of_posDefInvSqrt_covToCorr_nonneg
    {μ : Measure (EuclideanSpace ℝ ι)} (hS : (TauCeti.covMatrix μ).PosDef)
    (hP : ∀ i j, 0 ≤ Matrix.posDefInvSqrt (Matrix.covToCorr (TauCeti.covMatrix μ)) i j)
    (hμ_nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) :
    ∀ᵐ x ∂μ, ∀ i, 0 ≤ ((Matrix.zcaCorrWhiten (TauCeti.covMatrix μ)).toEuclideanLin x) i :=
  hμ_nn.mono fun x hx ↦ (zcaCorrWhiten_maps_nonneg_iff hS).mpr hP x hx

/-- Exact equivalence between almost-sure non-negativity of a linearly whitened law
`linearWhitenLaw W μ` and almost-everywhere non-negativity of `(W (covMatrix μ)) x` under `μ`. -/
@[grind =]
theorem ae_nonneg_linearWhitenLaw_iff (W : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    (∀ᵐ y ∂linearWhitenLaw W μ, ∀ i, 0 ≤ y i) ↔
      ∀ᵐ x ∂μ, ∀ i, 0 ≤ ((W (TauCeti.covMatrix μ)).toEuclideanLin x) i := by
  let M := W (TauCeti.covMatrix μ)
  let L := M.toEuclideanLin.toContinuousLinearMap
  have hL : (⇑M.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = ⇑L := rfl
  have hmset : MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i} := by
    have heq : {y : EuclideanSpace ℝ ι | ∀ i, 0 ≤ y i} =
        ⋂ i : ι, (fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' Set.Ici 0 := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).measurable measurableSet_Ici
  rw [linearWhitenLaw_def]
  change (∀ᵐ y ∂μ.map ⇑M.toEuclideanLin, ∀ i, 0 ≤ y i) ↔ _
  rw [hL]
  exact ae_map_iff L.measurable.aemeasurable hmset

/-- Almost-sure non-negativity of the whitened law `linearWhitenLaw Matrix.zcaCorrWhiten μ` when
`μ` is almost surely non-negative and `posDefInvSqrt (covToCorr (covMatrix μ))` has non-negative
entries. -/
theorem ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg
    {μ : Measure (EuclideanSpace ℝ ι)} (hS : (TauCeti.covMatrix μ).PosDef)
    (hP : ∀ i j, 0 ≤ Matrix.posDefInvSqrt (Matrix.covToCorr (TauCeti.covMatrix μ)) i j)
    (hμ_nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) :
    ∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten μ, ∀ i, 0 ≤ y i :=
  (ae_nonneg_linearWhitenLaw_iff _ _).mpr
    (ae_zcaCorrWhiten_nonneg_of_posDefInvSqrt_covToCorr_nonneg hS hP hμ_nn)

/-- Almost-sure non-negativity of the whitened random vector
`linearWhitenVec Matrix.zcaCorrWhiten P X` when `X` is `P`-a.e. non-negative and
`posDefInvSqrt (covToCorr (covMatrix (P.map X)))` has non-negative entries. -/
theorem ae_nonneg_linearWhitenVec_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hS : (TauCeti.covMatrix (P.map X)).PosDef)
    (hP : ∀ i j, 0 ≤ Matrix.posDefInvSqrt (Matrix.covToCorr (TauCeti.covMatrix (P.map X))) i j)
    (hX_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X ω i) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ linearWhitenVec Matrix.zcaCorrWhiten P X ω i :=
  hX_nn.mono fun ω hω ↦ (zcaCorrWhiten_maps_nonneg_iff hS).mpr hP (X ω) hω

/-- Almost-sure non-negativity of `linearWhitenLaw Matrix.zcaCorrWhiten μ` when `μ` is a.e.
non-negative and has positive-definite covariance matrix with non-positive off-diagonal entries. -/
theorem ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_nonpos_offDiag
    {μ : Measure (EuclideanSpace ℝ ι)} (hS : (TauCeti.covMatrix μ).PosDef)
    (hoff : ∀ i j, i ≠ j → TauCeti.covMatrix μ i j ≤ 0)
    (hμ_nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) :
    ∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten μ, ∀ i, 0 ≤ y i :=
  ae_nonneg_linearWhitenLaw_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg hS
    (PosDef.posDefInvSqrt_covToCorr_nonneg_of_nonpos_offDiag hS hoff) hμ_nn

/-- Almost-sure non-negativity of `linearWhitenVec Matrix.zcaCorrWhiten P X` when `X` is `P`-a.e.
non-negative and `P.map X` has positive-definite covariance matrix with non-positive off-diagonal
entries. -/
theorem ae_nonneg_linearWhitenVec_zcaCorrWhiten_of_nonpos_offDiag
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hS : (TauCeti.covMatrix (P.map X)).PosDef)
    (hoff : ∀ i j, i ≠ j → TauCeti.covMatrix (P.map X) i j ≤ 0)
    (hX_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X ω i) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ linearWhitenVec Matrix.zcaCorrWhiten P X ω i :=
  ae_nonneg_linearWhitenVec_zcaCorrWhiten_of_posDefInvSqrt_covToCorr_nonneg hS
    (PosDef.posDefInvSqrt_covToCorr_nonneg_of_nonpos_offDiag hS hoff) hX_nn

end MeasureOrthantPreservation

/-! #### 3.2 Private finite-Dirac-mixture engine -/

section FiniteDiracHelpers

private noncomputable def finDiracMix {α : Type*} [Fintype α] (w : α → ℝ)
    (pts : α → EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ k : α, ENNReal.ofReal (w k) • Measure.dirac (pts k)

private lemma finset_sum_univ_dirac {α : Type*} (s : Finset α) (w : α → ℝ)
    (pts : α → EuclideanSpace ℝ (Fin 2)) :
    (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (pts k)) Set.univ =
      ∑ k ∈ s, ENNReal.ofReal (w k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]; simp

private instance isFiniteMeasure_finset_sum_dirac {α : Type*} (s : Finset α) (w : α → ℝ)
    (pts : α → EuclideanSpace ℝ (Fin 2)) :
    IsFiniteMeasure (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (pts k)) := by
  refine ⟨?_⟩
  rw [finset_sum_univ_dirac]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.ofReal_lt_top

private instance isFiniteMeasure_finDiracMix {α : Type*} [Fintype α] (w : α → ℝ)
    (pts : α → EuclideanSpace ℝ (Fin 2)) :
    IsFiniteMeasure (finDiracMix w pts) :=
  isFiniteMeasure_finset_sum_dirac Finset.univ w pts

private lemma isProbabilityMeasure_finDiracMix {α : Type*} [Fintype α] {w : α → ℝ}
    {pts : α → EuclideanSpace ℝ (Fin 2)} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    IsProbabilityMeasure (finDiracMix w pts) := by
  refine ⟨?_⟩
  rw [finDiracMix, finset_sum_univ_dirac, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw k, hsum,
    ENNReal.ofReal_one]

private lemma integrable_finDiracMix {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    (w : α → ℝ) (pts : α → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E) :
    Integrable f (finDiracMix w pts) :=
  integrable_finsetSum_measure.mpr fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma memLp_two_id_finDiracMix {α : Type*} [Fintype α] (w : α → ℝ)
    (pts : α → EuclideanSpace ℝ (Fin 2)) :
    MemLp id 2 (finDiracMix w pts) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_finDiracMix w pts fun x ↦ ‖x‖ ^ 2)

private lemma integral_finDiracMix {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : α → ℝ} (hw : ∀ k, 0 ≤ w k)
    (pts : α → EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂finDiracMix w pts = ∑ k : α, w k • f (pts k) := by
  rw [finDiracMix, integral_finsetSum_measure fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k)]

private lemma prod_finDiracMix {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ k, 0 ≤ w k)
    (pts : α → EuclideanSpace ℝ (Fin 2)) :
    (finDiracMix w pts).prod (finDiracMix w pts) =
      ∑ a : α, ∑ b : α, ENNReal.ofReal (w a * w b) • Measure.dirac (pts a, pts b) := by
  have hleft : ∀ s : Finset α,
      (∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac (pts a)).prod (finDiracMix w pts) =
        ∑ a ∈ s, (ENNReal.ofReal (w a) • Measure.dirac (pts a)).prod (finDiracMix w pts) := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Measure.add_prod, ih, Finset.sum_insert ha]
  have hright : ∀ (a : α) (s : Finset α),
      (ENNReal.ofReal (w a) • Measure.dirac (pts a)).prod
          (∑ b ∈ s, ENNReal.ofReal (w b) • Measure.dirac (pts b)) =
        ∑ b ∈ s, ENNReal.ofReal (w a * w b) • Measure.dirac (pts a, pts b) := by
    classical
    intro a s
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Measure.prod_add, ih, Finset.sum_insert hb,
        Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul,
        ← ENNReal.ofReal_mul (hw a)]
  change (∑ a ∈ Finset.univ, ENNReal.ofReal (w a) • Measure.dirac (pts a)).prod
      (finDiracMix w pts) = _
  rw [hleft Finset.univ]
  exact Finset.sum_congr rfl fun a _ ↦ hright a Finset.univ

private lemma integrable_prod_finDiracMix {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    {w : α → ℝ} (hw : ∀ k, 0 ≤ w k) (pts : α → EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    Integrable g ((finDiracMix w pts).prod (finDiracMix w pts)) := by
  rw [prod_finDiracMix hw pts]
  exact integrable_finsetSum_measure.mpr fun a _ ↦
    integrable_finsetSum_measure.mpr fun b _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_prod_finDiracMix {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w : α → ℝ} (hw : ∀ k, 0 ≤ w k)
    (pts : α → EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p, g p ∂((finDiracMix w pts).prod (finDiracMix w pts)) =
      ∑ a : α, ∑ b : α, (w a * w b) • g (pts a, pts b) := by
  rw [prod_finDiracMix hw pts, integral_finsetSum_measure fun a _ ↦
    integrable_finsetSum_measure.mpr fun b _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum_measure fun b _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mul_nonneg (hw a) (hw b))]

private lemma covMatrix_finDiracMix {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ k, 0 ≤ w k)
    (pts : α → EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    TauCeti.covMatrix (finDiracMix w pts) i j =
      ∑ k : α, w k *
        ((pts k i - ∑ l : α, w l * pts l i) * (pts k j - ∑ l : α, w l * pts l j)) := by
  rw [TauCeti.covMatrix_apply, covariance, integral_finDiracMix hw pts,
    integral_finDiracMix hw pts, integral_finDiracMix hw pts]
  simp only [smul_eq_mul]

private lemma ae_ofReal_smul_dirac_iff {w : ℝ} (hw : 0 < w) (a : EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂(ENNReal.ofReal w • Measure.dirac a), p x) ↔ p a := by
  have hw0 : ENNReal.ofReal w ≠ 0 := (ENNReal.ofReal_pos.mpr hw).ne'
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hw0, ← ae_iff, ae_dirac_eq,
    Filter.eventually_pure]

private lemma sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end FiniteDiracHelpers

/-! #### 3.3 Positively correlated 4-point law (`posCorrFourPointLaw`) -/

section PosCorrFourPointLaw

/-- Four-atom discrete probability measure on `ℝ²` supported in `{0, 1}²` with positive correlation
`24 / 25`: mass `49 / 100` at `(1, 1)` and `(0, 0)`, and mass `1 / 100` at `(1, 0)` and `(0, 1)`. -/
noncomputable def posCorrFourPointLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 1]) +
  ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 0]) +
  ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
  ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 1])

/-- Explicit definition of `posCorrFourPointLaw`. -/
theorem posCorrFourPointLaw_def :
    posCorrFourPointLaw =
      ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 1]) +
      ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 0]) +
      ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
      ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 1]) := rfl

private lemma posCorrFourPointLaw_eq_mix :
    posCorrFourPointLaw = finDiracMix ![49 / 100, 49 / 100, 1 / 100, 1 / 100]
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] := by
  rw [posCorrFourPointLaw_def, finDiracMix, Fin.sum_univ_four]; simp [add_assoc]

private lemma posCorrFourPointLaw_weights_nonneg (k : Fin 4) :
    0 ≤ (![49 / 100, 49 / 100, 1 / 100, 1 / 100] : Fin 4 → ℝ) k := by
  fin_cases k <;> norm_num

/-- `posCorrFourPointLaw` is a Borel probability measure on `ℝ²`. -/
instance isProbabilityMeasure_posCorrFourPointLaw : IsProbabilityMeasure posCorrFourPointLaw := by
  rw [posCorrFourPointLaw_eq_mix]
  exact isProbabilityMeasure_finDiracMix (fun k ↦ by fin_cases k <;> norm_num)
    (by norm_num [Fin.sum_univ_four])

/-- Every normed-group-valued function on `ℝ²` is integrable under `posCorrFourPointLaw`. -/
theorem integrable_posCorrFourPointLaw {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) : Integrable f posCorrFourPointLaw := by
  rw [posCorrFourPointLaw_eq_mix]; exact integrable_finDiracMix _ _ f

/-- `posCorrFourPointLaw` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_posCorrFourPointLaw : MemLp id 2 posCorrFourPointLaw := by
  rw [posCorrFourPointLaw_eq_mix]; exact memLp_two_id_finDiracMix _ _

/-- Closed-form Bochner integral with respect to `posCorrFourPointLaw`. -/
theorem integral_posCorrFourPointLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂posCorrFourPointLaw =
      (49 / 100 : ℝ) • f (WithLp.toLp 2 ![1, 1]) + (49 / 100 : ℝ) • f (WithLp.toLp 2 ![0, 0]) +
      (1 / 100 : ℝ) • f (WithLp.toLp 2 ![1, 0]) + (1 / 100 : ℝ) • f (WithLp.toLp 2 ![0, 1]) := by
  rw [posCorrFourPointLaw_eq_mix, integral_finDiracMix posCorrFourPointLaw_weights_nonneg,
    Fin.sum_univ_four]
  simp [add_assoc]

/-- Every normed-group-valued function on `ℝ² × ℝ²` is integrable on
`posCorrFourPointLaw.prod posCorrFourPointLaw`. -/
theorem integrable_prod_posCorrFourPointLaw {E : Type*} [NormedAddCommGroup E]
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    Integrable g (posCorrFourPointLaw.prod posCorrFourPointLaw) := by
  rw [posCorrFourPointLaw_eq_mix]
  exact integrable_prod_finDiracMix posCorrFourPointLaw_weights_nonneg _ g

/-- Closed-form double integral over `posCorrFourPointLaw.prod posCorrFourPointLaw`. -/
theorem integral_prod_posCorrFourPointLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p, g p ∂(posCorrFourPointLaw.prod posCorrFourPointLaw) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        ((![49 / 100, 49 / 100, 1 / 100, 1 / 100] : Fin 4 → ℝ) a *
          (![49 / 100, 49 / 100, 1 / 100, 1 / 100] : Fin 4 → ℝ) b) •
          g ((![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0],
                WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] : Fin 4 → _) a,
             (![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0],
                WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] : Fin 4 → _) b) := by
  rw [posCorrFourPointLaw_eq_mix]
  exact integral_prod_finDiracMix posCorrFourPointLaw_weights_nonneg _ g

@[simp, grind =]
theorem ae_posCorrFourPointLaw_iff {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂posCorrFourPointLaw, p x) ↔
      p (WithLp.toLp 2 ![1, 1]) ∧ p (WithLp.toLp 2 ![0, 0]) ∧
      p (WithLp.toLp 2 ![1, 0]) ∧ p (WithLp.toLp 2 ![0, 1]) := by
  rw [posCorrFourPointLaw_def]
  simp only [ae_add_measure_iff, ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 49 / 100),
    ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 1 / 100), and_assoc]

/-- `posCorrFourPointLaw` is almost surely supported in the non-negative orthant `ℝ_+²`. -/
theorem ae_nonneg_posCorrFourPointLaw : ∀ᵐ x ∂posCorrFourPointLaw, ∀ i, 0 ≤ x i := by
  rw [ae_posCorrFourPointLaw_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

/-- Exact mean of `posCorrFourPointLaw`: `(1 / 2, 1 / 2)`. -/
@[simp, grind =]
theorem integral_id_posCorrFourPointLaw :
    ∫ x, x ∂posCorrFourPointLaw = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  rw [integral_posCorrFourPointLaw]; ext i; fin_cases i <;> norm_num

/-- Exact covariance matrix of `posCorrFourPointLaw`: `![![1 / 4, 6 / 25], ![6 / 25, 1 / 4]]`. -/
@[simp, grind =]
theorem covMatrix_posCorrFourPointLaw :
    TauCeti.covMatrix posCorrFourPointLaw = Matrix.of ![![1 / 4, 6 / 25], ![6 / 25, 1 / 4]] := by
  ext i j
  rw [posCorrFourPointLaw_eq_mix, covMatrix_finDiracMix posCorrFourPointLaw_weights_nonneg]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four]

private lemma covMatrix_posCorrFourPointLaw_eq_conj :
    TauCeti.covMatrix posCorrFourPointLaw =
      Matrix.diagonal ![1 / 2, 1 / 2] * corr2425 * Matrix.diagonal ![1 / 2, 1 / 2] := by
  rw [covMatrix_posCorrFourPointLaw]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [corr2425, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The covariance matrix of `posCorrFourPointLaw` is positive definite. -/
theorem posDef_covMatrix_posCorrFourPointLaw : (TauCeti.covMatrix posCorrFourPointLaw).PosDef := by
  rw [covMatrix_posCorrFourPointLaw_eq_conj]
  exact PosDef.conj_diagonal posDef_corr2425 fun i ↦ by fin_cases i <;> norm_num

/-- The correlation matrix of `posCorrFourPointLaw` equals `corr2425`. -/
@[grind =]
theorem covToCorr_covMatrix_posCorrFourPointLaw :
    Matrix.covToCorr (TauCeti.covMatrix posCorrFourPointLaw) = corr2425 := by
  rw [covMatrix_posCorrFourPointLaw_eq_conj,
    PosDef.covToCorr_conj_diagonal posDef_corr2425 fun i ↦ by fin_cases i <;> norm_num,
    covToCorr_eq_self_of_diag_eq_one fun i ↦ by fin_cases i <;> rfl]

/-- Exact ZCA-cor whitening matrix of `posCorrFourPointLaw`:
`![![40 / 7, -(30 / 7)], ![-(30 / 7), 40 / 7]]`. -/
@[grind =]
theorem zcaCorrWhiten_covMatrix_posCorrFourPointLaw :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix posCorrFourPointLaw) =
      Matrix.of ![![40 / 7, -(30 / 7)], ![-(30 / 7), 40 / 7]] := by
  rw [Matrix.zcaCorrWhiten_def, covToCorr_covMatrix_posCorrFourPointLaw,
    posDefInvSqrt_corr2425, covMatrix_posCorrFourPointLaw, Matrix.varDiagInvSqrt_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, sqrt_four]

/-- Counterexample to forward orthant preservation under canonical ZCA-cor whitening
(`P^{-1/2} V^{-1/2}`): although `posCorrFourPointLaw` is a.s. non-negative with strictly positive
mean and positive-definite covariance, its ZCA-cor whitened vector is not a.s. non-negative. -/
theorem not_ae_zcaCorrWhiten_nonneg_posCorrFourPointLaw :
    ¬ (∀ᵐ x ∂posCorrFourPointLaw,
        ∀ i, 0 ≤ ((Matrix.zcaCorrWhiten
          (TauCeti.covMatrix posCorrFourPointLaw)).toEuclideanLin x) i) := by
  rw [ae_posCorrFourPointLaw_iff, zcaCorrWhiten_covMatrix_posCorrFourPointLaw]
  rintro ⟨_, _, h10, _⟩
  have h1 := h10 1
  norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Pushforward-law form: `linearWhitenLaw Matrix.zcaCorrWhiten posCorrFourPointLaw` is not almost
surely non-negative. -/
theorem not_ae_nonneg_linearWhitenLaw_zcaCorrWhiten_posCorrFourPointLaw :
    ¬ (∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten posCorrFourPointLaw, ∀ i, 0 ≤ y i) := by
  rw [ae_nonneg_linearWhitenLaw_iff]; exact not_ae_zcaCorrWhiten_nonneg_posCorrFourPointLaw

/-- Exact coordinatewise expected absolute whitened difference on
`posCorrFourPointLaw.prod posCorrFourPointLaw`: each coordinate integrates to `221 / 250 > 0`. -/
theorem integral_prod_abs_zcaCorrWhiten_sub_posCorrFourPointLaw (i : Fin 2) :
    ∫ p, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix posCorrFourPointLaw)).toEuclideanLin
        (p.1 - p.2)) i| ∂(posCorrFourPointLaw.prod posCorrFourPointLaw) = 221 / 250 := by
  let W := Matrix.zcaCorrWhiten (TauCeti.covMatrix posCorrFourPointLaw)
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let z : Fin 4 → Fin 2 → ℝ :=
    ![![10 / 7, 10 / 7], ![0, 0], ![40 / 7, -(30 / 7)], ![-(30 / 7), 40 / 7]]
  let w : Fin 4 → ℝ := ![49 / 100, 49 / 100, 1 / 100, 1 / 100]
  have hz : ∀ a : Fin 4, ∀ k : Fin 2, (W.toEuclideanLin (pts a)) k = z a k := fun a k ↦ by
    dsimp only [W, pts, z]; rw [zcaCorrWhiten_covMatrix_posCorrFourPointLaw]
    fin_cases a <;> fin_cases k <;>
      norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [integral_prod_posCorrFourPointLaw]
  have hsum : (∑ a : Fin 4, ∑ b : Fin 4, (w a * w b) • |(W.toEuclideanLin (pts a - pts b)) i|) =
      ∑ a : Fin 4, ∑ b : Fin 4, (w a * w b) * |z a i - z b i| :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [map_sub, PiLp.sub_apply, hz a i, hz b i, smul_eq_mul]
  change (∑ a : Fin 4, ∑ b : Fin 4, (w a * w b) • |(W.toEuclideanLin (pts a - pts b)) i|) = _
  rw [hsum]; fin_cases i <;> norm_num [w, z, Fin.sum_univ_four]

end PosCorrFourPointLaw

/-! #### 3.4 Negatively correlated 4-point laws (`negCorrFourPointLaw`, `signedSupportNegCorrLaw`)
-/

section NegCorrFourPointLaws

/-- Four-atom discrete probability measure on `ℝ²` supported in `{0, 1}²` with correlation `-24/25`:
mass `49 / 100` at `(1, 0)` and `(0, 1)`, and mass `1 / 100` at `(1, 1)` and `(0, 0)`. -/
noncomputable def negCorrFourPointLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
  ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 1]) +
  ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 1]) +
  ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 0])

/-- Explicit definition of `negCorrFourPointLaw`. -/
theorem negCorrFourPointLaw_def :
    negCorrFourPointLaw =
      ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 0]) +
      ENNReal.ofReal (49 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 1]) +
      ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![1, 1]) +
      ENNReal.ofReal (1 / 100) • Measure.dirac (WithLp.toLp 2 ![0, 0]) := rfl

private lemma negCorrFourPointLaw_eq_mix :
    negCorrFourPointLaw = finDiracMix ![49 / 100, 49 / 100, 1 / 100, 1 / 100]
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0]] := by
  rw [negCorrFourPointLaw_def, finDiracMix, Fin.sum_univ_four]; simp [add_assoc]

/-- `negCorrFourPointLaw` is a Borel probability measure on `ℝ²`. -/
instance isProbabilityMeasure_negCorrFourPointLaw : IsProbabilityMeasure negCorrFourPointLaw := by
  rw [negCorrFourPointLaw_eq_mix]
  exact isProbabilityMeasure_finDiracMix (fun k ↦ by fin_cases k <;> norm_num)
    (by norm_num [Fin.sum_univ_four])

/-- Every normed-group-valued function on `ℝ²` is integrable under `negCorrFourPointLaw`. -/
theorem integrable_negCorrFourPointLaw {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) : Integrable f negCorrFourPointLaw := by
  rw [negCorrFourPointLaw_eq_mix]; exact integrable_finDiracMix _ _ f

/-- `negCorrFourPointLaw` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_negCorrFourPointLaw : MemLp id 2 negCorrFourPointLaw := by
  rw [negCorrFourPointLaw_eq_mix]; exact memLp_two_id_finDiracMix _ _

/-- Closed-form Bochner integral with respect to `negCorrFourPointLaw`. -/
theorem integral_negCorrFourPointLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂negCorrFourPointLaw =
      (49 / 100 : ℝ) • f (WithLp.toLp 2 ![1, 0]) + (49 / 100 : ℝ) • f (WithLp.toLp 2 ![0, 1]) +
      (1 / 100 : ℝ) • f (WithLp.toLp 2 ![1, 1]) + (1 / 100 : ℝ) • f (WithLp.toLp 2 ![0, 0]) := by
  rw [negCorrFourPointLaw_eq_mix, integral_finDiracMix posCorrFourPointLaw_weights_nonneg,
    Fin.sum_univ_four]
  simp [add_assoc]

@[simp, grind =]
theorem ae_negCorrFourPointLaw_iff {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂negCorrFourPointLaw, p x) ↔
      p (WithLp.toLp 2 ![1, 0]) ∧ p (WithLp.toLp 2 ![0, 1]) ∧
      p (WithLp.toLp 2 ![1, 1]) ∧ p (WithLp.toLp 2 ![0, 0]) := by
  rw [negCorrFourPointLaw_def]
  simp only [ae_add_measure_iff, ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 49 / 100),
    ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 1 / 100), and_assoc]

/-- `negCorrFourPointLaw` is almost surely supported in the non-negative orthant `ℝ_+²`. -/
theorem ae_nonneg_negCorrFourPointLaw : ∀ᵐ x ∂negCorrFourPointLaw, ∀ i, 0 ≤ x i := by
  rw [ae_negCorrFourPointLaw_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

/-- Exact mean of `negCorrFourPointLaw`: `(1 / 2, 1 / 2)`. -/
@[simp, grind =]
theorem integral_id_negCorrFourPointLaw :
    ∫ x, x ∂negCorrFourPointLaw = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  rw [integral_negCorrFourPointLaw]; ext i; fin_cases i <;> norm_num

/-- Exact covariance matrix of `negCorrFourPointLaw`:
`![![1 / 4, -(6 / 25)], ![-(6 / 25), 1 / 4]]`. -/
@[simp, grind =]
theorem covMatrix_negCorrFourPointLaw :
    TauCeti.covMatrix negCorrFourPointLaw =
      Matrix.of ![![1 / 4, -(6 / 25)], ![-(6 / 25), 1 / 4]] := by
  ext i j
  rw [negCorrFourPointLaw_eq_mix, covMatrix_finDiracMix posCorrFourPointLaw_weights_nonneg]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four]

private lemma covMatrix_negCorrFourPointLaw_eq_conj :
    TauCeti.covMatrix negCorrFourPointLaw =
      Matrix.diagonal ![1 / 2, 1 / 2] * negCorr2425 * Matrix.diagonal ![1 / 2, 1 / 2] := by
  rw [covMatrix_negCorrFourPointLaw]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [negCorr2425, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The covariance matrix of `negCorrFourPointLaw` is positive definite. -/
theorem posDef_covMatrix_negCorrFourPointLaw : (TauCeti.covMatrix negCorrFourPointLaw).PosDef := by
  rw [covMatrix_negCorrFourPointLaw_eq_conj]
  exact PosDef.conj_diagonal posDef_negCorr2425 fun i ↦ by fin_cases i <;> norm_num

/-- The correlation matrix of `negCorrFourPointLaw` equals `negCorr2425`. -/
@[grind =]
theorem covToCorr_covMatrix_negCorrFourPointLaw :
    Matrix.covToCorr (TauCeti.covMatrix negCorrFourPointLaw) = negCorr2425 := by
  rw [covMatrix_negCorrFourPointLaw_eq_conj,
    PosDef.covToCorr_conj_diagonal posDef_negCorr2425 fun i ↦ by fin_cases i <;> norm_num,
    covToCorr_eq_self_of_diag_eq_one fun i ↦ by fin_cases i <;> rfl]

/-- Exact ZCA-cor whitening matrix of `negCorrFourPointLaw`:
`![![40 / 7, 30 / 7], ![30 / 7, 40 / 7]]`. -/
@[grind =]
theorem zcaCorrWhiten_covMatrix_negCorrFourPointLaw :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix negCorrFourPointLaw) =
      Matrix.of ![![40 / 7, 30 / 7], ![30 / 7, 40 / 7]] := by
  rw [Matrix.zcaCorrWhiten_def, covToCorr_covMatrix_negCorrFourPointLaw,
    posDefInvSqrt_negCorr2425, covMatrix_negCorrFourPointLaw, Matrix.varDiagInvSqrt_def]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, sqrt_four]

/-- Under the matrix `P^{1/2} V^{-1/2} = covSqrt (covToCorr Σ) * varDiagInvSqrt Σ` corresponding to
`O Λ^{-1/2} Oᵀ V^{-1/2}` when `Λ` holds the eigenvalues of `P⁻¹`, `negCorrFourPointLaw` is not
mapped into the non-negative orthant almost surely. -/
theorem not_ae_covSqrt_covToCorr_mul_varDiagInvSqrt_nonneg_negCorrFourPointLaw :
    ¬ (∀ᵐ x ∂negCorrFourPointLaw,
        ∀ i, 0 ≤ ((Matrix.covSqrt (Matrix.covToCorr (TauCeti.covMatrix negCorrFourPointLaw)) *
          Matrix.varDiagInvSqrt (TauCeti.covMatrix negCorrFourPointLaw)).toEuclideanLin x) i) := by
  have hmat : Matrix.covSqrt (Matrix.covToCorr (TauCeti.covMatrix negCorrFourPointLaw)) *
      Matrix.varDiagInvSqrt (TauCeti.covMatrix negCorrFourPointLaw) =
      Matrix.of ![![8 / 5, -(6 / 5)], ![-(6 / 5), 8 / 5]] := by
    rw [covToCorr_covMatrix_negCorrFourPointLaw, covSqrt_negCorr2425,
      covMatrix_negCorrFourPointLaw, Matrix.varDiagInvSqrt_def]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, sqrt_four]
  rw [ae_negCorrFourPointLaw_iff, hmat]
  rintro ⟨h10, _, _, _⟩
  have h1 := h10 1
  norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Uniform 4-atom probability measure on `(1/5, 1/5)`, `(3/5, 3/5)`, `(9/5, -1)`, and
`(-1, 9/5)`: it has strictly positive mean `(2/5, 2/5)` and covariance matrix `negCorr2425`
(so `P^{-1/2}` is strictly positive entrywise), its ZCA-cor whitened law is almost surely
non-negative, yet the law itself assigns mass `1/2` outside `ℝ_+²`. -/
noncomputable def signedSupportNegCorrLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![1 / 5, 1 / 5]) +
  ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![3 / 5, 3 / 5]) +
  ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![9 / 5, -1]) +
  ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![-1, 9 / 5])

/-- Explicit definition of `signedSupportNegCorrLaw`. -/
theorem signedSupportNegCorrLaw_def :
    signedSupportNegCorrLaw =
      ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![1 / 5, 1 / 5]) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![3 / 5, 3 / 5]) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![9 / 5, -1]) +
      ENNReal.ofReal (1 / 4) • Measure.dirac (WithLp.toLp 2 ![-1, 9 / 5]) := rfl

private lemma signedSupportNegCorrLaw_eq_mix :
    signedSupportNegCorrLaw = finDiracMix ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
      ![WithLp.toLp 2 ![1 / 5, 1 / 5], WithLp.toLp 2 ![3 / 5, 3 / 5],
        WithLp.toLp 2 ![9 / 5, -1], WithLp.toLp 2 ![-1, 9 / 5]] := by
  rw [signedSupportNegCorrLaw_def, finDiracMix, Fin.sum_univ_four]; simp [add_assoc]

/-- `signedSupportNegCorrLaw` is a Borel probability measure on `ℝ²`. -/
instance isProbabilityMeasure_signedSupportNegCorrLaw :
    IsProbabilityMeasure signedSupportNegCorrLaw := by
  rw [signedSupportNegCorrLaw_eq_mix]
  exact isProbabilityMeasure_finDiracMix (fun k ↦ by fin_cases k <;> norm_num)
    (by norm_num [Fin.sum_univ_four])

/-- `signedSupportNegCorrLaw` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_signedSupportNegCorrLaw : MemLp id 2 signedSupportNegCorrLaw := by
  rw [signedSupportNegCorrLaw_eq_mix]; exact memLp_two_id_finDiracMix _ _

/-- Closed-form Bochner integral with respect to `signedSupportNegCorrLaw`. -/
theorem integral_signedSupportNegCorrLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂signedSupportNegCorrLaw =
      (1 / 4 : ℝ) • f (WithLp.toLp 2 ![1 / 5, 1 / 5]) +
      (1 / 4 : ℝ) • f (WithLp.toLp 2 ![3 / 5, 3 / 5]) +
      (1 / 4 : ℝ) • f (WithLp.toLp 2 ![9 / 5, -1]) +
      (1 / 4 : ℝ) • f (WithLp.toLp 2 ![-1, 9 / 5]) := by
  rw [signedSupportNegCorrLaw_eq_mix,
    integral_finDiracMix (fun k ↦ by fin_cases k <;> norm_num),
    Fin.sum_univ_four]; simp [add_assoc]

@[simp, grind =]
theorem ae_signedSupportNegCorrLaw_iff {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂signedSupportNegCorrLaw, p x) ↔
      p (WithLp.toLp 2 ![1 / 5, 1 / 5]) ∧ p (WithLp.toLp 2 ![3 / 5, 3 / 5]) ∧
      p (WithLp.toLp 2 ![9 / 5, -1]) ∧ p (WithLp.toLp 2 ![-1, 9 / 5]) := by
  rw [signedSupportNegCorrLaw_def]
  simp only [ae_add_measure_iff, ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 1 / 4),
    and_assoc]

/-- Exact mean of `signedSupportNegCorrLaw`: `(2 / 5, 2 / 5)`. -/
@[simp, grind =]
theorem integral_id_signedSupportNegCorrLaw :
    ∫ x, x ∂signedSupportNegCorrLaw = WithLp.toLp 2 ![2 / 5, 2 / 5] := by
  rw [integral_signedSupportNegCorrLaw]; ext i; fin_cases i <;> norm_num

/-- Exact covariance matrix of `signedSupportNegCorrLaw`: `negCorr2425`. -/
@[simp, grind =]
theorem covMatrix_signedSupportNegCorrLaw :
    TauCeti.covMatrix signedSupportNegCorrLaw = negCorr2425 := by
  ext i j
  rw [signedSupportNegCorrLaw_eq_mix,
    covMatrix_finDiracMix (fun k ↦ by fin_cases k <;> norm_num)]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four, negCorr2425]

/-- The covariance matrix of `signedSupportNegCorrLaw` is positive definite. -/
theorem posDef_covMatrix_signedSupportNegCorrLaw :
    (TauCeti.covMatrix signedSupportNegCorrLaw).PosDef := by
  rw [covMatrix_signedSupportNegCorrLaw]; exact posDef_negCorr2425

/-- The whitened law `linearWhitenLaw Matrix.zcaCorrWhiten signedSupportNegCorrLaw` is almost surely
non-negative, even though `signedSupportNegCorrLaw` itself is not almost surely non-negative
(refuting the converse orthant-preservation implication even when `P^{-1/2} > 0`). -/
theorem ae_nonneg_linearWhitenLaw_and_not_ae_nonneg_signedSupportNegCorrLaw :
    (∀ᵐ y ∂linearWhitenLaw Matrix.zcaCorrWhiten signedSupportNegCorrLaw, ∀ i, 0 ≤ y i) ∧
    ¬ (∀ᵐ x ∂signedSupportNegCorrLaw, ∀ i, 0 ≤ x i) := by
  refine ⟨?_, ?_⟩
  · rw [ae_nonneg_linearWhitenLaw_iff, ae_signedSupportNegCorrLaw_iff,
      covMatrix_signedSupportNegCorrLaw, zcaCorrWhiten_negCorr2425]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;>
      norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ae_signedSupportNegCorrLaw_iff]
    rintro ⟨_, _, h2, _⟩; have h := h2 1; norm_num at h

end NegCorrFourPointLaws

/-! #### 3.5 Three-point rational law (`giniExceedsOneLaw`) -/

section GiniExceedsOneLaw

/-- Three-atom non-negative rational probability measure on `ℝ²` assigning mass `144 / 169` to
`(0, 0)`, `16 / 169` to `(169 / 60, 13 / 4)`, and `9 / 169` to `(169 / 60, 26 / 15)`. It has
strictly positive mean `(5 / 12, 2 / 5)`, covariance matrix `corr2425`, strictly positive
whitened mean `(1 / 3, 1 / 4)`, and signed whitened support. -/
noncomputable def giniExceedsOneLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal (144 / 169) • Measure.dirac (WithLp.toLp 2 ![0, 0]) +
  ENNReal.ofReal (16 / 169) • Measure.dirac (WithLp.toLp 2 ![169 / 60, 13 / 4]) +
  ENNReal.ofReal (9 / 169) • Measure.dirac (WithLp.toLp 2 ![169 / 60, 26 / 15])

/-- Explicit definition of `giniExceedsOneLaw`. -/
theorem giniExceedsOneLaw_def : giniExceedsOneLaw =
    ENNReal.ofReal (144 / 169) • Measure.dirac (WithLp.toLp 2 ![0, 0]) +
    ENNReal.ofReal (16 / 169) • Measure.dirac (WithLp.toLp 2 ![169 / 60, 13 / 4]) +
    ENNReal.ofReal (9 / 169) • Measure.dirac (WithLp.toLp 2 ![169 / 60, 26 / 15]) := rfl

private lemma giniExceedsOneLaw_eq_mix :
    giniExceedsOneLaw = finDiracMix ![144 / 169, 16 / 169, 9 / 169]
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![169 / 60, 13 / 4],
        WithLp.toLp 2 ![169 / 60, 26 / 15]] := by
  rw [giniExceedsOneLaw_def, finDiracMix, Fin.sum_univ_three]; simp [add_assoc]

private lemma giniExceedsOneLaw_weights_nonneg (k : Fin 3) :
    0 ≤ (![144 / 169, 16 / 169, 9 / 169] : Fin 3 → ℝ) k := by fin_cases k <;> norm_num

/-- `giniExceedsOneLaw` is a Borel probability measure on `ℝ²`. -/
instance isProbabilityMeasure_giniExceedsOneLaw : IsProbabilityMeasure giniExceedsOneLaw := by
  rw [giniExceedsOneLaw_eq_mix]
  exact isProbabilityMeasure_finDiracMix giniExceedsOneLaw_weights_nonneg
    (by norm_num [Fin.sum_univ_three])

/-- Every normed-group-valued function on `ℝ²` is integrable under `giniExceedsOneLaw`. -/
theorem integrable_giniExceedsOneLaw {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin 2) → E) : Integrable f giniExceedsOneLaw := by
  rw [giniExceedsOneLaw_eq_mix]; exact integrable_finDiracMix _ _ f

/-- `giniExceedsOneLaw` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_giniExceedsOneLaw : MemLp id 2 giniExceedsOneLaw := by
  rw [giniExceedsOneLaw_eq_mix]; exact memLp_two_id_finDiracMix _ _

/-- Closed-form Bochner integral with respect to `giniExceedsOneLaw`. -/
theorem integral_giniExceedsOneLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ x, f x ∂giniExceedsOneLaw =
      (144 / 169 : ℝ) • f (WithLp.toLp 2 ![0, 0]) +
      (16 / 169 : ℝ) • f (WithLp.toLp 2 ![169 / 60, 13 / 4]) +
      (9 / 169 : ℝ) • f (WithLp.toLp 2 ![169 / 60, 26 / 15]) := by
  rw [giniExceedsOneLaw_eq_mix, integral_finDiracMix giniExceedsOneLaw_weights_nonneg,
    Fin.sum_univ_three]
  simp [add_assoc]

/-- Every normed-group-valued function on `ℝ² × ℝ²` is integrable on
`giniExceedsOneLaw.prod giniExceedsOneLaw`. -/
theorem integrable_prod_giniExceedsOneLaw {E : Type*} [NormedAddCommGroup E]
    (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    Integrable g (giniExceedsOneLaw.prod giniExceedsOneLaw) := by
  rw [giniExceedsOneLaw_eq_mix]
  exact integrable_prod_finDiracMix giniExceedsOneLaw_weights_nonneg _ g

/-- Closed-form double integral over `giniExceedsOneLaw.prod giniExceedsOneLaw`. -/
theorem integral_prod_giniExceedsOneLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → E) :
    ∫ p, g p ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((![144 / 169, 16 / 169, 9 / 169] : Fin 3 → ℝ) a *
          (![144 / 169, 16 / 169, 9 / 169] : Fin 3 → ℝ) b) •
          g ((![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![169 / 60, 13 / 4],
                WithLp.toLp 2 ![169 / 60, 26 / 15]] : Fin 3 → _) a,
             (![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![169 / 60, 13 / 4],
                WithLp.toLp 2 ![169 / 60, 26 / 15]] : Fin 3 → _) b) := by
  rw [giniExceedsOneLaw_eq_mix]
  exact integral_prod_finDiracMix giniExceedsOneLaw_weights_nonneg _ g

@[simp, grind =]
theorem ae_giniExceedsOneLaw_iff {p : EuclideanSpace ℝ (Fin 2) → Prop} :
    (∀ᵐ x ∂giniExceedsOneLaw, p x) ↔
      p (WithLp.toLp 2 ![0, 0]) ∧ p (WithLp.toLp 2 ![169 / 60, 13 / 4]) ∧
      p (WithLp.toLp 2 ![169 / 60, 26 / 15]) := by
  rw [giniExceedsOneLaw_def]
  simp only [ae_add_measure_iff, ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 144 / 169),
    ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 16 / 169),
    ae_ofReal_smul_dirac_iff (by norm_num : (0 : ℝ) < 9 / 169), and_assoc]

/-- `giniExceedsOneLaw` is almost surely supported in the non-negative orthant `ℝ_+²`. -/
theorem ae_nonneg_giniExceedsOneLaw : ∀ᵐ x ∂giniExceedsOneLaw, ∀ i, 0 ≤ x i := by
  rw [ae_giniExceedsOneLaw_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num

/-- Exact mean of `giniExceedsOneLaw`: `(5 / 12, 2 / 5)`. -/
@[simp, grind =]
theorem integral_id_giniExceedsOneLaw :
    ∫ x, x ∂giniExceedsOneLaw = WithLp.toLp 2 ![5 / 12, 2 / 5] := by
  rw [integral_giniExceedsOneLaw]; ext i; fin_cases i <;> norm_num

/-- Exact covariance matrix of `giniExceedsOneLaw`: `corr2425`. -/
@[simp, grind =]
theorem covMatrix_giniExceedsOneLaw : TauCeti.covMatrix giniExceedsOneLaw = corr2425 := by
  ext i j
  rw [giniExceedsOneLaw_eq_mix, covMatrix_finDiracMix giniExceedsOneLaw_weights_nonneg]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, corr2425]

/-- The covariance matrix of `giniExceedsOneLaw` is positive definite. -/
theorem posDef_covMatrix_giniExceedsOneLaw : (TauCeti.covMatrix giniExceedsOneLaw).PosDef := by
  rw [covMatrix_giniExceedsOneLaw]; exact posDef_corr2425

/-- Exact ZCA-cor whitening matrix of `giniExceedsOneLaw`:
`![![20 / 7, -(15 / 7)], ![-(15 / 7), 20 / 7]]`. -/
@[grind =]
theorem zcaCorrWhiten_covMatrix_giniExceedsOneLaw :
    Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw) =
      Matrix.of ![![20 / 7, -(15 / 7)], ![-(15 / 7), 20 / 7]] := by
  rw [covMatrix_giniExceedsOneLaw, zcaCorrWhiten_corr2425]

/-- Exact ZCA-cor whitened mean of `giniExceedsOneLaw`: `(1 / 3, 1 / 4)`. -/
theorem zcaCorrWhiten_integral_id_giniExceedsOneLaw :
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (∫ x, x ∂giniExceedsOneLaw) = WithLp.toLp 2 ![1 / 3, 1 / 4] := by
  rw [zcaCorrWhiten_covMatrix_giniExceedsOneLaw, integral_id_giniExceedsOneLaw]
  ext i
  fin_cases i <;> norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact ZCA-cor whitened values on the three support atoms of `giniExceedsOneLaw`:
`(0, 0)`, `(13 / 12, 13 / 4)`, and `(13 / 3, -13 / 12)`. -/
theorem zcaCorrWhiten_atoms_giniExceedsOneLaw :
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (WithLp.toLp 2 ![0, 0]) = WithLp.toLp 2 ![0, 0] ∧
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (WithLp.toLp 2 ![169 / 60, 13 / 4]) = WithLp.toLp 2 ![13 / 12, 13 / 4] ∧
    (Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (WithLp.toLp 2 ![169 / 60, 26 / 15]) = WithLp.toLp 2 ![13 / 3, -(13 / 12)] := by
  rw [zcaCorrWhiten_covMatrix_giniExceedsOneLaw]
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;>
    norm_num [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])

/-- `giniExceedsOneLaw` is not mapped into the non-negative orthant almost surely under canonical
ZCA-cor whitening (`-(13 / 12) < 0` on the third atom of weight `9 / 169`). -/
theorem not_ae_zcaCorrWhiten_nonneg_giniExceedsOneLaw :
    ¬ (∀ᵐ x ∂giniExceedsOneLaw,
        ∀ i, 0 ≤ ((Matrix.zcaCorrWhiten
          (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin x) i) := by
  rw [ae_giniExceedsOneLaw_iff]; rintro ⟨_, _, h2⟩; have h := h2 1
  rw [zcaCorrWhiten_atoms_giniExceedsOneLaw.2.2] at h; norm_num at h

/-- Exact coordinatewise and total expected `ℓ¹` whitened pairwise differences on
`giniExceedsOneLaw.prod giniExceedsOneLaw`: `1320 / 2197`, `1464 / 2197`, and `2784 / 2197`. -/
theorem integral_prod_abs_zcaCorrWhiten_sub_giniExceedsOneLaw :
    (∫ p, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (p.1 - p.2)) 0| ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) = 1320 / 2197) ∧
    (∫ p, |((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
        (p.1 - p.2)) 1| ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) = 1464 / 2197) ∧
    (∫ p, ∑ i : Fin 2,
        |((Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)).toEuclideanLin
          (p.1 - p.2)) i| ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) = 2784 / 2197) := by
  let W := Matrix.zcaCorrWhiten (TauCeti.covMatrix giniExceedsOneLaw)
  let w : Fin 3 → ℝ := ![144 / 169, 16 / 169, 9 / 169]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![169 / 60, 13 / 4], WithLp.toLp 2 ![169 / 60, 26 / 15]]
  let z : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![13 / 12, 13 / 4], ![13 / 3, -(13 / 12)]]
  have hatoms := zcaCorrWhiten_atoms_giniExceedsOneLaw
  have hz : ∀ a : Fin 3, ∀ k : Fin 2, (W.toEuclideanLin (pts a)) k = z a k := fun a k ↦ by
    fin_cases a
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hatoms.1
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hatoms.2.1
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hatoms.2.2
  have hcoord : ∀ k : Fin 2,
      ∫ p, |(W.toEuclideanLin (p.1 - p.2)) k| ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) =
        ∑ a : Fin 3, ∑ b : Fin 3, (w a * w b) * |z a k - z b k| := fun k ↦ by
    rw [integral_prod_giniExceedsOneLaw]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (w a * w b) • |(W.toEuclideanLin (pts a - pts b)) k| = _
    rw [map_sub, PiLp.sub_apply, hz a k, hz b k, smul_eq_mul]
  have h0 : ∫ p, |(W.toEuclideanLin (p.1 - p.2)) 0| ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) =
      1320 / 2197 := by rw [hcoord 0]; norm_num [w, z, Fin.sum_univ_three]
  have h1 : ∫ p, |(W.toEuclideanLin (p.1 - p.2)) 1| ∂(giniExceedsOneLaw.prod giniExceedsOneLaw) =
      1464 / 2197 := by rw [hcoord 1]; norm_num [w, z, Fin.sum_univ_three]
  refine ⟨h0, h1, ?_⟩
  simp_rw [Fin.sum_univ_two]
  rw [integral_add (integrable_prod_giniExceedsOneLaw _) (integrable_prod_giniExceedsOneLaw _),
    h0, h1]; norm_num

end GiniExceedsOneLaw

end Papers.arxiv_2409_10119
