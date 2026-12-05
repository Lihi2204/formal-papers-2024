module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brian Knaeble, R. Mitchell Hughes,
George Rudolph, Mark A. Abramson, and Daniel Razo, "Branch and Bound to Assess Stability
of Regression Coefficients in Uncertain Models", arXiv:2408.09634 (v1, 2024-08-18),
https://arxiv.org/abs/2408.09634. Original paper copyright (c) 2024 Brian Knaeble,
R. Mitchell Hughes, George Rudolph, Mark A. Abramson, and Daniel Razo, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or licensor is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.ConfoundingInterval

/-!
# Least-Squares Projections, Correlation Parameters, and Adjusted Slopes

Formalization of the Section 2 regression operators, covariance/correlation parameters, and
adjusted slope definitions from Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson,
and Daniel Razo, *"Branch and Bound to Assess Stability of Regression Coefficients in Uncertain
Models"* (`arXiv:2408.09634v1`, Section 2, `\label{methods}`, `\label{tab1a}`).

Built directly on canonical `ProbabilityTheory` linear-model carriers: `singleCol`,
`Matrix.fromCols`, `multipleOlsEstimate`, `multipleOlsResidual`, `residualizeMatrix`,
`uncenteredCorr`, `olsProjR2`, `olsProjCorr`, `sampleVariance`, `sampleStdDev`,
`empiricalCorrelation`, and `olsSlope`.

## Main declarations

- `Papers.arxiv_2408_09634.IsMeanZero`, `Papers.arxiv_2408_09634.submatrixCols`,
  `Papers.arxiv_2408_09634.card_add_card_le_of_disjoint`,
  `Papers.arxiv_2408_09634.augDesign`, `Papers.arxiv_2408_09634.blockCovariates`:
  mean-zero vector predicate $\sum_i v_i = 0$, column submatrices $s[, I]$, disjoint index
  cardinality bound $p_w + p_z \le p$, augmented design $[x \;\; U]$, and two-block covariate
  matrix $[w \;\; z]$.
- `Papers.arxiv_2408_09634.fittedVec`, `Papers.arxiv_2408_09634.residualVec`,
  `Papers.arxiv_2408_09634.fittedMat`, `Papers.arxiv_2408_09634.residualMat`,
  `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_submatrix_equiv`:
  fitted vectors $\hat{v}_w$, residual vectors $v - \hat{v}_w$, fitted matrices $\hat{z}_w$, and
  residual matrices $z - \hat{z}_w$, with idempotence, orthogonality, Pythagorean decomposition,
  column-reindexing invariance, and mean-zero preservation.
- `Papers.arxiv_2408_09634.vecVar`, `Papers.arxiv_2408_09634.vecStdDev`,
  `Papers.arxiv_2408_09634.vecCorr`, `Papers.arxiv_2408_09634.coeffDet`,
  `Papers.arxiv_2408_09634.multCorr`, `Papers.arxiv_2408_09634.fittedCorr`,
  `Papers.arxiv_2408_09634.simpleSlope`, `Papers.arxiv_2408_09634.adjSlope`,
  `Papers.arxiv_2408_09634.covSlopes`: variance $\sigma^2$, standard deviation $\sigma$,
  correlation $\rho$, coefficient of determination $R^2_{U, v}$, multiple correlation $R_{U, v}$,
  fitted correlation $\hat{\rho}_{u, v}(U)$, simple slope $\beta_{x, y; \emptyset}$, and adjusted
  slope $\beta_{x, y; U}$ with bridges to `ProbabilityTheory`.

## Source correspondence

From `main.tex` (`arXiv:2408.09634v1`):

- `\label{methods}`, `\label{tab1a}` (Section 2, lines 116--139): `IsMeanZero`, `submatrixCols`,
  `card_add_card_le_of_disjoint`, `augDesign`, `blockCovariates`, `fittedVec`, `residualVec`,
  `fittedMat`, `residualMat`, `vecVar`, `vecStdDev`, `vecCorr`, `coeffDet`, `multCorr`,
  `fittedCorr`, `simpleSlope`, `adjSlope`, `covSlopes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2408_09634

/-! ### Mean-Zero Vectors, Submatrices, and Block Design Matrices -/

section MeanZeroAndDesignMatrices

variable {ι κ α γ : Type*}

/-- A vector `v : ι → ℝ` is mean-zero if the sum of its entries vanishes ($\sum_{i \in \iota} v_i
= 0$). -/
def IsMeanZero [Fintype ι] (v : ι → ℝ) : Prop := ∑ i : ι, v i = 0

lemma isMeanZero_def [Fintype ι] (v : ι → ℝ) : IsMeanZero v = (∑ i : ι, v i = 0) := by rfl

@[simp, grind =]
lemma isMeanZero_iff [Fintype ι] (v : ι → ℝ) : IsMeanZero v ↔ ∑ i : ι, v i = 0 := by rfl

lemma isMeanZero_zero [Fintype ι] : IsMeanZero (0 : ι → ℝ) := by simp

lemma IsMeanZero.add [Fintype ι] {u v : ι → ℝ} (hu : IsMeanZero u) (hv : IsMeanZero v) :
    IsMeanZero (u + v) := by
  rw [isMeanZero_iff, Pi.add_def, Finset.sum_add_distrib, hu, hv, add_zero]

lemma IsMeanZero.sub [Fintype ι] {u v : ι → ℝ} (hu : IsMeanZero u) (hv : IsMeanZero v) :
    IsMeanZero (u - v) := by
  rw [isMeanZero_iff, Pi.sub_def, Finset.sum_sub_distrib, hu, hv, sub_zero]

lemma IsMeanZero.smul [Fintype ι] {v : ι → ℝ} (c : ℝ) (hv : IsMeanZero v) :
    IsMeanZero (c • v) := by
  rw [isMeanZero_iff]
  change ∑ i : ι, c * v i = 0
  rw [← Finset.mul_sum, hv, mul_zero]

lemma IsMeanZero.neg [Fintype ι] {v : ι → ℝ} (hv : IsMeanZero v) : IsMeanZero (-v) := by
  rw [isMeanZero_iff]
  change ∑ i : ι, -v i = 0
  rw [Finset.sum_neg_distrib, hv, neg_zero]

/-- On any finite index type, `IsMeanZero v` is equivalent to `sampleMean v = 0`. -/
theorem isMeanZero_iff_sampleMean_eq_zero [Fintype ι] (v : ι → ℝ) :
    IsMeanZero v ↔ ProbabilityTheory.sampleMean v = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [isMeanZero_iff, ProbabilityTheory.sampleMean_apply]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [isMeanZero_iff, ProbabilityTheory.sampleMean_apply, div_eq_zero_iff]
    simp [hcard]

/-- Centering any vector via `ProbabilityTheory.centerVec` produces a mean-zero vector. -/
theorem isMeanZero_centerVec [Fintype ι] (v : ι → ℝ) :
    IsMeanZero (ProbabilityTheory.centerVec v) :=
  ProbabilityTheory.sum_centerVec v

/-- Column submatrix $s[, I] \in \mathbb{R}^{\iota \times I}$ extracted from a covariate matrix
`s : Matrix ι κ ℝ` over a finite column subset `I : Finset κ`. -/
def submatrixCols (s : Matrix ι κ ℝ) (I : Finset κ) : Matrix ι I ℝ :=
  s.submatrix id (Subtype.val : I → κ)

lemma submatrixCols_def (s : Matrix ι κ ℝ) (I : Finset κ) :
    submatrixCols s I = s.submatrix id (Subtype.val : I → κ) := by rfl

@[simp, grind =]
lemma submatrixCols_apply (s : Matrix ι κ ℝ) (I : Finset κ) (i : ι) (j : I) :
    submatrixCols s I i j = s i j.1 := by rfl

/-- Disjoint covariate column index subsets `I_w` and `I_z` of a finite covariate index type `κ`
satisfy $p_w + p_z \le p$ (`I_w.card + I_z.card ≤ Fintype.card κ`). -/
theorem card_add_card_le_of_disjoint [Fintype κ] {I_w I_z : Finset κ} (h : Disjoint I_w I_z) :
    I_w.card + I_z.card ≤ Fintype.card κ := by
  classical
  rw [← Finset.card_union_of_disjoint h]
  exact Finset.card_le_univ (I_w ∪ I_z)

/-- Augmented design matrix $[x \;\; U] \in \mathbb{R}^{\iota \times (\mathrm{Unit} \oplus \alpha)}$
pairing the primary explanatory column `x : ι → ℝ` (at `Sum.inl ()`) with the covariate matrix
`U : Matrix ι α ℝ` (at `Sum.inr j`), realized directly via `Matrix.fromCols` and
`ProbabilityTheory.singleCol`. -/
def augDesign (x : ι → ℝ) (U : Matrix ι α ℝ) : Matrix ι (Unit ⊕ α) ℝ :=
  Matrix.fromCols (ProbabilityTheory.singleCol x) U

lemma augDesign_def (x : ι → ℝ) (U : Matrix ι α ℝ) :
    augDesign x U = Matrix.fromCols (ProbabilityTheory.singleCol x) U := by rfl

@[simp, grind =]
lemma augDesign_apply_inl (x : ι → ℝ) (U : Matrix ι α ℝ) (i : ι) (u : Unit) :
    augDesign x U i (Sum.inl u) = x i := by rfl

@[simp, grind =]
lemma augDesign_apply_inr (x : ι → ℝ) (U : Matrix ι α ℝ) (i : ι) (j : α) :
    augDesign x U i (Sum.inr j) = U i j := by rfl

/-- Matrix-vector product decomposition for `augDesign x U`:
$[x \;\; U] \beta = \beta_{\mathrm{inl}\,()} x + U \beta_{\mathrm{inr}}$. -/
theorem augDesign_mulVec [Fintype α] (x : ι → ℝ) (U : Matrix ι α ℝ) (β : Unit ⊕ α → ℝ) :
    augDesign x U *ᵥ β = β (Sum.inl ()) • x + U *ᵥ (β ∘ Sum.inr) := by
  rw [augDesign_def, Matrix.fromCols_mulVec, ProbabilityTheory.singleCol_mulVec]; rfl

/-- Reindexing the covariate columns of `augDesign x U` along `e : α₁ ≃ α₂`. -/
theorem augDesign_submatrix_equiv {α₁ α₂ : Type*} (e : α₁ ≃ α₂) (x : ι → ℝ)
    (U : Matrix ι α₂ ℝ) :
    augDesign x (U.submatrix id e) =
      (augDesign x U).submatrix id (Equiv.sumCongr (Equiv.refl Unit) e) := by
  ext i (u | j) <;> rfl

/-- Horizontal concatenation $[w \;\; z] \in \mathbb{R}^{\iota \times (\alpha \oplus \gamma)}$ of
two covariate blocks `w : Matrix ι α ℝ` and `z : Matrix ι γ ℝ`. -/
def blockCovariates (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) : Matrix ι (α ⊕ γ) ℝ :=
  Matrix.fromCols w z

lemma blockCovariates_def (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    blockCovariates w z = Matrix.fromCols w z := by rfl

@[simp, grind =]
lemma blockCovariates_apply_inl (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (i : ι) (j : α) :
    blockCovariates w z i (Sum.inl j) = w i j := by rfl

@[simp, grind =]
lemma blockCovariates_apply_inr (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (i : ι) (k : γ) :
    blockCovariates w z i (Sum.inr k) = z i k := by rfl

/-- Matrix-vector product decomposition for `blockCovariates w z`:
$[w \;\; z] \beta = w \beta_{\mathrm{inl}} + z \beta_{\mathrm{inr}}$. -/
theorem blockCovariates_mulVec [Fintype α] [Fintype γ] (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ)
    (β : α ⊕ γ → ℝ) :
    blockCovariates w z *ᵥ β = w *ᵥ (β ∘ Sum.inl) + z *ᵥ (β ∘ Sum.inr) := by
  rw [blockCovariates_def, Matrix.fromCols_mulVec]

end MeanZeroAndDesignMatrices

/-! ### Least-Squares Fitted Projections and Residuals -/

section FittedAndResidualProjections

variable {ι α γ : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- Least-squares fitted vector $\hat{v}_w = w(w^{\mathsf{T}} w)^{-1} w^{\mathsf{T}} v$ obtained by
regressing `v : ι → ℝ` onto the columns of `w : Matrix ι α ℝ`. -/
noncomputable def fittedVec (w : Matrix ι α ℝ) (v : ι → ℝ) : ι → ℝ :=
  w *ᵥ ProbabilityTheory.multipleOlsEstimate w v

lemma fittedVec_def (w : Matrix ι α ℝ) (v : ι → ℝ) :
    fittedVec w v = w *ᵥ ProbabilityTheory.multipleOlsEstimate w v := by rfl

@[simp, grind =]
lemma fittedVec_apply (w : Matrix ι α ℝ) (v : ι → ℝ) (i : ι) :
    fittedVec w v i = (w *ᵥ ProbabilityTheory.multipleOlsEstimate w v) i := by rfl

/-- Least-squares residual vector $v - \hat{v}_w$ after regressing `v : ι → ℝ` onto `w`,
coinciding with `ProbabilityTheory.multipleOlsResidual w v`. -/
noncomputable def residualVec (w : Matrix ι α ℝ) (v : ι → ℝ) : ι → ℝ :=
  ProbabilityTheory.multipleOlsResidual w v

lemma residualVec_eq_multipleOlsResidual (w : Matrix ι α ℝ) (v : ι → ℝ) :
    residualVec w v = ProbabilityTheory.multipleOlsResidual w v := by rfl

lemma residualVec_def (w : Matrix ι α ℝ) (v : ι → ℝ) : residualVec w v = v - fittedVec w v := by
  ext i; rfl

@[simp, grind =]
lemma residualVec_apply (w : Matrix ι α ℝ) (v : ι → ℝ) (i : ι) :
    residualVec w v i = v i - fittedVec w v i := by rfl

/-- Additive decomposition $\hat{v}_w + (v - \hat{v}_w) = v$. -/
@[simp]
lemma fittedVec_add_residualVec (w : Matrix ι α ℝ) (v : ι → ℝ) :
    fittedVec w v + residualVec w v = v := by
  rw [residualVec_def, add_sub_cancel]

/-- Matrix of fitted values $\hat{z}_w \in \mathbb{R}^{\iota \times \gamma}$ whose columns are the
least-squares projections of the columns of `z` onto `w`. -/
noncomputable def fittedMat (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) : Matrix ι γ ℝ :=
  Matrix.of fun i k ↦ fittedVec w (fun r ↦ z r k) i

lemma fittedMat_def (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    fittedMat w z = Matrix.of fun i k ↦ fittedVec w (fun r ↦ z r k) i := by rfl

@[simp, grind =]
lemma fittedMat_apply (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (i : ι) (k : γ) :
    fittedMat w z i k = fittedVec w (fun r ↦ z r k) i := by rfl

lemma fittedMat_col (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (k : γ) :
    (fun i ↦ fittedMat w z i k) = fittedVec w (fun i ↦ z i k) := by rfl

/-- Closed-form matrix product identity $\hat{z}_w = w ((w^{\mathsf{T}} w)^{-1} (w^{\mathsf{T}} z))$
from Section 2 of the paper. -/
theorem fittedMat_eq_mul (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    fittedMat w z = w * ((ProbabilityTheory.gramMatrix w)⁻¹ * (wᵀ * z)) := by
  ext i k
  simp only [fittedMat_apply, fittedVec_apply, ProbabilityTheory.multipleOlsEstimate_def,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- Matrix of residual column vectors $z - \hat{z}_w \in \mathbb{R}^{\iota \times \gamma}$ after
regressing each column of `z` onto `w`, coinciding with `ProbabilityTheory.residualizeMatrix`. -/
noncomputable def residualMat (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) : Matrix ι γ ℝ :=
  ProbabilityTheory.residualizeMatrix w z

lemma residualMat_eq_residualizeMatrix (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    residualMat w z = ProbabilityTheory.residualizeMatrix w z := by rfl

lemma residualMat_def (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    residualMat w z = z - fittedMat w z := by
  ext i k; rfl

@[simp, grind =]
lemma residualMat_apply (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (i : ι) (k : γ) :
    residualMat w z i k = z i k - fittedMat w z i k := by rfl

lemma residualMat_col (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (k : γ) :
    (fun i ↦ residualMat w z i k) = residualVec w (fun i ↦ z i k) := by rfl

/-- Additivity of `fittedVec w` in the response vector. -/
theorem fittedVec_add (w : Matrix ι α ℝ) (u v : ι → ℝ) :
    fittedVec w (u + v) = fittedVec w u + fittedVec w v := by
  rw [fittedVec_def, ProbabilityTheory.multipleOlsEstimate_add, Matrix.mulVec_add,
    ← fittedVec_def, ← fittedVec_def]

/-- Scalar homogeneity of `fittedVec w` in the response vector. -/
theorem fittedVec_smul (w : Matrix ι α ℝ) (c : ℝ) (v : ι → ℝ) :
    fittedVec w (c • v) = c • fittedVec w v := by
  rw [fittedVec_def, ProbabilityTheory.multipleOlsEstimate_smul, Matrix.mulVec_smul,
    ← fittedVec_def]

/-- Subtraction linearity of `fittedVec w`. -/
theorem fittedVec_sub (w : Matrix ι α ℝ) (u v : ι → ℝ) :
    fittedVec w (u - v) = fittedVec w u - fittedVec w v := by
  rw [sub_eq_add_neg, fittedVec_add, show (-v) = (-1 : ℝ) • v by simp, fittedVec_smul,
    neg_one_smul, ← sub_eq_add_neg]

@[simp]
theorem fittedVec_zero (w : Matrix ι α ℝ) : fittedVec w 0 = 0 := by
  simpa using fittedVec_smul w 0 (0 : ι → ℝ)

/-- Additivity of `residualVec w` in the response vector. -/
theorem residualVec_add (w : Matrix ι α ℝ) (u v : ι → ℝ) :
    residualVec w (u + v) = residualVec w u + residualVec w v := by
  rw [residualVec_def, residualVec_def, residualVec_def, fittedVec_add]; abel

/-- Scalar homogeneity of `residualVec w` in the response vector. -/
theorem residualVec_smul (w : Matrix ι α ℝ) (c : ℝ) (v : ι → ℝ) :
    residualVec w (c • v) = c • residualVec w v := by
  rw [residualVec_def, residualVec_def, fittedVec_smul, smul_sub]

/-- Subtraction linearity of `residualVec w`. -/
theorem residualVec_sub (w : Matrix ι α ℝ) (u v : ι → ℝ) :
    residualVec w (u - v) = residualVec w u - residualVec w v := by
  rw [residualVec_def, residualVec_def, residualVec_def, fittedVec_sub]; abel

@[simp]
theorem residualVec_zero (w : Matrix ι α ℝ) : residualVec w 0 = 0 := by
  rw [residualVec_def, fittedVec_zero, sub_self]

@[simp]
theorem fittedVec_of_isEmpty [IsEmpty α] (w : Matrix ι α ℝ) (v : ι → ℝ) : fittedVec w v = 0 := by
  ext i; simp [fittedVec_apply, Matrix.mulVec, dotProduct]

@[simp]
theorem residualVec_of_isEmpty [IsEmpty α] (w : Matrix ι α ℝ) (v : ι → ℝ) :
    residualVec w v = v := by
  rw [residualVec_def, fittedVec_of_isEmpty, sub_zero]

@[simp]
theorem fittedMat_of_isEmpty [IsEmpty α] (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    fittedMat w z = 0 := by
  ext i k; rw [fittedMat_apply, fittedVec_of_isEmpty, Pi.zero_apply, Matrix.zero_apply]

@[simp]
theorem residualMat_of_isEmpty [IsEmpty α] (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    residualMat w z = z := by
  rw [residualMat_def, fittedMat_of_isEmpty, sub_zero]

/-- Multiplying `fittedMat w z` by a coefficient vector `c` projects `z *ᵥ c` onto `w`. -/
theorem fittedMat_mulVec [Fintype γ] (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (c : γ → ℝ) :
    fittedMat w z *ᵥ c = fittedVec w (z *ᵥ c) := by
  rw [fittedMat_eq_mul, fittedVec_def, ProbabilityTheory.multipleOlsEstimate_def,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Multiplying `residualMat w z` by a coefficient vector `c` takes the `w`-residual of `z *ᵥ c`. -/
theorem residualMat_mulVec [Fintype γ] (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) (c : γ → ℝ) :
    residualMat w z *ᵥ c = residualVec w (z *ᵥ c) := by
  rw [residualMat_def, Matrix.sub_mulVec, fittedMat_mulVec, residualVec_def]

section SubmatrixEquiv

variable {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]

/-- Reindexing the columns of `U` along an equivalence `e : α₁ ≃ α₂` preserves Gram determinant
invertibility. -/
theorem isUnit_det_gramMatrix_submatrix_equiv (e : α₁ ≃ α₂) (U : Matrix ι α₂ ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (U.submatrix id e)).det ↔
      IsUnit (ProbabilityTheory.gramMatrix U).det :=
  ProbabilityTheory.isUnit_det_gramMatrix_submatrix_equiv e.symm U

/-- Reindexing the columns of `U` along an equivalence `e : α₁ ≃ α₂` leaves `fittedVec` unchanged.
-/
theorem fittedVec_submatrix_equiv (e : α₁ ≃ α₂) (U : Matrix ι α₂ ℝ) (v : ι → ℝ) :
    fittedVec (U.submatrix id e) v = fittedVec U v := by
  ext i
  have hsub : U.submatrix id e = U.submatrix id e.symm.symm := by simp
  rw [fittedVec_apply, fittedVec_apply, hsub]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  simp_rw [ProbabilityTheory.multipleOlsEstimate_submatrix_equiv e.symm U v, Equiv.symm_symm]
  exact e.sum_comp fun j ↦ U i j * ProbabilityTheory.multipleOlsEstimate U v j

/-- Reindexing the columns of `U` along an equivalence `e : α₁ ≃ α₂` leaves `residualVec`
unchanged. -/
theorem residualVec_submatrix_equiv (e : α₁ ≃ α₂) (U : Matrix ι α₂ ℝ) (v : ι → ℝ) :
    residualVec (U.submatrix id e) v = residualVec U v :=
  ProbabilityTheory.multipleOlsResidual_submatrix_equiv e.symm U v

end SubmatrixEquiv

/-- If every column of `w` is mean-zero, then `fittedVec w v` is unconditionally mean-zero. -/
theorem IsMeanZero.fittedVec {w : Matrix ι α ℝ}
    (hw_mean : ∀ j : α, IsMeanZero (fun i ↦ w i j)) (v : ι → ℝ) :
    IsMeanZero (fittedVec w v) := by
  rw [isMeanZero_iff]
  simp only [fittedVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul, hw_mean j, zero_mul]

/-- If every column of `w` is mean-zero and `v` is mean-zero, then `residualVec w v` is mean-zero.
-/
theorem IsMeanZero.residualVec {w : Matrix ι α ℝ}
    (hw_mean : ∀ j : α, IsMeanZero (fun i ↦ w i j)) {v : ι → ℝ} (hv : IsMeanZero v) :
    IsMeanZero (residualVec w v) :=
  hv.sub (IsMeanZero.fittedVec hw_mean v)

/-! ### Full-Rank Orthogonal Projection Identities -/

/-- Under full column rank (`IsUnit (gramMatrix w).det`), `fittedVec w` fixes every vector in the
column space of `w`. -/
theorem fittedVec_mulVec {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (c : α → ℝ) : fittedVec w (w *ᵥ c) = w *ᵥ c := by
  rw [fittedVec_def, ProbabilityTheory.multipleOlsEstimate_mulVec hw c]

/-- Under full column rank, `residualVec w` annihilates every vector in the column space of `w`. -/
theorem residualVec_mulVec {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (c : α → ℝ) : residualVec w (w *ᵥ c) = 0 := by
  rw [residualVec_def, fittedVec_mulVec hw c, sub_self]

/-- Idempotence of the fitted projection operator: $\widehat{(\hat{v}_w)}_w = \hat{v}_w$. -/
theorem fittedVec_idem {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (v : ι → ℝ) : fittedVec w (fittedVec w v) = fittedVec w v :=
  fittedVec_mulVec hw (ProbabilityTheory.multipleOlsEstimate w v)

/-- The fitted projection of a `w`-residual onto `w` vanishes. -/
theorem fittedVec_residualVec {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (v : ι → ℝ) : fittedVec w (residualVec w v) = 0 := by
  rw [residualVec_def, fittedVec_sub, fittedVec_idem hw, sub_self]

/-- The `w`-residual of a `w`-fitted vector vanishes. -/
theorem residualVec_fittedVec {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (v : ι → ℝ) : residualVec w (fittedVec w v) = 0 :=
  residualVec_mulVec hw (ProbabilityTheory.multipleOlsEstimate w v)

/-- Idempotence of the residual projection operator. -/
theorem residualVec_idem {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (v : ι → ℝ) : residualVec w (residualVec w v) = residualVec w v := by
  rw [residualVec_def (w := w) (v := residualVec w v), fittedVec_residualVec hw, sub_zero]

/-- Idempotence of columnwise residualization: $M_w(M_w z) = M_w z$. -/
theorem residualMat_idem {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (z : Matrix ι γ ℝ) : residualMat w (residualMat w z) = residualMat w z := by
  ext i k
  change residualVec w (fun r ↦ residualMat w z r k) i = residualMat w z i k
  rw [residualMat_col, residualVec_idem hw]
  rfl

/-- Normal-equation orthogonality $w^{\mathsf{T}} (v - \hat{v}_w) = 0$. -/
theorem transpose_mulVec_residualVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (v : ι → ℝ) :
    wᵀ *ᵥ residualVec w v = 0 :=
  ProbabilityTheory.transpose_mulVec_multipleOlsResidual hw v

/-- Matrix orthogonality $w^{\mathsf{T}} (z - \hat{z}_w) = 0$. -/
theorem transpose_mul_residualMat {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (z : Matrix ι γ ℝ) :
    wᵀ * residualMat w z = 0 :=
  ProbabilityTheory.transpose_mul_residualizeMatrix hw z

/-- Every vector in the column space of `w` is orthogonal to `residualVec w v`. -/
theorem dotProduct_mulVec_residualVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (c : α → ℝ) (v : ι → ℝ) :
    (w *ᵥ c) ⬝ᵥ residualVec w v = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, transpose_mulVec_residualVec hw,
    dotProduct_zero]

/-- `residualVec w v` is orthogonal to every vector in the column space of `w`. -/
theorem dotProduct_residualVec_mulVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (v : ι → ℝ) (c : α → ℝ) :
    residualVec w v ⬝ᵥ (w *ᵥ c) = 0 := by
  rw [dotProduct_comm, dotProduct_mulVec_residualVec hw]

/-- Orthogonality between any `w`-fitted vector and any `w`-residual vector. -/
theorem dotProduct_fittedVec_residualVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (u v : ι → ℝ) :
    fittedVec w u ⬝ᵥ residualVec w v = 0 :=
  dotProduct_mulVec_residualVec hw (ProbabilityTheory.multipleOlsEstimate w u) v

/-- Orthogonality between any `w`-residual vector and any `w`-fitted vector. -/
theorem dotProduct_residualVec_fittedVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (u v : ι → ℝ) :
    residualVec w u ⬝ᵥ fittedVec w v = 0 := by
  rw [dotProduct_comm, dotProduct_fittedVec_residualVec hw]

/-- Self-adjointness of `fittedVec w` in the inner product (left argument). -/
theorem dotProduct_fittedVec_left {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (u v : ι → ℝ) :
    fittedVec w u ⬝ᵥ v = fittedVec w u ⬝ᵥ fittedVec w v := by
  conv_lhs => rw [← fittedVec_add_residualVec w v]
  rw [dotProduct_add, dotProduct_fittedVec_residualVec hw, add_zero]

/-- Self-adjointness of `fittedVec w` in the inner product (right argument). -/
theorem dotProduct_fittedVec_right {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (u v : ι → ℝ) :
    u ⬝ᵥ fittedVec w v = fittedVec w u ⬝ᵥ fittedVec w v := by
  rw [dotProduct_comm u, dotProduct_fittedVec_left hw, dotProduct_comm]

/-- Self-adjointness of `residualVec w` in the inner product (left argument). -/
theorem dotProduct_residualVec_left {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (u v : ι → ℝ) :
    residualVec w u ⬝ᵥ v = residualVec w u ⬝ᵥ residualVec w v := by
  conv_lhs => rw [← fittedVec_add_residualVec w v]
  rw [dotProduct_add, dotProduct_residualVec_fittedVec hw, zero_add]

/-- Self-adjointness of `residualVec w` in the inner product (right argument). -/
theorem dotProduct_residualVec_right {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (u v : ι → ℝ) :
    u ⬝ᵥ residualVec w v = residualVec w u ⬝ᵥ residualVec w v := by
  rw [dotProduct_comm u, dotProduct_residualVec_left hw, dotProduct_comm]

/-- Pythagorean norm decomposition $\|v\|^2 = \|\hat{v}_w\|^2 + \|v - \hat{v}_w\|^2$. -/
theorem dotProduct_self_eq_fittedVec_add_residualVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (v : ι → ℝ) :
    v ⬝ᵥ v = fittedVec w v ⬝ᵥ fittedVec w v + residualVec w v ⬝ᵥ residualVec w v := by
  calc v ⬝ᵥ v
      = (fittedVec w v + residualVec w v) ⬝ᵥ v := by rw [fittedVec_add_residualVec]
    _ = fittedVec w v ⬝ᵥ v + residualVec w v ⬝ᵥ v := add_dotProduct _ _ _
    _ = fittedVec w v ⬝ᵥ fittedVec w v + residualVec w v ⬝ᵥ residualVec w v := by
        rw [dotProduct_fittedVec_left hw, dotProduct_residualVec_left hw]

private lemma dotProduct_self_nonneg (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma dotProduct_self_eq_zero_iff (u : ι → ℝ) : u ⬝ᵥ u = 0 ↔ u = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)]
  simp [funext_iff]

/-- Orthogonal projection contracts Euclidean norm squared: $\|\hat{v}_w\|^2 \le \|v\|^2$. -/
theorem dotProduct_fittedVec_self_le {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (v : ι → ℝ) :
    fittedVec w v ⬝ᵥ fittedVec w v ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_eq_fittedVec_add_residualVec hw v]
  exact le_add_of_nonneg_right (dotProduct_self_nonneg _)

/-- Residual projection contracts Euclidean norm squared: $\|v - \hat{v}_w\|^2 \le \|v\|^2$. -/
theorem dotProduct_residualVec_self_le {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (v : ι → ℝ) :
    residualVec w v ⬝ᵥ residualVec w v ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_eq_fittedVec_add_residualVec hw v]
  exact le_add_of_nonneg_left (dotProduct_self_nonneg _)

end FittedAndResidualProjections

/-! ### Variance, Correlation, $R^2$, $\hat{\rho}$, and Slope Coefficients $\beta$ -/

section VarianceCorrelationAndSlopes

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- Mean-zero inner-product variance $\sigma_v^2 = (v \cdot v) / |\iota|$. -/
noncomputable def vecVar (v : ι → ℝ) : ℝ := (v ⬝ᵥ v) / (Fintype.card ι : ℝ)

lemma vecVar_def (v : ι → ℝ) : vecVar v = (v ⬝ᵥ v) / (Fintype.card ι : ℝ) := by rfl

lemma vecVar_nonneg (v : ι → ℝ) : 0 ≤ vecVar v :=
  div_nonneg (dotProduct_self_nonneg v) (Nat.cast_nonneg _)

/-- Mean-zero standard deviation $\sigma_v = \sqrt{\sigma_v^2}$. -/
noncomputable def vecStdDev (v : ι → ℝ) : ℝ := √(vecVar v)

lemma vecStdDev_def (v : ι → ℝ) : vecStdDev v = √(vecVar v) := by rfl

lemma vecStdDev_nonneg (v : ι → ℝ) : 0 ≤ vecStdDev v := Real.sqrt_nonneg _

@[simp, grind =]
lemma vecStdDev_sq (v : ι → ℝ) : vecStdDev v ^ 2 = vecVar v := Real.sq_sqrt (vecVar_nonneg v)

/-- For a mean-zero vector `v`, `vecVar v` coincides with `ProbabilityTheory.sampleVariance v`. -/
theorem IsMeanZero.vecVar_eq_sampleVariance {v : ι → ℝ} (hv : IsMeanZero v) :
    vecVar v = ProbabilityTheory.sampleVariance v := by
  have hmean : ProbabilityTheory.sampleMean v = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, hv, zero_div]
  rw [vecVar_def, ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    hmean]
  simp [dotProduct, sq]

/-- For a mean-zero vector `v`, `vecStdDev v` coincides with `ProbabilityTheory.sampleStdDev v`. -/
theorem IsMeanZero.vecStdDev_eq_sampleStdDev {v : ι → ℝ} (hv : IsMeanZero v) :
    vecStdDev v = ProbabilityTheory.sampleStdDev v := by
  rw [vecStdDev_def, ProbabilityTheory.sampleStdDev_def, hv.vecVar_eq_sampleVariance]

/-- Ratio of standard deviations $\sigma_u / \sigma_v = \sqrt{u \cdot u} / \sqrt{v \cdot v}$. -/
theorem vecStdDev_div_vecStdDev (u v : ι → ℝ) :
    vecStdDev u / vecStdDev v = √(u ⬝ᵥ u) / √(v ⬝ᵥ v) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [vecStdDev_def, vecVar_def]
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_ne : √(Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    rw [vecStdDev_def, vecStdDev_def, vecVar_def, vecVar_def,
      Real.sqrt_div (dotProduct_self_nonneg u), Real.sqrt_div (dotProduct_self_nonneg v),
      div_div_div_cancel_right₀ hsqrt_ne]

/-- Inner-product cosine correlation $\rho_{u, v} = (u \cdot v) / (\sqrt{u \cdot u}\,\sqrt{v \cdot
v})$ coinciding with `ProbabilityTheory.uncenteredCorr u v`. -/
noncomputable def vecCorr (u v : ι → ℝ) : ℝ := ProbabilityTheory.uncenteredCorr u v

lemma vecCorr_eq_uncenteredCorr (u v : ι → ℝ) :
    vecCorr u v = ProbabilityTheory.uncenteredCorr u v := by rfl

lemma vecCorr_def (u v : ι → ℝ) : vecCorr u v = (u ⬝ᵥ v) / (√(u ⬝ᵥ u) * √(v ⬝ᵥ v)) := by
  rw [vecCorr_eq_uncenteredCorr, ProbabilityTheory.uncenteredCorr_def]
  simp [dotProduct, sq]

theorem vecCorr_comm (u v : ι → ℝ) : vecCorr u v = vecCorr v u :=
  ProbabilityTheory.uncenteredCorr_comm u v

/-- Cauchy--Schwarz bound $|\rho_{u, v}| \le 1$. -/
theorem abs_vecCorr_le_one (u v : ι → ℝ) : |vecCorr u v| ≤ 1 :=
  ProbabilityTheory.abs_uncenteredCorr_le_one u v

theorem neg_one_le_vecCorr (u v : ι → ℝ) : -1 ≤ vecCorr u v :=
  ProbabilityTheory.neg_one_le_uncenteredCorr u v

theorem vecCorr_le_one (u v : ι → ℝ) : vecCorr u v ≤ 1 :=
  ProbabilityTheory.uncenteredCorr_le_one u v

/-- For mean-zero vectors `u` and `v`, `vecCorr u v` coincides with
`ProbabilityTheory.empiricalCorrelation u v`. -/
theorem IsMeanZero.vecCorr_eq_empiricalCorrelation {u v : ι → ℝ}
    (hu : IsMeanZero u) (hv : IsMeanZero v) :
    vecCorr u v = ProbabilityTheory.empiricalCorrelation u v :=
  (ProbabilityTheory.empiricalCorrelation_eq_uncenteredCorr_of_sum_eq_zero hu hv).symm

/-- Exact inner-product factorization $u \cdot v = \sqrt{u \cdot u}\,\sqrt{v \cdot v}\,\rho_{u, v}$.
-/
theorem dotProduct_eq_sqrt_mul_sqrt_mul_vecCorr (u v : ι → ℝ) :
    u ⬝ᵥ v = √(u ⬝ᵥ u) * √(v ⬝ᵥ v) * vecCorr u v := by
  rw [vecCorr_def]
  by_cases hd : √(u ⬝ᵥ u) * √(v ⬝ᵥ v) = 0
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
    have hprod0 : (u ⬝ᵥ u) * (v ⬝ᵥ v) = 0 := by
      rcases mul_eq_zero.mp hd with hu0 | hv0
      · rw [(Real.sqrt_eq_zero (dotProduct_self_nonneg u)).mp hu0, zero_mul]
      · rw [(Real.sqrt_eq_zero (dotProduct_self_nonneg v)).mp hv0, mul_zero]
    have hsq0 : (u ⬝ᵥ v) ^ 2 ≤ 0 := by
      have hcs' : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by simpa [dotProduct, sq] using hcs
      linarith
    have huv0 : u ⬝ᵥ v = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    rw [huv0, hd, zero_mul]
  · exact (mul_div_cancel₀ (u ⬝ᵥ v) hd).symm

/-- Coefficient of determination $R^2_{U, v} = (\hat{v}_U \cdot \hat{v}_U) / (v \cdot v)$ obtained
by projecting `v` onto the column span of `U` (Section 2, line 138), coinciding with
`ProbabilityTheory.olsProjR2 U v`. -/
noncomputable def coeffDet (U : Matrix ι α ℝ) (v : ι → ℝ) : ℝ :=
  ProbabilityTheory.olsProjR2 U v

lemma coeffDet_eq_olsProjR2 (U : Matrix ι α ℝ) (v : ι → ℝ) :
    coeffDet U v = ProbabilityTheory.olsProjR2 U v := by rfl

lemma coeffDet_def (U : Matrix ι α ℝ) (v : ι → ℝ) :
    coeffDet U v = (fittedVec U v ⬝ᵥ fittedVec U v) / (v ⬝ᵥ v) := by
  rw [coeffDet_eq_olsProjR2, ProbabilityTheory.olsProjR2_def, fittedVec_def]
  simp [dotProduct, sq]

lemma coeffDet_nonneg (U : Matrix ι α ℝ) (v : ι → ℝ) : 0 ≤ coeffDet U v :=
  ProbabilityTheory.olsProjR2_nonneg U v

/-- Nonnegative multiple correlation $R_{U, v} = \sqrt{R^2_{U, v}}$. -/
noncomputable def multCorr (U : Matrix ι α ℝ) (v : ι → ℝ) : ℝ := √(coeffDet U v)

lemma multCorr_def (U : Matrix ι α ℝ) (v : ι → ℝ) : multCorr U v = √(coeffDet U v) := by rfl

lemma multCorr_nonneg (U : Matrix ι α ℝ) (v : ι → ℝ) : 0 ≤ multCorr U v := Real.sqrt_nonneg _

@[simp, grind =]
lemma multCorr_sq (U : Matrix ι α ℝ) (v : ι → ℝ) : multCorr U v ^ 2 = coeffDet U v :=
  Real.sq_sqrt (coeffDet_nonneg U v)

@[simp]
lemma coeffDet_of_isEmpty [IsEmpty α] (U : Matrix ι α ℝ) (v : ι → ℝ) : coeffDet U v = 0 :=
  ProbabilityTheory.olsProjR2_of_isEmpty U v

@[simp]
lemma multCorr_of_isEmpty [IsEmpty α] (U : Matrix ι α ℝ) (v : ι → ℝ) : multCorr U v = 0 := by
  simp [multCorr_def]

/-- Under full column rank (`IsUnit (gramMatrix U).det`), $R^2_{U, v} \le 1$. -/
theorem coeffDet_le_one {U : Matrix ι α ℝ} (hU : IsUnit (ProbabilityTheory.gramMatrix U).det)
    (v : ι → ℝ) : coeffDet U v ≤ 1 :=
  ProbabilityTheory.olsProjR2_le_one hU v

/-- Under full column rank (`IsUnit (gramMatrix U).det`), $R_{U, v} \le 1$. -/
theorem multCorr_le_one {U : Matrix ι α ℝ} (hU : IsUnit (ProbabilityTheory.gramMatrix U).det)
    (v : ι → ℝ) : multCorr U v ≤ 1 :=
  Real.sqrt_le_one.mpr (coeffDet_le_one hU v)

/-- Exact norm scaling $\sqrt{\hat{v}_U \cdot \hat{v}_U} = R_{U, v} \sqrt{v \cdot v}$. -/
theorem sqrt_fittedVec_eq_multCorr_mul_sqrt (U : Matrix ι α ℝ) (v : ι → ℝ) :
    √(fittedVec U v ⬝ᵥ fittedVec U v) = multCorr U v * √(v ⬝ᵥ v) := by
  rw [multCorr_def, coeffDet_def, Real.sqrt_div (dotProduct_self_nonneg _)]
  by_cases hv : v ⬝ᵥ v = 0
  · simp [(dotProduct_self_eq_zero_iff v).mp hv]
  · have hsqrt_ne : √(v ⬝ᵥ v) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm hv))).ne'
    exact (div_mul_cancel₀ _ hsqrt_ne).symm

/-- Residual norm squared identity $\|v - \hat{v}_U\|^2 = \|v\|^2 (1 - R^2_{U, v})$ under full
column rank. -/
theorem dotProduct_residualVec_self_eq_one_sub_coeffDet {U : Matrix ι α ℝ}
    (hU : IsUnit (ProbabilityTheory.gramMatrix U).det) (v : ι → ℝ) :
    residualVec U v ⬝ᵥ residualVec U v = (v ⬝ᵥ v) * (1 - coeffDet U v) := by
  by_cases hv : v ⬝ᵥ v = 0
  · simp [(dotProduct_self_eq_zero_iff v).mp hv]
  · have hpyth := dotProduct_self_eq_fittedVec_add_residualVec hU v
    rw [coeffDet_def, mul_sub, mul_one, mul_div_cancel₀ _ hv]; linarith

/-- Correlation of fitted projections $\hat{\rho}_{u, v}(U) = \rho_{\hat{u}_U, \hat{v}_U}$ after
regressing `u` and `v` onto `U` (Section 2, line 138), coinciding with
`ProbabilityTheory.olsProjCorr U u v`. -/
noncomputable def fittedCorr (U : Matrix ι α ℝ) (u v : ι → ℝ) : ℝ :=
  ProbabilityTheory.olsProjCorr U u v

lemma fittedCorr_eq_olsProjCorr (U : Matrix ι α ℝ) (u v : ι → ℝ) :
    fittedCorr U u v = ProbabilityTheory.olsProjCorr U u v := by rfl

lemma fittedCorr_def (U : Matrix ι α ℝ) (u v : ι → ℝ) :
    fittedCorr U u v = vecCorr (fittedVec U u) (fittedVec U v) := by
  rw [fittedCorr_eq_olsProjCorr, ProbabilityTheory.olsProjCorr_def,
    vecCorr_eq_uncenteredCorr, fittedVec_def, fittedVec_def]

theorem fittedCorr_comm (U : Matrix ι α ℝ) (u v : ι → ℝ) :
    fittedCorr U u v = fittedCorr U v u :=
  ProbabilityTheory.olsProjCorr_comm U u v

/-- Bound $|\hat{\rho}_{u, v}(U)| \le 1$ (Equation (2a), `\label{bounds}`). -/
theorem abs_fittedCorr_le_one (U : Matrix ι α ℝ) (u v : ι → ℝ) : |fittedCorr U u v| ≤ 1 :=
  ProbabilityTheory.abs_olsProjCorr_le_one U u v

theorem neg_one_le_fittedCorr (U : Matrix ι α ℝ) (u v : ι → ℝ) : -1 ≤ fittedCorr U u v :=
  (abs_le.mp (abs_fittedCorr_le_one U u v)).1

theorem fittedCorr_le_one (U : Matrix ι α ℝ) (u v : ι → ℝ) : fittedCorr U u v ≤ 1 :=
  (abs_le.mp (abs_fittedCorr_le_one U u v)).2

/-- Inner product of fitted projections in terms of multiple correlations and fitted correlation:
$\hat{u}_U \cdot \hat{v}_U = \sqrt{u \cdot u}\,\sqrt{v \cdot v}\,(R_{U, u} R_{U, v}
\hat{\rho}_{u, v}(U))$. -/
theorem dotProduct_fittedVec_eq_multCorr_mul_fittedCorr (U : Matrix ι α ℝ) (u v : ι → ℝ) :
    fittedVec U u ⬝ᵥ fittedVec U v =
      √(u ⬝ᵥ u) * √(v ⬝ᵥ v) * (multCorr U u * multCorr U v * fittedCorr U u v) := by
  rw [fittedCorr_def, dotProduct_eq_sqrt_mul_sqrt_mul_vecCorr (fittedVec U u) (fittedVec U v),
    sqrt_fittedVec_eq_multCorr_mul_sqrt U u, sqrt_fittedVec_eq_multCorr_mul_sqrt U v]
  ring

/-- Unadjusted simple least-squares slope $\beta_{x, y; \emptyset} = (x \cdot y) / (x \cdot x)$ for
mean-zero vectors `x` and `y`. -/
noncomputable def simpleSlope (x y : ι → ℝ) : ℝ := (x ⬝ᵥ y) / (x ⬝ᵥ x)

lemma simpleSlope_def (x y : ι → ℝ) : simpleSlope x y = (x ⬝ᵥ y) / (x ⬝ᵥ x) := by rfl

/-- For mean-zero vectors `x` and `y`, `simpleSlope x y` coincides with
`ProbabilityTheory.olsSlope x y`. -/
theorem IsMeanZero.simpleSlope_eq_olsSlope {x y : ι → ℝ}
    (hx : IsMeanZero x) (hy : IsMeanZero y) :
    simpleSlope x y = ProbabilityTheory.olsSlope x y := by
  have hx' : ∑ i : ι, x i = 0 := hx
  have hy' : ∑ i : ι, y i = 0 := hy
  rw [ProbabilityTheory.olsSlope_eq_sum_centerVec_div, simpleSlope_def]
  simp [ProbabilityTheory.centerVec_apply, hx', hy', dotProduct, sq]

/-- Standard-deviation / correlation factorization of the simple slope:
$\beta_{x, y} = (\sigma_y / \sigma_x) \rho_{x, y}$ whenever $x \ne 0$. -/
theorem simpleSlope_eq_vecStdDev_div_mul_vecCorr {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ) :
    simpleSlope x y = (vecStdDev y / vecStdDev x) * vecCorr x y := by
  have hxx_pos : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (dotProduct_self_nonneg x)
      (Ne.symm (mt (dotProduct_self_eq_zero_iff x).mp hx))
  have hsqrt_x_ne : √(x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr hxx_pos).ne'
  rw [vecStdDev_div_vecStdDev, simpleSlope_def, dotProduct_eq_sqrt_mul_sqrt_mul_vecCorr x y]
  have hsx : x ⬝ᵥ x = √(x ⬝ᵥ x) * √(x ⬝ᵥ x) := (Real.mul_self_sqrt hxx_pos.le).symm
  generalize √(x ⬝ᵥ x) = sx at hsx hsqrt_x_ne ⊢
  rw [hsx]; field_simp [hsqrt_x_ne]

/-- Adjusted least-squares slope coefficient $\beta_{x, y; U}$ of explanatory variable `x` on
response `y` adjusting for covariates `U : Matrix ι α ℝ` (Section 2, line 138). -/
noncomputable def adjSlope (x y : ι → ℝ) (U : Matrix ι α ℝ) : ℝ :=
  ProbabilityTheory.multipleOlsEstimate (augDesign x U) y (Sum.inl ())

lemma adjSlope_def (x y : ι → ℝ) (U : Matrix ι α ℝ) :
    adjSlope x y U =
      ProbabilityTheory.multipleOlsEstimate (augDesign x U) y (Sum.inl ()) := by rfl

/-- Vector of fitted covariate slope coefficients $\beta_{U, y; x}$ for the columns of `U` in the
regression of `y` onto $[x \;\; U]$. -/
noncomputable def covSlopes (x y : ι → ℝ) (U : Matrix ι α ℝ) : α → ℝ :=
  fun j ↦ ProbabilityTheory.multipleOlsEstimate (augDesign x U) y (Sum.inr j)

lemma covSlopes_def (x y : ι → ℝ) (U : Matrix ι α ℝ) :
    covSlopes x y U =
      fun j ↦ ProbabilityTheory.multipleOlsEstimate (augDesign x U) y (Sum.inr j) := by rfl

@[simp, grind =]
lemma covSlopes_apply (x y : ι → ℝ) (U : Matrix ι α ℝ) (j : α) :
    covSlopes x y U j =
      ProbabilityTheory.multipleOlsEstimate (augDesign x U) y (Sum.inr j) := by rfl

/-- Decomposition of the fitted vector $\hat{y}_{x, U} = \beta_{x, y; U} x + U \beta_{U, y; x}$. -/
theorem fittedVec_augDesign_decomp (x y : ι → ℝ) (U : Matrix ι α ℝ) :
    fittedVec (augDesign x U) y = adjSlope x y U • x + U *ᵥ covSlopes x y U := by
  rw [fittedVec_def, augDesign_mulVec, adjSlope_def, covSlopes_def]; rfl

end VarianceCorrelationAndSlopes

end Papers.arxiv_2408_09634
