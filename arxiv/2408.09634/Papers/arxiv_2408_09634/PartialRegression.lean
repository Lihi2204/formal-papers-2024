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

public import Papers.arxiv_2408_09634.Projection

/-!
# Frisch--Waugh--Lovell Partial Regression and Proposition 3.1

Formalization of the single-block and two-block Frisch--Waugh--Lovell projection decompositions,
Section 3 Equations (8a)--(8e) (`\label{all}`, `\label{first}`, `\label{next}`, `\label{last}`),
and Proposition 3.1 (`\label{Danny}`, `\label{one}`, `\label{two}`) from Brian Knaeble, R. Mitchell
Hughes, George Rudolph, Mark A. Abramson, and Daniel Razo, *"Branch and Bound to Assess Stability
of Regression Coefficients in Uncertain Models"* (`arXiv:2408.09634v1`).

All partitioned-OLS and Frisch--Waugh--Lovell algebra is delegated directly to
`ProbabilityTheory.multipleOlsEstimate_fromCols_inl`,
`ProbabilityTheory.multipleOlsEstimate_fromCols_inr`,
`ProbabilityTheory.multipleOlsEstimate_fromCols_singleCol_inl`,
`ProbabilityTheory.multipleOlsResidual_fromCols`, and
`ProbabilityTheory.isUnit_det_gramMatrix_fromCols_iff`.

## Main declarations

- `Papers.arxiv_2408_09634.adjSlope_submatrix_equiv`: column-reindexing invariance of `adjSlope`.
- `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_augDesign_iff`,
  `Papers.arxiv_2408_09634.adjSlope_of_isEmpty`,
  `Papers.arxiv_2408_09634.adjSlope_eq_dotProduct_residualVec_div`,
  `Papers.arxiv_2408_09634.adjSlope_eq_simpleSlope_residualVec`,
  `Papers.arxiv_2408_09634.covSlopes_eq_sub_smul`,
  `Papers.arxiv_2408_09634.fittedVec_augDesign_eq_smul_residualVec_add`,
  `Papers.arxiv_2408_09634.residualVec_augDesign_eq_sub_smul_residualVec`: single-block
  Frisch--Waugh--Lovell theorems for `[x  U]`.
- `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_blockCovariates_iff`,
  `Papers.arxiv_2408_09634.fittedVec_residualMat_residualVec`,
  `Papers.arxiv_2408_09634.fittedVec_blockCovariates_eq_add`,
  `Papers.arxiv_2408_09634.residualVec_blockCovariates_eq_residualVec_residualMat`,
  `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_augDesign_blockCovariates_iff`: two-block
  orthogonal projection and residual identities for `[w  z]`.
- `Papers.arxiv_2408_09634.fittedVec_augDesign_blockCovariates_decomp`,
  `Papers.arxiv_2408_09634.fittedVec_augDesign_blockCovariates_eq_split`,
  `Papers.arxiv_2408_09634.fittedVec_augDesign_blockCovariates_eq_regroup`,
  `Papers.arxiv_2408_09634.fittedVec_augDesign_blockCovariates_eq_next`,
  `Papers.arxiv_2408_09634.fittedVec_augDesign_blockCovariates_eq_residual_design`,
  `Papers.arxiv_2408_09634.fittedVec_augDesign_blockCovariates_eq_add_fittedVec`: Equations
  (8a)--(8e).
- `Papers.arxiv_2408_09634.adjSlope_blockCovariates_eq_adjSlope_residual_left`,
  `Papers.arxiv_2408_09634.adjSlope_residual_left_eq_adjSlope_residual_both`,
  `Papers.arxiv_2408_09634.adjSlope_blockCovariates_eq_adjSlope_residual_both`,
  `Papers.arxiv_2408_09634.adjSlope_submatrixCols_union`: Proposition 3.1 (`\label{Danny}`,
  `\label{one}`, `\label{two}`).
- `Papers.arxiv_2408_09634.proposition_danny_fin_four_witness`: concrete non-vacuity witness on
  `Fin 4 → ℝ`.

## Source correspondence

From `main.tex` (`arXiv:2408.09634v1`):

- `\label{Danny}`, `\label{one}`, `\label{two}` (Section 3, Proposition 3.1, lines 273--282):
  `adjSlope_blockCovariates_eq_adjSlope_residual_left`,
  `adjSlope_residual_left_eq_adjSlope_residual_both`,
  `adjSlope_blockCovariates_eq_adjSlope_residual_both`, `adjSlope_submatrixCols_union`.
- `\label{all}`, `\label{first}`, `\label{next}`, `\label{last}` (Section 3, Proof of
  Proposition 3.1, Equations (8a)--(8e), lines 286--297):
  `fittedVec_augDesign_blockCovariates_decomp`, `fittedVec_augDesign_blockCovariates_eq_split`,
  `fittedVec_augDesign_blockCovariates_eq_regroup`, `fittedVec_augDesign_blockCovariates_eq_next`,
  `fittedVec_augDesign_blockCovariates_eq_residual_design`,
  `fittedVec_augDesign_blockCovariates_eq_add_fittedVec`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2408_09634

section PartialRegressionIdentities

variable {ι α γ : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- Reindexing the columns of `U` along an equivalence `e : α₁ ≃ α₂` preserves `adjSlope`. -/
theorem adjSlope_submatrix_equiv {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] (e : α₁ ≃ α₂) (x y : ι → ℝ) (U : Matrix ι α₂ ℝ) :
    adjSlope x y (U.submatrix id e) = adjSlope x y U := by
  have hsub :
      (augDesign x U).submatrix id (Equiv.sumCongr (Equiv.refl Unit) e) =
        (augDesign x U).submatrix id (Equiv.sumCongr (Equiv.refl Unit) e).symm.symm := by
    simp
  rw [adjSlope_def, adjSlope_def, augDesign_submatrix_equiv, hsub,
    ProbabilityTheory.multipleOlsEstimate_submatrix_equiv
      (Equiv.sumCongr (Equiv.refl Unit) e).symm]
  simp

private lemma multipleOlsEstimate_eq_of_transpose_mulVec_sub_eq_zero
    {X : Matrix ι α ℝ} (hX : IsUnit (ProbabilityTheory.gramMatrix X).det)
    {y : ι → ℝ} {β : α → ℝ} (h : Xᵀ *ᵥ (y - X *ᵥ β) = 0) :
    ProbabilityTheory.multipleOlsEstimate X y = β := by
  have hnorm : ProbabilityTheory.gramMatrix X *ᵥ β = Xᵀ *ᵥ y := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← ProbabilityTheory.gramMatrix_def,
      sub_eq_zero] at h
    exact h.symm
  exact ((ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX y β).mp
    ((ProbabilityTheory.isMinOn_olsObjective_iff_normalEq X y β).mpr hnorm)).symm

/-- The augmented design matrix `augDesign x U` has invertible Gram determinant if and only if `U`
has invertible Gram determinant and `residualVec U x ≠ 0`. -/
theorem isUnit_det_gramMatrix_augDesign_iff (x : ι → ℝ) (U : Matrix ι α ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det ↔
      IsUnit (ProbabilityTheory.gramMatrix U).det ∧ residualVec U x ≠ 0 := by
  rw [augDesign_def, ProbabilityTheory.isUnit_det_gramMatrix_fromCols_singleCol_iff,
    ProbabilityTheory.multipleOlsRSS_pos_iff]
  simp_rw [← residualVec_eq_multipleOlsResidual]
  exact and_congr_right fun _ ↦ (Function.ne_iff (f₁ := residualVec U x) (f₂ := 0)).symm

/-- Over an empty covariate index type (`[IsEmpty α]`), the adjusted slope $\beta_{x, y; \emptyset}$
equals `simpleSlope x y` whenever `x ≠ 0`. -/
theorem adjSlope_of_isEmpty [IsEmpty α] {x : ι → ℝ} (hx : x ≠ 0) (y : ι → ℝ)
    (U : Matrix ι α ℝ) : adjSlope x y U = simpleSlope x y := by
  have hU : IsUnit (ProbabilityTheory.gramMatrix U).det := by
    rw [ProbabilityTheory.isUnit_det_gramMatrix_iff_injective]
    intro u v _; exact Subsingleton.elim u v
  have haug : IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det :=
    (isUnit_det_gramMatrix_augDesign_iff x U).mpr ⟨hU, by simpa using hx⟩
  rw [adjSlope_def, augDesign_def]
  rw [augDesign_def] at haug
  rw [ProbabilityTheory.multipleOlsEstimate_fromCols_singleCol_inl haug y,
    ProbabilityTheory.multipleOlsRSS_def, simpleSlope_def]
  simp only [← residualVec_eq_multipleOlsResidual, residualVec_of_isEmpty, dotProduct, sq]

/-- Frisch--Waugh--Lovell partial slope formula:
$\beta_{x, y; U} = ((x - \hat{x}_U) \cdot y) / ((x - \hat{x}_U) \cdot (x - \hat{x}_U))$. -/
theorem adjSlope_eq_dotProduct_residualVec_div {x : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det) (y : ι → ℝ) :
    adjSlope x y U = (residualVec U x ⬝ᵥ y) / (residualVec U x ⬝ᵥ residualVec U x) := by
  obtain ⟨hU, _⟩ := (isUnit_det_gramMatrix_augDesign_iff x U).mp h
  rw [adjSlope_def, augDesign_def]
  rw [augDesign_def] at h
  rw [ProbabilityTheory.multipleOlsEstimate_fromCols_singleCol_inl h y,
    ProbabilityTheory.multipleOlsRSS_def]
  simp only [← residualVec_eq_multipleOlsResidual]
  have hnum : (∑ i : ι, residualVec U x i * residualVec U y i) = residualVec U x ⬝ᵥ y :=
    (dotProduct_residualVec_left hU x y).symm
  have hden : (∑ i : ι, residualVec U x i ^ 2) = residualVec U x ⬝ᵥ residualVec U x := by
    simp [dotProduct, sq]
  rw [hnum, hden]

/-- Frisch--Waugh--Lovell identity $\beta_{x, y; U} = \beta_{x - \hat{x}_U, y - \hat{y}_U;
\emptyset}$ expressing the adjusted slope as the simple slope on the `U`-residuals. -/
theorem adjSlope_eq_simpleSlope_residualVec {x : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det) (y : ι → ℝ) :
    adjSlope x y U = simpleSlope (residualVec U x) (residualVec U y) := by
  obtain ⟨hU, _⟩ := (isUnit_det_gramMatrix_augDesign_iff x U).mp h
  rw [adjSlope_eq_dotProduct_residualVec_div h y, simpleSlope_def,
    dotProduct_residualVec_left hU x y]

/-- Frisch--Waugh--Lovell covariate-slope formula:
$\beta_{U, y; x} = \hat{\beta}(U, y) - \beta_{x, y; U} \hat{\beta}(U, x)$. -/
theorem covSlopes_eq_sub_smul {x : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det) (y : ι → ℝ) :
    covSlopes x y U =
      ProbabilityTheory.multipleOlsEstimate U y -
        adjSlope x y U • ProbabilityTheory.multipleOlsEstimate U x := by
  let e : α ⊕ Unit ≃ Unit ⊕ α := Equiv.sumComm α Unit
  let M : Matrix ι (α ⊕ Unit) ℝ := Matrix.fromCols U (ProbabilityTheory.singleCol x)
  have hsub : augDesign x U = M.submatrix id e.symm := by
    rw [augDesign_def]; ext i (u | j) <;> rfl
  have hM : IsUnit (ProbabilityTheory.gramMatrix M).det := by
    rwa [hsub, ProbabilityTheory.isUnit_det_gramMatrix_submatrix_equiv e M] at h
  have hscalar :
      ProbabilityTheory.multipleOlsEstimate
          (ProbabilityTheory.residualizeMatrix U (ProbabilityTheory.singleCol x)) y () =
        adjSlope x y U := by
    rw [← ProbabilityTheory.multipleOlsEstimate_fromCols_inr hM y (),
      show (Sum.inr () : α ⊕ Unit) = e.symm (Sum.inl ()) by rfl,
      ← ProbabilityTheory.multipleOlsEstimate_submatrix_equiv e M y (Sum.inl ()),
      ← hsub, ← adjSlope_def]
  have hmul_col :
      ProbabilityTheory.singleCol x *ᵥ
          ProbabilityTheory.multipleOlsEstimate
            (ProbabilityTheory.residualizeMatrix U (ProbabilityTheory.singleCol x)) y =
        adjSlope x y U • x := by
    rw [ProbabilityTheory.singleCol_mulVec, hscalar]
  ext j
  rw [covSlopes_apply, hsub,
    ProbabilityTheory.multipleOlsEstimate_submatrix_equiv e M y (Sum.inr j)]
  change ProbabilityTheory.multipleOlsEstimate M y (Sum.inl j) = _
  rw [ProbabilityTheory.multipleOlsEstimate_fromCols_inl hM y j, hmul_col,
    ProbabilityTheory.multipleOlsEstimate_smul]
  rfl

/-- Orthogonal fitted-value decomposition for $[x \;\; U]$:
$\hat{y}_{x, U} = \beta_{x, y; U} (x - \hat{x}_U) + \hat{y}_U$. -/
theorem fittedVec_augDesign_eq_smul_residualVec_add {x : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det) (y : ι → ℝ) :
    fittedVec (augDesign x U) y = adjSlope x y U • residualVec U x + fittedVec U y := by
  rw [fittedVec_augDesign_decomp, covSlopes_eq_sub_smul h y, Matrix.mulVec_sub,
    Matrix.mulVec_smul, ← fittedVec_def, ← fittedVec_def, residualVec_def, smul_sub]
  abel

/-- Residual decomposition for $[x \;\; U]$:
$y - \hat{y}_{x, U} = (y - \hat{y}_U) - \beta_{x, y; U} (x - \hat{x}_U)$. -/
theorem residualVec_augDesign_eq_sub_smul_residualVec {x : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x U)).det) (y : ι → ℝ) :
    residualVec (augDesign x U) y =
      residualVec U y - adjSlope x y U • residualVec U x := by
  rw [residualVec_def, fittedVec_augDesign_eq_smul_residualVec_add h y,
    add_comm (adjSlope x y U • residualVec U x), ← sub_sub, ← residualVec_def]

/-! ### Two-Block Covariate Decomposition (`blockCovariates w z`) -/

/-- The two-block covariate matrix $[w \;\; z]$ has invertible Gram determinant if and only if
both $w$ and the residual matrix $z - \hat{z}_w$ have invertible Gram determinants. -/
theorem isUnit_det_gramMatrix_blockCovariates_iff (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det ↔
      IsUnit (ProbabilityTheory.gramMatrix w).det ∧
        IsUnit (ProbabilityTheory.gramMatrix (residualMat w z)).det := by
  rw [blockCovariates_def, ProbabilityTheory.isUnit_det_gramMatrix_fromCols_iff,
    residualMat_eq_residualizeMatrix]

omit [Fintype γ] [DecidableEq γ] in
private lemma transpose_residualMat_mulVec_residualVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (z : Matrix ι γ ℝ) (v : ι → ℝ) :
    (residualMat w z)ᵀ *ᵥ residualVec w v = (residualMat w z)ᵀ *ᵥ v := by
  have hzero : (residualMat w z)ᵀ * w = 0 := by
    rw [← Matrix.transpose_zero, ← transpose_mul_residualMat hw z, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [residualVec_def, Matrix.mulVec_sub, fittedVec_def, Matrix.mulVec_mulVec, hzero,
    Matrix.zero_mulVec, sub_zero]

/-- Regressing the `w`-residual $v - \hat{v}_w$ onto $z - \hat{z}_w$ produces the same fitted
projection as regressing $v$ directly onto $z - \hat{z}_w$. -/
theorem fittedVec_residualMat_residualVec {w : Matrix ι α ℝ}
    (hw : IsUnit (ProbabilityTheory.gramMatrix w).det) (z : Matrix ι γ ℝ) (v : ι → ℝ) :
    fittedVec (residualMat w z) (residualVec w v) = fittedVec (residualMat w z) v := by
  rw [fittedVec_def, fittedVec_def, residualMat_eq_residualizeMatrix,
    residualVec_eq_multipleOlsResidual,
    ProbabilityTheory.multipleOlsEstimate_residualizeMatrix_multipleOlsResidual hw z v]

/-- Iterated residual identity for $[w \;\; z]$:
$v - \hat{v}_{w, z} = (v - \hat{v}_w) - \widehat{(v - \hat{v}_w)}_{z - \hat{z}_w}$. -/
theorem residualVec_blockCovariates_eq_residualVec_residualMat
    {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det) (v : ι → ℝ) :
    residualVec (blockCovariates w z) v =
      residualVec (residualMat w z) (residualVec w v) := by
  rw [residualVec_eq_multipleOlsResidual, residualVec_eq_multipleOlsResidual,
    residualVec_eq_multipleOlsResidual, blockCovariates_def]
  rw [blockCovariates_def] at h
  rw [ProbabilityTheory.multipleOlsResidual_fromCols h v, residualMat_eq_residualizeMatrix]

/-- Orthogonal projection onto $[w \;\; z]$ decomposes as the sum of orthogonal projections onto
$w$ and onto $z - \hat{z}_w$: $\hat{v}_{w, z} = \hat{v}_w + \hat{v}_{z - \hat{z}_w}$. -/
theorem fittedVec_blockCovariates_eq_add {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det) (v : ι → ℝ) :
    fittedVec (blockCovariates w z) v = fittedVec w v + fittedVec (residualMat w z) v := by
  obtain ⟨hw, _⟩ := (isUnit_det_gramMatrix_blockCovariates_iff w z).mp h
  have h1 : fittedVec (blockCovariates w z) v +
      residualVec (residualMat w z) (residualVec w v) = v := by
    rw [← residualVec_blockCovariates_eq_residualVec_residualMat h v, fittedVec_add_residualVec]
  have h2 : (fittedVec w v + fittedVec (residualMat w z) v) +
      residualVec (residualMat w z) (residualVec w v) = v := by
    rw [add_assoc, ← fittedVec_residualMat_residualVec hw z v,
      fittedVec_add_residualVec, fittedVec_add_residualVec]
  exact add_right_cancel (h1.trans h2.symm)

/-- Full-rank equivalence for $[x \;\; w \;\; z]$: `augDesign x (blockCovariates w z)` has
invertible Gram determinant if and only if $w$ and $[x - \hat{x}_w \;\; z - \hat{z}_w]$ both have
invertible Gram determinants. -/
theorem isUnit_det_gramMatrix_augDesign_blockCovariates_iff
    (x : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det ↔
      IsUnit (ProbabilityTheory.gramMatrix w).det ∧
        IsUnit (ProbabilityTheory.gramMatrix
          (augDesign (residualVec w x) (residualMat w z))).det := by
  rw [isUnit_det_gramMatrix_augDesign_iff, isUnit_det_gramMatrix_augDesign_iff]
  refine ⟨fun ⟨hb, hrx⟩ ↦ ?_, fun ⟨hw, hz, hrx⟩ ↦ ?_⟩
  · obtain ⟨hw, hz⟩ := (isUnit_det_gramMatrix_blockCovariates_iff w z).mp hb
    rw [residualVec_blockCovariates_eq_residualVec_residualMat hb x] at hrx
    exact ⟨hw, hz, hrx⟩
  · have hb : IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det :=
      (isUnit_det_gramMatrix_blockCovariates_iff w z).mpr ⟨hw, hz⟩
    rw [residualVec_blockCovariates_eq_residualVec_residualMat hb x]
    exact ⟨hb, hrx⟩

/-! ### Equations (8a)--(8e) and Proposition 3.1 (`\label{Danny}`, `\label{one}`, `\label{two}`) -/

/-- **Equation (8a)** (`\label{first}`): three-block linear decomposition of the fitted vector
$\hat{y}_{x, w, z} = \beta_{x, y; w, z} x + w \beta_{w, y; x, z} + z \beta_{z, y; x, w}$. -/
theorem fittedVec_augDesign_blockCovariates_decomp
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    fittedVec (augDesign x (blockCovariates w z)) y =
      adjSlope x y (blockCovariates w z) • x +
        w *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inl) +
        z *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inr) := by
  rw [fittedVec_augDesign_decomp, blockCovariates_mulVec, add_assoc]

/-- **Equation (8b)**: expanding `x` and `z` into their `w`-fitted projections and `w`-residuals:
$\hat{y}_{x, w, z} = \beta_{x, y; w, z}(\hat{x}_w + (x - \hat{x}_w)) + w \beta_{w, y; x, z} +
(\hat{z}_w + (z - \hat{z}_w))\beta_{z, y; x, w}$. -/
theorem fittedVec_augDesign_blockCovariates_eq_split
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    fittedVec (augDesign x (blockCovariates w z)) y =
      adjSlope x y (blockCovariates w z) • (fittedVec w x + residualVec w x) +
        w *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inl) +
        (fittedMat w z + residualMat w z) *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inr) := by
  rw [fittedVec_add_residualVec, residualMat_def, add_sub_cancel,
    fittedVec_augDesign_blockCovariates_decomp]

/-- **Equation (8c)**: regrouping the `w`-fitted projection terms together in Equation (8b):
$\hat{y}_{x, w, z} = \beta_{x, y; w, z}(x - \hat{x}_w) +
(\beta_{x, y; w, z}\hat{x}_w + w \beta_{w, y; x, z} + \hat{z}_w \beta_{z, y; x, w}) +
(z - \hat{z}_w)\beta_{z, y; x, w}$. -/
theorem fittedVec_augDesign_blockCovariates_eq_regroup
    (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    fittedVec (augDesign x (blockCovariates w z)) y =
      adjSlope x y (blockCovariates w z) • residualVec w x +
        (adjSlope x y (blockCovariates w z) • fittedVec w x +
          w *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inl) +
          fittedMat w z *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inr)) +
        residualMat w z *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inr) := by
  rw [fittedVec_augDesign_blockCovariates_eq_split, smul_add, Matrix.add_mulVec]
  abel

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
private lemma augDesign_transpose_mulVec_inl (x : ι → ℝ) (U : Matrix ι α ℝ) (v : ι → ℝ) :
    ((augDesign x U)ᵀ *ᵥ v) (Sum.inl ()) = x ⬝ᵥ v := by
  simp [Matrix.mulVec, dotProduct]

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
private lemma augDesign_transpose_mulVec_inr (x : ι → ℝ) (U : Matrix ι α ℝ) (v : ι → ℝ)
    (j : α) : ((augDesign x U)ᵀ *ᵥ v) (Sum.inr j) = (Uᵀ *ᵥ v) j := by
  simp [Matrix.mulVec, dotProduct]

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
private lemma blockCovariates_transpose_mulVec_inl (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ)
    (v : ι → ℝ) (j : α) : ((blockCovariates w z)ᵀ *ᵥ v) (Sum.inl j) = (wᵀ *ᵥ v) j := by
  simp [Matrix.mulVec, dotProduct]

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
private lemma blockCovariates_transpose_mulVec_inr (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ)
    (v : ι → ℝ) (k : γ) : ((blockCovariates w z)ᵀ *ᵥ v) (Sum.inr k) = (zᵀ *ᵥ v) k := by
  simp [Matrix.mulVec, dotProduct]

/-- **Proposition 3.1, Equation (7a)** (`\label{one}`): regressing `y` onto `x`, `w`, and `z` yields
the same slope coefficient on `x` as regressing `y` onto the residual $x - \hat{x}_w$ and the
residual covariates $z - \hat{z}_w$:
$$\beta_{x, y; w, z} = \beta_{x - \hat{x}_w, y; z - \hat{z}_w}.$$ -/
theorem adjSlope_blockCovariates_eq_adjSlope_residual_left
    {x : ι → ℝ} (y : ι → ℝ) {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det) :
    adjSlope x y (blockCovariates w z) =
      adjSlope (residualVec w x) y (residualMat w z) := by
  obtain ⟨hb, _⟩ := (isUnit_det_gramMatrix_augDesign_iff x (blockCovariates w z)).mp h
  obtain ⟨_, hres_aug⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff x w z).mp h
  rw [adjSlope_eq_dotProduct_residualVec_div h y,
    adjSlope_eq_dotProduct_residualVec_div hres_aug y,
    residualVec_blockCovariates_eq_residualVec_residualMat hb x]

/-- **Proposition 3.1, Equation (7b)** (`\label{two}`): replacing the response $y$ by its
`w`-residual $y - \hat{y}_w$ leaves the adjusted slope on $x - \hat{x}_w$ given $z - \hat{z}_w$
unchanged:
$$\beta_{x - \hat{x}_w, y; z - \hat{z}_w} = \beta_{x - \hat{x}_w, y - \hat{y}_w; z - \hat{z}_w}.$$
-/
theorem adjSlope_residual_left_eq_adjSlope_residual_both
    {w : Matrix ι α ℝ} (hw : IsUnit (ProbabilityTheory.gramMatrix w).det)
    (x y : ι → ℝ) (z : Matrix ι γ ℝ) :
    adjSlope (residualVec w x) y (residualMat w z) =
      adjSlope (residualVec w x) (residualVec w y) (residualMat w z) := by
  have hmul : (augDesign (residualVec w x) (residualMat w z))ᵀ *ᵥ residualVec w y =
      (augDesign (residualVec w x) (residualMat w z))ᵀ *ᵥ y := by
    ext o
    rcases o with ⟨⟩ | k
    · rw [augDesign_transpose_mulVec_inl, augDesign_transpose_mulVec_inl]
      exact (dotProduct_residualVec_left hw x y).symm
    · rw [augDesign_transpose_mulVec_inr, augDesign_transpose_mulVec_inr,
        transpose_residualMat_mulVec_residualVec hw z y]
  rw [adjSlope_def, adjSlope_def, ProbabilityTheory.multipleOlsEstimate_def,
    ProbabilityTheory.multipleOlsEstimate_def, hmul]

/-- **Proposition 3.1** (`\label{Danny}`, combining `\label{one}` and `\label{two}`):
$$\beta_{x, y; w, z} = \beta_{x - \hat{x}_w, y - \hat{y}_w; z - \hat{z}_w}.$$ -/
theorem adjSlope_blockCovariates_eq_adjSlope_residual_both
    {x : ι → ℝ} (y : ι → ℝ) {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det) :
    adjSlope x y (blockCovariates w z) =
      adjSlope (residualVec w x) (residualVec w y) (residualMat w z) := by
  obtain ⟨hw, _⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff x w z).mp h
  rw [adjSlope_blockCovariates_eq_adjSlope_residual_left y h,
    adjSlope_residual_left_eq_adjSlope_residual_both hw x y z]

/-- **Equation (8e), right equality** (`\label{last}`):
$\hat{y}_{x, w, z} = \hat{y}_{(x - \hat{x}_w), (z - \hat{z}_w)} + \hat{y}_w$. -/
theorem fittedVec_augDesign_blockCovariates_eq_add_fittedVec
    {x : ι → ℝ} (y : ι → ℝ) {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det) :
    fittedVec (augDesign x (blockCovariates w z)) y =
      fittedVec (augDesign (residualVec w x) (residualMat w z)) y + fittedVec w y := by
  obtain ⟨hb, _⟩ := (isUnit_det_gramMatrix_augDesign_iff x (blockCovariates w z)).mp h
  obtain ⟨_, hres_aug⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff x w z).mp h
  rw [fittedVec_augDesign_eq_smul_residualVec_add h y,
    fittedVec_augDesign_eq_smul_residualVec_add hres_aug y,
    adjSlope_blockCovariates_eq_adjSlope_residual_left y h,
    residualVec_blockCovariates_eq_residualVec_residualMat hb x,
    fittedVec_blockCovariates_eq_add hb y]
  abel

/-- **Equations (8d)--(8e), left equality** (`\label{next}`, `\label{last}`):
$\hat{y}_{x, w, z} = \hat{y}_{(x - \hat{x}_w), w, (z - \hat{z}_w)}$. -/
theorem fittedVec_augDesign_blockCovariates_eq_residual_design
    {x : ι → ℝ} (y : ι → ℝ) {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det) :
    fittedVec (augDesign x (blockCovariates w z)) y =
      fittedVec (augDesign (residualVec w x) (blockCovariates w (residualMat w z))) y := by
  obtain ⟨hw, hres_aug⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff x w z).mp h
  have h_idem : augDesign (residualVec w (residualVec w x)) (residualMat w (residualMat w z)) =
      augDesign (residualVec w x) (residualMat w z) := by
    rw [residualVec_idem hw x, residualMat_idem hw z]
  have h2 : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign (residualVec w x) (blockCovariates w (residualMat w z)))).det := by
    rw [isUnit_det_gramMatrix_augDesign_blockCovariates_iff, h_idem]
    exact ⟨hw, hres_aug⟩
  rw [fittedVec_augDesign_blockCovariates_eq_add_fittedVec y h,
    fittedVec_augDesign_blockCovariates_eq_add_fittedVec y h2, h_idem]

private lemma multipleOlsEstimate_augDesign_residual_design
    {x : ι → ℝ} (y : ι → ℝ) {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det) :
    let U' := augDesign (residualVec w x) (blockCovariates w (residualMat w z))
    ProbabilityTheory.multipleOlsEstimate U' y =
      Sum.elim (fun _ ↦ adjSlope x y (blockCovariates w z))
        (Sum.elim (ProbabilityTheory.multipleOlsEstimate w y)
          (covSlopes x y (blockCovariates w z) ∘ Sum.inr)) := by
  intro U'
  obtain ⟨hw, hres_aug⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff x w z).mp h
  have hU'_idem : augDesign (residualVec w (residualVec w x)) (residualMat w (residualMat w z)) =
      augDesign (residualVec w x) (residualMat w z) := by
    rw [residualVec_idem hw x, residualMat_idem hw z]
  have hU' : IsUnit (ProbabilityTheory.gramMatrix U').det := by
    rw [isUnit_det_gramMatrix_augDesign_blockCovariates_iff, hU'_idem]
    exact ⟨hw, hres_aug⟩
  let β_x := adjSlope x y (blockCovariates w z)
  let β_w := covSlopes x y (blockCovariates w z) ∘ Sum.inl
  let β_z := covSlopes x y (blockCovariates w z) ∘ Sum.inr
  let γ_w : α → ℝ :=
    β_x • ProbabilityTheory.multipleOlsEstimate w x + β_w +
      ProbabilityTheory.multipleOlsEstimate w (z *ᵥ β_z)
  have hvw : β_x • fittedVec w x + w *ᵥ β_w + fittedMat w z *ᵥ β_z = w *ᵥ γ_w := by
    dsimp [γ_w]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, ← fittedVec_def,
      ← fittedVec_def, fittedMat_mulVec]
  have horth_U : (augDesign x (blockCovariates w z))ᵀ *ᵥ
      (y - fittedVec (augDesign x (blockCovariates w z)) y) = 0 := by
    rw [← residualVec_def]; exact transpose_mulVec_residualVec h y
  have hw_orth : wᵀ *ᵥ (y - fittedVec (augDesign x (blockCovariates w z)) y) = 0 := by
    ext j
    simp only [← blockCovariates_transpose_mulVec_inl w z,
      ← augDesign_transpose_mulVec_inr x (blockCovariates w z), horth_U, Pi.zero_apply]
  have horth_w : wᵀ *ᵥ (y - w *ᵥ γ_w) = 0 := by
    have hrw_x : wᵀ *ᵥ (β_x • residualVec w x) = 0 := by
      rw [Matrix.mulVec_smul, transpose_mulVec_residualVec hw x, smul_zero]
    have hrw_z : wᵀ *ᵥ (residualMat w z *ᵥ β_z) = 0 := by
      rw [Matrix.mulVec_mulVec, transpose_mul_residualMat hw z, Matrix.zero_mulVec]
    have hsplit : y - fittedVec (augDesign x (blockCovariates w z)) y =
        (y - w *ᵥ γ_w) - β_x • residualVec w x - residualMat w z *ᵥ β_z := by
      rw [fittedVec_augDesign_blockCovariates_eq_regroup, hvw]
      abel
    rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_sub, hrw_z, sub_zero, hrw_x, sub_zero] at hw_orth
    exact hw_orth
  have hγ_w : γ_w = ProbabilityTheory.multipleOlsEstimate w y :=
    (multipleOlsEstimate_eq_of_transpose_mulVec_sub_eq_zero hw horth_w).symm
  let β' : Unit ⊕ (α ⊕ γ) → ℝ :=
    Sum.elim (fun _ ↦ β_x) (Sum.elim (ProbabilityTheory.multipleOlsEstimate w y) β_z)
  have hU'_fit : U' *ᵥ β' = fittedVec (augDesign x (blockCovariates w z)) y := by
    dsimp [U', β']
    rw [augDesign_mulVec, blockCovariates_mulVec, fittedVec_augDesign_blockCovariates_eq_regroup,
      hvw, hγ_w]
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, ← add_assoc]
    rfl
  refine multipleOlsEstimate_eq_of_transpose_mulVec_sub_eq_zero hU' ?_
  rw [hU'_fit]
  ext c
  dsimp only [U']
  rcases c with ⟨⟩ | (j | k)
  · rw [augDesign_transpose_mulVec_inl, residualVec_def, sub_dotProduct]
    have hx_orth : x ⬝ᵥ (y - fittedVec (augDesign x (blockCovariates w z)) y) = 0 := by
      rw [← augDesign_transpose_mulVec_inl x (blockCovariates w z), horth_U, Pi.zero_apply]
    rw [hx_orth, fittedVec_def w x, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      hw_orth, dotProduct_zero, sub_zero, Pi.zero_apply]
  · rw [augDesign_transpose_mulVec_inr, blockCovariates_transpose_mulVec_inl, hw_orth,
      Pi.zero_apply, Pi.zero_apply]
  · rw [augDesign_transpose_mulVec_inr, blockCovariates_transpose_mulVec_inr]
    have hz_orth : (zᵀ *ᵥ (y - fittedVec (augDesign x (blockCovariates w z)) y)) k = 0 := by
      rw [← blockCovariates_transpose_mulVec_inr w z,
        ← augDesign_transpose_mulVec_inr x (blockCovariates w z), horth_U, Pi.zero_apply]
    have hf_orth : ((fittedMat w z)ᵀ *ᵥ
        (y - fittedVec (augDesign x (blockCovariates w z)) y)) k = 0 := by
      rw [fittedMat_eq_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hw_orth,
        Matrix.mulVec_zero, Pi.zero_apply]
    simp only [residualMat_def, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply, hz_orth,
      hf_orth, sub_zero, Pi.zero_apply]

/-- **Equation (8d)** (`\label{next}`): replacing `w`'s fitted coefficient vector by the `w`-block
slopes $\beta_{w, y; (x - \hat{x}_w), (z - \hat{z}_w)}$ from regressing `y` onto
$[x - \hat{x}_w \;\; w \;\; z - \hat{z}_w]$ (whose contribution $w \beta_{w, y; (x - \hat{x}_w),
(z - \hat{z}_w)}$ equals $\hat{y}_w$),
$$\hat{y}_{x, w, z} = \beta_{x, y; w, z}(x - \hat{x}_w) +
w \beta_{w, y; (x - \hat{x}_w), (z - \hat{z}_w)} + (z - \hat{z}_w)\beta_{z, y; x, w}.$$ -/
theorem fittedVec_augDesign_blockCovariates_eq_next
    {x : ι → ℝ} (y : ι → ℝ) {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det) :
    fittedVec (augDesign x (blockCovariates w z)) y =
      adjSlope x y (blockCovariates w z) • residualVec w x +
        w *ᵥ (covSlopes (residualVec w x) y (blockCovariates w (residualMat w z)) ∘ Sum.inl) +
        residualMat w z *ᵥ (covSlopes x y (blockCovariates w z) ∘ Sum.inr) := by
  have hest := multipleOlsEstimate_augDesign_residual_design y h
  have hadj : adjSlope (residualVec w x) y (blockCovariates w (residualMat w z)) =
      adjSlope x y (blockCovariates w z) := by
    rw [adjSlope_def, hest]; rfl
  have hcov_inr :
      covSlopes (residualVec w x) y (blockCovariates w (residualMat w z)) ∘ Sum.inr =
        covSlopes x y (blockCovariates w z) ∘ Sum.inr := by
    ext k; rw [Function.comp_apply, covSlopes_apply, hest]; rfl
  rw [fittedVec_augDesign_blockCovariates_eq_residual_design y h,
    fittedVec_augDesign_decomp, blockCovariates_mulVec, ← add_assoc, hadj, hcov_inr]

/-- **Proposition 3.1 for Indexed Covariate Submatrices** (`\label{methods}`, `\label{Danny}`):
for disjoint covariate index subsets `I_w I_z : Finset κ` of a master covariate matrix
`s : Matrix ι κ ℝ`, letting $w = s[, I_w]$ and $z = s[, I_z]$,
$$\beta_{x, y; s[, I_w \cup I_z]} = \beta_{x - \hat{x}_w, y - \hat{y}_w; z - \hat{z}_w}.$$ -/
theorem adjSlope_submatrixCols_union {κ : Type*} [DecidableEq κ]
    (s : Matrix ι κ ℝ) {I_w I_z : Finset κ} (hdisj : Disjoint I_w I_z)
    {x : ι → ℝ} (y : ι → ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det) :
    adjSlope x y (submatrixCols s (I_w ∪ I_z)) =
      adjSlope (residualVec (submatrixCols s I_w) x)
        (residualVec (submatrixCols s I_w) y)
        (residualMat (submatrixCols s I_w) (submatrixCols s I_z)) := by
  let e : I_w ⊕ I_z ≃ ↥(I_w ∪ I_z) :=
    (Equiv.Set.union (Finset.disjoint_coe.mpr hdisj)).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_union.symm)
  have hmat : blockCovariates (submatrixCols s I_w) (submatrixCols s I_z) =
      (submatrixCols s (I_w ∪ I_z)).submatrix id e := by
    ext i c
    simp only [Matrix.submatrix_apply, id_eq]
    rcases c with j | k <;> simp only [blockCovariates_apply_inl, blockCovariates_apply_inr,
      submatrixCols_apply] <;> rfl
  have h_block : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (blockCovariates (submatrixCols s I_w) (submatrixCols s I_z)))).det := by
    rw [hmat, augDesign_submatrix_equiv, isUnit_det_gramMatrix_submatrix_equiv]
    exact h
  rw [← adjSlope_submatrix_equiv e x y (submatrixCols s (I_w ∪ I_z)), ← hmat,
    adjSlope_blockCovariates_eq_adjSlope_residual_both y h_block]

end PartialRegressionIdentities

/-! ### Concrete Non-Vacuity Witness on `Fin 4 → ℝ` -/

/-- Concrete `Fin 4 → ℝ` non-vacuity witness for Proposition 3.1 (`\label{Danny}`):
for mean-zero vectors $x = (2, 0, 1, -3)$, $y = (1, -1, -3, 3)$, $w_1 = (1, -1, 0, 0)$, and
$z_1 = (1, 1, -2, 0)$, the augmented design $[x \;\; w \;\; z]$ has full column rank
(`IsUnit (gramMatrix ...).det`), the unadjusted slope is $\beta_{x, y; \emptyset} = -5/7$, and the
adjusted slope satisfies
$$\beta_{x, y; w, z} = \beta_{x - \hat{x}_w, y - \hat{y}_w; z - \hat{z}_w} = -1 \ne
\beta_{x, y; \emptyset}.$$ -/
theorem proposition_danny_fin_four_witness :
    let x : Fin 4 → ℝ := ![2, 0, 1, -3]
    let y : Fin 4 → ℝ := ![1, -1, -3, 3]
    let w : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, -1, 0, 0] i
    let z : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, -2, 0] i
    IsMeanZero x ∧
      IsMeanZero y ∧
      (∀ j, IsMeanZero (fun i ↦ w i j)) ∧
      (∀ k, IsMeanZero (fun i ↦ z i k)) ∧
      IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det ∧
      simpleSlope x y = -5 / 7 ∧
      adjSlope x y (blockCovariates w z) =
        adjSlope (residualVec w x) (residualVec w y) (residualMat w z) ∧
      adjSlope x y (blockCovariates w z) = -1 := by
  intro x y w z
  have hx_mean : IsMeanZero x := by rw [isMeanZero_iff, Fin.sum_univ_four]; norm_num [x]
  have hy_mean : IsMeanZero y := by rw [isMeanZero_iff, Fin.sum_univ_four]; norm_num [y]
  have hw_mean : ∀ j : Fin 1, IsMeanZero (fun i ↦ w i j) := fun _ ↦ by
    rw [isMeanZero_iff, Fin.sum_univ_four]; norm_num [w]
  have hz_mean : ∀ k : Fin 1, IsMeanZero (fun i ↦ z i k) := fun _ ↦ by
    rw [isMeanZero_iff, Fin.sum_univ_four]; norm_num [z]
  have hw_gram : ProbabilityTheory.gramMatrix w 0 0 = 2 := by
    rw [ProbabilityTheory.gramMatrix_apply, Fin.sum_univ_four]; norm_num [w]
  have hw_unit : IsUnit (ProbabilityTheory.gramMatrix w).det := by
    rw [Matrix.det_fin_one, hw_gram, isUnit_iff_ne_zero]; norm_num
  have hfit_wx : fittedVec w x = ![1, -1, 0, 0] := by
    have hwx : x = w *ᵥ ![1] + ![1, 1, 1, -3] := by
      ext i; rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]
      fin_cases i <;> norm_num [x, w]
    have horth_e : wᵀ *ᵥ (![1, 1, 1, -3] : Fin 4 → ℝ) = 0 := by
      ext j; fin_cases j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp only [Matrix.transpose_apply]; norm_num [w]
    have hfit_e : fittedVec w (![1, 1, 1, -3] : Fin 4 → ℝ) = 0 := by
      rw [fittedVec_def, ProbabilityTheory.multipleOlsEstimate_def, horth_e,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hwx, fittedVec_add, fittedVec_mulVec hw_unit, hfit_e, add_zero]
    ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]; fin_cases i <;> norm_num [w]
  have hres_wx : residualVec w x = ![1, 1, 1, -3] := by
    ext i; rw [residualVec_apply, hfit_wx]; fin_cases i <;> norm_num [x]
  have hfit_wz : fittedMat w z = 0 := by
    have horth_z : wᵀ * z = 0 := by
      ext j k; fin_cases j; fin_cases k; rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.transpose_apply]; norm_num [w, z]
    rw [fittedMat_eq_mul, horth_z, Matrix.mul_zero, Matrix.mul_zero]
  have hres_wz : residualMat w z = z := by rw [residualMat_def, hfit_wz, sub_zero]
  have hz_gram : ProbabilityTheory.gramMatrix z 0 0 = 6 := by
    rw [ProbabilityTheory.gramMatrix_apply, Fin.sum_univ_four]; norm_num [z]
  have hz_unit : IsUnit (ProbabilityTheory.gramMatrix z).det := by
    rw [Matrix.det_fin_one, hz_gram, isUnit_iff_ne_zero]; norm_num
  have hfit_z_rx : fittedVec z (![1, 1, 1, -3] : Fin 4 → ℝ) = 0 := by
    have horth_z_rx : zᵀ *ᵥ (![1, 1, 1, -3] : Fin 4 → ℝ) = 0 := by
      ext k; fin_cases k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num [z]
    rw [fittedVec_def, ProbabilityTheory.multipleOlsEstimate_def, horth_z_rx,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hres_z_rx : residualVec (residualMat w z) (residualVec w x) = ![1, 1, 1, -3] := by
    rw [hres_wz, hres_wx, residualVec_def, hfit_z_rx, sub_zero]
  have hres_z_rx_ne : residualVec (residualMat w z) (residualVec w x) ≠ 0 := by
    rw [hres_z_rx]; intro h0; have h00 := congrFun h0 0; norm_num at h00
  have hres_aug_unit : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign (residualVec w x) (residualMat w z))).det := by
    rw [isUnit_det_gramMatrix_augDesign_iff]; exact ⟨hres_wz.symm ▸ hz_unit, hres_z_rx_ne⟩
  have haug_unit :
      IsUnit (ProbabilityTheory.gramMatrix (augDesign x (blockCovariates w z))).det :=
    (isUnit_det_gramMatrix_augDesign_blockCovariates_iff x w z).mpr ⟨hw_unit, hres_aug_unit⟩
  have hsimple : simpleSlope x y = -5 / 7 := by
    rw [simpleSlope_def, dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [x, y]
  have hdanny := adjSlope_blockCovariates_eq_adjSlope_residual_both y haug_unit
  have hadj_val : adjSlope x y (blockCovariates w z) = -1 := by
    obtain ⟨hb_unit, _⟩ := (isUnit_det_gramMatrix_augDesign_iff x (blockCovariates w z)).mp
      haug_unit
    rw [adjSlope_eq_dotProduct_residualVec_div haug_unit y,
      residualVec_blockCovariates_eq_residualVec_residualMat hb_unit x, hres_z_rx,
      dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [y]
  exact ⟨hx_mean, hy_mean, hw_mean, hz_mean, haug_unit, hsimple, hdanny, hadj_val⟩

end Papers.arxiv_2408_09634
