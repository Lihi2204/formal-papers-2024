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

public import Papers.arxiv_2408_09634.PartialRegression

/-!
# Sensitivity Representation, Monotonicity Bounds, and Confounding Intervals

Formalization of Section 2 Equations (1), (2a)--(2c), and (3) (`\label{formula}`, `\label{bounds}`,
and `\label{lu}`) from Brian Knaeble, R. Mitchell Hughes, George Rudolph, Mark A. Abramson, and
Daniel Razo, *"Branch and Bound to Assess Stability of Regression Coefficients in Uncertain
Models"* (`arXiv:2408.09634v1`), built directly on
`PaperLib/Statistics/LinearModel/ConfoundingInterval.lean` in `ProbabilityTheory`.

## Main declarations

- `Papers.arxiv_2408_09634.coeffDet_lt_one_of_augDesign`,
  `Papers.arxiv_2408_09634.multCorr_lt_one_of_augDesign`,
  `Papers.arxiv_2408_09634.adjSlope_eq_vecStdDev_div_mul`,
  `Papers.arxiv_2408_09634.adjSlope_residual_eq_formula`: strict $< 1$ bound on $R^2_{U, u}$,
  general sensitivity formula, and Equation (1) (`\label{formula}`).
- `Papers.arxiv_2408_09634.coeffDet_blockCovariates_eq_add`,
  `Papers.arxiv_2408_09634.coeffDet_le_coeffDet_blockCovariates`,
  `Papers.arxiv_2408_09634.multCorr_le_multCorr_blockCovariates`,
  `Papers.arxiv_2408_09634.fittedMat_submatrixCols`,
  `Papers.arxiv_2408_09634.residualMat_submatrixCols`,
  `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_submatrixCols_of_subset`,
  `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_augDesign_submatrixCols_of_subset`,
  `Papers.arxiv_2408_09634.isUnit_det_gramMatrix_augDesign_submatrixCols_of_full`,
  `Papers.arxiv_2408_09634.coeffDet_submatrixCols_le`,
  `Papers.arxiv_2408_09634.multCorr_submatrixCols_le`,
  `Papers.arxiv_2408_09634.residual_parameter_bounds`: hereditary full column rank and Equations
  (2a)--(2c) (`\label{bounds}`).
- `Papers.arxiv_2408_09634.upperEnvelope`, `Papers.arxiv_2408_09634.lowerEnvelope`,
  `Papers.arxiv_2408_09634.critPointUpper`, `Papers.arxiv_2408_09634.critPointLower`,
  `Papers.arxiv_2408_09634.upperFactor`, `Papers.arxiv_2408_09634.lowerFactor`,
  `Papers.arxiv_2408_09634.lowerFactor_le_and_le_upperFactor`,
  `Papers.arxiv_2408_09634.exists_mem_box_eq_upperFactor`,
  `Papers.arxiv_2408_09634.exists_mem_box_eq_lowerFactor`,
  `Papers.arxiv_2408_09634.lowerBound`, `Papers.arxiv_2408_09634.upperBound`,
  `Papers.arxiv_2408_09634.lowerBound_le_adjSlope_residual`,
  `Papers.arxiv_2408_09634.adjSlope_residual_le_upperBound`,
  `Papers.arxiv_2408_09634.lowerBound_le_adjSlope_submatrixCols`,
  `Papers.arxiv_2408_09634.adjSlope_submatrixCols_le_upperBound`: Equation (3) (`\label{lu}`)
  constant-time confounding interval bounds $l(w, z)$ and $u(w, z)$ and box sharpness.

## Source correspondence

From `main.tex` (`arXiv:2408.09634v1`):

- `\label{formula}` (Section 2, Equation (1), lines 164--167):
  `coeffDet_lt_one_of_augDesign`, `multCorr_lt_one_of_augDesign`, `adjSlope_eq_vecStdDev_div_mul`,
  `adjSlope_residual_eq_formula`.
- `\label{bounds}` (Section 2, Equations (2a)--(2c), lines 168--176):
  `coeffDet_blockCovariates_eq_add`, `coeffDet_le_coeffDet_blockCovariates`,
  `multCorr_le_multCorr_blockCovariates`, `coeffDet_submatrixCols_le`,
  `multCorr_submatrixCols_le`, `residual_parameter_bounds`.
- `\label{lu}` (Section 2, Equation (3), lines 177--180):
  `upperFactor`, `lowerFactor`, `lowerFactor_le_and_le_upperFactor`,
  `exists_mem_box_eq_upperFactor`, `exists_mem_box_eq_lowerFactor`, `lowerBound`, `upperBound`,
  `lowerBound_le_adjSlope_residual`, `adjSlope_residual_le_upperBound`,
  `lowerBound_le_adjSlope_submatrixCols`, `adjSlope_submatrixCols_le_upperBound`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2408_09634

/-! ### Section 2, Equation (1) (`\label{formula}`): Sensitivity Representation of Adjusted Slopes
-/

section SensitivityFormula

variable {ι α γ : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

omit [Fintype γ] [DecidableEq γ] in
/-- Under full column rank of the augmented design `[u  U]`, the coefficient of determination
satisfies $R^2_{U, u} < 1$. -/
theorem coeffDet_lt_one_of_augDesign {u : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign u U)).det) :
    coeffDet U u < 1 := by
  rw [coeffDet_eq_olsProjR2]
  rw [augDesign_def] at h
  exact ProbabilityTheory.olsProjR2_lt_one_of_isUnit_det h

omit [Fintype γ] [DecidableEq γ] in
/-- Under full column rank of `[u  U]`, the multiple correlation satisfies $R_{U, u} < 1$. -/
theorem multCorr_lt_one_of_augDesign {u : ι → ℝ} {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign u U)).det) :
    multCorr U u < 1 := by
  rw [multCorr_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (coeffDet_nonneg U u) (coeffDet_lt_one_of_augDesign h)

omit [Fintype γ] [DecidableEq γ] in
/-- General sensitivity formula for the adjusted slope coefficient $\beta_{u, v; U}$:
$$\beta_{u, v; U} =
  \frac{\sigma_v}{\sigma_u}
  \left(\frac{\rho_{u, v} - R_{U, u} R_{U, v} \hat{\rho}_{u, v}(U)}{1 - R^2_{U, u}}\right).$$ -/
theorem adjSlope_eq_vecStdDev_div_mul {u : ι → ℝ} (v : ι → ℝ) {U : Matrix ι α ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign u U)).det) :
    adjSlope u v U =
      (vecStdDev v / vecStdDev u) *
        ((vecCorr u v - multCorr U u * multCorr U v * fittedCorr U u v) /
          (1 - coeffDet U u)) := by
  rw [adjSlope_def, augDesign_def, vecStdDev_div_vecStdDev, vecCorr_eq_uncenteredCorr,
    multCorr_def, multCorr_def, coeffDet_eq_olsProjR2, coeffDet_eq_olsProjR2,
    fittedCorr_eq_olsProjCorr]
  rw [augDesign_def] at h
  simpa only [dotProduct, sq] using
    ProbabilityTheory.multipleOlsEstimate_fromCols_singleCol_eq_sensitivity v h

/-- **Section 2, Equation (1)** (`\label{formula}`): expressing the residual adjusted slope
$\beta_{x - \hat{x}_w, y - \hat{y}_w; \tilde{z} - \hat{\tilde{z}}_w}$ in terms of residual standard
deviations, residual correlation, residual multiple correlations, and fitted correlation. -/
theorem adjSlope_residual_eq_formula {x : ι → ℝ} (y : ι → ℝ)
    {w : Matrix ι α ℝ} {ztilde : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign (residualVec w x) (residualMat w ztilde))).det) :
    adjSlope (residualVec w x) (residualVec w y) (residualMat w ztilde) =
      (vecStdDev (residualVec w y) / vecStdDev (residualVec w x)) *
        ((vecCorr (residualVec w x) (residualVec w y) -
          multCorr (residualMat w ztilde) (residualVec w x) *
            multCorr (residualMat w ztilde) (residualVec w y) *
            fittedCorr (residualMat w ztilde) (residualVec w x) (residualVec w y)) /
          (1 - coeffDet (residualMat w ztilde) (residualVec w x))) :=
  adjSlope_eq_vecStdDev_div_mul (residualVec w y) h

end SensitivityFormula

/-! ### Section 2, Equations (2a)--(2c) (`\label{bounds}`): Monotonicity of $R^2$ and $R$ -/

section MonotonicityAndParameterBounds

variable {ι : Type*} [Fintype ι]

/-- Reindexing the columns of `U` along an equivalence `e : α₁ ≃ α₂` preserves `coeffDet`. -/
theorem coeffDet_submatrix_equiv {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] (e : α₁ ≃ α₂) (U : Matrix ι α₂ ℝ) (v : ι → ℝ) :
    coeffDet (U.submatrix id e) v = coeffDet U v := by
  rw [coeffDet_def, coeffDet_def, fittedVec_submatrix_equiv]

/-- Reindexing the columns of `U` along an equivalence `e : α₁ ≃ α₂` preserves `multCorr`. -/
theorem multCorr_submatrix_equiv {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] (e : α₁ ≃ α₂) (U : Matrix ι α₂ ℝ) (v : ι → ℝ) :
    multCorr (U.submatrix id e) v = multCorr U v := by
  rw [multCorr_def, multCorr_def, coeffDet_submatrix_equiv]

/-- Exact additive decomposition of $R^2$ across a two-block covariate matrix $[w \;\; z]$:
$$R^2_{[w \;\; z], v} = R^2_{w, v} + R^2_{z - \hat{z}_w, v}.$$ -/
theorem coeffDet_blockCovariates_eq_add {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det) (v : ι → ℝ) :
    coeffDet (blockCovariates w z) v = coeffDet w v + coeffDet (residualMat w z) v := by
  rw [coeffDet_eq_olsProjR2, coeffDet_eq_olsProjR2, coeffDet_eq_olsProjR2, blockCovariates_def,
    residualMat_eq_residualizeMatrix]
  rw [blockCovariates_def] at h
  exact ProbabilityTheory.olsProjR2_fromCols_eq_add h v

/-- Adding a second block of covariates $z$ to $w$ cannot decrease the coefficient of
determination: $R^2_{w, v} \le R^2_{[w \;\; z], v}$. -/
theorem coeffDet_le_coeffDet_blockCovariates {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det) (v : ι → ℝ) :
    coeffDet w v ≤ coeffDet (blockCovariates w z) v := by
  rw [coeffDet_blockCovariates_eq_add h v]
  exact le_add_of_nonneg_right (coeffDet_nonneg _ v)

/-- Adding a second block of covariates $z$ to $w$ cannot decrease the multiple correlation:
$R_{w, v} \le R_{[w \;\; z], v}$. -/
theorem multCorr_le_multCorr_blockCovariates {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {w : Matrix ι α ℝ} {z : Matrix ι γ ℝ}
    (h : IsUnit (ProbabilityTheory.gramMatrix (blockCovariates w z)).det) (v : ι → ℝ) :
    multCorr w v ≤ multCorr (blockCovariates w z) v := by
  rw [multCorr_def, multCorr_def]
  exact Real.sqrt_le_sqrt (coeffDet_le_coeffDet_blockCovariates h v)

/-- Extracting a column submatrix `submatrixCols s I` commutes with `fittedMat w`. -/
theorem fittedMat_submatrixCols {κ α : Type*} [Fintype α] [DecidableEq α]
    (w : Matrix ι α ℝ) (s : Matrix ι κ ℝ) (I : Finset κ) :
    fittedMat w (submatrixCols s I) = submatrixCols (fittedMat w s) I := by
  ext i k; simp only [fittedMat_apply, submatrixCols_apply]

/-- Extracting a column submatrix `submatrixCols s I` commutes with `residualMat w`. -/
theorem residualMat_submatrixCols {κ α : Type*} [Fintype α] [DecidableEq α]
    (w : Matrix ι α ℝ) (s : Matrix ι κ ℝ) (I : Finset κ) :
    residualMat w (submatrixCols s I) = submatrixCols (residualMat w s) I := by
  ext i k; simp only [residualMat_apply, submatrixCols_apply, fittedMat_apply]

/-- Full column rank is hereditary under restriction to a smaller covariate subset `I₁ ⊆ I₂`. -/
theorem isUnit_det_gramMatrix_submatrixCols_of_subset {κ : Type*} [DecidableEq κ]
    (M : Matrix ι κ ℝ) {I₁ I₂ : Finset κ} (hsub : I₁ ⊆ I₂)
    (h : IsUnit (ProbabilityTheory.gramMatrix (submatrixCols M I₂)).det) :
    IsUnit (ProbabilityTheory.gramMatrix (submatrixCols M I₁)).det := by
  let S : Finset I₂ := Finset.univ.filter fun x : I₂ ↦ (x : κ) ∈ I₁
  let e : I₁ ≃ S :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hsub hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      invFun := fun ⟨⟨k, _⟩, hk⟩ ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hmat : submatrixCols M I₁ =
      ((submatrixCols M I₂).submatrix id (Subtype.val : S → I₂)).submatrix id e := by
    ext i j; simp [e]
  rw [hmat, isUnit_det_gramMatrix_submatrix_equiv]
  exact ProbabilityTheory.isUnit_det_gramMatrix_submatrix_subtype h S

/-- Full column rank of the augmented design `[x  s[, I₂]]` is hereditary under `I₁ ⊆ I₂`. -/
theorem isUnit_det_gramMatrix_augDesign_submatrixCols_of_subset {κ : Type*} [DecidableEq κ]
    (x : ι → ℝ) (s : Matrix ι κ ℝ) {I₁ I₂ : Finset κ} (hsub : I₁ ⊆ I₂)
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x (submatrixCols s I₂))).det) :
    IsUnit (ProbabilityTheory.gramMatrix (augDesign x (submatrixCols s I₁))).det := by
  let e : I₁ ⊕ ↥(I₂ \ I₁) ≃ I₂ :=
    { toFun := Sum.elim (fun y ↦ ⟨y.1, hsub y.2⟩) (fun y ↦ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
      invFun := fun y ↦ if hy : y.1 ∈ I₁ then Sum.inl ⟨y.1, hy⟩ else
        Sum.inr ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
      left_inv := fun c ↦ by
        rcases c with y | y
        · simp [y.2]
        · simp [(Finset.mem_sdiff.mp y.2).2]
      right_inv := fun y ↦ by
        by_cases hy : y.1 ∈ I₁ <;> simp [hy] }
  have hmat : blockCovariates (submatrixCols s I₁) (submatrixCols s (I₂ \ I₁)) =
      (submatrixCols s I₂).submatrix id e := by
    ext i (j | k) <;> simp [e]
  have haug_block : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (blockCovariates (submatrixCols s I₁) (submatrixCols s (I₂ \ I₁))))).det := by
    rw [hmat, augDesign_submatrix_equiv, isUnit_det_gramMatrix_submatrix_equiv]
    exact h
  obtain ⟨hb, hrx_block⟩ := (isUnit_det_gramMatrix_augDesign_iff x _).mp haug_block
  obtain ⟨hI₁, _⟩ := (isUnit_det_gramMatrix_blockCovariates_iff _ _).mp hb
  refine (isUnit_det_gramMatrix_augDesign_iff x (submatrixCols s I₁)).mpr ⟨hI₁, fun hrx0 ↦ ?_⟩
  apply hrx_block
  rw [residualVec_blockCovariates_eq_residualVec_residualMat hb x, hrx0, residualVec_zero]

/-- Full column rank of `[x  s]` implies full column rank of `[x  s[, I]]` for every `I : Finset κ`.
-/
theorem isUnit_det_gramMatrix_augDesign_submatrixCols_of_full {κ : Type*} [Fintype κ]
    [DecidableEq κ] (x : ι → ℝ) (s : Matrix ι κ ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix (augDesign x s)).det) (I : Finset κ) :
    IsUnit (ProbabilityTheory.gramMatrix (augDesign x (submatrixCols s I))).det := by
  let e : ↥(Finset.univ : Finset κ) ≃ κ := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hsub : submatrixCols s Finset.univ = s.submatrix id e := by
    ext i j; simp [e]
  have huniv : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s Finset.univ))).det := by
    rw [hsub, augDesign_submatrix_equiv, isUnit_det_gramMatrix_submatrix_equiv]
    exact h
  exact isUnit_det_gramMatrix_augDesign_submatrixCols_of_subset x s (Finset.subset_univ I) huniv

/-- Monotonicity of $R^2$ over indexed column submatrices: if `I₁ ⊆ I₂` and `M[, I₂]` has full
column rank, then $R^2_{M[, I_1], v} \le R^2_{M[, I_2], v}$. -/
theorem coeffDet_submatrixCols_le {κ : Type*} [DecidableEq κ]
    (M : Matrix ι κ ℝ) {I₁ I₂ : Finset κ} (hsub : I₁ ⊆ I₂)
    (h : IsUnit (ProbabilityTheory.gramMatrix (submatrixCols M I₂)).det) (v : ι → ℝ) :
    coeffDet (submatrixCols M I₁) v ≤ coeffDet (submatrixCols M I₂) v := by
  rw [coeffDet_eq_olsProjR2, coeffDet_eq_olsProjR2, submatrixCols_def, submatrixCols_def]
  rw [submatrixCols_def] at h
  exact ProbabilityTheory.olsProjR2_submatrix_mono M hsub h v

/-- Monotonicity of the multiple correlation $R$ over indexed column submatrices (`I₁ ⊆ I₂`). -/
theorem multCorr_submatrixCols_le {κ : Type*} [DecidableEq κ]
    (M : Matrix ι κ ℝ) {I₁ I₂ : Finset κ} (hsub : I₁ ⊆ I₂)
    (h : IsUnit (ProbabilityTheory.gramMatrix (submatrixCols M I₂)).det) (v : ι → ℝ) :
    multCorr (submatrixCols M I₁) v ≤ multCorr (submatrixCols M I₂) v := by
  rw [multCorr_def, multCorr_def]
  exact Real.sqrt_le_sqrt (coeffDet_submatrixCols_le M hsub h v)

/-- **Section 2, Equations (2a)--(2c)** (`\label{bounds}`): for disjoint covariate index subsets
`I_w` and `I_z` and any candidate subindex `I_ztilde ⊆ I_z`, setting $w = s[, I_w]$,
$z = s[, I_z]$, and $\tilde{z} = s[, I_{\tilde{z}}]$, the residual fitted correlation and residual
coefficients of determination satisfy
$$-1 \le \hat{\rho}_{x - \hat{x}_w, y - \hat{y}_w}(\tilde{z} - \hat{\tilde{z}}_w) \le 1,$$
$$0 \le R^2_{\tilde{z} - \hat{\tilde{z}}_w, x - \hat{x}_w} \le R^2_{z - \hat{z}_w, x - \hat{x}_w},
\qquad
0 \le R^2_{\tilde{z} - \hat{\tilde{z}}_w, y - \hat{y}_w} \le R^2_{z - \hat{z}_w, y - \hat{y}_w}.$$
-/
theorem residual_parameter_bounds {κ : Type*} [DecidableEq κ] (s : Matrix ι κ ℝ)
    {I_w I_z I_ztilde : Finset κ} (hsub : I_ztilde ⊆ I_z)
    (hz : IsUnit (ProbabilityTheory.gramMatrix
      (residualMat (submatrixCols s I_w) (submatrixCols s I_z))).det)
    (x y : ι → ℝ) :
    let w := submatrixCols s I_w
    let z := submatrixCols s I_z
    let ztilde := submatrixCols s I_ztilde
    (-1 ≤ fittedCorr (residualMat w ztilde) (residualVec w x) (residualVec w y) ∧
      fittedCorr (residualMat w ztilde) (residualVec w x) (residualVec w y) ≤ 1) ∧
    (0 ≤ coeffDet (residualMat w ztilde) (residualVec w x) ∧
      coeffDet (residualMat w ztilde) (residualVec w x) ≤
        coeffDet (residualMat w z) (residualVec w x)) ∧
    (0 ≤ coeffDet (residualMat w ztilde) (residualVec w y) ∧
      coeffDet (residualMat w ztilde) (residualVec w y) ≤
        coeffDet (residualMat w z) (residualVec w y)) := by
  intro w z ztilde
  rw [residualMat_submatrixCols] at hz
  simp only [w, z, ztilde, residualMat_submatrixCols]
  exact ⟨⟨neg_one_le_fittedCorr _ _ _, fittedCorr_le_one _ _ _⟩,
    ⟨coeffDet_nonneg _ _, coeffDet_submatrixCols_le (residualMat w s) hsub hz (residualVec w x)⟩,
    ⟨coeffDet_nonneg _ _, coeffDet_submatrixCols_le (residualMat w s) hsub hz (residualVec w y)⟩⟩

end MonotonicityAndParameterBounds

/-! ### Section 2, Equation (3) (`\label{lu}`): Confounding Interval Bounds $l(w, z)$ and $u(w, z)$
-/

section ConfoundingIntervalBounds

/-- One-dimensional upper rational envelope $g_+(t) = (\rho + t \overline{R}_y) / (1 - t^2)$
obtained by setting $R_y = \overline{R}_y$ and $\hat{\rho} = -1$ in Equation (1). -/
noncomputable def upperEnvelope (ρ Ry t : ℝ) : ℝ :=
  ProbabilityTheory.confoundingUpperEnvelope ρ Ry t

lemma upperEnvelope_eq_confoundingUpperEnvelope (ρ Ry t : ℝ) :
    upperEnvelope ρ Ry t = ProbabilityTheory.confoundingUpperEnvelope ρ Ry t := by rfl

lemma upperEnvelope_def (ρ Ry t : ℝ) : upperEnvelope ρ Ry t = (ρ + t * Ry) / (1 - t ^ 2) :=
  ProbabilityTheory.confoundingUpperEnvelope_def ρ Ry t

/-- One-dimensional lower rational envelope $g_-(t) = (\rho - t \overline{R}_y) / (1 - t^2)$
obtained by setting $R_y = \overline{R}_y$ and $\hat{\rho} = 1$ in Equation (1). -/
noncomputable def lowerEnvelope (ρ Ry t : ℝ) : ℝ :=
  ProbabilityTheory.confoundingLowerEnvelope ρ Ry t

lemma lowerEnvelope_eq_confoundingLowerEnvelope (ρ Ry t : ℝ) :
    lowerEnvelope ρ Ry t = ProbabilityTheory.confoundingLowerEnvelope ρ Ry t := by rfl

lemma lowerEnvelope_def (ρ Ry t : ℝ) : lowerEnvelope ρ Ry t = (ρ - t * Ry) / (1 - t ^ 2) :=
  ProbabilityTheory.confoundingLowerEnvelope_def ρ Ry t

theorem lowerEnvelope_eq_neg_upperEnvelope (ρ Ry t : ℝ) :
    lowerEnvelope ρ Ry t = -upperEnvelope (-ρ) Ry t :=
  ProbabilityTheory.confoundingLowerEnvelope_eq_neg_confoundingUpperEnvelope ρ Ry t

/-- Clamped critical point $t_+ \in [0, \overline{R}_x]$ of `upperEnvelope ρ Ry` on
$[0, \overline{R}_x]$. -/
noncomputable def critPointUpper (ρ Rx Ry : ℝ) : ℝ :=
  ProbabilityTheory.confoundingCritPointUpper ρ Rx Ry

lemma critPointUpper_eq_confoundingCritPointUpper (ρ Rx Ry : ℝ) :
    critPointUpper ρ Rx Ry = ProbabilityTheory.confoundingCritPointUpper ρ Rx Ry := by rfl

lemma critPointUpper_def (ρ Rx Ry : ℝ) :
    critPointUpper ρ Rx Ry = min Rx (max 0 ((-ρ - √(ρ ^ 2 - Ry ^ 2)) / Ry)) :=
  ProbabilityTheory.confoundingCritPointUpper_def ρ Rx Ry

/-- Clamped critical point $t_- \in [0, \overline{R}_x]$ of `lowerEnvelope ρ Ry` on
$[0, \overline{R}_x]$. -/
noncomputable def critPointLower (ρ Rx Ry : ℝ) : ℝ :=
  ProbabilityTheory.confoundingCritPointLower ρ Rx Ry

lemma critPointLower_eq_confoundingCritPointLower (ρ Rx Ry : ℝ) :
    critPointLower ρ Rx Ry = ProbabilityTheory.confoundingCritPointLower ρ Rx Ry := by rfl

lemma critPointLower_def (ρ Rx Ry : ℝ) :
    critPointLower ρ Rx Ry = min Rx (max 0 ((ρ - √(ρ ^ 2 - Ry ^ 2)) / Ry)) :=
  ProbabilityTheory.confoundingCritPointLower_def ρ Rx Ry

theorem critPointLower_eq_critPointUpper_neg (ρ Rx Ry : ℝ) :
    critPointLower ρ Rx Ry = critPointUpper (-ρ) Rx Ry :=
  ProbabilityTheory.confoundingCritPointLower_eq_confoundingCritPointUpper_neg ρ Rx Ry

/-- Dimensionless upper confounding factor maximizing $(\rho - R_x R_y \hat{\rho}) / (1 - R_x^2)$
over $[0, \overline{R}_x] \times [0, \overline{R}_y] \times [-1, 1]$ in $O(1)$ time
(`\cite[Proposition 2.2]{KOA}`). -/
noncomputable def upperFactor (ρ Rx Ry : ℝ) : ℝ :=
  ProbabilityTheory.confoundingUpperFactor ρ Rx Ry

lemma upperFactor_eq_confoundingUpperFactor (ρ Rx Ry : ℝ) :
    upperFactor ρ Rx Ry = ProbabilityTheory.confoundingUpperFactor ρ Rx Ry := by rfl

lemma upperFactor_def (ρ Rx Ry : ℝ) :
    upperFactor ρ Rx Ry =
      max (upperEnvelope ρ Ry 0)
        (max (upperEnvelope ρ Ry Rx) (upperEnvelope ρ Ry (critPointUpper ρ Rx Ry))) :=
  ProbabilityTheory.confoundingUpperFactor_def ρ Rx Ry

/-- Dimensionless lower confounding factor minimizing $(\rho - R_x R_y \hat{\rho}) / (1 - R_x^2)$
over $[0, \overline{R}_x] \times [0, \overline{R}_y] \times [-1, 1]$ in $O(1)$ time
(`\cite[Proposition 2.2]{KOA}`). -/
noncomputable def lowerFactor (ρ Rx Ry : ℝ) : ℝ :=
  ProbabilityTheory.confoundingLowerFactor ρ Rx Ry

lemma lowerFactor_eq_confoundingLowerFactor (ρ Rx Ry : ℝ) :
    lowerFactor ρ Rx Ry = ProbabilityTheory.confoundingLowerFactor ρ Rx Ry := by rfl

lemma lowerFactor_def (ρ Rx Ry : ℝ) :
    lowerFactor ρ Rx Ry =
      min (lowerEnvelope ρ Ry 0)
        (min (lowerEnvelope ρ Ry Rx) (lowerEnvelope ρ Ry (critPointLower ρ Rx Ry))) :=
  ProbabilityTheory.confoundingLowerFactor_def ρ Rx Ry

theorem lowerFactor_eq_neg_upperFactor (ρ Rx Ry : ℝ) :
    lowerFactor ρ Rx Ry = -upperFactor (-ρ) Rx Ry :=
  ProbabilityTheory.confoundingLowerFactor_eq_neg_confoundingUpperFactor ρ Rx Ry

@[simp]
theorem upperFactor_zero_right (ρ : ℝ) : upperFactor ρ 0 0 = ρ :=
  ProbabilityTheory.confoundingUpperFactor_zero_right ρ

@[simp]
theorem lowerFactor_zero_right (ρ : ℝ) : lowerFactor ρ 0 0 = ρ :=
  ProbabilityTheory.confoundingLowerFactor_zero_right ρ

/-- Exact maximum property of `upperFactor` along the 1D upper envelope `upperEnvelope ρ Ry` on
$[0, \overline{R}_x]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$. -/
theorem upperEnvelope_le_upperFactor {ρ Rx Ry t : ℝ}
    (ht0 : 0 ≤ t) (htRx : t ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    upperEnvelope ρ Ry t ≤ upperFactor ρ Rx Ry :=
  ProbabilityTheory.confoundingUpperEnvelope_le_confoundingUpperFactor ρ Rx Ry t
    ht0 htRx hRx1 hRy0

/-- Exact minimum property of `lowerFactor` along the 1D lower envelope `lowerEnvelope ρ Ry` on
$[0, \overline{R}_x]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$. -/
theorem lowerFactor_le_lowerEnvelope {ρ Rx Ry t : ℝ}
    (ht0 : 0 ≤ t) (htRx : t ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    lowerFactor ρ Rx Ry ≤ lowerEnvelope ρ Ry t :=
  ProbabilityTheory.confoundingLowerFactor_le_confoundingLowerEnvelope ρ Rx Ry t
    ht0 htRx hRx1 hRy0

/-- **Constant-Time Box Optimization (`\cite[Proposition 2.2]{KOA}`)**: for any parameters
$(r_x, r_y, \hat{\rho}) \in [0, \overline{R}_x] \times [0, \overline{R}_y] \times [-1, 1]$ with
$\overline{R}_x < 1$,
$$\mathrm{lowerFactor}(\rho, \overline{R}_x, \overline{R}_y) \le
  \frac{\rho - r_x r_y \hat{\rho}}{1 - r_x^2} \le
  \mathrm{upperFactor}(\rho, \overline{R}_x, \overline{R}_y).$$ -/
theorem lowerFactor_le_and_le_upperFactor (ρ : ℝ) {Rx Ry rx ry rhat : ℝ}
    (hrhat : -1 ≤ rhat ∧ rhat ≤ 1)
    (hrx : 0 ≤ rx ∧ rx ≤ Rx) (hry : 0 ≤ ry ∧ ry ≤ Ry) (hRx1 : Rx < 1) :
    lowerFactor ρ Rx Ry ≤ (ρ - rx * ry * rhat) / (1 - rx ^ 2) ∧
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) ≤ upperFactor ρ Rx Ry :=
  ProbabilityTheory.confoundingLowerFactor_le_and_le_confoundingUpperFactor
    ρ Rx Ry rx ry rhat hrhat hrx hry hRx1

/-- Sharpness of `upperFactor` on the parameter box $[0, \overline{R}_x] \times
[0, \overline{R}_y] \times [-1, 1]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$:
there exists $(r_x, r_y, \hat{\rho})$ in the box with $1 - r_x^2 > 0$ achieving
`upperFactor ρ Rx Ry`. -/
theorem exists_mem_box_eq_upperFactor {ρ Rx Ry : ℝ}
    (hRx0 : 0 ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    ∃ rx ry rhat : ℝ,
      (-1 ≤ rhat ∧ rhat ≤ 1) ∧ (0 ≤ rx ∧ rx ≤ Rx) ∧ (0 ≤ ry ∧ ry ≤ Ry) ∧
      0 < 1 - rx ^ 2 ∧
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) = upperFactor ρ Rx Ry :=
  ProbabilityTheory.exists_mem_box_eq_confoundingUpperFactor ρ Rx Ry hRx0 hRx1 hRy0

/-- Sharpness of `lowerFactor` on the parameter box $[0, \overline{R}_x] \times
[0, \overline{R}_y] \times [-1, 1]$ when $0 \le \overline{R}_x < 1$ and $0 \le \overline{R}_y$:
there exists $(r_x, r_y, \hat{\rho})$ in the box with $1 - r_x^2 > 0$ achieving
`lowerFactor ρ Rx Ry`. -/
theorem exists_mem_box_eq_lowerFactor {ρ Rx Ry : ℝ}
    (hRx0 : 0 ≤ Rx) (hRx1 : Rx < 1) (hRy0 : 0 ≤ Ry) :
    ∃ rx ry rhat : ℝ,
      (-1 ≤ rhat ∧ rhat ≤ 1) ∧ (0 ≤ rx ∧ rx ≤ Rx) ∧ (0 ≤ ry ∧ ry ≤ Ry) ∧
      0 < 1 - rx ^ 2 ∧
      (ρ - rx * ry * rhat) / (1 - rx ^ 2) = lowerFactor ρ Rx Ry :=
  ProbabilityTheory.exists_mem_box_eq_confoundingLowerFactor ρ Rx Ry hRx0 hRx1 hRy0

variable {ι κ α γ : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- Lower confounding bound $l(w, z)$ from Section 2, Equation (3) (`\label{lu}`). -/
noncomputable def lowerBound (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) : ℝ :=
  ProbabilityTheory.confoundingLowerBound (residualVec w x) (residualVec w y) (residualMat w z)

lemma lowerBound_eq_confoundingLowerBound (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    lowerBound x y w z =
      ProbabilityTheory.confoundingLowerBound
        (residualVec w x) (residualVec w y) (residualMat w z) := by rfl

lemma lowerBound_def (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    lowerBound x y w z =
      (vecStdDev (residualVec w y) / vecStdDev (residualVec w x)) *
        lowerFactor (vecCorr (residualVec w x) (residualVec w y))
          (multCorr (residualMat w z) (residualVec w x))
          (multCorr (residualMat w z) (residualVec w y)) := by
  rw [lowerBound_eq_confoundingLowerBound, ProbabilityTheory.confoundingLowerBound_def,
    vecStdDev_div_vecStdDev, vecCorr_eq_uncenteredCorr, multCorr_def, multCorr_def,
    coeffDet_eq_olsProjR2, coeffDet_eq_olsProjR2, lowerFactor_eq_confoundingLowerFactor]
  simp only [dotProduct, sq]

/-- Upper confounding bound $u(w, z)$ from Section 2, Equation (3) (`\label{lu}`). -/
noncomputable def upperBound (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) : ℝ :=
  ProbabilityTheory.confoundingUpperBound (residualVec w x) (residualVec w y) (residualMat w z)

lemma upperBound_eq_confoundingUpperBound (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    upperBound x y w z =
      ProbabilityTheory.confoundingUpperBound
        (residualVec w x) (residualVec w y) (residualMat w z) := by rfl

lemma upperBound_def (x y : ι → ℝ) (w : Matrix ι α ℝ) (z : Matrix ι γ ℝ) :
    upperBound x y w z =
      (vecStdDev (residualVec w y) / vecStdDev (residualVec w x)) *
        upperFactor (vecCorr (residualVec w x) (residualVec w y))
          (multCorr (residualMat w z) (residualVec w x))
          (multCorr (residualMat w z) (residualVec w y)) := by
  rw [upperBound_eq_confoundingUpperBound, ProbabilityTheory.confoundingUpperBound_def,
    vecStdDev_div_vecStdDev, vecCorr_eq_uncenteredCorr, multCorr_def, multCorr_def,
    coeffDet_eq_olsProjR2, coeffDet_eq_olsProjR2, upperFactor_eq_confoundingUpperFactor]
  simp only [dotProduct, sq]

/-- When `z` has no columns (`[IsEmpty γ]`), `lowerBound x y w z` collapses to the simple slope
$\beta_{x - \hat{x}_w, y - \hat{y}_w}$ on the `w`-residuals. -/
theorem lowerBound_of_isEmpty [IsEmpty γ] {x : ι → ℝ} (y : ι → ℝ)
    {w : Matrix ι α ℝ} (z : Matrix ι γ ℝ) (hrx : residualVec w x ≠ 0) :
    lowerBound x y w z = simpleSlope (residualVec w x) (residualVec w y) := by
  rw [lowerBound_def, multCorr_of_isEmpty, multCorr_of_isEmpty, lowerFactor_zero_right,
    simpleSlope_eq_vecStdDev_div_mul_vecCorr hrx]

/-- When `z` has no columns (`[IsEmpty γ]`), `upperBound x y w z` collapses to the simple slope
$\beta_{x - \hat{x}_w, y - \hat{y}_w}$ on the `w`-residuals. -/
theorem upperBound_of_isEmpty [IsEmpty γ] {x : ι → ℝ} (y : ι → ℝ)
    {w : Matrix ι α ℝ} (z : Matrix ι γ ℝ) (hrx : residualVec w x ≠ 0) :
    upperBound x y w z = simpleSlope (residualVec w x) (residualVec w y) := by
  rw [upperBound_def, multCorr_of_isEmpty, multCorr_of_isEmpty, upperFactor_zero_right,
    simpleSlope_eq_vecStdDev_div_mul_vecCorr hrx]

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
private lemma isUnit_det_gramMatrix_augDesign_blockCovariates_submatrixCols [DecidableEq κ]
    (s : Matrix ι κ ℝ) {I_w I_z : Finset κ} (hdisj : Disjoint I_w I_z) (x : ι → ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det) :
    IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (blockCovariates (submatrixCols s I_w) (submatrixCols s I_z)))).det := by
  let e : I_w ⊕ I_z ≃ ↥(I_w ∪ I_z) :=
    (Equiv.Set.union (Finset.disjoint_coe.mpr hdisj)).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_union.symm)
  have hmat : blockCovariates (submatrixCols s I_w) (submatrixCols s I_z) =
      (submatrixCols s (I_w ∪ I_z)).submatrix id e := by
    ext i c
    rcases c with j | k <;> simp only [blockCovariates_apply_inl, blockCovariates_apply_inr,
      Matrix.submatrix_apply, id_eq, submatrixCols_apply] <;> rfl
  rw [hmat, augDesign_submatrix_equiv, isUnit_det_gramMatrix_submatrix_equiv]
  exact h

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
/-- **Section 2, Equation (3), Lower Bound** (`\label{lu}`): for disjoint covariate index subsets
`I_w` and `I_z` and any candidate subindex `I_ztilde ⊆ I_z`, setting $w = s[, I_w]$,
$z = s[, I_z]$, and $\tilde{z} = s[, I_{\tilde{z}}]$,
$$l(w, z) \le \beta_{x - \hat{x}_w, y - \hat{y}_w; \tilde{z} - \hat{\tilde{z}}_w}.$$ -/
theorem lowerBound_le_adjSlope_residual [DecidableEq κ] (s : Matrix ι κ ℝ)
    {I_w I_z I_ztilde : Finset κ} (hdisj : Disjoint I_w I_z) (hsub : I_ztilde ⊆ I_z)
    {x : ι → ℝ} (y : ι → ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det) :
    lowerBound x y (submatrixCols s I_w) (submatrixCols s I_z) ≤
      adjSlope (residualVec (submatrixCols s I_w) x)
        (residualVec (submatrixCols s I_w) y)
        (residualMat (submatrixCols s I_w) (submatrixCols s I_ztilde)) := by
  have hblock_aug :=
    isUnit_det_gramMatrix_augDesign_blockCovariates_submatrixCols s hdisj x h
  obtain ⟨_, hres_z⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff
    x (submatrixCols s I_w) (submatrixCols s I_z)).mp hblock_aug
  rw [augDesign_def] at hres_z
  let S : Finset ↥I_z := Finset.univ.filter fun k : ↥I_z ↦ (k : κ) ∈ I_ztilde
  let e : ↥I_ztilde ≃ ↥S :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hsub hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      invFun := fun ⟨⟨k, _⟩, hk⟩ ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hmat :
      (residualMat (submatrixCols s I_w) (submatrixCols s I_z)).submatrix
          id (Subtype.val : ↥S → ↥I_z) =
        (residualMat (submatrixCols s I_w) (submatrixCols s I_ztilde)).submatrix id e.symm := by
    ext i k; simp [residualMat_submatrixCols, e]
  have hres := ProbabilityTheory.confoundingLowerBound_le_multipleOlsEstimate
    (residualVec (submatrixCols s I_w) y) hres_z S
  rw [hmat, ← augDesign_def, ← adjSlope_def, adjSlope_submatrix_equiv e.symm] at hres
  exact hres

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
/-- **Section 2, Equation (3), Upper Bound** (`\label{lu}`): for disjoint covariate index subsets
`I_w` and `I_z` and any candidate subindex `I_ztilde ⊆ I_z`, setting $w = s[, I_w]$,
$z = s[, I_z]$, and $\tilde{z} = s[, I_{\tilde{z}}]$,
$$\beta_{x - \hat{x}_w, y - \hat{y}_w; \tilde{z} - \hat{\tilde{z}}_w} \le u(w, z).$$ -/
theorem adjSlope_residual_le_upperBound [DecidableEq κ] (s : Matrix ι κ ℝ)
    {I_w I_z I_ztilde : Finset κ} (hdisj : Disjoint I_w I_z) (hsub : I_ztilde ⊆ I_z)
    {x : ι → ℝ} (y : ι → ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det) :
    adjSlope (residualVec (submatrixCols s I_w) x)
        (residualVec (submatrixCols s I_w) y)
        (residualMat (submatrixCols s I_w) (submatrixCols s I_ztilde)) ≤
      upperBound x y (submatrixCols s I_w) (submatrixCols s I_z) := by
  have hblock_aug :=
    isUnit_det_gramMatrix_augDesign_blockCovariates_submatrixCols s hdisj x h
  obtain ⟨_, hres_z⟩ := (isUnit_det_gramMatrix_augDesign_blockCovariates_iff
    x (submatrixCols s I_w) (submatrixCols s I_z)).mp hblock_aug
  rw [augDesign_def] at hres_z
  let S : Finset ↥I_z := Finset.univ.filter fun k : ↥I_z ↦ (k : κ) ∈ I_ztilde
  let e : ↥I_ztilde ≃ ↥S :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hsub hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      invFun := fun ⟨⟨k, _⟩, hk⟩ ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hmat :
      (residualMat (submatrixCols s I_w) (submatrixCols s I_z)).submatrix
          id (Subtype.val : ↥S → ↥I_z) =
        (residualMat (submatrixCols s I_w) (submatrixCols s I_ztilde)).submatrix id e.symm := by
    ext i k; simp [residualMat_submatrixCols, e]
  have hres := ProbabilityTheory.multipleOlsEstimate_le_confoundingUpperBound
    (residualVec (submatrixCols s I_w) y) hres_z S
  rw [hmat, ← augDesign_def, ← adjSlope_def, adjSlope_submatrix_equiv e.symm] at hres
  exact hres

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
/-- Combining Equation (3) (`\label{lu}`) with Proposition 3.1 (`\label{Danny}`): for every
`I_ztilde ⊆ I_z`, $l(s[, I_w], s[, I_z]) \le \beta_{x, y; s[, I_w \cup I_{\tilde{z}}]}$. -/
theorem lowerBound_le_adjSlope_submatrixCols [DecidableEq κ] (s : Matrix ι κ ℝ)
    {I_w I_z I_ztilde : Finset κ} (hdisj : Disjoint I_w I_z) (hsub : I_ztilde ⊆ I_z)
    {x : ι → ℝ} (y : ι → ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det) :
    lowerBound x y (submatrixCols s I_w) (submatrixCols s I_z) ≤
      adjSlope x y (submatrixCols s (I_w ∪ I_ztilde)) := by
  have h_tilde := isUnit_det_gramMatrix_augDesign_submatrixCols_of_subset x s
    (Finset.union_subset_union (Finset.Subset.refl I_w) hsub) h
  rw [adjSlope_submatrixCols_union s (hdisj.mono_right hsub) y h_tilde]
  exact lowerBound_le_adjSlope_residual s hdisj hsub y h

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
/-- Combining Equation (3) (`\label{lu}`) with Proposition 3.1 (`\label{Danny}`): for every
`I_ztilde ⊆ I_z`, $\beta_{x, y; s[, I_w \cup I_{\tilde{z}}]} \le u(s[, I_w], s[, I_z])$. -/
theorem adjSlope_submatrixCols_le_upperBound [DecidableEq κ] (s : Matrix ι κ ℝ)
    {I_w I_z I_ztilde : Finset κ} (hdisj : Disjoint I_w I_z) (hsub : I_ztilde ⊆ I_z)
    {x : ι → ℝ} (y : ι → ℝ)
    (h : IsUnit (ProbabilityTheory.gramMatrix
      (augDesign x (submatrixCols s (I_w ∪ I_z)))).det) :
    adjSlope x y (submatrixCols s (I_w ∪ I_ztilde)) ≤
      upperBound x y (submatrixCols s I_w) (submatrixCols s I_z) := by
  have h_tilde := isUnit_det_gramMatrix_augDesign_submatrixCols_of_subset x s
    (Finset.union_subset_union (Finset.Subset.refl I_w) hsub) h
  rw [adjSlope_submatrixCols_union s (hdisj.mono_right hsub) y h_tilde]
  exact adjSlope_residual_le_upperBound s hdisj hsub y h

end ConfoundingIntervalBounds

end Papers.arxiv_2408_09634
