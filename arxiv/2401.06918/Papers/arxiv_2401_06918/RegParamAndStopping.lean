module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ariana N. Brown, Malena Sabaté Landman, James G. Nagy, "H-CMRH: An Inner Product Free Hybrid Krylov
Method for Large-Scale Inverse Problems", arXiv:2401.06918v2, https://arxiv.org/abs/2401.06918v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_06918/README.md. -/

public import Papers.arxiv_2401_06918.HybridCMRH

/-!
# Regularization Parameters, GCV, Stopping Criterion, and Spectral Filtering

Formalizes Section 4.2 (plus the algebraic definitions from Sections 3 and 5) of *H-CMRH: An Inner
Product Free Hybrid Krylov Method for Large-Scale Inverse Problems* (`arXiv:2401.06918`):

1. **Optimal regularization parameter error objective**: normal-equations and tall-SVD filter
   reductions for `‖x_{λ,k} - x_true‖²`.
2. **Projected GCV functional `G(λ)`**: `Matrix.gcvFunc`, its closed-form SVD expansion, and strict
   positivity for `0 < k`, `β ≠ 0`, `λ ≠ 0`.
3. **H-CMRH GCV stopping criterion `Ĝ(k)`**: the projected Tikhonov operator
   `A_k† = L_k H_{k+1,k,λ}† L_{k+1}†`, exact residual compression
   `L_{k+1}† (I - A A_k†) b = (I - H H_λ†) (β e₀)`, exact trace identity
   `tr(I - A A_k†) = (n - k) + ∑ λ² / (σ_i² + λ²)`, the stopping functional `Matrix.gcvHat`, its
   SVD closed form and positivity, and the relative-difference stopping predicate.
4. **Spectral filtering and blur kernel definitions**: `Matrix.spectralFilteredVec` and empirical
   filter factor recovery, Gaussian blur kernel `Matrix.spectraBlurMatrix`, and `Matrix.noiseLevel`.

## Main declarations

- `Papers.arxiv_2401_06918.optimalRegErrorSq`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_of_isLeast`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_normal`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_svd`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_svd_simplified`.
- `Papers.arxiv_2401_06918.gcvFunc`, `Papers.arxiv_2401_06918.gcvFunc_eq`,
  `Papers.arxiv_2401_06918.gcvFunc_eq_of_isTallFullSVD`, `Papers.arxiv_2401_06918.gcvFunc_pos`.
- `Papers.arxiv_2401_06918.hcmrhRegOp`, `Papers.arxiv_2401_06918.hcmrhRegOp_toEuclideanLin_eq`,
  `Papers.arxiv_2401_06918.pinv_one_sub_mul_hcmrhRegOp_toEuclideanLin`,
  `Papers.arxiv_2401_06918.card_mul_norm_sq_pinv_one_sub_mul_hcmrhRegOp_eq_svd`,
  `Papers.arxiv_2401_06918.trace_one_sub_mul_hcmrhRegOp_eq_svd`, `Papers.arxiv_2401_06918.gcvHat`,
  `Papers.arxiv_2401_06918.gcvHat_eq_of_isHessenbergDecomp`,
  `Papers.arxiv_2401_06918.gcvHat_eq_of_isTallFullSVD`, `Papers.arxiv_2401_06918.gcvHat_pos`,
  `Papers.arxiv_2401_06918.gcvStoppingCriterion`,
  `Papers.arxiv_2401_06918.gcvStoppingCriterion_of_gcvHat`.
- `Papers.arxiv_2401_06918.spectraBlurMatrix`, `Papers.arxiv_2401_06918.spectralFilteredVec`,
  `Papers.arxiv_2401_06918.empiricalFilterFactor_spectralFilteredVec`,
  `Papers.arxiv_2401_06918.noiseLevel`.

## Source correspondence

Corresponds to `main.tex`:
- Equations (27)–(31): `Papers.arxiv_2401_06918.optimalRegErrorSq`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_of_isLeast`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_normal`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_svd`,
  `Papers.arxiv_2401_06918.optimalRegErrorSq_eq_svd_simplified`.
- Equations (32)–(33): `Papers.arxiv_2401_06918.gcvFunc`, `Papers.arxiv_2401_06918.gcvFunc_eq`,
  `Papers.arxiv_2401_06918.gcvFunc_eq_of_isTallFullSVD`, `Papers.arxiv_2401_06918.gcvFunc_pos`.
- Equations (34)–(38) (assuming `x₀ = 0` when forming `A_k†`; see `README.md#formalization-notes`):
  `Papers.arxiv_2401_06918.hcmrhRegOp`, `Papers.arxiv_2401_06918.hcmrhRegOp_toEuclideanLin_eq`,
  `Papers.arxiv_2401_06918.pinv_one_sub_mul_hcmrhRegOp_toEuclideanLin`,
  `Papers.arxiv_2401_06918.card_mul_norm_sq_pinv_one_sub_mul_hcmrhRegOp_eq_svd`,
  `Papers.arxiv_2401_06918.trace_one_sub_mul_hcmrhRegOp_eq_svd`, `Papers.arxiv_2401_06918.gcvHat`,
  `Papers.arxiv_2401_06918.gcvHat_eq_of_isHessenbergDecomp`,
  `Papers.arxiv_2401_06918.gcvHat_eq_of_isTallFullSVD`, `Papers.arxiv_2401_06918.gcvHat_pos`,
  `Papers.arxiv_2401_06918.gcvStoppingCriterion`,
  `Papers.arxiv_2401_06918.gcvStoppingCriterion_of_gcvHat`.
- Equation (18): `Papers.arxiv_2401_06918.spectraBlurMatrix`,
  `Papers.arxiv_2401_06918.spectraBlurMatrix_isSymm`.
- Equations (19)–(20): `Papers.arxiv_2401_06918.spectralFilteredVec`,
  `Papers.arxiv_2401_06918.empiricalFilterFactor_spectralFilteredVec`.
- Section 5 (`nl`): `Papers.arxiv_2401_06918.noiseLevel`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06918

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Optimal Regularization Parameter Objective (`eq:21`–`eq:24`) -/

section OptimalRegParam

variable {n k : ℕ}

/-- The squared reconstruction error `‖x_{λ,k} - x_true‖²` minimized by the optimal
regularization parameter `λ_k`. -/
noncomputable def optimalRegErrorSq (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ x_true : EuclideanSpace ℝ (Fin n))
    (β lam : ℝ) : ℝ :=
  ‖hcmrhIterate L H x₀ β lam - x_true‖ ^ 2

/-- Definitional expansion of `Matrix.optimalRegErrorSq`. -/
theorem optimalRegErrorSq_def (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ x_true : EuclideanSpace ℝ (Fin n))
    (β lam : ℝ) :
    optimalRegErrorSq L H x₀ x_true β lam = ‖hcmrhIterate L H x₀ β lam - x_true‖ ^ 2 := rfl

/-- **Variational characterization link**: for `lam ≠ 0`, any minimizer `y` of
`y' ↦ ‖β e₀ - H y'‖² + λ² ‖y'‖²` agrees with `hcmrhProjectedSol H β lam`, so
`optimalRegErrorSq L H x₀ x_true β lam = ‖(x₀ + L_k y) - x_true‖²`. -/
theorem optimalRegErrorSq_eq_of_isLeast (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ x_true : EuclideanSpace ℝ (Fin n))
    (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) {y : EuclideanSpace ℝ (Fin k)}
    (hy : ∀ z : EuclideanSpace ℝ (Fin k),
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 ≤
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin z‖ ^ 2 + lam ^ 2 * ‖z‖ ^ 2) :
    optimalRegErrorSq L H x₀ x_true β lam =
      ‖(x₀ + L.firstCols.toEuclideanLin y) - x_true‖ ^ 2 := by
  have hmin := (isLeast_hcmrhProjectedObjective H β hlam).2 ⟨y, rfl⟩
  have heq : ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 =
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (hcmrhProjectedSol H β lam)‖ ^ 2 +
        lam ^ 2 * ‖hcmrhProjectedSol H β lam‖ ^ 2 :=
    le_antisymm (hy (hcmrhProjectedSol H β lam)) hmin
  have hy_eq : y = hcmrhProjectedSol H β lam :=
    (hcmrhProjectedObjective_eq_iff H β hlam y).mp heq
  rw [optimalRegErrorSq_def, hcmrhIterate_def, hy_eq]

private lemma real_conjTranspose_eq_transpose' {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Mᴴ = Mᵀ := by
  ext i j; simp

/-- Normal-equations expansion of `Matrix.optimalRegErrorSq` for `lam ≠ 0`, together with the
invertibility certificate `IsUnit (Hᵀ * H + (lam ^ 2) • 1)` showing the normal-equations system is
nonsingular. -/
theorem optimalRegErrorSq_eq_normal (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ x_true : EuclideanSpace ℝ (Fin n))
    (β : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∧
      optimalRegErrorSq L H x₀ x_true β lam =
        ‖(x₀ + L.firstCols.toEuclideanLin
          (((Hᵀ * H + (lam ^ 2) • 1)⁻¹ * Hᵀ).toEuclideanLin (β • EuclideanSpace.single 0 1))) -
          x_true‖ ^ 2 := by
  have hunit : IsUnit (Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    simpa only [real_conjTranspose_eq_transpose', RCLike.ofReal_real_eq_id, id_eq] using
      isUnit_conjTranspose_mul_self_add_sq_smul_one H hlam
  refine ⟨hunit, ?_⟩
  rw [optimalRegErrorSq_def, hcmrhIterate_def, hcmrhProjectedSol_def, dampedTikhonovMatrix_def,
    real_conjTranspose_eq_transpose', RCLike.ofReal_real_eq_id, id_eq]

/-- Unsimplified tall-SVD expansion of `Matrix.optimalRegErrorSq` via
`(V Σᵀ Σ Vᵀ + λ² I)⁻¹ V Σᵀ Uᵀ` when `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, together with nonsingularity
`IsUnit (V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ + (lam ^ 2) • 1)`. -/
theorem optimalRegErrorSq_eq_svd (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    {σ : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsTallFullSVD U σ V)
    (x₀ x_true : EuclideanSpace ℝ (Fin n)) (β : ℝ) {lam : ℝ}
    (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    IsUnit (V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∧
      optimalRegErrorSq L H x₀ x_true β lam =
        ‖(x₀ + L.firstCols.toEuclideanLin
          (((V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ + (lam ^ 2) • 1)⁻¹ *
            (V * (tallDiag σ)ᵀ * Uᵀ)).toEuclideanLin (β • EuclideanSpace.single 0 1))) -
          x_true‖ ^ 2 := by
  have hH_eq : H = U * tallDiag σ * Vᵀ := hH.2.2
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp hH.1
  have hHTH : Hᵀ * H = V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ := by
    calc Hᵀ * H = (U * tallDiag σ * Vᵀ)ᵀ * (U * tallDiag σ * Vᵀ) := by rw [hH_eq]
      _ = V * (tallDiag σ)ᵀ * (Uᵀ * U) * tallDiag σ * Vᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ := by rw [hUtU, Matrix.mul_one]
  have hHT : Hᵀ = V * (tallDiag σ)ᵀ * Uᵀ := by
    calc Hᵀ = (U * tallDiag σ * Vᵀ)ᵀ := by rw [hH_eq]
      _ = V * (tallDiag σ)ᵀ * Uᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hgram_eq :
      V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) =
        Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by rw [← hHTH]
  have hunit :
      IsUnit (V * (tallDiag σ)ᵀ * tallDiag σ * Vᵀ +
        (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    rw [hgram_eq]
    have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hH.2.1
    have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hH.2.1
    have hmul_right : (Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) *
        (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ) = 1 := by
      rw [transpose_mul_self_add_sq_smul_one_eq_of_isTallFullSVD hH lam]
      calc (V * diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) * Vᵀ) *
            (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ)
          = V * (diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) *
              diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹)) * Vᵀ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc V]
        _ = V * 1 * Vᵀ := by
              rw [diagonal_mul_diagonal]
              have h1 : (diagonal fun i : Fin k ↦
                  (σ i ^ 2 + lam ^ 2) * (σ i ^ 2 + lam ^ 2)⁻¹) = 1 := by
                rw [← diagonal_one]
                exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hden i))
              rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hVVt]
    have hmul_left : (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ) *
        (Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) = 1 := by
      rw [transpose_mul_self_add_sq_smul_one_eq_of_isTallFullSVD hH lam]
      calc (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ) *
            (V * diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) * Vᵀ)
          = V * (diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) *
              diagonal (fun i ↦ σ i ^ 2 + lam ^ 2)) * Vᵀ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc V]
        _ = V * 1 * Vᵀ := by
              rw [diagonal_mul_diagonal]
              have h1 : (diagonal fun i : Fin k ↦
                  (σ i ^ 2 + lam ^ 2)⁻¹ * (σ i ^ 2 + lam ^ 2)) = 1 := by
                rw [← diagonal_one]
                exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hden i))
              rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hVVt]
    exact ⟨⟨_, _, hmul_right, hmul_left⟩, rfl⟩
  refine ⟨hunit, ?_⟩
  rw [optimalRegErrorSq_def, hcmrhIterate_def, hcmrhProjectedSol_def, dampedTikhonovMatrix_def,
    real_conjTranspose_eq_transpose', RCLike.ofReal_real_eq_id, id_eq, hHTH, hHT]

/-- Simplified tall-SVD expansion of `Matrix.optimalRegErrorSq` via
`V (Σᵀ Σ + λ² I)⁻¹ Σᵀ Uᵀ`. -/
theorem optimalRegErrorSq_eq_svd_simplified (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    {σ : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} (hH : H.IsTallFullSVD U σ V)
    (x₀ x_true : EuclideanSpace ℝ (Fin n)) (β : ℝ) {lam : ℝ}
    (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    optimalRegErrorSq L H x₀ x_true β lam =
      ‖(x₀ + L.firstCols.toEuclideanLin
        ((V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (tallDiag σ)ᵀ * Uᵀ).toEuclideanLin
          (β • EuclideanSpace.single 0 1))) -
        x_true‖ ^ 2 := by
  rw [optimalRegErrorSq_def, hcmrhIterate_def, hcmrhProjectedSol_def,
    dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden]

end OptimalRegParam

/-! ### 2. Projected Generalized Cross-Validation (`eq:25`–`eq:26`) -/

section ProjectedGCV

variable {k : ℕ}

/-- The projected GCV function `G(λ)` for `H : Matrix (Fin (k + 1)) (Fin k) ℝ` and initial
residual norm/pivot value `β`. -/
noncomputable def gcvFunc (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) : ℝ :=
  H.standardGCV (β • EuclideanSpace.single 0 1) lam

/-- Definitional expansion of `Matrix.gcvFunc`. -/
theorem gcvFunc_def (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    gcvFunc H β lam = H.standardGCV (β • EuclideanSpace.single 0 1) lam := rfl

/-- Expanded trace-ratio formula for `Matrix.gcvFunc`. -/
theorem gcvFunc_eq (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    gcvFunc H β lam =
      (k : ℝ) * ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin
          (β • EuclideanSpace.single 0 1)‖ ^ 2 /
        (Matrix.trace (1 - H * H.dampedTikhonovMatrix lam)) ^ 2 := by
  rw [gcvFunc_def, standardGCV_eq, Fintype.card_fin]

/-- **Closed-form SVD formula for `G(λ)`**: under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`G(λ) = (k β² (∑ ((λ²/(σ_i² + λ²)) (Uᵀ e₀)_i)² + ((Uᵀ e₀)_k)²)) / (1 + ∑ λ²/(σ_i² + λ²))²`. -/
theorem gcvFunc_eq_of_isTallFullSVD {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {σ : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (β : ℝ) :
    gcvFunc H β lam =
      (k : ℝ) * β ^ 2 *
        ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
          (U 0 (Fin.last k)) ^ 2) /
        (1 + ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2))) ^ 2 :=
  standardGCV_smul_single_zero_eq_of_isTallFullSVD hH hden β

/-- Strict positivity of `gcvFunc H β lam` whenever `0 < k`, `β ≠ 0`, and `lam ≠ 0`. -/
theorem gcvFunc_pos (hk : 0 < k) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) {β lam : ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) :
    0 < gcvFunc H β lam := by
  have hvec : (β • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h0' := congrFun (congrArg WithLp.ofLp h0) 0
    exact hβ (by simpa [EuclideanSpace.single] using h0')
  exact standardGCV_pos hk H hvec hlam

end ProjectedGCV

/-! ### 3. H-CMRH Stopping Criterion (`eq:27`–`eq:tol`) -/

section StoppingCriterion

variable {n k : ℕ}

/-- The H-CMRH projected regularized solution operator
`A_k† = L_k H_{k+1,k,λ}† L_{k+1}† : Matrix (Fin n) (Fin n) ℝ` (for `x₀ = 0`). -/
noncomputable def hcmrhRegOp (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  L.firstCols * H.dampedTikhonovMatrix lam * L.pinv

/-- Definitional expansion of `Matrix.hcmrhRegOp`. -/
theorem hcmrhRegOp_def (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (lam : ℝ) :
    hcmrhRegOp L H lam = L.firstCols * H.dampedTikhonovMatrix lam * L.pinv := rfl

/-- When `A.IsHessenbergDecomp b.ofLp β σ L H` and `k + 1 ≤ n`, `(hcmrhRegOp L H lam) b` equals
the H-CMRH iterate `hcmrhIterate L H 0 β lam`. -/
theorem hcmrhRegOp_toEuclideanLin_eq {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ L H) (hkn : k + 1 ≤ n) (lam : ℝ) :
    (hcmrhRegOp L H lam).toEuclideanLin b = hcmrhIterate L H 0 β lam := by
  have hb_eq : b = β • L.toEuclideanLin (EuclideanSpace.single 0 1) := by
    apply WithLp.ofLp_injective 2
    rw [hHD.r₀_eq]; ext i
    simp [toLpLin_apply, EuclideanSpace.single]
  have hLpinv_b : L.pinv.toEuclideanLin b = β • EuclideanSpace.single 0 1 := by
    rw [hb_eq, map_smul, pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective
      (hHD.mulVec_injective hkn)]
  rw [hcmrhRegOp_def, hcmrhIterate_def, zero_add, hcmrhProjectedSol_def, ← hLpinv_b]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- **Exact residual projection identity**: when `A.IsHessenbergDecomp b.ofLp β σ L H` and
`k + 1 ≤ n`, `L_{k+1}† (I - A A_k†) b = (I - H H_{k+1,k,λ}†) (β e₀)`. -/
theorem pinv_one_sub_mul_hcmrhRegOp_toEuclideanLin {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ L H) (hkn : k + 1 ≤ n) (lam : ℝ) :
    L.pinv.toEuclideanLin ((1 - A * hcmrhRegOp L H lam).toEuclideanLin b) =
      (1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin (β • EuclideanSpace.single 0 1) := by
  have hb_eq : b = β • L.toEuclideanLin (EuclideanSpace.single 0 1) := by
    apply WithLp.ofLp_injective 2
    rw [hHD.r₀_eq]; ext i
    simp [toLpLin_apply, EuclideanSpace.single]
  have hLpinv_b : L.pinv.toEuclideanLin b = β • EuclideanSpace.single 0 1 := by
    rw [hb_eq, map_smul, pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective
      (hHD.mulVec_injective hkn)]
  have hLpinv_L : L.pinv * L = 1 := pinv_mul_self_of_mulVec_injective (hHD.mulVec_injective hkn)
  have hmat : L.pinv * (1 - A * hcmrhRegOp L H lam) =
      (1 - H * H.dampedTikhonovMatrix lam) * L.pinv := by
    calc L.pinv * (1 - A * hcmrhRegOp L H lam)
        = L.pinv - L.pinv * (A * L.firstCols) * H.dampedTikhonovMatrix lam * L.pinv := by
            rw [Matrix.mul_sub, Matrix.mul_one, hcmrhRegOp_def]
            simp only [Matrix.mul_assoc]
      _ = L.pinv - (L.pinv * L) * H * H.dampedTikhonovMatrix lam * L.pinv := by
            rw [hHD.mul_firstCols_eq]; simp only [Matrix.mul_assoc]
      _ = (1 - H * H.dampedTikhonovMatrix lam) * L.pinv := by
            rw [hLpinv_L, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  apply WithLp.ofLp_injective 2
  change L.pinv *ᵥ ((1 - A * hcmrhRegOp L H lam) *ᵥ b.ofLp) =
    (1 - H * H.dampedTikhonovMatrix lam) *ᵥ (β • EuclideanSpace.single 0 1).ofLp
  rw [mulVec_mulVec, hmat, ← mulVec_mulVec]
  exact congrArg ((1 - H * H.dampedTikhonovMatrix lam) *ᵥ ·) (congrArg WithLp.ofLp hLpinv_b)

/-- **SVD numerator identity for the H-CMRH stopping criterion**: under
`A.IsHessenbergDecomp b.ofLp β σ_perm L H`, `k + 1 ≤ n`, `H.IsTallFullSVD U s_val V`, and
`∀ i, s_val i ^ 2 + lam ^ 2 ≠ 0`,
`n ‖L_{k+1}† (I - A A_k†) b‖² = n β² (∑ ((λ²/(s_i² + λ²)) (Uᵀ e₀)_i)² + ((Uᵀ e₀)_k)²)`. -/
theorem card_mul_norm_sq_pinv_one_sub_mul_hcmrhRegOp_eq_svd {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ_perm : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {s_val : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ_perm L H) (hkn : k + 1 ≤ n)
    (hH : H.IsTallFullSVD U s_val V) {lam : ℝ} (hden : ∀ i : Fin k, s_val i ^ 2 + lam ^ 2 ≠ 0) :
    (n : ℝ) * ‖L.pinv.toEuclideanLin ((1 - A * hcmrhRegOp L H lam).toEuclideanLin b)‖ ^ 2 =
      (n : ℝ) * β ^ 2 *
        ((∑ i : Fin k, ((lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
          (U 0 (Fin.last k)) ^ 2) := by
  rw [pinv_one_sub_mul_hcmrhRegOp_toEuclideanLin hHD hkn lam,
    norm_one_sub_mul_dampedTikhonovMatrix_smul_single_zero_sq_of_isTallFullSVD hH hden β, mul_assoc]

/-- **Exact trace identity for `I - A A_k†`**: when `A.IsHessenbergDecomp r₀ β σ_perm L H` and
`k + 1 ≤ n`, `Matrix.trace (1 - A * hcmrhRegOp L H lam) = (n - k) + ∑ λ²/(s_i² + λ²)`. -/
theorem trace_one_sub_mul_hcmrhRegOp_eq_svd {A : Matrix (Fin n) (Fin n) ℝ} {r₀ : Fin n → ℝ}
    {β : ℝ} {σ_perm : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    {s_val : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp r₀ β σ_perm L H) (hkn : k + 1 ≤ n)
    (hH : H.IsTallFullSVD U s_val V) {lam : ℝ} (hden : ∀ i : Fin k, s_val i ^ 2 + lam ^ 2 ≠ 0) :
    Matrix.trace (1 - A * hcmrhRegOp L H lam) =
      ((n : ℝ) - (k : ℝ)) + ∑ i : Fin k, (lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) := by
  have hLpinv_L : L.pinv * L = 1 := pinv_mul_self_of_mulVec_injective (hHD.mulVec_injective hkn)
  have htr_prod : Matrix.trace (A * hcmrhRegOp L H lam) =
      Matrix.trace (H * H.dampedTikhonovMatrix lam) := by
    calc Matrix.trace (A * hcmrhRegOp L H lam)
        = Matrix.trace ((A * L.firstCols) * (H.dampedTikhonovMatrix lam * L.pinv)) := by
            rw [hcmrhRegOp_def]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (L * (H * H.dampedTikhonovMatrix lam * L.pinv)) := by
            rw [hHD.mul_firstCols_eq]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((H * H.dampedTikhonovMatrix lam * L.pinv) * L) :=
            Matrix.trace_mul_comm L _
      _ = Matrix.trace (H * H.dampedTikhonovMatrix lam * (L.pinv * L)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (H * H.dampedTikhonovMatrix lam) := by rw [hLpinv_L, Matrix.mul_one]
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_prod,
    trace_mul_dampedTikhonovMatrix_eq_sub_of_isTallFullSVD hH hden]
  ring

/-- The H-CMRH GCV stopping functional `Ĝ(k)` defined intrinsically via
`n ‖(I - H H_λ†) (β e₀)‖² / (n - tr(H H_λ†))²`. -/
noncomputable def gcvHat (n : ℕ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) : ℝ :=
  (n : ℝ) * ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin
      (β • EuclideanSpace.single 0 1)‖ ^ 2 /
    ((n : ℝ) - Matrix.trace (H * H.dampedTikhonovMatrix lam)) ^ 2

/-- Definitional expansion of `Matrix.gcvHat`. -/
theorem gcvHat_def (n : ℕ) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    gcvHat n H β lam =
      (n : ℝ) * ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin
          (β • EuclideanSpace.single 0 1)‖ ^ 2 /
        ((n : ℝ) - Matrix.trace (H * H.dampedTikhonovMatrix lam)) ^ 2 := rfl

/-- Under `A.IsHessenbergDecomp b.ofLp β σ_perm L H` and `k + 1 ≤ n`, `Matrix.gcvHat` coincides
with `n ‖L_{k+1}† (I - A A_k†) b‖² / (tr(I - A A_k†))²`. -/
theorem gcvHat_eq_of_isHessenbergDecomp {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ_perm : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ_perm L H) (hkn : k + 1 ≤ n) (lam : ℝ) :
    gcvHat n H β lam =
      (n : ℝ) * ‖L.pinv.toEuclideanLin ((1 - A * hcmrhRegOp L H lam).toEuclideanLin b)‖ ^ 2 /
        (Matrix.trace (1 - A * hcmrhRegOp L H lam)) ^ 2 := by
  have hLpinv_L : L.pinv * L = 1 := pinv_mul_self_of_mulVec_injective (hHD.mulVec_injective hkn)
  have htr : Matrix.trace (1 - A * hcmrhRegOp L H lam) =
      (n : ℝ) - Matrix.trace (H * H.dampedTikhonovMatrix lam) := by
    have htr_prod : Matrix.trace (A * hcmrhRegOp L H lam) =
        Matrix.trace (H * H.dampedTikhonovMatrix lam) := by
      calc Matrix.trace (A * hcmrhRegOp L H lam)
          = Matrix.trace (L * (H * H.dampedTikhonovMatrix lam * L.pinv)) := by
              rw [hcmrhRegOp_def]; simp only [← Matrix.mul_assoc, hHD.mul_firstCols_eq]
        _ = Matrix.trace (H * H.dampedTikhonovMatrix lam * (L.pinv * L)) := by
              rw [Matrix.trace_mul_comm L _]
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (H * H.dampedTikhonovMatrix lam) := by rw [hLpinv_L, Matrix.mul_one]
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_prod]
  rw [gcvHat_def, pinv_one_sub_mul_hcmrhRegOp_toEuclideanLin hHD hkn lam, htr]

/-- **Closed-form SVD formula for `Ĝ(k)`**: under `H.IsTallFullSVD U s_val V` and
`∀ i, s_val i ^ 2 + lam ^ 2 ≠ 0`,
`Ĝ(k) = (n β² (∑ ((λ²/(s_i² + λ²)) (Uᵀ e₀)_i)² + ((Uᵀ e₀)_k)²)) / ((n - k) + ∑ λ²/(s_i² + λ²))²`.
-/
theorem gcvHat_eq_of_isTallFullSVD (n : ℕ) {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {s_val : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.IsTallFullSVD U s_val V) {lam : ℝ} (hden : ∀ i : Fin k, s_val i ^ 2 + lam ^ 2 ≠ 0)
    (β : ℝ) :
    gcvHat n H β lam =
      (n : ℝ) * β ^ 2 *
        ((∑ i : Fin k, ((lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
          (U 0 (Fin.last k)) ^ 2) /
        (((n : ℝ) - (k : ℝ)) + ∑ i : Fin k, (lam ^ 2 / (s_val i ^ 2 + lam ^ 2))) ^ 2 := by
  rw [gcvHat_def,
    norm_one_sub_mul_dampedTikhonovMatrix_smul_single_zero_sq_of_isTallFullSVD hH hden β,
    trace_mul_dampedTikhonovMatrix_eq_sub_of_isTallFullSVD hH hden, mul_assoc]
  congr 2
  ring

/-- Strict positivity of `gcvHat n H β lam` whenever `k < n`, `β ≠ 0`, and `lam ≠ 0`. -/
theorem gcvHat_pos (hkn : k < n) (H : Matrix (Fin (k + 1)) (Fin k) ℝ) {β lam : ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) :
    0 < gcvHat n H β lam := by
  obtain ⟨U, s_val, V, -, hH⟩ := H.exists_isTallFullSVD
  have hden := forall_sq_add_sq_ne_zero_of_ne_zero s_val hlam
  rw [gcvHat_eq_of_isTallFullSVD n hH hden β]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k) hkn)
  have hβ_pos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp hH.1
  have hcol0_sq : (∑ j : Fin (k + 1), U 0 j ^ 2) = 1 := by
    have hUU : (U * Uᵀ) 0 0 = 1 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin (k + 1)) ℝ).mp hH.1, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, sq] using hUU
  have hrow0_ne : ∃ j : Fin (k + 1), U 0 j ≠ 0 := by
    by_contra! hall
    have h0 : (∑ j : Fin (k + 1), U 0 j ^ 2) = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    linarith
  obtain ⟨j, hj⟩ := hrow0_ne
  have hnum_pos :
      0 < (∑ i : Fin k, ((lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
        (U 0 (Fin.last k)) ^ 2 := by
    refine Fin.lastCases (fun hjlast ↦ ?_) (fun i hji ↦ ?_) j hj
    · have h1 : 0 < (U 0 (Fin.last k)) ^ 2 := sq_pos_of_ne_zero hjlast
      have h2 : 0 ≤ ∑ i : Fin k, ((lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · have hfrac : lam ^ 2 / (s_val i ^ 2 + lam ^ 2) ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 hlam) (hden i)
      have hterm : 0 < ((lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hfrac hji)
      let g : Fin k → ℝ := fun r ↦
        ((lam ^ 2 / (s_val r ^ 2 + lam ^ 2)) * U 0 r.castSucc) ^ 2
      have hle : g i ≤ ∑ r : Fin k, g r :=
        Finset.single_le_sum (f := g) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hlast : 0 ≤ (U 0 (Fin.last k)) ^ 2 := sq_nonneg _
      dsimp only [g] at hle; linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have hkn' : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, (lam ^ 2 / (s_val i ^ 2 + lam ^ 2)) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg lam) (by positivity)
  have hden_pos :
      0 < (((n : ℝ) - (k : ℝ)) + ∑ i : Fin k, (lam ^ 2 / (s_val i ^ 2 + lam ^ 2))) ^ 2 :=
    sq_pos_of_pos (by linarith)
  exact div_pos (mul_pos (mul_pos hn_pos hβ_pos) hnum_pos) hden_pos

/-- The H-CMRH GCV relative stopping criterion `g₁ ≠ 0 ∧ |gk_succ - gk| / |g₁| < tol`,
guarding against Mathlib's totalized division by zero. -/
def gcvStoppingCriterion (g₁ gk gk_succ tol : ℝ) : Prop :=
  g₁ ≠ 0 ∧ |gk_succ - gk| / |g₁| < tol

/-- Definitional expansion of `Matrix.gcvStoppingCriterion`. -/
theorem gcvStoppingCriterion_def (g₁ gk gk_succ tol : ℝ) :
    gcvStoppingCriterion g₁ gk gk_succ tol ↔ g₁ ≠ 0 ∧ |gk_succ - gk| / |g₁| < tol := Iff.rfl

@[simp, grind =] theorem gcvStoppingCriterion_iff {g₁ gk gk_succ tol : ℝ} :
    gcvStoppingCriterion g₁ gk gk_succ tol ↔ g₁ ≠ 0 ∧ |gk_succ - gk| / |g₁| < tol := Iff.rfl

/-- At `g₁ = 0`, `Matrix.gcvStoppingCriterion` never holds vacuously. -/
theorem not_gcvStoppingCriterion_zero (gk gk_succ tol : ℝ) :
    ¬ gcvStoppingCriterion 0 gk gk_succ tol := fun h ↦ h.1 rfl

/-- Cleared-denominator form of `Matrix.gcvStoppingCriterion` when `g₁ ≠ 0`. -/
theorem gcvStoppingCriterion_iff_mul_lt {g₁ : ℝ} (hg₁ : g₁ ≠ 0) (gk gk_succ tol : ℝ) :
    gcvStoppingCriterion g₁ gk gk_succ tol ↔ |gk_succ - gk| < tol * |g₁| := by
  rw [gcvStoppingCriterion_def, and_iff_right hg₁, div_lt_iff₀ (abs_pos.mpr hg₁)]

/-- On `g₁ = gcvHat n H₁ β₁ lam₁` with `1 < n`, `β₁ ≠ 0`, and `lam₁ ≠ 0`, `gcvHat_pos`
automatically discharges the nonzero denominator guard of `Matrix.gcvStoppingCriterion`. -/
theorem gcvStoppingCriterion_of_gcvHat {n : ℕ} (hn : 1 < n) (H₁ : Matrix (Fin 2) (Fin 1) ℝ)
    {β₁ lam₁ : ℝ} (hβ : β₁ ≠ 0) (hlam : lam₁ ≠ 0) (gk gk_succ tol : ℝ) :
    gcvStoppingCriterion (gcvHat n H₁ β₁ lam₁) gk gk_succ tol ↔
      |gk_succ - gk| / |gcvHat n H₁ β₁ lam₁| < tol :=
  and_iff_right (gcvHat_pos hn H₁ hβ hlam).ne'

end StoppingCriterion

/-! ### 4. Spectral Filtering, Spectra Blur Matrix, and Noise Level -/

section SpectralAndBlur

variable {n : ℕ}

/-- The 1D Gaussian blur kernel matrix `a_{ij} = (1 / (ς √(2π))) exp(-(i - j)² / (2 ς²))`
from the `Spectra` test problem. -/
noncomputable def spectraBlurMatrix (n : ℕ) (ς : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    (1 / (ς * Real.sqrt (2 * Real.pi))) *
      Real.exp (-((((i : ℝ) - (j : ℝ)) ^ 2) / (2 * ς ^ 2)))

/-- Definitional expansion of `Matrix.spectraBlurMatrix`. -/
theorem spectraBlurMatrix_def (n : ℕ) (ς : ℝ) :
    spectraBlurMatrix n ς = Matrix.of fun (i j : Fin n) ↦
      (1 / (ς * Real.sqrt (2 * Real.pi))) *
        Real.exp (-((((i : ℝ) - (j : ℝ)) ^ 2) / (2 * ς ^ 2))) := rfl

/-- The `Spectra` Gaussian blur matrix is symmetric. -/
theorem spectraBlurMatrix_isSymm (n : ℕ) (ς : ℝ) :
    (spectraBlurMatrix n ς).IsSymm := by
  ext i j
  simp only [transpose_apply, spectraBlurMatrix_def, Matrix.of_apply]
  rw [sub_sq (j : ℝ) (i : ℝ), sub_sq (i : ℝ) (j : ℝ)]
  ring_nf

/-- Spectral filtering reconstruction `x = ∑ Φ_i ((u_iᵀ b) / σ_i) v_i` with respect to
orthogonal singular matrices `U, V ∈ O(n)`, singular values `σ`, and filter factors `Φ`. -/
noncomputable def spectralFilteredVec (U V : Matrix (Fin n) (Fin n) ℝ) (σ Φ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  V.toEuclideanLin (WithLp.toLp 2 fun i ↦ Φ i * ((Uᵀ *ᵥ b.ofLp) i / σ i))

/-- Definitional expansion of `Matrix.spectralFilteredVec`. -/
theorem spectralFilteredVec_def (U V : Matrix (Fin n) (Fin n) ℝ) (σ Φ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    spectralFilteredVec U V σ Φ b =
      V.toEuclideanLin (WithLp.toLp 2 fun i ↦ Φ i * ((Uᵀ *ᵥ b.ofLp) i / σ i)) := rfl

/-- **Empirical filter factor recovery**: for `x = spectralFilteredVec U V σ Φ b` with
`V ∈ O(n)`, `σ i ≠ 0`, and `(Uᵀ b)_i ≠ 0`, the empirical filter factor `((v_iᵀ x) / (u_iᵀ b)) σ_i`
recovers `Φ_i`. -/
theorem empiricalFilterFactor_spectralFilteredVec {U V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {σ Φ : Fin n → ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hσ : σ i ≠ 0) (hub : (Uᵀ *ᵥ b.ofLp) i ≠ 0) :
    let x := spectralFilteredVec U V σ Φ b
    ((Vᵀ *ᵥ x.ofLp) i / (Uᵀ *ᵥ b.ofLp) i) * σ i = Φ i := by
  intro x
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hVx : Vᵀ *ᵥ x.ofLp = fun j ↦ Φ j * ((Uᵀ *ᵥ b.ofLp) j / σ j) := by
    calc Vᵀ *ᵥ x.ofLp = Vᵀ *ᵥ (V *ᵥ fun j ↦ Φ j * ((Uᵀ *ᵥ b.ofLp) j / σ j)) := rfl
      _ = (Vᵀ * V) *ᵥ (fun j ↦ Φ j * ((Uᵀ *ᵥ b.ofLp) j / σ j)) := by rw [mulVec_mulVec]
      _ = fun j ↦ Φ j * ((Uᵀ *ᵥ b.ofLp) j / σ j) := by rw [hVtV, one_mulVec]
  rw [hVx]
  field_simp [hσ, hub]

/-- The relative noise level `nl = ‖e‖ / ‖A x_true‖`. -/
noncomputable def noiseLevel (A : Matrix (Fin n) (Fin n) ℝ)
    (x_true e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖e‖ / ‖A.toEuclideanLin x_true‖

/-- Definitional expansion of `Matrix.noiseLevel`. -/
theorem noiseLevel_def (A : Matrix (Fin n) (Fin n) ℝ) (x_true e : EuclideanSpace ℝ (Fin n)) :
    noiseLevel A x_true e = ‖e‖ / ‖A.toEuclideanLin x_true‖ := rfl

end SpectralAndBlur

end Papers.arxiv_2401_06918
