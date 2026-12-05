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
# Errata Counterexamples for `arXiv:2401.06918`

Provides the compiling counterexample on genuine `Fin 2` Euclidean spaces and matrices
demonstrating that the Section 4.1 H-CMRH projected equivalence and residual comparison bound
fail when `x₀ ≠ 0` and the standard Tikhonov penalty `λ² ‖x‖²` is combined with
`x_k = x₀ + L_k y_{λ,k}` (`x_k ∉ K_k(A, r₀)`).

## Main declarations

- `Papers.arxiv_2401_06918.exists_hcmrh_nonzero_initial_guess_counterexample`: explicit `Fin 2`
  (`k = 1`) counterexample satisfying `IsHessenbergDecomp`, `IsRectArnoldi`, QR linkage,
  `lam = 1 ≠ 0`, and `κ(L̄₂) = 1`, where `x_k = x₀ + L_k y` violates the projected equivalence and
  the unshifted residual sandwich.

## Source correspondence

Supports `README.md#formalization-notes` for `main.tex` (Section 4.1 equations (22)–(23),
Algorithm 3, Theorem 4.1 / equation (25), and Section 4.2).
-/

@[expose] public section

namespace Papers.arxiv_2401_06918

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma real_conjTranspose_eq_transpose_err {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Mᴴ = Mᵀ := by
  ext i j; simp

/-- **Counterexample for nonzero initial guess `x₀ ≠ 0`**: on `Fin 2` (`k = 1`), there exist
invertible `A : Matrix (Fin 2) (Fin 2) ℝ`, `x₀ ≠ 0`, `b`, `β ≠ 0`, `lam ≠ 0`, `σ = 1`, `L`, `Q`,
`H`, `H_A`, `R_succ` (`IsUnit R_succ`, `L = Q * R_succ`, `L₁ = Q₁ * R₁`,
`b - A x₀ = (β * R_succ 0 0) • Q e₀`), and `y : EuclideanSpace ℝ (Fin 1)` satisfying
`A.IsHessenbergDecomp (b - A x₀).ofLp β 1 L H`, `A.IsRectArnoldi Q H_A`, and `κ(L̄₂) = 1` such
that for `x_G = x₀ + L₁ y` and `x_C = hcmrhIterate L H x₀ β lam`:
1. `‖L₂† (b - A x_G)‖² + lam² ‖L₁† x_G‖² ≠ ‖β e₀ - H y‖² + lam² ‖y‖²`, and
2. `κ(L̄₂) * ‖hybridResidual A lam b x_G‖ < ‖hybridResidual A lam b x_C‖`. -/
theorem exists_hcmrh_nonzero_initial_guess_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2)) (β lam : ℝ)
        (L Q : Matrix (Fin 2) (Fin 2) ℝ) (H H_A : Matrix (Fin 2) (Fin 1) ℝ)
        (R_succ : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      IsUnit A ∧ x₀ ≠ 0 ∧ β ≠ 0 ∧ lam ≠ 0 ∧
      A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β 1 L H ∧
      A.IsRectArnoldi Q H_A ∧
      L = Q * R_succ ∧ IsUnit R_succ ∧
      let R_k := R_succ.submatrix Fin.castSucc Fin.castSucc
      IsUnit R_k ∧ L.firstCols = Q.firstCols * R_k ∧
      b - A.toEuclideanLin x₀ = (β * R_succ 0 0) • Q.toEuclideanLin (EuclideanSpace.single 0 1) ∧
      (hessenbergBlockDiag L).pinvCondNumber = 1 ∧
      let x_G := x₀ + L.firstCols.toEuclideanLin y
      let x_C := hcmrhIterate L H x₀ β lam
      ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin x_G)‖ ^ 2 +
          lam ^ 2 * ‖L.firstCols.pinv.toEuclideanLin x_G‖ ^ 2 ≠
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 ∧
      (hessenbergBlockDiag L).pinvCondNumber * ‖hybridResidual A lam b x_G‖ <
        ‖hybridResidual A lam b x_C‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 10]
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(0 : ℝ)], ![1]]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-4]
  have hA_unit : IsUnit A := by
    rw [isUnit_iff_isUnit_det]
    have hdet : A.det = -1 := by
      simp [A, det_fin_two, Matrix.of_apply]
    rw [hdet]
    exact (by norm_num : (-1 : ℝ) ≠ 0).isUnit
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    norm_num [x₀] at h
  have hr₀ : (b - A.toEuclideanLin x₀).ofLp = ![1, 0] := by
    ext i; fin_cases i <;> simp [A, b, x₀, toLpLin_apply]
  have hL_firstCols : L.firstCols = Matrix.of ![![(1 : ℝ)], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [firstCols_apply, L, Matrix.one_apply]
  have hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp 1 1 L H := by
    refine ⟨⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
        first | omega | simp [L]
    · fin_cases j <;> simp [L]
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases j; fin_cases i <;> omega
    · rw [hL_firstCols]
      ext i j; fin_cases j; fin_cases i <;>
        simp [A, L, H, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hr₀]; ext i; fin_cases i <;> simp [L]
  have hArn : A.IsRectArnoldi L H := by
    refine isRectArnoldi_iff.mpr ⟨?_, hHD.isRectUpperHessenberg, hHD.mul_firstCols_eq⟩
    rw [isUnitaryCols_iff]; simp [L]
  have hres₀ : b - A.toEuclideanLin x₀ = (1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) •
      L.toEuclideanLin (EuclideanSpace.single 0 1) := by
    apply WithLp.ofLp_injective 2
    rw [hr₀]; ext i; fin_cases i <;> simp [L, EuclideanSpace.single]
  have hLpinv : L.pinv = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [L, pinv_one]
  have hLfc_unit : L.firstCols.IsUnitaryCols := by
    rw [isUnitaryCols_iff, hL_firstCols]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hLfc_pinv : L.firstCols.pinv = L.firstColsᵀ := by
    have heq := hLfc_unit.pinv_mul_of_isUnit (R₀ := (1 : Matrix (Fin 1) (Fin 1) ℝ)) isUnit_one
    rw [Matrix.mul_one, inv_one, Matrix.one_mul, real_conjTranspose_eq_transpose_err] at heq
    exact heq
  have hLfc_norm_le : ‖L.firstCols‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖L.firstCols.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [norm_sq_fin_two, norm_sq_fin_one]
    have h0 : L.firstCols.toEuclideanLin v 0 = v 0 := by
      change (L.firstCols *ᵥ v.ofLp) 0 = v 0
      rw [hL_firstCols]; simp [mulVec, dotProduct]
    have h1 : L.firstCols.toEuclideanLin v 1 = 0 := by
      change (L.firstCols *ᵥ v.ofLp) 1 = 0
      rw [hL_firstCols]; simp [mulVec, dotProduct]
    rw [h0, h1]; nlinarith
  have hLfc_pinv_norm_le : ‖L.firstCols.pinv‖ ≤ 1 := by
    rw [hLfc_pinv, l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖L.firstColsᵀ.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [norm_sq_fin_one, norm_sq_fin_two]
    have h0 : L.firstColsᵀ.toEuclideanLin v 0 = v 0 := by
      change (L.firstColsᵀ *ᵥ v.ofLp) 0 = v 0
      rw [hL_firstCols]; simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0]; nlinarith [sq_nonneg (v 1)]
  have hcond : (hessenbergBlockDiag L).pinvCondNumber = 1 := by
    have h1 : (hessenbergBlockDiag L).pinvCondNumber ≤ 1 := by
      rw [pinvCondNumber_hessenbergBlockDiag, show ‖L‖ = 1 by simp [L],
        show ‖L.pinv‖ = 1 by rw [hLpinv]; simp]
      rw [max_eq_left hLfc_norm_le, max_eq_left hLfc_pinv_norm_le, mul_one]
    have hne : hessenbergBlockDiag L ≠ 0 := fun h0 ↦ by
      have h00 := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inl 0)
      norm_num [hessenbergBlockDiag_def, L] at h00
    exact le_antisymm h1 (one_le_pinvCondNumber hne)
  let x_G := x₀ + L.firstCols.toEuclideanLin y
  let x_C := hcmrhIterate L H x₀ 1 1
  have hxG0 : x_G 0 = 6 := by
    have hmul : (L.firstCols.toEuclideanLin y).ofLp 0 = -4 := by
      change (L.firstCols *ᵥ y.ofLp) 0 = -4
      rw [hL_firstCols]; simp [y, mulVec, dotProduct]
    change x₀ 0 + (L.firstCols.toEuclideanLin y).ofLp 0 = 6
    rw [hmul]; norm_num [x₀]
  have hxG1 : x_G 1 = 0 := by
    change x₀ 1 + (L.firstCols.toEuclideanLin y).ofLp 1 = 0
    have hmul : (L.firstCols.toEuclideanLin y).ofLp 1 = 0 := by
      change (L.firstCols *ᵥ y.ofLp) 1 = 0
      rw [hL_firstCols]; simp [mulVec, dotProduct]
    rw [hmul]; norm_num [x₀]
  have hLres_norm : ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin x_G)‖ ^ 2 = 17 := by
    rw [hLpinv]
    have hones : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (b - A.toEuclideanLin x_G) =
        b - A.toEuclideanLin x_G := by
      simp [toEuclideanLin, toLpLin_one]
    rw [hones, norm_sq_fin_two]
    have hb0 : (b - A.toEuclideanLin x_G) 0 = 1 := by
      change b 0 - (A *ᵥ x_G.ofLp) 0 = 1
      simp only [b, Matrix.cons_val_zero, mulVec, dotProduct, Fin.sum_univ_two,
        A, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hxG1]
      norm_num
    have hb1 : (b - A.toEuclideanLin x_G) 1 = 4 := by
      change b 1 - (A *ᵥ x_G.ofLp) 1 = 4
      simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero, mulVec, dotProduct,
        Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_fin_one, hxG0, hxG1]
      norm_num
    rw [hb0, hb1]; norm_num
  have hLfc_xG_norm : ‖L.firstCols.pinv.toEuclideanLin x_G‖ ^ 2 = 36 := by
    rw [hLfc_pinv, norm_sq_fin_one]
    have h0 : L.firstColsᵀ.toEuclideanLin x_G 0 = 6 := by
      change (L.firstColsᵀ *ᵥ x_G.ofLp) 0 = 6
      rw [hL_firstCols]
      simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hxG0, hxG1]
      norm_num
    rw [h0]; norm_num
  have hHy_norm :
      ‖(1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - H.toEuclideanLin y‖ ^ 2 = 17 := by
    rw [norm_sq_fin_two]
    have h0 : ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - H.toEuclideanLin y) 0 = 1 := by
      change 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 - (H *ᵥ y.ofLp) 0 = 1
      simp [H, y, mulVec, dotProduct, EuclideanSpace.single]
    have h1 : ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - H.toEuclideanLin y) 1 = 4 := by
      change 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 - (H *ᵥ y.ofLp) 1 = 4
      simp [H, y, mulVec, dotProduct, EuclideanSpace.single]
    rw [h0, h1]; norm_num
  have hy_norm : ‖y‖ ^ 2 = 16 := by
    rw [norm_sq_fin_one]
    have h0 : y 0 = -4 := rfl
    rw [h0]; norm_num
  have hneq : ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin x_G)‖ ^ 2 +
      (1 : ℝ) ^ 2 * ‖L.firstCols.pinv.toEuclideanLin x_G‖ ^ 2 ≠
      ‖(1 : ℝ) • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + (1 : ℝ) ^ 2 * ‖y‖ ^ 2 := by
    rw [hLres_norm, hLfc_xG_norm, hHy_norm, hy_norm]; norm_num
  have hyC_eq : hcmrhProjectedSol H 1 1 = 0 := by
    rw [hcmrhProjectedSol_def]
    apply (WithLp.ofLp_injective 2)
    change H.dampedTikhonovMatrix 1 *ᵥ
      ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp = (0 : Fin 1 → ℝ)
    rw [dampedTikhonovMatrix_def]
    have hHT : Hᴴ *ᵥ ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp = 0 := by
      ext j; fin_cases j
      simp [H, mulVec, dotProduct, EuclideanSpace.single]
    rw [← mulVec_mulVec, hHT, mulVec_zero]
  have hxC_eq : x_C = x₀ := by
    simp [x_C, hcmrhIterate_def, hyC_eq]
  have hhr_G_sq : ‖hybridResidual A 1 b x_G‖ ^ 2 = 53 := by
    rw [norm_hybridResidual_sq, norm_sq_fin_two, norm_sq_fin_two]
    have hr0 : (b - A.toEuclideanLin x_G) 0 = 1 := by
      change b 0 - (A *ᵥ x_G.ofLp) 0 = 1
      simp only [b, Matrix.cons_val_zero, mulVec, dotProduct, Fin.sum_univ_two,
        A, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hxG1]
      norm_num
    have hr1 : (b - A.toEuclideanLin x_G) 1 = 4 := by
      change b 1 - (A *ᵥ x_G.ofLp) 1 = 4
      simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero, mulVec, dotProduct,
        Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_fin_one, hxG0, hxG1]
      norm_num
    rw [hr0, hr1, hxG0, hxG1]; norm_num
  have hhr_C_sq : ‖hybridResidual A 1 b x_C‖ ^ 2 = 101 := by
    rw [hxC_eq, norm_hybridResidual_sq, norm_sq_fin_two, norm_sq_fin_two]
    have hr0 : (b - A.toEuclideanLin x₀) 0 = 1 := congrFun hr₀ 0
    have hr1 : (b - A.toEuclideanLin x₀) 1 = 0 := congrFun hr₀ 1
    have hx0 : x₀ 0 = 10 := rfl
    have hx1 : x₀ 1 = 0 := rfl
    rw [hr0, hr1, hx0, hx1]; norm_num
  have hlt : (hessenbergBlockDiag L).pinvCondNumber * ‖hybridResidual A 1 b x_G‖ <
      ‖hybridResidual A 1 b x_C‖ := by
    rw [hcond, one_mul]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hhr_G_sq, hhr_C_sq]; norm_num
  have hsub_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix Fin.castSucc Fin.castSucc = 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  refine ⟨A, b, x₀, 1, 1, L, L, H, H, 1, y, hA_unit, hx₀_ne, one_ne_zero, one_ne_zero, hHD, hArn,
    (Matrix.mul_one L).symm, isUnit_one, by rw [hsub_one]; exact isUnit_one,
    by rw [hsub_one, Matrix.mul_one], hres₀, hcond, hneq, hlt⟩

end Papers.arxiv_2401_06918
