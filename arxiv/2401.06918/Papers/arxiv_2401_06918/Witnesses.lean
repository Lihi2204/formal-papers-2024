module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ariana N. Brown, Malena Sabaté Landman, James G. Nagy, "H-CMRH: An Inner Product Free Hybrid Krylov
Method for Large-Scale Inverse Problems", arXiv:2401.06918v2, https://arxiv.org/abs/2401.06918v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_06918/README.md. -/

public import Papers.arxiv_2401_06918.RegParamAndStopping

/-!
# Concrete `Fin 3` Joint Non-Vacuity Witnesses for CMRH and H-CMRH

Establishes joint consistency and non-degeneracy of the hypotheses of Proposition 2.1, the
CMRH–GMRES and H-CMRH–Hybrid GMRES residual comparison sandwiches, GCV positivity, and the stopping
criterion on a concrete non-diagonal `3 × 3` real system with nontrivial row pivoting
(`σ = swap 0 1 ≠ 1`), non-orthogonal oblique basis `L` (`1 < κ(R₂)`), and nonzero Tikhonov
regularization (`λ = 1`).

## Main declarations

- `Papers.arxiv_2401_06918.exists_cmrh_hcmrh_joint_witness_fin_three`: joint witness theorem on
  `Fin 3` (`k = 1`).

## Source correspondence

Supports the non-vacuity and faithfulness of all main theorems formalized from `main.tex`
(Proposition 2.1, Theorem 2.2 / equation (17), Theorem 4.1 / equation (25), equation (33), and
equation (37); see also `README.md#formalization-notes` and `Papers/arxiv_2401_06918/Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2401_06918

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- **Concrete `Fin 3` (`k = 1`) joint non-vacuity witness**: constructs an invertible matrix
`A : Matrix (Fin 3) (Fin 3) ℝ`, right-hand side `b`, nonzero scalars `β ≠ 0` and `lam ≠ 0`,
nontrivial row permutation `σ ≠ 1`, non-unit-lower-triangular oblique basis
`L : Matrix (Fin 3) (Fin 2) ℝ`, Hessenberg matrix `H : Matrix (Fin 2) (Fin 1) ℝ` with
`H 1 0 ≠ 0`, and thin-QR Arnoldi companion `(Q, R_succ, H_A)` simultaneously satisfying
`IsHessenbergDecomp`, `IsRectArnoldi`, Arnoldi–Hessenberg similarity, `1 < R_succ.l2CondNumber`,
both residual sandwiches (CMRH/GMRES and H-CMRH/Hybrid GMRES), and strict positivity of `gcvFunc`
and `gcvHat`. -/
theorem exists_cmrh_hcmrh_joint_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)) (β lam : ℝ)
        (σ : Equiv.Perm (Fin 3)) (L Q : Matrix (Fin 3) (Fin 2) ℝ)
        (H H_A : Matrix (Fin 2) (Fin 1) ℝ) (R_succ : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧ σ ≠ 1 ∧ β ≠ 0 ∧ lam ≠ 0 ∧ H 1 0 ≠ 0 ∧
      ¬ L.IsRectUnitLowerTriangular ∧ 1 < R_succ.l2CondNumber ∧
      A.IsHessenbergDecomp b.ofLp β σ L H ∧
      A.IsRectArnoldi Q H_A ∧ L = Q * R_succ ∧ IsUnit R_succ ∧
      let R_k := R_succ.submatrix Fin.castSucc Fin.castSucc
      IsUnit R_k ∧ L.firstCols = Q.firstCols * R_k ∧
      H = R_succ⁻¹ * H_A * R_k ∧
      (‖b - A.toEuclideanLin (A.gmresIterate b 0 1)‖ ≤
          ‖b - A.toEuclideanLin (cmrhIterate L H 0 β)‖ ∧
        ‖b - A.toEuclideanLin (cmrhIterate L H 0 β)‖ ≤
          R_succ.l2CondNumber * ‖b - A.toEuclideanLin (A.gmresIterate b 0 1)‖) ∧
      (let x_G := hgmresIterate Q H_A 0 (β * R_succ 0 0) lam
       let x_C := hcmrhIterate L H 0 β lam
       ‖hybridResidual A lam b x_G‖ ≤ ‖hybridResidual A lam b x_C‖ ∧
        ‖hybridResidual A lam b x_C‖ ≤
          (hessenbergBlockDiag L).pinvCondNumber * ‖hybridResidual A lam b x_G‖) ∧
      0 < gcvFunc H β lam ∧ 0 < gcvHat 3 H β lam := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), 0, 0], ![0, 1, 0], ![1, 0, 1]]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let L : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 0], ![0, 1]]
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![2]]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![6, 3, 0]
  have hA_unit : IsUnit A := by
    rw [isUnit_iff_isUnit_det]
    have hdet : A.det = 2 := by
      simp [A, det_fin_three, Matrix.of_apply]
    rw [hdet]
    exact (by norm_num : (2 : ℝ) ≠ 0).isUnit
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by
    have h0 : σ 0 = 0 := by rw [h1]; rfl
    exact (by decide : (1 : Fin 3) ≠ 0) h0
  have hnotL : ¬ L.IsRectUnitLowerTriangular := fun h ↦ by
    have h01 := h.apply_of_lt (i := 0) (j := 1) (by decide)
    norm_num [L] at h01
  have hHD : A.IsHessenbergDecomp b.ofLp 3 σ L H := by
    refine ⟨⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
        first | omega | simp [σ, L, Matrix.mul_apply]
    · fin_cases j <;> simp [σ, L, Matrix.mul_apply]
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases j; fin_cases i <;> omega
    · ext i j; fin_cases j; fin_cases i
      all_goals simp [A, L, H, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    · ext i; fin_cases i
      all_goals simp [b, L]
      norm_num
  obtain ⟨Q, R_succ, H_A, hQ, -, -, hRs_unit, hL_qr, hRk_unit, hLk_qr, hArn, hH_eq, -, hb_eq,
    hcond_eq⟩ := exists_rectArnoldi_of_isHessenbergDecomp hHD (by decide)
  have hcond_gt_one : 1 < R_succ.l2CondNumber := by
    rw [← hcond_eq, pinvCondNumber_def]
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hv : ‖v‖ = 1 := by simp [v]
    have hLu_sq : ‖L.toEuclideanLin u‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [u, L, toLpLin_apply]
      norm_num
    have hLv_sq : ‖L.toEuclideanLin v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [v, L, toLpLin_apply]
      norm_num
    have hL_norm : Real.sqrt 5 ≤ ‖L‖ := by
      have hle := L.l2_opNorm_mulVec u
      change ‖L.toEuclideanLin u‖ ≤ ‖L‖ * ‖u‖ at hle
      rw [hu, mul_one] at hle
      rwa [← Real.sqrt_sq (norm_nonneg (L.toEuclideanLin u)), hLu_sq] at hle
    have hLpinv_norm : 1 / Real.sqrt 2 ≤ ‖L.pinv‖ := by
      have hv_eq : L.pinv.toEuclideanLin (L.toEuclideanLin v) = v :=
        pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective (hHD.mulVec_injective (by decide)) v
      have hle := L.pinv.l2_opNorm_mulVec (L.toEuclideanLin v)
      change ‖L.pinv.toEuclideanLin (L.toEuclideanLin v)‖ ≤ ‖L.pinv‖ * ‖L.toEuclideanLin v‖ at hle
      rw [hv_eq, hv] at hle
      have hLv_pos : 0 < ‖L.toEuclideanLin v‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), hLv_sq]; positivity
      have hdiv := (div_le_iff₀ hLv_pos).mpr hle
      rwa [← Real.sqrt_sq (norm_nonneg (L.toEuclideanLin v)), hLv_sq] at hdiv
    have hprod_le : Real.sqrt 5 * (1 / Real.sqrt 2) ≤ ‖L‖ * ‖L.pinv‖ :=
      mul_le_mul hL_norm hLpinv_norm (by positivity) (norm_nonneg L)
    have hlt : 1 < Real.sqrt 5 * (1 / Real.sqrt 2) := by
      rw [mul_one_div, one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact lt_of_lt_of_le hlt hprod_le
  have hsub : ∀ j : Fin 1, H j.succ j ≠ 0 := fun j ↦ by fin_cases j; simp [H]
  have hHD0 : A.IsHessenbergDecomp (b - A.toEuclideanLin 0).ofLp 3 σ L H := by
    simpa only [map_zero, sub_zero] using hHD
  have hsand1 := norm_linearResidual_cmrh_gmresIterate_sandwich hA_unit hHD0 (by decide)
    (by norm_num) hsub hQ hL_qr hRs_unit
  have hb_eucl : b = (3 * R_succ 0 0) • Q.toEuclideanLin (EuclideanSpace.single 0 1) := by
    apply WithLp.ofLp_injective 2
    rw [hb_eq]; ext i
    simp [toLpLin_apply, EuclideanSpace.single]
  have hsand2 := norm_hybridResidual_hcmrh_hgmres_sandwich hHD (by decide)
    (one_ne_zero : (1 : ℝ) ≠ 0) hArn hb_eucl hLk_qr hRk_unit
  exact ⟨A, b, 3, 1, σ, L, Q, H, H_A, R_succ, hA_unit, hσ_ne, by norm_num, one_ne_zero,
    by simp [H], hnotL, hcond_gt_one, hHD, hArn, hL_qr, hRs_unit, hRk_unit, hLk_qr, hH_eq,
    hsand1, hsand2, gcvFunc_pos (by decide) H (by norm_num) one_ne_zero,
    gcvHat_pos (by decide) H (by norm_num) one_ne_zero⟩

end Papers.arxiv_2401_06918
