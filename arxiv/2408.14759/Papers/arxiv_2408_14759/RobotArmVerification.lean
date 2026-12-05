module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14759.MovingHorizonStability
public import Papers.arxiv_2408_14759.RobotArmSynthesis

/-!
# Offline OP4 Synthesis, Figure 1, and Theorem 1 Verification for the Section 5 Robot Arm System

Formal verification of Section 5 of `arXiv:2408.14759v1` on the 4-mode, 2-rule, 2-state, 1-input
single-link robot arm system `robotArmFMJS` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `robotArmPsiXX`, `robotArmPsiEta`, `robotArmOP4`, `robotArmSynthesis`: Explicit **OP4** witness
  and complete `DPOMPCSynthesis robotArmFMJS 2` bundle for the nonzero dynamic controller
  `robotArmController`.
* `robotArmThetaSafe`, `robotArmThetaSafe_def`, `isMembershipWeight_robotArmThetaSafe`,
  `robotArmThetaSafe_eq_of_abs_le`, `robotArmThetaSafe_x0`,
  `robotArmThetaSafe_eq_of_mem_projectedFeasibleRegion`: Global fuzzy membership weight extension
  agreeing with `robotArmTheta` on $|x_1| \le 3$ (covering `robotArmX0` and
  $\Sigma_{x, \imath} \cup \Sigma_{x\xi, \imath}$).
* `robotArm_W_inv_sub_LMat_inv_posDef`, `robotArm_figure1_initial_state`,
  `robotArm_strict_feasible_region_expansion`, `robotArm_theorem1_dpo_stability`,
  `robotArm_theorem1_verification`: Mode-wise matrix dominance, Figure 1
  initial-state verification, strict feasible-region expansion $\Sigma_{x, \imath} \subset
  \Sigma_{x\xi, \imath}$, stochastic DPO/terminal Theorem 1 guarantees, and unconditional
  moving-horizon **OP5** stability and worst-case **OP1** optimality. Mode-dependent pathwise
  contractivity (`h_path_contract`) and terminal invariance (`h_term_inv`) fail numerically on
  `robotArmSynthesis` and are intentionally omitted.
* `benchmark_algorithm2_and_movingHorizon_verification`: Unconditional non-degenerate
  joint-hypothesis witness on `benchmarkSynthesis` verifying `h_path_contract`, `h_term_inv`,
  common-$W$ dominance, moving-horizon **OP5** pathwise feasibility and stability, and full
  Algorithm 2 recursive feasibility and mean-square stability.
-/

public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. Private Exact 2x2 Inverse, Bridge Equations, and Integer Helpers -/

private theorem det2Int_def_v (M : Matrix (Fin 2) (Fin 2) ℤ) :
    det2Int M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rfl

private theorem adj2Int_def_v (M : Matrix (Fin 2) (Fin 2) ℤ) :
    adj2Int M = Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]] := by rfl

private theorem robotArmSigma_def_v : robotArmSigma = 1000 := by rfl

private theorem robotArmMode0_def_v : robotArmMode0 = 0 := by rfl

private theorem robotArmX_def_v (i : Fin 4) (υ : Fin 2) :
    robotArmX i υ = (1 / 100 : ℝ) • intToRealMat (robotArmXInt i) := by rfl

private theorem robotArmY_def_v (i j : Fin 4) (υ ω : Fin 2) :
    robotArmY i j υ ω = (1 / 100 : ℝ) • intToRealMat (robotArmYInt i) := by rfl

private theorem robotArmE_def_v (i : Fin 4) (υ : Fin 2) : robotArmE i υ = -1 := by rfl

private theorem robotArmF_def_v (i : Fin 4) (υ : Fin 2) :
    robotArmF i υ = robotArmLMat i υ - robotArmM i υ := by rfl

private theorem robotArmLInt0_def_v :
    robotArmLInt 0 = Matrix.of ![![262, -513], ![-513, 3011]] := by rfl

private theorem intToRealMat_neg_v {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intToRealMat (-A) = -intToRealMat A := by
  ext r c; simp [intToRealMat_apply]

private theorem fromBlocks_sub_v {l m n o α : Type*} [Sub α] (A A' : Matrix n l α)
    (B B' : Matrix n m α) (C C' : Matrix o l α) (D D' : Matrix o m α) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (r | r) (c | c) <;> rfl

private theorem sqMat2_inv_eq_adj_v {A : SqMat 2} {M : Matrix (Fin 2) (Fin 2) ℤ} {c : ℝ}
    (hc : c ≠ 0) (hd : det2Int M ≠ 0) (hA : A = c • intToRealMat M) :
    A⁻¹ = (c * (det2Int M : ℝ))⁻¹ • intToRealMat (adj2Int M) := by
  have hdr : (det2Int M : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine Matrix.inv_eq_right_inv ?_
  have hm : M * adj2Int M = det2Int M • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext r k; fin_cases r <;> fin_cases k <;>
      simp [adj2Int_def_v, det2Int_def_v, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hm' := congr_arg intToRealMat hm
  rw [intToRealMat_mul, intToRealMat_smul, intToRealMat_one] at hm'
  rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm', smul_smul]
  rw [show c * (c * (det2Int M : ℝ))⁻¹ * (det2Int M : ℝ) = 1 by field_simp [hc, hdr], one_smul]

private def robotArmWInt_v : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of ![![33, -56], ![-56, 370]]
  | 1 => Matrix.of ![![28, -36], ![-36, 159]]
  | 2 => Matrix.of ![![29, -27], ![-27, 117]]
  | 3 => Matrix.of ![![27, -27], ![-27, 120]]

private def robotArmDW_v : Fin 4 → ℤ := fun i => det2Int (robotArmWInt_v i)
private def robotArmDWProd_v : ℤ := ∏ j : Fin 4, robotArmDW_v j
private def robotArmDWOthers_v (j : Fin 4) : ℤ := ∏ k ∈ Finset.univ.erase j, robotArmDW_v k

private theorem robotArmDW_prod_v (j : Fin 4) :
    robotArmDWProd_v = robotArmDW_v j * robotArmDWOthers_v j := by
  fin_cases j <;> decide

private theorem robotArmDW_ne_v (j : Fin 4) : (robotArmDW_v j : ℝ) ≠ 0 := by
  exact_mod_cast (by fin_cases j <;> decide : robotArmDW_v j ≠ 0)

private theorem robotArmDF_ne_v (i : Fin 4) : (robotArmDF i : ℝ) ≠ 0 := by
  exact_mod_cast (by fin_cases i <;> decide : robotArmDF i ≠ 0)

private theorem robotArmW_eq_int_v (i : Fin 4) (ħ : Fin 2) :
    robotArmW i ħ = (1 / 100 : ℝ) • intToRealMat (robotArmWInt_v i) := by
  fin_cases i <;> rfl

private theorem robotArmW_inv_eq_v (i : Fin 4) (ħ : Fin 2) :
    (robotArmW i ħ)⁻¹ =
      (100 / (robotArmDW_v i : ℝ)) • intToRealMat (adj2Int (robotArmWInt_v i)) := by
  have hd : det2Int (robotArmWInt_v i) ≠ 0 := by fin_cases i <;> decide
  rw [sqMat2_inv_eq_adj_v (c := (1 / 100 : ℝ)) (by norm_num) hd (robotArmW_eq_int_v i ħ)]
  congr 1; simp [robotArmDW_v]; ring

/-! ### 2. Offline OP4 Witness and Complete DPOMPCSynthesis Bundle -/

/-- State block $\Psi_{\imath xx, \upsilon} = \sigma W_{\imath, 0}^{-1}$ of the augmented
Lyapunov matrix for the Section 5 robot arm **OP4** solution. -/
noncomputable def robotArmPsiXX (i : Fin 4) (_υ : Fin 2) : SqMat 2 :=
  robotArmSigma • (robotArmW i 0)⁻¹

theorem robotArmPsiXX_def (i : Fin 4) (υ : Fin 2) :
    robotArmPsiXX i υ = robotArmSigma • (robotArmW i 0)⁻¹ := by rfl

/-- Controller-state block $\Psi_{\imath\eta\eta, \upsilon} = 4000 \begin{bmatrix} 7 & 1 \\
1 & 2 \end{bmatrix}$ of the augmented Lyapunov matrix for the Section 5 robot arm **OP4**
solution. -/
noncomputable def robotArmPsiEta (_i : Fin 4) (_υ : Fin 2) : SqMat 2 :=
  (4000 : ℝ) • intToRealMat (Matrix.of ![![7, 1], ![1, 2]])

theorem robotArmPsiEta_def (i : Fin 4) (υ : Fin 2) :
    robotArmPsiEta i υ = (4000 : ℝ) • intToRealMat (Matrix.of ![![7, 1], ![1, 2]]) := by rfl

theorem robotArmPsiXX_posDef (i : Fin 4) (υ : Fin 2) : (robotArmPsiXX i υ).PosDef := by
  rw [robotArmPsiXX_def]
  exact (robotArmW_posDef i 0).inv.smul (by rw [robotArmSigma_def_v]; norm_num)

theorem robotArmPsiEta_posDef (i : Fin 4) (υ : Fin 2) : (robotArmPsiEta i υ).PosDef := by
  rw [robotArmPsiEta_def]
  exact (posDef_intToRealMat_of_isPosDef2Int (by decide)).smul (by norm_num)

private def op4PsiEtaInt : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![28000, 4000], ![4000, 8000]]

private def op4QxxInt (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ∑ j : Fin 4, (robotArmPInt i j * robotArmDWOthers_v j) • adj2Int (robotArmWInt_v j)

private def op4BlocksInt (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ :=
  let Acl := robotArmAclInt bHi i ħ υ
  let FadjT := (adj2Int (robotArmFInt i))ᵀ
  let C_sc := robotArmXInt i * FadjT
  let BC_sc := robotArmBInt i * C_sc
  let AE_sc := -(robotArmYInt i * FadjT)
  let Qxx := op4QxxInt i
  let dwp := robotArmDWProd_v
  let dwo := robotArmDWOthers_v i
  let df := robotArmDF i
  let K := robotArmKInt i υ
  let M11 := (9000000000000000 * dwo : ℤ) • adj2Int (robotArmWInt_v i) -
    (10 : ℤ) • (Aclᵀ * Qxx * Acl) - (90000000000 * dwp : ℤ) • 1 - (9 * dwp : ℤ) • (Kᵀ * K)
  let M12 := -((100000 : ℤ) • (Aclᵀ * Qxx * BC_sc) + (90000 * dwp : ℤ) • (Kᵀ * C_sc))
  let M22 := (90000000000 * dwp * df ^ 2 : ℤ) • op4PsiEtaInt -
    (90000000000 * dwp : ℤ) • (AE_scᵀ * op4PsiEtaInt * AE_sc) -
    (1000000000 : ℤ) • (BC_scᵀ * Qxx * BC_sc) - (900000000 * dwp : ℤ) • (C_scᵀ * C_sc)
  (M11, M12, M22)

private theorem op4BlocksInt_posDef (bHi : Bool) (i : Fin 4) (ħ υ : Fin 2) :
    let (M11, M12, M22) := op4BlocksInt bHi i ħ υ
    isPosDef4BlocksInt M11 M12 M22 = true := by
  fin_cases bHi <;> fin_cases i <;> fin_cases ħ <;> fin_cases υ <;> decide

private theorem op4_Qxx_posDef (i : Fin 4) :
    (∑ j : Fin 4, robotArmP i j • robotArmPsiXX j 0).PosDef := by
  let Qxx : SqMat 2 := ∑ j : Fin 4, robotArmP i j • robotArmPsiXX j 0
  have h_herm : Qxx.IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, star_trivial, (robotArmPsiXX_posDef j 0).isHermitian.eq]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x hx => ?_⟩
  change 0 < quadNormSq Qxx x
  rw [show Qxx = ∑ j : Fin 4, robotArmP i j • robotArmPsiXX j 0 from rfl,
    quadNormSq_sum_matrix]
  simp_rw [quadNormSq_smul_matrix]
  have hrow := isMembershipWeight_row_of_mem_rowStochastic robotArmP_mem_rowStochastic i
  obtain ⟨j₀, hj₀⟩ := hrow.exists_pos
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (hrow.nonneg j)
      (quadNormSq_nonneg (robotArmPsiXX_posDef j 0).posSemidef x))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (quadNormSq_pos (robotArmPsiXX_posDef j₀ 0) hx)⟩

private theorem op4_Qxx_eq_int (i : Fin 4) :
    (robotArmDWProd_v : ℝ) • (∑ j : Fin 4, robotArmP i j • robotArmPsiXX j 0) =
      (1000 : ℝ) • intToRealMat (op4QxxInt i) := by
  rw [op4QxxInt, intToRealMat_sum, Finset.smul_sum]
  simp only [robotArmPsiXX_def, robotArmSigma_def_v, robotArmP_eq_int, robotArmW_inv_eq_v,
    Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, intToRealMat_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intToRealMat_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; push_cast; rw [robotArmDW_prod_v j]; push_cast; field_simp [robotArmDW_ne_v j]

private theorem op4_quad_Qxx_scale {m n : ℕ} (c : ℝ) (k : ℤ) (i : Fin 4)
    (A : Matrix (Fin 2) (Fin m) ℤ) (B : Matrix (Fin 2) (Fin n) ℤ)
    (hc : c * 1000 = (k : ℝ) * (robotArmDWProd_v : ℝ)) :
    let Qxx := ∑ j : Fin 4, robotArmP i j • robotArmPsiXX j 0
    c • ((intToRealMat A)ᵀ * Qxx * intToRealMat B) =
      (k : ℝ) • ((intToRealMat A)ᵀ * intToRealMat (op4QxxInt i) * intToRealMat B) := by
  intro Qxx
  have h_dw_ne : (robotArmDWProd_v : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by decide : robotArmDWProd_v ≠ 0)
  calc c • ((intToRealMat A)ᵀ * Qxx * intToRealMat B)
      = (c / (robotArmDWProd_v : ℝ)) •
          ((intToRealMat A)ᵀ * ((robotArmDWProd_v : ℝ) • Qxx) * intToRealMat B) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; field_simp [h_dw_ne]
    _ = (c / (robotArmDWProd_v : ℝ) * 1000) •
          ((intToRealMat A)ᵀ * intToRealMat (op4QxxInt i) * intToRealMat B) := by
        rw [op4_Qxx_eq_int i]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (k : ℝ) • ((intToRealMat A)ᵀ * intToRealMat (op4QxxInt i) * intToRealMat B) := by
        congr 1; field_simp [h_dw_ne]; linarith [hc]

private theorem op4_C_sc_eq (i : Fin 4) (υ : Fin 2) :
    (robotArmDF i : ℝ) • robotArmController.C i υ =
      intToRealMat (robotArmXInt i * (adj2Int (robotArmFInt i))ᵀ) := by
  change (robotArmDF i : ℝ) • (robotArmX i υ * ((robotArmF i υ)⁻¹)ᵀ) = _
  rw [robotArmX_def_v, robotArmF_inv_eq, intToRealMat_mul, intToRealMat_transpose, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    show (robotArmDF i : ℝ) * (1 / 100 : ℝ) * (100 / (robotArmDF i : ℝ)) = 1 by
      field_simp [robotArmDF_ne_v i],
    one_smul]

private theorem op4_AE_sc_eq (i : Fin 4) (υ : Fin 2) :
    (robotArmDF i : ℝ) • robotArmController.A_eta i υ =
      intToRealMat (-(robotArmYInt i * (adj2Int (robotArmFInt i))ᵀ)) := by
  change (robotArmDF i : ℝ) • (-(robotArmY i 0 υ 0 * ((robotArmF i υ)⁻¹)ᵀ)) = _
  rw [robotArmY_def_v, robotArmF_inv_eq, intToRealMat_neg_v, intToRealMat_mul,
    intToRealMat_transpose, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg,
    smul_smul,
    show (robotArmDF i : ℝ) * (1 / 100 * (100 / (robotArmDF i : ℝ))) = 1 by
      field_simp [robotArmDF_ne_v i],
    one_smul]

private theorem op4_Qeta_eq_int : robotArmPsiEta 0 0 = intToRealMat op4PsiEtaInt := by
  ext r c; rw [robotArmPsiEta_def]
  fin_cases r <;> fin_cases c <;> simp [op4PsiEtaInt, intToRealMat_apply] <;> norm_num

private theorem op4_M0_conj_eq (i : Fin 4) (υ : Fin 2) :
    let d : ℝ := (robotArmDF i : ℝ)
    let T : AugMat 2 := Matrix.fromBlocks 1 0 0 (d • (1 : SqMat 2))
    let C_sc := robotArmXInt i * (adj2Int (robotArmFInt i))ᵀ
    let M₀ : AugMat 2 := augPsi robotArmPsiXX robotArmPsiEta i υ -
      augStateProjᵀ * robotArmS * augStateProj -
      (augControlGain robotArmController i υ)ᵀ * robotArmR * augControlGain robotArmController i υ
    Tᵀ * M₀ * T = Matrix.fromBlocks
      (robotArmPsiXX i 0 - 1 - (1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * robotArmK i υ))
      (-((1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * intToRealMat C_sc)))
      (-((1 / 100 : ℝ) • ((intToRealMat C_sc)ᵀ * robotArmK i υ)))
      (d ^ 2 • robotArmPsiEta 0 0 -
        (1 / 100 : ℝ) • ((intToRealMat C_sc)ᵀ * intToRealMat C_sc)) := by
  intro d T C_sc M₀
  have hd_ne : d ≠ 0 := robotArmDF_ne_v i
  have hC_inv : robotArmController.C i υ = d⁻¹ • intToRealMat C_sc := by
    rw [← op4_C_sc_eq i υ, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
  have hT_symm : Tᵀ = T := by
    dsimp [T]; rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_smul,
      transpose_one]
  have h_proj : (rowBlocks (1 : SqMat 2) 0)ᵀ * (1 : SqMat 2) * rowBlocks 1 0 =
      Matrix.fromBlocks (1 : SqMat 2) 0 0 (0 : SqMat 2) := by
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  have h_gain : ∀ (K0 C0 : Matrix (Fin 1) (Fin 2) ℝ),
      (rowBlocks K0 C0)ᵀ * ((0.01 : ℝ) • (1 : SqMat 1)) * rowBlocks K0 C0 =
      Matrix.fromBlocks ((1 / 100 : ℝ) • (K0ᵀ * K0)) ((1 / 100 : ℝ) • (K0ᵀ * C0))
        ((1 / 100 : ℝ) • (C0ᵀ * K0)) ((1 / 100 : ℝ) • (C0ᵀ * C0)) := fun K0 C0 => by
    ext (r | r) (c | c) <;> simp [Matrix.mul_apply, Matrix.transpose_apply] <;> norm_num <;> ring
  have hM₀_blocks : M₀ = Matrix.fromBlocks
      (robotArmPsiXX i 0 - 1 - (1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * robotArmK i υ))
      (-((1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * (d⁻¹ • intToRealMat C_sc))))
      (-((1 / 100 : ℝ) • ((d⁻¹ • intToRealMat C_sc)ᵀ * robotArmK i υ)))
      (robotArmPsiEta 0 0 -
        (1 / 100 : ℝ) • ((d⁻¹ • intToRealMat C_sc)ᵀ * (d⁻¹ • intToRealMat C_sc))) := by
    dsimp [M₀]
    rw [augPsi_def, augStateProj_def, augControlGain_def, robotArmS_def, robotArmR_def, h_proj,
      h_gain]
    have hK_eq : robotArmController.K i υ = robotArmK i υ := rfl
    have hPsi1 : robotArmPsiXX i υ = robotArmPsiXX i 0 := by
      rw [robotArmPsiXX_def, robotArmPsiXX_def]
    have hPsi2 : robotArmPsiEta i υ = robotArmPsiEta 0 0 := by
      rw [robotArmPsiEta_def, robotArmPsiEta_def]
    rw [hK_eq, hC_inv, hPsi1, hPsi2]
    ext (r | r) (c | c) <;> simp
  rw [hT_symm, hM₀_blocks]
  dsimp [T]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_zero, neg_zero, smul_sub, smul_smul]
  congr 1
  · rw [smul_neg, smul_smul]; congr 2; field_simp [hd_ne]
  · congr 2; field_simp [hd_ne]
  · congr 1
    · rw [sq]
    · congr 1; field_simp [hd_ne]

private theorem op4_pt_posDef (bHi : Bool) (i : Fin 4) (ħ' υ ω : Fin 2) :
    let Q : AugMat 2 := ∑ j : Fin 4, robotArmP i j • augPsi robotArmPsiXX robotArmPsiEta j ω
    let M₀ : AugMat 2 := augPsi robotArmPsiXX robotArmPsiEta i υ -
      augStateProjᵀ * robotArmS * augStateProj -
      (augControlGain robotArmController i υ)ᵀ * robotArmR * augControlGain robotArmController i υ
    let B_pt : AugMat 2 := Matrix.fromBlocks
      ((1 / 3000000 : ℝ) • intToRealMat (robotArmAclInt bHi i ħ' υ))
      (robotArmB i ħ' * robotArmController.C i υ) 0 (robotArmController.A_eta i υ)
    (M₀ - B_ptᵀ * Q * B_pt).PosDef := by
  intro Q M₀ B_pt
  let Qxx : SqMat 2 := ∑ j : Fin 4, robotArmP i j • robotArmPsiXX j 0
  let Qeta : SqMat 2 := robotArmPsiEta 0 0
  have hP_sum : ∑ j : Fin 4, robotArmP i j = 1 := by
    have h := congr_fun robotArmP_mem_rowStochastic.2 i
    simpa [mulVec, dotProduct] using h
  have hQ_eq : Q = Matrix.fromBlocks Qxx 0 0 Qeta := by
    have hpsi : ∀ j : Fin 4, augPsi robotArmPsiXX robotArmPsiEta j ω =
        Matrix.fromBlocks (robotArmPsiXX j 0) 0 0 Qeta := fun j => by
      rw [augPsi_def, robotArmPsiXX_def, robotArmPsiEta_def]; rfl
    simp_rw [Q, hpsi]
    ext (r | r) (c | c) <;>
      simp [Qxx, Qeta, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, hP_sum]
  have hQxx_pd := op4_Qxx_posDef i
  have hPsi_i : robotArmPsiXX i 0 =
      (100000 / (robotArmDW_v i : ℝ)) • intToRealMat (adj2Int (robotArmWInt_v i)) := by
    rw [robotArmPsiXX_def, robotArmSigma_def_v, robotArmW_inv_eq_v, smul_smul]; congr 1; ring
  let d : ℝ := (robotArmDF i : ℝ)
  have hd_ne : d ≠ 0 := robotArmDF_ne_v i
  let T : AugMat 2 := Matrix.fromBlocks 1 0 0 (d • (1 : SqMat 2))
  let T_inv : AugMat 2 := Matrix.fromBlocks 1 0 0 (d⁻¹ • (1 : SqMat 2))
  have hT_mul : T * T_inv = 1 := by
    dsimp [T, T_inv]; rw [fromBlocks_multiply]
    simp [smul_smul, inv_mul_cancel₀ hd_ne, fromBlocks_one]
  have hT_inj : Function.Injective T_inv.mulVec := fun u v huv => by
    have h := congr_arg (T *ᵥ ·) huv
    simpa only [mulVec_mulVec, hT_mul, one_mulVec] using h
  let Acl := robotArmAclInt bHi i ħ' υ
  let FadjT := (adj2Int (robotArmFInt i))ᵀ
  let C_sc := robotArmXInt i * FadjT
  let BC_sc := robotArmBInt i * C_sc
  let AE_sc := -(robotArmYInt i * FadjT)
  have hBT_eq : B_pt * T = Matrix.fromBlocks ((1 / 3000000 : ℝ) • intToRealMat Acl)
      ((1 / 300 : ℝ) • intToRealMat BC_sc) 0 (intToRealMat AE_sc) := by
    dsimp [B_pt, T]; rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_mul, zero_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_smul, op4_C_sc_eq i υ, robotArmB_eq_int,
        Matrix.smul_mul]
      dsimp only [BC_sc, C_sc, FadjT]
      simp only [intToRealMat_mul, intToRealMat_transpose]
    · rw [Matrix.mul_smul, Matrix.mul_one]; exact op4_AE_sc_eq i υ
  have hBTQBT_eq : Tᵀ * (B_ptᵀ * Q * B_pt) * T = Matrix.fromBlocks
      (((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx * ((1 / 3000000 : ℝ) • intToRealMat Acl))
      (((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx * ((1 / 300 : ℝ) • intToRealMat BC_sc))
      (((1 / 300 : ℝ) • intToRealMat BC_sc)ᵀ * Qxx * ((1 / 3000000 : ℝ) • intToRealMat Acl))
      (((1 / 300 : ℝ) • intToRealMat BC_sc)ᵀ * Qxx * ((1 / 300 : ℝ) • intToRealMat BC_sc) +
        (intToRealMat AE_sc)ᵀ * Qeta * intToRealMat AE_sc) := by
    have h_assoc : Tᵀ * (B_ptᵀ * Q * B_pt) * T = (B_pt * T)ᵀ * Q * (B_pt * T) := by
      rw [transpose_mul]; noncomm_ring
    rw [h_assoc, hBT_eq, hQ_eq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have h_conj_eq : Tᵀ * (M₀ - B_ptᵀ * Q * B_pt) * T = Matrix.fromBlocks
      (robotArmPsiXX i 0 - 1 - (1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * robotArmK i υ) -
        ((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx * ((1 / 3000000 : ℝ) • intToRealMat Acl))
      (-((1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * intToRealMat C_sc) +
        ((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx * ((1 / 300 : ℝ) • intToRealMat BC_sc)))
      (-((1 / 100 : ℝ) • ((intToRealMat C_sc)ᵀ * robotArmK i υ) +
        ((1 / 300 : ℝ) • intToRealMat BC_sc)ᵀ * Qxx * ((1 / 3000000 : ℝ) • intToRealMat Acl)))
      (d ^ 2 • Qeta - (1 / 100 : ℝ) • ((intToRealMat C_sc)ᵀ * intToRealMat C_sc) -
        (((1 / 300 : ℝ) • intToRealMat BC_sc)ᵀ * Qxx * ((1 / 300 : ℝ) • intToRealMat BC_sc) +
          (intToRealMat AE_sc)ᵀ * Qeta * intToRealMat AE_sc)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, op4_M0_conj_eq i υ, hBTQBT_eq, fromBlocks_sub_v]
    congr 1
    · dsimp only [C_sc]; abel
    · dsimp only [C_sc]; abel
  have h_conj_pd : (Tᵀ * (M₀ - B_ptᵀ * Q * B_pt) * T).PosDef := by
    rw [h_conj_eq]
    have hpd := op4BlocksInt_posDef bHi i ħ' υ; dsimp only at hpd
    let sc : ℝ := (90000000000 : ℝ) * (robotArmDWProd_v : ℝ)
    have hsc_pos : 0 < sc := by
      have h1 : (0 : ℝ) < robotArmDWProd_v := by
        exact_mod_cast (by decide : (0 : ℤ) < robotArmDWProd_v)
      positivity
    have h21 :
        -((1 / 100 : ℝ) • ((intToRealMat C_sc)ᵀ * robotArmK i υ) +
            ((1 / 300 : ℝ) • intToRealMat BC_sc)ᵀ * Qxx *
              ((1 / 3000000 : ℝ) • intToRealMat Acl)) =
          (-((1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * intToRealMat C_sc) +
            ((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx *
              ((1 / 300 : ℝ) • intToRealMat BC_sc)))ᵀ := by
      have hQxxT : Qxxᵀ = Qxx := transpose_eq_of_posDef hQxx_pd
      simp only [transpose_neg, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
        hQxxT, Matrix.mul_assoc]
    refine posDef_augMat2_of_blocks (scale := sc) hsc_pos h21 ?_ ?_ ?_ hpd
    · simp only [op4BlocksInt, intToRealMat_sub, intToRealMat_smul, intToRealMat_one,
        intToRealMat_mul, intToRealMat_transpose]
      rw [smul_sub, smul_sub, smul_sub]
      have ht1 : sc • robotArmPsiXX i 0 =
          ((9000000000000000 * robotArmDWOthers_v i : ℤ) : ℝ) •
            intToRealMat (adj2Int (robotArmWInt_v i)) := by
        rw [hPsi_i, smul_smul]; congr 1
        dsimp [sc]; push_cast; rw [robotArmDW_prod_v i]; push_cast
        field_simp [robotArmDW_ne_v i]; ring
      have ht2 : sc • (1 : SqMat 2) = ((90000000000 * robotArmDWProd_v : ℤ) : ℝ) • 1 := by
        dsimp [sc]; push_cast; rfl
      have ht3 : sc • ((1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * robotArmK i υ)) =
          ((9 * robotArmDWProd_v : ℤ) : ℝ) •
            ((intToRealMat (robotArmKInt i υ))ᵀ * intToRealMat (robotArmKInt i υ)) := by
        rw [robotArmK_eq_int]
        simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sc]
        congr 1; push_cast; ring
      have ht4 : sc • (((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx *
            ((1 / 3000000 : ℝ) • intToRealMat Acl)) =
          ((10 : ℤ) : ℝ) • ((intToRealMat Acl)ᵀ * intToRealMat (op4QxxInt i) *
            intToRealMat Acl) := by
        simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        exact op4_quad_Qxx_scale (sc * (1 / 3000000 * (1 / 3000000))) 10 i Acl Acl
          (by dsimp [sc]; push_cast; ring)
      rw [ht1, ht2, ht3, ht4]; abel
    · simp only [op4BlocksInt, intToRealMat_neg_v, intToRealMat_add, intToRealMat_smul,
        intToRealMat_mul, intToRealMat_transpose]
      rw [smul_neg, smul_add]; congr 1
      have hs1 : sc • ((1 / 100 : ℝ) • ((robotArmK i υ)ᵀ * intToRealMat C_sc)) =
          ((90000 * robotArmDWProd_v : ℤ) : ℝ) •
            ((intToRealMat (robotArmKInt i υ))ᵀ * intToRealMat C_sc) := by
        rw [robotArmK_eq_int]
        simp only [transpose_smul, Matrix.smul_mul, smul_smul, sc]
        congr 1; push_cast; ring
      have hs2 : sc • (((1 / 3000000 : ℝ) • intToRealMat Acl)ᵀ * Qxx *
            ((1 / 300 : ℝ) • intToRealMat BC_sc)) =
          ((100000 : ℤ) : ℝ) • ((intToRealMat Acl)ᵀ * intToRealMat (op4QxxInt i) *
            intToRealMat BC_sc) := by
        simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        exact op4_quad_Qxx_scale (sc * (1 / 300 * (1 / 3000000))) 100000 i Acl BC_sc
          (by dsimp [sc]; push_cast; ring)
      rw [hs1, hs2, add_comm]
      dsimp only [Acl, C_sc, BC_sc, FadjT]
      simp only [intToRealMat_mul, intToRealMat_transpose]
    · simp only [op4BlocksInt, intToRealMat_sub, intToRealMat_neg_v, intToRealMat_smul,
        intToRealMat_mul, intToRealMat_transpose]
      rw [smul_sub, smul_sub, smul_add]
      have hv1 : sc • (d ^ 2 • Qeta) =
          ((90000000000 * robotArmDWProd_v * robotArmDF i ^ 2 : ℤ) : ℝ) •
            intToRealMat op4PsiEtaInt := by
        dsimp only [Qeta]; rw [op4_Qeta_eq_int, smul_smul]
        congr 1; dsimp [sc, d]; push_cast; ring
      have hv2 : sc • ((1 / 100 : ℝ) • ((intToRealMat C_sc)ᵀ * intToRealMat C_sc)) =
          ((900000000 * robotArmDWProd_v : ℤ) : ℝ) •
            ((intToRealMat C_sc)ᵀ * intToRealMat C_sc) := by
        rw [smul_smul]; congr 1; dsimp [sc]; push_cast; ring
      have hv3 : sc • (((1 / 300 : ℝ) • intToRealMat BC_sc)ᵀ * Qxx *
            ((1 / 300 : ℝ) • intToRealMat BC_sc)) =
          ((1000000000 : ℤ) : ℝ) • ((intToRealMat BC_sc)ᵀ * intToRealMat (op4QxxInt i) *
            intToRealMat BC_sc) := by
        simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        exact op4_quad_Qxx_scale (sc * (1 / 300 * (1 / 300))) 1000000000 i BC_sc BC_sc
          (by dsimp [sc]; push_cast; ring)
      have hv4 : sc • ((intToRealMat AE_sc)ᵀ * Qeta * intToRealMat AE_sc) =
          ((90000000000 * robotArmDWProd_v : ℤ) : ℝ) •
            ((intToRealMat AE_sc)ᵀ * intToRealMat op4PsiEtaInt * intToRealMat AE_sc) := by
        dsimp only [Qeta]; rw [op4_Qeta_eq_int]; dsimp [sc]; push_cast; rfl
      rw [hv1, hv2, hv3, hv4]
      dsimp only [C_sc, BC_sc, AE_sc, FadjT]
      simp only [intToRealMat_neg_v, intToRealMat_mul, intToRealMat_transpose]
      abel
  have h_back : T_invᴴ * (Tᵀ * (M₀ - B_ptᵀ * Q * B_pt) * T) * T_inv = M₀ - B_ptᵀ * Q * B_pt := by
    calc T_invᴴ * (Tᵀ * (M₀ - B_ptᵀ * Q * B_pt) * T) * T_inv
        = (T * T_inv)ᵀ * (M₀ - B_ptᵀ * Q * B_pt) * (T * T_inv) := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]; noncomm_ring
      _ = M₀ - B_ptᵀ * Q * B_pt := by
          rw [hT_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [← h_back]
  exact h_conj_pd.conjTranspose_mul_mul_same hT_inj

private theorem op4_lemma5_lmi (i : Fin 4) (ħ υ ω : Fin 2) :
    (-lemma5Matrix robotArmFMJS robotArmController robotArmPsiXX robotArmPsiEta
      robotArmS robotArmR i ħ υ ω).PosDef := by
  let Q : AugMat 2 := ∑ j : Fin 4, robotArmP i j • augPsi robotArmPsiXX robotArmPsiEta j ω
  let M₀ : AugMat 2 := augPsi robotArmPsiXX robotArmPsiEta i υ -
    augStateProjᵀ * robotArmS * augStateProj -
    (augControlGain robotArmController i υ)ᵀ * robotArmR * augControlGain robotArmController i υ
  let mkB : Bool → Fin 2 → AugMat 2 := fun bHi ħ' => Matrix.fromBlocks
    ((1 / 3000000 : ℝ) • intToRealMat (robotArmAclInt bHi i ħ' υ))
    (robotArmB i ħ' * robotArmController.C i υ) 0 (robotArmController.A_eta i υ)
  have hQ_psd : Q.PosSemidef := posSemidef_sum Finset.univ fun j _ =>
    (augPsi_posDef (robotArmPsiXX_posDef j ω) (robotArmPsiEta_posDef j ω)).posSemidef.smul
      (robotArmP_mem_rowStochastic.1 i j)
  have hP_eq : robotArmFMJS.P = robotArmP := rfl
  have hB_eq : robotArmFMJS.B = robotArmB := rfl
  have hK_eq : robotArmController.K = robotArmK := rfl
  have h_lmi_eq : -lemma5Matrix robotArmFMJS robotArmController robotArmPsiXX robotArmPsiEta
      robotArmS robotArmR i ħ υ ω =
      M₀ - (augRuleXi robotArmFMJS robotArmController i ħ υ)ᵀ * Q *
        augRuleXi robotArmFMJS robotArmController i ħ υ := by
    rw [lemma5Matrix_def, hP_eq]; dsimp only [M₀, Q]; abel
  rw [h_lmi_eq]
  rcases (by fin_cases ħ <;> simp : ħ = 0 ∨ ħ = 1) with rfl | rfl
  · have h_xi0 : augRuleXi robotArmFMJS robotArmController i 0 υ = mkB false 0 := by
      rw [augRuleXi_def, hK_eq, robotArmAcl_rule0_eq_int]; rfl
    rw [h_xi0]; exact op4_pt_posDef false i 0 υ ω
  · have h_xi1 : augRuleXi robotArmFMJS robotArmController i 1 υ =
        (1 - 300 * robotArmBeta) • mkB false 1 + (300 * robotArmBeta) • mkB true 1 := by
      rw [augRuleXi_def, hK_eq, hB_eq, robotArmAcl_rule1_eq_conv]
      ext (r | r) (c | c)
      · simp [mkB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply, mkB, smul_eq_mul]
        ring
      · simp [mkB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      · simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, mkB, smul_eq_mul]
        ring
    rw [h_xi1]
    exact convex_sub_congruence_posDef robotArmBeta_t_bounds.1 robotArmBeta_t_bounds.2 hQ_psd
      (op4_pt_posDef false i 1 υ ω) (op4_pt_posDef true i 1 υ ω)

/-- Explicit offline **OP4** feasibility witness on `robotArmFMJS` and the nonzero dynamic
controller `robotArmController`. -/
theorem robotArmOP4 :
    OP4Feasible robotArmFMJS robotArmController robotArmPsiXX robotArmPsiEta robotArmS robotArmR :=
  ⟨robotArmPsiXX_posDef, robotArmPsiEta_posDef, op4_lemma5_lmi⟩

/-- Complete offline DPO-MPC synthesis bundle (`DPOMPCSynthesis`) for the Section 5 discretized
single-link robot arm system `robotArmFMJS`. -/
noncomputable def robotArmSynthesis : DPOMPCSynthesis robotArmFMJS 2 where
  S := robotArmS
  R := robotArmR
  Φ := robotArmPhi
  u_max := robotArmUMax
  x_max := robotArmXMax
  σ := robotArmSigma
  W := robotArmW
  G := robotArmGMat
  K_tilde := robotArmKTilde
  U_mat := robotArmUMat
  X_mat := robotArmXMat
  h_op2 := robotArmOP2
  M := robotArmM
  L := robotArmLMat
  E := robotArmE
  F := robotArmF
  X := robotArmX
  Y := robotArmY
  U_bold := robotArmUBold
  X_bold := robotArmXBold
  h_op3 := by rw [robotArm_recoveredGain]; exact robotArmOP3
  hEF := fun i υ => by
    have hFT := transpose_eq_of_posDef (robotArmF_posDef i υ)
    rw [robotArmE_def_v, neg_mul, one_mul, hFT, robotArmF_def_v, neg_sub]
  ctrl := robotArmController
  hK := robotArm_recoveredGain.symm
  hX := fun i υ => by
    have hFu : IsUnit (robotArmF i υ).det :=
      (isUnit_iff_isUnit_det _).mp (robotArmF_posDef i υ).isUnit
    change robotArmX i υ = (robotArmX i υ * ((robotArmF i υ)⁻¹)ᵀ) * (robotArmF i υ)ᵀ
    rw [Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hFu, transpose_one, Matrix.mul_one]
  hY := fun i j υ ω => by
    have hFu : IsUnit (robotArmF i υ).det :=
      (isUnit_iff_isUnit_det _).mp (robotArmF_posDef i υ).isUnit
    change robotArmY i j υ ω =
      (-1 : SqMat 2) * -(robotArmY i 0 υ 0 * ((robotArmF i υ)⁻¹)ᵀ) * (robotArmF i υ)ᵀ
    rw [Matrix.neg_mul, Matrix.one_mul, neg_neg, Matrix.mul_assoc, ← transpose_mul,
      mul_nonsing_inv _ hFu, transpose_one, Matrix.mul_one]
    rfl
  Psi_xx := robotArmPsiXX
  Psi_eta := robotArmPsiEta
  h_op4 := robotArmOP4

theorem robotArmSynthesis_S : robotArmSynthesis.S = robotArmS := by rfl
theorem robotArmSynthesis_R : robotArmSynthesis.R = robotArmR := by rfl
theorem robotArmSynthesis_Phi : robotArmSynthesis.Φ = robotArmPhi := by rfl
theorem robotArmSynthesis_u_max : robotArmSynthesis.u_max = robotArmUMax := by rfl
theorem robotArmSynthesis_x_max : robotArmSynthesis.x_max = robotArmXMax := by rfl
theorem robotArmSynthesis_sigma : robotArmSynthesis.σ = robotArmSigma := by rfl
theorem robotArmSynthesis_W : robotArmSynthesis.W = robotArmW := by rfl
theorem robotArmSynthesis_M : robotArmSynthesis.M = robotArmM := by rfl
theorem robotArmSynthesis_L : robotArmSynthesis.L = robotArmLMat := by rfl
theorem robotArmSynthesis_E : robotArmSynthesis.E = robotArmE := by rfl
theorem robotArmSynthesis_F : robotArmSynthesis.F = robotArmF := by rfl
theorem robotArmSynthesis_ctrl : robotArmSynthesis.ctrl = robotArmController := by rfl
theorem robotArmSynthesis_Psi_xx : robotArmSynthesis.Psi_xx = robotArmPsiXX := by rfl
theorem robotArmSynthesis_Psi_eta : robotArmSynthesis.Psi_eta = robotArmPsiEta := by rfl

/-! ### 3. Global Fuzzy Membership Weight Extension `robotArmThetaSafe` -/

/-- Globally valid fuzzy membership extension of `robotArmTheta`: coincides with `robotArmTheta`
whenever $|x_1| \le 3$ (covering `robotArmX0` and the entire feasible region
$\Sigma_{x, \imath} \cup \Sigma_{x\xi, \imath}$) and falls back to `![1, 0]` outside $|x_1| \le 3$.
-/
noncomputable def robotArmThetaSafe (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (by classical exact if |x 0| ≤ 3 then robotArmTheta x else ![1, 0])

theorem robotArmThetaSafe_def (x : Fin 2 → ℝ) :
    robotArmThetaSafe x =
      (by classical exact if |x 0| ≤ 3 then robotArmTheta x else ![1, 0]) := by rfl

/-- `robotArmThetaSafe x` is a valid fuzzy membership weight distribution for every state
$x \in \mathbb{R}^2$. -/
theorem isMembershipWeight_robotArmThetaSafe (x : Fin 2 → ℝ) :
    IsMembershipWeight (robotArmThetaSafe x) := by
  classical
  rw [robotArmThetaSafe_def]
  by_cases hx : |x 0| ≤ 3
  · rw [ite_eq_left_iff.mpr fun h => (h hx).elim]
    exact isMembershipWeight_robotArmTheta_of_abs_le hx
  · rw [ite_eq_right_iff.mpr fun h => (hx h).elim]
    refine ⟨fun ħ => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases ħ <;> norm_num

/-- On $|x_1| \le 3$, `robotArmThetaSafe x` coincides identically with `robotArmTheta x`. -/
theorem robotArmThetaSafe_eq_of_abs_le {x : Fin 2 → ℝ} (hx : |x 0| ≤ 3) :
    robotArmThetaSafe x = robotArmTheta x := by
  classical
  rw [robotArmThetaSafe_def]
  exact ite_eq_left_iff.mpr fun h => (h hx).elim

/-- At the simulation initial state $x_0 = [1.5, -1.5]^T$, `robotArmThetaSafe` equals
`robotArmTheta`. -/
theorem robotArmThetaSafe_x0 : robotArmThetaSafe robotArmX0 = robotArmTheta robotArmX0 :=
  robotArmThetaSafe_eq_of_abs_le (by simp [robotArmX0_def]; norm_num)

/-! ### 4. Matrix Dominance, Figure 1, and Strict Feasible-Region Expansion -/

private theorem robotArmSynthesis_blendedP_eq (i : Fin 4) {θ : Fin 2 → ℝ}
    (hθ : IsMembershipWeight θ) :
    blendedP robotArmSynthesis.terminalP i θ = robotArmSigma • (robotArmW i 0)⁻¹ := by
  rw [blendedP_def]
  have h_each : ∀ ħ : Fin 2, robotArmSynthesis.terminalP i ħ = robotArmSigma • (robotArmW i 0)⁻¹ :=
    fun ħ => by rw [DPOMPCSynthesis.terminalP_def, robotArmSynthesis_sigma,
      robotArmSynthesis_W]; rfl
  simp_rw [h_each, ← Finset.sum_smul, hθ.sum_eq_one, one_smul]

private theorem robotArmSynthesis_blendedL_eq (i : Fin 4) {ϑ : Fin 2 → ℝ}
    (hϑ : IsMembershipWeight ϑ) :
    blendedL robotArmSynthesis.L i ϑ = robotArmLMat i 0 := by
  rw [blendedL_def]
  have h_each : ∀ υ : Fin 2, robotArmSynthesis.L i υ = robotArmLMat i 0 := fun _ => by
    rw [robotArmSynthesis_L]; rfl
  simp_rw [h_each, ← Finset.sum_smul, hϑ.sum_eq_one, one_smul]

/-- For every state $x \in \Sigma_{x\xi, \imath}$ in the projected initial feasible region of
`robotArmSynthesis`, $|x_1| \le 3$ and hence `robotArmThetaSafe x = robotArmTheta x`. -/
theorem robotArmThetaSafe_eq_of_mem_projectedFeasibleRegion {i : Fin 4} {ϑ : Fin 2 → ℝ}
    (hϑ : IsMembershipWeight ϑ) {x : Fin 2 → ℝ}
    (hx : x ∈ projectedFeasibleRegion robotArmSynthesis.L i ϑ) :
    robotArmThetaSafe x = robotArmTheta x := by
  rw [mem_projectedFeasibleRegion_iff, robotArmSynthesis_blendedL_eq i hϑ, robotArmLMat_inv_eq,
    quadNormSq_smul_matrix] at hx
  let a : ℤ := robotArmLInt i 0 0
  let b : ℤ := robotArmLInt i 0 1
  let c : ℤ := robotArmLInt i 1 1
  let d : ℤ := det2Int (robotArmLInt i)
  have h_sym : robotArmLInt i 1 0 = b := by fin_cases i <;> decide
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by fin_cases i <;> decide : 0 < a)
  have ha_le : (a : ℝ) ≤ 900 := by exact_mod_cast (by fin_cases i <;> decide : a ≤ 900)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by fin_cases i <;> decide : 0 < d)
  have hd_eq : (d : ℝ) = a * c - b * b := by
    dsimp [d, a, b, c]; rw [det2Int_def_v, h_sym]; push_cast; ring
  have h_quad :
      (a : ℝ) * quadNormSq (intToRealMat (adj2Int (robotArmLInt i))) x =
        (d : ℝ) * (x 0) ^ 2 + ((a : ℝ) * x 1 - (b : ℝ) * x 0) ^ 2 := by
    simp only [quadNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, intToRealMat_apply,
      adj2Int_def_v, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h_sym, hd_eq]
    dsimp [a, b, c]
    push_cast; ring
  have h_x0_sq : (100 : ℝ) * (x 0) ^ 2 ≤ a := by
    have h1 : (100 : ℝ) * quadNormSq (intToRealMat (adj2Int (robotArmLInt i))) x ≤ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos, one_mul] at hx; exact hx
    have h2 : (d : ℝ) * (x 0) ^ 2 ≤ (a : ℝ) * quadNormSq (intToRealMat (adj2Int (robotArmLInt i))) x
        := by
      rw [h_quad]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith
  have h_sq_le : (x 0) ^ 2 ≤ 3 ^ 2 := by linarith
  exact robotArmThetaSafe_eq_of_abs_le (abs_le.mpr (abs_le_of_sq_le_sq' h_sq_le (by norm_num)))

/-- Strict mode-wise terminal-to-projected ellipsoid matrix dominance
$W_{\imath, \hbar}^{-1} - L_{\imath, \upsilon}^{-1} > 0$ across all 4 modes of
`robotArmSynthesis`. -/
theorem robotArm_W_inv_sub_LMat_inv_posDef (i : Fin 4) (ħ υ : Fin 2) :
    ((robotArmW i ħ)⁻¹ - (robotArmLMat i υ)⁻¹).PosDef := by
  let dl : ℤ := det2Int (robotArmLInt i)
  have hdw_pos : (0 : ℝ) < robotArmDW_v i := by
    exact_mod_cast (by fin_cases i <;> decide : 0 < robotArmDW_v i)
  have hdl_pos : (0 : ℝ) < dl := by
    exact_mod_cast (by fin_cases i <;> decide : 0 < dl)
  let scale : ℝ := (robotArmDW_v i : ℝ) * (dl : ℝ) / 100
  have hs_pos : 0 < scale := div_pos (mul_pos hdw_pos hdl_pos) (by norm_num)
  have h_int : isPosDef2Int
      (dl • adj2Int (robotArmWInt_v i) - robotArmDW_v i • adj2Int (robotArmLInt i)) = true := by
    fin_cases i <;> decide
  refine posDef_sqMat2_of_isPosDef2Int hs_pos ?_ h_int
  rw [robotArmW_inv_eq_v, robotArmLMat_inv_eq, intToRealMat_sub, intToRealMat_smul,
    intToRealMat_smul, smul_sub, smul_smul, smul_smul]
  dsimp [scale, dl] at hdl_pos ⊢
  congr 1 <;> congr 1 <;> field_simp [hdw_pos.ne', hdl_pos.ne']

/-- **Figure 1 Initial-State Verification**: At `robotArmMode0 = 0` and
$x_0 = [1.5, -1.5]^T$, $x_0$ lies strictly outside the terminal constraint set $\Sigma_{x, 0}$,
lies inside the projected initial feasible region $\Sigma_{x\xi, 0}$, and admits an
**OP5**-feasible initial controller perturbation $\eta_0$. -/
theorem robotArm_figure1_initial_state {θ ϑ : Fin 2 → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) :
    robotArmX0 ∉ terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ
      robotArmMode0 θ ∧
    robotArmX0 ∈ projectedFeasibleRegion robotArmSynthesis.L robotArmMode0 ϑ ∧
    OP5Feasible (blendedCalP robotArmSynthesis.calP robotArmMode0 ϑ) robotArmX0 ∧
    (∃ η₀ : Fin 2 → ℝ,
      augState robotArmX0 η₀ ∈ augmentedEllipsoid robotArmSynthesis.calP robotArmMode0 ϑ ∧
      (-op5LMI (blendedCalP robotArmSynthesis.calP robotArmMode0 ϑ)
        (augState robotArmX0 η₀)).PosSemidef) := by
  have h_not_term :
      robotArmX0 ∉ terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ
        robotArmMode0 θ := by
    rw [mem_terminalConstraintSet_iff, robotArmMode0_def_v, robotArmSynthesis_blendedP_eq 0 hθ,
      quadNormSq_smul_matrix, robotArmW_inv_eq_v, quadNormSq_smul_matrix,
      robotArmSynthesis_sigma, robotArmSigma_def_v]
    have h_val :
        quadNormSq (intToRealMat (adj2Int (robotArmWInt_v 0))) robotArmX0 = 2619 / 4 := by
      simp [quadNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, intToRealMat_apply,
        adj2Int_def_v, robotArmWInt_v, robotArmX0_def]
      norm_num
    have hdw0 : (robotArmDW_v 0 : ℝ) = 9074 := by
      exact_mod_cast (by decide : robotArmDW_v 0 = 9074)
    rw [h_val, hdw0]; norm_num
  have h_in_proj : robotArmX0 ∈ projectedFeasibleRegion robotArmSynthesis.L robotArmMode0 ϑ := by
    rw [mem_projectedFeasibleRegion_iff, robotArmMode0_def_v, robotArmSynthesis_blendedL_eq 0 hϑ,
      robotArmLMat_inv_eq, quadNormSq_smul_matrix]
    have h_val :
        quadNormSq (intToRealMat (adj2Int (robotArmLInt 0))) robotArmX0 = 20223 / 4 := by
      simp [quadNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, intToRealMat_apply,
        adj2Int_def_v, robotArmLInt0_def_v, robotArmX0_def]
      norm_num
    have hdl0 : (det2Int (robotArmLInt 0) : ℝ) = 525713 := by
      exact_mod_cast (by decide : det2Int (robotArmLInt 0) = 525713)
    rw [h_val, hdl0]; norm_num
  have h_op5 := theorem1_initial_op5_feasibility_of_rule_const robotArmSynthesis robotArmMode0
    (fun υ => by rw [robotArmSynthesis_M]; rfl) (fun υ => by rw [robotArmSynthesis_L]; rfl)
    (fun υ => by rw [robotArmSynthesis_E]; rfl) (fun υ => by rw [robotArmSynthesis_F]; rfl)
    hϑ h_in_proj
  exact ⟨h_not_term, h_in_proj, ⟨_, h_op5.2⟩, ⟨_, h_op5⟩⟩

/-- **Strict Feasible-Region Expansion**: Across all 4 Markovian operational modes
$i \in \mathrm{Fin}\;4$ and all fuzzy membership weights $\theta, \vartheta$, the terminal
constraint set $\Sigma_{x, i}$ is strictly contained in the projected initial feasible region
$\Sigma_{x\xi, i}$, witnessed uniformly by $[1, 0]^T$. -/
theorem robotArm_strict_feasible_region_expansion (i : Fin 4) {θ ϑ : Fin 2 → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) :
    terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ i θ ⊂
      projectedFeasibleRegion robotArmSynthesis.L i ϑ ∧
    (![(1 : ℝ), 0] ∉
      terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ i θ) ∧
    (![(1 : ℝ), 0] ∈ projectedFeasibleRegion robotArmSynthesis.L i ϑ) ∧
    (∃ η₀ : Fin 2 → ℝ,
      (-op5LMI (blendedCalP robotArmSynthesis.calP i ϑ)
        (augState ![(1 : ℝ), 0] η₀)).PosSemidef) := by
  have h_sub := theorem1_terminal_subset_initial_feasible robotArmSynthesis i hθ hϑ
    (fun j ħ υ => by
      rw [robotArmSynthesis_W, robotArmSynthesis_L]
      exact (robotArm_W_inv_sub_LMat_inv_posDef j ħ υ).posSemidef)
  have h_not_term :
      ![(1 : ℝ), 0] ∉
        terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ i θ := by
    rw [mem_terminalConstraintSet_iff, robotArmSynthesis_blendedP_eq i hθ, quadNormSq_smul_matrix,
      robotArmW_inv_eq_v, quadNormSq_smul_matrix, robotArmSynthesis_sigma, robotArmSigma_def_v]
    have h_quad :
        quadNormSq (intToRealMat (adj2Int (robotArmWInt_v i))) ![(1 : ℝ), 0] =
          (robotArmWInt_v i 1 1 : ℝ) := by
      simp [quadNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, intToRealMat_apply,
        adj2Int_def_v]
    have hdw_pos : (0 : ℝ) < robotArmDW_v i := by
      exact_mod_cast (by fin_cases i <;> decide : 0 < robotArmDW_v i)
    have h_gt : (robotArmDW_v i : ℝ) < 100 * (robotArmWInt_v i 1 1 : ℝ) := by
      exact_mod_cast (by fin_cases i <;> decide : robotArmDW_v i < 100 * robotArmWInt_v i 1 1)
    rw [h_quad, not_le]
    rw [show (1000 : ℝ) * (100 / (robotArmDW_v i : ℝ) * (robotArmWInt_v i 1 1 : ℝ)) =
        1000 * (100 * (robotArmWInt_v i 1 1 : ℝ) / (robotArmDW_v i : ℝ)) by ring]
    exact lt_mul_of_one_lt_right (by norm_num) ((one_lt_div hdw_pos).mpr h_gt)
  have h_in_proj : ![(1 : ℝ), 0] ∈ projectedFeasibleRegion robotArmSynthesis.L i ϑ := by
    rw [mem_projectedFeasibleRegion_iff, robotArmSynthesis_blendedL_eq i hϑ, robotArmLMat_inv_eq,
      quadNormSq_smul_matrix]
    have h_quad :
        quadNormSq (intToRealMat (adj2Int (robotArmLInt i))) ![(1 : ℝ), 0] =
          (robotArmLInt i 1 1 : ℝ) := by
      simp [quadNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, intToRealMat_apply,
        adj2Int_def_v]
    have hdl_pos : (0 : ℝ) < det2Int (robotArmLInt i) := by
      exact_mod_cast (by fin_cases i <;> decide : 0 < det2Int (robotArmLInt i))
    have h_le : 100 * (robotArmLInt i 1 1 : ℝ) ≤ det2Int (robotArmLInt i) := by
      exact_mod_cast
        (by fin_cases i <;> decide : 100 * robotArmLInt i 1 1 ≤ det2Int (robotArmLInt i))
    rw [h_quad]
    rw [show 100 / (det2Int (robotArmLInt i) : ℝ) * (robotArmLInt i 1 1 : ℝ) =
        100 * (robotArmLInt i 1 1 : ℝ) / (det2Int (robotArmLInt i) : ℝ) by ring]
    exact (div_le_one hdl_pos).mpr h_le
  have h_strict :
      terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ i θ ⊂
        projectedFeasibleRegion robotArmSynthesis.L i ϑ :=
    Set.ssubset_iff_subset_ne.mpr ⟨h_sub, fun heq => h_not_term (heq.symm ▸ h_in_proj)⟩
  have h_op5 := theorem1_initial_op5_feasibility_of_rule_const robotArmSynthesis i
    (fun υ => by rw [robotArmSynthesis_M]; rfl) (fun υ => by rw [robotArmSynthesis_L]; rfl)
    (fun υ => by rw [robotArmSynthesis_E]; rfl) (fun υ => by rw [robotArmSynthesis_F]; rfl)
    hϑ h_in_proj
  exact ⟨h_strict, h_not_term, h_in_proj, ⟨_, h_op5.2⟩⟩

/-! ### 5. Stochastic Theorem 1 and Moving-Horizon OP5 Verification -/

private theorem robotArm_x_term_mem :
    ![(0.2 : ℝ), 0] ∈ terminalConstraintSet robotArmSynthesis.terminalP
      robotArmSynthesis.σ robotArmMode0 (robotArmThetaSafe ![(0.2 : ℝ), 0]) := by
  rw [mem_terminalConstraintSet_iff, robotArmMode0_def_v,
    robotArmSynthesis_blendedP_eq 0 (isMembershipWeight_robotArmThetaSafe _),
    quadNormSq_smul_matrix, robotArmW_inv_eq_v, quadNormSq_smul_matrix,
    robotArmSynthesis_sigma, robotArmSigma_def_v]
  have h_val :
      quadNormSq (intToRealMat (adj2Int (robotArmWInt_v 0))) ![(0.2 : ℝ), 0] = 370 / 25 := by
    simp [quadNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, intToRealMat_apply, adj2Int_def_v,
      robotArmWInt_v]
    norm_num
  have hdw0 : (robotArmDW_v 0 : ℝ) = 9074 := by
    exact_mod_cast (by decide : robotArmDW_v 0 = 9074)
  rw [h_val, hdw0]; norm_num

/-- **Stochastic Theorem 1 DPO & Terminal Stability Verification** on `robotArmSynthesis` at
`robotArmMode0 = 0`, `robotArmX0 = ![1.5, -1.5]`, `θ_fn := robotArmThetaSafe`, and any valid
imperfect-premise-matching controller weight function `ϑ_fn`: establishes **OP5**-feasible initial
perturbation existence, monotone mean-square ellipsoid invariance, mean-square hard input and state
constraints, `SatisfiesLyapunovDecrease`, infinite-horizon expected cost bound,
`IsMeanSquareStable`, Tonelli pathwise $\ell^2$ integrability, finite-time steering into
$\Sigma_{x, \zeta_s}$ in mean square and in probability, and terminal cost bound + mean-square
stability at `![0.2, 0] ∈ Σ_{x, 0}`. -/
theorem robotArm_theorem1_dpo_stability {ϑ_fn : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x)) :
    let x_term : Fin 2 → ℝ := ![(0.2 : ℝ), 0]
    ∃ η₀ : Fin 2 → ℝ,
      (-op5LMI (blendedCalP robotArmSynthesis.calP robotArmMode0 (ϑ_fn robotArmX0))
        (augState robotArmX0 η₀)).PosSemidef ∧
      (∀ s : ℕ,
        dpoExpectedEllipsoid robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀ (s + 1) ≤
        dpoExpectedEllipsoid robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀ s) ∧
      (∀ s : ℕ,
        dpoExpectedEllipsoid robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀ s ≤ 1) ∧
      (∀ (s : ℕ) (e : Fin 1),
        ∫ ζ, (dpoControlTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe ϑ_fn
            robotArmX0 η₀ ζ s e) ^ 2 ∂(robotArmFMJS.modeLaw robotArmMode0) ≤
          (robotArmSynthesis.u_max e) ^ 2) ∧
      (∀ (s : ℕ) (f : Fin 2),
        ∫ ζ, ((robotArmSynthesis.Φ *ᵥ
            dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe ϑ_fn
              robotArmX0 η₀ ζ s) f) ^ 2 ∂(robotArmFMJS.modeLaw robotArmMode0) ≤
          (robotArmSynthesis.x_max f) ^ 2) ∧
      SatisfiesLyapunovDecrease
        (dpoExpectedLyapunov robotArmSynthesis robotArmThetaSafe ϑ_fn robotArmMode0 robotArmX0 η₀)
        (dpoExpectedStageCost robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀) ∧
      Summable
        (dpoExpectedStageCost robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀) ∧
      ∑' s : ℕ,
        dpoExpectedStageCost robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀ s ≤
        augLyapunov robotArmSynthesis.Psi_xx robotArmSynthesis.Psi_eta robotArmMode0
          (ϑ_fn robotArmX0) (augState robotArmX0 η₀) ∧
      IsMeanSquareStable robotArmFMJS (fun _ => Set.univ)
        (fun x => dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe
          ϑ_fn x η₀) ∧
      (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal
        (dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe ϑ_fn
          robotArmX0 η₀ ζ s ⬝ᵥ
          dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe ϑ_fn
            robotArmX0 η₀ ζ s) ∂(robotArmFMJS.modeLaw robotArmMode0) < ⊤) ∧
      Filter.Tendsto
        (expectedStateNormSq robotArmFMJS
          (fun x => dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe
            ϑ_fn x η₀)
          robotArmX0 robotArmMode0)
        Filter.atTop (nhds 0) ∧
      (let x_traj := dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe
        ϑ_fn robotArmX0 η₀
       let expTermLyap : ℕ → ℝ := fun s =>
         ∫ ζ, terminalLyapunov robotArmSynthesis.terminalP (ζ s)
           (robotArmThetaSafe (x_traj ζ s)) (x_traj ζ s) ∂(robotArmFMJS.modeLaw robotArmMode0)
       Filter.Tendsto expTermLyap Filter.atTop (nhds 0) ∧
       (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ robotArmSynthesis.σ) ∧
       Filter.Tendsto
         (fun s => (robotArmFMJS.modeLaw robotArmMode0).real
           {ζ | x_traj ζ s ∉ terminalConstraintSet robotArmSynthesis.terminalP
             robotArmSynthesis.σ (ζ s) (robotArmThetaSafe (x_traj ζ s))})
         Filter.atTop (nhds 0) ∧
       Filter.Tendsto
         (fun s => (robotArmFMJS.modeLaw robotArmMode0).real
           {ζ | x_traj ζ s ∈ terminalConstraintSet robotArmSynthesis.terminalP
             robotArmSynthesis.σ (ζ s) (robotArmThetaSafe (x_traj ζ s))})
         Filter.atTop (nhds 1)) ∧
      (x_term ∈ terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ
        robotArmMode0 (robotArmThetaSafe x_term) ∧
       SatisfiesLyapunovDecrease
         (terminalExpectedLyapunov robotArmFMJS robotArmSynthesis.terminalP
           robotArmSynthesis.ctrl.K robotArmThetaSafe ϑ_fn x_term robotArmMode0)
         (terminalExpectedStageCost robotArmFMJS robotArmSynthesis.ctrl.K
           robotArmSynthesis.S robotArmSynthesis.R robotArmThetaSafe ϑ_fn x_term robotArmMode0) ∧
       (∀ s : ℕ, terminalExpectedLyapunov robotArmFMJS robotArmSynthesis.terminalP
         robotArmSynthesis.ctrl.K robotArmThetaSafe ϑ_fn x_term robotArmMode0 s ≤
           robotArmSynthesis.σ) ∧
       Summable
         (terminalExpectedStageCost robotArmFMJS robotArmSynthesis.ctrl.K
           robotArmSynthesis.S robotArmSynthesis.R robotArmThetaSafe ϑ_fn x_term robotArmMode0) ∧
       ∑' s : ℕ,
         terminalExpectedStageCost robotArmFMJS robotArmSynthesis.ctrl.K
           robotArmSynthesis.S robotArmSynthesis.R robotArmThetaSafe ϑ_fn x_term robotArmMode0 s ≤
           robotArmSynthesis.σ ∧
       IsMeanSquareStable robotArmFMJS (fun _ => Set.univ)
         (terminalTrajectory robotArmFMJS robotArmSynthesis.ctrl.K robotArmThetaSafe ϑ_fn) ∧
       Filter.Tendsto
         (expectedStateNormSq robotArmFMJS
           (terminalTrajectory robotArmFMJS robotArmSynthesis.ctrl.K robotArmThetaSafe ϑ_fn)
           x_term robotArmMode0)
         Filter.atTop (nhds 0)) := by
  intro x_term
  obtain ⟨_, _, _, ⟨η₀, _, h_op5_0⟩⟩ :=
    robotArm_figure1_initial_state (isMembershipWeight_robotArmThetaSafe robotArmX0)
      (hϑ robotArmX0)
  have h_ms := theorem1_mean_square_invariance_trajectory robotArmSynthesis
    isMembershipWeight_robotArmThetaSafe hϑ robotArmMode0 h_op5_0
  have h_dpo := theorem1_dpo_cost_and_mean_square_stability robotArmSynthesis
    isMembershipWeight_robotArmThetaSafe hϑ robotArmMode0 robotArmX0 η₀
  have h_steer := theorem1_dpo_steers_into_terminalConstraintSet robotArmSynthesis
    isMembershipWeight_robotArmThetaSafe hϑ robotArmMode0 robotArmX0 η₀
  have h_term := theorem1_terminal_cost_and_mean_square_stability robotArmSynthesis
    isMembershipWeight_robotArmThetaSafe hϑ robotArmMode0 robotArm_x_term_mem
  exact ⟨η₀, h_op5_0, h_ms.1, h_ms.2.1, h_ms.2.2.1, h_ms.2.2.2,
    h_dpo.1, h_dpo.2.1, h_dpo.2.2.1, h_dpo.2.2.2.1, h_dpo.2.2.2.2.1, h_dpo.2.2.2.2.2,
    h_steer, robotArm_x_term_mem, h_term⟩

/-- **Complete Section 5 Theorem 1 Verification** for the discretized single-link robot arm system
`robotArmFMJS`: combines Figure 1 initial-state verification, strict
feasible-region expansion $\Sigma_{x, \imath} \subset \Sigma_{x\xi, \imath}$ across all 4 modes,
stochastic DPO and terminal Theorem 1 guarantees (`robotArm_theorem1_dpo_stability`), and
unconditional moving-horizon **OP5** Lyapunov decrease, mean-square stability, finite-time
steering into $\Sigma_{x, \zeta_s}$, and worst-case **OP1** performance bound and optimality. -/
theorem robotArm_theorem1_verification {ϑ_fn : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x)) :
    let x_term : Fin 2 → ℝ := ![(0.2 : ℝ), 0]
    let mh_x := movingHorizonOP5State robotArmSynthesis robotArmThetaSafe ϑ_fn
    let mh_u := movingHorizonOP5Control robotArmSynthesis robotArmThetaSafe ϑ_fn
    let mh_V := movingHorizonOP5ExpectedLyapunov robotArmSynthesis robotArmThetaSafe ϑ_fn
    let mh_cost := movingHorizonOP5ExpectedStageCost robotArmSynthesis robotArmThetaSafe ϑ_fn
    let expTermLyap_mh : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov robotArmSynthesis.terminalP (ζ s)
        (robotArmThetaSafe (mh_x robotArmX0 ζ s)) (mh_x robotArmX0 ζ s)
        ∂(robotArmFMJS.modeLaw robotArmMode0)
    (robotArmX0 ∉ terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ
      robotArmMode0 (robotArmThetaSafe robotArmX0) ∧
     robotArmX0 ∈ projectedFeasibleRegion robotArmSynthesis.L robotArmMode0 (ϑ_fn robotArmX0) ∧
     OP5Feasible (blendedCalP robotArmSynthesis.calP robotArmMode0 (ϑ_fn robotArmX0))
       robotArmX0) ∧
    (∀ i : Fin 4,
      terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ i
        (robotArmThetaSafe ![(1 : ℝ), 0]) ⊂
        projectedFeasibleRegion robotArmSynthesis.L i (ϑ_fn ![(1 : ℝ), 0])) ∧
    (∃ η₀ : Fin 2 → ℝ,
      (-op5LMI (blendedCalP robotArmSynthesis.calP robotArmMode0 (ϑ_fn robotArmX0))
        (augState robotArmX0 η₀)).PosSemidef ∧
      (∀ s : ℕ,
        dpoExpectedEllipsoid robotArmSynthesis robotArmThetaSafe ϑ_fn
          robotArmMode0 robotArmX0 η₀ s ≤ 1) ∧
      IsMeanSquareStable robotArmFMJS (fun _ => Set.univ)
        (fun x => dpoStateTrajectory robotArmFMJS robotArmSynthesis.ctrl robotArmThetaSafe
          ϑ_fn x η₀) ∧
      (x_term ∈ terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ
        robotArmMode0 (robotArmThetaSafe x_term) ∧
       IsMeanSquareStable robotArmFMJS (fun _ => Set.univ)
         (terminalTrajectory robotArmFMJS robotArmSynthesis.ctrl.K robotArmThetaSafe ϑ_fn))) ∧
    SatisfiesLyapunovDecrease (mh_V robotArmMode0 robotArmX0) (mh_cost robotArmMode0 robotArmX0) ∧
    Summable (mh_cost robotArmMode0 robotArmX0) ∧
    ∑' s : ℕ, mh_cost robotArmMode0 robotArmX0 s ≤ mh_V robotArmMode0 robotArmX0 0 ∧
    IsMeanSquareStable robotArmFMJS (fun _ => Set.univ) mh_x ∧
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal
      (mh_x robotArmX0 ζ s ⬝ᵥ mh_x robotArmX0 ζ s) ∂(robotArmFMJS.modeLaw robotArmMode0) < ⊤) ∧
    Filter.Tendsto (expectedStateNormSq robotArmFMJS mh_x robotArmX0 robotArmMode0)
      Filter.atTop (nhds 0) ∧
    (Filter.Tendsto expTermLyap_mh Filter.atTop (nhds 0) ∧
     (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap_mh s ≤ robotArmSynthesis.σ) ∧
     Filter.Tendsto
       (fun s => (robotArmFMJS.modeLaw robotArmMode0).real
         {ζ | mh_x robotArmX0 ζ s ∉ terminalConstraintSet robotArmSynthesis.terminalP
           robotArmSynthesis.σ (ζ s) (robotArmThetaSafe (mh_x robotArmX0 ζ s))})
       Filter.atTop (nhds 0) ∧
     Filter.Tendsto
       (fun s => (robotArmFMJS.modeLaw robotArmMode0).real
         {ζ | mh_x robotArmX0 ζ s ∈ terminalConstraintSet robotArmSynthesis.terminalP
           robotArmSynthesis.σ (ζ s) (robotArmThetaSafe (mh_x robotArmX0 ζ s))})
       Filter.atTop (nhds 1)) ∧
    ((∀ i₀ : Fin 4,
       op1Objective robotArmFMJS robotArmSynthesis.S robotArmSynthesis.R
         (mh_x robotArmX0) (mh_u robotArmX0) i₀ ≤ mh_V i₀ robotArmX0 0) ∧
     op1WorstCaseObjective robotArmFMJS robotArmSynthesis.S robotArmSynthesis.R
       (mh_x robotArmX0) (mh_u robotArmX0) ≤ ⨆ i₀ : Fin 4, mh_V i₀ robotArmX0 0 ∧
     (∀ (i₀ : Fin 4) {η : Fin 2 → ℝ},
       η ∈ op5FeasibleSet (blendedCalP robotArmSynthesis.calP i₀ (ϑ_fn robotArmX0)) robotArmX0 →
       mh_V i₀ robotArmX0 0 ≤ augLyapunov robotArmSynthesis.Psi_xx robotArmSynthesis.Psi_eta i₀
         (ϑ_fn robotArmX0) (augState robotArmX0 η)) ∧
     (∀ η_fn : Fin 4 → (Fin 2 → ℝ),
       (∀ i₀ : Fin 4, η_fn i₀ ∈ op5FeasibleSet
         (blendedCalP robotArmSynthesis.calP i₀ (ϑ_fn robotArmX0)) robotArmX0) →
       op1WorstCaseObjective robotArmFMJS robotArmSynthesis.S robotArmSynthesis.R
         (mh_x robotArmX0) (mh_u robotArmX0) ≤
         ⨆ i₀ : Fin 4, augLyapunov robotArmSynthesis.Psi_xx robotArmSynthesis.Psi_eta i₀
           (ϑ_fn robotArmX0) (augState robotArmX0 (η_fn i₀)) ∧
       (⨆ i₀ : Fin 4, mh_V i₀ robotArmX0 0) ≤
         ⨆ i₀ : Fin 4, augLyapunov robotArmSynthesis.Psi_xx robotArmSynthesis.Psi_eta i₀
           (ϑ_fn robotArmX0) (augState robotArmX0 (η_fn i₀)))) := by
  intro x_term mh_x mh_u mh_V mh_cost expTermLyap_mh
  have h_fig1 := robotArm_figure1_initial_state
    (isMembershipWeight_robotArmThetaSafe robotArmX0) (hϑ robotArmX0)
  have h_exp : ∀ i : Fin 4,
      terminalConstraintSet robotArmSynthesis.terminalP robotArmSynthesis.σ i
        (robotArmThetaSafe ![(1 : ℝ), 0]) ⊂
        projectedFeasibleRegion robotArmSynthesis.L i (ϑ_fn ![(1 : ℝ), 0]) := fun i =>
    (robotArm_strict_feasible_region_expansion i
      (isMembershipWeight_robotArmThetaSafe ![(1 : ℝ), 0]) (hϑ ![(1 : ℝ), 0])).1
  obtain ⟨η₀, h_op5_0, _, h_ell, _, _, _, _, _, h_dpo_mss, _, _, _, hx_t, _, _, _, _, h_t_mss, _⟩ :=
    robotArm_theorem1_dpo_stability hϑ
  have h_mh := theorem1_movingHorizon_op5_feasibility_and_stability robotArmSynthesis
    isMembershipWeight_robotArmThetaSafe hϑ robotArmMode0 robotArmX0
  have h_opt := op1WorstCaseObjective_movingHorizon_op5_bound_and_optimality robotArmSynthesis
    isMembershipWeight_robotArmThetaSafe hϑ robotArmX0
  exact ⟨⟨h_fig1.1, h_fig1.2.1, h_fig1.2.2.1⟩, h_exp,
    ⟨η₀, h_op5_0, h_ell, h_dpo_mss, hx_t, h_t_mss⟩,
    movingHorizonOP5Trajectory_satisfiesLyapunovDecrease robotArmSynthesis
      isMembershipWeight_robotArmThetaSafe hϑ robotArmMode0 robotArmX0,
    h_mh.2.1, h_mh.2.2.1, h_mh.2.2.2.1, h_mh.2.2.2.2.1, h_mh.2.2.2.2.2.1, h_mh.2.2.2.2.2.2.1,
    h_opt⟩

/-! ### 6. Unconditional Joint-Hypothesis Witness for Moving-Horizon OP5 and Algorithm 2 -/

/-- **Unconditional Joint-Hypothesis Non-Vacuity Witness** for moving-horizon **OP5** and
Algorithm 2 stability on the non-degenerate $N = t = v = n_x = n_u = 2$ bundle
`benchmarkSynthesis` at $x_0 = [2, 0]^T \in \Sigma_{x\xi, 0} \setminus \Sigma_{x, 0}$ with
uniform membership weights $\theta(x) = \vartheta(x) = [\frac{1}{2}, \frac{1}{2}]^T$: jointly
establishes `h_path_contract`, `h_term_inv`, common-$W$ ellipsoid dominance and rule-constancy
(`hW_const`, `h_dom`, `hM_const`, `hL_const`, `hE_const`, `hF_const`), and explicitly instantiates
`theorem1_movingHorizon_op5_pathwise_feasibility`,
`theorem1_movingHorizon_op5_feasibility_and_stability`,
`algorithm2Trajectory_recursive_feasibility_and_hard_constraints`,
`algorithm2Trajectory_op5_feasible_and_hard_constraints_of_common_W`,
`algorithm2Trajectory_satisfiesLyapunovDecrease`, and
`algorithm2Trajectory_feasibility_and_stability`. -/
theorem benchmark_algorithm2_and_movingHorizon_verification :
    let x₀ : Fin 2 → ℝ := ![(2 : ℝ), 0]
    let θ_fn : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ => (1 / 2 : ℝ)
    let ϑ_fn : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ => (1 / 2 : ℝ)
    let mh_x := movingHorizonOP5State benchmarkSynthesis θ_fn ϑ_fn
    let mh_V := movingHorizonOP5ExpectedLyapunov benchmarkSynthesis θ_fn ϑ_fn
    let mh_cost := movingHorizonOP5ExpectedStageCost benchmarkSynthesis θ_fn ϑ_fn
    let expTermLyap_mh : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov benchmarkSynthesis.terminalP (ζ s)
        (θ_fn (mh_x x₀ ζ s)) (mh_x x₀ ζ s) ∂(benchmarkFMJS.modeLaw 0)
    let alg2_x := algorithm2State benchmarkSynthesis θ_fn ϑ_fn
    let alg2_V := algorithm2ExpectedLyapunov benchmarkSynthesis θ_fn ϑ_fn
    let alg2_cost := algorithm2ExpectedStageCost benchmarkSynthesis θ_fn ϑ_fn
    let Sigma_init : Fin 2 → Set (Fin 2 → ℝ) := fun i =>
      {x | x ∈ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i (θ_fn x) ∨
        OP5Feasible (blendedCalP benchmarkSynthesis.calP i (ϑ_fn x)) x}
    let expTermLyap_alg2 : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov benchmarkSynthesis.terminalP (ζ s)
        (θ_fn (alg2_x x₀ ζ s)) (alg2_x x₀ ζ s) ∂(benchmarkFMJS.modeLaw 0)
    (x₀ ∉ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ 0 (θ_fn x₀) ∧
     x₀ ∈ projectedFeasibleRegion benchmarkSynthesis.L 0 (ϑ_fn x₀) ∧
     OP5Feasible (blendedCalP benchmarkSynthesis.calP 0 (ϑ_fn x₀)) x₀ ∧
     ∃ η₀ : Fin 2 → ℝ,
       (-op5LMI (blendedCalP benchmarkSynthesis.calP 0 (ϑ_fn x₀))
         (augState x₀ η₀)).PosSemidef) ∧
    (∀ i j ħ υ ω : Fin 2, 0 < benchmarkFMJS.P i j →
      (-((augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ)ᵀ *
          benchmarkSynthesis.calP j ω *
          augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ -
        benchmarkSynthesis.calP i υ)).PosSemidef) ∧
    (∀ (i j : Fin 2) (θ θ_next ϑ : Fin 2 → ℝ) (x : Fin 2 → ℝ),
      0 < benchmarkFMJS.P i j →
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
      x ∈ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i θ →
      benchmarkFMJS.stepState i θ x (terminalControlInput benchmarkSynthesis.ctrl.K i ϑ x) ∈
        terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ j θ_next) ∧
    ((∀ i ħ : Fin 2, benchmarkSynthesis.W i ħ = (1 : SqMat 2)) ∧
     (∀ i ħ υ : Fin 2, ((benchmarkSynthesis.W i ħ)⁻¹ - (benchmarkSynthesis.L i υ)⁻¹).PosSemidef) ∧
     (∀ i υ : Fin 2, benchmarkSynthesis.M i υ = benchmarkSynthesis.M i 0) ∧
     (∀ i υ : Fin 2, benchmarkSynthesis.L i υ = benchmarkSynthesis.L i 0) ∧
     (∀ i υ : Fin 2, benchmarkSynthesis.E i υ = benchmarkSynthesis.E i 0) ∧
     (∀ i υ : Fin 2, benchmarkSynthesis.F i υ = benchmarkSynthesis.F i 0)) ∧
    (SatisfiesLyapunovDecrease (mh_V 0 x₀) (mh_cost 0 x₀) ∧
     Summable (mh_cost 0 x₀) ∧
     ∑' s : ℕ, mh_cost 0 x₀ s ≤ mh_V 0 x₀ 0 ∧
     IsMeanSquareStable benchmarkFMJS (fun _ => Set.univ) mh_x ∧
     (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal
       (mh_x x₀ ζ s ⬝ᵥ mh_x x₀ ζ s) ∂(benchmarkFMJS.modeLaw 0) < ⊤) ∧
     Filter.Tendsto (expectedStateNormSq benchmarkFMJS mh_x x₀ 0) Filter.atTop (nhds 0) ∧
     (Filter.Tendsto expTermLyap_mh Filter.atTop (nhds 0) ∧
      (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap_mh s ≤ benchmarkSynthesis.σ) ∧
      Filter.Tendsto
        (fun s => (benchmarkFMJS.modeLaw 0).real
          {ζ | mh_x x₀ ζ s ∉ terminalConstraintSet benchmarkSynthesis.terminalP
            benchmarkSynthesis.σ (ζ s) (θ_fn (mh_x x₀ ζ s))})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s => (benchmarkFMJS.modeLaw 0).real
          {ζ | mh_x x₀ ζ s ∈ terminalConstraintSet benchmarkSynthesis.terminalP
            benchmarkSynthesis.σ (ζ s) (θ_fn (mh_x x₀ ζ s))})
        Filter.atTop (nhds 1)) ∧
     (∀ s : ℕ, movingHorizonOP5ExpectedEllipsoid benchmarkSynthesis θ_fn ϑ_fn 0 x₀ s ≤ 1) ∧
     (∀ (ζ : ℕ → Fin 2) (s : ℕ),
       let ξ_s := movingHorizonOP5Trajectory benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
       let x_s := mh_x x₀ ζ s
       let η_s := movingHorizonOP5Eta benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
       let u_s := movingHorizonOP5Control benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
       let calP_s := blendedCalP benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s)
       let Psi_eta_s := ∑ υ : Fin 2, ϑ_fn x_s υ • benchmarkSynthesis.Psi_eta (ζ s) υ
       η_s ∈ op5FeasibleSet calP_s x_s ∧
       IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s ∧
       ξ_s ∈ augmentedEllipsoid benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s) ∧
       satisfiesInputConstraint benchmarkSynthesis.u_max u_s ∧
       satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max x_s)) ∧
    (SatisfiesLyapunovDecrease (alg2_V 0 x₀) (alg2_cost 0 x₀) ∧
     Summable (alg2_cost 0 x₀) ∧
     ∑' s : ℕ, alg2_cost 0 x₀ s ≤ alg2_V 0 x₀ 0 ∧
     IsMeanSquareStable benchmarkFMJS Sigma_init alg2_x ∧
     (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal
       (alg2_x x₀ ζ s ⬝ᵥ alg2_x x₀ ζ s) ∂(benchmarkFMJS.modeLaw 0) < ⊤) ∧
     Filter.Tendsto (expectedStateNormSq benchmarkFMJS alg2_x x₀ 0) Filter.atTop (nhds 0) ∧
     (Filter.Tendsto expTermLyap_alg2 Filter.atTop (nhds 0) ∧
      (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap_alg2 s ≤ benchmarkSynthesis.σ) ∧
      Filter.Tendsto
        (fun s => (benchmarkFMJS.modeLaw 0).real
          {ζ | alg2_x x₀ ζ s ∉ terminalConstraintSet benchmarkSynthesis.terminalP
            benchmarkSynthesis.σ (ζ s) (θ_fn (alg2_x x₀ ζ s))})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s => (benchmarkFMJS.modeLaw 0).real
          {ζ | alg2_x x₀ ζ s ∈ terminalConstraintSet benchmarkSynthesis.terminalP
            benchmarkSynthesis.σ (ζ s) (θ_fn (alg2_x x₀ ζ s))})
        Filter.atTop (nhds 1)) ∧
     (∀ (ζ : ℕ → Fin 2) (s : ℕ),
       let x_s := alg2_x x₀ ζ s
       let η_s := algorithm2Eta benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
       let u_s := algorithm2Control benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
       let calP_s := blendedCalP benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s)
       let Psi_eta_s := ∑ υ : Fin 2, ϑ_fn x_s υ • benchmarkSynthesis.Psi_eta (ζ s) υ
       (x_s ∈ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ (ζ s)
         (θ_fn x_s) ∨ OP5Feasible calP_s x_s) ∧
       (x_s ∉ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ (ζ s)
         (θ_fn x_s) →
         η_s ∈ op5FeasibleSet calP_s x_s ∧
         IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s) ∧
       satisfiesInputConstraint benchmarkSynthesis.u_max u_s ∧
       satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max x_s) ∧
     (∀ (ζ : ℕ → Fin 2) (s : ℕ),
       let x_s := alg2_x x₀ ζ s
       let u_s := algorithm2Control benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
       OP5Feasible (blendedCalP benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s)) x_s ∧
       satisfiesInputConstraint benchmarkSynthesis.u_max u_s ∧
       satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max x_s)) := by
  intro x₀ θ_fn ϑ_fn mh_x mh_V mh_cost expTermLyap_mh alg2_x alg2_V alg2_cost Sigma_init
    expTermLyap_alg2
  have hθ : ∀ x : Fin 2 → ℝ, IsMembershipWeight (θ_fn x) := fun _ =>
    ⟨fun _ => by norm_num, by simp [θ_fn]⟩
  have hϑ : ∀ x : Fin 2 → ℝ, IsMembershipWeight (ϑ_fn x) := hθ
  have h_exp : ∀ i : Fin 2,
      terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i (θ_fn x₀) ⊂
        projectedFeasibleRegion benchmarkSynthesis.L i (ϑ_fn x₀) ∧
      x₀ ∉ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i (θ_fn x₀) ∧
      x₀ ∈ projectedFeasibleRegion benchmarkSynthesis.L i (ϑ_fn x₀) ∧
      ∃ η₀ : Fin 2 → ℝ,
        (-op5LMI (blendedCalP benchmarkSynthesis.calP i (ϑ_fn x₀))
          (augState x₀ η₀)).PosSemidef :=
    fun i => benchmark_strict_feasible_region_expansion i (hθ x₀) (hϑ x₀)
  have h_op5_set : ∀ i : Fin 2,
      (op5FeasibleSet (blendedCalP benchmarkSynthesis.calP i (ϑ_fn x₀)) x₀).Nonempty :=
    fun i => let ⟨η₀, hη₀⟩ := (h_exp i).2.2.2; ⟨η₀, mem_op5FeasibleSet_iff.mpr hη₀⟩
  have hW_const : ∀ i ħ : Fin 2, benchmarkSynthesis.W i ħ = (1 : SqMat 2) := fun _ _ => rfl
  have h_dom : ∀ i ħ υ : Fin 2,
      ((benchmarkSynthesis.W i ħ)⁻¹ - (benchmarkSynthesis.L i υ)⁻¹).PosSemidef :=
    benchmarkSynthesis_h_dom
  have hM_const : ∀ i υ : Fin 2, benchmarkSynthesis.M i υ = benchmarkSynthesis.M i 0 :=
    fun _ _ => rfl
  have hL_const : ∀ i υ : Fin 2, benchmarkSynthesis.L i υ = benchmarkSynthesis.L i 0 :=
    fun _ _ => rfl
  have hE_const : ∀ i υ : Fin 2, benchmarkSynthesis.E i υ = benchmarkSynthesis.E i 0 :=
    fun _ _ => rfl
  have hF_const : ∀ i υ : Fin 2, benchmarkSynthesis.F i υ = benchmarkSynthesis.F i 0 :=
    fun _ _ => rfl
  have h_path_contract : ∀ i j ħ υ ω : Fin 2, 0 < benchmarkFMJS.P i j →
      (-((augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ)ᵀ *
          benchmarkSynthesis.calP j ω *
          augRuleXi benchmarkFMJS benchmarkSynthesis.ctrl i ħ υ -
        benchmarkSynthesis.calP i υ)).PosSemidef :=
    benchmark_pathwise_contractivity
  have hP_const : ∀ i ħ : Fin 2,
      benchmarkSynthesis.terminalP i ħ = benchmarkSynthesis.σ • (1 : SqMat 2)⁻¹ :=
    fun i ħ => by rw [DPOMPCSynthesis.terminalP_def, hW_const i ħ]
  have h_term_inv :
      ∀ (i j : Fin 2) (θ θ_next ϑ : Fin 2 → ℝ) (x : Fin 2 → ℝ),
        0 < benchmarkFMJS.P i j →
        IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
        x ∈ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ i θ →
        benchmarkFMJS.stepState i θ x (terminalControlInput benchmarkSynthesis.ctrl.K i ϑ x) ∈
          terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ j θ_next :=
    fun i j θ θ_next ϑ x _ hθ' hθ_next' hϑ' hx => by
      rw [mem_terminalConstraintSet_iff, blendedP_eq_of_const hP_const j hθ_next']
      rw [mem_terminalConstraintSet_iff, blendedP_eq_of_const hP_const i hθ'] at hx
      have h_tc := theorem1_terminal_lyapunov_decrease benchmarkSynthesis i hθ' hθ_next' hϑ' x
      rw [expectedTerminalLyapunovDiff_def] at h_tc
      simp only [terminalLyapunov_def, blendedP_eq_of_const hP_const _ hθ_next',
        blendedP_eq_of_const hP_const i hθ', ← Finset.sum_mul, benchmarkFMJS.row_sum_eq_one i,
        one_mul] at h_tc
      linarith [stageCost_nonneg benchmarkSynthesis.h_op2.hS.posSemidef
        benchmarkSynthesis.h_op2.hR.posSemidef x
        (terminalControlInput benchmarkSynthesis.ctrl.K i ϑ x)]
  have h_reach : ∀ (ζ : ℕ → Fin 2) (s : ℕ), 0 < benchmarkFMJS.P (ζ s) (ζ (s + 1)) :=
    fun ζ s => by change 0 < benchmarkP (ζ s) (ζ (s + 1)); exact benchmarkP_pos _ _
  have h_mh := theorem1_movingHorizon_op5_feasibility_and_stability benchmarkSynthesis hθ hϑ 0 x₀
  have h_mh_cond := h_mh.2.2.2.2.2.2.2 h_path_contract
  have h_mh_path : ∀ (ζ : ℕ → Fin 2) (s : ℕ),
      let ξ_s := movingHorizonOP5Trajectory benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
      let x_s := mh_x x₀ ζ s
      let η_s := movingHorizonOP5Eta benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
      let u_s := movingHorizonOP5Control benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
      let calP_s := blendedCalP benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s)
      let Psi_eta_s := ∑ υ : Fin 2, ϑ_fn x_s υ • benchmarkSynthesis.Psi_eta (ζ s) υ
      η_s ∈ op5FeasibleSet calP_s x_s ∧
      IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s ∧
      ξ_s ∈ augmentedEllipsoid benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s) ∧
      satisfiesInputConstraint benchmarkSynthesis.u_max u_s ∧
      satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max x_s :=
    fun ζ s => theorem1_movingHorizon_op5_pathwise_feasibility benchmarkSynthesis hθ hϑ
      h_path_contract (h_reach ζ) (h_op5_set (ζ 0)) s
  have h_alg2_dec := algorithm2Trajectory_satisfiesLyapunovDecrease benchmarkSynthesis hθ hϑ
    h_path_contract h_term_inv 0 (Or.inr (h_op5_set 0))
  have h_alg2_stab := algorithm2Trajectory_feasibility_and_stability benchmarkSynthesis hθ hϑ
    h_path_contract h_term_inv 0 (Or.inr (h_op5_set 0))
  have h_alg2_rf : ∀ (ζ : ℕ → Fin 2) (s : ℕ),
      let x_s := alg2_x x₀ ζ s
      let η_s := algorithm2Eta benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
      let u_s := algorithm2Control benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
      let calP_s := blendedCalP benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s)
      let Psi_eta_s := ∑ υ : Fin 2, ϑ_fn x_s υ • benchmarkSynthesis.Psi_eta (ζ s) υ
      (x_s ∈ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ (ζ s)
        (θ_fn x_s) ∨ OP5Feasible calP_s x_s) ∧
      (x_s ∉ terminalConstraintSet benchmarkSynthesis.terminalP benchmarkSynthesis.σ (ζ s)
        (θ_fn x_s) →
        η_s ∈ op5FeasibleSet calP_s x_s ∧
        IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s) ∧
      satisfiesInputConstraint benchmarkSynthesis.u_max u_s ∧
      satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max x_s :=
    fun ζ s => algorithm2Trajectory_recursive_feasibility_and_hard_constraints benchmarkSynthesis hθ
      hϑ h_path_contract h_term_inv (h_reach ζ) (Or.inr (h_op5_set (ζ 0))) s
  have h_alg2_cw : ∀ (ζ : ℕ → Fin 2) (s : ℕ),
      let x_s := alg2_x x₀ ζ s
      let u_s := algorithm2Control benchmarkSynthesis θ_fn ϑ_fn x₀ ζ s
      OP5Feasible (blendedCalP benchmarkSynthesis.calP (ζ s) (ϑ_fn x_s)) x_s ∧
      satisfiesInputConstraint benchmarkSynthesis.u_max u_s ∧
      satisfiesStateConstraint benchmarkSynthesis.Φ benchmarkSynthesis.x_max x_s :=
    fun ζ s => algorithm2Trajectory_op5_feasible_and_hard_constraints_of_common_W benchmarkSynthesis
      hW_const h_dom hM_const hL_const hE_const hF_const hθ hϑ h_path_contract (h_reach ζ)
      (Or.inr (h_op5_set (ζ 0))) s
  exact ⟨⟨(h_exp 0).2.1, (h_exp 0).2.2.1, h_op5_set 0, (h_exp 0).2.2.2⟩,
    h_path_contract, h_term_inv,
    ⟨hW_const, h_dom, hM_const, hL_const, hE_const, hF_const⟩,
    ⟨h_mh.1, h_mh.2.1, h_mh.2.2.1, h_mh.2.2.2.1, h_mh.2.2.2.2.1, h_mh.2.2.2.2.2.1,
     h_mh.2.2.2.2.2.2.1, h_mh_cond.1 (h_op5_set 0), h_mh_path⟩,
    ⟨h_alg2_dec, h_alg2_stab.2.1, h_alg2_stab.2.2.1, h_alg2_stab.2.2.2.1, h_alg2_stab.2.2.2.2.1,
     h_alg2_stab.2.2.2.2.2.1, h_alg2_stab.2.2.2.2.2.2.1, h_alg2_rf, h_alg2_cw⟩⟩

end Papers.arxiv_2408_14759
