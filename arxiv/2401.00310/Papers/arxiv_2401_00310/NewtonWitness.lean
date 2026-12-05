module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00310.NewtonMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Non-Vacuity Witness for the Periodic Newton–Kantorovich Framework

This module constructs an explicit, non-degenerate two-dimensional nonlinear system with a nonzero
discontinuous bang-bang control input (`exists_nondegenerate_newton_kantorovich_witness`) verifying
joint satisfiability of all hypotheses of **Theorem 3.4**, **Lemmas 3.1–3.3**,
and **Theorem 2.1** of Zuyev and Benner (`arXiv:2401.00310v1`):

- Coupled quadratic nonlinearity $g(\xi) = (10^{-5} \xi_0 \xi_1, 10^{-5} \xi_0^2)$ on the open
  ball $D = B_2(0) \subset \mathbb{R}^2$ with closed convex invariant subset
  $D' = \overline{B_1(0)} \subset D$ and off-diagonal Jacobian coupling $g'(\xi)_{0,1} \neq 0$.
- Nonzero discontinuous bang-bang control $u \in L^\infty([0, 1]; \mathbb{R}^2)$ switching at
  $t = 1/2$, nonresonant linear part $A = -I_2$, contraction factor $q < 1$, Neumann threshold
  $S < 1$, and Kantorovich parameter $0 < h < 1/2$ with $r_0 \le r = 1$.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory PaperLib.Optimization Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_00310

/-! ### Non-Vacuity Witness for Theorem 3.4, Lemmas 3.1–3.3, and Theorem 2.1 -/

private lemma norm_one_matrix_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← norm_matCLM, matCLM_one]
  exact ContinuousLinearMap.norm_id

private lemma matExp_neg_one_fin2 (t : ℝ) :
    matExp (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) t =
      Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hcont : Continuous (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)) := by
    have heq : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℝ) =
        fun r ↦ r • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      funext (Algebra.algebraMap_eq_smul_one (R := ℝ) (A := Matrix (Fin 2) (Fin 2) ℝ))
    rw [heq]
    exact continuous_id.smul continuous_const
  rw [matExp_def, show t • (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (-t) by
    rw [Algebra.algebraMap_eq_smul_one, smul_neg, neg_smul]]
  rw [← NormedSpace.map_exp (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)) hcont (-t),
    Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]

private lemma norm_sq_stateVec_fin2 (ξ : StateVec 2) :
    ‖ξ‖ ^ 2 = (ξ.ofLp 0) ^ 2 + (ξ.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_matrix_fin2_le {M : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hsq : ∀ v : StateVec 2,
      (M 0 0 * v.ofLp 0 + M 0 1 * v.ofLp 1) ^ 2 +
        (M 1 0 * v.ofLp 0 + M 1 1 * v.ofLp 1) ^ 2 ≤
        K ^ 2 * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2)) :
    ‖M‖ ≤ K := by
  rw [← norm_matCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
  have hnorm_sq : ‖matCLM M v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
    rw [norm_sq_stateVec_fin2, mul_pow, norm_sq_stateVec_fin2]
    have h0 : (matCLM M v).ofLp 0 = M 0 0 * v.ofLp 0 + M 0 1 * v.ofLp 1 := by
      rw [ofLp_matCLM_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (matCLM M v).ofLp 1 = M 1 0 * v.ofLp 0 + M 1 1 * v.ofLp 1 := by
      rw [ofLp_matCLM_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    exact hsq v
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (matCLM M v), mul_nonneg hK (norm_nonneg v)]

private lemma hasNonresonantPeriod_neg_one_fin2 :
    HasNonresonantPeriod (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  rw [hasNonresonantPeriod_iff, matExp_neg_one_fin2]
  have hsub : Real.exp (-(-1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 =
      (Real.exp 1 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [neg_neg, sub_smul, one_smul]
  rw [hsub, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)))

private lemma inv_matExp_neg_one_sub_one_fin2 :
    (matExp (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) (-1) - 1)⁻¹ =
      (Real.exp 1 - 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hne : Real.exp 1 - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one))
  have hsub : matExp (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) (-1) - 1 =
      (Real.exp 1 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [matExp_neg_one_fin2, neg_neg, sub_smul, one_smul]
  rw [hsub]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma resolventNormR_neg_one_fin2 :
    resolventNormR (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = (Real.exp 1 - 1)⁻¹ := by
  have hpos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [resolventNormR_def, inv_matExp_neg_one_sub_one_fin2, norm_smul, norm_one_matrix_fin2,
    mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]

private lemma norm_inv_boundaryMatrix_neg_one_fin2 :
    ‖(boundaryMatrix (periodicBoundaryFunctional (n := 2) zero_le_one)
        (-(1 : Matrix (Fin 2) (Fin 2) ℝ)))⁻¹‖ =
      (1 - Real.exp (-1))⁻¹ := by
  have hpos : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [boundaryMatrix_periodicBoundaryFunctional, matExp_neg_one_fin2]
  have hsub : Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 =
      (-(1 - Real.exp (-1))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [neg_sub, sub_smul, one_smul]
  rw [hsub]
  have hinv : ((-(1 - Real.exp (-1))) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (-(1 - Real.exp (-1))⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, neg_mul_neg,
      mul_inv_cancel₀ hpos.ne', one_smul]
  rw [hinv, norm_smul, norm_one_matrix_fin2, mul_one, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]

private noncomputable def witnessE0 : StateVec 2 :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def witnessE1 : StateVec 2 :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def witnessCoord0 : StateVec 2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2)

private noncomputable def witnessCoord1 : StateVec 2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (1 : Fin 2)

private noncomputable def witnessC : ℝ := 1 / 100000

private noncomputable def witnessG (ξ : StateVec 2) : StateVec 2 :=
  (witnessC * witnessCoord0 ξ * witnessCoord1 ξ) • witnessE0 +
    (witnessC * (witnessCoord0 ξ) ^ 2) • witnessE1

private noncomputable def witnessG' (ξ : StateVec 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![witnessC * witnessCoord1 ξ, witnessC * witnessCoord0 ξ; 2 * witnessC * witnessCoord0 ξ, 0]

private noncomputable def witnessB : StateVec 2 →L[ℝ] StateVec 2 →L[ℝ] StateVec 2 :=
  (witnessC • witnessCoord1).smulRight (witnessCoord0.smulRight witnessE0) +
    (witnessC • witnessCoord0).smulRight (witnessCoord1.smulRight witnessE0) +
    ((2 * witnessC) • witnessCoord0).smulRight (witnessCoord0.smulRight witnessE1)

private noncomputable def witnessU : ℝ → StateVec 2 :=
  (Set.Iic (1 / 2 : ℝ)).indicator (fun _ ↦ witnessC • (witnessE0 - witnessE1)) +
    (Set.Iic (1 / 2 : ℝ))ᶜ.indicator (fun _ ↦ witnessC • (witnessE1 - witnessE0))

private lemma witnessG_hasFDerivAt (ξ : StateVec 2) :
    HasFDerivAt witnessG (matCLM (witnessG' ξ)) ξ := by
  have h1 := (((witnessCoord0.hasFDerivAt (x := ξ)).const_mul witnessC).mul
    (witnessCoord1.hasFDerivAt (x := ξ))).smul_const witnessE0
  have h2 := (((witnessCoord0.hasFDerivAt (x := ξ)).pow 2).const_mul witnessC).smul_const witnessE1
  have hfun : witnessG = fun y ↦
      ((fun y ↦ witnessC * witnessCoord0 y) * (witnessCoord1 : StateVec 2 → ℝ)) y • witnessE0 +
        (witnessC * (witnessCoord0 y) ^ 2) • witnessE1 := by
    ext y i
    simp [witnessG]
  rw [hfun]
  convert h1.add h2 using 1
  ext v i
  fin_cases i <;>
    simp [witnessG', Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessCoord0,
      witnessCoord1, witnessE0, witnessE1] <;>
    ring

private lemma witnessG_hasJacobianBoundOn :
    HasJacobianBoundOn (Metric.ball (0 : StateVec 2) 2) witnessG witnessG' (4 * witnessC) := by
  have hg'_cont : Continuous witnessG' := by
    have heq : witnessG' = fun ξ ↦
        (witnessC * witnessCoord1 ξ) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        (witnessC * witnessCoord0 ξ) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * witnessC * witnessCoord0 ξ) • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext ξ i j
      fin_cases i <;> fin_cases j <;> simp [witnessG']
    rw [heq]
    exact (((continuous_const.mul witnessCoord1.continuous).smul continuous_const).add
      ((continuous_const.mul witnessCoord0.continuous).smul continuous_const)).add
      ((continuous_const.mul witnessCoord0.continuous).smul continuous_const)
  have hc_pos : 0 < witnessC := by dsimp [witnessC]; norm_num
  rw [hasJacobianBoundOn_iff]
  refine ⟨by positivity, hg'_cont.continuousOn, fun ξ hξ ↦
    ⟨(witnessG_hasFDerivAt ξ).hasFDerivWithinAt, ?_⟩⟩
  have hξ_lt : ‖ξ‖ < 2 := by simpa using hξ
  have hξ_sq : (ξ.ofLp 0) ^ 2 + (ξ.ofLp 1) ^ 2 ≤ 4 := by
    rw [← norm_sq_stateVec_fin2]
    nlinarith [norm_nonneg ξ]
  refine norm_matrix_fin2_le (by positivity : 0 ≤ 4 * witnessC) fun v ↦ ?_
  have hc0 : witnessCoord0 ξ = ξ.ofLp 0 := rfl
  have hc1 : witnessCoord1 ξ = ξ.ofLp 1 := rfl
  simp only [witnessG', hc0, hc1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, add_zero]
  have hcross : (witnessC * ξ.ofLp 1 * v.ofLp 0 + witnessC * ξ.ofLp 0 * v.ofLp 1) ^ 2 ≤
      2 * witnessC ^ 2 * (ξ.ofLp 1) ^ 2 * (v.ofLp 0) ^ 2 +
        2 * witnessC ^ 2 * (ξ.ofLp 0) ^ 2 * (v.ofLp 1) ^ 2 := by
    nlinarith [sq_nonneg (witnessC * ξ.ofLp 1 * v.ofLp 0 - witnessC * ξ.ofLp 0 * v.ofLp 1)]
  have hprod : 2 * (ξ.ofLp 1) ^ 2 * (v.ofLp 0) ^ 2 + 2 * (ξ.ofLp 0) ^ 2 * (v.ofLp 1) ^ 2 +
      4 * (ξ.ofLp 0) ^ 2 * (v.ofLp 0) ^ 2 ≤
      4 * ((ξ.ofLp 0) ^ 2 + (ξ.ofLp 1) ^ 2) * ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) := by
    nlinarith [sq_nonneg (ξ.ofLp 1 * v.ofLp 0), sq_nonneg (ξ.ofLp 0 * v.ofLp 1),
      sq_nonneg (ξ.ofLp 1 * v.ofLp 1)]
  have hprod_c := mul_le_mul_of_nonneg_left hprod (sq_nonneg witnessC)
  have hbound : 4 * witnessC ^ 2 * ((ξ.ofLp 0) ^ 2 + (ξ.ofLp 1) ^ 2) ≤ (4 * witnessC) ^ 2 := by
    nlinarith [sq_nonneg witnessC, hξ_sq]
  have hstep := mul_le_mul_of_nonneg_right hbound
    (add_nonneg (sq_nonneg (v.ofLp 0)) (sq_nonneg (v.ofLp 1)))
  linarith [hcross, hprod_c, hstep]

private lemma witnessG_hasHessianBoundOn :
    HasHessianBoundOn (Metric.ball (0 : StateVec 2) 2) witnessG witnessG'
      (fun _ ↦ witnessB) (2 * witnessC) := by
  have hc_pos : 0 < witnessC := by dsimp [witnessC]; norm_num
  have hmat_g'_eq : (fun ζ : StateVec 2 ↦ matCLM (witnessG' ζ)) = (witnessB : StateVec 2 → _) := by
    ext ζ v i
    fin_cases i <;>
      simp [witnessG', witnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessCoord0,
        witnessCoord1, witnessE0, witnessE1]
  rw [hasHessianBoundOn_iff]
  refine ⟨by positivity, ?_, fun ξ _ ↦ witnessG_hasFDerivAt ξ, fun ξ _ ↦ ?_,
    continuousOn_const, ?_⟩
  · exact ((((contDiff_const.mul witnessCoord0.contDiff).mul witnessCoord1.contDiff).smul
      contDiff_const).add
      ((contDiff_const.mul (witnessCoord0.contDiff.pow 2)).smul contDiff_const)).contDiffOn
  · rw [hmat_g'_eq]
    exact witnessB.hasFDerivAt
  · intro _ _ k
    fin_cases k
    · change ‖componentHessianMatrix witnessB 0‖ ≤ 2 * witnessC
      have hmat : componentHessianMatrix witnessB 0 = !![0, witnessC; witnessC, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [componentHessianMatrix_apply, witnessB, witnessCoord0, witnessCoord1, witnessE0,
            witnessE1]
      rw [hmat]
      refine norm_matrix_fin2_le (by positivity : 0 ≤ 2 * witnessC) fun v ↦ ?_
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
      nlinarith [sq_nonneg (witnessC * v.ofLp 0), sq_nonneg (witnessC * v.ofLp 1)]
    · change ‖componentHessianMatrix witnessB 1‖ ≤ 2 * witnessC
      have hmat : componentHessianMatrix witnessB 1 = !![2 * witnessC, 0; 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [componentHessianMatrix_apply, witnessB, witnessCoord0, witnessCoord1, witnessE0,
            witnessE1]
      rw [hmat]
      refine norm_matrix_fin2_le (by positivity : 0 ≤ 2 * witnessC) fun v ↦ ?_
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, add_zero]
      nlinarith [sq_nonneg (witnessC * v.ofLp 1)]

private lemma witnessU_props :
    IsAdmissibleControl 1 witnessU ∧
      controlEssSupNorm 1 witnessU ≤ 2 * witnessC ∧
      0 < controlEssSupNorm 1 witnessU ∧
      ¬ ContinuousOn witnessU (Set.Icc 0 1) := by
  have hc_pos : 0 < witnessC := by dsimp [witnessC]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt (2 : ℕ) := by
    simp only [Nat.cast_ofNat]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : Real.sqrt (2 : ℕ) ≤ 2 := by
    simp only [Nat.cast_ofNat]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnorm_e01 : ‖witnessE0 - witnessE1‖ = Real.sqrt (2 : ℕ) := by
    have hsq : ‖witnessE0 - witnessE1‖ ^ 2 = 2 := by
      rw [norm_sq_stateVec_fin2]
      simp [witnessE0, witnessE1]
      norm_num
    rw [Nat.cast_ofNat, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_e10 : ‖witnessE1 - witnessE0‖ = Real.sqrt (2 : ℕ) := by
    rw [← norm_neg, neg_sub, hnorm_e01]
  have hu_aem : AEStronglyMeasurable witnessU (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (aestronglyMeasurable_const.indicator measurableSet_Iic).add
      (aestronglyMeasurable_const.indicator measurableSet_Iic.compl)
  have hu_of_mem : ∀ t ∈ Set.Iic (1 / 2 : ℝ), witnessU t = witnessC • (witnessE0 - witnessE1) :=
    fun t ht ↦ by
      rw [witnessU, Pi.add_apply, Set.indicator_of_mem ht,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), add_zero]
  have hu_of_notMem : ∀ t ∉ Set.Iic (1 / 2 : ℝ),
      witnessU t = witnessC • (witnessE1 - witnessE0) := fun t ht ↦ by
    rw [witnessU, Pi.add_apply, Set.indicator_of_notMem ht,
      Set.indicator_of_mem (Set.mem_compl ht), zero_add]
  have hu_norm_eq : ∀ t : ℝ, ‖witnessU t‖ = witnessC * Real.sqrt (2 : ℕ) := fun t ↦ by
    by_cases ht : t ∈ Set.Iic (1 / 2 : ℝ)
    · rw [hu_of_mem t ht, norm_smul, hnorm_e01, Real.norm_of_nonneg hc_pos.le]
    · rw [hu_of_notMem t ht, norm_smul, hnorm_e10, Real.norm_of_nonneg hc_pos.le]
  have hu_bnd : ∀ t : ℝ, ‖witnessU t‖ ≤ 2 * witnessC := fun t ↦ by
    rw [hu_norm_eq t]
    nlinarith [hsqrt2_le, hc_pos]
  have hu_adm : IsAdmissibleControl 1 witnessU := by
    rw [isAdmissibleControl_def]
    exact MemLp.of_bound hu_aem (2 * witnessC) (Filter.Eventually.of_forall hu_bnd)
  have hu_norm_le : controlEssSupNorm 1 witnessU ≤ 2 * witnessC := by
    rw [controlEssSupNorm_def, eLpNorm_exponent_top hu_aem]
    have h1 : eLpNormEssSup witnessU (volume.restrict (Set.Icc 0 1)) ≤
        ENNReal.ofReal (2 * witnessC) :=
      eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hu_bnd)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hu_norm_pos : 0 < controlEssSupNorm 1 witnessU := by
    by_contra hle
    push Not at hle
    have hzero : controlEssSupNorm 1 witnessU = 0 :=
      le_antisymm hle (controlEssSupNorm_nonneg 1 witnessU)
    have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ‖witnessU t‖ ≤ 0 := by
      simpa [hzero] using hu_adm.ae_norm_le
    have hnull : volume.restrict (Set.Icc (0 : ℝ) 1) {t : ℝ | ¬ ‖witnessU t‖ ≤ 0} = 0 :=
      ae_iff.mp hae
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | ¬ ‖witnessU t‖ ≤ 0} ∩ Set.Icc 0 1 := by
      intro t ht
      refine ⟨?_, ht⟩
      change ¬ ‖witnessU t‖ ≤ 0
      rw [hu_norm_eq t, not_le]
      exact mul_pos hc_pos hsqrt2_pos
    have hvol0 : volume (Set.Icc (0 : ℝ) 1) = 0 := by
      refine le_antisymm ?_ bot_le
      calc volume (Set.Icc (0 : ℝ) 1)
          ≤ volume ({t : ℝ | ¬ ‖witnessU t‖ ≤ 0} ∩ Set.Icc 0 1) := measure_mono hsub
        _ = volume.restrict (Set.Icc (0 : ℝ) 1) {t : ℝ | ¬ ‖witnessU t‖ ≤ 0} :=
            (Measure.restrict_apply' measurableSet_Icc).symm
        _ = 0 := hnull
    rw [Real.volume_Icc] at hvol0
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 - 0) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hvol0
  have hu_discont : ¬ ContinuousOn witnessU (Set.Icc 0 1) := by
    intro hcont
    have htend : Tendsto witnessU (𝓝[Set.Icc (0 : ℝ) 1] (1 / 2)) (𝓝 (witnessU (1 / 2))) :=
      hcont (1 / 2) (by norm_num)
    let seq : ℕ → ℝ := fun k ↦ 1 / 2 + 1 / (2 * ((k : ℝ) + 2))
    have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hpos : 0 < 1 / (2 * ((k : ℝ) + 2)) := by positivity
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_gt : ∀ k : ℕ, seq k ∉ Set.Iic (1 / 2 : ℝ) := fun k hle ↦ by
      have hpos : 0 < 1 / (2 * ((k : ℝ) + 2)) := by positivity
      rw [Set.mem_Iic] at hle
      dsimp only [seq] at hle
      linarith
    have hseq_tend : Tendsto seq atTop (𝓝[Set.Icc (0 : ℝ) 1] (1 / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hseq_mem)
      have hinv : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 2))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              (by norm_num : (0 : ℝ) < 2))
        simpa [one_div] using h1
      simpa [seq] using tendsto_const_nhds.add hinv
    have huseq : Tendsto (fun k ↦ witnessU (seq k)) atTop (𝓝 (witnessU (1 / 2))) :=
      htend.comp hseq_tend
    have huseq_const : (fun k ↦ witnessU (seq k)) = fun _ ↦ witnessC • (witnessE1 - witnessE0) :=
      funext fun k ↦ hu_of_notMem (seq k) (hseq_gt k)
    rw [huseq_const] at huseq
    have heq : witnessC • (witnessE1 - witnessE0) = witnessU (1 / 2) :=
      tendsto_nhds_unique tendsto_const_nhds huseq
    rw [hu_of_mem (1 / 2) le_rfl] at heq
    have h0 := congrArg (fun v : StateVec 2 ↦ v.ofLp 0) heq
    simp [witnessE0, witnessE1] at h0
    linarith
  exact ⟨hu_adm, hu_norm_le, hu_norm_pos, hu_discont⟩

/-- Concrete non-vacuity witness showing that all hypotheses of **Theorem 3.4**,
**Lemmas 3.1–3.3**, and **Theorem 2.1** hold jointly on a genuinely coupled
two-dimensional nonlinear system ($n = 2$, $\tau = 1$, $A = -I_2$, coupled quadratic nonlinearity
$g(\xi) = (10^{-5} \xi_0 \xi_1, 10^{-5} \xi_0^2)$ with off-diagonal Jacobian coupling $g'(x)_{0,1}
\neq 0$, $L > 0, \bar H > 0$, nonzero discontinuous 2D bang-bang control $u$, open domain
$D = B_2(0)$, closed convex invariant subset $D' = \overline{B_1(0)}$, $x^{(0)} = 0$, $r = 1$, and
$0 < h < 1/2$). -/
theorem exists_nondegenerate_newton_kantorovich_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (D D' : Set (StateVec 2))
      (g : StateVec 2 → StateVec 2)
      (g' : StateVec 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (g'' : StateVec 2 → StateVec 2 →L[ℝ] StateVec 2 →L[ℝ] StateVec 2)
      (u : ℝ → StateVec 2) (M ω L Hbar r : ℝ) (x₀ : TrajSpace 2 1),
      A ≠ 0 ∧ 0 < L ∧ 0 < Hbar ∧ 0 < r ∧
      (∃ x ∈ D, g' x 0 1 ≠ 0) ∧
      ¬ ContinuousOn u (Set.Icc 0 1) ∧
      0 < controlEssSupNorm 1 u ∧
      IsOpen D ∧ D' ⊆ D ∧ IsClosed D' ∧ Convex ℝ D' ∧
      HasNonresonantPeriod A 1 ∧
      HasExpGrowthBound A 1 M ω ∧
      HasJacobianBoundOn D g g' L ∧
      HasHessianBoundOn D g g' g'' Hbar ∧
      neumannThresholdS 2 A 1 M L ω < 1 ∧
      IsAdmissibleControl 1 u ∧
      TrajectoryInDomain D' x₀ ∧
      TrajectoryInDomain D x₀ ∧
      Metric.closedBall x₀ r ⊆ {x : TrajSpace 2 1 | TrajectoryInDomain D x} ∧
      0 < newtonBoundRho2 2 A 1 Hbar M ω ∧
      0 < newtonKantorovichH A g u x₀ M L Hbar ω ∧
      newtonKantorovichH A g u x₀ M L Hbar ω < 1 / 2 ∧
      newtonRadiusR0 (newtonKantorovichH A g u x₀ M L Hbar ω)
        (newtonEta A g u x₀ M L ω) ≤ r ∧
      (∀ x, TrajectoryInDomain D' x →
        TrajectoryInDomain D'
          (picardBoundaryOperator zero_le_one (periodicBoundaryFunctional zero_le_one) A g u 0 x)) ∧
      simpleIterContractionFactor zero_le_one (periodicBoundaryFunctional zero_le_one)
        A L M ω < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let D : Set (StateVec 2) := Metric.ball (0 : StateVec 2) 2
  let D' : Set (StateVec 2) := Metric.closedBall (0 : StateVec 2) 1
  let L : ℝ := 4 * witnessC
  let Hbar : ℝ := 2 * witnessC
  have hc_pos : 0 < witnessC := by dsimp [witnessC]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt (2 : ℕ) := by
    simp only [Nat.cast_ofNat]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : Real.sqrt (2 : ℕ) ≤ 2 := by
    simp only [Nat.cast_ofNat]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hA_ne : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hA_norm : ‖A‖ = 1 := by
    simp only [A, norm_neg, norm_one_matrix_fin2]
  have hcoupling : ∃ x ∈ D, witnessG' x 0 1 ≠ 0 := by
    refine ⟨witnessE0, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖witnessE0‖ ^ 2 = 1 := by
        rw [norm_sq_stateVec_fin2]
        simp [witnessE0]
      nlinarith [norm_nonneg witnessE0]
    · simp [witnessG', witnessCoord0, witnessE0, witnessC]
  have hexp1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hR1 : resolventNormR A 1 = (Real.exp 1 - 1)⁻¹ := resolventNormR_neg_one_fin2
  have hR1_le : resolventNormR A 1 ≤ 1 := by
    rw [hR1]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hA2_exp : HasExpGrowthBound A 1 1 1 := by
    rw [hasExpGrowthBound_iff]
    refine ⟨le_rfl, zero_lt_one, fun t _ ↦ ?_⟩
    rw [matExp_neg_one_fin2, norm_smul, norm_one_matrix_fin2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, one_mul]
    exact Real.exp_le_exp.mpr (neg_le_abs t)
  have hA2_jac : HasJacobianBoundOn D witnessG witnessG' L := witnessG_hasJacobianBoundOn
  have hA6 : HasHessianBoundOn D witnessG witnessG' (fun _ ↦ witnessB) Hbar :=
    witnessG_hasHessianBoundOn
  rcases witnessU_props with ⟨hu_adm, hu_norm_le, hu_norm_pos, hu_discont⟩
  have hS_lt : neumannThresholdS 2 A 1 1 L 1 < 1 / 2 := by
    rw [neumannThresholdS_def, hA_norm]
    have hexp_le : Real.exp ((1 + L + 1) * 1) ≤ Real.exp 3 :=
      Real.exp_le_exp.mpr (by dsimp [L, witnessC]; norm_num)
    have hexp3_lt : Real.exp 3 < 27 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hnum_le : Real.sqrt (2 : ℕ) * 1 * L * resolventNormR A 1 *
        (Real.exp ((1 + L + 1) * 1) - 1) ≤ 2 * L * 26 := by
      have h1 : resolventNormR A 1 * (Real.exp ((1 + L + 1) * 1) - 1) ≤ 1 * 26 :=
        mul_le_mul hR1_le (by linarith)
          (sub_nonneg.mpr (Real.one_le_exp (by dsimp [L, witnessC]; norm_num))) zero_le_one
      have h2 : Real.sqrt (2 : ℕ) * 1 * L ≤ 2 * L := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right hsqrt2_le (by positivity)
      calc Real.sqrt (2 : ℕ) * 1 * L * resolventNormR A 1 * (Real.exp ((1 + L + 1) * 1) - 1)
          = (Real.sqrt (2 : ℕ) * 1 * L) *
              (resolventNormR A 1 * (Real.exp ((1 + L + 1) * 1) - 1)) := by ring
        _ ≤ (2 * L) * (1 * 26) :=
            mul_le_mul h2 h1 (mul_nonneg (resolventNormR_nonneg A 1)
              (sub_nonneg.mpr (Real.one_le_exp (by dsimp [L, witnessC]; norm_num)))) (by positivity)
        _ = 2 * L * 26 := by ring
    have hden : (2 : ℝ) ≤ 1 + L + 1 := by dsimp [L, witnessC]; norm_num
    have hdiv : Real.sqrt (2 : ℕ) * 1 * L * resolventNormR A 1 *
        (Real.exp ((1 + L + 1) * 1) - 1) / (1 + L + 1) ≤ 2 * L * 26 / 2 := by
      calc _ ≤ 2 * L * 26 / (1 + L + 1) := div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ 2 * L * 26 / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    exact hdiv.trans_lt (by dsimp [L, witnessC]; norm_num)
  have hA5 : neumannThresholdS 2 A 1 1 L 1 < 1 := lt_trans hS_lt (by norm_num)
  have hphi_lt : phiLBound 2 A L 1 < 18 := by
    rw [phiLBound_def, hA_norm, mul_one]
    have h1 : Real.exp (1 + L) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by dsimp [L, witnessC]; norm_num)
    have h2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    nlinarith [hsqrt2_le, Real.exp_pos (1 + L)]
  have hphi_ge_sqrt : Real.sqrt (2 : ℕ) ≤ phiLBound 2 A L 1 := by
    have h0 := phiLBound_mono (n := 2) A (by positivity : 0 ≤ L) zero_le_one
    rw [phiLBound_zero] at h0
    exact h0
  have hrho1_le : newtonBoundRho1 2 A 1 1 L 1 ≤ 2 := by
    rw [newtonBoundRho1_def, hA_norm, hR1]
    have hene : Real.exp 1 - 1 ≠ 0 := by linarith
    have hcancel : (Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1) = 1 := by
      rw [mul_one, inv_mul_cancel₀ hene]
    have h1S : (1 / 2 : ℝ) ≤ 1 - neumannThresholdS 2 A 1 1 L 1 := by linarith
    have hphi_nn : 0 ≤ phiLBound 2 A L 1 := phiLBound_nonneg 2 A L 1
    have hfac1 : L * 1 * (Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1) * phiLBound 2 A L 1 /
        ((1 - neumannThresholdS 2 A 1 1 L 1) * 1) ≤ 2 * L * 18 := by
      have hnum : L * 1 * (Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1) * phiLBound 2 A L 1 =
          L * phiLBound 2 A L 1 := by
        calc L * 1 * (Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1) * phiLBound 2 A L 1
            = L * ((Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1)) * phiLBound 2 A L 1 := by ring
          _ = L * phiLBound 2 A L 1 := by rw [hcancel, mul_one]
      rw [hnum, mul_one]
      calc L * phiLBound 2 A L 1 / (1 - neumannThresholdS 2 A 1 1 L 1)
          ≤ L * 18 / (1 - neumannThresholdS 2 A 1 1 L 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi_lt.le (by positivity))
              (by linarith)
        _ ≤ L * 18 / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h1S
        _ = 2 * L * 18 := by ring
    have hfac2 : L * phiLBound 2 A L 1 * (phiLBound 2 A L 1 - Real.sqrt (2 : ℕ)) / (1 + L) ≤
        L * 18 * 18 := by
      have hdiff_le : phiLBound 2 A L 1 - Real.sqrt (2 : ℕ) ≤ 18 := by linarith
      have hdiff_nn : 0 ≤ phiLBound 2 A L 1 - Real.sqrt (2 : ℕ) := by linarith
      have hnum_le : L * phiLBound 2 A L 1 * (phiLBound 2 A L 1 - Real.sqrt (2 : ℕ)) ≤
          L * 18 * 18 := by
        have h1 : L * phiLBound 2 A L 1 ≤ L * 18 :=
          mul_le_mul_of_nonneg_left hphi_lt.le (by positivity)
        exact mul_le_mul h1 hdiff_le hdiff_nn (by positivity)
      calc L * phiLBound 2 A L 1 * (phiLBound 2 A L 1 - Real.sqrt (2 : ℕ)) / (1 + L)
          ≤ L * 18 * 18 / (1 + L) := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ L * 18 * 18 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (by dsimp [L, witnessC]; norm_num)
        _ = L * 18 * 18 := div_one _
    have hfac1_nn : 0 ≤ L * 1 * (Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1) * phiLBound 2 A L 1 /
        ((1 - neumannThresholdS 2 A 1 1 L 1) * 1) := by
      have hexp0 : 0 ≤ Real.exp (1 * 1) - 1 := by rw [mul_one]; linarith
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) zero_le_one)
        (inv_nonneg.mpr (by linarith))) hexp0) hphi_nn) (by linarith)
    have hprod_le :
        (L * phiLBound 2 A L 1 * (phiLBound 2 A L 1 - Real.sqrt (2 : ℕ)) / (1 + L)) *
          (1 + L * 1 * (Real.exp 1 - 1)⁻¹ * (Real.exp (1 * 1) - 1) * phiLBound 2 A L 1 /
            ((1 - neumannThresholdS 2 A 1 1 L 1) * 1)) ≤
          (L * 18 * 18) * (1 + 2 * L * 18) :=
      mul_le_mul hfac2 (by linarith) (by linarith) (by positivity)
    have hbound : 1 + 2 * L * 18 + (L * 18 * 18) * (1 + 2 * L * 18) ≤ 2 := by
      dsimp [L, witnessC]; norm_num
    linarith [hfac1, hprod_le, hbound]
  have hcoeff_eq : (1 * (Real.exp (1 * 1) - 1) *
      (1 + 1 * resolventNormR A 1 * Real.exp (1 * 1)) / 1) = 2 * Real.exp 1 - 1 := by
    rw [hR1, mul_one, one_mul, one_mul, div_one]
    have hene : Real.exp 1 - 1 ≠ 0 := by linarith
    field_simp [hene]
    ring
  have hg0 : witnessG 0 = 0 := by simp [witnessG, witnessCoord0, witnessCoord1]
  have hsup0 : (⨆ t : TimeInterval 1, ‖witnessG ((0 : TrajSpace 2 1) t)‖) = 0 := by
    simp [hg0]
  have hrho0_eq : newtonBoundRho0 A witnessG witnessU (0 : TrajSpace 2 1) 1 1 =
      (2 * Real.exp 1 - 1) * controlEssSupNorm 1 witnessU := by
    rw [newtonBoundRho0_def, norm_zero, zero_add, hcoeff_eq, hsup0, add_zero]
  have hrho0_pos : 0 < newtonBoundRho0 A witnessG witnessU (0 : TrajSpace 2 1) 1 1 := by
    rw [hrho0_eq]
    exact mul_pos (by linarith) hu_norm_pos
  have hrho0_le : newtonBoundRho0 A witnessG witnessU (0 : TrajSpace 2 1) 1 1 ≤ 10 * witnessC := by
    rw [hrho0_eq]
    calc (2 * Real.exp 1 - 1) * controlEssSupNorm 1 witnessU
        ≤ 5 * (2 * witnessC) :=
          mul_le_mul (by linarith) hu_norm_le (controlEssSupNorm_nonneg 1 witnessU) (by norm_num)
      _ = 10 * witnessC := by ring
  have hrho2_eq : newtonBoundRho2 2 A 1 Hbar 1 1 =
      Real.sqrt (2 : ℕ) * Hbar * (2 * Real.exp 1 - 1) := by
    rw [newtonBoundRho2_def]
    calc Real.sqrt (2 : ℕ) * Hbar * 1 * (Real.exp (1 * 1) - 1) *
            (1 + 1 * resolventNormR A 1 * Real.exp (1 * 1)) / 1
        = Real.sqrt (2 : ℕ) * Hbar * (1 * (Real.exp (1 * 1) - 1) *
            (1 + 1 * resolventNormR A 1 * Real.exp (1 * 1)) / 1) := by ring
      _ = Real.sqrt (2 : ℕ) * Hbar * (2 * Real.exp 1 - 1) := by rw [hcoeff_eq]
  have hrho2_pos : 0 < newtonBoundRho2 2 A 1 Hbar 1 1 := by
    rw [hrho2_eq]
    exact mul_pos (mul_pos hsqrt2_pos (by positivity)) (by linarith)
  have hrho2_le : newtonBoundRho2 2 A 1 Hbar 1 1 ≤ 10 * Hbar := by
    rw [hrho2_eq]
    have h1 : Real.sqrt (2 : ℕ) * Hbar ≤ 2 * Hbar :=
      mul_le_mul_of_nonneg_right hsqrt2_le (by positivity)
    have h2 : Real.sqrt (2 : ℕ) * Hbar * (2 * Real.exp 1 - 1) ≤ (2 * Hbar) * 5 :=
      mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    linarith
  have hrho1_ge : 1 ≤ newtonBoundRho1 2 A 1 1 L 1 :=
    one_le_newtonBoundRho1 2 A zero_le_one (by positivity) le_rfl zero_lt_one hA5
  have hη_le : newtonEta A witnessG witnessU (0 : TrajSpace 2 1) 1 L 1 ≤ 20 * witnessC := by
    rw [newtonEta_def]
    have h := mul_le_mul hrho0_le hrho1_le (by linarith) (by positivity)
    linarith
  have hK_le : newtonK 2 A 1 1 L Hbar 1 ≤ 20 * Hbar := by
    rw [newtonK_def]
    have h := mul_le_mul hrho1_le hrho2_le hrho2_pos.le (by norm_num)
    linarith
  have hh_pos : 0 < newtonKantorovichH A witnessG witnessU (0 : TrajSpace 2 1) 1 L Hbar 1 := by
    rw [newtonKantorovichH_def]
    positivity
  have hh_lt : newtonKantorovichH A witnessG witnessU (0 : TrajSpace 2 1) 1 L Hbar 1 < 1 / 2 := by
    rw [← newtonK_mul_newtonEta]
    have hη_nn : 0 ≤ newtonEta A witnessG witnessU (0 : TrajSpace 2 1) 1 L 1 := by
      rw [newtonEta_def]; exact mul_nonneg hrho0_pos.le (by linarith)
    have hprod := mul_le_mul hK_le hη_le hη_nn (by positivity)
    exact hprod.trans_lt (by dsimp [Hbar, witnessC]; norm_num)
  have hr₀_le : newtonRadiusR0
      (newtonKantorovichH A witnessG witnessU (0 : TrajSpace 2 1) 1 L Hbar 1)
      (newtonEta A witnessG witnessU (0 : TrajSpace 2 1) 1 L 1) ≤ 1 := by
    have hη_nn : 0 ≤ newtonEta A witnessG witnessU (0 : TrajSpace 2 1) 1 L 1 := by
      rw [newtonEta_def]; exact mul_nonneg hrho0_pos.le (by linarith)
    have hK_pos : 0 < newtonK 2 A 1 1 L Hbar 1 := by
      rw [newtonK_def]; exact mul_pos (by linarith) hrho2_pos
    rw [← newtonK_mul_newtonEta,
      newtonRadiusR0_eq_kantorovichSmallerRoot hη_nn hK_pos]
    have hle2 := kantorovichSmallerRoot_le_two_mul_eta hη_nn hK_pos
      (by rw [newtonK_mul_newtonEta]; exact hh_lt.le)
    calc kantorovichSmallerRoot (newtonEta A witnessG witnessU (0 : TrajSpace 2 1) 1 L 1)
            (newtonK 2 A 1 1 L Hbar 1)
        ≤ 2 * newtonEta A witnessG witnessU (0 : TrajSpace 2 1) 1 L 1 := hle2
      _ ≤ 2 * (20 * witnessC) := mul_le_mul_of_nonneg_left hη_le (by norm_num)
      _ ≤ 1 := by dsimp [witnessC]; norm_num
  have hq_half : simpleIterContractionFactor zero_le_one
      (periodicBoundaryFunctional zero_le_one) A L 1 1 ≤ 1 / 2 := by
    rw [simpleIterContractionFactor_def, norm_inv_boundaryMatrix_neg_one_fin2, mul_one, mul_one,
      one_mul, div_one]
    have hB_le : restrictedBoundaryNorm zero_le_one
        (periodicBoundaryFunctional (n := 2) zero_le_one) ≤ 1 :=
      restrictedBoundaryNorm_periodicBoundaryFunctional_le_one zero_le_one
    have hinv_le : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
      have hexp_neg_le : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
      calc (1 - Real.exp (-1))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
        _ = 2 := by norm_num
    have hB_nn : 0 ≤ restrictedBoundaryNorm zero_le_one
        (periodicBoundaryFunctional (n := 2) zero_le_one) :=
      restrictedBoundaryNorm_nonneg zero_le_one _
    have hinv_nn : 0 ≤ (1 - Real.exp (-1))⁻¹ := by
      have hden : (0 : ℝ) < 1 - Real.exp (-1) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      exact inv_nonneg.mpr hden.le
    have h1 : 1 * (1 - Real.exp (-1))⁻¹ *
        restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one) *
        Real.exp 1 ≤ 2 * 1 * 3 := by
      have h1a : (1 - Real.exp (-1))⁻¹ *
          restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one) ≤
          2 * 1 :=
        mul_le_mul hinv_le hB_le hB_nn (by norm_num)
      rw [one_mul]
      exact mul_le_mul h1a hexp1_lt.le (Real.exp_pos 1).le (by norm_num)
    have h1_nn : 0 ≤ 1 + 1 * (1 - Real.exp (-1))⁻¹ *
        restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one) *
        Real.exp 1 := by
      have hprod_nn : 0 ≤ 1 * (1 - Real.exp (-1))⁻¹ *
          restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one) *
          Real.exp 1 :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_one hinv_nn) hB_nn) (Real.exp_pos 1).le
      linarith
    have h2 : L * 1 * (Real.exp 1 - 1) *
        (1 + 1 * (1 - Real.exp (-1))⁻¹ *
          restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one) *
          Real.exp 1) ≤ L * 2 * 7 := by
      have h2a : L * 1 * (Real.exp 1 - 1) ≤ L * 2 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul h2a (by linarith) h1_nn (by positivity)
    have h2_eq : L * (Real.exp 1 - 1) *
        (1 + (1 - Real.exp (-1))⁻¹ * Real.exp 1 *
          restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one)) =
        L * 1 * (Real.exp 1 - 1) *
          (1 + 1 * (1 - Real.exp (-1))⁻¹ *
            restrictedBoundaryNorm zero_le_one (periodicBoundaryFunctional (n := 2) zero_le_one) *
            Real.exp 1) := by ring
    have hbound : L * 2 * 7 ≤ 1 / 2 := by dsimp [L, witnessC]; norm_num
    linarith [h2, h2_eq, hbound]
  have hA4 : simpleIterContractionFactor zero_le_one
      (periodicBoundaryFunctional zero_le_one) A L 1 1 < 1 :=
    lt_of_le_of_lt hq_half (by norm_num)
  have hx0_D' : TrajectoryInDomain D' (0 : TrajSpace 2 1) := by
    rw [trajectoryInDomain_iff]
    intro t
    simp [D']
  have hx0_D : TrajectoryInDomain D (0 : TrajSpace 2 1) :=
    hx0_D'.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  have hA3 : ∀ x : TrajSpace 2 1, TrajectoryInDomain D' x →
      TrajectoryInDomain D' (picardBoundaryOperator zero_le_one
        (periodicBoundaryFunctional zero_le_one) A witnessG witnessU 0 x) := by
    intro x hx
    have hx_D : TrajectoryInDomain D x :=
      hx.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
    have hint := hA2_jac.integrableOn_add_control zero_le_one Set.Subset.rfl hx_D hu_adm
    have hF_eq : picardBoundaryOperator zero_le_one (periodicBoundaryFunctional zero_le_one)
        A witnessG witnessU 0 x = periodicPicardOperator zero_le_one A witnessG witnessU x := by
      rw [picardBoundaryOperator_def, periodicPicardOperator_def,
        boundaryConstFunctional_periodicBoundaryFunctional_eq zero_le_one witnessG witnessU x
          hasNonresonantPeriod_neg_one_fin2 hint]
    rw [hF_eq]
    have hx_norm : ‖x‖ ≤ 1 := (ContinuousMap.norm_le x zero_le_one).mpr fun t ↦ by
      simpa [D'] using trajectoryInDomain_iff.mp hx t
    have hF0_eq : picardBoundaryOperator zero_le_one (periodicBoundaryFunctional zero_le_one)
        A witnessG witnessU 0 (0 : TrajSpace 2 1) =
          periodicPicardOperator zero_le_one A witnessG witnessU 0 := by
      have hint0 := hA2_jac.integrableOn_add_control zero_le_one Set.Subset.rfl hx0_D hu_adm
      rw [picardBoundaryOperator_def, periodicPicardOperator_def,
        boundaryConstFunctional_periodicBoundaryFunctional_eq zero_le_one witnessG witnessU 0
          hasNonresonantPeriod_neg_one_fin2 hint0]
    have hF0_norm : ‖periodicPicardOperator zero_le_one A witnessG witnessU 0‖ ≤ 10 * witnessC := by
      have hg_cont0 : ContinuousOn witnessG (Set.range (0 : TrajSpace 2 1)) :=
        hA2_jac.continuousOn_nonlinearity.mono fun _ ⟨t, ht⟩ ↦
          ht ▸ trajectoryInDomain_iff.mp hx0_D t
      have hP0 := norm_periodicDefectOperator_le_newtonBoundRho0 (x := (0 : TrajSpace 2 1))
        zero_le_one hasNonresonantPeriod_neg_one_fin2 hA2_exp hg_cont0 hu_adm
      rw [periodicDefectOperator_def, sub_zero] at hP0
      exact hP0.trans hrho0_le
    have hdiff := norm_picardBoundaryOperator_sub_le zero_le_one
      (periodicBoundaryFunctional zero_le_one) 0
      ((det_boundaryMatrix_periodicBoundaryFunctional_ne_zero_iff zero_le_one A).mpr
        hasNonresonantPeriod_neg_one_fin2)
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
      (convex_closedBall (0 : StateVec 2) 1) hA2_exp hA2_jac hu_adm hx hx0_D'
    rw [hF_eq, hF0_eq, sub_zero] at hdiff
    have htri : ‖periodicPicardOperator zero_le_one A witnessG witnessU x‖ ≤
        ‖periodicPicardOperator zero_le_one A witnessG witnessU x -
          periodicPicardOperator zero_le_one A witnessG witnessU 0‖ +
        ‖periodicPicardOperator zero_le_one A witnessG witnessU 0‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (periodicPicardOperator zero_le_one A witnessG witnessU x -
          periodicPicardOperator zero_le_one A witnessG witnessU 0)
        (periodicPicardOperator zero_le_one A witnessG witnessU 0)
    have hq_nn : 0 ≤ simpleIterContractionFactor zero_le_one
        (periodicBoundaryFunctional zero_le_one) A L 1 1 :=
      simpleIterContractionFactor_nonneg zero_le_one _ A (by positivity) le_rfl zero_lt_one
    have hq_x : simpleIterContractionFactor zero_le_one
        (periodicBoundaryFunctional zero_le_one) A L 1 1 * ‖x‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hx_norm hq_nn).trans (by linarith)
    have hF_le : ‖periodicPicardOperator zero_le_one A witnessG witnessU x‖ ≤ 1 := by
      dsimp only [witnessC] at hF0_norm
      calc ‖periodicPicardOperator zero_le_one A witnessG witnessU x‖
          ≤ ‖periodicPicardOperator zero_le_one A witnessG witnessU x -
              periodicPicardOperator zero_le_one A witnessG witnessU 0‖ +
            ‖periodicPicardOperator zero_le_one A witnessG witnessU 0‖ := htri
        _ ≤ simpleIterContractionFactor zero_le_one
              (periodicBoundaryFunctional zero_le_one) A L 1 1 * ‖x‖ + 10 * (1 / 100000) :=
            add_le_add hdiff hF0_norm
        _ ≤ 1 / 2 + 10 * (1 / 100000) := by linarith [hq_x]
        _ ≤ 1 := by norm_num
    rw [trajectoryInDomain_iff]
    intro t
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm _ t).trans hF_le
  refine ⟨A, D, D', witnessG, witnessG', fun _ ↦ witnessB, witnessU, 1, 1, L, Hbar, 1, 0,
    hA_ne, by positivity, by positivity, zero_lt_one,
    hcoupling, hu_discont, hu_norm_pos,
    Metric.isOpen_ball, Metric.closedBall_subset_ball (by norm_num),
    Metric.isClosed_closedBall, convex_closedBall 0 1,
    hasNonresonantPeriod_neg_one_fin2, hA2_exp, hA2_jac, hA6, hA5, hu_adm,
    hx0_D', hx0_D, ?_, hrho2_pos, hh_pos, hh_lt, hr₀_le, hA3, hA4⟩
  intro x hx
  rw [Set.mem_ofPred_eq, trajectoryInDomain_iff]
  intro t
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖x t‖ ≤ ‖x‖ := ContinuousMap.norm_coe_le_norm x t
    _ ≤ 1 := hx
    _ < 2 := by norm_num

end Papers.arxiv_2401_00310
