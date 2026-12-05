module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02635.ExampleHelpers

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexamples for Unguarded Stationary-Iterate Behavior

Explicit 2D nonconvex composite optimization counterexample satisfying all standing assumptions
and trajectory update rules, demonstrating that because the algorithm omits a stopping test when
`r(x^k) = 0`, an initial or intermediate stationary iterate drives `\overline r_k` and `μ_k`
to `0` and stalls at a non-stationary point.

## Main declarations

- `erratum1Psi`, `erratum1Problem`, `erratum1Params`, `erratum1Run`, `erratum1Set`.
- `erratum1_assumptionGeneral`, `erratum1_admissible`, `erratum1_follows`,
  `erratum1_not_isStationary_one`.
- `erratum1_remark2_pred_not_pos`, `erratum1_lemma3b_false`, `erratum1_lemma4b_false`,
  `erratum1_lemma7_no_min`, `erratum1_lemma7_unboundedBelow`,
  `erratum1_theorem11_liminf_ne_zero`, `erratum1_sec4_unifCont_cluster_not_stationary`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `Algorithm 1`, `Remark 2`, `Lemma 3(b)`, `Lemma 4(b)`,
  `Lemma 7`, `Theorem 11`, and the Section 4 unnumbered theorem: `erratum1_*`.

## Formalization Notes

Documents and disproves the unguarded statements under Erratum 1 in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_02635

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section Erratum1Counterexamples

/-- Smooth nonconvex outer potential for `erratum1Problem`. -/
noncomputable def erratum1Psi (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (y 0 ^ 2 - 9) ^ 2 / 36 + y 1 ^ 4 - (11 / 6) * y 1 ^ 3 - (1 / 2) * y 1 ^ 2

/-- 2D nonconvex smooth composite problem (`φ = 0`, `A = I`, `b = 0`) witnessing stationary-start
stalling at a non-stationary iterate. -/
noncomputable def erratum1Problem : CompositeProblem 2 2 :=
  mkProblemId erratum1Psi (fun _ ↦ 0)

/-- Admissible parameters for `erratum1Problem`. -/
noncomputable def erratum1Params : AlgorithmParams where
  c1 := 1 / 4
  c2 := 1 / 2
  sigma1 := 1 / 2
  sigma2 := 2
  eta := 1 / 2
  theta := 19 / 20
  alpha := 1 / 2
  a := 1
  nuMin := 1
  nu0 := 1
  nuBar := 1
  delta := 1 / 2
  tau := 1 / 2
  pMin := 1 / 8
  kappa := 2

/-- Trajectory starting at stationary `x^0 = (0,0)`, jumping to `(2,1)` at `k = 1`, and stalling
at `(2,1)` with `pred_k = 0` for all `k ≥ 1`. -/
noncomputable def erratum1Run : AlgorithmRun 2 2 where
  x k := if k = 0 then mkR2 0 0 else mkR2 2 1
  xHat k := if k = 0 then mkR2 2 1 else mkR2 (16 / 3) (7 / 27)
  nu k := if k = 0 then 1 else 2 ^ (k - 1)
  rBar _ := 0
  mu _ := 0

private lemma erratum1Psi_contDiff : ContDiff ℝ 2 erratum1Psi := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦
    ((EuclideanSpace.proj (0 : Fin 2) y) ^ 2 - 9) ^ 2 / 36 +
      (EuclideanSpace.proj (1 : Fin 2) y) ^ 4 -
      (11 / 6) * (EuclideanSpace.proj (1 : Fin 2) y) ^ 3 -
      (1 / 2) * (EuclideanSpace.proj (1 : Fin 2) y) ^ 2
  fun_prop

/-- Standing assumption verification for `erratum1Problem`. -/
theorem erratum1_assumptionGeneral : AssumptionGeneral erratum1Problem Set.univ :=
  assumptionGeneral_mkProblemId_zero erratum1Psi erratum1Psi_contDiff
    erratum1Psi_contDiff.continuous (-3) fun y ↦ by
    have h0 : 0 ≤ (y 0 ^ 2 - 9) ^ 2 / 36 := by positivity
    have h1 : -3 ≤ y 1 ^ 4 - (11 / 6) * y 1 ^ 3 - (1 / 2) * y 1 ^ 2 := by
      have hid : y 1 ^ 4 - (11 / 6) * y 1 ^ 3 - (1 / 2) * y 1 ^ 2 + 3 =
          (y 1 ^ 2 - (11 / 12) * y 1 - 1) ^ 2 + (95 / 144) * (y 1 - 132 / 95) ^ 2 + 69 / 95 := by
        ring
      have hpos : 0 ≤ (y 1 ^ 2 - (11 / 12) * y 1 - 1) ^ 2 +
          (95 / 144) * (y 1 - 132 / 95) ^ 2 + 69 / 95 := by positivity
      linarith
    dsimp only [erratum1Psi]; linarith

/-- Parameter admissibility verification for `erratum1Params`. -/
theorem erratum1_admissible : erratum1Params.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> dsimp only [erratum1Params] <;> norm_num

private lemma erratum1Psi_gradient (y : EuclideanSpace ℝ (Fin 2)) :
    gradient erratum1Psi y =
      mkR2 (y 0 * (y 0 ^ 2 - 9) / 9) (4 * y 1 ^ 3 - (11 / 2) * y 1 ^ 2 - y 1) := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) y
  have h1 := hasFDerivAt_coord (1 : Fin 2) y
  have hf := ((((((h0.pow 2).sub_const 9).pow 2).const_mul (1 / 36 : ℝ)).fun_add
    (h1.pow 4)).fun_sub ((h1.pow 3).const_mul (11 / 6))).fun_sub ((h1.pow 2).const_mul (1 / 2))
  refine hasGradientAt_R2 (hf.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only [erratum1Psi]; ring)) fun v ↦ ?_
  simp only [add_apply, sub_apply,
    smul_apply, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma erratum1_hessPsiMat (y : EuclideanSpace ℝ (Fin 2)) :
    erratum1Problem.hessPsiMat y =
      Matrix.diagonal ![(3 * y 0 ^ 2 - 9) / 9, 12 * y 1 ^ 2 - 11 * y 1 - 1] := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) y
  have h1 := hasFDerivAt_coord (1 : Fin 2) y
  have hg0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (z 0 ^ 2 - 9) / 9)
      (((3 * y 0 ^ 2 - 9) / 9) • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
    have hm := ((h0.fun_mul ((h0.pow 2).sub_const 9)).const_mul (1 / 9 : ℝ))
    refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  have hg1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        4 * z 1 ^ 3 - (11 / 2) * z 1 ^ 2 - z 1)
      ((12 * y 1 ^ 2 - 11 * y 1 - 1) • (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
    have hf1 := (((h1.pow 3).const_mul 4).fun_sub ((h1.pow 2).const_mul (11 / 2))).fun_sub h1
    refine hf1.congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![(3 * y 0 ^ 2 - 9) / 9, 12 * y 1 ^ 2 - 11 * y 1 - 1]
  have hM0 : ∀ v : EuclideanSpace ℝ (Fin 2),
      (((3 * y 0 ^ 2 - 9) / 9) • (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v = M 0 0 * v 0 + M 0 1 * v 1 := fun v ↦ by
    simp only [M, smul_apply, PiLp.proj_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, zero_mul, add_zero]
  have hM1 : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((12 * y 1 ^ 2 - 11 * y 1 - 1) • (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v = M 1 0 * v 0 + M 1 1 * v 1 := fun v ↦ by
    simp only [M, smul_apply, PiLp.proj_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_add]
  dsimp only [erratum1Problem]
  exact mkProblemId_hessPsiMat_of_hasFDerivAt erratum1Psi (fun _ ↦ 0)
    (hasFDerivAt_gradR2 erratum1Psi_gradient hg0 hg1 M hM0 hM1)

private lemma erratum1_gradF (x : EuclideanSpace ℝ (Fin 2)) :
    erratum1Problem.gradF x =
      mkR2 (x 0 * (x 0 ^ 2 - 9) / 9) (4 * x 1 ^ 3 - (11 / 2) * x 1 ^ 2 - x 1) := by
  dsimp only [erratum1Problem]
  rw [mkProblemId_gradF erratum1_assumptionGeneral, mkProblemId_gradPsi_eq, erratum1Psi_gradient]

private lemma erratum1_hessFMat (x : EuclideanSpace ℝ (Fin 2)) :
    erratum1Problem.hessFMat x =
      Matrix.diagonal ![(3 * x 0 ^ 2 - 9) / 9, 12 * x 1 ^ 2 - 11 * x 1 - 1] := by
  rw [show erratum1Problem.hessFMat x = (mkProblemId erratum1Psi (fun _ ↦ 0)).hessFMat x from rfl,
    mkProblemId_hessFMat erratum1_assumptionGeneral]
  exact erratum1_hessPsiMat x

private lemma erratum1_proxRes_0 : erratum1Problem.proxRes (mkR2 0 0) = 0 := by
  have hpr : erratum1Problem.proxRes (mkR2 0 0) = erratum1Problem.gradF (mkR2 0 0) := by
    dsimp only [erratum1Problem]; exact mkProblemId_proxRes_zero erratum1_assumptionGeneral _
  rw [hpr, erratum1_gradF]
  exact extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])

private lemma erratum1_proxRes_2_1 :
    erratum1Problem.proxRes (mkR2 2 1) = mkR2 (-10 / 9) (-5 / 2) := by
  have hpr : erratum1Problem.proxRes (mkR2 2 1) = erratum1Problem.gradF (mkR2 2 1) := by
    dsimp only [erratum1Problem]; exact mkProblemId_proxRes_zero erratum1_assumptionGeneral _
  rw [hpr, erratum1_gradF]
  exact extR2 (by simp [mkR2_apply_0]; norm_num) (by simp [mkR2_apply_1]; norm_num)

private lemma erratum1_norm_proxRes_2_1_sq :
    ‖erratum1Problem.proxRes (mkR2 2 1)‖ ^ 2 = 2425 / 324 := by
  rw [erratum1_proxRes_2_1, norm_mkR2_sq]; norm_num

private lemma erratum1_regG_0 : erratum1Problem.regG erratum1Params.a 0 (mkR2 0 0) = 0 := by
  have haff : erratum1Problem.affineMap (mkR2 0 0) = mkR2 0 0 := by
    dsimp only [erratum1Problem]; exact mkProblemId_affineMap erratum1Psi (fun _ ↦ 0) _
  rw [CompositeProblem.regG_def, CompositeProblem.regH_def, erratum1_hessFMat,
    CompositeProblem.regLambda_def, haff, erratum1_hessPsiMat, minEigenvalue_diag2]
  have hmin : min ((3 * (mkR2 0 0 0) ^ 2 - 9) / 9) (12 * (mkR2 0 0 1) ^ 2 - 11 * (mkR2 0 0 1) - 1) =
      -1 := by simp [mkR2_apply_0, mkR2_apply_1]
  rw [hmin]
  have hA : erratum1Problem.A = 1 := by
    dsimp only [erratum1Problem]; exact mkProblemId_A erratum1Psi (fun _ ↦ 0)
  dsimp only [erratum1Params]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hA, mkR2_apply_0, mkR2_apply_1]

private lemma erratum1_regG_2_1 :
    erratum1Problem.regG erratum1Params.a 0 (mkR2 2 1) = Matrix.diagonal ![1 / 3, 0] := by
  have haff : erratum1Problem.affineMap (mkR2 2 1) = mkR2 2 1 := by
    dsimp only [erratum1Problem]; exact mkProblemId_affineMap erratum1Psi (fun _ ↦ 0) _
  rw [CompositeProblem.regG_def, CompositeProblem.regH_def, erratum1_hessFMat,
    CompositeProblem.regLambda_def, haff, erratum1_hessPsiMat, minEigenvalue_diag2]
  have hmin : min ((3 * (mkR2 2 1 0) ^ 2 - 9) / 9) (12 * (mkR2 2 1 1) ^ 2 - 11 * (mkR2 2 1 1) - 1) =
      0 := by simp [mkR2_apply_0, mkR2_apply_1]; norm_num
  rw [hmin]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkR2_apply_0, mkR2_apply_1] <;> norm_num

private lemma erratum1_step_zero_highlySuccessful :
    IsHighlySuccessful erratum1Problem erratum1Params erratum1Run 0 := by
  have hx : erratum1Run.x 0 = mkR2 0 0 := rfl
  have hxHat : erratum1Run.xHat 0 = mkR2 2 1 := rfl
  have hpred : erratum1Problem.pred (mkR2 0 0) (mkR2 2 1) = 5 / 2 := by
    have hpr : erratum1Problem.pred (mkR2 0 0) (mkR2 2 1) =
        -(⟪erratum1Problem.gradF (mkR2 0 0), mkR2 2 1 - mkR2 0 0⟫_ℝ +
          (1 / 2 : ℝ) * ⟪mkR2 2 1 - mkR2 0 0,
            (erratum1Problem.hessFMat (mkR2 0 0)).toEuclideanLin (mkR2 2 1 - mkR2 0 0)⟫_ℝ) := by
      dsimp only [erratum1Problem]; exact mkProblemId_pred_zero erratum1Psi _ _
    rw [hpr, erratum1_gradF, erratum1_hessFMat]
    have hhess : (Matrix.diagonal ![(3 * mkR2 0 0 0 ^ 2 - 9) / 9,
        12 * mkR2 0 0 1 ^ 2 - 11 * mkR2 0 0 1 - 1]).toEuclideanLin (mkR2 2 1 - mkR2 0 0) =
        mkR2 (-2) (-1) := by
      rw [diag2_toEuclideanLin]
      exact extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
    rw [inner_R2, inner_R2, hhess]; simp [mkR2_apply_0, mkR2_apply_1]; norm_num
  have hared : erratum1Problem.ared (mkR2 0 0) (mkR2 2 1) = 26 / 9 := by
    have har : erratum1Problem.ared (mkR2 0 0) (mkR2 2 1) =
        erratum1Psi (mkR2 0 0) - erratum1Psi (mkR2 2 1) := by
      dsimp only [erratum1Problem]; exact mkProblemId_ared_zero erratum1Psi _ _
    rw [har]; simp [erratum1Psi, mkR2_apply_0, mkR2_apply_1]; norm_num
  have hrho : erratum1Problem.rho (mkR2 0 0) (mkR2 2 1) = 52 / 45 := by
    rw [CompositeProblem.rho_def, hared, hpred]; norm_num
  rw [isHighlySuccessful_def, isUnsuccessful_iff, not_or, hx, hxHat, hpred, hrho]
  refine ⟨⟨not_le.mpr ?_, not_le.mpr ?_⟩, ?_⟩
  · have hkappa : erratum1Params.kappa ≠ 0 := by dsimp only [erratum1Params]; norm_num
    rw [erratum1_proxRes_0, norm_zero, Real.zero_rpow hkappa, min_self, mul_zero]; norm_num
  · dsimp only [erratum1Params]; norm_num
  · dsimp only [erratum1Params]; norm_num

private lemma erratum1_pred_succ_eq_zero (k : ℕ) :
    erratum1Problem.pred (erratum1Run.x (k + 1)) (erratum1Run.xHat (k + 1)) = 0 := by
  have hx : erratum1Run.x (k + 1) = mkR2 2 1 := by simp [erratum1Run]
  have hxHat : erratum1Run.xHat (k + 1) = mkR2 (16 / 3) (7 / 27) := by simp [erratum1Run]
  have hpr : erratum1Problem.pred (mkR2 2 1) (mkR2 (16 / 3) (7 / 27)) =
      -(⟪erratum1Problem.gradF (mkR2 2 1), mkR2 (16 / 3) (7 / 27) - mkR2 2 1⟫_ℝ +
        (1 / 2 : ℝ) * ⟪mkR2 (16 / 3) (7 / 27) - mkR2 2 1,
          (erratum1Problem.hessFMat (mkR2 2 1)).toEuclideanLin
            (mkR2 (16 / 3) (7 / 27) - mkR2 2 1)⟫_ℝ) := by
    dsimp only [erratum1Problem]; exact mkProblemId_pred_zero erratum1Psi _ _
  rw [hx, hxHat, hpr, erratum1_gradF, erratum1_hessFMat]
  have hhess : (Matrix.diagonal ![(3 * mkR2 2 1 0 ^ 2 - 9) / 9,
      12 * mkR2 2 1 1 ^ 2 - 11 * mkR2 2 1 1 - 1]).toEuclideanLin
      (mkR2 (16 / 3) (7 / 27) - mkR2 2 1) = mkR2 (10 / 9) 0 := by
    rw [diag2_toEuclideanLin]
    exact extR2 (by simp [mkR2_apply_0]; norm_num) (by simp [mkR2_apply_1]; norm_num)
  rw [inner_R2, inner_R2, hhess]; simp [mkR2_apply_0, mkR2_apply_1]; norm_num

private lemma erratum1_step_succ_unsuccessful (k : ℕ) :
    IsUnsuccessful erratum1Problem erratum1Params erratum1Run (k + 1) := by
  rw [isUnsuccessful_iff]; left
  rw [erratum1_pred_succ_eq_zero k]
  exact pred_safeguard_nonneg _ _ erratum1_admissible _ _

/-- Trajectory compliance verification for `erratum1Run`. -/
theorem erratum1_follows : erratum1Run.Follows erratum1Problem erratum1Params where
  x0_mem_domPhi := by dsimp only [erratum1Problem]; rw [mkProblemId_domPhi]; exact Set.mem_univ _
  nu0_eq := rfl
  rBar0_eq := by
    change 0 = ‖erratum1Problem.proxRes (mkR2 0 0)‖
    rw [erratum1_proxRes_0, norm_zero]
  mu0_eq := by dsimp only [erratum1Run, erratum1Params]; simp
  inexact_step k := by
    have hin_iff : erratum1Problem.InexactCriterion erratum1Params.alpha erratum1Params.theta
        erratum1Params.a erratum1Params.tau (erratum1Run.mu k) (erratum1Run.x k)
        (erratum1Run.xHat k) ↔
        ‖erratum1Problem.gradF (erratum1Run.x k) +
            (erratum1Problem.regG erratum1Params.a (erratum1Run.mu k)
              (erratum1Run.x k)).toEuclideanLin (erratum1Run.xHat k - erratum1Run.x k)‖ ≤
          erratum1Params.theta * min ‖erratum1Problem.gradF (erratum1Run.x k)‖
            (‖erratum1Problem.gradF (erratum1Run.x k)‖ ^ (1 + erratum1Params.tau)) ∧
        ⟪erratum1Problem.gradF (erratum1Run.x k), erratum1Run.xHat k - erratum1Run.x k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪erratum1Run.xHat k - erratum1Run.x k,
            (erratum1Problem.regG erratum1Params.a (erratum1Run.mu k)
              (erratum1Run.x k)).toEuclideanLin (erratum1Run.xHat k - erratum1Run.x k)⟫_ℝ +
          (erratum1Params.alpha * erratum1Run.mu k / 2) *
            ‖erratum1Run.xHat k - erratum1Run.x k‖ ^ 2 ≤ 0 := by
      dsimp only [erratum1Problem]
      exact mkProblemId_inexactCriterion_zero_iff erratum1_assumptionGeneral _ _ _ _ _ _ _
    rw [hin_iff]
    cases k with
    | zero =>
      have hx : erratum1Run.x 0 = mkR2 0 0 := rfl
      have hxHat : erratum1Run.xHat 0 = mkR2 2 1 := rfl
      have hmu : erratum1Run.mu 0 = 0 := rfl
      have hm0 : mkR2 0 0 = 0 := extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
      rw [hx, hxHat, hmu, erratum1_regG_0, erratum1_gradF]
      simp [hm0]
      dsimp only [erratum1Params]; norm_num
    | succ m =>
      have hx : erratum1Run.x (m + 1) = mkR2 2 1 := by simp [erratum1Run]
      have hxHat : erratum1Run.xHat (m + 1) = mkR2 (16 / 3) (7 / 27) := by simp [erratum1Run]
      have hmu : erratum1Run.mu (m + 1) = 0 := rfl
      rw [hx, hxHat, hmu, erratum1_regG_2_1, erratum1_gradF]
      have hgd : (Matrix.diagonal ![1 / 3, (0 : ℝ)]).toEuclideanLin
          (mkR2 (16 / 3) (7 / 27) - mkR2 2 1) = mkR2 (10 / 9) 0 := by
        rw [diag2_toEuclideanLin]
        exact extR2 (by simp [mkR2_apply_0]; norm_num) (by simp [mkR2_apply_1])
      have hgrad_val : mkR2 (mkR2 2 1 0 * (mkR2 2 1 0 ^ 2 - 9) / 9)
          (4 * mkR2 2 1 1 ^ 3 - 11 / 2 * mkR2 2 1 1 ^ 2 - mkR2 2 1 1) =
          mkR2 (-10 / 9) (-5 / 2) :=
        extR2 (by simp [mkR2_apply_0]; norm_num) (by simp [mkR2_apply_1]; norm_num)
      rw [hgd, hgrad_val]
      have hsum : mkR2 (-10 / 9) (-5 / 2) + mkR2 (10 / 9) 0 = mkR2 0 (-5 / 2) :=
        extR2 (by simp [PiLp.add_apply, mkR2_apply_0]; norm_num)
          (by simp [PiLp.add_apply, mkR2_apply_1])
      have hr_sq : ‖mkR2 (-10 / 9) (-5 / 2)‖ ^ 2 = 2425 / 324 := by rw [norm_mkR2_sq]; norm_num
      have hr_ge1 : 1 ≤ ‖mkR2 (-10 / 9) (-5 / 2)‖ := by
        nlinarith [hr_sq, norm_nonneg (mkR2 (-10 / 9) (-5 / 2))]
      have hmin : min ‖mkR2 (-10 / 9) (-5 / 2)‖
          (‖mkR2 (-10 / 9) (-5 / 2)‖ ^ (1 + erratum1Params.tau)) =
          ‖mkR2 (-10 / 9) (-5 / 2)‖ :=
        min_eq_left (by
          have htau : (1 : ℝ) ≤ 1 + erratum1Params.tau := by
            dsimp only [erratum1Params]; norm_num
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr_ge1 htau)
      refine ⟨?_, ?_⟩
      · rw [hsum, hmin]
        have hLHS : ‖mkR2 0 (-5 / 2)‖ ^ 2 = 25 / 4 := by rw [norm_mkR2_sq]; norm_num
        have hRHS : (erratum1Params.theta * ‖mkR2 (-10 / 9) (-5 / 2)‖) ^ 2 =
            (19 / 20 : ℝ) ^ 2 * (2425 / 324) := by
          rw [mul_pow, hr_sq]; dsimp only [erratum1Params]
        have hsq_le : ‖mkR2 0 (-5 / 2)‖ ^ 2 ≤
            (erratum1Params.theta * ‖mkR2 (-10 / 9) (-5 / 2)‖) ^ 2 := by
          rw [hLHS, hRHS]; norm_num
        exact le_of_sq_le_sq hsq_le (mul_nonneg erratum1_admissible.theta_pos.le (norm_nonneg _))
      · rw [inner_R2, inner_R2]; simp [mkR2_apply_0, mkR2_apply_1]; norm_num
  x_succ_of_unsuccessful k h := by
    cases k with
    | zero => exact absurd h erratum1_step_zero_highlySuccessful.1
    | succ m => simp [erratum1Run]
  x_succ_of_not_unsuccessful k h := by
    cases k with
    | zero => rfl
    | succ m => exact absurd (erratum1_step_succ_unsuccessful m) h
  nu_succ_of_unsuccessful k h := by
    cases k with
    | zero => exact absurd h erratum1_step_zero_highlySuccessful.1
    | succ m =>
      simp only [erratum1Run, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      dsimp only [erratum1Params]; rw [pow_succ']
  nu_succ_of_successful k _ hle := by
    cases k with
    | zero => exact absurd erratum1_step_zero_highlySuccessful.2 (not_lt_of_ge hle)
    | succ m => exact absurd (erratum1_step_succ_unsuccessful m) (by assumption)
  nu_succ_of_highlySuccessful k h := by
    cases k with
    | zero => simp [erratum1Run, erratum1Params]
    | succ m => exact absurd (erratum1_step_succ_unsuccessful m) h.1
  rBar_succ_of_le k hle := by
    exfalso
    have hx : erratum1Run.x (k + 1) = mkR2 2 1 := by simp [erratum1Run]
    have hr : erratum1Run.rBar k = 0 := rfl
    rw [hx, hr, mul_zero] at hle
    have h0 : ‖erratum1Problem.proxRes (mkR2 2 1)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hsq := erratum1_norm_proxRes_2_1_sq
    rw [h0, zero_pow two_ne_zero] at hsq; norm_num at hsq
  rBar_succ_of_gt _ _ := rfl
  mu_succ k := by simp [erratum1Run, erratum1Params]

/-- Iterate `x^1 = (2, 1)` of `erratum1Run` is not stationary. -/
theorem erratum1_not_isStationary_one : ¬ erratum1Problem.IsStationary (erratum1Run.x 1) := by
  rw [erratum1Problem.isStationary_iff_proxRes_eq_zero erratum1_assumptionGeneral]
  have hx : erratum1Run.x 1 = mkR2 2 1 := rfl
  rw [hx, erratum1_proxRes_2_1]
  intro h
  have h0 : (mkR2 (-10 / 9) (-5 / 2) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by rw [h]; rfl
  rw [mkR2_apply_0] at h0; norm_num at h0

/-- Predicted reduction fails strict positivity at non-stationary iterate `x^1 = (2, 1)`. -/
theorem erratum1_remark2_pred_not_pos :
    ¬ (0 < erratum1Problem.pred (erratum1Run.x 1) (erratum1Run.xHat 1)) := by
  rw [erratum1_pred_succ_eq_zero 0]; exact lt_irrefl 0

/-- Strict residual lower bound `η \overline r_0 < ‖r(x^0)‖` fails when `r(x^0) = 0`. -/
theorem erratum1_lemma3b_false :
    ¬ (erratum1Params.eta * erratum1Run.rBar 0 < ‖erratum1Problem.proxRes (erratum1Run.x 0)‖) := by
  have hx : erratum1Run.x 0 = mkR2 0 0 := rfl
  have hr : erratum1Run.rBar 0 = 0 := rfl
  rw [hx, hr, erratum1_proxRes_0, norm_zero, mul_zero]; exact lt_irrefl 0

/-- Unsuccessful step `k = 1` does not satisfy strict regularization growth `μ_1 < μ_2`. -/
theorem erratum1_lemma4b_false :
    IsUnsuccessful erratum1Problem erratum1Params erratum1Run 1 ∧
      ¬ (erratum1Run.mu 1 < erratum1Run.mu 2) :=
  ⟨erratum1_step_succ_unsuccessful 0, by simp [erratum1Run]⟩

private lemma erratum1_regSubproblemObj_one (z : EuclideanSpace ℝ (Fin 2)) :
    erratum1Problem.regSubproblemObj erratum1Params.a (erratum1Run.mu 1)
        (erratum1Run.x 1) z =
      ((erratum1Psi (mkR2 2 1) + (-10 / 9) * (z 0 - 2) + (-5 / 2) * (z 1 - 1) +
        (1 / 6) * (z 0 - 2) ^ 2 : ℝ) : EReal) := by
  have hx : erratum1Run.x 1 = mkR2 2 1 := rfl
  have hmu : erratum1Run.mu 1 = 0 := rfl
  have haff : erratum1Problem.affineMap (mkR2 2 1) = mkR2 2 1 := by
    dsimp only [erratum1Problem]; exact mkProblemId_affineMap erratum1Psi (fun _ ↦ 0) _
  have hpsi : erratum1Problem.ψ (mkR2 2 1) = (erratum1Psi (mkR2 2 1) : EReal) := by
    dsimp only [erratum1Problem]; exact mkProblemId_psi erratum1Psi (fun _ ↦ 0) _
  have hphi : erratum1Problem.φ z = ((0 : ℝ) : EReal) := by
    dsimp only [erratum1Problem]; exact mkProblemId_phi erratum1Psi (fun _ ↦ 0) z
  rw [CompositeProblem.regSubproblemObj_def, hx, hmu, erratum1_regG_2_1, erratum1_gradF,
    CompositeProblem.f_def, haff, hpsi, hphi, diag2_toEuclideanLin, EReal.coe_zero, add_zero,
    ← EReal.coe_add, inner_R2, inner_R2]
  apply congrArg ((↑) : ℝ → EReal)
  simp only [PiLp.sub_apply, mkR2_apply_0, mkR2_apply_1]; ring

/-- At non-stationary `x^1 = (2, 1)`, the regularized subproblem at `k = 1` is unbounded below. -/
theorem erratum1_lemma7_unboundedBelow :
    ∀ M : ℝ, ∃ y : EuclideanSpace ℝ (Fin 2),
      erratum1Problem.regSubproblemObj erratum1Params.a (erratum1Run.mu 1)
        (erratum1Run.x 1) y < (M : EReal) := by
  intro M
  set t : ℝ := max 1 (|M| + |erratum1Psi (mkR2 2 1)| + 1)
  refine ⟨mkR2 2 (1 + t), ?_⟩
  rw [erratum1_regSubproblemObj_one, EReal.coe_lt_coe_iff]
  simp only [mkR2_apply_0, mkR2_apply_1, sub_self, mul_zero, zero_pow two_ne_zero, add_zero,
    add_sub_cancel_left]
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
  have ht : |M| + |erratum1Psi (mkR2 2 1)| + 1 ≤ t := le_max_right _ _
  linarith [le_abs_self (erratum1Psi (mkR2 2 1)), neg_abs_le M]

/-- The regularized subproblem at non-stationary `x^1 = (2, 1)` admits no global minimizer. -/
theorem erratum1_lemma7_no_min :
    ¬ ∃ y : EuclideanSpace ℝ (Fin 2),
      IsMinOn (erratum1Problem.regSubproblemObj erratum1Params.a (erratum1Run.mu 1)
        (erratum1Run.x 1)) Set.univ y := by
  rintro ⟨y, hy⟩
  rcases eq_or_ne (erratum1Problem.regSubproblemObj erratum1Params.a (erratum1Run.mu 1)
      (erratum1Run.x 1) y) ⊤ with htop | hnt
  · obtain ⟨z, hz⟩ := erratum1_lemma7_unboundedBelow 0
    have hle := hy (Set.mem_univ z)
    rw [htop] at hle
    exact not_lt_of_ge hle (hz.trans (EReal.coe_lt_top 0))
  · obtain ⟨z, hz⟩ := erratum1_lemma7_unboundedBelow
      ((erratum1Problem.regSubproblemObj erratum1Params.a (erratum1Run.mu 1)
        (erratum1Run.x 1) y).toReal - 1)
    have hnb : erratum1Problem.regSubproblemObj erratum1Params.a (erratum1Run.mu 1)
        (erratum1Run.x 1) y ≠ ⊥ := by
      rw [erratum1_regSubproblemObj_one]; exact EReal.coe_ne_bot _
    have hcoe := EReal.coe_toReal hnt hnb
    have hle := hy (Set.mem_univ z)
    have hlt := hz.trans (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [hcoe] at hlt
    exact not_lt_of_ge hle hlt

/-- `erratum1Run` satisfies `liminf ‖r(x^k)‖ ≠ 0` despite obeying all update rules. -/
theorem erratum1_theorem11_liminf_ne_zero :
    Filter.liminf (fun k ↦ (‖erratum1Problem.proxRes (erratum1Run.x k)‖ : EReal)) atTop ≠ 0 := by
  have hev : ∀ᶠ k in atTop,
      ((1 : ℝ) : EReal) ≤ (‖erratum1Problem.proxRes (erratum1Run.x k)‖ : EReal) := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ EReal.coe_le_coe_iff.mpr ?_⟩
    have hx : erratum1Run.x k = mkR2 2 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hx]
    nlinarith [erratum1_norm_proxRes_2_1_sq, norm_nonneg (erratum1Problem.proxRes (mkR2 2 1))]
  have hle : ((1 : ℝ) : EReal) ≤
      Filter.liminf (fun k ↦ (‖erratum1Problem.proxRes (erratum1Run.x k)‖ : EReal)) atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev
  intro h0
  rw [h0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  norm_num at hle

/-- Compact two-point trajectory image `{(0,0), (2,1)}` on which `gradF` is uniformly
continuous. -/
noncomputable def erratum1Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {mkR2 0 0, mkR2 2 1}

/-- Although `∇f` is uniformly continuous on the compact range `erratum1Set` containing `{x^k}`,
`‖r(x^k)‖` does not tend to `0` and the limit point `(2, 1)` is not stationary. -/
theorem erratum1_sec4_unifCont_cluster_not_stationary :
    (∀ k, erratum1Run.x k ∈ erratum1Set) ∧
      UniformContinuousOn erratum1Problem.gradF erratum1Set ∧
      ¬ Tendsto (fun k ↦ ‖erratum1Problem.proxRes (erratum1Run.x k)‖) atTop (𝓝 0) ∧
      MapClusterPt (mkR2 2 1) atTop erratum1Run.x ∧
      ¬ erratum1Problem.IsStationary (mkR2 2 1) := by
  refine ⟨fun k ↦ ?_, ?_, ?_, ?_, erratum1_not_isStationary_one⟩
  · cases k with
    | zero => exact Set.mem_insert _ _
    | succ m => exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · have hcomp : IsCompact erratum1Set :=
      ((Set.finite_singleton (mkR2 2 1)).insert (mkR2 0 0)).isCompact
    exact hcomp.uniformContinuousOn_of_continuous
      ((erratum1Problem.continuousOn_gradF_omega erratum1_assumptionGeneral).mono
        (Set.subset_univ _))
  · intro ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    have hbd := hN (N + 1) (Nat.le_succ N)
    have hx : erratum1Run.x (N + 1) = mkR2 2 1 := by simp [erratum1Run]
    rw [hx, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hbd
    have hsq := erratum1_norm_proxRes_2_1_sq
    nlinarith [norm_nonneg (erratum1Problem.proxRes (mkR2 2 1))]
  · refine Filter.Tendsto.mapClusterPt ?_
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm

end Erratum1Counterexamples

end Papers.arxiv_2404_02635

end
