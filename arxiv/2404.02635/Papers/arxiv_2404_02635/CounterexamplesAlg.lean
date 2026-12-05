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
# Counterexamples for Unguarded Index-Set Properties

Explicit 1D composite optimization counterexamples satisfying all standing assumptions and
algorithm update rules, demonstrating that when a trajectory begins at a stationary point
`r(x^0) = 0`, positive indices `k ∈ \mathcal K \setminus \{0\}` need neither follow an accepted
step nor obey `ν_k ≤ \overline ν`, and `liminf ‖r(x^k)‖ = 0` need not imply that `\mathcal K`
is infinite.

## Main declarations

- `algCounterParams`, `algCounter_admissible`: shared admissible algorithm parameters.
- `lemma5Problem`, `lemma5Run`, `lemma5_assumptionGeneral`, `lemma5_follows`,
  `lemma5_counterexample`: 1D counterexample with `1 ∈ \mathcal K \setminus \{0\}`, unsuccessful
  step `0`, and `ν_1 > \overline ν`.
- `lemma6Psi`, `lemma6Problem`, `lemma6Params`, `lemma6T`, `lemma6Run`,
  `lemma6_assumptionGeneral`, `lemma6_admissible`, `lemma6_follows`, `lemma6_counterexample`: 1D
  double-well counterexample with finite `\mathcal K = \{0\}` and `liminf ‖r(x^k)‖ = 0`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `Lemma 5(c)–(d)`: `lemma5_counterexample`.
- `Lemma 6`: `lemma6_counterexample`.

## Formalization Notes

Documents and disproves the unguarded index-set properties under Erratum 1 in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_02635

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section AlgCounterexamples

/-- Baseline admissible algorithm parameters for the 1D index-set counterexamples. -/
noncomputable def algCounterParams : AlgorithmParams where
  c1 := 1 / 4
  c2 := 1 / 2
  sigma1 := 1 / 2
  sigma2 := 2
  eta := 1 / 2
  theta := 1 / 2
  alpha := 1 / 2
  a := 1
  nuMin := 1
  nu0 := 1
  nuBar := 1
  delta := 1 / 2
  tau := 1 / 2
  pMin := 1 / 8
  kappa := 2

/-- Parameter admissibility verification for `algCounterParams`. -/
theorem algCounter_admissible : algCounterParams.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> dsimp only [algCounterParams] <;> norm_num

/-- 1D quadratic composite problem `ψ(y) = y₀² / 2`, `φ = 0` witnessing an unsuccessful step at
`k = 0` with `1 ∈ K \ {0}` and `ν₁ > ν̄`. -/
noncomputable def lemma5Problem : CompositeProblem 1 1 :=
  mkProblemId (fun y ↦ y 0 ^ 2 / 2) (fun _ ↦ 0)

/-- Constant stationary run `x^k = 0` with `ν_k = 2^k` on `lemma5Problem`. -/
noncomputable def lemma5Run : AlgorithmRun 1 1 where
  x _ := 0
  xHat _ := 0
  nu k := 2 ^ k
  rBar _ := 0
  mu _ := 0

private lemma lemma5Psi_contDiff :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2 / 2) := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦
    (EuclideanSpace.proj (0 : Fin 1) y) ^ 2 / 2
  fun_prop

/-- Standing assumption verification for `lemma5Problem`. -/
theorem lemma5_assumptionGeneral : AssumptionGeneral lemma5Problem Set.univ :=
  assumptionGeneral_mkProblemId_zero _ lemma5Psi_contDiff lemma5Psi_contDiff.continuous 0
    fun y ↦ by positivity

private lemma lemma5_gradF (x : EuclideanSpace ℝ (Fin 1)) :
    lemma5Problem.gradF x = mkR1 (x 0) := by
  dsimp only [lemma5Problem]
  rw [mkProblemId_gradF lemma5_assumptionGeneral, mkProblemId_gradPsi_eq]
  have hf := ((hasFDerivAt_coord (0 : Fin 1) x).pow 2).const_mul (1 / 2 : ℝ)
  refine hasGradientAt_R1 (hf.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring))
    fun v ↦ ?_
  simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

private lemma lemma5_proxRes (x : EuclideanSpace ℝ (Fin 1)) :
    lemma5Problem.proxRes x = mkR1 (x 0) := by
  have hpr : lemma5Problem.proxRes x = lemma5Problem.gradF x := by
    dsimp only [lemma5Problem]; exact mkProblemId_proxRes_zero lemma5_assumptionGeneral x
  rw [hpr, lemma5_gradF]

private lemma lemma5_unsuccessful (k : ℕ) :
    IsUnsuccessful lemma5Problem algCounterParams lemma5Run k := by
  rw [isUnsuccessful_iff]; left
  have hpr : lemma5Problem.pred (lemma5Run.x k) (lemma5Run.xHat k) =
      -(⟪lemma5Problem.gradF (lemma5Run.x k), lemma5Run.xHat k - lemma5Run.x k⟫_ℝ +
        (1 / 2 : ℝ) * ⟪lemma5Run.xHat k - lemma5Run.x k,
          (lemma5Problem.hessFMat (lemma5Run.x k)).toEuclideanLin
            (lemma5Run.xHat k - lemma5Run.x k)⟫_ℝ) := by
    dsimp only [lemma5Problem]; exact mkProblemId_pred_zero _ _ _
  rw [hpr]
  simp only [lemma5Run, sub_self, inner_zero_right, map_zero, mul_zero, add_zero, neg_zero]
  exact pred_safeguard_nonneg _ _ algCounter_admissible _ _

/-- Trajectory compliance verification for `lemma5Run`. -/
theorem lemma5_follows : lemma5Run.Follows lemma5Problem algCounterParams where
  x0_mem_domPhi := by dsimp only [lemma5Problem]; rw [mkProblemId_domPhi]; exact Set.mem_univ _
  nu0_eq := by simp [lemma5Run, algCounterParams]
  rBar0_eq := by
    rw [lemma5_proxRes]
    simp [lemma5Run, norm_mkR1]
  mu0_eq := by simp [lemma5Run, algCounterParams]
  inexact_step k := by
    have hin_iff : lemma5Problem.InexactCriterion algCounterParams.alpha algCounterParams.theta
        algCounterParams.a algCounterParams.tau (lemma5Run.mu k) (lemma5Run.x k)
        (lemma5Run.xHat k) ↔
        ‖lemma5Problem.gradF (lemma5Run.x k) +
            (lemma5Problem.regG algCounterParams.a (lemma5Run.mu k) (lemma5Run.x k)).toEuclideanLin
              (lemma5Run.xHat k - lemma5Run.x k)‖ ≤
          algCounterParams.theta * min ‖lemma5Problem.gradF (lemma5Run.x k)‖
            (‖lemma5Problem.gradF (lemma5Run.x k)‖ ^ (1 + algCounterParams.tau)) ∧
        ⟪lemma5Problem.gradF (lemma5Run.x k), lemma5Run.xHat k - lemma5Run.x k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪lemma5Run.xHat k - lemma5Run.x k,
            (lemma5Problem.regG algCounterParams.a (lemma5Run.mu k) (lemma5Run.x k)).toEuclideanLin
              (lemma5Run.xHat k - lemma5Run.x k)⟫_ℝ +
          (algCounterParams.alpha * lemma5Run.mu k / 2) *
            ‖lemma5Run.xHat k - lemma5Run.x k‖ ^ 2 ≤ 0 := by
      dsimp only [lemma5Problem]
      exact mkProblemId_inexactCriterion_zero_iff lemma5_assumptionGeneral _ _ _ _ _ _ _
    rw [hin_iff, lemma5_gradF]
    have h0 : mkR1 ((lemma5Run.x k) 0) = 0 := extR1 (by simp [lemma5Run, mkR1_apply_0])
    rw [h0]
    simp only [lemma5Run, sub_self, map_zero, add_zero, norm_zero, inner_zero_left, mul_zero]
    dsimp only [algCounterParams]
    norm_num
  x_succ_of_unsuccessful _ _ := rfl
  x_succ_of_not_unsuccessful k h := absurd (lemma5_unsuccessful k) h
  nu_succ_of_unsuccessful k _ := by dsimp only [lemma5Run, algCounterParams]; rw [pow_succ']
  nu_succ_of_successful k h _ := absurd (lemma5_unsuccessful k) h
  nu_succ_of_highlySuccessful k h := absurd (lemma5_unsuccessful k) h.1
  rBar_succ_of_le _ _ := by
    rw [lemma5_proxRes]
    simp [lemma5Run, norm_mkR1]
  rBar_succ_of_gt _ _ := rfl
  mu_succ k := by simp [lemma5Run, algCounterParams]

/-- Disproves the unguarded acceptance and boundedness claims for positive indices in
`\mathcal K`. -/
theorem lemma5_counterexample :
    1 ∈ KSet lemma5Problem algCounterParams lemma5Run \ {0} ∧
      IsUnsuccessful lemma5Problem algCounterParams lemma5Run 0 ∧
      algCounterParams.nuBar < lemma5Run.nu 1 := by
  refine ⟨⟨?_, by norm_num⟩, lemma5_unsuccessful 0, by
    dsimp only [algCounterParams, lemma5Run]; norm_num⟩
  rw [succ_mem_KSet_iff, lemma5_proxRes]
  simp [lemma5Run, norm_mkR1]

/-- Smooth 1D double-well outer potential `ψ(y) = (y₀² - 1)² / 4` for `lemma6Problem`. -/
noncomputable def lemma6Psi (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (y 0 ^ 2 - 1) ^ 2 / 4

/-- 1D double-well composite problem `ψ(y) = (y₀² - 1)² / 4`, `φ = 0` witnessing vanishing
residual liminf with finite update index set `K = {0}`. -/
noncomputable def lemma6Problem : CompositeProblem 1 1 :=
  mkProblemId lemma6Psi (fun _ ↦ 0)

/-- Admissible parameters for `lemma6Problem`. -/
noncomputable def lemma6Params : AlgorithmParams :=
  { algCounterParams with tau := 1 }

/-- Quadratically decaying step sequence `(1/8)^(2^(k-1))` for `lemma6Run`. -/
noncomputable def lemma6T (k : ℕ) : ℝ := (1 / 8 : ℝ) ^ (2 ^ (k - 1))

private lemma lemma6T_pos (k : ℕ) : 0 < lemma6T k := by dsimp only [lemma6T]; positivity

private lemma lemma6T_le (k : ℕ) : lemma6T k ≤ 1 / 8 := by
  dsimp only [lemma6T]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow |>.trans_eq (pow_one _)

private lemma lemma6T_succ {k : ℕ} (hk : 1 ≤ k) : lemma6T (k + 1) = lemma6T k ^ 2 := by
  dsimp only [lemma6T]
  have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [Nat.add_sub_cancel, ← pow_mul, ← pow_succ, ← hsub]

/-- Trajectory starting at `x^0 = 0`, stepping to `9/8`, then converging to `1` without re-entering
the residual-reduction index set. -/
noncomputable def lemma6Run : AlgorithmRun 1 1 where
  x k := if k = 0 then mkR1 0 else mkR1 (1 + lemma6T k)
  xHat k := if k = 0 then mkR1 (9 / 8) else mkR1 (1 + lemma6T k ^ 2)
  nu _ := 1
  rBar _ := 0
  mu _ := 0

private lemma lemma6Psi_contDiff : ContDiff ℝ 2 lemma6Psi := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦
    ((EuclideanSpace.proj (0 : Fin 1) y) ^ 2 - 1) ^ 2 / 4
  fun_prop

/-- Standing assumption verification for `lemma6Problem`. -/
theorem lemma6_assumptionGeneral : AssumptionGeneral lemma6Problem Set.univ :=
  assumptionGeneral_mkProblemId_zero lemma6Psi lemma6Psi_contDiff lemma6Psi_contDiff.continuous 0
    fun y ↦ by dsimp only [lemma6Psi]; positivity

/-- Parameter admissibility verification for `lemma6Params`. -/
theorem lemma6_admissible : lemma6Params.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> dsimp only [lemma6Params, algCounterParams] <;> norm_num

private lemma lemma6Psi_gradient (y : EuclideanSpace ℝ (Fin 1)) :
    gradient lemma6Psi y = mkR1 (y 0 * (y 0 ^ 2 - 1)) := by
  have h0 := hasFDerivAt_coord (0 : Fin 1) y
  have hf := (((h0.pow 2).sub_const 1).pow 2).const_mul (1 / 4 : ℝ)
  refine hasGradientAt_R1 (hf.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only [lemma6Psi]; ring)) fun v ↦ ?_
  simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

private lemma lemma6_hessPsiMat (y : EuclideanSpace ℝ (Fin 1)) :
    lemma6Problem.hessPsiMat y = Matrix.diagonal ![3 * y 0 ^ 2 - 1] := by
  have h0 := hasFDerivAt_coord (0 : Fin 1) y
  have hg0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 * (z 0 ^ 2 - 1))
      ((3 * y 0 ^ 2 - 1) • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) y := by
    refine (h0.fun_mul ((h0.pow 2).sub_const 1)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  have hM0 : ∀ v : EuclideanSpace ℝ (Fin 1),
      ((3 * y 0 ^ 2 - 1) • (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) v = (3 * y 0 ^ 2 - 1) * v 0 := fun v ↦ by
    simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
  dsimp only [lemma6Problem]
  exact mkProblemId_hessPsiMat_of_hasFDerivAt lemma6Psi (fun _ ↦ 0)
    (hasFDerivAt_gradR1 lemma6Psi_gradient hg0 (3 * y 0 ^ 2 - 1) hM0)

private lemma lemma6_gradF (x : EuclideanSpace ℝ (Fin 1)) :
    lemma6Problem.gradF x = mkR1 (x 0 * (x 0 ^ 2 - 1)) := by
  dsimp only [lemma6Problem]
  rw [mkProblemId_gradF lemma6_assumptionGeneral, mkProblemId_gradPsi_eq, lemma6Psi_gradient]

private lemma lemma6_proxRes (x : EuclideanSpace ℝ (Fin 1)) :
    lemma6Problem.proxRes x = mkR1 (x 0 * (x 0 ^ 2 - 1)) := by
  have hpr : lemma6Problem.proxRes x = lemma6Problem.gradF x := by
    dsimp only [lemma6Problem]; exact mkProblemId_proxRes_zero lemma6_assumptionGeneral x
  rw [hpr, lemma6_gradF]

private lemma lemma6_hessFMat (x : EuclideanSpace ℝ (Fin 1)) :
    lemma6Problem.hessFMat x = Matrix.diagonal ![3 * x 0 ^ 2 - 1] := by
  rw [show lemma6Problem.hessFMat x = (mkProblemId lemma6Psi (fun _ ↦ 0)).hessFMat x from rfl,
    mkProblemId_hessFMat lemma6_assumptionGeneral]
  exact lemma6_hessPsiMat x

private lemma lemma6_pred (x y : EuclideanSpace ℝ (Fin 1)) :
    lemma6Problem.pred x y =
      -(⟪lemma6Problem.gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, (lemma6Problem.hessFMat x).toEuclideanLin (y - x)⟫_ℝ) := by
  dsimp only [lemma6Problem]; exact mkProblemId_pred_zero lemma6Psi x y

private lemma lemma6_ared (x y : EuclideanSpace ℝ (Fin 1)) :
    lemma6Problem.ared x y = lemma6Psi x - lemma6Psi y := by
  dsimp only [lemma6Problem]; exact mkProblemId_ared_zero lemma6Psi x y

private lemma lemma6_step_zero_successful :
    ¬ IsUnsuccessful lemma6Problem lemma6Params lemma6Run 0 ∧
      lemma6Problem.rho (lemma6Run.x 0) (lemma6Run.xHat 0) ≤ lemma6Params.c2 := by
  have hx : lemma6Run.x 0 = mkR1 0 := rfl
  have hxHat : lemma6Run.xHat 0 = mkR1 (9 / 8) := rfl
  have hpred : lemma6Problem.pred (mkR1 0) (mkR1 (9 / 8)) = 81 / 128 := by
    rw [lemma6_pred, lemma6_gradF, lemma6_hessFMat, diag1_toEuclideanLin, inner_R1, inner_R1]
    simp [mkR1_apply_0]; norm_num
  have hared : lemma6Problem.ared (mkR1 0) (mkR1 (9 / 8)) = 3807 / 16384 := by
    rw [lemma6_ared]; simp [lemma6Psi, mkR1_apply_0]; norm_num
  have hrho : lemma6Problem.rho (mkR1 0) (mkR1 (9 / 8)) = 47 / 128 := by
    rw [CompositeProblem.rho_def, hared, hpred]; norm_num
  rw [hx, hxHat, hrho]
  refine ⟨?_, by dsimp only [lemma6Params, algCounterParams]; norm_num⟩
  rw [isUnsuccessful_iff, not_or, hx, hxHat, hpred, hrho]
  refine ⟨not_le.mpr ?_, by dsimp only [lemma6Params, algCounterParams]; norm_num⟩
  have hr0 : lemma6Problem.proxRes (mkR1 0) = 0 := by
    rw [lemma6_proxRes]
    exact extR1 (by simp [mkR1_apply_0])
  have hkappa : lemma6Params.kappa ≠ 0 := by
    dsimp only [lemma6Params, algCounterParams]; norm_num
  rw [hr0, norm_zero, Real.zero_rpow hkappa, min_self, mul_zero]; norm_num

private lemma lemma6_regG_succ (k : ℕ) :
    lemma6Problem.regG lemma6Params.a 0 (mkR1 (1 + lemma6T (k + 1))) =
      Matrix.diagonal ![3 * (1 + lemma6T (k + 1)) ^ 2 - 1] := by
  have haff : lemma6Problem.affineMap (mkR1 (1 + lemma6T (k + 1))) =
      mkR1 (1 + lemma6T (k + 1)) := by
    dsimp only [lemma6Problem]; exact mkProblemId_affineMap lemma6Psi (fun _ ↦ 0) _
  rw [CompositeProblem.regG_def, CompositeProblem.regH_def, lemma6_hessFMat,
    CompositeProblem.regLambda_def, haff, lemma6_hessPsiMat, minEigenvalue_diag1]
  have hnn : 0 ≤ 3 * (mkR1 (1 + lemma6T (k + 1)) 0) ^ 2 - 1 := by
    rw [mkR1_apply_0]; nlinarith [lemma6T_pos (k + 1)]
  rw [max_eq_left (neg_nonpos.mpr hnn), mul_zero, zero_smul, zero_smul, add_zero, add_zero]; rfl

private lemma lemma6_step_succ_highlySuccessful (k : ℕ) :
    IsHighlySuccessful lemma6Problem lemma6Params lemma6Run (k + 1) := by
  set t := lemma6T (k + 1) with ht_def
  have ht_pos : 0 < t := lemma6T_pos (k + 1)
  have ht_le : t ≤ 1 / 8 := lemma6T_le (k + 1)
  have hx : lemma6Run.x (k + 1) = mkR1 (1 + t) := by simp [lemma6Run, ← ht_def]
  have hxHat : lemma6Run.xHat (k + 1) = mkR1 (1 + t ^ 2) := by simp [lemma6Run, ← ht_def]
  have hpred : lemma6Problem.pred (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) =
      t ^ 2 + 3 / 2 * t ^ 4 - t ^ 5 - 3 / 2 * t ^ 6 := by
    rw [lemma6_pred, lemma6_gradF, lemma6_hessFMat, diag1_toEuclideanLin, inner_R1, inner_R1]
    simp only [PiLp.sub_apply, mkR1_apply_0]; ring
  have hared : lemma6Problem.ared (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) =
      t ^ 2 + t ^ 3 - 3 / 4 * t ^ 4 - t ^ 6 - 1 / 4 * t ^ 8 := by
    rw [lemma6_ared]; simp [lemma6Psi, mkR1_apply_0]; ring
  have ht2 : t ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith
  have ht4 : t ^ 4 ≤ (1 / 8) ^ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
  have ht5 : t ^ 5 ≤ (1 / 8) ^ 3 * t ^ 2 := by
    have : t ^ 3 ≤ (1 / 8) ^ 3 := by nlinarith
    nlinarith [sq_nonneg t]
  have ht6 : t ^ 6 ≤ (1 / 8) ^ 4 * t ^ 2 := by
    have : t ^ 4 ≤ (1 / 8) ^ 4 := by nlinarith
    nlinarith [sq_nonneg t]
  have ht8 : t ^ 8 ≤ (1 / 8) ^ 6 * t ^ 2 := by
    have : t ^ 6 ≤ (1 / 8) ^ 6 := by nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg t]
  have hpred_lb : 1 / 2 * t ^ 2 ≤ lemma6Problem.pred (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) := by
    rw [hpred]; nlinarith [pow_nonneg ht_pos.le 4]
  have hpred_ub : lemma6Problem.pred (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) ≤ 5 / 4 * t ^ 2 := by
    rw [hpred]; nlinarith [pow_nonneg ht_pos.le 5, pow_nonneg ht_pos.le 6]
  have hared_lb : 3 / 4 * t ^ 2 ≤ lemma6Problem.ared (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) := by
    rw [hared]; nlinarith [pow_nonneg ht_pos.le 3]
  have hpred_pos : 0 < lemma6Problem.pred (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) :=
    lt_of_lt_of_le (by positivity) hpred_lb
  have hrho_gt : (1 / 2 : ℝ) < lemma6Problem.rho (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) := by
    rw [CompositeProblem.rho_def, lt_div_iff₀ hpred_pos]; linarith [hpred_ub, hared_lb]
  have hsafe : lemma6Params.pMin * (1 - lemma6Params.theta) * ‖lemma6Run.d (k + 1)‖ *
      min ‖lemma6Problem.proxRes (mkR1 (1 + t))‖
        (‖lemma6Problem.proxRes (mkR1 (1 + t))‖ ^ lemma6Params.kappa) <
      lemma6Problem.pred (mkR1 (1 + t)) (mkR1 (1 + t ^ 2)) := by
    have hr : ‖lemma6Problem.proxRes (mkR1 (1 + t))‖ = t * (1 + t) * (2 + t) := by
      rw [lemma6_proxRes, norm_mkR1, mkR1_apply_0]
      have hpos : 0 ≤ (1 + t) * ((1 + t) ^ 2 - 1) := by nlinarith
      rw [abs_of_nonneg hpos]; ring
    have hd : ‖lemma6Run.d (k + 1)‖ = t * (1 - t) := by
      rw [AlgorithmRun.d_def, hx, hxHat]
      have heq : mkR1 (1 + t ^ 2) - mkR1 (1 + t) = mkR1 (-(t * (1 - t))) :=
        extR1 (by simp [mkR1_apply_0]; ring)
      rw [heq, norm_mkR1, abs_neg, abs_of_nonneg (mul_nonneg ht_pos.le (by linarith))]
    rw [hd, hr]
    dsimp only [lemma6Params, algCounterParams]
    have hmin_le : min (t * (1 + t) * (2 + t)) ((t * (1 + t) * (2 + t)) ^ (2 : ℝ)) ≤
        (t * (1 + t) * (2 + t)) ^ 2 :=
      (min_le_right _ _).trans_eq (Real.rpow_two _)
    have hprod : (1 / 8 : ℝ) * (1 - 1 / 2) * (t * (1 - t)) * (t * (1 + t) * (2 + t)) ^ 2 <
        1 / 2 * t ^ 2 := by
      have hbd : (t * (1 + t) * (2 + t)) ^ 2 ≤ 9 * t ^ 2 := by nlinarith
      have hdt : t * (1 - t) ≤ 1 / 8 := by nlinarith
      nlinarith [sq_nonneg t]
    have hmul : (1 / 8 : ℝ) * (1 - 1 / 2) * (t * (1 - t)) *
        min (t * (1 + t) * (2 + t)) ((t * (1 + t) * (2 + t)) ^ (2 : ℝ)) ≤
        (1 / 8 : ℝ) * (1 - 1 / 2) * (t * (1 - t)) * (t * (1 + t) * (2 + t)) ^ 2 :=
      mul_le_mul_of_nonneg_left hmin_le (by
        have : 0 ≤ 1 - t := by linarith
        positivity)
    linarith [hmul, hprod, hpred_lb]
  rw [isHighlySuccessful_def, isUnsuccessful_iff, not_or, hx, hxHat]
  refine ⟨⟨not_le.mpr hsafe, not_le.mpr ?_⟩, ?_⟩ <;>
    (dsimp only [lemma6Params, algCounterParams] at hrho_gt ⊢; linarith)

/-- Trajectory compliance verification for `lemma6Run`. -/
theorem lemma6_follows : lemma6Run.Follows lemma6Problem lemma6Params where
  x0_mem_domPhi := by dsimp only [lemma6Problem]; rw [mkProblemId_domPhi]; exact Set.mem_univ _
  nu0_eq := by simp [lemma6Run, lemma6Params, algCounterParams]
  rBar0_eq := by
    rw [lemma6_proxRes]
    simp [lemma6Run, mkR1_apply_0, norm_mkR1]
  mu0_eq := by simp [lemma6Run, lemma6Params, algCounterParams]
  inexact_step k := by
    have hin_iff : lemma6Problem.InexactCriterion lemma6Params.alpha lemma6Params.theta
        lemma6Params.a lemma6Params.tau (lemma6Run.mu k) (lemma6Run.x k)
        (lemma6Run.xHat k) ↔
        ‖lemma6Problem.gradF (lemma6Run.x k) +
            (lemma6Problem.regG lemma6Params.a (lemma6Run.mu k) (lemma6Run.x k)).toEuclideanLin
              (lemma6Run.xHat k - lemma6Run.x k)‖ ≤
          lemma6Params.theta * min ‖lemma6Problem.gradF (lemma6Run.x k)‖
            (‖lemma6Problem.gradF (lemma6Run.x k)‖ ^ (1 + lemma6Params.tau)) ∧
        ⟪lemma6Problem.gradF (lemma6Run.x k), lemma6Run.xHat k - lemma6Run.x k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪lemma6Run.xHat k - lemma6Run.x k,
            (lemma6Problem.regG lemma6Params.a (lemma6Run.mu k) (lemma6Run.x k)).toEuclideanLin
              (lemma6Run.xHat k - lemma6Run.x k)⟫_ℝ +
          (lemma6Params.alpha * lemma6Run.mu k / 2) *
            ‖lemma6Run.xHat k - lemma6Run.x k‖ ^ 2 ≤ 0 := by
      dsimp only [lemma6Problem]
      exact mkProblemId_inexactCriterion_zero_iff lemma6_assumptionGeneral _ _ _ _ _ _ _
    rw [hin_iff]
    cases k with
    | zero =>
      have hx : lemma6Run.x 0 = mkR1 0 := rfl
      have hxHat : lemma6Run.xHat 0 = mkR1 (9 / 8) := rfl
      have hmu : lemma6Run.mu 0 = 0 := rfl
      have hm0 : mkR1 0 = 0 := extR1 (by simp [mkR1_apply_0])
      have haff : lemma6Problem.affineMap (mkR1 0) = mkR1 0 := by
        dsimp only [lemma6Problem]; exact mkProblemId_affineMap lemma6Psi (fun _ ↦ 0) _
      have hA : lemma6Problem.A = 1 := by
        dsimp only [lemma6Problem]; exact mkProblemId_A lemma6Psi (fun _ ↦ 0)
      have hreg : lemma6Problem.regG lemma6Params.a 0 (mkR1 0) = 0 := by
        rw [CompositeProblem.regG_def, CompositeProblem.regH_def, lemma6_hessFMat,
          CompositeProblem.regLambda_def, haff, lemma6_hessPsiMat, minEigenvalue_diag1]
        dsimp only [lemma6Params, algCounterParams]
        ext i j; fin_cases i; fin_cases j; simp [hA, mkR1_apply_0]
      rw [hx, hxHat, hmu, hreg, lemma6_gradF]
      simp [hm0]
      dsimp only [lemma6Params, algCounterParams]; norm_num
    | succ m =>
      set t := lemma6T (m + 1) with ht_def
      have ht_pos : 0 < t := lemma6T_pos (m + 1)
      have ht_le : t ≤ 1 / 8 := lemma6T_le (m + 1)
      have hx : lemma6Run.x (m + 1) = mkR1 (1 + t) := by simp [lemma6Run, ← ht_def]
      have hxHat : lemma6Run.xHat (m + 1) = mkR1 (1 + t ^ 2) := by simp [lemma6Run, ← ht_def]
      have hmu : lemma6Run.mu (m + 1) = 0 := rfl
      rw [hx, hxHat, hmu, ht_def, lemma6_regG_succ m, ← ht_def, lemma6_gradF, diag1_toEuclideanLin]
      have hsum : mkR1 (mkR1 (1 + t) 0 * (mkR1 (1 + t) 0 ^ 2 - 1)) +
          mkR1 ((3 * (1 + t) ^ 2 - 1) * (mkR1 (1 + t ^ 2) - mkR1 (1 + t)) 0) =
          mkR1 (-t ^ 2 + 4 * t ^ 3 + 3 * t ^ 4) := by
        apply extR1; simp only [PiLp.add_apply, PiLp.sub_apply, mkR1_apply_0]; ring
      rw [hsum, norm_mkR1, norm_mkR1]
      have hr_eq : |mkR1 (1 + t) 0 * (mkR1 (1 + t) 0 ^ 2 - 1)| = t * (1 + t) * (2 + t) := by
        rw [mkR1_apply_0]
        have hpos : 0 ≤ (1 + t) * ((1 + t) ^ 2 - 1) := by nlinarith
        rw [abs_of_nonneg hpos]; ring
      rw [hr_eq]
      have hle1 : t * (1 + t) * (2 + t) ≤ 1 := by nlinarith
      have hmin : min (t * (1 + t) * (2 + t))
          ((t * (1 + t) * (2 + t)) ^ (1 + lemma6Params.tau)) =
          (t * (1 + t) * (2 + t)) ^ (2 : ℝ) := by
        have htau : 1 + lemma6Params.tau = 2 := by
          dsimp only [lemma6Params, algCounterParams]; norm_num
        rw [htau]
        exact min_eq_right (by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity) hle1
            (by norm_num : (1 : ℝ) ≤ 2))
      refine ⟨?_, ?_⟩
      · rw [hmin, Real.rpow_two]
        dsimp only [lemma6Params, algCounterParams]
        have h1 : |-t ^ 2 + 4 * t ^ 3 + 3 * t ^ 4| ≤ t ^ 2 := by
          have ht2 : t ^ 2 ≤ (1 / 8) ^ 2 := by nlinarith
          have ht3 : t ^ 3 ≤ (1 / 8) * t ^ 2 := by nlinarith
          have ht4 : t ^ 4 ≤ (1 / 8) ^ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
        have h1t2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * ((1 + t) * (2 + t)) ^ 2 := by nlinarith
        have h2 : t ^ 2 ≤ (1 / 2 : ℝ) * (t * (1 + t) * (2 + t)) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h1t2 (sq_nonneg t)
          linarith [show t ^ 2 * ((1 / 2 : ℝ) * ((1 + t) * (2 + t)) ^ 2) =
            (1 / 2 : ℝ) * (t * (1 + t) * (2 + t)) ^ 2 by ring]
        linarith
      · rw [inner_R1, inner_R1]
        simp only [PiLp.sub_apply, mkR1_apply_0]
        have hid : (1 + t) * ((1 + t) ^ 2 - 1) * (1 + t ^ 2 - (1 + t)) +
            1 / 2 * ((1 + t ^ 2 - (1 + t)) * ((3 * (1 + t) ^ 2 - 1) * (1 + t ^ 2 - (1 + t)))) =
            -(t ^ 2 * (1 - t) * (2 + 3 * t + t ^ 2 - 1 / 2 * (3 * (1 + t) ^ 2 - 1) * (1 - t))) := by
          ring
        have hinner : 0 ≤ 2 + 3 * t + t ^ 2 - 1 / 2 * (3 * (1 + t) ^ 2 - 1) * (1 - t) := by
          have : 3 * (1 + t) ^ 2 - 1 ≤ 4 := by nlinarith
          nlinarith
        have hnonneg : 0 ≤ t ^ 2 * (1 - t) *
            (2 + 3 * t + t ^ 2 - 1 / 2 * (3 * (1 + t) ^ 2 - 1) * (1 - t)) :=
          mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) hinner
        linarith [hid, hnonneg]
  x_succ_of_unsuccessful k h := by
    cases k with
    | zero => exact absurd h lemma6_step_zero_successful.1
    | succ m => exact absurd h (lemma6_step_succ_highlySuccessful m).1
  x_succ_of_not_unsuccessful k _ := by
    cases k with
    | zero =>
      change mkR1 (1 + lemma6T 1) = mkR1 (9 / 8)
      congr 1; dsimp only [lemma6T]; norm_num
    | succ m =>
      change mkR1 (1 + lemma6T (m + 2)) = mkR1 (1 + lemma6T (m + 1) ^ 2)
      rw [lemma6T_succ (Nat.succ_pos m)]
  nu_succ_of_unsuccessful k h := by
    cases k with
    | zero => exact absurd h lemma6_step_zero_successful.1
    | succ m => exact absurd h (lemma6_step_succ_highlySuccessful m).1
  nu_succ_of_successful _ _ _ := by
    dsimp only [lemma6Run, lemma6Params, algCounterParams]; norm_num
  nu_succ_of_highlySuccessful _ _ := by
    dsimp only [lemma6Run, lemma6Params, algCounterParams]; norm_num
  rBar_succ_of_le k hle := by
    exfalso
    have hx : lemma6Run.x (k + 1) = mkR1 (1 + lemma6T (k + 1)) := by simp [lemma6Run]
    have hr : lemma6Run.rBar k = 0 := rfl
    rw [lemma6_proxRes, hx, norm_mkR1, mkR1_apply_0, hr, mul_zero] at hle
    have ht := lemma6T_pos (k + 1)
    have hpos : 0 < |(1 + lemma6T (k + 1)) * ((1 + lemma6T (k + 1)) ^ 2 - 1)| :=
      abs_pos.mpr (by nlinarith)
    linarith
  rBar_succ_of_gt _ _ := rfl
  mu_succ k := by simp [lemma6Run, lemma6Params, algCounterParams]

/-- Disproves the implication from vanishing residual `liminf` to infinitude of `\mathcal K`
when an iterate hits `r(x^k) = 0`. -/
theorem lemma6_counterexample :
    (KSet lemma6Problem lemma6Params lemma6Run).Finite ∧
      Filter.liminf (fun k ↦ (‖lemma6Problem.proxRes (lemma6Run.x k)‖ : EReal)) atTop = 0 := by
  have hk_eq : KSet lemma6Problem lemma6Params lemma6Run = {0} := by
    ext k
    refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ zero_mem_KSet _ _ _⟩
    cases k with
    | zero => rfl
    | succ m =>
      exfalso
      rw [succ_mem_KSet_iff, lemma6_proxRes, norm_mkR1] at hk
      have hr : lemma6Run.rBar m = 0 := rfl
      have hx : lemma6Run.x (m + 1) = mkR1 (1 + lemma6T (m + 1)) := by simp [lemma6Run]
      rw [hr, mul_zero, hx, mkR1_apply_0] at hk
      have ht := lemma6T_pos (m + 1)
      have hpos : 0 < |(1 + lemma6T (m + 1)) * ((1 + lemma6T (m + 1)) ^ 2 - 1)| :=
        abs_pos.mpr (by nlinarith)
      linarith
  refine ⟨hk_eq ▸ Set.finite_singleton 0, ?_⟩
  have hr_tend : Tendsto (fun k ↦ ‖lemma6Problem.proxRes (lemma6Run.x k)‖) atTop (𝓝 0) := by
    have ht_tend : Tendsto lemma6T atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 8 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero (fun k ↦ (lemma6T_pos k).le) (fun k ↦ ?_) hpow
      rcases eq_or_ne k 0 with rfl | hne
      · dsimp only [lemma6T]; norm_num
      · dsimp only [lemma6T]
        have hle : k ≤ 2 ^ (k - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [Nat.succ_sub_one]
          induction m with
          | zero => norm_num
          | succ m ih =>
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            rw [pow_succ']; omega
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have hbd : ∀ᶠ k in atTop, ‖lemma6Problem.proxRes (lemma6Run.x k)‖ ≤ 3 * lemma6T k := by
      refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hx : lemma6Run.x k = mkR1 (1 + lemma6T k) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [lemma6_proxRes, hx, norm_mkR1, mkR1_apply_0]
      have ht := lemma6T_pos k
      have hle := lemma6T_le k
      rw [abs_of_nonneg (by nlinarith : 0 ≤ (1 + lemma6T k) * ((1 + lemma6T k) ^ 2 - 1))]
      have hfac : (1 + lemma6T k) * ((1 + lemma6T k) ^ 2 - 1) =
          lemma6T k * (2 + 3 * lemma6T k + lemma6T k ^ 2) := by ring
      nlinarith [hfac]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht_tend.const_mul 3) (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  exact ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hr_tend).liminf_eq

end AlgCounterexamples

end Papers.arxiv_2404_02635

end
