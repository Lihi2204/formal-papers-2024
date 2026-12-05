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
# Counterexample for Local Regularity Estimates at Singular Stationary Points

Explicit 2D smooth composite optimization counterexample satisfying all standing global and
local error-bound assumptions (`AssumptionGeneral`, `AlgorithmParams.Admissible`,
`AlgorithmRun.Follows`, and `AssumptionLocal`), demonstrating that when `k ∈ \mathcal K` reaches
a stationary iterate `r(x^k) = 0` with singular Hessian `∇²f(x^k) + Λ_k Aᵀ A`, the local
inexactness estimate, linear step-to-distance bound, and one-step superlinear decrease estimates
require `r(x^k) ≠ 0`.

## Main declarations

- `erratum2Psi`, `erratum2Problem`, `erratum2Params`, `erratum2Run`.
- `erratum2_assumptionGeneral`, `erratum2_admissible`, `erratum2_follows`,
  `erratum2_assumptionLocal`.
- `erratum2_lemma13_false`, `erratum2_lemma15_false`, `erratum2_lemma16_false`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `Lemma 13`: `erratum2_lemma13_false`.
- `Lemma 15`: `erratum2_lemma15_false`.
- `Lemma 16`: `erratum2_lemma16_false`.

## Formalization Notes

Documents and disproves the unguarded statements under Erratum 2 in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_02635

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section Erratum2Counterexamples

/-- Smooth outer potential `ψ(y) = (y₀ + y₁²)²` for `erratum2Problem`. -/
noncomputable def erratum2Psi (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (y 0 + y 1 ^ 2) ^ 2

/-- 2D smooth composite problem `ψ(y) = (y₀ + y₁²)²`, `φ = 0` with a singular Hessian at the
stationary origin `(0, 0)`. -/
noncomputable def erratum2Problem : CompositeProblem 2 2 :=
  mkProblemId erratum2Psi (fun _ ↦ 0)

/-- Admissible algorithm parameters for `erratum2Problem`. -/
noncomputable def erratum2Params : AlgorithmParams where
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

/-- Constant stationary trajectory `x^k = (0,0)` with singular `G_k = diag(2,0)` and
`\hat x^k = (0,1)` on `erratum2Problem`. -/
noncomputable def erratum2Run : AlgorithmRun 2 2 where
  x _ := mkR2 0 0
  xHat _ := mkR2 0 1
  nu k := 2 ^ k
  rBar _ := 0
  mu _ := 0

private lemma erratum2Psi_contDiff : ContDiff ℝ 2 erratum2Psi := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦
    (EuclideanSpace.proj (0 : Fin 2) y + (EuclideanSpace.proj (1 : Fin 2) y) ^ 2) ^ 2
  fun_prop

/-- Standing assumption verification for `erratum2Problem`. -/
theorem erratum2_assumptionGeneral : AssumptionGeneral erratum2Problem Set.univ :=
  assumptionGeneral_mkProblemId_zero erratum2Psi erratum2Psi_contDiff
    erratum2Psi_contDiff.continuous 0 fun y ↦ by dsimp only [erratum2Psi]; positivity

/-- Parameter admissibility verification for `erratum2Params`. -/
theorem erratum2_admissible : erratum2Params.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> dsimp only [erratum2Params] <;> norm_num

private lemma erratum2Psi_gradient (y : EuclideanSpace ℝ (Fin 2)) :
    gradient erratum2Psi y = mkR2 (2 * (y 0 + y 1 ^ 2)) (4 * y 1 * (y 0 + y 1 ^ 2)) := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) y
  have h1 := hasFDerivAt_coord (1 : Fin 2) y
  refine hasGradientAt_R2 ((h0.fun_add (h1.pow 2)).pow 2) fun v ↦ ?_
  simp only [add_apply, smul_apply, PiLp.proj_apply,
    smul_eq_mul]
  ring

private lemma erratum2_hessPsiMat (y : EuclideanSpace ℝ (Fin 2)) :
    erratum2Problem.hessPsiMat y =
      Matrix.of ![![2, 4 * y 1], ![4 * y 1, 4 * (y 0 + y 1 ^ 2) + 8 * y 1 ^ 2]] := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) y
  have h1 := hasFDerivAt_coord (1 : Fin 2) y
  have hg0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0 + z 1 ^ 2))
      ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * y 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
    refine ((h0.fun_add (h1.pow 2)).const_mul 2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  have hg1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 4 * z 1 * (z 0 + z 1 ^ 2))
      ((4 * y 1) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * (y 0 + y 1 ^ 2) + 8 * y 1 ^ 2) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
    refine ((h1.const_mul 4).fun_mul (h0.fun_add (h1.pow 2))).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![2, 4 * y 1], ![4 * y 1, 4 * (y 0 + y 1 ^ 2) + 8 * y 1 ^ 2]]
  have hM0 : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * y 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v =
        M 0 0 * v 0 + M 0 1 * v 1 := fun v ↦ by
    simp only [M, add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hM1 : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((4 * y 1) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * (y 0 + y 1 ^ 2) + 8 * y 1 ^ 2) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v =
        M 1 0 * v 0 + M 1 1 * v 1 := fun v ↦ by
    simp only [M, add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [erratum2Problem]
  exact mkProblemId_hessPsiMat_of_hasFDerivAt erratum2Psi (fun _ ↦ 0)
    (hasFDerivAt_gradR2 erratum2Psi_gradient hg0 hg1 M hM0 hM1)

private lemma erratum2_gradF (x : EuclideanSpace ℝ (Fin 2)) :
    erratum2Problem.gradF x = mkR2 (2 * (x 0 + x 1 ^ 2)) (4 * x 1 * (x 0 + x 1 ^ 2)) := by
  dsimp only [erratum2Problem]
  rw [mkProblemId_gradF erratum2_assumptionGeneral, mkProblemId_gradPsi_eq, erratum2Psi_gradient]

private lemma erratum2_proxRes (x : EuclideanSpace ℝ (Fin 2)) :
    erratum2Problem.proxRes x = mkR2 (2 * (x 0 + x 1 ^ 2)) (4 * x 1 * (x 0 + x 1 ^ 2)) := by
  have hpr : erratum2Problem.proxRes x = erratum2Problem.gradF x := by
    dsimp only [erratum2Problem]; exact mkProblemId_proxRes_zero erratum2_assumptionGeneral x
  rw [hpr, erratum2_gradF]

private lemma erratum2_hessFMat_0 :
    erratum2Problem.hessFMat (mkR2 0 0) = Matrix.diagonal ![2, 0] := by
  have hf : erratum2Problem.hessFMat (mkR2 0 0) = erratum2Problem.hessPsiMat (mkR2 0 0) := by
    dsimp only [erratum2Problem]; exact mkProblemId_hessFMat erratum2_assumptionGeneral _
  rw [hf, erratum2_hessPsiMat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkR2_apply_0, mkR2_apply_1]

private lemma erratum2_regG_0 :
    erratum2Problem.regG erratum2Params.a 0 (mkR2 0 0) = Matrix.diagonal ![2, 0] := by
  have haff : erratum2Problem.affineMap (mkR2 0 0) = mkR2 0 0 := by
    dsimp only [erratum2Problem]; exact mkProblemId_affineMap erratum2Psi (fun _ ↦ 0) _
  rw [CompositeProblem.regG_def, CompositeProblem.regH_def, erratum2_hessFMat_0,
    CompositeProblem.regLambda_def, haff, erratum2_hessPsiMat]
  have hdiag : Matrix.of ![![2, 4 * mkR2 0 0 1],
      ![4 * mkR2 0 0 1, 4 * (mkR2 0 0 0 + mkR2 0 0 1 ^ 2) + 8 * mkR2 0 0 1 ^ 2]] =
      Matrix.diagonal ![2, (0 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkR2_apply_0, mkR2_apply_1]
  rw [hdiag, minEigenvalue_diag2]; norm_num

private lemma erratum2_mem_stronglyStationarySet_iff (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ erratum2Problem.stronglyStationarySet ↔ y 0 + y 1 ^ 2 = 0 := by
  rw [CompositeProblem.mem_stronglyStationarySet_iff, CompositeProblem.isStronglyStationary_iff,
    erratum2Problem.isStationary_iff_proxRes_eq_zero erratum2_assumptionGeneral, erratum2_proxRes]
  have haff : erratum2Problem.affineMap y = y := by
    dsimp only [erratum2Problem]; exact mkProblemId_affineMap erratum2Psi (fun _ ↦ 0) y
  constructor
  · intro ⟨h0, _⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [mkR2_apply_0, PiLp.zero_apply] at hc; linarith
  · intro hy
    refine ⟨extR2 (by simp [mkR2_apply_0, hy]) (by simp [mkR2_apply_1, hy]), ?_⟩
    rw [haff, erratum2_hessPsiMat]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hy, mul_zero, zero_add]
      have hid : v 0 * (2 * v 0 + 4 * y 1 * v 1) + v 1 * (4 * y 1 * v 0 + 8 * y 1 ^ 2 * v 1) =
          2 * (v 0 + 2 * y 1 * v 1) ^ 2 := by ring
      rw [hid]; positivity

private lemma erratum2_unsuccessful (k : ℕ) :
    IsUnsuccessful erratum2Problem erratum2Params erratum2Run k := by
  rw [isUnsuccessful_iff]; left
  have hpr : erratum2Problem.pred (erratum2Run.x k) (erratum2Run.xHat k) =
      -(⟪erratum2Problem.gradF (erratum2Run.x k), erratum2Run.xHat k - erratum2Run.x k⟫_ℝ +
        (1 / 2 : ℝ) * ⟪erratum2Run.xHat k - erratum2Run.x k,
          (erratum2Problem.hessFMat (erratum2Run.x k)).toEuclideanLin
            (erratum2Run.xHat k - erratum2Run.x k)⟫_ℝ) := by
    dsimp only [erratum2Problem]; exact mkProblemId_pred_zero erratum2Psi _ _
  have hx : erratum2Run.x k = mkR2 0 0 := rfl
  have hxHat : erratum2Run.xHat k = mkR2 0 1 := rfl
  rw [hpr, hx, hxHat, erratum2_gradF, erratum2_hessFMat_0, diag2_toEuclideanLin]
  simp only [PiLp.sub_apply, mkR2_apply_0, mkR2_apply_1, inner_R2]
  norm_num
  exact pred_safeguard_nonneg _ _ erratum2_admissible _ _

/-- Trajectory compliance verification for `erratum2Run`. -/
theorem erratum2_follows : erratum2Run.Follows erratum2Problem erratum2Params where
  x0_mem_domPhi := by dsimp only [erratum2Problem]; rw [mkProblemId_domPhi]; exact Set.mem_univ _
  nu0_eq := by simp [erratum2Run, erratum2Params]
  rBar0_eq := by
    have hm0 : mkR2 0 0 = 0 := extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
    rw [erratum2_proxRes]
    simp [erratum2Run, hm0]
  mu0_eq := by simp [erratum2Run, erratum2Params]
  inexact_step k := by
    have hin_iff : erratum2Problem.InexactCriterion erratum2Params.alpha erratum2Params.theta
        erratum2Params.a erratum2Params.tau (erratum2Run.mu k) (erratum2Run.x k)
        (erratum2Run.xHat k) ↔
        ‖erratum2Problem.gradF (erratum2Run.x k) +
            (erratum2Problem.regG erratum2Params.a (erratum2Run.mu k)
              (erratum2Run.x k)).toEuclideanLin (erratum2Run.xHat k - erratum2Run.x k)‖ ≤
          erratum2Params.theta * min ‖erratum2Problem.gradF (erratum2Run.x k)‖
            (‖erratum2Problem.gradF (erratum2Run.x k)‖ ^ (1 + erratum2Params.tau)) ∧
        ⟪erratum2Problem.gradF (erratum2Run.x k), erratum2Run.xHat k - erratum2Run.x k⟫_ℝ +
          (1 / 2 : ℝ) * ⟪erratum2Run.xHat k - erratum2Run.x k,
            (erratum2Problem.regG erratum2Params.a (erratum2Run.mu k)
              (erratum2Run.x k)).toEuclideanLin (erratum2Run.xHat k - erratum2Run.x k)⟫_ℝ +
          (erratum2Params.alpha * erratum2Run.mu k / 2) *
            ‖erratum2Run.xHat k - erratum2Run.x k‖ ^ 2 ≤ 0 := by
      dsimp only [erratum2Problem]
      exact mkProblemId_inexactCriterion_zero_iff erratum2_assumptionGeneral _ _ _ _ _ _ _
    rw [hin_iff]
    have hx : erratum2Run.x k = mkR2 0 0 := rfl
    have hxHat : erratum2Run.xHat k = mkR2 0 1 := rfl
    have hmu : erratum2Run.mu k = 0 := rfl
    have hm0 : mkR2 0 0 = 0 := extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
    rw [hx, hxHat, hmu, erratum2_regG_0, erratum2_gradF, diag2_toEuclideanLin]
    simp [mkR2_apply_0, mkR2_apply_1, hm0]
    dsimp only [erratum2Params]; norm_num
  x_succ_of_unsuccessful _ _ := rfl
  x_succ_of_not_unsuccessful k h := absurd (erratum2_unsuccessful k) h
  nu_succ_of_unsuccessful k _ := by dsimp only [erratum2Run, erratum2Params]; rw [pow_succ']
  nu_succ_of_successful k h _ := absurd (erratum2_unsuccessful k) h
  nu_succ_of_highlySuccessful k h := absurd (erratum2_unsuccessful k) h.1
  rBar_succ_of_le _ _ := by
    have hm0 : mkR2 0 0 = 0 := extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
    rw [erratum2_proxRes]
    simp [erratum2Run, hm0]
  rBar_succ_of_gt _ _ := rfl
  mu_succ k := by simp [erratum2Run, erratum2Params]

/-- Local Lipschitz and Hölder error-bound verification for `erratum2Problem`. -/
theorem erratum2_assumptionLocal :
    AssumptionLocal erratum2Problem Set.univ erratum2Params erratum2Run
      (mkR2 0 0) 1 40 2 1 where
  xStar_mem := (erratum2_mem_stronglyStationarySet_iff (mkR2 0 0)).mpr (by
    simp [mkR2_apply_0, mkR2_apply_1])
  clusterPt_xStar := by
    have hk : KSet erratum2Problem erratum2Params erratum2Run = Set.univ := by
      have hm0 : mkR2 0 0 = 0 := extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
      ext k; refine ⟨fun _ ↦ Set.mem_univ k, fun _ ↦ ?_⟩
      cases k with
      | zero => exact zero_mem_KSet _ _ _
      | succ m =>
        rw [succ_mem_KSet_iff, erratum2_proxRes]
        simp [erratum2Run, hm0]
    rw [hk, Filter.principal_univ, inf_top_eq]
    exact Filter.Tendsto.mapClusterPt tendsto_const_nhds
  eps_pos := by norm_num
  lPsi_pos := by norm_num
  hessPsi_lipschitz := by
    intro x hx y hy
    have haff : ∀ z, erratum2Problem.affineMap z = z := fun z ↦ by
      dsimp only [erratum2Problem]; exact mkProblemId_affineMap erratum2Psi (fun _ ↦ 0) z
    rw [haff x, haff y, erratum2_hessPsiMat, erratum2_hessPsiMat]
    have hx1 : |x 1| ≤ 1 := by
      simpa [mkR2_apply_1] using (abs_coord_le_norm (x - mkR2 0 0) 1).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx.1)
    have hy1 : |y 1| ≤ 1 := by
      simpa [mkR2_apply_1] using (abs_coord_le_norm (y - mkR2 0 0) 1).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy.1)
    refine (l2_opNorm_fin2_le _).trans ?_
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_self, abs_zero, zero_add]
    have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 0
    have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 1
    have h4 : |4 * x 1 - 4 * y 1| ≤ 4 * ‖x - y‖ := by
      rw [show 4 * x 1 - 4 * y 1 = 4 * (x 1 - y 1) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hdiag : |4 * (x 0 + x 1 ^ 2) + 8 * x 1 ^ 2 -
        (4 * (y 0 + y 1 ^ 2) + 8 * y 1 ^ 2)| ≤ 28 * ‖x - y‖ := by
      have hid : 4 * (x 0 + x 1 ^ 2) + 8 * x 1 ^ 2 - (4 * (y 0 + y 1 ^ 2) + 8 * y 1 ^ 2) =
          4 * (x 0 - y 0) + 12 * (x 1 + y 1) * (x 1 - y 1) := by ring
      rw [hid]
      have hx1_sum : |x 1 + y 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      calc |4 * (x 0 - y 0) + 12 * (x 1 + y 1) * (x 1 - y 1)|
          ≤ |4 * (x 0 - y 0)| + |12 * (x 1 + y 1) * (x 1 - y 1)| := abs_add_le _ _
        _ = 4 * |x 0 - y 0| + 12 * |x 1 + y 1| * |x 1 - y 1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        _ ≤ 4 * ‖x - y‖ + 12 * 2 * ‖x - y‖ := by gcongr
        _ = 28 * ‖x - y‖ := by ring
    linarith [h4, hdiag, norm_nonneg (x - y)]
  beta_pos := by norm_num
  max_delta_lt_q := by dsimp only [erratum2Params]; norm_num
  error_bound := by
    intro x _
    rw [Real.rpow_one, erratum2_proxRes]
    have hy_mem : mkR2 (-x 1 ^ 2) (x 1) ∈ erratum2Problem.stronglyStationarySet := by
      rw [erratum2_mem_stronglyStationarySet_iff, mkR2_apply_0, mkR2_apply_1]; ring
    have hinf : Metric.infDist x erratum2Problem.stronglyStationarySet ≤ |x 0 + x 1 ^ 2| := by
      refine (Metric.infDist_le_dist_of_mem hy_mem).trans_eq ?_
      rw [dist_eq_norm]
      have heq : x - mkR2 (-x 1 ^ 2) (x 1) = mkR2 (x 0 + x 1 ^ 2) 0 :=
        extR2 (by simp [mkR2_apply_0]) (by simp [mkR2_apply_1])
      rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_mkR2_sq, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs]
    have hr_ge : 2 * |x 0 + x 1 ^ 2| ≤
        ‖mkR2 (2 * (x 0 + x 1 ^ 2)) (4 * x 1 * (x 0 + x 1 ^ 2))‖ := by
      have hsq : (2 * |x 0 + x 1 ^ 2|) ^ 2 ≤
          ‖mkR2 (2 * (x 0 + x 1 ^ 2)) (4 * x 1 * (x 0 + x 1 ^ 2))‖ ^ 2 := by
        rw [norm_mkR2_sq, mul_pow, sq_abs]
        nlinarith [sq_nonneg (4 * x 1 * (x 0 + x 1 ^ 2))]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    linarith

/-- Disproves the unguarded local subproblem error bound and uniqueness at singular `r(x^0) = 0`. -/
theorem erratum2_lemma13_false :
    0 ∈ KSet erratum2Problem erratum2Params erratum2Run ∧
      ¬ (∃! y : EuclideanSpace ℝ (Fin 2),
        IsMinOn (erratum2Problem.regSubproblemObj erratum2Params.a (erratum2Run.mu 0)
          (erratum2Run.x 0)) Set.univ y) ∧
      ∃ y : EuclideanSpace ℝ (Fin 2),
        IsMinOn (erratum2Problem.regSubproblemObj erratum2Params.a (erratum2Run.mu 0)
          (erratum2Run.x 0)) Set.univ y ∧
        ¬ (‖erratum2Run.xHat 0 - y‖ ≤
          erratum2Params.nuMin⁻¹ * erratum2Params.theta *
            (1 + ‖erratum2Problem.regG erratum2Params.a (erratum2Run.mu 0)
              (erratum2Run.x 0)‖) *
            ‖erratum2Problem.proxRes (erratum2Run.x 0)‖ ^
              (1 + erratum2Params.tau - erratum2Params.delta)) := by
  have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      erratum2Problem.regSubproblemObj erratum2Params.a (erratum2Run.mu 0) (erratum2Run.x 0) z =
        ((z 0 ^ 2 : ℝ) : EReal) := by
    intro z
    have hx : erratum2Run.x 0 = mkR2 0 0 := rfl
    have hmu : erratum2Run.mu 0 = 0 := rfl
    have haff : erratum2Problem.affineMap (mkR2 0 0) = mkR2 0 0 := by
      dsimp only [erratum2Problem]; exact mkProblemId_affineMap erratum2Psi (fun _ ↦ 0) _
    have hpsi : erratum2Problem.ψ (mkR2 0 0) = (erratum2Psi (mkR2 0 0) : EReal) := by
      dsimp only [erratum2Problem]; exact mkProblemId_psi erratum2Psi (fun _ ↦ 0) _
    have hphi : erratum2Problem.φ z = ((0 : ℝ) : EReal) := by
      dsimp only [erratum2Problem]; exact mkProblemId_phi erratum2Psi (fun _ ↦ 0) z
    rw [CompositeProblem.regSubproblemObj_def, hx, hmu, erratum2_regG_0, erratum2_gradF,
      CompositeProblem.f_def, haff, hpsi, hphi, diag2_toEuclideanLin, EReal.coe_zero, add_zero,
      ← EReal.coe_add, inner_R2, inner_R2]
    apply congrArg ((↑) : ℝ → EReal)
    simp only [erratum2Psi, PiLp.sub_apply, mkR2_apply_0, mkR2_apply_1, sub_zero]; ring
  have hmin0 : IsMinOn (erratum2Problem.regSubproblemObj erratum2Params.a (erratum2Run.mu 0)
      (erratum2Run.x 0)) Set.univ (mkR2 0 0) := fun z _ ↦ by
    change erratum2Problem.regSubproblemObj _ _ _ _ ≤ erratum2Problem.regSubproblemObj _ _ _ _
    rw [hobj_eq, hobj_eq, EReal.coe_le_coe_iff, mkR2_apply_0, zero_pow two_ne_zero]; positivity
  have hmin1 : IsMinOn (erratum2Problem.regSubproblemObj erratum2Params.a (erratum2Run.mu 0)
      (erratum2Run.x 0)) Set.univ (mkR2 0 1) := fun z _ ↦ by
    change erratum2Problem.regSubproblemObj _ _ _ _ ≤ erratum2Problem.regSubproblemObj _ _ _ _
    rw [hobj_eq, hobj_eq, EReal.coe_le_coe_iff, mkR2_apply_0, zero_pow two_ne_zero]; positivity
  have hnot_uniq : ¬ ∃! y : EuclideanSpace ℝ (Fin 2),
      IsMinOn (erratum2Problem.regSubproblemObj erratum2Params.a (erratum2Run.mu 0)
        (erratum2Run.x 0)) Set.univ y := by
    rintro ⟨y, _, hy⟩
    have h01 : mkR2 0 0 = mkR2 0 1 := (hy (mkR2 0 0) hmin0).trans (hy (mkR2 0 1) hmin1).symm
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h01
    simp [mkR2_apply_1] at hc
  have hres0 : erratum2Problem.proxRes (erratum2Run.x 0) = 0 := by
    rw [erratum2_proxRes]
    exact extR2 (by simp [erratum2Run, mkR2_apply_0, mkR2_apply_1])
      (by simp [erratum2Run, mkR2_apply_0, mkR2_apply_1])
  have hnorm1 : ‖erratum2Run.xHat 0 - mkR2 0 0‖ = 1 := by
    have heq : erratum2Run.xHat 0 - mkR2 0 0 = mkR2 0 1 :=
      extR2 (by simp [erratum2Run, mkR2_apply_0]) (by simp [erratum2Run, mkR2_apply_1])
    rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_mkR2_sq]; norm_num
  refine ⟨zero_mem_KSet _ _ _, hnot_uniq, mkR2 0 0, hmin0, ?_⟩
  rw [hres0, norm_zero, Real.zero_rpow (by dsimp only [erratum2Params]; norm_num), mul_zero,
    hnorm1]
  norm_num

/-- Disproves the unguarded local step-size bound `‖d^k‖ ≤ c dist(x^k, X*)` at singular
`r(x^0) = 0`. -/
theorem erratum2_lemma15_false :
    0 ∈ KSet erratum2Problem erratum2Params erratum2Run ∧
      erratum2Run.x 0 ∈ Metric.closedBall (mkR2 0 0)
        (localEps1 erratum2_assumptionGeneral erratum2_assumptionLocal) ∧
      ¬ (‖erratum2Run.d 0‖ ≤
        lemma15Const erratum2_assumptionGeneral erratum2_assumptionLocal *
          Metric.infDist (erratum2Run.x 0) erratum2Problem.stronglyStationarySet) := by
  have hd : ‖erratum2Run.d 0‖ = 1 := by
    rw [AlgorithmRun.d_def]
    have heq : erratum2Run.xHat 0 - erratum2Run.x 0 = mkR2 0 1 :=
      extR2 (by simp [erratum2Run, mkR2_apply_0]) (by simp [erratum2Run, mkR2_apply_1])
    rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_mkR2_sq]; norm_num
  have hinf0 : Metric.infDist (erratum2Run.x 0) erratum2Problem.stronglyStationarySet = 0 :=
    Metric.infDist_zero_of_mem erratum2_assumptionLocal.xStar_mem
  refine ⟨zero_mem_KSet _ _ _, Metric.mem_closedBall_self
    (localEps1_pos erratum2_assumptionGeneral erratum2_assumptionLocal).le, ?_⟩
  rw [hd, hinf0, mul_zero]; norm_num

/-- Disproves the unguarded one-step superlinear decrease estimates at singular `r(x^0) = 0`. -/
theorem erratum2_lemma16_false :
    0 ∈ KSet erratum2Problem erratum2Params erratum2Run ∧
      erratum2Run.x 0 ∈ Metric.closedBall (mkR2 0 0)
        (localEps2 erratum2_assumptionGeneral erratum2_assumptionLocal) ∧
      ¬ (‖erratum2Problem.proxRes (erratum2Run.xHat 0)‖ ≤
        lemma16HatC erratum2_assumptionGeneral erratum2_assumptionLocal *
          ‖erratum2Problem.proxRes (erratum2Run.x 0)‖ ^
            min (erratum2Params.delta + 1) (1 + erratum2Params.tau)) ∧
      ¬ (Metric.infDist (erratum2Run.xHat 0) erratum2Problem.stronglyStationarySet ≤
        lemma16TildeC erratum2_assumptionGeneral erratum2_assumptionLocal *
          Metric.infDist (erratum2Run.x 0) erratum2Problem.stronglyStationarySet ^
            ((1 + erratum2Params.delta) * 1)) := by
  have hx_mem : erratum2Run.x 0 ∈ Metric.closedBall (mkR2 0 0)
      (localEps2 erratum2_assumptionGeneral erratum2_assumptionLocal) :=
    Metric.mem_closedBall_self
      (localEps2_pos erratum2_admissible erratum2_assumptionGeneral
        erratum2_assumptionLocal).le
  have hres0 : erratum2Problem.proxRes (erratum2Run.x 0) = 0 := by
    rw [erratum2_proxRes]
    exact extR2 (by simp [erratum2Run, mkR2_apply_0, mkR2_apply_1])
      (by simp [erratum2Run, mkR2_apply_0, mkR2_apply_1])
  have hres_hat : ‖erratum2Problem.proxRes (erratum2Run.xHat 0)‖ ^ 2 = 20 := by
    rw [erratum2_proxRes]
    have heq : mkR2 (2 * (erratum2Run.xHat 0 0 + erratum2Run.xHat 0 1 ^ 2))
        (4 * erratum2Run.xHat 0 1 * (erratum2Run.xHat 0 0 + erratum2Run.xHat 0 1 ^ 2)) =
        mkR2 2 4 := by
      apply extR2 <;> simp [erratum2Run, mkR2_apply_0, mkR2_apply_1]
    rw [heq, norm_mkR2_sq]; norm_num
  have hinf0 : Metric.infDist (erratum2Run.x 0) erratum2Problem.stronglyStationarySet = 0 :=
    Metric.infDist_zero_of_mem erratum2_assumptionLocal.xStar_mem
  have hinf_hat : (1 / 4 : ℝ) ≤
      Metric.infDist (erratum2Run.xHat 0) erratum2Problem.stronglyStationarySet := by
    refine (Metric.le_infDist ⟨mkR2 0 0, erratum2_assumptionLocal.xStar_mem⟩).mpr fun y hy ↦ ?_
    rw [erratum2_mem_stronglyStationarySet_iff] at hy
    rw [dist_eq_norm]
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖erratum2Run.xHat 0 - y‖ ^ 2 := by
      rw [norm_sq_R2]
      have h0 : (erratum2Run.xHat 0 - y) 0 = y 1 ^ 2 := by
        simp [erratum2Run, mkR2_apply_0]; linarith
      have h1 : (erratum2Run.xHat 0 - y) 1 = 1 - y 1 := by simp [erratum2Run, mkR2_apply_1]
      rw [h0, h1]
      by_cases hle : y 1 ≤ 1 / 2
      · have : (1 / 4 : ℝ) ≤ (1 - y 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (y 1 ^ 2)]
      · have hgt : 1 / 2 < y 1 := lt_of_not_ge hle
        have hsq1 : (1 / 4 : ℝ) < y 1 ^ 2 := by nlinarith
        nlinarith [sq_nonneg (1 - y 1)]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
  refine ⟨zero_mem_KSet _ _ _, hx_mem, ?_, ?_⟩
  · rw [hres0, norm_zero, Real.zero_rpow (by dsimp only [erratum2Params]; norm_num), mul_zero]
    intro hle
    have h0 : ‖erratum2Problem.proxRes (erratum2Run.xHat 0)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hres_hat; norm_num at hres_hat
  · rw [hinf0, Real.zero_rpow (by dsimp only [erratum2Params]; norm_num), mul_zero]; linarith

end Erratum2Counterexamples

end Papers.arxiv_2404_02635

end
