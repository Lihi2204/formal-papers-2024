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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Vacuity Witness and Stationarity Separation Examples

Intended-domain non-vacuity witness demonstrating joint satisfiability of `AssumptionGeneral`,
`AlgorithmParams.Admissible`, `AlgorithmRun.Follows`, `AssumptionLocal`, and the Section 5
superlinear convergence results on a concrete 2D nonconvex, nonsmooth composite optimization
problem, together with 1D examples illustrating the Section 2 remarks on emptiness and
non-implication between local minimality, stationarity, and strong stationarity.

## Main declarations

- `jointPsi`, `jointPhi`, `jointWitnessProblem`, `jointWitnessParams`, `jointT`,
  `jointWitnessRun`, `jointWitness_assumptionGeneral`, `jointWitness_admissible`,
  `jointWitness_nonconvex`, `jointWitness_stronglyStationarySet`, `jointWitness_follows`,
  `jointWitness_assumptionLocal`, `jointWitness_corollary_hyp`,
  `jointWitness_theorem17_and_corollary`: 2D nonconvex/nonsmooth superlinear convergence witness.
- `emptyStatProblem`, `emptyStat_assumptionGeneral`, `emptyStat_stationarySet_eq_empty`,
  `emptyStat_stronglyStationarySet_eq_empty`: problem with `S* = X* = ∅`.
- `statOnlyProblem`, `statOnly_assumptionGeneral`, `statOnly_stationarySet_nonempty`,
  `statOnly_stronglyStationarySet_eq_empty`: problem with `S* ≠ ∅` and `X* = ∅`.
- `localMinNotStrongProblem`, `localMinNotStrong_assumptionGeneral`,
  `localMinNotStrong_isLocalMin`, `localMinNotStrong_not_isStronglyStationary`: local minimizer
  that is not strongly stationary.
- `strongNotLocalMinProblem`, `strongNotLocalMin_assumptionGeneral`,
  `strongNotLocalMin_isStronglyStationary`, `strongNotLocalMin_not_isLocalMin`: strongly
  stationary point that is not a local minimizer.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- Section 2 remark following `Definition 1`: `emptyStat_*`, `statOnly_*`, `localMinNotStrong_*`,
  `strongNotLocalMin_*`.
- `Theorem 17` and Section 5 Corollary: `jointWitness_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02635

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section JointWitness

/-- Smooth nonconvex outer potential `ψ(y) = (y₀² - 1)²/4 + y₁²/2` for `jointWitnessProblem`. -/
noncomputable def jointPsi (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (y 0 ^ 2 - 1) ^ 2 / 4 + y 1 ^ 2 / 2

/-- Nonsmooth convex regularizer `φ(x) = |x₀ - 1| + |x₁|` for `jointWitnessProblem`. -/
noncomputable def jointPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0 - 1| + |x 1|

/-- 2D nonconvex, nonsmooth composite problem `ψ(y) = (y₀² - 1)²/4 + y₁²/2`,
`φ(x) = |x₀ - 1| + |x₁|`, `A = I`, `b = 0`. -/
noncomputable def jointWitnessProblem : CompositeProblem 2 2 :=
  mkProblemId jointPsi jointPhi

/-- Admissible algorithm parameters for `jointWitnessProblem`. -/
noncomputable def jointWitnessParams : AlgorithmParams where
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

/-- Quadratically decaying step sequence `(1/16)^(2^k)` for `jointWitnessRun`. -/
noncomputable def jointT (k : ℕ) : ℝ := (1 / 16 : ℝ) ^ (2 ^ k)

private lemma jointT_pos (k : ℕ) : 0 < jointT k := by dsimp only [jointT]; positivity

private lemma jointT_le (k : ℕ) : jointT k ≤ 1 / 16 := by
  dsimp only [jointT]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow |>.trans_eq (pow_one _)

private lemma jointT_succ (k : ℕ) : jointT (k + 1) = jointT k ^ 2 := by
  dsimp only [jointT]; rw [pow_succ, pow_mul]

/-- Superlinearly convergent trajectory `x^k = (1 + (1/16)^(2^k), 0)` on `jointWitnessProblem`. -/
noncomputable def jointWitnessRun : AlgorithmRun 2 2 where
  x k := mkR2 (1 + jointT k) 0
  xHat k := mkR2 (1 + jointT k ^ 2) 0
  nu _ := 1
  rBar k := jointT k
  mu k := jointT k ^ (1 / 2 : ℝ)

private lemma jointPsi_contDiff : ContDiff ℝ 2 jointPsi := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦
    ((EuclideanSpace.proj (0 : Fin 2) y) ^ 2 - 1) ^ 2 / 4 +
      (EuclideanSpace.proj (1 : Fin 2) y) ^ 2 / 2
  fun_prop

private lemma jointPhi_convexOn : ConvexOn ℝ Set.univ jointPhi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [jointPhi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : a * x 0 + b * y 0 - 1 = a * (x 0 - 1) + b * (y 0 - 1) := by
    calc a * x 0 + b * y 0 - 1 = a * x 0 + b * y 0 - (a + b) * 1 := by rw [hab, one_mul]
      _ = a * (x 0 - 1) + b * (y 0 - 1) := by ring
  have habs0 : |a * x 0 + b * y 0 - 1| ≤ a * |x 0 - 1| + b * |y 0 - 1| := by
    rw [h0]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have habs1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma jointPhi_continuous : Continuous jointPhi := by
  change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    |EuclideanSpace.proj (0 : Fin 2) x - 1| + |EuclideanSpace.proj (1 : Fin 2) x|
  fun_prop

/-- Standing assumption verification for `jointWitnessProblem`. -/
theorem jointWitness_assumptionGeneral : AssumptionGeneral jointWitnessProblem Set.univ :=
  assumptionGeneral_mkProblemId jointPsi jointPhi jointPsi_contDiff jointPsi_contDiff.continuous
    jointPhi_convexOn jointPhi_continuous 0 fun x ↦ by dsimp only [jointPsi, jointPhi]; positivity

/-- Parameter admissibility verification for `jointWitnessParams`. -/
theorem jointWitness_admissible : jointWitnessParams.Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> dsimp only [jointWitnessParams] <;> norm_num

private lemma jointPsi_gradient (y : EuclideanSpace ℝ (Fin 2)) :
    gradient jointPsi y = mkR2 (y 0 * (y 0 ^ 2 - 1)) (y 1) := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) y
  have h1 := hasFDerivAt_coord (1 : Fin 2) y
  have hf := ((((h0.pow 2).sub_const 1).pow 2).const_mul (1 / 4 : ℝ)).fun_add
    ((h1.pow 2).const_mul (1 / 2 : ℝ))
  refine hasGradientAt_R2 (hf.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    dsimp only [jointPsi]; ring)) fun v ↦ ?_
  simp only [add_apply, smul_apply, PiLp.proj_apply,
    smul_eq_mul]
  ring

private lemma jointWitness_hessPsiMat (y : EuclideanSpace ℝ (Fin 2)) :
    jointWitnessProblem.hessPsiMat y = Matrix.diagonal ![3 * y 0 ^ 2 - 1, 1] := by
  have h0 := hasFDerivAt_coord (0 : Fin 2) y
  have h1 := hasFDerivAt_coord (1 : Fin 2) y
  have hg0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (z 0 ^ 2 - 1))
      ((3 * y 0 ^ 2 - 1) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      y := by
    refine (h0.fun_mul ((h0.pow 2).sub_const 1)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  have hM0 : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((3 * y 0 ^ 2 - 1) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v =
        (Matrix.diagonal ![3 * y 0 ^ 2 - 1, (1 : ℝ)]) 0 0 * v 0 +
          (Matrix.diagonal ![3 * y 0 ^ 2 - 1, (1 : ℝ)]) 0 1 * v 1 := fun v ↦ by
    simp only [smul_apply, PiLp.proj_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, zero_mul, add_zero]
  have hM1 : ∀ v : EuclideanSpace ℝ (Fin 2),
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v =
        (Matrix.diagonal ![3 * y 0 ^ 2 - 1, (1 : ℝ)]) 1 0 * v 0 +
          (Matrix.diagonal ![3 * y 0 ^ 2 - 1, (1 : ℝ)]) 1 1 * v 1 := fun v ↦ by
    simp only [PiLp.proj_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_mul, zero_add, one_mul]
  dsimp only [jointWitnessProblem]
  exact mkProblemId_hessPsiMat_of_hasFDerivAt jointPsi jointPhi
    (hasFDerivAt_gradR2 jointPsi_gradient hg0 h1 (Matrix.diagonal ![3 * y 0 ^ 2 - 1, 1]) hM0 hM1)

/-- Nonconvexity of `jointWitnessProblem`: `∇²ψ(0)` fails positive semidefiniteness. -/
theorem jointWitness_nonconvex :
    ¬ (jointWitnessProblem.hessPsiMat (jointWitnessProblem.affineMap (mkR2 0 0))).PosSemidef := by
  have haff : jointWitnessProblem.affineMap (mkR2 0 0) = mkR2 0 0 := by
    dsimp only [jointWitnessProblem]; exact mkProblemId_affineMap jointPsi jointPhi _
  rw [haff, jointWitness_hessPsiMat]
  intro hpsd
  have h := hpsd.dotProduct_mulVec_nonneg ![1, 0]
  simp [Matrix.diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mkR2_apply_0] at h
  linarith

private lemma jointWitness_gradF (x : EuclideanSpace ℝ (Fin 2)) :
    jointWitnessProblem.gradF x = mkR2 (x 0 * (x 0 ^ 2 - 1)) (x 1) := by
  dsimp only [jointWitnessProblem]
  rw [mkProblemId_gradF jointWitness_assumptionGeneral, mkProblemId_gradPsi_eq, jointPsi_gradient]

private lemma jointWitness_hessFMat (x : EuclideanSpace ℝ (Fin 2)) :
    jointWitnessProblem.hessFMat x = Matrix.diagonal ![3 * x 0 ^ 2 - 1, 1] := by
  rw [show jointWitnessProblem.hessFMat x = (mkProblemId jointPsi jointPhi).hessFMat x from rfl,
    mkProblemId_hessFMat jointWitness_assumptionGeneral]
  exact jointWitness_hessPsiMat x

private lemma jointWitness_phi :
    jointWitnessProblem.φ = fun y ↦ (jointPhi y : EReal) :=
  funext (mkProblemId_phi jointPsi jointPhi)

private lemma jointWitness_prox_eq_xStar {z : EuclideanSpace ℝ (Fin 2)}
    (hz0 : |z 0 - 1| ≤ 1) (hz1 : |z 1| ≤ 1) :
    jointWitnessProblem.prox z = mkR2 1 0 := by
  symm
  rw [jointWitnessProblem.eq_prox_iff_mem_subdifferential jointWitness_assumptionGeneral,
    jointWitness_phi, TauCeti.mem_subdifferential_coe_iff]
  intro x'
  rw [innerₗ_apply_apply, inner_R2]
  simp only [jointPhi, mkR2_apply_0, mkR2_apply_1, sub_self, abs_zero, add_zero, PiLp.sub_apply,
    zero_add, sub_zero]
  have h0 : (x' 0 - 1) * (z 0 - 1) ≤ |x' 0 - 1| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hz0 (abs_nonneg _)).trans_eq (mul_one _)))
  have h1 : x' 1 * z 1 ≤ |x' 1| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)).trans_eq (mul_one _)))
  linarith

private lemma jointWitness_proxRes_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (mkR2 1 0) (1 / 8)) :
    jointWitnessProblem.proxRes x = x - mkR2 1 0 := by
  have hx_dist : ‖x - mkR2 1 0‖ ≤ 1 / 8 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hx0 : |x 0 - 1| ≤ 1 / 8 := by
    simpa [mkR2_apply_0] using (abs_coord_le_norm (x - mkR2 1 0) 0).trans hx_dist
  have hlo : 7 / 8 ≤ x 0 := by linarith [(abs_le.mp hx0).1]
  have hhi : x 0 ≤ 9 / 8 := by linarith [(abs_le.mp hx0).2]
  have hz0 : |(x - jointWitnessProblem.gradF x) 0 - 1| ≤ 1 := by
    rw [PiLp.sub_apply, jointWitness_gradF, mkR2_apply_0]
    have hid : x 0 - x 0 * (x 0 ^ 2 - 1) - 1 = (x 0 - 1) * (1 - x 0 ^ 2 - x 0) := by ring
    have hfac : |1 - x 0 ^ 2 - x 0| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [hid, abs_mul]
    calc |x 0 - 1| * |1 - x 0 ^ 2 - x 0| ≤ (1 / 8) * 2 := by gcongr
      _ ≤ 1 := by norm_num
  have hz1 : |(x - jointWitnessProblem.gradF x) 1| ≤ 1 := by
    rw [PiLp.sub_apply, jointWitness_gradF, mkR2_apply_1, sub_self, abs_zero]; norm_num
  rw [CompositeProblem.proxRes_def, jointWitness_prox_eq_xStar hz0 hz1]

/-- Exact characterization `X* = {(1, 0)}` of strongly stationary points of
`jointWitnessProblem`. -/
theorem jointWitness_stronglyStationarySet :
    jointWitnessProblem.stronglyStationarySet = {mkR2 1 0} := by
  ext x
  rw [CompositeProblem.mem_stronglyStationarySet_iff, CompositeProblem.isStronglyStationary_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, _⟩
    have hsub := (jointWitnessProblem.isStationary_iff.mp hx).2
    rw [jointWitness_gradF, jointWitness_phi, TauCeti.mem_subdifferential_coe_iff] at hsub
    have hx0_test := hsub (mkR2 1 (x 1))
    simp only [jointPhi, map_sub, LinearMap.sub_apply, innerₗ_apply_apply, inner_neg_right,
      inner_R2, mkR2_apply_0, one_mul, mkR2_apply_1, neg_add_rev, add_sub_add_left_eq_sub,
      sub_neg_eq_add, sub_self, abs_zero, zero_add] at hx0_test
    have hx0 : x 0 = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hx0_test
        have hge : 1 ≤ x 0 * (x 0 ^ 2 - 1) := by nlinarith
        rcases le_or_gt (x 0) (-1) with hle1 | hgt1
        · nlinarith
        · rcases le_or_gt (x 0) (-1 / 2) with hle2 | hgt2
          · nlinarith
          · rcases le_or_gt (x 0) 0 with hle3 | hgt3 <;> nlinarith
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hx0_test
        have hfac : 0 < x 0 - 1 := sub_pos.mpr hgt
        have hsq : 0 < x 0 ^ 2 - 1 := by nlinarith
        have hpoly : 0 ≤ x 0 * (x 0 - 1) * (x 0 ^ 2 - 1) := by positivity
        have hid : -(x 0 * (x 0 ^ 2 - 1)) + x 0 * (x 0 * (x 0 ^ 2 - 1)) =
            x 0 * (x 0 - 1) * (x 0 ^ 2 - 1) := by ring
        linarith
    have hx1_test := hsub (mkR2 1 0)
    simp [innerₗ_apply_apply, inner_R2, mkR2_apply_0, mkR2_apply_1, hx0, jointPhi] at hx1_test
    have hx1_abs : |x 1| ≤ 0 := by nlinarith [mul_self_nonneg (x 1)]
    exact extR2 hx0 (by rw [mkR2_apply_1]; exact abs_nonpos_iff.mp hx1_abs)
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [jointWitnessProblem.isStationary_iff_proxRes_eq_zero jointWitness_assumptionGeneral,
        jointWitness_proxRes_ball (Metric.mem_closedBall_self (by norm_num)), sub_self]
    · have haff : jointWitnessProblem.affineMap (mkR2 1 0) = mkR2 1 0 := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_affineMap jointPsi jointPhi _
      rw [haff, jointWitness_hessPsiMat]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp only [Matrix.diagonal, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mkR2_apply_0]
        norm_num; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma jointWitness_run_proxRes (k : ℕ) :
    jointWitnessProblem.proxRes (jointWitnessRun.x k) = mkR2 (jointT k) 0 := by
  have heq : jointWitnessRun.x k - mkR2 1 0 = mkR2 (jointT k) 0 :=
    extR2 (by simp [jointWitnessRun, mkR2_apply_0]) (by simp [jointWitnessRun, mkR2_apply_1])
  have hx_ball : jointWitnessRun.x k ∈ Metric.closedBall (mkR2 1 0) (1 / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm, heq, norm_mkR2_zero (jointT_pos k).le]
    linarith [jointT_le k]
  rw [jointWitness_proxRes_ball hx_ball, heq]

private lemma jointWitness_norm_proxRes (k : ℕ) :
    ‖jointWitnessProblem.proxRes (jointWitnessRun.x k)‖ = jointT k := by
  rw [jointWitness_run_proxRes, norm_mkR2_zero (jointT_pos k).le]

private lemma jointWitness_regLambda (k : ℕ) :
    jointWitnessProblem.regLambda jointWitnessParams.a (jointWitnessRun.x k) = 0 := by
  have haff : jointWitnessProblem.affineMap (jointWitnessRun.x k) = jointWitnessRun.x k := by
    dsimp only [jointWitnessProblem]; exact mkProblemId_affineMap jointPsi jointPhi _
  rw [CompositeProblem.regLambda_def, haff, jointWitness_hessPsiMat, minEigenvalue_diag2]
  have h1 : (0 : ℝ) ≤ min (3 * (jointWitnessRun.x k 0) ^ 2 - 1) 1 := by
    refine le_min ?_ zero_le_one
    have hx0 : jointWitnessRun.x k 0 = 1 + jointT k := by simp [jointWitnessRun, mkR2_apply_0]
    rw [hx0]; nlinarith [jointT_pos k]
  rw [max_eq_left (neg_nonpos.mpr h1), mul_zero]

private lemma jointWitness_regG (k : ℕ) :
    jointWitnessProblem.regG jointWitnessParams.a (jointWitnessRun.mu k) (jointWitnessRun.x k) =
      Matrix.diagonal ![3 * (1 + jointT k) ^ 2 - 1 + jointWitnessRun.mu k,
        1 + jointWitnessRun.mu k] := by
  rw [CompositeProblem.regG_def, CompositeProblem.regH_def, jointWitness_hessFMat,
    jointWitness_regLambda k, zero_smul, add_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [jointWitnessRun, mkR2_apply_0]

private lemma jointWitness_step_inexact (k : ℕ) :
    jointWitnessProblem.InexactCriterion jointWitnessParams.alpha jointWitnessParams.theta
      jointWitnessParams.a jointWitnessParams.tau (jointWitnessRun.mu k) (jointWitnessRun.x k)
      (jointWitnessRun.xHat k) := by
  set t := jointT k with ht_def
  have ht_pos : 0 < t := jointT_pos k
  have ht_le : t ≤ 1 / 16 := jointT_le k
  have hmu_le : jointWitnessRun.mu k ≤ 1 / 4 := by
    dsimp only [jointWitnessRun]
    have hr := Real.rpow_le_rpow ht_pos.le ht_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h14 : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 4 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← ht_def]; linarith
  have hmu_pos : 0 < jointWitnessRun.mu k := Real.rpow_pos_of_pos (jointT_pos k) _
  set G := jointWitnessProblem.regG jointWitnessParams.a (jointWitnessRun.mu k)
    (jointWitnessRun.x k)
  set dVec := jointWitnessRun.xHat k - jointWitnessRun.x k
  have hd_eq : dVec = mkR2 (-(t * (1 - t))) 0 :=
    extR2 (by simp only [dVec, jointWitnessRun, PiLp.sub_apply, mkR2_apply_0, ← ht_def]; ring)
      (by simp only [dVec, jointWitnessRun, PiLp.sub_apply, mkR2_apply_1, sub_zero])
  have hGd_eq : G.toEuclideanLin dVec =
      mkR2 ((3 * (1 + t) ^ 2 - 1 + jointWitnessRun.mu k) * (-(t * (1 - t)))) 0 := by
    rw [show G = Matrix.diagonal ![3 * (1 + t) ^ 2 - 1 + jointWitnessRun.mu k,
        1 + jointWitnessRun.mu k] by rw [ht_def]; exact jointWitness_regG k,
      diag2_toEuclideanLin, hd_eq, mkR2_apply_0, mkR2_apply_1, mul_zero]
  set z := jointWitnessRun.xHat k - jointWitnessProblem.gradF (jointWitnessRun.x k) -
    G.toEuclideanLin dVec
  have hz_eq : z = mkR2 (1 + (2 * t ^ 2 - 4 * t ^ 3 - 3 * t ^ 4 +
      jointWitnessRun.mu k * t * (1 - t))) 0 := by
    apply extR2
    · change jointWitnessRun.xHat k 0 - jointWitnessProblem.gradF (jointWitnessRun.x k) 0 -
        G.toEuclideanLin dVec 0 = _
      rw [jointWitness_gradF, hGd_eq]
      simp only [jointWitnessRun, mkR2_apply_0, ← ht_def]; ring
    · change jointWitnessRun.xHat k 1 - jointWitnessProblem.gradF (jointWitnessRun.x k) 1 -
        G.toEuclideanLin dVec 1 = _
      rw [jointWitness_gradF, hGd_eq]; simp [jointWitnessRun, mkR2_apply_1]
  have hz0 : |z 0 - 1| ≤ 1 := by
    rw [hz_eq, mkR2_apply_0, add_sub_cancel_left]
    have hpoly : 0 ≤ 2 - 4 * t - 3 * t ^ 2 := by nlinarith
    have hp : 0 ≤ t ^ 2 * (2 - 4 * t - 3 * t ^ 2) := mul_nonneg (sq_nonneg t) hpoly
    have hm1 : 0 ≤ jointWitnessRun.mu k * t * (1 - t) :=
      mul_nonneg (mul_nonneg hmu_pos.le ht_pos.le) (by linarith)
    have hid : 2 * t ^ 2 - 4 * t ^ 3 - 3 * t ^ 4 = t ^ 2 * (2 - 4 * t - 3 * t ^ 2) := by ring
    have hpos : 0 ≤ 2 * t ^ 2 - 4 * t ^ 3 - 3 * t ^ 4 + jointWitnessRun.mu k * t * (1 - t) := by
      linarith [hp, hm1, hid]
    rw [abs_of_nonneg hpos]
    have ht2 : t ^ 2 ≤ (1 / 16) ^ 2 := by nlinarith
    have hm2 : jointWitnessRun.mu k * t * (1 - t) ≤ 1 / 4 * (1 / 16) := by nlinarith
    linarith [pow_nonneg ht_pos.le 3, pow_nonneg ht_pos.le 4]
  have hz1 : |z 1| ≤ 1 := by rw [hz_eq, mkR2_apply_1, abs_zero]; norm_num
  have hR_eq : jointWitnessProblem.subproblemRes jointWitnessParams.a (jointWitnessRun.mu k)
      (jointWitnessRun.x k) (jointWitnessRun.xHat k) = mkR2 (t ^ 2) 0 := by
    rw [CompositeProblem.subproblemRes_def]
    change jointWitnessRun.xHat k - jointWitnessProblem.prox z = _
    rw [jointWitness_prox_eq_xStar hz0 hz1]
    exact extR2 (by simp [jointWitnessRun, mkR2_apply_0, ← ht_def])
      (by simp [jointWitnessRun, mkR2_apply_1])
  rw [jointWitnessProblem.inexactCriterion_iff]
  refine ⟨?_, ?_⟩
  · rw [hR_eq, norm_mkR2_zero (sq_nonneg t), jointWitness_norm_proxRes, ← ht_def]
    dsimp only [jointWitnessParams]
    have hmin : min t (t ^ (1 + (1 / 2 : ℝ))) = t ^ (1 + (1 / 2 : ℝ)) :=
      min_eq_right (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos (by linarith)
          (by norm_num : (1 : ℝ) ≤ 1 + 1 / 2))
    have hsplit : t ^ 2 = t ^ (1 / 2 : ℝ) * t ^ (1 + (1 / 2 : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_add ht_pos]; ring_nf
    rw [hmin, hsplit]
    exact mul_le_mul_of_nonneg_right (hmu_le.trans (by norm_num)) (Real.rpow_nonneg ht_pos.le _)
  · have hobj : jointWitnessProblem.obj (jointWitnessRun.x k) =
        ((jointPsi (jointWitnessRun.x k) + jointPhi (jointWitnessRun.x k) : ℝ) : EReal) := by
      dsimp only [jointWitnessProblem]; exact mkProblemId_obj jointPsi jointPhi _
    have hq : jointWitnessProblem.regSubproblemObj jointWitnessParams.a (jointWitnessRun.mu k)
        (jointWitnessRun.x k) (jointWitnessRun.xHat k) =
        ((jointPsi (jointWitnessRun.x k) + (⟪jointWitnessProblem.gradF (jointWitnessRun.x k),
          dVec⟫_ℝ + (1 / 2 : ℝ) * ⟪dVec, G.toEuclideanLin dVec⟫_ℝ) +
          jointPhi (jointWitnessRun.xHat k) : ℝ) : EReal) := by
      have haff : jointWitnessProblem.affineMap (jointWitnessRun.x k) = jointWitnessRun.x k := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_affineMap jointPsi jointPhi _
      have hpsi : jointWitnessProblem.ψ (jointWitnessRun.x k) =
          (jointPsi (jointWitnessRun.x k) : EReal) := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_psi jointPsi jointPhi _
      have hphi : jointWitnessProblem.φ (jointWitnessRun.xHat k) =
          (jointPhi (jointWitnessRun.xHat k) : EReal) := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_phi jointPsi jointPhi _
      rw [CompositeProblem.regSubproblemObj_def, CompositeProblem.f_def, haff, hpsi, hphi,
        ← EReal.coe_add, ← EReal.coe_add]
    rw [hq, hobj, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinner_grad : ⟪jointWitnessProblem.gradF (jointWitnessRun.x k), dVec⟫_ℝ =
        -(t * (1 - t)) * (t * (1 + t) * (2 + t)) := by
      rw [inner_R2, jointWitness_gradF, hd_eq]
      simp only [jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def, mul_zero, add_zero]; ring
    have hinner_G : ⟪dVec, G.toEuclideanLin dVec⟫_ℝ =
        (3 * (1 + t) ^ 2 - 1 + jointWitnessRun.mu k) * (t * (1 - t)) ^ 2 := by
      rw [hGd_eq, hd_eq, inner_R2]
      simp only [mkR2_apply_0, mkR2_apply_1, mul_zero, add_zero]; ring
    have hd_sq : ‖dVec‖ ^ 2 = (t * (1 - t)) ^ 2 := by rw [hd_eq, norm_mkR2_sq]; ring
    have hphi_x : jointPhi (jointWitnessRun.x k) = t := by
      simp [jointPhi, jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def, abs_of_pos ht_pos]
    have hphi_hat : jointPhi (jointWitnessRun.xHat k) = t ^ 2 := by
      simp [jointPhi, jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def]
    rw [hinner_grad, hinner_G, hd_sq, hphi_x, hphi_hat]
    dsimp only [jointWitnessParams]
    have h1t : 0 ≤ t * (1 - t) := mul_nonneg ht_pos.le (by linarith)
    have hneg_g : -(t * (1 - t)) * (t * (1 + t) * (2 + t)) ≤ 0 := by
      have : 0 ≤ t * (1 + t) * (2 + t) := by positivity
      nlinarith
    have hcoeff : (1 / 2 : ℝ) * (3 * (1 + t) ^ 2 - 1 + jointWitnessRun.mu k) +
        (1 / 2 * jointWitnessRun.mu k / 2) ≤ 3 / 2 := by nlinarith
    have hquad := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (t * (1 - t)))
    nlinarith

private lemma jointWitness_highlySuccessful (k : ℕ) :
    IsHighlySuccessful jointWitnessProblem jointWitnessParams jointWitnessRun k := by
  set t := jointT k with ht_def
  have ht_pos : 0 < t := jointT_pos k
  have ht_le : t ≤ 1 / 16 := jointT_le k
  set dVec := jointWitnessRun.d k
  have hd_eq : dVec = mkR2 (-(t * (1 - t))) 0 :=
    extR2 (by simp only [dVec, AlgorithmRun.d_def, jointWitnessRun, PiLp.sub_apply,
        mkR2_apply_0, ← ht_def]; ring)
      (by simp only [dVec, AlgorithmRun.d_def, jointWitnessRun, PiLp.sub_apply,
        mkR2_apply_1, sub_zero])
  have hphi_x : jointPhi (jointWitnessRun.x k) = t := by
    simp [jointPhi, jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def, abs_of_pos ht_pos]
  have hphi_hat : jointPhi (jointWitnessRun.xHat k) = t ^ 2 := by
    simp [jointPhi, jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def]
  have hpred_eq : jointWitnessProblem.pred (jointWitnessRun.x k) (jointWitnessRun.xHat k) =
      (t * (1 - t)) * (1 + t * (1 + t) * (2 + t) -
        (1 / 2 : ℝ) * (3 * (1 + t) ^ 2 - 1) * (t * (1 - t))) := by
    have hobj_x : jointWitnessProblem.obj (jointWitnessRun.x k) =
        ((jointPsi (jointWitnessRun.x k) + jointPhi (jointWitnessRun.x k) : ℝ) : EReal) := by
      dsimp only [jointWitnessProblem]; exact mkProblemId_obj jointPsi jointPhi _
    have hq_eq : jointWitnessProblem.quadSubproblemObj (jointWitnessRun.x k)
        (jointWitnessRun.xHat k) =
        ((jointPsi (jointWitnessRun.x k) +
          (⟪jointWitnessProblem.gradF (jointWitnessRun.x k),
              jointWitnessRun.xHat k - jointWitnessRun.x k⟫_ℝ +
            (1 / 2 : ℝ) * ⟪jointWitnessRun.xHat k - jointWitnessRun.x k,
              (jointWitnessProblem.hessFMat (jointWitnessRun.x k)).toEuclideanLin
                (jointWitnessRun.xHat k - jointWitnessRun.x k)⟫_ℝ) : ℝ) : EReal) +
          (jointPhi (jointWitnessRun.xHat k) : EReal) := by
      have haff : jointWitnessProblem.affineMap (jointWitnessRun.x k) = jointWitnessRun.x k := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_affineMap jointPsi jointPhi _
      have hpsi : jointWitnessProblem.ψ (jointWitnessRun.x k) =
          (jointPsi (jointWitnessRun.x k) : EReal) := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_psi jointPsi jointPhi _
      have hphi : jointWitnessProblem.φ (jointWitnessRun.xHat k) =
          (jointPhi (jointWitnessRun.xHat k) : EReal) := by
        dsimp only [jointWitnessProblem]; exact mkProblemId_phi jointPsi jointPhi _
      rw [CompositeProblem.quadSubproblemObj_def, CompositeProblem.f_def, haff, hpsi, hphi,
        ← EReal.coe_add]
    rw [CompositeProblem.pred_def, hobj_x, hq_eq, ← EReal.coe_add, ← EReal.coe_sub,
      EReal.toReal_coe]
    have hd_sub : jointWitnessRun.xHat k - jointWitnessRun.x k = dVec := rfl
    have hgrad : ⟪jointWitnessProblem.gradF (jointWitnessRun.x k),
        jointWitnessRun.xHat k - jointWitnessRun.x k⟫_ℝ =
        -(t * (1 - t)) * (t * (1 + t) * (2 + t)) := by
      rw [hd_sub, hd_eq, inner_R2, jointWitness_gradF]
      simp only [jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def, mul_zero, add_zero]; ring
    have hhess : ⟪jointWitnessRun.xHat k - jointWitnessRun.x k,
        (jointWitnessProblem.hessFMat (jointWitnessRun.x k)).toEuclideanLin
          (jointWitnessRun.xHat k - jointWitnessRun.x k)⟫_ℝ =
        (3 * (1 + t) ^ 2 - 1) * (t * (1 - t)) ^ 2 := by
      rw [hd_sub, hd_eq, jointWitness_hessFMat, diag2_toEuclideanLin, inner_R2]
      simp only [jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def, mul_zero, add_zero]; ring
    rw [hgrad, hhess, hphi_x, hphi_hat]; ring
  have hared_eq : jointWitnessProblem.ared (jointWitnessRun.x k) (jointWitnessRun.xHat k) =
      (t ^ 2 * (2 + t) ^ 2 - t ^ 4 * (2 + t ^ 2) ^ 2) / 4 + t * (1 - t) := by
    have hx_obj : jointWitnessProblem.obj (jointWitnessRun.x k) =
        ((jointPsi (jointWitnessRun.x k) + jointPhi (jointWitnessRun.x k) : ℝ) : EReal) := by
      dsimp only [jointWitnessProblem]; exact mkProblemId_obj jointPsi jointPhi _
    have hhat_obj : jointWitnessProblem.obj (jointWitnessRun.xHat k) =
        ((jointPsi (jointWitnessRun.xHat k) +
          jointPhi (jointWitnessRun.xHat k) : ℝ) : EReal) := by
      dsimp only [jointWitnessProblem]; exact mkProblemId_obj jointPsi jointPhi _
    rw [CompositeProblem.ared_def, hx_obj, hhat_obj, ← EReal.coe_sub, EReal.toReal_coe,
      hphi_x, hphi_hat]
    have hx_psi : jointPsi (jointWitnessRun.x k) = t ^ 2 * (2 + t) ^ 2 / 4 := by
      simp [jointPsi, jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def]; ring
    have hhat_psi : jointPsi (jointWitnessRun.xHat k) = t ^ 4 * (2 + t ^ 2) ^ 2 / 4 := by
      simp [jointPsi, jointWitnessRun, mkR2_apply_0, mkR2_apply_1, ← ht_def]; ring
    rw [hx_psi, hhat_psi]; ring
  have h1t_pos : 0 < t * (1 - t) := mul_pos ht_pos (by linarith)
  have hpoly : t * (1 + t) * (2 + t) - (1 / 2 : ℝ) * (3 * (1 + t) ^ 2 - 1) * (t * (1 - t)) =
      t + t ^ 2 + 5 / 2 * t ^ 3 + 3 / 2 * t ^ 4 := by ring
  have hpred_lb : t * (1 - t) ≤
      jointWitnessProblem.pred (jointWitnessRun.x k) (jointWitnessRun.xHat k) := by
    rw [hpred_eq, add_sub_assoc, hpoly]
    have : 0 ≤ t * (1 - t) * (t + t ^ 2 + 5 / 2 * t ^ 3 + 3 / 2 * t ^ 4) := by positivity
    linarith
  have ht2 : t ^ 2 ≤ (1 / 16) ^ 2 := by nlinarith
  have hpred_ub : jointWitnessProblem.pred (jointWitnessRun.x k) (jointWitnessRun.xHat k) ≤
      (19 / 16) * (t * (1 - t)) := by
    rw [hpred_eq, add_sub_assoc, hpoly]
    have ht3 : t ^ 3 ≤ (1 / 16) ^ 3 := by nlinarith
    have ht4 : t ^ 4 ≤ (1 / 16) ^ 4 := by nlinarith
    have hid : 1 + (t + t ^ 2 + 5 / 2 * t ^ 3 + 3 / 2 * t ^ 4) ≤ 19 / 16 := by linarith
    exact (mul_le_mul_of_nonneg_left hid h1t_pos.le).trans_eq (mul_comm _ _)
  have hpred_pos : 0 < jointWitnessProblem.pred (jointWitnessRun.x k) (jointWitnessRun.xHat k) :=
    h1t_pos.trans_le hpred_lb
  have hared_lb : t * (1 - t) ≤
      jointWitnessProblem.ared (jointWitnessRun.x k) (jointWitnessRun.xHat k) := by
    rw [hared_eq]
    have hfac : t ^ 2 * (2 + t) ^ 2 - t ^ 4 * (2 + t ^ 2) ^ 2 =
        t ^ 2 * ((2 + t) ^ 2 - t ^ 2 * (2 + t ^ 2) ^ 2) := by ring
    have hinner : 0 ≤ (2 + t) ^ 2 - t ^ 2 * (2 + t ^ 2) ^ 2 := by
      have : (2 + t ^ 2) ^ 2 ≤ 9 := by nlinarith
      nlinarith
    have : 0 ≤ t ^ 2 * (2 + t) ^ 2 - t ^ 4 * (2 + t ^ 2) ^ 2 :=
      hfac ▸ mul_nonneg (sq_nonneg t) hinner
    linarith
  have hrho_gt : (1 / 2 : ℝ) <
      jointWitnessProblem.rho (jointWitnessRun.x k) (jointWitnessRun.xHat k) := by
    rw [CompositeProblem.rho_def, lt_div_iff₀ hpred_pos]
    nlinarith [hpred_ub, hared_lb]
  have hsafe : jointWitnessParams.pMin * (1 - jointWitnessParams.theta) * ‖dVec‖ *
      min ‖jointWitnessProblem.proxRes (jointWitnessRun.x k)‖
        (‖jointWitnessProblem.proxRes (jointWitnessRun.x k)‖ ^ jointWitnessParams.kappa) <
      jointWitnessProblem.pred (jointWitnessRun.x k) (jointWitnessRun.xHat k) := by
    have hd_norm : ‖dVec‖ = t * (1 - t) := by
      rw [hd_eq, ← Real.sqrt_sq (norm_nonneg _), norm_mkR2_sq, neg_sq, zero_pow two_ne_zero,
        add_zero, Real.sqrt_sq h1t_pos.le]
    rw [hd_norm, jointWitness_norm_proxRes, ← ht_def]
    dsimp only [jointWitnessParams]
    have hmin_le : min t (t ^ (2 : ℝ)) ≤ 1 := (min_le_left _ _).trans (by linarith)
    have hprod : (1 / 8 : ℝ) * (1 - 1 / 2) * (t * (1 - t)) * min t (t ^ (2 : ℝ)) ≤
        (1 / 16) * (t * (1 - t)) :=
      (mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans_eq (by ring)
    linarith [hprod, hpred_lb]
  refine ⟨?_, hrho_gt⟩
  rw [isUnsuccessful_iff, not_or]
  refine ⟨not_le.mpr hsafe, not_le.mpr ?_⟩
  dsimp only [jointWitnessParams] at hrho_gt ⊢; linarith

/-- Trajectory compliance verification for `jointWitnessRun`. -/
theorem jointWitness_follows :
    jointWitnessRun.Follows jointWitnessProblem jointWitnessParams where
  x0_mem_domPhi := by
    dsimp only [jointWitnessProblem]; rw [mkProblemId_domPhi]; exact Set.mem_univ _
  nu0_eq := rfl
  rBar0_eq := by rw [jointWitness_norm_proxRes]; rfl
  mu0_eq := by dsimp only [jointWitnessRun, jointWitnessParams]; rw [one_mul]
  inexact_step := jointWitness_step_inexact
  x_succ_of_unsuccessful k h := absurd h (jointWitness_highlySuccessful k).1
  x_succ_of_not_unsuccessful k _ :=
    extR2 (by simp [jointWitnessRun, mkR2_apply_0, jointT_succ])
      (by simp [jointWitnessRun, mkR2_apply_1])
  nu_succ_of_unsuccessful k h := absurd h (jointWitness_highlySuccessful k).1
  nu_succ_of_successful k _ hle := absurd (jointWitness_highlySuccessful k).2 (not_lt_of_ge hle)
  nu_succ_of_highlySuccessful _ _ := by dsimp only [jointWitnessRun, jointWitnessParams]; norm_num
  rBar_succ_of_le k _ := (jointWitness_norm_proxRes (k + 1)).symm
  rBar_succ_of_gt k hgt := by
    exfalso
    rw [jointWitness_norm_proxRes, jointT_succ] at hgt
    dsimp only [jointWitnessRun, jointWitnessParams] at hgt
    nlinarith [jointT_pos k, jointT_le k]
  mu_succ _ := by dsimp only [jointWitnessRun, jointWitnessParams]; rw [one_mul]

private lemma jointWitness_kSet_eq_univ :
    KSet jointWitnessProblem jointWitnessParams jointWitnessRun = Set.univ := by
  ext k
  refine ⟨fun _ ↦ Set.mem_univ k, fun _ ↦ ?_⟩
  cases k with
  | zero => exact zero_mem_KSet _ _ _
  | succ m =>
    rw [succ_mem_KSet_iff, jointWitness_norm_proxRes, jointT_succ]
    dsimp only [jointWitnessRun, jointWitnessParams]
    nlinarith [jointT_pos m, jointT_le m]

/-- Local Lipschitz and Hölder error-bound verification for `jointWitnessProblem`. -/
theorem jointWitness_assumptionLocal :
    AssumptionLocal jointWitnessProblem Set.univ jointWitnessParams jointWitnessRun
      (mkR2 1 0) (1 / 8) 7 1 1 where
  xStar_mem := by simp [jointWitness_stronglyStationarySet]
  clusterPt_xStar := by
    rw [jointWitness_kSet_eq_univ, Filter.principal_univ, inf_top_eq]
    refine Filter.Tendsto.mapClusterPt (tendsto_iff_dist_tendsto_zero.mpr ?_)
    have ht_tend : Tendsto jointT atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ (jointT_pos k).le)
        (fun k ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine ht_tend.congr fun k ↦ ?_
    have hx : jointWitnessRun.x k - mkR2 1 0 = mkR2 (jointT k) 0 :=
      extR2 (by simp [jointWitnessRun, mkR2_apply_0]) (by simp [jointWitnessRun, mkR2_apply_1])
    rw [dist_eq_norm, hx, norm_mkR2_zero (jointT_pos k).le]
  eps_pos := by norm_num
  lPsi_pos := by norm_num
  hessPsi_lipschitz := by
    intro x hx y hy
    have haff : ∀ z, jointWitnessProblem.affineMap z = z := fun z ↦ by
      dsimp only [jointWitnessProblem]; exact mkProblemId_affineMap jointPsi jointPhi z
    rw [haff x, haff y, jointWitness_hessPsiMat, jointWitness_hessPsiMat]
    have hsub : Matrix.diagonal ![3 * x 0 ^ 2 - 1, 1] - Matrix.diagonal ![3 * y 0 ^ 2 - 1, 1] =
        Matrix.diagonal ![3 * (x 0 ^ 2 - y 0 ^ 2), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    rw [hsub, Matrix.l2_opNorm_diagonal]
    have hpi : ‖![3 * (x 0 ^ 2 - y 0 ^ 2), 0]‖ = |3 * (x 0 ^ 2 - y 0 ^ 2)| := by
      rw [Pi.norm_def]
      have hs : Finset.univ.sup (fun i : Fin 2 ↦ ‖![3 * (x 0 ^ 2 - y 0 ^ 2), 0] i‖₊) =
          ‖3 * (x 0 ^ 2 - y 0 ^ 2)‖₊ := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
          (Finset.le_sup (f := fun i : Fin 2 ↦ ‖![3 * (x 0 ^ 2 - y 0 ^ 2), 0] i‖₊)
            (Finset.mem_univ (0 : Fin 2)))
        fin_cases i
        · exact le_rfl
        · simp
      rw [hs]; rfl
    rw [hpi]
    have hx0 : |x 0 - 1| ≤ 1 / 8 := by
      simpa [mkR2_apply_0] using (abs_coord_le_norm (x - mkR2 1 0) 0).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx.1)
    have hy0 : |y 0 - 1| ≤ 1 / 8 := by
      simpa [mkR2_apply_0] using (abs_coord_le_norm (y - mkR2 1 0) 0).trans
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy.1)
    have hsum : |x 0 + y 0| ≤ 9 / 4 := abs_le.mpr ⟨by
      linarith [(abs_le.mp hx0).1, (abs_le.mp hy0).1], by
      linarith [(abs_le.mp hx0).2, (abs_le.mp hy0).2]⟩
    have hdiff : |x 0 - y 0| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 0
    rw [show 3 * (x 0 ^ 2 - y 0 ^ 2) = 3 * (x 0 + y 0) * (x 0 - y 0) by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |x 0 + y 0| * |x 0 - y 0| ≤ 3 * (9 / 4) * ‖x - y‖ := by gcongr
      _ ≤ 7 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
  beta_pos := by norm_num
  max_delta_lt_q := by dsimp only [jointWitnessParams]; norm_num
  error_bound := fun x hx ↦ by
    rw [jointWitness_stronglyStationarySet, Metric.infDist_singleton, dist_eq_norm,
      jointWitness_proxRes_ball hx.1, one_mul, Real.rpow_one]

/-- Distance-rate exponent condition `1 / (1 + δ) < q` for `jointWitnessParams`. -/
theorem jointWitness_corollary_hyp : 1 / (1 + jointWitnessParams.delta) < (1 : ℝ) := by
  dsimp only [jointWitnessParams]; norm_num

/-- Joint end-to-end instantiation of local superlinear iterate and distance convergence on
`jointWitnessProblem`. -/
theorem jointWitness_theorem17_and_corollary :
    Tendsto jointWitnessRun.x atTop (𝓝 (mkR2 1 0)) ∧
      Tendsto (fun k ↦ Metric.infDist (jointWitnessRun.x k)
        jointWitnessProblem.stronglyStationarySet) atTop (𝓝 0) := by
  have hcor := jointWitness_follows.tendsto_infDist_superlinear_of_inv_add_delta_lt
    jointWitness_assumptionGeneral jointWitness_admissible jointWitness_assumptionLocal
    jointWitness_corollary_hyp
  exact ⟨hcor.2.1, hcor.2.2.2.1⟩

end JointWitness

section StationaritySeparations

/-- 1D smooth composite problem `ψ(y) = exp(y₀)`, `φ = 0` with empty stationary set `S*` and
empty strongly stationary set `X*`. -/
noncomputable def emptyStatProblem : CompositeProblem 1 1 :=
  mkProblemId (fun y ↦ Real.exp (y 0)) (fun _ ↦ 0)

private lemma emptyStatPsi_contDiff :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (y 0)) := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦
    Real.exp (EuclideanSpace.proj (0 : Fin 1) y)
  fun_prop

/-- Standing assumption verification for `emptyStatProblem`. -/
theorem emptyStat_assumptionGeneral : AssumptionGeneral emptyStatProblem Set.univ :=
  assumptionGeneral_mkProblemId_zero _ emptyStatPsi_contDiff emptyStatPsi_contDiff.continuous 0
    fun y ↦ (Real.exp_pos (y 0)).le

/-- `emptyStatProblem` has no stationary points (`S* = ∅`). -/
theorem emptyStat_stationarySet_eq_empty : emptyStatProblem.stationarySet = ∅ := by
  ext x
  rw [CompositeProblem.mem_stationarySet_iff,
    emptyStatProblem.isStationary_iff_proxRes_eq_zero emptyStat_assumptionGeneral,
    Set.mem_empty_iff_false, iff_false]
  dsimp only [emptyStatProblem]
  rw [mkProblemId_proxRes_zero emptyStat_assumptionGeneral,
    mkProblemId_gradF emptyStat_assumptionGeneral, mkProblemId_gradPsi_eq]
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (z 0))
      (Real.exp (x 0) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
      x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
  rw [hasGradientAt_R1 (g0 := Real.exp (x 0)) hf fun v ↦ by
    simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]]
  intro h
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  rw [mkR1_apply_0, PiLp.zero_apply] at hc
  exact (Real.exp_pos (x 0)).ne' hc

/-- `emptyStatProblem` has no strongly stationary points (`X* = ∅`). -/
theorem emptyStat_stronglyStationarySet_eq_empty :
    emptyStatProblem.stronglyStationarySet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hmem : x ∈ emptyStatProblem.stationarySet := hx.1
  rw [emptyStat_stationarySet_eq_empty] at hmem
  exact hmem

/-- 1D smooth composite problem `ψ(y) = (1 + y₀²)⁻¹`, `φ = 0` with `S* = {0}` and `X* = ∅`. -/
noncomputable def statOnlyProblem : CompositeProblem 1 1 :=
  mkProblemId (fun y ↦ (1 + y 0 ^ 2)⁻¹) (fun _ ↦ 0)

private lemma statOnlyPsi_contDiff :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 + y 0 ^ 2)⁻¹) := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦
    (1 + (EuclideanSpace.proj (0 : Fin 1) y) ^ 2)⁻¹
  refine ContDiff.inv (by fun_prop) fun y ↦ ?_
  have : 0 < 1 + (EuclideanSpace.proj (0 : Fin 1) y) ^ 2 := by positivity
  exact this.ne'

/-- Standing assumption verification for `statOnlyProblem`. -/
theorem statOnly_assumptionGeneral : AssumptionGeneral statOnlyProblem Set.univ :=
  assumptionGeneral_mkProblemId_zero _ statOnlyPsi_contDiff statOnlyPsi_contDiff.continuous 0
    fun y ↦ by positivity

private lemma statOnly_gradF (x : EuclideanSpace ℝ (Fin 1)) :
    statOnlyProblem.gradF x = mkR1 (-(2 * x 0) / (1 + x 0 ^ 2) ^ 2) := by
  dsimp only [statOnlyProblem]
  rw [mkProblemId_gradF statOnly_assumptionGeneral, mkProblemId_gradPsi_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (-(2 * x 0) / (1 + x 0 ^ 2) ^ 2) (x 0) := by
    have hpos : 0 < 1 + x 0 ^ 2 := by positivity
    exact (((((hasDerivAt_id (x 0)).fun_pow 2).const_add 1).fun_inv hpos.ne').congr_deriv (by
      simp only [id_eq]; ring))
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 + z 0 ^ 2)⁻¹)
      ((-(2 * x 0) / (1 + x 0 ^ 2) ^ 2) •
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
    simpa [Function.comp_def] using hd.comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
  exact hasGradientAt_R1 hf fun v ↦ by simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]

/-- `statOnlyProblem` has stationary point `0` (`S* ≠ ∅`). -/
theorem statOnly_stationarySet_nonempty : statOnlyProblem.stationarySet.Nonempty := by
  refine ⟨0, ?_⟩
  rw [CompositeProblem.mem_stationarySet_iff,
    statOnlyProblem.isStationary_iff_proxRes_eq_zero statOnly_assumptionGeneral]
  have hpr : statOnlyProblem.proxRes 0 = statOnlyProblem.gradF 0 := by
    dsimp only [statOnlyProblem]; exact mkProblemId_proxRes_zero statOnly_assumptionGeneral 0
  rw [hpr, statOnly_gradF]
  exact extR1 (by simp [mkR1_apply_0])

/-- Every stationary point of `statOnlyProblem` equals `0` and has negative Hessian `-2`, so
`X* = ∅`. -/
theorem statOnly_stronglyStationarySet_eq_empty :
    statOnlyProblem.stronglyStationarySet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx_stat, hx_psd⟩ ↦ ?_
  have hr0 : statOnlyProblem.proxRes x = 0 :=
    (statOnlyProblem.isStationary_iff_proxRes_eq_zero statOnly_assumptionGeneral).mp hx_stat
  have hpr : statOnlyProblem.proxRes x = statOnlyProblem.gradF x := by
    dsimp only [statOnlyProblem]; exact mkProblemId_proxRes_zero statOnly_assumptionGeneral x
  rw [hpr, statOnly_gradF] at hr0
  have hx0 : x 0 = 0 := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hr0
    rw [mkR1_apply_0, PiLp.zero_apply, div_eq_zero_iff] at hc
    have hden : (1 + x 0 ^ 2) ^ 2 ≠ 0 := by positivity
    rcases hc with hnum | hden0
    · linarith
    · exact absurd hden0 hden
  have hxeq : x = 0 := extR1 hx0
  subst hxeq
  have hg : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradient (fun y ↦ (1 + y 0 ^ 2)⁻¹) z = mkR1 (-(2 * z 0) / (1 + z 0 ^ 2) ^ 2) := fun z ↦ by
    have h := statOnly_gradF z
    dsimp only [statOnlyProblem] at h
    rwa [mkProblemId_gradF statOnly_assumptionGeneral, mkProblemId_gradPsi_eq] at h
  have hd2 : HasDerivAt (fun t : ℝ ↦ -(2 * t) / (1 + t ^ 2) ^ 2) (-2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ -(2 * t)) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp only [id_eq]; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) 0 0 := by
      have h0 : HasDerivAt ((fun t : ℝ ↦ 1 + t ^ 2) ^ 2) 0 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).pow 2
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hnum.div hden (by norm_num)).congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(2 * z 0) / (1 + z 0 ^ 2) ^ 2)
      ((-2 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) 0 := by
    simpa [Function.comp_def] using hd2.comp_hasFDerivAt 0 (hasFDerivAt_coord 0 0)
  have hhess : statOnlyProblem.hessPsiMat (statOnlyProblem.affineMap 0) =
      Matrix.diagonal ![(-2 : ℝ)] := by
    dsimp only [statOnlyProblem]
    rw [mkProblemId_affineMap]
    exact mkProblemId_hessPsiMat_of_hasFDerivAt _ _
      (hasFDerivAt_gradR1 hg hf2 (-2) fun v ↦ by
        simp only [smul_apply, PiLp.proj_apply, smul_eq_mul])
  rw [hhess] at hx_psd
  have h := hx_psd.dotProduct_mulVec_nonneg ![1]
  simp [Matrix.diagonal, Matrix.mulVec, dotProduct] at h
  linarith

/-- 1D composite problem `ψ(y) = -y₀² / 2 + y₀⁴ / 4`, `φ(x) = 2 |x₀|` witnessing a local
minimizer that is not strongly stationary. -/
noncomputable def localMinNotStrongProblem : CompositeProblem 1 1 :=
  mkProblemId (fun y ↦ -y 0 ^ 2 / 2 + y 0 ^ 4 / 4) (fun x ↦ 2 * |x 0|)

private lemma localMinNotStrongPsi_contDiff :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ -y 0 ^ 2 / 2 + y 0 ^ 4 / 4) := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦
    -(EuclideanSpace.proj (0 : Fin 1) y) ^ 2 / 2 + (EuclideanSpace.proj (0 : Fin 1) y) ^ 4 / 4
  fun_prop

private lemma localMinNotStrongPhi_convexOn :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * |x 0|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have habs : |a * x 0 + b * y 0| ≤ a * |x 0| + b * |y 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

private lemma localMinNotStrongPhi_continuous :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * |x 0|) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
    2 * |EuclideanSpace.proj (0 : Fin 1) x|
  fun_prop

/-- Standing assumption verification for `localMinNotStrongProblem`. -/
theorem localMinNotStrong_assumptionGeneral :
    AssumptionGeneral localMinNotStrongProblem Set.univ :=
  assumptionGeneral_mkProblemId _ _ localMinNotStrongPsi_contDiff
    localMinNotStrongPsi_contDiff.continuous localMinNotStrongPhi_convexOn
    localMinNotStrongPhi_continuous (-1) fun x ↦ by
    have h1 : 0 ≤ (x 0 ^ 2 - 1) ^ 2 / 4 + 3 / 4 := by positivity
    have h2 : 0 ≤ 2 * |x 0| := by positivity
    linarith

/-- `x = 0` is a local minimizer (hence stationary) of `localMinNotStrongProblem`. -/
theorem localMinNotStrong_isLocalMin : IsLocalMin localMinNotStrongProblem.obj 0 := by
  refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
    fun x hx ↦ ?_⟩
  have hx0 : |x 0| ≤ 1 := by
    have := abs_coord_le_norm x 0
    have hbd : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    linarith
  have hobj0 : localMinNotStrongProblem.obj 0 = ((0 : ℝ) : EReal) := by
    dsimp only [localMinNotStrongProblem]; rw [mkProblemId_obj]; simp
  have hobjx : localMinNotStrongProblem.obj x =
      ((-x 0 ^ 2 / 2 + x 0 ^ 4 / 4 + 2 * |x 0| : ℝ) : EReal) := by
    dsimp only [localMinNotStrongProblem]; exact mkProblemId_obj _ _ x
  rw [hobj0, hobjx, EReal.coe_le_coe_iff]
  have hsq : x 0 ^ 2 ≤ |x 0| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x 0)]
  have hx4 : 0 ≤ x 0 ^ 4 := by positivity
  linarith [abs_nonneg (x 0)]

/-- `x = 0` is not strongly stationary for `localMinNotStrongProblem` because `∇²ψ(0) = -1`. -/
theorem localMinNotStrong_not_isStronglyStationary :
    ¬ localMinNotStrongProblem.IsStronglyStationary 0 := by
  intro hstrong
  have hg : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradient (fun y ↦ -y 0 ^ 2 / 2 + y 0 ^ 4 / 4) z = mkR1 (-z 0 + z 0 ^ 3) := fun z ↦ by
    have h0 := hasFDerivAt_coord (0 : Fin 1) z
    have hf := (((h0.pow 2).const_mul (1 / 2 : ℝ)).neg).fun_add ((h0.pow 4).const_mul (1 / 4 : ℝ))
    refine hasGradientAt_R1 (hf.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Pi.neg_apply]; ring)) fun v ↦ ?_
    simp only [add_apply, neg_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z 0 + z 0 ^ 3)
      ((-1 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) 0 := by
    have h0 := hasFDerivAt_coord (0 : Fin 1) (0 : EuclideanSpace ℝ (Fin 1))
    refine (h0.neg.fun_add (h0.pow 3)).congr_fderiv ?_
    ext v; simp [neg_apply]
  have hhess : localMinNotStrongProblem.hessPsiMat (localMinNotStrongProblem.affineMap 0) =
      Matrix.diagonal ![(-1 : ℝ)] := by
    dsimp only [localMinNotStrongProblem]
    rw [mkProblemId_affineMap]
    exact mkProblemId_hessPsiMat_of_hasFDerivAt _ _
      (hasFDerivAt_gradR1 hg hfd (-1) fun v ↦ by
        simp only [smul_apply, PiLp.proj_apply, smul_eq_mul])
  have hpsd := hstrong.2
  rw [hhess] at hpsd
  have h := hpsd.dotProduct_mulVec_nonneg ![1]
  simp [Matrix.diagonal, Matrix.mulVec, dotProduct] at h
  linarith

/-- 1D smooth composite problem `ψ(y) = y₀⁴ + y₀³`, `φ = 0` witnessing a strongly stationary
point `0` that is not a local minimizer. -/
noncomputable def strongNotLocalMinProblem : CompositeProblem 1 1 :=
  mkProblemId (fun y ↦ y 0 ^ 4 + y 0 ^ 3) (fun _ ↦ 0)

private lemma strongNotLocalMinPsi_contDiff :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 4 + y 0 ^ 3) := by
  change ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 1) ↦
    (EuclideanSpace.proj (0 : Fin 1) y) ^ 4 + (EuclideanSpace.proj (0 : Fin 1) y) ^ 3
  fun_prop

/-- Standing assumption verification for `strongNotLocalMinProblem`. -/
theorem strongNotLocalMin_assumptionGeneral :
    AssumptionGeneral strongNotLocalMinProblem Set.univ :=
  assumptionGeneral_mkProblemId_zero _ strongNotLocalMinPsi_contDiff
    strongNotLocalMinPsi_contDiff.continuous (-1) fun y ↦ by
    have hid : y 0 ^ 4 + y 0 ^ 3 + 1 =
        (y 0 ^ 2 + y 0 / 2 - 1 / 4) ^ 2 + (y 0 + 1 / 2) ^ 2 / 4 + 7 / 8 := by ring
    have hpos : 0 ≤ (y 0 ^ 2 + y 0 / 2 - 1 / 4) ^ 2 + (y 0 + 1 / 2) ^ 2 / 4 + 7 / 8 := by
      positivity
    linarith

/-- `x = 0` is strongly stationary for `strongNotLocalMinProblem`. -/
theorem strongNotLocalMin_isStronglyStationary :
    strongNotLocalMinProblem.IsStronglyStationary 0 := by
  have hg : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradient (fun y ↦ y 0 ^ 4 + y 0 ^ 3) z = mkR1 (4 * z 0 ^ 3 + 3 * z 0 ^ 2) := fun z ↦ by
    have h0 := hasFDerivAt_coord (0 : Fin 1) z
    have hf := (h0.pow 4).fun_add (h0.pow 3)
    refine hasGradientAt_R1 hf fun v ↦ ?_
    simp only [add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [strongNotLocalMinProblem.isStationary_iff_proxRes_eq_zero
      strongNotLocalMin_assumptionGeneral]
    dsimp only [strongNotLocalMinProblem]
    rw [mkProblemId_proxRes_zero strongNotLocalMin_assumptionGeneral,
      mkProblemId_gradF strongNotLocalMin_assumptionGeneral, mkProblemId_gradPsi_eq, hg]
    exact extR1 (by simp [mkR1_apply_0])
  · have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 4 * z 0 ^ 3 + 3 * z 0 ^ 2)
        ((0 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) 0 := by
      have h0 := hasFDerivAt_coord (0 : Fin 1) (0 : EuclideanSpace ℝ (Fin 1))
      refine (((h0.pow 3).const_mul 4).fun_add ((h0.pow 2).const_mul 3)).congr_fderiv ?_
      ext v; simp
    have hhess : strongNotLocalMinProblem.hessPsiMat (strongNotLocalMinProblem.affineMap 0) =
        Matrix.diagonal ![(0 : ℝ)] := by
      dsimp only [strongNotLocalMinProblem]
      rw [mkProblemId_affineMap]
      exact mkProblemId_hessPsiMat_of_hasFDerivAt _ _
        (hasFDerivAt_gradR1 hg hfd 0 fun v ↦ by simp)
    rw [hhess]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j; fin_cases i; fin_cases j; simp
    · simp [Matrix.diagonal, Matrix.mulVec, dotProduct]

/-- `x = 0` is not a local minimizer of `strongNotLocalMinProblem`. -/
theorem strongNotLocalMin_not_isLocalMin : ¬ IsLocalMin strongNotLocalMinProblem.obj 0 := by
  intro hmin
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  set t : ℝ := -min (r / 2) (1 / 2)
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hr) (by norm_num))
  have ht_gt : -1 < t := by
    have : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have hmem : dist (mkR1 t) 0 < r := by
    rw [dist_zero_right, norm_mkR1, abs_of_neg ht_neg, neg_neg]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hle := hball hmem
  have hobj0 : strongNotLocalMinProblem.obj 0 = ((0 : ℝ) : EReal) := by
    dsimp only [strongNotLocalMinProblem]; rw [mkProblemId_obj]; simp
  have hobjt : strongNotLocalMinProblem.obj (mkR1 t) = ((t ^ 4 + t ^ 3 : ℝ) : EReal) := by
    dsimp only [strongNotLocalMinProblem]; rw [mkProblemId_obj]; simp [mkR1_apply_0]
  rw [hobj0, hobjt, EReal.coe_le_coe_iff] at hle
  have hlt0 : t ^ 4 + t ^ 3 < 0 := by
    have hid : t ^ 4 + t ^ 3 = t ^ 3 * (t + 1) := by ring
    have ht3 : t ^ 3 < 0 :=
      pow_three' t ▸ mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ht_neg ht_neg) ht_neg
    have ht1 : 0 < t + 1 := by linarith
    rw [hid]
    exact mul_neg_of_neg_of_pos ht3 ht1
  linarith

end StationaritySeparations

end Papers.arxiv_2404_02635

end
