module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K
   N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda, "Optimal Intervention
   Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT,
   Malnutrition and Diabetes Management", arXiv:2405.16500, https://arxiv.org/abs/2405.16500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16500.Defs
public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Dynamical Analysis of the Five-Compartment Tuberculosis Model

Formalization of Section 2 of Chhetri et al. (`arXiv:2405.16500`): positivity, boundedness,
global well-posedness, equilibria, next-generation matrix spectral analysis, local
Cauchy–Lipschitz existence and uniqueness, and sensitivity of `tbBasicReprodNum` for
`(2.1)`–`(2.5)`.

## Main declarations and source correspondence

- **`(2.1)`–`(2.5)`, §2.1 & Theorem 1**: `tbDriftVF_inward`, `tbDriftVF_inward_coord0_pos`,
  `tbDriftVF_sum`, `tbDriftVF_sum_le`, `tbDriftJacobianMatrix`, `tbDriftJacobian`,
  `tbDriftVF_hasFDerivAt`, `lipschitzOnWith_tbDriftVF_closedBall`, `tbDriftClampedVF`,
  `lipschitzWith_tbDriftClampedVF`, `tbDriftVF_mem_nonnegOrthant`, `tbDriftVF_pos_of_pos`,
  `tbDriftVF_global_pos`, `totalPop_le_of_sol`, `existsUnique_tbGlobalSolution`,
  `existsUnique_tbGlobalSolution_pos`, `tbFeasibleRegion_positivelyInvariant`,
  `eventually_totalPop_le`, `limsup_totalPop_le`, `tbFeasibleRegion_attracting`,
  `tendsto_infDist_tbFeasibleRegion_zero`, `table2_existsUnique_globalSolution`,
  `table2_existsUnique_globalSolution_pos`.
- **§2.2 (`E_0`)**: `tbDFE`, `tbDriftVF_tbDFE`, `tbDriftVF_tbDFE_eq_zero_iff`,
  `tbDriftVF_table2DFE_ne_zero`, `tbDFE_mem_tbFeasibleRegion`.
- **§2.3 (`E^*`)**: `tbEndemicA`–`tbEndemicY`, `tbEndemicEquilibrium`,
  `tbEndemicD_pos_iff_R0_gt_one`, `tbEndemicX_neg`, `tbEndemicY_neg`, `tbEndemicEquilibrium_pos`,
  `tbDriftVF_tbEndemicEquilibrium`, `tbEndemicEquilibrium_mem_tbFeasibleRegion`,
  `table2EndemicEquilibrium_pos`, `tbDriftVF_table2EndemicEquilibrium`.
- **§2.4 (`F_j`, `V_j`, `R_0`)**: `tbNextGenF`, `tbNextGenV`, `tbNextGenDet2`,
  `tbNextGenVInv`, `tbNextGenV_mul_inv`, `tbNextGenV_inv_mul`, `tbNextGenV_inv_eq_inv`,
  `tbNextGenF_mul_tbNextGenV_inv`, `neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE`,
  `charpoly_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE`,
  `isGreatest_eigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE`,
  `isGreatest_eigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE`,
  `table2_isGreatest_eigenvalue_neg_ngm`.
- **§2.5 (Theorems 2–3) & §2.6**: `local_existence_uniqueness_lipschitz`,
  `tbUncontrolled_local_existence_uniqueness`, `hasDerivAt_tbBasicReprodNum_*`,
  `deriv_tbBasicReprodNum_*`.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2405_16500

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i <;> assumption

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i <;> assumption

private lemma continuousOn_sum_fin5 {s : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ ∑ i : Fin 5, x t i) s := by
  have hcoord (i : Fin 5) : ContinuousOn (fun t ↦ x t i) s :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hx
  simp_rw [Fin.sum_univ_five]; fun_prop

private lemma hasDerivAt_sum_fin5 {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {s : ℝ} (hx : HasDerivAt x v s) :
    HasDerivAt (fun r ↦ ∑ i : Fin 5, x r i) (∑ i : Fin 5, v i) s :=
  HasDerivAt.fun_sum fun i _ ↦ by
    have hd := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s hx
    change HasDerivAt (fun r ↦ x r i) (v i) s at hd; exact hd

/-! ## §2.1 Positivity, Boundedness, and Global `[0, ∞)` Solutions -/

section PositivityAndBoundedness

/-- On the boundary planes of `ODE.nonnegOrthant (Fin 5)`, `tbDriftVF p` points inward whenever
all parameters of `p` are nonnegative. -/
theorem tbDriftVF_inward {p : TBParams} (hp : p.Nonneg) {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ ODE.nonnegOrthant (Fin 5)) (i : Fin 5) (hyi : y i = 0) :
    0 ≤ tbDriftVF p y i := by
  rw [ODE.mem_nonnegOrthant_iff] at hy
  revert hyi; induction i using fin5_cases <;> intro hyi
  · rw [tbDriftVF_apply_0]; simp only [hyi, mul_zero, sub_zero]; exact hp.b_nonneg
  · rw [tbDriftVF_apply_1]; simp only [hyi, mul_zero, zero_mul, sub_self, le_refl]
  · rw [tbDriftVF_apply_2]; simp only [hyi, mul_zero, sub_zero]
    have h0 := hy 0; have h1 := hy 1; have h3 := hy 3; have h4 := hy 4
    have hl1 := hp.lambda1_nonneg; have hl3 := hp.lambda3_nonneg
    have hl6 := hp.lambda6_nonneg; have hl7 := hp.lambda7_nonneg; positivity
  · rw [tbDriftVF_apply_3]; simp only [hyi, mul_zero, sub_zero]
    exact mul_nonneg hp.lambda4_nonneg (hy 2)
  · rw [tbDriftVF_apply_4]; simp only [hyi, mul_zero, sub_zero]
    exact mul_nonneg hp.lambda5_nonneg (hy 3)

/-- At `U = 0`, `tbDriftVF p y 0 = p.b > 0` whenever `0 < p.b`. -/
theorem tbDriftVF_inward_coord0_pos {p : TBParams} (hb : 0 < p.b)
    {y : EuclideanSpace ℝ (Fin 5)} (hy0 : y 0 = 0) : 0 < tbDriftVF p y 0 := by
  rw [tbDriftVF_apply_0]; simp [hy0, hb]

/-- Exact identity for the sum of the five compartment drift rates. -/
theorem tbDriftVF_sum (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    ∑ i, tbDriftVF p x i = p.b - (p.mu1 * x 0 + p.mu2 * x 1 +
      (p.mu3 + p.sigma) * x 2 + p.mu4 * x 3 + p.mu5 * x 4) := by
  rw [Fin.sum_univ_five, tbDriftVF_apply_0, tbDriftVF_apply_1, tbDriftVF_apply_2,
    tbDriftVF_apply_3, tbDriftVF_apply_4]; ring

/-- Differential inequality `∑ i, tbDriftVF p x i ≤ p.b - p.omega * ∑ i, x i` on
`ODE.nonnegOrthant (Fin 5)`. -/
theorem tbDriftVF_sum_le {p : TBParams} {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 5)) :
    ∑ i, tbDriftVF p x i ≤ p.b - p.omega * ∑ i, x i := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  rw [tbDriftVF_sum, Fin.sum_univ_five]
  linarith [mul_le_mul_of_nonneg_right p.omega_le_mu1 (hx 0),
    mul_le_mul_of_nonneg_right p.omega_le_mu2 (hx 1),
    mul_le_mul_of_nonneg_right p.omega_le_mu3_add_sigma (hx 2),
    mul_le_mul_of_nonneg_right p.omega_le_mu4 (hx 3),
    mul_le_mul_of_nonneg_right p.omega_le_mu5 (hx 4)]

/-- Explicit Lipschitz constant bound for `tbDriftVF p` on balls/boxes of coordinate radius `M`. -/
@[expose] def tbBoxLipConst (p : TBParams) (M : ℝ) : ℝ :=
  3 * (|p.lambda1 + p.mu1| + |p.lambda1| + 2 * |p.lambda2| * M + |p.lambda3 + p.mu2| +
    |p.lambda3| + |p.lambda4 + p.mu3 + p.sigma| + |p.lambda4| +
    |p.lambda5 + p.lambda6 + p.mu4| + |p.lambda5| + |p.lambda6| + |p.lambda7 + p.mu5| + |p.lambda7|)
/-- Defining equality for `tbBoxLipConst`. -/
theorem tbBoxLipConst_def (p : TBParams) (M : ℝ) : tbBoxLipConst p M = 3 * (|p.lambda1 + p.mu1| +
    |p.lambda1| + 2 * |p.lambda2| * M + |p.lambda3 + p.mu2| + |p.lambda3| +
    |p.lambda4 + p.mu3 + p.sigma| + |p.lambda4| + |p.lambda5 + p.lambda6 + p.mu4| +
    |p.lambda5| + |p.lambda6| + |p.lambda7 + p.mu5| + |p.lambda7|) := rfl
/-- `tbBoxLipConst p M` is nonnegative whenever `0 ≤ M`. -/
theorem tbBoxLipConst_nonneg (p : TBParams) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ tbBoxLipConst p M := by
  rw [tbBoxLipConst_def]; positivity

private lemma tbBoxLipConst_part_le (p : TBParams) {M c : ℝ}
    (hc : c ≤ |p.lambda1 + p.mu1| + |p.lambda1| + 2 * |p.lambda2| * M + |p.lambda3 + p.mu2| +
      |p.lambda3| + |p.lambda4 + p.mu3 + p.sigma| + |p.lambda4| + |p.lambda5 + p.lambda6 + p.mu4| +
      |p.lambda5| + |p.lambda6| + |p.lambda7 + p.mu5| + |p.lambda7|) :
    c ≤ tbBoxLipConst p M / 3 := by rw [tbBoxLipConst_def]; linarith

/-- Explicit `5 × 5` Jacobian matrix `(∂f_i / ∂x_j)(x)` of `tbDriftVF p` at `x`. -/
@[expose] def tbDriftJacobianMatrix (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -(p.lambda1 + p.mu1) - p.lambda2 * x 1
    else if i = 0 ∧ j = 1 then -(p.lambda2 * x 0) else if i = 1 ∧ j = 0 then p.lambda2 * x 1
    else if i = 1 ∧ j = 1 then p.lambda2 * x 0 - (p.lambda3 + p.mu2)
    else if i = 2 ∧ j = 0 then p.lambda1 else if i = 2 ∧ j = 1 then p.lambda3
    else if i = 2 ∧ j = 2 then -(p.lambda4 + p.mu3 + p.sigma) else if i = 2 ∧ j = 3 then p.lambda6
    else if i = 2 ∧ j = 4 then p.lambda7 else if i = 3 ∧ j = 2 then p.lambda4
    else if i = 3 ∧ j = 3 then -(p.lambda5 + p.lambda6 + p.mu4)
    else if i = 4 ∧ j = 3 then p.lambda5 else if i = 4 ∧ j = 4 then -(p.lambda7 + p.mu5) else 0
/-- Defining equality for `tbDriftJacobianMatrix`. -/
theorem tbDriftJacobianMatrix_def (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftJacobianMatrix p x = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -(p.lambda1 + p.mu1) - p.lambda2 * x 1
      else if i = 0 ∧ j = 1 then -(p.lambda2 * x 0) else if i = 1 ∧ j = 0 then p.lambda2 * x 1
      else if i = 1 ∧ j = 1 then p.lambda2 * x 0 - (p.lambda3 + p.mu2)
      else if i = 2 ∧ j = 0 then p.lambda1 else if i = 2 ∧ j = 1 then p.lambda3
      else if i = 2 ∧ j = 2 then -(p.lambda4 + p.mu3 + p.sigma) else if i = 2 ∧ j = 3 then p.lambda6
      else if i = 2 ∧ j = 4 then p.lambda7 else if i = 3 ∧ j = 2 then p.lambda4
      else if i = 3 ∧ j = 3 then -(p.lambda5 + p.lambda6 + p.mu4)
      else if i = 4 ∧ j = 3 then p.lambda5 else if i = 4 ∧ j = 4 then -(p.lambda7 + p.mu5)
      else 0 := rfl
/-- Evaluation formula for `tbDriftJacobianMatrix`. -/
@[simp, grind =] theorem tbDriftJacobianMatrix_apply (p : TBParams) (x : EuclideanSpace ℝ (Fin 5))
    (i j : Fin 5) : tbDriftJacobianMatrix p x i j =
      if i = 0 ∧ j = 0 then -(p.lambda1 + p.mu1) - p.lambda2 * x 1
      else if i = 0 ∧ j = 1 then -(p.lambda2 * x 0) else if i = 1 ∧ j = 0 then p.lambda2 * x 1
      else if i = 1 ∧ j = 1 then p.lambda2 * x 0 - (p.lambda3 + p.mu2)
      else if i = 2 ∧ j = 0 then p.lambda1 else if i = 2 ∧ j = 1 then p.lambda3
      else if i = 2 ∧ j = 2 then -(p.lambda4 + p.mu3 + p.sigma) else if i = 2 ∧ j = 3 then p.lambda6
      else if i = 2 ∧ j = 4 then p.lambda7 else if i = 3 ∧ j = 2 then p.lambda4
      else if i = 3 ∧ j = 3 then -(p.lambda5 + p.lambda6 + p.mu4)
      else if i = 4 ∧ j = 3 then p.lambda5 else if i = 4 ∧ j = 4 then -(p.lambda7 + p.mu5)
      else 0 := rfl

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 5)` associated with
`tbDriftJacobianMatrix p x`. -/
@[expose] noncomputable def tbDriftJacobian (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' (tbDriftJacobianMatrix p x)).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).toContinuousLinearMap)
/-- Defining equality for `tbDriftJacobian`. -/
theorem tbDriftJacobian_def (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) : tbDriftJacobian p x =
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.toContinuousLinearMap.comp
      ((Matrix.toLin' (tbDriftJacobianMatrix p x)).toContinuousLinearMap.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).toContinuousLinearMap) := rfl
/-- Coordinatewise application formula for `tbDriftJacobian`. -/
theorem tbDriftJacobian_apply (p : TBParams) (x dx : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    tbDriftJacobian p x dx i = ∑ j : Fin 5, tbDriftJacobianMatrix p x i j * dx j := by
  rw [tbDriftJacobian_def]; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- `tbDriftVF p` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin 5)` with
derivative `tbDriftJacobian p x`. -/
theorem tbDriftVF_hasFDerivAt (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (tbDriftVF p) (tbDriftJacobian p x) x := by
  let proj : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hproj (i : Fin 5) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ y i) (proj i) x :=
    (proj i).hasFDerivAt
  let r0 := (0 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) -
    (p.lambda1 + p.mu1) • proj 0 - p.lambda2 • (x 1 • proj 0 + x 0 • proj 1)
  let r1 := p.lambda2 • (x 1 • proj 0 + x 0 • proj 1) - (p.lambda3 + p.mu2) • proj 1
  let r2 := p.lambda1 • proj 0 + p.lambda3 • proj 1 -
    (p.lambda4 + p.mu3 + p.sigma) • proj 2 + p.lambda6 • proj 3 + p.lambda7 • proj 4
  let r3 := p.lambda4 • proj 2 - (p.lambda5 + p.lambda6 + p.mu4) • proj 3
  let r4 := p.lambda5 • proj 3 - (p.lambda7 + p.mu5) • proj 4
  let row : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := ![r0, r1, r2, r3, r4]
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 5) ↦ fun i : Fin 5 ↦ tbDriftVF p y i)
      (ContinuousLinearMap.pi row) x := by
    rw [hasFDerivAt_pi]; intro i; induction i using fin5_cases
    · exact (((hasFDerivAt_const p.b x).sub ((hproj 0).const_mul (p.lambda1 + p.mu1))).sub
        (((hproj 1).mul (hproj 0)).const_mul p.lambda2)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; simp [tbDriftVF_apply_0]; ring)
    · exact ((((hproj 1).mul (hproj 0)).const_mul p.lambda2).sub
        ((hproj 1).const_mul (p.lambda3 + p.mu2))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; simp [tbDriftVF_apply_1]; ring)
    · exact (((((hproj 0).const_mul p.lambda1).add ((hproj 1).const_mul p.lambda3)).sub
        ((hproj 2).const_mul (p.lambda4 + p.mu3 + p.sigma))).add ((hproj 3).const_mul p.lambda6)
        |>.add ((hproj 4).const_mul p.lambda7)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; simp [tbDriftVF_apply_2])
    · exact (((hproj 2).const_mul p.lambda4).sub
        ((hproj 3).const_mul (p.lambda5 + p.lambda6 + p.mu4))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; simp [tbDriftVF_apply_3])
    · exact (((hproj 3).const_mul p.lambda5).sub
        ((hproj 4).const_mul (p.lambda7 + p.mu5))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp only; simp [tbDriftVF_apply_4])
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.hasFDerivAt.comp x hpi
  refine (show HasFDerivAt (tbDriftVF p) _ x from hcomp).congr_fderiv ?_
  ext dx i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, ContinuousLinearMap.pi_apply,
    tbDriftJacobian_apply, Fin.sum_univ_five, tbDriftJacobianMatrix_apply]
  induction i using fin5_cases <;>
    simp only [Fin.reduceEq, one_ne_zero, zero_ne_one, and_self, and_true, and_false,
      ite_true, ite_false, zero_mul, add_zero, zero_add] <;>
    [change 0 - (p.lambda1 + p.mu1) * dx 0 - p.lambda2 * (x 1 * dx 0 + x 0 * dx 1) = _;
     change p.lambda2 * (x 1 * dx 0 + x 0 * dx 1) - (p.lambda3 + p.mu2) * dx 1 = _;
     change p.lambda1 * dx 0 + p.lambda3 * dx 1 - (p.lambda4 + p.mu3 + p.sigma) * dx 2 +
       p.lambda6 * dx 3 + p.lambda7 * dx 4 = _;
     change p.lambda4 * dx 2 - (p.lambda5 + p.lambda6 + p.mu4) * dx 3 = _;
     change p.lambda5 * dx 3 - (p.lambda7 + p.mu5) * dx 4 = _] <;> ring

/-- Each partial derivative entry of `tbDriftJacobianMatrix p` is continuous on
`EuclideanSpace ℝ (Fin 5)`. -/
theorem continuous_tbDriftJacobianMatrix_entry (p : TBParams) (i j : Fin 5) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ tbDriftJacobianMatrix p x i j) := by
  have hproj (k : Fin 5) : Continuous (fun x : EuclideanSpace ℝ (Fin 5) ↦ x k) :=
    (EuclideanSpace.proj k).continuous
  induction i using fin5_cases <;> induction j using fin5_cases <;>
    simp only [tbDriftJacobianMatrix_apply, Fin.reduceEq, one_ne_zero, zero_ne_one,
      and_self, and_true, and_false, ite_true, ite_false] <;> fun_prop

/-- Explicit entrywise partial-derivative bound on `closedBall x₀ r` (`0 ≤ r`). -/
theorem tbDriftJacobianMatrix_entry_bound (p : TBParams) {x₀ : EuclideanSpace ℝ (Fin 5)}
    {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ closedBall x₀ r)
    (i j : Fin 5) : |tbDriftJacobianMatrix p x i j| ≤ tbBoxLipConst p (‖x₀‖ + r) / 3 := by
  have hM : 0 ≤ ‖x₀‖ + r := add_nonneg (norm_nonneg _) hr
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + r :=
    (norm_le_norm_sub_add _ _).trans (by linarith [mem_closedBall_iff_norm.mp hx])
  have hx_coord (k : Fin 5) : |x k| ≤ ‖x₀‖ + r := by
    have hk := PiLp.norm_apply_le x k; rw [Real.norm_eq_abs] at hk; exact hk.trans hx_norm
  have h2M : 0 ≤ 2 * |p.lambda2| * (‖x₀‖ + r) := by positivity
  have hM2 : 0 ≤ |p.lambda2| * (‖x₀‖ + r) := by positivity
  have h_abs : 0 ≤ |p.lambda1 + p.mu1| ∧ 0 ≤ |p.lambda1| ∧ 0 ≤ |p.lambda3 + p.mu2| ∧
      0 ≤ |p.lambda3| ∧ 0 ≤ |p.lambda4 + p.mu3 + p.sigma| ∧ 0 ≤ |p.lambda4| ∧
      0 ≤ |p.lambda5 + p.lambda6 + p.mu4| ∧ 0 ≤ |p.lambda5| ∧ 0 ≤ |p.lambda6| ∧
      0 ≤ |p.lambda7 + p.mu5| ∧ 0 ≤ |p.lambda7| :=
    ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _,
      abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  rcases h_abs with ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11⟩
  refine tbBoxLipConst_part_le p ?_
  induction i using fin5_cases <;> induction j using fin5_cases <;>
    simp only [tbDriftJacobianMatrix_apply, Fin.reduceEq, one_ne_zero, zero_ne_one,
      and_self, and_true, and_false, ite_true, ite_false, abs_zero, abs_neg]
  · calc |-(p.lambda1 + p.mu1) - p.lambda2 * x 1|
      _ ≤ |p.lambda1 + p.mu1| + |p.lambda2| * |x 1| := by
          simpa only [abs_neg, abs_mul] using abs_sub (-(p.lambda1 + p.mu1)) (p.lambda2 * x 1)
      _ ≤ |p.lambda1 + p.mu1| + |p.lambda2| * (‖x₀‖ + r) := by gcongr; exact hx_coord 1
      _ ≤ _ := by linarith
  · calc |p.lambda2 * x 0| = |p.lambda2| * |x 0| := abs_mul _ _
      _ ≤ |p.lambda2| * (‖x₀‖ + r) := by gcongr; exact hx_coord 0
      _ ≤ _ := by linarith
  · positivity
  · positivity
  · positivity
  · calc |p.lambda2 * x 1| = |p.lambda2| * |x 1| := abs_mul _ _
      _ ≤ |p.lambda2| * (‖x₀‖ + r) := by gcongr; exact hx_coord 1
      _ ≤ _ := by linarith
  · calc |p.lambda2 * x 0 - (p.lambda3 + p.mu2)|
      _ ≤ |p.lambda2| * |x 0| + |p.lambda3 + p.mu2| := by
          simpa only [abs_mul] using abs_sub (p.lambda2 * x 0) (p.lambda3 + p.mu2)
      _ ≤ |p.lambda2| * (‖x₀‖ + r) + |p.lambda3 + p.mu2| := by gcongr; exact hx_coord 0
      _ ≤ _ := by linarith
  all_goals linarith

/-- Operator-norm bound on `tbDriftJacobian p x` over `closedBall x₀ r` (`0 ≤ r`). -/
theorem norm_tbDriftJacobian_le (p : TBParams) {x₀ : EuclideanSpace ℝ (Fin 5)} {r : ℝ}
    (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ closedBall x₀ r) :
    ‖tbDriftJacobian p x‖ ≤ 4 * tbBoxLipConst p (‖x₀‖ + r) := by
  have hM : 0 ≤ ‖x₀‖ + r := add_nonneg (norm_nonneg _) hr
  set C := tbBoxLipConst p (‖x₀‖ + r) / 3
  have hC_nn : 0 ≤ C := by dsimp only [C]; linarith [tbBoxLipConst_nonneg p hM]
  rw [show 4 * tbBoxLipConst p (‖x₀‖ + r) = 12 * C by dsimp only [C]; ring]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dx ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hdx (j : Fin 5) : |dx j| ≤ ‖dx‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le dx j
  have hcoord (i : Fin 5) : (tbDriftJacobian p x dx i) ^ 2 ≤ (5 * C * ‖dx‖) ^ 2 := by
    rw [tbDriftJacobian_apply, ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |∑ j : Fin 5, tbDriftJacobianMatrix p x i j * dx j|
      _ ≤ ∑ j : Fin 5, |tbDriftJacobianMatrix p x i j * dx j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 5, |tbDriftJacobianMatrix p x i j| * |dx j| := by simp only [abs_mul]
      _ ≤ ∑ _j : Fin 5, C * ‖dx‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (tbDriftJacobianMatrix_entry_bound p hr hx i j) (hdx j) (abs_nonneg _) hC_nn
      _ = 5 * C * ‖dx‖ := by simp [Finset.sum_const]; ring
  calc ∑ i : Fin 5, (tbDriftJacobian p x dx i) ^ 2
    _ ≤ ∑ _i : Fin 5, (5 * C * ‖dx‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = 125 * C ^ 2 * ‖dx‖ ^ 2 := by simp [Finset.sum_const]; ring
    _ ≤ 144 * C ^ 2 * ‖dx‖ ^ 2 := by linarith [show 0 ≤ C ^ 2 * ‖dx‖ ^ 2 by positivity]
    _ = (12 * C * ‖dx‖) ^ 2 := by ring

/-- `tbDriftVF p` is Lipschitz on `closedBall x₀ r` (`0 ≤ r`) via its bounded Jacobian. -/
theorem lipschitzOnWith_tbDriftVF_closedBall (p : TBParams) (x₀ : EuclideanSpace ℝ (Fin 5))
    {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith (4 * tbBoxLipConst p (‖x₀‖ + r)).toNNReal (tbDriftVF p) (closedBall x₀ r) := by
  have hK_nn : 0 ≤ 4 * tbBoxLipConst p (‖x₀‖ + r) :=
    mul_nonneg (by norm_num) (tbBoxLipConst_nonneg p (add_nonneg (norm_nonneg _) hr))
  refine (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ ↦ (tbDriftVF_hasFDerivAt p x).hasFDerivWithinAt) fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK_nn]
  exact norm_tbDriftJacobian_le p hr hx

/-- `tbDriftVF p` is Lipschitz on any box `ODE.boxCube (Fin 5) l u` bounded by `M`. -/
theorem lipschitzOnWith_tbDriftVF_boxCube (p : TBParams) {l u M : ℝ}
    (hlM : |l| ≤ M) (huM : |u| ≤ M) :
    LipschitzOnWith (4 * tbBoxLipConst p (3 * M)).toNNReal (tbDriftVF p)
      (ODE.boxCube (Fin 5) l u) := by
  have hM : 0 ≤ M := (abs_nonneg l).trans hlM
  have hball := lipschitzOnWith_tbDriftVF_closedBall p 0 (by positivity : 0 ≤ 3 * M)
  simp only [norm_zero, zero_add] at hball
  refine hball.mono fun x hx ↦ ?_
  rw [ODE.mem_boxCube_iff] at hx
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  have hcoord (j : Fin 5) : (x j) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨(neg_le_of_abs_le hlM).trans (hx j).1, (hx j).2.trans ((le_abs_self u).trans huM)⟩) 2
  calc ∑ j : Fin 5, (x j) ^ 2 ≤ ∑ _j : Fin 5, M ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 5 * M ^ 2 := by simp [Finset.sum_const]
    _ ≤ (3 * M) ^ 2 := by nlinarith [sq_nonneg M]

/-- Clamped Lipschitz extension of `tbDriftVF p` onto `ODE.boxCube (Fin 5) 0 M`. -/
@[expose] noncomputable def tbDriftClampedVF (p : TBParams) (M : ℝ) (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  tbDriftVF p (ODE.clampCube hM x)
/-- Defining equality for `tbDriftClampedVF`. -/
theorem tbDriftClampedVF_def (p : TBParams) (M : ℝ) (hM : 0 ≤ M) :
    tbDriftClampedVF p M hM = fun x ↦ tbDriftVF p (ODE.clampCube hM x) := rfl
/-- Pointwise evaluation formula for `tbDriftClampedVF`. -/
@[grind =] theorem tbDriftClampedVF_apply (p : TBParams) (M : ℝ) (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin 5)) :
    tbDriftClampedVF p M hM x = tbDriftVF p (ODE.clampCube hM x) := rfl

/-- On `ODE.boxCube (Fin 5) 0 M`, `tbDriftClampedVF p M hM` coincides with `tbDriftVF p`. -/
theorem tbDriftClampedVF_eq_of_mem_boxCube {p : TBParams} {M : ℝ} (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ ODE.boxCube (Fin 5) 0 M) :
    tbDriftClampedVF p M hM x = tbDriftVF p x := by
  rw [tbDriftClampedVF_apply, ODE.clampCube_eq_self hM hx]

/-- `tbDriftClampedVF p M hM` points inward on the zero boundary faces of `ODE.nonnegOrthant`. -/
theorem tbDriftClampedVF_inward {p : TBParams} (hp : p.Nonneg) {M : ℝ} (hM : 0 ≤ M)
    {y : EuclideanSpace ℝ (Fin 5)} (_hy : y ∈ ODE.nonnegOrthant (Fin 5))
    (i : Fin 5) (hyi : y i = 0) : 0 ≤ tbDriftClampedVF p M hM y i := by
  rw [tbDriftClampedVF_apply]
  have hclamp : ODE.clampCube hM y ∈ ODE.nonnegOrthant (Fin 5) := by
    rw [ODE.mem_nonnegOrthant_iff]; exact fun j ↦ (ODE.clampCube_mem_boxCube hM y j).1
  exact tbDriftVF_inward hp hclamp i (ODE.clampCube_apply_eq_left_of_le hM hyi.le)

/-- Sum of clamped drift rates satisfies
`∑ i, tbDriftClampedVF p M hM y i ≤ p.b - p.omega * ∑ i, ODE.clampCube hM y i`. -/
theorem tbDriftClampedVF_sum_le {p : TBParams} {M : ℝ} (hM : 0 ≤ M)
    (y : EuclideanSpace ℝ (Fin 5)) :
    ∑ i, tbDriftClampedVF p M hM y i ≤ p.b - p.omega * ∑ i, ODE.clampCube hM y i := by
  have hclamp : ODE.clampCube hM y ∈ ODE.nonnegOrthant (Fin 5) := by
    rw [ODE.mem_nonnegOrthant_iff]; exact fun j ↦ (ODE.clampCube_mem_boxCube hM y j).1
  simpa only [tbDriftClampedVF_apply] using tbDriftVF_sum_le hclamp

/-- `tbDriftClampedVF p M hM` is globally Lipschitz on `EuclideanSpace ℝ (Fin 5)`. -/
theorem lipschitzWith_tbDriftClampedVF (p : TBParams) {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (4 * tbBoxLipConst p (3 * M)).toNNReal (tbDriftClampedVF p M hM) := by
  have hbox := lipschitzOnWith_tbDriftVF_boxCube p (l := 0) (u := M) (M := M)
    (by simpa using hM) (by rw [abs_of_nonneg hM])
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [tbDriftClampedVF_apply, tbDriftClampedVF_apply]
  have h1 := hbox.dist_le_mul _ (ODE.clampCube_mem_boxCube hM x) _
    (ODE.clampCube_mem_boxCube hM y)
  have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 5) hM).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (4 * tbBoxLipConst p (3 * M)).toNNReal.2)

/-- Positivity of solutions on `[a, b]`: any continuous solution of `x' = tbDriftVF p (x t)`
starting in `ODE.nonnegOrthant (Fin 5)` remains in `ODE.nonnegOrthant (Fin 5)` on `[a, b]`. -/
theorem tbDriftVF_mem_nonnegOrthant {p : TBParams} (hp : p.Nonneg) {a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (tbDriftVF p (x t)) t)
    (hxa : x a ∈ ODE.nonnegOrthant (Fin 5)) :
    ∀ t ∈ Icc a b, x t ∈ ODE.nonnegOrthant (Fin 5) := by
  by_cases hab : a ≤ b
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    let M : ℝ := max C 0; have hM : 0 ≤ M := le_max_right _ _; have hMM : -M ≤ M := by linarith
    have hx_box : ∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 5) (-M) M := fun t ht i ↦ by
      have hi := PiLp.norm_apply_le (x t) i; rw [Real.norm_eq_abs] at hi
      exact abs_le.mp (hi.trans ((hC t ht).trans (le_max_left _ _)))
    let v : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
      fun _ y ↦ tbDriftVF p (ODE.clampCube hMM y)
    have hv_box := lipschitzOnWith_tbDriftVF_boxCube p (l := -M) (u := M) (M := M)
      (by rw [abs_neg, abs_of_nonneg hM]) (by rw [abs_of_nonneg hM])
    have hK_nn : 0 ≤ 4 * tbBoxLipConst p (3 * M) :=
      mul_nonneg (by norm_num) (tbBoxLipConst_nonneg p (by positivity))
    have hv_lip : ∀ t ∈ Ioo a b, ∀ y z,
        ‖v t y - v t z‖ ≤ (4 * tbBoxLipConst p (3 * M)) * ‖y - z‖ := fun _ _ y z ↦ by
      have h1 := hv_box.norm_sub_le (ODE.clampCube_mem_boxCube hMM y)
        (ODE.clampCube_mem_boxCube hMM z)
      have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 5) hMM).dist_le_mul y z
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h2; rw [Real.coe_toNNReal _ hK_nn] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nn)
    have hv_inward : ∀ t ∈ Ioo a b, ∀ y ∈ ODE.nonnegOrthant (Fin 5), ∀ i, y i = 0 →
        0 ≤ v t y i := fun _ _ y hy i hyi ↦ by
      rw [ODE.mem_nonnegOrthant_iff] at hy
      have hcy : ODE.clampCube hMM y ∈ ODE.nonnegOrthant (Fin 5) := by
        rw [ODE.mem_nonnegOrthant_iff]; intro j; rw [ODE.clampCube_apply]
        rcases le_total (y j) M with hjM | hjM
        · rw [Set.projIcc_of_mem hMM ⟨by linarith [hy j], hjM⟩]; exact hy j
        · rw [Set.projIcc_of_right_le hMM hjM]; exact hM
      exact tbDriftVF_inward hp hcy i (by
        rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hMM ⟨by linarith, hM⟩])
    exact ODE.mem_nonnegOrthant_of_inward hx_cont (fun t ht ↦ by
      simpa only [v, ODE.clampCube_eq_self hMM (hx_box t (Ioo_subset_Icc_self ht))] using
        hx_deriv t ht) hxa hv_lip hv_inward
  · intro t ht; exact False.elim (hab (ht.1.trans ht.2))

private lemma tbDriftVF_global_nonneg {p : TBParams} (hp : p.Nonneg)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ ODE.nonnegOrthant (Fin 5) :=
  tbDriftVF_mem_nonnegOrthant hp (hx.continuousOn_Icc (t + 1))
    (fun s hs ↦ hx.hasDerivAt hs.1) (hx.apply_zero ▸ hx₀) t ⟨ht, by linarith⟩

/-- Strict positivity on `[a, b]`: any continuous solution of `x' = tbDriftVF p (x t)` with
strictly positive initial data `0 < x a i` remains strictly positive in every compartment. -/
theorem tbDriftVF_pos_of_pos {p : TBParams} (hp : p.Nonneg) {a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (tbDriftVF p (x t)) t)
    (hxa : ∀ i : Fin 5, 0 < x a i) : ∀ t ∈ Icc a b, ∀ i : Fin 5, 0 < x t i := fun t ht i ↦ by
  have hx_nn := tbDriftVF_mem_nonnegOrthant hp hx_cont hx_deriv (fun j ↦ (hxa j).le)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let M : ℝ := max C 0; have hM : 0 ≤ M := le_max_right C 0
  let c : ℝ := p.lambda1 + p.mu1 + p.lambda2 * M + p.lambda3 + p.mu2 + p.lambda4 + p.mu3 +
    p.sigma + p.lambda5 + p.lambda6 + p.mu4 + p.lambda7 + p.mu5
  have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
    ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hx_cont.mono (Icc_subset_Icc_right ht.2))).neg
    continuousOn_const intervalIntegrable_const (q := fun _ ↦ -c)
    (fun s hs ↦ ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s
      (hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)).neg) fun s hs ↦ by
      have hnn := ODE.mem_nonnegOrthant_iff.mp (hx_nn s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hx1 : x s 1 ≤ M := by
        have h := PiLp.norm_apply_le (x s) 1; rw [Real.norm_eq_abs] at h
        exact (le_abs_self _).trans (h.trans ((hC s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans
          (le_max_left C 0)))
      change -(tbDriftVF p (x s) i) ≤ (-c) * -(x s i)
      have hl2 := hp.lambda2_nonneg
      have hl2M : 0 ≤ p.lambda2 * M := mul_nonneg hl2 hM
      have hM_x1 : 0 ≤ p.lambda2 * (M - x s 1) * x s 0 :=
        mul_nonneg (mul_nonneg hl2 (sub_nonneg.mpr hx1)) (hnn 0)
      rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      induction i using fin5_cases <;> dsimp only [c] <;>
        [rw [tbDriftVF_apply_0]; rw [tbDriftVF_apply_1]; rw [tbDriftVF_apply_2];
         rw [tbDriftVF_apply_3]; rw [tbDriftVF_apply_4]] <;>
        nlinarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, mul_nonneg hl2 (hnn 0)]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hcmp
  change -x t i ≤ (-x a i) * Real.exp ((t - a) * -c) at hcmp
  linarith [hcmp.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hxa i)) (Real.exp_pos _))]

/-- Global `[0, ∞)` strict positivity from strictly positive initial values (`0 < x₀ i`). -/
theorem tbDriftVF_global_pos {p : TBParams} (hp : p.Nonneg) {x₀ : EuclideanSpace ℝ (Fin 5)}
    (hx₀ : ∀ i : Fin 5, 0 < x₀ i) {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x) :
    ∀ t ≥ 0, ∀ i : Fin 5, 0 < x t i := fun t ht i ↦
  tbDriftVF_pos_of_pos hp (hx.continuousOn_Icc (t + 1)) (fun _ hs ↦ hx.hasDerivAt hs.1)
    (fun j ↦ hx.apply_zero ▸ hx₀ j) t ⟨ht, by linarith⟩ i

/-- Explicit exponential upper bound on total population `N(t) = ∑ i, x t i` along any
nonnegative solution on `[0, T]`. -/
theorem totalPop_le_of_sol {p : TBParams} (hω : 0 < p.omega) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (tbDriftVF p (x t)) t)
    (hx_nonneg : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 5)) :
    ∀ t ∈ Icc 0 T,
      ∑ i, x t i ≤ p.b / p.omega + (∑ i, x 0 i - p.b / p.omega) * Real.exp (-p.omega * t) := by
  intro t ht
  let f : ℝ → ℝ := fun s ↦ (∑ i, x s i) - p.b / p.omega
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuousOn_sum_fin5 (hx_cont.mono (Icc_subset_Icc_right ht.2))).sub continuousOn_const
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (∑ i, tbDriftVF p (x s) i) s := fun s hs ↦ by
    simpa only [f] using
      (hasDerivAt_sum_fin5 (hx_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)).sub_const (p.b / p.omega)
  have hineq : ∀ s ∈ Ioo 0 t, ∑ i, tbDriftVF p (x s) i ≤ (-p.omega) * f s := fun s hs ↦ by
    have hle := tbDriftVF_sum_le (p := p) (hx_nonneg s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    dsimp only [f]
    have hmul : p.b - p.omega * ∑ i, x s i = (-p.omega) * ((∑ i, x s i) - p.b / p.omega) := by
      field_simp [hω.ne']; ring
    linarith
  have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hf_cont continuousOn_const
    intervalIntegrable_const hf_deriv hineq
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcmp
  dsimp only [f] at hcmp; rw [show t * (-p.omega) = -p.omega * t by ring] at hcmp; linarith

/-- If a continuous solution starts in `tbFeasibleRegion p`, its total population remains at most
`p.b / p.omega` throughout `[0, T]`. -/
theorem totalPop_le_of_mem_tbFeasibleRegion {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 5)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (tbDriftVF p (x t)) t)
    (hx0 : x 0 ∈ tbFeasibleRegion p) : ∀ t ∈ Icc 0 T, ∑ i, x t i ≤ p.b / p.omega := by
  have hx_nonneg := tbDriftVF_mem_nonnegOrthant hp hx_cont hx_deriv
    (tbFeasibleRegion_subset_nonnegOrthant p hx0)
  intro t ht
  have hle := totalPop_le_of_sol hω hx_cont hx_deriv hx_nonneg t ht
  rw [mem_tbFeasibleRegion_iff] at hx0
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx0.2) (Real.exp_pos (-p.omega * t)).le]

/-- **Global `[0, ∞)` existence and uniqueness**: for `p.Nonneg`, `0 < p.omega`, and any initial
state `x₀ ∈ ODE.nonnegOrthant (Fin 5)`, there exists a unique global solution `x` on `[0, ∞)` to
`x' = tbDriftVF p (x t)` with `x 0 = x₀`, remaining nonnegative and bounded by
`max (∑ i, x₀ i) (p.b / p.omega)`. -/
theorem existsUnique_tbGlobalSolution {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x ∧
      (∀ t ≥ 0, x t ∈ ODE.nonnegOrthant (Fin 5)) ∧
      (∀ t ≥ 0, ∑ i, x t i ≤ max (∑ i, x₀ i) (p.b / p.omega)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalODESolutionIci (fun _ z ↦ tbDriftVF p z) x₀ y → EqOn y x (Ici 0) := by
  let M : ℝ := max (∑ i, x₀ i) (p.b / p.omega)
  have hM : 0 ≤ M := (div_nonneg hp.b_nonneg hω.le).trans (le_max_right _ _)
  let K : ℝ := (4 * tbBoxLipConst p (3 * M)).toNNReal
  have hLip := lipschitzWith_tbDriftClampedVF p hM
  obtain ⟨x, hx_sol, hx_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (f := fun _ y ↦ tbDriftClampedVF p M hM y) (L := fun _ ↦ K) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ u v ↦ by simpa only [K] using hLip.norm_sub_le u v) x₀
  have hx_nonneg : ∀ t ≥ 0, x t ∈ ODE.nonnegOrthant (Fin 5) := fun t ht ↦
    ODE.mem_nonnegOrthant_of_inward (hx_sol.continuousOn_Icc (t + 1))
      (fun s hs ↦ hx_sol.hasDerivAt hs.1) (hx_sol.apply_zero ▸ hx₀)
      (fun _ _ y z ↦ by simpa only [K] using hLip.norm_sub_le y z)
      (fun _ _ y hy i hyi ↦ tbDriftClampedVF_inward hp hM hy i hyi) t ⟨ht, by linarith⟩
  have hx_sum_le : ∀ t ≥ 0, ∑ i, x t i ≤ M := fun t ht ↦ by
    by_contra hnot; have hgt : M < ∑ i, x t i := lt_of_not_ge hnot
    let S : ℝ → ℝ := fun s ↦ ∑ i, x s i
    have hS_cont : ContinuousOn S (Icc 0 t) := continuousOn_sum_fin5 (hx_sol.continuousOn_Icc t)
    let A : Set ℝ := {s ∈ Icc 0 t | S s ≤ M}
    have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht⟩, by
      simpa only [S, hx_sol.apply_zero] using le_max_left (∑ i, x₀ i) (p.b / p.omega)⟩
    let tstar : ℝ := sSup A
    have htstar_mem : tstar ∈ A :=
      (hS_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
        ⟨0, h0A⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    have htstar_lt : tstar < t :=
      lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ (not_le_of_gt hgt) (heq ▸ htstar_mem.2)
    have hS_anti : AntitoneOn S (Icc tstar t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tstar t)
        (hS_cont.mono (Icc_subset_Icc_left htstar_mem.1.1))
        (f' := fun s ↦ ∑ i, tbDriftClampedVF p M hM (x s) i) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (hasDerivAt_sum_fin5
          (hx_sol.hasDerivAt (htstar_mem.1.1.trans_lt hs.1))).hasDerivWithinAt
      · rw [interior_Icc] at hs; have hs0 : 0 ≤ s := htstar_mem.1.1.trans hs.1.le
        have hSgt : M < S s := by
          by_contra hsle; exact (not_le_of_gt hs.1)
            (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hs0, hs.2.le⟩, not_lt.mp hsle⟩)
        have hclamp_ge_M : M ≤ ∑ i, ODE.clampCube hM (x s) i := by
          by_cases hcoord : ∃ i₀ : Fin 5, M < x s i₀
          · obtain ⟨i₀, hi₀⟩ := hcoord
            have hsingle : ODE.clampCube hM (x s) i₀ = M := by
              rw [ODE.clampCube_apply, Set.projIcc_of_right_le hM hi₀.le]
            linarith [Finset.single_le_sum (f := fun j : Fin 5 ↦ ODE.clampCube hM (x s) j)
              (fun j _ ↦ (ODE.clampCube_mem_boxCube hM (x s) j).1) (Finset.mem_univ i₀)]
          · push Not at hcoord
            rw [ODE.clampCube_eq_self hM fun j ↦
              ⟨(ODE.mem_nonnegOrthant_iff.mp (hx_nonneg s hs0)) j, hcoord j⟩]
            exact hSgt.le
        have hbw : p.b / p.omega ≤ ∑ i, ODE.clampCube hM (x s) i :=
          (le_max_right (∑ i, x₀ i) (p.b / p.omega)).trans hclamp_ge_M
        have hmul : p.b ≤ p.omega * ∑ i, ODE.clampCube hM (x s) i := by
          rw [mul_comm]; exact (div_le_iff₀ hω).mp hbw
        linarith [tbDriftClampedVF_sum_le (p := p) hM (x s)]
    exact (not_le_of_gt hgt) ((hS_anti ⟨le_rfl, htstar_lt.le⟩ ⟨htstar_lt.le, le_rfl⟩
      htstar_lt.le).trans htstar_mem.2)
  have hx_box : ∀ t ≥ 0, x t ∈ ODE.boxCube (Fin 5) 0 M := fun t ht i ↦ by
    have hnn := ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t ht)
    exact ⟨hnn i, (Finset.single_le_sum (f := fun j : Fin 5 ↦ x t j)
      (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans (hx_sum_le t ht)⟩
  have hx_orig : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x := by
    rw [ODE.isGlobalODESolutionIci_iff]
    refine ⟨hx_sol.continuousOn, hx_sol.apply_zero, fun t ht ↦ ?_⟩
    rw [← tbDriftClampedVF_eq_of_mem_boxCube hM (hx_box t ht)]; exact hx_sol.hasDerivWithinAt ht
  refine ⟨x, hx_orig, hx_nonneg, hx_sum_le, fun y hy ↦ ?_⟩
  have hy_box : ∀ t ≥ 0, y t ∈ ODE.boxCube (Fin 5) 0 M := fun t ht i ↦ by
    have hnn := ODE.mem_nonnegOrthant_iff.mp (tbDriftVF_global_nonneg hp hx₀ hy ht)
    have hbound := totalPop_le_of_sol hω (hy.continuousOn_Icc (t + 1))
      (fun s hs ↦ hy.hasDerivAt hs.1)
      (fun s hs ↦ tbDriftVF_global_nonneg hp hx₀ hy hs.1) t ⟨ht, by linarith⟩
    rw [hy.apply_zero] at hbound
    have hexp_le := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω.le) ht)
    have hsum : ∑ j, y t j ≤ M := by
      rcases le_total (∑ j, x₀ j) (p.b / p.omega) with hle | hge
      · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
          (Real.exp_pos (-p.omega * t)).le, le_max_right (∑ j, x₀ j) (p.b / p.omega)]
      · linarith [mul_le_of_le_one_right (sub_nonneg.mpr hge) hexp_le,
          le_max_left (∑ j, x₀ j) (p.b / p.omega)]
    exact ⟨hnn i, (Finset.single_le_sum (f := fun j : Fin 5 ↦ y t j)
      (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hsum⟩
  exact hx_uniq y (by
    rw [ODE.isGlobalODESolutionIci_iff]
    refine ⟨hy.continuousOn, hy.apply_zero, fun t ht ↦ ?_⟩
    rw [tbDriftClampedVF_eq_of_mem_boxCube hM (hy_box t ht)]; exact hy.hasDerivWithinAt ht)

/-- **Positive invariance of `tbFeasibleRegion p`** (repaired Theorem 1, part 1): any global
solution on `[0, ∞)` starting in `tbFeasibleRegion p` remains in `tbFeasibleRegion p` for all
`t ≥ 0` when `p.Nonneg` and `0 < p.omega`. -/
theorem tbFeasibleRegion_positivelyInvariant {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ tbFeasibleRegion p)
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x) :
    ∀ t ≥ 0, x t ∈ tbFeasibleRegion p := fun t ht ↦
  mem_tbFeasibleRegion_iff.mpr ⟨ODE.mem_nonnegOrthant_iff.mp (tbDriftVF_global_nonneg hp
      (tbFeasibleRegion_subset_nonnegOrthant p hx₀) hx ht),
    totalPop_le_of_mem_tbFeasibleRegion hp hω (hx.continuousOn_Icc (t + 1))
      (fun _ hs ↦ hx.hasDerivAt hs.1) (hx.apply_zero ▸ hx₀) t ⟨ht, by linarith⟩⟩

/-- Asymptotic upper bound: for every `ε > 0`, the total population along any nonnegative global
solution eventually stays at most `p.b / p.omega + ε`. -/
theorem eventually_totalPop_le {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, ∑ i, x t i ≤ p.b / p.omega + ε := by
  have htend : Tendsto (fun t ↦ p.b / p.omega + (∑ i, x₀ i - p.b / p.omega) *
      Real.exp (-p.omega * t)) atTop (𝓝 (p.b / p.omega)) := by
    simpa only [Function.comp_apply, id_eq, mul_zero, add_zero] using tendsto_const_nhds.add
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hω))
        ).const_mul _)
  filter_upwards [htend.eventually (Iic_mem_nhds (lt_add_of_pos_right (p.b / p.omega) hε)),
    eventually_ge_atTop (0 : ℝ)] with t hgt ht
  have hsol := totalPop_le_of_sol hω (hx.continuousOn_Icc (t + 1)) (fun _ hs ↦ hx.hasDerivAt hs.1)
    (fun _ hs ↦ tbDriftVF_global_nonneg hp hx₀ hx hs.1) t ⟨ht, by linarith⟩
  rw [hx.apply_zero] at hsol; exact hsol.trans hgt

/-- Limit superior bound `Filter.limsup (fun t ↦ ∑ i, x t i) atTop ≤ p.b / p.omega` for every
nonnegative global solution. -/
theorem limsup_totalPop_le {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x) :
    limsup (fun t ↦ ∑ i, x t i) atTop ≤ p.b / p.omega :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact Finset.sum_nonneg fun i _ ↦
        (ODE.mem_nonnegOrthant_iff.mp (tbDriftVF_global_nonneg hp hx₀ hx ht)) i)
    (eventually_totalPop_le hp hω hx₀ hx hε)

/-- **Attracting property of `tbFeasibleRegion p`** (repaired Theorem 1, part 2): every global
solution starting in `ODE.nonnegOrthant (Fin 5)` enters the `ε`-neighborhood of
`tbFeasibleRegion p` for every `ε > 0`. -/
theorem tbFeasibleRegion_attracting {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, ∃ z ∈ tbFeasibleRegion p, ‖x t - z‖ ≤ ε := by
  filter_upwards [eventually_totalPop_le hp hω hx₀ hx hε, eventually_ge_atTop (0 : ℝ)] with
    t hpop ht
  have hxt_nn := ODE.mem_nonnegOrthant_iff.mp (tbDriftVF_global_nonneg hp hx₀ hx ht)
  by_cases hmem : ∑ i, x t i ≤ p.b / p.omega
  · exact ⟨x t, mem_tbFeasibleRegion_iff.mpr ⟨hxt_nn, hmem⟩, by simp [hε.le]⟩
  · have hlt : p.b / p.omega < ∑ i, x t i := lt_of_not_ge hmem
    have hbw_nn : 0 ≤ p.b / p.omega := div_nonneg hp.b_nonneg hω.le
    have hS_pos : 0 < ∑ i, x t i := hbw_nn.trans_lt hlt
    let θ : ℝ := (p.b / p.omega) / ∑ i, x t i
    have hθ_lt : θ < 1 := (div_lt_one hS_pos).mpr hlt
    let z : EuclideanSpace ℝ (Fin 5) := θ • x t
    have hz_mem : z ∈ tbFeasibleRegion p := by
      rw [mem_tbFeasibleRegion_iff]
      refine ⟨fun i ↦ mul_nonneg (div_nonneg hbw_nn hS_pos.le) (hxt_nn i), ?_⟩
      simp only [z, θ, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact le_of_eq (div_mul_cancel₀ _ hS_pos.ne')
    have hnorm_le_sum : ‖x t‖ ≤ ∑ i, x t i := by
      rw [← sq_le_sq₀ (norm_nonneg _) hS_pos.le, EuclideanSpace.real_norm_sq_eq]
      have hsq_le : ∑ i, (x t i) ^ 2 ≤ ∑ i, x t i * ∑ j, x t j := Finset.sum_le_sum fun i _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ hxt_nn j) (Finset.mem_univ i)) (hxt_nn i)
      simpa only [← Finset.sum_mul, sq] using hsq_le
    refine ⟨z, hz_mem, ?_⟩
    rw [show x t - z = (1 - θ) • x t by dsimp only [z]; rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_lt.le)]
    have hle := mul_le_mul_of_nonneg_left hnorm_le_sum (sub_nonneg.mpr hθ_lt.le)
    rw [show (1 - θ) * ∑ i, x t i = ∑ i, x t i - p.b / p.omega by
      dsimp only [θ]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hS_pos.ne']] at hle
    linarith

/-- Distance convergence `Metric.infDist (x t) (tbFeasibleRegion p) → 0` as `t → +∞` for every
nonnegative global solution. -/
theorem tendsto_infDist_tbFeasibleRegion_zero {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hx : ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x) :
    Tendsto (fun t ↦ Metric.infDist (x t) (tbFeasibleRegion p)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tbFeasibleRegion_attracting hp hω hx₀ hx (half_pos hε))
  refine ⟨T, fun t ht ↦ ?_⟩; obtain ⟨z, hz, hdist⟩ := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hz).trans_lt (by rw [dist_eq_norm]; linarith)

/-- Concrete non-vacuity instantiation: the baseline Table 2 model admits a unique global
solution starting at `table2ScaledInitialState`, remaining in `tbFeasibleRegion table2TBParams`. -/
theorem table2_existsUnique_globalSolution :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF table2TBParams y)
        table2ScaledInitialState x ∧
      (∀ t ≥ 0, x t ∈ tbFeasibleRegion table2TBParams) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalODESolutionIci (fun _ z ↦ tbDriftVF table2TBParams z)
          table2ScaledInitialState y → EqOn y x (Ici 0) := by
  have hω : 0 < table2TBParams.omega := table2TBParams_strictPos.omega_pos
  obtain ⟨x, hx, -, -, huniq⟩ := existsUnique_tbGlobalSolution table2TBParams_nonneg hω
    table2ScaledInitialState_mem_nonnegOrthant
  exact ⟨x, hx, tbFeasibleRegion_positivelyInvariant table2TBParams_nonneg hω
    table2ScaledInitialState_mem_tbFeasibleRegion hx, huniq⟩

/-- **Global `[0, ∞)` existence, uniqueness, and strict positivity** for `p.Nonneg`, `0 < p.omega`,
and strictly positive initial data `∀ i, 0 < x₀ i`. -/
theorem existsUnique_tbGlobalSolution_pos {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : ∀ i : Fin 5, 0 < x₀ i) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF p y) x₀ x ∧
      (∀ t ≥ 0, ∀ i : Fin 5, 0 < x t i) ∧
      (∀ t ≥ 0, ∑ i, x t i ≤ max (∑ i, x₀ i) (p.b / p.omega)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalODESolutionIci (fun _ z ↦ tbDriftVF p z) x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx, -, hbd, huniq⟩ := existsUnique_tbGlobalSolution hp hω (fun i ↦ (hx₀ i).le)
  exact ⟨x, hx, tbDriftVF_global_pos hp hx₀ hx, hbd, huniq⟩

/-- Concrete Table 2 instantiation with strict positivity for all `t ≥ 0`. -/
theorem table2_existsUnique_globalSolution_pos :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalODESolutionIci (fun _ y ↦ tbDriftVF table2TBParams y)
        table2ScaledInitialState x ∧
      (∀ t ≥ 0, ∀ i : Fin 5, 0 < x t i) ∧
      (∀ t ≥ 0, x t ∈ tbFeasibleRegion table2TBParams) := by
  obtain ⟨x, hx, hpos, -, -⟩ := existsUnique_tbGlobalSolution_pos table2TBParams_nonneg
    table2TBParams_strictPos.omega_pos (x₀ := table2ScaledInitialState)
    (fun i ↦ by fin_cases i <;> simp)
  exact ⟨x, hx, hpos, tbFeasibleRegion_positivelyInvariant table2TBParams_nonneg
    table2TBParams_strictPos.omega_pos table2ScaledInitialState_mem_tbFeasibleRegion hx⟩

end PositivityAndBoundedness

/-! ## §2.2 Disease-Free Equilibrium Candidate (`E₀`) -/

section DiseaseFreeEquilibrium

/-- Candidate disease-free point `E₀ = (b / (λ₁ + μ₁), 0, 0, 0, 0)`. -/
@[expose] noncomputable def tbDFE (p : TBParams) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![p.b / (p.lambda1 + p.mu1), 0, 0, 0, 0]
/-- Defining equality for `tbDFE`. -/
theorem tbDFE_def (p : TBParams) :
    tbDFE p = WithLp.toLp 2 ![p.b / (p.lambda1 + p.mu1), 0, 0, 0, 0] := rfl
/-- Zeroth coordinate (`U`) of `tbDFE p`. -/
@[simp, grind =] theorem tbDFE_apply_0 (p : TBParams) : tbDFE p 0 = p.b / (p.lambda1 + p.mu1) := rfl
/-- First coordinate (`T_l`) of `tbDFE p`. -/
@[simp, grind =] theorem tbDFE_apply_1 (p : TBParams) : tbDFE p 1 = 0 := rfl
/-- Second coordinate (`T_d`) of `tbDFE p`. -/
@[simp, grind =] theorem tbDFE_apply_2 (p : TBParams) : tbDFE p 2 = 0 := rfl
/-- Third coordinate (`T_t`) of `tbDFE p`. -/
@[simp, grind =] theorem tbDFE_apply_3 (p : TBParams) : tbDFE p 3 = 0 := rfl
/-- Fourth coordinate (`R`) of `tbDFE p`. -/
@[simp, grind =] theorem tbDFE_apply_4 (p : TBParams) : tbDFE p 4 = 0 := rfl

/-- Exact evaluation of `tbDriftVF p` at `tbDFE p`: only the `T_d` component is nonzero when
`p.lambda1 + p.mu1 ≠ 0`, equaling `p.lambda1 * (p.b / (p.lambda1 + p.mu1))`. -/
theorem tbDriftVF_tbDFE {p : TBParams} (hden : p.lambda1 + p.mu1 ≠ 0) :
    tbDriftVF p (tbDFE p) =
      (p.lambda1 * (p.b / (p.lambda1 + p.mu1))) • EuclideanSpace.single 2 1 := by
  ext i; induction i using fin5_cases <;>
    simp only [tbDriftVF_apply_0, tbDriftVF_apply_1, tbDriftVF_apply_2, tbDriftVF_apply_3,
      tbDriftVF_apply_4, tbDFE_apply_0, tbDFE_apply_1, tbDFE_apply_2, tbDFE_apply_3,
      tbDFE_apply_4, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.reduceEq,
      ite_true, ite_false]
  · rw [mul_div_cancel₀ _ hden]; norm_num
  all_goals norm_num

/-- `tbDFE p` is an equilibrium of `tbDriftVF p` (when `p.lambda1 + p.mu1 ≠ 0`) if and only if
`p.lambda1 = 0 ∨ p.b = 0`. -/
theorem tbDriftVF_tbDFE_eq_zero_iff {p : TBParams} (hden : p.lambda1 + p.mu1 ≠ 0) :
    tbDriftVF p (tbDFE p) = 0 ↔ p.lambda1 = 0 ∨ p.b = 0 := by
  rw [tbDriftVF_tbDFE hden, smul_eq_zero]
  have hsingle : EuclideanSpace.single (2 : Fin 5) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) h
    simp only [PiLp.single_apply, PiLp.zero_apply, ite_true] at h2; exact one_ne_zero h2
  simp [hsingle, hden]

/-- For Table 2 baseline parameters, `tbDFE table2TBParams` is not an equilibrium. -/
theorem tbDriftVF_table2DFE_ne_zero : tbDriftVF table2TBParams (tbDFE table2TBParams) ≠ 0 := by
  have hden : table2TBParams.lambda1 + table2TBParams.mu1 ≠ 0 := by
    simp only [table2TBParams_lambda1, table2TBParams_mu1]; norm_num
  rw [Ne, tbDriftVF_tbDFE_eq_zero_iff hden]
  simp only [table2TBParams_lambda1, table2TBParams_b]; norm_num

/-- `tbDFE p` belongs to `tbFeasibleRegion p` whenever `p.Nonneg` and `0 < p.omega`. -/
theorem tbDFE_mem_tbFeasibleRegion {p : TBParams} (hp : p.Nonneg) (hω : 0 < p.omega) :
    tbDFE p ∈ tbFeasibleRegion p := by
  have hden_pos : 0 < p.lambda1 + p.mu1 := by linarith [hp.lambda1_nonneg, p.omega_le_mu1]
  rw [mem_tbFeasibleRegion_iff]
  refine ⟨fun i ↦ by induction i using fin5_cases <;>
      [exact div_nonneg hp.b_nonneg hden_pos.le; exact le_rfl; exact le_rfl; exact le_rfl;
       exact le_rfl], ?_⟩
  rw [Fin.sum_univ_five, tbDFE_apply_0, tbDFE_apply_1, tbDFE_apply_2, tbDFE_apply_3, tbDFE_apply_4]
  simpa only [add_zero] using
    div_le_div_of_nonneg_left hp.b_nonneg hω (by linarith [hp.lambda1_nonneg, p.omega_le_mu1])

end DiseaseFreeEquilibrium

/-! ## §2.3 Infected / Endemic Equilibrium (`E^*`) -/

section EndemicEquilibrium

/-- Auxiliary constant `A = λ₃ + μ₂` for the infected equilibrium. -/
@[expose] def tbEndemicA (p : TBParams) : ℝ := p.lambda3 + p.mu2
/-- Defining equality for `tbEndemicA`. -/
theorem tbEndemicA_def (p : TBParams) : tbEndemicA p = p.lambda3 + p.mu2 := rfl
/-- Auxiliary constant `B = λ₅ + λ₆ + μ₄` for the infected equilibrium. -/
@[expose] def tbEndemicB (p : TBParams) : ℝ := p.lambda5 + p.lambda6 + p.mu4
/-- Defining equality for `tbEndemicB`. -/
theorem tbEndemicB_def (p : TBParams) : tbEndemicB p = p.lambda5 + p.lambda6 + p.mu4 := rfl
/-- Auxiliary constant `C = λ₄ + μ₃ + σ` for the infected equilibrium. -/
@[expose] def tbEndemicC (p : TBParams) : ℝ := p.lambda4 + p.mu3 + p.sigma
/-- Defining equality for `tbEndemicC`. -/
theorem tbEndemicC_def (p : TBParams) : tbEndemicC p = p.lambda4 + p.mu3 + p.sigma := rfl
/-- Auxiliary constant `D = b λ₂ - (λ₁ + μ₁) A` for the infected equilibrium. -/
@[expose] def tbEndemicD (p : TBParams) : ℝ :=
  p.b * p.lambda2 - (p.lambda1 + p.mu1) * tbEndemicA p
/-- Defining equality for `tbEndemicD`. -/
theorem tbEndemicD_def (p : TBParams) :
    tbEndemicD p = p.b * p.lambda2 - (p.lambda1 + p.mu1) * tbEndemicA p := rfl
/-- Numerator `x = -(λ₁ A / λ₂ + λ₃ D / (λ₂ A))` determining `T_t^* = x / y`. -/
@[expose] noncomputable def tbEndemicX (p : TBParams) : ℝ :=
  -((p.lambda1 * tbEndemicA p) / p.lambda2 +
    (p.lambda3 * tbEndemicD p) / (p.lambda2 * tbEndemicA p))
/-- Defining equality for `tbEndemicX`. -/
theorem tbEndemicX_def (p : TBParams) : tbEndemicX p =
    -((p.lambda1 * tbEndemicA p) / p.lambda2 +
      (p.lambda3 * tbEndemicD p) / (p.lambda2 * tbEndemicA p)) := rfl
/-- Denominator `y = λ₇ λ₅ / (λ₇ + μ₅) - B C / λ₄ + λ₆` determining `T_t^* = x / y`. -/
@[expose] noncomputable def tbEndemicY (p : TBParams) : ℝ :=
  (p.lambda7 * p.lambda5) / (p.lambda7 + p.mu5) -
    (tbEndemicB p * tbEndemicC p) / p.lambda4 + p.lambda6
/-- Defining equality for `tbEndemicY`. -/
theorem tbEndemicY_def (p : TBParams) : tbEndemicY p =
    (p.lambda7 * p.lambda5) / (p.lambda7 + p.mu5) -
      (tbEndemicB p * tbEndemicC p) / p.lambda4 + p.lambda6 := rfl
/-- Infected / endemic equilibrium `E^* = (U^*, T_l^*, T_d^*, T_t^*, R^*)`. -/
@[expose] noncomputable def tbEndemicEquilibrium (p : TBParams) : EuclideanSpace ℝ (Fin 5) :=
  let Tt := tbEndemicX p / tbEndemicY p
  WithLp.toLp 2 ![tbEndemicA p / p.lambda2, tbEndemicD p / (tbEndemicA p * p.lambda2),
    tbEndemicB p * Tt / p.lambda4, Tt, p.lambda5 * Tt / (p.lambda7 + p.mu5)]
/-- Defining equality for `tbEndemicEquilibrium`. -/
theorem tbEndemicEquilibrium_def (p : TBParams) :
    tbEndemicEquilibrium p = WithLp.toLp 2 ![tbEndemicA p / p.lambda2,
      tbEndemicD p / (tbEndemicA p * p.lambda2),
      tbEndemicB p * (tbEndemicX p / tbEndemicY p) / p.lambda4, tbEndemicX p / tbEndemicY p,
      p.lambda5 * (tbEndemicX p / tbEndemicY p) / (p.lambda7 + p.mu5)] := rfl
/-- Zeroth coordinate (`U^*`) of `tbEndemicEquilibrium p`. -/
@[simp, grind =] theorem tbEndemicEquilibrium_apply_0 (p : TBParams) :
    tbEndemicEquilibrium p 0 = tbEndemicA p / p.lambda2 := rfl
/-- First coordinate (`T_l^*`) of `tbEndemicEquilibrium p`. -/
@[simp, grind =] theorem tbEndemicEquilibrium_apply_1 (p : TBParams) :
    tbEndemicEquilibrium p 1 = tbEndemicD p / (tbEndemicA p * p.lambda2) := rfl
/-- Second coordinate (`T_d^*`) of `tbEndemicEquilibrium p`. -/
@[simp, grind =] theorem tbEndemicEquilibrium_apply_2 (p : TBParams) :
    tbEndemicEquilibrium p 2 = tbEndemicB p * (tbEndemicX p / tbEndemicY p) / p.lambda4 := rfl
/-- Third coordinate (`T_t^*`) of `tbEndemicEquilibrium p`. -/
@[simp, grind =] theorem tbEndemicEquilibrium_apply_3 (p : TBParams) :
    tbEndemicEquilibrium p 3 = tbEndemicX p / tbEndemicY p := rfl
/-- Fourth coordinate (`R^*`) of `tbEndemicEquilibrium p`. -/
@[simp, grind =] theorem tbEndemicEquilibrium_apply_4 (p : TBParams) :
    tbEndemicEquilibrium p 4 =
      p.lambda5 * (tbEndemicX p / tbEndemicY p) / (p.lambda7 + p.mu5) := rfl

/-- For strictly positive parameters, `0 < tbEndemicD p` holds iff `1 < tbBasicReprodNum p`. -/
theorem tbEndemicD_pos_iff_R0_gt_one {p : TBParams} (hp : p.StrictPos) :
    0 < tbEndemicD p ↔ 1 < tbBasicReprodNum p := by
  have hden := mul_pos (add_pos hp.lambda1_pos hp.mu1_pos) (add_pos hp.lambda3_pos hp.mu2_pos)
  rw [tbEndemicD_def, tbEndemicA_def, tbBasicReprodNum_def, lt_div_iff₀ hden, one_mul, sub_pos]
  constructor <;> intro h <;> linarith

/-- Under `p.StrictPos` and `1 < tbBasicReprodNum p`, `tbEndemicX p` is strictly negative. -/
theorem tbEndemicX_neg {p : TBParams} (hp : p.StrictPos) (hR0 : 1 < tbBasicReprodNum p) :
    tbEndemicX p < 0 := by
  have hD := (tbEndemicD_pos_iff_R0_gt_one hp).mpr hR0
  have hA : 0 < tbEndemicA p := add_pos hp.lambda3_pos hp.mu2_pos
  have ht1 := div_pos (mul_pos hp.lambda1_pos hA) hp.lambda2_pos
  have ht2 := div_pos (mul_pos hp.lambda3_pos hD) (mul_pos hp.lambda2_pos hA)
  rw [tbEndemicX_def]; linarith

/-- Under `p.StrictPos`, `tbEndemicY p` is strictly negative. -/
theorem tbEndemicY_neg {p : TBParams} (hp : p.StrictPos) : tbEndemicY p < 0 := by
  have h4 := hp.lambda4_pos.ne'; have h75 := (add_pos hp.lambda7_pos hp.mu5_pos).ne'
  have hid : -tbEndemicY p * (p.lambda4 * (p.lambda7 + p.mu5)) =
      p.lambda4 * p.lambda5 * p.mu5 + p.lambda4 * p.mu4 * (p.lambda7 + p.mu5) +
      tbEndemicB p * (p.mu3 + p.sigma) * (p.lambda7 + p.mu5) := by
    rw [tbEndemicY_def, tbEndemicB_def, tbEndemicC_def]; field_simp; ring
  have hl4 := hp.lambda4_pos; have hl5 := hp.lambda5_pos; have hm5 := hp.mu5_pos
  have hm4 := hp.mu4_pos; have hl7 := hp.lambda7_pos; have hm3s := add_pos hp.mu3_pos hp.sigma_pos
  have hB : 0 < tbEndemicB p := by rw [tbEndemicB_def]; linarith [hp.lambda6_pos]
  have hden := mul_pos hp.lambda4_pos (add_pos hp.lambda7_pos hp.mu5_pos)
  nlinarith [show 0 < p.lambda4 * p.lambda5 * p.mu5 + p.lambda4 * p.mu4 * (p.lambda7 + p.mu5) +
    tbEndemicB p * (p.mu3 + p.sigma) * (p.lambda7 + p.mu5) by positivity]

/-- When `p.StrictPos` and `1 < tbBasicReprodNum p`, every coordinate of `tbEndemicEquilibrium p`
is strictly positive. -/
theorem tbEndemicEquilibrium_pos {p : TBParams} (hp : p.StrictPos)
    (hR0 : 1 < tbBasicReprodNum p) : ∀ i : Fin 5, 0 < tbEndemicEquilibrium p i := by
  have hA : 0 < tbEndemicA p := add_pos hp.lambda3_pos hp.mu2_pos
  have hB : 0 < tbEndemicB p := by
    rw [tbEndemicB_def]; linarith [hp.lambda5_pos, hp.lambda6_pos, hp.mu4_pos]
  have hD := (tbEndemicD_pos_iff_R0_gt_one hp).mpr hR0
  have hTt := div_pos_of_neg_of_neg (tbEndemicX_neg hp hR0) (tbEndemicY_neg hp)
  intro i; induction i using fin5_cases
  · rw [tbEndemicEquilibrium_apply_0]; exact div_pos hA hp.lambda2_pos
  · rw [tbEndemicEquilibrium_apply_1]; exact div_pos hD (mul_pos hA hp.lambda2_pos)
  · rw [tbEndemicEquilibrium_apply_2]; exact div_pos (mul_pos hB hTt) hp.lambda4_pos
  · rw [tbEndemicEquilibrium_apply_3]; exact hTt
  · rw [tbEndemicEquilibrium_apply_4]
    exact div_pos (mul_pos hp.lambda5_pos hTt) (add_pos hp.lambda7_pos hp.mu5_pos)

/-- Under `p.StrictPos`, `tbEndemicEquilibrium p` is an equilibrium of `tbDriftVF p`. -/
theorem tbDriftVF_tbEndemicEquilibrium {p : TBParams} (hp : p.StrictPos) :
    tbDriftVF p (tbEndemicEquilibrium p) = 0 := by
  have hA : tbEndemicA p ≠ 0 := (add_pos hp.lambda3_pos hp.mu2_pos).ne'
  have hl2 := hp.lambda2_pos.ne'; have hl4 := hp.lambda4_pos.ne'
  have h75 := (add_pos hp.lambda7_pos hp.mu5_pos).ne'; have hY := (tbEndemicY_neg hp).ne
  ext i; induction i using fin5_cases <;> rw [PiLp.zero_apply]
  · rw [tbDriftVF_apply_0, tbEndemicEquilibrium_apply_0, tbEndemicEquilibrium_apply_1,
      tbEndemicD_def]; field_simp; ring
  · rw [tbDriftVF_apply_1, tbEndemicEquilibrium_apply_0, tbEndemicEquilibrium_apply_1,
      ← tbEndemicA_def p]; field_simp; ring
  · rw [tbDriftVF_apply_2, tbEndemicEquilibrium_apply_0, tbEndemicEquilibrium_apply_1,
      tbEndemicEquilibrium_apply_2, tbEndemicEquilibrium_apply_3, tbEndemicEquilibrium_apply_4,
      ← tbEndemicC_def p]
    have hs1 : p.lambda1 * (tbEndemicA p / p.lambda2) +
        p.lambda3 * (tbEndemicD p / (tbEndemicA p * p.lambda2)) = -tbEndemicX p := by
      rw [tbEndemicX_def]; field_simp
    have hs2 : -(tbEndemicC p * (tbEndemicB p * (tbEndemicX p / tbEndemicY p) / p.lambda4)) +
        p.lambda6 * (tbEndemicX p / tbEndemicY p) +
        p.lambda7 * (p.lambda5 * (tbEndemicX p / tbEndemicY p) / (p.lambda7 + p.mu5)) =
        tbEndemicY p * (tbEndemicX p / tbEndemicY p) := by
      rw [tbEndemicY_def]; field_simp; ring
    linarith [mul_div_cancel₀ (tbEndemicX p) hY]
  · rw [tbDriftVF_apply_3, tbEndemicEquilibrium_apply_2, tbEndemicEquilibrium_apply_3,
      ← tbEndemicB_def p]; field_simp; ring
  · rw [tbDriftVF_apply_4, tbEndemicEquilibrium_apply_3, tbEndemicEquilibrium_apply_4]
    field_simp; ring

/-- When `p.StrictPos` and `1 < tbBasicReprodNum p`, `tbEndemicEquilibrium p` lies in
`tbFeasibleRegion p`. -/
theorem tbEndemicEquilibrium_mem_tbFeasibleRegion {p : TBParams} (hp : p.StrictPos)
    (hR0 : 1 < tbBasicReprodNum p) : tbEndemicEquilibrium p ∈ tbFeasibleRegion p := by
  have hpos := tbEndemicEquilibrium_pos hp hR0
  have hsum0 : ∑ i, tbDriftVF p (tbEndemicEquilibrium p) i = 0 := by
    rw [tbDriftVF_tbEndemicEquilibrium hp]; simp
  rw [mem_tbFeasibleRegion_iff]
  exact ⟨fun i ↦ (hpos i).le, (le_div_iff₀ hp.omega_pos).mpr
    (by linarith [tbDriftVF_sum_le (p := p) (fun i ↦ (hpos i).le)])⟩

/-- For `table2TBParams`, every coordinate of `tbEndemicEquilibrium table2TBParams` is positive. -/
theorem table2EndemicEquilibrium_pos : ∀ i : Fin 5, 0 < tbEndemicEquilibrium table2TBParams i :=
  tbEndemicEquilibrium_pos table2TBParams_strictPos table2BasicReprodNum_gt_one
/-- For `table2TBParams`, `tbEndemicEquilibrium table2TBParams` is a steady state. -/
theorem tbDriftVF_table2EndemicEquilibrium :
    tbDriftVF table2TBParams (tbEndemicEquilibrium table2TBParams) = 0 :=
  tbDriftVF_tbEndemicEquilibrium table2TBParams_strictPos

end EndemicEquilibrium

/-! ## §2.4 Next-Generation Matrix (`F_j`, `V_j`, `R_0`) -/

section NextGenerationMatrix

/-- New-infection Jacobian `F_j` with respect to `(T_l, T_d, T_t)` at susceptible level `U`. -/
@[expose] def tbNextGenF (p : TBParams) (U : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then p.lambda2 * U else 0
/-- Defining equality for `tbNextGenF`. -/
theorem tbNextGenF_def (p : TBParams) (U : ℝ) :
    tbNextGenF p U = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then p.lambda2 * U else 0 := rfl
/-- Evaluation formula for `tbNextGenF`. -/
@[simp, grind =] theorem tbNextGenF_apply (p : TBParams) (U : ℝ) (i j : Fin 3) :
    tbNextGenF p U i j = if i = 0 ∧ j = 0 then p.lambda2 * U else 0 := rfl

/-- Transition Jacobian `V_j` with respect to `(T_l, T_d, T_t)`. -/
@[expose] def tbNextGenV (p : TBParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -(p.lambda3 + p.mu2) else if i = 1 ∧ j = 0 then p.lambda3
    else if i = 1 ∧ j = 1 then -(p.lambda4 + p.mu3 + p.sigma) else if i = 1 ∧ j = 2 then p.lambda6
    else if i = 2 ∧ j = 1 then p.lambda4
    else if i = 2 ∧ j = 2 then -(p.lambda5 + p.lambda6 + p.mu4) else 0
/-- Defining equality for `tbNextGenV`. -/
theorem tbNextGenV_def (p : TBParams) : tbNextGenV p = Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -(p.lambda3 + p.mu2) else if i = 1 ∧ j = 0 then p.lambda3
    else if i = 1 ∧ j = 1 then -(p.lambda4 + p.mu3 + p.sigma) else if i = 1 ∧ j = 2 then p.lambda6
    else if i = 2 ∧ j = 1 then p.lambda4
    else if i = 2 ∧ j = 2 then -(p.lambda5 + p.lambda6 + p.mu4) else 0 := rfl
/-- Evaluation formula for `tbNextGenV`. -/
@[simp, grind =] theorem tbNextGenV_apply (p : TBParams) (i j : Fin 3) : tbNextGenV p i j =
    if i = 0 ∧ j = 0 then -(p.lambda3 + p.mu2) else if i = 1 ∧ j = 0 then p.lambda3
    else if i = 1 ∧ j = 1 then -(p.lambda4 + p.mu3 + p.sigma) else if i = 1 ∧ j = 2 then p.lambda6
    else if i = 2 ∧ j = 1 then p.lambda4
    else if i = 2 ∧ j = 2 then -(p.lambda5 + p.lambda6 + p.mu4) else 0 := rfl

/-- Determinant of the lower-right `2 × 2` `(T_d, T_t)` subblock of `tbNextGenV p`. -/
@[expose] def tbNextGenDet2 (p : TBParams) : ℝ :=
  (p.lambda4 + p.mu3 + p.sigma) * (p.lambda5 + p.lambda6 + p.mu4) - p.lambda4 * p.lambda6
/-- Defining equality for `tbNextGenDet2`. -/
theorem tbNextGenDet2_def (p : TBParams) : tbNextGenDet2 p =
    (p.lambda4 + p.mu3 + p.sigma) * (p.lambda5 + p.lambda6 + p.mu4) - p.lambda4 * p.lambda6 := rfl

/-- Under `p.StrictPos`, `0 < tbNextGenDet2 p`. -/
theorem tbNextGenDet2_pos {p : TBParams} (hp : p.StrictPos) : 0 < tbNextGenDet2 p := by
  rw [tbNextGenDet2_def]; have hl4 := hp.lambda4_pos; have hl5 := hp.lambda5_pos
  have hl6 := hp.lambda6_pos; have hm3 := hp.mu3_pos; have hm4 := hp.mu4_pos
  have hs := hp.sigma_pos
  nlinarith [show (p.lambda4 + p.mu3 + p.sigma) * (p.lambda5 + p.lambda6 + p.mu4) -
    p.lambda4 * p.lambda6 = p.lambda4 * (p.lambda5 + p.mu4) +
    (p.mu3 + p.sigma) * (p.lambda5 + p.lambda6 + p.mu4) by ring]

/-- Exact determinant of `tbNextGenV p`. -/
theorem det_tbNextGenV (p : TBParams) :
    (tbNextGenV p).det = -(p.lambda3 + p.mu2) * tbNextGenDet2 p := by
  rw [Matrix.det_fin_three, tbNextGenDet2_def]; simp [tbNextGenV_apply]; ring

/-- Explicit closed-form inverse of `tbNextGenV p`. -/
@[expose] noncomputable def tbNextGenVInv (p : TBParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := p.lambda3 + p.mu2; let b1 := p.lambda4 + p.mu3 + p.sigma
  let c := p.lambda5 + p.lambda6 + p.mu4; let d := tbNextGenDet2 p
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 / a else if i = 1 ∧ j = 0 then -(c * p.lambda3) / (a * d)
    else if i = 1 ∧ j = 1 then -c / d else if i = 1 ∧ j = 2 then -p.lambda6 / d
    else if i = 2 ∧ j = 0 then -(p.lambda4 * p.lambda3) / (a * d)
    else if i = 2 ∧ j = 1 then -p.lambda4 / d else if i = 2 ∧ j = 2 then -b1 / d else 0
/-- Defining equality for `tbNextGenVInv`. -/
theorem tbNextGenV_inv_def (p : TBParams) : tbNextGenVInv p = Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 / (p.lambda3 + p.mu2)
    else if i = 1 ∧ j = 0 then
      -((p.lambda5 + p.lambda6 + p.mu4) * p.lambda3) / ((p.lambda3 + p.mu2) * tbNextGenDet2 p)
    else if i = 1 ∧ j = 1 then -(p.lambda5 + p.lambda6 + p.mu4) / tbNextGenDet2 p
    else if i = 1 ∧ j = 2 then -p.lambda6 / tbNextGenDet2 p
    else if i = 2 ∧ j = 0 then -(p.lambda4 * p.lambda3) / ((p.lambda3 + p.mu2) * tbNextGenDet2 p)
    else if i = 2 ∧ j = 1 then -p.lambda4 / tbNextGenDet2 p
    else if i = 2 ∧ j = 2 then -(p.lambda4 + p.mu3 + p.sigma) / tbNextGenDet2 p else 0 := rfl
/-- Evaluation formula for `tbNextGenVInv`. -/
@[simp, grind =] theorem tbNextGenV_inv_apply (p : TBParams) (i j : Fin 3) :
    tbNextGenVInv p i j = if i = 0 ∧ j = 0 then -1 / (p.lambda3 + p.mu2)
      else if i = 1 ∧ j = 0 then
        -((p.lambda5 + p.lambda6 + p.mu4) * p.lambda3) / ((p.lambda3 + p.mu2) * tbNextGenDet2 p)
      else if i = 1 ∧ j = 1 then -(p.lambda5 + p.lambda6 + p.mu4) / tbNextGenDet2 p
      else if i = 1 ∧ j = 2 then -p.lambda6 / tbNextGenDet2 p
      else if i = 2 ∧ j = 0 then -(p.lambda4 * p.lambda3) / ((p.lambda3 + p.mu2) * tbNextGenDet2 p)
      else if i = 2 ∧ j = 1 then -p.lambda4 / tbNextGenDet2 p
      else if i = 2 ∧ j = 2 then -(p.lambda4 + p.mu3 + p.sigma) / tbNextGenDet2 p else 0 := rfl

/-- Right inverse identity `tbNextGenV p * tbNextGenVInv p = 1`. -/
theorem tbNextGenV_mul_inv {p : TBParams} (ha : p.lambda3 + p.mu2 ≠ 0)
    (hd : tbNextGenDet2 p ≠ 0) : tbNextGenV p * tbNextGenVInv p = 1 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, tbNextGenV_apply, tbNextGenV_inv_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> (field_simp; (try rw [tbNextGenDet2_def]); ring)
/-- Left inverse identity `tbNextGenVInv p * tbNextGenV p = 1`. -/
theorem tbNextGenV_inv_mul {p : TBParams} (ha : p.lambda3 + p.mu2 ≠ 0)
    (hd : tbNextGenDet2 p ≠ 0) : tbNextGenVInv p * tbNextGenV p = 1 := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, tbNextGenV_apply, tbNextGenV_inv_apply,
      Matrix.one_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> (field_simp; (try rw [tbNextGenDet2_def]); ring)
/-- Under `p.StrictPos`, `tbNextGenV p * tbNextGenVInv p = 1` and
`tbNextGenVInv p * tbNextGenV p = 1`. -/
theorem StrictPos.tbNextGenV_inv_both {p : TBParams} (hp : p.StrictPos) :
    tbNextGenV p * tbNextGenVInv p = 1 ∧ tbNextGenVInv p * tbNextGenV p = 1 :=
  ⟨tbNextGenV_mul_inv (add_pos hp.lambda3_pos hp.mu2_pos).ne' (tbNextGenDet2_pos hp).ne',
   tbNextGenV_inv_mul (add_pos hp.lambda3_pos hp.mu2_pos).ne' (tbNextGenDet2_pos hp).ne'⟩
/-- Identification of `(tbNextGenV p)⁻¹` with `tbNextGenVInv p`. -/
theorem tbNextGenV_inv_eq_inv {p : TBParams} (ha : p.lambda3 + p.mu2 ≠ 0)
    (hd : tbNextGenDet2 p ≠ 0) : (tbNextGenV p)⁻¹ = tbNextGenVInv p :=
  Matrix.inv_eq_right_inv (tbNextGenV_mul_inv ha hd)
/-- Explicit product `tbNextGenF p U * tbNextGenVInv p`. -/
theorem tbNextGenF_mul_tbNextGenV_inv (p : TBParams) (U : ℝ) :
    tbNextGenF p U * tbNextGenVInv p =
      Matrix.single 0 0 (-(p.lambda2 * U / (p.lambda3 + p.mu2))) := by
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
/-- At `U = tbDFE p 0`, `tbNextGenF p (tbDFE p 0) * tbNextGenVInv p` equals
`Matrix.single 0 0 (-tbBasicReprodNum p)`. -/
theorem tbNextGenF_mul_tbNextGenV_inv_at_tbDFE (p : TBParams) :
    tbNextGenF p (tbDFE p 0) * tbNextGenVInv p = Matrix.single 0 0 (-tbBasicReprodNum p) := by
  rw [tbNextGenF_mul_tbNextGenV_inv, tbDFE_apply_0, tbBasicReprodNum_def]
  congr 1; rw [mul_div_assoc', div_div, mul_comm (p.lambda1 + p.mu1)]
/-- Negated next-generation matrix `-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)` equals
`Matrix.single 0 0 (tbBasicReprodNum p)`. -/
theorem neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE (p : TBParams) :
    -(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p) = Matrix.single 0 0 (tbBasicReprodNum p) := by
  rw [tbNextGenF_mul_tbNextGenV_inv_at_tbDFE]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma single_zero_zero_eq_diagonal (c : ℝ) :
    Matrix.single (0 : Fin 3) (0 : Fin 3) c = Matrix.diagonal ![c, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma charpoly_single_zero_zero (c : ℝ) :
    (Matrix.single (0 : Fin 3) (0 : Fin 3) c).charpoly =
      (Polynomial.X - Polynomial.C c) * Polynomial.X ^ 2 := by
  rw [single_zero_zero_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, map_zero, sub_zero]; ring
private lemma hasEigenvalue_single_zero_zero_iff (c μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (Matrix.single (0 : Fin 3) (0 : Fin 3) c)) μ ↔
      μ = c ∨ μ = 0 := by
  rw [single_zero_zero_eq_diagonal, _root_.hasEigenvalue_toLin'_diagonal_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
/-- Characteristic polynomial of `-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)` is
`(X - C (tbBasicReprodNum p)) * X ^ 2`. -/
theorem charpoly_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE (p : TBParams) :
    (-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)).charpoly =
      (Polynomial.X - Polynomial.C (tbBasicReprodNum p)) * Polynomial.X ^ 2 := by
  rw [neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE]; exact charpoly_single_zero_zero _
/-- Eigenvalues of `-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)` are `tbBasicReprodNum p`
and `0`. -/
theorem hasEigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE_iff (p : TBParams) (μ : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p))) μ ↔
      μ = tbBasicReprodNum p ∨ μ = 0 := by
  rw [neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE]; exact hasEigenvalue_single_zero_zero_iff _ μ
/-- When `0 ≤ tbBasicReprodNum p`, the largest real eigenvalue of
`-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)` is `tbBasicReprodNum p`. -/
theorem isGreatest_eigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE {p : TBParams}
    (hR0 : 0 ≤ tbBasicReprodNum p) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue
      (Matrix.toLin' (-(tbNextGenF p (tbDFE p 0) * tbNextGenVInv p))) μ}
      (tbBasicReprodNum p) := by
  refine ⟨(hasEigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE_iff p _).mpr (Or.inl rfl),
    fun μ hμ ↦ ?_⟩
  rcases (hasEigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE_iff p μ).mp hμ with rfl | rfl
  · exact le_rfl
  · exact hR0
/-- Characteristic polynomial of `tbNextGenF p (tbDFE p 0) * tbNextGenVInv p` is
`(X - C (-tbBasicReprodNum p)) * X ^ 2`. -/
theorem charpoly_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE (p : TBParams) :
    (tbNextGenF p (tbDFE p 0) * tbNextGenVInv p).charpoly =
      (Polynomial.X - Polynomial.C (-tbBasicReprodNum p)) * Polynomial.X ^ 2 := by
  rw [tbNextGenF_mul_tbNextGenV_inv_at_tbDFE]; exact charpoly_single_zero_zero _
/-- Eigenvalues of `tbNextGenF p (tbDFE p 0) * tbNextGenVInv p` are `-tbBasicReprodNum p`
and `0`. -/
theorem hasEigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE_iff (p : TBParams) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)) μ ↔
      μ = -tbBasicReprodNum p ∨ μ = 0 := by
  rw [tbNextGenF_mul_tbNextGenV_inv_at_tbDFE]; exact hasEigenvalue_single_zero_zero_iff _ μ
/-- When `0 ≤ tbBasicReprodNum p`, the largest real eigenvalue of
`tbNextGenF p (tbDFE p 0) * tbNextGenVInv p` is `0`. -/
theorem isGreatest_eigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE {p : TBParams}
    (hR0 : 0 ≤ tbBasicReprodNum p) :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue
      (Matrix.toLin' (tbNextGenF p (tbDFE p 0) * tbNextGenVInv p)) μ} 0 := by
  refine ⟨(hasEigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE_iff p 0).mpr (Or.inr rfl),
    fun μ hμ ↦ ?_⟩
  rcases (hasEigenvalue_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE_iff p μ).mp hμ with rfl | rfl
  · linarith
  · exact le_rfl
/-- Concrete instantiation for `table2TBParams`: `-(tbNextGenF * (tbNextGenV)⁻¹)` at `tbDFE`
has `tbBasicReprodNum table2TBParams` as its greatest eigenvalue. -/
theorem table2_isGreatest_eigenvalue_neg_ngm :
    IsGreatest {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin'
      (-(tbNextGenF table2TBParams (tbDFE table2TBParams 0) * (tbNextGenV table2TBParams)⁻¹))) μ}
      (tbBasicReprodNum table2TBParams) := by
  have hp := table2TBParams_strictPos
  rw [tbNextGenV_inv_eq_inv (add_pos hp.lambda3_pos hp.mu2_pos).ne' (tbNextGenDet2_pos hp).ne']
  exact isGreatest_eigenvalue_neg_tbNextGenF_mul_tbNextGenV_inv_at_tbDFE
    (tbBasicReprodNum_nonneg table2TBParams_nonneg)

end NextGenerationMatrix

/-! ## §2.5 Existence and Uniqueness Theorems (Theorems 2–3) -/

section ExistenceAndUniqueness

/-- **Local Cauchy–Lipschitz / Picard–Lindelöf existence and uniqueness** (repaired Theorem 2):
on a real Banach space `E`, if `f` is continuous in `t ∈ [t₀ - a, t₀ + a]` for
every `x ∈ closedBall x₀ r` (`a > 0`, `r > 0`) and `k`-Lipschitz in `x` on `closedBall x₀ r`,
then there exists `δ ∈ (0, a]` and a unique `C¹` solution `x` on `[t₀ - δ, t₀ + δ]` satisfying
`x t₀ = x₀`, `x t ∈ closedBall x₀ r`, and `x'(t) = f t (x t)`. -/
theorem local_existence_uniqueness_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {a r k : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hf_cont : ∀ x ∈ closedBall x₀ r, ContinuousOn (fun t ↦ f t x) (Icc (t₀ - a) (t₀ + a)))
    (hf_lip : ∀ t ∈ Icc (t₀ - a) (t₀ + a),
      ∀ u ∈ closedBall x₀ r, ∀ v ∈ closedBall x₀ r, ‖f t u - f t v‖ ≤ k * ‖u - v‖) :
    ∃ δ > 0, δ ≤ a ∧ ∃ x : ℝ → E,
      ContDiffOn ℝ 1 x (Icc (t₀ - δ) (t₀ + δ)) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ r) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt x (f t (x t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt x (f t (x t)) t) ∧
      ∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) → y t₀ = x₀ →
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t) →
          EqOn y x (Icc (t₀ - δ) (t₀ + δ)) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont x₀ (mem_closedBall_self hr.le))
  let K : ℝ≥0 := (max k 0).toNNReal; let L0 : ℝ := (K : ℝ) * r + max M₀ 0 + 1
  have hL0_pos : 0 < L0 := by positivity
  let L : ℝ≥0 := L0.toNNReal; have hL_coe : (L : ℝ) = L0 := Real.coe_toNNReal L0 hL0_pos.le
  have hnorm_bound : ∀ t ∈ Icc (t₀ - a) (t₀ + a), ∀ z ∈ closedBall x₀ r, ‖f t z‖ ≤ L := by
    intro t ht z hz; rw [hL_coe]
    have hK_ge : k ≤ K := (le_max_left k 0).trans (Real.le_coe_toNNReal (max k 0))
    have h1 : ‖f t z‖ ≤ ‖f t z - f t x₀‖ + ‖f t x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f t z - f t x₀) (f t x₀)
    have h2 := (hf_lip t ht z hz x₀ (mem_closedBall_self hr.le)).trans
      (mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _))
    have h3 : (K : ℝ) * ‖z - x₀‖ ≤ (K : ℝ) * r :=
      mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) (NNReal.coe_nonneg K)
    linarith [(hM₀ t ht).trans (le_max_left M₀ 0)]
  let δ : ℝ := min a (r / (2 * L0 + 2)); have hδ_pos : 0 < δ := lt_min ha (by positivity)
  have hδ_mul_lt : L0 * δ < r := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    hL0_pos.le).trans_lt (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc (t₀ - a) (t₀ + a) := Icc_subset_Icc
    (by linarith [min_le_left a (r / (2 * L0 + 2))])
    (by linarith [min_le_left a (r / (2 * L0 + 2))])
  have hpl : IsPicardLindelof f (tmin := t₀ - δ) (tmax := t₀ + δ)
      ⟨t₀, ⟨by linarith, by linarith⟩⟩ x₀ r.toNNReal 0 L K := by
    refine ⟨fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_, fun z hz ↦ ?_,
      fun t ht z hz ↦ ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm]; rw [Real.coe_toNNReal r hr.le] at hu hv
      exact (hf_lip t (hsub ht) u hu v hv).trans (mul_le_mul_of_nonneg_right
        ((le_max_left k 0).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))
    · rw [Real.coe_toNNReal r hr.le] at hz; exact (hf_cont z hz).mono hsub
    · rw [Real.coe_toNNReal r hr.le] at hz; exact hnorm_bound t (hsub ht) z hz
    · rw [NNReal.coe_zero, sub_zero, Real.coe_toNNReal r hr.le, hL_coe]
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self]; exact hδ_mul_lt.le
  obtain ⟨x, hx0, hx_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx_cont := HasDerivWithinAt.continuousOn hx_deriv
  have hx_deriv_Ioo : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt x (f t (x t)) t := fun t ht ↦
    (hx_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hstay : ∀ y : ℝ → E, ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) → y t₀ = x₀ →
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (f t (y t)) t) →
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), y t ∈ closedBall x₀ r := fun y hy_cont hy0 hy_deriv t ht ↦ by
    by_contra hnot; rw [mem_closedBall_iff_norm, not_le] at hnot
    rcases lt_trichotomy t₀ t with hlt | rfl | hgt
    · let S : Set ℝ := {s ∈ Icc t₀ t | r ≤ ‖y s - x₀‖}; let s₁ : ℝ := sInf S
      have hy_sub : ContinuousOn (fun s ↦ ‖y s - x₀‖) (Icc t₀ t) :=
        ((hy_cont.mono (Icc_subset_Icc (by linarith) ht.2)).sub continuousOn_const).norm
      have hs₁ : s₁ ∈ S :=
        (hy_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
          ⟨t, ⟨hlt.le, le_rfl⟩, hnot.le⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
      have ht₀s₁ : t₀ < s₁ := lt_of_le_of_ne hs₁.1.1 fun heq ↦ by
        linarith [heq ▸ hs₁.2, show ‖y t₀ - x₀‖ = 0 by rw [hy0, sub_self, norm_zero]]
      have hsub_Icc : Icc t₀ s₁ ⊆ Icc (t₀ - δ) (t₀ + δ) :=
        Icc_subset_Icc (by linarith) (hs₁.1.2.trans ht.2)
      have hball_s₁ : ∀ s ∈ Ioo t₀ s₁, y s ∈ closedBall x₀ r := fun s hs ↦ by
        by_contra hsb; rw [mem_closedBall_iff_norm, not_le] at hsb
        exact (not_le_of_gt hs.2)
          (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans hs₁.1.2⟩, hsb.le⟩)
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ y s - x₀)
        (f' := fun s ↦ f s (y s)) (t₀ := t₀) (δ := 0) (K := 0) (ε := L0) ⟨le_rfl, ht₀s₁.le⟩
        ((hy_cont.mono hsub_Icc).sub continuousOn_const)
        (fun s hs ↦ (hy_deriv s ⟨by linarith [hs.1],
          hs.2.trans_le (hs₁.1.2.trans ht.2)⟩).sub_const x₀)
        (by rw [hy0, sub_self, norm_zero]) (fun s hs ↦ by
          have hb := hnorm_bound s (hsub (hsub_Icc (Ioo_subset_Icc_self hs))) (y s) (hball_s₁ s hs)
          rw [hL_coe] at hb; simpa using hb) s₁ ⟨ht₀s₁.le, le_rfl⟩
      rw [gronwallBound_K0] at hgr; dsimp only at hgr
      rw [zero_add, abs_of_nonneg (sub_nonneg.mpr ht₀s₁.le)] at hgr
      have hlt_r : L0 * (s₁ - t₀) < r :=
        (mul_le_mul_of_nonneg_left (by linarith [hs₁.1.2, ht.2]) hL0_pos.le).trans_lt hδ_mul_lt
      linarith [hs₁.2]
    · rw [hy0, sub_self, norm_zero] at hnot; linarith
    · let S : Set ℝ := {s ∈ Icc t t₀ | r ≤ ‖y s - x₀‖}; let s₁ : ℝ := sSup S
      have hy_sub : ContinuousOn (fun s ↦ ‖y s - x₀‖) (Icc t t₀) :=
        ((hy_cont.mono (Icc_subset_Icc ht.1 (by linarith))).sub continuousOn_const).norm
      have hs₁ : s₁ ∈ S :=
        (hy_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
          ⟨t, ⟨le_rfl, hgt.le⟩, hnot.le⟩ ⟨t₀, fun _ hs ↦ hs.1.2⟩
      have hs₁t₀ : s₁ < t₀ := lt_of_le_of_ne hs₁.1.2 fun heq ↦ by
        linarith [heq ▸ hs₁.2, show ‖y t₀ - x₀‖ = 0 by rw [hy0, sub_self, norm_zero]]
      have hsub_Icc : Icc s₁ t₀ ⊆ Icc (t₀ - δ) (t₀ + δ) :=
        Icc_subset_Icc (ht.1.trans hs₁.1.1) (by linarith)
      have hball_s₁ : ∀ s ∈ Ioo s₁ t₀, y s ∈ closedBall x₀ r := fun s hs ↦ by
        by_contra hsb; rw [mem_closedBall_iff_norm, not_le] at hsb
        exact (not_le_of_gt hs.1)
          (le_csSup ⟨t₀, fun _ h ↦ h.1.2⟩ ⟨⟨hs₁.1.1.trans hs.1.le, hs.2.le⟩, hsb.le⟩)
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ y s - x₀)
        (f' := fun s ↦ f s (y s)) (t₀ := t₀) (δ := 0) (K := 0) (ε := L0) ⟨hs₁t₀.le, le_rfl⟩
        ((hy_cont.mono hsub_Icc).sub continuousOn_const)
        (fun s hs ↦ (hy_deriv s ⟨(ht.1.trans hs₁.1.1).trans_lt hs.1,
          by linarith [hs.2]⟩).sub_const x₀)
        (by rw [hy0, sub_self, norm_zero]) (fun s hs ↦ by
          have hb := hnorm_bound s (hsub (hsub_Icc (Ioo_subset_Icc_self hs))) (y s) (hball_s₁ s hs)
          rw [hL_coe] at hb; simpa using hb) s₁ ⟨le_rfl, hs₁t₀.le⟩
      rw [gronwallBound_K0] at hgr; dsimp only at hgr
      rw [zero_add, abs_of_nonpos (sub_nonpos.mpr hs₁t₀.le)] at hgr
      have hlt_r : L0 * -(s₁ - t₀) < r :=
        (mul_le_mul_of_nonneg_left (by linarith [hs₁.1.1, ht.1]) hL0_pos.le).trans_lt hδ_mul_lt
      linarith [hs₁.2]
  have hx_ball := hstay x hx_cont hx0 hx_deriv_Ioo
  have hx_c1 : ContDiffOn ℝ 1 x (Icc (t₀ - δ) (t₀ + δ)) := by
    have hu := uniqueDiffOn_Icc (by linarith : t₀ - δ < t₀ + δ)
    rw [contDiffOn_one_iff_derivWithin hu]
    refine ⟨fun t ht ↦ (hx_deriv t ht).differentiableWithinAt, ?_⟩
    exact (ODE.continuousOn_comp hpl.continuousOn_uncurry hx_cont fun t ht ↦ by
      rw [Real.coe_toNNReal r hr.le]; exact hx_ball t ht).congr fun t ht ↦
        (hx_deriv t ht).derivWithin (hu.uniqueDiffWithinAt ht)
  refine ⟨δ, hδ_pos, min_le_left _ _, x, hx_c1, hx0, hx_ball, hx_deriv, hx_deriv_Ioo,
    fun y hy_cont hy0 hy_deriv ↦ ODE_solution_unique_of_mem_Icc (v := f)
      (s := fun _ ↦ closedBall x₀ r) (K := K) (t₀ := t₀) (a := t₀ - δ) (b := t₀ + δ)
      (fun t ht ↦ (hpl.lipschitzOnWith t (Ioo_subset_Icc_self ht)).mono fun z hz ↦ by
        rwa [Real.coe_toNNReal r hr.le]) ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
      hy_cont hy_deriv (fun t ht ↦ hstay y hy_cont hy0 hy_deriv t (Ioo_subset_Icc_self ht))
      hx_cont hx_deriv_Ioo (fun t ht ↦ hx_ball t (Ioo_subset_Icc_self ht)) (by rw [hy0, hx0])⟩

/-- **Local existence and uniqueness for the uncontrolled TB system** (Theorem 3):
on any domain `|t - t₀| ≤ a`, `‖x - x₀‖ ≤ r` (`a > 0`, `r > 0`), there exists `δ ∈ (0, a]` and a
unique `C¹` solution `x` of `x' = tbDriftVF p (x t)` on `[t₀ - δ, t₀ + δ]` starting at `x₀` and
remaining bounded inside `closedBall x₀ r`. -/
theorem tbUncontrolled_local_existence_uniqueness (p : TBParams) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 5)) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ δ > 0, δ ≤ a ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
      ContDiffOn ℝ 1 x (Icc (t₀ - δ) (t₀ + δ)) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), x t ∈ closedBall x₀ r) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt x (tbDriftVF p (x t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt x (tbDriftVF p (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 5), ContinuousOn y (Icc (t₀ - δ) (t₀ + δ)) → y t₀ = x₀ →
        (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt y (tbDriftVF p (y t)) t) →
          EqOn y x (Icc (t₀ - δ) (t₀ + δ)) := by
  have hlip := lipschitzOnWith_tbDriftVF_closedBall p x₀ hr.le
  exact local_existence_uniqueness_lipschitz (f := fun _ y ↦ tbDriftVF p y) ha hr
    (fun _ _ ↦ continuousOn_const)
    (fun _ _ u hu v hv ↦ by simpa only [Real.coe_toNNReal] using hlip.norm_sub_le hu hv)

end ExistenceAndUniqueness

/-! ## §2.6 Sensitivity Analysis of `tbBasicReprodNum` -/

section SensitivityAnalysis

private lemma hasDerivAt_const_div_affine_prod {num a b c t₀ : ℝ}
    (h1 : a * t₀ + b ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (fun t ↦ num / ((a * t + b) * c)) (-(num * a) / ((a * t₀ + b) ^ 2 * c)) t₀ := by
  have hden : HasDerivAt (fun t ↦ (a * t + b) * c) (a * c) t₀ := by
    simpa only [mul_one, add_zero] using (((hasDerivAt_id' t₀).const_mul a).add_const b).mul_const c
  refine (((hden.inv (mul_ne_zero h1 hc)).const_mul num).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ div_eq_mul_inv num _)).congr_deriv ?_; field_simp

private lemma deriv_neg_div_sq_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : -(a * b) / (c ^ 2 * d) < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos ha hb)) (mul_pos (sq_pos_of_pos hc) hd)

/-- Exact partial derivative of `tbBasicReprodNum` with respect to `lambda2`. -/
theorem hasDerivAt_tbBasicReprodNum_lambda2 (p : TBParams) :
    HasDerivAt (fun t ↦ tbBasicReprodNum { p with lambda2 := t })
      (p.b / ((p.lambda1 + p.mu1) * (p.lambda3 + p.mu2))) p.lambda2 := by
  simpa only [tbBasicReprodNum_def, one_mul] using
    ((hasDerivAt_id' p.lambda2).mul_const p.b).div_const _

/-- Under `p.StrictPos`, `tbBasicReprodNum` has strictly positive derivative wrt `lambda2`. -/
theorem deriv_tbBasicReprodNum_lambda2_pos {p : TBParams} (hp : p.StrictPos) :
    0 < deriv (fun t ↦ tbBasicReprodNum { p with lambda2 := t }) p.lambda2 :=
  (hasDerivAt_tbBasicReprodNum_lambda2 p).deriv ▸ div_pos hp.b_pos
    (mul_pos (add_pos hp.lambda1_pos hp.mu1_pos) (add_pos hp.lambda3_pos hp.mu2_pos))

/-- Exact partial derivative of `tbBasicReprodNum` with respect to `b`. -/
theorem hasDerivAt_tbBasicReprodNum_b (p : TBParams) :
    HasDerivAt (fun t ↦ tbBasicReprodNum { p with b := t })
      (p.lambda2 / ((p.lambda1 + p.mu1) * (p.lambda3 + p.mu2))) p.b := by
  simpa only [tbBasicReprodNum_def, mul_one] using
    ((hasDerivAt_id' p.b).const_mul p.lambda2).div_const _

/-- Under `p.StrictPos`, `tbBasicReprodNum` has strictly positive derivative wrt `b`. -/
theorem deriv_tbBasicReprodNum_b_pos {p : TBParams} (hp : p.StrictPos) :
    0 < deriv (fun t ↦ tbBasicReprodNum { p with b := t }) p.b :=
  (hasDerivAt_tbBasicReprodNum_b p).deriv ▸ div_pos hp.lambda2_pos
    (mul_pos (add_pos hp.lambda1_pos hp.mu1_pos) (add_pos hp.lambda3_pos hp.mu2_pos))

/-- Exact partial derivative of `tbBasicReprodNum` with respect to `lambda1`. -/
theorem hasDerivAt_tbBasicReprodNum_lambda1 (p : TBParams)
    (h1 : p.lambda1 + p.mu1 ≠ 0) (h2 : p.lambda3 + p.mu2 ≠ 0) :
    HasDerivAt (fun t ↦ tbBasicReprodNum { p with lambda1 := t })
      (-(p.lambda2 * p.b) / ((p.lambda1 + p.mu1) ^ 2 * (p.lambda3 + p.mu2))) p.lambda1 := by
  simp only [tbBasicReprodNum_def]
  simpa using hasDerivAt_const_div_affine_prod (num := p.lambda2 * p.b) (a := 1) (b := p.mu1)
    (c := p.lambda3 + p.mu2) (t₀ := p.lambda1) (by simpa using h1) h2
/-- Under `p.StrictPos`, `tbBasicReprodNum` has strictly negative derivative wrt `lambda1`. -/
theorem deriv_tbBasicReprodNum_lambda1_neg {p : TBParams} (hp : p.StrictPos) :
    deriv (fun t ↦ tbBasicReprodNum { p with lambda1 := t }) p.lambda1 < 0 :=
  (hasDerivAt_tbBasicReprodNum_lambda1 p (add_pos hp.lambda1_pos hp.mu1_pos).ne'
    (add_pos hp.lambda3_pos hp.mu2_pos).ne').deriv ▸ deriv_neg_div_sq_pos hp.lambda2_pos hp.b_pos
    (add_pos hp.lambda1_pos hp.mu1_pos) (add_pos hp.lambda3_pos hp.mu2_pos)
/-- Exact partial derivative of `tbBasicReprodNum` with respect to `lambda3`. -/
theorem hasDerivAt_tbBasicReprodNum_lambda3 (p : TBParams)
    (h1 : p.lambda1 + p.mu1 ≠ 0) (h2 : p.lambda3 + p.mu2 ≠ 0) :
    HasDerivAt (fun t ↦ tbBasicReprodNum { p with lambda3 := t })
      (-(p.lambda2 * p.b) / ((p.lambda1 + p.mu1) * (p.lambda3 + p.mu2) ^ 2)) p.lambda3 := by
  simp only [tbBasicReprodNum_def]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hasDerivAt_const_div_affine_prod
    (num := p.lambda2 * p.b) (a := 1) (b := p.mu2) (c := p.lambda1 + p.mu1)
    (t₀ := p.lambda3) (by simpa using h2) h1
/-- Under `p.StrictPos`, `tbBasicReprodNum` has strictly negative derivative wrt `lambda3`. -/
theorem deriv_tbBasicReprodNum_lambda3_neg {p : TBParams} (hp : p.StrictPos) :
    deriv (fun t ↦ tbBasicReprodNum { p with lambda3 := t }) p.lambda3 < 0 := by
  rw [(hasDerivAt_tbBasicReprodNum_lambda3 p (add_pos hp.lambda1_pos hp.mu1_pos).ne'
    (add_pos hp.lambda3_pos hp.mu2_pos).ne').deriv, mul_comm (p.lambda1 + p.mu1)]
  exact deriv_neg_div_sq_pos hp.lambda2_pos hp.b_pos (add_pos hp.lambda3_pos hp.mu2_pos)
    (add_pos hp.lambda1_pos hp.mu1_pos)
/-- Exact partial derivative of `tbBasicReprodNum` with respect to `mu1`. -/
theorem hasDerivAt_tbBasicReprodNum_mu1 (p : TBParams)
    (h1 : p.lambda1 + p.mu1 ≠ 0) (h2 : p.lambda3 + p.mu2 ≠ 0) :
    HasDerivAt (fun t ↦ tbBasicReprodNum { p with mu1 := t })
      (-(p.lambda2 * p.b) / ((p.lambda1 + p.mu1) ^ 2 * (p.lambda3 + p.mu2))) p.mu1 := by
  simp only [tbBasicReprodNum_def]
  simpa [add_comm] using hasDerivAt_const_div_affine_prod (num := p.lambda2 * p.b) (a := 1)
    (b := p.lambda1) (c := p.lambda3 + p.mu2) (t₀ := p.mu1) (by simpa [add_comm] using h1) h2
/-- Under `p.StrictPos`, `tbBasicReprodNum` has strictly negative derivative wrt `mu1`. -/
theorem deriv_tbBasicReprodNum_mu1_neg {p : TBParams} (hp : p.StrictPos) :
    deriv (fun t ↦ tbBasicReprodNum { p with mu1 := t }) p.mu1 < 0 :=
  (hasDerivAt_tbBasicReprodNum_mu1 p (add_pos hp.lambda1_pos hp.mu1_pos).ne'
    (add_pos hp.lambda3_pos hp.mu2_pos).ne').deriv ▸ deriv_neg_div_sq_pos hp.lambda2_pos hp.b_pos
    (add_pos hp.lambda1_pos hp.mu1_pos) (add_pos hp.lambda3_pos hp.mu2_pos)
/-- Exact partial derivative of `tbBasicReprodNum` with respect to `mu2`. -/
theorem hasDerivAt_tbBasicReprodNum_mu2 (p : TBParams)
    (h1 : p.lambda1 + p.mu1 ≠ 0) (h2 : p.lambda3 + p.mu2 ≠ 0) :
    HasDerivAt (fun t ↦ tbBasicReprodNum { p with mu2 := t })
      (-(p.lambda2 * p.b) / ((p.lambda1 + p.mu1) * (p.lambda3 + p.mu2) ^ 2)) p.mu2 := by
  simp only [tbBasicReprodNum_def]
  simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using hasDerivAt_const_div_affine_prod
    (num := p.lambda2 * p.b) (a := 1) (b := p.lambda3) (c := p.lambda1 + p.mu1)
    (t₀ := p.mu2) (by simpa [add_comm] using h2) h1
/-- Under `p.StrictPos`, `tbBasicReprodNum` has strictly negative derivative wrt `mu2`. -/
theorem deriv_tbBasicReprodNum_mu2_neg {p : TBParams} (hp : p.StrictPos) :
    deriv (fun t ↦ tbBasicReprodNum { p with mu2 := t }) p.mu2 < 0 := by
  rw [(hasDerivAt_tbBasicReprodNum_mu2 p (add_pos hp.lambda1_pos hp.mu1_pos).ne'
    (add_pos hp.lambda3_pos hp.mu2_pos).ne').deriv, mul_comm (p.lambda1 + p.mu1)]
  exact deriv_neg_div_sq_pos hp.lambda2_pos hp.b_pos (add_pos hp.lambda3_pos hp.mu2_pos)
    (add_pos hp.lambda1_pos hp.mu1_pos)

end SensitivityAnalysis
attribute [nolint defsWithUnderscore] tbBoxLipConst tbDriftJacobianMatrix tbDriftJacobian
  tbDriftClampedVF tbDFE tbEndemicA tbEndemicB tbEndemicC tbEndemicD tbEndemicX tbEndemicY
  tbEndemicEquilibrium tbNextGenF tbNextGenV tbNextGenDet2 tbNextGenVInv
end Papers.arxiv_2405_16500
