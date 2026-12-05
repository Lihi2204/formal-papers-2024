module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Juan Ramirez, Tianyue H.
   Zhang, Simon Lacoste-Julien, Jose Gallego-Posada, "On PI Controllers for Updating Lagrange
   Multipliers in Constrained Optimization", arXiv:2406.04558 (v1),
   https://arxiv.org/abs/2406.04558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04558.ConstrainedOpt
public import Papers.arxiv_2406_04558.OscillatorFlow
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quadratic Program Dynamics, Hurwitz Stability, and 1D Spectral Regimes

Formalization of `arXiv:2406.04558v1`, Appendix D.2 (, `eq:qp_problem`,
`eq:critical_damping`) and Figure 12, under standard Lean axioms.

## Main declarations

1. **Equality-constrained QP (`eq:qp_problem`)**: `eqQP`, `eqQP_obj_eq_qpObj`,
   `eqQP_isFeasible_iff`, `gradient_eqQP_obj`, `eqConstraintJacobian_eqQP`,
   `lagrangianHessianPhi_eqQP`, `constraintSecondOrderXi_eqQP`.
2. **QP oscillator & `2(n+c)` state matrix**: `qpDampingMatrix`, `qpStateMatrix`,
   `qpSourceErrataNegStateMatrix`, `IsContinuousGDNuPIFlow.hasDerivAt_qp_velocity`,
   `IsContinuousGDNuPIFlow.hasDerivAt_qp_state`, `charpoly_qpStateMatrix`,
   `charpoly_qpSourceErrataNegStateMatrix`.
3. **General-dimension Hurwitz stability & convergence**:
   `isHurwitzStable_neg_qpDampingMatrix_of_posDef`,
   `isHurwitzStable_neg_qpDampingMatrix_bilinear`,
   `re_eq_zero_of_aeval_charpoly_bilinear_zero`,
   `not_isHurwitzStable_neg_qpDampingMatrix_bilinear_zero`,
   `IsContinuousGDNuPIFlow.exists_exp_decay_qp_velocity`, `tendsto_qp_velocity_zero`,
   `existsUnique_qp_kkt_of_posDef`, `existsUnique_qp_kkt_bilinear`,
   `tendsto_qp_kkt_of_posDef`, `tendsto_qp_kkt_bilinear`.
4. **1D QP spectral analysis (`n = c = 1`, `eq:critical_damping`, `fig:2d_eigenvalues`)**:
   `qpDampingMatrix1D`, `qpDiscriminant1D`, `criticalKappaPlus`, `criticalKappaMinus`,
   `isHurwitzStable_neg_qpDampingMatrix1D_iff`, `aeval_criticalKappaPlus_iff`,
   `aeval_criticalKappaMinus_iff`, `regime_diverge_no_osc`, `regime_diverge_osc`,
   `regime_hopf_boundary`, `regime_underdamped`, `exists_neg_kappa_underdamped`,
   `zero_kappa_underdamped`, `regime_critical_damping`, `regime_overdamped`,
   `fig_2d_eigenvalues_witness`, `qp_flow_witness_fin1`.

## Source correspondence and errata

Matches `appendix.tex:346-415` and `fig:2d_eigenvalues`, repairing two source discrepancies:
- `qpStateMatrix` uses `[[0, I], [0, -U]]` instead of `- [[0, I], [0, U]]` (`appendix.tex:368`,
  which negates `[x', μ']`); both share `charpoly_qpStateMatrix`.
- Critical eigenvalues at `criticalKappaPlus` / `criticalKappaMinus` are `∓ |a| √κ_i` instead of
  `∓ a √κ_i` (`appendix.tex:404`), resolving `a < 0` in `fig:2d_eigenvalues`.
-/

public section

namespace Papers.arxiv_2406_04558

open Filter Matrix Polynomial
open scoped BigOperators ComplexOrder Gradient InnerProductSpace Matrix Topology

/-! ### 1. Equality-Constrained QP Formulation (`eq:qp_problem`) -/

section QPFormulation

/-- Equality-constrained QP $\min_x \frac{1}{2} x^\top H x + c^\top x$ s.t. $A x - b = 0$. -/
noncomputable def eqQP {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) : ConstrainedOptProblem (EuclideanSpace ℝ ιX) Empty ιC where
  obj x := (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + c ⬝ᵥ x.ofLp
  ineqCon _ j := Empty.elim j
  eqCon x := A *ᵥ x.ofLp - b

/-- Definitional equation for `eqQP`. -/
theorem eqQP_def {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) :
    eqQP H c A b =
      { obj := fun x ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + c ⬝ᵥ x.ofLp
        ineqCon := fun _ j ↦ Empty.elim j
        eqCon := fun x ↦ A *ᵥ x.ofLp - b } := by rfl

/-- Objective projection of `eqQP`. -/
@[simp, grind =]
theorem eqQP_obj {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    (eqQP H c A b).obj x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (H *ᵥ x.ofLp)) + c ⬝ᵥ x.ofLp := by rfl

/-- Inequality constraint projection of `eqQP` (vacuous on `Empty`). -/
@[simp, grind =]
theorem eqQP_ineqCon {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) (j : Empty) :
    (eqQP H c A b).ineqCon x j = Empty.elim j := by rfl

/-- Equality constraint projection of `eqQP`. -/
@[simp, grind =]
theorem eqQP_eqCon {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    (eqQP H c A b).eqCon x = A *ᵥ x.ofLp - b := by rfl

/-- Identification of `(eqQP H c A b).obj x` with `Optimization.qpObj H c x.ofLp`. -/
theorem eqQP_obj_eq_qpObj {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    (eqQP H c A b).obj x = Optimization.qpObj H c x.ofLp := by
  rw [eqQP_obj, Optimization.qpObj_def, add_comm]

/-- Feasibility for `eqQP H c A b` reduces to `A *ᵥ x.ofLp = b`. -/
theorem eqQP_isFeasible_iff {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    (eqQP H c A b).IsFeasible x ↔ A *ᵥ x.ofLp = b := by
  rw [ConstrainedOptProblem.isFeasible_iff]
  exact ⟨fun ⟨_, h⟩ ↦ funext fun j ↦ sub_eq_zero.mp (h j),
    fun h ↦ ⟨fun j ↦ Empty.elim j, fun j ↦ by simp [h]⟩⟩

private noncomputable def mulVecCLM {ιX : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) :
    EuclideanSpace ℝ ιX →L[ℝ] EuclideanSpace ℝ ιX :=
  ((WithLp.linearEquiv 2 ℝ (ιX → ℝ)).symm.toLinearMap.comp
    (H.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (ιX → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma mulVecCLM_apply {ιX : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ)
    (x : EuclideanSpace ℝ ιX) : mulVecCLM H x = WithLp.toLp 2 (H *ᵥ x.ofLp) := rfl

private lemma inner_toLp_left {ιX : Type*} [Fintype ιX] (u : ιX → ℝ) (v : EuclideanSpace ℝ ιX) :
    ⟪WithLp.toLp 2 u, v⟫_ℝ = u ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toLp_right {ιX : Type*} [Fintype ιX] (u : EuclideanSpace ℝ ιX) (v : ιX → ℝ) :
    ⟪u, WithLp.toLp 2 v⟫_ℝ = v ⬝ᵥ u.ofLp := by rw [real_inner_comm, inner_toLp_left]

private lemma inner_mulVecCLM_symm {ιX : Type*} [Fintype ιX] {H : Matrix ιX ιX ℝ}
    (hH : H.IsSymm) (u v : EuclideanSpace ℝ ιX) :
    ⟪u, mulVecCLM H v⟫_ℝ = ⟪mulVecCLM H u, v⟫_ℝ := by
  rw [mulVecCLM_apply, mulVecCLM_apply, inner_toLp_right, inner_toLp_left,
    dotProduct_comm (H *ᵥ v.ofLp), dotProduct_mulVec, ← mulVec_transpose, hH.eq]

private lemma eqQP_obj_eq_inner {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ)
    (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) :
    (eqQP H c A b).obj = fun y : EuclideanSpace ℝ ιX ↦
      (1 / 2 : ℝ) * ⟪y, mulVecCLM H y⟫_ℝ + ⟪WithLp.toLp 2 c, y⟫_ℝ := by
  ext y; rw [eqQP_obj, mulVecCLM_apply, inner_toLp_right, inner_toLp_left,
    dotProduct_comm (H *ᵥ y.ofLp)]

private lemma eqQP_eqCon_eq_inner {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ)
    (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (j : ιC) :
    (fun y : EuclideanSpace ℝ ιX ↦ (eqQP H c A b).eqCon y j) =
      fun y ↦ innerSL ℝ (WithLp.toLp 2 (A j)) y - b j := by
  ext y; simp only [eqQP_eqCon, Pi.sub_apply, innerSL_apply_apply, inner_toLp_left]; rfl

/-- The quadratic objective `(eqQP H c A b).obj` is `C²`. -/
theorem contDiff_eqQP_obj {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) : ContDiff ℝ 2 (eqQP H c A b).obj := by
  rw [eqQP_obj_eq_inner]
  exact (contDiff_const.mul (contDiff_id.inner ℝ (mulVecCLM H).contDiff)).add
    (innerSL ℝ (WithLp.toLp 2 c)).contDiff

/-- Each affine equality constraint `y ↦ (eqQP H c A b).eqCon y j` is `C²`. -/
theorem contDiff_eqQP_eqCon {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (j : ιC) :
    ContDiff ℝ 2 (fun y ↦ (eqQP H c A b).eqCon y j) := by
  rw [eqQP_eqCon_eq_inner]
  exact (innerSL ℝ (WithLp.toLp 2 (A j))).contDiff.sub contDiff_const

/-- Exact gradient `HasGradientAt` for `(eqQP H c A b).obj` when `H` is symmetric. -/
theorem hasGradientAt_eqQP_obj {ιX ιC : Type*} [Fintype ιX] {H : Matrix ιX ιX ℝ}
    (hH : H.IsSymm) (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    HasGradientAt (eqQP H c A b).obj (WithLp.toLp 2 (H *ᵥ x.ofLp + c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, eqQP_obj_eq_inner]
  have hquad := ((hasFDerivAt_id x).inner ℝ (mulVecCLM H).hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine (hquad.add ((innerSL ℝ (WithLp.toLp 2 c)).hasFDerivAt (x := x))).congr_fderiv ?_
  ext v
  simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hadd : WithLp.toLp 2 (H *ᵥ x.ofLp + c) = mulVecCLM H x + WithLp.toLp 2 c := rfl
  have hcomm : ⟪v, mulVecCLM H x⟫_ℝ = ⟪mulVecCLM H x, v⟫_ℝ := real_inner_comm _ _
  rw [inner_mulVecCLM_symm hH x v, hcomm, hadd, inner_add_left]; ring

/-- Gradient formula `∇ (eqQP H c A b).obj x = H x + c` for symmetric `H`. -/
theorem gradient_eqQP_obj {ιX ιC : Type*} [Fintype ιX] {H : Matrix ιX ιX ℝ} (hH : H.IsSymm)
    (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    ∇ (eqQP H c A b).obj x = WithLp.toLp 2 (H *ᵥ x.ofLp + c) :=
  (hasGradientAt_eqQP_obj hH c A b x).gradient

/-- Gradient of each equality constraint `(eqQP H c A b).eqCon · j` is row `j` of `A`. -/
theorem gradient_eqQP_eqCon {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) (j : ιC) :
    ∇ (fun y ↦ (eqQP H c A b).eqCon y j) x = WithLp.toLp 2 (A j) := by
  rw [eqQP_eqCon_eq_inner]
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ ιX ↦ innerSL ℝ (WithLp.toLp 2 (A j)) y - b j)
      (WithLp.toLp 2 (A j)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact ((innerSL ℝ (WithLp.toLp 2 (A j))).hasFDerivAt (x := x) |>.sub_const
      (b j)).congr_fderiv (by ext v; simp)
  exact hg.gradient

/-- Constraint transpose Jacobian of `eqQP` is `Aᵀ`. -/
theorem eqConstraintJacobian_eqQP {ιX ιC : Type*} [Fintype ιX] (H : Matrix ιX ιX ℝ) (c : ιX → ℝ)
    (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    eqConstraintJacobian (eqQP H c A b).eqCon x = Aᵀ := by
  ext i j; rw [eqConstraintJacobian_apply, gradient_eqQP_eqCon]; rfl

/-- Coordinate Hessian of `(eqQP H c A b).obj` is `H` when `H` is symmetric. -/
theorem hessianMatrix_eqQP_obj {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    {H : Matrix ιX ιX ℝ} (hH : H.IsSymm) (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ)
    (x : EuclideanSpace ℝ ιX) : Optimization.hessianMatrix (eqQP H c A b).obj x = H := by
  have hgrad : ∇ (eqQP H c A b).obj = fun y ↦ mulVecCLM H y + WithLp.toLp 2 c := by
    ext y i; rw [gradient_eqQP_obj hH c A b y]; rfl
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (eqQP H c A b).obj) x :=
    ((contDiff_eqQP_obj H c A b).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ ιX ↦ mulVecCLM H y + WithLp.toLp 2 c)
      (mulVecCLM H) x := (mulVecCLM H).hasFDerivAt.add_const _
  ext i k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff1, hgrad, hfd.fderiv, mulVecCLM_apply]
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply, hH.apply k i]

/-- Coordinate Hessian of each linear equality constraint `(eqQP H c A b).eqCon · j` is `0`. -/
theorem hessianMatrix_eqQP_eqCon {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (H : Matrix ιX ιX ℝ) (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ)
    (x : EuclideanSpace ℝ ιX) (j : ιC) :
    Optimization.hessianMatrix (fun y ↦ (eqQP H c A b).eqCon y j) x = 0 := by
  have hgrad : ∇ (fun y ↦ (eqQP H c A b).eqCon y j) = fun _ ↦ WithLp.toLp 2 (A j) :=
    funext fun y ↦ gradient_eqQP_eqCon H c A b y j
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (eqQP H c A b).eqCon y j)) x :=
    ((contDiff_eqQP_eqCon H c A b j).contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  ext i k; rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff1, hgrad]; simp

/-- Lagrangian Hessian `Φ(x, μ)` of `eqQP` equals `H` whenever `H` is symmetric. -/
theorem lagrangianHessianPhi_eqQP {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    {H : Matrix ιX ιX ℝ} (hH : H.IsSymm) (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ)
    (x : EuclideanSpace ℝ ιX) (mu : ιC → ℝ) :
    lagrangianHessianPhi (eqQP H c A b).obj (eqQP H c A b).eqCon x mu = H := by
  rw [lagrangianHessianPhi_def, hessianMatrix_eqQP_obj hH]
  have h0 : ∀ j : ιC, Optimization.hessianMatrix (fun y ↦ (eqQP H c A b).eqCon y j) x = 0 :=
    hessianMatrix_eqQP_eqCon H c A b x
  simp only [h0, smul_zero, Finset.sum_const_zero, add_zero]

/-- Second-order constraint curvature vector `Ξ(x, x')` of `eqQP` vanishes identically. -/
theorem constraintSecondOrderXi_eqQP {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (H : Matrix ιX ιX ℝ) (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ)
    (x x' : EuclideanSpace ℝ ιX) :
    constraintSecondOrderXi (eqQP H c A b).eqCon x x' = 0 := by
  ext j; rw [constraintSecondOrderXi_apply, hessianMatrix_eqQP_eqCon]; simp

end QPFormulation

/-! ### 2. QP Oscillator ODE Specialization and `2(n+c)` State Matrix -/

section QPStateMatrix

/-- QP explicit damping matrix `U` from `appendix.tex:362`. -/
def qpDampingMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ :=
  Matrix.fromBlocks H Aᵀ (A * (κp • H - κi • (1 : Matrix ιX ιX ℝ))) (κp • (A * Aᵀ))

/-- Definitional equation for `qpDampingMatrix`. -/
theorem qpDampingMatrix_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    qpDampingMatrix κp κi H A =
      Matrix.fromBlocks H Aᵀ (A * (κp • H - κi • (1 : Matrix ιX ιX ℝ))) (κp • (A * Aᵀ)) := by
  rfl

/-- Entry evaluation of `qpDampingMatrix`. -/
@[simp, grind =]
theorem qpDampingMatrix_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) (r c : ιX ⊕ ιC) :
    qpDampingMatrix κp κi H A r c = Matrix.fromBlocks H Aᵀ
      (A * (κp • H - κi • (1 : Matrix ιX ιX ℝ))) (κp • (A * Aᵀ)) r c := by rfl

/-- Identification of `qpDampingMatrix` with `oscillatorExplicitMatrix κp κi H Aᵀ`. -/
theorem qpDampingMatrix_eq_oscillatorExplicitMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    qpDampingMatrix κp κi H A = oscillatorExplicitMatrix κp κi H Aᵀ := by
  rw [qpDampingMatrix_def, oscillatorExplicitMatrix_def, Matrix.transpose_transpose]

/-- Corrected `2(n+c) × 2(n+c)` state-space matrix `[[0, I], [0, -U]]` for `z' = M z`. -/
def qpStateMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [DecidableEq ιC]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    Matrix ((ιX ⊕ ιC) ⊕ (ιX ⊕ ιC)) ((ιX ⊕ ιC) ⊕ (ιX ⊕ ιC)) ℝ :=
  Matrix.fromBlocks 0 1 0 (-qpDampingMatrix κp κi H A)

/-- Definitional equation for `qpStateMatrix`. -/
theorem qpStateMatrix_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [DecidableEq ιC]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    qpStateMatrix κp κi H A = Matrix.fromBlocks 0 1 0 (-qpDampingMatrix κp κi H A) := by rfl

/-- Entry evaluation of `qpStateMatrix`. -/
@[simp, grind =]
theorem qpStateMatrix_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [DecidableEq ιC]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) (r c : (ιX ⊕ ιC) ⊕ (ιX ⊕ ιC)) :
    qpStateMatrix κp κi H A r c =
      Matrix.fromBlocks (0 : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ) 1 0
        (-qpDampingMatrix κp κi H A) r c := by rfl

/-- Source-printed negated block matrix `- [[0, I], [0, U]]` from `appendix.tex:368`. -/
def qpSourceErrataNegStateMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [DecidableEq ιC]
    (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    Matrix ((ιX ⊕ ιC) ⊕ (ιX ⊕ ιC)) ((ιX ⊕ ιC) ⊕ (ιX ⊕ ιC)) ℝ :=
  -Matrix.fromBlocks 0 1 0 (qpDampingMatrix κp κi H A)

/-- Definitional equation for `qpSourceErrataNegStateMatrix`. -/
theorem qpSourceErrataNegStateMatrix_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [DecidableEq ιC] (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    qpSourceErrataNegStateMatrix κp κi H A =
      -Matrix.fromBlocks 0 1 0 (qpDampingMatrix κp κi H A) := by rfl

/-- Entry evaluation of `qpSourceErrataNegStateMatrix`. -/
@[simp, grind =]
theorem qpSourceErrataNegStateMatrix_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [DecidableEq ιC] (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ)
    (r c : (ιX ⊕ ιC) ⊕ (ιX ⊕ ιC)) :
    qpSourceErrataNegStateMatrix κp κi H A r c =
      (-Matrix.fromBlocks (0 : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ) 1 0
        (qpDampingMatrix κp κi H A)) r c := by rfl

private lemma hasDerivAt_sumElim {α β : Type*} {f : ℝ → α → ℝ} {f' : α → ℝ}
    {g : ℝ → β → ℝ} {g' : β → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Sum.elim (f s) (g s)) (Sum.elim f' g') t :=
  hasDerivAt_pi.2 fun r ↦ r.rec (hasDerivAt_pi.1 hf) (hasDerivAt_pi.1 hg)

/-- Along any continuous-time GD/$\nu$PI flow of `eqQP` with symmetric `H`, the velocity vector
`v(t) = [x'(t), μ'(t)]` satisfies `v'(t) = (-qpDampingMatrix κp κi H A) *ᵥ v(t)`. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_qp_velocity {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] {H : Matrix ιX ιX ℝ} (hH : H.IsSymm)
    {c : ιX → ℝ} {A : Matrix ιC ιX ℝ} {b : ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP H c A b).obj (eqQP H c A b).eqCon κp κi x x' mu mu')
    (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (x' s).ofLp (mu' s))
      ((-qpDampingMatrix κp κi H A) *ᵥ Sum.elim (x' t).ofLp (mu' t)) t := by
  classical
  have hosc := oscillator_flow (contDiff_eqQP_obj H c A b) (contDiff_eqQP_eqCon H c A b) hflow
  have hx' : HasDerivAt (fun s ↦ (x' s).ofLp)
      (oscillatorXDDot (eqQP H c A b).obj (eqQP H c A b).eqCon (x t) (x' t) (mu t) (mu' t)).ofLp
      t :=
    (EuclideanSpace.equiv ιX ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hosc.2.1 t).1
  have hv := hasDerivAt_sumElim hx' (hosc.2.1 t).2
  have hexp := hosc.2.2.2.2 t
  rw [eqConstraintJacobian_eqQP, lagrangianHessianPhi_eqQP hH,
    constraintSecondOrderXi_eqQP, ← qpDampingMatrix_eq_oscillatorExplicitMatrix] at hexp
  have hzero : Sum.elim (0 : ιX → ℝ) (-(κp • (0 : ιC → ℝ))) = 0 := by ext r; rcases r <;> simp
  rw [hzero, add_zero, add_eq_zero_iff_eq_neg] at hexp
  exact hv.congr_deriv (by rw [hexp, ← Matrix.neg_mulVec])

/-- Along any continuous-time GD/$\nu$PI flow of `eqQP` with symmetric `H`, the augmented state
`z(t) = [x(t), μ(t), x'(t), μ'(t)]` satisfies `z'(t) = qpStateMatrix κp κi H A *ᵥ z(t)`. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_qp_state {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} (hH : H.IsSymm)
    {c : ιX → ℝ} {A : Matrix ιC ιX ℝ} {b : ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP H c A b).obj (eqQP H c A b).eqCon κp κi x x' mu mu')
    (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (Sum.elim (x s).ofLp (mu s)) (Sum.elim (x' s).ofLp (mu' s)))
      (qpStateMatrix κp κi H A *ᵥ
        Sum.elim (Sum.elim (x t).ofLp (mu t)) (Sum.elim (x' t).ofLp (mu' t))) t := by
  have hx : HasDerivAt (fun s ↦ (x s).ofLp) (x' t).ofLp t :=
    (EuclideanSpace.equiv ιX ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hflow.hasDerivAt_x t)
  refine (hasDerivAt_sumElim (hasDerivAt_sumElim hx (hflow.hasDerivAt_mu t))
    (hflow.hasDerivAt_qp_velocity hH t)).congr_deriv ?_
  simp only [qpStateMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    zero_add, Function.comp_def, Sum.elim_inr]

/-- Characteristic polynomial of the `2(n+c)` QP state matrix (`appendix.tex:375`):
`X^(n+c)` times the characteristic polynomial of `-qpDampingMatrix κp κi H A`. -/
theorem charpoly_qpStateMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    (qpStateMatrix κp κi H A).charpoly =
      Polynomial.X ^ (Fintype.card ιX + Fintype.card ιC) *
        (-qpDampingMatrix κp κi H A).charpoly := by
  rw [qpStateMatrix_def, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero,
    Fintype.card_sum]

/-- `qpSourceErrataNegStateMatrix` has the same characteristic polynomial as `qpStateMatrix`. -/
theorem charpoly_qpSourceErrataNegStateMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp κi : ℝ) (H : Matrix ιX ιX ℝ) (A : Matrix ιC ιX ℝ) :
    (qpSourceErrataNegStateMatrix κp κi H A).charpoly =
      Polynomial.X ^ (Fintype.card ιX + Fintype.card ιC) *
        (-qpDampingMatrix κp κi H A).charpoly := by
  rw [qpSourceErrataNegStateMatrix_def, Matrix.fromBlocks_neg, neg_zero,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_sum]

end QPStateMatrix

/-! ### 3. General-Dimension Hurwitz Stability and Exponential Convergence -/

section GeneralHurwitz

private lemma mulVec_injective_map_ofReal {m n : Type*} [Fintype n] {M : Matrix m n ℝ}
    (hM : Function.Injective M.mulVec) : Function.Injective (M.map (algebraMap ℝ ℂ)).mulVec := by
  intro u v huv
  have hdiff : (M.map (algebraMap ℝ ℂ)) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hre : M *ᵥ (fun j ↦ (u j - v j).re) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using
      congrArg Complex.re (congrFun hdiff i)
  have him : M *ᵥ (fun j ↦ (u j - v j).im) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using
      congrArg Complex.im (congrFun hdiff i)
  have hre0 := hM (hre.trans (Matrix.mulVec_zero M).symm)
  have him0 := hM (him.trans (Matrix.mulVec_zero M).symm)
  ext j; exact Complex.ext (sub_eq_zero.mp (congrFun hre0 j)) (sub_eq_zero.mp (congrFun him0 j))

private lemma transpose_mulVec_injective_of_surjective {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hsurj : Function.Surjective A.mulVec) :
    Function.Injective Aᵀ.mulVec := by
  intro u v huv
  have hdiff : Aᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  obtain ⟨y, hy⟩ := hsurj (u - v)
  have hdot : (u - v) ⬝ᵥ (u - v) = 0 := by
    have hdot' : (u - v) ⬝ᵥ (A *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdiff, zero_dotProduct]
    rwa [hy] at hdot'
  have hsq : ∑ k : m, (u k - v k) ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
  exact sub_eq_zero.mp (funext fun j ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsq j (Finset.mem_univ j)))

private lemma star_dotProduct_transpose_map_ofReal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℂ) (v : m → ℂ) :
    star u ⬝ᵥ ((Aᵀ).map (algebraMap ℝ ℂ) *ᵥ v) =
      star (A.map (algebraMap ℝ ℂ) *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.transpose_apply, Pi.star_apply,
    RCLike.star_def, Complex.coe_algebraMap, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma star_dotProduct_self_im {n : Type*} [Fintype n] (u : n → ℂ) :
    (star u ⬝ᵥ u).im = 0 := by simp [dotProduct, Complex.mul_im, mul_comm]

private lemma star_dotProduct_self_re_nonneg {n : Type*} [Fintype n] (u : n → ℂ) :
    0 ≤ (star u ⬝ᵥ u).re := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma star_dotProduct_self_re_pos {n : Type*} [Fintype n] {u : n → ℂ} (hu : u ≠ 0) :
    0 < (star u ⬝ᵥ u).re := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hi_pos : 0 < (u i).re * (u i).re + (u i).im * (u i).im := by
    by_contra hle; push Not at hle; rw [Pi.zero_apply] at hi
    exact hi (by apply Complex.ext <;> simp <;>
      nlinarith [mul_self_nonneg (u i).re, mul_self_nonneg (u i).im])
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  exact Finset.sum_pos' (fun _ _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨i, Finset.mem_univ i, hi_pos⟩

private lemma qpDampingMatrix_eigenvector_eqs {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] {H : Matrix ιX ιX ℝ} {A : Matrix ιC ιX ℝ} {κp κi : ℝ}
    {z : ℂ} {u : ιX → ℂ} {v : ιC → ℂ}
    (hmw : ((-qpDampingMatrix κp κi H A).map (algebraMap ℝ ℂ)) *ᵥ Sum.elim u v =
      z • Sum.elim u v) :
    H.map (algebraMap ℝ ℂ) *ᵥ u + (Aᵀ).map (algebraMap ℝ ℂ) *ᵥ v = -(z • u) ∧
      ((κp : ℂ) * z + (κi : ℂ)) • (A.map (algebraMap ℝ ℂ) *ᵥ u) = z • v := by
  classical
  have hmap : ((-qpDampingMatrix κp κi H A).map (algebraMap ℝ ℂ)) =
      Matrix.fromBlocks (-(H.map (algebraMap ℝ ℂ))) (-((Aᵀ).map (algebraMap ℝ ℂ)))
        (-(A.map (algebraMap ℝ ℂ) *
          ((κp : ℂ) • H.map (algebraMap ℝ ℂ) - (κi : ℂ) • (1 : Matrix ιX ιX ℂ))))
        (-((κp : ℂ) • (A.map (algebraMap ℝ ℂ) * (Aᵀ).map (algebraMap ℝ ℂ)))) := by
    rw [qpDampingMatrix_def, Matrix.fromBlocks_neg]
    ext r c; rcases r with _ | _ <;> rcases c with _ | _ <;>
      simp [Matrix.mul_apply, Matrix.one_apply, apply_ite]
  rw [hmap, Matrix.fromBlocks_mulVec,
    show (Sum.elim u v ∘ Sum.inl) = u from funext fun _ ↦ rfl,
    show (Sum.elim u v ∘ Sum.inr) = v from funext fun _ ↦ rfl] at hmw
  have h1 : H.map (algebraMap ℝ ℂ) *ᵥ u + (Aᵀ).map (algebraMap ℝ ℂ) *ᵥ v = -(z • u) := by
    ext i; have h0 := congrFun hmw (Sum.inl i)
    simp only [Sum.elim_inl, Matrix.neg_mulVec, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h0 ⊢
    linear_combination -h0
  have h0_raw : -(A.map (algebraMap ℝ ℂ) *
      ((κp : ℂ) • H.map (algebraMap ℝ ℂ) - (κi : ℂ) • (1 : Matrix ιX ιX ℂ))) *ᵥ u +
      (-((κp : ℂ) • (A.map (algebraMap ℝ ℂ) * (Aᵀ).map (algebraMap ℝ ℂ)))) *ᵥ v = z • v := by
    ext j; simpa only [Pi.smul_apply, Sum.elim_inr] using congrFun hmw (Sum.inr j)
  have h0_exp : -((κp : ℂ) • (A.map (algebraMap ℝ ℂ) *ᵥ
      (H.map (algebraMap ℝ ℂ) *ᵥ u + (Aᵀ).map (algebraMap ℝ ℂ) *ᵥ v)) -
      (κi : ℂ) • (A.map (algebraMap ℝ ℂ) *ᵥ u)) = z • v := by
    rw [← h0_raw]; ext j
    simp only [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg, neg_sub, sub_neg_eq_add, smul_smul,
    add_comm ((κi : ℂ) • _), ← add_smul] at h0_exp
  exact ⟨h1, h0_exp⟩

private lemma isHurwitzStable_neg_qpDampingMatrix_core {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} {A : Matrix ιC ιX ℝ}
    {κp κi : ℝ} (hHpsd : H.PosSemidef) (hAT : Function.Injective Aᵀ.mulVec) (hkp : 0 ≤ κp)
    (hki : 0 < κi) (hstrict : H.PosDef ∨ (0 < κp ∧ Function.Injective A.mulVec)) :
    (-qpDampingMatrix κp κi H A).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hmw
  have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext r; rcases r <;> rfl
  obtain ⟨h1, h2⟩ := qpDampingMatrix_eigenvector_eqs (by rwa [← hw_elim])
  set u : ιX → ℂ := w ∘ Sum.inl; set v : ιC → ℂ := w ∘ Sum.inr
  by_cases hu : u = 0
  · have hATv : (Aᵀ).map (algebraMap ℝ ℂ) *ᵥ v = 0 := by simpa [hu] using h1
    exact absurd (by simp [hw_elim, hu, mulVec_injective_map_ofReal hAT
      (hATv.trans (Matrix.mulVec_zero _).symm)]) hw
  · by_cases hz : z = 0
    · have hACu : A.map (algebraMap ℝ ℂ) *ᵥ u = 0 :=
        (smul_eq_zero.mp (by simpa [hz] using h2)).resolve_left
          (Complex.ofReal_ne_zero.mpr hki.ne')
      rcases hstrict with hHpd | ⟨_, hAinj⟩
      · have hdot1 := congrArg (star u ⬝ᵥ ·) h1
        rw [dotProduct_add, star_dotProduct_transpose_map_ofReal, hACu, star_zero,
          zero_dotProduct, add_zero, hz, zero_smul, dotProduct_neg, dotProduct_zero,
          neg_zero] at hdot1
        have hpos := hHpd.map_ofReal.re_dotProduct_pos hu
        change 0 < (star u ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ u)).re at hpos
        rw [hdot1, Complex.zero_re] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact absurd
          (mulVec_injective_map_ofReal hAinj (hACu.trans (Matrix.mulVec_zero _).symm)) hu
    · by_contra hle; push Not at hle
      have hv_eq : v = (((κp : ℂ) * z + (κi : ℂ)) / z) • (A.map (algebraMap ℝ ℂ) *ᵥ u) := by
        have hmul := congrArg (z⁻¹ • ·) h2
        simp only [smul_smul, inv_mul_cancel₀ hz, one_smul, mul_comm z⁻¹ _, ← div_eq_mul_inv]
          at hmul
        exact hmul.symm
      have hdot := congrArg (star u ⬝ᵥ ·) h1
      rw [dotProduct_add, hv_eq, Matrix.mulVec_smul, dotProduct_smul,
        star_dotProduct_transpose_map_ofReal, dotProduct_neg, dotProduct_smul] at hdot
      have hre_eq := congrArg Complex.re hdot
      set a := (star u ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ u)).re
      set b := (star (A.map (algebraMap ℝ ℂ) *ᵥ u) ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ u)).re
      set c := (star u ⬝ᵥ u).re
      have hLHS_re : (star u ⬝ᵥ (H.map (algebraMap ℝ ℂ) *ᵥ u) + (((κp : ℂ) * z + (κi : ℂ)) / z) •
          (star (A.map (algebraMap ℝ ℂ) *ᵥ u) ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ u))).re =
          a + (((κp : ℂ) * z + (κi : ℂ)) / z).re * b := by
        simp only [Complex.add_re, smul_eq_mul, Complex.mul_re,
          star_dotProduct_self_im (A.map (algebraMap ℝ ℂ) *ᵥ u), mul_zero, sub_zero, a, b]
      have hRHS_re : (-(z • (star u ⬝ᵥ u))).re = -(z.re * c) := by
        simp only [Complex.neg_re, smul_eq_mul, Complex.mul_re, star_dotProduct_self_im u,
          mul_zero, sub_zero, c]
      have hdiv_re :
          (((κp : ℂ) * z + (κi : ℂ)) / z).re = κp + κi * (z.re / Complex.normSq z) := by
        rw [show ((κp : ℂ) * z + (κi : ℂ)) / z = (κp : ℂ) + (κi : ℂ) * z⁻¹ by field_simp [hz],
          Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.inv_re]
      rw [hLHS_re, hRHS_re, hdiv_re] at hre_eq
      have hdiv_nn : 0 ≤ κp + κi * (z.re / Complex.normSq z) :=
        add_nonneg hkp (mul_nonneg hki.le (div_nonneg hle (Complex.normSq_nonneg z)))
      have hLHS_pos : 0 < a + (κp + κi * (z.re / Complex.normSq z)) * b := by
        rcases hstrict with hHpd | ⟨hkp_pos, hAinj⟩
        · exact add_pos_of_pos_of_nonneg (hHpd.map_ofReal.re_dotProduct_pos hu)
            (mul_nonneg hdiv_nn (star_dotProduct_self_re_nonneg _))
        · have hb_pos := star_dotProduct_self_re_pos
            fun h0 ↦ hu (mulVec_injective_map_ofReal hAinj (h0.trans (Matrix.mulVec_zero _).symm))
          exact add_pos_of_nonneg_of_pos (hHpsd.map_ofReal.re_dotProduct_nonneg u) (mul_pos
            (add_pos_of_pos_of_nonneg hkp_pos (mul_nonneg hki.le
              (div_nonneg hle (Complex.normSq_pos.mpr hz).le))) hb_pos)
      linarith [neg_nonpos.mpr (mul_nonneg hle (star_dotProduct_self_re_pos hu).le)]

/-- For a strictly convex equality-constrained QP (`H.PosDef`) with injective `Aᵀ.mulVec`,
`-qpDampingMatrix κp κi H A` is Hurwitz stable whenever `0 ≤ κp` and `0 < κi`. -/
theorem isHurwitzStable_neg_qpDampingMatrix_of_posDef {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} {A : Matrix ιC ιX ℝ}
    {κp κi : ℝ} (hH : H.PosDef) (hAT : Function.Injective Aᵀ.mulVec) (hkp : 0 ≤ κp)
    (hki : 0 < κi) : (-qpDampingMatrix κp κi H A).IsHurwitzStable :=
  isHurwitzStable_neg_qpDampingMatrix_core hH.posSemidef hAT hkp hki (Or.inl hH)

/-- For a smooth bilinear game (`H = 0`) with bijective `A.mulVec`, `-qpDampingMatrix κp κi 0 A`
is Hurwitz stable whenever `0 < κp` and `0 < κi` (`appendix.tex:377-381`). -/
theorem isHurwitzStable_neg_qpDampingMatrix_bilinear {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC] {A : Matrix ιC ιX ℝ} {κp κi : ℝ}
    (hA : Function.Bijective A.mulVec) (hkp : 0 < κp) (hki : 0 < κi) :
    (-qpDampingMatrix κp κi (0 : Matrix ιX ιX ℝ) A).IsHurwitzStable :=
  isHurwitzStable_neg_qpDampingMatrix_core Matrix.PosSemidef.zero
    (transpose_mulVec_injective_of_surjective hA.surjective) hkp.le hki
    (Or.inr ⟨hkp, hA.injective⟩)

/-- Failure of GDA (`κp = 0`) on smooth bilinear games (`H = 0`): for `0 ≤ κi`, every complex
eigenvalue of `-qpDampingMatrix 0 κi 0 A` has zero real part (`appendix.tex:381`). -/
theorem re_eq_zero_of_aeval_charpoly_bilinear_zero {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (A : Matrix ιC ιX ℝ) {κi : ℝ} (hki : 0 ≤ κi) {z : ℂ}
    (hz : Polynomial.aeval z (-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).charpoly = 0) :
    z.re = 0 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have haeval : Polynomial.aeval z (-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).charpoly =
        ((-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).map (algebraMap ℝ ℂ)).charpoly.eval z :=
      by rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
    obtain ⟨w, hw, hmv⟩ := hz
    have hmw : ((-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).map (algebraMap ℝ ℂ)) *ᵥ w =
        z • w := by simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv
    have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext r; rcases r <;> rfl
    obtain ⟨h1, h2⟩ := qpDampingMatrix_eigenvector_eqs (by rwa [← hw_elim])
    set u : ιX → ℂ := w ∘ Sum.inl; set v : ιC → ℂ := w ∘ Sum.inr
    have h1' : (Aᵀ).map (algebraMap ℝ ℂ) *ᵥ v = -(z • u) := by simpa using h1
    have h2' : (κi : ℂ) • (A.map (algebraMap ℝ ℂ) *ᵥ u) = z • v := by simpa using h2
    have hu : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, Matrix.mulVec_zero, smul_zero] at h2'
      exact hw (by simp [hw_elim, hu0, show v = 0 from by
        simpa [smul_smul, inv_mul_cancel₀ hz0] using congrArg (z⁻¹ • ·) h2'.symm])
    have hv_eq : v = ((κi : ℂ) / z) • (A.map (algebraMap ℝ ℂ) *ᵥ u) := by
      have hmul := congrArg (z⁻¹ • ·) h2'
      simp only [smul_smul, inv_mul_cancel₀ hz0, one_smul, mul_comm z⁻¹ _, ← div_eq_mul_inv]
        at hmul
      exact hmul.symm
    have hdot := congrArg (star u ⬝ᵥ ·) h1'
    rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, star_dotProduct_transpose_map_ofReal,
      dotProduct_neg, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
    have hsq := congrArg (z * ·) hdot
    rw [← mul_assoc, mul_div_cancel₀ _ hz0] at hsq
    have hsq' : (κi : ℂ) * (star (A.map (algebraMap ℝ ℂ) *ᵥ u) ⬝ᵥ
        (A.map (algebraMap ℝ ℂ) *ᵥ u)) = -(z ^ 2 * (star u ⬝ᵥ u)) := by linear_combination hsq
    set b := (star (A.map (algebraMap ℝ ℂ) *ᵥ u) ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ u)).re
    set c := (star u ⬝ᵥ u).re
    have hc_pos : 0 < c := star_dotProduct_self_re_pos hu
    have hre_sq : κi * b = -(z.re ^ 2 - z.im ^ 2) * c := by
      have hr := congrArg Complex.re hsq'
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.neg_re,
        sq, star_dotProduct_self_im (A.map (algebraMap ℝ ℂ) *ᵥ u),
        star_dotProduct_self_im u, mul_zero] at hr
      change κi * b = -((z.re * z.re - z.im * z.im) * c) at hr; linarith
    have him_sq : 0 = -(2 * z.re * z.im) * c := by
      have hi := congrArg Complex.im hsq'
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
        add_zero, Complex.neg_im, sq, star_dotProduct_self_im (A.map (algebraMap ℝ ℂ) *ᵥ u),
        star_dotProduct_self_im u, mul_zero] at hi
      change 0 = -((z.re * z.im + z.im * z.re) * c) at hi; linarith
    rcases mul_eq_zero.mp (by nlinarith [hc_pos] : z.re * z.im = 0) with hre0 | him0
    · exact hre0
    · rw [him0] at hre_sq
      have hkb : 0 ≤ κi * b := mul_nonneg hki (star_dotProduct_self_re_nonneg _)
      exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hc_pos, hkb]) (sq_nonneg z.re))

/-- On any nontrivial space (`Nonempty ιX ∨ Nonempty ιC`), the `κp = 0` bilinear game matrix is
never Hurwitz stable. -/
theorem not_isHurwitzStable_neg_qpDampingMatrix_bilinear_zero {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC] (A : Matrix ιC ιX ℝ) (κi : ℝ)
    (hne : Nonempty ιX ∨ Nonempty ιC) :
    ¬ (-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).IsHurwitzStable := by
  have : Nonempty (ιX ⊕ ιC) := hne.elim (fun ⟨i⟩ ↦ ⟨Sum.inl i⟩) (fun ⟨j⟩ ↦ ⟨Sum.inr j⟩)
  intro hhurw
  have htr : (-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).trace < 0 := hhurw.trace_neg
  have htr0 : (-qpDampingMatrix 0 κi (0 : Matrix ιX ιX ℝ) A).trace = 0 := by
    simp [Matrix.trace, qpDampingMatrix_def, Fintype.sum_sum_type]
  linarith

/-- Exponential decay of the velocity `[x'(t), μ'(t)]` along a QP flow whenever `-qpDampingMatrix`
is Hurwitz stable. -/
theorem IsContinuousGDNuPIFlow.exists_exp_decay_qp_velocity {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} (hH : H.IsSymm)
    {c : ιX → ℝ} {A : Matrix ιC ιX ℝ} {b : ιC → ℝ} {κp κi : ℝ}
    (hhurw : (-qpDampingMatrix κp κi H A).IsHurwitzStable)
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP H c A b).obj (eqQP H c A b).eqCon κp κi x x' mu mu') :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ‖Sum.elim (x' t).ofLp (mu' t)‖ ≤ K * Real.exp (-α * t) * ‖Sum.elim (x' 0).ofLp (mu' 0)‖ :=
  let ⟨K, α, hK, hα, hbound⟩ := hhurw.exists_exp_decay
  ⟨K, α, hK, hα, fun t ht ↦ hbound t ht _ (hflow.hasDerivAt_qp_velocity hH)⟩

/-- Asymptotic convergence `x'(t) → 0` and `μ'(t) → 0` along a QP flow whenever `-qpDampingMatrix`
is Hurwitz stable. -/
theorem IsContinuousGDNuPIFlow.tendsto_qp_velocity_zero {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} (hH : H.IsSymm)
    {c : ιX → ℝ} {A : Matrix ιC ιX ℝ} {b : ιC → ℝ} {κp κi : ℝ}
    (hhurw : (-qpDampingMatrix κp κi H A).IsHurwitzStable)
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP H c A b).obj (eqQP H c A b).eqCon κp κi x x' mu mu') :
    Tendsto x' atTop (𝓝 0) ∧ Tendsto mu' atTop (𝓝 0) := by
  have hv := hhurw.tendsto_atTop_zero (hflow.hasDerivAt_qp_velocity hH)
  have hpi := tendsto_pi_nhds.mp hv
  have hx_ofLp : Tendsto (fun t ↦ (x' t).ofLp) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ hpi (Sum.inl i)
  have hx : Tendsto x' atTop (𝓝 0) := by
    change Tendsto (fun t ↦ (EuclideanSpace.equiv ιX ℝ).symm (x' t).ofLp) atTop (𝓝 0)
    simpa [Function.comp_def] using
      (EuclideanSpace.equiv ιX ℝ).symm.continuous.continuousAt.tendsto.comp hx_ofLp
  exact ⟨hx, tendsto_pi_nhds.mpr fun j ↦ hpi (Sum.inr j)⟩

private lemma kktBlockMatrix_isUnit {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} {A : Matrix ιC ιX ℝ}
    (hAT : Function.Injective Aᵀ.mulVec) (hstrict : H.PosDef ∨ Function.Injective A.mulVec) :
    IsUnit (Matrix.fromBlocks H Aᵀ A (0 : Matrix ιC ιC ℝ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨w, hw, hKw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext r; rcases r <;> rfl
  rw [hw_elim, Matrix.fromBlocks_mulVec] at hKw
  set p := w ∘ Sum.inl; set q := w ∘ Sum.inr
  have h1 : H *ᵥ p + Aᵀ *ᵥ q = 0 := by ext i; simpa using congrFun hKw (Sum.inl i)
  have h2 : A *ᵥ p = 0 := by ext j; simpa using congrFun hKw (Sum.inr j)
  have hp : p = 0 := by
    rcases hstrict with hHpd | hAinj
    · by_contra hp0
      have hdot := congrArg (p ⬝ᵥ ·) h1
      have hpAT : p ⬝ᵥ (Aᵀ *ᵥ q) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, h2,
          zero_dotProduct]
      rw [dotProduct_add, hpAT, add_zero, dotProduct_zero] at hdot
      have hpos := hHpd.dotProduct_mulVec_pos hp0
      change 0 < star p ⬝ᵥ (H *ᵥ p) at hpos
      rw [star_trivial, hdot] at hpos; exact lt_irrefl 0 hpos
    · exact hAinj (h2.trans (Matrix.mulVec_zero _).symm)
  have hq : q = 0 :=
    hAT ((by simpa [hp] using h1 : Aᵀ *ᵥ q = 0).trans (Matrix.mulVec_zero _).symm)
  exact hw (by simp [hw_elim, hp, hq])

private lemma existsUnique_qp_kkt_core {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {H : Matrix ιX ιX ℝ} (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ)
    (hAT : Function.Injective Aᵀ.mulVec) (hstrict : H.PosDef ∨ Function.Injective A.mulVec) :
    ∃! p : EuclideanSpace ℝ ιX × (ιC → ℝ),
      H *ᵥ p.1.ofLp + c + Aᵀ *ᵥ p.2 = 0 ∧ A *ᵥ p.1.ofLp = b := by
  classical
  let K : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ := Matrix.fromBlocks H Aᵀ A 0
  have hKdet : IsUnit K.det :=
    (Matrix.isUnit_iff_isUnit_det K).mp (kktBlockMatrix_isUnit hAT hstrict)
  let z0 := K⁻¹ *ᵥ Sum.elim (-c) b
  refine ⟨(WithLp.toLp 2 (z0 ∘ Sum.inl), z0 ∘ Sum.inr), ?_, ?_⟩
  · have hmul : K *ᵥ z0 = Sum.elim (-c) b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hKdet, Matrix.one_mulVec]
    have hzeq : z0 = Sum.elim (z0 ∘ Sum.inl) (z0 ∘ Sum.inr) := by ext r; rcases r <;> rfl
    rw [hzeq, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
      show (Sum.elim (z0 ∘ Sum.inl) (z0 ∘ Sum.inr) ∘ Sum.inl) = z0 ∘ Sum.inl from
        funext fun _ ↦ rfl,
      show (Sum.elim (z0 ∘ Sum.inl) (z0 ∘ Sum.inr) ∘ Sum.inr) = z0 ∘ Sum.inr from
        funext fun _ ↦ rfl] at hmul
    refine ⟨?_, ?_⟩
    · ext i; have h0 := congrFun hmul (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h0 ⊢; linarith
    · ext j; simpa only [Sum.elim_inr] using congrFun hmul (Sum.inr j)
  · rintro ⟨xS, muS⟩ ⟨hstat, hfeas⟩
    have hmul : K *ᵥ Sum.elim xS.ofLp muS = Sum.elim (-c) b := by
      rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
        show (Sum.elim xS.ofLp muS ∘ Sum.inl) = xS.ofLp from funext fun _ ↦ rfl,
        show (Sum.elim xS.ofLp muS ∘ Sum.inr) = muS from funext fun _ ↦ rfl]
      ext r; rcases r with i | j
      · have h0 := congrFun hstat i
        simp only [Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h0 ⊢; linarith
      · simp only [Sum.elim_inr]; exact congrFun hfeas j
    have hinv := congrArg (K⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hKdet, Matrix.one_mulVec] at hinv
    change Sum.elim xS.ofLp muS = z0 at hinv
    ext i <;> [exact congrFun hinv (Sum.inl i); exact congrFun hinv (Sum.inr i)]

/-- Existence and uniqueness of the KKT point for a strictly convex equality-constrained QP with
injective `Aᵀ.mulVec`. -/
theorem existsUnique_qp_kkt_of_posDef {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {H : Matrix ιX ιX ℝ} (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ)
    (hH : H.PosDef) (hAT : Function.Injective Aᵀ.mulVec) :
    ∃! p : EuclideanSpace ℝ ιX × (ιC → ℝ),
      H *ᵥ p.1.ofLp + c + Aᵀ *ᵥ p.2 = 0 ∧ A *ᵥ p.1.ofLp = b :=
  existsUnique_qp_kkt_core c A b hAT (Or.inl hH)

/-- Existence and uniqueness of the equilibrium for a smooth bilinear game (`H = 0`) with
bijective `A.mulVec`. -/
theorem existsUnique_qp_kkt_bilinear {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    (c : ιX → ℝ) (A : Matrix ιC ιX ℝ) (b : ιC → ℝ) (hA : Function.Bijective A.mulVec) :
    ∃! p : EuclideanSpace ℝ ιX × (ιC → ℝ), c + Aᵀ *ᵥ p.2 = 0 ∧ A *ᵥ p.1.ofLp = b := by
  simpa using existsUnique_qp_kkt_core (H := (0 : Matrix ιX ιX ℝ)) c A b
    (transpose_mulVec_injective_of_surjective hA.surjective) (Or.inr hA.injective)

private lemma tendsto_qp_kkt_core {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] {H : Matrix ιX ιX ℝ} {c : ιX → ℝ} {A : Matrix ιC ιX ℝ}
    {b : ιC → ℝ} {κp κi : ℝ} (hHpsd : H.PosSemidef) (hAT : Function.Injective Aᵀ.mulVec)
    (hki_ne : κi ≠ 0) (hhurw : (-qpDampingMatrix κp κi H A).IsHurwitzStable)
    (hstrict : H.PosDef ∨ Function.Injective A.mulVec)
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP H c A b).obj (eqQP H c A b).eqCon κp κi x x' mu mu')
    {xStar : EuclideanSpace ℝ ιX} {muStar : ιC → ℝ}
    (hstat : H *ᵥ xStar.ofLp + c + Aᵀ *ᵥ muStar = 0) (hfeas : A *ᵥ xStar.ofLp = b) :
    Tendsto x atTop (𝓝 xStar) ∧ Tendsto mu atTop (𝓝 muStar) := by
  have hH : H.IsSymm := hHpsd.isHermitian.isSymm
  obtain ⟨hx', hmu'⟩ := hflow.tendsto_qp_velocity_zero hH hhurw
  let K : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ := Matrix.fromBlocks H Aᵀ A 0
  have hKdet : IsUnit K.det :=
    (Matrix.isUnit_iff_isUnit_det K).mp (kktBlockMatrix_isUnit hAT hstrict)
  have hdx_eq : ∀ t : ℝ, Sum.elim ((x t).ofLp - xStar.ofLp) (mu t - muStar) =
      K⁻¹ *ᵥ Sum.elim (-(x' t).ofLp) (κi⁻¹ • (mu' t - κp • (A *ᵥ (x' t).ofLp))) := fun t ↦ by
    have hmul : K *ᵥ Sum.elim ((x t).ofLp - xStar.ofLp) (mu t - muStar) =
        Sum.elim (-(x' t).ofLp) (κi⁻¹ • (mu' t - κp • (A *ᵥ (x' t).ofLp))) := by
      have hx_eq := hflow.x_dot_eq t
      have hmu_eq := hflow.mu_dot_eq t
      rw [gradient_eqQP_obj hH, eqConstraintJacobian_eqQP] at hx_eq
      rw [eqQP_eqCon, eqConstraintJacobian_eqQP, Matrix.transpose_transpose] at hmu_eq
      rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
        show (Sum.elim ((x t).ofLp - xStar.ofLp) (mu t - muStar) ∘ Sum.inl) =
          (x t).ofLp - xStar.ofLp from funext fun _ ↦ rfl,
        show (Sum.elim ((x t).ofLp - xStar.ofLp) (mu t - muStar) ∘ Sum.inr) =
          mu t - muStar from funext fun _ ↦ rfl]
      ext r; rcases r with i | j
      · have hxi := congrArg (fun v : EuclideanSpace ℝ ιX ↦ v.ofLp i) hx_eq
        have hsi := congrFun hstat i
        simp only [Sum.elim_inl, PiLp.sub_apply, WithLp.ofLp_neg, Pi.neg_apply, Pi.add_apply,
          Pi.zero_apply] at hxi hsi ⊢
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]; linarith
      · have hmj := congrFun hmu_eq j; have hfj := congrFun hfeas j
        simp only [Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          at hmj hfj ⊢
        rw [Matrix.mulVec_sub, Pi.sub_apply, hfj, hmj]; field_simp [hki_ne]; ring
    have hinv := congrArg (K⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hKdet, Matrix.one_mulVec] at hinv
  have hofLp : Tendsto (fun t ↦ (x' t).ofLp) atTop (𝓝 0) :=
    ((EuclideanSpace.equiv ιX ℝ).continuous.continuousAt.tendsto.comp hx').trans (by simp)
  have hAx' : Tendsto (fun t ↦ A *ᵥ (x' t).ofLp) atTop (𝓝 0) := by
    change Tendsto (fun t ↦ A.mulVecLin.toContinuousLinearMap (x' t).ofLp) atTop (𝓝 0)
    simpa [Function.comp_def] using
      A.mulVecLin.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hofLp
  have h_rhs2 : Tendsto (fun t ↦ κi⁻¹ • (mu' t - κp • (A *ᵥ (x' t).ofLp))) atTop (𝓝 0) := by
    simpa using ((hmu'.sub (hAx'.const_smul κp)).const_smul κi⁻¹)
  have h_rhs : Tendsto (fun t ↦ Sum.elim (-(x' t).ofLp)
      (κi⁻¹ • (mu' t - κp • (A *ᵥ (x' t).ofLp)))) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun r ↦ by
      rcases r with i | j
      · exact ((tendsto_pi_nhds.mp hofLp i).neg).trans (by simp)
      · exact tendsto_pi_nhds.mp h_rhs2 j
  have herr : Tendsto (fun t ↦ Sum.elim ((x t).ofLp - xStar.ofLp) (mu t - muStar))
      atTop (𝓝 0) := by
    rw [show (fun t ↦ Sum.elim ((x t).ofLp - xStar.ofLp) (mu t - muStar)) = fun t ↦ K⁻¹ *ᵥ
      Sum.elim (-(x' t).ofLp) (κi⁻¹ • (mu' t - κp • (A *ᵥ (x' t).ofLp))) from funext hdx_eq]
    change Tendsto (fun t ↦ K⁻¹.mulVecLin.toContinuousLinearMap _) atTop (𝓝 0)
    simpa [Function.comp_def] using
      K⁻¹.mulVecLin.toContinuousLinearMap.continuous.continuousAt.tendsto.comp h_rhs
  have herr_pi := tendsto_pi_nhds.mp herr
  have hx_sub : Tendsto (fun t ↦ (x t).ofLp - xStar.ofLp) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ herr_pi (Sum.inl i)
  have hx_ofLp : Tendsto (fun t ↦ (x t).ofLp) atTop (𝓝 xStar.ofLp) := by
    simpa using hx_sub.add_const xStar.ofLp
  have hx_tend : Tendsto x atTop (𝓝 xStar) := by
    change Tendsto (fun t ↦ (EuclideanSpace.equiv ιX ℝ).symm (x t).ofLp) atTop (𝓝 xStar)
    simpa [Function.comp_def] using
      (EuclideanSpace.equiv ιX ℝ).symm.continuous.continuousAt.tendsto.comp hx_ofLp
  have hmu_sub : Tendsto (fun t ↦ mu t - muStar) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j ↦ herr_pi (Sum.inr j)
  exact ⟨hx_tend, by simpa using hmu_sub.add_const muStar⟩

/-- Global convergence to `(xStar, muStar)` for a strictly convex QP (`H.PosDef`) with injective
`Aᵀ.mulVec`, `0 ≤ κp`, `0 < κi`. -/
theorem IsContinuousGDNuPIFlow.tendsto_qp_kkt_of_posDef {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {H : Matrix ιX ιX ℝ} {c : ιX → ℝ} {A : Matrix ιC ιX ℝ} {b : ιC → ℝ} {κp κi : ℝ}
    (hH : H.PosDef) (hAT : Function.Injective Aᵀ.mulVec) (hkp : 0 ≤ κp) (hki : 0 < κi)
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP H c A b).obj (eqQP H c A b).eqCon κp κi x x' mu mu')
    {xStar : EuclideanSpace ℝ ιX} {muStar : ιC → ℝ}
    (hstat : H *ᵥ xStar.ofLp + c + Aᵀ *ᵥ muStar = 0) (hfeas : A *ᵥ xStar.ofLp = b) :
    Tendsto x atTop (𝓝 xStar) ∧ Tendsto mu atTop (𝓝 muStar) := by
  classical
  exact tendsto_qp_kkt_core hH.posSemidef hAT hki.ne'
    (isHurwitzStable_neg_qpDampingMatrix_of_posDef hH hAT hkp hki) (Or.inl hH) hflow hstat hfeas

/-- Global convergence to `(xStar, muStar)` for a smooth bilinear game (`H = 0`) with bijective
`A.mulVec`, `0 < κp`, `0 < κi`. -/
theorem IsContinuousGDNuPIFlow.tendsto_qp_kkt_bilinear {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {c : ιX → ℝ} {A : Matrix ιC ιX ℝ} {b : ιC → ℝ} {κp κi : ℝ}
    (hA : Function.Bijective A.mulVec) (hkp : 0 < κp) (hki : 0 < κi)
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow (eqQP (0 : Matrix ιX ιX ℝ) c A b).obj
      (eqQP (0 : Matrix ιX ιX ℝ) c A b).eqCon κp κi x x' mu mu')
    {xStar : EuclideanSpace ℝ ιX} {muStar : ιC → ℝ}
    (hstat : c + Aᵀ *ᵥ muStar = 0) (hfeas : A *ᵥ xStar.ofLp = b) :
    Tendsto x atTop (𝓝 xStar) ∧ Tendsto mu atTop (𝓝 muStar) := by
  classical
  exact tendsto_qp_kkt_core Matrix.PosSemidef.zero
    (transpose_mulVec_injective_of_surjective hA.surjective) hki.ne'
    (isHurwitzStable_neg_qpDampingMatrix_bilinear hA hkp hki) (Or.inr hA.injective)
    hflow (by simpa using hstat) hfeas

end GeneralHurwitz

/-! ### 4. 1D QP Spectral Analysis (`n = c = 1`, `eq:critical_damping`, `fig:2d_eigenvalues`) -/

section OneDimQP

/-- Explicit `2 × 2` damping matrix `U` for a 1D QP (`h` Hessian scalar, `a` constraint scalar).
-/
def qpDampingMatrix1D (κp κi h a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => h | 0, 1 => a | 1, 0 => a * (κp * h - κi) | 1, 1 => κp * a ^ 2

/-- Definitional equation for `qpDampingMatrix1D`. -/
theorem qpDampingMatrix1D_def (κp κi h a : ℝ) :
    qpDampingMatrix1D κp κi h a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => h | 0, 1 => a | 1, 0 => a * (κp * h - κi) | 1, 1 => κp * a ^ 2 := by rfl

/-- Entry evaluation of `qpDampingMatrix1D`. -/
@[simp, grind =]
theorem qpDampingMatrix1D_apply (κp κi h a : ℝ) (i j : Fin 2) :
    qpDampingMatrix1D κp κi h a i j = match i, j with
      | 0, 0 => h | 0, 1 => a | 1, 0 => a * (κp * h - κi) | 1, 1 => κp * a ^ 2 := by rfl

/-- Identification of `qpDampingMatrix` on `Fin 1, Fin 1` with `qpDampingMatrix1D`. -/
theorem reindex_qpDampingMatrix_fin_one (κp κi h a : ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (qpDampingMatrix κp κi
      (Matrix.of fun _ _ : Fin 1 ↦ h) (Matrix.of fun _ _ : Fin 1 ↦ a)) =
      qpDampingMatrix1D κp κi h a := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qpDampingMatrix_def, h0, h1, sq, Matrix.mul_apply]

/-- Trace of `-qpDampingMatrix1D κp κi h a` equals `-(h + κp * a ^ 2)`. -/
theorem trace_neg_qpDampingMatrix1D (κp κi h a : ℝ) :
    (-qpDampingMatrix1D κp κi h a).trace = -(h + κp * a ^ 2) := by simp [Matrix.trace_fin_two]

/-- Determinant of `-qpDampingMatrix1D κp κi h a` equals `a ^ 2 * κi`. -/
theorem det_neg_qpDampingMatrix1D (κp κi h a : ℝ) :
    (-qpDampingMatrix1D κp κi h a).det = a ^ 2 * κi := by simp [Matrix.det_fin_two]; ring

/-- Characteristic polynomial of `-qpDampingMatrix1D κp κi h a` (`eq:critical_damping`). -/
theorem charpoly_neg_qpDampingMatrix1D (κp κi h a : ℝ) :
    (-qpDampingMatrix1D κp κi h a).charpoly =
      X ^ 2 + C (h + κp * a ^ 2) * X + C (a ^ 2 * κi) := by
  rw [Matrix.charpoly_fin_two, trace_neg_qpDampingMatrix1D, det_neg_qpDampingMatrix1D,
    map_neg, neg_mul, sub_neg_eq_add]

/-- Root characterization for `-qpDampingMatrix1D κp κi h a`. -/
theorem aeval_charpoly_neg_qpDampingMatrix1D_iff (κp κi h a : ℝ) (z : ℂ) :
    Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
      z ^ 2 + ((h + κp * a ^ 2 : ℝ) : ℂ) * z + ((a ^ 2 * κi : ℝ) : ℂ) = 0 := by
  rw [charpoly_neg_qpDampingMatrix1D]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
  push_cast; rfl

/-- Discriminant `(h + κp * a ^ 2) ^ 2 - 4 * a ^ 2 * κi` of the 1D QP characteristic quadratic. -/
def qpDiscriminant1D (κp κi h a : ℝ) : ℝ := (h + κp * a ^ 2) ^ 2 - 4 * a ^ 2 * κi

/-- Definitional equation for `qpDiscriminant1D`. -/
theorem qpDiscriminant1D_def (κp κi h a : ℝ) :
    qpDiscriminant1D κp κi h a = (h + κp * a ^ 2) ^ 2 - 4 * a ^ 2 * κi := by rfl

/-- Upper critical damping gain `κp⁺ = (-h + 2 * |a| * √κi) / a ^ 2` (`appendix.tex:404`). -/
noncomputable def criticalKappaPlus (κi h a : ℝ) : ℝ := (-h + 2 * |a| * Real.sqrt κi) / a ^ 2

/-- Definitional equation for `criticalKappaPlus`. -/
theorem criticalKappaPlus_def (κi h a : ℝ) :
    criticalKappaPlus κi h a = (-h + 2 * |a| * Real.sqrt κi) / a ^ 2 := by rfl

/-- Lower critical gain `κp⁻ = (-h - 2 * |a| * √κi) / a ^ 2` (`appendix.tex:404`). -/
noncomputable def criticalKappaMinus (κi h a : ℝ) : ℝ := (-h - 2 * |a| * Real.sqrt κi) / a ^ 2

/-- Definitional equation for `criticalKappaMinus`. -/
theorem criticalKappaMinus_def (κi h a : ℝ) :
    criticalKappaMinus κi h a = (-h - 2 * |a| * Real.sqrt κi) / a ^ 2 := by rfl

/-- Factored form of `qpDiscriminant1D` in `criticalKappaMinus` and `criticalKappaPlus`. -/
theorem qpDiscriminant1D_eq_mul {κi : ℝ} (hki : 0 ≤ κi) {a : ℝ} (ha : a ≠ 0) (κp h : ℝ) :
    qpDiscriminant1D κp κi h a =
      a ^ 4 * (κp - criticalKappaMinus κi h a) * (κp - criticalKappaPlus κi h a) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [qpDiscriminant1D_def, criticalKappaMinus_def, criticalKappaPlus_def]
  field_simp [ha2]; ring_nf; rw [sq_abs, Real.sq_sqrt hki]

/-- Zero-discriminant characterization (`a ≠ 0`, `0 ≤ κi`): `Δ = 0` iff `κp = κp⁺ ∨ κp = κp⁻`. -/
theorem qpDiscriminant1D_eq_zero_iff {κi : ℝ} (hki : 0 ≤ κi) {a : ℝ} (ha : a ≠ 0) (κp h : ℝ) :
    qpDiscriminant1D κp κi h a = 0 ↔
      κp = criticalKappaPlus κi h a ∨ κp = criticalKappaMinus κi h a := by
  rw [qpDiscriminant1D_eq_mul hki ha]; simp [pow_ne_zero 4 ha, sub_eq_zero, or_comm]

/-- Ordering between `criticalKappaMinus`, Hopf boundary `-h / a ^ 2`, and `criticalKappaPlus`. -/
theorem criticalKappaMinus_lt_hopf_lt_criticalKappaPlus {κi : ℝ} (hki : 0 < κi) {a : ℝ}
    (ha : a ≠ 0) (h : ℝ) :
    criticalKappaMinus κi h a < -h / a ^ 2 ∧ -h / a ^ 2 < criticalKappaPlus κi h a := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hterm : 0 < 2 * |a| * Real.sqrt κi := by positivity
  rw [criticalKappaMinus_def, criticalKappaPlus_def]
  exact ⟨div_lt_div_of_pos_right (by linarith) ha2, div_lt_div_of_pos_right (by linarith) ha2⟩

/-- Negative discriminant characterization (`a ≠ 0`, `0 < κi`). -/
theorem qpDiscriminant1D_neg_iff {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) (κp h : ℝ) :
    qpDiscriminant1D κp κi h a < 0 ↔
      criticalKappaMinus κi h a < κp ∧ κp < criticalKappaPlus κi h a := by
  have ha4 : 0 < a ^ 4 := by positivity
  rw [qpDiscriminant1D_eq_mul hki.le ha]
  have hm_lt_p := (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).1.trans
    (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).2
  refine ⟨fun hlt ↦ ?_, fun ⟨hm, hp⟩ ↦
    by nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hm) (sub_neg.mpr hp)]⟩
  have hprod : (κp - criticalKappaMinus κi h a) * (κp - criticalKappaPlus κi h a) < 0 := by
    nlinarith
  rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨sub_pos.mp h1, sub_neg.mp h2⟩
  · exfalso; linarith [sub_neg.mp h1, sub_pos.mp h2]

/-- Positive discriminant characterization (`a ≠ 0`, `0 < κi`). -/
theorem qpDiscriminant1D_pos_iff {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) (κp h : ℝ) :
    0 < qpDiscriminant1D κp κi h a ↔
      κp < criticalKappaMinus κi h a ∨ criticalKappaPlus κi h a < κp := by
  have ha4 : 0 < a ^ 4 := by positivity
  have hm_lt_p := (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).1.trans
    (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).2
  constructor
  · intro hpos; by_contra hnot; push Not at hnot
    rcases eq_or_lt_of_le hnot.1 with rfl | hm
    · simp [(qpDiscriminant1D_eq_zero_iff hki.le ha _ _).mpr (Or.inr rfl)] at hpos
    · rcases eq_or_lt_of_le hnot.2 with rfl | hp
      · simp [(qpDiscriminant1D_eq_zero_iff hki.le ha _ _).mpr (Or.inl rfl)] at hpos
      · linarith [(qpDiscriminant1D_neg_iff hki ha κp h).mpr ⟨hm, hp⟩]
  · intro hside; rw [qpDiscriminant1D_eq_mul hki.le ha]
    rcases hside with hm | hp
    · nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hm) (sub_neg.mpr (hm.trans hm_lt_p))]
    · nlinarith [mul_pos (sub_pos.mpr (hm_lt_p.trans hp)) (sub_pos.mpr hp)]

/-- Positivity of the critical damping gain (`a ≠ 0`): `0 < κp⁺ ↔ h < 2 * |a| * √κi`. -/
theorem criticalKappaPlus_pos_iff {a : ℝ} (ha : a ≠ 0) (κi h : ℝ) :
    0 < criticalKappaPlus κi h a ↔ h < 2 * |a| * Real.sqrt κi := by
  rw [criticalKappaPlus_def, div_pos_iff_of_pos_right (sq_pos_of_ne_zero ha)]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- For `0 ≤ h`, `0 < κi`, and `a ≠ 0`, the lower critical gain `κp⁻` is strictly negative. -/
theorem criticalKappaMinus_neg {κi h a : ℝ} (hki : 0 < κi) (hh : 0 ≤ h) (ha : a ≠ 0) :
    criticalKappaMinus κi h a < 0 :=
  (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).1.trans_le
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (sq_nonneg a))

/-- Corrected critical eigenvalue at `κp = criticalKappaPlus κi h a`: the unique repeated
eigenvalue is `-|a| * √κi` (not `-a * √κi`, repairing `appendix.tex:404`). -/
theorem aeval_criticalKappaPlus_iff {κi : ℝ} (hki : 0 ≤ κi) {a : ℝ} (ha : a ≠ 0) (h : ℝ) (z : ℂ) :
    Polynomial.aeval z (-qpDampingMatrix1D (criticalKappaPlus κi h a) κi h a).charpoly = 0 ↔
      z = (-(|a| * Real.sqrt κi) : ℝ) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hsum : h + criticalKappaPlus κi h a * a ^ 2 = 2 * (|a| * Real.sqrt κi) := by
    rw [criticalKappaPlus_def]; field_simp [ha2]; ring
  have hprod : a ^ 2 * κi = (|a| * Real.sqrt κi) ^ 2 := by rw [mul_pow, sq_abs, Real.sq_sqrt hki]
  rw [aeval_charpoly_neg_qpDampingMatrix1D_iff, hsum, hprod,
    show z ^ 2 + ((2 * (|a| * Real.sqrt κi) : ℝ) : ℂ) * z + (((|a| * Real.sqrt κi) ^ 2 : ℝ) : ℂ)
      = (z + ((|a| * Real.sqrt κi : ℝ) : ℂ)) ^ 2 by push_cast; ring,
    sq_eq_zero_iff, add_eq_zero_iff_eq_neg, Complex.ofReal_neg]

/-- Corrected critical eigenvalue at `κp = criticalKappaMinus κi h a`: the unique repeated
eigenvalue is `|a| * √κi` (not `a * √κi`, repairing `appendix.tex:404`). -/
theorem aeval_criticalKappaMinus_iff {κi : ℝ} (hki : 0 ≤ κi) {a : ℝ} (ha : a ≠ 0) (h : ℝ)
    (z : ℂ) :
    Polynomial.aeval z (-qpDampingMatrix1D (criticalKappaMinus κi h a) κi h a).charpoly = 0 ↔
      z = ((|a| * Real.sqrt κi : ℝ) : ℂ) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hsum : h + criticalKappaMinus κi h a * a ^ 2 = -(2 * (|a| * Real.sqrt κi)) := by
    rw [criticalKappaMinus_def]; field_simp [ha2]; ring
  have hprod : a ^ 2 * κi = (|a| * Real.sqrt κi) ^ 2 := by rw [mul_pow, sq_abs, Real.sq_sqrt hki]
  rw [aeval_charpoly_neg_qpDampingMatrix1D_iff, hsum, hprod,
    show z ^ 2 + ((-(2 * (|a| * Real.sqrt κi)) : ℝ) : ℂ) * z +
      (((|a| * Real.sqrt κi) ^ 2 : ℝ) : ℂ) = (z - ((|a| * Real.sqrt κi : ℝ) : ℂ)) ^ 2 by
      push_cast; ring,
    sq_eq_zero_iff, sub_eq_zero]

/-- Exact Hurwitz stability characterization for the 1D QP (`a ≠ 0`):
`IsHurwitzStable (-qpDampingMatrix1D κp κi h a) ↔ 0 < κi ∧ -h / a ^ 2 < κp`. -/
theorem isHurwitzStable_neg_qpDampingMatrix1D_iff {a : ℝ} (ha : a ≠ 0) (κp κi h : ℝ) :
    (-qpDampingMatrix1D κp κi h a).IsHurwitzStable ↔ 0 < κi ∧ -h / a ^ 2 < κp := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_neg_qpDampingMatrix1D,
    det_neg_qpDampingMatrix1D, neg_lt_zero]
  exact ⟨fun ⟨_, hdet⟩ ↦
      ⟨pos_of_mul_pos_right hdet ha2.le, (div_lt_iff₀ ha2).mpr (by linarith)⟩,
    fun ⟨hki, hkp⟩ ↦ ⟨by linarith [(div_lt_iff₀ ha2).mp hkp], mul_pos ha2 hki⟩⟩

private lemma quad_roots_of_disc_nonneg {p q : ℝ} (hdisc : 0 ≤ p ^ 2 - 4 * q) (z : ℂ) :
    z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ↔
      z = ((-p - Real.sqrt (p ^ 2 - 4 * q)) / 2 : ℝ) ∨
        z = ((-p + Real.sqrt (p ^ 2 - 4 * q)) / 2 : ℝ) := by
  have hsC : (Real.sqrt (p ^ 2 - 4 * q) : ℂ) ^ 2 = (p : ℂ) ^ 2 - 4 * (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hdisc
  have hfac : z ^ 2 + (p : ℂ) * z + (q : ℂ) =
      (z - (((-p - Real.sqrt (p ^ 2 - 4 * q)) / 2 : ℝ) : ℂ)) *
        (z - (((-p + Real.sqrt (p ^ 2 - 4 * q)) / 2 : ℝ) : ℂ)) := by
    push_cast; linear_combination (1 / 4 : ℂ) * hsC
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma quad_roots_of_disc_neg {p q : ℝ} (hdisc : p ^ 2 - 4 * q < 0) (z : ℂ) :
    z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ↔
      z = ⟨-p / 2, Real.sqrt (4 * q - p ^ 2) / 2⟩ ∨
        z = ⟨-p / 2, -(Real.sqrt (4 * q - p ^ 2) / 2)⟩ := by
  set ω := Real.sqrt (4 * q - p ^ 2) / 2
  have hω : ω ^ 2 = q - p ^ 2 / 4 := by dsimp [ω]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
  let z₁ : ℂ := ⟨-p / 2, ω⟩; let z₂ : ℂ := ⟨-p / 2, -ω⟩
  have hsum : z₁ + z₂ = -(p : ℂ) := by apply Complex.ext <;> simp [z₁, z₂]
  have hprod : z₁ * z₂ = (q : ℂ) := by
    apply Complex.ext
    · simp [z₁, z₂]; linarith [hω]
    · simp [z₁, z₂]; ring
  rw [show z ^ 2 + (p : ℂ) * z + (q : ℂ) = (z - z₁) * (z - z₂) by
    linear_combination z * hsum - hprod, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma qp_real_roots_of_disc_pos {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) {κp h : ℝ}
    (hdisc : 0 < qpDiscriminant1D κp κi h a) :
    let s := Real.sqrt ((h + κp * a ^ 2) ^ 2 - 4 * (a ^ 2 * κi))
    0 < s ∧ s < |h + κp * a ^ 2| ∧
      ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
        z = (((-(h + κp * a ^ 2) - s) / 2 : ℝ) : ℂ) ∨
          z = (((-(h + κp * a ^ 2) + s) / 2 : ℝ) : ℂ) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hdisc_pos : 0 < (h + κp * a ^ 2) ^ 2 - 4 * (a ^ 2 * κi) := by
    rw [qpDiscriminant1D_def] at hdisc; linarith
  set s := Real.sqrt ((h + κp * a ^ 2) ^ 2 - 4 * (a ^ 2 * κi))
  have hs_lt : s < |h + κp * a ^ 2| := (abs_lt_of_sq_lt_sq'
    (by rw [Real.sq_sqrt hdisc_pos.le, sq_abs]; nlinarith [mul_pos ha2 hki])
    (abs_nonneg _)).2
  refine ⟨Real.sqrt_pos.mpr hdisc_pos, hs_lt, fun z ↦ ?_⟩
  rw [aeval_charpoly_neg_qpDampingMatrix1D_iff]
  exact quad_roots_of_disc_nonneg hdisc_pos.le z

private lemma qp_complex_roots_of_disc_neg {κp κi h a : ℝ}
    (hdisc : qpDiscriminant1D κp κi h a < 0) :
    let r := -(h + κp * a ^ 2) / 2
    let ω := Real.sqrt (4 * (a ^ 2 * κi) - (h + κp * a ^ 2) ^ 2) / 2
    0 < ω ∧ ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
      z = ⟨r, ω⟩ ∨ z = ⟨r, -ω⟩ := by
  have hdisc' : (h + κp * a ^ 2) ^ 2 - 4 * (a ^ 2 * κi) < 0 := by
    rw [qpDiscriminant1D_def] at hdisc; linarith
  refine ⟨div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num), fun z ↦ ?_⟩
  rw [aeval_charpoly_neg_qpDampingMatrix1D_iff]; exact quad_roots_of_disc_neg hdisc' z

/-- **Regime 1 (Divergence without oscillations)**: for `κp < criticalKappaMinus κi h a`, the
system is not Hurwitz stable, `0 < Δ`, `0 < trace`, and both eigenvalues are distinct positive
reals (with `κp < 0` whenever `0 ≤ h`). -/
theorem regime_diverge_no_osc {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) {κp h : ℝ}
    (hreg : κp < criticalKappaMinus κi h a) :
    ¬ (-qpDampingMatrix1D κp κi h a).IsHurwitzStable ∧ 0 < qpDiscriminant1D κp κi h a ∧
      0 < (-qpDampingMatrix1D κp κi h a).trace ∧ ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
        ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
          z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
  have hlt := hreg.trans (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).1
  have hsum_neg : h + κp * a ^ 2 < 0 := by
    linarith [(lt_div_iff₀ (sq_pos_of_ne_zero ha)).mp hlt]
  have hdisc := (qpDiscriminant1D_pos_iff hki ha κp h).mpr (Or.inl hreg)
  obtain ⟨hs_pos, hs_lt, hroots⟩ := qp_real_roots_of_disc_pos hki ha hdisc
  rw [abs_of_neg hsum_neg] at hs_lt
  exact ⟨fun hp ↦ by linarith [((isHurwitzStable_neg_qpDampingMatrix1D_iff ha κp κi h).mp hp).2],
    hdisc, by rw [trace_neg_qpDampingMatrix1D]; linarith, _, _, by linarith, by linarith, hroots⟩

/-- **Regime 2 (Divergence with oscillations)**: for `criticalKappaMinus < κp < -h / a ^ 2`, the
system is not Hurwitz stable, `Δ < 0`, `0 < trace`, and eigenvalues are non-real conjugates with
positive real part. -/
theorem regime_diverge_osc {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) {κp h : ℝ}
    (hlow : criticalKappaMinus κi h a < κp) (hhigh : κp < -h / a ^ 2) :
    ¬ (-qpDampingMatrix1D κp κi h a).IsHurwitzStable ∧ qpDiscriminant1D κp κi h a < 0 ∧
      0 < (-qpDampingMatrix1D κp κi h a).trace ∧ ∃ r ω : ℝ, 0 < r ∧ 0 < ω ∧
        ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
          z = ⟨r, ω⟩ ∨ z = ⟨r, -ω⟩ := by
  have hdisc := (qpDiscriminant1D_neg_iff hki ha κp h).mpr
    ⟨hlow, hhigh.trans (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).2⟩
  have hsum_neg : h + κp * a ^ 2 < 0 := by
    linarith [(lt_div_iff₀ (sq_pos_of_ne_zero ha)).mp hhigh]
  obtain ⟨hω, hroots⟩ := qp_complex_roots_of_disc_neg hdisc
  exact ⟨fun hp ↦ by linarith [((isHurwitzStable_neg_qpDampingMatrix1D_iff ha κp κi h).mp hp).2],
    hdisc, by rw [trace_neg_qpDampingMatrix1D]; linarith, _, _, by linarith, hω, hroots⟩

/-- **Hopf boundary**: at `κp = -h / a ^ 2`, the trace vanishes, Hurwitz stability fails, and
both eigenvalues are purely imaginary `±i * |a| * √κi`. -/
theorem regime_hopf_boundary {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) (h : ℝ) :
    ¬ (-qpDampingMatrix1D (-h / a ^ 2) κi h a).IsHurwitzStable ∧
      (-qpDampingMatrix1D (-h / a ^ 2) κi h a).trace = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D (-h / a ^ 2) κi h a).charpoly = 0 ↔
        z = ⟨0, |a| * Real.sqrt κi⟩ ∨ z = ⟨0, -(|a| * Real.sqrt κi)⟩ := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hsum0 : h + (-h / a ^ 2) * a ^ 2 = 0 := by field_simp [ha2]; ring
  have hdisc' : (0 : ℝ) ^ 2 - 4 * (a ^ 2 * κi) < 0 := by nlinarith [sq_pos_of_ne_zero ha, hki]
  have hω_eq : Real.sqrt (4 * (a ^ 2 * κi) - (0 : ℝ) ^ 2) / 2 = |a| * Real.sqrt κi := by
    rw [show 4 * (a ^ 2 * κi) - (0 : ℝ) ^ 2 = (2 * |a| * Real.sqrt κi) ^ 2 by
      rw [zero_pow (by norm_num), sub_zero, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hki.le]; ring,
      Real.sqrt_sq (by positivity)]; ring
  refine ⟨fun hp ↦ lt_irrefl _
      ((isHurwitzStable_neg_qpDampingMatrix1D_iff ha (-h / a ^ 2) κi h).mp hp).2,
    by rw [trace_neg_qpDampingMatrix1D, hsum0, neg_zero], fun z ↦ ?_⟩
  rw [aeval_charpoly_neg_qpDampingMatrix1D_iff, hsum0, quad_roots_of_disc_neg hdisc' z,
    show -(0 : ℝ) / 2 = 0 by norm_num, hω_eq]

/-- **Regime 3 (Underdamped)**: for `-h / a ^ 2 < κp < criticalKappaPlus`, the system is Hurwitz
stable, `Δ < 0`, and eigenvalues are non-real complex conjugates with negative real part. -/
theorem regime_underdamped {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) {κp h : ℝ}
    (hlow : -h / a ^ 2 < κp) (hhigh : κp < criticalKappaPlus κi h a) :
    (-qpDampingMatrix1D κp κi h a).IsHurwitzStable ∧ qpDiscriminant1D κp κi h a < 0 ∧
      ∃ r ω : ℝ, r < 0 ∧ 0 < ω ∧
        ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
          z = ⟨r, ω⟩ ∨ z = ⟨r, -ω⟩ := by
  have hdisc := (qpDiscriminant1D_neg_iff hki ha κp h).mpr
    ⟨(criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).1.trans hlow, hhigh⟩
  have hsum_pos : 0 < h + κp * a ^ 2 := by
    linarith [(div_lt_iff₀ (sq_pos_of_ne_zero ha)).mp hlow]
  obtain ⟨hω, hroots⟩ := qp_complex_roots_of_disc_neg hdisc
  exact ⟨(isHurwitzStable_neg_qpDampingMatrix1D_iff ha κp κi h).mpr ⟨hki, hlow⟩, hdisc,
    _, _, by linarith, hω, hroots⟩

/-- When `0 < h` and `0 < κi`, every `κp ∈ (-h / a ^ 2, 0)` is Hurwitz stable, and
`(-h / a ^ 2, min 0 criticalKappaPlus)` is a nonempty negative underdamped interval. -/
theorem exists_neg_kappa_underdamped {κi h a : ℝ} (hki : 0 < κi) (hh : 0 < h) (ha : a ≠ 0) :
    (∀ κp : ℝ, -h / a ^ 2 < κp → κp < 0 → (-qpDampingMatrix1D κp κi h a).IsHurwitzStable) ∧
      ∃ κp : ℝ, κp < 0 ∧ (-qpDampingMatrix1D κp κi h a).IsHurwitzStable ∧
        qpDiscriminant1D κp κi h a < 0 := by
  refine ⟨fun κp hlow _ ↦ (isHurwitzStable_neg_qpDampingMatrix1D_iff ha κp κi h).mpr ⟨hki, hlow⟩,
    ?_⟩
  have hu : -h / a ^ 2 < min 0 (criticalKappaPlus κi h a) :=
    lt_min (div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hh) (sq_pos_of_ne_zero ha))
      (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).2
  let κp := (-h / a ^ 2 + min 0 (criticalKappaPlus κi h a)) / 2
  have hlow : -h / a ^ 2 < κp := by dsimp [κp]; linarith
  have hhigh : κp < criticalKappaPlus κi h a :=
    lt_of_lt_of_le (by dsimp [κp]; linarith) (min_le_right 0 (criticalKappaPlus κi h a))
  have hneg : κp < 0 :=
    lt_of_lt_of_le (by dsimp [κp]; linarith) (min_le_left 0 (criticalKappaPlus κi h a))
  have hunder := regime_underdamped hki ha hlow hhigh
  exact ⟨κp, hneg, hunder.1, hunder.2.1⟩

/-- When `0 < h < 2 * |a| * √κi`, `κp = 0` (GDA) is underdamped and `0 < criticalKappaPlus`, so
critical damping is unachievable by `κp = 0` (`appendix.tex:411`). -/
theorem zero_kappa_underdamped {κi h a : ℝ} (hki : 0 < κi) (hh : 0 < h) (ha : a ≠ 0)
    (hlt : h < 2 * |a| * Real.sqrt κi) :
    0 < criticalKappaPlus κi h a ∧ (-qpDampingMatrix1D 0 κi h a).IsHurwitzStable ∧
      qpDiscriminant1D 0 κi h a < 0 := by
  have hcp := (criticalKappaPlus_pos_iff ha κi h).mpr hlt
  have hu := regime_underdamped hki ha
    (div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hh) (sq_pos_of_ne_zero ha)) hcp
  exact ⟨hcp, hu.1, hu.2.1⟩

/-- **Regime 4 (Critical damping)**: at `κp = criticalKappaPlus κi h a`, the system is Hurwitz
stable, `Δ = 0`, and the unique repeated eigenvalue is the negative real `-|a| * √κi`. -/
theorem regime_critical_damping {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) (h : ℝ) :
    (-qpDampingMatrix1D (criticalKappaPlus κi h a) κi h a).IsHurwitzStable ∧
      qpDiscriminant1D (criticalKappaPlus κi h a) κi h a = 0 ∧
      -(|a| * Real.sqrt κi) < 0 ∧
      ∀ z : ℂ,
        Polynomial.aeval z (-qpDampingMatrix1D (criticalKappaPlus κi h a) κi h a).charpoly = 0 ↔
          z = (-(|a| * Real.sqrt κi) : ℝ) :=
  ⟨(isHurwitzStable_neg_qpDampingMatrix1D_iff ha _ κi h).mpr
      ⟨hki, (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).2⟩,
    (qpDiscriminant1D_eq_zero_iff hki.le ha _ h).mpr (Or.inl rfl),
    neg_neg_iff_pos.mpr (mul_pos (abs_pos.mpr ha) (Real.sqrt_pos.mpr hki)),
    aeval_criticalKappaPlus_iff hki.le ha h⟩

/-- **Regime 5 (Overdamped)**: for `criticalKappaPlus < κp`, the system is Hurwitz stable,
`0 < Δ`, `trace < 0`, `0 < det`, and both eigenvalues are distinct negative reals. -/
theorem regime_overdamped {κi : ℝ} (hki : 0 < κi) {a : ℝ} (ha : a ≠ 0) {κp h : ℝ}
    (hreg : criticalKappaPlus κi h a < κp) :
    (-qpDampingMatrix1D κp κi h a).IsHurwitzStable ∧ 0 < qpDiscriminant1D κp κi h a ∧
      (-qpDampingMatrix1D κp κi h a).trace < 0 ∧ 0 < (-qpDampingMatrix1D κp κi h a).det ∧
      ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧
        ∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D κp κi h a).charpoly = 0 ↔
          z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hgt := (criticalKappaMinus_lt_hopf_lt_criticalKappaPlus hki ha h).2.trans hreg
  have hsum_pos : 0 < h + κp * a ^ 2 := by linarith [(div_lt_iff₀ ha2).mp hgt]
  have hdisc := (qpDiscriminant1D_pos_iff hki ha κp h).mpr (Or.inr hreg)
  obtain ⟨hs_pos, hs_lt, hroots⟩ := qp_real_roots_of_disc_pos hki ha hdisc
  rw [abs_of_pos hsum_pos] at hs_lt
  exact ⟨(isHurwitzStable_neg_qpDampingMatrix1D_iff ha κp κi h).mpr ⟨hki, hgt⟩, hdisc,
    by rw [trace_neg_qpDampingMatrix1D]; linarith,
    by rw [det_neg_qpDampingMatrix1D]; exact mul_pos ha2 hki,
    _, _, by linarith, by linarith, hroots⟩

/-- Concrete verification of `fig:2d_eigenvalues` (`h = 1, a = -1, κi = 1`):
`κp⁻ = -3` (`λ = +1`), `κp⁺ = 1` (`λ = -1`), Hopf `-1` (`λ = ±i`), and witnesses across
all 4 regimes (`κp = -4, -2, 0, -1/2, 2`). -/
theorem fig_2d_eigenvalues_witness :
    criticalKappaMinus 1 1 (-1) = -3 ∧ criticalKappaPlus 1 1 (-1) = 1 ∧
      (∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D (-3) 1 1 (-1)).charpoly = 0 ↔ z = 1) ∧
      (∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D 1 1 1 (-1)).charpoly = 0 ↔ z = -1) ∧
      (-qpDampingMatrix1D 1 1 1 (-1)).IsHurwitzStable ∧
      ¬ (-qpDampingMatrix1D (-3) 1 1 (-1)).IsHurwitzStable ∧
      ¬ (-qpDampingMatrix1D (-1) 1 1 (-1)).IsHurwitzStable ∧
      (∀ z : ℂ, Polynomial.aeval z (-qpDampingMatrix1D (-1) 1 1 (-1)).charpoly = 0 ↔
        z = Complex.I ∨ z = -Complex.I) ∧
      (¬ (-qpDampingMatrix1D (-4) 1 1 (-1)).IsHurwitzStable ∧
        0 < qpDiscriminant1D (-4) 1 1 (-1)) ∧
      (¬ (-qpDampingMatrix1D (-2) 1 1 (-1)).IsHurwitzStable ∧
        qpDiscriminant1D (-2) 1 1 (-1) < 0) ∧
      ((-qpDampingMatrix1D 0 1 1 (-1)).IsHurwitzStable ∧
        qpDiscriminant1D 0 1 1 (-1) < 0) ∧
      ((-qpDampingMatrix1D (-1 / 2) 1 1 (-1)).IsHurwitzStable ∧
        qpDiscriminant1D (-1 / 2) 1 1 (-1) < 0) ∧
      ((-qpDampingMatrix1D 2 1 1 (-1)).IsHurwitzStable ∧
        0 < qpDiscriminant1D 2 1 1 (-1)) := by
  have hm : criticalKappaMinus 1 1 (-1) = -3 := by rw [criticalKappaMinus_def]; norm_num
  have hp : criticalKappaPlus 1 1 (-1) = 1 := by rw [criticalKappaPlus_def]; norm_num
  have hcritM := aeval_criticalKappaMinus_iff (κi := 1) zero_le_one (a := -1) (by norm_num) 1
  have hcritP := aeval_criticalKappaPlus_iff (κi := 1) zero_le_one (a := -1) (by norm_num) 1
  rw [hm] at hcritM; rw [hp] at hcritP
  have hHopf := regime_hopf_boundary (κi := 1) one_pos (a := -1) (by norm_num) 1
  rw [show (-1 : ℝ) / (-1 : ℝ) ^ 2 = -1 by norm_num] at hHopf
  have h4 := regime_diverge_no_osc (κi := 1) one_pos (a := -1) (by norm_num) (κp := -4) (h := 1)
    (by rw [hm]; norm_num)
  have h2 := regime_diverge_osc (κi := 1) one_pos (a := -1) (by norm_num) (κp := -2) (h := 1)
    (by rw [hm]; norm_num) (by norm_num)
  have h0 := regime_underdamped (κi := 1) one_pos (a := -1) (by norm_num) (κp := 0) (h := 1)
    (by norm_num) (by rw [hp]; norm_num)
  have hhalf := regime_underdamped (κi := 1) one_pos (a := -1) (by norm_num) (κp := -1 / 2)
    (h := 1) (by norm_num) (by rw [hp]; norm_num)
  have h2pos := regime_overdamped (κi := 1) one_pos (a := -1) (by norm_num) (κp := 2) (h := 1)
    (by rw [hp]; norm_num)
  refine ⟨hm, hp, fun z ↦ by simpa using hcritM z, fun z ↦ by simpa using hcritP z,
    (isHurwitzStable_neg_qpDampingMatrix1D_iff (by norm_num) 1 1 1).mpr ⟨one_pos, by norm_num⟩,
    fun hh ↦ by
      rw [isHurwitzStable_neg_qpDampingMatrix1D_iff (by norm_num)] at hh; norm_num at hh,
    hHopf.1, fun z ↦ ?_, ⟨h4.1, h4.2.1⟩, ⟨h2.1, h2.2.1⟩, ⟨h0.1, h0.2.1⟩, ⟨hhalf.1, hhalf.2.1⟩,
    ⟨h2pos.1, h2pos.2.1⟩⟩
  rw [hHopf.2.2 z, show (⟨0, |(-1 : ℝ)| * Real.sqrt 1⟩ : ℂ) = Complex.I by
    apply Complex.ext <;> simp, show (⟨0, -(|(-1 : ℝ)| * Real.sqrt 1)⟩ : ℂ) = -Complex.I by
    apply Complex.ext <;> simp]

/-- Concrete non-equilibrium 1D QP trajectory witness (`H = 1, A = -1, c = b = 0, κp = κi = 1`):
`x(t) = -e^{-t}`, `μ(t) = 0` solves `IsContinuousGDNuPIFlow`, converges to `(0, 0)`, and
violates the misprinted `qpSourceErrataNegStateMatrix` ODE at `t = 0`. -/
theorem qp_flow_witness_fin1 :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ -Real.exp (-t))
    let x' : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-t))
    IsContinuousGDNuPIFlow (eqQP H 0 A 0).obj (eqQP H 0 A 0).eqCon 1 1 x x' 0 0 ∧
      (-qpDampingMatrix 1 1 H A).IsHurwitzStable ∧ Tendsto x atTop (𝓝 0) ∧
      qpSourceErrataNegStateMatrix 1 1 H A *ᵥ
        Sum.elim (Sum.elim (x 0).ofLp (0 : Fin 1 → ℝ)) (Sum.elim (x' 0).ofLp (0 : Fin 1 → ℝ)) ≠
        Sum.elim (Sum.elim (x' 0).ofLp (0 : Fin 1 → ℝ))
          ((-qpDampingMatrix 1 1 H A) *ᵥ Sum.elim (x' 0).ofLp (0 : Fin 1 → ℝ)) := by
  dsimp only
  let H : Matrix (Fin 1) (Fin 1) ℝ := 1; let A : Matrix (Fin 1) (Fin 1) ℝ := -1
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ -Real.exp (-t))
  let x' : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-t))
  have hHpd : H.PosDef := Matrix.PosDef.one
  have hAT : Function.Injective Aᵀ.mulVec := fun u v huv ↦ funext fun i ↦ by
    fin_cases i; have h0 := congrFun huv 0; simpa [A, Matrix.mulVec, dotProduct] using h0
  have hflow : IsContinuousGDNuPIFlow (eqQP H 0 A 0).obj (eqQP H 0 A 0).eqCon 1 1 x x' 0 0 := by
    rw [isContinuousGDNuPIFlow_iff]; intro t
    have hdx_pi : HasDerivAt (fun s ↦ (x s).ofLp) (x' t).ofLp t :=
      hasDerivAt_pi.2 fun _ ↦ ((hasDerivAt_id' t).neg.exp).neg.congr_deriv (by simp [x'])
    refine ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt t hdx_pi, hasDerivAt_const t 0, ?_, ?_⟩
    · rw [gradient_eqQP_obj Matrix.isSymm_one, eqConstraintJacobian_eqQP]
      ext i; fin_cases i; simp [x, x']
    · rw [eqQP_eqCon, eqConstraintJacobian_eqQP, Matrix.transpose_transpose]
      ext j; fin_cases j; simp [A, x, x', Matrix.mulVec, dotProduct]
  refine ⟨hflow, isHurwitzStable_neg_qpDampingMatrix_of_posDef hHpd hAT zero_le_one one_pos,
    (hflow.tendsto_qp_kkt_of_posDef (c := 0) (b := 0) (κp := 1) (κi := 1)
      hHpd hAT zero_le_one one_pos (xStar := 0) (muStar := 0) (by simp) (by simp)).1,
    fun hne ↦ ?_⟩
  have hcoord := congrFun hne (Sum.inl (Sum.inl 0))
  simp [qpSourceErrataNegStateMatrix_def, Matrix.fromBlocks_neg, Matrix.fromBlocks_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec] at hcoord
  norm_num at hcoord

end OneDimQP

end Papers.arxiv_2406_04558
