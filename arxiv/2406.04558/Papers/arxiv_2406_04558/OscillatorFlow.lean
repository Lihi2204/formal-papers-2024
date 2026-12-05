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

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous-Time GD/νPI Oscillator Flow

Formalization of the continuous-time gradient-descent / $\nu$PI-ascent dynamical system
(`algo:continous_gd_nupi`) and its second-order oscillator characterization (`thm:oscillator_flow`)
from `arXiv:2406.04558v1`, Appendix D.1.

## Main declarations

- `eqConstraintJacobian`, `lagrangianHessianPhi`, `constraintSecondOrderXi`: transpose constraint
  Jacobian $\mathcal{J}h(x)$, Lagrangian Hessian $\Phi(x, \mu)$, and second-order curvature
  vector $\Xi(x, \dot{x})$.
- `hasDerivAt_constraint_comp`, `hasDerivAt_constraint_comp_vec`: chain rule $\dot{h}(x) =
  \mathcal{J}h(x)^\top \dot{x}$.
- `IsContinuousGDNuPIFlow`, `IsContinuousGDNuPIFlow.hasDerivAt_mu_eq_deriv_h`: continuous-time
  GD/$\nu$PI system and equivalence of the $\kappa_p$ term with $\dot{h}(x)$.
- `oscillatorLHSMatrix`, `oscillatorDampingMatrix`, `oscillatorExplicitMatrix`,
  `oscillatorLHSMatrix_mul_explicit`: block matrices for the implicit and explicit second-order
  matrix ODEs.
- `oscillatorXDDot`, `oscillatorMuDDot`, `oscillator_flow`: second-order ODEs for
  $(\ddot{x}, \ddot{\mu})$, exact initial conditions at $t = 0$, and both implicit and explicit
  block matrix equations under standard Lean axioms.
- `oscillator_flow_witness_fin1`: concrete nonlinear `Fin 1` trajectory verifying non-degeneracy.

## Source correspondence and errata

Matches `algo:continous_gd_nupi` and `thm:oscillator_flow`, using the corrected initial condition
$\dot{\mu}(0) = \kappa_i h(x_0) + \kappa_p \mathcal{J}h(x_0)^\top \dot{x}(0)$ (where the source
omitted $\kappa_p$ and the transpose) and the corrected $-\kappa_p \Xi$ forcing term (where the
source misprinted $-\beta \Xi$). All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_04558

open Filter Matrix
open scoped BigOperators Gradient InnerProductSpace Matrix

/-! ### 1. Operators and Chain Rule Building Blocks -/

section Operators

/-- Transpose Jacobian matrix of equality constraints `h` at `x`: column `j` is the gradient
`∇ (fun y ↦ h y j) x`. -/
noncomputable def eqConstraintJacobian {ιX ιC : Type*} [Fintype ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x : EuclideanSpace ℝ ιX) : Matrix ιX ιC ℝ :=
  Matrix.of fun i j ↦ (∇ (fun y ↦ h y j) x).ofLp i

/-- Definition equation for `eqConstraintJacobian`. -/
theorem eqConstraintJacobian_def {ιX ιC : Type*} [Fintype ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x : EuclideanSpace ℝ ιX) :
    eqConstraintJacobian h x = Matrix.of fun i j ↦ (∇ (fun y ↦ h y j) x).ofLp i := by rfl

/-- Entry evaluation of `eqConstraintJacobian`. -/
@[simp, grind =]
theorem eqConstraintJacobian_apply {ιX ιC : Type*} [Fintype ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x : EuclideanSpace ℝ ιX) (i : ιX) (j : ιC) :
    eqConstraintJacobian h x i j = (∇ (fun y ↦ h y j) x).ofLp i := by rfl

/-- Expanding `𝒥h(x) *ᵥ μ` as a linear combination of constraint gradients. -/
theorem toLp_eqConstraintJacobian_mulVec {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x : EuclideanSpace ℝ ιX) (mu : ιC → ℝ) :
    WithLp.toLp 2 (eqConstraintJacobian h x *ᵥ mu) =
      ∑ j, mu j • ∇ (fun y ↦ h y j) x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, eqConstraintJacobian_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Inner-product expression for `𝒥h(x)ᵀ *ᵥ v`. -/
theorem transpose_eqConstraintJacobian_mulVec_apply {ιX ιC : Type*} [Fintype ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x v : EuclideanSpace ℝ ιX) (j : ιC) :
    ((eqConstraintJacobian h x)ᵀ *ᵥ v.ofLp) j = ⟪∇ (fun y ↦ h y j) x, v⟫_ℝ := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, eqConstraintJacobian_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Lagrangian Hessian matrix `Φ(x, μ) = ∇²f(x) + ∑ j, μ_j ∇²h_j(x)` for `f + μᵀ h`. -/
noncomputable def lagrangianHessianPhi {ιX ιC : Type*} [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (x : EuclideanSpace ℝ ιX) (mu : ιC → ℝ) : Matrix ιX ιX ℝ :=
  Optimization.hessianMatrix f x + ∑ j, mu j • Optimization.hessianMatrix (fun y ↦ h y j) x

/-- Definition equation for `lagrangianHessianPhi`. -/
theorem lagrangianHessianPhi_def {ιX ιC : Type*} [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (x : EuclideanSpace ℝ ιX) (mu : ιC → ℝ) :
    lagrangianHessianPhi f h x mu =
      Optimization.hessianMatrix f x +
        ∑ j, mu j • Optimization.hessianMatrix (fun y ↦ h y j) x := by rfl

/-- Entry evaluation of `lagrangianHessianPhi`. -/
@[simp, grind =]
theorem lagrangianHessianPhi_apply {ιX ιC : Type*} [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (x : EuclideanSpace ℝ ιX) (mu : ιC → ℝ) (i k : ιX) :
    lagrangianHessianPhi f h x mu i k =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) +
      ∑ j, mu j * fderiv ℝ (fderiv ℝ (fun y ↦ h y j)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) := by
  simp [lagrangianHessianPhi_def, Matrix.sum_apply]

/-- Symmetry of `lagrangianHessianPhi` under `C²` regularity of `f` and `h`. -/
theorem lagrangianHessianPhi_isSymm {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ}
    {x : EuclideanSpace ℝ ιX} (mu : ιC → ℝ) (hf : ContDiffAt ℝ 2 f x)
    (hh : ∀ j, ContDiffAt ℝ 2 (fun y ↦ h y j) x) :
    (lagrangianHessianPhi f h x mu).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, lagrangianHessianPhi_apply]
  rw [hf.isSymmSndFDerivAt (by norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hh j).isSymmSndFDerivAt (by norm_num)]

/-- Second-order constraint vector `Ξ(x, x')` with components `(x')ᵀ ∇²h_j(x) x'`. -/
noncomputable def constraintSecondOrderXi {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x x' : EuclideanSpace ℝ ιX) : ιC → ℝ :=
  fun j ↦ x'.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun y ↦ h y j) x *ᵥ x'.ofLp)

/-- Definition equation for `constraintSecondOrderXi`. -/
theorem constraintSecondOrderXi_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x x' : EuclideanSpace ℝ ιX) :
    constraintSecondOrderXi h x x' =
      fun j ↦ x'.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun y ↦ h y j) x *ᵥ x'.ofLp) := by rfl

/-- Component evaluation of `constraintSecondOrderXi`. -/
@[simp, grind =]
theorem constraintSecondOrderXi_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x x' : EuclideanSpace ℝ ιX) (j : ιC) :
    constraintSecondOrderXi h x x' j =
      x'.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun y ↦ h y j) x *ᵥ x'.ofLp) := by rfl

/-- Operator-form identity `Ξ(x, x')_j = ⟪hessianOperator h_j(x) x', x'⟫`. -/
theorem constraintSecondOrderXi_eq_inner_hessianOperator {ιX ιC : Type*} [Fintype ιX]
    [DecidableEq ιX] (h : EuclideanSpace ℝ ιX → ιC → ℝ) (x x' : EuclideanSpace ℝ ιX) (j : ιC) :
    constraintSecondOrderXi h x x' j =
      ⟪TauCeti.hessianOperator (fun y ↦ h y j) x x', x'⟫_ℝ := by
  rw [constraintSecondOrderXi_apply, TauCeti.inner_hessianOperator_left,
    Optimization.fderiv_fderiv_eq_dotProduct_mulVec]

/-- Chain rule along `x`: `t ↦ h (x t) j` has derivative `(𝒥h(x t)ᵀ *ᵥ x'(t))_j`. -/
theorem hasDerivAt_constraint_comp {ιX ιC : Type*} [Fintype ιX]
    {h : EuclideanSpace ℝ ιX → ιC → ℝ} {x x' : ℝ → EuclideanSpace ℝ ιX} {t : ℝ} {j : ιC}
    (hc : ContDiffAt ℝ 1 (fun y ↦ h y j) (x t)) (hx : HasDerivAt x (x' t) t) :
    HasDerivAt (fun s ↦ h (x s) j) (((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp) j) t := by
  have hfd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hx
  refine hfd.congr_deriv ?_
  rw [transpose_eqConstraintJacobian_mulVec_apply, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply]

/-- Vector-valued chain rule along `x`: `t ↦ h (x t)` has derivative `𝒥h(x t)ᵀ *ᵥ x'(t)`. -/
theorem hasDerivAt_constraint_comp_vec {ιX ιC : Type*} [Fintype ιX]
    {h : EuclideanSpace ℝ ιX → ιC → ℝ} {x x' : ℝ → EuclideanSpace ℝ ιX} {t : ℝ}
    (hh : ∀ j, ContDiffAt ℝ 1 (fun y ↦ h y j) (x t)) (hx : HasDerivAt x (x' t) t) :
    HasDerivAt (fun s ↦ h (x s)) ((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp) t :=
  hasDerivAt_pi.2 fun j ↦ hasDerivAt_constraint_comp (hh j) hx

end Operators

/-! ### 2. Continuous-Time GD/νPI Flow -/

section FirstOrderFlow

/-- Continuous-time gradient-descent / $\nu$PI-ascent dynamical system for objective `f`,
equality constraints `h`, and gains `κp`, `κi`. -/
def IsContinuousGDNuPIFlow {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (κp κi : ℝ) (x x' : ℝ → EuclideanSpace ℝ ιX) (mu mu' : ℝ → ιC → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt mu (mu' t) t ∧
    x' t = -∇ f (x t) - WithLp.toLp 2 (eqConstraintJacobian h (x t) *ᵥ mu t) ∧
    mu' t = κi • h (x t) + κp • ((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp)

/-- Definition equation for `IsContinuousGDNuPIFlow`. -/
theorem isContinuousGDNuPIFlow_def {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (κp κi : ℝ) (x x' : ℝ → EuclideanSpace ℝ ιX) (mu mu' : ℝ → ιC → ℝ) :
    IsContinuousGDNuPIFlow f h κp κi x x' mu mu' =
      (∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt mu (mu' t) t ∧
        x' t = -∇ f (x t) - WithLp.toLp 2 (eqConstraintJacobian h (x t) *ᵥ mu t) ∧
        mu' t = κi • h (x t) + κp • ((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp)) := by rfl

/-- Characterization equivalence for `IsContinuousGDNuPIFlow`. -/
@[simp, grind =]
theorem isContinuousGDNuPIFlow_iff {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (κp κi : ℝ) (x x' : ℝ → EuclideanSpace ℝ ιX) (mu mu' : ℝ → ιC → ℝ) :
    IsContinuousGDNuPIFlow f h κp κi x x' mu mu' ↔
      ∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt mu (mu' t) t ∧
        x' t = -∇ f (x t) - WithLp.toLp 2 (eqConstraintJacobian h (x t) *ᵥ mu t) ∧
        mu' t = κi • h (x t) + κp • ((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp) := by rfl

/-- Primal derivative along a continuous-time GD/$\nu$PI flow. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_x {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') (t : ℝ) :
    HasDerivAt x (x' t) t :=
  (hflow t).1

/-- Dual derivative along a continuous-time GD/$\nu$PI flow. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_mu {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') (t : ℝ) :
    HasDerivAt mu (mu' t) t :=
  (hflow t).2.1

/-- Primal velocity equation along a continuous-time GD/$\nu$PI flow. -/
theorem IsContinuousGDNuPIFlow.x_dot_eq {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') (t : ℝ) :
    x' t = -∇ f (x t) - WithLp.toLp 2 (eqConstraintJacobian h (x t) *ᵥ mu t) :=
  (hflow t).2.2.1

/-- Dual velocity equation along a continuous-time GD/$\nu$PI flow. -/
theorem IsContinuousGDNuPIFlow.mu_dot_eq {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') (t : ℝ) :
    mu' t = κi • h (x t) + κp • ((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp) :=
  (hflow t).2.2.2

/-- Equivalence between the Jacobian-velocity form of $\dot{\mu}$ and $\kappa_i h(x) +
\kappa_p \dot{h}(x)$ when constraints are $C^1$. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_mu_eq_deriv_h {ιX ιC : Type*} [Fintype ιX] [Fintype ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') {t : ℝ}
    (hh : ∀ j, ContDiffAt ℝ 1 (fun y ↦ h y j) (x t)) {hdot : ιC → ℝ}
    (hhdot : HasDerivAt (fun s ↦ h (x s)) hdot t) :
    HasDerivAt mu (κi • h (x t) + κp • hdot) t := by
  have hjac := hasDerivAt_constraint_comp_vec hh (hflow.hasDerivAt_x t)
  rw [hhdot.unique hjac, ← hflow.mu_dot_eq t]
  exact hflow.hasDerivAt_mu t

end FirstOrderFlow

/-! ### 3. Second-Order Oscillator System and Block Matrix Forms -/

section OscillatorSystem

/-- Left-hand-side block matrix `[[I, 0], [-κp Jᵀ, I]]` in the implicit oscillator ODE. -/
def oscillatorLHSMatrix {ιX ιC : Type*} [DecidableEq ιX] [DecidableEq ιC]
    (κp : ℝ) (J : Matrix ιX ιC ℝ) : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ :=
  Matrix.fromBlocks 1 0 (-(κp • Jᵀ)) 1

/-- Definition equation for `oscillatorLHSMatrix`. -/
theorem oscillatorLHSMatrix_def {ιX ιC : Type*} [DecidableEq ιX] [DecidableEq ιC]
    (κp : ℝ) (J : Matrix ιX ιC ℝ) :
    oscillatorLHSMatrix κp J = Matrix.fromBlocks 1 0 (-(κp • Jᵀ)) 1 := by rfl

/-- Entry evaluation of `oscillatorLHSMatrix`. -/
@[simp, grind =]
theorem oscillatorLHSMatrix_apply {ιX ιC : Type*} [DecidableEq ιX] [DecidableEq ιC]
    (κp : ℝ) (J : Matrix ιX ιC ℝ) (r c : ιX ⊕ ιC) :
    oscillatorLHSMatrix κp J r c = Matrix.fromBlocks 1 0 (-(κp • Jᵀ)) 1 r c := by rfl

/-- Damping block matrix `[[Φ, J], [-κi Jᵀ, 0]]` in the implicit oscillator ODE. -/
def oscillatorDampingMatrix {ιX ιC : Type*}
    (κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ :=
  Matrix.fromBlocks Φ J (-(κi • Jᵀ)) 0

/-- Definition equation for `oscillatorDampingMatrix`. -/
theorem oscillatorDampingMatrix_def {ιX ιC : Type*}
    (κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) :
    oscillatorDampingMatrix κi Φ J = Matrix.fromBlocks Φ J (-(κi • Jᵀ)) 0 := by rfl

/-- Entry evaluation of `oscillatorDampingMatrix`. -/
@[simp, grind =]
theorem oscillatorDampingMatrix_apply {ιX ιC : Type*}
    (κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) (r c : ιX ⊕ ιC) :
    oscillatorDampingMatrix κi Φ J r c = Matrix.fromBlocks Φ J (-(κi • Jᵀ)) 0 r c := by rfl

/-- Explicit damping block matrix `[[Φ, J], [Jᵀ (κp Φ - κi I), κp Jᵀ J]]`. -/
def oscillatorExplicitMatrix {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) : Matrix (ιX ⊕ ιC) (ιX ⊕ ιC) ℝ :=
  Matrix.fromBlocks Φ J (Jᵀ * (κp • Φ - κi • (1 : Matrix ιX ιX ℝ))) (κp • (Jᵀ * J))

/-- Definition equation for `oscillatorExplicitMatrix`. -/
theorem oscillatorExplicitMatrix_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) :
    oscillatorExplicitMatrix κp κi Φ J =
      Matrix.fromBlocks Φ J (Jᵀ * (κp • Φ - κi • (1 : Matrix ιX ιX ℝ))) (κp • (Jᵀ * J)) := by
  rfl

/-- Entry evaluation of `oscillatorExplicitMatrix`. -/
@[simp, grind =]
theorem oscillatorExplicitMatrix_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) (r c : ιX ⊕ ιC) :
    oscillatorExplicitMatrix κp κi Φ J r c =
      Matrix.fromBlocks Φ J (Jᵀ * (κp • Φ - κi • (1 : Matrix ιX ιX ℝ))) (κp • (Jᵀ * J)) r c := by
  rfl

/-- Algebraic block factorization `M₁ * M₃ = M₂`. -/
theorem oscillatorLHSMatrix_mul_explicit {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) :
    oscillatorLHSMatrix κp J * oscillatorExplicitMatrix κp κi Φ J =
      oscillatorDampingMatrix κi Φ J := by
  rw [oscillatorLHSMatrix_def, oscillatorExplicitMatrix_def, oscillatorDampingMatrix_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  congr 1
  · simp
  · simp
  · abel
  · exact neg_add_cancel _

/-- Inverse of `oscillatorLHSMatrix κp J` acts on `oscillatorDampingMatrix` to produce
`oscillatorExplicitMatrix`. -/
theorem oscillatorInvLHS_mul_damping {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ) :
    Matrix.fromBlocks (1 : Matrix ιX ιX ℝ) 0 (κp • Jᵀ) 1 * oscillatorDampingMatrix κi Φ J =
      oscillatorExplicitMatrix κp κi Φ J := by
  rw [oscillatorDampingMatrix_def, oscillatorExplicitMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.smul_mul, Matrix.mul_zero,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  congr 1

/-- Left inverse of `oscillatorLHSMatrix κp J`. -/
theorem oscillatorInvLHS_mul_lhs {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp : ℝ) (J : Matrix ιX ιC ℝ) :
    Matrix.fromBlocks (1 : Matrix ιX ιX ℝ) 0 (κp • Jᵀ) (1 : Matrix ιC ιC ℝ) *
      oscillatorLHSMatrix κp J = 1 := by
  rw [oscillatorLHSMatrix_def, Matrix.fromBlocks_multiply]
  ext r c
  rcases r with i | j <;> rcases c with k | l <;>
    simp [Matrix.one_apply]

/-- Second-order primal acceleration `-(Φ x' + J μ')`. -/
noncomputable def oscillatorXDDot {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (x x' : EuclideanSpace ℝ ιX) (mu mu' : ιC → ℝ) : EuclideanSpace ℝ ιX :=
  -WithLp.toLp 2 (lagrangianHessianPhi f h x mu *ᵥ x'.ofLp + eqConstraintJacobian h x *ᵥ mu')

/-- Definition equation for `oscillatorXDDot`. -/
theorem oscillatorXDDot_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (x x' : EuclideanSpace ℝ ιX) (mu mu' : ιC → ℝ) :
    oscillatorXDDot f h x x' mu mu' =
      -WithLp.toLp 2
        (lagrangianHessianPhi f h x mu *ᵥ x'.ofLp + eqConstraintJacobian h x *ᵥ mu') := by rfl

/-- Coordinate evaluation of `oscillatorXDDot`. -/
@[simp, grind =]
theorem oscillatorXDDot_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (x x' : EuclideanSpace ℝ ιX) (mu mu' : ιC → ℝ) (i : ιX) :
    (oscillatorXDDot f h x x' mu mu').ofLp i =
      -(lagrangianHessianPhi f h x mu *ᵥ x'.ofLp + eqConstraintJacobian h x *ᵥ mu') i := by rfl

/-- Second-order dual acceleration `κi Jᵀ x' + κp Jᵀ x'' + κp Ξ`. -/
noncomputable def oscillatorMuDDot {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (κp κi : ℝ) (x x' : EuclideanSpace ℝ ιX) (mu mu' : ιC → ℝ) : ιC → ℝ :=
  κi • ((eqConstraintJacobian h x)ᵀ *ᵥ x'.ofLp) +
    κp • ((eqConstraintJacobian h x)ᵀ *ᵥ (oscillatorXDDot f h x x' mu mu').ofLp) +
    κp • constraintSecondOrderXi h x x'

/-- Definition equation for `oscillatorMuDDot`. -/
theorem oscillatorMuDDot_def {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (κp κi : ℝ) (x x' : EuclideanSpace ℝ ιX) (mu mu' : ιC → ℝ) :
    oscillatorMuDDot f h κp κi x x' mu mu' =
      κi • ((eqConstraintJacobian h x)ᵀ *ᵥ x'.ofLp) +
        κp • ((eqConstraintJacobian h x)ᵀ *ᵥ (oscillatorXDDot f h x x' mu mu').ofLp) +
        κp • constraintSecondOrderXi h x x' := by rfl

/-- Component evaluation of `oscillatorMuDDot`. -/
@[simp, grind =]
theorem oscillatorMuDDot_apply {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC]
    (f : EuclideanSpace ℝ ιX → ℝ) (h : EuclideanSpace ℝ ιX → ιC → ℝ)
    (κp κi : ℝ) (x x' : EuclideanSpace ℝ ιX) (mu mu' : ιC → ℝ) (j : ιC) :
    oscillatorMuDDot f h κp κi x x' mu mu' j =
      κi * ((eqConstraintJacobian h x)ᵀ *ᵥ x'.ofLp) j +
        κp * ((eqConstraintJacobian h x)ᵀ *ᵥ (oscillatorXDDot f h x x' mu mu').ofLp) j +
        κp * constraintSecondOrderXi h x x' j := by rfl

private lemma hessianOperator_eq_toLp_hessianMatrix_mulVec {ιX : Type*} [Fintype ιX]
    [DecidableEq ιX] {g : EuclideanSpace ℝ ιX → ℝ} {x v : EuclideanSpace ℝ ιX}
    (hg : ContDiffAt ℝ 2 g x) :
    TauCeti.hessianOperator g x v = WithLp.toLp 2 (Optimization.hessianMatrix g x *ᵥ v.ofLp) := by
  ext i
  have h1 : (TauCeti.hessianOperator g x v).ofLp i =
      ⟪TauCeti.hessianOperator g x v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, TauCeti.inner_hessianOperator_left, hg.isSymmSndFDerivAt (by norm_num),
    Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
  simp [dotProduct]

private lemma hasDerivAt_eqConstraintJacobian_mulVec {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] {h : EuclideanSpace ℝ ιX → ιC → ℝ} {x x' : ℝ → EuclideanSpace ℝ ιX}
    {mu mu' : ℝ → ιC → ℝ} {t : ℝ} (hh : ∀ j, ContDiffAt ℝ 2 (fun y ↦ h y j) (x t))
    (hx : HasDerivAt x (x' t) t) (hmu : HasDerivAt mu (mu' t) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (eqConstraintJacobian h (x s) *ᵥ mu s))
      (WithLp.toLp 2
        ((∑ j, mu t j • Optimization.hessianMatrix (fun y ↦ h y j) (x t)) *ᵥ (x' t).ofLp +
          eqConstraintJacobian h (x t) *ᵥ mu' t))
      t := by
  have hfun : (fun s ↦ WithLp.toLp 2 (eqConstraintJacobian h (x s) *ᵥ mu s)) =
      fun s ↦ ∑ j : ιC, mu s j • ∇ (fun y ↦ h y j) (x s) := by
    ext s i
    exact congr_arg (fun v : EuclideanSpace ℝ ιX ↦ v.ofLp i)
      (toLp_eqConstraintJacobian_mulVec h (x s) (mu s))
  rw [hfun]
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_pi.1 hmu j).smul ((hh j).hasDerivAt_gradient_comp hx)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    ext i; simp)).congr_deriv ?_
  ext i
  have heq : (∑ j : ιC,
      (mu t j • TauCeti.hessianOperator (fun y ↦ h y j) (x t) (x' t) +
        mu' t j • ∇ (fun y ↦ h y j) (x t))) =
      (∑ j : ιC, mu t j • TauCeti.hessianOperator (fun y ↦ h y j) (x t) (x' t)) +
        ∑ j : ιC, mu' t j • ∇ (fun y ↦ h y j) (x t) :=
    Finset.sum_add_distrib
  rw [heq, PiLp.add_apply]
  dsimp only
  rw [Pi.add_apply]
  congr 1
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.sum_mulVec, Matrix.smul_mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hessianOperator_eq_toLp_hessianMatrix_mulVec (hh j)]
  · simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, eqConstraintJacobian_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Second derivative of `x` along a `C²` continuous-time GD/$\nu$PI flow. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_x' {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ∀ j, ContDiff ℝ 2 (fun y ↦ h y j))
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') (t : ℝ) :
    HasDerivAt x' (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)) t := by
  have hdf : HasDerivAt (fun s ↦ -∇ f (x s))
      (-WithLp.toLp 2 (Optimization.hessianMatrix f (x t) *ᵥ (x' t).ofLp)) t := by
    have hg := (hf.contDiffAt (x := x t)).hasDerivAt_gradient_comp (hflow.hasDerivAt_x t)
    rw [hessianOperator_eq_toLp_hessianMatrix_mulVec (hf.contDiffAt (x := x t))] at hg
    exact hg.neg
  have hdh := hasDerivAt_eqConstraintJacobian_mulVec
    (fun j ↦ (hh j).contDiffAt (x := x t)) (hflow.hasDerivAt_x t) (hflow.hasDerivAt_mu t)
  have hd : HasDerivAt
      (fun s ↦ -∇ f (x s) - WithLp.toLp 2 (eqConstraintJacobian h (x s) *ᵥ mu s))
      (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)) t := by
    refine (hdf.sub hdh).congr_deriv ?_
    ext i
    simp [oscillatorXDDot_apply, lagrangianHessianPhi_def, Matrix.add_mulVec]
    ring
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hflow.x_dot_eq s)

/-- Second derivative of `μ` along a `C²` continuous-time GD/$\nu$PI flow. -/
theorem IsContinuousGDNuPIFlow.hasDerivAt_mu' {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ∀ j, ContDiff ℝ 2 (fun y ↦ h y j))
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') (t : ℝ) :
    HasDerivAt mu' (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) t := by
  have hh1 : ∀ j, ContDiffAt ℝ 1 (fun y ↦ h y j) (x t) :=
    fun j ↦ ((hh j).of_le (by norm_num)).contDiffAt
  have hd1 := (hasDerivAt_constraint_comp_vec hh1 (hflow.hasDerivAt_x t)).const_smul κi
  have hd2_comp : ∀ j : ιC,
      HasDerivAt (fun s ↦ ((eqConstraintJacobian h (x s))ᵀ *ᵥ (x' s).ofLp) j)
        (((eqConstraintJacobian h (x t))ᵀ *ᵥ
          (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp) j +
          constraintSecondOrderXi h (x t) (x' t) j) t := fun j ↦ by
    have heq : (fun s ↦ ((eqConstraintJacobian h (x s))ᵀ *ᵥ (x' s).ofLp) j) =
        fun s ↦ ⟪∇ (fun y ↦ h y j) (x s), x' s⟫_ℝ :=
      funext fun s ↦ transpose_eqConstraintJacobian_mulVec_apply h (x s) (x' s) j
    rw [heq]
    have hg := ((hh j).contDiffAt (x := x t)).hasDerivAt_gradient_comp (hflow.hasDerivAt_x t)
    have hx' := hflow.hasDerivAt_x' hf hh t
    refine (hg.inner ℝ hx').congr_deriv ?_
    rw [constraintSecondOrderXi_eq_inner_hessianOperator,
      transpose_eqConstraintJacobian_mulVec_apply, add_comm]
  have hd2 := (hasDerivAt_pi.2 hd2_comp).const_smul κp
  have hd : HasDerivAt
      (fun s ↦ κi • h (x s) + κp • ((eqConstraintJacobian h (x s))ᵀ *ᵥ (x' s).ofLp))
      (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) t := by
    refine (hd1.add hd2).congr_deriv ?_
    ext j
    simp [oscillatorMuDDot_apply]
    ring
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hflow.mu_dot_eq s)

private lemma oscillator_implicit_of_component_eqs {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ)
    (Ξ : ιC → ℝ) (x' x'' : ιX → ℝ) (mu' mu'' : ιC → ℝ)
    (hx : x'' = -(Φ *ᵥ x' + J *ᵥ mu'))
    (hmu : mu'' = κi • (Jᵀ *ᵥ x') + κp • (Jᵀ *ᵥ x'') + κp • Ξ) :
    oscillatorLHSMatrix κp J *ᵥ Sum.elim x'' mu'' +
      oscillatorDampingMatrix κi Φ J *ᵥ Sum.elim x' mu' +
      Sum.elim (0 : ιX → ℝ) (-(κp • Ξ)) = 0 := by
  ext r
  rw [oscillatorLHSMatrix_def, oscillatorDampingMatrix_def, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  rcases r with i | j
  · simp [hx]
  · simp [hmu, Matrix.neg_mulVec, Matrix.smul_mulVec]
    ring

private lemma oscillator_explicit_of_implicit {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX]
    [Fintype ιC] [DecidableEq ιC] (κp κi : ℝ) (Φ : Matrix ιX ιX ℝ) (J : Matrix ιX ιC ℝ)
    (Ξ : ιC → ℝ) (x' x'' : ιX → ℝ) (mu' mu'' : ιC → ℝ)
    (himp : oscillatorLHSMatrix κp J *ᵥ Sum.elim x'' mu'' +
      oscillatorDampingMatrix κi Φ J *ᵥ Sum.elim x' mu' +
      Sum.elim (0 : ιX → ℝ) (-(κp • Ξ)) = 0) :
    Sum.elim x'' mu'' +
      oscillatorExplicitMatrix κp κi Φ J *ᵥ Sum.elim x' mu' +
      Sum.elim (0 : ιX → ℝ) (-(κp • Ξ)) = 0 := by
  let invL := Matrix.fromBlocks (1 : Matrix ιX ιX ℝ) 0 (κp • Jᵀ) (1 : Matrix ιC ιC ℝ)
  have hmul := congr_arg (fun v ↦ invL *ᵥ v) himp
  rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, oscillatorInvLHS_mul_lhs, Matrix.one_mulVec,
    oscillatorInvLHS_mul_damping] at hmul
  have hb : invL *ᵥ Sum.elim (0 : ιX → ℝ) (-(κp • Ξ)) =
      Sum.elim (0 : ιX → ℝ) (-(κp • Ξ)) := by
    rw [Matrix.fromBlocks_mulVec]
    simp
  rwa [hb] at hmul

/-- Second-order oscillator characterization of the continuous-time GD/$\nu$PI flow:
initial conditions at `t = 0`, second derivatives `(x'', μ'')`, component equations,
implicit block matrix ODE, and explicit block matrix ODE. -/
theorem oscillator_flow {ιX ιC : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιC] [DecidableEq ιC]
    {f : EuclideanSpace ℝ ιX → ℝ} {h : EuclideanSpace ℝ ιX → ιC → ℝ} {κp κi : ℝ}
    {x x' : ℝ → EuclideanSpace ℝ ιX} {mu mu' : ℝ → ιC → ℝ}
    (hf : ContDiff ℝ 2 f) (hh : ∀ j, ContDiff ℝ 2 (fun y ↦ h y j))
    (hflow : IsContinuousGDNuPIFlow f h κp κi x x' mu mu') :
    (x' 0 = -∇ f (x 0) - WithLp.toLp 2 (eqConstraintJacobian h (x 0) *ᵥ mu 0) ∧
      mu' 0 = κi • h (x 0) + κp • ((eqConstraintJacobian h (x 0))ᵀ *ᵥ (x' 0).ofLp)) ∧
    (∀ t, HasDerivAt x' (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)) t ∧
      HasDerivAt mu' (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) t) ∧
    (∀ t,
      oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t) =
        -WithLp.toLp 2 (lagrangianHessianPhi f h (x t) (mu t) *ᵥ (x' t).ofLp +
          eqConstraintJacobian h (x t) *ᵥ mu' t) ∧
      oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t) =
        κi • ((eqConstraintJacobian h (x t))ᵀ *ᵥ (x' t).ofLp) +
          κp • ((eqConstraintJacobian h (x t))ᵀ *ᵥ
            (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp) +
          κp • constraintSecondOrderXi h (x t) (x' t)) ∧
    (∀ t,
      oscillatorLHSMatrix κp (eqConstraintJacobian h (x t)) *ᵥ
          Sum.elim (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp
            (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) +
        oscillatorDampingMatrix κi (lagrangianHessianPhi f h (x t) (mu t))
            (eqConstraintJacobian h (x t)) *ᵥ
          Sum.elim (x' t).ofLp (mu' t) +
        Sum.elim (0 : ιX → ℝ) (-(κp • constraintSecondOrderXi h (x t) (x' t))) = 0) ∧
    (∀ t,
      Sum.elim (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp
          (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) +
        oscillatorExplicitMatrix κp κi (lagrangianHessianPhi f h (x t) (mu t))
            (eqConstraintJacobian h (x t)) *ᵥ
          Sum.elim (x' t).ofLp (mu' t) +
        Sum.elim (0 : ιX → ℝ) (-(κp • constraintSecondOrderXi h (x t) (x' t))) = 0) := by
  have himp : ∀ t,
      oscillatorLHSMatrix κp (eqConstraintJacobian h (x t)) *ᵥ
          Sum.elim (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp
            (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) +
        oscillatorDampingMatrix κi (lagrangianHessianPhi f h (x t) (mu t))
            (eqConstraintJacobian h (x t)) *ᵥ
          Sum.elim (x' t).ofLp (mu' t) +
        Sum.elim (0 : ιX → ℝ) (-(κp • constraintSecondOrderXi h (x t) (x' t))) = 0 := by
    intro t
    refine oscillator_implicit_of_component_eqs κp κi
      (lagrangianHessianPhi f h (x t) (mu t)) (eqConstraintJacobian h (x t))
      (constraintSecondOrderXi h (x t) (x' t)) (x' t).ofLp
      (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp (mu' t)
      (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) ?_ rfl
    ext i
    simp [oscillatorXDDot_apply]
  refine ⟨⟨hflow.x_dot_eq 0, hflow.mu_dot_eq 0⟩,
    fun t ↦ ⟨hflow.hasDerivAt_x' hf hh t, hflow.hasDerivAt_mu' hf hh t⟩,
    fun t ↦ ⟨rfl, rfl⟩, himp, fun t ↦ ?_⟩
  exact oscillator_explicit_of_implicit κp κi
    (lagrangianHessianPhi f h (x t) (mu t)) (eqConstraintJacobian h (x t))
    (constraintSecondOrderXi h (x t) (x' t)) (x' t).ofLp
    (oscillatorXDDot f h (x t) (x' t) (mu t) (mu' t)).ofLp (mu' t)
    (oscillatorMuDDot f h κp κi (x t) (x' t) (mu t) (mu' t)) (himp t)

end OscillatorSystem

/-! ### 4. Non-Degenerate Smooth `Fin 1` Nonlinear Witness -/

section Witness

private noncomputable def coord0Fin1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma coord0Fin1_apply (y : EuclideanSpace ℝ (Fin 1)) : coord0Fin1 y = y.ofLp 0 := by
  simp [coord0Fin1, EuclideanSpace.inner_single_left]

private lemma hasGradientAt_of_scalar_fin1 {φ φ' : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    (hφ : HasDerivAt φ (φ' (y.ofLp 0)) (y.ofLp 0)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0))
      (φ' (y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hφ' : HasDerivAt φ (φ' (coord0Fin1 y)) (coord0Fin1 y) := by
    rw [coord0Fin1_apply]; exact hφ
  have hcomp := (hφ'.comp_hasFDerivAt y coord0Fin1.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ congrArg φ (coord0Fin1_apply z).symm)
  refine hcomp.congr_fderiv ?_
  ext v
  simp [coord0Fin1, EuclideanSpace.inner_single_left]

private lemma hessian_scalar_fin1 {φ φ' φ'' : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    (h1 : ∀ z : ℝ, HasDerivAt φ (φ' z) z)
    (h2 : HasDerivAt φ' (φ'' (y.ofLp 0)) (y.ofLp 0)) :
    Optimization.hessianMatrix (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) y 0 0 =
      φ'' (y.ofLp 0) := by
  have hgrad : ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) =
      fun z ↦ φ' (z.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    funext fun z ↦ (hasGradientAt_of_scalar_fin1 (h1 (z.ofLp 0))).gradient
  have h2' : HasDerivAt φ' (φ'' (coord0Fin1 y)) (coord0Fin1 y) := by
    rw [coord0Fin1_apply]; exact h2
  have hdiff2 : DifferentiableAt ℝ
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0))) y := by
    have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) =
        fun z ↦ φ' (z.ofLp 0) • coord0Fin1 := by
      ext z v
      have := (hasGradientAt_of_scalar_fin1 (h1 (z.ofLp 0))).hasFDerivAt.fderiv
      rw [this]
      simp [coord0Fin1]
    rw [hfd]
    have hc := (h2'.comp_hasFDerivAt y coord0Fin1.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ congrArg φ' (coord0Fin1_apply z).symm)
    exact (hc.smul_const coord0Fin1).differentiableAt
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff2, hgrad]
  have hc := ((h2'.comp_hasFDerivAt y coord0Fin1.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ congrArg φ' (coord0Fin1_apply z).symm)).smul_const
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [hc.fderiv]
  simp [coord0Fin1_apply]

/-- Concrete nonlinear `Fin 1` witness with `κp = 1`, `κi = 1`, `h(y) = y₀² - 1`,
and a genuine non-equilibrium polynomial trajectory verifying non-vanishing `𝒥h`, `Φ`, `Ξ`,
and all conclusions of `oscillator_flow`. -/
theorem oscillator_flow_witness_fin1 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (h : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
      (κp κi : ℝ) (x x' : ℝ → EuclideanSpace ℝ (Fin 1)) (mu mu' : ℝ → Fin 1 → ℝ),
      ContDiff ℝ 2 f ∧ (∀ j, ContDiff ℝ 2 (fun y ↦ h y j)) ∧
      IsContinuousGDNuPIFlow f h κp κi x x' mu mu' ∧
      eqConstraintJacobian h (x 1) 0 0 = 2 ∧
      lagrangianHessianPhi f h (x 1) (mu 1) 0 0 = -4 ∧
      constraintSecondOrderXi h (x 1) (x' 1) 0 = 2 ∧
      oscillatorMuDDot f h κp κi (x 1) (x' 1) (mu 1) (mu' 1) 0 = 4 ∧
      HasDerivAt x' (oscillatorXDDot f h (x 1) (x' 1) (mu 1) (mu' 1)) 1 ∧
      HasDerivAt mu' (oscillatorMuDDot f h κp κi (x 1) (x' 1) (mu 1) (mu' 1)) 1 := by
  let φ : ℝ → ℝ := fun s ↦ -s - (2 / 15 : ℝ) * s ^ 5 - s ^ 4 / 2 + (2 / 3 : ℝ) * s ^ 3
  let φ' : ℝ → ℝ := fun s ↦ -1 - (2 / 3 : ℝ) * s ^ 4 - 2 * s ^ 3 + 2 * s ^ 2
  let φ'' : ℝ → ℝ := fun s ↦ -(8 / 3 : ℝ) * s ^ 3 - 6 * s ^ 2 + 4 * s
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 - 1
  let ψ' : ℝ → ℝ := fun s ↦ 2 * s
  let ψ'' : ℝ → ℝ := fun _ ↦ 2
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ φ (y.ofLp 0)
  let h : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun y _ ↦ ψ (y.ofLp 0)
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  let x' : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let mu : ℝ → Fin 1 → ℝ := fun t _ ↦ t ^ 3 / 3 + t ^ 2 - t
  let mu' : ℝ → Fin 1 → ℝ := fun t _ ↦ t ^ 2 + 2 * t - 1
  have hφ_cd : ContDiff ℝ 2 φ :=
    (((contDiff_id.neg.sub (contDiff_const.mul (contDiff_id.pow 5))).sub
      ((contDiff_id.pow 4).div_const 2)).add (contDiff_const.mul (contDiff_id.pow 3)))
  have hψ_cd : ContDiff ℝ 2 ψ := (contDiff_id.pow 2).sub contDiff_const
  have hcoord : ContDiff ℝ 2 coord0Fin1 := coord0Fin1.contDiff
  have hf_cd : ContDiff ℝ 2 f := by
    have heq : f = φ ∘ coord0Fin1 := funext fun y ↦ congrArg φ (coord0Fin1_apply y).symm
    rw [heq]; exact hφ_cd.comp hcoord
  have hh_cd : ∀ j : Fin 1, ContDiff ℝ 2 (fun y ↦ h y j) := fun _ ↦ by
    have heq2 : (fun y ↦ ψ (y.ofLp 0)) = ψ ∘ coord0Fin1 :=
      funext fun y ↦ congrArg ψ (coord0Fin1_apply y).symm
    simpa [h, heq2] using hψ_cd.comp hcoord
  have hφ1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hd := ((((hasDerivAt_id' s).neg.sub
      ((hasDerivAt_pow 5 s).const_mul (2 / 15 : ℝ))).sub
      ((hasDerivAt_pow 4 s).div_const 2)).add ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ)))
    refine hd.congr_deriv ?_; simp [φ']; ring
  have hφ2 : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := fun s ↦ by
    have hd := ((((hasDerivAt_const s (-1 : ℝ)).sub
      ((hasDerivAt_pow 4 s).const_mul (2 / 3 : ℝ))).sub
      ((hasDerivAt_pow 3 s).const_mul (2 : ℝ))).add ((hasDerivAt_pow 2 s).const_mul (2 : ℝ)))
    refine hd.congr_deriv ?_; simp [φ'']; ring
  have hψ1 : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hd := (hasDerivAt_pow 2 s).sub_const 1
    refine hd.congr_deriv ?_; simp [ψ']
  have hψ2 : ∀ s : ℝ, HasDerivAt ψ' (ψ'' s) s := fun s ↦ by
    simpa [ψ''] using (hasDerivAt_id' s).const_mul 2
  have hgradf : ∀ y, ∇ f y = φ' (y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    fun y ↦ (hasGradientAt_of_scalar_fin1 (hφ1 (y.ofLp 0))).gradient
  have hgradh : ∀ y (j : Fin 1),
      ∇ (fun z ↦ h z j) y = ψ' (y.ofLp 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    fun y _ ↦ (hasGradientAt_of_scalar_fin1 (hψ1 (y.ofLp 0))).gradient
  have hflow : IsContinuousGDNuPIFlow f h 1 1 x x' mu mu' := by
    intro t
    have hx_d : HasDerivAt x (x' t) t := by
      have hline : x = fun s : ℝ ↦ s • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
        ext s i; simp [x]
      rw [hline]
      simpa [x'] using (hasDerivAt_id' t).smul_const (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    have hmu_d : HasDerivAt mu (mu' t) t := by
      refine hasDerivAt_pi.2 fun _ ↦ ?_
      have hd := (((hasDerivAt_pow 3 t).div_const 3).add (hasDerivAt_pow 2 t)).sub
        (hasDerivAt_id' t)
      refine hd.congr_deriv ?_; simp [mu']
    refine ⟨hx_d, hmu_d, ?_, ?_⟩
    · ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rw [PiLp.sub_apply, PiLp.neg_apply, hgradf]
      simp only [x', x, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one, φ', Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, eqConstraintJacobian_apply, hgradh, ψ', mu]
      ring
    · ext j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.mulVec,
        Matrix.transpose_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, eqConstraintJacobian_apply, hgradh, WithLp.ofLp_smul,
        PiLp.single_apply, ↓reduceIte, mul_one]
      simp only [mu', h, ψ, ψ', x, x']
      ring
  have hosc := oscillator_flow hf_cd hh_cd hflow
  have hJ1 : eqConstraintJacobian h (x 1) 0 0 = 2 := by
    simp [x, hgradh, ψ']
  have hf2 : Optimization.hessianMatrix f (x 1) 0 0 = φ'' 1 := by
    simpa [f, x] using hessian_scalar_fin1 hφ1 (hφ2 1)
  have hh2 : Optimization.hessianMatrix (fun y ↦ h y 0) (x 1) 0 0 = ψ'' 1 := by
    simpa [h, x] using hessian_scalar_fin1 hψ1 (hψ2 1)
  have hPhi1 : lagrangianHessianPhi f h (x 1) (mu 1) 0 0 = -4 := by
    rw [lagrangianHessianPhi_def, Matrix.add_apply, Matrix.sum_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
      smul_eq_mul, hf2, hh2]
    norm_num [φ'', ψ'', mu]
  have hXi1 : constraintSecondOrderXi h (x 1) (x' 1) 0 = 2 := by
    rw [constraintSecondOrderXi_apply]
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, x', hh2]
    norm_num [ψ'']
  have hxdd1 : oscillatorXDDot f h (x 1) (x' 1) (mu 1) (mu' 1) = 0 := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [oscillatorXDDot_apply]
    simp only [PiLp.zero_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hPhi1, hJ1, x', mu']
    norm_num
  have hmudd1 : oscillatorMuDDot f h 1 1 (x 1) (x' 1) (mu 1) (mu' 1) 0 = 4 := by
    rw [oscillatorMuDDot_apply]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hxdd1, hJ1, hXi1, x', PiLp.zero_apply]
    norm_num
  exact ⟨f, h, 1, 1, x, x', mu, mu', hf_cd, hh_cd, hflow, hJ1, hPhi1, hXi1, hmudd1,
    (hosc.2.1 1).1, (hosc.2.1 1).2⟩

end Witness

end Papers.arxiv_2406_04558
