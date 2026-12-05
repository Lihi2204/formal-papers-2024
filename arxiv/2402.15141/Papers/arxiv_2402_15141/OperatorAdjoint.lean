module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pipi Hu, "A note on the adjoint method for
   neural ordinary differential equation network", arXiv:2402.15141v1,
   https://arxiv.org/abs/2402.15141v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15141.AdjointProof
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Operator Adjoint Derivation for Continuous Neural ODEs (Subsections 7.1 & 7.2)

This module formalizes Subsections 7.1 and 7.2 (Equations (50)–(72) and Abstract Claim 1) of Pipi
Hu, *"A note on the adjoint method for neural ordinary differential equation network"*
(`arXiv:2402.15141v1`, `main.tex:452-578`):

1. **Subsection 7.1 (`main.tex:456-512`, Equations (50)–(59))**:
   - General operator-constrained optimization $\min_\theta L(z)$ subject to
     $\mathcal{T}(\theta)(z(\theta)) = f(z(\theta), \theta)$ on a real inner product space $H$.
   - Inner-product chain rule
     $\frac{\partial L}{\partial \theta} = \langle \frac{\partial L}{\partial z},
     \frac{\partial z}{\partial \theta} \rangle$ (`hasFDerivAt_loss_inner`, Eq. (51)).
   - Linearized operator constraint
     $(\mathcal{T} - f_z) z_\theta = -\mathcal{T}_\theta z + f_\theta$
     derived from differentiating $\mathcal{T}(\theta) z(\theta) = f(z(\theta), \theta)$
     (`hasDerivAt_operator_apply`, `operator_constraint_deriv_eq`,
     `operator_constraint_linearized_eq`, Eqs. (52)–(53)).
   - Operator adjoint equation $(\mathcal{T}^* - f_z^*) \lambda = L_z$ and simplified loss gradient
     $\langle L_z, z_\theta \rangle = \langle \lambda, -\mathcal{T}_\theta z + f_\theta \rangle$
     for general formal adjoint pairs, self-adjoint Jacobians, and Hilbert-space operator adjoints
     `ContinuousLinearMap.adjoint` (`operator_adjoint_loss_grad_of_lambda`,
     `operator_adjoint_pairing_sub`, `subsection7_1_operator_adjoint_gradient`,
     `subsection7_1_operator_adjoint_gradient_selfAdjoint_fz`,
     `subsection7_1_operator_adjoint_gradient_hilbert`, Eqs. (54)–(59)).
   - Concrete counterexample (`subsection7_1_nonselfadjoint_fz_counterexample`) on
     `EuclideanSpace ℝ (Fin 2)` showing that omitting the adjoint $*$ on a non-self-adjoint
     Jacobian $f_z$ in `main.tex:498-511` yields an incorrect gradient ($0 \ne 1$).

2. **Subsection 7.2 (`main.tex:513-578`, Equations (60)–(72) & Abstract Claim 1)**:
   - Continuous differential constraint operator
     $\bigl(\frac{d}{dt} - f_z\bigr) z_\theta = f_\theta$
     (`diffConstraintOp`, Eqs. (64)–(65)) and formal adjoint differential operator
     $-\frac{d\lambda}{dt} - \lambda \circ_L f_z$ (`diffAdjointOp`, Eqs. (67)–(69)).
   - Single-interval and multi-label piecewise integration by parts across $[t_i, t_{i+1}]$
     (`integral_diffConstraintOp_by_parts`, `sum_integral_diffConstraintOp_by_parts`,
     Eqs. (66)–(68)).
   - Continuous operator-adjoint multi-label gradient theorem
     (`subsection7_2_operator_adjoint_gradient`, `hasFDerivAt_multiLabel_of_operator_adjoint`,
     Eqs. (69)–(72)), sign-duality $\lambda_i(s) = -a_i(s)$ with Section 5
     (`diffAdjointOp_eq_zero_iff_adjointRhs`), and Abstract Claim 1 showing that the loss
     gradient is a quadrature integral rather than an autonomous state-dependent ODE
     (`hasDerivAt_operatorAdjoint_quadrature`).

Subsections 7.3 and 7.4 (discrete shift operators, Remark 1 boundary analysis, and scheme-mismatch
gap equivalence) are formalized in `Papers.arxiv_2402_15141.DiscreteOperatorAdjoint`.

## Main declarations

- `Papers.arxiv_2402_15141.hasFDerivAt_loss_inner`: Eq. (51) inner-product chain rule.
- `Papers.arxiv_2402_15141.operator_constraint_linearized_eq`: Eq. (53) linearized constraint.
- `Papers.arxiv_2402_15141.subsection7_1_operator_adjoint_gradient`: Eqs. (56)–(59) general
  operator adjoint gradient identity.
- `Papers.arxiv_2402_15141.subsection7_1_operator_adjoint_gradient_hilbert`: Hilbert-space
  operator adjoint gradient using `ContinuousLinearMap.adjoint`.
- `Papers.arxiv_2402_15141.subsection7_1_nonselfadjoint_fz_counterexample`: counterexample on
  `EuclideanSpace ℝ (Fin 2)` when $f_z \ne f_z^*$ in `main.tex:498-511`.
- `Papers.arxiv_2402_15141.diffConstraintOp`: differential constraint operator
  $(\frac{d}{dt} - f_z) z_\theta$ (Eq. (65)).
- `Papers.arxiv_2402_15141.diffAdjointOp`: formal adjoint differential operator
  $-\frac{d\lambda}{dt} - \lambda \circ_L f_z$ (Eq. (67)).
- `Papers.arxiv_2402_15141.subsection7_2_operator_adjoint_gradient`: Eq. (70) continuous
  operator-adjoint multi-label loss gradient.

## Source correspondence

- Subsection 7.1 (`main.tex:456-512`, Eqs. (50)–(59)) ↔ `hasFDerivAt_loss_inner`,
  `operator_constraint_linearized_eq`, `subsection7_1_operator_adjoint_gradient`,
  `subsection7_1_operator_adjoint_gradient_hilbert`,
  `subsection7_1_nonselfadjoint_fz_counterexample`
- Subsection 7.2 (`main.tex:513-578`, Eqs. (60)–(72)) & Abstract Claim 1 (`main.tex:50, 68`) ↔
  `diffConstraintOp`, `diffAdjointOp`, `subsection7_2_operator_adjoint_gradient`,
  `hasFDerivAt_multiLabel_of_operator_adjoint`, `hasDerivAt_operatorAdjoint_quadrature`

## Formalization Notes

See `README.md#formalization-notes` Item 2 for the Subsection 7.1 Eqs. (56)–(59)
(`main.tex:498-511`) discrepancy,
counterexample, and adjoint-Jacobian repair.
-/

public section

namespace Papers.arxiv_2402_15141

open MeasureTheory Set Filter Topology intervalIntegral
open scoped RealInnerProductSpace

/-! ## Subsection 7.1: General Operator Adjoint Derivation (`main.tex:456-512`) -/

section Subsection7_1

variable {H Θ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **Equation (51)** (`main.tex:472-474`): Inner-product chain rule representation of the loss
gradient $\frac{\partial L}{\partial \theta} = \langle \frac{\partial L}{\partial z},
\frac{\partial z}{\partial \theta} \rangle$ on a real inner product space $H$. -/
theorem hasFDerivAt_loss_inner {L : H → ℝ} {z : Θ → H} {Lz : H} {zθ : Θ →L[ℝ] H}
    {θ_star : Θ}
    (hL : HasFDerivAt L (innerSL ℝ Lz) (z θ_star))
    (hz : HasFDerivAt z zθ θ_star) :
    HasFDerivAt (fun θ ↦ L (z θ)) ((innerSL ℝ Lz).comp zθ) θ_star :=
  hL.comp θ_star hz

/-- Evaluating the composed inner-product Fréchet derivative of Equation (51) along a parameter
perturbation direction $\zeta \in \Theta$ gives
$\langle L_z, z_\theta \zeta \rangle_{\mathbb{R}}$. -/
@[simp]
theorem loss_inner_directional (Lz : H) (zθ : Θ →L[ℝ] H) (ζ : Θ) :
    ((innerSL ℝ Lz).comp zθ) ζ = ⟪Lz, zθ ζ⟫ := by
  rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Product rule for differentiating the parameter-dependent linear operator application
$\varepsilon \mapsto \mathcal{T}(\varepsilon)(z(\varepsilon))$ at $\varepsilon = 0$
(`main.tex:477-480`, Equation (52)):
$\frac{d}{d\varepsilon}\big|_{\varepsilon=0} \mathcal{T}(\varepsilon)(z(\varepsilon)) =
\mathcal{T}_\theta(z(0)) + \mathcal{T}(0)(z_\theta)$. -/
theorem hasDerivAt_operator_apply {T : ℝ → H →L[ℝ] H} {z : ℝ → H}
    {Tθ : H →L[ℝ] H} {zθ : H}
    (hT : HasDerivAt T Tθ 0) (hz : HasDerivAt z zθ 0) :
    HasDerivAt (fun ε : ℝ ↦ T ε (z ε)) (Tθ (z 0) + T 0 zθ) 0 :=
  hT.clm_apply hz

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (52)** (`main.tex:477-480`): Differentiating the operator constraint
$\mathcal{T}(\varepsilon)(z(\varepsilon)) = f(z(\varepsilon), \varepsilon)$ with respect to the
parameter perturbation $\varepsilon$ at $\varepsilon = 0$ yields
$\mathcal{T}_\theta z_0 + \mathcal{T}_0 z_\theta = f_z z_\theta + f_\theta$. -/
theorem operator_constraint_deriv_eq {T : ℝ → H →L[ℝ] H} {z : ℝ → H} {f : H → ℝ → H}
    {T₀ Tθ fz : H →L[ℝ] H} {z₀ zθ fθ : H}
    (hconstraint : ∀ ε : ℝ, T ε (z ε) = f (z ε) ε)
    (hlhs : HasDerivAt (fun ε : ℝ ↦ T ε (z ε)) (Tθ z₀ + T₀ zθ) 0)
    (hrhs : HasDerivAt (fun ε : ℝ ↦ f (z ε) ε) (fz zθ + fθ) 0) :
    Tθ z₀ + T₀ zθ = fz zθ + fθ := by
  have hlhs' : HasDerivAt (fun ε : ℝ ↦ f (z ε) ε) (Tθ z₀ + T₀ zθ) 0 := by
    simpa only [← hconstraint] using hlhs
  exact hlhs'.unique hrhs

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (53)** (`main.tex:481-484`): Rearranging Equation (52) isolates the sensitivity
$z_\theta$ under the linearized constraint operator $\mathcal{T}_0 - f_z$:
$(\mathcal{T}_0 - f_z) z_\theta = -\mathcal{T}_\theta z_0 + f_\theta$. -/
theorem operator_constraint_linearized_eq {T₀ Tθ fz : H →L[ℝ] H} {z₀ zθ fθ : H}
    (hderiv : Tθ z₀ + T₀ zθ = fz zθ + fθ) :
    (T₀ - fz) zθ = -Tθ z₀ + fθ := by
  rw [sub_apply, sub_eq_iff_eq_add]
  have h1 : T₀ zθ = fz zθ + fθ - Tθ z₀ := eq_sub_of_add_eq' hderiv
  rw [h1]
  abel

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equations (54)–(55)** (`\label{eq.lambda}`, `main.tex:486-494`): If an adjoint variable
$\lambda \in H$ satisfies $\langle L_z, z_\theta \rangle =
\langle \lambda, (\mathcal{T}_0 - f_z) z_\theta \rangle$ and $z_\theta$ satisfies the linearized
operator constraint $(\mathcal{T}_0 - f_z) z_\theta = -\mathcal{T}_\theta z_0 + f_\theta$, then
the loss gradient simplifies to
$\langle L_z, z_\theta \rangle = \langle \lambda, -\mathcal{T}_\theta z_0 + f_\theta \rangle$. -/
theorem operator_adjoint_loss_grad_of_lambda {T₀ Tθ fz : H →L[ℝ] H}
    {Lz lam z₀ zθ fθ : H}
    (hlam : ⟪Lz, zθ⟫ = ⟪lam, (T₀ - fz) zθ⟫)
    (hlin : (T₀ - fz) zθ = -Tθ z₀ + fθ) :
    ⟪Lz, zθ⟫ = ⟪lam, -Tθ z₀ + fθ⟫ := by
  rw [hlam, hlin]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (56)** (`\label{eq.adjoint}`, `main.tex:498-501`): Given adjoint operators
$\mathcal{T}^*$ and $f_z^*$ satisfying $\langle \lambda, \mathcal{T}_0 v \rangle =
\langle \mathcal{T}^* \lambda, v \rangle$ and $\langle \lambda, f_z v \rangle =
\langle f_z^* \lambda, v \rangle$, the pairing with $(\mathcal{T}_0 - f_z) z_\theta$ transfers to
$\langle (\mathcal{T}^* - f_z^*) \lambda, z_\theta \rangle$. -/
theorem operator_adjoint_pairing_sub {T₀ T_adj fz fz_adj : H →L[ℝ] H}
    {lam zθ : H}
    (hT_adj : ∀ v : H, ⟪lam, T₀ v⟫ = ⟪T_adj lam, v⟫)
    (hfz_adj : ∀ v : H, ⟪lam, fz v⟫ = ⟪fz_adj lam, v⟫) :
    ⟪lam, (T₀ - fz) zθ⟫ = ⟪(T_adj - fz_adj) lam, zθ⟫ := by
  rw [sub_apply, inner_sub_right, hT_adj zθ, hfz_adj zθ,
    sub_apply, inner_sub_left]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equations (56)–(59)** (`\label{eq.adjoint}`, `main.tex:498-511`):
When $\lambda \in H$ solves the operator adjoint equation
$(\mathcal{T}^* - f_z^*) \lambda = L_z$ (Equation (57)) and $z_\theta$ solves the linearized
constraint $(\mathcal{T}_0 - f_z) z_\theta = -\mathcal{T}_\theta z_0 + f_\theta$ (Equation (53)),
$\lambda$ satisfies Equation (54) and the loss gradient equals
$\langle L_z, z_\theta \rangle = \langle \lambda, -\mathcal{T}_\theta z_0 + f_\theta \rangle$
(Equations (58)–(59)). -/
theorem subsection7_1_operator_adjoint_gradient {T₀ T_adj Tθ fz fz_adj : H →L[ℝ] H}
    {Lz lam z₀ zθ fθ : H}
    (hT_adj : ∀ v : H, ⟪lam, T₀ v⟫ = ⟪T_adj lam, v⟫)
    (hfz_adj : ∀ v : H, ⟪lam, fz v⟫ = ⟪fz_adj lam, v⟫)
    (hal : (T_adj - fz_adj) lam = Lz)
    (hlin : (T₀ - fz) zθ = -Tθ z₀ + fθ) :
    ⟪Lz, zθ⟫ = ⟪lam, (T₀ - fz) zθ⟫ ∧ ⟪Lz, zθ⟫ = ⟪lam, -Tθ z₀ + fθ⟫ := by
  have h52 : ⟪Lz, zθ⟫ = ⟪lam, (T₀ - fz) zθ⟫ := by
    rw [operator_adjoint_pairing_sub hT_adj hfz_adj, hal]
  exact ⟨h52, operator_adjoint_loss_grad_of_lambda h52 hlin⟩

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Self-adjoint Jacobian specialization of **Equations (56)–(59)** (`main.tex:498-511`):
when $f_z$ is self-adjoint with respect to $\langle \cdot, \cdot \rangle$ (so $f_z^* = f_z$,
matching the literal notation $(\mathcal{T}^* - \frac{\partial f}{\partial z})\lambda =
\frac{\partial L}{\partial z}$ in Equations (56)–(59)), any solution $\lambda$ of
$(\mathcal{T}^* - f_z)\lambda = L_z$ satisfies
$\langle L_z, z_\theta \rangle = \langle \lambda, -\mathcal{T}_\theta z_0 + f_\theta \rangle$. -/
theorem subsection7_1_operator_adjoint_gradient_selfAdjoint_fz {T₀ T_adj Tθ fz : H →L[ℝ] H}
    {Lz lam z₀ zθ fθ : H}
    (hT_adj : ∀ v : H, ⟪lam, T₀ v⟫ = ⟪T_adj lam, v⟫)
    (hfz_symm : ∀ v : H, ⟪lam, fz v⟫ = ⟪fz lam, v⟫)
    (hal : (T_adj - fz) lam = Lz)
    (hlin : (T₀ - fz) zθ = -Tθ z₀ + fθ) :
    ⟪Lz, zθ⟫ = ⟪lam, -Tθ z₀ + fθ⟫ :=
  (subsection7_1_operator_adjoint_gradient hT_adj hfz_symm hal hlin).2

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Hilbert-space specialization of **Equations (56)–(59)** (`main.tex:498-511`) using Mathlib's
canonical Hilbert adjoint `ContinuousLinearMap.adjoint`: on a complete real inner product space $H$,
if $(\mathcal{T}_0^\dagger - f_z^\dagger)\lambda = L_z$ and
$(\mathcal{T}_0 - f_z) z_\theta = -\mathcal{T}_\theta z_0 + f_\theta$, then
$\langle L_z, z_\theta \rangle = \langle \lambda, -\mathcal{T}_\theta z_0 + f_\theta \rangle$. -/
theorem subsection7_1_operator_adjoint_gradient_hilbert [CompleteSpace H]
    {T₀ Tθ fz : H →L[ℝ] H} {Lz lam z₀ zθ fθ : H}
    (hal : (T₀.adjoint - fz.adjoint) lam = Lz)
    (hlin : (T₀ - fz) zθ = -Tθ z₀ + fθ) :
    ⟪Lz, zθ⟫ = ⟪lam, -Tθ z₀ + fθ⟫ := by
  refine (subsection7_1_operator_adjoint_gradient
    (T_adj := T₀.adjoint) (fz_adj := fz.adjoint)
    (fun v ↦ ?_) (fun v ↦ ?_) hal hlin).2
  · exact (ContinuousLinearMap.adjoint_inner_left T₀ v lam).symm
  · exact (ContinuousLinearMap.adjoint_inner_left fz v lam).symm

/-- **Errata Counterexample for Subsection 7.1 (`main.tex:498-511`, Equations (56)–(59))**:
The literal equations $(\mathcal{T}^* - \frac{\partial f}{\partial z})\lambda =
\frac{\partial L}{\partial z}$ in `main.tex:498-511` omit the adjoint on the state Jacobian
$\frac{\partial f}{\partial z}$ and fail when $f_z$ is not self-adjoint.
On $H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $\mathcal{T}_0 = I$, $\mathcal{T}_\theta =
0$, non-symmetric Jacobian $f_z(x_0, x_1) = (x_1, 0)$, sensitivity $z_\theta = (1, 1)$,
forcing $f_\theta = (I - f_z) z_\theta = (0, 1)$, and loss gradient $L_z = (1, 0)$:
1. The true directional loss gradient is $\langle L_z, z_\theta \rangle = 1$.
2. The literal equation $(I - f_z)\lambda_{\mathrm{lit}} = L_z$ has solution
   $\lambda_{\mathrm{lit}} = (1, 0)$, giving $\langle \lambda_{\mathrm{lit}}, f_\theta \rangle =
   0 \ne 1$.
3. The repaired Hilbert-adjoint equation $(I - f_z^*)\lambda^* = L_z$ has solution
   $\lambda^* = (1, 1)$, giving $\langle \lambda^*, f_\theta \rangle = 1 =
   \langle L_z, z_\theta \rangle$. -/
theorem subsection7_1_nonselfadjoint_fz_counterexample :
    ∃ (T₀ Tθ fz : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Lz z₀ zθ fθ lam_lit lam_adj : EuclideanSpace ℝ (Fin 2)),
      (T₀ - fz) zθ = -Tθ z₀ + fθ ∧
      (T₀.adjoint - fz) lam_lit = Lz ∧
      (T₀.adjoint - fz.adjoint) lam_adj = Lz ∧
      ⟪Lz, zθ⟫ = 1 ∧
      ⟪lam_lit, -Tθ z₀ + fθ⟫ = 0 ∧
      ⟪lam_lit, -Tθ z₀ + fθ⟫ ≠ ⟪Lz, zθ⟫ ∧
      ⟪lam_adj, -Tθ z₀ + fθ⟫ = ⟪Lz, zθ⟫ := by
  let fz_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by
        ext i; fin_cases i <;> simp }
  let fz : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fz_lin.toContinuousLinearMap
  let T₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let Tθ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  let Lz : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let zθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let fθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let lam_lit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let lam_adj : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hfz_adj : ∀ x : EuclideanSpace ℝ (Fin 2),
      fz.adjoint x = WithLp.toLp 2 ![0, x.ofLp 0] := by
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [fz, fz_lin, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hT₀_adj : T₀.adjoint = T₀ := ContinuousLinearMap.adjoint_id
  have hlin : (T₀ - fz) zθ = -Tθ z₀ + fθ := by
    ext i; fin_cases i <;> simp [T₀, Tθ, fz, fz_lin, zθ, fθ]
  have hlit_eq : (T₀.adjoint - fz) lam_lit = Lz := by
    rw [hT₀_adj]
    ext i; fin_cases i <;> simp [T₀, fz, fz_lin, lam_lit, Lz]
  have hadj_eq : (T₀.adjoint - fz.adjoint) lam_adj = Lz := by
    rw [hT₀_adj]
    ext i
    simp only [sub_apply, hfz_adj]
    fin_cases i <;> simp [T₀, lam_adj, Lz]
  have htrue : ⟪Lz, zθ⟫ = 1 := by
    simp [Lz, zθ, PiLp.inner_apply, Fin.sum_univ_two]
  have hlit_val : ⟪lam_lit, -Tθ z₀ + fθ⟫ = 0 := by
    simp [lam_lit, Tθ, fθ, PiLp.inner_apply, Fin.sum_univ_two]
  have hadj_val : ⟪lam_adj, -Tθ z₀ + fθ⟫ = ⟪Lz, zθ⟫ :=
    (subsection7_1_operator_adjoint_gradient_hilbert hadj_eq hlin).symm
  refine ⟨T₀, Tθ, fz, Lz, z₀, zθ, fθ, lam_lit, lam_adj,
    hlin, hlit_eq, hadj_eq, htrue, hlit_val, ?_, hadj_val⟩
  rw [hlit_val, htrue]
  norm_num

end Subsection7_1

/-! ## Subsection 7.2: Continuous Differential Operator Adjoint (`main.tex:513-578`) -/

section Subsection7_2

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **Equation (61)** (`main.tex:533-534`): Multi-label loss chain rule
$\frac{\partial L}{\partial \theta} = \sum_{i=1}^N \frac{\partial L}{\partial z(t_i)}
\frac{\partial z(t_i)}{\partial \theta}$ for a multi-point loss functional
$\theta \mapsto L(z(\theta, t_1), \dots, z(\theta, t_N))$. -/
theorem subsection7_2_multiLabel_chain_rule {N : ℕ} {L : (Fin N → Z) → ℝ}
    {t : Fin (N + 1) → ℝ} {Lz : Fin N → Z →L[ℝ] ℝ} {z : Θ → ℝ → Z}
    {zθ : ℝ → Θ →L[ℝ] Z} {θ_star : Θ}
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star) :
    HasFDerivAt (fun θ ↦ L (fun i : Fin N ↦ z θ (t i.succ)))
      (∑ i : Fin N, (Lz i).comp (zθ (t i.succ))) θ_star := by
  have hpi : HasFDerivAt (fun θ (i : Fin N) ↦ z θ (t i.succ))
      (ContinuousLinearMap.pi fun i : Fin N ↦ zθ (t i.succ)) θ_star :=
    hasFDerivAt_pi.mpr hz
  have hcomp := hL.comp θ_star hpi
  refine hcomp.congr_fderiv ?_
  ext ζ
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (65)** (`main.tex:540-546`): Linearized differential constraint operator
$\bigl(\frac{d}{dt} - f_z(t)\bigr) z_\theta(t) = \dot{z}_\theta(t) - f_z(t) z_\theta(t)$ for a
continuous neural ODE sensitivity trajectory $z_\theta$. -/
def diffConstraintOp (fz : ℝ → Z →L[ℝ] Z) (zθ' zθ : ℝ → Z) (t : ℝ) : Z :=
  zθ' t - fz t (zθ t)

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem diffConstraintOp_apply (fz : ℝ → Z →L[ℝ] Z) (zθ' zθ : ℝ → Z) (t : ℝ) :
    diffConstraintOp fz zθ' zθ t = zθ' t - fz t (zθ t) := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem diffConstraintOp_def (fz : ℝ → Z →L[ℝ] Z) (zθ' zθ : ℝ → Z) (t : ℝ) :
    diffConstraintOp fz zθ' zθ t = zθ' t - fz t (zθ t) := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Equivalence between **Equation (64)** ($\frac{dz_\theta}{dt} - f_z z_\theta - f_\theta = 0$)
and **Equation (65)** ($\bigl(\frac{d}{dt} - f_z\bigr) z_\theta = f_\theta$, `main.tex:540-546`). -/
theorem diffConstraintOp_eq_iff (fz : ℝ → Z →L[ℝ] Z) (zθ' zθ fθ : ℝ → Z) (t : ℝ) :
    zθ' t - fz t (zθ t) - fθ t = 0 ↔ diffConstraintOp fz zθ' zθ t = fθ t :=
  sub_eq_zero

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equations (67)–(69)** (`main.tex:554-563, 577`): Formal adjoint differential operator
$\bigl(-\frac{d}{dt} - f_z^*\bigr)\lambda(t) = -\dot{\lambda}(t) - \lambda(t) \circ_L f_z(t)$
acting on a covector trajectory $\lambda : \mathbb{R} \to Z \toL[\mathbb{R}] \mathbb{R}$,
corresponding to $\mathcal{T}^* = -\frac{d}{dt}$ for $\mathcal{T} = \frac{d}{dt}$. -/
def diffAdjointOp (fz : ℝ → Z →L[ℝ] Z) (lam' lam : ℝ → Z →L[ℝ] ℝ) (t : ℝ) : Z →L[ℝ] ℝ :=
  -lam' t - lam t ∘L fz t

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem diffAdjointOp_apply (fz : ℝ → Z →L[ℝ] Z) (lam' lam : ℝ → Z →L[ℝ] ℝ) (t : ℝ) (v : Z) :
    diffAdjointOp fz lam' lam t v = -lam' t v - lam t (fz t v) := by
  rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem diffAdjointOp_def (fz : ℝ → Z →L[ℝ] Z) (lam' lam : ℝ → Z →L[ℝ] ℝ) (t : ℝ) :
    diffAdjointOp fz lam' lam t = -lam' t - lam t ∘L fz t := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Sign duality between Subsection 7.2 ($\lambda$) and Section 2/5 ($a$)**:
$\bigl(-\frac{d}{dt} - f_z^*\bigr)\lambda(t) = 0$ (Equation (72),
$-\dot{\lambda}(t) = \lambda(t) \circ_L f_z(t)$) holds if and only if
$\dot{\lambda}(t) = \mathrm{adjointRhs}\ f_z\ \lambda\ t = -(\lambda(t) \circ_L f_z(t))$, so
$\lambda(t)$ and $a(t) = -\lambda(t)$ satisfy identical homogeneous backward dynamics with opposite
terminal jump sign (`main.tex:96, 381, 575`). -/
theorem diffAdjointOp_eq_zero_iff_adjointRhs (fz : ℝ → Z →L[ℝ] Z)
    (lam' lam : ℝ → Z →L[ℝ] ℝ) (t : ℝ) :
    diffAdjointOp fz lam' lam t = 0 ↔ lam' t = adjointRhs fz lam t := by
  rw [diffAdjointOp_def, adjointRhs_def, sub_eq_zero]
  exact ⟨fun h ↦ neg_eq_iff_eq_neg.mp h, fun h ↦ neg_eq_iff_eq_neg.mpr h⟩

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (67)** (`main.tex:554-555`): Integration by parts of the differential constraint
pairing $\int_{t_0}^{t_N} \lambda(t)\bigl(\frac{d}{dt} - f_z(t)\bigr)z_\theta(t)\,dt$ with
explicit boundary evaluations $\lambda(t)\frac{\partial z}{\partial \theta}\big|_{t_0}^{t_N}$. -/
theorem integral_diffConstraintOp_by_parts_with_boundary {fz : ℝ → Z →L[ℝ] Z}
    {lam lam' : ℝ → Z →L[ℝ] ℝ} {zθ zθ' : ℝ → Z} {t₀ tN : ℝ}
    (hlam : ∀ t ∈ uIcc t₀ tN, HasDerivAt lam (lam' t) t)
    (hzθ : ∀ t ∈ uIcc t₀ tN, HasDerivAt zθ (zθ' t) t)
    (hilam' : IntervalIntegrable (fun t ↦ lam' t (zθ t)) volume t₀ tN)
    (hizθ' : IntervalIntegrable (fun t ↦ lam t (zθ' t)) volume t₀ tN)
    (hifz : IntervalIntegrable (fun t ↦ lam t (fz t (zθ t))) volume t₀ tN) :
    ∫ t in t₀..tN, lam t (diffConstraintOp fz zθ' zθ t) =
      lam tN (zθ tN) - lam t₀ (zθ t₀) +
        ∫ t in t₀..tN, diffAdjointOp fz lam' lam t (zθ t) := by
  have hsub : (fun t ↦ lam t (diffConstraintOp fz zθ' zθ t)) =
      (fun t ↦ lam t (zθ' t) - lam t (fz t (zθ t))) := by
    ext t; exact map_sub (lam t) _ _
  have hadj : (∫ t in t₀..tN, diffAdjointOp fz lam' lam t (zθ t)) =
      -(∫ t in t₀..tN, lam' t (zθ t)) - ∫ t in t₀..tN, lam t (fz t (zθ t)) := by
    have hfun : (fun t ↦ diffAdjointOp fz lam' lam t (zθ t)) =
        (fun t ↦ -(lam' t (zθ t)) - lam t (fz t (zθ t))) := by
      ext t; rfl
    have hilam_neg : IntervalIntegrable (fun t ↦ -(lam' t (zθ t))) volume t₀ tN := hilam'.neg
    rw [hfun, integral_sub hilam_neg hifz, intervalIntegral.integral_neg]
  rw [hsub, integral_sub hizθ' hifz,
    integral_clm_deriv_by_parts hlam hzθ hilam' hizθ', hadj]
  ring

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (68)** (`main.tex:556-558`): Single-interval operator-adjoint integration by parts
when the initial state sensitivity vanishes ($z_\theta(t_0) = 0$) and the terminal adjoint variable
vanishes ($\lambda(t_N) = 0$). -/
theorem integral_diffConstraintOp_by_parts {fz : ℝ → Z →L[ℝ] Z}
    {lam lam' : ℝ → Z →L[ℝ] ℝ} {zθ zθ' : ℝ → Z} {t₀ tN : ℝ}
    (hlam : ∀ t ∈ uIcc t₀ tN, HasDerivAt lam (lam' t) t)
    (hzθ : ∀ t ∈ uIcc t₀ tN, HasDerivAt zθ (zθ' t) t)
    (hzθ₀ : zθ t₀ = 0)
    (hlamN : lam tN = 0)
    (hilam' : IntervalIntegrable (fun t ↦ lam' t (zθ t)) volume t₀ tN)
    (hizθ' : IntervalIntegrable (fun t ↦ lam t (zθ' t)) volume t₀ tN)
    (hifz : IntervalIntegrable (fun t ↦ lam t (fz t (zθ t))) volume t₀ tN) :
    ∫ t in t₀..tN, lam t (diffConstraintOp fz zθ' zθ t) =
      ∫ t in t₀..tN, diffAdjointOp fz lam' lam t (zθ t) := by
  rw [integral_diffConstraintOp_by_parts_with_boundary hlam hzθ hilam' hizθ' hifz,
    hzθ₀, hlamN, map_zero, zero_apply, sub_zero, zero_add]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Right-limit value $\lambda^+(t_{i+1})$ of the piecewise continuous operator-adjoint variable
$\lambda$ at checkpoint $t_{i+1}$ (`main.tex:572-577`): equals $\lambda_{i+1}(t_{i+1})$ at interior
checkpoints $i + 1 < N$ and $0$ at the final horizon $t_N$ ($\lambda(t_N^+) = 0$). -/
def operatorAdjointAfter {N : ℕ} (lam : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ)
    (i : Fin N) : Z →L[ℝ] ℝ :=
  if h : i.val + 1 < N then lam ⟨i.val + 1, h⟩ (t i.succ) else 0

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
@[simp]
theorem operatorAdjointAfter_apply {N : ℕ} (lam : Fin N → ℝ → Z →L[ℝ] ℝ)
    (t : Fin (N + 1) → ℝ) (i : Fin N) (v : Z) :
    operatorAdjointAfter lam t i v =
      if h : i.val + 1 < N then lam ⟨i.val + 1, h⟩ (t i.succ) v else 0 := by
  unfold operatorAdjointAfter
  split_ifs <;> rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
theorem operatorAdjointAfter_def {N : ℕ} (lam : Fin N → ℝ → Z →L[ℝ] ℝ)
    (t : Fin (N + 1) → ℝ) (i : Fin N) :
    operatorAdjointAfter lam t i =
      if h : i.val + 1 < N then lam ⟨i.val + 1, h⟩ (t i.succ) else 0 := by rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- Telescoping boundary sum across the $N$ subintervals $[t_i, t_{i+1}]$ when $z_\theta(t_0) = 0$:
$\sum_{i=0}^{N-1} \bigl(\lambda_i(t_{i+1}) z_\theta(t_{i+1}) - \lambda_i(t_i) z_\theta(t_i)\bigr)
= \sum_{i=0}^{N-1} \bigl(\lambda_i(t_{i+1}) - \lambda^+(t_{i+1})\bigr) z_\theta(t_{i+1})$. -/
theorem sum_operatorAdjoint_boundary_telescope {N : ℕ} (lam : Fin N → ℝ → Z →L[ℝ] ℝ)
    (t : Fin (N + 1) → ℝ) (zθ : ℝ → Z) (hzθ₀ : zθ (t 0) = 0) :
    (∑ i : Fin N, (lam i (t i.succ) (zθ (t i.succ)) -
        lam i (t i.castSucc) (zθ (t i.castSucc)))) =
      ∑ i : Fin N, (lam i (t i.succ) - operatorAdjointAfter lam t i) (zθ (t i.succ)) := by
  simp only [sub_apply, Finset.sum_sub_distrib]
  congr 1
  cases N with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hfirst : lam 0 (t (0 : Fin (m + 1)).castSucc) (zθ (t (0 : Fin (m + 1)).castSucc)) = 0 := by
      change lam 0 (t 0) (zθ (t 0)) = 0
      rw [hzθ₀, map_zero]
    have hlast : operatorAdjointAfter lam t (Fin.last m) (zθ (t (Fin.last m).succ)) = 0 := by
      simp [operatorAdjointAfter_apply]
    rw [hfirst, zero_add, hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : (j.castSucc : Fin (m + 1)).val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    simp only [operatorAdjointAfter_apply, hlt, ↓reduceDIte]
    rfl

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equations (67)–(68) on a multi-label grid** (`main.tex:553-558, 574-577`):
Piecewise integration by parts of $\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} \lambda_i(s)
\bigl(\frac{d}{ds} - f_z(s)\bigr)z_\theta(s)\,ds$ with $z_\theta(t_0) = 0$ and
$\lambda^+(t_N) = 0$. -/
theorem sum_integral_diffConstraintOp_by_parts {N : ℕ} {fz : ℝ → Z →L[ℝ] Z}
    {lam lam' : Fin N → ℝ → Z →L[ℝ] ℝ} {zθ zθ' : ℝ → Z} {t : Fin (N + 1) → ℝ}
    (hlam : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (lam i) (lam' i s) s)
    (hzθ : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt zθ (zθ' s) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hilam' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam' i s (zθ s))
      volume (t i.castSucc) (t i.succ))
    (hizθ' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s (zθ' s))
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s (fz s (zθ s)))
      volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        lam i s (diffConstraintOp fz zθ' zθ s)) =
      (∑ i : Fin N, (lam i (t i.succ) - operatorAdjointAfter lam t i) (zθ (t i.succ))) +
        ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
          diffAdjointOp fz (lam' i) (lam i) s (zθ s) := by
  have hterm : ∀ i : Fin N,
      (∫ s in t i.castSucc..t i.succ, lam i s (diffConstraintOp fz zθ' zθ s)) =
        (lam i (t i.succ) (zθ (t i.succ)) - lam i (t i.castSucc) (zθ (t i.castSucc))) +
          ∫ s in t i.castSucc..t i.succ, diffAdjointOp fz (lam' i) (lam i) s (zθ s) :=
    fun i ↦ integral_diffConstraintOp_by_parts_with_boundary
      (hlam i) (hzθ i) (hilam' i) (hizθ' i) (hifz i)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, sum_operatorAdjoint_boundary_telescope lam t zθ hzθ₀]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equations (69)–(72)** (`main.tex:560-578`): When the operator-adjoint variable $\lambda_i$
solves $-\dot{\lambda}_i(s) = \lambda_i(s) \circ_L f_z(s)$
(`diffAdjointOp fz (lam' i) (lam i) s = 0`, Equation (72)) on each interval $[t_i, t_{i+1}]$ with
jump condition $\lambda_i(t_{i+1}) = \lambda^+(t_{i+1}) + L_{z(t_{i+1})}$ (`main.tex:577`), and
$z_\theta$ solves $(\frac{d}{ds} - f_z(s))z_\theta(s) = f_\theta(s)$ with $z_\theta(t_0) = 0$, the
multi-label loss derivative equals
$\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} \lambda_i(s) f_\theta(s)\,ds$ (Equation (70)). -/
theorem subsection7_2_operator_adjoint_gradient {N : ℕ} {fz : ℝ → Z →L[ℝ] Z}
    {Lz : Fin N → Z →L[ℝ] ℝ} {lam lam' : Fin N → ℝ → Z →L[ℝ] ℝ}
    {zθ zθ' fθ : ℝ → Z} {t : Fin (N + 1) → ℝ}
    (hlam : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (lam i) (lam' i s) s)
    (hzθ : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt zθ (zθ' s) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hconstraint : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      diffConstraintOp fz zθ' zθ s = fθ s)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      diffAdjointOp fz (lam' i) (lam i) s = 0)
    (hadj_jump : ∀ i : Fin N, lam i (t i.succ) = operatorAdjointAfter lam t i + Lz i)
    (hilam' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam' i s (zθ s))
      volume (t i.castSucc) (t i.succ))
    (hizθ' : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s (zθ' s))
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s (fz s (zθ s)))
      volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin N, Lz i (zθ (t i.succ))) =
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, lam i s (fθ s) := by
  have hparts := sum_integral_diffConstraintOp_by_parts hlam hzθ hzθ₀ hilam' hizθ' hifz
  have hlhs : (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        lam i s (diffConstraintOp fz zθ' zθ s)) =
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, lam i s (fθ s) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_congr fun s hs ↦ by rw [hconstraint i s hs]
  have hode_zero : (∑ i : Fin N, ∫ s in t i.castSucc..t i.succ,
        diffAdjointOp fz (lam' i) (lam i) s (zθ s)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : (∫ s in t i.castSucc..t i.succ,
        diffAdjointOp fz (lam' i) (lam i) s (zθ s)) = ∫ _ in t i.castSucc..t i.succ, (0 : ℝ) :=
      integral_congr fun s hs ↦ by rw [hadj_ode i s hs, zero_apply]
    rw [h0, intervalIntegral.integral_zero]
  have hjump : (∑ i : Fin N, (lam i (t i.succ) - operatorAdjointAfter lam t i) (zθ (t i.succ))) =
      ∑ i : Fin N, Lz i (zθ (t i.succ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hadj_jump i, add_sub_cancel_left]
  rw [hlhs, hode_zero, add_zero, hjump] at hparts
  exact hparts.symm

/-- Operator-adjoint integrated gradient functional
$\sum_{i=0}^{N-1} \int_{t_i}^{t_{i+1}} \lambda_i(s) \circ_L f_\theta(s)\,ds \in
\Theta \toL[\mathbb{R}] \mathbb{R}$ (`main.tex:565-567`, Equation (70)). -/
noncomputable def operatorAdjointGradCLM {N : ℕ} (fθ : ℝ → Θ →L[ℝ] Z)
    (lam : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) : Θ →L[ℝ] ℝ :=
  ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, lam i s ∘L fθ s

theorem operatorAdjointGradCLM_def {N : ℕ} (fθ : ℝ → Θ →L[ℝ] Z)
    (lam : Fin N → ℝ → Z →L[ℝ] ℝ) (t : Fin (N + 1) → ℝ) :
    operatorAdjointGradCLM fθ lam t =
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, lam i s ∘L fθ s := by rfl

@[simp]
theorem operatorAdjointGradCLM_apply {N : ℕ} {fθ : ℝ → Θ →L[ℝ] Z}
    {lam : Fin N → ℝ → Z →L[ℝ] ℝ} {t : Fin (N + 1) → ℝ}
    (hint : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ))
    (ζ : Θ) :
    operatorAdjointGradCLM fθ lam t ζ =
      ∑ i : Fin N, ∫ s in t i.castSucc..t i.succ, lam i s (fθ s ζ) := by
  simp only [operatorAdjointGradCLM_def, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (hint i) ζ]
  rfl

/-- Fréchet derivative form of **Equations (70)–(72)** (`main.tex:565-577`):
For a multi-label loss $\theta \mapsto L(z(\theta, t_1), \dots, z(\theta, t_N))$, if $\lambda$
satisfies the backward operator-adjoint ODE and jump condition (Equations (71)–(72)) and the
parameter sensitivity $z_\theta$ satisfies the linearized ODE
$\dot{z}_\theta(s) = f_z(s) \circ_L z_\theta(s) + f_\theta(s)$ with $z_\theta(t_0) = 0$, then the
Fréchet derivative of the multi-label loss is `operatorAdjointGradCLM fθ lam t`. -/
theorem hasFDerivAt_multiLabel_of_operator_adjoint {N : ℕ} {L : (Fin N → Z) → ℝ}
    {t : Fin (N + 1) → ℝ} {Lz : Fin N → Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z}
    {fθ : ℝ → Θ →L[ℝ] Z} {lam lam' : Fin N → ℝ → Z →L[ℝ] ℝ}
    {z : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z} {θ_star : Θ}
    (hL : HasFDerivAt L (∑ i : Fin N, (Lz i).comp (ContinuousLinearMap.proj i))
      (fun i : Fin N ↦ z θ_star (t i.succ)))
    (hz : ∀ i : Fin N, HasFDerivAt (fun θ ↦ z θ (t i.succ)) (zθ (t i.succ)) θ_star)
    (hlam : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (lam i) (lam' i s) s)
    (hzθ_deriv : ∀ ζ : Θ, ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      HasDerivAt (fun r ↦ zθ r ζ) (z'θ s ζ) s)
    (hzθ₀ : zθ (t 0) = 0)
    (hvar : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      z'θ s = fz s ∘L zθ s + fθ s)
    (hadj_ode : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      diffAdjointOp fz (lam' i) (lam i) s = 0)
    (hadj_jump : ∀ i : Fin N, lam i (t i.succ) = operatorAdjointAfter lam t i + Lz i)
    (hilam' : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam' i s (zθ s ζ))
      volume (t i.castSucc) (t i.succ))
    (hizθ' : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s (z'θ s ζ))
      volume (t i.castSucc) (t i.succ))
    (hifz : ∀ ζ : Θ, ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s (fz s (zθ s ζ)))
      volume (t i.castSucc) (t i.succ))
    (hifθ : ∀ i : Fin N, IntervalIntegrable (fun s ↦ lam i s ∘L fθ s)
      volume (t i.castSucc) (t i.succ)) :
    HasFDerivAt (fun θ ↦ L (fun i : Fin N ↦ z θ (t i.succ)))
      (operatorAdjointGradCLM fθ lam t) θ_star := by
  refine (subsection7_2_multiLabel_chain_rule hL hz).congr_fderiv ?_
  ext ζ
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    operatorAdjointGradCLM_apply hifθ]
  have hzθ₀_ζ : zθ (t 0) ζ = 0 := by simp [hzθ₀]
  have hconstraint_ζ : ∀ i : Fin N, ∀ s ∈ uIcc (t i.castSucc) (t i.succ),
      diffConstraintOp fz (fun r ↦ z'θ r ζ) (fun r ↦ zθ r ζ) s = fθ s ζ := by
    intro i s hs
    simp only [diffConstraintOp_apply, hvar i s hs, add_apply,
      ContinuousLinearMap.comp_apply, add_sub_cancel_left]
  exact subsection7_2_operator_adjoint_gradient hlam (hzθ_deriv ζ) hzθ₀_ζ hconstraint_ζ
    hadj_ode hadj_jump (hilam' ζ) (hizθ' ζ) (hifz ζ)

/-- **Abstract Claim 1 (`main.tex:50, 68, 565-567`)**: *"The loss gradient is not an ODE, it is an
integral and we shows the reason."*
Once the forward state $z(s)$ and backward adjoint variable $\lambda(s)$ are determined, the
cumulative gradient integral $G(\tau) = \int_{t_0}^\tau \lambda(s) \circ_L f_\theta(s)\,ds$ is a
pure quadrature whose derivative $\dot{G}(\tau) = \lambda(\tau) \circ_L f_\theta(\tau)$ has no
feedback dependence on $G(\tau)$ itself. -/
theorem hasDerivAt_operatorAdjoint_quadrature
    {fθ : ℝ → Θ →L[ℝ] Z} {lam : ℝ → Z →L[ℝ] ℝ} (t₀ : ℝ)
    (hcont : Continuous (fun s ↦ lam s ∘L fθ s)) (τ : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in t₀..r, lam s ∘L fθ s) (lam τ ∘L fθ τ) τ :=
  (hcont.integral_hasStrictDerivAt t₀ τ).hasDerivAt

end Subsection7_2

end Papers.arxiv_2402_15141
