module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Jaulin, "Modeling and control of the
   rodwheel", arXiv:2401.08666 (v1), https://arxiv.org/abs/2401.08666. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08666.KinematicsAndLagrangian

/-!
# Nonholonomic Rolling Constraints and D'Alembert's Principle

Under standard Lean axioms, this module formalizes the nonholonomic rolling-without-slipping
constraints and D'Alembert's principle of virtual work for the rodwheel:

1. **Constraint matrix and velocity map**: `constraintMatrix` $\mathbf{A}(\mathbf{q}) \in
   \mathbb{R}^{2 \times 6}$ and `constraintVel` $\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) =
   \mathbf{A}(\mathbf{q})\dot{\mathbf{q}}$, together with equivalence to the explicit rolling
   equations (`isRollingVelocity_iff`), decomposition into pure spin, pure lean, and pure
   steering motions (`rollingCenterVel_pureSpin`, `rollingCenterVel_pureLean`,
   `rollingCenterVel_pureSteer`, `rollingCenterVel_eq_superposition`), and the geometric
   contact-point velocity identity (`contactPointVel_eq_constraintVel`).
2. **D'Alembert's principle**: `IsVirtualDisplacement`, `NoVirtualWork`,
   `constraintForceOfMultipliers` $\boldsymbol{\tau} = \mathbf{A}(\mathbf{q})^\top
   \boldsymbol{\lambda}$, full row rank of $\mathbf{A}(\mathbf{q})$
   (`constraintMatrix_transpose_mulVec_injective`), uniqueness of Lagrange multipliers
   (`constraintForceOfMultipliers_injective`), and the complete characterization
   `dalembert_principle_iff`: a generalized reaction force $\boldsymbol{\tau} \in \mathbb{R}^6$
   performs zero work on all virtual
   displacements
   $\delta\mathbf{q} \in \ker \mathbf{A}(\mathbf{q})$
   if and only if
   $\boldsymbol{\tau} = \mathbf{A}(\mathbf{q})^\top \boldsymbol{\lambda}$
   for a unique $\boldsymbol{\lambda} \in \mathbb{R}^2$.

## Main declarations

- **Constraint matrix and velocity**: `Papers.arxiv_2401_08666.constraintMatrix`,
  `Papers.arxiv_2401_08666.constraintVel`,
  `Papers.arxiv_2401_08666.IsRollingVelocity`,
  `Papers.arxiv_2401_08666.isRollingVelocity_iff`,
  `Papers.arxiv_2401_08666.rollingCenterVel`,
  `Papers.arxiv_2401_08666.rollingCenterVel_pureSpin`,
  `Papers.arxiv_2401_08666.rollingCenterVel_pureLean`,
  `Papers.arxiv_2401_08666.rollingCenterVel_pureSteer`,
  `Papers.arxiv_2401_08666.rollingCenterVel_eq_superposition`,
  `Papers.arxiv_2401_08666.contactPointVel`,
  `Papers.arxiv_2401_08666.contactPointVel_eq_constraintVel`.
- **D'Alembert's principle**: `Papers.arxiv_2401_08666.IsVirtualDisplacement`,
  `Papers.arxiv_2401_08666.NoVirtualWork`,
  `Papers.arxiv_2401_08666.constraintForceOfMultipliers`,
  `Papers.arxiv_2401_08666.constraintMatrix_transpose_mulVec_injective`,
  `Papers.arxiv_2401_08666.constraintForceOfMultipliers_injective`,
  `Papers.arxiv_2401_08666.dalembert_principle_iff`.

## Source correspondence

From `rodwheel.tex` (`arXiv:2401.08666v1`):
- Section 2.5: nonholonomic rolling-without-slipping
  constraints for $(\dot{c}_1, \dot{c}_2)$, elementary motion superposition for pure spin,
  pure lean, and pure heading rotation, and geometric contact-point velocity (`constraintMatrix`,
  `constraintVel`, `IsRollingVelocity`, `isRollingVelocity_iff`, `rollingCenterVel`,
  `contactPointVel_eq_constraintVel`).
- Section 2.6: virtual
  displacements, zero virtual work, and Lagrange-multiplier representation
  $\boldsymbol{\tau} = \mathbf{A}^\top(\mathbf{q})\boldsymbol{\lambda}$ (`IsVirtualDisplacement`,
  `NoVirtualWork`, `constraintForceOfMultipliers`, `dalembert_principle_iff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08666

open Matrix
open scoped Matrix

/-! ### 1. Nonholonomic rolling constraint matrix and velocity formulas -/

section RollingConstraints

/-- The $2 \times 6$ Pfaffian constraint matrix $\mathbf{A}(\mathbf{q})$ encoding the planar
no-slip condition $\mathbf{A}(\mathbf{q})\dot{\mathbf{q}} = \mathbf{0}$ of the rolling wheel on
configuration $\mathbf{q} = (c_1, c_2, \varphi, \theta, \psi, \beta)$. -/
noncomputable def constraintMatrix (p : RodwheelParams) (q : Fin 6 → ℝ) :
    Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => -p.radius * Real.sin (q 4)
    | 0, 3 => -p.radius * Real.cos (q 4) * Real.cos (q 3)
    | 0, 4 => p.radius * Real.sin (q 4) * Real.sin (q 3)
    | 0, 5 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => p.radius * Real.cos (q 4)
    | 1, 3 => -p.radius * Real.sin (q 4) * Real.cos (q 3)
    | 1, 4 => -p.radius * Real.cos (q 4) * Real.sin (q 3)
    | 1, 5 => 0

/-- Definitional expansion of `constraintMatrix`. -/
theorem constraintMatrix_def (p : RodwheelParams) (q : Fin 6 → ℝ) :
    constraintMatrix p q =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 0, 2 => -p.radius * Real.sin (q 4)
        | 0, 3 => -p.radius * Real.cos (q 4) * Real.cos (q 3)
        | 0, 4 => p.radius * Real.sin (q 4) * Real.sin (q 3)
        | 0, 5 => 0
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => p.radius * Real.cos (q 4)
        | 1, 3 => -p.radius * Real.sin (q 4) * Real.cos (q 3)
        | 1, 4 => -p.radius * Real.cos (q 4) * Real.sin (q 3)
        | 1, 5 => 0 := rfl

@[simp, grind =]
theorem constraintMatrix_apply (p : RodwheelParams) (q : Fin 6 → ℝ) (i : Fin 2) (j : Fin 6) :
    constraintMatrix p q i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 0, 2 => -p.radius * Real.sin (q 4)
      | 0, 3 => -p.radius * Real.cos (q 4) * Real.cos (q 3)
      | 0, 4 => p.radius * Real.sin (q 4) * Real.sin (q 3)
      | 0, 5 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => p.radius * Real.cos (q 4)
      | 1, 3 => -p.radius * Real.sin (q 4) * Real.cos (q 3)
      | 1, 4 => -p.radius * Real.cos (q 4) * Real.sin (q 3)
      | 1, 5 => 0 := rfl

/-- Nonholonomic velocity constraint function
$\mathbf{a}(\mathbf{q}, \dot{\mathbf{q}}) = \mathbf{A}(\mathbf{q})\dot{\mathbf{q}} \in
\mathbb{R}^2$. -/
noncomputable def constraintVel (p : RodwheelParams) (q dq : Fin 6 → ℝ) : Fin 2 → ℝ :=
  constraintMatrix p q *ᵥ dq

/-- Definitional expansion of `constraintVel`. -/
theorem constraintVel_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    constraintVel p q dq = constraintMatrix p q *ᵥ dq := rfl

@[simp, grind =]
theorem constraintVel_zero (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    constraintVel p q dq 0 =
      dq 0 - p.radius * Real.sin (q 4) * dq 2 -
        p.radius * Real.cos (q 4) * Real.cos (q 3) * dq 3 +
        p.radius * Real.sin (q 4) * Real.sin (q 3) * dq 4 := by
  simp only [constraintVel_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
    constraintMatrix_apply, Fin.isValue]
  ring

@[simp, grind =]
theorem constraintVel_one (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    constraintVel p q dq 1 =
      dq 1 + p.radius * Real.cos (q 4) * dq 2 -
        p.radius * Real.sin (q 4) * Real.cos (q 3) * dq 3 -
        p.radius * Real.cos (q 4) * Real.sin (q 3) * dq 4 := by
  simp only [constraintVel_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
    constraintMatrix_apply, Fin.isValue]
  ring

@[simp]
theorem constraintVel_zero_rates (p : RodwheelParams) (q : Fin 6 → ℝ) :
    constraintVel p q 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Predicate asserting that generalized velocities `dq` satisfy the nonholonomic rolling-without-
slipping constraint $\mathbf{A}(\mathbf{q})\dot{\mathbf{q}} = \mathbf{0}$ at configuration `q`. -/
def IsRollingVelocity (p : RodwheelParams) (q dq : Fin 6 → ℝ) : Prop :=
  constraintVel p q dq = 0

/-- Definitional expansion of `IsRollingVelocity`. -/
theorem isRollingVelocity_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    IsRollingVelocity p q dq = (constraintVel p q dq = 0) := rfl

/-- Explicit componentwise equivalence between `IsRollingVelocity p q dq` and the nonholonomic
rolling equations for $(\dot{c}_1, \dot{c}_2)$. -/
@[simp, grind =]
theorem isRollingVelocity_iff (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    IsRollingVelocity p q dq ↔
      dq 0 =
        p.radius * Real.sin (q 4) * dq 2 +
          p.radius * Real.cos (q 4) * Real.cos (q 3) * dq 3 -
          p.radius * Real.sin (q 4) * Real.sin (q 3) * dq 4 ∧
      dq 1 =
        -p.radius * Real.cos (q 4) * dq 2 +
          p.radius * Real.sin (q 4) * Real.cos (q 3) * dq 3 +
          p.radius * Real.cos (q 4) * Real.sin (q 3) * dq 4 := by
  rw [isRollingVelocity_def, funext_iff, Fin.forall_fin_two]
  simp only [constraintVel_zero, constraintVel_one, Pi.zero_apply]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Planar wheel-center velocity $(\dot{c}_1, \dot{c}_2) \in \mathbb{R}^2$ determined by the
nonholonomic rolling constraints from Euler angles $(\theta, \psi)$ and rates
$(\dot{\varphi}, \dot{\theta}, \dot{\psi})$. -/
noncomputable def rollingCenterVel (p : RodwheelParams) (θ ψ dφ dθ dψ : ℝ) : Fin 2 → ℝ :=
  ![p.radius * Real.sin ψ * dφ + p.radius * Real.cos ψ * Real.cos θ * dθ -
      p.radius * Real.sin ψ * Real.sin θ * dψ,
    -p.radius * Real.cos ψ * dφ + p.radius * Real.sin ψ * Real.cos θ * dθ +
      p.radius * Real.cos ψ * Real.sin θ * dψ]

/-- Definitional expansion of `rollingCenterVel`. -/
theorem rollingCenterVel_def (p : RodwheelParams) (θ ψ dφ dθ dψ : ℝ) :
    rollingCenterVel p θ ψ dφ dθ dψ =
      ![p.radius * Real.sin ψ * dφ + p.radius * Real.cos ψ * Real.cos θ * dθ -
          p.radius * Real.sin ψ * Real.sin θ * dψ,
        -p.radius * Real.cos ψ * dφ + p.radius * Real.sin ψ * Real.cos θ * dθ +
          p.radius * Real.cos ψ * Real.sin θ * dψ] := rfl

@[simp, grind =]
theorem rollingCenterVel_zero (p : RodwheelParams) (θ ψ dφ dθ dψ : ℝ) :
    rollingCenterVel p θ ψ dφ dθ dψ 0 =
      p.radius * Real.sin ψ * dφ + p.radius * Real.cos ψ * Real.cos θ * dθ -
        p.radius * Real.sin ψ * Real.sin θ * dψ := rfl

@[simp, grind =]
theorem rollingCenterVel_one (p : RodwheelParams) (θ ψ dφ dθ dψ : ℝ) :
    rollingCenterVel p θ ψ dφ dθ dψ 1 =
      -p.radius * Real.cos ψ * dφ + p.radius * Real.sin ψ * Real.cos θ * dθ +
        p.radius * Real.cos ψ * Real.sin θ * dψ := rfl

/-- Elementary rolling decomposition 1 (pure spin, $\dot{\theta} = \dot{\psi} = 0$):
$\dot{c}_1 = r\sin\psi\,\dot{\varphi}$ and $\dot{c}_2 = -r\cos\psi\,\dot{\varphi}$. -/
theorem rollingCenterVel_pureSpin (p : RodwheelParams) (θ ψ dφ : ℝ) :
    rollingCenterVel p θ ψ dφ 0 0 =
      ![p.radius * Real.sin ψ * dφ, -p.radius * Real.cos ψ * dφ] := by
  ext i; fin_cases i <;> simp

/-- Elementary rolling decomposition 2 (pure lean, $\dot{\varphi} = \dot{\psi} = 0$):
$\dot{c}_1 = r\cos\psi\cos\theta\,\dot{\theta}$ and
$\dot{c}_2 = r\sin\psi\cos\theta\,\dot{\theta}$. -/
theorem rollingCenterVel_pureLean (p : RodwheelParams) (θ ψ dθ : ℝ) :
    rollingCenterVel p θ ψ 0 dθ 0 =
      ![p.radius * Real.cos ψ * Real.cos θ * dθ, p.radius * Real.sin ψ * Real.cos θ * dθ] := by
  ext i; fin_cases i <;> simp

/-- Elementary rolling decomposition 3 (pure heading rotation, $\dot{\varphi} = \dot{\theta} = 0$):
$\dot{c}_1 = -r\sin\psi\sin\theta\,\dot{\psi}$ and
$\dot{c}_2 = r\cos\psi\sin\theta\,\dot{\psi}$. -/
theorem rollingCenterVel_pureSteer (p : RodwheelParams) (θ ψ dψ : ℝ) :
    rollingCenterVel p θ ψ 0 0 dψ =
      ![-p.radius * Real.sin ψ * Real.sin θ * dψ, p.radius * Real.cos ψ * Real.sin θ * dψ] := by
  ext i; fin_cases i <;> simp

/-- Superposition of the three elementary rolling motions (pure spin, pure lean, and pure
heading rotation) yields the general nonholonomic rolling velocity `rollingCenterVel`. -/
theorem rollingCenterVel_eq_superposition (p : RodwheelParams) (θ ψ dφ dθ dψ : ℝ) :
    rollingCenterVel p θ ψ dφ dθ dψ =
      rollingCenterVel p θ ψ dφ 0 0 +
        rollingCenterVel p θ ψ 0 dθ 0 +
        rollingCenterVel p θ ψ 0 0 dψ := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Instantaneous spatial velocity of the ground contact point on the wheel rim,
$\mathbf{v}_{\mathrm{contact}} = \dot{\mathbf{c}} + \mathbf{R}_{\mathrm{euler}}(0, \theta, \psi)
(\boldsymbol{\omega}_r(0, \theta, \dot{\varphi}, \dot{\theta}, \dot{\psi}) \times
(0, 0, -r)^\top) \in \mathbb{R}^3$. -/
noncomputable def contactPointVel (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  wheelCenterVel p q dq +
    WithLp.toLp 2
      (eulerZYX 0 (q 3) (q 4) *ᵥ
        (bodyRotVec 0 (q 3) (dq 2) (dq 3) (dq 4) ⨯₃ ![0, 0, -p.radius]))

/-- Definitional expansion of `contactPointVel`. -/
theorem contactPointVel_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    contactPointVel p q dq =
      wheelCenterVel p q dq +
        WithLp.toLp 2
          (eulerZYX 0 (q 3) (q 4) *ᵥ
            (bodyRotVec 0 (q 3) (dq 2) (dq 3) (dq 4) ⨯₃ ![0, 0, -p.radius])) := rfl

/-- Geometric no-slip identity: the spatial velocity of the wheel's ground contact point equals
$(\mathbf{a}_0(\mathbf{q}, \dot{\mathbf{q}}), \mathbf{a}_1(\mathbf{q}, \dot{\mathbf{q}}), 0)^\top$.
In particular, the contact point has zero spatial velocity if and only if
`IsRollingVelocity p q dq`. -/
theorem contactPointVel_eq_constraintVel (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    contactPointVel p q dq =
      WithLp.toLp 2 ![constraintVel p q dq 0, constraintVel p q dq 1, 0] := by
  ext i
  fin_cases i <;>
    simp only [contactPointVel_def, wheelCenterVel_def, PiLp.add_apply, constraintVel_zero,
      constraintVel_one, Matrix.mulVec, dotProduct, Fin.sum_univ_three, eulerZYX_apply,
      Real.cos_zero, Real.sin_zero, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      bodyRotVec_zero, bodyRotVec_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

/-- The ground contact point has zero spatial velocity if and only if the nonholonomic rolling
constraint `IsRollingVelocity p q dq` holds. -/
theorem contactPointVel_eq_zero_iff (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    contactPointVel p q dq = 0 ↔ IsRollingVelocity p q dq := by
  rw [contactPointVel_eq_constraintVel, isRollingVelocity_def]
  constructor
  · intro h
    ext i
    fin_cases i
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  · intro h
    have h0 : constraintVel p q dq 0 = 0 := congrFun h 0
    have h1 : constraintVel p q dq 1 = 0 := congrFun h 1
    ext i
    fin_cases i <;> simp [h0, h1]

end RollingConstraints

/-! ### 2. D'Alembert's principle and Lagrange multipliers -/

section DalembertPrinciple

/-- Virtual displacement predicate $\mathbf{A}(\mathbf{q})\delta\mathbf{q} = \mathbf{0}$ for
infinitesimal configuration variations $\delta\mathbf{q} \in \mathbb{R}^6$. -/
def IsVirtualDisplacement (p : RodwheelParams) (q dq : Fin 6 → ℝ) : Prop :=
  constraintMatrix p q *ᵥ dq = 0

/-- Definitional expansion of `IsVirtualDisplacement`. -/
theorem isVirtualDisplacement_def (p : RodwheelParams) (q dq : Fin 6 → ℝ) :
    IsVirtualDisplacement p q dq = (constraintMatrix p q *ᵥ dq = 0) := rfl

/-- Zero virtual work condition $\delta W = \boldsymbol{\tau}^\top \delta\mathbf{q} = 0$ for all
admissible virtual displacements $\delta\mathbf{q}$. -/
def NoVirtualWork (p : RodwheelParams) (q tau : Fin 6 → ℝ) : Prop :=
  ∀ dq : Fin 6 → ℝ, IsVirtualDisplacement p q dq → tau ⬝ᵥ dq = 0

/-- Definitional expansion of `NoVirtualWork`. -/
theorem noVirtualWork_def (p : RodwheelParams) (q tau : Fin 6 → ℝ) :
    NoVirtualWork p q tau = ∀ dq : Fin 6 → ℝ, IsVirtualDisplacement p q dq → tau ⬝ᵥ dq = 0 := rfl

/-- Generalized ground reaction force
$\boldsymbol{\tau}(\mathbf{q}, \boldsymbol{\lambda}) = \mathbf{A}(\mathbf{q})^\top
\boldsymbol{\lambda} \in \mathbb{R}^6$ generated by Lagrange multipliers
$\boldsymbol{\lambda} = (\lambda_1, \lambda_2) \in \mathbb{R}^2$. -/
noncomputable def constraintForceOfMultipliers (p : RodwheelParams) (q : Fin 6 → ℝ)
    (lam : Fin 2 → ℝ) : Fin 6 → ℝ :=
  (constraintMatrix p q)ᵀ *ᵥ lam

/-- Definitional expansion of `constraintForceOfMultipliers`. -/
theorem constraintForceOfMultipliers_def (p : RodwheelParams) (q : Fin 6 → ℝ)
    (lam : Fin 2 → ℝ) :
    constraintForceOfMultipliers p q lam = (constraintMatrix p q)ᵀ *ᵥ lam := rfl

@[simp, grind =]
theorem constraintForceOfMultipliers_apply (p : RodwheelParams) (q : Fin 6 → ℝ)
    (lam : Fin 2 → ℝ) (i : Fin 6) :
    constraintForceOfMultipliers p q lam i = match i with
      | 0 => lam 0
      | 1 => lam 1
      | 2 => -p.radius * Real.sin (q 4) * lam 0 + p.radius * Real.cos (q 4) * lam 1
      | 3 => -p.radius * Real.cos (q 4) * Real.cos (q 3) * lam 0 -
          p.radius * Real.sin (q 4) * Real.cos (q 3) * lam 1
      | 4 => p.radius * Real.sin (q 4) * Real.sin (q 3) * lam 0 -
          p.radius * Real.cos (q 4) * Real.sin (q 3) * lam 1
      | 5 => 0 := by
  rw [constraintForceOfMultipliers_def]
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      constraintMatrix_apply, Fin.isValue] <;>
    ring

/-- The transpose $\mathbf{A}(\mathbf{q})^\top : \mathbb{R}^2 \to \mathbb{R}^6$ is injective at
every configuration `q` because the first two columns of $\mathbf{A}(\mathbf{q})$ form the
$2 \times 2$ identity matrix. -/
theorem constraintMatrix_transpose_mulVec_injective (p : RodwheelParams) (q : Fin 6 → ℝ) :
    Function.Injective ((constraintMatrix p q)ᵀ).mulVec := by
  intro lam₁ lam₂ h
  have h0 : ((constraintMatrix p q)ᵀ *ᵥ lam₁) 0 = ((constraintMatrix p q)ᵀ *ᵥ lam₂) 0 :=
    congrFun h 0
  have h1 : ((constraintMatrix p q)ᵀ *ᵥ lam₁) 1 = ((constraintMatrix p q)ᵀ *ᵥ lam₂) 1 :=
    congrFun h 1
  simp only [← constraintForceOfMultipliers_def, constraintForceOfMultipliers_apply] at h0 h1
  ext i
  fin_cases i <;> assumption

/-- Lagrange multipliers $\boldsymbol{\lambda}$ are uniquely determined by the generalized reaction
force $\boldsymbol{\tau} = \mathbf{A}(\mathbf{q})^\top \boldsymbol{\lambda}$. -/
theorem constraintForceOfMultipliers_injective (p : RodwheelParams) (q : Fin 6 → ℝ) :
    Function.Injective (constraintForceOfMultipliers p q) :=
  constraintMatrix_transpose_mulVec_injective p q

private noncomputable def virtualDispOfRates (p : RodwheelParams) (q : Fin 6 → ℝ)
    (δφ δθ δψ δβ : ℝ) : Fin 6 → ℝ :=
  ![p.radius * Real.sin (q 4) * δφ +
      p.radius * Real.cos (q 4) * Real.cos (q 3) * δθ -
      p.radius * Real.sin (q 4) * Real.sin (q 3) * δψ,
    -p.radius * Real.cos (q 4) * δφ +
      p.radius * Real.sin (q 4) * Real.cos (q 3) * δθ +
      p.radius * Real.cos (q 4) * Real.sin (q 3) * δψ,
    δφ, δθ, δψ, δβ]

private lemma isVirtualDisplacement_virtualDispOfRates (p : RodwheelParams) (q : Fin 6 → ℝ)
    (δφ δθ δψ δβ : ℝ) :
    IsVirtualDisplacement p q (virtualDispOfRates p q δφ δθ δψ δβ) := by
  rw [isVirtualDisplacement_def, ← constraintVel_def]
  ext i
  fin_cases i <;> simp [virtualDispOfRates, constraintVel_zero, constraintVel_one] <;> ring

private lemma dotProduct_virtualDispOfRates (p : RodwheelParams) (q tau : Fin 6 → ℝ)
    (δφ δθ δψ δβ : ℝ) :
    tau ⬝ᵥ virtualDispOfRates p q δφ δθ δψ δβ =
      (tau 2 - constraintForceOfMultipliers p q ![tau 0, tau 1] 2) * δφ +
        (tau 3 - constraintForceOfMultipliers p q ![tau 0, tau 1] 3) * δθ +
        (tau 4 - constraintForceOfMultipliers p q ![tau 0, tau 1] 4) * δψ +
        tau 5 * δβ := by
  simp only [dotProduct, Fin.sum_univ_six, virtualDispOfRates, Fin.isValue, Matrix.cons_val,
    constraintForceOfMultipliers_apply]
  ring

/-- D'Alembert's principle: a generalized constraint force $\boldsymbol{\tau} \in \mathbb{R}^6$
performs zero virtual work on every virtual displacement $\delta\mathbf{q} \in
\ker \mathbf{A}(\mathbf{q})$ if and only if $\boldsymbol{\tau} = \mathbf{A}(\mathbf{q})^\top
\boldsymbol{\lambda}$ for a (unique) Lagrange multiplier vector $\boldsymbol{\lambda} =
(\lambda_1, \lambda_2) \in \mathbb{R}^2$. -/
theorem dalembert_principle_iff (p : RodwheelParams) (q tau : Fin 6 → ℝ) :
    NoVirtualWork p q tau ↔ ∃ lam : Fin 2 → ℝ, tau = constraintForceOfMultipliers p q lam := by
  constructor
  · intro hwork
    refine ⟨![tau 0, tau 1], ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
    · have h := hwork _ (isVirtualDisplacement_virtualDispOfRates p q 1 0 0 0)
      rw [dotProduct_virtualDispOfRates] at h
      simp only [Fin.reduceFinMk, Fin.isValue] at *
      linarith
    · have h := hwork _ (isVirtualDisplacement_virtualDispOfRates p q 0 1 0 0)
      rw [dotProduct_virtualDispOfRates] at h
      simp only [Fin.reduceFinMk, Fin.isValue] at *
      linarith
    · have h := hwork _ (isVirtualDisplacement_virtualDispOfRates p q 0 0 1 0)
      rw [dotProduct_virtualDispOfRates] at h
      simp only [Fin.reduceFinMk, Fin.isValue] at *
      linarith
    · have h := hwork _ (isVirtualDisplacement_virtualDispOfRates p q 0 0 0 1)
      rw [dotProduct_virtualDispOfRates] at h
      simp only [Fin.reduceFinMk, Fin.isValue, constraintForceOfMultipliers_apply] at *
      linarith
  · rintro ⟨lam, rfl⟩ dq hdq
    rw [constraintForceOfMultipliers_def, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.transpose_transpose, (isVirtualDisplacement_def p q dq).mp hdq, dotProduct_zero]

end DalembertPrinciple

end Papers.arxiv_2401_08666
