module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Papers.arxiv_2408_08390.HillEquation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Damped Hill's Equation, Symplectic Gauge Conjugacy, and Lemma A.1

Given Hill's equation with viscous damping coefficient $\kappa \in \mathbb{R}$,
$\ddot{\theta}(t) + 2\kappa \dot{\theta}(t) + (a + \epsilon p(t))\theta(t) = 0$, the gauge
transformation $z(t) := e^{\kappa t}\theta(t)$ acts on companion states by
$[z, \dot{z}]^{\mathsf{T}} = e^{\kappa t} K(\kappa) [\theta, \dot{\theta}]^{\mathsf{T}}$ with
$K(\kappa) = \begin{bmatrix} 1 & 0 \\ \kappa & 1 \end{bmatrix}$ and maps solutions bijectively onto
the shifted undamped Hill equation $\ddot{z} + (a - \kappa^2 + \epsilon p(t))z = 0$. Consequently,
$\Phi(t, s; a, \epsilon, \kappa) = e^{\kappa(t - s)} K(\kappa)\,\Theta(t, s; a, \epsilon, \kappa)\,
K(\kappa)^{-1}$, so $e^{2\pi\kappa}\Theta(2\pi, 0)$ lies in $\mathrm{Sp}(2, \mathbb{R})$ and shares
its trace with $\Phi(2\pi, 0)$.

## Main declarations

* `IsDampedHillSolution`, `dampedHillGenerator`, `hasDerivAt_dampedHill_stateVec_iff`,
  `dampedHillSTM`, `det_dampedHillSTM`, `dampedHillMonodromy`, `det_dampedHillMonodromy`: damped
  Hill ODE, generator, propagator, and monodromy.
* `dampingTransformMatrix`, `dampingTransformMatrix_mul`, `det_dampingTransformMatrix`,
  `dampingTransformMatrix_inv`, `dampingTransformMatrix_mem_symplecticGroup`,
  `transformedHillSTM`, `transformedHillMonodromy`, `hillStateVec_exp_mul`,
  `isDampedHillSolution_iff_isHillSolution_exp_mul`: symplectic gauge matrix $K(\kappa)$,
  transformed propagators, and scalar gauge equivalence.
* `transformedHillSTM_eq_conj`, `exp_smul_dampedHillSTM_eq_conj`,
  `transformedHillMonodromy_eq_conj`, `exp_two_pi_smul_dampedHillMonodromy_eq_conj`,
  `exp_two_pi_smul_dampedHillMonodromy_mem_symplecticGroup`,
  `trace_transformedHillMonodromy_eq`: conjugacy, symplecticity, and trace scaling.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:hill-equation-damped-stability-details}`, `\label{eq:hill-ode-damped}`:
  `IsDampedHillSolution`, `dampedHillGenerator`, `dampedHillSTM`, `dampedHillMonodromy`.
* `\label{sec:damping-derivation}`, Lemma A.1:
  `dampingTransformMatrix`, `dampingTransformMatrix_mem_symplecticGroup`, `transformedHillSTM`,
  `transformedHillMonodromy`, `hillStateVec_exp_mul`,
  `isDampedHillSolution_iff_isHillSolution_exp_mul`, `transformedHillSTM_eq_conj`,
  `exp_smul_dampedHillSTM_eq_conj`, `transformedHillMonodromy_eq_conj`,
  `exp_two_pi_smul_dampedHillMonodromy_eq_conj`,
  `exp_two_pi_smul_dampedHillMonodromy_mem_symplecticGroup`,
  `trace_transformedHillMonodromy_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08390

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### 1. Damped Hill Equation, Companion Generator, Propagator, and Monodromy -/

/-- Predicate asserting that $\theta : \mathbb{R} \to \mathbb{R}$ solves Hill's equation with
viscous damping $\ddot{\theta}(t) + 2\kappa \dot{\theta}(t) + (a + \epsilon p(t)) \theta(t) = 0$ on
$\mathbb{R}$. -/
def IsDampedHillSolution (p : ℝ → ℝ) (a ε κ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∃ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧
    ∀ t, HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t

/-- Unfolded existential definition of `IsDampedHillSolution`. -/
theorem isDampedHillSolution_def (p : ℝ → ℝ) (a ε κ : ℝ) (θ : ℝ → ℝ) :
    IsDampedHillSolution p a ε κ θ =
      (∃ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧
        ∀ t, HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t) := by rfl

@[simp, grind =]
theorem isDampedHillSolution_iff {p : ℝ → ℝ} {a ε κ : ℝ} {θ : ℝ → ℝ} :
    IsDampedHillSolution p a ε κ θ ↔
      ∃ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧
        ∀ t, HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t := by rfl

/-- At zero damping $\kappa = 0$, `IsDampedHillSolution` reduces to `IsHillSolution`. -/
theorem isDampedHillSolution_zero_iff (p : ℝ → ℝ) (a ε : ℝ) (θ : ℝ → ℝ) :
    IsDampedHillSolution p a ε 0 θ ↔ IsHillSolution p a ε θ := by
  rw [isDampedHillSolution_iff, isHillSolution_iff]
  refine exists_congr fun θ' ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [show -2 * (0 : ℝ) * θ' t - (a + ε * p t) * θ t = -(a + ε * p t) * θ t by ring]

/-- First-order companion generator matrix
$A_{\kappa}(t; a, \epsilon) = \begin{bmatrix} 0 & 1 \\ -a - \epsilon p(t) & -2\kappa \end{bmatrix}$
of the damped Hill equation. -/
def dampedHillGenerator (p : ℝ → ℝ) (a ε κ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then -(a + ε * p t) else -2 * κ)

/-- Unfolded `Matrix.of` definition of `dampedHillGenerator`. -/
theorem dampedHillGenerator_def (p : ℝ → ℝ) (a ε κ t : ℝ) :
    dampedHillGenerator p a ε κ t = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(a + ε * p t) else -2 * κ) := by rfl

@[simp, grind =]
theorem dampedHillGenerator_apply (p : ℝ → ℝ) (a ε κ t : ℝ) (i j : Fin 2) :
    dampedHillGenerator p a ε κ t i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(a + ε * p t) else -2 * κ) := by rfl

@[simp]
theorem dampedHillGenerator_zero (p : ℝ → ℝ) (a ε t : ℝ) :
    dampedHillGenerator p a ε 0 t = hillGenerator p a ε t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma dampedHillGenerator_eq_add (p : ℝ → ℝ) (a ε κ t : ℝ) :
    dampedHillGenerator p a ε κ t =
      hillGenerator p a ε t + (-2 * κ) • Matrix.single 1 1 (1 : ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The damped Hill companion generator has constant trace $-2\kappa$ at every time $t$. -/
@[simp]
theorem trace_dampedHillGenerator (p : ℝ → ℝ) (a ε κ t : ℝ) :
    (dampedHillGenerator p a ε κ t).trace = -2 * κ := by
  rw [Matrix.trace_fin_two]; simp

/-- Continuity of `p` implies continuity of `t ↦ dampedHillGenerator p a ε κ t`. -/
theorem continuous_dampedHillGenerator {p : ℝ → ℝ} (hp : Continuous p) (a ε κ : ℝ) :
    Continuous (dampedHillGenerator p a ε κ) := by
  rw [funext (dampedHillGenerator_eq_add p a ε κ)]
  exact (continuous_hillGenerator hp a ε).add continuous_const

/-- `T`-periodicity of `p` implies `T`-periodicity of `t ↦ dampedHillGenerator p a ε κ t`. -/
theorem periodic_dampedHillGenerator {p : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic p T)
    (a ε κ : ℝ) :
    Function.Periodic (dampedHillGenerator p a ε κ) T := fun t ↦ by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hper t]

/-- Equivalence between the scalar second-order damped Hill system and the first-order companion ODE
$\frac{\mathrm{d}}{\mathrm{d}t}[\theta, \theta']^{\mathsf{T}} = A_{\kappa}(t; a, \epsilon)
[\theta, \theta']^{\mathsf{T}}$. -/
theorem hasDerivAt_dampedHill_stateVec_iff (p : ℝ → ℝ) (a ε κ : ℝ) (θ θ' : ℝ → ℝ) :
    (∀ t, HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t) ↔
      ∀ t, HasDerivAt (hillStateVec θ θ')
        (dampedHillGenerator p a ε κ t *ᵥ hillStateVec θ θ' t) t := by
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_pi]
  have h1_iff : HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t ↔
      HasDerivAt (fun s ↦ hillStateVec θ θ' s 1)
        ((dampedHillGenerator p a ε κ t *ᵥ hillStateVec θ θ' t) 1) t := by
    rw [show (fun s ↦ hillStateVec θ θ' s 1) = θ' from funext fun s ↦ by simp,
      show (dampedHillGenerator p a ε κ t *ᵥ hillStateVec θ θ' t) 1 =
        -2 * κ * θ' t - (a + ε * p t) * θ t by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring]
  constructor
  · rintro ⟨h0, h1⟩ i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · exact h1_iff.1 h1
  · exact fun hi ↦ ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi 0,
      h1_iff.2 (hi 1)⟩

/-- State-transition matrix $\Theta(t, s; a, \epsilon, \kappa)$ of the damped Hill equation. -/
noncomputable def dampedHillSTM (p : ℝ → ℝ) (t s a ε κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.linearPropagator (dampedHillGenerator p a ε κ) t s

/-- Unfolded `TauCeti.linearPropagator` definition of `dampedHillSTM`. -/
theorem dampedHillSTM_def (p : ℝ → ℝ) (t s a ε κ : ℝ) :
    dampedHillSTM p t s a ε κ = TauCeti.linearPropagator (dampedHillGenerator p a ε κ) t s := by
  rfl

/-- At coinciding times, `dampedHillSTM` evaluates to `1`. -/
@[simp]
theorem dampedHillSTM_self {p : ℝ → ℝ} (hp : Continuous p) (t a ε κ : ℝ) :
    dampedHillSTM p t t a ε κ = 1 := by
  rw [dampedHillSTM_def, TauCeti.linearPropagator_self (continuous_dampedHillGenerator hp a ε κ)]

/-- Anchoring `dampedHillSTM` at initial time `0` recovers `TauCeti.dysonSeriesLeft`. -/
theorem dampedHillSTM_zero_right (p : ℝ → ℝ) (t a ε κ : ℝ) :
    dampedHillSTM p t 0 a ε κ = TauCeti.dysonSeriesLeft (dampedHillGenerator p a ε κ) t := by
  rw [dampedHillSTM_def, TauCeti.linearPropagator_zero_right]

@[simp]
theorem dampedHillSTM_zero_damping (p : ℝ → ℝ) (t s a ε : ℝ) :
    dampedHillSTM p t s a ε 0 = hillSTM p t s a ε := by
  rw [dampedHillSTM_def, hillSTM_def, funext (dampedHillGenerator_zero p a ε)]

/-- Forward matrix differential equation $\dot{\Theta}(t, s; a, \epsilon, \kappa) =
A_{\kappa}(t; a, \epsilon)\,\Theta(t, s; a, \epsilon, \kappa)$. -/
theorem hasDerivAt_dampedHillSTM {p : ℝ → ℝ} (hp : Continuous p) (t s a ε κ : ℝ) :
    HasDerivAt (fun τ ↦ dampedHillSTM p τ s a ε κ)
      (dampedHillGenerator p a ε κ t * dampedHillSTM p t s a ε κ) t :=
  TauCeti.hasDerivAt_linearPropagator_left (continuous_dampedHillGenerator hp a ε κ) t s

/-- State-transition propagation of damped Hill solutions from initial time $0$. -/
theorem dampedHill_stateVec_eq_dampedHillSTM_mulVec {p : ℝ → ℝ} (hp : Continuous p) {a ε κ : ℝ}
    {θ θ' : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (θ' t) t ∧
      HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t)
    (t : ℝ) :
    hillStateVec θ θ' t = dampedHillSTM p t 0 a ε κ *ᵥ hillStateVec θ θ' 0 := by
  rw [dampedHillSTM_zero_right]
  exact TauCeti.eq_dysonSeriesLeft_mulVec (continuous_dampedHillGenerator hp a ε κ)
    ((hasDerivAt_dampedHill_stateVec_iff p a ε κ θ θ').1 hθ) t

/-- Liouville determinant formula $\det \Theta(t, s; a, \epsilon, \kappa) = e^{-2\kappa(t - s)}$. -/
theorem det_dampedHillSTM {p : ℝ → ℝ} (hp : Continuous p) (t s a ε κ : ℝ) :
    (dampedHillSTM p t s a ε κ).det = Real.exp (-2 * κ * (t - s)) := by
  rw [dampedHillSTM_def,
    TauCeti.det_linearPropagator_matrix (continuous_dampedHillGenerator hp a ε κ) t s]
  simp only [trace_dampedHillGenerator, intervalIntegral.integral_const, smul_eq_mul]
  exact congrArg Real.exp (by ring)

/-- Monodromy matrix $\Theta(2\pi, 0; a, \epsilon, \kappa)$ of the damped Hill equation. -/
noncomputable def dampedHillMonodromy (p : ℝ → ℝ) (a ε κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  dampedHillSTM p (2 * Real.pi) 0 a ε κ

/-- Unfolded definition of `dampedHillMonodromy`. -/
theorem dampedHillMonodromy_def (p : ℝ → ℝ) (a ε κ : ℝ) :
    dampedHillMonodromy p a ε κ = dampedHillSTM p (2 * Real.pi) 0 a ε κ := by rfl

@[simp]
theorem dampedHillMonodromy_zero_damping (p : ℝ → ℝ) (a ε : ℝ) :
    dampedHillMonodromy p a ε 0 = hillMonodromy p a ε := by
  rw [dampedHillMonodromy_def, hillMonodromy_def, dampedHillSTM_zero_damping]

/-- Determinant $\det \Theta(2\pi, 0; a, \epsilon, \kappa) = e^{-4\pi\kappa}$ of the damped Hill
monodromy matrix. -/
theorem det_dampedHillMonodromy {p : ℝ → ℝ} (hp : Continuous p) (a ε κ : ℝ) :
    (dampedHillMonodromy p a ε κ).det = Real.exp (-4 * Real.pi * κ) := by
  rw [dampedHillMonodromy_def, det_dampedHillSTM hp]
  exact congrArg Real.exp (by ring)

/-! ### 2. Damping Gauge Transformation Matrix $K(\kappa)$ and Kinematic Equivalence -/

/-- Lower-unitriangular gauge transformation matrix
$K(\kappa) = \begin{bmatrix} 1 & 0 \\ \kappa & 1 \end{bmatrix}$. -/
def dampingTransformMatrix (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then κ else 0

/-- Unfolded `Matrix.of` definition of `dampingTransformMatrix`. -/
theorem dampingTransformMatrix_def (κ : ℝ) :
    dampingTransformMatrix κ =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then κ else 0 := by rfl

@[simp, grind =]
theorem dampingTransformMatrix_apply (κ : ℝ) (i j : Fin 2) :
    dampingTransformMatrix κ i j = if i = j then 1 else if i = 1 ∧ j = 0 then κ else 0 := by rfl

/-- At $\kappa = 0$, `dampingTransformMatrix` is the identity matrix `1`. -/
@[simp]
theorem dampingTransformMatrix_zero : dampingTransformMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additive one-parameter group law $K(\kappa_1) K(\kappa_2) = K(\kappa_1 + \kappa_2)$. -/
theorem dampingTransformMatrix_mul (κ₁ κ₂ : ℝ) :
    dampingTransformMatrix κ₁ * dampingTransformMatrix κ₂ = dampingTransformMatrix (κ₁ + κ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every gauge transformation matrix $K(\kappa)$ has determinant `1`. -/
@[simp]
theorem det_dampingTransformMatrix (κ : ℝ) : (dampingTransformMatrix κ).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Every gauge transformation matrix $K(\kappa)$ is a unit in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_dampingTransformMatrix (κ : ℝ) : IsUnit (dampingTransformMatrix κ) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by simp)

/-- Explicit inverse formula $K(\kappa)^{-1} = K(-\kappa)$. -/
theorem dampingTransformMatrix_inv (κ : ℝ) :
    (dampingTransformMatrix κ)⁻¹ = dampingTransformMatrix (-κ) :=
  Matrix.inv_eq_left_inv <| by
    rw [dampingTransformMatrix_mul, neg_add_cancel, dampingTransformMatrix_zero]

/-- Because $K(\kappa)$ is $2 \times 2$ with determinant $1$, its symplectic block reindexing
belongs to `Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem dampingTransformMatrix_mem_symplecticGroup (κ : ℝ) :
    toSymplecticIdx (dampingTransformMatrix κ) ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  (toSymplecticIdx_mem_symplecticGroup_iff _).2 (det_dampingTransformMatrix κ)

/-- State-transition matrix $\Phi(t, s; a, \epsilon, \kappa) := \Theta_{\mathrm{undamped}}(t, s;
a - \kappa^2, \epsilon)$ of the transformed undamped Hill equation. -/
noncomputable def transformedHillSTM (p : ℝ → ℝ) (t s a ε κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hillSTM p t s (a - κ ^ 2) ε

/-- Unfolded definition of `transformedHillSTM`. -/
theorem transformedHillSTM_def (p : ℝ → ℝ) (t s a ε κ : ℝ) :
    transformedHillSTM p t s a ε κ = hillSTM p t s (a - κ ^ 2) ε := by rfl

@[simp]
theorem transformedHillSTM_self {p : ℝ → ℝ} (hp : Continuous p) (t a ε κ : ℝ) :
    transformedHillSTM p t t a ε κ = 1 :=
  hillSTM_self hp t (a - κ ^ 2) ε

@[simp]
theorem transformedHillSTM_zero_damping (p : ℝ → ℝ) (t s a ε : ℝ) :
    transformedHillSTM p t s a ε 0 = hillSTM p t s a ε := by
  simp [transformedHillSTM_def]

/-- Monodromy matrix $\Phi(2\pi, 0; a, \epsilon, \kappa) := \Theta_{\mathrm{undamped}}(2\pi, 0;
a - \kappa^2, \epsilon)$ of the transformed undamped Hill equation. -/
noncomputable def transformedHillMonodromy (p : ℝ → ℝ) (a ε κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hillMonodromy p (a - κ ^ 2) ε

/-- Unfolded definition of `transformedHillMonodromy`. -/
theorem transformedHillMonodromy_def (p : ℝ → ℝ) (a ε κ : ℝ) :
    transformedHillMonodromy p a ε κ = hillMonodromy p (a - κ ^ 2) ε := by rfl

@[simp]
theorem transformedHillMonodromy_zero_damping (p : ℝ → ℝ) (a ε : ℝ) :
    transformedHillMonodromy p a ε 0 = hillMonodromy p a ε := by
  simp [transformedHillMonodromy_def]

/-- For continuous forcing `p`, `transformedHillMonodromy` has determinant `1`. -/
theorem det_transformedHillMonodromy_eq_one {p : ℝ → ℝ} (hp : Continuous p) (a ε κ : ℝ) :
    (transformedHillMonodromy p a ε κ).det = 1 :=
  det_hillMonodromy_eq_one hp (a - κ ^ 2) ε

/-- For continuous forcing `p`, `transformedHillMonodromy` belongs to
`Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem transformedHillMonodromy_mem_symplecticGroup {p : ℝ → ℝ} (hp : Continuous p)
    (a ε κ : ℝ) :
    toSymplecticIdx (transformedHillMonodromy p a ε κ) ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  hillMonodromy_mem_symplecticGroup hp (a - κ ^ 2) ε

/-- State-vector gauge transformation identity $[e^{\kappa t}\theta(t), e^{\kappa t}(\kappa\theta(t)
+ \theta'(t))]^{\mathsf{T}} = e^{\kappa t} K(\kappa) [\theta(t), \theta'(t)]^{\mathsf{T}}$. -/
theorem hillStateVec_exp_mul (κ : ℝ) (θ θ' : ℝ → ℝ) (t : ℝ) :
    hillStateVec (fun s ↦ Real.exp (κ * s) * θ s)
        (fun s ↦ Real.exp (κ * s) * (κ * θ s + θ' s)) t =
      Real.exp (κ * t) • (dampingTransformMatrix κ *ᵥ hillStateVec θ θ' t) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma isDampedHillSolution_exp_mul {p : ℝ → ℝ} {a ε κ : ℝ} {θ : ℝ → ℝ} (μ : ℝ)
    (hθ : IsDampedHillSolution p a ε κ θ) :
    IsDampedHillSolution p (a + μ ^ 2 - 2 * κ * μ) ε (κ - μ) (fun t ↦ Real.exp (μ * t) * θ t) := by
  rw [isDampedHillSolution_iff] at hθ ⊢
  obtain ⟨θ', hθ1, hθ2⟩ := hθ
  have hexp (t : ℝ) : HasDerivAt (fun s ↦ Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  exact ⟨fun t ↦ Real.exp (μ * t) * (μ * θ t + θ' t),
    fun t ↦ ((hexp t).mul (hθ1 t)).congr_deriv (by ring),
    fun t ↦ ((hexp t).mul (((hθ1 t).const_mul μ).add (hθ2 t))).congr_deriv (by dsimp; ring)⟩

/-- Exact scalar gauge equivalence: $\theta$ solves $\ddot{\theta} + 2\kappa\dot{\theta} +
(a + \epsilon p(t))\theta = 0$ if and only if $z(t) = e^{\kappa t}\theta(t)$ solves
$\ddot{z} + (a - \kappa^2 + \epsilon p(t))z = 0$. -/
theorem isDampedHillSolution_iff_isHillSolution_exp_mul (p : ℝ → ℝ) (a ε κ : ℝ) (θ : ℝ → ℝ) :
    IsDampedHillSolution p a ε κ θ ↔
      IsHillSolution p (a - κ ^ 2) ε (fun t ↦ Real.exp (κ * t) * θ t) := by
  rw [← isDampedHillSolution_zero_iff]
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · have htr := isDampedHillSolution_exp_mul κ h
    rwa [show a + κ ^ 2 - 2 * κ * κ = a - κ ^ 2 by ring, sub_self] at htr
  · have hback := isDampedHillSolution_exp_mul (-κ) hz
    have hfun : (fun t ↦ Real.exp (-κ * t) * (Real.exp (κ * t) * θ t)) = θ := funext fun t ↦ by
      rw [← mul_assoc, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero, one_mul]
    rwa [show a - κ ^ 2 + (-κ) ^ 2 - 2 * 0 * (-κ) = a by ring,
      show (0 : ℝ) - -κ = κ by ring, hfun] at hback

/-! ### 3. Propagator and Monodromy Conjugacy and Symplecticity of $e^{2\pi\kappa}\Theta(2\pi, 0)$
-/

/-- Infinitesimal gauge-intertwining identity $A(t; a - \kappa^2, \epsilon)\,K(\kappa) =
K(\kappa)\,A_{\kappa}(t; a, \epsilon) + \kappa K(\kappa)$. -/
theorem hillGenerator_shifted_mul_dampingTransformMatrix (p : ℝ → ℝ) (a ε κ t : ℝ) :
    hillGenerator p (a - κ ^ 2) ε t * dampingTransformMatrix κ =
      dampingTransformMatrix κ * dampedHillGenerator p a ε κ t +
        κ • dampingTransformMatrix κ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact two-time similarity relation $\Phi(t, s; a, \epsilon, \kappa) = e^{\kappa(t - s)}
K(\kappa)\,\Theta(t, s; a, \epsilon, \kappa)\,K(\kappa)^{-1}$. -/
theorem transformedHillSTM_eq_conj {p : ℝ → ℝ} (hp : Continuous p) (t s a ε κ : ℝ) :
    transformedHillSTM p t s a ε κ =
      Real.exp (κ * (t - s)) •
        (dampingTransformMatrix κ * dampedHillSTM p t s a ε κ *
          (dampingTransformMatrix κ)⁻¹) := by
  set K := dampingTransformMatrix κ
  set Kinv := (dampingTransformMatrix κ)⁻¹
  have hKKinv : K * Kinv = 1 := by
    dsimp [K, Kinv]
    rw [dampingTransformMatrix_inv, dampingTransformMatrix_mul, add_neg_cancel,
      dampingTransformMatrix_zero]
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ Real.exp (κ * (τ - s)) • (K * dampedHillSTM p τ s a ε κ * Kinv)
  have hY : ∀ τ, HasDerivAt Y (hillGenerator p (a - κ ^ 2) ε τ * Y τ) τ := by
    intro τ
    have hexp : HasDerivAt (fun u ↦ Real.exp (κ * (u - s)))
        (Real.exp (κ * (τ - s)) * κ) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).sub_const s).const_mul κ).exp
    have hM : HasDerivAt (fun u ↦ K * dampedHillSTM p u s a ε κ * Kinv)
        (K * (dampedHillGenerator p a ε κ τ * dampedHillSTM p τ s a ε κ) * Kinv) τ :=
      (((hasDerivAt_const τ K).mul (hasDerivAt_dampedHillSTM hp τ s a ε κ)).mul
        (hasDerivAt_const τ Kinv)).congr_deriv (by simp)
    refine (hexp.smul hM).congr_deriv ?_
    dsimp [Y]; rw [mul_smul, ← smul_add]
    have halg : K * (dampedHillGenerator p a ε κ τ * dampedHillSTM p τ s a ε κ) * Kinv +
        κ • (K * dampedHillSTM p τ s a ε κ * Kinv) =
        (K * dampedHillGenerator p a ε κ τ + κ • K) * dampedHillSTM p τ s a ε κ * Kinv := by
      simp only [add_mul, smul_mul_assoc, Matrix.mul_assoc]
    rw [halg, show K = dampingTransformMatrix κ from rfl,
      ← hillGenerator_shifted_mul_dampingTransformMatrix p a ε κ τ, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have heq := TauCeti.eq_linearPropagator_mul (continuous_hillGenerator hp (a - κ ^ 2) ε) hY t s
  have hYs : Y s = 1 := by
    dsimp [Y]; rw [sub_self, mul_zero, Real.exp_zero, one_smul, dampedHillSTM_self hp s a ε κ,
      Matrix.mul_one, hKKinv]
  rw [hYs, Matrix.mul_one] at heq; rw [transformedHillSTM_def, hillSTM_def]; exact heq.symm

/-- Inverse similarity relation $e^{\kappa(t - s)}\Theta(t, s; a, \epsilon, \kappa) =
K(\kappa)^{-1}\,\Phi(t, s; a, \epsilon, \kappa)\,K(\kappa)$. -/
theorem exp_smul_dampedHillSTM_eq_conj {p : ℝ → ℝ} (hp : Continuous p) (t s a ε κ : ℝ) :
    Real.exp (κ * (t - s)) • dampedHillSTM p t s a ε κ =
      (dampingTransformMatrix κ)⁻¹ * transformedHillSTM p t s a ε κ *
        dampingTransformMatrix κ := by
  have hKl : (dampingTransformMatrix κ)⁻¹ * dampingTransformMatrix κ = 1 := by
    rw [dampingTransformMatrix_inv, dampingTransformMatrix_mul, neg_add_cancel,
      dampingTransformMatrix_zero]
  rw [transformedHillSTM_eq_conj hp, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc dampedHillSTM p t s a ε κ
      = ((dampingTransformMatrix κ)⁻¹ * dampingTransformMatrix κ) * dampedHillSTM p t s a ε κ *
          ((dampingTransformMatrix κ)⁻¹ * dampingTransformMatrix κ) := by rw [hKl]; simp
    _ = (dampingTransformMatrix κ)⁻¹ *
          (dampingTransformMatrix κ * dampedHillSTM p t s a ε κ *
            (dampingTransformMatrix κ)⁻¹) *
          dampingTransformMatrix κ := by simp only [Matrix.mul_assoc]

/-- Similarity relation $\Phi(2\pi, 0; a, \epsilon, \kappa) = e^{2\pi\kappa} K(\kappa)\,
\Theta(2\pi, 0; a, \epsilon, \kappa)\,K(\kappa)^{-1}$ at period $2\pi$. -/
theorem transformedHillMonodromy_eq_conj {p : ℝ → ℝ} (hp : Continuous p) (a ε κ : ℝ) :
    transformedHillMonodromy p a ε κ =
      Real.exp (2 * Real.pi * κ) •
        (dampingTransformMatrix κ * dampedHillMonodromy p a ε κ *
          (dampingTransformMatrix κ)⁻¹) := by
  rw [transformedHillMonodromy_def, hillMonodromy_def, ← transformedHillSTM_def,
    dampedHillMonodromy_def, transformedHillSTM_eq_conj hp,
    show κ * (2 * Real.pi - 0) = 2 * Real.pi * κ by ring]

/-- Similarity relation $e^{2\pi\kappa}\Theta(2\pi, 0; a, \epsilon, \kappa) = K(\kappa)^{-1}\,
\Phi(2\pi, 0; a, \epsilon, \kappa)\,K(\kappa)$ at period $2\pi$. -/
theorem exp_two_pi_smul_dampedHillMonodromy_eq_conj {p : ℝ → ℝ} (hp : Continuous p)
    (a ε κ : ℝ) :
    Real.exp (2 * Real.pi * κ) • dampedHillMonodromy p a ε κ =
      (dampingTransformMatrix κ)⁻¹ * transformedHillMonodromy p a ε κ *
        dampingTransformMatrix κ := by
  rw [transformedHillMonodromy_def, hillMonodromy_def, ← transformedHillSTM_def,
    dampedHillMonodromy_def, ← exp_smul_dampedHillSTM_eq_conj hp,
    show κ * (2 * Real.pi - 0) = 2 * Real.pi * κ by ring]

/-- For continuous forcing `p`, the scaled damped monodromy matrix
$e^{2\pi\kappa}\Theta(2\pi, 0; a, \epsilon, \kappa)$ lies in `Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem exp_two_pi_smul_dampedHillMonodromy_mem_symplecticGroup {p : ℝ → ℝ} (hp : Continuous p)
    (a ε κ : ℝ) :
    toSymplecticIdx (Real.exp (2 * Real.pi * κ) • dampedHillMonodromy p a ε κ) ∈
      Matrix.symplecticGroup (Fin 1) ℝ := by
  rw [exp_two_pi_smul_dampedHillMonodromy_eq_conj hp, dampingTransformMatrix_inv,
    toSymplecticIdx_mul, toSymplecticIdx_mul]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (dampingTransformMatrix_mem_symplecticGroup (-κ))
      (transformedHillMonodromy_mem_symplecticGroup hp a ε κ))
    (dampingTransformMatrix_mem_symplecticGroup κ)

/-- Determinant $\det(e^{2\pi\kappa}\Theta(2\pi, 0; a, \epsilon, \kappa)) = 1$. -/
theorem det_exp_two_pi_smul_dampedHillMonodromy {p : ℝ → ℝ} (hp : Continuous p) (a ε κ : ℝ) :
    (Real.exp (2 * Real.pi * κ) • dampedHillMonodromy p a ε κ).det = 1 :=
  (toSymplecticIdx_mem_symplecticGroup_iff _).1
    (exp_two_pi_smul_dampedHillMonodromy_mem_symplecticGroup hp a ε κ)

/-- Trace scaling identity $\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)] = e^{2\pi\kappa}
\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]$. -/
theorem trace_transformedHillMonodromy_eq {p : ℝ → ℝ} (hp : Continuous p) (a ε κ : ℝ) :
    (transformedHillMonodromy p a ε κ).trace =
      Real.exp (2 * Real.pi * κ) * (dampedHillMonodromy p a ε κ).trace := by
  have hKl : (dampingTransformMatrix κ)⁻¹ * dampingTransformMatrix κ = 1 := by
    rw [dampingTransformMatrix_inv, dampingTransformMatrix_mul, neg_add_cancel,
      dampingTransformMatrix_zero]
  rw [transformedHillMonodromy_eq_conj hp, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (dampingTransformMatrix κ * dampedHillMonodromy p a ε κ),
    ← Matrix.mul_assoc, hKl, Matrix.one_mul]

end Papers.arxiv_2408_08390

end
