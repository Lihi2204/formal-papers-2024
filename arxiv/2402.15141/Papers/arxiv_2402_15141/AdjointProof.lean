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

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Setup and Rigorous Variational Proof of the Adjoint Method for Neural ODEs

This module formalizes Section 2 and the variational perturbation proof in Section 3 (Proposition 1
and Lemma 1) of Pipi Hu, *"A note on the adjoint method for neural ordinary differential equation
network"* (`arXiv:2402.15141v1`):

1. **Section 2 (Problem setup)**:
   - Terminal cost functional $\mathcal{L}(t_0, t_f, \theta, z(t_0)) = L(z(t_f))$ subject to the
     neural ODE $\dot{z}(t) = f(t, z(t), \theta(t))$ with parameter-independent initial value
     $z(t_0)$, fixed horizon $[t_0, t_f]$, and time-independent parameter $\theta(t) \equiv \theta$.
   - **Proposition 1** (`proposition_adjoint_method`, `proposition_adjoint_method_of_ode`,
     `hasFDerivAt_terminalCost_of_adjoint_ode`): The backward adjoint ODE
     $\dot{a}(t) = -a(t) \frac{\partial f}{\partial z}\big|_*$ with terminal condition
     $a(t_f) = -\frac{\partial L}{\partial z(t_f)}\big|_*$ yields the compact gradient of the
     Lagrange cost functional
     $\frac{dJ(\theta)}{d\theta} =
       -\int_{t_0}^{t_f} a(t) \frac{\partial f}{\partial \theta}\big|_*\,dt$.
2. **Section 3 (Rigorous perturbation proof)**:
   - **Lemma 1** (`lemma_eta_variational_ode`): Under a parameter perturbation
     $\theta = \theta^* + \epsilon \zeta$, the first-order trajectory perturbation
     $\eta(t) = \frac{d}{d\epsilon}\big|_{\epsilon=0} z_\epsilon(t)$ satisfies the linearized
     variational ODE $\dot{\eta}(t) = f_z|_*(t) \eta(t) + f_\theta|_*(t) \zeta(t)$ with
     $\eta(t_0) = 0$.
   - Term-by-term perturbation analysis of the Lagrange cost $J(\theta) - J(\theta^*)$ via
     integration by parts (`lagrangeCost_sub`, `integral_clm_deriv_by_parts`,
     `lagrangeCost_first_variation_decomposition`,
     `lagrangeCost_first_variation_eq_of_adjoint_ode`).

## Main declarations

- `Papers.arxiv_2402_15141.terminalCost`: terminal loss $L(z(t_f))$ (eq. (1)).
- `Papers.arxiv_2402_15141.lagrangeCost`: Lagrange cost functional $J(\theta, z)$ (eq. (9)).
- `Papers.arxiv_2402_15141.lagrangeCostConst`: Lagrange cost functional for time-independent
  parameter $\theta \in \Theta$.
- `Papers.arxiv_2402_15141.variationalRhs`: linearized variational ODE right-hand side
  $f_z(t)\eta(t) + f_\theta(t)\zeta(t)$ (Lemma 1, eq. (6)).
- `Papers.arxiv_2402_15141.adjointRhs`: backward adjoint ODE right-hand side
  $-(a(t) \circ_L f_z(t))$ (Proposition 1, eq. (2)).
- `Papers.arxiv_2402_15141.adjointGradCLM`: integrated adjoint gradient functional
  $-\int_{t_0}^{t_f} a(t) \circ_L f_\theta(t)\,dt \in \Theta \toL[\mathbb{R}] \mathbb{R}$
  (Proposition 1, eq. (3)).
- `Papers.arxiv_2402_15141.lemma_eta_variational_ode`: Lemma 1.
- `Papers.arxiv_2402_15141.proposition_adjoint_method`: Proposition 1 (general Lagrange form).
- `Papers.arxiv_2402_15141.proposition_adjoint_method_of_ode`: Proposition 1 proved directly from
  the ODE constraint $\dot{z} = f(t, z, \theta)$ and the variational ODE of Lemma 1.

## Source correspondence

- Proposition 1 (`main.tex:93-102`) ↔ `proposition_adjoint_method`,
  `proposition_adjoint_method_of_ode`, `hasFDerivAt_terminalCost_of_adjoint_ode`
- Lemma 1 (`\label{lemma.eta}`, `main.tex:134-154`) ↔ `lemma_eta_variational_ode`,
  `hasDerivAt_ode_rhs_perturbation`, `lemma_eta_initial_zero`, `lemma_eta_from_integral_ode`
- Section 3 perturbation proof (`main.tex:157-212`) ↔ `lagrangeCost_sub`,
  `hasDerivAt_terminalCost_perturbation`, `integral_adjoint_trajectory_sub_by_parts`,
  `integral_adjoint_eta_deriv_by_parts`, `hasDerivAt_lagrangeCost_third_term_pointwise`,
  `lagrangeCost_first_variation_decomposition`, `lagrangeCost_first_variation_eq_of_adjoint_ode`

## Formalization Notes

None in Sections 2–3.
-/

public section

namespace Papers.arxiv_2402_15141

open MeasureTheory Set Filter Topology intervalIntegral

section ProblemSetup

variable {Z Θ : Type*}

/-- Terminal cost functional $\mathcal{L}(t_0, t_f, \theta, z(t_0)) = L(z(t_f))$ of the neural ODE
optimization problem (`main.tex:75-81`). -/
def terminalCost (L : Z → ℝ) (z : ℝ → Z) (tf : ℝ) : ℝ :=
  L (z tf)

@[simp]
theorem terminalCost_apply (L : Z → ℝ) (z : ℝ → Z) (tf : ℝ) :
    terminalCost L z tf = L (z tf) := by rfl

theorem terminalCost_def (L : Z → ℝ) (z : ℝ → Z) (tf : ℝ) :
    terminalCost L z tf = L (z tf) := by rfl

section NormedState

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Lagrange form of the neural ODE cost functional
$J(\theta) = L(z(t_f)) + \int_{t_0}^{t_f} a(t)(\dot{z}(t) - f(t, z(t), \theta(t)))\,dt$,
where the Lagrange multiplier $a(t) \in Z \toL[\mathbb{R}] \mathbb{R}$ represents a row vector
acting on the state space $Z$ (`main.tex:98`, `main.tex:160-164`). -/
noncomputable def lagrangeCost (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) : ℝ :=
  L (z tf) + ∫ t in t₀..tf, a t (z' t - f t (z t) (θ t))

@[simp]
theorem lagrangeCost_apply (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) :
    lagrangeCost L f a t₀ tf θ z z' =
      L (z tf) + ∫ t in t₀..tf, a t (z' t - f t (z t) (θ t)) := by rfl

theorem lagrangeCost_def (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z) :
    lagrangeCost L f a t₀ tf θ z z' =
      L (z tf) + ∫ t in t₀..tf, a t (z' t - f t (z t) (θ t)) := by rfl

/-- Lagrange cost functional specialized to a time-independent control parameter
$\theta(t) \equiv \theta \in \Theta$ (Property 3 of Section 2, `main.tex:88`). -/
noncomputable def lagrangeCostConst (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ : Θ) (z z' : ℝ → Z) : ℝ :=
  lagrangeCost L f a t₀ tf (fun _ ↦ θ) z z'

@[simp]
theorem lagrangeCostConst_apply (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ : Θ) (z z' : ℝ → Z) :
    lagrangeCostConst L f a t₀ tf θ z z' =
      L (z tf) + ∫ t in t₀..tf, a t (z' t - f t (z t) θ) := by rfl

theorem lagrangeCostConst_def (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ : Θ) (z z' : ℝ → Z) :
    lagrangeCostConst L f a t₀ tf θ z z' =
      lagrangeCost L f a t₀ tf (fun _ ↦ θ) z z' := by rfl

/-- Along any trajectory satisfying the ODE constraint $\dot{z}(t) = f(t, z(t), \theta(t))$ on
$[t_0, t_f]$, the Lagrange cost $J(\theta)$ coincides with the terminal cost $L(z(t_f))$. -/
theorem lagrangeCost_eq_terminalCost_of_ode (L : Z → ℝ) (f : ℝ → Z → Θ → Z)
    (a : ℝ → Z →L[ℝ] ℝ) (t₀ tf : ℝ) (θ : ℝ → Θ) (z z' : ℝ → Z)
    (hode : ∀ t ∈ uIcc t₀ tf, z' t = f t (z t) (θ t)) :
    lagrangeCost L f a t₀ tf θ z z' = terminalCost L z tf := by
  simp only [lagrangeCost_apply, terminalCost_apply]
  have hint : ∫ t in t₀..tf, a t (z' t - f t (z t) (θ t)) = ∫ _ in t₀..tf, (0 : ℝ) :=
    integral_congr fun t ht ↦ by rw [hode t ht, sub_self, map_zero]
  rw [hint, intervalIntegral.integral_zero, add_zero]

/-- Right-hand side $-a(t) \frac{\partial f}{\partial z}\big|_*$ of the backward adjoint ODE,
represented as the negated composition $-(a(t) \circ_L f_z(t)) \in Z \toL[\mathbb{R}] \mathbb{R}$
(`main.tex:96`, `main.tex:198`). -/
def adjointRhs (fz : ℝ → Z →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ) (t : ℝ) : Z →L[ℝ] ℝ :=
  -(a t ∘L fz t)

@[simp]
theorem adjointRhs_apply (fz : ℝ → Z →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ) (t : ℝ) (v : Z) :
    adjointRhs fz a t v = -a t (fz t v) := by
  simp [adjointRhs]

theorem adjointRhs_def (fz : ℝ → Z →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ) (t : ℝ) :
    adjointRhs fz a t = -(a t ∘L fz t) := by rfl

end NormedState

section NormedParam

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Linear parameter perturbation $\theta_\epsilon(t) = \theta^*(t) + \epsilon \zeta(t)$
(`main.tex:116-118`). -/
def paramPerturbation (θ₀ ζ : ℝ → Θ) (ε : ℝ) (t : ℝ) : Θ :=
  θ₀ t + ε • ζ t

@[simp]
theorem paramPerturbation_apply (θ₀ ζ : ℝ → Θ) (ε : ℝ) (t : ℝ) :
    paramPerturbation θ₀ ζ ε t = θ₀ t + ε • ζ t := by rfl

theorem paramPerturbation_def (θ₀ ζ : ℝ → Θ) (ε : ℝ) (t : ℝ) :
    paramPerturbation θ₀ ζ ε t = θ₀ t + ε • ζ t := by rfl

theorem paramPerturbation_zero (θ₀ ζ : ℝ → Θ) (t : ℝ) :
    paramPerturbation θ₀ ζ 0 t = θ₀ t := by
  simp [paramPerturbation]

end NormedParam

section NormedBoth

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Right-hand side $f_z|_*(t)\eta(t) + f_\theta|_*(t)\zeta(t)$ of the linearized variational ODE
for the trajectory perturbation $\eta(t)$ (`main.tex:137-140`). -/
def variationalRhs (fz : ℝ → Z →L[ℝ] Z) (fθ : ℝ → Θ →L[ℝ] Z)
    (η : ℝ → Z) (ζ : ℝ → Θ) (t : ℝ) : Z :=
  fz t (η t) + fθ t (ζ t)

@[simp]
theorem variationalRhs_apply (fz : ℝ → Z →L[ℝ] Z) (fθ : ℝ → Θ →L[ℝ] Z)
    (η : ℝ → Z) (ζ : ℝ → Θ) (t : ℝ) :
    variationalRhs fz fθ η ζ t = fz t (η t) + fθ t (ζ t) := by rfl

theorem variationalRhs_def (fz : ℝ → Z →L[ℝ] Z) (fθ : ℝ → Θ →L[ℝ] Z)
    (η : ℝ → Z) (ζ : ℝ → Θ) (t : ℝ) :
    variationalRhs fz fθ η ζ t = fz t (η t) + fθ t (ζ t) := by rfl

/-- First variation $-\int_{t_0}^{t_f} a(t)\bigl(f_\theta|_*(t)\zeta(t)\bigr)\,dt$ of the Lagrange
cost under a time-dependent perturbation $\zeta(t)$ (`main.tex:204`). -/
noncomputable def adjointGradVariation (fθ : ℝ → Θ →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (ζ : ℝ → Θ) : ℝ :=
  -∫ t in t₀..tf, a t (fθ t (ζ t))

@[simp]
theorem adjointGradVariation_apply (fθ : ℝ → Θ →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (ζ : ℝ → Θ) :
    adjointGradVariation fθ a t₀ tf ζ = -∫ t in t₀..tf, a t (fθ t (ζ t)) := by rfl

theorem adjointGradVariation_def (fθ : ℝ → Θ →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (ζ : ℝ → Θ) :
    adjointGradVariation fθ a t₀ tf ζ = -∫ t in t₀..tf, a t (fθ t (ζ t)) := by rfl

/-- Integrated adjoint gradient
$-\int_{t_0}^{t_f} a(t) \frac{\partial f}{\partial \theta}\big|_*\,dt$
as a continuous linear functional in $\Theta \toL[\mathbb{R}] \mathbb{R}$ for time-independent
control parameters (`main.tex:100`, `main.tex:209`). -/
noncomputable def adjointGradCLM (fθ : ℝ → Θ →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) : Θ →L[ℝ] ℝ :=
  -∫ t in t₀..tf, a t ∘L fθ t

theorem adjointGradCLM_def (fθ : ℝ → Θ →L[ℝ] Z) (a : ℝ → Z →L[ℝ] ℝ) (t₀ tf : ℝ) :
    adjointGradCLM fθ a t₀ tf = -∫ t in t₀..tf, a t ∘L fθ t := by rfl

/-- Evaluating `adjointGradCLM` on a constant perturbation direction $\zeta \in \Theta$ moves the
evaluation inside the integral. -/
@[simp]
theorem adjointGradCLM_apply {fθ : ℝ → Θ →L[ℝ] Z} {a : ℝ → Z →L[ℝ] ℝ} {t₀ tf : ℝ}
    (hint : IntervalIntegrable (fun t ↦ a t ∘L fθ t) volume t₀ tf) (ζ : Θ) :
    adjointGradCLM fθ a t₀ tf ζ = -∫ t in t₀..tf, a t (fθ t ζ) := by
  simp only [adjointGradCLM_def, neg_apply]
  rw [ContinuousLinearMap.intervalIntegral_apply hint ζ]
  rfl

end NormedBoth

end ProblemSetup

section VariationalEquation

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The linear parameter perturbation $\epsilon \mapsto \theta^*(t) + \epsilon \zeta(t)$ has
derivative $\zeta(t)$ at any $\epsilon \in \mathbb{R}$. -/
theorem hasDerivAt_paramPerturbation (θ₀ ζ : ℝ → Θ) (ε t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ paramPerturbation θ₀ ζ s t) (ζ t) ε := by
  unfold paramPerturbation
  have h1 : HasDerivAt (fun s : ℝ ↦ s • ζ t) ((1 : ℝ) • ζ t) ε :=
    (hasDerivAt_id ε).smul_const (ζ t)
  rw [one_smul] at h1
  exact h1.const_add (θ₀ t)

/-- Chain-rule derivative of the ODE vector field
$f(t, z_\epsilon(t), \theta^*(t) + \epsilon\zeta(t))$
with respect to the perturbation factor $\epsilon$ at $\epsilon = 0$ (`main.tex:149-152`):
$\frac{d}{d\epsilon}\big|_{\epsilon=0} f(t, z_\epsilon(t), \theta^*(t) + \epsilon\zeta(t))
= f_z|_*(t)\eta(t) + f_\theta|_*(t)\zeta(t)$. -/
theorem hasDerivAt_ode_rhs_perturbation {f : ℝ → Z → Θ → Z} {z : ℝ → ℝ → Z}
    {θ₀ : ℝ → Θ} (ζ : ℝ → Θ) {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z} {η : ℝ → Z} {t : ℝ}
    (hf : HasFDerivAt (fun p : Z × Θ ↦ f t p.1 p.2)
      (fz t ∘L ContinuousLinearMap.fst ℝ Z Θ + fθ t ∘L ContinuousLinearMap.snd ℝ Z Θ)
      (z 0 t, θ₀ t))
    (hz : HasDerivAt (fun ε : ℝ ↦ z ε t) (η t) 0) :
    HasDerivAt (fun ε : ℝ ↦ f t (z ε t) (paramPerturbation θ₀ ζ ε t))
      (variationalRhs fz fθ η ζ t) 0 := by
  have hθ : HasDerivAt (fun ε : ℝ ↦ paramPerturbation θ₀ ζ ε t) (ζ t) 0 :=
    hasDerivAt_paramPerturbation θ₀ ζ 0 t
  have hpair : HasDerivAt (fun ε : ℝ ↦ (z ε t, paramPerturbation θ₀ ζ ε t)) (η t, ζ t) 0 :=
    hz.prodMk hθ
  have hf' : HasFDerivAt (fun p : Z × Θ ↦ f t p.1 p.2)
      (fz t ∘L ContinuousLinearMap.fst ℝ Z Θ + fθ t ∘L ContinuousLinearMap.snd ℝ Z Θ)
      (z 0 t, paramPerturbation θ₀ ζ 0 t) := by
    rwa [paramPerturbation_zero]
  have hcomp : HasDerivAt
      ((fun p : Z × Θ ↦ f t p.1 p.2) ∘ fun ε : ℝ ↦ (z ε t, paramPerturbation θ₀ ζ ε t))
      ((fz t ∘L ContinuousLinearMap.fst ℝ Z Θ + fθ t ∘L ContinuousLinearMap.snd ℝ Z Θ)
        (η t, ζ t)) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hf' hpair
  simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', variationalRhs_apply] using hcomp

/-- **Lemma 1** (`\label{lemma.eta}`, `main.tex:134-154`): The trajectory perturbation
$\eta(t) = \frac{d}{d\epsilon}\big|_{\epsilon=0} z_\epsilon(t)$ induced by the parameter
perturbation $\theta_\epsilon(t) = \theta^*(t) + \epsilon\zeta(t)$ satisfies the linearized
variational ODE
$\dot{\eta}(t) = f_z|_*(t)\eta(t) + f_\theta|_*(t)\zeta(t)$. -/
theorem lemma_eta_variational_ode {f : ℝ → Z → Θ → Z} {z z' : ℝ → ℝ → Z}
    {θ₀ ζ : ℝ → Θ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z} {η : ℝ → Z} {t : ℝ} {η' : Z}
    (hode : ∀ ε : ℝ, z' ε t = f t (z ε t) (paramPerturbation θ₀ ζ ε t))
    (hf : HasFDerivAt (fun p : Z × Θ ↦ f t p.1 p.2)
      (fz t ∘L ContinuousLinearMap.fst ℝ Z Θ + fθ t ∘L ContinuousLinearMap.snd ℝ Z Θ)
      (z 0 t, θ₀ t))
    (hz : HasDerivAt (fun ε : ℝ ↦ z ε t) (η t) 0)
    (hcomm_t : HasDerivAt η η' t)
    (hcomm_ε : HasDerivAt (fun ε : ℝ ↦ z' ε t) η' 0) :
    HasDerivAt η (fz t (η t) + fθ t (ζ t)) t := by
  have hrhs : HasDerivAt (fun ε : ℝ ↦ z' ε t) (variationalRhs fz fθ η ζ t) 0 := by
    have h := hasDerivAt_ode_rhs_perturbation ζ hf hz
    simpa only [← hode] using h
  have hη'_eq : η' = fz t (η t) + fθ t (ζ t) := hcomm_ε.unique hrhs
  rwa [← hη'_eq]

/-- By Property 1 of Section 2 (`main.tex:86`), the initial state $z_\epsilon(t_0) = z_0$ is
independent of the perturbed parameters $\theta_\epsilon$, so the initial trajectory perturbation
vanishes: $\eta(t_0) = 0$. -/
theorem lemma_eta_initial_zero {z : ℝ → ℝ → Z} {η : ℝ → Z} {t₀ : ℝ} {z₀ : Z}
    (hinit : ∀ ε : ℝ, z ε t₀ = z₀)
    (hz : HasDerivAt (fun ε : ℝ ↦ z ε t₀) (η t₀) 0) :
    η t₀ = 0 := by
  have hconst : HasDerivAt (fun ε : ℝ ↦ z ε t₀) 0 0 := by
    simpa only [hinit] using hasDerivAt_const (0 : ℝ) z₀
  exact hz.unique hconst

/-- Integral-equation form of Lemma 1: when the first-order perturbation
$\eta(t)$ satisfies the differentiated integral ODE
$\eta(t) = \int_{t_0}^t (f_z(s)\eta(s) + f_\theta(s)\zeta(s))\,ds$ with continuous integrand,
$\eta(t_0) = 0$ and $\dot{\eta}(t) = f_z(t)\eta(t) + f_\theta(t)\zeta(t)$ at every time $t$. -/
theorem lemma_eta_from_integral_ode [CompleteSpace Z] {fz : ℝ → Z →L[ℝ] Z}
    {fθ : ℝ → Θ →L[ℝ] Z} {η : ℝ → Z} {ζ : ℝ → Θ} {t₀ : ℝ}
    (hcont : Continuous (fun s ↦ fz s (η s) + fθ s (ζ s)))
    (hint_eq : ∀ t : ℝ, η t = ∫ s in t₀..t, (fz s (η s) + fθ s (ζ s))) :
    η t₀ = 0 ∧ ∀ t : ℝ, HasDerivAt η (fz t (η t) + fθ t (ζ t)) t := by
  refine ⟨by rw [hint_eq t₀, integral_same], fun t ↦ ?_⟩
  have hderiv := (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have heq : (fun r ↦ ∫ s in t₀..r, (fz s (η s) + fθ s (ζ s))) = η := by
    ext r; exact (hint_eq r).symm
  rwa [heq] at hderiv

end VariationalEquation

section RigorousPerturbationProof

variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

omit [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] in
/-- **Equation (10)** (`\label{eq.j}`, `main.tex:168-171`): Three-term decomposition of the
Lagrange cost difference $J(\theta) - J(\theta^*)$ into the terminal loss difference, the
trajectory derivative integral difference, and the vector-field integral difference. -/
theorem lagrangeCost_sub (L : Z → ℝ) (f : ℝ → Z → Θ → Z) (a : ℝ → Z →L[ℝ] ℝ)
    (t₀ tf : ℝ) (θ θ_star : ℝ → Θ) (z z' z_star z_star' : ℝ → Z)
    (h1 : IntervalIntegrable (fun t ↦ a t (z' t)) volume t₀ tf)
    (h2 : IntervalIntegrable (fun t ↦ a t (f t (z t) (θ t))) volume t₀ tf)
    (h3 : IntervalIntegrable (fun t ↦ a t (z_star' t)) volume t₀ tf)
    (h4 : IntervalIntegrable (fun t ↦ a t (f t (z_star t) (θ_star t))) volume t₀ tf) :
    lagrangeCost L f a t₀ tf θ z z' - lagrangeCost L f a t₀ tf θ_star z_star z_star' =
      (L (z tf) - L (z_star tf)) +
        (∫ t in t₀..tf, a t (z' t - z_star' t)) -
        (∫ t in t₀..tf, a t (f t (z t) (θ t) - f t (z_star t) (θ_star t))) := by
  simp only [lagrangeCost_apply, map_sub]
  rw [integral_sub h1 h2, integral_sub h3 h4, integral_sub h1 h3, integral_sub h2 h4]
  ring

/-- **Equation (11)** (`\label{eq.first}`, `main.tex:174-176`): First-order expansion of the
terminal loss difference $L(z_\epsilon(t_f)) - L(z^*(t_f))$ with respect to $\epsilon$ at
$\epsilon = 0$. -/
theorem hasDerivAt_terminalCost_perturbation {L : Z → ℝ} {z : ℝ → ℝ → Z} {η : ℝ → Z}
    {Lz : Z →L[ℝ] ℝ} {tf : ℝ}
    (hL : HasFDerivAt L Lz (z 0 tf))
    (hz : HasDerivAt (fun ε : ℝ ↦ z ε tf) (η tf) 0) :
    HasDerivAt (fun ε : ℝ ↦ L (z ε tf) - L (z 0 tf)) (Lz (η tf)) 0 := by
  have hcomp : HasDerivAt (L ∘ fun ε : ℝ ↦ z ε tf) (Lz (η tf)) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hL hz
  exact hcomp.sub_const (L (z 0 tf))

/-- **Integration by parts for a continuous linear functional pairing** $t \mapsto a(t)(w(t))$ on
$[t_0, t_f]$:
$\int_{t_0}^{t_f} a(t)(\dot{w}(t))\,dt = a(t_f)(w(t_f)) - a(t_0)(w(t_0))
- \int_{t_0}^{t_f} \dot{a}(t)(w(t))\,dt$. -/
theorem integral_clm_deriv_by_parts {a a' : ℝ → Z →L[ℝ] ℝ} {w w' : ℝ → Z} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hw : ∀ t ∈ uIcc t₀ tf, HasDerivAt w (w' t) t)
    (hia : IntervalIntegrable (fun t ↦ a' t (w t)) volume t₀ tf)
    (hiw : IntervalIntegrable (fun t ↦ a t (w' t)) volume t₀ tf) :
    ∫ t in t₀..tf, a t (w' t) =
      a tf (w tf) - a t₀ (w t₀) - ∫ t in t₀..tf, a' t (w t) := by
  have hprod : ∀ t ∈ uIcc t₀ tf,
      HasDerivAt (fun s ↦ a s (w s)) (a' t (w t) + a t (w' t)) t :=
    fun t ht ↦ (ha t ht).clm_apply (hw t ht)
  have hftc := integral_eq_sub_of_hasDerivAt hprod (hia.add hiw)
  rw [integral_add hia hiw] at hftc
  linarith

/-- **Equation (12)** (`\label{eq.second}`, `main.tex:178-184`): Integration by parts of the
second term $\int_{t_0}^{t_f} a(t)(\dot{z}(t) - \dot{z}^*(t))\,dt$ using Property 1
($z(t_0) - z^*(t_0) = 0$). -/
theorem integral_adjoint_trajectory_sub_by_parts {a a' : ℝ → Z →L[ℝ] ℝ}
    {z z' z_star z_star' : ℝ → Z} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hz : ∀ t ∈ uIcc t₀ tf, HasDerivAt z (z' t) t)
    (hzs : ∀ t ∈ uIcc t₀ tf, HasDerivAt z_star (z_star' t) t)
    (hinit : z t₀ = z_star t₀)
    (hia : IntervalIntegrable (fun t ↦ a' t (z t - z_star t)) volume t₀ tf)
    (hiw : IntervalIntegrable (fun t ↦ a t (z' t - z_star' t)) volume t₀ tf) :
    ∫ t in t₀..tf, a t (z' t - z_star' t) =
      a tf (z tf - z_star tf) - ∫ t in t₀..tf, a' t (z t - z_star t) := by
  have hparts := integral_clm_deriv_by_parts ha (fun t ht ↦ (hz t ht).sub (hzs t ht)) hia hiw
  simp only [Pi.sub_apply, hinit, sub_self, map_zero, sub_zero] at hparts
  exact hparts

/-- First-order form of **Equation (12)** (`\label{eq.second}`, `main.tex:181`): for a trajectory
perturbation $\eta(t)$ with $\eta(t_0) = 0$,
$\int_{t_0}^{t_f} a(t)(\dot{\eta}(t))\,dt = a(t_f)(\eta(t_f))
- \int_{t_0}^{t_f} \dot{a}(t)(\eta(t))\,dt$. -/
theorem integral_adjoint_eta_deriv_by_parts {a a' : ℝ → Z →L[ℝ] ℝ} {η η' : ℝ → Z} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hη : ∀ t ∈ uIcc t₀ tf, HasDerivAt η (η' t) t)
    (hη₀ : η t₀ = 0)
    (hia : IntervalIntegrable (fun t ↦ a' t (η t)) volume t₀ tf)
    (hiη : IntervalIntegrable (fun t ↦ a t (η' t)) volume t₀ tf) :
    ∫ t in t₀..tf, a t (η' t) =
      a tf (η tf) - ∫ t in t₀..tf, a' t (η t) := by
  have hparts := integral_clm_deriv_by_parts ha hη hia hiη
  simpa only [hη₀, map_zero, sub_zero] using hparts

/-- **Equation (13)** (`\label{eq.third}`, `main.tex:186-189`): Pointwise $\epsilon$-derivative at
$\epsilon = 0$ of the third integrand $-a(t)(f(t, z_\epsilon(t), \theta^*(t)+\epsilon\zeta(t))
- f(t, z^*(t), \theta^*(t)))$. -/
theorem hasDerivAt_lagrangeCost_third_term_pointwise {f : ℝ → Z → Θ → Z} {z : ℝ → ℝ → Z}
    {θ₀ : ℝ → Θ} (ζ : ℝ → Θ) (a : ℝ → Z →L[ℝ] ℝ) {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {η : ℝ → Z} {t : ℝ}
    (hf : HasFDerivAt (fun p : Z × Θ ↦ f t p.1 p.2)
      (fz t ∘L ContinuousLinearMap.fst ℝ Z Θ + fθ t ∘L ContinuousLinearMap.snd ℝ Z Θ)
      (z 0 t, θ₀ t))
    (hz : HasDerivAt (fun ε : ℝ ↦ z ε t) (η t) 0) :
    HasDerivAt
      (fun ε : ℝ ↦ -a t (f t (z ε t) (paramPerturbation θ₀ ζ ε t) - f t (z 0 t) (θ₀ t)))
      (-a t (fz t (η t) + fθ t (ζ t))) 0 := by
  have hrhs := (hasDerivAt_ode_rhs_perturbation ζ hf hz).sub_const (f t (z 0 t) (θ₀ t))
  have hclm : HasDerivAt
      (fun ε : ℝ ↦ a t (f t (z ε t) (paramPerturbation θ₀ ζ ε t) - f t (z 0 t) (θ₀ t)))
      (a t (fz t (η t) + fθ t (ζ t))) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (a t).hasFDerivAt hrhs
  exact hclm.neg

/-- **Equation (14)** (`main.tex:191-194`): Combining the first-order expansions of Equations
(11), (12), and (13) yields the full first variation of the Lagrange cost $J(\theta)$ for an
arbitrary differentiable multiplier $a(t)$. -/
theorem lagrangeCost_first_variation_decomposition {a a' : ℝ → Z →L[ℝ] ℝ}
    {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {η η' : ℝ → Z} {ζ : ℝ → Θ} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hη : ∀ t ∈ uIcc t₀ tf, HasDerivAt η (η' t) t)
    (hη₀ : η t₀ = 0)
    (hia : IntervalIntegrable (fun t ↦ a' t (η t)) volume t₀ tf)
    (hiη : IntervalIntegrable (fun t ↦ a t (η' t)) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ a t (fz t (η t))) volume t₀ tf)
    (hifθ : IntervalIntegrable (fun t ↦ a t (fθ t (ζ t))) volume t₀ tf) :
    Lz (η tf) + (∫ t in t₀..tf, a t (η' t)) -
        (∫ t in t₀..tf, a t (fz t (η t) + fθ t (ζ t))) =
      (a tf + Lz) (η tf) -
        (∫ t in t₀..tf, (a' t + a t ∘L fz t) (η t)) -
        (∫ t in t₀..tf, a t (fθ t (ζ t))) := by
  rw [integral_adjoint_eta_deriv_by_parts ha hη hη₀ hia hiη]
  have hsplit : (fun t ↦ a t (fz t (η t) + fθ t (ζ t))) =
      (fun t ↦ a t (fz t (η t)) + a t (fθ t (ζ t))) := by
    ext t; exact map_add (a t) _ _
  have hcomb : (fun t ↦ (a' t + a t ∘L fz t) (η t)) =
      (fun t ↦ a' t (η t) + a t (fz t (η t))) := by
    ext t; rfl
  rw [hsplit, integral_add hifz hifθ, hcomb, integral_add hia hifz, add_apply]
  ring

/-- **Equations (15)–(16)** (`main.tex:196-205`): When the Lagrange multiplier $a(t)$ is chosen to
satisfy the backward adjoint ODE $\dot{a}(t) = -(a(t) \circ_L f_z(t))$ on $[t_0, t_f]$ with
terminal condition $a(t_f) = -L_z$, all terms involving the trajectory perturbation $\eta(t)$
cancel identically, reducing the first variation of the Lagrange cost to
$-\int_{t_0}^{t_f} a(t)(f_\theta(t)\zeta(t))\,dt$. -/
theorem lagrangeCost_first_variation_eq_of_adjoint_ode {a a' : ℝ → Z →L[ℝ] ℝ}
    {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {η η' : ℝ → Z} {ζ : ℝ → Θ} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hη : ∀ t ∈ uIcc t₀ tf, HasDerivAt η (η' t) t)
    (hη₀ : η t₀ = 0)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hia : IntervalIntegrable (fun t ↦ a' t (η t)) volume t₀ tf)
    (hiη : IntervalIntegrable (fun t ↦ a t (η' t)) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ a t (fz t (η t))) volume t₀ tf)
    (hifθ : IntervalIntegrable (fun t ↦ a t (fθ t (ζ t))) volume t₀ tf) :
    Lz (η tf) + (∫ t in t₀..tf, a t (η' t)) -
        (∫ t in t₀..tf, a t (fz t (η t) + fθ t (ζ t))) =
      adjointGradVariation fθ a t₀ tf ζ := by
  rw [lagrangeCost_first_variation_decomposition ha hη hη₀ hia hiη hifz hifθ,
    hadj_tf, neg_add_cancel, zero_apply]
  have hzero : ∫ t in t₀..tf, (a' t + a t ∘L fz t) (η t) = ∫ _ in t₀..tf, (0 : ℝ) :=
    integral_congr fun t ht ↦ by
      rw [hadj_ode t ht, adjointRhs_def, neg_add_cancel, zero_apply]
  rw [hzero, intervalIntegral.integral_zero, sub_zero, zero_sub, adjointGradVariation_apply]

/-- Directional derivative form of **Proposition 1** (`main.tex:93-102`, `main.tex:204-211`):
for any perturbation family $(\theta_\epsilon, z_\epsilon)$ with $\theta_\epsilon(t) =
\theta^*(t) + \epsilon\zeta(t)$, $z_\epsilon(t_0) = z_0$, and differentiable integral terms, if
$a(t)$ solves the backward adjoint ODE $\dot{a}(t) = -(a(t) \circ_L f_z(t))$ with
$a(t_f) = -L_z$, then the $\epsilon$-derivative of the Lagrange cost at $\epsilon = 0$ is
$-\int_{t_0}^{t_f} a(t)(f_\theta(t)\zeta(t))\,dt$. -/
theorem hasDerivAt_lagrangeCost_perturbation {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ₀ ζ : ℝ → Θ} {z z' : ℝ → ℝ → Z} {η η' : ℝ → Z} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hη : ∀ t ∈ uIcc t₀ tf, HasDerivAt η (η' t) t)
    (hη₀ : η t₀ = 0)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hL : HasFDerivAt L Lz (z 0 tf))
    (hz_tf : HasDerivAt (fun ε : ℝ ↦ z ε tf) (η tf) 0)
    (hint_deriv : HasDerivAt
      (fun ε : ℝ ↦ ∫ t in t₀..tf, a t (z' ε t - f t (z ε t) (paramPerturbation θ₀ ζ ε t)))
      ((∫ t in t₀..tf, a t (η' t)) -
        (∫ t in t₀..tf, a t (fz t (η t) + fθ t (ζ t)))) 0)
    (hia : IntervalIntegrable (fun t ↦ a' t (η t)) volume t₀ tf)
    (hiη : IntervalIntegrable (fun t ↦ a t (η' t)) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ a t (fz t (η t))) volume t₀ tf)
    (hifθ : IntervalIntegrable (fun t ↦ a t (fθ t (ζ t))) volume t₀ tf) :
    HasDerivAt
      (fun ε : ℝ ↦ lagrangeCost L f a t₀ tf (paramPerturbation θ₀ ζ ε) (z ε) (z' ε))
      (adjointGradVariation fθ a t₀ tf ζ) 0 := by
  have h1 : HasDerivAt (L ∘ fun ε : ℝ ↦ z ε tf) (Lz (η tf)) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hL hz_tf
  have hsum := h1.add hint_deriv
  rw [← add_sub_assoc,
    lagrangeCost_first_variation_eq_of_adjoint_ode ha hη hη₀ hadj_ode hadj_tf hia hiη hifz hifθ]
    at hsum
  exact hsum

/-- **Proposition 1: Adjoint method** (`main.tex:93-102`, `main.tex:207-211`):
For a time-independent control parameter $\theta \in \Theta$, if the adjoint multiplier $a(t)$
satisfies the backward ODE $\dot{a}(t) = -(a(t) \circ_L f_z(t))$ on $[t_0, t_f]$ with terminal
condition $a(t_f) = -L_z$, and the trajectory family $\theta \mapsto z(\theta, t)$ has
parameter-independent initial value $z(\theta, t_0) = z_0$ (so the parameter sensitivity
$z_\theta(t) : \Theta \toL[\mathbb{R}] Z$ satisfies $z_\theta(t_0) = 0$) and time derivative
$z'(\theta, t)$ with parameter derivative $z'_\theta(t) : \Theta \toL[\mathbb{R}] Z$, then the
Fréchet derivative of the Lagrange cost $J(\theta) = \mathrm{lagrangeCostConst}\ L\ f\ a\ t_0\
t_f\ \theta\ (z\ \theta)\ (z'\ \theta)$ at $\theta^*$ is
$\frac{dJ(\theta^*)}{d\theta} = -\int_{t_0}^{t_f} a(t) \circ_L f_\theta(t)\,dt$. -/
theorem proposition_adjoint_method {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ_star : Θ} {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z} {t₀ tf : ℝ}
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hzθ_deriv : ∀ ζ : Θ, ∀ t ∈ uIcc t₀ tf, HasDerivAt (fun s ↦ zθ s ζ) (z'θ t ζ) t)
    (hzθ₀ : zθ t₀ = 0)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hL : HasFDerivAt L Lz (z θ_star tf))
    (hz_tf : HasFDerivAt (fun θ ↦ z θ tf) (zθ tf) θ_star)
    (hint_fderiv : HasFDerivAt
      (fun θ ↦ ∫ t in t₀..tf, a t (z' θ t - f t (z θ t) θ))
      ((∫ t in t₀..tf, a t ∘L z'θ t) -
        (∫ t in t₀..tf, (a t ∘L fz t ∘L zθ t + a t ∘L fθ t))) θ_star)
    (hia : ∀ ζ : Θ, IntervalIntegrable (fun t ↦ a' t (zθ t ζ)) volume t₀ tf)
    (hiz' : IntervalIntegrable (fun t ↦ a t ∘L z'θ t) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ a t ∘L fz t ∘L zθ t) volume t₀ tf)
    (hifθ : IntervalIntegrable (fun t ↦ a t ∘L fθ t) volume t₀ tf) :
    HasFDerivAt (fun θ ↦ lagrangeCostConst L f a t₀ tf θ (z θ) (z' θ))
      (adjointGradCLM fθ a t₀ tf) θ_star := by
  have hL_comp : HasFDerivAt (fun θ ↦ L (z θ tf)) (Lz ∘L zθ tf) θ_star :=
    hL.comp θ_star hz_tf
  have htotal := hL_comp.add hint_fderiv
  refine htotal.congr_fderiv ?_
  ext ζ
  have hiη : IntervalIntegrable (fun t ↦ a t (z'θ t ζ)) volume t₀ tf :=
    ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp hiz'.1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp hiz'.2⟩
  have hifz_ζ : IntervalIntegrable (fun t ↦ a t (fz t (zθ t ζ))) volume t₀ tf :=
    ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp hifz.1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp hifz.2⟩
  have hifθ_ζ : IntervalIntegrable (fun t ↦ a t (fθ t ζ)) volume t₀ tf :=
    ⟨(ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp hifθ.1,
      (ContinuousLinearMap.apply ℝ ℝ ζ).integrable_comp hifθ.2⟩
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, adjointGradCLM_apply hifθ]
  rw [ContinuousLinearMap.intervalIntegral_apply hiz' ζ,
    ContinuousLinearMap.intervalIntegral_apply (hifz.add hifθ) ζ]
  have hη₀ : zθ t₀ ζ = 0 := by simp [hzθ₀]
  have hcancel := lagrangeCost_first_variation_eq_of_adjoint_ode ha (hzθ_deriv ζ) hη₀
    hadj_ode hadj_tf (hia ζ) hiη hifz_ζ hifθ_ζ
  simp only [adjointGradVariation_apply] at hcancel
  have hcongr : (∫ x in t₀..tf, (a x ∘L fz x ∘L zθ x + a x ∘L fθ x) ζ) =
      ∫ t in t₀..tf, a t (fz t (zθ t ζ) + fθ t ζ) :=
    integral_congr fun t _ ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [hcongr, ← add_sub_assoc]
  exact hcancel

/-- **Proposition 1 on ODE trajectories** (`main.tex:93-102`):
When every trajectory $z(\theta, \cdot)$ satisfies the ODE constraint
$\dot{z}(\theta, t) = f(t, z(\theta, t), \theta)$ on $[t_0, t_f]$ and its parameter sensitivity
$z_\theta(t) : \Theta \toL[\mathbb{R}] Z$ satisfies the linearized variational ODE of Lemma 1
($\dot{z}_\theta(t) = f_z(t) \circ_L z_\theta(t) + f_\theta(t)$ with $z_\theta(t_0) = 0$), the
Lagrange cost functional $J(\theta)$ has Fréchet derivative
$\frac{dJ(\theta^*)}{d\theta} = -\int_{t_0}^{t_f} a(t) \circ_L f_\theta(t)\,dt$ with no external
integral-differentiability assumption required. -/
theorem proposition_adjoint_method_of_ode {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ_star : Θ} {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z} {t₀ tf : ℝ}
    (hode : ∀ θ : Θ, ∀ t ∈ uIcc t₀ tf, z' θ t = f t (z θ t) θ)
    (hvar : ∀ t ∈ uIcc t₀ tf, z'θ t = fz t ∘L zθ t + fθ t)
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hzθ_deriv : ∀ ζ : Θ, ∀ t ∈ uIcc t₀ tf, HasDerivAt (fun s ↦ zθ s ζ) (z'θ t ζ) t)
    (hzθ₀ : zθ t₀ = 0)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hL : HasFDerivAt L Lz (z θ_star tf))
    (hz_tf : HasFDerivAt (fun θ ↦ z θ tf) (zθ tf) θ_star)
    (hia : ∀ ζ : Θ, IntervalIntegrable (fun t ↦ a' t (zθ t ζ)) volume t₀ tf)
    (hiz' : IntervalIntegrable (fun t ↦ a t ∘L z'θ t) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ a t ∘L fz t ∘L zθ t) volume t₀ tf)
    (hifθ : IntervalIntegrable (fun t ↦ a t ∘L fθ t) volume t₀ tf) :
    HasFDerivAt (fun θ ↦ lagrangeCostConst L f a t₀ tf θ (z θ) (z' θ))
      (adjointGradCLM fθ a t₀ tf) θ_star := by
  have hint_zero : (fun θ ↦ ∫ t in t₀..tf, a t (z' θ t - f t (z θ t) θ)) = fun _ ↦ (0 : ℝ) := by
    ext θ
    have hcongr : ∫ t in t₀..tf, a t (z' θ t - f t (z θ t) θ) = ∫ _ in t₀..tf, (0 : ℝ) :=
      integral_congr fun t ht ↦ by rw [hode θ t ht, sub_self, map_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hfderiv_eq :
      (∫ t in t₀..tf, a t ∘L z'θ t) -
        (∫ t in t₀..tf, (a t ∘L fz t ∘L zθ t + a t ∘L fθ t)) = 0 := by
    rw [sub_eq_zero]
    refine integral_congr fun t ht ↦ ?_
    rw [hvar t ht]
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
  have hint_fderiv : HasFDerivAt
      (fun θ ↦ ∫ t in t₀..tf, a t (z' θ t - f t (z θ t) θ))
      ((∫ t in t₀..tf, a t ∘L z'θ t) -
        (∫ t in t₀..tf, (a t ∘L fz t ∘L zθ t + a t ∘L fθ t))) θ_star := by
    rw [hint_zero, hfderiv_eq]
    exact hasFDerivAt_const (0 : ℝ) θ_star
  exact proposition_adjoint_method ha hzθ_deriv hzθ₀ hadj_ode hadj_tf hL hz_tf
    hint_fderiv hia hiz' hifz hifθ

/-- Under the hypotheses of `proposition_adjoint_method_of_ode`, the terminal cost functional
$\theta \mapsto L(z(\theta, t_f))$ itself has Fréchet derivative
$-\int_{t_0}^{t_f} a(t) \circ_L f_\theta(t)\,dt$ at $\theta^*$. -/
theorem hasFDerivAt_terminalCost_of_adjoint_ode {L : Z → ℝ} {f : ℝ → Z → Θ → Z}
    {a a' : ℝ → Z →L[ℝ] ℝ} {Lz : Z →L[ℝ] ℝ} {fz : ℝ → Z →L[ℝ] Z} {fθ : ℝ → Θ →L[ℝ] Z}
    {θ_star : Θ} {z z' : Θ → ℝ → Z} {zθ z'θ : ℝ → Θ →L[ℝ] Z} {t₀ tf : ℝ}
    (hode : ∀ θ : Θ, ∀ t ∈ uIcc t₀ tf, z' θ t = f t (z θ t) θ)
    (hvar : ∀ t ∈ uIcc t₀ tf, z'θ t = fz t ∘L zθ t + fθ t)
    (ha : ∀ t ∈ uIcc t₀ tf, HasDerivAt a (a' t) t)
    (hzθ_deriv : ∀ ζ : Θ, ∀ t ∈ uIcc t₀ tf, HasDerivAt (fun s ↦ zθ s ζ) (z'θ t ζ) t)
    (hzθ₀ : zθ t₀ = 0)
    (hadj_ode : ∀ t ∈ uIcc t₀ tf, a' t = adjointRhs fz a t)
    (hadj_tf : a tf = -Lz)
    (hL : HasFDerivAt L Lz (z θ_star tf))
    (hz_tf : HasFDerivAt (fun θ ↦ z θ tf) (zθ tf) θ_star)
    (hia : ∀ ζ : Θ, IntervalIntegrable (fun t ↦ a' t (zθ t ζ)) volume t₀ tf)
    (hiz' : IntervalIntegrable (fun t ↦ a t ∘L z'θ t) volume t₀ tf)
    (hifz : IntervalIntegrable (fun t ↦ a t ∘L fz t ∘L zθ t) volume t₀ tf)
    (hifθ : IntervalIntegrable (fun t ↦ a t ∘L fθ t) volume t₀ tf) :
    HasFDerivAt (fun θ ↦ terminalCost L (z θ) tf)
      (adjointGradCLM fθ a t₀ tf) θ_star := by
  have heq : (fun θ ↦ terminalCost L (z θ) tf) =
      (fun θ ↦ lagrangeCostConst L f a t₀ tf θ (z θ) (z' θ)) := by
    ext θ
    exact (lagrangeCost_eq_terminalCost_of_ode L f a t₀ tf (fun _ ↦ θ) (z θ) (z' θ)
      (hode θ)).symm
  rw [heq]
  exact proposition_adjoint_method_of_ode hode hvar ha hzθ_deriv hzθ₀ hadj_ode hadj_tf
    hL hz_tf hia hiz' hifz hifθ

end RigorousPerturbationProof

end Papers.arxiv_2402_15141
