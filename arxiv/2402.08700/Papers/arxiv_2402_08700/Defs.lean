module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon F. Martina-Perez, Isaac B. Breinyn,
   Daniel J. Cohen, Ruth E. Baker, "Optimal control of collective electrotaxis in epithelial
   monolayers", arXiv:2402.08700 (v1), https://arxiv.org/abs/2402.08700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Adaptation-Excitation Model Definitions for Collective Electrotaxis

Core parameter structures, ordinary differential equation systems, matrix representations,
and closed-form step-response expressions for the Erban-Othmer adaptation-excitation model
of epithelial monolayer electrotaxis.

## Main declarations

* `Papers.arxiv_2402_08700.ModelParams`: Positive physiological timescales and force-response
  parameters $(\gamma, \alpha, \tau_e, \tau_a)$.
* `Papers.arxiv_2402_08700.defaultParams`: Calibrated parameter values from the 3 V/cm MDCK
  pulse experiments ($\gamma = 1.765$, $\alpha = 149.92$, $\tau_e = 0.260$, $\tau_a = 2.038$).
* `Papers.arxiv_2402_08700.IsAdaptationExcitationSol`: Differential equations for the effective
  signal $s_{\mathrm{eff}}$ and inhibitor $I$ driven by a scalar electric field $s(t)$.
* `Papers.arxiv_2402_08700.posEffectiveSignal`: Rectified effective signal
  $s_{\mathrm{eff}}^+ = \max(s_{\mathrm{eff}}, 0)$.
* `Papers.arxiv_2402_08700.activeForce`: Active force per unit mass
  $\tilde{F}_{\mathrm{active}} = \alpha s_{\mathrm{eff}}^+$.
* `Papers.arxiv_2402_08700.IsVelocitySol`: Bulk velocity ODE
  $\dot{v} = -\gamma v + \alpha s_{\mathrm{eff}}^+$.
* `Papers.arxiv_2402_08700.systemMatrix`: State matrix $A \in \mathbb{R}^{3 \times 3}$ of
  the linearised $(v, s_{\mathrm{eff}}, I)$ ODE system.
* `Papers.arxiv_2402_08700.inputVec`: Control input vector $(0, \tau_e^{-1} s, \tau_a^{-1} s)^T$.
* `Papers.arxiv_2402_08700.steadyState`: Unique steady state $(0, 0, s)^T$ under constant
  stimulation $s$.
* `Papers.arxiv_2402_08700.IsLinearSystemSol`: Vector ODE
  $\dot{x}(t) = A x(t) + b(s(t))$ on $\mathbb{R}^3$.
* `Papers.arxiv_2402_08700.stepEffectiveSignal`: Closed-form step response $s_{\mathrm{eff}}(t)$
  to unit Heaviside stimulation $s \equiv 1$.
* `Papers.arxiv_2402_08700.stepInhibitor`: Closed-form step response $I(t) = 1 - e^{-t/\tau_a}$
  to unit Heaviside stimulation $s \equiv 1$.
* `Papers.arxiv_2402_08700.peakTime`: Critical timescale
  $\tau_{\max} = (\log \tau_a - \log \tau_e) / (\tau_e^{-1} - \tau_a^{-1})$ maximizing
  $s_{\mathrm{eff}}(t)$.

## Source correspondence

* `main.tex` (`arXiv:2402.08700v1`), Section 3.1
  (`chapter3_eq:EffectiveSignal`, `chapter3_eq:inhibitor`, `chapter3_eq:asymptoticSeff`,
  `chapter3_eq:constantFieldResponse`), Section 3.2 (`chapter3_eq:linearSystem`,
  `chapter3_eq:SimpleInitialCondition`), and Section 3.7 (peak timescale $\tau_{\max}$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08700

open Matrix

/-- Positive kinetic and mechanical parameters $(\gamma, \alpha, \tau_e, \tau_a)$ of the
adaptation-excitation electrotaxis model: viscous substrate friction $\gamma > 0$, active force
responsiveness $\alpha > 0$, excitation timescale $\tau_e > 0$, and adaptation timescale
$\tau_a > 0$. -/
@[ext]
structure ModelParams where
  /-- Viscous substrate friction coefficient $\gamma > 0$. -/
  gamma : ℝ
  /-- Active force responsiveness coefficient $\alpha > 0$. -/
  alpha : ℝ
  /-- Fast excitation timescale $\tau_e > 0$. -/
  tauE : ℝ
  /-- Slow adaptation timescale $\tau_a > 0$. -/
  tauA : ℝ
  /-- Positivity of the friction coefficient $\gamma$. -/
  hgamma : 0 < gamma
  /-- Positivity of the responsiveness coefficient $\alpha$. -/
  halpha : 0 < alpha
  /-- Positivity of the excitation timescale $\tau_e$. -/
  htauE : 0 < tauE
  /-- Positivity of the adaptation timescale $\tau_a$. -/
  htauA : 0 < tauA

/-- Calibrated model parameters from the 3 V/cm MDCK monolayer experiments:
$\gamma = 1.765\,\mathrm{h}^{-1}$, $\alpha = 149.92\,\mu\mathrm{m}/\mathrm{h}^2$,
$\tau_e = 0.260\,\mathrm{h}$, and $\tau_a = 2.038\,\mathrm{h}$. -/
def defaultParams : ModelParams where
  gamma := 1765 / 1000
  alpha := 14992 / 100
  tauE := 260 / 1000
  tauA := 2038 / 1000
  hgamma := by norm_num
  halpha := by norm_num
  htauE := by norm_num
  htauA := by norm_num

@[simp]
lemma defaultParams_gamma : defaultParams.gamma = 1765 / 1000 := rfl

@[simp]
lemma defaultParams_alpha : defaultParams.alpha = 14992 / 100 := rfl

@[simp]
lemma defaultParams_tauE : defaultParams.tauE = 260 / 1000 := rfl

@[simp]
lemma defaultParams_tauA : defaultParams.tauA = 2038 / 1000 := rfl

/-- Predicates asserting that $(s_{\mathrm{eff}}, I)$ solves the Erban-Othmer adaptation-excitation
ODE system $\dot{s}_{\mathrm{eff}} = (s - (s_{\mathrm{eff}} + I)) / \tau_e$ and
$\dot{I} = (s - I) / \tau_a$ everywhere on $\mathbb{R}$. -/
def IsAdaptationExcitationSol (p : ModelParams) (s sEff inh : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt sEff ((s t - (sEff t + inh t)) / p.tauE) t ∧
      HasDerivAt inh ((s t - inh t) / p.tauA) t

lemma isAdaptationExcitationSol_def (p : ModelParams) (s sEff inh : ℝ → ℝ) :
    IsAdaptationExcitationSol p s sEff inh ↔
      ∀ t : ℝ,
        HasDerivAt sEff ((s t - (sEff t + inh t)) / p.tauE) t ∧
          HasDerivAt inh ((s t - inh t) / p.tauA) t :=
  Iff.rfl

/-- Rectified effective signal $s_{\mathrm{eff}}^+ = \max(s_{\mathrm{eff}}, 0)$, enforcing that
monolayers do not reverse migration direction when the electric field is switched off. -/
def posEffectiveSignal (sEff : ℝ) : ℝ :=
  max sEff 0

lemma posEffectiveSignal_def (sEff : ℝ) : posEffectiveSignal sEff = max sEff 0 := rfl

@[simp]
lemma posEffectiveSignal_of_nonneg {sEff : ℝ} (h : 0 ≤ sEff) : posEffectiveSignal sEff = sEff :=
  max_eq_left h

@[simp]
lemma posEffectiveSignal_of_nonpos {sEff : ℝ} (h : sEff ≤ 0) : posEffectiveSignal sEff = 0 :=
  max_eq_right h

/-- Active force per unit mass $\tilde{F}_{\mathrm{active}} = \alpha s_{\mathrm{eff}}^+$ exerted
in the direction of the uniaxial electric field. -/
def activeForce (p : ModelParams) (sEff : ℝ) : ℝ :=
  p.alpha * posEffectiveSignal sEff

lemma activeForce_def (p : ModelParams) (sEff : ℝ) :
    activeForce p sEff = p.alpha * posEffectiveSignal sEff := rfl

@[simp]
lemma activeForce_of_nonpos (p : ModelParams) {sEff : ℝ} (h : sEff ≤ 0) :
    activeForce p sEff = 0 := by
  simp [activeForce, h]

/-- Predicate asserting that the bulk velocity $v$ satisfies the force-balance ODE
$\dot{v} = -\gamma v + \alpha s_{\mathrm{eff}}^+$ everywhere on $\mathbb{R}$. -/
def IsVelocitySol (p : ModelParams) (sEff v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt v (-p.gamma * v t + activeForce p (sEff t)) t

lemma isVelocitySol_def (p : ModelParams) (sEff v : ℝ → ℝ) :
    IsVelocitySol p sEff v ↔
      ∀ t : ℝ, HasDerivAt v (-p.gamma * v t + activeForce p (sEff t)) t :=
  Iff.rfl

/-- Homogeneous coefficient matrix $A \in \mathbb{R}^{3 \times 3}$ of the linearised
$(v, s_{\mathrm{eff}}, I)$ state-space system:
$$A = \begin{pmatrix} -\gamma & \alpha & 0 \\ 0 & -\tau_e^{-1} & -\tau_e^{-1} \\
0 & 0 & -\tau_a^{-1} \end{pmatrix}.$$ -/
def systemMatrix (p : ModelParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.gamma
    | 0, 1 => p.alpha
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => -p.tauE⁻¹
    | 1, 2 => -p.tauE⁻¹
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => -p.tauA⁻¹

@[simp]
lemma systemMatrix_apply (p : ModelParams) (i j : Fin 3) :
    systemMatrix p i j =
      match i, j with
      | 0, 0 => -p.gamma
      | 0, 1 => p.alpha
      | 0, 2 => 0
      | 1, 0 => 0
      | 1, 1 => -p.tauE⁻¹
      | 1, 2 => -p.tauE⁻¹
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => -p.tauA⁻¹ := rfl

/-- Inhomogeneous electric-field input vector
$(0, \tau_e^{-1} s, \tau_a^{-1} s)^T \in \mathbb{R}^3$. -/
def inputVec (p : ModelParams) (s : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    match i with
    | 0 => 0
    | 1 => p.tauE⁻¹ * s
    | 2 => p.tauA⁻¹ * s

@[simp]
lemma inputVec_apply (p : ModelParams) (s : ℝ) (i : Fin 3) :
    inputVec p s i =
      match i with
      | 0 => 0
      | 1 => p.tauE⁻¹ * s
      | 2 => p.tauA⁻¹ * s := rfl

/-- Steady-state vector $(v^\star, s_{\mathrm{eff}}^\star, I^\star) = (0, 0, s)^T \in \mathbb{R}^3$
corresponding to a constant stimulus $s$. -/
def steadyState (s : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    match i with
    | 0 => 0
    | 1 => 0
    | 2 => s

@[simp]
lemma steadyState_apply (s : ℝ) (i : Fin 3) :
    steadyState s i =
      match i with
      | 0 => 0
      | 1 => 0
      | 2 => s := rfl

/-- Predicate asserting that $x : \mathbb{R} \to \mathbb{R}^3$ solves the linear state-space ODE
$\dot{x}(t) = A x(t) + b(s(t))$ everywhere on $\mathbb{R}$. -/
def IsLinearSystemSol (p : ModelParams) (s : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (systemMatrix p *ᵥ x t + inputVec p (s t)) t

lemma isLinearSystemSol_def (p : ModelParams) (s : ℝ → ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsLinearSystemSol p s x ↔
      ∀ t : ℝ, HasDerivAt x (systemMatrix p *ᵥ x t + inputVec p (s t)) t :=
  Iff.rfl

/-- Closed-form effective signal response
$s_{\mathrm{eff}}(t) = \frac{\tau_a}{\tau_a - \tau_e}(e^{-t/\tau_a} - e^{-t/\tau_e})$
under unit Heaviside stimulation $s(t) \equiv 1$ from zero initial state. -/
def stepEffectiveSignal (p : ModelParams) (t : ℝ) : ℝ :=
  (p.tauA / (p.tauA - p.tauE)) * (Real.exp (-t / p.tauA) - Real.exp (-t / p.tauE))

lemma stepEffectiveSignal_def (p : ModelParams) (t : ℝ) :
    stepEffectiveSignal p t =
      (p.tauA / (p.tauA - p.tauE)) * (Real.exp (-t / p.tauA) - Real.exp (-t / p.tauE)) := rfl

@[simp]
lemma stepEffectiveSignal_zero (p : ModelParams) : stepEffectiveSignal p 0 = 0 := by
  simp [stepEffectiveSignal]

/-- Closed-form inhibitor response $I(t) = 1 - e^{-t/\tau_a}$ under unit Heaviside stimulation
$s(t) \equiv 1$ from zero initial state. -/
def stepInhibitor (p : ModelParams) (t : ℝ) : ℝ :=
  1 - Real.exp (-t / p.tauA)

lemma stepInhibitor_def (p : ModelParams) (t : ℝ) :
    stepInhibitor p t = 1 - Real.exp (-t / p.tauA) := rfl

@[simp]
lemma stepInhibitor_zero (p : ModelParams) : stepInhibitor p 0 = 0 := by
  simp [stepInhibitor]

/-- Critical timescale $\tau_{\max} = \frac{\log \tau_a - \log \tau_e}{\tau_e^{-1} - \tau_a^{-1}}$
at which the step-response effective signal $s_{\mathrm{eff}}(t)$ attains its global maximum. -/
def peakTime (p : ModelParams) : ℝ :=
  (Real.log p.tauA - Real.log p.tauE) / (p.tauE⁻¹ - p.tauA⁻¹)

lemma peakTime_def (p : ModelParams) :
    peakTime p = (Real.log p.tauA - Real.log p.tauE) / (p.tauE⁻¹ - p.tauA⁻¹) := rfl

end Papers.arxiv_2402_08700
