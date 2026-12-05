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

public import Papers.arxiv_2402_08700.DistanceOptimalControl

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal-Velocity, Constant-Velocity, Windowed, and Bang-Bang Optimal Control

Pontryagin Hamiltonians, costate differential equations, exact closed-form solutions, smooth
logistic window regularizations, and bang-bang optimality criteria for the remaining four optimal
control formulations of collective electrotaxis in `arXiv:2402.08700v1`:
1. Maximizing terminal monolayer velocity $v(T)$ (Section 3.5).
2. Minimizing integrated squared acceleration $\int_0^T \dot{v}(t)^2\,\mathrm{d}t$ for constant
   bulk cruise velocity, including clipped physical saturation $\min(s^\star, s_{\max})$
   (Section 3.6).
3. Minimizing windowed tracking error $\int_0^T \Phi(t)(v(t) - v^\star)^2\,\mathrm{d}t$ via the
   smooth double-logistic bump $\Phi(t)$ (Section 3.7).
4. Box-constrained bang-bang control $0 \le s(t) \le s_{\max}$ without quadratic charge penalty
   (Section 3.8).

## Main declarations

* `Papers.arxiv_2402_08700.terminalVelObjective`,
  `Papers.arxiv_2402_08700.terminalVelHamiltonian`: Terminal-velocity objective and Hamiltonian.
* `Papers.arxiv_2402_08700.termLamV`, `Papers.arxiv_2402_08700.termLamSeff`,
  `Papers.arxiv_2402_08700.termLamI`: Exact closed-form costates for terminal velocity.
* `Papers.arxiv_2402_08700.termAdjoint_solves`: Verification of the terminal-velocity costate
  ODEs and terminal transversality conditions.
* `Papers.arxiv_2402_08700.constVelObjective`,
  `Papers.arxiv_2402_08700.constVelHamiltonian`: Squared-acceleration objective and Hamiltonian,
  plus zero-trajectory global optimality (`constVelObjective_nonneg_and_zero`).
* `Papers.arxiv_2402_08700.clippedStim`: Physically saturated control
  $s_{\mathrm{phys}}^\star = \min(s^\star, s_{\max})$.
* `Papers.arxiv_2402_08700.smoothBump`, `Papers.arxiv_2402_08700.windowVelHamiltonian`:
  Smooth double-logistic window $\Phi(t) \in (0, 1)$, symmetric window reflection, and windowed
  costate derivations.
* `Papers.arxiv_2402_08700.bangBangHamiltonian`,
  `Papers.arxiv_2402_08700.bangBangHamiltonian_max_on_box`: Control-linear Hamiltonian and exact
  Pontryagin maximization at $s^\star = s_{\max}$ whenever the switching function is positive (and
  at $s^\star = 0$ whenever it is negative).

## Source correspondence

* `main.tex` (`arXiv:2402.08700v1`), Sections 3.5--3.8
  (`chapter3_eq:constantVelProblem`, `chapter3_eq:constantVelocityAdjointV`,
  `chapter3_eq:constantVelocityAdjointSeff`, `chapter3_eq:ConstantVelocityOnIntervalProblem`,
  `chapter3_eq:ConstantVelocityOnIntervalAdjointV`,
  `chapter3_eq:ConstantVelocityOnIntervalAdjointSeff`, `chapter3_eq:BangBangDerivative`).
  In Section 3.5 (`main.tex` lines 290--302), $\dot{v} = -\gamma v + \alpha s_{\mathrm{eff}}$ gives
  $\partial H / \partial s_{\mathrm{eff}} =
  \alpha(1 + \lambda_v) - \tau_e^{-1}\lambda_{s_{\mathrm{eff}}}$, so
  $\dot{\lambda}_{s_{\mathrm{eff}}} =
  -\alpha(1 + \lambda_v) + \tau_e^{-1}\lambda_{s_{\mathrm{eff}}}$, and solving
  $\dot{\lambda}_v = \gamma + \gamma \lambda_v$ with $\lambda_v(T) = 0$ yields
  $\lambda_v(t) = e^{\gamma(t - T)} - 1$ and $\lambda_{s_{\mathrm{eff}}}(t) =
  \frac{\alpha}{\gamma - \tau_e^{-1}}(e^{\tau_e^{-1}(t - T)} - e^{\gamma(t - T)})$ (with rate
  $\gamma$ rather than $\alpha$, which was inadvertently substituted on lines 297 and 301). Full
  details and counterexamples are in `README.md#formalization-notes` and
  `Papers/arxiv_2402_08700/ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08700

open MeasureTheory

private lemma hasDerivAt_exp_linear' (a c t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (a * (u - c))) (Real.exp (a * (t - c)) * a) t := by
  have hlin : HasDerivAt (fun u ↦ a * (u - c)) a t := by
    simpa using ((hasDerivAt_id' t).sub_const c).const_mul a
  exact hlin.exp

private lemma hasDerivAt_exp_mul' (a t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * t) * a) t := by
  have hlin : HasDerivAt (fun u ↦ a * u) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  exact hlin.exp

/-! ### Section 3.5: Optimal Control for Terminal Velocity -/

/-- Running integral representation $E(v, s_{\mathrm{eff}}) = \int_0^T (-\gamma v + \alpha
s_{\mathrm{eff}})\,\mathrm{d}t$ of the terminal velocity $v(T)$ when $v(0) = 0$. -/
def terminalVelObjective (p : ModelParams) (T : ℝ) (v sEff : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (-p.gamma * v t + p.alpha * sEff t)

lemma terminalVelObjective_def (p : ModelParams) (T : ℝ) (v sEff : ℝ → ℝ) :
    terminalVelObjective p T v sEff =
      ∫ t in (0 : ℝ)..T, (-p.gamma * v t + p.alpha * sEff t) := rfl

/-- Fundamental theorem of calculus link: for any linearised trajectory with $v(0) = 0$ and
continuous $s_{\mathrm{eff}}$, `terminalVelObjective p T v sEff = v T`. -/
theorem terminalVelObjective_eq_terminal (p : ModelParams) {T : ℝ} {v sEff : ℝ → ℝ}
    (hv : ∀ t : ℝ, HasDerivAt v (-p.gamma * v t + p.alpha * sEff t) t)
    (hv0 : v 0 = 0) (hsEff : Continuous sEff) :
    terminalVelObjective p T v sEff = v T := by
  have hv_diff : Differentiable ℝ v := fun t ↦ (hv t).differentiableAt
  have hv_cont : Continuous v := hv_diff.continuous
  have hrhs_cont : Continuous (fun t ↦ -p.gamma * v t + p.alpha * sEff t) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hv t) (hrhs_cont.intervalIntegrable 0 T)
  simpa [terminalVelObjective, hv0] using hftc

/-- Pontryagin Hamiltonian for maximizing terminal velocity $v(T) = \int_0^T \dot{v}\,\mathrm{d}t$
under the quadratic charge constraint:
$$H = (-\gamma v + \alpha s_{\mathrm{eff}}) + \lambda_v (-\gamma v + \alpha s_{\mathrm{eff}})
  + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} (s - s_{\mathrm{eff}} - I)
  + \tau_a^{-1} \lambda_I (s - I) - \mu_z s^2.$$ -/
def terminalVelHamiltonian (p : ModelParams) (v sEff inh s lamV lamSeff lamI muZ : ℝ) : ℝ :=
  (-p.gamma * v + p.alpha * sEff) + lamV * (-p.gamma * v + p.alpha * sEff) +
    p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
    p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2

lemma terminalVelHamiltonian_def (p : ModelParams) (v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    terminalVelHamiltonian p v sEff inh s lamV lamSeff lamI muZ =
      (-p.gamma * v + p.alpha * sEff) + lamV * (-p.gamma * v + p.alpha * sEff) +
        p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
        p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2 := rfl

/-- Partial derivatives of `terminalVelHamiltonian` with respect to $(v, s_{\mathrm{eff}}, I)$:
$-\partial H / \partial v = \gamma + \gamma \lambda_v$,
$-\partial H / \partial s_{\mathrm{eff}} =
-\alpha(1 + \lambda_v) + \tau_e^{-1}\lambda_{s_{\mathrm{eff}}}$, and
$-\partial H / \partial I = \tau_e^{-1}\lambda_{s_{\mathrm{eff}}} + \tau_a^{-1}\lambda_I$. -/
theorem hasDerivAt_terminalVelHamiltonian_state (p : ModelParams)
    (v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    HasDerivAt (fun x ↦ terminalVelHamiltonian p x sEff inh s lamV lamSeff lamI muZ)
        (-p.gamma - p.gamma * lamV) v ∧
      HasDerivAt (fun x ↦ terminalVelHamiltonian p v x inh s lamV lamSeff lamI muZ)
        (p.alpha * (1 + lamV) - p.tauE⁻¹ * lamSeff) sEff ∧
      HasDerivAt (fun x ↦ terminalVelHamiltonian p v sEff x s lamV lamSeff lamI muZ)
        (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI) inh := by
  refine ⟨?_, ?_, ?_⟩
  · let c := (1 + lamV) * (p.alpha * sEff) + p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
      p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (-p.gamma - p.gamma * lamV) * x + c)
        (-p.gamma - p.gamma * lamV) v := by
      simpa using ((hasDerivAt_id' v).const_mul (-p.gamma - p.gamma * lamV)).add_const c
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [terminalVelHamiltonian, c]
    ring
  · let c := -(1 + lamV) * p.gamma * v + p.tauE⁻¹ * lamSeff * (s - inh) +
      p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (p.alpha * (1 + lamV) - p.tauE⁻¹ * lamSeff) * x + c)
        (p.alpha * (1 + lamV) - p.tauE⁻¹ * lamSeff) sEff := by
      simpa using
        ((hasDerivAt_id' sEff).const_mul (p.alpha * (1 + lamV) - p.tauE⁻¹ * lamSeff)).add_const c
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [terminalVelHamiltonian, c]
    ring
  · let c := (1 + lamV) * (-p.gamma * v + p.alpha * sEff) + p.tauE⁻¹ * lamSeff * (s - sEff) +
      p.tauA⁻¹ * lamI * s - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI) * x + c)
        (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI) inh := by
      simpa using
        ((hasDerivAt_id' inh).const_mul (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI)).add_const c
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [terminalVelHamiltonian, c]
    ring

/-- Predicate asserting that $(\lambda_v, \lambda_{s_{\mathrm{eff}}}, \lambda_I, \mu)$ solves the
exact terminal-velocity costate ODEs derived from `terminalVelHamiltonian` with terminal conditions
$\lambda_\bullet(T) = 0$. -/
def IsTerminalVelAdjointSol (p : ModelParams) (T : ℝ) (lamV lamSeff lamI mu : ℝ → ℝ) : Prop :=
  (∀ t : ℝ,
    HasDerivAt lamV (p.gamma + p.gamma * lamV t) t ∧
      HasDerivAt lamSeff (-p.alpha * (1 + lamV t) + p.tauE⁻¹ * lamSeff t) t ∧
      HasDerivAt lamI (p.tauE⁻¹ * lamSeff t + p.tauA⁻¹ * lamI t) t ∧
      HasDerivAt mu 0 t) ∧
    lamV T = 0 ∧ lamSeff T = 0 ∧ lamI T = 0

/-- Exact closed-form velocity costate $\lambda_v(t) = e^{\gamma(t - T)} - 1$ for terminal-velocity
maximization. -/
def termLamV (p : ModelParams) (T t : ℝ) : ℝ :=
  Real.exp (p.gamma * (t - T)) - 1

@[simp]
lemma termLamV_terminal (p : ModelParams) (T : ℝ) : termLamV p T T = 0 := by
  simp [termLamV]

/-- Exact closed-form effective-signal costate
$\lambda_{s_{\mathrm{eff}}}(t) = \frac{\alpha}{\gamma - \tau_e^{-1}}
(e^{\tau_e^{-1}(t - T)} - e^{\gamma(t - T)})$ for terminal-velocity maximization when
$\gamma \ne \tau_e^{-1}$. -/
def termLamSeff (p : ModelParams) (T t : ℝ) : ℝ :=
  (p.alpha / (p.gamma - p.tauE⁻¹)) *
    (Real.exp (p.tauE⁻¹ * (t - T)) - Real.exp (p.gamma * (t - T)))

@[simp]
lemma termLamSeff_terminal (p : ModelParams) (T : ℝ) : termLamSeff p T T = 0 := by
  simp [termLamSeff]

/-- Terminal constant $C_I$ for the terminal-velocity inhibitor costate. -/
def termConstI (p : ModelParams) (T : ℝ) : ℝ :=
  -p.tauE⁻¹ * ∫ ξ in (0 : ℝ)..T, termLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)

/-- Exact closed-form inhibitor costate $\lambda_I(t)$ for terminal-velocity maximization. -/
def termLamI (p : ModelParams) (T t : ℝ) : ℝ :=
  Real.exp (p.tauA⁻¹ * t) *
    (p.tauE⁻¹ * (∫ ξ in (0 : ℝ)..t, termLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) +
      termConstI p T)

@[simp]
lemma termLamI_terminal (p : ModelParams) (T : ℝ) : termLamI p T T = 0 := by
  simp only [termLamI, termConstI]
  ring

private lemma continuous_termLamSeff (p : ModelParams) (T : ℝ) :
    Continuous (termLamSeff p T) := by
  unfold termLamSeff
  fun_prop

/-- Closed-form terminal-velocity costates `(termLamV p T, termLamSeff p T, termLamI p T,
fun _ ↦ muStar)` satisfy `IsTerminalVelAdjointSol` whenever $\gamma \ne \tau_e^{-1}$. -/
theorem termAdjoint_solves (p : ModelParams) (hge : p.gamma ≠ p.tauE⁻¹) (T muStar : ℝ) :
    IsTerminalVelAdjointSol p T (termLamV p T) (termLamSeff p T) (termLamI p T)
      (fun _ ↦ muStar) := by
  have hsub : p.gamma - p.tauE⁻¹ ≠ 0 := sub_ne_zero.mpr hge
  refine ⟨fun t ↦ ⟨?_, ?_, ?_, hasDerivAt_const t muStar⟩,
    termLamV_terminal p T, termLamSeff_terminal p T, termLamI_terminal p T⟩
  · have hexp := hasDerivAt_exp_linear' p.gamma T t
    refine (hexp.sub_const (1 : ℝ)).congr_deriv ?_
    simp only [termLamV]
    ring
  · have hexpE := hasDerivAt_exp_linear' p.tauE⁻¹ T t
    have hexpG := hasDerivAt_exp_linear' p.gamma T t
    have hmain := (hexpE.sub hexpG).const_mul (p.alpha / (p.gamma - p.tauE⁻¹))
    refine hmain.congr_deriv ?_
    simp only [termLamV, termLamSeff]
    set EG := Real.exp (p.gamma * (t - T))
    set EE := Real.exp (p.tauE⁻¹ * (t - T))
    set k := p.tauE⁻¹
    have hksub : p.gamma - k ≠ 0 := hsub
    field_simp [hksub]
    ring
  · have hcont : Continuous (fun ξ ↦ termLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) :=
      (continuous_termLamSeff p T).mul (by fun_prop)
    have hint : HasDerivAt
        (fun u ↦ ∫ ξ in (0 : ℝ)..u, termLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ))
        (termLamSeff p T t * Real.exp (-p.tauA⁻¹ * t)) t :=
      (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hbracket : HasDerivAt
        (fun u ↦ p.tauE⁻¹ * (∫ ξ in (0 : ℝ)..u, termLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) +
          termConstI p T)
        (p.tauE⁻¹ * (termLamSeff p T t * Real.exp (-p.tauA⁻¹ * t))) t :=
      (hint.const_mul p.tauE⁻¹).add_const (termConstI p T)
    have hexpA := hasDerivAt_exp_mul' p.tauA⁻¹ t
    have hprod := hexpA.mul hbracket
    refine hprod.congr_deriv ?_
    have hcancel : Real.exp (p.tauA⁻¹ * t) * Real.exp (-p.tauA⁻¹ * t) = 1 := by
      rw [← Real.exp_add]
      have : p.tauA⁻¹ * t + -p.tauA⁻¹ * t = 0 := by ring
      rw [this, Real.exp_zero]
    simp only [termLamI]
    set J := ∫ ξ in (0 : ℝ)..t, termLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)
    calc
      Real.exp (p.tauA⁻¹ * t) * p.tauA⁻¹ * (p.tauE⁻¹ * J + termConstI p T) +
          Real.exp (p.tauA⁻¹ * t) *
            (p.tauE⁻¹ * (termLamSeff p T t * Real.exp (-p.tauA⁻¹ * t)))
        = p.tauE⁻¹ * termLamSeff p T t * (Real.exp (p.tauA⁻¹ * t) * Real.exp (-p.tauA⁻¹ * t)) +
            p.tauA⁻¹ * (Real.exp (p.tauA⁻¹ * t) * (p.tauE⁻¹ * J + termConstI p T)) := by
            ring
      _ = p.tauE⁻¹ * termLamSeff p T t +
            p.tauA⁻¹ * (Real.exp (p.tauA⁻¹ * t) * (p.tauE⁻¹ * J + termConstI p T)) := by
            rw [hcancel, mul_one]

/-- Positivity of `termLamSeff` for $t < T$: because $e^{\tau_e^{-1}(t - T)} - e^{\gamma(t - T)}$
and $\gamma - \tau_e^{-1}$ always have the same sign for $t < T$, $\lambda_{s_{\mathrm{eff}}}(t)$
is strictly positive for all $t < T$. -/
theorem termLamSeff_pos_of_lt (p : ModelParams) (hge : p.gamma ≠ p.tauE⁻¹) {T t : ℝ}
    (ht : t < T) : 0 < termLamSeff p T t := by
  have hneg : t - T < 0 := sub_neg.mpr ht
  simp only [termLamSeff]
  rcases lt_trichotomy p.gamma p.tauE⁻¹ with hlt | heq | hgt
  · have hden : p.gamma - p.tauE⁻¹ < 0 := sub_neg.mpr hlt
    have hexp : Real.exp (p.tauE⁻¹ * (t - T)) < Real.exp (p.gamma * (t - T)) := by
      apply Real.exp_lt_exp.mpr
      exact mul_lt_mul_of_neg_right hlt hneg
    exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg p.halpha hden) (sub_neg.mpr hexp)
  · exact absurd heq hge
  · have hden : 0 < p.gamma - p.tauE⁻¹ := sub_pos.mpr hgt
    have hexp : Real.exp (p.gamma * (t - T)) < Real.exp (p.tauE⁻¹ * (t - T)) := by
      apply Real.exp_lt_exp.mpr
      exact mul_lt_mul_of_neg_right hgt hneg
    exact mul_pos (div_pos p.halpha hden) (sub_pos.mpr hexp)

/-- Unnormalized switching function $\Psi_{\mathrm{term}}(t) =
\tau_e^{-1} \lambda_{s_{\mathrm{eff}}}(t) + \tau_a^{-1} \lambda_I(t)$ for terminal-velocity
maximization. -/
def termSwitchingSignal (p : ModelParams) (T t : ℝ) : ℝ :=
  p.tauE⁻¹ * termLamSeff p T t + p.tauA⁻¹ * termLamI p T t

/-- Closed-form optimal electric-field profile $S_{\mathrm{term}}^\star(t)$ for terminal-velocity
maximization:
$$S_{\mathrm{term}}^\star(t) = \frac{1}{2\mu_\star}\left(\tau_e^{-1} \lambda_{s_{\mathrm{eff}}}(t)
  + \tau_a^{-1} \lambda_I(t)\right).$$ -/
def termOptimalStim (p : ModelParams) (T muStar t : ℝ) : ℝ :=
  optimalStimFormula p muStar (termLamSeff p T t) (termLamI p T t)

/-- Normalizing Lagrange multiplier $\mu_\star$ for terminal-velocity maximization matching the
prescribed charge budget $s_{\mathrm{budget}} > 0$. -/
def termMuStar (p : ModelParams) (T sBudget : ℝ) : ℝ :=
  Real.sqrt ((∫ t in (0 : ℝ)..T, (termSwitchingSignal p T t) ^ 2) / sBudget) / 2

/-- Whenever $\int_0^T \Psi_{\mathrm{term}}(t)^2\,\mathrm{d}t > 0$ and $s_{\mathrm{budget}} > 0$,
`termMuStar p T sBudget > 0` and `termOptimalStim` satisfies the exact quadratic charge budget
$\int_0^T S_{\mathrm{term}}^\star(t)^2\,\mathrm{d}t = s_{\mathrm{budget}}$. -/
theorem chargeIntegral_termOptimalStim (p : ModelParams) {T sBudget : ℝ}
    (hB : 0 < sBudget)
    (hE : 0 < ∫ t in (0 : ℝ)..T, (termSwitchingSignal p T t) ^ 2) :
    0 < termMuStar p T sBudget ∧
      chargeIntegral (termOptimalStim p T (termMuStar p T sBudget)) T = sBudget := by
  set E := ∫ t in (0 : ℝ)..T, (termSwitchingSignal p T t) ^ 2
  have hdiv : 0 < E / sBudget := div_pos hE hB
  have hmu : 0 < termMuStar p T sBudget := div_pos (Real.sqrt_pos.mpr hdiv) two_pos
  refine ⟨hmu, ?_⟩
  have hsq : ∀ t, (termOptimalStim p T (termMuStar p T sBudget) t) ^ 2 =
      (1 / (2 * termMuStar p T sBudget) ^ 2) * (termSwitchingSignal p T t) ^ 2 := by
    intro t
    simp only [termOptimalStim, optimalStimFormula_def, termSwitchingSignal]
    ring
  rw [chargeIntegral_def]
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul]
  change (1 / (2 * termMuStar p T sBudget) ^ 2) * E = sBudget
  have hdenom : (2 * termMuStar p T sBudget) ^ 2 = E / sBudget := by
    simp only [termMuStar]
    have hcancel : 2 * (Real.sqrt (E / sBudget) / 2) = Real.sqrt (E / sBudget) := by ring
    rw [hcancel, Real.sq_sqrt (le_of_lt hdiv)]
  rw [hdenom]
  have hE_ne : E ≠ 0 := ne_of_gt hE
  have hB_ne : sBudget ≠ 0 := ne_of_gt hB
  field_simp

/-! ### Section 3.6: Optimal Control for Constant Velocity & Clipped Control -/

/-- Squared-acceleration functional $E(\dot{v}) = \int_0^T (-\gamma v + \alpha s_{\mathrm{eff}})^2
\,\mathrm{d}t$ measuring velocity variations over $[0, T]$. -/
def constVelObjective (p : ModelParams) (T : ℝ) (v sEff : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (-p.gamma * v t + p.alpha * sEff t) ^ 2

/-- For $0 \le T$, `constVelObjective` is non-negative and vanishes identically on the zero state
$(v, s_{\mathrm{eff}}) = (0, 0)$, confirming the paper's observation in Section 3.7 that omitting
a non-zero terminal velocity target yields the trivial zero velocity trajectory when $v(0) = 0$. -/
theorem constVelObjective_nonneg_and_zero (p : ModelParams) {T : ℝ} (hT : 0 ≤ T)
    (v sEff : ℝ → ℝ) :
    0 ≤ constVelObjective p T v sEff ∧ constVelObjective p T (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  refine ⟨?_, ?_⟩
  · exact intervalIntegral.integral_nonneg hT (fun t _ ↦ sq_nonneg _)
  · simp [constVelObjective]

/-- Pontryagin Hamiltonian for the squared-acceleration functional
$E(\dot{v}) = \int_0^T (-\gamma v + \alpha s_{\mathrm{eff}})^2\,\mathrm{d}t$ under the sign
convention of Section 3.6 (`chapter3_eq:constantVelocityAdjointV`--`Seff`):
$$H = (-\gamma v + \alpha s_{\mathrm{eff}})^2 + \lambda_v (-\gamma v + \alpha s_{\mathrm{eff}})
  + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} (s - s_{\mathrm{eff}} - I)
  + \tau_a^{-1} \lambda_I (s - I) - \mu_z s^2.$$ -/
def constVelHamiltonian (p : ModelParams) (v sEff inh s lamV lamSeff lamI muZ : ℝ) : ℝ :=
  (-p.gamma * v + p.alpha * sEff) ^ 2 + lamV * (-p.gamma * v + p.alpha * sEff) +
    p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
    p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2

/-- Exact costate derivatives $-\partial H / \partial v =
2\gamma(-\gamma v + \alpha s_{\mathrm{eff}}) + \gamma \lambda_v$ and
$-\partial H / \partial s_{\mathrm{eff}} =
-2\alpha(-\gamma v + \alpha s_{\mathrm{eff}}) - \alpha \lambda_v +
\tau_e^{-1}\lambda_{s_{\mathrm{eff}}}$, matching Equations
`chapter3_eq:constantVelocityAdjointV` and `chapter3_eq:constantVelocityAdjointSeff`. -/
theorem hasDerivAt_constVelHamiltonian_state (p : ModelParams)
    (v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    HasDerivAt (fun x ↦ constVelHamiltonian p x sEff inh s lamV lamSeff lamI muZ)
        (-(2 * p.gamma * (-p.gamma * v + p.alpha * sEff) + p.gamma * lamV)) v ∧
      HasDerivAt (fun x ↦ constVelHamiltonian p v x inh s lamV lamSeff lamI muZ)
        (-(-2 * p.alpha * (-p.gamma * v + p.alpha * sEff) - p.alpha * lamV +
          p.tauE⁻¹ * lamSeff)) sEff := by
  refine ⟨?_, ?_⟩
  · have hacc : HasDerivAt (fun x ↦ -p.gamma * x + p.alpha * sEff) (-p.gamma) v := by
      simpa using ((hasDerivAt_id' v).const_mul (-p.gamma)).add_const (p.alpha * sEff)
    have hsq := hacc.pow 2
    have hlam := hacc.const_mul lamV
    have hsum := (hsq.add hlam).add_const
      (p.tauE⁻¹ * lamSeff * (s - sEff - inh) + p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [constVelHamiltonian, Pi.add_apply, Pi.pow_apply]
      ring
    · norm_num
      ring
  · have hacc : HasDerivAt (fun x ↦ -p.gamma * v + p.alpha * x) p.alpha sEff := by
      simpa using ((hasDerivAt_id' sEff).const_mul p.alpha).const_add (-p.gamma * v)
    have hsq := hacc.pow 2
    have hlam := hacc.const_mul lamV
    have hlin : HasDerivAt (fun x ↦ p.tauE⁻¹ * lamSeff * (s - x - inh))
        (-p.tauE⁻¹ * lamSeff) sEff := by
      have h1 : HasDerivAt (fun x ↦ -p.tauE⁻¹ * lamSeff * x + p.tauE⁻¹ * lamSeff * (s - inh))
          (-p.tauE⁻¹ * lamSeff) sEff := by
        simpa using
          ((hasDerivAt_id' sEff).const_mul (-p.tauE⁻¹ * lamSeff)).add_const
            (p.tauE⁻¹ * lamSeff * (s - inh))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    have hsum := ((hsq.add hlam).add hlin).add_const (p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · simp only [constVelHamiltonian, Pi.add_apply, Pi.pow_apply]
      ring
    · norm_num
      ring

/-- Physically clipped electric-field stimulation
$s_{\mathrm{phys}}^\star = \min(s^\star, s_{\max})$ enforcing physiological upper tolerance
$s_{\max}$. -/
def clippedStim (sMax : ℝ) (sStar : ℝ → ℝ) (t : ℝ) : ℝ :=
  min (sStar t) sMax

lemma clippedStim_le_sMax (sMax : ℝ) (sStar : ℝ → ℝ) (t : ℝ) :
    clippedStim sMax sStar t ≤ sMax :=
  min_le_right _ _

@[simp]
lemma clippedStim_eq_self {sMax : ℝ} {sStar : ℝ → ℝ} {t : ℝ} (h : sStar t ≤ sMax) :
    clippedStim sMax sStar t = sStar t :=
  min_eq_left h

/-! ### Section 3.7: Constant Velocity During a Small Time Interval -/

/-- Smooth double-logistic window function
$$\Phi(t) = \frac{1}{1 + \exp(-(t - t_1)/\varepsilon)} \cdot
  \frac{1}{1 + \exp(-(t_2 - t)/\varepsilon)}$$
approximating the indicator function $\mathbf{1}_{[t_1, t_2]}(t)$. -/
def smoothBump (t1 t2 eps t : ℝ) : ℝ :=
  (1 / (1 + Real.exp (-(t - t1) / eps))) * (1 / (1 + Real.exp (-(t2 - t) / eps)))

lemma smoothBump_def (t1 t2 eps t : ℝ) :
    smoothBump t1 t2 eps t =
      (1 / (1 + Real.exp (-(t - t1) / eps))) * (1 / (1 + Real.exp (-(t2 - t) / eps))) := rfl

/-- Strict bounds $0 < \Phi(t) < 1$ for every $t, t_1, t_2, \varepsilon \in \mathbb{R}$. -/
theorem smoothBump_mem_Ioo (t1 t2 eps t : ℝ) :
    0 < smoothBump t1 t2 eps t ∧ smoothBump t1 t2 eps t < 1 := by
  have he1 : 0 < Real.exp (-(t - t1) / eps) := Real.exp_pos _
  have he2 : 0 < Real.exp (-(t2 - t) / eps) := Real.exp_pos _
  have hd1 : 1 < 1 + Real.exp (-(t - t1) / eps) := by linarith
  have hd2 : 1 < 1 + Real.exp (-(t2 - t) / eps) := by linarith
  have hf1_pos : 0 < 1 / (1 + Real.exp (-(t - t1) / eps)) := div_pos one_pos (by linarith)
  have hf2_pos : 0 < 1 / (1 + Real.exp (-(t2 - t) / eps)) := div_pos one_pos (by linarith)
  have hf1_lt : 1 / (1 + Real.exp (-(t - t1) / eps)) < 1 :=
    (div_lt_one (by linarith)).mpr hd1
  have hf2_lt : 1 / (1 + Real.exp (-(t2 - t) / eps)) < 1 :=
    (div_lt_one (by linarith)).mpr hd2
  simp only [smoothBump]
  refine ⟨mul_pos hf1_pos hf2_pos, ?_⟩
  calc
    (1 / (1 + Real.exp (-(t - t1) / eps))) * (1 / (1 + Real.exp (-(t2 - t) / eps)))
      < 1 * (1 / (1 + Real.exp (-(t2 - t) / eps))) := mul_lt_mul_of_pos_right hf1_lt hf2_pos
    _ < 1 * 1 := mul_lt_mul_of_pos_left hf2_lt one_pos
    _ = 1 := mul_one 1

/-- Reflection symmetry: for the symmetric window $t_2 = T - t_1$, $\Phi(T - t) = \Phi(t)$. -/
theorem smoothBump_symm (T t1 eps t : ℝ) :
    smoothBump t1 (T - t1) eps (T - t) = smoothBump t1 (T - t1) eps t := by
  simp only [smoothBump]
  have h1 : -(T - t - t1) = -(T - t1 - t) := by ring
  have h2 : -(T - t1 - (T - t)) = -(t - t1) := by ring
  rw [h1, h2, mul_comm]

/-- Windowed constant-velocity tracking functional
$E(v) = \int_0^T \Phi(t) (v(t) - v^\star)^2\,\mathrm{d}t$. -/
def windowVelObjective (T t1 t2 eps vStar : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, smoothBump t1 t2 eps t * (v t - vStar) ^ 2

/-- Maximization Hamiltonian for the windowed tracking problem:
$$H = -\Phi(t)(v - v^\star)^2 + \lambda_v (-\gamma v + \alpha s_{\mathrm{eff}})
  + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} (s - s_{\mathrm{eff}} - I)
  + \tau_a^{-1} \lambda_I (s - I) - \mu_z s^2.$$ -/
def windowVelHamiltonian (p : ModelParams) (phi vStar v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    ℝ :=
  -phi * (v - vStar) ^ 2 + lamV * (-p.gamma * v + p.alpha * sEff) +
    p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
    p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2

/-- Exact costate derivatives $-\partial H / \partial v = \Phi(t) \cdot 2(v - v^\star) + \gamma
\lambda_v$ and $-\partial H / \partial s_{\mathrm{eff}} = -\alpha \lambda_v + \tau_e^{-1}
\lambda_{s_{\mathrm{eff}}}$, matching Equations `chapter3_eq:ConstantVelocityOnIntervalAdjointV`
and `chapter3_eq:ConstantVelocityOnIntervalAdjointSeff`. -/
theorem hasDerivAt_windowVelHamiltonian_state (p : ModelParams)
    (phi vStar v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    HasDerivAt (fun x ↦ windowVelHamiltonian p phi vStar x sEff inh s lamV lamSeff lamI muZ)
        (-(phi * (2 * (v - vStar)) + p.gamma * lamV)) v ∧
      HasDerivAt (fun x ↦ windowVelHamiltonian p phi vStar v x inh s lamV lamSeff lamI muZ)
        (-(-p.alpha * lamV + p.tauE⁻¹ * lamSeff)) sEff := by
  refine ⟨?_, ?_⟩
  · have hsq : HasDerivAt (fun x ↦ -phi * (x - vStar) ^ 2)
        (-phi * (2 * (v - vStar) ^ 1 * 1)) v :=
      (((hasDerivAt_id' v).sub_const vStar).pow 2).const_mul (-phi)
    have hlin : HasDerivAt (fun x ↦ -p.gamma * lamV * x) (-p.gamma * lamV) v := by
      simpa using (hasDerivAt_id' v).const_mul (-p.gamma * lamV)
    have hsum := (hsq.add hlin).add_const
      (lamV * (p.alpha * sEff) + p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
        p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv
      (by ring)
    simp only [windowVelHamiltonian, Pi.add_apply]
    ring
  · let c := -phi * (v - vStar) ^ 2 - lamV * p.gamma * v + p.tauE⁻¹ * lamSeff * (s - inh) +
      p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (p.alpha * lamV - p.tauE⁻¹ * lamSeff) * x + c)
        (p.alpha * lamV - p.tauE⁻¹ * lamSeff) sEff := by
      simpa using
        ((hasDerivAt_id' sEff).const_mul (p.alpha * lamV - p.tauE⁻¹ * lamSeff)).add_const c
    refine (hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv
      (by ring)
    simp only [windowVelHamiltonian, c]
    ring

/-! ### Section 3.8: Comparison to Bang-Bang Control -/

/-- Control-linear Pontryagin Hamiltonian when the quadratic charge constraint is replaced by the
pointwise box constraint $0 \le s \le s_{\max}$ (`main.tex` line 397):
$$H = v^2 + \lambda_v (-\gamma v + \alpha s_{\mathrm{eff}})
  + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} (s - s_{\mathrm{eff}} - I)
  + \tau_a^{-1} \lambda_I (s - I).$$ -/
def bangBangHamiltonian (p : ModelParams) (v sEff inh s lamV lamSeff lamI : ℝ) : ℝ :=
  v ^ 2 + lamV * (-p.gamma * v + p.alpha * sEff) +
    p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
    p.tauA⁻¹ * lamI * (s - inh)

/-- Switching function $\partial H / \partial s = \tau_e^{-1} \lambda_{s_{\mathrm{eff}}}
+ \tau_a^{-1} \lambda_I$ (`chapter3_eq:BangBangDerivative`), independent of the control $s$. -/
def bangBangSwitching (p : ModelParams) (lamSeff lamI : ℝ) : ℝ :=
  p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI

/-- Exact control derivative $\partial H / \partial s = \tau_e^{-1} \lambda_{s_{\mathrm{eff}}}
+ \tau_a^{-1} \lambda_I$. -/
theorem hasDerivAt_bangBangHamiltonian_control (p : ModelParams)
    (v sEff inh s lamV lamSeff lamI : ℝ) :
    HasDerivAt (fun u ↦ bangBangHamiltonian p v sEff inh u lamV lamSeff lamI)
      (bangBangSwitching p lamSeff lamI) s := by
  let c := v ^ 2 + lamV * (-p.gamma * v + p.alpha * sEff) -
    p.tauE⁻¹ * lamSeff * (sEff + inh) - p.tauA⁻¹ * lamI * inh
  have hlin : HasDerivAt (fun u ↦ bangBangSwitching p lamSeff lamI * u + c)
      (bangBangSwitching p lamSeff lamI) s := by
    simpa using ((hasDerivAt_id' s).const_mul (bangBangSwitching p lamSeff lamI)).add_const c
  refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [bangBangHamiltonian, bangBangSwitching, c]
  ring

/-- Pontryagin bang-bang maximization criterion: for all $s \in [0, s_{\max}]$,
1. If `bangBangSwitching p lamSeff lamI > 0`, $H(s)$ is uniquely maximized on $[0, s_{\max}]$ at
   $s^\star = s_{\max}$.
2. If `bangBangSwitching p lamSeff lamI < 0`, $H(s)$ is uniquely maximized on $[0, s_{\max}]$ at
   $s^\star = 0$. -/
theorem bangBangHamiltonian_max_on_box (p : ModelParams)
    (v sEff inh sMax lamV lamSeff lamI : ℝ) :
    (0 < bangBangSwitching p lamSeff lamI →
      ∀ s ∈ Set.Icc 0 sMax,
        bangBangHamiltonian p v sEff inh s lamV lamSeff lamI ≤
          bangBangHamiltonian p v sEff inh sMax lamV lamSeff lamI ∧
          (bangBangHamiltonian p v sEff inh s lamV lamSeff lamI =
            bangBangHamiltonian p v sEff inh sMax lamV lamSeff lamI ↔ s = sMax)) ∧
    (bangBangSwitching p lamSeff lamI < 0 →
      ∀ s ∈ Set.Icc 0 sMax,
        bangBangHamiltonian p v sEff inh s lamV lamSeff lamI ≤
          bangBangHamiltonian p v sEff inh 0 lamV lamSeff lamI ∧
          (bangBangHamiltonian p v sEff inh s lamV lamSeff lamI =
            bangBangHamiltonian p v sEff inh 0 lamV lamSeff lamI ↔ s = 0)) := by
  have hdiff : ∀ a b : ℝ,
      bangBangHamiltonian p v sEff inh b lamV lamSeff lamI -
        bangBangHamiltonian p v sEff inh a lamV lamSeff lamI =
        bangBangSwitching p lamSeff lamI * (b - a) := by
    intro a b
    simp only [bangBangHamiltonian, bangBangSwitching]
    ring
  refine ⟨fun hpos s hs ↦ ⟨?_, ?_⟩, fun hneg s hs ↦ ⟨?_, ?_⟩⟩
  · have hnonneg : 0 ≤ bangBangSwitching p lamSeff lamI * (sMax - s) :=
      mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr hs.2)
    linarith [hdiff s sMax]
  · constructor
    · intro heq
      have hzero : bangBangSwitching p lamSeff lamI * (sMax - s) = 0 := by
        linarith [hdiff s sMax, heq]
      rcases mul_eq_zero.mp hzero with hsw | hsub
      · exact absurd hsw (ne_of_gt hpos)
      · linarith
    · rintro rfl
      rfl
  · have hnonneg : 0 ≤ bangBangSwitching p lamSeff lamI * (0 - s) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) (by linarith [hs.1])
    linarith [hdiff s 0]
  · constructor
    · intro heq
      have hzero : bangBangSwitching p lamSeff lamI * (0 - s) = 0 := by
        linarith [hdiff s 0, heq]
      rcases mul_eq_zero.mp hzero with hsw | hsub
      · exact absurd hsw (ne_of_lt hneg)
      · linarith
    · rintro rfl
      rfl

end Papers.arxiv_2402_08700
