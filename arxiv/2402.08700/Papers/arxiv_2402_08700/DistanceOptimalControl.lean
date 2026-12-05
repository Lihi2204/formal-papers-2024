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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_08700.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isoperimetric Optimal Control for Total Monolayer Displacement

Pontryagin Hamiltonian, costate ordinary differential equations, optimality conditions,
closed-form costate solutions, and charge-budget normalization for the isoperimetric optimal
control problem maximizing total monolayer displacement $\int_0^T v(t)\,\mathrm{d}t$ subject to
$\int_0^T s(t)^2\,\mathrm{d}t = s_{\mathrm{budget}}$.

## Main declarations

* `Papers.arxiv_2402_08700.distanceObjective`: Total displacement functional
  $\int_0^T v(t)\,\mathrm{d}t$.
* `Papers.arxiv_2402_08700.chargeIntegral`: Cumulative injected charge proxy
  $z(t) = \int_0^t s(\xi)^2\,\mathrm{d}\xi$.
* `Papers.arxiv_2402_08700.distanceHamiltonian`: Pontryagin Hamiltonian $H$ for the
  isoperimetric displacement problem.
* `Papers.arxiv_2402_08700.IsDistanceAdjointSol`: Costate ODE system and transversality
  conditions $\lambda_\bullet(T) = 0$.
* `Papers.arxiv_2402_08700.optimalStimFormula`: Optimal electric-field profile
  $S^\star = \frac{1}{2\mu_\star}(\tau_e^{-1} \lambda_{s_{\mathrm{eff}}} + \tau_a^{-1} \lambda_I)$.
* `Papers.arxiv_2402_08700.distanceHamiltonian_le_optimalStimFormula`: Strict global maximization
  of $H$ with respect to $s$ when $\mu_\star > 0$.
* `Papers.arxiv_2402_08700.distLamV`, `Papers.arxiv_2402_08700.distLamSeff`,
  `Papers.arxiv_2402_08700.distLamI`: Exact closed-form costate trajectories on $[0, T]$.
* `Papers.arxiv_2402_08700.distAdjoint_solves`: Verification that the closed-form costates
  satisfy `IsDistanceAdjointSol` and all terminal conditions.
* `Papers.arxiv_2402_08700.distOptimalStim`: Closed-form optimal electric-field profile
  $S^\star(t)$ for any positive multiplier $\mu_\star$.
* `Papers.arxiv_2402_08700.distMuStar`: Lagrange multiplier $\mu_\star$ normalizing the
  integrated squared control to $s_{\mathrm{budget}}$.

## Source correspondence

* `main.tex` (`arXiv:2402.08700v1`), Section 3.4
  (`chapter3_eq:chargeBudget`, `chapter3_eq:adjointV`--`chapter3_eq:adjointMu`,
  `eq:optimalityCondition`, `chapter3_eq:OptimalStimApprox`, `chapter3_eq:optimal_simple`).
  In `main.tex` Section 3.4, substituting $\lambda_v(0) = -(e^{-\gamma T} - 1)/\gamma$ into line 241
  yields $\lambda_v(t) = (1 - e^{\gamma(t - T)})/\gamma$ rather than the sign-flipped
  $(e^{\gamma(t - T)} - 1)/\gamma$ on line 245; additionally, line 260 picks up an extraneous factor
  of $\gamma$ when combining $\frac{\alpha}{\tau_e^{-1}\gamma} + \frac{\alpha}{\gamma(\gamma -
  \tau_e^{-1})} = \frac{\alpha}{\tau_e^{-1}(\gamma - \tau_e^{-1})}$, and lines 268--277 omit the
  prefactor $\tau_e^{-1}$ from line 227 while flipping the exponent signs in the integrating factor
  $e^{\tau_a^{-1}(t - \xi)}$. The exact ODE-consistent closed-form expressions are defined and
  verified here; counterexamples to the printed formulas are proved in
  `Papers/arxiv_2402_08700/ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_08700

open MeasureTheory

private lemma hasDerivAt_exp_linear (a c t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (a * (u - c))) (Real.exp (a * (t - c)) * a) t := by
  have hlin : HasDerivAt (fun u ↦ a * (u - c)) a t := by
    simpa using ((hasDerivAt_id' t).sub_const c).const_mul a
  exact hlin.exp

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * t) * a) t := by
  have hlin : HasDerivAt (fun u ↦ a * u) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  exact hlin.exp

/-- Total monolayer displacement functional $E(v) = \int_0^T v(t)\,\mathrm{d}t$. -/
def distanceObjective (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, v t

lemma distanceObjective_def (T : ℝ) (v : ℝ → ℝ) :
    distanceObjective T v = ∫ t in (0 : ℝ)..T, v t := rfl

/-- Cumulative quadratic charge variable $z(t) = \int_0^t s(\xi)^2\,\mathrm{d}\xi$. -/
def chargeIntegral (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..t, (s ξ) ^ 2

lemma chargeIntegral_def (s : ℝ → ℝ) (t : ℝ) :
    chargeIntegral s t = ∫ ξ in (0 : ℝ)..t, (s ξ) ^ 2 := rfl

@[simp]
lemma chargeIntegral_zero (s : ℝ → ℝ) : chargeIntegral s 0 = 0 := by
  simp [chargeIntegral]

/-- Isoperimetric state equation $\dot{z}(t) = s(t)^2$ for continuous stimulation profiles. -/
theorem hasDerivAt_chargeIntegral {s : ℝ → ℝ} (hs : Continuous s) (t : ℝ) :
    HasDerivAt (chargeIntegral s) ((s t) ^ 2) t :=
  ((hs.pow 2).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Pontryagin Hamiltonian for the isoperimetric total-displacement problem:
$$H = v + \lambda_v (-\gamma v + \alpha s_{\mathrm{eff}})
+ \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} (s - s_{\mathrm{eff}} - I)
+ \tau_a^{-1} \lambda_I (s - I) - \mu_z s^2.$$ -/
def distanceHamiltonian (p : ModelParams) (v sEff inh s lamV lamSeff lamI muZ : ℝ) : ℝ :=
  v + lamV * (-p.gamma * v + p.alpha * sEff) +
    p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
    p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2

lemma distanceHamiltonian_def (p : ModelParams) (v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    distanceHamiltonian p v sEff inh s lamV lamSeff lamI muZ =
      v + lamV * (-p.gamma * v + p.alpha * sEff) +
        p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
        p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2 := rfl

/-- Costate equations $\dot{\lambda}_\bullet = -\partial H / \partial \bullet$ match the negative
partial derivatives of `distanceHamiltonian` with respect to $(v, s_{\mathrm{eff}}, I)$. -/
theorem hasDerivAt_distanceHamiltonian_state (p : ModelParams)
    (v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    HasDerivAt (fun x ↦ distanceHamiltonian p x sEff inh s lamV lamSeff lamI muZ)
        (1 - p.gamma * lamV) v ∧
      HasDerivAt (fun x ↦ distanceHamiltonian p v x inh s lamV lamSeff lamI muZ)
        (p.alpha * lamV - p.tauE⁻¹ * lamSeff) sEff ∧
      HasDerivAt (fun x ↦ distanceHamiltonian p v sEff x s lamV lamSeff lamI muZ)
        (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI) inh := by
  refine ⟨?_, ?_, ?_⟩
  · let c := lamV * (p.alpha * sEff) + p.tauE⁻¹ * lamSeff * (s - sEff - inh) +
      p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (1 - p.gamma * lamV) * x + c)
        (1 - p.gamma * lamV) v := by
      simpa using ((hasDerivAt_id' v).const_mul (1 - p.gamma * lamV)).add_const c
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [distanceHamiltonian, c]
    ring
  · let c := v - lamV * p.gamma * v + p.tauE⁻¹ * lamSeff * (s - inh) +
      p.tauA⁻¹ * lamI * (s - inh) - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (p.alpha * lamV - p.tauE⁻¹ * lamSeff) * x + c)
        (p.alpha * lamV - p.tauE⁻¹ * lamSeff) sEff := by
      simpa using
        ((hasDerivAt_id' sEff).const_mul (p.alpha * lamV - p.tauE⁻¹ * lamSeff)).add_const c
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [distanceHamiltonian, c]
    ring
  · let c := v + lamV * (-p.gamma * v + p.alpha * sEff) + p.tauE⁻¹ * lamSeff * (s - sEff) +
      p.tauA⁻¹ * lamI * s - muZ * s ^ 2
    have hlin : HasDerivAt (fun x ↦ (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI) * x + c)
        (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI) inh := by
      simpa using
        ((hasDerivAt_id' inh).const_mul (-p.tauE⁻¹ * lamSeff - p.tauA⁻¹ * lamI)).add_const c
    refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [distanceHamiltonian, c]
    ring

/-- Predicate asserting that $(\lambda_v, \lambda_{s_{\mathrm{eff}}}, \lambda_I, \mu)$ solves the
isoperimetric distance costate ODEs with terminal transversality conditions
$\lambda_\bullet(T) = 0$. -/
def IsDistanceAdjointSol (p : ModelParams) (T : ℝ) (lamV lamSeff lamI mu : ℝ → ℝ) : Prop :=
  (∀ t : ℝ,
    HasDerivAt lamV (-1 + p.gamma * lamV t) t ∧
      HasDerivAt lamSeff (-p.alpha * lamV t + p.tauE⁻¹ * lamSeff t) t ∧
      HasDerivAt lamI (p.tauE⁻¹ * lamSeff t + p.tauA⁻¹ * lamI t) t ∧
      HasDerivAt mu 0 t) ∧
    lamV T = 0 ∧ lamSeff T = 0 ∧ lamI T = 0

/-- Optimal stimulation formula
$S^\star = \frac{1}{2\mu_\star}(\tau_e^{-1} \lambda_{s_{\mathrm{eff}}} + \tau_a^{-1} \lambda_I)$. -/
def optimalStimFormula (p : ModelParams) (muStar lamSeff lamI : ℝ) : ℝ :=
  (p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI) / (2 * muStar)

lemma optimalStimFormula_def (p : ModelParams) (muStar lamSeff lamI : ℝ) :
    optimalStimFormula p muStar lamSeff lamI =
      (p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI) / (2 * muStar) := rfl

/-- Timescale-ratio representation
$S^\star = \frac{\tau_e^{-1}}{2\mu_\star}(\lambda_{s_{\mathrm{eff}}} + \epsilon \lambda_I)$ where
$\epsilon = \tau_e / \tau_a$. -/
theorem optimalStimFormula_eq_eps (p : ModelParams) (muStar lamSeff lamI : ℝ) :
    optimalStimFormula p muStar lamSeff lamI =
      (p.tauE⁻¹ / (2 * muStar)) * (lamSeff + (p.tauE / p.tauA) * lamI) := by
  have htauE : p.tauE ≠ 0 := ne_of_gt p.htauE
  have htauA : p.tauA ≠ 0 := ne_of_gt p.htauA
  simp only [optimalStimFormula]
  by_cases hmu : muStar = 0
  · simp [hmu]
  · field_simp

/-- Derivative of `distanceHamiltonian` with respect to the electric field control $s$:
$\partial H / \partial s =
\tau_e^{-1} \lambda_{s_{\mathrm{eff}}} + \tau_a^{-1} \lambda_I - 2\mu_z s$. -/
theorem hasDerivAt_distanceHamiltonian_control (p : ModelParams)
    (v sEff inh s lamV lamSeff lamI muZ : ℝ) :
    HasDerivAt (fun u ↦ distanceHamiltonian p v sEff inh u lamV lamSeff lamI muZ)
      (p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI - 2 * muZ * s) s := by
  have hlin : HasDerivAt (fun u ↦ (p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI) * u)
      (p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI) s := by
    simpa using (hasDerivAt_id' s).const_mul (p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI)
  have hquad : HasDerivAt (fun u ↦ muZ * u ^ 2) (muZ * (2 * s ^ 1 * 1)) s :=
    ((hasDerivAt_id' s).pow 2).const_mul muZ
  have hcomb := (hlin.sub hquad).add_const
    (v + lamV * (-p.gamma * v + p.alpha * sEff) - p.tauE⁻¹ * lamSeff * (sEff + inh) -
      p.tauA⁻¹ * lamI * inh)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
    (by ring)
  simp only [distanceHamiltonian, Pi.sub_apply]
  ring

/-- Stationarity equivalence: for $\mu_\star \ne 0$, $\partial H / \partial s = 0$ if and only if
$s = \mathrm{optimalStimFormula}\ p\ \mu_\star\ \lambda_{s_{\mathrm{eff}}}\ \lambda_I$. -/
theorem distance_optimality_condition_iff (p : ModelParams) {muStar : ℝ} (hmu : muStar ≠ 0)
    (lamSeff lamI s : ℝ) :
    p.tauE⁻¹ * lamSeff + p.tauA⁻¹ * lamI - 2 * muStar * s = 0 ↔
      s = optimalStimFormula p muStar lamSeff lamI := by
  simp only [optimalStimFormula]
  constructor
  · intro h
    have h2 : 2 * muStar ≠ 0 := mul_ne_zero two_ne_zero hmu
    rw [eq_div_iff h2]
    linarith
  · rintro rfl
    have h2 : 2 * muStar ≠ 0 := mul_ne_zero two_ne_zero hmu
    field_simp
    ring

/-- Global concavity identity: when $\mu_\star \ne 0$, `distanceHamiltonian` decomposes around
`optimalStimFormula` with quadratic gap $-\mu_\star (s - S^\star)^2$. -/
theorem distanceHamiltonian_eq_sub_sq (p : ModelParams) {muStar : ℝ} (hmu : muStar ≠ 0)
    (v sEff inh s lamV lamSeff lamI : ℝ) :
    distanceHamiltonian p v sEff inh s lamV lamSeff lamI muStar =
      distanceHamiltonian p v sEff inh (optimalStimFormula p muStar lamSeff lamI)
        lamV lamSeff lamI muStar -
        muStar * (s - optimalStimFormula p muStar lamSeff lamI) ^ 2 := by
  simp only [distanceHamiltonian, optimalStimFormula]
  field_simp
  ring

/-- Pointwise Hamiltonian maximization: for $\mu_\star > 0$, `optimalStimFormula` maximizes $H$
among all scalar field values $s \in \mathbb{R}$. -/
theorem distanceHamiltonian_le_optimalStimFormula (p : ModelParams) {muStar : ℝ}
    (hmu : 0 < muStar) (v sEff inh s lamV lamSeff lamI : ℝ) :
    distanceHamiltonian p v sEff inh s lamV lamSeff lamI muStar ≤
      distanceHamiltonian p v sEff inh (optimalStimFormula p muStar lamSeff lamI)
        lamV lamSeff lamI muStar := by
  rw [distanceHamiltonian_eq_sub_sq p (ne_of_gt hmu)]
  have hnonneg : 0 ≤ muStar * (s - optimalStimFormula p muStar lamSeff lamI) ^ 2 :=
    mul_nonneg (le_of_lt hmu) (sq_nonneg _)
  linarith

/-- General solution $\lambda_v(t) = ((\gamma \lambda_v(0) - 1) e^{\gamma t} + 1) / \gamma$ of the
decoupled velocity costate equation $\dot{\lambda}_v = -1 + \gamma \lambda_v$. -/
theorem hasDerivAt_distLamV_general (p : ModelParams) (lamV0 t : ℝ) :
    HasDerivAt (fun u ↦ ((p.gamma * lamV0 - 1) * Real.exp (p.gamma * u) + 1) / p.gamma)
      (-1 + p.gamma * (((p.gamma * lamV0 - 1) * Real.exp (p.gamma * t) + 1) / p.gamma)) t := by
  have hg : p.gamma ≠ 0 := ne_of_gt p.hgamma
  have hexp := hasDerivAt_exp_mul p.gamma t
  have hnum := ((hexp.const_mul (p.gamma * lamV0 - 1)).add_const (1 : ℝ)).div_const p.gamma
  refine hnum.congr_deriv ?_
  field_simp
  ring

/-- Exact closed-form velocity costate $\lambda_v(t) = (1 - e^{\gamma(t - T)}) / \gamma$ solving
$\dot{\lambda}_v = -1 + \gamma \lambda_v$ with $\lambda_v(T) = 0$. -/
def distLamV (p : ModelParams) (T t : ℝ) : ℝ :=
  (1 - Real.exp (p.gamma * (t - T))) / p.gamma

lemma distLamV_def (p : ModelParams) (T t : ℝ) :
    distLamV p T t = (1 - Real.exp (p.gamma * (t - T))) / p.gamma := rfl

@[simp]
lemma distLamV_terminal (p : ModelParams) (T : ℝ) : distLamV p T T = 0 := by
  simp [distLamV]

/-- Exact initial velocity costate $\lambda_v(0) = -(e^{-\gamma T} - 1) / \gamma$, matching
`main.tex` line 243 verbatim. -/
theorem distLamV_zero (p : ModelParams) (T : ℝ) :
    distLamV p T 0 = -(Real.exp (-p.gamma * T) - 1) / p.gamma := by
  simp only [distLamV, zero_sub]
  have : p.gamma * -T = -p.gamma * T := by ring
  rw [this]
  ring

/-- Exact closed-form effective-signal costate $\lambda_{s_{\mathrm{eff}}}(t)$ solving
$\dot{\lambda}_{s_{\mathrm{eff}}} = -\alpha \lambda_v + \tau_e^{-1} \lambda_{s_{\mathrm{eff}}}$
with $\lambda_{s_{\mathrm{eff}}}(T) = 0$ when $\gamma \ne \tau_e^{-1}$:
$$\lambda_{s_{\mathrm{eff}}}(t) =
  \frac{\alpha}{\tau_e^{-1} \gamma} - \frac{\alpha}{\tau_e^{-1}(\gamma - \tau_e^{-1})}
  \left(e^{\tau_e^{-1}(t - T)} - \frac{\tau_e^{-1}}{\gamma} e^{\gamma(t - T)}\right).$$ -/
def distLamSeff (p : ModelParams) (T t : ℝ) : ℝ :=
  p.alpha / (p.tauE⁻¹ * p.gamma) -
    (p.alpha / (p.tauE⁻¹ * (p.gamma - p.tauE⁻¹))) *
      (Real.exp (p.tauE⁻¹ * (t - T)) -
        (p.tauE⁻¹ / p.gamma) * Real.exp (p.gamma * (t - T)))

lemma distLamSeff_def (p : ModelParams) (T t : ℝ) :
    distLamSeff p T t =
      p.alpha / (p.tauE⁻¹ * p.gamma) -
        (p.alpha / (p.tauE⁻¹ * (p.gamma - p.tauE⁻¹))) *
          (Real.exp (p.tauE⁻¹ * (t - T)) -
            (p.tauE⁻¹ / p.gamma) * Real.exp (p.gamma * (t - T))) := rfl

/-- Terminal transversality $\lambda_{s_{\mathrm{eff}}}(T) = 0$ for $\gamma \ne \tau_e^{-1}$. -/
theorem distLamSeff_terminal (p : ModelParams) (hge : p.gamma ≠ p.tauE⁻¹) (T : ℝ) :
    distLamSeff p T T = 0 := by
  have hg : p.gamma ≠ 0 := ne_of_gt p.hgamma
  simp only [distLamSeff, sub_self, mul_zero, Real.exp_zero]
  set k := p.tauE⁻¹
  have hk : k ≠ 0 := inv_ne_zero (ne_of_gt p.htauE)
  have hsub : p.gamma - k ≠ 0 := sub_ne_zero.mpr hge
  field_simp [hg, hk, hsub]
  ring

/-- Terminal constant $C_I = -\tau_e^{-1} \int_0^T \lambda_{s_{\mathrm{eff}}}(\xi)
e^{-\tau_a^{-1} \xi}\,\mathrm{d}\xi$ ensuring $\lambda_I(T) = 0$. -/
def distConstI (p : ModelParams) (T : ℝ) : ℝ :=
  -p.tauE⁻¹ * ∫ ξ in (0 : ℝ)..T, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)

lemma distConstI_def (p : ModelParams) (T : ℝ) :
    distConstI p T =
      -p.tauE⁻¹ * ∫ ξ in (0 : ℝ)..T, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ) := rfl

/-- Exact closed-form inhibitor costate
$$\lambda_I(t) = e^{\tau_a^{-1} t} \left(\tau_e^{-1} \int_0^t
  \lambda_{s_{\mathrm{eff}}}(\xi) e^{-\tau_a^{-1} \xi}\,\mathrm{d}\xi + C_I\right)$$
solving $\dot{\lambda}_I = \tau_e^{-1} \lambda_{s_{\mathrm{eff}}} + \tau_a^{-1} \lambda_I$ with
$\lambda_I(T) = 0$. -/
def distLamI (p : ModelParams) (T t : ℝ) : ℝ :=
  Real.exp (p.tauA⁻¹ * t) *
    (p.tauE⁻¹ * (∫ ξ in (0 : ℝ)..t, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) +
      distConstI p T)

lemma distLamI_def (p : ModelParams) (T t : ℝ) :
    distLamI p T t =
      Real.exp (p.tauA⁻¹ * t) *
        (p.tauE⁻¹ * (∫ ξ in (0 : ℝ)..t, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) +
          distConstI p T) := rfl

/-- Terminal transversality $\lambda_I(T) = 0$. -/
@[simp]
theorem distLamI_terminal (p : ModelParams) (T : ℝ) : distLamI p T T = 0 := by
  simp only [distLamI, distConstI]
  ring

private lemma continuous_distLamSeff (p : ModelParams) (T : ℝ) :
    Continuous (distLamSeff p T) := by
  unfold distLamSeff
  fun_prop

/-- Closed-form costate trajectories `(distLamV p T, distLamSeff p T, distLamI p T, fun _ ↦ muStar)`
satisfy the full costate ODE system `IsDistanceAdjointSol` and terminal conditions
$\lambda_\bullet(T) = 0$ whenever $\gamma \ne \tau_e^{-1}$. -/
theorem distAdjoint_solves (p : ModelParams) (hge : p.gamma ≠ p.tauE⁻¹) (T muStar : ℝ) :
    IsDistanceAdjointSol p T (distLamV p T) (distLamSeff p T) (distLamI p T)
      (fun _ ↦ muStar) := by
  have hg : p.gamma ≠ 0 := ne_of_gt p.hgamma
  refine ⟨fun t ↦ ⟨?_, ?_, ?_, hasDerivAt_const t muStar⟩,
    distLamV_terminal p T, distLamSeff_terminal p hge T, distLamI_terminal p T⟩
  · have hexp := hasDerivAt_exp_linear p.gamma T t
    have hdiv := ((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const p.gamma
    refine hdiv.congr_deriv ?_
    simp only [distLamV]
    field_simp
    ring
  · have hexpE := hasDerivAt_exp_linear p.tauE⁻¹ T t
    have hexpG := hasDerivAt_exp_linear p.gamma T t
    have hinner : HasDerivAt
        (fun u ↦ Real.exp (p.tauE⁻¹ * (u - T)) -
          (p.tauE⁻¹ / p.gamma) * Real.exp (p.gamma * (u - T)))
        (Real.exp (p.tauE⁻¹ * (t - T)) * p.tauE⁻¹ -
          (p.tauE⁻¹ / p.gamma) * (Real.exp (p.gamma * (t - T)) * p.gamma)) t :=
      hexpE.sub (hexpG.const_mul (p.tauE⁻¹ / p.gamma))
    have hmain := (hasDerivAt_const t (p.alpha / (p.tauE⁻¹ * p.gamma))).sub
      (hinner.const_mul (p.alpha / (p.tauE⁻¹ * (p.gamma - p.tauE⁻¹))))
    refine hmain.congr_deriv ?_
    simp only [distLamV, distLamSeff]
    set EG := Real.exp (p.gamma * (t - T))
    set EE := Real.exp (p.tauE⁻¹ * (t - T))
    set k := p.tauE⁻¹
    have hk : k ≠ 0 := inv_ne_zero (ne_of_gt p.htauE)
    have hksub : p.gamma - k ≠ 0 := sub_ne_zero.mpr hge
    field_simp [hg, hk, hksub]
    ring
  · have hcont : Continuous (fun ξ ↦ distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) :=
      (continuous_distLamSeff p T).mul (by fun_prop)
    have hint : HasDerivAt
        (fun u ↦ ∫ ξ in (0 : ℝ)..u, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ))
        (distLamSeff p T t * Real.exp (-p.tauA⁻¹ * t)) t :=
      (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hbracket : HasDerivAt
        (fun u ↦ p.tauE⁻¹ * (∫ ξ in (0 : ℝ)..u, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)) +
          distConstI p T)
        (p.tauE⁻¹ * (distLamSeff p T t * Real.exp (-p.tauA⁻¹ * t))) t :=
      (hint.const_mul p.tauE⁻¹).add_const (distConstI p T)
    have hexpA := hasDerivAt_exp_mul p.tauA⁻¹ t
    have hprod := hexpA.mul hbracket
    refine hprod.congr_deriv ?_
    have hcancel : Real.exp (p.tauA⁻¹ * t) * Real.exp (-p.tauA⁻¹ * t) = 1 := by
      rw [← Real.exp_add]
      have : p.tauA⁻¹ * t + -p.tauA⁻¹ * t = 0 := by ring
      rw [this, Real.exp_zero]
    simp only [distLamI]
    set J := ∫ ξ in (0 : ℝ)..t, distLamSeff p T ξ * Real.exp (-p.tauA⁻¹ * ξ)
    calc
      Real.exp (p.tauA⁻¹ * t) * p.tauA⁻¹ * (p.tauE⁻¹ * J + distConstI p T) +
          Real.exp (p.tauA⁻¹ * t) *
            (p.tauE⁻¹ * (distLamSeff p T t * Real.exp (-p.tauA⁻¹ * t)))
        = p.tauE⁻¹ * distLamSeff p T t * (Real.exp (p.tauA⁻¹ * t) * Real.exp (-p.tauA⁻¹ * t)) +
            p.tauA⁻¹ * (Real.exp (p.tauA⁻¹ * t) * (p.tauE⁻¹ * J + distConstI p T)) := by
            ring
      _ = p.tauE⁻¹ * distLamSeff p T t +
            p.tauA⁻¹ * (Real.exp (p.tauA⁻¹ * t) * (p.tauE⁻¹ * J + distConstI p T)) := by
            rw [hcancel, mul_one]

/-- Unnormalized switching function $\Psi_{\mathrm{dist}}(t) =
\tau_e^{-1} \lambda_{s_{\mathrm{eff}}}(t) + \tau_a^{-1} \lambda_I(t)$ for the total-displacement
problem. -/
def distSwitchingSignal (p : ModelParams) (T t : ℝ) : ℝ :=
  p.tauE⁻¹ * distLamSeff p T t + p.tauA⁻¹ * distLamI p T t

/-- Closed-form optimal electric-field profile $S^\star(t)$ parameterized by $\mu_\star$:
$$S^\star(t) = \frac{1}{2\mu_\star}\left(\tau_e^{-1} \lambda_{s_{\mathrm{eff}}}(t)
  + \tau_a^{-1} \lambda_I(t)\right).$$ -/
def distOptimalStim (p : ModelParams) (T muStar t : ℝ) : ℝ :=
  optimalStimFormula p muStar (distLamSeff p T t) (distLamI p T t)

lemma distOptimalStim_def (p : ModelParams) (T muStar t : ℝ) :
    distOptimalStim p T muStar t =
      optimalStimFormula p muStar (distLamSeff p T t) (distLamI p T t) := rfl

/-- Normalizing Lagrange multiplier
$\mu_\star = \frac{1}{2} \sqrt{\frac{1}{s_{\mathrm{budget}}}
\int_0^T \Psi_{\mathrm{dist}}(t)^2\,\mathrm{d}t}$ matching the prescribed charge budget
$s_{\mathrm{budget}} > 0$. -/
def distMuStar (p : ModelParams) (T sBudget : ℝ) : ℝ :=
  Real.sqrt ((∫ t in (0 : ℝ)..T, (distSwitchingSignal p T t) ^ 2) / sBudget) / 2

/-- Whenever the unnormalized switching energy
$E_\Psi = \int_0^T \Psi_{\mathrm{dist}}(t)^2\,\mathrm{d}t$ and budget $s_{\mathrm{budget}}$ are
strictly positive, `distMuStar p T sBudget > 0` and the resulting optimal control `distOptimalStim`
satisfies the exact isoperimetric charge constraint
$\int_0^T S^\star(t)^2\,\mathrm{d}t = s_{\mathrm{budget}}$. -/
theorem chargeIntegral_distOptimalStim (p : ModelParams) {T sBudget : ℝ}
    (hB : 0 < sBudget)
    (hE : 0 < ∫ t in (0 : ℝ)..T, (distSwitchingSignal p T t) ^ 2) :
    0 < distMuStar p T sBudget ∧
      chargeIntegral (distOptimalStim p T (distMuStar p T sBudget)) T = sBudget := by
  set E := ∫ t in (0 : ℝ)..T, (distSwitchingSignal p T t) ^ 2
  have hdiv : 0 < E / sBudget := div_pos hE hB
  have hmu : 0 < distMuStar p T sBudget := div_pos (Real.sqrt_pos.mpr hdiv) two_pos
  refine ⟨hmu, ?_⟩
  have hsq : ∀ t, (distOptimalStim p T (distMuStar p T sBudget) t) ^ 2 =
      (1 / (2 * distMuStar p T sBudget) ^ 2) * (distSwitchingSignal p T t) ^ 2 := by
    intro t
    simp only [distOptimalStim, optimalStimFormula, distSwitchingSignal]
    ring
  rw [chargeIntegral_def]
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul]
  change (1 / (2 * distMuStar p T sBudget) ^ 2) * E = sBudget
  have hdenom : (2 * distMuStar p T sBudget) ^ 2 = E / sBudget := by
    simp only [distMuStar]
    have hcancel : 2 * (Real.sqrt (E / sBudget) / 2) = Real.sqrt (E / sBudget) := by ring
    rw [hcancel, Real.sq_sqrt (le_of_lt hdiv)]
  rw [hdenom]
  have hE_ne : E ≠ 0 := ne_of_gt hE
  have hB_ne : sBudget ≠ 0 := ne_of_gt hB
  field_simp

end Papers.arxiv_2402_08700
