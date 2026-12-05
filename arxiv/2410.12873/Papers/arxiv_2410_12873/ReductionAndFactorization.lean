module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Kogan, "The exact travelling wave
   solutions of a KPP equation", arXiv:2410.12873 (v1), https://arxiv.org/abs/2410.12873, DOI:
   https://doi.org/10.3390/sym1010000. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import PaperLib.Analysis.PDE.SemilinearHeat.WeakMild
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reduction and Factorization for Exact KPP Traveling Waves

This module formalizes Sections 1 and 2 of Eugene Kogan, *The exact travelling wave solutions of a
KPP equation*.

Under standard Lean axioms, we establish:
1. Nondimensionalization of the dimensional Fisher reaction-diffusion equation to the canonical
   unit-scale logistic reaction-diffusion PDE.
2. Reduction of the semilinear KPP PDE $\partial_t u - \partial_{xx} u = F(u)$ via the
   traveling-wave ansatz $\xi = x - c t$ to the autonomous second-order ODE
   $u_{\xi\xi} + c u_\xi = -F(u)$, together with its damped Newtonian mechanical potential
   $U(u) = \int_0^u F(s)\,ds$, frictional energy dissipation rate $-c u_\xi^2$, and equilibrium
   concavity/convexity signs $U''(0) > 0$ and $U''(1) < 0$.
3. Autonomous phase-space exclusion of $\xi$ via $p(u) = u_\xi$, reducing the second-order
   traveling-wave ODE to the Abel equation of the second kind $p p_u + c p = -F(u)$ in both
   directions.
4. The general factorization method for generalized Abel equations $p p_u + \gamma(u) p = -F(u)$
   when $-F(u) = \Phi(u)\Psi(u)$, and its constant-damping specialization to
   $F(u) = (u - A(u))(\chi A'(u) + a)$.
5. Exact analytical traveling-wave profiles, speeds, phase portraits, asymptotic boundary limits,
   classical global PDE solutions, Fisher--KPP traveling-front bridges, and the classical Ablowitz--
   Zeppetella Fisher wave ($n = 1/2$, $a = 1$, $c = 5/\sqrt{6}$) for the generalized KPP family
   $F(u) = u(1 - u^n)(u^n + a)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12873

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-! ### Section 1: Nondimensionalization, KPP Reduction, and Mechanical Interpretation -/

/-- Dimensional Fisher reaction-diffusion rescaling: given dimensionless field $u^*(t^*, x^*)$,
the dimensional field is $u(t, x) = \kappa\, u^*(k t, x \sqrt{k / \nu})$. -/
def dimensionalFisherField (ν k κ : ℝ) (uStar : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  κ * uStar (k * t) (x * Real.sqrt (k / ν))

/-- Unapplied definitional equation for `dimensionalFisherField`. -/
theorem dimensionalFisherField_def (ν k κ : ℝ) (uStar : ℝ → ℝ → ℝ) :
    dimensionalFisherField ν k κ uStar =
      fun t x ↦ κ * uStar (k * t) (x * Real.sqrt (k / ν)) := by
  rfl

/-- Pointwise evaluation formula for `dimensionalFisherField`. -/
@[simp, grind =]
theorem dimensionalFisherField_apply (ν k κ : ℝ) (uStar : ℝ → ℝ → ℝ) (t x : ℝ) :
    dimensionalFisherField ν k κ uStar t x =
      κ * uStar (k * t) (x * Real.sqrt (k / ν)) := by
  rfl

/-- Time derivative of the dimensional Fisher field in terms of the dimensionless time
derivative. -/
theorem deriv_time_dimensionalFisherField {ν k κ : ℝ} {uStar : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t)) :
    deriv (fun s ↦ dimensionalFisherField ν k κ uStar s x) t =
      κ * k * deriv (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t) := by
  have hlin : HasDerivAt (fun s ↦ k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hcomp : HasDerivAt (fun s ↦ uStar (k * s) (x * Real.sqrt (k / ν)))
      (deriv (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t) * k) t :=
    ht.hasDerivAt.comp t hlin
  have hmul := hcomp.const_mul κ
  rw [show κ * (deriv (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t) * k) =
      κ * k * deriv (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t) by ring] at hmul
  exact hmul.deriv

/-- Second spatial derivative of the dimensional Fisher field in terms of the dimensionless
second spatial derivative. -/
theorem deriv2_space_dimensionalFisherField {ν k κ : ℝ} (hν : 0 < ν) (hk : 0 ≤ k)
    {uStar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hx : ContDiff ℝ 2 (uStar (k * t))) :
    deriv (deriv (dimensionalFisherField ν k κ uStar t)) x =
      κ * (k / ν) * deriv (deriv (uStar (k * t))) (x * Real.sqrt (k / ν)) := by
  set α := Real.sqrt (k / ν)
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (uStar (k * t)) := by exact_mod_cast hx
  have hd1_diff : Differentiable ℝ (uStar (k * t)) := hx.differentiable (by norm_num)
  have hd2_diff : Differentiable ℝ (deriv (uStar (k * t))) :=
    (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
  have hd1 : deriv (dimensionalFisherField ν k κ uStar t) =
      fun y ↦ κ * α * deriv (uStar (k * t)) (y * α) := by
    ext y
    have hlin : HasDerivAt (fun z ↦ z * α) α y := by
      simpa using (hasDerivAt_id y).mul_const α
    have hcomp := ((hd1_diff (y * α)).hasDerivAt.comp y hlin).const_mul κ
    rw [show κ * (deriv (uStar (k * t)) (y * α) * α) =
        κ * α * deriv (uStar (k * t)) (y * α) by ring] at hcomp
    exact hcomp.deriv
  rw [hd1]
  have hlinx : HasDerivAt (fun z ↦ z * α) α x := by
    simpa using (hasDerivAt_id x).mul_const α
  have hcomp2 := ((hd2_diff (x * α)).hasDerivAt.comp x hlinx).const_mul (κ * α)
  have hsq : α ^ 2 = k / ν := Real.sq_sqrt (div_nonneg hk hν.le)
  rw [show κ * α * (deriv (deriv (uStar (k * t))) (x * α) * α) =
      κ * α ^ 2 * deriv (deriv (uStar (k * t))) (x * α) by ring, hsq] at hcomp2
  exact hcomp2.deriv

/-- **Nondimensionalization of the Fisher equation**: for $\nu > 0$, $k > 0$, $\kappa > 0$, and
$u(t, x) = \kappa\, u^*(k t, x \sqrt{k / \nu})$, the dimensional Fisher PDE
$u_t - \nu u_{xx} = k u (1 - u / \kappa)$ holds at $(t, x)$ if and only if the dimensionless
Fisher PDE $u^*_{t^*} - u^*_{x^* x^*} = u^*(1 - u^*)$ holds at
$(t^*, x^*) = (k t, x \sqrt{k / \nu})$. -/
theorem dimensionalFisher_pde_iff {ν k κ : ℝ} (hν : 0 < ν) (hk : 0 < k) (hκ : 0 < κ)
    {uStar : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t))
    (hx : ContDiff ℝ 2 (uStar (k * t))) :
    deriv (fun s ↦ dimensionalFisherField ν k κ uStar s x) t -
        ν * deriv (deriv (dimensionalFisherField ν k κ uStar t)) x =
      k * dimensionalFisherField ν k κ uStar t x *
        (1 - dimensionalFisherField ν k κ uStar t x / κ) ↔
    deriv (fun s ↦ uStar s (x * Real.sqrt (k / ν))) (k * t) -
        deriv (deriv (uStar (k * t))) (x * Real.sqrt (k / ν)) =
      uStar (k * t) (x * Real.sqrt (k / ν)) *
        (1 - uStar (k * t) (x * Real.sqrt (k / ν))) := by
  rw [deriv_time_dimensionalFisherField ht, deriv2_space_dimensionalFisherField hν hk.le hx,
    dimensionalFisherField_apply]
  set tStar := k * t
  set xStar := x * Real.sqrt (k / ν)
  set U := uStar tStar xStar
  set Ut := deriv (fun s ↦ uStar s xStar) tStar
  set Uxx := deriv (deriv (uStar tStar)) xStar
  have hν_ne : ν ≠ 0 := hν.ne'
  have hk_ne : k ≠ 0 := hk.ne'
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have h_lhs : κ * k * Ut - ν * (κ * (k / ν) * Uxx) = κ * k * (Ut - Uxx) := by
    field_simp
  have h_rhs : k * (κ * U) * (1 - κ * U / κ) = κ * k * (U * (1 - U)) := by
    field_simp
  rw [h_lhs, h_rhs]
  exact mul_right_inj' (mul_ne_zero hκ_ne hk_ne)

/-- **Traveling-wave reduction for the KPP PDE**: if $u \in C^2(\mathbb{R})$ satisfies the
traveling-wave ODE $u_{\xi\xi} + c u_\xi = -F(u(\xi))$, then $(t, x) \mapsto u(x - c t)$ is a
global classical solution of $\partial_t U - \partial_{xx} U = F(U)$. -/
theorem kpp_isGlobalClassicalSolution_of_ode {F u : ℝ → ℝ} {c : ℝ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ, deriv (deriv u) ξ + c * deriv u ξ = -F (u ξ)) :
    TauCeti.PDE.IsGlobalClassicalSolution (fun _ _ z ↦ F z) u
      (TauCeti.PDE.travelingWaveSol u c) := by
  refine TauCeti.PDE.isGlobalClassicalSolution_travelingWaveSol hu fun ξ ↦ ?_
  linarith [hode ξ]

/-- Mechanical potential well $U(u) = \int_0^u F(s)\,ds$ associated with the KPP reaction $F$,
so that $dU / du = F(u)$. -/
def kppMechanicalPotential (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, F s

/-- Unapplied definitional equation for `kppMechanicalPotential`. -/
theorem kppMechanicalPotential_def (F : ℝ → ℝ) :
    kppMechanicalPotential F = fun u ↦ ∫ s in (0 : ℝ)..u, F s := by
  rfl

/-- Pointwise evaluation formula for `kppMechanicalPotential`. -/
@[simp, grind =]
theorem kppMechanicalPotential_apply (F : ℝ → ℝ) (u : ℝ) :
    kppMechanicalPotential F u = ∫ s in (0 : ℝ)..u, F s := by
  rfl

/-- The mechanical potential vanishes at the reference coordinate $u = 0$. -/
theorem kppMechanicalPotential_zero (F : ℝ → ℝ) :
    kppMechanicalPotential F 0 = 0 := by
  simp

/-- The mechanical potential $U$ satisfies $dU / du = F(u)$ everywhere for continuous $F$. -/
theorem hasDerivAt_kppMechanicalPotential {F : ℝ → ℝ} (hF : Continuous F) (u : ℝ) :
    HasDerivAt (kppMechanicalPotential F) (F u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable 0 u) (hF.stronglyMeasurableAtFilter volume (𝓝 u)) hF.continuousAt

/-- Derivative formula $U'(u) = F(u)$ for the mechanical potential. -/
theorem deriv_kppMechanicalPotential {F : ℝ → ℝ} (hF : Continuous F) (u : ℝ) :
    deriv (kppMechanicalPotential F) u = F u :=
  (hasDerivAt_kppMechanicalPotential hF u).deriv

/-- Mechanical total energy $E(\xi) = \frac{1}{2} u_\xi(\xi)^2 + U(u(\xi))$ of the unit-mass
Newtonian particle moving in the potential well $U$ with coordinate $u(\xi)$ and time $\xi$. -/
def kppMechanicalEnergy (F u : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv u ξ ^ 2 + kppMechanicalPotential F (u ξ)

/-- Unapplied definitional equation for `kppMechanicalEnergy`. -/
theorem kppMechanicalEnergy_def (F u : ℝ → ℝ) :
    kppMechanicalEnergy F u =
      fun ξ ↦ (1 / 2 : ℝ) * deriv u ξ ^ 2 + kppMechanicalPotential F (u ξ) := by
  rfl

/-- Pointwise evaluation formula for `kppMechanicalEnergy`. -/
@[simp, grind =]
theorem kppMechanicalEnergy_apply (F u : ℝ → ℝ) (ξ : ℝ) :
    kppMechanicalEnergy F u ξ =
      (1 / 2 : ℝ) * deriv u ξ ^ 2 + kppMechanicalPotential F (u ξ) := by
  rfl

/-- **Mechanical frictional dissipation identity**: along any $C^2$ solution of
$u_{\xi\xi} + c u_\xi = -F(u)$, the mechanical energy dissipates with friction coefficient $c$ as
$\frac{d}{d\xi}\bigl(\frac{1}{2} u_\xi^2 + U(u)\bigr) = -c u_\xi^2$. -/
theorem deriv_kppMechanicalEnergy {F u : ℝ → ℝ} {c : ℝ}
    (hF : Continuous F) (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ, deriv (deriv u) ξ + c * deriv u ξ = -F (u ξ)) (ξ : ℝ) :
    deriv (kppMechanicalEnergy F u) ξ = -c * deriv u ξ ^ 2 := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) u := by exact_mod_cast hu
  have hu_diff : DifferentiableAt ℝ u ξ := (hu.differentiable (by norm_num)) ξ
  have hdu_diff : DifferentiableAt ℝ (deriv u) ξ :=
    ((contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)) ξ
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * deriv u s ^ 2)
      (deriv u ξ * deriv (deriv u) ξ) ξ := by
    have hpow := (hdu_diff.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    convert hpow using 1
    ring
  have hpot : HasDerivAt (fun s ↦ kppMechanicalPotential F (u s))
      (F (u ξ) * deriv u ξ) ξ :=
    (hasDerivAt_kppMechanicalPotential hF (u ξ)).comp ξ hu_diff.hasDerivAt
  have htot := hkin.add hpot
  have hval : deriv u ξ * deriv (deriv u) ξ + F (u ξ) * deriv u ξ = -c * deriv u ξ ^ 2 := by
    have h := hode ξ
    have hdd : deriv (deriv u) ξ = -F (u ξ) - c * deriv u ξ := by linarith
    rw [hdd]
    ring
  rw [hval] at htot
  exact htot.deriv

/-- **Equilibrium stability of the mechanical potential $U$**: under the KPP hypotheses
$F(0) = F(1) = 0$, $F'(0) > 0$, and $F'(1) < 0$, both $u = 0$ and $u = 1$ are critical points of
$U$, with $U''(0) = F'(0) > 0$ (strict local potential minimum, stable mechanical equilibrium) and
$U''(1) = F'(1) < 0$ (strict local potential maximum, unstable mechanical equilibrium). -/
theorem kppMechanicalPotential_equilibria {F : ℝ → ℝ} (hF : Continuous F)
    (hF0 : F 0 = 0) (hF1 : F 1 = 0) (hdF0 : 0 < deriv F 0) (hdF1 : deriv F 1 < 0) :
    deriv (kppMechanicalPotential F) 0 = 0 ∧
      deriv (kppMechanicalPotential F) 1 = 0 ∧
      0 < deriv (deriv (kppMechanicalPotential F)) 0 ∧
      deriv (deriv (kppMechanicalPotential F)) 1 < 0 := by
  have hdU : deriv (kppMechanicalPotential F) = F := funext (deriv_kppMechanicalPotential hF)
  rw [hdU]
  exact ⟨hF0, hF1, hdF0, hdF1⟩

/-! ### Section 2.1: Exclusion of the Independent Variable and Abel Equation -/

/-- **Exclusion of the independent variable (forward equivalence)**: if $p(u(\xi')) = u'(\xi')$ on a
neighborhood of $\xi$, $p$ is differentiable at $u(\xi)$, and $u$ is differentiable at $\xi$ with
$u'(\xi) \neq 0$, then the autonomous second-order ODE $u_{\xi\xi} + c u_\xi = -F(u)$ holds at $\xi$
if and only if the Abel equation of the second kind $p p_u + c p = -F(u)$ holds at $u(\xi)$, and
conversely $p'(u(\xi)) = u_{\xi\xi}(\xi) / u_\xi(\xi)$. -/
theorem abel_ode_iff_of_phase_relation {F u p : ℝ → ℝ} {c ξ : ℝ}
    (hp_loc : p ∘ u =ᶠ[𝓝 ξ] deriv u)
    (hp_diff : DifferentiableAt ℝ p (u ξ))
    (hu_diff : DifferentiableAt ℝ u ξ)
    (hdu_ne : deriv u ξ ≠ 0) :
    deriv p (u ξ) = deriv (deriv u) ξ / deriv u ξ ∧
      (deriv (deriv u) ξ + c * deriv u ξ = -F (u ξ) ↔
        p (u ξ) * deriv p (u ξ) + c * p (u ξ) = -F (u ξ)) := by
  have hp_eq : p (u ξ) = deriv u ξ := hp_loc.eq_of_nhds
  have hcomp : HasDerivAt (p ∘ u) (deriv p (u ξ) * deriv u ξ) ξ :=
    hp_diff.hasDerivAt.comp ξ hu_diff.hasDerivAt
  have hd2_raw : deriv (deriv u) ξ = deriv p (u ξ) * deriv u ξ := by
    rw [← hp_loc.deriv_eq, hcomp.deriv]
  have hdp : deriv p (u ξ) = deriv (deriv u) ξ / deriv u ξ := by
    rw [hd2_raw, mul_div_cancel_right₀ _ hdu_ne]
  have hd2 : deriv (deriv u) ξ = p (u ξ) * deriv p (u ξ) := by
    rw [hd2_raw, hp_eq, mul_comm]
  refine ⟨hdp, ?_⟩
  rw [hd2, hp_eq]

/-- **Exclusion of the independent variable (converse reconstruction)**: if $p$ solves the Abel
equation of the second kind $p(v) p'(v) + c p(v) = -F(v)$ on a state set $S$, and
$u : \mathbb{R} \to \mathbb{R}$ satisfies $u(\xi) \in S$ and $u'(\xi) = p(u(\xi))$ with $p$
differentiable at $u(\xi)$ for every $\xi$, then $u$ solves the second-order traveling-wave ODE
$u_{\xi\xi} + c u_\xi = -F(u(\xi))$ everywhere on $\mathbb{R}$. -/
theorem travelingWave_ode_of_abel_ode {F p u : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (habel : ∀ v ∈ S, p v * deriv p v + c * p v = -F v)
    (hu_mem : ∀ ξ, u ξ ∈ S)
    (hu_deriv : ∀ ξ, HasDerivAt u (p (u ξ)) ξ)
    (hp_diff : ∀ ξ, DifferentiableAt ℝ p (u ξ)) (ξ : ℝ) :
    deriv (deriv u) ξ + c * deriv u ξ = -F (u ξ) := by
  have hdu_fun : deriv u = p ∘ u := funext fun s ↦ (hu_deriv s).deriv
  have hcomp : HasDerivAt (p ∘ u) (deriv p (u ξ) * p (u ξ)) ξ :=
    (hp_diff ξ).hasDerivAt.comp ξ (hu_deriv ξ)
  rw [hdu_fun, hcomp.deriv]
  change deriv p (u ξ) * p (u ξ) + c * p (u ξ) = -F (u ξ)
  rw [mul_comm (deriv p (u ξ)) (p (u ξ))]
  exact habel (u ξ) (hu_mem ξ)

/-! ### Section 2.2: General Factorization Method for Generalized Abel Equations -/

/-- **General factorization method**: if $-F(u) = \Phi(u)\Psi(u)$ on $S$, $\Phi$ is differentiable
on $S$, and the constant multiplier $P$ and damping function $\gamma$ satisfy
$P^2 \Phi'(u) + P \gamma(u) = \Psi(u)$ on $S$, then $p(u) = P \Phi(u)$ solves the generalized Abel
equation $p(u) p'(u) + \gamma(u) p(u) = -F(u)$ for every $u \in S$. -/
theorem abel_general_factorization {F Φ Ψ γ : ℝ → ℝ} {S : Set ℝ} {P : ℝ}
    (hfact : ∀ u ∈ S, -F u = Φ u * Ψ u)
    (hΦ : ∀ u ∈ S, DifferentiableAt ℝ Φ u)
    (hcompat : ∀ u ∈ S, P ^ 2 * deriv Φ u + P * γ u = Ψ u) :
    ∀ u ∈ S, (P * Φ u) * deriv (fun v ↦ P * Φ v) u + γ u * (P * Φ u) = -F u := by
  intro u hu
  have hd : deriv (fun v ↦ P * Φ v) u = P * deriv Φ u :=
    ((hΦ u hu).hasDerivAt.const_mul P).deriv
  rw [hd, hfact u hu, ← hcompat u hu]
  ring

/-- **Constant-damping factorization specialization**: for nonlinear reactions of the form
$F(u) = (u - A(u))(\chi A'(u) + a)$ with $P^2 = \chi$, $P \neq 0$, and wave speed $c = P + a / P$,
the phase profile $p(u) = P (A(u) - u)$ satisfies the compatibility identity
$P^2 (A'(u) - 1) + P c = \chi A'(u) + a$ and solves the Abel equation
$p(u) p'(u) + c p(u) = -F(u)$ wherever $A$ is differentiable. -/
theorem abel_factorization_linear_combo {A : ℝ → ℝ} {S : Set ℝ} {χ a P c : ℝ}
    (hA : ∀ u ∈ S, DifferentiableAt ℝ A u)
    (hP_sq : P ^ 2 = χ) (hP_ne : P ≠ 0) (hc : c = P + a / P) :
    (∀ u ∈ S, P ^ 2 * (deriv A u - 1) + P * c = χ * deriv A u + a) ∧
      ∀ u ∈ S,
        (P * (A u - u)) * deriv (fun v ↦ P * (A v - v)) u + c * (P * (A u - u)) =
          -((u - A u) * (χ * deriv A u + a)) := by
  have hcompat : ∀ u ∈ S, P ^ 2 * (deriv A u - 1) + P * c = χ * deriv A u + a := by
    intro u _
    rw [hc, ← hP_sq]
    field_simp [hP_ne]
    ring
  refine ⟨hcompat, ?_⟩
  exact abel_general_factorization
    (F := fun u ↦ (u - A u) * (χ * deriv A u + a))
    (Φ := fun u ↦ A u - u)
    (Ψ := fun u ↦ χ * deriv A u + a)
    (γ := fun _ ↦ c) (S := S) (P := P)
    (fun u _ ↦ by ring)
    (fun u hu ↦ (hA u hu).sub differentiableAt_id)
    (fun u hu ↦ by
      have hd : deriv (fun v ↦ A v - v) u = deriv A u - 1 :=
        ((hA u hu).hasDerivAt.sub (hasDerivAt_id u)).deriv
      rw [hd]
      exact hcompat u hu)

/-! ### Section 2.3: Exact Traveling-Wave Solutions of the Generalized KPP Equation -/

/-- Generalized KPP reaction nonlinearity $F(u) = u (1 - u^n) (u^n + a)$. -/
def genKppReaction (n a u : ℝ) : ℝ :=
  u * (1 - u ^ n) * (u ^ n + a)

/-- Unapplied definitional equation for `genKppReaction`. -/
theorem genKppReaction_def (n a : ℝ) :
    genKppReaction n a = fun u ↦ u * (1 - u ^ n) * (u ^ n + a) := by
  rfl

/-- Pointwise evaluation formula for `genKppReaction`. -/
@[simp, grind =]
theorem genKppReaction_apply (n a u : ℝ) :
    genKppReaction n a u = u * (1 - u ^ n) * (u ^ n + a) := by
  rfl

/-- Phase-profile multiplier $P = 1 / \sqrt{n + 1}$ for the generalized KPP family. -/
def genKppSlope (n : ℝ) : ℝ :=
  1 / Real.sqrt (n + 1)

/-- Unapplied definitional equation for `genKppSlope`. -/
theorem genKppSlope_def :
    genKppSlope = fun n ↦ 1 / Real.sqrt (n + 1) := by
  rfl

/-- Pointwise evaluation formula for `genKppSlope`. -/
@[simp, grind =]
theorem genKppSlope_apply (n : ℝ) :
    genKppSlope n = 1 / Real.sqrt (n + 1) := by
  rfl

/-- Particular wave speed $c_0 = P + a / P$ at which the generalized KPP traveling-wave ODE admits
an elementary analytical profile. -/
def genKppWaveSpeed (n a : ℝ) : ℝ :=
  genKppSlope n + a / genKppSlope n

/-- Unapplied definitional equation for `genKppWaveSpeed`. -/
theorem genKppWaveSpeed_def (n : ℝ) :
    genKppWaveSpeed n = fun a ↦ genKppSlope n + a / genKppSlope n := by
  rfl

/-- Pointwise evaluation formula for `genKppWaveSpeed`. -/
@[simp, grind =]
theorem genKppWaveSpeed_apply (n a : ℝ) :
    genKppWaveSpeed n a = genKppSlope n + a / genKppSlope n := by
  rfl

/-- Exact phase-space profile $p_0(u) = P u (u^n - 1)$ solving the generalized KPP Abel equation at
wave speed $c_0$. -/
def genKppPhase (n u : ℝ) : ℝ :=
  genKppSlope n * u * (u ^ n - 1)

/-- Unapplied definitional equation for `genKppPhase`. -/
theorem genKppPhase_def (n : ℝ) :
    genKppPhase n = fun u ↦ genKppSlope n * u * (u ^ n - 1) := by
  rfl

/-- Pointwise evaluation formula for `genKppPhase`. -/
@[simp, grind =]
theorem genKppPhase_apply (n u : ℝ) :
    genKppPhase n u = genKppSlope n * u * (u ^ n - 1) := by
  rfl

/-- Exact analytical traveling-wave profile
$u(\xi) = (\exp(n P \xi) + 1)^{-1 / n}$ for the generalized KPP equation. -/
def genKppWave (n ξ : ℝ) : ℝ :=
  (Real.exp (n * genKppSlope n * ξ) + 1) ^ (-(1 / n))

/-- Unapplied definitional equation for `genKppWave`. -/
theorem genKppWave_def (n : ℝ) :
    genKppWave n = fun ξ ↦ (Real.exp (n * genKppSlope n * ξ) + 1) ^ (-(1 / n)) := by
  rfl

/-- Pointwise evaluation formula for `genKppWave`. -/
@[simp, grind =]
theorem genKppWave_apply (n ξ : ℝ) :
    genKppWave n ξ = (Real.exp (n * genKppSlope n * ξ) + 1) ^ (-(1 / n)) := by
  rfl

/-- Strict positivity of `genKppSlope n` for $n > -1$ (in particular for $n > 0$). -/
theorem genKppSlope_pos {n : ℝ} (hn : -1 < n) : 0 < genKppSlope n := by
  rw [genKppSlope_apply]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- Algebraic identity $P^2 = 1 / (n + 1)$ for $n \ge -1$. -/
theorem genKppSlope_sq {n : ℝ} (hn : -1 ≤ n) :
    genKppSlope n ^ 2 = 1 / (n + 1) := by
  rw [genKppSlope_apply, div_pow, one_pow, Real.sq_sqrt (by linarith)]

/-- Strict positivity of `genKppWaveSpeed n a` for $n > 0$ and $a \ge 0$. -/
theorem genKppWaveSpeed_pos {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    0 < genKppWaveSpeed n a := by
  have hP : 0 < genKppSlope n := genKppSlope_pos (by linarith)
  rw [genKppWaveSpeed_apply]
  exact add_pos_of_pos_of_nonneg hP (div_nonneg ha hP.le)

/-- Equilibrium zeros $F(0) = 0$ and $F(1) = 0$ of `genKppReaction n a`. -/
theorem genKppReaction_zeros (n a : ℝ) :
    genKppReaction n a 0 = 0 ∧ genKppReaction n a 1 = 0 := by
  simp [genKppReaction_apply]

/-- Equilibrium boundary conditions $p_0(0) = 0$ and $p_0(1) = 0$ for `genKppPhase n`. -/
theorem genKppPhase_zeros (n : ℝ) :
    genKppPhase n 0 = 0 ∧ genKppPhase n 1 = 0 := by
  simp [genKppPhase_apply]

/-- Derivative of the phase profile $p_0(u) = P u (u^n - 1)$ on $(0, \infty)$:
$p_0'(u) = P ((n + 1) u^n - 1)$. -/
theorem hasDerivAt_genKppPhase {n u : ℝ} (hu : 0 < u) :
    HasDerivAt (genKppPhase n) (genKppSlope n * ((n + 1) * u ^ n - 1)) u := by
  have h_un1 : ∀ x : ℝ, 0 < x → x * (x ^ n - 1) = x ^ (n + 1) - x := by
    intro x hx
    rw [Real.rpow_add hx, Real.rpow_one]
    ring
  have heq : (fun x ↦ genKppSlope n * (x ^ (n + 1) - x)) =ᶠ[𝓝 u] genKppPhase n := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [genKppPhase_apply, mul_assoc, h_un1 x hx]
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) ((n + 1) * u ^ n) u := by
    have h := Real.hasDerivAt_rpow_const (p := n + 1) (Or.inl hu.ne')
    simpa [add_sub_cancel_right] using h
  have hd_diff : HasDerivAt (fun x : ℝ ↦ genKppSlope n * (x ^ (n + 1) - x))
      (genKppSlope n * ((n + 1) * u ^ n - 1)) u :=
    (hd_pow.sub (hasDerivAt_id u)).const_mul (genKppSlope n)
  exact hd_diff.congr_of_eventuallyEq heq.symm

/-- Pointwise derivative formula for `genKppPhase n` on $(0, \infty)$. -/
theorem deriv_genKppPhase {n u : ℝ} (hu : 0 < u) :
    deriv (genKppPhase n) u = genKppSlope n * ((n + 1) * u ^ n - 1) :=
  (hasDerivAt_genKppPhase hu).deriv

/-- Differentiability of `genKppPhase n` on $(0, \infty)$. -/
theorem differentiableAt_genKppPhase {n u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (genKppPhase n) u :=
  (hasDerivAt_genKppPhase hu).differentiableAt

/-- Factorization compatibility identity $P^2 ((n + 1) u^n - 1) + P c_0 = u^n + a$ for the
generalized KPP reaction. -/
theorem genKpp_factorization_compatibility {n a : ℝ} (hn : 0 < n) (u : ℝ) :
    genKppSlope n ^ 2 * ((n + 1) * u ^ n - 1) +
        genKppSlope n * genKppWaveSpeed n a = u ^ n + a := by
  have hP_ne : genKppSlope n ≠ 0 := (genKppSlope_pos (by linarith)).ne'
  have hn1_ne : n + 1 ≠ 0 := by linarith
  rw [genKppWaveSpeed_apply]
  have hmul : genKppSlope n * (genKppSlope n + a / genKppSlope n) =
      genKppSlope n ^ 2 + a := by
    field_simp [hP_ne]
  rw [hmul, genKppSlope_sq (by linarith)]
  field_simp [hn1_ne]
  ring

/-- **Exact Abel-equation solution for the generalized KPP family**: for $n > 0$ and $u > 0$,
$p_0(u) = P u (u^n - 1)$ satisfies
$p_0(u) p_0'(u) + c_0 p_0(u) = -F(u) = u (u^n - 1) (u^n + a)$. -/
theorem genKppPhase_abel_ode {n a u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    genKppPhase n u * deriv (genKppPhase n) u +
        genKppWaveSpeed n a * genKppPhase n u = -genKppReaction n a u := by
  rw [deriv_genKppPhase hu, genKppPhase_apply, genKppReaction_apply]
  have hcompat := genKpp_factorization_compatibility (a := a) hn u
  calc
    genKppSlope n * u * (u ^ n - 1) * (genKppSlope n * ((n + 1) * u ^ n - 1)) +
        genKppWaveSpeed n a * (genKppSlope n * u * (u ^ n - 1))
      = u * (u ^ n - 1) *
          (genKppSlope n ^ 2 * ((n + 1) * u ^ n - 1) +
            genKppSlope n * genKppWaveSpeed n a) := by ring
    _ = u * (u ^ n - 1) * (u ^ n + a) := by rw [hcompat]
    _ = -(u * (1 - u ^ n) * (u ^ n + a)) := by ring

/-- Smoothness ($C^\infty$) of the exact generalized KPP traveling wave `genKppWave n`. -/
theorem contDiff_genKppWave (n : ℝ) : ContDiff ℝ ∞ (genKppWave n) := by
  rw [genKppWave_def]
  have hbase : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Real.exp (n * genKppSlope n * ξ) + 1) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const
  exact hbase.rpow contDiff_const fun ξ ↦ by positivity

/-- For $n > 0$, the exact generalized KPP wave takes values strictly in $(0, 1)$ everywhere on
$\mathbb{R}$. -/
theorem genKppWave_mem_Ioo {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    genKppWave n ξ ∈ Ioo 0 1 := by
  rw [genKppWave_apply]
  set E := Real.exp (n * genKppSlope n * ξ)
  have hE_pos : 0 < E := Real.exp_pos _
  have hbase_gt : 1 < E + 1 := by linarith
  have hbase_pos : 0 < E + 1 := by linarith
  have hexp_neg : -(1 / n) < 0 := neg_neg_of_pos (one_div_pos.mpr hn)
  exact ⟨Real.rpow_pos_of_pos hbase_pos _, Real.rpow_lt_one_of_one_lt_of_neg hbase_gt hexp_neg⟩

/-- For $n > 0$, the exact generalized KPP wave `genKppWave n` is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_genKppWave {n : ℝ} (hn : 0 < n) : StrictAnti (genKppWave n) := by
  intro ξ₁ ξ₂ hlt
  rw [genKppWave_apply, genKppWave_apply]
  have hP : 0 < genKppSlope n := genKppSlope_pos (by linarith)
  have hrate : 0 < n * genKppSlope n := mul_pos hn hP
  have hexp_lt : Real.exp (n * genKppSlope n * ξ₁) < Real.exp (n * genKppSlope n * ξ₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hrate)
  have hbase_pos : 0 < Real.exp (n * genKppSlope n * ξ₁) + 1 := by positivity
  have hbase_lt : Real.exp (n * genKppSlope n * ξ₁) + 1 <
      Real.exp (n * genKppSlope n * ξ₂) + 1 := by linarith
  have hexp_neg : -(1 / n) < 0 := neg_neg_of_pos (one_div_pos.mpr hn)
  exact Real.rpow_lt_rpow_of_neg hbase_pos hbase_lt hexp_neg

/-- Algebraic power identity $u(\xi)^n = (\exp(n P \xi) + 1)^{-1}$ for $n > 0$. -/
private theorem genKppWave_rpow_eq {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    (genKppWave n ξ) ^ n = (Real.exp (n * genKppSlope n * ξ) + 1)⁻¹ := by
  rw [genKppWave_apply]
  have hbase : 0 ≤ Real.exp (n * genKppSlope n * ξ) + 1 := by positivity
  rw [← Real.rpow_mul hbase]
  have hmul : -(1 / n) * n = -1 := by field_simp [hn.ne']
  rw [hmul, Real.rpow_neg_one]

/-- **First-order autonomous ODE**: for $n > 0$, `genKppWave n` satisfies
$u'(\xi) = p_0(u(\xi)) = P u(\xi) (u(\xi)^n - 1)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_genKppWave {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    HasDerivAt (genKppWave n) (genKppPhase n (genKppWave n ξ)) ξ := by
  let r := n * genKppSlope n
  let E := Real.exp (r * ξ)
  have hbase_pos : 0 < E + 1 := by positivity
  have hlin : HasDerivAt (fun s ↦ r * s) r ξ := by
    simpa using (hasDerivAt_id ξ).const_mul r
  have hexp : HasDerivAt (fun s ↦ Real.exp (r * s) + 1) (E * r) ξ :=
    (hlin.exp).add_const 1
  have hrpow : HasDerivAt (genKppWave n)
      ((E * r) * (-(1 / n)) * (E + 1) ^ (-(1 / n) - 1) +
        0 * (E + 1) ^ (-(1 / n)) * Real.log (E + 1)) ξ := by
    rw [genKppWave_def]
    exact hexp.rpow (hasDerivAt_const ξ (-(1 / n))) hbase_pos
  convert hrpow using 1
  rw [zero_mul, zero_mul, add_zero, genKppPhase_apply, genKppWave_rpow_eq hn ξ, genKppWave_apply]
  change genKppSlope n * (E + 1) ^ (-(1 / n)) * ((E + 1)⁻¹ - 1) =
    E * r * -(1 / n) * (E + 1) ^ (-(1 / n) - 1)
  have hrpow_sub : (E + 1) ^ (-(1 / n) - 1) = (E + 1) ^ (-(1 / n)) * (E + 1)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_neg_one]
  rw [hrpow_sub]
  have hr_div : r * (-(1 / n)) = -genKppSlope n := by
    dsimp [r]
    field_simp [hn.ne']
  have hinv_sub : (E + 1)⁻¹ - 1 = -E * (E + 1)⁻¹ := by
    field_simp [hbase_pos.ne']
    ring
  rw [hinv_sub]
  calc
    genKppSlope n * (E + 1) ^ (-(1 / n)) * (-E * (E + 1)⁻¹)
      = E * (r * (-(1 / n))) * ((E + 1) ^ (-(1 / n)) * (E + 1)⁻¹) := by
          rw [hr_div]
          ring
    _ = E * r * -(1 / n) * ((E + 1) ^ (-(1 / n)) * (E + 1)⁻¹) := by ring

/-- Pointwise first-order ODE $u'(\xi) = p_0(u(\xi))$ for `genKppWave n`. -/
theorem deriv_genKppWave {n : ℝ} (hn : 0 < n) (ξ : ℝ) :
    deriv (genKppWave n) ξ = genKppPhase n (genKppWave n ξ) :=
  (hasDerivAt_genKppWave hn ξ).deriv

/-- **Exact second-order traveling-wave ODE**: for $n > 0$ and any $a \in \mathbb{R}$,
`genKppWave n` solves $u_{\xi\xi} + c_0 u_\xi = -F(u) = u (u^n - 1) (u^n + a)$ everywhere on
$\mathbb{R}$. -/
theorem genKppWave_ode {n a : ℝ} (hn : 0 < n) (ξ : ℝ) :
    deriv (deriv (genKppWave n)) ξ + genKppWaveSpeed n a * deriv (genKppWave n) ξ =
      -genKppReaction n a (genKppWave n ξ) :=
  travelingWave_ode_of_abel_ode (S := Ioi 0)
    (fun _ hv ↦ genKppPhase_abel_ode hn hv)
    (fun s ↦ (genKppWave_mem_Ioo hn s).1)
    (hasDerivAt_genKppWave hn)
    (fun s ↦ differentiableAt_genKppPhase (genKppWave_mem_Ioo hn s).1)
    ξ

/-- Left asymptotic boundary condition $\lim_{\xi \to -\infty} u(\xi) = 1$ for `genKppWave n`
($n > 0$). -/
theorem tendsto_genKppWave_atBot {n : ℝ} (hn : 0 < n) :
    Tendsto (genKppWave n) atBot (𝓝 1) := by
  rw [genKppWave_def]
  have hrate : 0 < n * genKppSlope n := mul_pos hn (genKppSlope_pos (by linarith))
  have hlin : Tendsto (fun ξ : ℝ ↦ n * genKppSlope n * ξ) atBot atBot :=
    tendsto_id.const_mul_atBot hrate
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (n * genKppSlope n * ξ) + 1) atBot (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp hlin).add tendsto_const_nhds
  rw [zero_add] at hexp
  have hrpow : Tendsto (fun y : ℝ ↦ y ^ (-(1 / n))) (𝓝 1) (𝓝 ((1 : ℝ) ^ (-(1 / n)))) :=
    (Real.continuousAt_rpow_const (1 : ℝ) (-(1 / n)) (Or.inl one_ne_zero)).tendsto
  rw [Real.one_rpow] at hrpow
  exact hrpow.comp hexp

/-- Right asymptotic boundary condition $\lim_{\xi \to +\infty} u(\xi) = 0$ for `genKppWave n`
($n > 0$). -/
theorem tendsto_genKppWave_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (genKppWave n) atTop (𝓝 0) := by
  rw [genKppWave_def]
  have hrate : 0 < n * genKppSlope n := mul_pos hn (genKppSlope_pos (by linarith))
  have hlin : Tendsto (fun ξ : ℝ ↦ n * genKppSlope n * ξ) atTop atTop :=
    tendsto_id.const_mul_atTop hrate
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (n * genKppSlope n * ξ) + 1) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlin).atTop_add tendsto_const_nhds
  exact (tendsto_rpow_neg_atTop (one_div_pos.mpr hn)).comp hexp

/-- **Exact global classical PDE solution**: for $n > 0$ and any $a \in \mathbb{R}$,
$(t, x) \mapsto u(x - c_0 t)$ with $u = \mathrm{genKppWave}\,n$ and
$c_0 = \mathrm{genKppWaveSpeed}\,n\,a$ is a global classical solution of the generalized KPP PDE
$\partial_t U - \partial_{xx} U = F(U)$. -/
theorem isGlobalClassicalSolution_genKppWave {n a : ℝ} (hn : 0 < n) :
    TauCeti.PDE.IsGlobalClassicalSolution
      (fun _ _ z ↦ genKppReaction n a z)
      (genKppWave n)
      (TauCeti.PDE.travelingWaveSol (genKppWave n) (genKppWaveSpeed n a)) :=
  kpp_isGlobalClassicalSolution_of_ode
    ((contDiff_genKppWave n).of_le (by norm_num))
    (genKppWave_ode hn)

/-! ### Section 2.4: Fisher--KPP Traveling-Front Bridge and Classical Fisher Wave -/

/-- When $0 < n$ and $a \ge 1$ (so that $u \mapsto u(1 - u^n)(u^n + a)$ is $C^1([0, 1])$ and
sublinear $F(u) / u = (1 - u^n)(u^n + a)$ is nonincreasing on $(0, 1]$), `genKppReaction n a`
satisfies the canonical `TauCeti.PDE.IsFisherKPP` condition. -/
theorem isFisherKPP_genKppReaction {n a : ℝ} (hn : 0 < n) (ha : 1 ≤ a) :
    TauCeti.PDE.IsFisherKPP (genKppReaction n a) := by
  have h_eq : ∀ u ∈ Icc (0 : ℝ) 1,
      genKppReaction n a u = a * u + (1 - a) * u ^ (n + 1) - u ^ (2 * n + 1) := by
    intro u hu
    rw [genKppReaction_apply]
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [Real.zero_rpow hn.ne', Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      ring
    · have h1 : u ^ (n + 1) = u * u ^ n := by
        rw [Real.rpow_add hu_pos, Real.rpow_one, mul_comm]
      have h2 : u ^ (2 * n + 1) = u * (u ^ n) ^ 2 := by
        rw [show 2 * n + 1 = 1 + n * 2 by ring, Real.rpow_add hu_pos, Real.rpow_one,
          Real.rpow_mul hu_pos.le]
        norm_cast
      rw [h1, h2]
      ring
  rw [TauCeti.PDE.isFisherKPP_congr h_eq, TauCeti.PDE.isFisherKPP_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc1 : ContDiff ℝ (1 : ℕ) (fun u : ℝ ↦ u ^ (n + 1)) :=
      Real.contDiff_rpow_const_of_le (by norm_num; linarith)
    have hc2 : ContDiff ℝ (1 : ℕ) (fun u : ℝ ↦ u ^ (2 * n + 1)) :=
      Real.contDiff_rpow_const_of_le (by norm_num; linarith)
    have htot : ContDiff ℝ 1
        (fun u : ℝ ↦ a * u + (1 - a) * u ^ (n + 1) - u ^ (2 * n + 1)) := by
      exact_mod_cast ((contDiff_const.mul contDiff_id).add
        (contDiff_const.mul hc1)).sub hc2
    exact htot.contDiffOn
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring
  · rw [Real.one_rpow, Real.one_rpow]
    ring
  · intro s hs
    rw [← h_eq s (Ioo_subset_Icc_self hs), genKppReaction_apply]
    have hsn_lt : s ^ n < 1 := Real.rpow_lt_one hs.1.le hs.2 hn
    have hsn_pos : 0 < s ^ n := Real.rpow_pos_of_pos hs.1 n
    exact mul_pos (mul_pos hs.1 (by linarith)) (by linarith)
  · intro u hu v hv huv
    have hqu : (a * u + (1 - a) * u ^ (n + 1) - u ^ (2 * n + 1)) / u =
        a + (1 - a) * u ^ n - (u ^ n) ^ 2 := by
      rw [← h_eq u ⟨hu.1.le, hu.2⟩, genKppReaction_apply,
        mul_assoc, mul_div_cancel_left₀ _ hu.1.ne']
      ring
    have hqv : (a * v + (1 - a) * v ^ (n + 1) - v ^ (2 * n + 1)) / v =
        a + (1 - a) * v ^ n - (v ^ n) ^ 2 := by
      rw [← h_eq v ⟨hv.1.le, hv.2⟩, genKppReaction_apply,
        mul_assoc, mul_div_cancel_left₀ _ hv.1.ne']
      ring
    dsimp only
    rw [hqu, hqv]
    have hun_nn : 0 ≤ u ^ n := Real.rpow_nonneg hu.1.le n
    have hvn_nn : 0 ≤ v ^ n := Real.rpow_nonneg hv.1.le n
    have huv_n : u ^ n ≤ v ^ n := Real.rpow_le_rpow hu.1.le huv hn.le
    have hnonneg : 0 ≤ (v ^ n - u ^ n) * ((a - 1) + (u ^ n + v ^ n)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (a + (1 - a) * u ^ n - (u ^ n) ^ 2) -
        (a + (1 - a) * v ^ n - (v ^ n) ^ 2) =
        (v ^ n - u ^ n) * ((a - 1) + (u ^ n + v ^ n)) by ring]

/-- **Canonical `IsTravelingFront` bridge**: for any $n > 0$ and $a \in \mathbb{R}$, `genKppWave n`
is a canonical `TauCeti.PDE.IsTravelingFront` of `genKppReaction n a` with wave speed
`genKppWaveSpeed n a` (connecting $1$ at $-\infty$ to $0$ at $+\infty$ monotonically inside
$(0, 1)$). -/
theorem isTravelingFront_genKppWave {n a : ℝ} (hn : 0 < n) :
    TauCeti.PDE.IsTravelingFront
      (genKppReaction n a) (genKppWaveSpeed n a) (genKppWave n) := by
  rw [TauCeti.PDE.isTravelingFront_iff]
  refine ⟨(contDiff_genKppWave n).of_le (by norm_num), genKppWave_mem_Ioo hn,
    strictAnti_genKppWave hn, tendsto_genKppWave_atBot hn, tendsto_genKppWave_atTop hn,
    fun s ↦ ?_⟩
  have hmem : genKppWave n s ∈ Icc 0 1 := Ioo_subset_Icc_self (genKppWave_mem_Ioo hn s)
  rw [TauCeti.PDE.kppExt_of_mem_Icc hmem]
  linarith [genKppWave_ode (a := a) hn s]

/-- Specialization of `genKppReaction` to $n = 1 / 2$ and $a = 1$ recovers the classical Fisher
logistic nonlinearity $u (1 - u)$ on $[0, \infty)$. -/
theorem genKppReaction_fisher {u : ℝ} (hu : 0 ≤ u) :
    genKppReaction (1 / 2) 1 u = u * (1 - u) := by
  rw [genKppReaction_apply]
  have hsq : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num
  calc
    u * (1 - u ^ (1 / 2 : ℝ)) * (u ^ (1 / 2 : ℝ) + 1)
      = u * (1 - (u ^ (1 / 2 : ℝ)) ^ 2) := by ring
    _ = u * (1 - u) := by rw [hsq]

/-- Classical Ablowitz--Zeppetella Fisher slope $P = 1 / \sqrt{3 / 2} = \sqrt{2 / 3}$ for
$n = 1 / 2$. -/
theorem genKppSlope_fisher :
    genKppSlope (1 / 2) = Real.sqrt (2 / 3) := by
  rw [genKppSlope_apply, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    one_div, ← Real.sqrt_inv, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]

/-- **Classical Fisher exact wave speed**: for $n = 1 / 2$ and $a = 1$,
$c_0 = 5 / \sqrt{6}$. -/
theorem genKppWaveSpeed_fisher :
    genKppWaveSpeed (1 / 2) 1 = 5 / Real.sqrt 6 := by
  rw [genKppWaveSpeed_apply, genKppSlope_apply, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h32 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num), hs4]
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h32]
  field_simp [hs6_ne]
  norm_num

/-- **Classical Ablowitz--Zeppetella Fisher exact wave profile**: for $n = 1 / 2$,
$u(\xi) = 1 / (\exp(\xi / \sqrt{6}) + 1)^2$. -/
theorem genKppWave_fisher (ξ : ℝ) :
    genKppWave (1 / 2) ξ = 1 / (Real.exp (ξ / Real.sqrt 6) + 1) ^ 2 := by
  rw [genKppWave_apply]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrate : (1 / 2 : ℝ) * genKppSlope (1 / 2) * ξ = ξ / Real.sqrt 6 := by
    rw [genKppSlope_apply, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num), hs4]
    have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs6_ne]
  have hexp_pow : -((1 : ℝ) / (1 / 2)) = (-2 : ℝ) := by norm_num
  have hbase_nn : 0 ≤ Real.exp (ξ / Real.sqrt 6) + 1 := by positivity
  rw [hrate, hexp_pow, Real.rpow_neg hbase_nn, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, one_div]

end Papers.arxiv_2410_12873
