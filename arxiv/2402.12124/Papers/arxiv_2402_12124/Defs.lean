module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

/-!
# Definitions for the Delta-Protocol Brownian Oscillator (`arXiv:2402.12124v1`)

Core physical parameter structures, canonical phase-space Boltzmann–Gibbs equilibrium measure,
instantaneous quench and delta-protocol microscopic work observables, moment-generating functions,
closed-form Bessel-$K_0$ work distributions, generalized Langevin relaxation systems, response
functions, solvable bath models, and Bromwich inversion integrands for Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`).

## Main declarations

- `OscillatorParams`, `QuenchProtocolParams`, `DeltaProtocolParams`: canonical harmonic oscillator
  and time-dependent stiffness protocol parameters (Eqs. 4, 12, 14).
- `partitionFunction`, `eqPhaseDensity`, `eqPhaseMeasure`: canonical Boltzmann–Gibbs equilibrium
  phase-space measure $\rho_0(q, v)\,dq\,dv$ (Eq. 6).
- `quenchStiffness`, `quenchMicroWork`, `quenchMeanWork`, `quenchWorkPDF`, `freeEnergy`,
  `deltaFreeEnergy`: instantaneous quench protocol and $\chi^2_1$ work statistics (Eqs. 4–11).
- `deltaMicroWork`, `deltaMeanWork`, `workMGF`, `dimensionlessWorkPDF`, `deltaWorkPDF`,
  `deltaWorkAsympPos`, `deltaWorkAsympNeg`, `deltaWorkLargeAlphaPos`, `deltaWorkLargeAlphaNeg`:
  delta-protocol work, MGF, and Bessel-$K_0$ distributions (Eqs. 13–29).
- `bromwichLowerRoot`, `bromwichUpperRoot`, `bromwichIntegrand`: convergence boundaries
  $t_1, t_2$ and Bromwich inversion integrand (Eqs. A5, A7).
- `RelaxationSystem`, `gleDisplacement`, `gleVelocity`, `gleInitialSlipDisplacement`,
  `gleInitialSlipVelocity`, `meanSqDisplacement`, `meanSqVelocity`, `meanPotentialEnergy`,
  `meanKineticEnergy`, `responseFunction`: generalized Langevin relaxation system and
  fluctuation observables (Eqs. 44–65, 77, 87).
- `rectangularStiffness`, `rectangularMicroWork`, `gaussianStiffness`, `overdampedRate1`,
  `overdampedRate2`, `overdampedG0`, `overdampedS0`, `overdampedR0`, `rubinKernel`, `rubinG0`,
  `rubinS0`, `rubinR0`, `rubinResponse`, `overdampedRectDisplacement`: rectangular, Gaussian,
  overdamped, and Rubin chain models (Eqs. 66–68, 79–86).

## Source correspondence

- All numbered formulas in `main.tex` (Sections 1–8 and Appendix) are formalized through the
  definitional `*_def` lemmas exported in this module.

## Formalization Notes

- Eqs. (26)–(27) (`main.tex:299-312`) omit $|\cdot|$ around $\alpha$ in the denominator prefactor;
  `deltaWorkAsympPos` and `deltaWorkAsympNeg` record the corrected $|\alpha|$ prefactor.
- Eqs. (A7)–(A9) (`main.tex:1012, 1029, 1035`) print $s^{s w}$ instead of $e^{s w}$;
  `bromwichIntegrand` uses the intended $e^{s w}$ numerator.
-/

namespace Papers.arxiv_2402_12124

open MeasureTheory Set

@[expose] public section

/-- Physical parameters of a classical 1D harmonic oscillator in thermal equilibrium at
temperature `T > 0` (in energy units, $k_B = 1$) with mass `m > 0` and stiffness `k₀ > 0`. -/
structure OscillatorParams where
  /-- Oscillator mass $m > 0$. -/
  m : ℝ
  /-- Initial harmonic stiffness $k_0 > 0$. -/
  k₀ : ℝ
  /-- Bath temperature $T > 0$ in energy units. -/
  T : ℝ
  /-- Positivity of the oscillator mass. -/
  hm : 0 < m
  /-- Positivity of the initial stiffness. -/
  hk₀ : 0 < k₀
  /-- Positivity of the bath temperature. -/
  hT : 0 < T

/-- Natural angular frequency $\omega_0 = \sqrt{k_0 / m}$ of the unperturbed oscillator. -/
noncomputable def OscillatorParams.ω₀ (p : OscillatorParams) : ℝ :=
  Real.sqrt (p.k₀ / p.m)

/-- Parameters for the instantaneous quench protocol $k(t) = k_0 + (k_1 - k_0)\theta(t)$
(Eq. 4 of `arXiv:2402.12124v1`). -/
structure QuenchProtocolParams extends OscillatorParams where
  /-- Final stiffness $k_1 > 0$ after the quench at $t = 0$. -/
  k₁ : ℝ
  /-- Positivity of the post-quench stiffness. -/
  hk₁ : 0 < k₁

/-- Parameters for the Dirac delta stiffness protocol $k(t) = k_0 + a\,\delta(t)$
(Eq. 12 of `arXiv:2402.12124v1`). -/
structure DeltaProtocolParams extends OscillatorParams where
  /-- Perturbation strength $a \in \mathbb{R}$ (units of mass/time). -/
  a : ℝ

/-- Characteristic dimensionless perturbation strength $\alpha = a / (m \omega_0)$
(Eq. 14 of `arXiv:2402.12124v1`). -/
noncomputable def DeltaProtocolParams.α (p : DeltaProtocolParams) : ℝ :=
  p.a / (p.m * p.ω₀)

/-- Auxiliary dimensionless parameter $\Delta = \sqrt{4/\alpha^2 + 1}$ governing the Bessel-$K_0$
work distribution (Eq. 23 of `arXiv:2402.12124v1`). -/
noncomputable def deltaParam (α : ℝ) : ℝ :=
  Real.sqrt (4 / α ^ 2 + 1)

/-- Auxiliary dimensionless parameter $\Delta = \sqrt{4/\alpha^2 + 1}$ for `DeltaProtocolParams`. -/
noncomputable def DeltaProtocolParams.Δ (p : DeltaProtocolParams) : ℝ :=
  deltaParam p.α

/-- Phase-space canonical partition function $Z = 2\pi T / \sqrt{m k_0}$ for the $(q, v)$
Boltzmann–Gibbs distribution (Eq. 6 of `arXiv:2402.12124v1`). -/
noncomputable def partitionFunction (p : OscillatorParams) : ℝ :=
  2 * Real.pi * p.T / Real.sqrt (p.m * p.k₀)

/-- Canonical phase-space equilibrium density $\rho_0(q, v)$ at temperature $T$
(Eq. 6 of `arXiv:2402.12124v1`). -/
noncomputable def eqPhaseDensity (p : OscillatorParams) (qv : ℝ × ℝ) : ℝ :=
  (partitionFunction p)⁻¹ *
    Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T))

/-- Canonical Boltzmann–Gibbs equilibrium measure on phase space $\mathbb{R} \times \mathbb{R}$
with density $\rho_0(q, v)$ with respect to Lebesgue measure. -/
noncomputable def eqPhaseMeasure (p : OscillatorParams) : Measure (ℝ × ℝ) :=
  volume.withDensity fun qv ↦ ENNReal.ofReal (eqPhaseDensity p qv)

/-- Step function $\theta(t) = \mathbf{1}_{(0, \infty)}(t)$ used in the instantaneous quench. -/
noncomputable def heavisideStep (t : ℝ) : ℝ :=
  if 0 < t then 1 else 0

/-- Stiffness protocol $k(t) = k_0 + (k_1 - k_0)\theta(t)$ for the instantaneous quench
(Eq. 4 of `arXiv:2402.12124v1`). -/
noncomputable def quenchStiffness (p : QuenchProtocolParams) (t : ℝ) : ℝ :=
  p.k₀ + (p.k₁ - p.k₀) * heavisideStep t

/-- Microscopic work $W = \frac{1}{2}(k_1 - k_0)q^2$ for the instantaneous quench
(Eq. 5 / Eq. `W_aux` of `arXiv:2402.12124v1`). -/
noncomputable def quenchMicroWork (p : QuenchProtocolParams) (q : ℝ) : ℝ :=
  (p.k₁ - p.k₀) / 2 * q ^ 2

/-- Equilibrium average work $\langle W\rangle = \frac{k_1 - k_0}{k_0}\frac{T}{2}$ for the
instantaneous quench (Eq. 7 of `arXiv:2402.12124v1`). -/
noncomputable def quenchMeanWork (p : QuenchProtocolParams) : ℝ :=
  (p.k₁ - p.k₀) / p.k₀ * (p.T / 2)

/-- Work probability density function $f(W)$ for the instantaneous quench
(Eq. 9 of `arXiv:2402.12124v1`). -/
noncomputable def quenchWorkPDF (p : QuenchProtocolParams) (W : ℝ) : ℝ :=
  let wBar := quenchMeanWork p
  if 0 < W / wBar then
    (1 / Real.sqrt (2 * Real.pi * wBar * W)) * Real.exp (-W / (2 * wBar))
  else 0

/-- Equilibrium Helmholtz free energy $F(k) = -T \ln(2\pi T \sqrt{m / k})$ in $(q, p)$ phase space
(Section 1 of `arXiv:2402.12124v1`). -/
noncomputable def freeEnergy (m T k : ℝ) : ℝ :=
  -T * Real.log (2 * Real.pi * T * Real.sqrt (m / k))

/-- Free-energy difference $\Delta F = F(k_1) - F(k_0)$ for the instantaneous quench. -/
noncomputable def deltaFreeEnergy (p : QuenchProtocolParams) : ℝ :=
  freeEnergy p.m p.T p.k₁ - freeEnergy p.m p.T p.k₀

/-- Microscopic work $W(q, v) = \frac{a^2}{2m} q^2 - a q v$ performed on the oscillator by the
delta protocol $k(t) = k_0 + a\,\delta(t)$ (Eq. 13 of `arXiv:2402.12124v1`). -/
noncomputable def deltaMicroWork (p : DeltaProtocolParams) (q v : ℝ) : ℝ :=
  p.a ^ 2 / (2 * p.m) * q ^ 2 - p.a * q * v

/-- Equilibrium mean work $\langle W\rangle = \frac{a^2 T}{2 m k_0} = \frac{\alpha^2}{2} T$
for the delta protocol (Eq. 14 of `arXiv:2402.12124v1`). -/
noncomputable def deltaMeanWork (p : DeltaProtocolParams) : ℝ :=
  p.a ^ 2 * p.T / (2 * p.m * p.k₀)

/-- Moment-generating function $M_w(t) = (1 - \alpha^2(t + t^2))^{-1/2}$ of the dimensionless
work $w = W / T$ (Eq. 15 of `arXiv:2402.12124v1`). -/
noncomputable def workMGF (α t : ℝ) : ℝ :=
  1 / Real.sqrt (1 - α ^ 2 * (t + t ^ 2))

/-- Probability density function $f(w) = \frac{1}{\pi|\alpha|} e^{w/2} K_0(\frac{\Delta}{2}|w|)$
of the dimensionless work $w = W / T$ (Eq. 22 of `arXiv:2402.12124v1`). -/
noncomputable def dimensionlessWorkPDF (α w : ℝ) : ℝ :=
  (1 / (Real.pi * |α|)) * Real.exp (w / 2) * Real.besselK 0 (deltaParam α / 2 * |w|)

/-- Probability density function $f(W) = \frac{1}{\pi|\alpha| T} e^{W/(2T)}
K_0(\frac{\Delta}{2T}|W|)$ of the dimensional work $W$ (Eq. 24 of `arXiv:2402.12124v1`). -/
noncomputable def deltaWorkPDF (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  (1 / (Real.pi * |p.α| * p.T)) *
    Real.exp (W / (2 * p.T)) * Real.besselK 0 (p.Δ / (2 * p.T) * |W|)

/-- Asymptotic tail approximation of $f(W)$ for $W > 0$ with $|\alpha|$ prefactor
(cf. Eq. 26 of `arXiv:2402.12124v1`). -/
noncomputable def deltaWorkAsympPos (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  (1 / (|p.α| * Real.sqrt (p.Δ * Real.pi * p.T * W))) *
    Real.exp (-(p.Δ - 1) / (2 * p.T) * W)

/-- Asymptotic tail approximation of $f(W)$ for $W < 0$ with $|\alpha|$ prefactor
(cf. Eq. 27 of `arXiv:2402.12124v1`). -/
noncomputable def deltaWorkAsympNeg (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  (1 / (|p.α| * Real.sqrt (p.Δ * Real.pi * p.T * |W|))) *
    Real.exp ((p.Δ + 1) / (2 * p.T) * W)

/-- Large-$|\alpha|$ asymptotic form of $f(W)$ for $W > 0$ (Eq. 28 of `arXiv:2402.12124v1`). -/
noncomputable def deltaWorkLargeAlphaPos (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  let wBar := deltaMeanWork p
  (1 / Real.sqrt (2 * Real.pi * wBar * W)) * Real.exp (-W / (2 * wBar))

/-- Large-$|\alpha|$ asymptotic form of $f(W)$ for $W < 0$ (Eq. 29 of `arXiv:2402.12124v1`). -/
noncomputable def deltaWorkLargeAlphaNeg (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  let wBar := deltaMeanWork p
  (1 / Real.sqrt (2 * Real.pi * wBar * |W|)) * Real.exp (W / p.T)

/-- Lower convergence boundary $t_1 = \frac{1 - \sqrt{4/\alpha^2 + 1}}{2} < 0$ of the bilateral
Laplace transform $\mathcal{B}\{f\}(t)$ (Eq. A5 of `arXiv:2402.12124v1`). -/
noncomputable def bromwichLowerRoot (α : ℝ) : ℝ :=
  (1 - deltaParam α) / 2

/-- Upper convergence boundary $t_2 = \frac{1 + \sqrt{4/\alpha^2 + 1}}{2} > 0$ of the bilateral
Laplace transform $\mathcal{B}\{f\}(t)$ (Eq. A5 of `arXiv:2402.12124v1`). -/
noncomputable def bromwichUpperRoot (α : ℝ) : ℝ :=
  (1 + deltaParam α) / 2

/-- Complex Bromwich inversion integrand $\frac{e^{s w}}{|\alpha|\sqrt{(s - t_1)(t_2 - s)}}$
for the bilateral Laplace transform (corrected Eq. A7 of `arXiv:2402.12124v1`). -/
noncomputable def bromwichIntegrand (α w : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * (w : ℂ)) /
    (((|α| : ℝ) : ℂ) *
      Complex.cpow ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s)) (1 / 2 : ℂ))

/-- System of generalized Langevin relaxation functions $(S_0, G_0, R_0)$ associated with a
memory kernel $K$ and natural frequency $\omega_0$ (Eqs. 45–46, 48–49 of `arXiv:2402.12124v1`). -/
structure RelaxationSystem (K : ℝ → ℝ) (ω₀ : ℝ) (S₀ G₀ R₀ : ℝ → ℝ) : Prop where
  /-- $G_0$ is $C^2$. -/
  hG₀_smooth : ContDiff ℝ 2 G₀
  /-- $S_0$ is $C^2$. -/
  hS₀_smooth : ContDiff ℝ 2 S₀
  /-- $R_0$ is $C^1$. -/
  hR₀_smooth : ContDiff ℝ 1 R₀
  /-- Initial value $G_0(0) = 0$. -/
  hG₀_zero : G₀ 0 = 0
  /-- Initial derivative $\dot G_0(0) = 1$. -/
  hG₀_deriv_zero : deriv G₀ 0 = 1
  /-- Initial value $S_0(0) = 1$. -/
  hS₀_zero : S₀ 0 = 1
  /-- Initial derivative $\dot S_0(0) = 0$. -/
  hS₀_deriv_zero : deriv S₀ 0 = 0
  /-- Initial value $R_0(0) = 1$. -/
  hR₀_zero : R₀ 0 = 1
  /-- Initial derivative $\dot R_0(0) = 0$. -/
  hR₀_deriv_zero : deriv R₀ 0 = 0
  /-- Relation $\dot G_0(t) = R_0(t)$. -/
  hG₀_deriv : ∀ t : ℝ, deriv G₀ t = R₀ t
  /-- Relation $\dot S_0(t) = -\omega_0^2 G_0(t)$. -/
  hS₀_deriv : ∀ t : ℝ, deriv S₀ t = -ω₀ ^ 2 * G₀ t
  /-- Volterra integro-differential equation for $R_0 = \dot G_0$. -/
  hR₀_volterra : ∀ t : ℝ,
    deriv R₀ t + (∫ τ in (0 : ℝ)..t, K (t - τ) * R₀ τ) + ω₀ ^ 2 * G₀ t = 0

/-- Trajectory $q(t)$ for $t \ge 0$ solving the generalized Langevin equation under the delta
protocol $k(t) = k_0 + a\,\delta(t)$ (Eq. 44 of `arXiv:2402.12124v1`). -/
noncomputable def gleDisplacement (p : DeltaProtocolParams) (S₀ G₀ ξ : ℝ → ℝ)
    (q₀ v₀ : ℝ) (t : ℝ) : ℝ :=
  S₀ t * q₀ + G₀ t * (v₀ - p.a / p.m * q₀) +
    (1 / p.m) * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ

/-- Velocity $v(t) = \dot q(t)$ for $t > 0$ under the delta protocol
(Eq. 50 of `arXiv:2402.12124v1`). -/
noncomputable def gleVelocity (p : DeltaProtocolParams) (G₀ R₀ ξ : ℝ → ℝ)
    (q₀ v₀ : ℝ) (t : ℝ) : ℝ :=
  -q₀ * (p.ω₀ ^ 2 * G₀ t + p.a / p.m * R₀ t) + v₀ * R₀ t +
    (1 / p.m) * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ

/-- Trajectory $q_{\mathrm{slip}}(t)$ solving the generalized Langevin equation with initial-slip
term $-m K(t) q(0)$ (Eq. 87 of `arXiv:2402.12124v1`). -/
noncomputable def gleInitialSlipDisplacement (p : DeltaProtocolParams) (K S₀ G₀ ξ : ℝ → ℝ)
    (q₀ v₀ : ℝ) (t : ℝ) : ℝ :=
  gleDisplacement p S₀ G₀ ξ q₀ v₀ t - q₀ * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * K τ

/-- Velocity $v_{\mathrm{slip}}(t)$ for $t > 0$ in the presence of the initial-slip term
$-m K(t) q(0)$ (Eq. 87 of `arXiv:2402.12124v1`). -/
noncomputable def gleInitialSlipVelocity (p : DeltaProtocolParams) (K G₀ R₀ ξ : ℝ → ℝ)
    (q₀ v₀ : ℝ) (t : ℝ) : ℝ :=
  gleVelocity p G₀ R₀ ξ q₀ v₀ t - q₀ * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * K τ

/-- Dimensionless mean-square displacement response function $\varphi(t) = \langle q^2(t)\rangle /
\langle q^2(0^-)\rangle$ (Eq. 77 of `arXiv:2402.12124v1`). -/
noncomputable def responseFunction (α ω₀ : ℝ) (S₀ G₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - 2 * α * S₀ t * (ω₀ * G₀ t) + α ^ 2 * (ω₀ * G₀ t) ^ 2

/-- Rectangular-impulse stiffness protocol $k_\epsilon(t)$ approximating $k_0 + a\,\delta(t)$
(Eq. 66 of `arXiv:2402.12124v1`). -/
noncomputable def rectangularStiffness (k₀ a ε t : ℝ) : ℝ :=
  if t < 0 then k₀ else if t < ε then k₀ + a / ε else k₀

/-- Microscopic work $W_\epsilon = \frac{a}{2\epsilon}[q(0^-)^2 - q(\epsilon)^2]$ for the
rectangular impulse protocol (Eqs. 67–68, 72 of `arXiv:2402.12124v1`). -/
noncomputable def rectangularMicroWork (a ε q₀ qEps : ℝ) : ℝ :=
  a / (2 * ε) * (q₀ ^ 2 - qEps ^ 2)

/-- Gaussian spike protocol $k(t) = k_0 + \frac{a}{\epsilon\sqrt{\pi}} e^{-(t/\epsilon)^2}$
(Eq. 86 of `arXiv:2402.12124v1`). -/
noncomputable def gaussianStiffness (k₀ a ε t : ℝ) : ℝ :=
  k₀ + a / (ε * Real.sqrt Real.pi) * Real.exp (-(t / ε) ^ 2)

/-- Lower decay rate $s_1 = \frac{1}{2}(\beta - \sqrt{\beta^2 - 4})$ for the Markovian
overdamped oscillator with $\beta = \gamma / \omega_0 > 2$ (Eq. 80 of `arXiv:2402.12124v1`). -/
noncomputable def overdampedRate1 (β : ℝ) : ℝ :=
  (β - Real.sqrt (β ^ 2 - 4)) / 2

/-- Upper decay rate $s_2 = \frac{1}{2}(\beta + \sqrt{\beta^2 - 4})$ for the Markovian
overdamped oscillator with $\beta = \gamma / \omega_0 > 2$ (Eq. 80 of `arXiv:2402.12124v1`). -/
noncomputable def overdampedRate2 (β : ℝ) : ℝ :=
  (β + Real.sqrt (β ^ 2 - 4)) / 2

/-- Relaxation function $G_0(t)$ for the Markovian overdamped oscillator
(Eq. 79 of `arXiv:2402.12124v1`). -/
noncomputable def overdampedG0 (ω₀ β t : ℝ) : ℝ :=
  (1 / (ω₀ * Real.sqrt (β ^ 2 - 4))) *
    (Real.exp (-overdampedRate1 β * (ω₀ * t)) - Real.exp (-overdampedRate2 β * (ω₀ * t)))

/-- Relaxation function $S_0(t)$ for the Markovian overdamped oscillator
(Eq. 79 of `arXiv:2402.12124v1`). -/
noncomputable def overdampedS0 (ω₀ β t : ℝ) : ℝ :=
  (1 / Real.sqrt (β ^ 2 - 4)) *
    ((1 / overdampedRate1 β) * Real.exp (-overdampedRate1 β * (ω₀ * t)) -
      (1 / overdampedRate2 β) * Real.exp (-overdampedRate2 β * (ω₀ * t)))

/-- Velocity autocorrelation relaxation function $R_0(t) = \dot G_0(t)$ for the Markovian
overdamped oscillator. -/
noncomputable def overdampedR0 (ω₀ β t : ℝ) : ℝ :=
  (1 / Real.sqrt (β ^ 2 - 4)) *
    (overdampedRate2 β * Real.exp (-overdampedRate2 β * (ω₀ * t)) -
      overdampedRate1 β * Real.exp (-overdampedRate1 β * (ω₀ * t)))

/-- Rubin semi-infinite harmonic chain dissipation kernel
$K(t) = \frac{\omega_*^2}{4}[J_0(\omega_* t) + J_2(\omega_* t)]$
(Eq. 81 of `arXiv:2402.12124v1`). -/
noncomputable def rubinKernel (ωStar t : ℝ) : ℝ :=
  ωStar ^ 2 / 4 * (Real.besselJ 0 (ωStar * t) + Real.besselJ 2 (ωStar * t))

/-- Relaxation function $G_0(t) = \frac{2}{\omega_*} J_1(\omega_* t)$ for the Rubin chain model
at $\omega_0 = \omega_* / \sqrt{2}$ (Eq. 83 of `arXiv:2402.12124v1`). -/
noncomputable def rubinG0 (ωStar t : ℝ) : ℝ :=
  2 / ωStar * Real.besselJ 1 (ωStar * t)

/-- Relaxation function $S_0(t) = J_0(\omega_* t)$ for the Rubin chain model at
$\omega_0 = \omega_* / \sqrt{2}$ (Eq. 83 of `arXiv:2402.12124v1`). -/
noncomputable def rubinS0 (ωStar t : ℝ) : ℝ :=
  Real.besselJ 0 (ωStar * t)

/-- Velocity relaxation function $R_0(t) = J_0(\omega_* t) - J_2(\omega_* t)$ for the Rubin chain
model at $\omega_0 = \omega_* / \sqrt{2}$. -/
noncomputable def rubinR0 (ωStar t : ℝ) : ℝ :=
  Real.besselJ 0 (ωStar * t) - Real.besselJ 2 (ωStar * t)

/-- Explicit closed-form response function $\varphi(t)$ for the Rubin chain model at
$\omega_0 = \omega_* / \sqrt{2}$ (Eq. 84 of `arXiv:2402.12124v1`). -/
noncomputable def rubinResponse (α ω₀ t : ℝ) : ℝ :=
  1 - 2 * Real.sqrt 2 * α *
      Real.besselJ 0 (Real.sqrt 2 * ω₀ * t) * Real.besselJ 1 (Real.sqrt 2 * ω₀ * t) +
    2 * α ^ 2 * Real.besselJ 1 (Real.sqrt 2 * ω₀ * t) ^ 2

/-- Displacement $q_{\mathrm{od}}(\epsilon)$ at $t = \epsilon$ under the overdamped Langevin
equation $\gamma \dot q = -\omega_\epsilon^2 q + \frac{1}{m}\xi(t)$
(Eq. 85 of `arXiv:2402.12124v1`). -/
noncomputable def overdampedRectDisplacement (m k₀ a γ : ℝ) (ξ : ℝ → ℝ) (q₀ ε : ℝ) : ℝ :=
  let ωEpsSq := (k₀ + a / ε) / m
  q₀ * Real.exp (-ωEpsSq * ε / γ) +
    (1 / (m * γ)) * ∫ τ in (0 : ℝ)..ε, Real.exp (-ωEpsSq * (ε - τ) / γ) * ξ τ

/-- Definitional unfolding of `OscillatorParams.ω₀`. -/
theorem OscillatorParams.ω₀_def (p : OscillatorParams) :
    p.ω₀ = Real.sqrt (p.k₀ / p.m) := rfl

/-- Definitional unfolding of `DeltaProtocolParams.α`. -/
theorem DeltaProtocolParams.α_def (p : DeltaProtocolParams) :
    p.α = p.a / (p.m * p.ω₀) := rfl

/-- Definitional unfolding of `deltaParam`. -/
theorem deltaParam_def (α : ℝ) :
    deltaParam α = Real.sqrt (4 / α ^ 2 + 1) := rfl

/-- Definitional unfolding of `DeltaProtocolParams.Δ`. -/
theorem DeltaProtocolParams.Δ_def (p : DeltaProtocolParams) :
    p.Δ = deltaParam p.α := rfl

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def (p : OscillatorParams) :
    partitionFunction p = 2 * Real.pi * p.T / Real.sqrt (p.m * p.k₀) := rfl

/-- Definitional unfolding of `eqPhaseDensity`. -/
theorem eqPhaseDensity_def (p : OscillatorParams) (qv : ℝ × ℝ) :
    eqPhaseDensity p qv =
      (partitionFunction p)⁻¹ *
        Real.exp (-p.m * qv.2 ^ 2 / (2 * p.T) - p.k₀ * qv.1 ^ 2 / (2 * p.T)) := rfl

/-- Definitional unfolding of `eqPhaseMeasure`. -/
theorem eqPhaseMeasure_def (p : OscillatorParams) :
    eqPhaseMeasure p = volume.withDensity fun qv ↦ ENNReal.ofReal (eqPhaseDensity p qv) := rfl

/-- Definitional unfolding of `heavisideStep`. -/
theorem heavisideStep_def (t : ℝ) :
    heavisideStep t = if 0 < t then 1 else 0 := rfl

/-- Definitional unfolding of `quenchStiffness`. -/
theorem quenchStiffness_def (p : QuenchProtocolParams) (t : ℝ) :
    quenchStiffness p t = p.k₀ + (p.k₁ - p.k₀) * heavisideStep t := rfl

/-- Definitional unfolding of `quenchMicroWork`. -/
theorem quenchMicroWork_def (p : QuenchProtocolParams) (q : ℝ) :
    quenchMicroWork p q = (p.k₁ - p.k₀) / 2 * q ^ 2 := rfl

/-- Definitional unfolding of `quenchMeanWork`. -/
theorem quenchMeanWork_def (p : QuenchProtocolParams) :
    quenchMeanWork p = (p.k₁ - p.k₀) / p.k₀ * (p.T / 2) := rfl

/-- Definitional unfolding of `quenchWorkPDF`. -/
theorem quenchWorkPDF_def (p : QuenchProtocolParams) (W : ℝ) :
    quenchWorkPDF p W =
      let wBar := quenchMeanWork p
      if 0 < W / wBar then
        (1 / Real.sqrt (2 * Real.pi * wBar * W)) * Real.exp (-W / (2 * wBar))
      else 0 := rfl

/-- Definitional unfolding of `freeEnergy`. -/
theorem freeEnergy_def (m T k : ℝ) :
    freeEnergy m T k = -T * Real.log (2 * Real.pi * T * Real.sqrt (m / k)) := rfl

/-- Definitional unfolding of `deltaFreeEnergy`. -/
theorem deltaFreeEnergy_def (p : QuenchProtocolParams) :
    deltaFreeEnergy p = freeEnergy p.m p.T p.k₁ - freeEnergy p.m p.T p.k₀ := rfl

/-- Definitional unfolding of `deltaMicroWork`. -/
theorem deltaMicroWork_def (p : DeltaProtocolParams) (q v : ℝ) :
    deltaMicroWork p q v = p.a ^ 2 / (2 * p.m) * q ^ 2 - p.a * q * v := rfl

/-- Definitional unfolding of `deltaMeanWork`. -/
theorem deltaMeanWork_def (p : DeltaProtocolParams) :
    deltaMeanWork p = p.a ^ 2 * p.T / (2 * p.m * p.k₀) := rfl

/-- Definitional unfolding of `workMGF`. -/
theorem workMGF_def (α t : ℝ) :
    workMGF α t = 1 / Real.sqrt (1 - α ^ 2 * (t + t ^ 2)) := rfl

/-- Definitional unfolding of `dimensionlessWorkPDF`. -/
theorem dimensionlessWorkPDF_def (α w : ℝ) :
    dimensionlessWorkPDF α w =
      (1 / (Real.pi * |α|)) * Real.exp (w / 2) * Real.besselK 0 (deltaParam α / 2 * |w|) := rfl

/-- Definitional unfolding of `deltaWorkPDF`. -/
theorem deltaWorkPDF_def (p : DeltaProtocolParams) (W : ℝ) :
    deltaWorkPDF p W =
      (1 / (Real.pi * |p.α| * p.T)) *
        Real.exp (W / (2 * p.T)) * Real.besselK 0 (p.Δ / (2 * p.T) * |W|) := rfl

/-- Definitional unfolding of `deltaWorkAsympPos`. -/
theorem deltaWorkAsympPos_def (p : DeltaProtocolParams) (W : ℝ) :
    deltaWorkAsympPos p W =
      (1 / (|p.α| * Real.sqrt (p.Δ * Real.pi * p.T * W))) *
        Real.exp (-(p.Δ - 1) / (2 * p.T) * W) := rfl

/-- Definitional unfolding of `deltaWorkAsympNeg`. -/
theorem deltaWorkAsympNeg_def (p : DeltaProtocolParams) (W : ℝ) :
    deltaWorkAsympNeg p W =
      (1 / (|p.α| * Real.sqrt (p.Δ * Real.pi * p.T * |W|))) *
        Real.exp ((p.Δ + 1) / (2 * p.T) * W) := rfl

/-- Definitional unfolding of `deltaWorkLargeAlphaPos`. -/
theorem deltaWorkLargeAlphaPos_def (p : DeltaProtocolParams) (W : ℝ) :
    deltaWorkLargeAlphaPos p W =
      let wBar := deltaMeanWork p
      (1 / Real.sqrt (2 * Real.pi * wBar * W)) * Real.exp (-W / (2 * wBar)) := rfl

/-- Definitional unfolding of `deltaWorkLargeAlphaNeg`. -/
theorem deltaWorkLargeAlphaNeg_def (p : DeltaProtocolParams) (W : ℝ) :
    deltaWorkLargeAlphaNeg p W =
      let wBar := deltaMeanWork p
      (1 / Real.sqrt (2 * Real.pi * wBar * |W|)) * Real.exp (W / p.T) := rfl

/-- Definitional unfolding of `bromwichLowerRoot`. -/
theorem bromwichLowerRoot_def (α : ℝ) :
    bromwichLowerRoot α = (1 - deltaParam α) / 2 := rfl

/-- Definitional unfolding of `bromwichUpperRoot`. -/
theorem bromwichUpperRoot_def (α : ℝ) :
    bromwichUpperRoot α = (1 + deltaParam α) / 2 := rfl

/-- Definitional unfolding of `bromwichIntegrand`. -/
theorem bromwichIntegrand_def (α w : ℝ) (s : ℂ) :
    bromwichIntegrand α w s =
      Complex.exp (s * (w : ℂ)) /
        (((|α| : ℝ) : ℂ) *
          Complex.cpow ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s))
            (1 / 2 : ℂ)) := rfl

/-- Definitional unfolding of `gleDisplacement`. -/
theorem gleDisplacement_def (p : DeltaProtocolParams) (S₀ G₀ ξ : ℝ → ℝ)
    (q₀ v₀ t : ℝ) :
    gleDisplacement p S₀ G₀ ξ q₀ v₀ t =
      S₀ t * q₀ + G₀ t * (v₀ - p.a / p.m * q₀) +
        (1 / p.m) * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * ξ τ := rfl

/-- Definitional unfolding of `gleVelocity`. -/
theorem gleVelocity_def (p : DeltaProtocolParams) (G₀ R₀ ξ : ℝ → ℝ)
    (q₀ v₀ t : ℝ) :
    gleVelocity p G₀ R₀ ξ q₀ v₀ t =
      -q₀ * (p.ω₀ ^ 2 * G₀ t + p.a / p.m * R₀ t) + v₀ * R₀ t +
        (1 / p.m) * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * ξ τ := rfl

/-- Definitional unfolding of `gleInitialSlipDisplacement`. -/
theorem gleInitialSlipDisplacement_def (p : DeltaProtocolParams) (K S₀ G₀ ξ : ℝ → ℝ)
    (q₀ v₀ t : ℝ) :
    gleInitialSlipDisplacement p K S₀ G₀ ξ q₀ v₀ t =
      gleDisplacement p S₀ G₀ ξ q₀ v₀ t - q₀ * ∫ τ in (0 : ℝ)..t, G₀ (t - τ) * K τ := rfl

/-- Definitional unfolding of `gleInitialSlipVelocity`. -/
theorem gleInitialSlipVelocity_def (p : DeltaProtocolParams) (K G₀ R₀ ξ : ℝ → ℝ)
    (q₀ v₀ t : ℝ) :
    gleInitialSlipVelocity p K G₀ R₀ ξ q₀ v₀ t =
      gleVelocity p G₀ R₀ ξ q₀ v₀ t - q₀ * ∫ τ in (0 : ℝ)..t, R₀ (t - τ) * K τ := rfl

/-- Definitional unfolding of `responseFunction`. -/
theorem responseFunction_def (α ω₀ : ℝ) (S₀ G₀ : ℝ → ℝ) (t : ℝ) :
    responseFunction α ω₀ S₀ G₀ t =
      1 - 2 * α * S₀ t * (ω₀ * G₀ t) + α ^ 2 * (ω₀ * G₀ t) ^ 2 := rfl

/-- Definitional unfolding of `rectangularStiffness`. -/
theorem rectangularStiffness_def (k₀ a ε t : ℝ) :
    rectangularStiffness k₀ a ε t =
      if t < 0 then k₀ else if t < ε then k₀ + a / ε else k₀ := rfl

/-- Definitional unfolding of `rectangularMicroWork`. -/
theorem rectangularMicroWork_def (a ε q₀ qEps : ℝ) :
    rectangularMicroWork a ε q₀ qEps = a / (2 * ε) * (q₀ ^ 2 - qEps ^ 2) := rfl

/-- Definitional unfolding of `gaussianStiffness`. -/
theorem gaussianStiffness_def (k₀ a ε t : ℝ) :
    gaussianStiffness k₀ a ε t =
      k₀ + a / (ε * Real.sqrt Real.pi) * Real.exp (-(t / ε) ^ 2) := rfl

/-- Definitional unfolding of `overdampedRate1`. -/
theorem overdampedRate1_def (β : ℝ) :
    overdampedRate1 β = (β - Real.sqrt (β ^ 2 - 4)) / 2 := rfl

/-- Definitional unfolding of `overdampedRate2`. -/
theorem overdampedRate2_def (β : ℝ) :
    overdampedRate2 β = (β + Real.sqrt (β ^ 2 - 4)) / 2 := rfl

/-- Definitional unfolding of `overdampedG0`. -/
theorem overdampedG0_def (ω₀ β t : ℝ) :
    overdampedG0 ω₀ β t =
      (1 / (ω₀ * Real.sqrt (β ^ 2 - 4))) *
        (Real.exp (-overdampedRate1 β * (ω₀ * t)) -
          Real.exp (-overdampedRate2 β * (ω₀ * t))) := rfl

/-- Definitional unfolding of `overdampedS0`. -/
theorem overdampedS0_def (ω₀ β t : ℝ) :
    overdampedS0 ω₀ β t =
      (1 / Real.sqrt (β ^ 2 - 4)) *
        ((1 / overdampedRate1 β) * Real.exp (-overdampedRate1 β * (ω₀ * t)) -
          (1 / overdampedRate2 β) * Real.exp (-overdampedRate2 β * (ω₀ * t))) := rfl

/-- Definitional unfolding of `overdampedR0`. -/
theorem overdampedR0_def (ω₀ β t : ℝ) :
    overdampedR0 ω₀ β t =
      (1 / Real.sqrt (β ^ 2 - 4)) *
        (overdampedRate2 β * Real.exp (-overdampedRate2 β * (ω₀ * t)) -
          overdampedRate1 β * Real.exp (-overdampedRate1 β * (ω₀ * t))) := rfl

/-- Definitional unfolding of `rubinKernel`. -/
theorem rubinKernel_def (ωStar t : ℝ) :
    rubinKernel ωStar t =
      ωStar ^ 2 / 4 * (Real.besselJ 0 (ωStar * t) + Real.besselJ 2 (ωStar * t)) := rfl

/-- Definitional unfolding of `rubinG0`. -/
theorem rubinG0_def (ωStar t : ℝ) :
    rubinG0 ωStar t = 2 / ωStar * Real.besselJ 1 (ωStar * t) := rfl

/-- Definitional unfolding of `rubinS0`. -/
theorem rubinS0_def (ωStar t : ℝ) :
    rubinS0 ωStar t = Real.besselJ 0 (ωStar * t) := rfl

/-- Definitional unfolding of `rubinR0`. -/
theorem rubinR0_def (ωStar t : ℝ) :
    rubinR0 ωStar t = Real.besselJ 0 (ωStar * t) - Real.besselJ 2 (ωStar * t) := rfl

/-- Definitional unfolding of `rubinResponse`. -/
theorem rubinResponse_def (α ω₀ t : ℝ) :
    rubinResponse α ω₀ t =
      1 - 2 * Real.sqrt 2 * α *
          Real.besselJ 0 (Real.sqrt 2 * ω₀ * t) * Real.besselJ 1 (Real.sqrt 2 * ω₀ * t) +
        2 * α ^ 2 * Real.besselJ 1 (Real.sqrt 2 * ω₀ * t) ^ 2 := rfl

/-- Definitional unfolding of `overdampedRectDisplacement`. -/
theorem overdampedRectDisplacement_def (m k₀ a γ : ℝ) (ξ : ℝ → ℝ) (q₀ ε : ℝ) :
    overdampedRectDisplacement m k₀ a γ ξ q₀ ε =
      let ωEpsSq := (k₀ + a / ε) / m
      q₀ * Real.exp (-ωEpsSq * ε / γ) +
        (1 / (m * γ)) * ∫ τ in (0 : ℝ)..ε, Real.exp (-ωEpsSq * (ε - τ) / γ) * ξ τ := rfl

/-- Equilibrium-driven mean-square displacement $\langle q^2(t)\rangle$ for $t > 0$
(Eq. 57 of `arXiv:2402.12124v1`). -/
noncomputable def meanSqDisplacement (p : DeltaProtocolParams) (S₀ G₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p.T / p.k₀) * (1 - 2 * (p.a / p.m) * S₀ t * G₀ t + (p.a / p.m) ^ 2 * G₀ t ^ 2)

/-- Equilibrium-driven mean-square velocity $\langle v^2(t)\rangle$ for $t > 0$
(Eq. 64 of `arXiv:2402.12124v1`). -/
noncomputable def meanSqVelocity (p : DeltaProtocolParams) (G₀ R₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p.T / p.m) * (1 + 2 * (p.a / p.m) * G₀ t * R₀ t + (p.a / (p.m * p.ω₀)) ^ 2 * R₀ t ^ 2)

/-- Average potential energy $E_p(t) = \frac{1}{2} k_0 \langle q^2(t)\rangle$ for $t > 0$
(Section 5 of `arXiv:2402.12124v1`). -/
noncomputable def meanPotentialEnergy (p : DeltaProtocolParams) (S₀ G₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.k₀ * meanSqDisplacement p S₀ G₀ t / 2

/-- Average kinetic energy $E_k(t) = \frac{1}{2} m \langle v^2(t)\rangle$ for $t > 0$
(Section 5 of `arXiv:2402.12124v1`). -/
noncomputable def meanKineticEnergy (p : DeltaProtocolParams) (G₀ R₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.m * meanSqVelocity p G₀ R₀ t / 2

/-- Definitional unfolding of `meanSqDisplacement`. -/
theorem meanSqDisplacement_def (p : DeltaProtocolParams) (S₀ G₀ : ℝ → ℝ) (t : ℝ) :
    meanSqDisplacement p S₀ G₀ t =
      (p.T / p.k₀) * (1 - 2 * (p.a / p.m) * S₀ t * G₀ t + (p.a / p.m) ^ 2 * G₀ t ^ 2) := rfl

/-- Definitional unfolding of `meanSqVelocity`. -/
theorem meanSqVelocity_def (p : DeltaProtocolParams) (G₀ R₀ : ℝ → ℝ) (t : ℝ) :
    meanSqVelocity p G₀ R₀ t =
      (p.T / p.m) * (1 + 2 * (p.a / p.m) * G₀ t * R₀ t + (p.a / (p.m * p.ω₀)) ^ 2 * R₀ t ^ 2) :=
  rfl

/-- Definitional unfolding of `meanPotentialEnergy`. -/
theorem meanPotentialEnergy_def (p : DeltaProtocolParams) (S₀ G₀ : ℝ → ℝ) (t : ℝ) :
    meanPotentialEnergy p S₀ G₀ t = p.k₀ * meanSqDisplacement p S₀ G₀ t / 2 := rfl

/-- Definitional unfolding of `meanKineticEnergy`. -/
theorem meanKineticEnergy_def (p : DeltaProtocolParams) (G₀ R₀ : ℝ → ℝ) (t : ℝ) :
    meanKineticEnergy p G₀ R₀ t = p.m * meanSqVelocity p G₀ R₀ t / 2 := rfl

end

end Papers.arxiv_2402_12124
