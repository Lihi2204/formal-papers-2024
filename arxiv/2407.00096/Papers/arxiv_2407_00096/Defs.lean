module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions for the Salpeter and Bäumer Equations (`arXiv:2407.00096v1`)

Core definitions for the 1+1-dimensional Salpeter and Bäumer Hamiltonians, regularized momentum
propagators, closed-form Bessel/Hankel propagators, complex branch-cut extensions, initial harmonic
wave packets, perturbative expansion kernels, and exponential integrals.

## Main declarations

* `Papers.arxiv_2407_00096.salpeterHamiltonianPhys`,
  `Papers.arxiv_2407_00096.salpeterHamiltonian`,
  `Papers.arxiv_2407_00096.baeumerHamiltonian`,
  `Papers.arxiv_2407_00096.schrodingerHamiltonian`: free particle Hamiltonians.
* `Papers.arxiv_2407_00096.sqrtOneAddSq`,
  `Papers.arxiv_2407_00096.sqrtMassSqAddSq`: principal-branch analytic extensions.
* `Papers.arxiv_2407_00096.propagatorReg`,
  `Papers.arxiv_2407_00096.salpeterPropagatorReg`,
  `Papers.arxiv_2407_00096.salpeterPropagatorPMReg`: UV-regularized oscillatory propagators.
* `Papers.arxiv_2407_00096.salpeterPropagator`,
  `Papers.arxiv_2407_00096.masslessPropagatorComplex`,
  `Papers.arxiv_2407_00096.salpeterInnerIntegral`,
  `Papers.arxiv_2407_00096.salpeterOuterIntegral`: closed-form and contour-rotated propagators.
* `Papers.arxiv_2407_00096.harmonicInitialWave`: normalized compactly supported cosine packet.
* `Papers.arxiv_2407_00096.baeumerPropagator`,
  `Papers.arxiv_2407_00096.baeumerPropagatorReal`,
  `Papers.arxiv_2407_00096.baeumerPropagatorClosed`,
  `Papers.arxiv_2407_00096.baeumerOuterIntegral`: Bäumer (Wick-rotated) stochastic propagators.
* `Papers.arxiv_2407_00096.cutoffWeight`,
  `Papers.arxiv_2407_00096.perturbKernelG1`,
  `Papers.arxiv_2407_00096.perturbKernelG2`,
  `Papers.arxiv_2407_00096.perturbFn`,
  `Papers.arxiv_2407_00096.expIntegralN`: perturbative expansion ingredients.

## Source correspondence

In `arXiv:2407.00096v1`:
* `src/03_Salpeter_Hamiltonian.tex`: Eqs. `\label{eq:propagator_simple}`,
  `\label{eq:propagator_pm}`, `\label{eq:G}`, `\label{eq:Salpeter}`, `\label{eq:Salpeter_approx}`,
  `\label{eq:Salpeter_a}`, `\label{eq:xlowert}`, `\label{eq:Salpeter_outer}`,
  `\label{eq:sal_ana_summary}`, `\label{eq:wave_initial}`.
* `src/05_Baeumer_Hamiltonian.tex`: Eqs. `\label{eq:Baeumer_H}`,
  `\label{eq:propagator_RDE}`, `\label{eq:Baeumer_inner}`, `\label{eq:Baeumer_outer}`.
* `src/appx3_pertubative_expan.tex`: cutoff weight, $g_1$, $g_2$, $f_n$, and
  $\mathrm{Ei}_n$.

Verified statement discrepancies in the compiled source are formalized in downstream modules and
documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex MeasureTheory Set

/-! ### Free Hamiltonians and Complex Square-Root Branches -/

/-- Physical 1+1D relativistic Salpeter Hamiltonian $H_S(p) = \sqrt{m^2 c^4 + c^2 p^2} - m c^2$.
-/
def salpeterHamiltonianPhys (m c p : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2

theorem salpeterHamiltonianPhys_def :
    salpeterHamiltonianPhys = fun m c p : ℝ ↦
      Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2 := by rfl

@[simp]
theorem salpeterHamiltonianPhys_apply (m c p : ℝ) :
    salpeterHamiltonianPhys m c p =
      Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2) - m * c ^ 2 := by rfl

/-- Natural-units ($\hbar = c = 1$) Salpeter Hamiltonian $H_S(p) = \sqrt{m^2 + p^2} - m$. -/
def salpeterHamiltonian (m p : ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + p ^ 2) - m

theorem salpeterHamiltonian_def :
    salpeterHamiltonian = fun m p : ℝ ↦ Real.sqrt (m ^ 2 + p ^ 2) - m := by rfl

@[simp]
theorem salpeterHamiltonian_apply (m p : ℝ) :
    salpeterHamiltonian m p = Real.sqrt (m ^ 2 + p ^ 2) - m := by rfl

/-- Bäumer Hamiltonian $H_B(p) = \mathrm{i}\sqrt{m^2 + p^2} - \mathrm{i}m$ obtained by Wick
rotation $H_B = \mathrm{i} H_S$. -/
def baeumerHamiltonian (m p : ℝ) : ℂ :=
  I * (Real.sqrt (m ^ 2 + p ^ 2) : ℂ) - I * (m : ℂ)

theorem baeumerHamiltonian_def :
    baeumerHamiltonian =
      fun m p : ℝ ↦ I * (Real.sqrt (m ^ 2 + p ^ 2) : ℂ) - I * (m : ℂ) := by rfl

@[simp]
theorem baeumerHamiltonian_apply (m p : ℝ) :
    baeumerHamiltonian m p = I * (Real.sqrt (m ^ 2 + p ^ 2) : ℂ) - I * (m : ℂ) := by rfl

/-- Non-relativistic Schrödinger Hamiltonian $H_{\mathrm{cl}}(p) = p^2 / (2m)$. -/
def schrodingerHamiltonian (m p : ℝ) : ℝ :=
  p ^ 2 / (2 * m)

theorem schrodingerHamiltonian_def :
    schrodingerHamiltonian = fun m p : ℝ ↦ p ^ 2 / (2 * m) := by rfl

@[simp]
theorem schrodingerHamiltonian_apply (m p : ℝ) :
    schrodingerHamiltonian m p = p ^ 2 / (2 * m) := by rfl

/-- Principal-branch complex continuation $f(z) = (1 + z^2)^{1/2}$, holomorphic off the imaginary
branch cuts $\mathrm{i}[1, \infty)$ and $-\mathrm{i}[1, \infty)$. -/
def sqrtOneAddSq (z : ℂ) : ℂ :=
  (1 + z ^ 2) ^ (1 / 2 : ℂ)

theorem sqrtOneAddSq_def :
    sqrtOneAddSq = fun z : ℂ ↦ (1 + z ^ 2) ^ (1 / 2 : ℂ) := by rfl

@[simp]
theorem sqrtOneAddSq_apply (z : ℂ) :
    sqrtOneAddSq z = (1 + z ^ 2) ^ (1 / 2 : ℂ) := by rfl

/-- Principal-branch complex continuation $z \mapsto (m^2 + z^2)^{1/2}$. -/
def sqrtMassSqAddSq (m : ℝ) (z : ℂ) : ℂ :=
  ((m : ℂ) ^ 2 + z ^ 2) ^ (1 / 2 : ℂ)

theorem sqrtMassSqAddSq_def :
    sqrtMassSqAddSq = fun (m : ℝ) (z : ℂ) ↦ ((m : ℂ) ^ 2 + z ^ 2) ^ (1 / 2 : ℂ) := by rfl

@[simp]
theorem sqrtMassSqAddSq_apply (m : ℝ) (z : ℂ) :
    sqrtMassSqAddSq m z = ((m : ℂ) ^ 2 + z ^ 2) ^ (1 / 2 : ℂ) := by rfl

/-! ### Regularized and Closed-Form Salpeter Propagators -/

/-- UV-regularized quantum propagator for a general real dispersion $H(p)$ using $t \mapsto t -
\mathrm{i}\varepsilon$ ($\varepsilon > 0$):
$\frac{1}{2\pi}\int_{-\infty}^\infty \exp(-\frac{\varepsilon + \mathrm{i}t}{\hbar} H(p)
+ \frac{\mathrm{i}}{\hbar} p x)\,\mathrm{d}p$. -/
def propagatorReg (H : ℝ → ℝ) (hbar eps x t : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ p : ℝ,
      exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
        I * (p : ℂ) * (x : ℂ) / (hbar : ℂ))

theorem propagatorReg_def :
    propagatorReg = fun (H : ℝ → ℝ) (hbar eps x t : ℝ) ↦
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p : ℝ,
          exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
            I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) := by rfl

@[simp]
theorem propagatorReg_apply (H : ℝ → ℝ) (hbar eps x t : ℝ) :
    propagatorReg H hbar eps x t =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p : ℝ,
          exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
            I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) := by rfl

/-- UV-regularized half-line component $G_\pm^\varepsilon$ for a general dispersion $H(p)$:
$\frac{1}{2\pi}\int_0^\infty \exp(-\frac{\varepsilon + \mathrm{i}t}{\hbar} H(p)
\pm \frac{\mathrm{i}}{\hbar} p x)\,\mathrm{d}p$. -/
def propagatorPMReg (H : ℝ → ℝ) (hbar eps x t sgn : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ p in Ioi (0 : ℝ),
      exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
        (sgn : ℂ) * I * (p : ℂ) * (x : ℂ) / (hbar : ℂ))

theorem propagatorPMReg_def :
    propagatorPMReg = fun (H : ℝ → ℝ) (hbar eps x t sgn : ℝ) ↦
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p in Ioi (0 : ℝ),
          exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
            (sgn : ℂ) * I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) := by rfl

@[simp]
theorem propagatorPMReg_apply (H : ℝ → ℝ) (hbar eps x t sgn : ℝ) :
    propagatorPMReg H hbar eps x t sgn =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p in Ioi (0 : ℝ),
          exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
            (sgn : ℂ) * I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) := by rfl

/-- UV-regularized natural-units Salpeter propagator $G^\varepsilon(m; x, t)$ with $t \mapsto t -
\mathrm{i}\varepsilon$. -/
def salpeterPropagatorReg (m eps x t : ℝ) : ℂ :=
  propagatorReg (salpeterHamiltonian m) 1 eps x t

theorem salpeterPropagatorReg_def :
    salpeterPropagatorReg = fun m eps x t : ℝ ↦
      propagatorReg (salpeterHamiltonian m) 1 eps x t := by rfl

@[simp]
theorem salpeterPropagatorReg_apply (m eps x t : ℝ) :
    salpeterPropagatorReg m eps x t =
      propagatorReg (salpeterHamiltonian m) 1 eps x t := by rfl

/-- UV-regularized half-line Salpeter propagator components $G_\pm^\varepsilon(m; x, t)$. -/
def salpeterPropagatorPMReg (m eps x t sgn : ℝ) : ℂ :=
  propagatorPMReg (salpeterHamiltonian m) 1 eps x t sgn

theorem salpeterPropagatorPMReg_def :
    salpeterPropagatorPMReg = fun m eps x t sgn : ℝ ↦
      propagatorPMReg (salpeterHamiltonian m) 1 eps x t sgn := by rfl

@[simp]
theorem salpeterPropagatorPMReg_apply (m eps x t sgn : ℝ) :
    salpeterPropagatorPMReg m eps x t sgn =
      propagatorPMReg (salpeterHamiltonian m) 1 eps x t sgn := by rfl

/-- Closed-form analytical Salpeter propagator $G(x, t)$ for $x^2 \neq t^2$, using $K_1$ outside the
light cone ($t^2 < x^2$), $H_1^{(1)}$ inside the light cone ($x^2 < t^2$), and the Cauchy-type
rational form at $m = 0$. -/
def salpeterPropagator (m x t : ℝ) : ℂ :=
  if m = 0 then
    I * (t : ℂ) / ((Real.pi : ℂ) * ((x : ℂ) ^ 2 - (t : ℂ) ^ 2))
  else if t ^ 2 < x ^ 2 then
    (I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
      ((Real.pi : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)) *
      (Real.besselK 1 (m * Real.sqrt (x ^ 2 - t ^ 2)) : ℂ)
  else if x ^ 2 < t ^ 2 then
    -((m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
      (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) *
      Complex.hankelH1 1 (-(m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ)
  else 0

theorem salpeterPropagator_def :
    salpeterPropagator = fun m x t : ℝ ↦
      if m = 0 then
        I * (t : ℂ) / ((Real.pi : ℂ) * ((x : ℂ) ^ 2 - (t : ℂ) ^ 2))
      else if t ^ 2 < x ^ 2 then
        (I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
          ((Real.pi : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)) *
          (Real.besselK 1 (m * Real.sqrt (x ^ 2 - t ^ 2)) : ℂ)
      else if x ^ 2 < t ^ 2 then
        -((m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
          (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) *
          Complex.hankelH1 1 (-(m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ)
      else 0 := by rfl

@[simp]
theorem salpeterPropagator_massless (x t : ℝ) :
    salpeterPropagator 0 x t =
      I * (t : ℂ) / ((Real.pi : ℂ) * ((x : ℂ) ^ 2 - (t : ℂ) ^ 2)) := by
  rw [salpeterPropagator_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem salpeterPropagator_outer {m x t : ℝ} (hm : m ≠ 0) (hxt : t ^ 2 < x ^ 2) :
    salpeterPropagator m x t =
      (I * (m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
        ((Real.pi : ℂ) * (Real.sqrt (x ^ 2 - t ^ 2) : ℂ)) *
        (Real.besselK 1 (m * Real.sqrt (x ^ 2 - t ^ 2)) : ℂ) := by
  rw [salpeterPropagator_def]
  simp only [hm, hxt, ↓reduceIte]

theorem salpeterPropagator_inner {m x t : ℝ} (hm : m ≠ 0) (hxt : x ^ 2 < t ^ 2) :
    salpeterPropagator m x t =
      -((m : ℂ) * (t : ℂ) * exp (I * (m : ℂ) * (t : ℂ))) /
        (2 * (Real.sqrt (t ^ 2 - x ^ 2) : ℂ)) *
        Complex.hankelH1 1 (-(m * Real.sqrt (t ^ 2 - x ^ 2) : ℝ) : ℂ) := by
  rw [salpeterPropagator_def]
  simp only [hm, not_lt.mpr hxt.le, hxt, ↓reduceIte]

/-- Massless Salpeter propagator continued to the complex plane $z \mapsto \frac{\mathrm{i}t}
{\pi(z^2 - t^2)}$. -/
def masslessPropagatorComplex (t z : ℂ) : ℂ :=
  I * t / ((Real.pi : ℂ) * (z ^ 2 - t ^ 2))

theorem masslessPropagatorComplex_def :
    masslessPropagatorComplex = fun t z : ℂ ↦ I * t / ((Real.pi : ℂ) * (z ^ 2 - t ^ 2)) := by rfl

@[simp]
theorem masslessPropagatorComplex_apply (t z : ℂ) :
    masslessPropagatorComplex t z = I * t / ((Real.pi : ℂ) * (z ^ 2 - t ^ 2)) := by rfl

/-- Repaired contour-rotated inner integral representation for $0 < x < t$ and $m > 0$:
$\frac{\mathrm{e}^{\mathrm{i} m t}}{\mathrm{i}\pi}\bigl(\int_0^m
\mathrm{e}^{-\mathrm{i}\sqrt{m^2-q^2}t}\cosh(qx)\,\mathrm{d}q + \int_m^\infty
\mathrm{e}^{-\sqrt{q^2-m^2}t}\cosh(qx)\,\mathrm{d}q\bigr)$. -/
def salpeterInnerIntegral (m x t : ℝ) : ℂ :=
  (exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ))) *
    ((∫ q in (0 : ℝ)..m,
        exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)) +
      ∫ q in Ioi m,
        exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ))

theorem salpeterInnerIntegral_def :
    salpeterInnerIntegral = fun m x t : ℝ ↦
      (exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m,
            exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)) +
          ∫ q in Ioi m,
            exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)) := by rfl

@[simp]
theorem salpeterInnerIntegral_apply (m x t : ℝ) :
    salpeterInnerIntegral m x t =
      (exp (I * (m : ℂ) * (t : ℂ)) / (I * (Real.pi : ℂ))) *
        ((∫ q in (0 : ℝ)..m,
            exp (-I * (Real.sqrt (m ^ 2 - q ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)) +
          ∫ q in Ioi m,
            exp (-(Real.sqrt (q ^ 2 - m ^ 2) : ℂ) * (t : ℂ)) * (Real.cosh (q * x) : ℂ)) := by rfl

/-- Contour-rotated outer integral representation for $x > t > 0$ and $m > 0$:
$\frac{\mathrm{i}\mathrm{e}^{\mathrm{i}mt}}{\pi} \int_m^\infty
\sinh(\sqrt{q^2 - m^2} t)\mathrm{e}^{-qx}\,\mathrm{d}q$. -/
def salpeterOuterIntegral (m x t : ℝ) : ℂ :=
  (I * exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ)) *
    ∫ q in Ioi m, ((Real.sinh (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) : ℝ) : ℂ)

theorem salpeterOuterIntegral_def :
    salpeterOuterIntegral = fun m x t : ℝ ↦
      (I * exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ)) *
        ∫ q in Ioi m,
          ((Real.sinh (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) : ℝ) : ℂ) := by rfl

@[simp]
theorem salpeterOuterIntegral_apply (m x t : ℝ) :
    salpeterOuterIntegral m x t =
      (I * exp (I * (m : ℂ) * (t : ℂ)) / (Real.pi : ℂ)) *
        ∫ q in Ioi m,
          ((Real.sinh (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) : ℝ) : ℂ) := by rfl

/-! ### Initial Wave Packet -/

/-- Normalized compactly supported cosine initial wave function
$\psi_0(x) = \sqrt{2/\delta}\cos(\pi x / \delta)\mathbf{1}_{|x| < \delta/2}$. -/
def harmonicInitialWave (delta x : ℝ) : ℂ :=
  if |x| < delta / 2 then
    ((Real.sqrt (2 / delta) * Real.cos (Real.pi * x / delta) : ℝ) : ℂ)
  else 0

theorem harmonicInitialWave_def :
    harmonicInitialWave = fun delta x : ℝ ↦
      if |x| < delta / 2 then
        ((Real.sqrt (2 / delta) * Real.cos (Real.pi * x / delta) : ℝ) : ℂ)
      else 0 := by rfl

@[simp]
theorem harmonicInitialWave_apply (delta x : ℝ) :
    harmonicInitialWave delta x =
      if |x| < delta / 2 then
        ((Real.sqrt (2 / delta) * Real.cos (Real.pi * x / delta) : ℝ) : ℂ)
      else 0 := by rfl

/-! ### Bäumer Propagator Definitions -/

/-- Complex Fourier integral representation of the Bäumer propagator:
$G_B(x, t) = \frac{1}{2\pi}\int_{-\infty}^\infty
\mathrm{e}^{-(\sqrt{m^2 + p^2} - m)t + \mathrm{i}px}\,\mathrm{d}p$. -/
def baeumerPropagator (m x t : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ p : ℝ, exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) +
      I * (p : ℂ) * (x : ℂ))

theorem baeumerPropagator_def :
    baeumerPropagator = fun m x t : ℝ ↦
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p : ℝ, exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) +
          I * (p : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem baeumerPropagator_apply (m x t : ℝ) :
    baeumerPropagator m x t =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p : ℝ, exp (-((Real.sqrt (m ^ 2 + p ^ 2) - m : ℝ) : ℂ) * (t : ℂ) +
          I * (p : ℂ) * (x : ℂ)) := by rfl

/-- Real inner-solution Fourier cosine integral for the Bäumer propagator:
$G_B(x, t) = \frac{\mathrm{e}^{mt}}{\pi}\int_0^\infty
\mathrm{e}^{-\sqrt{m^2+p^2}t}\cos(px)\,\mathrm{d}p$. -/
def baeumerPropagatorReal (m x t : ℝ) : ℝ :=
  (Real.exp (m * t) / Real.pi) *
    ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x)

theorem baeumerPropagatorReal_def :
    baeumerPropagatorReal = fun m x t : ℝ ↦
      (Real.exp (m * t) / Real.pi) *
        ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x) := by
  rfl

@[simp]
theorem baeumerPropagatorReal_apply (m x t : ℝ) :
    baeumerPropagatorReal m x t =
      (Real.exp (m * t) / Real.pi) *
        ∫ p in Ioi (0 : ℝ), Real.exp (-Real.sqrt (m ^ 2 + p ^ 2) * t) * Real.cos (p * x) := by
  rfl

/-- Closed-form Macdonald expression for the Bäumer propagator (with repaired positive sign and
$\mathrm{e}^{mt}$ prefactor):
$\frac{mt\mathrm{e}^{mt}}{\pi\sqrt{x^2+t^2}} K_1(m\sqrt{x^2+t^2})$ for $m > 0$, reducing to
the Cauchy density $\frac{t}{\pi(t^2+x^2)}$ at $m = 0$. -/
def baeumerPropagatorClosed (m x t : ℝ) : ℝ :=
  if m = 0 then
    t / (Real.pi * (t ^ 2 + x ^ 2))
  else
    (m * t * Real.exp (m * t)) / (Real.pi * Real.sqrt (x ^ 2 + t ^ 2)) *
      Real.besselK 1 (m * Real.sqrt (x ^ 2 + t ^ 2))

theorem baeumerPropagatorClosed_def :
    baeumerPropagatorClosed = fun m x t : ℝ ↦
      if m = 0 then
        t / (Real.pi * (t ^ 2 + x ^ 2))
      else
        (m * t * Real.exp (m * t)) / (Real.pi * Real.sqrt (x ^ 2 + t ^ 2)) *
          Real.besselK 1 (m * Real.sqrt (x ^ 2 + t ^ 2)) := by rfl

@[simp]
theorem baeumerPropagatorClosed_zero (x t : ℝ) :
    baeumerPropagatorClosed 0 x t = t / (Real.pi * (t ^ 2 + x ^ 2)) := by
  rw [baeumerPropagatorClosed_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem baeumerPropagatorClosed_of_ne_zero {m : ℝ} (hm : m ≠ 0) (x t : ℝ) :
    baeumerPropagatorClosed m x t =
      (m * t * Real.exp (m * t)) / (Real.pi * Real.sqrt (x ^ 2 + t ^ 2)) *
        Real.besselK 1 (m * Real.sqrt (x ^ 2 + t ^ 2)) := by
  rw [baeumerPropagatorClosed_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hm

/-- Outer-solution contour integral for the Bäumer propagator ($x > 0$, repaired `+` sign):
$\frac{\mathrm{e}^{mt}}{\pi}\int_m^\infty \sin(\sqrt{q^2 - m^2} t)\mathrm{e}^{-qx}\,\mathrm{d}q$.
-/
def baeumerOuterIntegral (m x t : ℝ) : ℝ :=
  (Real.exp (m * t) / Real.pi) *
    ∫ q in Ioi m, Real.sin (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x)

theorem baeumerOuterIntegral_def :
    baeumerOuterIntegral = fun m x t : ℝ ↦
      (Real.exp (m * t) / Real.pi) *
        ∫ q in Ioi m, Real.sin (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) := by rfl

@[simp]
theorem baeumerOuterIntegral_apply (m x t : ℝ) :
    baeumerOuterIntegral m x t =
      (Real.exp (m * t) / Real.pi) *
        ∫ q in Ioi m, Real.sin (Real.sqrt (q ^ 2 - m ^ 2) * t) * Real.exp (-q * x) := by rfl

/-! ### Perturbative Expansion Ingredients -/

/-- Momentum cutoff weight $f(p, p_0) = \Theta(p_0 - p) = \mathbf{1}_{p \le p_0}$ isolating the
low-momentum region $0 \le p \le p_0$. -/
def cutoffWeight (p p₀ : ℝ) : ℝ :=
  if p ≤ p₀ then 1 else 0

theorem cutoffWeight_def :
    cutoffWeight = fun p p₀ : ℝ ↦ if p ≤ p₀ then 1 else 0 := by rfl

@[simp]
theorem cutoffWeight_apply (p p₀ : ℝ) :
    cutoffWeight p p₀ = if p ≤ p₀ then 1 else 0 := by rfl

/-- Small-momentum perturbative kernel $g_1(y; \varepsilon) =
\exp(-\mathrm{i}y((1 + \varepsilon^2)^{1/2} - 1))$. -/
def perturbKernelG1 (y eps : ℂ) : ℂ :=
  exp (-I * y * (sqrtOneAddSq eps - 1))

theorem perturbKernelG1_def :
    perturbKernelG1 = fun y eps : ℂ ↦ exp (-I * y * (sqrtOneAddSq eps - 1)) := by rfl

@[simp]
theorem perturbKernelG1_apply (y eps : ℂ) :
    perturbKernelG1 y eps = exp (-I * y * (sqrtOneAddSq eps - 1)) := by rfl

/-- Large-momentum perturbative kernel $g_2(y; \varepsilon) =
\exp(-\mathrm{i}y \varepsilon / ((1 + \varepsilon^2)^{1/2} + 1))$, extending analytically
across $\varepsilon = 0$. -/
def perturbKernelG2 (y eps : ℂ) : ℂ :=
  exp (-I * y * eps / (sqrtOneAddSq eps + 1))

theorem perturbKernelG2_def :
    perturbKernelG2 = fun y eps : ℂ ↦ exp (-I * y * eps / (sqrtOneAddSq eps + 1)) := by rfl

@[simp]
theorem perturbKernelG2_apply (y eps : ℂ) :
    perturbKernelG2 y eps = exp (-I * y * eps / (sqrtOneAddSq eps + 1)) := by rfl

/-- Auxiliary cosine moment integral $f_n(\rho) = \int_0^1 \varepsilon^n \cos(\rho\varepsilon)\,
\mathrm{d}\varepsilon$. -/
def perturbFn (n : ℕ) (rho : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u ^ n * Real.cos (rho * u)

theorem perturbFn_def :
    perturbFn = fun (n : ℕ) (rho : ℝ) ↦ ∫ u in (0 : ℝ)..1, u ^ n * Real.cos (rho * u) := by rfl

@[simp]
theorem perturbFn_apply (n : ℕ) (rho : ℝ) :
    perturbFn n rho = ∫ u in (0 : ℝ)..1, u ^ n * Real.cos (rho * u) := by rfl

/-- Complex generalized exponential integral $\mathrm{Ei}_n(z) =
\int_1^\infty u^{-n} \mathrm{e}^{-zu}\,\mathrm{d}u$ for $\mathrm{Re}\,z > 0$. -/
def expIntegralN (n : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ))

theorem expIntegralN_def :
    expIntegralN = fun (n : ℕ) (z : ℂ) ↦
      ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ)) := by rfl

@[simp]
theorem expIntegralN_apply (n : ℕ) (z : ℂ) :
    expIntegralN n z = ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (-(n : ℤ)) * exp (-z * (u : ℂ)) := by rfl

end Papers.arxiv_2407_00096

end
