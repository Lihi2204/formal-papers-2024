module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. S. Abril-Bermúdez, C. J. Quimbay, J. E.
   Trinidad-Segovia, M. A Sánchez-Granero, "Path Integral for Multiplicative Noise: Generalized
   Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold",
   arXiv:2410.01387 (v1), https://arxiv.org/abs/2410.01387. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Differential
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

/-!
# Shared Definitions for `arXiv:2410.01387v1`

Canonical definitions for the generalized Itô diffusive process (GIDP) cumulant generating
functions, Lagrangian/Hamiltonian path-integral functionals, Feynman-Kac trajectory functional,
`FP-GIDP` PDE operators, thresholded probability density functions (`BM`, `GBM`, `LF`, `GLF`),
and Rényi/Shannon entropy and entropy-production-rate formulas on top of `Mathlib`, `TauCeti`,
and `PaperLib`.

## Main declarations

- `polyCGF`, `bmCGF`, `lfPhi`, `lfCGF`: polynomial, Brownian, and Lévy $\alpha$-stable cumulant
  generating functions (`Eq. Cumulant Generating Function 5`, `Eq. Entropy Production 1`–`2`).
- `gidpLagrangian`, `gidpHamiltonian`, `omLagrangian`, `msrjdHamiltonian`: GIDP Lagrangian,
  conjugate-momentum Hamiltonian, Onsager–Machlup, and MSRJD functionals
  (`Eq. STS path integral 7`–`11`).
- `absorptionAction`, `sourceResponse`, `feynmanKacFunctional`: Feynman–Kac trajectory functional
  and absorption/source components (`Eq. Fokker-Planck 3`–`5`).
- `fpGidpWhiteNoiseOp`, `fpGidpWhiteNoiseIterOp`, `fpGidpPolyOp`,
  `forwardStratonovichWhiteNoiseOp`: `FP-GIDP` and repaired forward Stratonovich PDE operators
  (`Eq. Fokker-Planck 7`–`8`, `11`).
- `bmRescaledZ`, `gbmRescaledW`, `bmSurvival`, `lfPDF`, `lfSurvival`, `thresholdBMPDF`,
  `thresholdGBMPDF`, `thresholdLFPDF`, `thresholdGLFPDF`: thresholded process PDFs
  (`Eq. Entropy Production 9`–`15`).
- `renyiEntropyWithGauge`, `bmRenyiEntropyFormula`, `gbmRenyiEntropyFormula`,
  `bmShannonEntropyFormula`, `gbmShannonEntropyFormula`, `exactBMRate`, `paperBMRateRHS`,
  `exactGBMRate`, `paperGBMRateRHS`: Rényi/Shannon entropy formulas and entropy production rates
  (`Eq. Entropy Production 16`–`20`).

## Source correspondence

- `apssamp.tex` (`arXiv:2410.01387v1`), Sections 2–5.

## Formalization notes

- Discrepancy notes and sharp repairs are documented under `## Formalization Notes` in
  `Papers/arxiv-2410.01387/README.md` and proved in the companion modules.
-/

public section

noncomputable section

open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2410_01387

/-! ### Section 2 & 5: Cumulant Generating Functions -/

/-- Truncated cumulant-series polynomial representation
$\sum_{n=1}^M c_n \frac{(ip)^n}{n!}$ (`Eq. Cumulant Generating Function 5`). -/
def polyCGF (c : ℕ → ℝ) (M : ℕ) (p : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (c n : ℂ) * (Complex.I * (p : ℂ)) ^ n / (n.factorial : ℂ)

theorem polyCGF_def (c : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    polyCGF c M p =
      ∑ n ∈ Finset.Icc 1 M, (c n : ℂ) * (Complex.I * (p : ℂ)) ^ n / (n.factorial : ℂ) := by
  rw [polyCGF]

@[simp, grind =] theorem polyCGF_apply (c : ℕ → ℝ) (M : ℕ) (p : ℝ) :
    polyCGF c M p =
      ∑ n ∈ Finset.Icc 1 M, (c n : ℂ) * (Complex.I * (p : ℂ)) ^ n / (n.factorial : ℂ) := by
  rw [polyCGF]

/-- Cumulant generating function of Brownian motion
$\mathcal{K}_{BM}(q;\nu,\rho) = i q \nu + \frac{\rho^2}{2}(iq)^2$
(`Eq. Entropy Production 1`). -/
def bmCGF (ν ρ q : ℝ) : ℂ :=
  Complex.I * (q : ℂ) * (ν : ℂ) + ((ρ : ℂ) ^ 2 / 2) * (Complex.I * (q : ℂ)) ^ 2

theorem bmCGF_def (ν ρ q : ℝ) :
    bmCGF ν ρ q =
      Complex.I * (q : ℂ) * (ν : ℂ) + ((ρ : ℂ) ^ 2 / 2) * (Complex.I * (q : ℂ)) ^ 2 := by
  rw [bmCGF]

@[simp, grind =] theorem bmCGF_apply (ν ρ q : ℝ) :
    bmCGF ν ρ q =
      Complex.I * (q : ℂ) * (ν : ℂ) + ((ρ : ℂ) ^ 2 / 2) * (Complex.I * (q : ℂ)) ^ 2 := by
  rw [bmCGF]

/-- Skewness-angle factor $\Phi(\alpha) = \tan(\pi \alpha / 2)$ for $\alpha \neq 1$. -/
def lfPhi (α : ℝ) : ℝ := Real.tan (Real.pi * α / 2)

theorem lfPhi_def (α : ℝ) : lfPhi α = Real.tan (Real.pi * α / 2) := by
  rw [lfPhi]

@[simp, grind =] theorem lfPhi_apply (α : ℝ) :
    lfPhi α = Real.tan (Real.pi * α / 2) := by
  rw [lfPhi]

/-- Cumulant generating function of a Lévy $\alpha$-stable flight for $\alpha \neq 1$:
$\mathcal{K}_{LF}(q;\alpha,\beta,\nu,\rho) = i q \nu - |\rho q|^\alpha
(1 - i \beta\,\mathrm{sign}(q)\,\Phi(\alpha))$ (`Eq. Entropy Production 2`). -/
def lfCGF (α β ν ρ q : ℝ) : ℂ :=
  Complex.I * (q : ℂ) * (ν : ℂ) -
    ((|ρ * q| ^ α : ℝ) : ℂ) * (1 - Complex.I * (β : ℂ) * (Real.sign q : ℂ) * (lfPhi α : ℂ))

theorem lfCGF_def (α β ν ρ q : ℝ) :
    lfCGF α β ν ρ q =
      Complex.I * (q : ℂ) * (ν : ℂ) -
        ((|ρ * q| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (β : ℂ) * (Real.sign q : ℂ) * (lfPhi α : ℂ)) := by
  rw [lfCGF]

@[simp, grind =] theorem lfCGF_apply (α β ν ρ q : ℝ) :
    lfCGF α β ν ρ q =
      Complex.I * (q : ℂ) * (ν : ℂ) -
        ((|ρ * q| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (β : ℂ) * (Real.sign q : ℂ) * (lfPhi α : ℂ)) := by
  rw [lfCGF]

/-! ### Section 3: GIDP Lagrangian, Hamiltonian, OM, and MSRJD Functionals -/

/-- GIDP Lagrangian
$\mathcal{L}_\eta = i p (\dot{X} - \mu) + \mathcal{K}_\eta(\sigma p)
- \gamma (\partial_X \mu - \mu \partial_X \sigma / \sigma)$ (`Eq. STS path integral 7`). -/
def gidpLagrangian (Kη : ℝ → ℂ) (γ μ σ dμ dσ xdot p : ℝ) : ℂ :=
  Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) + Kη (σ * p) -
    ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ)

theorem gidpLagrangian_def (Kη : ℝ → ℂ) (γ μ σ dμ dσ xdot p : ℝ) :
    gidpLagrangian Kη γ μ σ dμ dσ xdot p =
      Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) + Kη (σ * p) -
        ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ) := by
  rw [gidpLagrangian]

@[simp, grind =] theorem gidpLagrangian_apply
    (Kη : ℝ → ℂ) (γ μ σ dμ dσ xdot p : ℝ) :
    gidpLagrangian Kη γ μ σ dμ dσ xdot p =
      Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) + Kη (σ * p) -
        ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ) := by
  rw [gidpLagrangian]

/-- GIDP Hamiltonian via Legendre transform:
$\mathcal{H}_\eta = p_X \mu - \mathcal{K}_\eta(-i \sigma p_X)
+ \gamma (\partial_X \mu - \mu \partial_X \sigma / \sigma)$ (`Eq. STS path integral 9`). -/
def gidpHamiltonian (Kη : ℂ → ℂ) (γ μ σ dμ dσ : ℝ) (pX : ℂ) : ℂ :=
  pX * (μ : ℂ) - Kη (-Complex.I * (σ : ℂ) * pX) + ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ)

theorem gidpHamiltonian_def (Kη : ℂ → ℂ) (γ μ σ dμ dσ : ℝ) (pX : ℂ) :
    gidpHamiltonian Kη γ μ σ dμ dσ pX =
      pX * (μ : ℂ) - Kη (-Complex.I * (σ : ℂ) * pX) +
        ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ) := by
  rw [gidpHamiltonian]

@[simp, grind =] theorem gidpHamiltonian_apply
    (Kη : ℂ → ℂ) (γ μ σ dμ dσ : ℝ) (pX : ℂ) :
    gidpHamiltonian Kη γ μ σ dμ dσ pX =
      pX * (μ : ℂ) - Kη (-Complex.I * (σ : ℂ) * pX) +
        ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ) := by
  rw [gidpHamiltonian]

/-- White-noise Onsager–Machlup functional from `Eq. STS path integral 10`. -/
def omLagrangian (γ μ σ dμ dσ xdot : ℝ) : ℝ :=
  (xdot - μ) ^ 2 / (2 * σ ^ 2) - γ * dμ + γ * μ * (dσ / σ)

theorem omLagrangian_def (γ μ σ dμ dσ xdot : ℝ) :
    omLagrangian γ μ σ dμ dσ xdot =
      (xdot - μ) ^ 2 / (2 * σ ^ 2) - γ * dμ + γ * μ * (dσ / σ) := by
  rw [omLagrangian]

@[simp, grind =] theorem omLagrangian_apply (γ μ σ dμ dσ xdot : ℝ) :
    omLagrangian γ μ σ dμ dσ xdot =
      (xdot - μ) ^ 2 / (2 * σ ^ 2) - γ * dμ + γ * μ * (dσ / σ) := by
  rw [omLagrangian]

/-- White-noise Martin–Siggia–Rose–Janssen–De Dominicis (MSRJD) Hamiltonian
(`Eq. STS path integral 11`). -/
def msrjdHamiltonian (γ μ σ dμ dσ : ℝ) (pX : ℂ) : ℂ :=
  pX * (μ : ℂ) - ((σ ^ 2 : ℝ) : ℂ) * pX ^ 2 / 2 +
    ((γ * dμ - γ * μ * (dσ / σ) : ℝ) : ℂ)

theorem msrjdHamiltonian_def (γ μ σ dμ dσ : ℝ) (pX : ℂ) :
    msrjdHamiltonian γ μ σ dμ dσ pX =
      pX * (μ : ℂ) - ((σ ^ 2 : ℝ) : ℂ) * pX ^ 2 / 2 +
        ((γ * dμ - γ * μ * (dσ / σ) : ℝ) : ℂ) := by
  rw [msrjdHamiltonian]

@[simp, grind =] theorem msrjdHamiltonian_apply (γ μ σ dμ dσ : ℝ) (pX : ℂ) :
    msrjdHamiltonian γ μ σ dμ dσ pX =
      pX * (μ : ℂ) - ((σ ^ 2 : ℝ) : ℂ) * pX ^ 2 / 2 +
        ((γ * dμ - γ * μ * (dσ / σ) : ℝ) : ℂ) := by
  rw [msrjdHamiltonian]

/-! ### Section 4: Feynman–Kac Functional & `FP-GIDP` PDE Operators -/

/-- Absorptive action $\mathcal{S}_{\eta,I}(t_0, t) = -\int_{t_0}^t V(\tau)\,d\tau$
(`Eq. Fokker-Planck 3`). -/
def absorptionAction (V : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  -∫ τ in t₀..t, V τ

theorem absorptionAction_def (V : ℝ → ℝ) (t₀ t : ℝ) :
    absorptionAction V t₀ t = -∫ τ in t₀..t, V τ := by
  rw [absorptionAction]

@[simp, grind =] theorem absorptionAction_apply (V : ℝ → ℝ) (t₀ t : ℝ) :
    absorptionAction V t₀ t = -∫ τ in t₀..t, V τ := by
  rw [absorptionAction]

/-- Source response integral $\mathcal{G}(t_0, t) = \int_{t_0}^t \exp(-\int_s^t V(\tau)\,d\tau)
f(s)\,ds$ (`Eq. Fokker-Planck 4`). -/
def sourceResponse (V f : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, Real.exp (-∫ τ in s..t, V τ) * f s

theorem sourceResponse_def (V f : ℝ → ℝ) (t₀ t : ℝ) :
    sourceResponse V f t₀ t = ∫ s in t₀..t, Real.exp (-∫ τ in s..t, V τ) * f s := by
  rw [sourceResponse]

@[simp, grind =] theorem sourceResponse_apply (V f : ℝ → ℝ) (t₀ t : ℝ) :
    sourceResponse V f t₀ t = ∫ s in t₀..t, Real.exp (-∫ τ in s..t, V τ) * f s := by
  rw [sourceResponse]

/-- Feynman–Kac trajectory functional $\psi(t_0, t) = \exp(\mathcal{S}_{\eta,I}) + \mathcal{G}$
(`Eq. Fokker-Planck 5`). -/
def feynmanKacFunctional (V f : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (absorptionAction V t₀ t) + sourceResponse V f t₀ t

theorem feynmanKacFunctional_def (V f : ℝ → ℝ) (t₀ t : ℝ) :
    feynmanKacFunctional V f t₀ t =
      Real.exp (absorptionAction V t₀ t) + sourceResponse V f t₀ t := by
  rw [feynmanKacFunctional]

@[simp, grind =] theorem feynmanKacFunctional_apply (V f : ℝ → ℝ) (t₀ t : ℝ) :
    feynmanKacFunctional V f t₀ t =
      Real.exp (absorptionAction V t₀ t) + sourceResponse V f t₀ t := by
  rw [feynmanKacFunctional]

/-- Literal white-noise `FP-GIDP` PDE residual (`Eq. Fokker-Planck 8` with $\gamma$-term from
`Eq. Fokker-Planck 7`):
$\partial_t \Psi + \mu \partial_x \Psi - \frac{\sigma^2}{2}\partial_x^2 \Psi + V \Psi
+ \gamma \sigma \partial_x(\mu / \sigma) \Psi$. -/
def fpGidpWhiteNoiseOp (γ : ℝ) (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ Ψ x s) t + μ x t * deriv (fun y ↦ Ψ y t) x -
    (σ x t ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ Ψ z t) y) x +
    V x t * Ψ x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x * Ψ x t

theorem fpGidpWhiteNoiseOp_def (γ : ℝ) (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fpGidpWhiteNoiseOp γ μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + μ x t * deriv (fun y ↦ Ψ y t) x -
        (σ x t ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ Ψ z t) y) x +
        V x t * Ψ x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x * Ψ x t := by
  rw [fpGidpWhiteNoiseOp]

@[simp, grind =] theorem fpGidpWhiteNoiseOp_apply
    (γ : ℝ) (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fpGidpWhiteNoiseOp γ μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + μ x t * deriv (fun y ↦ Ψ y t) x -
        (σ x t ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ Ψ z t) y) x +
        V x t * Ψ x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x * Ψ x t := by
  rw [fpGidpWhiteNoiseOp]

/-- White-noise `FP-GIDP` PDE residual interpreting $\mathcal{K}_\eta[-i\sigma\partial_x]$ as
$-\frac{1}{2}(\sigma \partial_x)^2$ (`Eq. Fokker-Planck 7` specialized to $\mathcal{K}_\eta(p)
= -p^2/2$). -/
def fpGidpWhiteNoiseIterOp (γ : ℝ) (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ Ψ x s) t + μ x t * deriv (fun y ↦ Ψ y t) x -
    (1 / 2 : ℝ) * (σ x t * deriv (fun y ↦ σ y t * deriv (fun z ↦ Ψ z t) y) x) +
    V x t * Ψ x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x * Ψ x t

theorem fpGidpWhiteNoiseIterOp_def (γ : ℝ) (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fpGidpWhiteNoiseIterOp γ μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + μ x t * deriv (fun y ↦ Ψ y t) x -
        (1 / 2 : ℝ) * (σ x t * deriv (fun y ↦ σ y t * deriv (fun z ↦ Ψ z t) y) x) +
        V x t * Ψ x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x * Ψ x t := by
  rw [fpGidpWhiteNoiseIterOp]

@[simp, grind =] theorem fpGidpWhiteNoiseIterOp_apply
    (γ : ℝ) (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    fpGidpWhiteNoiseIterOp γ μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + μ x t * deriv (fun y ↦ Ψ y t) x -
        (1 / 2 : ℝ) * (σ x t * deriv (fun y ↦ σ y t * deriv (fun z ↦ Ψ z t) y) x) +
        V x t * Ψ x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x * Ψ x t := by
  rw [fpGidpWhiteNoiseIterOp]

/-- Iterated spatial operator $(\sigma(\cdot, t)\partial_x)^n g(x)$ used to express
$(i(-i \sigma \partial_x))^n$ in `Eq. Fokker-Planck 7`. -/
def sigmaDerivIter (σ : ℝ → ℝ → ℝ) (t : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, g => g
  | n + 1, g => fun x ↦ (σ x t : ℂ) * deriv (sigmaDerivIter σ t n g) x

@[simp] theorem sigmaDerivIter_zero (σ : ℝ → ℝ → ℝ) (t : ℝ) (g : ℝ → ℂ) :
    sigmaDerivIter σ t 0 g = g := by
  rw [sigmaDerivIter]

@[simp] theorem sigmaDerivIter_succ (σ : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    sigmaDerivIter σ t (n + 1) g x = (σ x t : ℂ) * deriv (sigmaDerivIter σ t n g) x := by
  rw [sigmaDerivIter]

/-- Polynomial-CGF `FP-GIDP` PDE residual (`Eq. Fokker-Planck 7` with truncated CGF
$\mathcal{K}_\eta(p) = \sum_{n=1}^M c_n (ip)^n / n!$). -/
def fpGidpPolyOp
    (c : ℕ → ℝ) (M : ℕ) (γ : ℝ) (μ σ V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ Ψ x s) t + (μ x t : ℂ) * deriv (fun y ↦ Ψ y t) x -
    (∑ n ∈ Finset.Icc 1 M,
      ((c n / (n.factorial : ℝ) : ℝ) : ℂ) * sigmaDerivIter σ t n (fun y ↦ Ψ y t) x) +
    ((V x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x : ℝ) : ℂ) * Ψ x t

theorem fpGidpPolyOp_def
    (c : ℕ → ℝ) (M : ℕ) (γ : ℝ) (μ σ V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    fpGidpPolyOp c M γ μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + (μ x t : ℂ) * deriv (fun y ↦ Ψ y t) x -
        (∑ n ∈ Finset.Icc 1 M,
          ((c n / (n.factorial : ℝ) : ℝ) : ℂ) * sigmaDerivIter σ t n (fun y ↦ Ψ y t) x) +
        ((V x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x : ℝ) : ℂ) * Ψ x t := by
  rw [fpGidpPolyOp]

@[simp, grind =] theorem fpGidpPolyOp_apply
    (c : ℕ → ℝ) (M : ℕ) (γ : ℝ) (μ σ V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    fpGidpPolyOp c M γ μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + (μ x t : ℂ) * deriv (fun y ↦ Ψ y t) x -
        (∑ n ∈ Finset.Icc 1 M,
          ((c n / (n.factorial : ℝ) : ℝ) : ℂ) * sigmaDerivIter σ t n (fun y ↦ Ψ y t) x) +
        ((V x t + γ * σ x t * deriv (fun y ↦ μ y t / σ y t) x : ℝ) : ℂ) * Ψ x t := by
  rw [fpGidpPolyOp]

/-- Forward Stratonovich Fokker–Planck PDE operator
$\partial_t \Psi + \partial_x(\mu \Psi) - \frac{1}{2}\partial_x(\sigma \partial_x(\sigma \Psi))
+ V \Psi$, satisfied by the `Eq. Fokker-Planck 11` density when $\sigma = \rho_0 \mu$. -/
def forwardStratonovichWhiteNoiseOp (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ Ψ x s) t + deriv (fun y ↦ μ y t * Ψ y t) x -
    (1 / 2 : ℝ) * deriv (fun y ↦ σ y t * deriv (fun z ↦ σ z t * Ψ z t) y) x + V x t * Ψ x t

theorem forwardStratonovichWhiteNoiseOp_def (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    forwardStratonovichWhiteNoiseOp μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + deriv (fun y ↦ μ y t * Ψ y t) x -
        (1 / 2 : ℝ) * deriv (fun y ↦ σ y t * deriv (fun z ↦ σ z t * Ψ z t) y) x +
        V x t * Ψ x t := by
  rw [forwardStratonovichWhiteNoiseOp]

@[simp, grind =] theorem forwardStratonovichWhiteNoiseOp_apply
    (μ σ V Ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    forwardStratonovichWhiteNoiseOp μ σ V Ψ x t =
      deriv (fun s ↦ Ψ x s) t + deriv (fun y ↦ μ y t * Ψ y t) x -
        (1 / 2 : ℝ) * deriv (fun y ↦ σ y t * deriv (fun z ↦ σ z t * Ψ z t) y) x +
        V x t * Ψ x t := by
  rw [forwardStratonovichWhiteNoiseOp]

/-! ### Section 5: Thresholded Stochastic Process Densities -/

/-- Rescaled Brownian spatial variable $z(x) = (x - x_0 - \mu_0 (t - t_0)) / \sigma_0$. -/
def bmRescaledZ (x₀ t₀ μ₀ σ₀ x t : ℝ) : ℝ :=
  (x - x₀ - μ₀ * (t - t₀)) / σ₀

theorem bmRescaledZ_def (x₀ t₀ μ₀ σ₀ x t : ℝ) :
    bmRescaledZ x₀ t₀ μ₀ σ₀ x t = (x - x₀ - μ₀ * (t - t₀)) / σ₀ := by
  rw [bmRescaledZ]

@[simp, grind =] theorem bmRescaledZ_apply (x₀ t₀ μ₀ σ₀ x t : ℝ) :
    bmRescaledZ x₀ t₀ μ₀ σ₀ x t = (x - x₀ - μ₀ * (t - t₀)) / σ₀ := by
  rw [bmRescaledZ]

/-- Rescaled geometric Brownian spatial variable
$w(x) = (\ln x - \ln x_0 - \mu_0 (t - t_0)) / \sigma_0$. -/
def gbmRescaledW (x₀ t₀ μ₀ σ₀ x t : ℝ) : ℝ :=
  (Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀

theorem gbmRescaledW_def (x₀ t₀ μ₀ σ₀ x t : ℝ) :
    gbmRescaledW x₀ t₀ μ₀ σ₀ x t = (Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀ := by
  rw [gbmRescaledW]

@[simp, grind =] theorem gbmRescaledW_apply (x₀ t₀ μ₀ σ₀ x t : ℝ) :
    gbmRescaledW x₀ t₀ μ₀ σ₀ x t = (Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀ := by
  rw [gbmRescaledW]

/-- Standard Brownian survival function $\mathfrak{F}_{BM}(u) = Q(u)$
(`Eq. Entropy Production 14`). -/
def bmSurvival (u : ℝ) : ℝ := ProbabilityTheory.gaussianQ u

theorem bmSurvival_def (u : ℝ) : bmSurvival u = ProbabilityTheory.gaussianQ u := by
  rw [bmSurvival]

@[simp, grind =] theorem bmSurvival_apply (u : ℝ) :
    bmSurvival u = ProbabilityTheory.gaussianQ u := by
  rw [bmSurvival]

/-- Lévy $\alpha$-stable probability density function $\mathfrak{f}_{LF}(\xi; \alpha, \beta, s)$
in the `S₀` parameterization (`TauCeti.Probability.stablePDFReal`). -/
def lfPDF (α β s ξ : ℝ) : ℝ :=
  TauCeti.Probability.stablePDFReal α β s.toNNReal 0 ξ

theorem lfPDF_def (α β s ξ : ℝ) :
    lfPDF α β s ξ = TauCeti.Probability.stablePDFReal α β s.toNNReal 0 ξ := by
  rw [lfPDF]

@[simp, grind =] theorem lfPDF_apply (α β s ξ : ℝ) :
    lfPDF α β s ξ = TauCeti.Probability.stablePDFReal α β s.toNNReal 0 ξ := by
  rw [lfPDF]

/-- Lévy $\alpha$-stable survival function $\mathfrak{F}_{LF}(z; \alpha, \beta, s)
= \int_z^\infty \mathfrak{f}_{LF}(\xi; \alpha, \beta, s)\,d\xi$
(`Eq. Entropy Production 15`). -/
def lfSurvival (α β s z : ℝ) : ℝ :=
  ∫ ξ in Set.Ioi z, lfPDF α β s ξ

theorem lfSurvival_def (α β s z : ℝ) :
    lfSurvival α β s z = ∫ ξ in Set.Ioi z, lfPDF α β s ξ := by
  rw [lfSurvival]

@[simp, grind =] theorem lfSurvival_apply (α β s z : ℝ) :
    lfSurvival α β s z = ∫ ξ in Set.Ioi z, lfPDF α β s ξ := by
  rw [lfSurvival]

/-- Thresholded Brownian motion PDF $\Psi_{BM}(x,t)$ (`Eq. Entropy Production 10`), vanishing for
$x < x_V$. -/
def thresholdBMPDF (x₀ t₀ μ₀ σ₀ xV x t : ℝ) : ℝ :=
  if xV ≤ x then
    ProbabilityTheory.gaussianPDFReal 0 1
        (bmRescaledZ x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
      (σ₀ * Real.sqrt (t - t₀) *
        bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
  else 0

theorem thresholdBMPDF_def (x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x then
        ProbabilityTheory.gaussianPDFReal 0 1
            (bmRescaledZ x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
          (σ₀ * Real.sqrt (t - t₀) *
            bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
      else 0 := by
  rw [thresholdBMPDF]

@[simp, grind =] theorem thresholdBMPDF_apply (x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x then
        ProbabilityTheory.gaussianPDFReal 0 1
            (bmRescaledZ x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
          (σ₀ * Real.sqrt (t - t₀) *
            bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
      else 0 := by
  rw [thresholdBMPDF]

/-- Thresholded geometric Brownian motion PDF $\Psi_{GBM}(x,t)$ (`Eq. Entropy Production 12`),
vanishing for $x < x_V$ or $x \le 0$. -/
def thresholdGBMPDF (x₀ t₀ μ₀ σ₀ xV x t : ℝ) : ℝ :=
  if xV ≤ x ∧ 0 < x then
    ProbabilityTheory.gaussianPDFReal 0 1
        (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
      (σ₀ * x * Real.sqrt (t - t₀) *
        bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
  else 0

theorem thresholdGBMPDF_def (x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x ∧ 0 < x then
        ProbabilityTheory.gaussianPDFReal 0 1
            (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
          (σ₀ * x * Real.sqrt (t - t₀) *
            bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
      else 0 := by
  rw [thresholdGBMPDF]

@[simp, grind =] theorem thresholdGBMPDF_apply (x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x ∧ 0 < x then
        ProbabilityTheory.gaussianPDFReal 0 1
            (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
          (σ₀ * x * Real.sqrt (t - t₀) *
            bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
      else 0 := by
  rw [thresholdGBMPDF]

/-- Thresholded Lévy $\alpha$-stable flight PDF $\Psi_{LF}(x,t)$ (`Eq. Entropy Production 11`),
vanishing for $x < x_V$. -/
def thresholdLFPDF (α β x₀ t₀ μ₀ σ₀ xV x t : ℝ) : ℝ :=
  if xV ≤ x then
    lfPDF α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ x t) /
      (σ₀ * lfSurvival α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t))
  else 0

theorem thresholdLFPDF_def (α β x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x then
        lfPDF α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ x t) /
          (σ₀ * lfSurvival α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t))
      else 0 := by
  rw [thresholdLFPDF]

@[simp, grind =] theorem thresholdLFPDF_apply (α β x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x then
        lfPDF α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ x t) /
          (σ₀ * lfSurvival α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t))
      else 0 := by
  rw [thresholdLFPDF]

/-- Thresholded geometric Lévy $\alpha$-stable flight PDF $\Psi_{GLF}(x,t)$
(`Eq. Entropy Production 13`), vanishing for $x < x_V$ or $x \le 0$. -/
def thresholdGLFPDF (α β x₀ t₀ μ₀ σ₀ xV x t : ℝ) : ℝ :=
  if xV ≤ x ∧ 0 < x then
    lfPDF α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ x t) /
      (σ₀ * x * lfSurvival α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t))
  else 0

theorem thresholdGLFPDF_def (α β x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x ∧ 0 < x then
        lfPDF α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ x t) /
          (σ₀ * x * lfSurvival α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t))
      else 0 := by
  rw [thresholdGLFPDF]

@[simp, grind =] theorem thresholdGLFPDF_apply (α β x₀ t₀ μ₀ σ₀ xV x t : ℝ) :
    thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t =
      if xV ≤ x ∧ 0 < x then
        lfPDF α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ x t) /
          (σ₀ * x * lfSurvival α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t))
      else 0 := by
  rw [thresholdGLFPDF]

/-! ### Section 5.2: Rényi/Shannon Entropy and Entropy Production Rates -/

/-- Continuum Rényi entropy with amplitude `a` and gauge `b` (`Eq. Entropy Production 16`):
$b_q + a_q \cdot \mathrm{renyiDiffEntropy}(q, f)$. -/
def renyiEntropyWithGauge (a b : ℝ → ℝ) (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  b q + a q * InformationTheory.renyiDiffEntropy q f

theorem renyiEntropyWithGauge_def (a b : ℝ → ℝ) (q : ℝ) (f : ℝ → ℝ) :
    renyiEntropyWithGauge a b q f = b q + a q * InformationTheory.renyiDiffEntropy q f := by
  rw [renyiEntropyWithGauge]

@[simp, grind =] theorem renyiEntropyWithGauge_apply (a b : ℝ → ℝ) (q : ℝ) (f : ℝ → ℝ) :
    renyiEntropyWithGauge a b q f = b q + a q * InformationTheory.renyiDiffEntropy q f := by
  rw [renyiEntropyWithGauge]

/-- Closed-form Rényi entropy formula for thresholded Brownian motion (`Eq. Entropy Production 17`).
Here $\tau = t - t_0$ and $z_V = (x_V - x_0 - \mu_0 \tau) / \sigma_0$. -/
def bmRenyiEntropyFormula (a b : ℝ → ℝ) (q x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  let hq := b q + a q * Real.log q / (2 * (q - 1))
  hq + a q * Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)) +
    (a q / (q - 1)) * (q * Real.log (bmSurvival (zV / Real.sqrt τ)) -
      Real.log (bmSurvival (zV * Real.sqrt (q / τ))))

theorem bmRenyiEntropyFormula_def (a b : ℝ → ℝ) (q x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    bmRenyiEntropyFormula a b q x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
      let hq := b q + a q * Real.log q / (2 * (q - 1))
      hq + a q * Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)) +
        (a q / (q - 1)) * (q * Real.log (bmSurvival (zV / Real.sqrt τ)) -
          Real.log (bmSurvival (zV * Real.sqrt (q / τ)))) := by
  rw [bmRenyiEntropyFormula]

/-- Closed-form Rényi entropy formula for thresholded geometric Brownian motion
(`Eq. Entropy Production 18`). -/
def gbmRenyiEntropyFormula (c d : ℝ → ℝ) (q x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  let w1 := wV - σ₀ * τ / q * (1 - q)
  let gq := d q + c q * Real.log q / (2 * (q - 1))
  gq + c q * (Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ +
      σ₀ ^ 2 * τ / (2 * q) * (1 - q)) +
    (c q / (q - 1)) * (q * Real.log (bmSurvival (wV / Real.sqrt τ)) -
      Real.log (bmSurvival (w1 * Real.sqrt (q / τ))))

theorem gbmRenyiEntropyFormula_def (c d : ℝ → ℝ) (q x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    gbmRenyiEntropyFormula c d q x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
      let w1 := wV - σ₀ * τ / q * (1 - q)
      let gq := d q + c q * Real.log q / (2 * (q - 1))
      gq + c q * (Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ +
          σ₀ ^ 2 * τ / (2 * q) * (1 - q)) +
        (c q / (q - 1)) * (q * Real.log (bmSurvival (wV / Real.sqrt τ)) -
          Real.log (bmSurvival (w1 * Real.sqrt (q / τ)))) := by
  rw [gbmRenyiEntropyFormula]

/-- Closed-form Shannon differential entropy for thresholded Brownian motion (with gauge `b₁`). -/
def bmShannonEntropyFormula (b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let u := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ
  b₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)) +
    Real.log (bmSurvival u) + (u / 2) * (ProbabilityTheory.millsRatio u)⁻¹

theorem bmShannonEntropyFormula_def (b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let u := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ
      b₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * τ)) +
        Real.log (bmSurvival u) + (u / 2) * (ProbabilityTheory.millsRatio u)⁻¹ := by
  rw [bmShannonEntropyFormula]

/-- Closed-form Shannon differential entropy for thresholded geometric Brownian motion
(with gauge `d₁`). -/
def gbmShannonEntropyFormula (d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let u := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ
  d₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ +
    Real.log (bmSurvival u) + (u / 2 + σ₀ * Real.sqrt τ) * (ProbabilityTheory.millsRatio u)⁻¹

theorem gbmShannonEntropyFormula_def (d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let u := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ
      d₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * τ)) + μ₀ * τ +
        Real.log (bmSurvival u) +
        (u / 2 + σ₀ * Real.sqrt τ) * (ProbabilityTheory.millsRatio u)⁻¹ := by
  rw [gbmShannonEntropyFormula]

/-- Auxiliary coordinate $z_1 = (x_V - x_0 + \mu_0 (t - t_0)) / \sigma_0$ (`Eq. EP 19`). -/
def bmZ1 (x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  (xV - x₀ + μ₀ * (t - t₀)) / σ₀

theorem bmZ1_def (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    bmZ1 x₀ t₀ μ₀ σ₀ xV t = (xV - x₀ + μ₀ * (t - t₀)) / σ₀ := by
  rw [bmZ1]

@[simp, grind =] theorem bmZ1_apply (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    bmZ1 x₀ t₀ μ₀ σ₀ xV t = (xV - x₀ + μ₀ * (t - t₀)) / σ₀ := by
  rw [bmZ1]

/-- Auxiliary coordinate $w_2 = (\ln x_V - \ln x_0 + \mu_0 (t - t_0)) / \sigma_0$ (`Eq. EP 20`). -/
def gbmW2 (x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  (Real.log xV - Real.log x₀ + μ₀ * (t - t₀)) / σ₀

theorem gbmW2_def (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    gbmW2 x₀ t₀ μ₀ σ₀ xV t = (Real.log xV - Real.log x₀ + μ₀ * (t - t₀)) / σ₀ := by
  rw [gbmW2]

@[simp, grind =] theorem gbmW2_apply (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    gbmW2 x₀ t₀ μ₀ σ₀ xV t = (Real.log xV - Real.log x₀ + μ₀ * (t - t₀)) / σ₀ := by
  rw [gbmW2]

/-- Exact repaired Shannon entropy production rate for thresholded Brownian motion. -/
def exactBMRate (x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  let z1 := bmZ1 x₀ t₀ μ₀ σ₀ xV t
  let r := (ProbabilityTheory.millsRatio (zV / Real.sqrt τ))⁻¹
  1 / (2 * τ) + z1 * r / (4 * τ ^ ((3 : ℝ) / 2)) - z1 * zV / 4 * (r / τ) ^ 2 +
    z1 * zV ^ 2 * r / (4 * τ ^ ((5 : ℝ) / 2))

theorem exactBMRate_def (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    exactBMRate x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
      let z1 := bmZ1 x₀ t₀ μ₀ σ₀ xV t
      let r := (ProbabilityTheory.millsRatio (zV / Real.sqrt τ))⁻¹
      1 / (2 * τ) + z1 * r / (4 * τ ^ ((3 : ℝ) / 2)) - z1 * zV / 4 * (r / τ) ^ 2 +
        z1 * zV ^ 2 * r / (4 * τ ^ ((5 : ℝ) / 2)) := by
  rw [exactBMRate]

/-- Literal RHS printed in `Eq. Entropy Production 19` (`apssamp.tex:581`). -/
def paperBMRateRHS (x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  let z1 := bmZ1 x₀ t₀ μ₀ σ₀ xV t
  let r := (ProbabilityTheory.millsRatio (zV / Real.sqrt τ))⁻¹
  1 / (2 * τ) + z1 * r / (4 * τ ^ ((3 : ℝ) / 2)) - z1 * zV / 4 * (r / τ) ^ 2 +
    zV * r / (4 * τ ^ ((5 : ℝ) / 2)) * (z1 * zV - τ)

theorem paperBMRateRHS_def (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    paperBMRateRHS x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
      let z1 := bmZ1 x₀ t₀ μ₀ σ₀ xV t
      let r := (ProbabilityTheory.millsRatio (zV / Real.sqrt τ))⁻¹
      1 / (2 * τ) + z1 * r / (4 * τ ^ ((3 : ℝ) / 2)) - z1 * zV / 4 * (r / τ) ^ 2 +
        zV * r / (4 * τ ^ ((5 : ℝ) / 2)) * (z1 * zV - τ) := by
  rw [paperBMRateRHS]

/-- Exact repaired Shannon entropy production rate for thresholded geometric Brownian motion. -/
def exactGBMRate (x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  let w2 := gbmW2 x₀ t₀ μ₀ σ₀ xV t
  let w3 := wV + 2 * σ₀ * τ
  let w4 := w2 + 2 * σ₀ * τ
  let r := (ProbabilityTheory.millsRatio (wV / Real.sqrt τ))⁻¹
  1 / (2 * τ) + μ₀ + w4 * r / (4 * τ ^ ((3 : ℝ) / 2)) - w2 * w3 / 4 * (r / τ) ^ 2 +
    w3 * r / (4 * τ ^ ((5 : ℝ) / 2)) * (w2 * wV)

theorem exactGBMRate_def (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    exactGBMRate x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
      let w2 := gbmW2 x₀ t₀ μ₀ σ₀ xV t
      let w3 := wV + 2 * σ₀ * τ
      let w4 := w2 + 2 * σ₀ * τ
      let r := (ProbabilityTheory.millsRatio (wV / Real.sqrt τ))⁻¹
      1 / (2 * τ) + μ₀ + w4 * r / (4 * τ ^ ((3 : ℝ) / 2)) - w2 * w3 / 4 * (r / τ) ^ 2 +
        w3 * r / (4 * τ ^ ((5 : ℝ) / 2)) * (w2 * wV) := by
  rw [exactGBMRate]

/-- Literal RHS printed in `Eq. Entropy Production 20` (`apssamp.tex:583`). -/
def paperGBMRateRHS (x₀ t₀ μ₀ σ₀ xV t : ℝ) : ℝ :=
  let τ := t - t₀
  let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  let w2 := gbmW2 x₀ t₀ μ₀ σ₀ xV t
  let w3 := wV + 2 * σ₀ * τ
  let w4 := w2 + 2 * σ₀ * τ
  let r := (ProbabilityTheory.millsRatio (wV / Real.sqrt τ))⁻¹
  1 / (2 * τ) + μ₀ + w4 * r / (4 * τ ^ ((3 : ℝ) / 2)) - w2 * w3 / 4 * (r / τ) ^ 2 +
    w3 * r / (4 * τ ^ ((5 : ℝ) / 2)) * (w2 * wV - τ)

theorem paperGBMRateRHS_def (x₀ t₀ μ₀ σ₀ xV t : ℝ) :
    paperGBMRateRHS x₀ t₀ μ₀ σ₀ xV t =
      let τ := t - t₀
      let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
      let w2 := gbmW2 x₀ t₀ μ₀ σ₀ xV t
      let w3 := wV + 2 * σ₀ * τ
      let w4 := w2 + 2 * σ₀ * τ
      let r := (ProbabilityTheory.millsRatio (wV / Real.sqrt τ))⁻¹
      1 / (2 * τ) + μ₀ + w4 * r / (4 * τ ^ ((3 : ℝ) / 2)) - w2 * w3 / 4 * (r / τ) ^ 2 +
        w3 * r / (4 * τ ^ ((5 : ℝ) / 2)) * (w2 * wV - τ) := by
  rw [paperGBMRateRHS]

end Papers.arxiv_2410_01387
