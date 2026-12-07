module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Shah, R. K. Shishir, Manjaree, Shreya
   Pithva, T. Y. Booritth Balaji, Rahul Agarwal Singh, "Non Gaussian statistics in static and
   dynamic Galton boards", arXiv:2404.19478 (v2), https://arxiv.org/abs/2404.19478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19478.Dynamic1D

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynamic Galton Board: General Periodic and Non-Periodic Horizontal Forcing

This module formalizes Section 4.3 (`main.tex`, lines 219–259, Eqs. (16)–(20)) of
`arXiv:2404.19478v2` (*Non-Gaussian statistics in static and dynamic Galton Boards*).

## Main declarations

- `Papers.«arxiv-2404.19478».periodicForcing`,
  `Papers.«arxiv-2404.19478».periodicModeDrift`,
  `Papers.«arxiv-2404.19478».periodicDrift`,
  `Papers.«arxiv-2404.19478».hasDerivAt_periodicDrift`,
  `Papers.«arxiv-2404.19478».periodicPhaseAvgCharFun`,
  `Papers.«arxiv-2404.19478».periodicPhaseAvgCharFun_eq_prod_besselJ0`,
  `Papers.«arxiv-2404.19478».charFun_map_dynamicBoardPeriodicRV`, and
  `Papers.«arxiv-2404.19478».log_re_periodicPhaseAvgCharFun`: $N$-mode periodic forcing
  $f_N(t) = \sum_{n=1}^N f_n \cos(n\Omega t + \theta_n)$, Bessel-product characteristic function,
  equality with the pushforward law's `charFun`, and additive log-characteristic CGF
  $-D k^2 t + \sum_{n=1}^N \ln J_0(\dots)$ (Eqs. (16)–(18)).
- `Papers.«arxiv-2404.19478».dynamicBoardPeriodicMeasure`,
  `Papers.«arxiv-2404.19478».dynamicBoardPeriodicRV`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoardPeriodicRV_one`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoardPeriodicRV_two`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoardPeriodicRV_three`,
  `Papers.«arxiv-2404.19478».cumulant_dynamicBoardPeriodicRV_four`, and
  `Papers.«arxiv-2404.19478».tendsto_cumulant_dynamicBoardPeriodicRV_two`: exact cumulants through
  fourth order on $\mathcal{N}(0, 2Dt) \otimes \mathrm{Unif}(-\pi, \pi]^N$ and infinite-harmonic
  ($N \to \infty$) convergence of the variance series when $\sum f_n^2 / n^2 < \infty$.
- `Papers.«arxiv-2404.19478».fourierDriftKernel`,
  `Papers.«arxiv-2404.19478».fourierDriftKernel_eq_div`,
  `Papers.«arxiv-2404.19478».fourierDriftKernel_neg`,
  `Papers.«arxiv-2404.19478».norm_fourierDriftKernel_of_ne_zero`,
  `Papers.«arxiv-2404.19478».deriv_literalFourierKernel_zero_ne_one`,
  `Papers.«arxiv-2404.19478».fourierForcing`,
  `Papers.«arxiv-2404.19478».fourierDeterministicDrift`,
  `Papers.«arxiv-2404.19478».integral_fourierForcing_eq_drift`,
  `Papers.«arxiv-2404.19478».fourierDeterministicDrift_im_eq_zero`,
  `Papers.«arxiv-2404.19478».charFun_fourierSingleBallLaw`,
  `Papers.«arxiv-2404.19478».fourierQuadratureDriftComplex`,
  `Papers.«arxiv-2404.19478».fourierQuadratureDriftComplex_im_eq_zero`,
  `Papers.«arxiv-2404.19478».fourierQuadratureDrift`,
  `Papers.«arxiv-2404.19478».fourierQuadratureDrift_eq_sum`,
  `Papers.«arxiv-2404.19478».dynamicBoardFourierRV`,
  `Papers.«arxiv-2404.19478».fourierRandomPhaseAvg_eq_prod_besselJ0`, and
  `Papers.«arxiv-2404.19478».fourierRandomPhaseAvg_eq_prod_besselJ0_of_ne_zero`: non-periodic
  Fourier extension (`main.tex:248–259`, Eqs. (19)–(20)), exact frequency-response kernel
  $(e^{i\omega t} - 1) / (i\omega)$ (repairing the missing $i$ in the denominator of Eq. (19))
  with conjugate symmetry and modulus bound, Fubini identity $\gamma \int_0^t f(s; \Phi)\,
  \mathrm{d}s = x_{\mathrm{det}}(t; \Phi)$, real-valuedness under Hermitian spectra and odd
  phases, conditional single-ball characteristic function, Hermitian $M$-pair quadrature drift,
  and the coupled Gaussian-plus-quadrature `charFun` Bessel-product evaluation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open Complex (I)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_19478

/-! ### 1. Multi-Mode Horizontal Periodic Forcing (Eqs. (16)–(18)) -/

/-- Truncated Fourier series $f_N(t) = \sum_{n=1}^{N} f_n \cos(n \Omega t + \theta_n)$ of a
zero-mean horizontal periodic forcing (Eq. (16)). -/
noncomputable def periodicForcing (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, f n * Real.cos ((n : ℝ) * Ω * t + θ n)

/-- Unfolds `periodicForcing`. -/
theorem periodicForcing_def (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ) :
    periodicForcing f θ Ω t N =
      ∑ n ∈ Finset.Icc 1 N, f n * Real.cos ((n : ℝ) * Ω * t + θ n) := rfl

/-- Single-mode deterministic drift
$\frac{\gamma f_n}{n \Omega}(\sin(n \Omega t + \theta_n + \phi_n) - \sin(\theta_n + \phi_n))$
generated by the $n$-th harmonic. -/
noncomputable def periodicModeDrift (γ fn θn Ω φ t : ℝ) (n : ℕ) : ℝ :=
  (γ * fn / ((n : ℝ) * Ω)) * (Real.sin ((n : ℝ) * Ω * t + θn + φ) - Real.sin (θn + φ))

/-- Unfolds `periodicModeDrift`. -/
theorem periodicModeDrift_def (γ fn θn Ω φ t : ℝ) (n : ℕ) :
    periodicModeDrift γ fn θn Ω φ t n =
      (γ * fn / ((n : ℝ) * Ω)) * (Real.sin ((n : ℝ) * Ω * t + θn + φ) - Real.sin (θn + φ)) := rfl

/-- At $t = 0$, every single-mode drift vanishes. -/
@[simp]
theorem periodicModeDrift_zero (γ fn θn Ω φ : ℝ) (n : ℕ) :
    periodicModeDrift γ fn θn Ω φ 0 n = 0 := by
  simp [periodicModeDrift_def]

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} x_{\mathrm{det}, n}(t) =
\gamma f_n \cos(n \Omega t + \theta_n + \phi_n)$ for $n \ge 1$ and $\Omega \ne 0$. -/
theorem hasDerivAt_periodicModeDrift (γ fn θn Ω φ t : ℝ) {n : ℕ} (hn : 1 ≤ n) (hΩ : Ω ≠ 0) :
    HasDerivAt (periodicModeDrift γ fn θn Ω φ · n)
      (γ * fn * Real.cos ((n : ℝ) * Ω * t + θn + φ)) t := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : HasDerivAt (fun s ↦ (n : ℝ) * Ω * s + θn + φ) ((n : ℝ) * Ω) t := by
    have h1 : HasDerivAt (fun s ↦ (n : ℝ) * Ω * s) ((n : ℝ) * Ω) t := by
      simpa using (hasDerivAt_id t).const_mul ((n : ℝ) * Ω)
    simpa [add_assoc] using (h1.add_const (θn + φ))
  have hdiff : HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * Ω * s + θn + φ) - Real.sin (θn + φ))
      (Real.cos ((n : ℝ) * Ω * t + θn + φ) * ((n : ℝ) * Ω)) t :=
    (HasDerivAt.sin harg).sub_const (Real.sin (θn + φ))
  convert hdiff.const_mul (γ * fn / ((n : ℝ) * Ω)) using 1
  · ext s; exact (periodicModeDrift_def γ fn θn Ω φ s n).symm
  · field_simp [hn_ne, hΩ]

/-- Cosine form of the single-mode drift
$x_{\mathrm{det}, n}(t; \phi) = 2 \frac{\gamma f_n}{n \Omega} \sin(n\Omega t / 2)
\cos(\phi + \theta_n + n\Omega t / 2)$. -/
theorem periodicModeDrift_eq_two_mul_cos (γ fn θn Ω φ t : ℝ) (n : ℕ) :
    periodicModeDrift γ fn θn Ω φ t n =
      2 * ((γ * fn / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2)) *
        Real.cos (φ - (-(θn + (n : ℝ) * Ω * t / 2))) := by
  have htrig : (γ * fn / ((n : ℝ) * Ω)) *
      (Real.sin ((φ + θn + (n : ℝ) * Ω * t / 2) + (n : ℝ) * Ω * t / 2) -
       Real.sin ((φ + θn + (n : ℝ) * Ω * t / 2) - (n : ℝ) * Ω * t / 2)) =
      2 * ((γ * fn / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2)) *
        Real.cos (φ + θn + (n : ℝ) * Ω * t / 2) := by
    rw [Real.sin_add (φ + θn + (n : ℝ) * Ω * t / 2) ((n : ℝ) * Ω * t / 2),
      Real.sin_sub (φ + θn + (n : ℝ) * Ω * t / 2) ((n : ℝ) * Ω * t / 2)]
    ring
  rw [periodicModeDrift_def,
    show φ - -(θn + (n : ℝ) * Ω * t / 2) = φ + θn + (n : ℝ) * Ω * t / 2 by ring, ← htrig]
  congr 1
  have h1 : (n : ℝ) * Ω * t + θn + φ =
      (φ + θn + (n : ℝ) * Ω * t / 2) + (n : ℝ) * Ω * t / 2 := by ring
  have h2 : θn + φ = (φ + θn + (n : ℝ) * Ω * t / 2) - (n : ℝ) * Ω * t / 2 := by ring
  rw [h1, h2]

/-- Total deterministic drift $\sum_{n=1}^N x_{\mathrm{det}, n}(t; \Phi_n)$ for an $N$-mode
periodic forcing with initial phase vector $\Phi$. -/
noncomputable def periodicDrift (γ : ℝ) (f θ : ℕ → ℝ) (Ω : ℝ) (Φ : ℕ → ℝ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, periodicModeDrift γ (f n) (θ n) Ω (Φ n) t n

/-- Unfolds `periodicDrift`. -/
theorem periodicDrift_def (γ : ℝ) (f θ : ℕ → ℝ) (Ω : ℝ) (Φ : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    periodicDrift γ f θ Ω Φ t N =
      ∑ n ∈ Finset.Icc 1 N, periodicModeDrift γ (f n) (θ n) Ω (Φ n) t n := rfl

/-- At $t = 0$, the multi-mode deterministic drift vanishes. -/
@[simp]
theorem periodicDrift_zero (γ : ℝ) (f θ : ℕ → ℝ) (Ω : ℝ) (Φ : ℕ → ℝ) (N : ℕ) :
    periodicDrift γ f θ Ω Φ 0 N = 0 := by
  simp [periodicDrift_def]

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} x_{\mathrm{det}}(t; \Phi) =
\gamma \sum_{n=1}^N f_n \cos(n \Omega t + \theta_n + \Phi_n)$ for $\Omega \ne 0$. -/
theorem hasDerivAt_periodicDrift (γ : ℝ) (f θ : ℕ → ℝ) (Ω : ℝ) (Φ : ℕ → ℝ) (t : ℝ) (N : ℕ)
    (hΩ : Ω ≠ 0) :
    HasDerivAt (periodicDrift γ f θ Ω Φ · N)
      (γ * periodicForcing f (fun n ↦ θ n + Φ n) Ω t N) t := by
  have hsum : HasDerivAt
      (fun s ↦ ∑ n ∈ Finset.Icc 1 N, periodicModeDrift γ (f n) (θ n) Ω (Φ n) s n)
      (∑ n ∈ Finset.Icc 1 N, γ * f n * Real.cos ((n : ℝ) * Ω * t + θ n + Φ n)) t :=
    HasDerivAt.fun_sum fun n hn ↦
      hasDerivAt_periodicModeDrift γ (f n) (θ n) Ω (Φ n) t (Finset.mem_Icc.mp hn).1 hΩ
  convert hsum using 1
  · ext s; exact (periodicDrift_def γ f θ Ω Φ s N).symm
  · rw [periodicForcing_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← add_assoc]
    ring

/-- Single-mode phase-averaged characteristic factor
$\frac{1}{2\pi} \int_{-\pi}^{\pi} \exp(i k \, x_{\mathrm{det}, n}(t; \phi))\,\mathrm{d}\phi$. -/
noncomputable def periodicModePhaseFactor (γ fn θn Ω t k : ℝ) (n : ℕ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (I * (k : ℂ) * (periodicModeDrift γ fn θn Ω φ t n : ℂ))

/-- Unfolds `periodicModePhaseFactor`. -/
theorem periodicModePhaseFactor_def (γ fn θn Ω t k : ℝ) (n : ℕ) :
    periodicModePhaseFactor γ fn θn Ω t k n =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (I * (k : ℂ) * (periodicModeDrift γ fn θn Ω φ t n : ℂ)) := rfl

/-- Evaluation of the single-mode phase average as $J_0\!\left(\frac{2\gamma k f_n}{n\Omega}
\sin\left(\frac{n\Omega t}{2}\right)\right)$, independent of $\theta_n$. -/
theorem periodicModePhaseFactor_eq_besselJ0 (γ fn θn Ω t k : ℝ) (n : ℕ) :
    periodicModePhaseFactor γ fn θn Ω t k n =
      (Real.besselJ 0 ((2 * γ * k * fn / ((n : ℝ) * Ω)) *
        Real.sin ((n : ℝ) * Ω * t / 2)) : ℂ) := by
  let x : ℝ := (2 * γ * k * fn / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2)
  let ϕ : ℝ := -(θn + (n : ℝ) * Ω * t / 2)
  have hcongr : (∫ φ in (-Real.pi)..Real.pi,
      Complex.exp (I * (k : ℂ) * (periodicModeDrift γ fn θn Ω φ t n : ℂ))) =
      ∫ φ in (-Real.pi)..Real.pi, Complex.exp (I * (x : ℂ) * (Real.cos (φ - ϕ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [periodicModeDrift_eq_two_mul_cos]
    congr 1; dsimp only [x, ϕ]; push_cast; ring
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [periodicModePhaseFactor_def, hcongr, integral_exp_I_mul_cos_sub_neg_pi_to_pi]
  dsimp only [x]; field_simp [hpi]

/-- Product uniform probability measure on the $N$-mode phase cube $(-\pi, \pi]^N$. -/
noncomputable def periodicPhaseMeasure (N : ℕ) : Measure (Finset.Icc 1 N → ℝ) :=
  Measure.pi (fun _ : Finset.Icc 1 N ↦ uniformPhaseMeasure)

/-- Unfolds `periodicPhaseMeasure`. -/
theorem periodicPhaseMeasure_def (N : ℕ) :
    periodicPhaseMeasure N = Measure.pi (fun _ : Finset.Icc 1 N ↦ uniformPhaseMeasure) := rfl

scoped instance isProbabilityMeasure_periodicPhaseMeasure (N : ℕ) :
    IsProbabilityMeasure (periodicPhaseMeasure N) := by
  rw [periodicPhaseMeasure_def]; infer_instance

/-- Phase-averaged characteristic function $\widetilde{\mathbb{P}}(k, t)$ for $N$-mode
horizontal periodic forcing (Eq. (17)). -/
noncomputable def periodicPhaseAvgCharFun (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t k : ℝ) (N : ℕ) : ℂ :=
  Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
    ∫ Φ : Finset.Icc 1 N → ℝ,
      Complex.exp (I * (k : ℂ) *
        (∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1 : ℂ))
      ∂(periodicPhaseMeasure N)

/-- Unfolds `periodicPhaseAvgCharFun`. -/
theorem periodicPhaseAvgCharFun_def (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t k : ℝ) (N : ℕ) :
    periodicPhaseAvgCharFun D γ f θ Ω t k N =
      Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
        ∫ Φ : Finset.Icc 1 N → ℝ,
          Complex.exp (I * (k : ℂ) *
            (∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1 : ℂ))
          ∂(periodicPhaseMeasure N) := rfl

/-- Factorization of the multi-mode phase-averaged characteristic function into a product of
$J_0$ factors (Eq. (17), `main.tex:234`):
$\widetilde{\mathbb{P}}(k, t) = e^{-D k^2 t} \prod_{n=1}^N
J_0\!\left(\frac{2\gamma k f_n}{n\Omega}\sin\left(\frac{n\Omega t}{2}\right)\right)$. -/
theorem periodicPhaseAvgCharFun_eq_prod_besselJ0 (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t k : ℝ) (N : ℕ) :
    periodicPhaseAvgCharFun D γ f θ Ω t k N =
      Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
        ∏ n ∈ Finset.Icc 1 N,
          (Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) *
            Real.sin ((n : ℝ) * Ω * t / 2)) : ℂ) := by
  rw [periodicPhaseAvgCharFun_def, periodicPhaseMeasure_def]
  congr 1
  have hprod : (fun Φ : Finset.Icc 1 N → ℝ ↦
      Complex.exp (I * (k : ℂ) *
        (∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1 : ℂ))) =
      fun Φ ↦ ∏ n : Finset.Icc 1 N,
        Complex.exp (I * (k : ℂ) * (periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1 : ℂ)) := by
    ext Φ; rw [Finset.mul_sum, Complex.exp_sum]
  rw [hprod, integral_fintype_prod_eq_prod (fun (n : Finset.Icc 1 N) (φ : ℝ) ↦
    Complex.exp (I * (k : ℂ) * (periodicModeDrift γ (f n.1) (θ n.1) Ω φ t n.1 : ℂ)))]
  have hmode (n : Finset.Icc 1 N) :
      (∫ φ : ℝ,
        Complex.exp (I * (k : ℂ) * (periodicModeDrift γ (f n.1) (θ n.1) Ω φ t n.1 : ℂ))
        ∂uniformPhaseMeasure) =
      (Real.besselJ 0 ((2 * γ * k * f n.1 / ((n.1 : ℝ) * Ω)) *
        Real.sin ((n.1 : ℝ) * Ω * t / 2)) : ℂ) := by
    rw [integral_complex_uniformPhaseMeasure]
    exact periodicModePhaseFactor_eq_besselJ0 γ (f n.1) (θ n.1) Ω t k n.1
  simp_rw [hmode]
  exact Finset.prod_coe_sort (Finset.Icc 1 N) fun n ↦
    (Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2)) : ℂ)

/-- Multi-mode cumulant-generating function identity (Eq. (18), `main.tex:241`):
$\ln \mathrm{Re}\,\widetilde{\mathbb{P}}(k, t) = -D k^2 t + \sum_{n=1}^N \ln J_0\!\left(
\frac{2\gamma k f_n}{n\Omega}\sin\left(\frac{n\Omega t}{2}\right)\right)$ whenever each $J_0$
factor is strictly positive. -/
theorem log_re_periodicPhaseAvgCharFun (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t k : ℝ) (N : ℕ)
    (hpos : ∀ n ∈ Finset.Icc 1 N,
      0 < Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2))) :
    Real.log (periodicPhaseAvgCharFun D γ f θ Ω t k N).re =
      -D * k ^ 2 * t +
        ∑ n ∈ Finset.Icc 1 N,
          Real.log (Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) *
            Real.sin ((n : ℝ) * Ω * t / 2))) := by
  rw [periodicPhaseAvgCharFun_eq_prod_besselJ0]
  have hcast_exp : Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) =
      ((Real.exp (-D * k ^ 2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hcast_prod : (∏ n ∈ Finset.Icc 1 N,
      (Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) *
        Real.sin ((n : ℝ) * Ω * t / 2)) : ℂ)) =
      ((∏ n ∈ Finset.Icc 1 N,
        Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) *
          Real.sin ((n : ℝ) * Ω * t / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
  rw [hcast_exp, hcast_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hprod_pos : 0 < ∏ n ∈ Finset.Icc 1 N,
      Real.besselJ 0 ((2 * γ * k * f n / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2)) :=
    Finset.prod_pos hpos
  rw [Real.log_mul (Real.exp_pos _).ne' hprod_pos.ne', Real.log_exp,
    Real.log_prod fun n hn ↦ (hpos n hn).ne']

/-- Joint product probability measure $\mathcal{N}(0, 2Dt) \otimes \mathrm{Unif}(-\pi, \pi]^N$
for $N$-mode horizontal periodic forcing. -/
noncomputable def dynamicBoardPeriodicMeasure (D t : ℝ) (N : ℕ) :
    Measure (ℝ × (Finset.Icc 1 N → ℝ)) :=
  (gaussianReal 0 (Real.toNNReal (2 * D * t))).prod (periodicPhaseMeasure N)

/-- Unfolds `dynamicBoardPeriodicMeasure`. -/
theorem dynamicBoardPeriodicMeasure_def (D t : ℝ) (N : ℕ) :
    dynamicBoardPeriodicMeasure D t N =
      (gaussianReal 0 (Real.toNNReal (2 * D * t))).prod (periodicPhaseMeasure N) := rfl

scoped instance isProbabilityMeasure_dynamicBoardPeriodicMeasure (D t : ℝ) (N : ℕ) :
    IsProbabilityMeasure (dynamicBoardPeriodicMeasure D t N) := by
  rw [dynamicBoardPeriodicMeasure_def]; infer_instance

/-- Total horizontal displacement random variable $X(w, \Phi) = w + \sum_{n=1}^N
x_{\mathrm{det}, n}(t; \Phi_n)$ for $N$-mode horizontal periodic forcing. -/
noncomputable def dynamicBoardPeriodicRV (γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ)
    (p : ℝ × (Finset.Icc 1 N → ℝ)) : ℝ :=
  p.1 + ∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (p.2 n) t n.1

/-- Unfolds `dynamicBoardPeriodicRV`. -/
theorem dynamicBoardPeriodicRV_def (γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ)
    (p : ℝ × (Finset.Icc 1 N → ℝ)) :
    dynamicBoardPeriodicRV γ f θ Ω t N p =
      p.1 + ∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (p.2 n) t n.1 := rfl

/-- The characteristic function of the pushforward law of `dynamicBoardPeriodicRV` under
`dynamicBoardPeriodicMeasure D t N` equals `periodicPhaseAvgCharFun D γ f θ Ω t k N`
($2 D t \ge 0$). -/
theorem charFun_map_dynamicBoardPeriodicRV (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t k : ℝ) (N : ℕ)
    (hDt : 0 ≤ 2 * D * t) :
    charFun ((dynamicBoardPeriodicMeasure D t N).map (dynamicBoardPeriodicRV γ f θ Ω t N)) k =
      periodicPhaseAvgCharFun D γ f θ Ω t k N := by
  have hmeas_mode (n : Finset.Icc 1 N) :
      Measurable (fun φ : ℝ ↦ periodicModeDrift γ (f n.1) (θ n.1) Ω φ t n.1) := by
    unfold periodicModeDrift
    fun_prop
  have hm : Measurable (dynamicBoardPeriodicRV γ f θ Ω t N) := by
    unfold dynamicBoardPeriodicRV
    refine measurable_fst.add ?_
    exact Finset.measurable_fun_sum Finset.univ fun n _ ↦
      (hmeas_mode n).comp ((measurable_pi_apply n).comp measurable_snd)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    dynamicBoardPeriodicMeasure_def]
  have hsplit : (fun p : ℝ × (Finset.Icc 1 N → ℝ) ↦
      Complex.exp ((k : ℂ) * (dynamicBoardPeriodicRV γ f θ Ω t N p : ℂ) * I)) =
      fun p ↦ Complex.exp ((k : ℂ) * (p.1 : ℂ) * I) *
        Complex.exp (I * (k : ℂ) *
          (∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (p.2 n) t n.1 : ℂ)) := by
    ext p
    rw [dynamicBoardPeriodicRV_def, Complex.ofReal_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit,
    MeasureTheory.integral_prod_mul (μ := gaussianReal 0 (Real.toNNReal (2 * D * t)))
      (ν := periodicPhaseMeasure N)
      (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * I))
      (fun Φ : Finset.Icc 1 N → ℝ ↦
        Complex.exp (I * (k : ℂ) *
          (∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1 : ℂ))),
    ← charFun_apply_real, charFun_gaussianReal,
    Real.coe_toNNReal _ hDt, periodicPhaseAvgCharFun_def]
  congr 1
  push_cast
  congr 1
  ring

private lemma cumulant_dynamicBoardPeriodicRV_split (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N m : ℕ) :
    cumulant (dynamicBoardPeriodicRV γ f θ Ω t N) m (dynamicBoardPeriodicMeasure D t N) =
      cumulant (Prod.fst : ℝ × (Finset.Icc 1 N → ℝ) → ℝ) m (dynamicBoardPeriodicMeasure D t N) +
        ∑ n ∈ Finset.Icc 1 N,
          (2 * ((γ * f n / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2))) ^ m *
            cumulant Real.sin m uniformPhaseMeasure := by
  let μ := dynamicBoardPeriodicMeasure D t N
  let X₁ : ℝ × (Finset.Icc 1 N → ℝ) → ℝ := Prod.fst
  let Y_mode : Finset.Icc 1 N → (ℝ × (Finset.Icc 1 N → ℝ)) → ℝ := fun n p ↦
    periodicModeDrift γ (f n.1) (θ n.1) Ω (p.2 n) t n.1
  let X₂ : ℝ × (Finset.Icc 1 N → ℝ) → ℝ := ∑ n : Finset.Icc 1 N, Y_mode n
  have hmeas_mode (n : Finset.Icc 1 N) :
      Measurable (fun φ : ℝ ↦ periodicModeDrift γ (f n.1) (θ n.1) Ω φ t n.1) :=
    measurable_const.mul
      ((Real.measurable_sin.comp (measurable_const.add measurable_id)).sub
        (Real.measurable_sin.comp (measurable_const.add measurable_id)))
  have hmeas_sum : Measurable (fun Φ : Finset.Icc 1 N → ℝ ↦
      ∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) :=
    Finset.measurable_fun_sum (Finset.univ : Finset (Finset.Icc 1 N)) fun n _ ↦
      (hmeas_mode n).comp (measurable_pi_apply n)
  have hindep_prod : IndepFun X₁ X₂ μ := by
    have hX₂_eq : X₂ = fun ω : ℝ × (Finset.Icc 1 N → ℝ) ↦
        ∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (ω.2 n) t n.1 := by
      ext ω; simp [X₂, Y_mode]
    dsimp only [μ, X₁]; rw [dynamicBoardPeriodicMeasure_def, hX₂_eq]
    exact indepFun_prod (μ := gaussianReal 0 (Real.toNNReal (2 * D * t)))
      (ν := periodicPhaseMeasure N) (X := (id : ℝ → ℝ))
      (Y := fun Φ : Finset.Icc 1 N → ℝ ↦
        ∑ n : Finset.Icc 1 N, periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1)
      measurable_id hmeas_sum
  have hmap_fst : μ.map X₁ = gaussianReal 0 (Real.toNNReal (2 * D * t)) := by
    dsimp only [μ, X₁]
    rw [dynamicBoardPeriodicMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_snd : μ.map (Prod.snd : ℝ × (Finset.Icc 1 N → ℝ) → Finset.Icc 1 N → ℝ) =
      periodicPhaseMeasure N := by
    dsimp only [μ]
    rw [dynamicBoardPeriodicMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  have hint_fst : 0 ∈ interior (integrableExpSet X₁ μ) := by
    have hmgf : mgf X₁ μ = mgf id (gaussianReal 0 (Real.toNNReal (2 * D * t))) := by
      ext s; rw [← mgf_id_map measurable_fst.aemeasurable, hmap_fst]
    rw [integrableExpSet_eq_of_mgf hmgf, integrableExpSet_id_gaussianReal, interior_univ]; trivial
  have hint_mode (n : Finset.Icc 1 N) : 0 ∈ interior (integrableExpSet (Y_mode n) μ) := by
    refine zero_mem_interior_integrableExpSet_of_bounded
      ((hmeas_mode n).comp ((measurable_pi_apply n).comp measurable_snd)).aemeasurable
      (C := 2 * |(γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2)|) fun p ↦ ?_
    calc
      |Y_mode n p| = |2 * ((γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2)) *
          Real.cos (p.2 n - -(θ n.1 + (n.1 : ℝ) * Ω * t / 2))| := by
        dsimp only [Y_mode]; rw [periodicModeDrift_eq_two_mul_cos]
      _ = 2 * |(γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2)| *
          |Real.cos (p.2 n - -(θ n.1 + (n.1 : ℝ) * Ω * t / 2))| := by
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
      _ ≤ 2 * |(γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg zero_le_two (abs_nonneg _))
      _ = 2 * |(γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2)| := mul_one _
  have hiindep : iIndepFun Y_mode μ := by
    have hpi : iIndepFun (fun (n : Finset.Icc 1 N) (Φ : Finset.Icc 1 N → ℝ) ↦
        periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) (periodicPhaseMeasure N) :=
      iIndepFun_pi fun n ↦ (hmeas_mode n).aemeasurable
    refine (iIndepFun_iff_map_fun_eq_pi_map fun n ↦
      ((hmeas_mode n).comp ((measurable_pi_apply n).comp measurable_snd)).aemeasurable).mpr ?_
    have hmeas_vec : Measurable (fun Φ : Finset.Icc 1 N → ℝ ↦ fun n : Finset.Icc 1 N ↦
        periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) :=
      Measurable.of_eval fun n ↦ (hmeas_mode n).comp (measurable_pi_apply n)
    have hcomp_vec : (fun (p : ℝ × (Finset.Icc 1 N → ℝ)) (i : Finset.Icc 1 N) ↦
        ((fun φ : ℝ ↦ periodicModeDrift γ (f i.1) (θ i.1) Ω φ t i.1) ∘
          (fun q : ℝ × (Finset.Icc 1 N → ℝ) ↦ q.2 i)) p) =
        (fun Φ : Finset.Icc 1 N → ℝ ↦ fun n : Finset.Icc 1 N ↦
          periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) ∘ Prod.snd := rfl
    have hpi_eq :
        (periodicPhaseMeasure N).map (fun Φ (n : Finset.Icc 1 N) ↦
          periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) =
        Measure.pi fun n : Finset.Icc 1 N ↦
          (periodicPhaseMeasure N).map (fun Φ ↦
            periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) :=
      hpi.map_fun_eq_pi_map fun n ↦ ((hmeas_mode n).comp (measurable_pi_apply n)).aemeasurable
    rw [hcomp_vec, ← Measure.map_map hmeas_vec measurable_snd, hmap_snd, hpi_eq]
    congr 1; ext n : 1
    have hcomp_n : ((fun φ : ℝ ↦ periodicModeDrift γ (f n.1) (θ n.1) Ω φ t n.1) ∘
        (fun q : ℝ × (Finset.Icc 1 N → ℝ) ↦ q.2 n)) =
        (fun Φ : Finset.Icc 1 N → ℝ ↦
          periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) ∘ Prod.snd := rfl
    have hmeas_n : Measurable (fun Φ : Finset.Icc 1 N → ℝ ↦
        periodicModeDrift γ (f n.1) (θ n.1) Ω (Φ n) t n.1) :=
      (hmeas_mode n).comp (measurable_pi_apply n)
    rw [hcomp_n, ← Measure.map_map hmeas_n measurable_snd, hmap_snd]
  have hint_snd : 0 ∈ interior (integrableExpSet X₂ μ) :=
    hiindep.zero_mem_interior_integrableExpSet_sum fun n _ ↦ hint_mode n
  have hfun : dynamicBoardPeriodicRV γ f θ Ω t N = X₁ + X₂ := by
    ext p; simp [dynamicBoardPeriodicRV_def, X₁, X₂, Y_mode]
  rw [hfun, hindep_prod.cumulant_add hint_fst hint_snd m,
    hiindep.cumulant_sum (fun n _ ↦ hint_mode n) m]
  congr 1
  have hmode_cum (n : Finset.Icc 1 N) :
      cumulant (Y_mode n) m μ =
        (2 * ((γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2))) ^ m *
          cumulant Real.sin m uniformPhaseMeasure := by
    let a : ℝ := 2 * ((γ * f n.1 / ((n.1 : ℝ) * Ω)) * Real.sin ((n.1 : ℝ) * Ω * t / 2))
    let α : ℝ := -(θ n.1 + (n.1 : ℝ) * Ω * t / 2)
    have hcomp_coord : (fun p : ℝ × (Finset.Icc 1 N → ℝ) ↦ p.2 n) =
        (fun Φ : Finset.Icc 1 N → ℝ ↦ Φ n) ∘ Prod.snd := rfl
    have hid_coord : IdentDistrib (fun p : ℝ × (Finset.Icc 1 N → ℝ) ↦ p.2 n) id
        μ uniformPhaseMeasure :=
      { aemeasurable_fst := ((measurable_pi_apply n).comp measurable_snd).aemeasurable
        aemeasurable_snd := aemeasurable_id
        map_eq := by
          rw [hcomp_coord, ← Measure.map_map (measurable_pi_apply n) measurable_snd, hmap_snd,
            periodicPhaseMeasure_def, (measurePreserving_eval _ n).map_eq, Measure.map_id] }
    have hid : IdentDistrib ((fun φ : ℝ ↦ a * Real.cos (φ - α)) ∘
        (fun p : ℝ × (Finset.Icc 1 N → ℝ) ↦ p.2 n))
        ((fun φ : ℝ ↦ a * Real.cos (φ - α)) ∘ id) μ uniformPhaseMeasure :=
      hid_coord.comp (u := fun φ : ℝ ↦ a * Real.cos (φ - α)) (by fun_prop)
    have hint_cos :
        0 ∈ interior (integrableExpSet (fun φ : ℝ ↦ Real.cos (φ - α)) uniformPhaseMeasure) :=
      zero_mem_interior_integrableExpSet_of_bounded
        (Real.measurable_cos.comp (measurable_id.sub_const α)).aemeasurable
        (fun φ ↦ Real.abs_cos_le_one (φ - α))
    have hmode_eq : Y_mode n = (fun φ : ℝ ↦ a * Real.cos (φ - α)) ∘
        (fun p : ℝ × (Finset.Icc 1 N → ℝ) ↦ p.2 n) := by
      ext p; exact periodicModeDrift_eq_two_mul_cos γ (f n.1) (θ n.1) Ω (p.2 n) t n.1
    rw [hmode_eq, cumulant_congr_identDistrib hid m]
    dsimp only [Function.comp_id]
    rw [cumulant_const_mul hint_cos a m, cumulant_cos_shift_uniform α m]
  simp_rw [hmode_cum]
  exact Finset.sum_coe_sort (Finset.Icc 1 N) fun n ↦
    (2 * ((γ * f n / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2))) ^ m *
      cumulant Real.sin m uniformPhaseMeasure

private lemma hasLaw_fst_dynamicBoardPeriodicMeasure (D t : ℝ) (N : ℕ) :
    HasLaw (Prod.fst : ℝ × (Finset.Icc 1 N → ℝ) → ℝ)
      (gaussianReal 0 (Real.toNNReal (2 * D * t))) (dynamicBoardPeriodicMeasure D t N) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    rw [dynamicBoardPeriodicMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- First cumulant (mean) $\langle x \rangle = 0$ under general horizontal periodic forcing
(`main.tex:244`). -/
theorem cumulant_dynamicBoardPeriodicRV_one (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ) :
    cumulant (dynamicBoardPeriodicRV γ f θ Ω t N) 1 (dynamicBoardPeriodicMeasure D t N) = 0 := by
  rw [cumulant_dynamicBoardPeriodicRV_split,
    cumulant_gaussianReal_one (hasLaw_fst_dynamicBoardPeriodicMeasure D t N),
    cumulant_sin_uniform_one]
  simp

/-- Second cumulant (variance)
$\langle x^2 \rangle_c = 2 D t + \frac{2 \gamma^2}{\Omega^2}
\sum_{n=1}^N \frac{f_n^2}{n^2} \sin^2\!\left(\frac{n \Omega t}{2}\right)$
under general horizontal periodic forcing for $2 D t \ge 0$ (`main.tex:245`). -/
theorem cumulant_dynamicBoardPeriodicRV_two (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ)
    (hDt : 0 ≤ 2 * D * t) :
    cumulant (dynamicBoardPeriodicRV γ f θ Ω t N) 2 (dynamicBoardPeriodicMeasure D t N) =
      2 * D * t + (2 * γ ^ 2 / Ω ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, (f n ^ 2 / (n : ℝ) ^ 2) * Real.sin ((n : ℝ) * Ω * t / 2) ^ 2 := by
  rw [cumulant_dynamicBoardPeriodicRV_split,
    cumulant_gaussianReal_two (hasLaw_fst_dynamicBoardPeriodicMeasure D t N),
    Real.coe_toNNReal _ hDt, cumulant_sin_uniform_two, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Third cumulant $\langle x^3 \rangle_c = 0$ under general horizontal periodic forcing. -/
theorem cumulant_dynamicBoardPeriodicRV_three (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ) :
    cumulant (dynamicBoardPeriodicRV γ f θ Ω t N) 3 (dynamicBoardPeriodicMeasure D t N) = 0 := by
  rw [cumulant_dynamicBoardPeriodicRV_split,
    cumulant_gaussianReal_of_three_le (hasLaw_fst_dynamicBoardPeriodicMeasure D t N) (by decide),
    cumulant_sin_uniform_three]
  simp

/-- Fourth cumulant $\langle x^4 \rangle_c = -6 \sum_{n=1}^N
\left(\frac{\gamma f_n}{n\Omega}\sin\left(\frac{n\Omega t}{2}\right)\right)^4$ under general
horizontal periodic forcing. -/
theorem cumulant_dynamicBoardPeriodicRV_four (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ) (N : ℕ) :
    cumulant (dynamicBoardPeriodicRV γ f θ Ω t N) 4 (dynamicBoardPeriodicMeasure D t N) =
      -6 * ∑ n ∈ Finset.Icc 1 N,
        ((γ * f n / ((n : ℝ) * Ω)) * Real.sin ((n : ℝ) * Ω * t / 2)) ^ 4 := by
  rw [cumulant_dynamicBoardPeriodicRV_split,
    cumulant_gaussianReal_of_three_le (hasLaw_fst_dynamicBoardPeriodicMeasure D t N) (by decide),
    cumulant_sin_uniform_four, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Infinite-harmonic ($N \to \infty$) convergence of the periodic-forcing variance series
(`main.tex:222,245`) whenever $\sum_{n=1}^\infty f_n^2 / n^2 < \infty$. -/
theorem tendsto_cumulant_dynamicBoardPeriodicRV_two (D γ : ℝ) (f θ : ℕ → ℝ) (Ω t : ℝ)
    (hDt : 0 ≤ 2 * D * t) (hf : Summable fun n : ℕ ↦ f n ^ 2 / (n : ℝ) ^ 2) :
    Tendsto (fun N : ℕ ↦
      cumulant (dynamicBoardPeriodicRV γ f θ Ω t N) 2 (dynamicBoardPeriodicMeasure D t N))
      atTop
      (𝓝 (2 * D * t + (2 * γ ^ 2 / Ω ^ 2) *
        ∑' n : ℕ, (f (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Ω * t / 2) ^ 2)) := by
  have hterm_sum : Summable fun n : ℕ ↦
      (f (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        Real.sin (((n + 1 : ℕ) : ℝ) * Ω * t / 2) ^ 2 := by
    have hf_shift : Summable fun n : ℕ ↦ f (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 1).mpr hf
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hf_shift
    calc
      (f (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Ω * t / 2) ^ 2
        ≤ (f (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity)
      _ = f (n + 1) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := mul_one _
  have hrange_eq (N : ℕ) :
      (∑ n ∈ Finset.Icc 1 N, (f n ^ 2 / (n : ℝ) ^ 2) * Real.sin ((n : ℝ) * Ω * t / 2) ^ 2) =
      ∑ k ∈ Finset.range N,
        (f (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Ω * t / 2) ^ 2 := by
    refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Nat.sub_add_cancel hn.1]
  have htend := ((hterm_sum.hasSum.tendsto_sum_nat).const_mul (2 * γ ^ 2 / Ω ^ 2)).const_add
    (2 * D * t)
  refine htend.congr fun N ↦ ?_
  rw [cumulant_dynamicBoardPeriodicRV_two D γ f θ Ω t N hDt, hrange_eq N]

/-! ### 2. Non-Periodic Horizontal Fourier Forcing (Eqs. (19)–(20), `main.tex:248–259`) -/

/-- Exact frequency-domain time-integral kernel
$K(t, \omega) = \int_0^t e^{i\omega s}\,\mathrm{d}s$, equal to $(e^{i\omega t} - 1) / (i\omega)$
for $\omega \ne 0$ and $t$ at $\omega = 0$ (Eq. (19), `main.tex:251`). -/
noncomputable def fourierDriftKernel (t ω : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, Complex.exp (I * (ω : ℂ) * (s : ℂ))

theorem fourierDriftKernel_def (t ω : ℝ) :
    fourierDriftKernel t ω = ∫ s in (0 : ℝ)..t, Complex.exp (I * (ω : ℂ) * (s : ℂ)) := rfl

@[simp]
theorem fourierDriftKernel_zero_left (ω : ℝ) : fourierDriftKernel 0 ω = 0 := by
  simp [fourierDriftKernel_def]

@[simp]
theorem fourierDriftKernel_zero_right (t : ℝ) : fourierDriftKernel t 0 = (t : ℂ) := by
  simp [fourierDriftKernel_def, Complex.real_smul]

/-- Closed-form evaluation $\int_0^t e^{i\omega s}\,\mathrm{d}s = \frac{e^{i\omega t} - 1}{i\omega}$
for $\omega \ne 0$, repairing the omitted factor of $i$ in `(e^{i\omega t} - 1) / \omega` in
`main.tex:251,258`. -/
theorem fourierDriftKernel_eq_div (t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    fourierDriftKernel t ω = (Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1) / (I * (ω : ℂ)) := by
  have hIω : I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Complex.exp (I * (ω : ℂ) * (u : ℂ)) / (I * (ω : ℂ)))
        (Complex.exp (I * (ω : ℂ) * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ ↦ I * (ω : ℂ) * (u : ℂ)) (I * (ω : ℂ)) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * (ω : ℂ))
    simpa [mul_div_cancel_right₀ _ hIω] using h1.cexp.div_const (I * (ω : ℂ))
  have hint : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (I * (ω : ℂ) * (s : ℂ))) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (I * (ω : ℂ) * (s : ℂ))).intervalIntegrable 0 t
  rw [fourierDriftKernel_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [sub_div]

/-- Conjugate symmetry $K(t, -\omega) = \overline{K(t, \omega)}$ of the Fourier drift kernel. -/
theorem fourierDriftKernel_neg (t ω : ℝ) :
    fourierDriftKernel t (-ω) = star (fourierDriftKernel t ω) := by
  rw [fourierDriftKernel_def, fourierDriftKernel_def, Complex.star_def,
    ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

/-- Modulus $\lvert K(t, \omega)\rvert = 2 \lvert \sin(\omega t / 2)\rvert / \lvert \omega\rvert$
of the Fourier drift kernel for $\omega \ne 0$. -/
theorem norm_fourierDriftKernel_of_ne_zero (t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ‖fourierDriftKernel t ω‖ = 2 * |Real.sin (ω * t / 2)| / |ω| := by
  have hexp : Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1 =
      Complex.exp (I * ((ω * t / 2 : ℝ) : ℂ)) *
        (2 * I * (Real.sin (ω * t / 2) : ℂ)) := by
    have hsin : (2 : ℂ) * (Real.sin (ω * t / 2) : ℂ) =
        (Complex.exp (-((ω * t / 2 : ℝ) : ℂ) * I) -
          Complex.exp (((ω * t / 2 : ℝ) : ℂ) * I)) * I := by
      rw [Complex.ofReal_sin]
      exact Complex.two_sin ((ω * t / 2 : ℝ) : ℂ)
    have hmul : (2 : ℂ) * I * (Real.sin (ω * t / 2) : ℂ) =
        Complex.exp (((ω * t / 2 : ℝ) : ℂ) * I) -
          Complex.exp (-((ω * t / 2 : ℝ) : ℂ) * I) := by
      rw [show (2 : ℂ) * I * (Real.sin (ω * t / 2) : ℂ) =
          I * ((2 : ℂ) * (Real.sin (ω * t / 2) : ℂ)) by ring,
        hsin, mul_comm I (_ * I), mul_assoc, Complex.I_mul_I]
      ring
    rw [hmul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : I * ((ω * t / 2 : ℝ) : ℂ) + ((ω * t / 2 : ℝ) : ℂ) * I =
        I * (ω : ℂ) * (t : ℂ) := by
      push_cast
      ring
    have h2 : I * ((ω * t / 2 : ℝ) : ℂ) + -((ω * t / 2 : ℝ) : ℂ) * I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hn1 : ‖Complex.exp (I * ((ω * t / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have hn2 : ‖(2 : ℂ) * I * (Real.sin (ω * t / 2) : ℂ)‖ = 2 * |Real.sin (ω * t / 2)| := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hn3 : ‖I * (ω : ℂ)‖ = |ω| := by
    rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [fourierDriftKernel_eq_div t hω, hexp, Complex.norm_div, Complex.norm_mul, hn1, one_mul,
    hn2, hn3]

/-- Disproof of the literal `(e^{i\omega t} - 1) / \omega` kernel printed in `main.tex:251`: for
every $\omega \ne 0$, its time derivative at $t = 0$ equals $i \ne e^{i\omega \cdot 0} = 1$. -/
theorem deriv_literalFourierKernel_zero_ne_one {ω : ℝ} (hω : ω ≠ 0) :
    deriv (fun t : ℝ ↦ (Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1) / (ω : ℂ)) 0 ≠ 1 := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have h1 : HasDerivAt (fun t : ℝ ↦ I * (ω : ℂ) * (t : ℂ)) (I * (ω : ℂ)) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (I * (ω : ℂ))
  have hd : HasDerivAt (fun t : ℝ ↦ (Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1) / (ω : ℂ))
      ((Complex.exp (I * (ω : ℂ) * ((0 : ℝ) : ℂ)) * (I * (ω : ℂ))) / (ω : ℂ)) 0 :=
    (h1.cexp.sub_const 1).div_const (ω : ℂ)
  rw [hd.deriv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    mul_div_cancel_right₀ I hωC]
  intro hI1
  have him := congrArg Complex.im hI1
  simp at him

/-- Single-ball non-periodic forcing profile
$f(t; \Phi) = \int_{-\infty}^\infty \frac{\mathrm{d}\omega}{2\pi} e^{i\omega t}
\widetilde{f}(\omega) e^{i\Phi(\omega)}$ (`main.tex:248`). -/
noncomputable def fourierForcing (fHat : ℝ → ℂ) (Φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ ω : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) * fHat ω * Complex.exp (I * (Φ ω : ℂ))

/-- Deterministic single-ball displacement
$x_{\mathrm{det}}(t; \Phi) = \gamma \int_{-\infty}^\infty \frac{\mathrm{d}\omega}{2\pi}
K(t, \omega) \widetilde{f}(\omega) e^{i\Phi(\omega)}$ under non-periodic Fourier forcing
(Eq. (19), `main.tex:251`). -/
noncomputable def fourierDeterministicDrift (γ : ℝ) (fHat : ℝ → ℂ) (Φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (γ / (2 * Real.pi : ℂ)) *
    ∫ ω : ℝ, fourierDriftKernel t ω * fHat ω * Complex.exp (I * (Φ ω : ℂ))

/-- Fubini verification $\gamma \int_0^t f(s; \Phi)\,\mathrm{d}s = x_{\mathrm{det}}(t; \Phi)$ for
any $L^1$ spectrum $\widetilde{f}$ and measurable phase profile $\Phi$. -/
theorem integral_fourierForcing_eq_drift (γ : ℝ) {fHat : ℝ → ℂ} {Φ : ℝ → ℝ}
    (hfHat : Integrable fHat volume) (hΦ : Measurable Φ) (t : ℝ) :
    (γ : ℂ) * (∫ s in (0 : ℝ)..t, fourierForcing fHat Φ s) =
      fourierDeterministicDrift γ fHat Φ t := by
  unfold fourierForcing fourierDeterministicDrift
  rw [intervalIntegral.integral_const_mul]
  have hprod_int : Integrable
      (Function.uncurry fun s ω : ℝ ↦
        Complex.exp (I * (ω : ℂ) * (s : ℂ)) * fHat ω * Complex.exp (I * (Φ ω : ℂ)))
      ((volume.restrict (Set.uIoc 0 t)).prod volume) := by
    have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIoc 0 t)) :=
      integrableOn_const (hs := by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top.ne)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖fHat p.2‖)
        ((volume.restrict (Set.uIoc 0 t)).prod volume) :=
      hconst.mul_prod hfHat.norm
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ))) := by
      fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (I * (Φ p.2 : ℂ))) :=
      Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (hΦ.comp measurable_snd)))
    refine hdom.mono'
      ((hm1.aestronglyMeasurable.mul (hfHat.aestronglyMeasurable.comp_snd)).mul
        hm2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul]
    have hn1 : ‖Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [show I * (p.2 : ℂ) * (p.1 : ℂ) = ((p.2 * p.1 : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hn2 : ‖Complex.exp (I * (Φ p.2 : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hn1, hn2, one_mul, mul_one]
  rw [MeasureTheory.intervalIntegral_integral_swap hprod_int]
  have hcongr : (∫ ω : ℝ, ∫ s in (0 : ℝ)..t,
      Complex.exp (I * (ω : ℂ) * (s : ℂ)) * fHat ω * Complex.exp (I * (Φ ω : ℂ))) =
      ∫ ω : ℝ, fourierDriftKernel t ω * fHat ω * Complex.exp (I * (Φ ω : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have heq : (fun s : ℝ ↦
        Complex.exp (I * (ω : ℂ) * (s : ℂ)) * fHat ω * Complex.exp (I * (Φ ω : ℂ))) =
        fun s : ℝ ↦ (fHat ω * Complex.exp (I * (Φ ω : ℂ))) *
          Complex.exp (I * (ω : ℂ) * (s : ℂ)) := by
      ext s; ring
    rw [heq, intervalIntegral.integral_const_mul, fourierDriftKernel_def]
    ring
  rw [hcongr]
  ring

/-- For any Hermitian $L^1$ spectrum $\widetilde{f}(-\omega) = \overline{\widetilde{f}(\omega)}$
and odd phase profile $\Phi(-\omega) = -\Phi(\omega)$, the non-periodic deterministic drift
`fourierDeterministicDrift γ fHat Φ t` is real-valued. -/
theorem fourierDeterministicDrift_im_eq_zero (γ : ℝ) {fHat : ℝ → ℂ} {Φ : ℝ → ℝ}
    (hfHat : Integrable fHat volume) (hΦ : Measurable Φ)
    (hHerm : ∀ u : ℝ, fHat (-u) = star (fHat u)) (hΦ_odd : ∀ u : ℝ, Φ (-u) = -Φ u)
    (t : ℝ) : (fourierDeterministicDrift γ fHat Φ t).im = 0 := by
  let g : ℝ → ℂ := fun ω ↦ fourierDriftKernel t ω * fHat ω * Complex.exp (I * (Φ ω : ℂ))
  have hk_meas : Measurable (fourierDriftKernel t) := by
    classical
    have heq : fourierDriftKernel t = fun ω : ℝ ↦
        if ω = 0 then (t : ℂ)
        else (Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1) / (I * (ω : ℂ)) := by
      ext ω
      split_ifs with hω
      · rw [hω, fourierDriftKernel_zero_right]
      · exact fourierDriftKernel_eq_div t hω
    rw [heq]
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact ((Complex.measurable_exp.comp
      ((measurable_const.mul Complex.measurable_ofReal).mul measurable_const)).sub
        measurable_const).div (measurable_const.mul Complex.measurable_ofReal)
  have hk_bound (ω : ℝ) : ‖fourierDriftKernel t ω‖ ≤ |t| := by
    rw [fourierDriftKernel_def]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s : ℝ ↦ Complex.exp (I * (ω : ℂ) * (s : ℂ))) (C := (1 : ℝ)) fun s _ ↦ by
      rw [show I * (ω : ℂ) * (s : ℂ) = ((ω * s : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [one_mul, sub_zero] at hnorm
    exact hnorm
  have hg_int : Integrable g volume := by
    refine (hfHat.norm.const_mul |t|).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hk_meas.aestronglyMeasurable.mul hfHat.aestronglyMeasurable).mul
        (Complex.measurable_exp.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp hΦ))).aestronglyMeasurable)
    · dsimp only [g]
      rw [Complex.norm_mul, Complex.norm_mul,
        show Complex.exp (I * (Φ ω : ℂ)) = Complex.exp ((Φ ω : ℂ) * I) by rw [mul_comm],
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (hk_bound ω) (norm_nonneg _)
  have hg_neg (ω : ℝ) : g (-ω) = star (g ω) := by
    dsimp only [g]
    rw [fourierDriftKernel_neg, hHerm ω, hΦ_odd ω]
    simp only [Complex.star_def]
    rw [map_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, show I * -(Φ ω : ℂ) = -I * (Φ ω : ℂ) by ring]
  have him_int : (∫ ω : ℝ, g ω).im = 0 := by
    have h1 : (∫ ω : ℝ, g ω).im = ∫ ω : ℝ, (g ω).im :=
      (Complex.imCLM.integral_comp_comm hg_int).symm
    have h2 : (∫ ω : ℝ, (g ω).im) = -(∫ ω : ℝ, (g ω).im) := by
      calc
        ∫ ω : ℝ, (g ω).im = ∫ ω : ℝ, (g (-ω)).im :=
          (MeasureTheory.integral_neg_eq_self (fun ω : ℝ ↦ (g ω).im) volume).symm
        _ = ∫ ω : ℝ, -(g ω).im := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [hg_neg ω, Complex.star_def, Complex.conj_im]
        _ = -(∫ ω : ℝ, (g ω).im) := integral_neg _
    linarith
  rw [fourierDeterministicDrift,
    show (γ : ℂ) / (2 * Real.pi : ℂ) = ((γ / (2 * Real.pi) : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat],
    Complex.im_ofReal_mul]
  change (γ / (2 * Real.pi)) * (∫ ω : ℝ, g ω).im = 0
  rw [him_int, mul_zero]

/-- Almost-everywhere agreement of `fourierDriftKernel t` with `(e^{i\omega t} - 1) / (i\omega)`
with respect to Lebesgue measure on $\mathbb{R}$, yielding the exact integral formula for Eq. (19)
(`main.tex:251`). -/
theorem charFun_fourierSingleBallLaw (D γ : ℝ) {fHat : ℝ → ℂ} {Φ : ℝ → ℝ} (t k : ℝ)
    (hDt : 0 ≤ 2 * D * t)
    (hreal : (fourierDeterministicDrift γ fHat Φ t).im = 0) :
    charFun
      (gaussianReal (fourierDeterministicDrift γ fHat Φ t).re (Real.toNNReal (2 * D * t))) k =
      Complex.exp (I * (k : ℂ) * (γ : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ ω : ℝ, ((Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1) / (I * (ω : ℂ))) *
            fHat ω * Complex.exp (I * (Φ ω : ℂ))) -
        (D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ hDt]
  have hre : ((fourierDeterministicDrift γ fHat Φ t).re : ℂ) =
      fourierDeterministicDrift γ fHat Φ t := by
    apply Complex.ext
    · simp
    · simp [hreal]
  have hae : (fun ω : ℝ ↦ fourierDriftKernel t ω * fHat ω * Complex.exp (I * (Φ ω : ℂ))) =ᵐ[volume]
      fun ω : ℝ ↦ ((Complex.exp (I * (ω : ℂ) * (t : ℂ)) - 1) / (I * (ω : ℂ))) *
        fHat ω * Complex.exp (I * (Φ ω : ℂ)) := by
    have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume :=
      compl_mem_ae_iff.mpr Real.volume_singleton
    filter_upwards [h0] with ω (hω : ω ≠ 0)
    rw [fourierDriftKernel_eq_div t hω]
  rw [hre]
  unfold fourierDeterministicDrift
  rw [integral_congr_ae hae]
  push_cast
  congr 1
  ring

/-- Complex $M$-pair discrete quadrature approximation to the non-periodic deterministic drift
$\frac{\gamma}{2\pi} \sum_{j=1}^M w_j \bigl(K(t, \omega_j)\widetilde{f}(\omega_j)e^{i\Phi_j}
+ K(t, -\omega_j)\widetilde{f}(-\omega_j)e^{-i\Phi_j}\bigr)$ (Eqs. (19)–(20)). -/
noncomputable def fourierQuadratureDriftComplex (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ)
    (M : ℕ) (Φ : Finset.Icc 1 M → ℝ) : ℂ :=
  (γ / (2 * Real.pi : ℂ)) *
    ∑ j : Finset.Icc 1 M, (w j.1 : ℂ) *
      (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) +
        fourierDriftKernel t (-ω j.1) * fHat (-ω j.1) * Complex.exp (-I * (Φ j : ℂ)))

/-- Unfolds `fourierQuadratureDriftComplex`. -/
theorem fourierQuadratureDriftComplex_def (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ)
    (M : ℕ) (Φ : Finset.Icc 1 M → ℝ) :
    fourierQuadratureDriftComplex γ fHat ω w t M Φ =
      (γ / (2 * Real.pi : ℂ)) *
        ∑ j : Finset.Icc 1 M, (w j.1 : ℂ) *
          (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) +
            fourierDriftKernel t (-ω j.1) * fHat (-ω j.1) * Complex.exp (-I * (Φ j : ℂ))) := rfl

private lemma fourierDriftTerm_neg (fHat : ℝ → ℂ) (t ω φ : ℝ)
    (hHerm : ∀ u : ℝ, fHat (-u) = star (fHat u)) :
    fourierDriftKernel t (-ω) * fHat (-ω) * Complex.exp (-I * (φ : ℂ)) =
      star (fourierDriftKernel t ω * fHat ω * Complex.exp (I * (φ : ℂ))) := by
  rw [fourierDriftKernel_neg, hHerm ω]
  simp only [Complex.star_def]
  rw [map_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Under Hermitian symmetry $\widetilde{f}(-\omega) = \overline{\widetilde{f}(\omega)}$, the
$M$-pair quadrature drift `fourierQuadratureDriftComplex` is real-valued. -/
theorem fourierQuadratureDriftComplex_im_eq_zero (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ)
    (t : ℝ) (M : ℕ) (Φ : Finset.Icc 1 M → ℝ)
    (hHerm : ∀ u : ℝ, fHat (-u) = star (fHat u)) :
    (fourierQuadratureDriftComplex γ fHat ω w t M Φ).im = 0 := by
  rw [fourierQuadratureDriftComplex_def,
    show (γ : ℂ) / (2 * Real.pi : ℂ) = ((γ / (2 * Real.pi) : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat],
    Complex.im_ofReal_mul, Complex.im_sum]
  have hterm (j : Finset.Icc 1 M) :
      ((w j.1 : ℂ) *
        (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) +
          fourierDriftKernel t (-ω j.1) * fHat (-ω j.1) *
            Complex.exp (-I * (Φ j : ℂ)))).im = 0 := by
    rw [fourierDriftTerm_neg fHat t (ω j.1) (Φ j) hHerm, Complex.im_ofReal_mul, Complex.add_im,
      Complex.star_def, Complex.conj_im]
    ring
  rw [Finset.sum_eq_zero fun j _ ↦ hterm j, mul_zero]

/-- Real $M$-pair discrete quadrature drift `(fourierQuadratureDriftComplex γ fHat ω w t M Φ).re`.
-/
noncomputable def fourierQuadratureDrift (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ)
    (M : ℕ) (Φ : Finset.Icc 1 M → ℝ) : ℝ :=
  (fourierQuadratureDriftComplex γ fHat ω w t M Φ).re

/-- Unfolds `fourierQuadratureDrift`. -/
theorem fourierQuadratureDrift_def (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ)
    (M : ℕ) (Φ : Finset.Icc 1 M → ℝ) :
    fourierQuadratureDrift γ fHat ω w t M Φ =
      (fourierQuadratureDriftComplex γ fHat ω w t M Φ).re := rfl

/-- Under Hermitian symmetry $\widetilde{f}(-\omega) = \overline{\widetilde{f}(\omega)}$,
the real $M$-pair quadrature drift reduces to twice the real part of the positive-frequency sum.
-/
theorem fourierQuadratureDrift_eq_sum (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ)
    (M : ℕ) (Φ : Finset.Icc 1 M → ℝ) (hHerm : ∀ u : ℝ, fHat (-u) = star (fHat u)) :
    fourierQuadratureDrift γ fHat ω w t M Φ =
      ∑ j : Finset.Icc 1 M,
        2 * (((γ * w j.1 / (2 * Real.pi) : ℝ) : ℂ) * fourierDriftKernel t (ω j.1) *
          fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ))).re := by
  rw [fourierQuadratureDrift_def, fourierQuadratureDriftComplex_def,
    show (γ : ℂ) / (2 * Real.pi : ℂ) = ((γ / (2 * Real.pi) : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat],
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul :
      ((γ / (2 * Real.pi) : ℝ) : ℂ) *
        ((w j.1 : ℂ) *
          (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) +
            fourierDriftKernel t (-ω j.1) * fHat (-ω j.1) *
              Complex.exp (-I * (Φ j : ℂ)))) =
      ((γ * w j.1 / (2 * Real.pi) : ℝ) : ℂ) *
        (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) +
          star (fourierDriftKernel t (ω j.1) * fHat (ω j.1) *
            Complex.exp (I * (Φ j : ℂ)))) := by
    rw [fourierDriftTerm_neg fHat t (ω j.1) (Φ j) hHerm, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    ring
  rw [hmul, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re,
    show ((γ * w j.1 / (2 * Real.pi) : ℝ) : ℂ) * fourierDriftKernel t (ω j.1) *
        fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) =
      ((γ * w j.1 / (2 * Real.pi) : ℝ) : ℂ) *
        (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ))) by ring,
    Complex.re_ofReal_mul]
  ring

/-- Total horizontal displacement random variable $X(x, \Phi) = x + x_{\mathrm{quad}}(t; \Phi)$
coupling Gaussian diffusion with the $M$-pair non-periodic Fourier quadrature drift. -/
noncomputable def dynamicBoardFourierRV (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ)
    (M : ℕ) (p : ℝ × (Finset.Icc 1 M → ℝ)) : ℝ :=
  p.1 + fourierQuadratureDrift γ fHat ω w t M p.2

/-- Unfolds `dynamicBoardFourierRV`. -/
theorem dynamicBoardFourierRV_def (γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ) (t : ℝ) (M : ℕ)
    (p : ℝ × (Finset.Icc 1 M → ℝ)) :
    dynamicBoardFourierRV γ fHat ω w t M p =
      p.1 + fourierQuadratureDrift γ fHat ω w t M p.2 := rfl

/-- Random-phase characteristic function for non-periodic forcing (Eq. (20), `main.tex:258`):
pushing forward $\mathcal{N}(0, 2Dt) \otimes \mathrm{Unif}(-\pi, \pi]^M$ through the coupled
Gaussian-plus-quadrature displacement `dynamicBoardFourierRV` evaluates to
$e^{-D k^2 t} \prod_{j=1}^M J_0\bigl(k \frac{\lvert\gamma w_j\rvert}{\pi}
\lvert K(t, \omega_j)\rvert \lvert \widetilde{f}(\omega_j)\rvert\bigr)$ for any Hermitian
spectrum $\widetilde{f}(-\omega) = \overline{\widetilde{f}(\omega)}$ and $2 D t \ge 0$. -/
theorem fourierRandomPhaseAvg_eq_prod_besselJ0 (D γ : ℝ) (fHat : ℝ → ℂ) (ω w : ℕ → ℝ)
    (t k : ℝ) (M : ℕ) (hDt : 0 ≤ 2 * D * t)
    (hHerm : ∀ u : ℝ, fHat (-u) = star (fHat u)) :
    charFun ((dynamicBoardPeriodicMeasure D t M).map
        (dynamicBoardFourierRV γ fHat ω w t M)) k =
      Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
        ∏ j ∈ Finset.Icc 1 M,
          (Real.besselJ 0
            (k * (|γ * w j| / Real.pi) *
              ‖fourierDriftKernel t (ω j)‖ * ‖fHat (ω j)‖) : ℂ) := by
  have hmeas_mode (j : Finset.Icc 1 M) :
      Measurable fun Φ : Finset.Icc 1 M → ℝ ↦
        (w j.1 : ℂ) *
          (fourierDriftKernel t (ω j.1) * fHat (ω j.1) * Complex.exp (I * (Φ j : ℂ)) +
            fourierDriftKernel t (-ω j.1) * fHat (-ω j.1) *
              Complex.exp (-I * (Φ j : ℂ))) := by
    refine measurable_const.mul (Measurable.add ?_ ?_)
    · exact measurable_const.mul
        (Complex.measurable_exp.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply j))))
    · exact measurable_const.mul
        (Complex.measurable_exp.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply j))))
  have hm : Measurable (dynamicBoardFourierRV γ fHat ω w t M) := by
    unfold dynamicBoardFourierRV fourierQuadratureDrift fourierQuadratureDriftComplex
    refine measurable_fst.add ?_
    exact Complex.measurable_re.comp
      (measurable_const.mul
        ((Finset.measurable_fun_sum Finset.univ fun j _ ↦ hmeas_mode j).comp measurable_snd))
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    dynamicBoardPeriodicMeasure_def]
  have hsplit : (fun p : ℝ × (Finset.Icc 1 M → ℝ) ↦
      Complex.exp ((k : ℂ) * (dynamicBoardFourierRV γ fHat ω w t M p : ℂ) * I)) =
      fun p ↦ Complex.exp ((k : ℂ) * (p.1 : ℂ) * I) *
        Complex.exp (I * (k : ℂ) * (fourierQuadratureDrift γ fHat ω w t M p.2 : ℂ)) := by
    ext p
    rw [dynamicBoardFourierRV_def, Complex.ofReal_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hsplit,
    MeasureTheory.integral_prod_mul (μ := gaussianReal 0 (Real.toNNReal (2 * D * t)))
      (ν := periodicPhaseMeasure M)
      (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * I))
      (fun Φ : Finset.Icc 1 M → ℝ ↦
        Complex.exp (I * (k : ℂ) * (fourierQuadratureDrift γ fHat ω w t M Φ : ℂ))),
    ← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ hDt]
  refine congrArg₂ (· * ·) (by push_cast; congr 1; ring) ?_
  let c : Finset.Icc 1 M → ℂ := fun j ↦
    ((γ * w j.1 / (2 * Real.pi) : ℝ) : ℂ) * fourierDriftKernel t (ω j.1) * fHat (ω j.1)
  have hmode_re (j : Finset.Icc 1 M) (φ : ℝ) :
      2 * (c j * Complex.exp (I * (φ : ℂ))).re =
        2 * ‖c j‖ * Real.cos (φ - (-(c j).arg)) := by
    have hpol : c j * Complex.exp (I * (φ : ℂ)) =
        (‖c j‖ : ℂ) * Complex.exp (((φ + (c j).arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (c j)]
      rw [mul_assoc, ← Complex.exp_add,
        show ((c j).arg : ℂ) * I + I * (φ : ℂ) = ((φ + (c j).arg : ℝ) : ℂ) * I by
          push_cast; ring]
    rw [hpol, Complex.exp_mul_I, Complex.re_ofReal_mul, Complex.add_re,
      Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero,
      show φ - -(c j).arg = φ + (c j).arg by ring]
    ring
  have hnorm_c (j : Finset.Icc 1 M) :
      2 * k * ‖c j‖ =
        k * (|γ * w j.1| / Real.pi) * ‖fourierDriftKernel t (ω j.1)‖ * ‖fHat (ω j.1)‖ := by
    dsimp only [c]
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos Real.two_pi_pos,
      show |γ * w j.1| / (2 * Real.pi) = (|γ * w j.1| / Real.pi) / 2 by
        rw [div_div, mul_comm Real.pi 2]]
    ring
  have hprod :
      (fun Φ : Finset.Icc 1 M → ℝ ↦
        Complex.exp (I * (k : ℂ) * (fourierQuadratureDrift γ fHat ω w t M Φ : ℂ))) =
      fun Φ ↦ ∏ j : Finset.Icc 1 M,
        Complex.exp (I * (k : ℂ) * ((2 * (c j * Complex.exp (I * (Φ j : ℂ))).re : ℝ) : ℂ)) := by
    ext Φ
    rw [fourierQuadratureDrift_eq_sum γ fHat ω w t M Φ hHerm, Complex.ofReal_sum,
      Finset.mul_sum, Complex.exp_sum]
  rw [periodicPhaseMeasure_def, hprod,
    integral_fintype_prod_eq_prod (fun (j : Finset.Icc 1 M) (φ : ℝ) ↦
      Complex.exp (I * (k : ℂ) * ((2 * (c j * Complex.exp (I * (φ : ℂ))).re : ℝ) : ℂ)))]
  have hmode (j : Finset.Icc 1 M) :
      (∫ φ : ℝ,
        Complex.exp (I * (k : ℂ) * ((2 * (c j * Complex.exp (I * (φ : ℂ))).re : ℝ) : ℂ))
        ∂uniformPhaseMeasure) =
      (Real.besselJ 0
        (k * (|γ * w j.1| / Real.pi) *
          ‖fourierDriftKernel t (ω j.1)‖ * ‖fHat (ω j.1)‖) : ℂ) := by
    have hcongr :
        (∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (I * (k : ℂ) * ((2 * (c j * Complex.exp (I * (φ : ℂ))).re : ℝ) : ℂ))) =
        ∫ φ in (-Real.pi)..Real.pi,
          Complex.exp (I * ((2 * k * ‖c j‖ : ℝ) : ℂ) * (Real.cos (φ - (-(c j).arg)) : ℂ)) := by
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [hmode_re j φ]
      congr 1
      push_cast
      ring
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [integral_complex_uniformPhaseMeasure, hcongr, integral_exp_I_mul_cos_sub_neg_pi_to_pi,
      hnorm_c j, ← mul_assoc, one_div_mul_cancel hpi, one_mul]
  simp_rw [hmode]
  exact Finset.prod_coe_sort (Finset.Icc 1 M) fun j ↦
    (Real.besselJ 0
      (k * (|γ * w j| / Real.pi) * ‖fourierDriftKernel t (ω j)‖ * ‖fHat (ω j)‖) : ℂ)

/-- Nonzero-frequency evaluation of the random-phase characteristic function for discretized
non-periodic Fourier forcing (`main.tex:258`, Eq. (20)): when $\omega_j \ne 0$ for all
$1 \le j \le M$, each kernel norm evaluates to $2 \lvert \sin(\omega_j t / 2)\rvert /
\lvert \omega_j\rvert$. -/
theorem fourierRandomPhaseAvg_eq_prod_besselJ0_of_ne_zero (D γ : ℝ) (fHat : ℝ → ℂ)
    (ω w : ℕ → ℝ) (t k : ℝ) (M : ℕ) (hDt : 0 ≤ 2 * D * t)
    (hHerm : ∀ u : ℝ, fHat (-u) = star (fHat u))
    (hω : ∀ j ∈ Finset.Icc 1 M, ω j ≠ 0) :
    charFun ((dynamicBoardPeriodicMeasure D t M).map
        (dynamicBoardFourierRV γ fHat ω w t M)) k =
      Complex.exp (-(D : ℂ) * (k : ℂ) ^ 2 * (t : ℂ)) *
        ∏ j ∈ Finset.Icc 1 M,
          (Real.besselJ 0
            (k * (|γ * w j| / Real.pi) *
              (2 * |Real.sin (ω j * t / 2)| / |ω j|) * ‖fHat (ω j)‖) : ℂ) := by
  rw [fourierRandomPhaseAvg_eq_prod_besselJ0 D γ fHat ω w t k M hDt hHerm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [norm_fourierDriftKernel_of_ne_zero t (hω j hj)]

example :
    charFun ((dynamicBoardPeriodicMeasure 1 1 2).map
        (dynamicBoardFourierRV 1 (fun u : ℝ ↦ ((1 + u ^ 2 : ℝ)⁻¹ : ℂ))
          (fun n : ℕ ↦ (n : ℝ)) (fun _ : ℕ ↦ (1 : ℝ)) 1 2)) 1 =
      Complex.exp (-(1 : ℂ) * (1 : ℂ) ^ 2 * (1 : ℂ)) *
        ∏ j ∈ Finset.Icc (1 : ℕ) 2,
          (Real.besselJ 0
            (1 * (|(1 : ℝ) * 1| / Real.pi) * ‖fourierDriftKernel 1 (j : ℝ)‖ *
              ‖((1 + (j : ℝ) ^ 2 : ℝ)⁻¹ : ℂ)‖) : ℂ) :=
  fourierRandomPhaseAvg_eq_prod_besselJ0 1 1
    (fun u : ℝ ↦ ((1 + u ^ 2 : ℝ)⁻¹ : ℂ)) (fun n : ℕ ↦ (n : ℝ)) (fun _ : ℕ ↦ (1 : ℝ))
    1 1 2 (by norm_num) (fun u ↦ by simp)

end Papers.arxiv_2404_19478
