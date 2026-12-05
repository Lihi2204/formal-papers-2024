module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samardhi Yadav, Vishal Vaibhav,
   "Transparent boundary condition and its high frequency approximation for the Schr\"odinger
   equation on a rectangular computational domain", arXiv:2405.16291 (v1),
   https://arxiv.org/abs/2405.16291v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16291.BoundaryConditions
public import Papers.arxiv_2405_16291.ExactSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Padé DtN Boundary Operators and Auxiliary 1D Schrödinger Propagation

Formalizes the Section 2.3 Padé Dirichlet-to-Neumann (DtN) boundary operators, Laplace exponential
mode response, transpose storage reduction via `padeCornerPsi12`, 1D free Schrödinger propagation
for the two-time exponential-convolution auxiliary fields, and non-separable chirped-Gaussian
witnesses for Samardhi Yadav and Vishal Vaibhav, *"Transparent boundary condition and its high
frequency approximation for the Schrödinger equation on a rectangular computational domain"*
(`arXiv:2405.16291v1`), under standard Lean axioms.

## Main declarations

* `padeHalfDerivApprox1`, `padeHalfDerivApprox2`, `padeHalfDerivApprox1_exp`,
  `padeHalfDerivApprox2_exp`: Padé time-domain half-derivative approximations and their exact
  Laplace exponential responses reproducing $R_K^{(1/2)}(z)$ plus decaying pole transients.
* `padeInteriorDtNOp1`, `padeInteriorDtNOp2`, `padeAuxDtNOp1`, `padeAuxDtNOp2`,
  `padeAuxDtNOp2_eq_using_psi12`: Section 2.3 interior and endpoint Padé DtN residuals and corner
  transpose storage reduction (`\eqref{eq:dtn-using-psi}`).
* `schrodingerOp1D_padeAuxIntegral1`, `schrodingerOp1D_padeAuxIntegral2`: proof that
  exponential-convolution auxiliary fields $\varphi_{k,a_1}$ and $\varphi_{k,a_2}$ preserve the
  1D free Schrödinger equation (`\eqref{eq:ivp-pade-auxi}`).
* `schrodingerOp1D_padeAuxIntegral1_chirpedGaussian1D`,
  `schrodingerOp1D_padeAuxIntegral2_chirpedGaussian1D`: non-separable two-time chirped-Gaussian
  non-vacuity witnesses.

## Source correspondence

* `fse2d_sq_lb_v1.tex`, Section 2.3, Equations `(33)`–`(44)`
  (lines 675–796).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace Papers.arxiv_2405_16291

/-! ### 1. Padé DtN Maps and Laplace Mode Responses -/

/-- Padé time-domain approximation $b_0 \varphi(\tau_1, \tau_2) - \sum_{k=1}^K b_k
\int_0^{\tau_1} e^{-\eta_k^2(\tau_1 - s_1)} \varphi(s_1, \tau_2)\,\mathrm{d}s_1$ to the
first-time half-derivative $\partial_{\tau_1}^{1/2} \varphi(\tau_1, \tau_2)$. -/
noncomputable def padeHalfDerivApprox1 (K : ℕ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) : ℂ :=
  (padeB0 K : ℂ) * φ τ1 τ2 -
    ∑ k : Fin K, (padeBk K k : ℂ) * padeAuxIntegral1 (padeEta K k) φ τ1 τ2

/-- Explicit unfolding of `padeHalfDerivApprox1`. -/
lemma padeHalfDerivApprox1_def (K : ℕ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) :
    padeHalfDerivApprox1 K φ τ1 τ2 =
      (padeB0 K : ℂ) * φ τ1 τ2 -
        ∑ k : Fin K, (padeBk K k : ℂ) * padeAuxIntegral1 (padeEta K k) φ τ1 τ2 := rfl

/-- Padé time-domain approximation $b_0 \varphi(\tau_1, \tau_2) - \sum_{k=1}^K b_k
\int_0^{\tau_2} e^{-\eta_k^2(\tau_2 - s_2)} \varphi(\tau_1, s_2)\,\mathrm{d}s_2$ to the
second-time half-derivative $\partial_{\tau_2}^{1/2} \varphi(\tau_1, \tau_2)$. -/
noncomputable def padeHalfDerivApprox2 (K : ℕ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) : ℂ :=
  (padeB0 K : ℂ) * φ τ1 τ2 -
    ∑ k : Fin K, (padeBk K k : ℂ) * padeAuxIntegral2 (padeEta K k) φ τ1 τ2

/-- Explicit unfolding of `padeHalfDerivApprox2`. -/
lemma padeHalfDerivApprox2_def (K : ℕ) (φ : ℝ → ℝ → ℂ) (τ1 τ2 : ℝ) :
    padeHalfDerivApprox2 K φ τ1 τ2 =
      (padeB0 K : ℂ) * φ τ1 τ2 -
        ∑ k : Fin K, (padeBk K k : ℂ) * padeAuxIntegral2 (padeEta K k) φ τ1 τ2 := rfl

/-- Exact Laplace-mode response of `padeHalfDerivApprox1`: on an exponential mode
$\varphi(s_1, s_2) = e^{z s_1} c(s_2)$ avoiding the poles $-\eta_k^2$, the time-domain Padé
half-derivative operator reproduces the frequency symbol $R_K^{(1/2)}(z) e^{z \tau_1} c(\tau_2)$
plus the decaying pole transients $\sum_{k=1}^K \frac{b_k}{z + \eta_k^2} e^{-\eta_k^2 \tau_1}
c(\tau_2)$. -/
theorem padeHalfDerivApprox1_exp {K : ℕ} {z : ℂ} (c : ℝ → ℂ) (τ1 τ2 : ℝ)
    (hz : ∀ k : Fin K, z + (padeEta K k : ℂ) ^ 2 ≠ 0) :
    padeHalfDerivApprox1 K (fun s1 s2 ↦ Complex.exp (z * (s1 : ℂ)) * c s2) τ1 τ2 =
      padeSqrtApprox K z * (Complex.exp (z * (τ1 : ℂ)) * c τ2) +
        (∑ k : Fin K,
          ((padeBk K k : ℂ) / (z + (padeEta K k : ℂ) ^ 2)) *
            Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ))) * c τ2 := by
  have hconv : ∀ k : Fin K,
      padeAuxIntegral1 (padeEta K k) (fun s1 s2 ↦ Complex.exp (z * (s1 : ℂ)) * c s2) τ1 τ2 =
        ((Complex.exp (z * (τ1 : ℂ)) -
          Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ))) /
            (z + (padeEta K k : ℂ) ^ 2)) * c τ2 := by
    intro k
    set α : ℂ := z + (padeEta K k : ℂ) ^ 2
    have hα : α ≠ 0 := hz k
    rw [padeAuxIntegral1_def]
    have hint_eq : (fun s1 : ℝ ↦
        Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * ((τ1 : ℂ) - (s1 : ℂ))) *
          (Complex.exp (z * (s1 : ℂ)) * c τ2)) =
        fun s1 : ℝ ↦
          (Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ)) * c τ2) *
            Complex.exp (α * (s1 : ℂ)) := by
      ext s1
      have hexp : Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * ((τ1 : ℂ) - (s1 : ℂ))) *
          Complex.exp (z * (s1 : ℂ)) =
          Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ)) *
            Complex.exp (α * (s1 : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [α]
        push_cast
        ring
      calc Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * ((τ1 : ℂ) - (s1 : ℂ))) *
              (Complex.exp (z * (s1 : ℂ)) * c τ2)
          = (Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * ((τ1 : ℂ) - (s1 : ℂ))) *
              Complex.exp (z * (s1 : ℂ))) * c τ2 := by ring
        _ = (Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ)) * c τ2) *
              Complex.exp (α * (s1 : ℂ)) := by rw [hexp]; ring
    rw [intervalIntegral.integral_congr fun s1 _ ↦ congr_fun hint_eq s1,
      intervalIntegral.integral_const_mul]
    have hprim : ∀ s1 ∈ uIcc (0 : ℝ) τ1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) / α)
          (Complex.exp (α * (s1 : ℂ))) s1 := by
      intro s1 _
      have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α s1 := by
        simpa [mul_one] using ((hasDerivAt_id s1).ofReal_comp).const_mul α
      exact (hlin.cexp.div_const α).congr_deriv (by field_simp [hα])
    have hint_cont : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) volume 0 τ1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (α * (s : ℂ))).intervalIntegrable 0 τ1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_cont]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hcomb : Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ)) *
        Complex.exp (α * (τ1 : ℂ)) = Complex.exp (z * (τ1 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [α]
      push_cast
      ring
    calc (Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ)) * c τ2) *
            (Complex.exp (α * (τ1 : ℂ)) / α - 1 / α)
        = ((Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ)) *
            Complex.exp (α * (τ1 : ℂ)) -
            Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ))) / α) * c τ2 := by
          field_simp [hα]
      _ = ((Complex.exp (z * (τ1 : ℂ)) -
            Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ))) / α) * c τ2 := by
          rw [hcomb]
  rw [padeHalfDerivApprox1_def, padeSqrtApprox_def]
  simp_rw [hconv]
  rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
  have hsplit : ∑ k : Fin K, (padeBk K k : ℂ) *
      (((Complex.exp (z * (τ1 : ℂ)) -
        Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ))) /
          (z + (padeEta K k : ℂ) ^ 2)) * c τ2) =
      (∑ k : Fin K, ((padeBk K k : ℂ) / (z + (padeEta K k : ℂ) ^ 2)) *
        (Complex.exp (z * (τ1 : ℂ)) * c τ2)) -
      ∑ k : Fin K, (((padeBk K k : ℂ) / (z + (padeEta K k : ℂ) ^ 2)) *
        Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ1 : ℂ))) * c τ2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsplit]
  ring

/-- Symmetric Laplace-mode response of `padeHalfDerivApprox2` on
$\varphi(s_1, s_2) = c(s_1) e^{z s_2}$. -/
theorem padeHalfDerivApprox2_exp {K : ℕ} {z : ℂ} (c : ℝ → ℂ) (τ1 τ2 : ℝ)
    (hz : ∀ k : Fin K, z + (padeEta K k : ℂ) ^ 2 ≠ 0) :
    padeHalfDerivApprox2 K (fun s1 s2 ↦ c s1 * Complex.exp (z * (s2 : ℂ))) τ1 τ2 =
      padeSqrtApprox K z * (c τ1 * Complex.exp (z * (τ2 : ℂ))) +
        c τ1 * ∑ k : Fin K,
          ((padeBk K k : ℂ) / (z + (padeEta K k : ℂ) ^ 2)) *
            Complex.exp (-((padeEta K k ^ 2 : ℝ) : ℂ) * (τ2 : ℂ)) := by
  have h1 : padeHalfDerivApprox2 K (fun s1 s2 ↦ c s1 * Complex.exp (z * (s2 : ℂ))) τ1 τ2 =
      padeHalfDerivApprox1 K (fun s2 s1 ↦ Complex.exp (z * (s2 : ℂ)) * c s1) τ2 τ1 := by
    simp only [padeHalfDerivApprox2_def, padeHalfDerivApprox1_def, padeAuxIntegral2_def,
      padeAuxIntegral1_def]
    ring_nf
  rw [h1, padeHalfDerivApprox1_exp c τ2 τ1 hz]
  ring

/-- Interior Padé Dirichlet-to-Neumann residual along horizontal normal segments
$\Gamma_r \cup \Gamma_l$:
$$\sigma_1 \partial_{x_1} u(\mathbf{x}, t) + e^{-i\pi/4} \left[ b_0 u(\mathbf{x}, t) -
\sum_{k=1}^K b_k \varphi_{k,a_1}(x_2, t, t) \right]$$
(`σ1 = 1` on $\Gamma_r$, `σ1 = -1` on $\Gamma_l$). -/
noncomputable def padeInteriorDtNOp1 (K : ℕ) (σ1 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  RectDomain.normalDerivX1 σ1 u x t +
    phaseNegPiFour * ((padeB0 K : ℂ) * u x t -
      ∑ k : Fin K, (padeBk K k : ℂ) *
        padeAuxIntegral1 (padeEta K k) (fun s1 s2 ↦ φ x.1 x.2 s1 s2) t t)

/-- Explicit unfolding of `padeInteriorDtNOp1`. -/
lemma padeInteriorDtNOp1_def (K : ℕ) (σ1 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    padeInteriorDtNOp1 K σ1 u φ x t =
      RectDomain.normalDerivX1 σ1 u x t +
        phaseNegPiFour * ((padeB0 K : ℂ) * u x t -
          ∑ k : Fin K, (padeBk K k : ℂ) *
            padeAuxIntegral1 (padeEta K k) (fun s1 s2 ↦ φ x.1 x.2 s1 s2) t t) := rfl

/-- Interior Padé Dirichlet-to-Neumann residual along vertical normal segments
$\Gamma_t \cup \Gamma_b$:
$$\sigma_2 \partial_{x_2} u(\mathbf{x}, t) + e^{-i\pi/4} \left[ b_0 u(\mathbf{x}, t) -
\sum_{k=1}^K b_k \varphi_{k,a_2}(x_1, t, t) \right]$$
(`σ2 = 1` on $\Gamma_t$, `σ2 = -1` on $\Gamma_b$). -/
noncomputable def padeInteriorDtNOp2 (K : ℕ) (σ2 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) : ℂ :=
  RectDomain.normalDerivX2 σ2 u x t +
    phaseNegPiFour * ((padeB0 K : ℂ) * u x t -
      ∑ k : Fin K, (padeBk K k : ℂ) *
        padeAuxIntegral2 (padeEta K k) (fun s1 s2 ↦ φ x.1 x.2 s1 s2) t t)

/-- Explicit unfolding of `padeInteriorDtNOp2`. -/
lemma padeInteriorDtNOp2_def (K : ℕ) (σ2 : ℝ) (u : (ℝ × ℝ) → ℝ → ℂ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℂ) (x : ℝ × ℝ) (t : ℝ) :
    padeInteriorDtNOp2 K σ2 u φ x t =
      RectDomain.normalDerivX2 σ2 u x t +
        phaseNegPiFour * ((padeB0 K : ℂ) * u x t -
          ∑ k : Fin K, (padeBk K k : ℂ) *
            padeAuxIntegral2 (padeEta K k) (fun s1 s2 ↦ φ x.1 x.2 s1 s2) t t) := rfl

/-- Diagonal agreement of `padeInteriorDtNOp1` with `padeHalfDerivApprox1` whenever
$\varphi(x_1, x_2, t, t) = u((x_1, x_2), t)$. -/
theorem padeInteriorDtNOp1_eq_halfDerivApprox1 {K : ℕ} {σ1 : ℝ} {u : (ℝ × ℝ) → ℝ → ℂ}
    {φ : ℝ → ℝ → ℝ → ℝ → ℂ} {x : ℝ × ℝ} {t : ℝ} (hdiag : φ x.1 x.2 t t = u x t) :
    padeInteriorDtNOp1 K σ1 u φ x t =
      RectDomain.normalDerivX1 σ1 u x t +
        phaseNegPiFour * padeHalfDerivApprox1 K (fun s1 s2 ↦ φ x.1 x.2 s1 s2) t t := by
  rw [padeInteriorDtNOp1_def, padeHalfDerivApprox1_def, hdiag]

/-- Diagonal agreement of `padeInteriorDtNOp2` with `padeHalfDerivApprox2` whenever
$\varphi(x_1, x_2, t, t) = u((x_1, x_2), t)$. -/
theorem padeInteriorDtNOp2_eq_halfDerivApprox2 {K : ℕ} {σ2 : ℝ} {u : (ℝ × ℝ) → ℝ → ℂ}
    {φ : ℝ → ℝ → ℝ → ℝ → ℂ} {x : ℝ × ℝ} {t : ℝ} (hdiag : φ x.1 x.2 t t = u x t) :
    padeInteriorDtNOp2 K σ2 u φ x t =
      RectDomain.normalDerivX2 σ2 u x t +
        phaseNegPiFour * padeHalfDerivApprox2 K (fun s1 s2 ↦ φ x.1 x.2 s1 s2) t t := by
  rw [padeInteriorDtNOp2_def, padeHalfDerivApprox2_def, hdiag]

/-- Endpoint Padé DtN residual for the first-time auxiliary field $\varphi_{k,a_1}$ at
$x_2 = x_{a_2}$ expressed via the corner double-auxiliary fields $\psi_{k,k',a_1,a_2}$
(`padeCornerPsi12`):
$$\sigma_2 \partial_{x_2}\varphi_{k,a_1}(x_{a_2}, \tau_1, \tau_2) + e^{-i\pi/4}\left[
b_0 \varphi_{k,a_1}(x_{a_2}, \tau_1, \tau_2) - \sum_{k'=1}^K b_{k'}
\psi_{k,k',a_1,a_2}(\tau_1, \tau_2)\right].$$ -/
noncomputable def padeAuxDtNOp1 (K : ℕ) (σ2 : ℝ) (φa1 : ℝ → ℝ → ℝ → ℂ)
    (k : Fin K) (x2 τ1 τ2 : ℝ) : ℂ :=
  (σ2 : ℂ) *
      deriv (fun y2 ↦ padeAuxIntegral1 (padeEta K k) (fun s1 r2 ↦ φa1 y2 s1 r2) τ1 τ2) x2 +
    phaseNegPiFour *
      ((padeB0 K : ℂ) * padeAuxIntegral1 (padeEta K k) (fun s1 r2 ↦ φa1 x2 s1 r2) τ1 τ2 -
        ∑ k' : Fin K, (padeBk K k' : ℂ) *
          padeCornerPsi12 (padeEta K k) (padeEta K k') (fun s1 r2 ↦ φa1 x2 s1 r2) τ1 τ2)

/-- Explicit unfolding of `padeAuxDtNOp1`. -/
lemma padeAuxDtNOp1_def (K : ℕ) (σ2 : ℝ) (φa1 : ℝ → ℝ → ℝ → ℂ)
    (k : Fin K) (x2 τ1 τ2 : ℝ) :
    padeAuxDtNOp1 K σ2 φa1 k x2 τ1 τ2 =
      (σ2 : ℂ) *
        deriv (fun y2 ↦ padeAuxIntegral1 (padeEta K k) (fun s1 r2 ↦ φa1 y2 s1 r2) τ1 τ2) x2 +
      phaseNegPiFour *
        ((padeB0 K : ℂ) * padeAuxIntegral1 (padeEta K k) (fun s1 r2 ↦ φa1 x2 s1 r2) τ1 τ2 -
          ∑ k' : Fin K, (padeBk K k' : ℂ) *
            padeCornerPsi12 (padeEta K k) (padeEta K k') (fun s1 r2 ↦ φa1 x2 s1 r2) τ1 τ2) := rfl

/-- Endpoint Padé DtN residual for the second-time auxiliary field $\varphi_{k,a_2}$ at
$x_1 = x_{a_1}$ expressed via the corner double-auxiliary fields $\psi_{k,k',a_2,a_1}$
(`padeCornerPsi21`):
$$\sigma_1 \partial_{x_1}\varphi_{k,a_2}(x_{a_1}, \tau_1, \tau_2) + e^{-i\pi/4}\left[
b_0 \varphi_{k,a_2}(x_{a_1}, \tau_1, \tau_2) - \sum_{k'=1}^K b_{k'}
\psi_{k,k',a_2,a_1}(\tau_1, \tau_2)\right].$$ -/
noncomputable def padeAuxDtNOp2 (K : ℕ) (σ1 : ℝ) (φa2 : ℝ → ℝ → ℝ → ℂ)
    (k : Fin K) (x1 τ1 τ2 : ℝ) : ℂ :=
  (σ1 : ℂ) *
      deriv (fun y1 ↦ padeAuxIntegral2 (padeEta K k) (fun r1 s2 ↦ φa2 y1 r1 s2) τ1 τ2) x1 +
    phaseNegPiFour *
      ((padeB0 K : ℂ) * padeAuxIntegral2 (padeEta K k) (fun r1 s2 ↦ φa2 x1 r1 s2) τ1 τ2 -
        ∑ k' : Fin K, (padeBk K k' : ℂ) *
          padeCornerPsi21 (padeEta K k) (padeEta K k') (fun r1 s2 ↦ φa2 x1 r1 s2) τ1 τ2)

/-- Explicit unfolding of `padeAuxDtNOp2`. -/
lemma padeAuxDtNOp2_def (K : ℕ) (σ1 : ℝ) (φa2 : ℝ → ℝ → ℝ → ℂ)
    (k : Fin K) (x1 τ1 τ2 : ℝ) :
    padeAuxDtNOp2 K σ1 φa2 k x1 τ1 τ2 =
      (σ1 : ℂ) *
        deriv (fun y1 ↦ padeAuxIntegral2 (padeEta K k) (fun r1 s2 ↦ φa2 y1 r1 s2) τ1 τ2) x1 +
      phaseNegPiFour *
        ((padeB0 K : ℂ) * padeAuxIntegral2 (padeEta K k) (fun r1 s2 ↦ φa2 x1 r1 s2) τ1 τ2 -
          ∑ k' : Fin K, (padeBk K k' : ℂ) *
            padeCornerPsi21 (padeEta K k) (padeEta K k') (fun r1 s2 ↦ φa2 x1 r1 s2) τ1 τ2) := rfl

/-- **Transpose storage reduction of `padeAuxDtNOp2`**: when the corner trace
$(s_1, s_2) \mapsto \varphi_{a_2}(x_1, s_1, s_2)$ is jointly continuous, every occurrence of
$\psi_{k,k',a_2,a_1} = \mathrm{padeCornerPsi21}\ \eta_k\ \eta_{k'}$ in `padeAuxDtNOp2` equals
the transposed entry $\psi_{k',k,a_1,a_2} = \mathrm{padeCornerPsi12}\ \eta_{k'}\ \eta_k$,
eliminating the second $K \times K$ corner array. -/
theorem padeAuxDtNOp2_eq_using_psi12 (K : ℕ) (σ1 : ℝ) {φa2 : ℝ → ℝ → ℝ → ℂ}
    (k : Fin K) (x1 τ1 τ2 : ℝ)
    (hcont : Continuous (Function.uncurry fun r1 s2 ↦ φa2 x1 r1 s2)) :
    padeAuxDtNOp2 K σ1 φa2 k x1 τ1 τ2 =
      (σ1 : ℂ) *
        deriv (fun y1 ↦ padeAuxIntegral2 (padeEta K k) (fun r1 s2 ↦ φa2 y1 r1 s2) τ1 τ2) x1 +
      phaseNegPiFour *
        ((padeB0 K : ℂ) * padeAuxIntegral2 (padeEta K k) (fun r1 s2 ↦ φa2 x1 r1 s2) τ1 τ2 -
          ∑ k' : Fin K, (padeBk K k' : ℂ) *
            padeCornerPsi12 (padeEta K k') (padeEta K k) (fun r1 s2 ↦ φa2 x1 r1 s2) τ1 τ2) := by
  rw [padeAuxDtNOp2_def]
  congr 3
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [padeCornerPsi_transpose_eq (padeEta K k') (padeEta K k) hcont τ1 τ2]

/-! ### 2. Auxiliary 1D Schrödinger Propagation for Exponential Convolutions -/

/-- Local Leibniz differentiation under an `intervalIntegral` via
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` on a compact neighborhood
`Metric.closedBall x₀ δ`. -/
private lemma hasDerivAt_param_intervalIntegral {g g' : ℝ → ℝ → ℂ} {a b x₀ δ : ℝ}
    (hδ : 0 < δ)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Metric.closedBall x₀ δ ×ˢ uIcc a b))
    (hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Metric.closedBall x₀ δ ×ˢ uIcc a b))
    (hg_deriv : ∀ s ∈ uIcc a b, ∀ x ∈ Metric.closedBall x₀ δ,
      HasDerivAt (fun y ↦ g y s) (g' x s) x) :
    HasDerivAt (fun x ↦ ∫ s in a..b, g x s) (∫ s in a..b, g' x₀ s) x₀ := by
  have hs_nhds : Metric.closedBall x₀ δ ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hδ
  have hK_compact : IsCompact (Metric.closedBall x₀ δ ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ δ).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hg'_cont
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ δ := Metric.mem_closedBall_self hδ.le
  have hg_slice : ∀ x ∈ Metric.closedBall x₀ δ, ContinuousOn (g x) (uIcc a b) := by
    intro x hx
    exact hg_cont.comp (Continuous.continuousOn (Continuous.prodMk continuous_const continuous_id))
      fun s hs ↦ ⟨hx, hs⟩
  have hg'_slice : ContinuousOn (g' x₀) (uIcc a b) :=
    hg'_cont.comp (Continuous.continuousOn (Continuous.prodMk continuous_const continuous_id))
      fun s hs ↦ ⟨hx₀_mem, hs⟩
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (g x) (volume.restrict (Ι a b)) := by
    filter_upwards [hs_nhds] with x hx
    exact ((hg_slice x hx).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (g x₀) volume a b :=
    (hg_slice x₀ hx₀_mem).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (g' x₀) (volume.restrict (Ι a b)) :=
    (hg'_slice.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ s ∂volume, s ∈ Ι a b → ∀ x ∈ Metric.closedBall x₀ δ, ‖g' x s‖ ≤ M :=
    Filter.Eventually.of_forall fun s hs x hx ↦ hM (x, s) ⟨hx, uIoc_subset_uIcc hs⟩
  have h_diff : ∀ᵐ s ∂volume, s ∈ Ι a b → ∀ x ∈ Metric.closedBall x₀ δ,
      HasDerivAt (fun y ↦ g y s) (g' x s) x :=
    Filter.Eventually.of_forall fun s hs x hx ↦ hg_deriv s (uIoc_subset_uIcc hs) x hx
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

/-- **Auxiliary 1D Schrödinger propagation along horizontal-normal segments**:
if a two-time boundary field $\varphi(x_2, s_1, t_2)$ satisfies the 1D free Schrödinger equation
$[i \partial_{\tau_2} + \partial_{x_2}^2]\varphi(x_2, s_1, \tau_2) = 0$ for all
$s_1 \in \mathrm{uIcc}\ 0\ \tau_1$ together with local $C^1_{\tau_2}$ and $C^2_{x_2}$ regularity
on $\overline{B}(x_2, \delta)$ and $\overline{B}(\tau_2, \delta)$ across
$s_1 \in \mathrm{uIcc}\ 0\ \tau_1$, then the exponential-convolution Padé auxiliary field
$\varphi_{k,a_1}(x_2, \tau_1, \tau_2) = \int_0^{\tau_1} e^{-\eta^2(\tau_1 - s_1)}
\varphi(x_2, s_1, \tau_2)\,\mathrm{d}s_1$ also satisfies
$[i \partial_{\tau_2} + \partial_{x_2}^2]\varphi_{k,a_1}(x_2, \tau_1, \tau_2) = 0$. -/
theorem schrodingerOp1D_padeAuxIntegral1 (η : ℝ) {φ : ℝ → ℝ → ℝ → ℂ} (x2 τ1 τ2 : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hφ_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ x2 p.2 p.1)
      (Metric.closedBall τ2 δ ×ˢ uIcc 0 τ1))
    (hφ_t_diff : ∀ s1 ∈ uIcc 0 τ1, ∀ t2 ∈ Metric.closedBall τ2 δ,
      DifferentiableAt ℝ (fun τ ↦ φ x2 s1 τ) t2)
    (hφ_dt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ x2 p.2 τ) p.1)
      (Metric.closedBall τ2 δ ×ˢ uIcc 0 τ1))
    (hφ_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2 τ2)
      (Metric.closedBall x2 δ ×ˢ uIcc 0 τ1))
    (hφ_x_diff : ∀ s1 ∈ uIcc 0 τ1, ∀ y2 ∈ Metric.closedBall x2 δ,
      DifferentiableAt ℝ (fun z2 ↦ φ z2 s1 τ2) y2)
    (hφ_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z2 ↦ φ z2 p.2 τ2) p.1)
      (Metric.closedBall x2 δ ×ˢ uIcc 0 τ1))
    (hφ_xx_diff : ∀ s1 ∈ uIcc 0 τ1, ∀ y2 ∈ Metric.closedBall x2 δ,
      DifferentiableAt ℝ (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) y2)
    (hφ_dxx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 p.2 τ2) w2) p.1)
      (Metric.closedBall x2 δ ×ˢ uIcc 0 τ1))
    (hpde : ∀ s1 ∈ uIcc 0 τ1, schrodingerOp1D (fun z2 t2 ↦ φ z2 s1 t2) x2 τ2 = 0) :
    schrodingerOp1D
      (fun z2 t2 ↦ padeAuxIntegral1 η (fun s1 r2 ↦ φ z2 s1 r2) τ1 t2) x2 τ2 = 0 := by
  let E : ℝ → ℂ := fun s1 ↦ Complex.exp (-((η ^ 2 : ℝ) : ℂ) * (τ1 - s1))
  have hE_cont : Continuous E := by fun_prop
  have hE_snd : Continuous fun p : ℝ × ℝ ↦ E p.2 := hE_cont.comp continuous_snd
  have hdt : HasDerivAt
      (fun t2 ↦ padeAuxIntegral1 η (fun s1 r2 ↦ φ x2 s1 r2) τ1 t2)
      (∫ s1 in (0 : ℝ)..τ1, E s1 * deriv (fun τ ↦ φ x2 s1 τ) τ2) τ2 := by
    simp_rw [padeAuxIntegral1_def]
    exact hasDerivAt_param_intervalIntegral hδ
      (hE_snd.continuousOn.mul hφ_t_cont)
      (hE_snd.continuousOn.mul hφ_dt_cont)
      (fun s1 hs1 t2 ht2 ↦ (hφ_t_diff s1 hs1 t2 ht2).hasDerivAt.const_mul (E s1))
  have hdx_ball : ∀ y2 ∈ Metric.ball x2 δ,
      deriv (fun z2 ↦ padeAuxIntegral1 η (fun s1 r2 ↦ φ z2 s1 r2) τ1 τ2) y2 =
        ∫ s1 in (0 : ℝ)..τ1, E s1 * deriv (fun z2 ↦ φ z2 s1 τ2) y2 := by
    intro y2 hy2
    rw [Metric.mem_ball] at hy2
    let r : ℝ := (δ - dist y2 x2) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hsub_ball : Metric.closedBall y2 r ⊆ Metric.closedBall x2 δ := by
      intro z hz
      rw [Metric.mem_closedBall] at hz ⊢
      have htri : dist z x2 ≤ dist z y2 + dist y2 x2 := dist_triangle z y2 x2
      dsimp [r] at hz
      linarith
    have hsub_prod : Metric.closedBall y2 r ×ˢ uIcc 0 τ1 ⊆
        Metric.closedBall x2 δ ×ˢ uIcc 0 τ1 := prod_mono hsub_ball Subset.rfl
    have hd1 : HasDerivAt
        (fun z2 ↦ padeAuxIntegral1 η (fun s1 r2 ↦ φ z2 s1 r2) τ1 τ2)
        (∫ s1 in (0 : ℝ)..τ1, E s1 * deriv (fun z2 ↦ φ z2 s1 τ2) y2) y2 := by
      simp_rw [padeAuxIntegral1_def]
      exact hasDerivAt_param_intervalIntegral hr_pos
        (hE_snd.continuousOn.mul (hφ_x_cont.mono hsub_prod))
        (hE_snd.continuousOn.mul (hφ_dx_cont.mono hsub_prod))
        (fun s1 hs1 z2 hz2 ↦ (hφ_x_diff s1 hs1 z2 (hsub_ball hz2)).hasDerivAt.const_mul (E s1))
    exact hd1.deriv
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsub_half : Metric.closedBall x2 (δ / 2) ⊆ Metric.closedBall x2 δ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hsub_half_prod : Metric.closedBall x2 (δ / 2) ×ˢ uIcc 0 τ1 ⊆
      Metric.closedBall x2 δ ×ˢ uIcc 0 τ1 := prod_mono hsub_half Subset.rfl
  have hdxx_int : HasDerivAt
      (fun y2 ↦ ∫ s1 in (0 : ℝ)..τ1, E s1 * deriv (fun z2 ↦ φ z2 s1 τ2) y2)
      (∫ s1 in (0 : ℝ)..τ1,
        E s1 * deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) x2) x2 :=
    hasDerivAt_param_intervalIntegral hδ2
      (hE_snd.continuousOn.mul (hφ_dx_cont.mono hsub_half_prod))
      (hE_snd.continuousOn.mul (hφ_dxx_cont.mono hsub_half_prod))
      (fun s1 hs1 y2 hy2 ↦
        (hφ_xx_diff s1 hs1 y2 (hsub_half hy2)).hasDerivAt.const_mul (E s1))
  have hdxx : HasDerivAt
      (fun y2 ↦ deriv (fun z2 ↦ padeAuxIntegral1 η (fun s1 r2 ↦ φ z2 s1 r2) τ1 τ2) y2)
      (∫ s1 in (0 : ℝ)..τ1,
        E s1 * deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) x2) x2 :=
    hdxx_int.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x2 hδ) fun y2 hy2 ↦ hdx_ball y2 hy2)
  rw [schrodingerOp1D_def, hdt.deriv, hdxx.deriv, ← intervalIntegral.integral_const_mul]
  have hx2_mem : x2 ∈ Metric.closedBall x2 δ := Metric.mem_closedBall_self hδ.le
  have hτ2_mem : τ2 ∈ Metric.closedBall τ2 δ := Metric.mem_closedBall_self hδ.le
  have hint_dt : IntervalIntegrable
      (fun s1 ↦ Complex.I * (E s1 * deriv (fun τ ↦ φ x2 s1 τ) τ2)) volume 0 τ1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (hE_cont.continuousOn.mul ?_)
    exact hφ_dt_cont.comp
      (Continuous.continuousOn (Continuous.prodMk continuous_const continuous_id))
      fun s1 hs1 ↦ ⟨hτ2_mem, hs1⟩
  have hint_dxx : IntervalIntegrable
      (fun s1 ↦ E s1 * deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) x2) volume 0 τ1 := by
    refine ContinuousOn.intervalIntegrable (hE_cont.continuousOn.mul ?_)
    exact hφ_dxx_cont.comp
      (Continuous.continuousOn (Continuous.prodMk continuous_const continuous_id))
      fun s1 hs1 ↦ ⟨hx2_mem, hs1⟩
  rw [← intervalIntegral.integral_add hint_dt hint_dxx]
  have hzero : ∀ s1 ∈ uIcc 0 τ1,
      Complex.I * (E s1 * deriv (fun τ ↦ φ x2 s1 τ) τ2) +
        E s1 * deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) x2 = 0 := by
    intro s1 hs1
    calc Complex.I * (E s1 * deriv (fun τ ↦ φ x2 s1 τ) τ2) +
            E s1 * deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) x2
        = E s1 * schrodingerOp1D (fun z2 t2 ↦ φ z2 s1 t2) x2 τ2 := by
          rw [schrodingerOp1D_def]; ring
      _ = 0 := by rw [hpde s1 hs1, mul_zero]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- **Auxiliary 1D Schrödinger propagation along vertical-normal segments**:
symmetric counterpart of `schrodingerOp1D_padeAuxIntegral1` showing that if
$[i \partial_{\tau_1} + \partial_{x_1}^2]\varphi(x_1, \tau_1, s_2) = 0$ across
$s_2 \in \mathrm{uIcc}\ 0\ \tau_2$, then
$[i \partial_{\tau_1} + \partial_{x_1}^2]\varphi_{k,a_2}(x_1, \tau_1, \tau_2) = 0$. -/
theorem schrodingerOp1D_padeAuxIntegral2 (η : ℝ) {φ : ℝ → ℝ → ℝ → ℂ} (x1 τ1 τ2 : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hφ_t_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ x1 p.1 p.2)
      (Metric.closedBall τ1 δ ×ˢ uIcc 0 τ2))
    (hφ_t_diff : ∀ s2 ∈ uIcc 0 τ2, ∀ t1 ∈ Metric.closedBall τ1 δ,
      DifferentiableAt ℝ (fun τ ↦ φ x1 τ s2) t1)
    (hφ_dt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ x1 τ p.2) p.1)
      (Metric.closedBall τ1 δ ×ˢ uIcc 0 τ2))
    (hφ_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 τ1 p.2)
      (Metric.closedBall x1 δ ×ˢ uIcc 0 τ2))
    (hφ_x_diff : ∀ s2 ∈ uIcc 0 τ2, ∀ y1 ∈ Metric.closedBall x1 δ,
      DifferentiableAt ℝ (fun z1 ↦ φ z1 τ1 s2) y1)
    (hφ_dx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z1 ↦ φ z1 τ1 p.2) p.1)
      (Metric.closedBall x1 δ ×ˢ uIcc 0 τ2))
    (hφ_xx_diff : ∀ s2 ∈ uIcc 0 τ2, ∀ y1 ∈ Metric.closedBall x1 δ,
      DifferentiableAt ℝ (fun w1 ↦ deriv (fun z1 ↦ φ z1 τ1 s2) w1) y1)
    (hφ_dxx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun w1 ↦ deriv (fun z1 ↦ φ z1 τ1 p.2) w1) p.1)
      (Metric.closedBall x1 δ ×ˢ uIcc 0 τ2))
    (hpde : ∀ s2 ∈ uIcc 0 τ2, schrodingerOp1D (fun z1 t1 ↦ φ z1 t1 s2) x1 τ1 = 0) :
    schrodingerOp1D
      (fun z1 t1 ↦ padeAuxIntegral2 η (fun r1 s2 ↦ φ z1 r1 s2) t1 τ2) x1 τ1 = 0 := by
  have hswap : (fun z1 t1 ↦ padeAuxIntegral2 η (fun r1 s2 ↦ φ z1 r1 s2) t1 τ2) =
      fun z1 t1 ↦ padeAuxIntegral1 η (fun s2 r1 ↦ φ z1 r1 s2) τ2 t1 := by
    ext z1 t1
    rw [padeAuxIntegral2_def, padeAuxIntegral1_def]
  rw [hswap]
  exact schrodingerOp1D_padeAuxIntegral1 (φ := fun z1 s2 t1 ↦ φ z1 t1 s2) η x1 τ2 τ1 hδ
    hφ_t_cont hφ_t_diff hφ_dt_cont hφ_x_cont hφ_x_diff hφ_dx_cont hφ_xx_diff hφ_dxx_cont hpde

/-! ### 3. Concrete Non-Vacuity Witnesses on Two-Time Chirped-Gaussian Wavepackets -/

private lemma continuous_chirpedDenom (a b : ℝ) : Continuous (chirpedDenom a b) := by
  rw [show chirpedDenom a b = fun t : ℝ ↦
      1 + 4 * Complex.I * ((a : ℂ) + Complex.I * (b : ℂ)) * (t : ℂ) from
    funext (chirpedDenom_def a b)]
  fun_prop

private lemma continuous_chirpedGaussian1D_uncurry {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Continuous (Function.uncurry (chirpedGaussian1D a b)) := by
  change Continuous fun p : ℝ × ℝ ↦ chirpedGaussian1D a b p.1 p.2
  simp_rw [chirpedGaussian1D_def]
  have hD : Continuous fun p : ℝ × ℝ ↦ chirpedDenom a b p.2 :=
    (continuous_chirpedDenom a b).comp continuous_snd
  have hpref : Continuous fun p : ℝ × ℝ ↦ ((chirpedDenom a b p.2) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro p
    have hslit : chirpedDenom a b p.2 ∈ Complex.slitPlane := chirpedDenom_mem_slitPlane ha b p.2
    have hc_pow : ContinuousAt (fun z : ℂ ↦ z ^ ((1 / 2 : ℝ) : ℂ)) (chirpedDenom a b p.2) :=
      continuousAt_cpow_const hslit
    have hne : (chirpedDenom a b p.2) ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl (chirpedDenom_ne_zero ha b p.2)
    exact (hc_pow.comp (f := fun q : ℝ × ℝ ↦ chirpedDenom a b q.2)
      (hD.continuousAt (x := p))).inv₀ hne
  have hquot : Continuous fun p : ℝ × ℝ ↦
      -(((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b p.2) * (p.1 : ℂ) ^ 2 := by
    refine (Continuous.neg ?_).mul ((Complex.continuous_ofReal.comp continuous_fst).pow 2)
    exact continuous_const.div hD fun p ↦ chirpedDenom_ne_zero ha b p.2
  exact hpref.mul (Complex.continuous_exp.comp hquot)

private lemma hasDerivAt_chirpedGaussian1D_spatial (a b x t : ℝ) :
    HasDerivAt (fun z ↦ chirpedGaussian1D a b z t)
      ((-2 * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) * (x : ℂ)) *
        chirpedGaussian1D a b x t) x := by
  simp_rw [chirpedGaussian1D_def]
  set α : ℂ := ((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t
  set pref : ℂ := ((chirpedDenom a b t) ^ ((1 / 2 : ℝ) : ℂ))⁻¹
  have hsq : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).fun_pow 2
  have hexp : HasDerivAt (fun z : ℝ ↦ Complex.exp (-α * (z : ℂ) ^ 2))
      (Complex.exp (-α * (x : ℂ) ^ 2) * (-α * (2 * (x : ℂ)))) x :=
    (hsq.const_mul (-α)).cexp
  exact (hexp.const_mul pref).congr_deriv (by ring)

private lemma hasDerivAt_chirpedGaussian1D_spatial2 (a b x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ chirpedGaussian1D a b z t) y)
      ((-2 * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) +
        4 * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) ^ 2 * (x : ℂ) ^ 2) *
        chirpedGaussian1D a b x t) x := by
  set α : ℂ := ((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t
  have hderiv_x : (fun y : ℝ ↦ deriv (fun z ↦ chirpedGaussian1D a b z t) y) =
      fun y : ℝ ↦ (-2 * α * (y : ℂ)) * chirpedGaussian1D a b y t := by
    ext y
    exact (hasDerivAt_chirpedGaussian1D_spatial a b y t).deriv
  rw [hderiv_x]
  have hlin : HasDerivAt (fun y : ℝ ↦ -2 * α * (y : ℂ)) (-2 * α) x := by
    simpa [mul_one] using ((hasDerivAt_id x).ofReal_comp).const_mul (-2 * α)
  exact (hlin.fun_mul (hasDerivAt_chirpedGaussian1D_spatial a b x t)).congr_deriv
    (by simp only [α]; ring)

private lemma hasDerivAt_chirpedGaussian1D_time {a : ℝ} (ha : 0 < a) (b x t : ℝ) :
    HasDerivAt (fun τ ↦ chirpedGaussian1D a b x τ)
      ((-2 * Complex.I * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) +
        4 * Complex.I * (((a : ℂ) + Complex.I * (b : ℂ)) / chirpedDenom a b t) ^ 2 *
          (x : ℂ) ^ 2) * chirpedGaussian1D a b x t) t := by
  set α₀ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  set D : ℂ := chirpedDenom a b t
  have hD_slit : D ∈ Complex.slitPlane := chirpedDenom_mem_slitPlane ha b t
  have hD_ne : D ≠ 0 := chirpedDenom_ne_zero ha b t
  have hD_deriv : HasDerivAt (fun τ : ℝ ↦ chirpedDenom a b τ) (4 * Complex.I * α₀) t := by
    simp_rw [chirpedDenom_def]
    simpa [mul_one, α₀] using
      (((hasDerivAt_id t).ofReal_comp).const_mul (4 * Complex.I * α₀)).const_add (1 : ℂ)
  have hD_holo :
      HasDerivAt (fun z : ℂ ↦ 1 + 4 * Complex.I * α₀ * z) (4 * Complex.I * α₀) (t : ℂ) := by
    simpa [mul_one] using
      ((hasDerivAt_id (t : ℂ)).const_mul (4 * Complex.I * α₀)).const_add (1 : ℂ)
  have hcpow_holo : HasDerivAt
      (fun z : ℂ ↦ (1 + 4 * Complex.I * α₀ * z) ^ (-((1 / 2 : ℝ) : ℂ)))
      ((-((1 / 2 : ℝ) : ℂ)) * D ^ (-((1 / 2 : ℝ) : ℂ) - 1) * (4 * Complex.I * α₀)) (t : ℂ) := by
    have hslit' : 1 + 4 * Complex.I * α₀ * (t : ℂ) ∈ Complex.slitPlane := by
      simpa [D, chirpedDenom_def, α₀] using hD_slit
    simpa [D, chirpedDenom_def, α₀] using hD_holo.cpow_const (c := (-((1 / 2 : ℝ) : ℂ))) hslit'
  have hpref_eq : ∀ τ : ℝ, ((chirpedDenom a b τ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹ =
      (1 + 4 * Complex.I * α₀ * (τ : ℂ)) ^ (-((1 / 2 : ℝ) : ℂ)) := fun τ ↦ by
    rw [Complex.cpow_neg, chirpedDenom_def]
  have hcpow_sub : D ^ (-((1 / 2 : ℝ) : ℂ) - 1) = (D ^ ((1 / 2 : ℝ) : ℂ))⁻¹ / D := by
    rw [Complex.cpow_sub _ _ hD_ne, Complex.cpow_one, Complex.cpow_neg]
  have hpref_t : HasDerivAt (fun τ : ℝ ↦ ((chirpedDenom a b τ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹)
      ((-2 * Complex.I * (α₀ / D)) * (D ^ ((1 / 2 : ℝ) : ℂ))⁻¹) t := by
    have hc' : HasDerivAt (fun τ : ℝ ↦ ((chirpedDenom a b τ) ^ ((1 / 2 : ℝ) : ℂ))⁻¹)
        ((-((1 / 2 : ℝ) : ℂ)) * D ^ (-((1 / 2 : ℝ) : ℂ) - 1) * (4 * Complex.I * α₀)) t := by
      simpa only [← hpref_eq] using hcpow_holo.comp_ofReal
    refine hc'.congr_deriv ?_
    rw [hcpow_sub]; push_cast; ring
  have hquot_t : HasDerivAt (fun τ : ℝ ↦ -(α₀ / chirpedDenom a b τ) * (x : ℂ) ^ 2)
      (4 * Complex.I * (α₀ / D) ^ 2 * (x : ℂ) ^ 2) t := by
    have hdiv := (hasDerivAt_const t α₀).fun_div hD_deriv hD_ne
    refine ((hdiv.neg).mul_const ((x : ℂ) ^ 2)).congr_deriv ?_
    simp only [D]; field_simp [hD_ne]; ring
  simp_rw [chirpedGaussian1D_def]
  refine (hpref_t.fun_mul hquot_t.cexp).congr_deriv ?_
  simp only [α₀, D]; ring

/-- **Non-vacuity corollary for `schrodingerOp1D_padeAuxIntegral1` on a non-separable two-time
chirped-Gaussian kernel**:
for every width $a > 0$, chirp $b \in \mathbb{R}$, Padé pole $\eta \in \mathbb{R}$, and continuous
modulation $w : \mathbb{R} \to \mathbb{C}$, the retarded two-time chirped-Gaussian field
$\varphi(x_2, s_1, t_2) = w(s_1)\,\mathcal{G}(x_2, t_2 - s_1; a, b)$ satisfies all local regularity
and PDE hypotheses of `schrodingerOp1D_padeAuxIntegral1`, so its Padé exponential convolution solves
the 1D free Schrödinger equation everywhere on $\mathbb{R}^3$. -/
theorem schrodingerOp1D_padeAuxIntegral1_chirpedGaussian1D (η : ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) {w : ℝ → ℂ} (hw : Continuous w) (x2 τ1 τ2 : ℝ) :
    schrodingerOp1D
      (fun z2 t2 ↦ padeAuxIntegral1 η
        (fun s1 r2 ↦ w s1 * chirpedGaussian1D a b z2 (r2 - s1)) τ1 t2)
      x2 τ2 = 0 := by
  let φ : ℝ → ℝ → ℝ → ℂ := fun z2 s1 t2 ↦ w s1 * chirpedGaussian1D a b z2 (t2 - s1)
  set α₀ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hG_cont : Continuous (Function.uncurry (chirpedGaussian1D a b)) :=
    continuous_chirpedGaussian1D_uncurry ha b
  have hD_cont : Continuous (chirpedDenom a b) := continuous_chirpedDenom a b
  have hquot_cont : Continuous fun t : ℝ ↦ α₀ / chirpedDenom a b t :=
    continuous_const.div hD_cont fun t ↦ chirpedDenom_ne_zero ha b t
  have hdt_all : ∀ s1 t2 : ℝ, HasDerivAt (fun τ ↦ φ x2 s1 τ)
      (w s1 * ((-2 * Complex.I * (α₀ / chirpedDenom a b (t2 - s1)) +
        4 * Complex.I * (α₀ / chirpedDenom a b (t2 - s1)) ^ 2 * (x2 : ℂ) ^ 2) *
          chirpedGaussian1D a b x2 (t2 - s1))) t2 := by
    intro s1 t2
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - s1) 1 t2 := by
      simpa using (hasDerivAt_id t2).sub_const s1
    have hg : HasDerivAt (fun τ : ℝ ↦ chirpedGaussian1D a b x2 (τ - s1))
        ((-2 * Complex.I * (α₀ / chirpedDenom a b (t2 - s1)) +
          4 * Complex.I * (α₀ / chirpedDenom a b (t2 - s1)) ^ 2 * (x2 : ℂ) ^ 2) *
          chirpedGaussian1D a b x2 (t2 - s1)) t2 := by
      simpa only [Function.comp_def, one_smul, α₀] using
        HasDerivAt.scomp t2 (hasDerivAt_chirpedGaussian1D_time ha b x2 (t2 - s1)) hsub
    exact hg.const_mul (w s1)
  have hdx_all : ∀ s1 y2 : ℝ, HasDerivAt (fun z2 ↦ φ z2 s1 τ2)
      (w s1 * ((-2 * (α₀ / chirpedDenom a b (τ2 - s1)) * (y2 : ℂ)) *
        chirpedGaussian1D a b y2 (τ2 - s1))) y2 := by
    intro s1 y2
    exact (hasDerivAt_chirpedGaussian1D_spatial a b y2 (τ2 - s1)).const_mul (w s1)
  have hdxx_all : ∀ s1 y2 : ℝ, HasDerivAt (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2)
      (w s1 * ((-2 * (α₀ / chirpedDenom a b (τ2 - s1)) +
        4 * (α₀ / chirpedDenom a b (τ2 - s1)) ^ 2 * (y2 : ℂ) ^ 2) *
          chirpedGaussian1D a b y2 (τ2 - s1))) y2 := by
    intro s1 y2
    have hfun : (fun w2 ↦ deriv (fun z2 ↦ φ z2 s1 τ2) w2) =
        fun w2 ↦ w s1 * deriv (fun z2 ↦ chirpedGaussian1D a b z2 (τ2 - s1)) w2 := by
      ext w2
      change deriv (fun z2 ↦ w s1 * chirpedGaussian1D a b z2 (τ2 - s1)) w2 = _
      exact deriv_const_mul_field (w s1)
    rw [hfun]
    exact (hasDerivAt_chirpedGaussian1D_spatial2 a b y2 (τ2 - s1)).const_mul (w s1)
  refine schrodingerOp1D_padeAuxIntegral1 (φ := φ) η x2 τ1 τ2 zero_lt_one
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Continuous.continuousOn ?_
    exact (hw.comp continuous_snd).mul
      (hG_cont.comp (Continuous.prodMk continuous_const (continuous_fst.sub continuous_snd)))
  · exact fun s1 _ t2 _ ↦ (hdt_all s1 t2).differentiableAt
  · have heq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ x2 p.2 τ) p.1) = fun p : ℝ × ℝ ↦
        w p.2 * ((-2 * Complex.I * (α₀ / chirpedDenom a b (p.1 - p.2)) +
          4 * Complex.I * (α₀ / chirpedDenom a b (p.1 - p.2)) ^ 2 * (x2 : ℂ) ^ 2) *
          chirpedGaussian1D a b x2 (p.1 - p.2)) := by
      ext p; exact (hdt_all p.2 p.1).deriv
    rw [heq]
    refine Continuous.continuousOn ?_
    have hq : Continuous fun p : ℝ × ℝ ↦ α₀ / chirpedDenom a b (p.1 - p.2) :=
      hquot_cont.comp (continuous_fst.sub continuous_snd)
    have hG : Continuous fun p : ℝ × ℝ ↦ chirpedGaussian1D a b x2 (p.1 - p.2) :=
      hG_cont.comp (Continuous.prodMk continuous_const (continuous_fst.sub continuous_snd))
    exact (hw.comp continuous_snd).mul
      (((continuous_const.mul hq).add ((continuous_const.mul (hq.pow 2)).mul continuous_const)).mul
        hG)
  · refine Continuous.continuousOn ?_
    exact (hw.comp continuous_snd).mul
      (hG_cont.comp (Continuous.prodMk continuous_fst (continuous_const.sub continuous_snd)))
  · exact fun s1 _ y2 _ ↦ (hdx_all s1 y2).differentiableAt
  · have heq : (fun p : ℝ × ℝ ↦ deriv (fun z2 ↦ φ z2 p.2 τ2) p.1) = fun p : ℝ × ℝ ↦
        w p.2 * ((-2 * (α₀ / chirpedDenom a b (τ2 - p.2)) * (p.1 : ℂ)) *
          chirpedGaussian1D a b p.1 (τ2 - p.2)) := by
      ext p; exact (hdx_all p.2 p.1).deriv
    rw [heq]
    refine Continuous.continuousOn ?_
    have hq : Continuous fun p : ℝ × ℝ ↦ α₀ / chirpedDenom a b (τ2 - p.2) :=
      hquot_cont.comp (continuous_const.sub continuous_snd)
    have hG : Continuous fun p : ℝ × ℝ ↦ chirpedGaussian1D a b p.1 (τ2 - p.2) :=
      hG_cont.comp (Continuous.prodMk continuous_fst (continuous_const.sub continuous_snd))
    exact (hw.comp continuous_snd).mul
      (((continuous_const.mul hq).mul (Complex.continuous_ofReal.comp continuous_fst)).mul hG)
  · exact fun s1 _ y2 _ ↦ (hdxx_all s1 y2).differentiableAt
  · have heq : (fun p : ℝ × ℝ ↦ deriv (fun w2 ↦ deriv (fun z2 ↦ φ z2 p.2 τ2) w2) p.1) =
        fun p : ℝ × ℝ ↦
          w p.2 * ((-2 * (α₀ / chirpedDenom a b (τ2 - p.2)) +
            4 * (α₀ / chirpedDenom a b (τ2 - p.2)) ^ 2 * (p.1 : ℂ) ^ 2) *
            chirpedGaussian1D a b p.1 (τ2 - p.2)) := by
      ext p; exact (hdxx_all p.2 p.1).deriv
    rw [heq]
    refine Continuous.continuousOn ?_
    have hq : Continuous fun p : ℝ × ℝ ↦ α₀ / chirpedDenom a b (τ2 - p.2) :=
      hquot_cont.comp (continuous_const.sub continuous_snd)
    have hG : Continuous fun p : ℝ × ℝ ↦ chirpedGaussian1D a b p.1 (τ2 - p.2) :=
      hG_cont.comp (Continuous.prodMk continuous_fst (continuous_const.sub continuous_snd))
    exact (hw.comp continuous_snd).mul
      (((continuous_const.mul hq).add
        ((continuous_const.mul (hq.pow 2)).mul
          ((Complex.continuous_ofReal.comp continuous_fst).pow 2))).mul hG)
  · intro s1 _
    have hdt_s1 := (hdt_all s1 τ2).deriv
    have hdxx_s1 := (hdxx_all s1 x2).deriv
    have hbase := schrodingerOp1D_chirpedGaussian1D ha b x2 (τ2 - s1)
    rw [schrodingerOp1D_def, (hasDerivAt_chirpedGaussian1D_time ha b x2 (τ2 - s1)).deriv,
      (hasDerivAt_chirpedGaussian1D_spatial2 a b x2 (τ2 - s1)).deriv] at hbase
    rw [schrodingerOp1D_def, hdt_s1, hdxx_s1]
    calc Complex.I *
            (w s1 * ((-2 * Complex.I * (α₀ / chirpedDenom a b (τ2 - s1)) +
              4 * Complex.I * (α₀ / chirpedDenom a b (τ2 - s1)) ^ 2 * (x2 : ℂ) ^ 2) *
                chirpedGaussian1D a b x2 (τ2 - s1))) +
            w s1 * ((-2 * (α₀ / chirpedDenom a b (τ2 - s1)) +
              4 * (α₀ / chirpedDenom a b (τ2 - s1)) ^ 2 * (x2 : ℂ) ^ 2) *
                chirpedGaussian1D a b x2 (τ2 - s1))
        = w s1 * (Complex.I *
            ((-2 * Complex.I * (α₀ / chirpedDenom a b (τ2 - s1)) +
              4 * Complex.I * (α₀ / chirpedDenom a b (τ2 - s1)) ^ 2 * (x2 : ℂ) ^ 2) *
                chirpedGaussian1D a b x2 (τ2 - s1)) +
            (-2 * (α₀ / chirpedDenom a b (τ2 - s1)) +
              4 * (α₀ / chirpedDenom a b (τ2 - s1)) ^ 2 * (x2 : ℂ) ^ 2) *
                chirpedGaussian1D a b x2 (τ2 - s1)) := by ring
      _ = 0 := by simp only [α₀]; rw [hbase, mul_zero]

/-- Symmetric non-vacuity corollary for `schrodingerOp1D_padeAuxIntegral2` on a retarded two-time
chirped-Gaussian kernel. -/
theorem schrodingerOp1D_padeAuxIntegral2_chirpedGaussian1D (η : ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) {w : ℝ → ℂ} (hw : Continuous w) (x1 τ1 τ2 : ℝ) :
    schrodingerOp1D
      (fun z1 t1 ↦ padeAuxIntegral2 η
        (fun r1 s2 ↦ w s2 * chirpedGaussian1D a b z1 (r1 - s2)) t1 τ2)
      x1 τ1 = 0 := by
  have hswap : (fun z1 t1 ↦ padeAuxIntegral2 η
      (fun r1 s2 ↦ w s2 * chirpedGaussian1D a b z1 (r1 - s2)) t1 τ2) =
      fun z1 t1 ↦ padeAuxIntegral1 η
        (fun s2 r1 ↦ w s2 * chirpedGaussian1D a b z1 (r1 - s2)) τ2 t1 := by
    ext z1 t1
    rw [padeAuxIntegral2_def, padeAuxIntegral1_def]
  rw [hswap]
  exact schrodingerOp1D_padeAuxIntegral1_chirpedGaussian1D η ha b hw x1 τ2 τ1

end Papers.arxiv_2405_16291
