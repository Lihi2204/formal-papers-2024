module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyuan Zhou, Roland R. Netz, Benjamin A.
   Dalton, "Rapid state-recrossing kinetics in non-Markovian systems", arXiv:2403.06604 (v1),
   https://arxiv.org/abs/2403.06604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06604.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Markovian Embedding and Dimensionless Rescaling of the Generalized Langevin Equation

This module formalizes Eq. (1) and Appendix A of Zhou, Netz, and Dalton,
*"Rapid state-recrossing kinetics in non-Markovian systems"* (`arXiv:2403.06604v1`), proving
the exact equivalence between the one-dimensional generalized Langevin equation (GLE) with a
single-component exponential memory kernel and the two-variable Markovian embedding system,
together with their dimensionless rescalings, Fluctuation–Dissipation Theorem covariance, and
first-order three-dimensional form under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.06604».SatisfiesGLE`: one-dimensional generalized Langevin equation
  (Eq. `GLE`).
* `Papers.«arxiv-2403.06604».SatisfiesRescaledGLE`: dimensionless rescaled GLE (Eq. `GLER`).
* `Papers.«arxiv-2403.06604».rescaledGLE_of_gle`: exact transformation from `SatisfiesGLE` to
  `SatisfiesRescaledGLE` under `xTilde(tTilde) = x(τ_D tTilde) / L`.
* `Papers.«arxiv-2403.06604».rescaledNoiseAutocorr`: dimensionless random-force autocorrelation
  identity (Eq. `A2`).
* `Papers.«arxiv-2403.06604».SatisfiesMarkovianEmbedding`: coupled Markovian embedding equations
  in the extended potential `V(x, y)` (Eq. `ME`).
* `Papers.«arxiv-2403.06604».gle_of_markovianEmbedding`: exact derivation of `SatisfiesGLE` from
  `SatisfiesMarkovianEmbedding` via variation of constants and integration by parts.
* `Papers.«arxiv-2403.06604».fdt_covariance_of_whiteNoise`: exact Fluctuation–Dissipation Theorem
  covariance identity for the Ornstein–Uhlenbeck auxiliary bath force.
* `Papers.«arxiv-2403.06604».SatisfiesRescaledMarkovianEmbedding`,
  `Papers.«arxiv-2403.06604».rescaledMarkovianEmbedding_of_markovianEmbedding`,
  `Papers.«arxiv-2403.06604».SatisfiesRescaledEmbedding3D`, and
  `Papers.«arxiv-2403.06604».satisfiesRescaledMarkovianEmbedding_iff_3d`: dimensionless rescaling
  (Eq. `MER`) and equivalence to the three-dimensional first-order Runge–Kutta system.

## Source correspondence

* Section *Results* (`Article.tex:73-82`):
  `SatisfiesGLE` (Eq. `GLE`) and the Fluctuation–Dissipation relation.
* Appendix A (`Article.tex:165-201`):
  `SatisfiesRescaledGLE` (Eq. `GLER`), `rescaledGLE_of_gle`, `rescaledNoiseAutocorr` (Eq. `A2`),
  `SatisfiesMarkovianEmbedding` (Eq. `ME`), `gle_of_markovianEmbedding`,
  `fdt_covariance_of_whiteNoise`, `SatisfiesRescaledMarkovianEmbedding` (Eq. `MER`),
  `rescaledMarkovianEmbedding_of_markovianEmbedding`, and
  `satisfiesRescaledMarkovianEmbedding_iff_3d`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2403_06604

/-! ### Differentiation and Rescaling Helpers -/

private theorem deriv_const_mul_comp_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a c s : ℝ) :
    deriv (fun s' ↦ a * f (c * s')) s = a * c * deriv f (c * s) := by
  have h1 : HasDerivAt (fun s' ↦ a * f (c * s')) (a * (deriv f (c * s) * c)) s :=
    (((hf (c * s)).hasDerivAt.comp s ((hasDerivAt_id s).const_mul c)).const_mul a).congr_deriv
      (by ring)
  rw [h1.deriv]
  ring

private theorem secondDeriv_const_mul_comp_mul {f : ℝ → ℝ}
    (hf₁ : Differentiable ℝ f) (hf₂ : Differentiable ℝ (deriv f)) (a c s : ℝ) :
    deriv (deriv (fun s' ↦ a * f (c * s'))) s = a * c ^ 2 * deriv (deriv f) (c * s) := by
  have hfun : deriv (fun s' ↦ a * f (c * s')) = fun s' ↦ (a * c) * deriv f (c * s') := by
    ext s'
    exact deriv_const_mul_comp_mul hf₁ a c s'
  rw [hfun, deriv_const_mul_comp_mul hf₂ (a * c) c s]
  ring

private theorem hasDerivAt_exp_div (τΓ s : ℝ) :
    HasDerivAt (fun s' ↦ Real.exp (s' / τΓ)) (Real.exp (s / τΓ) * (1 / τΓ)) s := by
  refine ((Real.hasDerivAt_exp (s / τΓ)).comp s ((hasDerivAt_id s).div_const τΓ)).congr_deriv ?_
  rfl

/-! ### Generalized Langevin Equation and Dimensionless Rescaling (Eqs. 1, A1, A2) -/

/-- One-dimensional generalized Langevin equation (Eq. `GLE`) with single-component exponential
memory kernel `\Gamma(t) = (\gamma / \tau_\Gamma) \exp(-t / \tau_\Gamma)` and bistable quartic
potential `U(x) = U_0 ((x / L)^2 - 1)^2`:
`m \ddot{x}(t) = -\int_0^t \Gamma(t - t') \dot{x}(t')\,dt' - U'(x(t)) + F_{\mathrm{R}}(t)`. -/
noncomputable def SatisfiesGLE (m U₀ L γ τΓ : ℝ) (x fR : ℝ → ℝ) (t : ℝ) : Prop :=
  m * deriv (deriv x) t =
    -(∫ t' in (0 : ℝ)..t, expMemoryKernel γ τΓ (t - t') * deriv x t') -
      deriv (bistablePotential U₀ L) (x t) + fR t

/-- Unfolding of `SatisfiesGLE`. -/
theorem SatisfiesGLE_def (m U₀ L γ τΓ : ℝ) (x fR : ℝ → ℝ) (t : ℝ) :
    SatisfiesGLE m U₀ L γ τΓ x fR t =
      (m * deriv (deriv x) t =
        -(∫ t' in (0 : ℝ)..t, expMemoryKernel γ τΓ (t - t') * deriv x t') -
          deriv (bistablePotential U₀ L) (x t) + fR t) := by rfl

/-- Equational characterization of `SatisfiesGLE`. -/
@[simp, grind =]
theorem SatisfiesGLE_iff (m U₀ L γ τΓ : ℝ) (x fR : ℝ → ℝ) (t : ℝ) :
    SatisfiesGLE m U₀ L γ τΓ x fR t ↔
      m * deriv (deriv x) t =
        -(∫ t' in (0 : ℝ)..t, expMemoryKernel γ τΓ (t - t') * deriv x t') -
          deriv (bistablePotential U₀ L) (x t) + fR t := by rfl

/-- Dimensionless rescaled generalized Langevin equation (Appendix A, Eq. `GLER`):
`(\tau_{\mathrm{m}} / \tau_{\mathrm{D}}) \ddot{\tilde{x}}(\tilde{t}) =
-(\tau_{\mathrm{D}} / \tau_\Gamma) \int_0^{\tilde{t}}
\exp(-\tau_{\mathrm{D}}(\tilde{t} - \tilde{t}') / \tau_\Gamma) \dot{\tilde{x}}(\tilde{t}')
\,d\tilde{t}' - (L / k_{\mathrm{B}} T) U'(L \tilde{x}(\tilde{t}))
+ \tilde{F}_{\mathrm{R}}(\tilde{t})`. -/
noncomputable def SatisfiesRescaledGLE (τm τD τΓ U₀ L kBT : ℝ) (xTilde fRTilde : ℝ → ℝ)
    (tTilde : ℝ) : Prop :=
  (τm / τD) * deriv (deriv xTilde) tTilde =
    -(τD / τΓ) * (∫ t' in (0 : ℝ)..tTilde,
      Real.exp (-τD * (tTilde - t') / τΓ) * deriv xTilde t') -
    (L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) + fRTilde tTilde

/-- Unfolding of `SatisfiesRescaledGLE`. -/
theorem SatisfiesRescaledGLE_def (τm τD τΓ U₀ L kBT : ℝ) (xTilde fRTilde : ℝ → ℝ)
    (tTilde : ℝ) :
    SatisfiesRescaledGLE τm τD τΓ U₀ L kBT xTilde fRTilde tTilde =
      ((τm / τD) * deriv (deriv xTilde) tTilde =
        -(τD / τΓ) * (∫ t' in (0 : ℝ)..tTilde,
          Real.exp (-τD * (tTilde - t') / τΓ) * deriv xTilde t') -
        (L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) + fRTilde tTilde) := by rfl

/-- Equational characterization of `SatisfiesRescaledGLE`. -/
@[simp, grind =]
theorem SatisfiesRescaledGLE_iff (τm τD τΓ U₀ L kBT : ℝ) (xTilde fRTilde : ℝ → ℝ)
    (tTilde : ℝ) :
    SatisfiesRescaledGLE τm τD τΓ U₀ L kBT xTilde fRTilde tTilde ↔
      (τm / τD) * deriv (deriv xTilde) tTilde =
        -(τD / τΓ) * (∫ t' in (0 : ℝ)..tTilde,
          Real.exp (-τD * (tTilde - t') / τΓ) * deriv xTilde t') -
        (L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) + fRTilde tTilde := by rfl

/-- If `x` is `C^2` and satisfies `SatisfiesGLE` with `0 < L`, `0 < \gamma`, `0 < k_{\mathrm{B}} T`,
and `0 < \tau_\Gamma`, then `\tilde{x}(\tilde{t}) = x(\tau_{\mathrm{D}} \tilde{t}) / L` satisfies
`SatisfiesRescaledGLE` with `\tilde{F}_{\mathrm{R}}(\tilde{t}) =
L F_{\mathrm{R}}(\tau_{\mathrm{D}} \tilde{t}) / (k_{\mathrm{B}} T)` (Eq. `GLER`). -/
theorem rescaledGLE_of_gle {m U₀ L γ τΓ kBT : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hk : 0 < kBT) (hτ : 0 < τΓ)
    {x fR : ℝ → ℝ} (hx : ContDiff ℝ 2 x)
    (hgle : ∀ t, SatisfiesGLE m U₀ L γ τΓ x fR t) (tTilde : ℝ) :
    SatisfiesRescaledGLE (inertiaTime m γ) (diffusionTime γ L kBT) τΓ U₀ L kBT
      (fun s ↦ x (diffusionTime γ L kBT * s) / L)
      (fun s ↦ L * fR (diffusionTime γ L kBT * s) / kBT) tTilde := by
  have hτD : diffusionTime γ L kBT ≠ 0 := by rw [diffusionTime_apply]; positivity
  set τD := diffusionTime γ L kBT
  have hx₁ : Differentiable ℝ x := hx.differentiable two_ne_zero
  have hx₂ : Differentiable ℝ (deriv x) :=
    (contDiff_succ_iff_deriv.mp hx).2.2.differentiable one_ne_zero
  have hxTilde_eq : (fun s ↦ x (τD * s) / L) = fun s ↦ (1 / L) * x (τD * s) := by ext s; ring
  have hd1 : ∀ s, deriv (fun s' ↦ x (τD * s') / L) s = (τD / L) * deriv x (τD * s) := fun s ↦ by
    rw [hxTilde_eq, deriv_const_mul_comp_mul hx₁ (1 / L) τD s]; ring
  have hd2 : deriv (deriv (fun s' ↦ x (τD * s') / L)) tTilde =
      (τD ^ 2 / L) * deriv (deriv x) (τD * tTilde) := by
    rw [hxTilde_eq, secondDeriv_const_mul_comp_mul hx₁ hx₂ (1 / L) τD tTilde]; ring
  have hint_subst :
      (∫ t' in (0 : ℝ)..(τD * tTilde), expMemoryKernel γ τΓ (τD * tTilde - t') * deriv x t') =
        (γ * L / τΓ) * (∫ s in (0 : ℝ)..tTilde,
          Real.exp (-τD * (tTilde - s) / τΓ) * deriv (fun s' ↦ x (τD * s') / L) s) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u ↦ expMemoryKernel γ τΓ (τD * tTilde - u) * deriv x u) hτD (a := 0) (b := tTilde)
    rw [mul_zero, smul_eq_mul] at hcomp
    have hleft :
        (∫ t' in (0 : ℝ)..(τD * tTilde),
            expMemoryKernel γ τΓ (τD * tTilde - t') * deriv x t') =
          τD * (∫ s in (0 : ℝ)..tTilde,
            expMemoryKernel γ τΓ (τD * tTilde - τD * s) * deriv x (τD * s)) := by
      rw [hcomp]; field_simp [hτD]
    have hintegrand :
        (fun s ↦ expMemoryKernel γ τΓ (τD * tTilde - τD * s) * deriv x (τD * s)) =
          fun s ↦ ((γ * L) / (τΓ * τD)) *
            (Real.exp (-τD * (tTilde - s) / τΓ) * deriv (fun s' ↦ x (τD * s') / L) s) := by
      ext s
      rw [expMemoryKernel_apply, hd1 s,
        show -(τD * tTilde - τD * s) / τΓ = -τD * (tTilde - s) / τΓ by ring]
      field_simp [hL.ne', hτ.ne', hτD]
    rw [hleft, hintegrand, intervalIntegral.integral_const_mul]
    field_simp [hτ.ne', hτD]
  have h0 := congrArg (fun z ↦ (L / kBT) * z)
    ((SatisfiesGLE_iff m U₀ L γ τΓ x fR (τD * tTilde)).mp (hgle (τD * tTilde)))
  have hτD_def : τD = γ * L ^ 2 / kBT := diffusionTime_apply γ L kBT
  rw [SatisfiesRescaledGLE_iff, hd2, mul_div_cancel₀ _ hL.ne']
  calc
    (inertiaTime m γ / τD) * ((τD ^ 2 / L) * deriv (deriv x) (τD * tTilde))
        = (L / kBT) * (m * deriv (deriv x) (τD * tTilde)) := by
          rw [inertiaTime_apply, hτD_def]; field_simp [hL.ne', hγ.ne', hk.ne']
    _ = (L / kBT) *
          (-(∫ t' in (0 : ℝ)..(τD * tTilde),
              expMemoryKernel γ τΓ (τD * tTilde - t') * deriv x t') -
            deriv (bistablePotential U₀ L) (x (τD * tTilde)) + fR (τD * tTilde)) := h0
    _ = -(τD / τΓ) * (∫ s in (0 : ℝ)..tTilde,
            Real.exp (-τD * (tTilde - s) / τΓ) * deriv (fun s' ↦ x (τD * s') / L) s) -
          (L / kBT) * deriv (bistablePotential U₀ L) (x (τD * tTilde)) +
          L * fR (τD * tTilde) / kBT := by
          rw [hint_subst, hτD_def]; field_simp [hL.ne', hγ.ne', hk.ne', hτ.ne']

/-- Dimensionless random-force autocorrelation identity (Appendix A, Eq. `A2`):
`(L / k_{\mathrm{B}} T)^2 (k_{\mathrm{B}} T\,\Gamma(\tau_{\mathrm{D}} |\tilde{t} - \tilde{t}'|))
= (\tau_{\mathrm{D}} / \tau_\Gamma)
\exp(-\tau_{\mathrm{D}} |\tilde{t} - \tilde{t}'| / \tau_\Gamma)`. -/
theorem rescaledNoiseAutocorr {γ L kBT τΓ : ℝ} (hk : kBT ≠ 0) (tTilde tTilde' : ℝ) :
    (L / kBT) ^ 2 *
        (kBT * expMemoryKernel γ τΓ (diffusionTime γ L kBT * |tTilde - tTilde'|)) =
      (diffusionTime γ L kBT / τΓ) *
        Real.exp (-diffusionTime γ L kBT * |tTilde - tTilde'| / τΓ) := by
  rw [expMemoryKernel_apply, diffusionTime_apply,
    show -(γ * L ^ 2 / kBT * |tTilde - tTilde'|) / τΓ =
      -(γ * L ^ 2 / kBT) * |tTilde - tTilde'| / τΓ by ring]
  field_simp [hk]

/-! ### Markovian Embedding Equivalence and FDT Covariance (Eq. A3) -/

/-- Coupled two-coordinate Markovian embedding equations (Appendix A, Eq. `ME`) in the extended
potential `V(x, y) = U(x) + (\gamma / (2 \tau_\Gamma)) (y - x)^2`:
`m \ddot{x}(t) = -\partial_x V(x(t), y(t))` and
`0 = -\gamma \dot{y}(t) - \partial_y V(x(t), y(t)) + \xi(t)`. -/
noncomputable def SatisfiesMarkovianEmbedding (m U₀ L γ τΓ : ℝ) (x y ξ : ℝ → ℝ)
    (t : ℝ) : Prop :=
  m * deriv (deriv x) t =
      -deriv (fun x' ↦ embeddingPotential U₀ L γ τΓ x' (y t)) (x t) ∧
    0 = -γ * deriv y t -
      deriv (fun y' ↦ embeddingPotential U₀ L γ τΓ (x t) y') (y t) + ξ t

/-- Unfolding of `SatisfiesMarkovianEmbedding`. -/
theorem SatisfiesMarkovianEmbedding_def (m U₀ L γ τΓ : ℝ) (x y ξ : ℝ → ℝ) (t : ℝ) :
    SatisfiesMarkovianEmbedding m U₀ L γ τΓ x y ξ t =
      (m * deriv (deriv x) t =
          -deriv (fun x' ↦ embeddingPotential U₀ L γ τΓ x' (y t)) (x t) ∧
        0 = -γ * deriv y t -
          deriv (fun y' ↦ embeddingPotential U₀ L γ τΓ (x t) y') (y t) + ξ t) := by rfl

/-- Equational characterization of `SatisfiesMarkovianEmbedding`. -/
@[simp, grind =]
theorem SatisfiesMarkovianEmbedding_iff (m U₀ L γ τΓ : ℝ) (x y ξ : ℝ → ℝ) (t : ℝ) :
    SatisfiesMarkovianEmbedding m U₀ L γ τΓ x y ξ t ↔
      m * deriv (deriv x) t =
          -deriv (fun x' ↦ embeddingPotential U₀ L γ τΓ x' (y t)) (x t) ∧
        0 = -γ * deriv y t -
          deriv (fun y' ↦ embeddingPotential U₀ L γ τΓ (x t) y') (y t) + ξ t := by rfl

/-- Exact variation-of-constants and integration-by-parts equivalence from the Markovian embedding
to the generalized Langevin equation (Appendix A, `Article.tex:182-191`): for continuous `\xi` and
`C^1` trajectories `x, y` solving `SatisfiesMarkovianEmbedding` with `L \ne 0`, `\gamma \ne 0`,
and `\tau_\Gamma \ne 0`, setting
`F_{\mathrm{R}}(t) = (\gamma / \tau_\Gamma)(y(0) - x(0)) e^{-t / \tau_\Gamma} +
(1 / \tau_\Gamma) \int_0^t e^{-(t - s) / \tau_\Gamma} \xi(s)\,ds`
satisfies `SatisfiesGLE`. -/
theorem gle_of_markovianEmbedding {m U₀ L γ τΓ : ℝ}
    (hL : L ≠ 0) (hγ : γ ≠ 0) (hτ : τΓ ≠ 0)
    {x y ξ : ℝ → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hξ : Continuous ξ)
    (hme : ∀ s, SatisfiesMarkovianEmbedding m U₀ L γ τΓ x y ξ s) (t : ℝ) :
    SatisfiesGLE m U₀ L γ τΓ x
      (fun s ↦ (γ / τΓ) * (y 0 - x 0) * Real.exp (-s / τΓ) +
        (1 / τΓ) * ∫ u in (0 : ℝ)..s, Real.exp (-(s - u) / τΓ) * ξ u) t := by
  have hx_cont : Continuous x := hx.continuous
  have hy_cont : Continuous y := hy.continuous
  have hdx_cont : Continuous (deriv x) := hx.continuous_deriv le_rfl
  have hx_diff : Differentiable ℝ x := hx.differentiable one_ne_zero
  have hy_diff : Differentiable ℝ y := hy.differentiable one_ne_zero
  have hexp_cont : Continuous (fun s ↦ Real.exp (s / τΓ)) := by fun_prop
  have hy_ode : ∀ s, deriv y s + (1 / τΓ) * y s = (1 / τΓ) * x s + (1 / γ) * ξ s := fun s ↦ by
    have h2 := (SatisfiesMarkovianEmbedding_iff m U₀ L γ τΓ x y ξ s).mp (hme s) |>.2
    rw [(hasDerivAt_embeddingPotential_snd U₀ L γ hτ (x s) (y s)).deriv] at h2
    have h3 : γ * (deriv y s + (1 / τΓ) * y s) = (γ / τΓ) * x s + ξ s := by
      calc
        γ * (deriv y s + (1 / τΓ) * y s)
            = γ * deriv y s + (γ / τΓ) * (y s - x s) + (γ / τΓ) * x s := by ring
        _ = (γ / τΓ) * x s + ξ s := by linarith
    have h4 : γ * ((1 / τΓ) * x s + (1 / γ) * ξ s) = (γ / τΓ) * x s + ξ s := by
      field_simp [hγ, hτ]
    exact mul_left_cancel₀ hγ (h3.trans h4.symm)
  have hvoc :
      Real.exp (t / τΓ) * y t - y 0 =
        (1 / τΓ) * (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * x s) +
          (1 / γ) * (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * ξ s) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s' ↦ Real.exp (s' / τΓ) * y s')
          ((1 / τΓ) * (Real.exp (s / τΓ) * x s) + (1 / γ) * (Real.exp (s / τΓ) * ξ s)) s :=
      fun s _ ↦ ((hasDerivAt_exp_div τΓ s).mul (hy_diff s).hasDerivAt).congr_deriv (by
        calc
          Real.exp (s / τΓ) * (1 / τΓ) * y s + Real.exp (s / τΓ) * deriv y s
              = Real.exp (s / τΓ) * (deriv y s + (1 / τΓ) * y s) := by ring
          _ = Real.exp (s / τΓ) * ((1 / τΓ) * x s + (1 / γ) * ξ s) := by rw [hy_ode s]
          _ = (1 / τΓ) * (Real.exp (s / τΓ) * x s) + (1 / γ) * (Real.exp (s / τΓ) * ξ s) := by
              ring)
    have hint1 : IntervalIntegrable (fun s ↦ (1 / τΓ) * (Real.exp (s / τΓ) * x s)) volume 0 t :=
      ((hexp_cont.mul hx_cont).const_mul (1 / τΓ)).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s ↦ (1 / γ) * (Real.exp (s / τΓ) * ξ s)) volume 0 t :=
      ((hexp_cont.mul hξ).const_mul (1 / γ)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    rw [zero_div, Real.exp_zero, one_mul, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hibp :
      (1 / τΓ) * (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * x s) =
        Real.exp (t / τΓ) * x t - x 0 -
          (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * deriv x s) := by
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ ↦ (hasDerivAt_exp_div τΓ s).congr_deriv (by ring))
      (fun s _ ↦ (hx_diff s).hasDerivAt)
      ((hexp_cont.const_mul (1 / τΓ)).intervalIntegrable 0 t)
      (hdx_cont.intervalIntegrable 0 t)
    rw [zero_div, Real.exp_zero, one_mul,
      show (fun s ↦ ((1 / τΓ) * Real.exp (s / τΓ)) * x s) =
        fun s ↦ (1 / τΓ) * (Real.exp (s / τΓ) * x s) by ext s; ring,
      intervalIntegral.integral_const_mul] at hp
    linarith
  have hdiff_exp :
      Real.exp (t / τΓ) * (y t - x t) =
        (y 0 - x 0) - (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * deriv x s) +
          (1 / γ) * (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * ξ s) := by linarith
  have hmul := congrArg (fun z ↦ ((γ / τΓ) * Real.exp (-t / τΓ)) * z) hdiff_exp
  have hlhs :
      ((γ / τΓ) * Real.exp (-t / τΓ)) * (Real.exp (t / τΓ) * (y t - x t)) =
        (γ / τΓ) * (y t - x t) := by
    calc
      ((γ / τΓ) * Real.exp (-t / τΓ)) * (Real.exp (t / τΓ) * (y t - x t))
          = (γ / τΓ) * (Real.exp (-t / τΓ) * Real.exp (t / τΓ)) * (y t - x t) := by ring
      _ = (γ / τΓ) * Real.exp (-t / τΓ + t / τΓ) * (y t - x t) := by rw [← Real.exp_add]
      _ = (γ / τΓ) * (y t - x t) := by rw [neg_div, neg_add_cancel, Real.exp_zero, mul_one]
  have hi1 :
      ((γ / τΓ) * Real.exp (-t / τΓ)) * (∫ s in (0 : ℝ)..t, Real.exp (s / τΓ) * deriv x s) =
        ∫ s in (0 : ℝ)..t, expMemoryKernel γ τΓ (t - s) * deriv x s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [expMemoryKernel_apply]
    calc
      ((γ / τΓ) * Real.exp (-t / τΓ)) * (Real.exp (s / τΓ) * deriv x s)
          = (γ / τΓ) * (Real.exp (-t / τΓ) * Real.exp (s / τΓ)) * deriv x s := by ring
      _ = (γ / τΓ) * Real.exp (-t / τΓ + s / τΓ) * deriv x s := by rw [← Real.exp_add]
      _ = (γ / τΓ) * Real.exp (-(t - s) / τΓ) * deriv x s := by congr 2; ring
  have hi2 :
      ((γ / τΓ) * Real.exp (-t / τΓ)) *
          ((1 / γ) * (∫ u in (0 : ℝ)..t, Real.exp (u / τΓ) * ξ u)) =
        (1 / τΓ) * ∫ u in (0 : ℝ)..t, Real.exp (-(t - u) / τΓ) * ξ u := by
    have hfactor :
        ((γ / τΓ) * Real.exp (-t / τΓ)) *
            ((1 / γ) * (∫ u in (0 : ℝ)..t, Real.exp (u / τΓ) * ξ u)) =
          (1 / τΓ) * (Real.exp (-t / τΓ) * (∫ u in (0 : ℝ)..t, Real.exp (u / τΓ) * ξ u)) := by
      field_simp [hγ, hτ]
    rw [hfactor, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    calc
      Real.exp (-t / τΓ) * (Real.exp (u / τΓ) * ξ u)
          = (Real.exp (-t / τΓ) * Real.exp (u / τΓ)) * ξ u := by ring
      _ = Real.exp (-t / τΓ + u / τΓ) * ξ u := by rw [← Real.exp_add]
      _ = Real.exp (-(t - u) / τΓ) * ξ u := by congr 2; ring
  have h1 := (SatisfiesMarkovianEmbedding_iff m U₀ L γ τΓ x y ξ t).mp (hme t) |>.1
  rw [(hasDerivAt_embeddingPotential_fst U₀ hL γ hτ (x t) (y t)).deriv,
    ← deriv_bistablePotential U₀ hL (x t)] at h1
  rw [SatisfiesGLE_iff]
  linarith

/-- Fluctuation–Dissipation Theorem covariance verification (`Article.tex:81, 191`): for
`0 \le t' \le t`, `0 < \gamma`, `0 < \tau_\Gamma`, and `0 < k_{\mathrm{B}} T`, combining the
stationary initial-condition variance
`\langle (y(0) - x(0))^2 \rangle = k_{\mathrm{B}} T \tau_\Gamma / \gamma` with the white-noise
integral `\int_0^{t'} 2 k_{\mathrm{B}} T \gamma e^{-(t + t' - 2 s) / \tau_\Gamma}\,ds` recovers
`k_{\mathrm{B}} T\,\Gamma(t - t')`. -/
theorem fdt_covariance_of_whiteNoise {γ τΓ kBT t t' : ℝ}
    (_ht' : 0 ≤ t') (_htt' : t' ≤ t) (hγ : 0 < γ) (hτ : 0 < τΓ) (_hk : 0 < kBT) :
    (γ / τΓ) ^ 2 * (kBT * τΓ / γ) * Real.exp (-(t + t') / τΓ) +
        (1 / τΓ) ^ 2 * ∫ s in (0 : ℝ)..t', 2 * kBT * γ * Real.exp (-(t + t' - 2 * s) / τΓ) =
      kBT * expMemoryKernel γ τΓ (t - t') := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t',
      HasDerivAt (fun u ↦ kBT * γ * τΓ * Real.exp (-(t + t' - 2 * u) / τΓ))
        (2 * kBT * γ * Real.exp (-(t + t' - 2 * s) / τΓ)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ -(t + t' - 2 * u) / τΓ) (2 / τΓ) s := by
      have hlin : HasDerivAt (fun u ↦ -(t + t' - 2 * u)) 2 s := by
        simpa using ((hasDerivAt_id s).const_mul 2).sub_const (t + t')
      simpa [div_eq_mul_inv] using hlin.div_const τΓ
    refine (((Real.hasDerivAt_exp (-(t + t' - 2 * s) / τΓ)).comp s h1).const_mul
      (kBT * γ * τΓ)).congr_deriv ?_
    field_simp [hτ.ne']
  have hcont : Continuous (fun s ↦ 2 * kBT * γ * Real.exp (-(t + t' - 2 * s) / τΓ)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t'),
    expMemoryKernel_apply,
    show -(t + t' - 2 * 0) / τΓ = -(t + t') / τΓ by ring,
    show -(t + t' - 2 * t') / τΓ = -(t - t') / τΓ by ring]
  field_simp [hγ.ne', hτ.ne']
  ring

/-! ### Dimensionless Rescaled Markovian Embedding and 3D Form (Eq. A4) -/

/-- Dimensionless rescaled Markovian embedding equations (Appendix A, Eq. `MER`):
`(\tau_{\mathrm{m}} / \tau_{\mathrm{D}}) \ddot{\tilde{x}}(\tilde{t}) =
-(L / k_{\mathrm{B}} T) U'(L \tilde{x}(\tilde{t})) +
(\tau_{\mathrm{D}} / \tau_\Gamma) (\tilde{y}(\tilde{t}) - \tilde{x}(\tilde{t}))` and
`\dot{\tilde{y}}(\tilde{t}) = -(\tau_{\mathrm{D}} / \tau_\Gamma) \tilde{y}(\tilde{t}) +
(\tau_{\mathrm{D}} / \tau_\Gamma) \tilde{x}(\tilde{t}) + \tilde{\xi}(\tilde{t})`. -/
noncomputable def SatisfiesRescaledMarkovianEmbedding (τm τD τΓ U₀ L kBT : ℝ)
    (xTilde yTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) : Prop :=
  (τm / τD) * deriv (deriv xTilde) tTilde =
      -(L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) +
        (τD / τΓ) * (yTilde tTilde - xTilde tTilde) ∧
    deriv yTilde tTilde =
      -(τD / τΓ) * yTilde tTilde + (τD / τΓ) * xTilde tTilde + ξTilde tTilde

/-- Unfolding of `SatisfiesRescaledMarkovianEmbedding`. -/
theorem SatisfiesRescaledMarkovianEmbedding_def (τm τD τΓ U₀ L kBT : ℝ)
    (xTilde yTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) :
    SatisfiesRescaledMarkovianEmbedding τm τD τΓ U₀ L kBT xTilde yTilde ξTilde tTilde =
      ((τm / τD) * deriv (deriv xTilde) tTilde =
          -(L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) +
            (τD / τΓ) * (yTilde tTilde - xTilde tTilde) ∧
        deriv yTilde tTilde =
          -(τD / τΓ) * yTilde tTilde + (τD / τΓ) * xTilde tTilde + ξTilde tTilde) := by rfl

/-- Equational characterization of `SatisfiesRescaledMarkovianEmbedding`. -/
@[simp, grind =]
theorem SatisfiesRescaledMarkovianEmbedding_iff (τm τD τΓ U₀ L kBT : ℝ)
    (xTilde yTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) :
    SatisfiesRescaledMarkovianEmbedding τm τD τΓ U₀ L kBT xTilde yTilde ξTilde tTilde ↔
      (τm / τD) * deriv (deriv xTilde) tTilde =
          -(L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) +
            (τD / τΓ) * (yTilde tTilde - xTilde tTilde) ∧
        deriv yTilde tTilde =
          -(τD / τΓ) * yTilde tTilde + (τD / τΓ) * xTilde tTilde + ξTilde tTilde := by rfl

/-- Rescaling a solution `(x, y, \xi)` of `SatisfiesMarkovianEmbedding` via
`\tilde{x}(\tilde{t}) = x(\tau_{\mathrm{D}} \tilde{t}) / L`,
`\tilde{y}(\tilde{t}) = y(\tau_{\mathrm{D}} \tilde{t}) / L`, and
`\tilde{\xi}(\tilde{t}) = (\tau_{\mathrm{D}} / (\gamma L)) \xi(\tau_{\mathrm{D}} \tilde{t})`
yields a solution of `SatisfiesRescaledMarkovianEmbedding` (Eq. `MER`). -/
theorem rescaledMarkovianEmbedding_of_markovianEmbedding {m U₀ L γ τΓ kBT : ℝ}
    (hL : L ≠ 0) (hγ : γ ≠ 0) (hk : kBT ≠ 0) (hτ : τΓ ≠ 0)
    {x y ξ : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 1 y) {tTilde : ℝ}
    (hme : SatisfiesMarkovianEmbedding m U₀ L γ τΓ x y ξ (diffusionTime γ L kBT * tTilde)) :
    SatisfiesRescaledMarkovianEmbedding (inertiaTime m γ) (diffusionTime γ L kBT) τΓ U₀ L kBT
      (fun s ↦ x (diffusionTime γ L kBT * s) / L)
      (fun s ↦ y (diffusionTime γ L kBT * s) / L)
      (fun s ↦ (diffusionTime γ L kBT / (γ * L)) * ξ (diffusionTime γ L kBT * s)) tTilde := by
  set τD := diffusionTime γ L kBT
  have hx₁ : Differentiable ℝ x := hx.differentiable two_ne_zero
  have hx₂ : Differentiable ℝ (deriv x) :=
    (contDiff_succ_iff_deriv.mp hx).2.2.differentiable one_ne_zero
  have hy₁ : Differentiable ℝ y := hy.differentiable one_ne_zero
  have hxTilde_eq : (fun s ↦ x (τD * s) / L) = fun s ↦ (1 / L) * x (τD * s) := by ext s; ring
  have hyTilde_eq : (fun s ↦ y (τD * s) / L) = fun s ↦ (1 / L) * y (τD * s) := by ext s; ring
  have hdx2 : deriv (deriv (fun s' ↦ x (τD * s') / L)) tTilde =
      (τD ^ 2 / L) * deriv (deriv x) (τD * tTilde) := by
    rw [hxTilde_eq, secondDeriv_const_mul_comp_mul hx₁ hx₂ (1 / L) τD tTilde]; ring
  have hdy1 : deriv (fun s' ↦ y (τD * s') / L) tTilde =
      (τD / L) * deriv y (τD * tTilde) := by
    rw [hyTilde_eq, deriv_const_mul_comp_mul hy₁ (1 / L) τD tTilde]; ring
  obtain ⟨h1, h2⟩ := (SatisfiesMarkovianEmbedding_iff m U₀ L γ τΓ x y ξ (τD * tTilde)).mp hme
  rw [(hasDerivAt_embeddingPotential_fst U₀ hL γ hτ (x (τD * tTilde)) (y (τD * tTilde))).deriv,
    ← deriv_bistablePotential U₀ hL (x (τD * tTilde))] at h1
  rw [(hasDerivAt_embeddingPotential_snd U₀ L γ hτ (x (τD * tTilde)) (y (τD * tTilde))).deriv] at h2
  have hτD_def : τD = γ * L ^ 2 / kBT := diffusionTime_apply γ L kBT
  rw [SatisfiesRescaledMarkovianEmbedding_iff, mul_div_cancel₀ _ hL, hdx2, hdy1]
  refine ⟨?_, ?_⟩
  · calc
      (inertiaTime m γ / τD) * ((τD ^ 2 / L) * deriv (deriv x) (τD * tTilde))
          = (L / kBT) * (m * deriv (deriv x) (τD * tTilde)) := by
            rw [inertiaTime_apply, hτD_def]; field_simp [hL, hγ, hk]
      _ = (L / kBT) * (-deriv (bistablePotential U₀ L) (x (τD * tTilde)) +
            (γ / τΓ) * (y (τD * tTilde) - x (τD * tTilde))) := by rw [h1]; ring
      _ = -(L / kBT) * deriv (bistablePotential U₀ L) (x (τD * tTilde)) +
            (τD / τΓ) * (y (τD * tTilde) / L - x (τD * tTilde) / L) := by
            rw [hτD_def]; field_simp [hL, hγ, hk, hτ]
  · have hdy_solve : γ * deriv y (τD * tTilde) =
        -(γ / τΓ) * y (τD * tTilde) + (γ / τΓ) * x (τD * tTilde) + ξ (τD * tTilde) := by linarith
    calc
      (τD / L) * deriv y (τD * tTilde)
          = (τD / (γ * L)) * (γ * deriv y (τD * tTilde)) := by field_simp [hL, hγ]
      _ = (τD / (γ * L)) *
            (-(γ / τΓ) * y (τD * tTilde) + (γ / τΓ) * x (τD * tTilde) + ξ (τD * tTilde)) := by
            rw [hdy_solve]
      _ = -(τD / τΓ) * (y (τD * tTilde) / L) + (τD / τΓ) * (x (τD * tTilde) / L) +
            (τD / (γ * L)) * ξ (τD * tTilde) := by field_simp [hL, hγ, hτ]

/-- Equivalent first-order three-dimensional system obtained from Eq. `MER` by introducing the
velocity coordinate `\tilde{z}(\tilde{t}) = \dot{\tilde{x}}(\tilde{t})` (`Article.tex:200`). -/
noncomputable def SatisfiesRescaledEmbedding3D (τm τD τΓ U₀ L kBT : ℝ)
    (xTilde yTilde zTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) : Prop :=
  deriv xTilde tTilde = zTilde tTilde ∧
    deriv zTilde tTilde =
      -(τD / τm) * ((L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde)) +
        (τD ^ 2 / (τm * τΓ)) * (yTilde tTilde - xTilde tTilde) ∧
    deriv yTilde tTilde =
      -(τD / τΓ) * yTilde tTilde + (τD / τΓ) * xTilde tTilde + ξTilde tTilde

/-- Unfolding of `SatisfiesRescaledEmbedding3D`. -/
theorem SatisfiesRescaledEmbedding3D_def (τm τD τΓ U₀ L kBT : ℝ)
    (xTilde yTilde zTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) :
    SatisfiesRescaledEmbedding3D τm τD τΓ U₀ L kBT xTilde yTilde zTilde ξTilde tTilde =
      (deriv xTilde tTilde = zTilde tTilde ∧
        deriv zTilde tTilde =
          -(τD / τm) * ((L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde)) +
            (τD ^ 2 / (τm * τΓ)) * (yTilde tTilde - xTilde tTilde) ∧
        deriv yTilde tTilde =
          -(τD / τΓ) * yTilde tTilde + (τD / τΓ) * xTilde tTilde + ξTilde tTilde) := by rfl

/-- Equational characterization of `SatisfiesRescaledEmbedding3D`. -/
@[simp, grind =]
theorem SatisfiesRescaledEmbedding3D_iff (τm τD τΓ U₀ L kBT : ℝ)
    (xTilde yTilde zTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) :
    SatisfiesRescaledEmbedding3D τm τD τΓ U₀ L kBT xTilde yTilde zTilde ξTilde tTilde ↔
      deriv xTilde tTilde = zTilde tTilde ∧
        deriv zTilde tTilde =
          -(τD / τm) * ((L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde)) +
            (τD ^ 2 / (τm * τΓ)) * (yTilde tTilde - xTilde tTilde) ∧
        deriv yTilde tTilde =
          -(τD / τΓ) * yTilde tTilde + (τD / τΓ) * xTilde tTilde + ξTilde tTilde := by rfl

/-- When `\tau_{\mathrm{m}} \ne 0` and `\tau_{\mathrm{D}} \ne 0`, the second-order rescaled
Markovian embedding system `SatisfiesRescaledMarkovianEmbedding` is equivalent to the
three-dimensional first-order system `SatisfiesRescaledEmbedding3D` with
`\tilde{z} = \dot{\tilde{x}}`. -/
theorem satisfiesRescaledMarkovianEmbedding_iff_3d {τm τD τΓ U₀ L kBT : ℝ}
    (hτm : τm ≠ 0) (hτD : τD ≠ 0) (xTilde yTilde ξTilde : ℝ → ℝ) (tTilde : ℝ) :
    SatisfiesRescaledMarkovianEmbedding τm τD τΓ U₀ L kBT xTilde yTilde ξTilde tTilde ↔
      SatisfiesRescaledEmbedding3D
        τm τD τΓ U₀ L kBT xTilde yTilde (deriv xTilde) ξTilde tTilde := by
  rw [SatisfiesRescaledMarkovianEmbedding_iff, SatisfiesRescaledEmbedding3D_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨rfl, ?_, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  · have hmul := congrArg (fun z ↦ (τD / τm) * z) h1
    calc
      deriv (deriv xTilde) tTilde
          = (τD / τm) * ((τm / τD) * deriv (deriv xTilde) tTilde) := by field_simp [hτm, hτD]
      _ = (τD / τm) * (-(L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) +
            (τD / τΓ) * (yTilde tTilde - xTilde tTilde)) := hmul
      _ = -(τD / τm) * ((L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde)) +
            (τD ^ 2 / (τm * τΓ)) * (yTilde tTilde - xTilde tTilde) := by field_simp [hτm, hτD]
  · have hmul := congrArg (fun z ↦ (τm / τD) * z) h1
    calc
      (τm / τD) * deriv (deriv xTilde) tTilde
          = (τm / τD) *
              (-(τD / τm) * ((L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde)) +
                (τD ^ 2 / (τm * τΓ)) * (yTilde tTilde - xTilde tTilde)) := hmul
      _ = -(L / kBT) * deriv (bistablePotential U₀ L) (L * xTilde tTilde) +
            (τD / τΓ) * (yTilde tTilde - xTilde tTilde) := by field_simp [hτm, hτD]

/-- Counterexample showing why `Article.tex:187` requires `- \nabla_y V(x, y)` rather than the
printed `+ \nabla_y V(x, y)` in Eq. `ME`: for unit parameters `m = U_0 = L = \gamma = \tau_\Gamma =
k_{\mathrm{B}} T = 1` and smooth trajectories `x(t) = t^2 / 2`, `y(t) = 1`, `\xi(t) = -1`, the
literal `+ \nabla_y V(x, y)` equation holds at `t = 0`, whereas the rescaled equation Eq. `MER`
(`SatisfiesRescaledMarkovianEmbedding`) fails. -/
theorem markovianEmbedding_source_sign_counterexample :
    let x : ℝ → ℝ := fun t ↦ (1 / 2) * t ^ 2
    let y : ℝ → ℝ := fun _ ↦ 1
    let ξ : ℝ → ℝ := fun _ ↦ -1
    (1 : ℝ) * deriv (deriv x) 0 =
        -deriv (fun x' ↦ embeddingPotential 1 1 1 1 x' (y 0)) (x 0) ∧
      (0 : ℝ) = -(1 : ℝ) * deriv y 0 +
        deriv (fun y' ↦ embeddingPotential 1 1 1 1 (x 0) y') (y 0) + ξ 0 ∧
      ¬ SatisfiesRescaledMarkovianEmbedding
          (inertiaTime 1 1) (diffusionTime 1 1 1) 1 1 1 1 x y ξ 0 := by
  intro x y ξ
  have hdx : deriv x = fun t ↦ t := by
    ext t
    exact (by simpa [x] using ((hasDerivAt_id t).pow 2).const_mul (1 / 2 : ℝ) :
      HasDerivAt x t t).deriv
  have hddx : deriv (deriv x) 0 = 1 := by rw [hdx]; exact (hasDerivAt_id (0 : ℝ)).deriv
  have hdy : deriv y 0 = 0 := by simp [y]
  have hVx : deriv (fun x' ↦ embeddingPotential 1 1 1 1 x' (y 0)) (x 0) = -1 := by
    simpa [x, y] using
      (hasDerivAt_embeddingPotential_fst 1 one_ne_zero 1 one_ne_zero (x 0) (y 0)).deriv
  have hVy : deriv (fun y' ↦ embeddingPotential 1 1 1 1 (x 0) y') (y 0) = 1 := by simp [x, y]
  refine ⟨by rw [hddx, hVx]; norm_num, by rw [hdy, hVy]; norm_num [ξ], fun hmer ↦ ?_⟩
  have hmer2 := (SatisfiesRescaledMarkovianEmbedding_iff
    (inertiaTime 1 1) (diffusionTime 1 1 1) 1 1 1 1 x y ξ 0).mp hmer |>.2
  rw [diffusionTime_apply, hdy] at hmer2; norm_num [x, y, ξ] at hmer2
end Papers.arxiv_2403_06604
