module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Carrel, "Neural Laplace for learning
   Stochastic Differential Equations", arXiv:2406.04964 (v1), https://arxiv.org/abs/2406.04964v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration

/-!
# Trajectory Laplace Transforms, Brownian Motion, GBM Itô SDE, and Moments

This module formalizes Section 2.2 (*General definitions*, Eq. 1–3), Section 2.3 (*Properties of
Geometric Brownian Motions*, `\label{lemma:gmb}` and `\label{prop:gbm}`), and Remark 3.1 of
Adrien Carrel, *Neural Laplace for learning Stochastic Differential
Equations* (`arXiv:2406.04964v1`):

1. **Deterministic trajectory Laplace transforms (Section 2.2, Eq. 1)**:
   Uses the canonical unilateral complex Laplace transform `LaplaceTransform.laplaceTransform` on
   $[0, \infty)$ for scalar trajectories $x : \mathbb{R} \to \mathbb{R}$, extends it componentwise
   to $D$-dimensional trajectories $\mathbf{x} : \mathbb{R} \to (\mathrm{Fin}\, D \to \mathbb{R})$
   (`vecTrajectoryLaplaceTransform`), and evaluates it on exponential trajectories
   $t \mapsto X_0 e^{\mu t}$ for $\mathrm{Re}(s) > \mu$ (`laplaceTransform_exp_mul`).
2. **Standard Brownian motion properties and GBM Itô SDE (Section 2.2, Eq. 2–3)**:
   Verification on Mathlib's canonical `ProbabilityTheory.IsPreBrownianReal` and
   `ProbabilityTheory.IsBrownianReal` carriers of all properties stated in Section 2.2:
   almost-sure vanishing at $t = 0$, almost-sure path continuity, centeredness
   $\mathbb{E}[B_t] = 0$, marginal Gaussian law $B_t \sim \mathcal{N}(0, t)$, increment law
   $B_t - B_s \sim \mathcal{N}(0, t - s)$ for $s \le t$, independent increments, and covariance
   $\mathrm{Cov}(B_t, B_s) = \min(t, s)$. Also verifies via Itô's formula (`IsItoProcess`) that
   `TauCeti.Probability.geometricBrownianMotion X₀ μ σ B` solves the GBM Itô SDE
   $dX_t = \mu X_t\,dt + \sigma X_t\,dB_t$ (`isItoProcess_geometricBrownianMotion`).
3. **Standard normal moment generating function (Section 2.3, Lemma 2.1 `\label{lemma:gmb}`)**:
   For $Z \sim \mathcal{N}(0, 1)$ (`HasLaw Z (gaussianReal 0 1) P`) and all
   $\lambda \in \mathbb{R}$, $\mathbb{E}[e^{\lambda Z}] = e^{\lambda^2 / 2}$
   (`integral_exp_mul_of_hasLaw_gaussianReal_zero_one`),
   along with the explicit Lebesgue density integral
   $\int_{-\infty}^{+\infty} e^{\lambda x} \frac{1}{\sqrt{2\pi}} e^{-x^2 / 2}\, dx =
   e^{\lambda^2 / 2}$ (`integral_exp_mul_gaussianPDFReal_zero_one`) and scaled Brownian exponential
   moments $\mathbb{E}[e^{\lambda B_t}] = e^{\lambda^2 t / 2}$.
4. **Geometric Brownian Motion moments and two-time correlation (Section 2.3, Proposition 2.2
   `\label{prop:gbm}`)**:
   On `TauCeti.Probability.geometricBrownianMotion X₀ μ σ B`, proves for all $t \ge 0$:
   - $\mathbb{E}[X_t] = X_0 e^{\mu t}$ (`integral_geometricBrownianMotion_eq`),
   - $\mathbb{E}[X_t^2] = X_0^2 e^{(2\mu + \sigma^2)t}$ (`integral_sq_geometricBrownianMotion_eq`),
   - $\mathbb{V}[X_t] = X_0^2 e^{2\mu t}(e^{\sigma^2 t} - 1)$
     (`variance_geometricBrownianMotion_eq`),
   - Two-time cross-moment $\mathbb{E}[X_t X_u] = X_0^2 e^{(\mu + \sigma^2)t + \mu u}$ for
     $0 \le t \le u$ (`integral_mul_geometricBrownianMotion_of_le`) and symmetric covariance
     $\mathrm{Cov}(X_t, X_u) = X_0^2 e^{\mu(t + u)}(e^{\sigma^2 \min(t, u)} - 1)$
     (`covariance_geometricBrownianMotion_eq`).
5. **Deterministic drift ODE and zero-volatility limit (Section 3, Remark 3.1
   `\label{remark:mu}`)**:
   At $\sigma = 0$, $X_t(\omega) = X_0 e^{\mu t}$ solves the linear ODE
   $\frac{dX}{dt}(t) - \mu X(t) = 0$ (`hasDerivAt_geometricBrownianMotion_zero_vol`,
   `deriv_sub_mul_geometricBrownianMotion_zero_vol`) with Laplace transform $\frac{X_0}{s - \mu}$
   for $\mathrm{Re}(s) > \mu$, while for $\sigma \ge 0$ the $L^2$ deviation from the deterministic
   drift trajectory satisfies
   $\mathbb{E}[(X_t - X_0 e^{\mu t})^2] = X_0^2 e^{2\mu t}(e^{\sigma^2 t} - 1) \to 0$ as
   $\sigma \to 0$.

## Main declarations

- `Papers.arxiv_2406_04964.vecTrajectoryLaplaceTransform`,
  `Papers.arxiv_2406_04964.integrableOn_cexp_neg_mul_exp`,
  `Papers.arxiv_2406_04964.laplaceTransform_exp_mul`.
- `Papers.arxiv_2406_04964.brownian_eval_zero_ae_eq_zero`,
  `Papers.arxiv_2406_04964.brownian_ae_continuous`,
  `Papers.arxiv_2406_04964.brownian_integral_eq_zero`,
  `Papers.arxiv_2406_04964.brownian_hasLaw_eval`,
  `Papers.arxiv_2406_04964.brownian_hasLaw_sub_of_le`,
  `Papers.arxiv_2406_04964.brownian_hasIndepIncrements`,
  `Papers.arxiv_2406_04964.brownian_covariance_eq_min`,
  `Papers.arxiv_2406_04964.isItoProcess_geometricBrownianMotion`.
- `Papers.arxiv_2406_04964.integral_exp_mul_of_hasLaw_gaussianReal_zero_one`,
  `Papers.arxiv_2406_04964.integral_exp_mul_gaussianPDFReal_zero_one`,
  `Papers.arxiv_2406_04964.integral_exp_mul_brownian_eval`.
- `Papers.arxiv_2406_04964.integral_geometricBrownianMotion_eq`,
  `Papers.arxiv_2406_04964.integral_sq_geometricBrownianMotion_eq`,
  `Papers.arxiv_2406_04964.variance_geometricBrownianMotion_eq`,
  `Papers.arxiv_2406_04964.integral_mul_geometricBrownianMotion_of_le`,
  `Papers.arxiv_2406_04964.integral_mul_geometricBrownianMotion_eq`,
  `Papers.arxiv_2406_04964.covariance_geometricBrownianMotion_eq`.
- `Papers.arxiv_2406_04964.geometricBrownianMotion_zero_vol_eq`,
  `Papers.arxiv_2406_04964.hasDerivAt_geometricBrownianMotion_zero_vol`,
  `Papers.arxiv_2406_04964.deriv_sub_mul_geometricBrownianMotion_zero_vol`,
  `Papers.arxiv_2406_04964.laplaceTransform_geometricBrownianMotion_zero_vol`,
  `Papers.arxiv_2406_04964.tendsto_variance_geometricBrownianMotion_zero_vol`.

## Source correspondence

Corresponds to `report.tex` (`arXiv:2406.04964v1`):
- Section 2.2, Eq. `(1)` (lines 134–143): `LaplaceTransform.laplaceTransform`,
  `vecTrajectoryLaplaceTransform`, `laplaceTransform_exp_mul`.
- Section 2.2, Brownian motion & GBM SDE Eq. `(2)`–`(3)` (lines 148–175):
  `brownian_eval_zero_ae_eq_zero`, `brownian_ae_continuous`, `brownian_integral_eq_zero`,
  `brownian_hasLaw_eval`, `brownian_hasLaw_sub_of_le`, `brownian_hasIndepIncrements`,
  `brownian_covariance_eq_min`, `isItoProcess_geometricBrownianMotion`.
- Section 2.3, Lemma 2.1 (`\label{lemma:gmb}`, lines 179–192):
  `integral_exp_mul_of_hasLaw_gaussianReal_zero_one`,
  `integral_exp_mul_gaussianPDFReal_zero_one`.
- Section 2.3, Proposition 2.2 (`\label{prop:gbm}`, lines 194–226):
  `integral_geometricBrownianMotion_eq`, `integral_sq_geometricBrownianMotion_eq`,
  `variance_geometricBrownianMotion_eq`, `integral_mul_geometricBrownianMotion_of_le`,
  `covariance_geometricBrownianMotion_eq`.
- Section 3, Remark 3.1 (`\label{remark:mu}`, lines 284–287):
  `geometricBrownianMotion_zero_vol_eq`, `hasDerivAt_geometricBrownianMotion_zero_vol`,
  `deriv_sub_mul_geometricBrownianMotion_zero_vol`,
  `laplaceTransform_geometricBrownianMotion_zero_vol`,
  `tendsto_variance_geometricBrownianMotion_zero_vol`.

## Formalization Notes

None in this module (in `report.tex` Eq. `(2)`, line 166 prints `\sigma X_t B_t` for the Itô
differential `\sigma X_t dB_t`, immediately followed by the exact Itô solution Eq. `(3)` in line
174; in the proof of Lemma 2.1, line 188 drops the factor `e^{\lambda^2/2}` restored in line 189;
and in the proof of Proposition 2.2, line 223 prints `(X_0^2 e^{\mu t})^2` for `(X_0 e^{\mu t})^2`,
while the proposition statement in line 199 and line 224 state the exact formula
`X_0^2 e^{2\mu t}(e^{\sigma^2 t} - 1)`).
-/

public section

namespace Papers.arxiv_2406_04964

open MeasureTheory ProbabilityTheory Filter Set Real Complex TauCeti.Probability
open scoped NNReal ENNReal Topology ProbabilityTheory

noncomputable section

/-! ### Section 2.2: Deterministic trajectory Laplace transforms -/

section TrajectoryLaplace

/-- **$D$-dimensional vector trajectory Laplace transform** (Section 2.2, Eq. 1):
for a $D$-dimensional trajectory $\mathbf{x} : \mathbb{R} \to (\mathrm{Fin}\, D \to \mathbb{R})$
and frequency vector $\mathbf{s} : \mathrm{Fin}\, D \to \mathbb{C}$,
$\mathbf{F}(\mathbf{s})_d = \int_0^\infty e^{-s_d t} x_d(t)\, dt$, defined componentwise via the
canonical unilateral complex Laplace transform `LaplaceTransform.laplaceTransform`. -/
def vecTrajectoryLaplaceTransform {D : ℕ} (x : ℝ → Fin D → ℝ) (s : Fin D → ℂ) : Fin D → ℂ :=
  fun d ↦ LaplaceTransform.laplaceTransform (fun t ↦ x t d) (s d)

/-- Unfolding lemma for `vecTrajectoryLaplaceTransform`. -/
theorem vecTrajectoryLaplaceTransform_def {D : ℕ} (x : ℝ → Fin D → ℝ) (s : Fin D → ℂ) :
    vecTrajectoryLaplaceTransform x s =
      fun d ↦ LaplaceTransform.laplaceTransform (fun t ↦ x t d) (s d) := by rfl

/-- Componentwise evaluation of `vecTrajectoryLaplaceTransform`. -/
@[simp, grind =]
theorem vecTrajectoryLaplaceTransform_apply {D : ℕ} (x : ℝ → Fin D → ℝ) (s : Fin D → ℂ)
    (d : Fin D) :
    vecTrajectoryLaplaceTransform x s d =
      LaplaceTransform.laplaceTransform (fun t ↦ x t d) (s d) := by rfl

/-- Integrability of the complex exponential kernel $t \mapsto e^{-(s - \mu) t}$ on $(0, \infty)$
whenever $\mathrm{Re}(s) > \mu$. -/
private lemma integrableOn_cexp_neg_sub_mul_Ioi (μ : ℝ) {s : ℂ} (hs : μ < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-((s - (μ : ℂ)) * (t : ℂ)))) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -(s.re - μ) < 0) 0)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp]
  apply le_of_eq
  congr 1
  simp [sub_mul]

/-- Integrability of the exponential Laplace integrand $t \mapsto e^{-st} (X_0 e^{\mu t})$ on
$(0, \infty)$ whenever $\mathrm{Re}(s) > \mu$. -/
theorem integrableOn_cexp_neg_mul_exp (X₀ μ : ℝ) {s : ℂ} (hs : μ < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * (t : ℂ)) * ((X₀ * rexp (μ * t) : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := by
  have hrew : (fun t : ℝ ↦ cexp (-s * (t : ℂ)) * ((X₀ * rexp (μ * t) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (X₀ : ℂ) * cexp (-((s - (μ : ℂ)) * (t : ℂ))) := by
    ext t
    push_cast
    calc cexp (-s * (t : ℂ)) * ((X₀ : ℂ) * cexp ((μ : ℂ) * (t : ℂ)))
        = (X₀ : ℂ) * (cexp (-s * (t : ℂ)) * cexp ((μ : ℂ) * (t : ℂ))) := by ring
      _ = (X₀ : ℂ) * cexp (-((s - (μ : ℂ)) * (t : ℂ))) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  rw [hrew]
  exact (integrableOn_cexp_neg_sub_mul_Ioi μ hs).const_mul (X₀ : ℂ)

/-- Exact Laplace transform of the deterministic exponential trajectory $x(t) = X_0 e^{\mu t}$
for $\mathrm{Re}(s) > \mu$:
$$\mathcal{L}\{X_0 e^{\mu \cdot}\}(s) = \frac{X_0}{s - \mu}.$$ -/
theorem laplaceTransform_exp_mul (X₀ μ : ℝ) {s : ℂ} (hs : μ < s.re) :
    LaplaceTransform.laplaceTransform (fun t ↦ X₀ * rexp (μ * t)) s =
      (X₀ : ℂ) / (s - (μ : ℂ)) := by
  rw [LaplaceTransform.laplaceTransform_def]
  have hrew : (fun t : ℝ ↦ cexp (-s * (t : ℂ)) * ((X₀ * rexp (μ * t) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (X₀ : ℂ) * cexp (-((s - (μ : ℂ)) * (t : ℂ))) := by
    ext t
    push_cast
    calc cexp (-s * (t : ℂ)) * ((X₀ : ℂ) * cexp ((μ : ℂ) * (t : ℂ)))
        = (X₀ : ℂ) * (cexp (-s * (t : ℂ)) * cexp ((μ : ℂ) * (t : ℂ))) := by ring
      _ = (X₀ : ℂ) * cexp (-((s - (μ : ℂ)) * (t : ℂ))) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  have hprim : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ -(cexp (-((s - (μ : ℂ)) * (u : ℂ))) / (s - (μ : ℂ))))
      (cexp (-((s - (μ : ℂ)) * (t : ℂ)))) t := by
    intro t
    have hne : s - (μ : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ -((s - (μ : ℂ)) * (u : ℂ))) (-((s - (μ : ℂ)) * 1)) t :=
      (h1.const_mul (s - (μ : ℂ))).neg
    have h3 := (h2.cexp.div_const (s - (μ : ℂ))).neg
    refine h3.congr_deriv ?_
    field_simp [hne]
  have hlim : Tendsto (fun u : ℝ ↦ -(cexp (-((s - (μ : ℂ)) * (u : ℂ))) / (s - (μ : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun u : ℝ ↦ ‖-(cexp (-((s - (μ : ℂ)) * (u : ℂ))) / (s - (μ : ℂ)))‖) =
        fun u : ℝ ↦ rexp (-(s.re - μ) * u) / ‖s - (μ : ℂ)‖ := by
      ext u
      rw [norm_neg, norm_div, Complex.norm_exp]
      congr 2
      simp [sub_mul]
    rw [hnorm]
    have hexp : Tendsto (fun u : ℝ ↦ rexp (-(s.re - μ) * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using hexp.div_const ‖s - (μ : ℂ)‖
  have hint := integrableOn_cexp_neg_sub_mul_Ioi μ hs
  have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hprim t) hint hlim
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, zero_sub, neg_neg] at hIoi
  rw [hrew, integral_const_mul, hIoi, mul_one_div]

end TrajectoryLaplace

/-! ### Section 2.2: Standard Brownian motion properties and GBM Itô SDE -/

section BrownianProperties

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Standard Brownian motion starts at $0$** (Section 2.2, bullet 1):
$B_0 = 0$ almost surely under $P$. -/
theorem brownian_eval_zero_ae_eq_zero (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, B 0 ω = 0 :=
  hB.eval_zero_ae_eq_zero

/-- **Sample-path continuity of Brownian motion** (Section 2.2, bullet 2):
$t \mapsto B_t(\omega)$ is continuous on $\mathbb{R}_+$ for $P$-almost every $\omega \in \Omega$. -/
theorem brownian_ae_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (B · ω) :=
  hB.cont

/-- **Centeredness of standard Brownian motion** (Section 2.2):
for all $t \in \mathbb{R}_+$, $\mathbb{E}[B_t] = 0$. -/
theorem brownian_integral_eq_zero (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, B t ω ∂P = 0 := by
  simpa using (hB.hasLaw_eval t).integral_eq

/-- **Gaussian marginal law of standard Brownian motion** (Section 2.2):
for all $t \in \mathbb{R}_+$, $B_t \sim \mathcal{N}(0, t)$. -/
theorem brownian_hasLaw_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    HasLaw (B t) (gaussianReal 0 t) P :=
  hB.hasLaw_eval t

/-- **Gaussian increment law of Brownian motion** (Section 2.2, bullet 3):
for all $s, t \in \mathbb{R}_+$ with $s \le t$, the increment $B_t - B_s$ has Gaussian law
$\mathcal{N}(0, t - s)$. -/
theorem brownian_hasLaw_sub_of_le (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (B t - B s) (gaussianReal 0 (t - s)) P := by
  have hnndist : nndist t.1 s.1 = t - s := by
    apply NNReal.eq
    change dist (t : ℝ) (s : ℝ) = ((t - s : ℝ≥0) : ℝ)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
      NNReal.coe_sub hst]
  rw [← hnndist]
  exact hB.hasLaw_sub t s

/-- **Independent increments of Brownian motion** (Section 2.2, bullet 4):
for every nondecreasing sequence $t_0 \le t_1 \le \dots \le t_n$ in $\mathbb{R}_+$, the increments
$(B_{t_k} - B_{t_{k-1}})$ are mutually independent. -/
theorem brownian_hasIndepIncrements (hB : IsPreBrownianReal B P) :
    HasIndepIncrements B P :=
  hB.hasIndepIncrements

/-- **Covariance kernel of Brownian motion** (Section 2.2):
for all $s, t \in \mathbb{R}_+$, $\mathrm{Cov}(B_t, B_s) = \min(t, s)$. -/
theorem brownian_covariance_eq_min (hB : IsPreBrownianReal B P) (t s : ℝ≥0) :
    cov[B t, B s; P] = min (t : ℝ) (s : ℝ) :=
  hB.covariance_eval t s

/-- Deterministic linear drift process $t \mapsto c t$ as an Itô process with drift $c$ and zero
diffusion. -/
private lemma isItoProcess_linear_drift {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (c : ℝ) :
    IsItoProcess ℱ B P (fun t _ ↦ c * (t : ℝ)) (fun _ _ ↦ c) 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hAdapt : StronglyAdapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ c * (t : ℝ)) :=
    fun _ ↦ stronglyMeasurable_const
  have hCont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ c * (t : ℝ)) :=
    fun _ ↦ continuous_const.mul NNReal.continuous_coe
  refine ⟨hB, hc, hAdapt.isStronglyPredictable_of_continuous hCont, .of_forall hCont,
    stronglyMeasurable_const,
    .of_forall fun _ T ↦ integrableOn_const
      (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top),
    (TauCeti.locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hB.localItoIntegral_zero_indist hc] with ω h0 t
  simp [h0 t, Measure.real_def, TauCeti.nnvolume_Ioc, mul_comm]

/-- **Geometric Brownian Motion Itô SDE characterization (Section 2.2, Eq. 2–3)**:
using Itô's formula (`IsItoProcess.comp_contDiff`), for any filtered continuous standard Brownian
motion `(ℱ, B, P)` and parameters $X_0, \mu, \sigma \in \mathbb{R}$, the explicit closed-form
process $X_t = X_0 \exp((\mu - \frac{\sigma^2}{2}) t + \sigma B_t)$ solves the linear Itô SDE
$$dX_t = \mu X_t\,dt + \sigma X_t\,dB_t,$$
i.e., $X_t = X_0 + \int_0^t \mu X_u\,du + \int_0^t \sigma X_u\,dB_u$ up to
$P$-indistinguishability. -/
theorem isItoProcess_geometricBrownianMotion {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hBp : IsStronglyPredictable ℱ B) (X₀ μ σ : ℝ) :
    IsItoProcess ℱ B P (geometricBrownianMotion X₀ μ σ B)
      (fun t ω ↦ μ * geometricBrownianMotion X₀ μ σ B t ω)
      (fun t ω ↦ σ * geometricBrownianMotion X₀ μ σ B t ω) := by
  have hlin : IsItoProcess ℱ B P (fun t _ ↦ (μ - σ ^ 2 / 2) * (t : ℝ))
      (fun _ _ ↦ μ - σ ^ 2 / 2) 0 :=
    isItoProcess_linear_drift hB hc (μ - σ ^ 2 / 2)
  have hscale_raw := (IsItoProcess.of_brownian hB hc hBp).comp_contDiff
    ((contDiff_const (c := σ)).mul contDiff_id : ContDiff ℝ 2 fun x : ℝ ↦ σ * x)
  have hd_mul : deriv (fun x : ℝ ↦ σ * x) = fun _ ↦ σ := by
    ext x
    simp
  have hscale : IsItoProcess ℱ B P (fun t ω ↦ σ * B t ω) 0 (fun _ _ ↦ σ) := by
    have hμ0 : (fun (t : ℝ≥0) (ω : Ω) ↦ deriv (fun x : ℝ ↦ σ * x) (B t ω) *
        (0 : ℝ≥0 → Ω → ℝ) t ω +
        (1 / 2) * deriv (deriv (fun x : ℝ ↦ σ * x)) (B t ω) *
          ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) = 0 := by
      ext t ω
      simp
    have hσ0 : (fun (t : ℝ≥0) (ω : Ω) ↦
        deriv (fun x : ℝ ↦ σ * x) (B t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) =
        fun _ _ ↦ σ := by
      ext t ω
      simp [hd_mul]
    rwa [hμ0, hσ0] at hscale_raw
  have hexp_arg : IsItoProcess ℱ B P
      (fun t ω ↦ (μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)
      (fun _ _ ↦ μ - σ ^ 2 / 2) (fun _ _ ↦ σ) := by
    simpa [Pi.add_def] using hlin.add hscale
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ X₀ * rexp x) :=
    contDiff_const.mul Real.contDiff_exp
  have hd_F : deriv (fun x : ℝ ↦ X₀ * rexp x) = fun x ↦ X₀ * rexp x := by
    ext x
    exact ((Real.hasDerivAt_exp x).const_mul X₀).deriv
  have hd2_F : deriv (deriv (fun x : ℝ ↦ X₀ * rexp x)) = fun x ↦ X₀ * rexp x := by
    rw [hd_F]
    exact hd_F
  have hcomp := hexp_arg.comp_contDiff hF
  have hX_eq : (fun (t : ℝ≥0) (ω : Ω) ↦ X₀ * rexp ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) =
      geometricBrownianMotion X₀ μ σ B := by
    ext t ω
    exact (geometricBrownianMotion_def X₀ μ σ B t ω).symm
  have hμ_eq : (fun (t : ℝ≥0) (ω : Ω) ↦
      deriv (fun x : ℝ ↦ X₀ * rexp x) ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) *
        (μ - σ ^ 2 / 2) +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ X₀ * rexp x))
        ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) * σ ^ 2) =
      fun t ω ↦ μ * geometricBrownianMotion X₀ μ σ B t ω := by
    ext t ω
    rw [hd2_F, hd_F, geometricBrownianMotion_def]
    ring
  have hσ_eq : (fun (t : ℝ≥0) (ω : Ω) ↦
      deriv (fun x : ℝ ↦ X₀ * rexp x) ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) * σ) =
      fun t ω ↦ σ * geometricBrownianMotion X₀ μ σ B t ω := by
    ext t ω
    rw [hd_F, geometricBrownianMotion_def]
    ring
  rwa [hX_eq, hμ_eq, hσ_eq] at hcomp

end BrownianProperties

/-! ### Section 2.3: Lemma 2.1 and Proposition 2.2 -/

section MomentsGBM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Lemma 2.1: Moment generating function of a standard normal random
variable**.
If $Z \sim \mathcal{N}(0, 1)$ (`HasLaw Z (gaussianReal 0 1) P`), then for all
$\lambda \in \mathbb{R}$,
$$\mathbb{E}\left[e^{\lambda Z}\right] = \int \omega, \exp(\lambda \cdot Z(\omega))\, \partial P =
\exp\left(\frac{\lambda^2}{2}\right).$$ -/
theorem integral_exp_mul_of_hasLaw_gaussianReal_zero_one {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) (lam : ℝ) :
    ∫ ω, rexp (lam * Z ω) ∂P = rexp (lam ^ 2 / 2) := by
  have h := mgf_gaussianReal hZ lam
  simpa [mgf] using h

/-- **Explicit Gaussian density integral of Lemma 2.1 (`\label{lemma:gmb}`, proof lines 186–191)**:
for all $\lambda \in \mathbb{R}$,
$$\int_{-\infty}^{+\infty} e^{\lambda x} \frac{1}{\sqrt{2\pi}} e^{-\frac{x^2}{2}}\, dx =
e^{\frac{\lambda^2}{2}}.$$ -/
theorem integral_exp_mul_gaussianPDFReal_zero_one (lam : ℝ) :
    ∫ x : ℝ, rexp (lam * x) * ((√(2 * π))⁻¹ * rexp (-x ^ 2 / 2)) = rexp (lam ^ 2 / 2) := by
  have hpdf : ∀ x : ℝ, (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) = gaussianPDFReal 0 1 x := by
    intro x
    simp [gaussianPDFReal]
  simp_rw [hpdf, mul_comm (rexp _), ← smul_eq_mul,
    ← integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  exact integral_exp_mul_of_hasLaw_gaussianReal_zero_one
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1)) lam

/-- **Scaled Brownian exponential moment** (used in Proposition 2.2, lines 208–211 & 220):
for any pre-Brownian motion $B$, $\lambda \in \mathbb{R}$, and $t \in \mathbb{R}_+$,
$$\mathbb{E}\left[e^{\lambda B_t}\right] = e^{\frac{\lambda^2 t}{2}}.$$ -/
theorem integral_exp_mul_brownian_eval (hB : IsPreBrownianReal B P) (lam : ℝ) (t : ℝ≥0) :
    ∫ ω, rexp (lam * B t ω) ∂P = rexp (lam ^ 2 * (t : ℝ) / 2) := by
  have h := mgf_gaussianReal (hB.hasLaw_eval t) lam
  simpa [mgf, mul_comm (t : ℝ)] using h

/-- **Proposition 2.2, Part 1 (`\label{prop:gbm}`, line 198): Expectation of a Geometric Brownian
Motion**.
For a Geometric Brownian Motion $X_t = X_0 \exp((\mu - \sigma^2 / 2)t + \sigma B_t)$ driven by
`hB : IsPreBrownianReal B P`, for all $t \ge 0$,
$$\mathbb{E}[X_t] = X_0 e^{\mu t}.$$ -/
theorem integral_geometricBrownianMotion_eq (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ) (t : ℝ≥0) :
    ∫ ω, geometricBrownianMotion X₀ μ σ B t ω ∂P = X₀ * rexp (μ * (t : ℝ)) :=
  hB.integral_geometricBrownianMotion X₀ μ σ t

/-- **Proposition 2.2, Intermediate second moment (`\label{prop:gbm}`, proof lines 215–220)**:
for a Geometric Brownian Motion $X_t = X_0 \exp((\mu - \sigma^2 / 2)t + \sigma B_t)$, for all
$t \ge 0$,
$$\mathbb{E}[X_t^2] = X_0^2 e^{(2\mu + \sigma^2)t}.$$ -/
theorem integral_sq_geometricBrownianMotion_eq (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ)
    (t : ℝ≥0) :
    ∫ ω, (geometricBrownianMotion X₀ μ σ B t ω) ^ 2 ∂P =
      X₀ ^ 2 * rexp ((2 * μ + σ ^ 2) * (t : ℝ)) := by
  have hsq (ω : Ω) :
      (geometricBrownianMotion X₀ μ σ B t ω) ^ 2 =
        |geometricBrownianMotion X₀ μ σ B t ω| ^ (2 : ℝ) := by
    rw [rpow_two, sq_abs]
  simp_rw [hsq, abs_rpow_geometricBrownianMotion, integral_const_mul,
    hB.integral_exponentialMartingale, mul_one, rpow_two, sq_abs]
  congr 2
  ring

/-- **Proposition 2.2, Part 2 (`\label{prop:gbm}`, line 199): Variance of a Geometric Brownian
Motion**.
For a Geometric Brownian Motion $X_t = X_0 \exp((\mu - \sigma^2 / 2)t + \sigma B_t)$ driven by
`hB : IsPreBrownianReal B P`, for all $t \ge 0$,
$$\mathbb{V}[X_t] = X_0^2 e^{2\mu t} \left(e^{\sigma^2 t} - 1\right).$$ -/
theorem variance_geometricBrownianMotion_eq (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ) (t : ℝ≥0) :
    Var[geometricBrownianMotion X₀ μ σ B t; P] =
      X₀ ^ 2 * rexp (2 * μ * (t : ℝ)) * (rexp (σ ^ 2 * (t : ℝ)) - 1) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmem : MemLp (geometricBrownianMotion X₀ μ σ B t) 2 P :=
    hB.memLp_geometricBrownianMotion X₀ μ σ t ENNReal.ofNat_ne_top
  rw [variance_eq_sub hmem, Pi.pow_def,
    integral_sq_geometricBrownianMotion_eq hB X₀ μ σ t,
    integral_geometricBrownianMotion_eq hB X₀ μ σ t]
  have hexp1 : rexp ((2 * μ + σ ^ 2) * (t : ℝ)) =
      rexp (2 * μ * (t : ℝ)) * rexp (σ ^ 2 * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : (X₀ * rexp (μ * (t : ℝ))) ^ 2 = X₀ ^ 2 * rexp (2 * μ * (t : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hexp1, hexp2]
  ring

/-- Integrability of the two-time product $X_t X_u$ of a Geometric Brownian Motion. -/
theorem integrable_mul_geometricBrownianMotion (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ)
    (t u : ℝ≥0) :
    Integrable (fun ω ↦
      geometricBrownianMotion X₀ μ σ B t ω * geometricBrownianMotion X₀ μ σ B u ω) P :=
  (hB.memLp_geometricBrownianMotion (p := 2) X₀ μ σ t ENNReal.ofNat_ne_top).integrable_mul
    (hB.memLp_geometricBrownianMotion (p := 2) X₀ μ σ u ENNReal.ofNat_ne_top)

/-- **Two-time cross-moment of a Geometric Brownian Motion for $t \le u$**:
$$\mathbb{E}[X_t X_u] = X_0^2 \exp\left((\mu + \sigma^2)t + \mu u\right).$$ -/
theorem integral_mul_geometricBrownianMotion_of_le (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ)
    {t u : ℝ≥0} (htu : t ≤ u) :
    ∫ ω, geometricBrownianMotion X₀ μ σ B t ω * geometricBrownianMotion X₀ μ σ B u ω ∂P =
      X₀ ^ 2 * rexp ((μ + σ ^ 2) * (t : ℝ) + μ * (u : ℝ)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hshift_indep : IndepFun (fun ω ↦ B u ω - B t ω) (B t) P := by
    have h1 := (hB.indepFun_shift t).comp
      (measurable_pi_apply (u - t)) (measurable_pi_apply ⟨t, le_rfl⟩)
    simpa [Function.comp_def, add_tsub_cancel_of_le htu] using h1
  have hindep_exp : IndepFun (fun ω ↦ rexp (2 * σ * B t ω))
      (fun ω ↦ rexp (σ * (B u ω - B t ω))) P := by
    change ((fun x : ℝ ↦ rexp (2 * σ * x)) ∘ B t) ⟂ᵢ[P]
      ((fun x : ℝ ↦ rexp (σ * x)) ∘ fun ω ↦ B u ω - B t ω)
    exact hshift_indep.symm.comp (by fun_prop) (by fun_prop)
  have hfactor : (fun ω ↦
      geometricBrownianMotion X₀ μ σ B t ω * geometricBrownianMotion X₀ μ σ B u ω) =
      fun ω ↦ (X₀ ^ 2 * rexp ((μ - σ ^ 2 / 2) * ((t : ℝ) + (u : ℝ)))) *
        (rexp (2 * σ * B t ω) * rexp (σ * (B u ω - B t ω))) := by
    ext ω
    simp only [geometricBrownianMotion_def]
    calc (X₀ * rexp ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω)) *
          (X₀ * rexp ((μ - σ ^ 2 / 2) * (u : ℝ) + σ * B u ω))
        = X₀ ^ 2 * (rexp ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω) *
            rexp ((μ - σ ^ 2 / 2) * (u : ℝ) + σ * B u ω)) := by ring
      _ = X₀ ^ 2 * rexp (((μ - σ ^ 2 / 2) * ((t : ℝ) + (u : ℝ))) +
            (2 * σ * B t ω + σ * (B u ω - B t ω))) := by
          rw [← Real.exp_add]
          congr 2
          ring
      _ = (X₀ ^ 2 * rexp ((μ - σ ^ 2 / 2) * ((t : ℝ) + (u : ℝ)))) *
            (rexp (2 * σ * B t ω) * rexp (σ * (B u ω - B t ω))) := by
          rw [Real.exp_add, Real.exp_add]
          ring
  have hm1 : AEStronglyMeasurable (fun ω ↦ rexp (2 * σ * B t ω)) P :=
    ((by fun_prop : Measurable fun x : ℝ ↦ rexp (2 * σ * x)).comp_aemeasurable
      (hB.aemeasurable t)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω ↦ rexp (σ * (B u ω - B t ω))) P :=
    ((by fun_prop : Measurable fun x : ℝ ↦ rexp (σ * x)).comp_aemeasurable
      ((hB.aemeasurable u).sub (hB.aemeasurable t))).aestronglyMeasurable
  have hint1 : ∫ ω, rexp (2 * σ * B t ω) ∂P = rexp ((2 * σ) ^ 2 * (t : ℝ) / 2) :=
    integral_exp_mul_brownian_eval hB (2 * σ) t
  have hint2 : ∫ ω, rexp (σ * (B u ω - B t ω)) ∂P = rexp (σ ^ 2 * ((u : ℝ) - (t : ℝ)) / 2) := by
    have hlaw := brownian_hasLaw_sub_of_le hB htu
    have h := mgf_gaussianReal hlaw σ
    simpa [mgf, NNReal.coe_sub htu, mul_comm ((u : ℝ) - (t : ℝ))] using h
  rw [hfactor, integral_const_mul, hindep_exp.integral_fun_mul_eq_mul_integral hm1 hm2,
    hint1, hint2, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- **Symmetric two-time cross-moment of a Geometric Brownian Motion** for all
$t, u \in \mathbb{R}_+$:
$$\mathbb{E}[X_t X_u] = X_0^2 \exp\left(\mu(t + u) + \sigma^2 \min(t, u)\right).$$ -/
theorem integral_mul_geometricBrownianMotion_eq (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ)
    (t u : ℝ≥0) :
    ∫ ω, geometricBrownianMotion X₀ μ σ B t ω * geometricBrownianMotion X₀ μ σ B u ω ∂P =
      X₀ ^ 2 * rexp (μ * ((t : ℝ) + (u : ℝ)) + σ ^ 2 * min (t : ℝ) (u : ℝ)) := by
  rcases le_total t u with htu | hut
  · rw [integral_mul_geometricBrownianMotion_of_le hB X₀ μ σ htu,
      min_eq_left (NNReal.coe_le_coe.mpr htu)]
    congr 2
    ring
  · have hcomm : (fun ω ↦
        geometricBrownianMotion X₀ μ σ B t ω * geometricBrownianMotion X₀ μ σ B u ω) =
        fun ω ↦ geometricBrownianMotion X₀ μ σ B u ω * geometricBrownianMotion X₀ μ σ B t ω := by
      ext ω
      ring
    rw [hcomm, integral_mul_geometricBrownianMotion_of_le hB X₀ μ σ hut,
      min_eq_right (NNReal.coe_le_coe.mpr hut)]
    congr 2
    ring

/-- **Two-time covariance of a Geometric Brownian Motion**:
$$\mathrm{Cov}(X_t, X_u) = X_0^2 e^{\mu(t + u)} \left(e^{\sigma^2 \min(t, u)} - 1\right).$$ -/
theorem covariance_geometricBrownianMotion_eq (hB : IsPreBrownianReal B P) (X₀ μ σ : ℝ)
    (t u : ℝ≥0) :
    cov[geometricBrownianMotion X₀ μ σ B t, geometricBrownianMotion X₀ μ σ B u; P] =
      X₀ ^ 2 * rexp (μ * ((t : ℝ) + (u : ℝ))) * (rexp (σ ^ 2 * min (t : ℝ) (u : ℝ)) - 1) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [covariance_eq_sub
      (hB.memLp_geometricBrownianMotion X₀ μ σ t ENNReal.ofNat_ne_top)
      (hB.memLp_geometricBrownianMotion X₀ μ σ u ENNReal.ofNat_ne_top),
    Pi.mul_def, integral_mul_geometricBrownianMotion_eq hB X₀ μ σ t u,
    integral_geometricBrownianMotion_eq hB X₀ μ σ t,
    integral_geometricBrownianMotion_eq hB X₀ μ σ u,
    Real.exp_add]
  have hexp : rexp (μ * (t : ℝ)) * rexp (μ * (u : ℝ)) = rexp (μ * ((t : ℝ) + (u : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc X₀ ^ 2 * (rexp (μ * ((t : ℝ) + (u : ℝ))) * rexp (σ ^ 2 * min (t : ℝ) (u : ℝ))) -
        X₀ * rexp (μ * (t : ℝ)) * (X₀ * rexp (μ * (u : ℝ)))
      = X₀ ^ 2 * (rexp (μ * ((t : ℝ) + (u : ℝ))) * rexp (σ ^ 2 * min (t : ℝ) (u : ℝ))) -
          X₀ ^ 2 * (rexp (μ * (t : ℝ)) * rexp (μ * (u : ℝ))) := by ring
    _ = X₀ ^ 2 * rexp (μ * ((t : ℝ) + (u : ℝ))) *
          (rexp (σ ^ 2 * min (t : ℝ) (u : ℝ)) - 1) := by
        rw [hexp]
        ring

end MomentsGBM

/-! ### Section 3: Remark 3.1 — Zero-volatility ODE and drift limit -/

section ZeroVolatilityODE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Zero-volatility Geometric Brownian Motion** (Section 3, Remark 3.1 `\label{remark:mu}`):
when $\sigma = 0$, $X_t(\omega) = X_0 e^{\mu t}$ is deterministic and independent of the sample
path $\omega$. -/
theorem geometricBrownianMotion_zero_vol_eq (X₀ μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    geometricBrownianMotion X₀ μ 0 B t ω = X₀ * rexp (μ * (t : ℝ)) := by
  simp [geometricBrownianMotion_def]

/-- **Derivative of the zero-volatility GBM trajectory (Remark 3.1 `\label{remark:mu}`, line
286)**: the deterministic trajectory $x(t) = X_0 e^{\mu t}$ has derivative
$\frac{dx}{dt}(t) = \mu x(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_geometricBrownianMotion_zero_vol (X₀ μ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ X₀ * rexp (μ * u)) (μ * (X₀ * rexp (μ * t))) t := by
  have h := (((hasDerivAt_id' t).const_mul μ).exp).const_mul X₀
  refine h.congr_deriv ?_
  ring

/-- **Deterministic ODE of Remark 3.1 (`\label{remark:mu}`, line 286)**:
the zero-volatility GBM trajectory $x(t) = X_0 e^{\mu t}$ satisfies the linear homogeneous ODE
$\frac{dx}{dt}(t) - \mu x(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem deriv_sub_mul_geometricBrownianMotion_zero_vol (X₀ μ t : ℝ) :
    deriv (fun u : ℝ ↦ X₀ * rexp (μ * u)) t - μ * (X₀ * rexp (μ * t)) = 0 := by
  rw [(hasDerivAt_geometricBrownianMotion_zero_vol X₀ μ t).deriv, sub_self]

/-- **Laplace transform of the zero-volatility GBM trajectory**:
for $\mathrm{Re}(s) > \mu$, the Laplace transform of $t \mapsto X_0 e^{\mu t}$ is
$\frac{X_0}{s - \mu}$. -/
theorem laplaceTransform_geometricBrownianMotion_zero_vol (X₀ μ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) {s : ℂ} (hs : μ < s.re) :
    LaplaceTransform.laplaceTransform
        (fun t : ℝ ↦ geometricBrownianMotion X₀ μ 0 B t.toNNReal ω) s =
      (X₀ : ℂ) / (s - (μ : ℂ)) := by
  rw [LaplaceTransform.laplaceTransform_def, ← laplaceTransform_exp_mul X₀ μ hs,
    LaplaceTransform.laplaceTransform_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp [geometricBrownianMotion_zero_vol_eq, Real.coe_toNNReal t ht.le]

/-- **Small-volatility $L^2$ convergence to the deterministic ODE trajectory
(Section 3, Remark 3.1 `\label{remark:mu}`)**:
for every fixed $X_0, \mu \in \mathbb{R}$ and $t \in \mathbb{R}_+$, as $\sigma \to 0$,
$$\mathbb{V}[X_t] = \mathbb{E}\left[(X_t - X_0 e^{\mu t})^2\right] \longrightarrow 0.$$ -/
theorem tendsto_variance_geometricBrownianMotion_zero_vol (hB : IsPreBrownianReal B P)
    (X₀ μ : ℝ) (t : ℝ≥0) :
    Tendsto (fun σ : ℝ ↦ Var[geometricBrownianMotion X₀ μ σ B t; P]) (𝓝 0) (𝓝 0) := by
  simp_rw [variance_geometricBrownianMotion_eq hB X₀ μ _ t]
  have hcont : Continuous (fun σ : ℝ ↦
      X₀ ^ 2 * rexp (2 * μ * (t : ℝ)) * (rexp (σ ^ 2 * (t : ℝ)) - 1)) := by fun_prop
  simpa using hcont.tendsto 0

end ZeroVolatilityODE

end

end Papers.arxiv_2406_04964
