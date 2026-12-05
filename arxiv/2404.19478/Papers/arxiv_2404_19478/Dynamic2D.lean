module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Shah, R. K. Shishir, Manjaree, Shreya
   Pithva, T. Y. Booritth Balaji, Rahul Agarwal Singh, "Non Gaussian statistics in static and
   dynamic Galton boards", arXiv:2404.19478 (v1), https://arxiv.org/abs/2404.19478. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Dynamic Galton Board: 2D Sinusoidal Forcing, Trajectory Inversion, and Phase Integrals

This module formalizes Section 4.4 (trajectory kinematics, perturbative inversion, spatial Brownian
process, and phase-correlation measure) and Appendix B (`\label{appendix:B}`) of
`arXiv:2404.19478v1` (*Non-Gaussian statistics in static and dynamic Galton Boards*). The 2D
cumulant-generating function derivatives, cumulants, disproofs, and elliptical period averages are
formalized in `Papers.«arxiv-2404.19478».Dynamic2DCumulants`.

## Main declarations

- `Papers.«arxiv-2404.19478».verticalTrajectory`,
  `Papers.«arxiv-2404.19478».strictMono_verticalTrajectory`,
  `Papers.«arxiv-2404.19478».bijective_verticalTrajectory`,
  `Papers.«arxiv-2404.19478».exactInverseTime`,
  `Papers.«arxiv-2404.19478».approxInvKepler`,
  `Papers.«arxiv-2404.19478».abs_approxInvKepler_sub_exact_le`,
  `Papers.«arxiv-2404.19478».approxInverseTime`, and
  `Papers.«arxiv-2404.19478».abs_approxInverseTime_sub_exactInverseTime_le`: 2D vertical
  displacement $y(t)$, strict monotonicity and global bijectivity when $|f_2| < g$, exact arrival
  time $t_{\mathrm{exact}}(y)$, Kepler-type approximate inverse $u - a \sin u$ with equal
  period-averaged slope $1$, and quadratic error bounds both for the forward residual and against
  the true inverse $t_{\mathrm{exact}}(y)$.
- `Papers.«arxiv-2404.19478».singleBallProcess2D`,
  `Papers.«arxiv-2404.19478».integral_singleBallProcess2D`,
  `Papers.«arxiv-2404.19478».covariance_singleBallProcess2D`, and
  `Papers.«arxiv-2404.19478».charFun_map_singleBallProcess2D`: single-trajectory 2D horizontal
  position driven by a spatial Brownian motion $W(y)$, with mean, two-height covariance
  $2 D' \min(y, y')$, and conditional characteristic function (Eqs. (28)–(30)).
- `Papers.«arxiv-2404.19478».phaseShiftFirstOrder`,
  `Papers.«arxiv-2404.19478».abs_phaseShift_sub_phaseShiftFirstOrder_le`,
  `Papers.«arxiv-2404.19478».phaseKernel2D`,
  `Papers.«arxiv-2404.19478».phaseDensity2D`,
  `Papers.«arxiv-2404.19478».phaseMeasure2D`,
  `Papers.«arxiv-2404.19478».isProbabilityMeasure_phaseMeasure2D`,
  `Papers.«arxiv-2404.19478».integral_higherHarmonic_psi_eq_zero`,
  `Papers.«arxiv-2404.19478».integral_phaseKernel2D_psi`, and
  `Papers.«arxiv-2404.19478».integral_phaseKernel2D_firstOrder`: first-order horizontal phase
  expansion in $\beta_2$, bona fide 2D phase probability measure on $(-\pi, \pi]^2$ with uniform
  $(2\pi)^{-1}$ marginals for $|\Gamma| \le 1/2$, vanishing of all $|l| \ge 2$ Fourier harmonics,
  and exact double Fourier–Bessel integral evaluation over $[-\pi, \pi]^2$.
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_19478

/-! ### 1. Vertical Trajectory, Global Bijectivity, and Exact Inverse -/

/-- Vertical trajectory
$y(t) = \gamma g t + \frac{\gamma f_2}{\omega_2}(\sin(\omega_2 t + \psi) - \sin\psi)$
under sinusoidal vertical forcing (Eq. (23), `main.tex:285`). -/
noncomputable def verticalTrajectory (γ g f₂ ω₂ ψ t : ℝ) : ℝ :=
  γ * g * t + (γ * f₂ / ω₂) * (Real.sin (ω₂ * t + ψ) - Real.sin ψ)

/-- Unfolds `verticalTrajectory` to its defining expression. -/
theorem verticalTrajectory_def (γ g f₂ ω₂ ψ t : ℝ) :
    verticalTrajectory γ g f₂ ω₂ ψ t =
      γ * g * t + (γ * f₂ / ω₂) * (Real.sin (ω₂ * t + ψ) - Real.sin ψ) := rfl

/-- At $t = 0$, the vertical displacement vanishes. -/
@[simp]
theorem verticalTrajectory_zero (γ g f₂ ω₂ ψ : ℝ) :
    verticalTrajectory γ g f₂ ω₂ ψ 0 = 0 := by
  simp [verticalTrajectory_def]

/-- Time derivative of the vertical trajectory:
$\frac{\mathrm{d}}{\mathrm{d}t} y(t) = \gamma (g + f_2 \cos(\omega_2 t + \psi))$
for $\omega_2 \ne 0$. -/
theorem hasDerivAt_verticalTrajectory (γ g f₂ ω₂ ψ t : ℝ) (hω₂ : ω₂ ≠ 0) :
    HasDerivAt (verticalTrajectory γ g f₂ ω₂ ψ)
      (γ * (g + f₂ * Real.cos (ω₂ * t + ψ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ γ * g * s) (γ * g) t := by
    simpa using (hasDerivAt_id t).const_mul (γ * g)
  have harg : HasDerivAt (fun s : ℝ ↦ ω₂ * s + ψ) ω₂ t := by
    simpa using ((hasDerivAt_id t).const_mul ω₂).add_const ψ
  have hsin : HasDerivAt (fun s : ℝ ↦ (γ * f₂ / ω₂) * (Real.sin (ω₂ * s + ψ) - Real.sin ψ))
      ((γ * f₂ / ω₂) * (Real.cos (ω₂ * t + ψ) * ω₂)) t :=
    (harg.sin.sub_const (Real.sin ψ)).const_mul (γ * f₂ / ω₂)
  change HasDerivAt (fun s : ℝ ↦ γ * g * s +
      (γ * f₂ / ω₂) * (Real.sin (ω₂ * s + ψ) - Real.sin ψ)) _ t
  convert hlin.add hsin using 1
  field_simp [hω₂]

/-- When $\gamma > 0$, $g > 0$, $\omega_2 \ne 0$, and $|f_2| < g$, the vertical trajectory
$t \mapsto y(t)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_verticalTrajectory (γ g f₂ ω₂ ψ : ℝ)
    (hγ : 0 < γ) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hf₂ : |f₂| < g) :
    StrictMono (verticalTrajectory γ g f₂ ω₂ ψ) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_verticalTrajectory γ g f₂ ω₂ ψ t hω₂).deriv]
  have hbound : |f₂ * Real.cos (ω₂ * t + ψ)| < g := by
    rw [abs_mul]
    calc |f₂| * |Real.cos (ω₂ * t + ψ)|
        ≤ |f₂| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg f₂)
      _ = |f₂| := mul_one _
      _ < g := hf₂
  have hpos : 0 < g + f₂ * Real.cos (ω₂ * t + ψ) := by
    have hlow := (abs_lt.mp hbound).1
    have hg0 : 0 < g := hg
    linarith
  exact mul_pos hγ hpos

/-- Lower Lipschitz (coercivity) bound $\gamma (g - |f_2|) |t_1 - t_2| \le |y(t_1) - y(t_2)|$
for the vertical trajectory when $\gamma > 0$, $g > 0$, $\omega_2 \ne 0$, and $|f_2| \le g$. -/
theorem mul_abs_sub_le_abs_verticalTrajectory_sub (γ g f₂ ω₂ ψ t₁ t₂ : ℝ)
    (hγ : 0 < γ) (hω₂ : ω₂ ≠ 0) :
    γ * (g - |f₂|) * |t₁ - t₂| ≤
      |verticalTrajectory γ g f₂ ω₂ ψ t₁ - verticalTrajectory γ g f₂ ω₂ ψ t₂| := by
  let H : ℝ → ℝ := fun t ↦ verticalTrajectory γ g f₂ ω₂ ψ t - γ * (g - |f₂|) * t
  have hH_deriv (t : ℝ) : HasDerivAt H (γ * (f₂ * Real.cos (ω₂ * t + ψ) + |f₂|)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ γ * (g - |f₂|) * s) (γ * (g - |f₂|)) t := by
      simpa using (hasDerivAt_id t).const_mul (γ * (g - |f₂|))
    convert (hasDerivAt_verticalTrajectory γ g f₂ ω₂ ψ t hω₂).sub hlin using 1
    ring
  have hH_mono : Monotone H := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hH_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hH_deriv t).deriv]
    have hc : -|f₂| ≤ f₂ * Real.cos (ω₂ * t + ψ) := by
      have habs : |f₂ * Real.cos (ω₂ * t + ψ)| ≤ |f₂| := by
        rw [abs_mul]
        calc |f₂| * |Real.cos (ω₂ * t + ψ)|
            ≤ |f₂| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg f₂)
          _ = |f₂| := mul_one _
      exact (abs_le.mp habs).1
    exact mul_nonneg hγ.le (by linarith)
  rcases le_total t₂ t₁ with hle | hle
  · have hm := hH_mono hle
    dsimp only [H] at hm
    have hdiff : γ * (g - |f₂|) * (t₁ - t₂) ≤
        verticalTrajectory γ g f₂ ω₂ ψ t₁ - verticalTrajectory γ g f₂ ω₂ ψ t₂ := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hdiff.trans (le_abs_self _)
  · have hm := hH_mono hle
    dsimp only [H] at hm
    have hdiff : γ * (g - |f₂|) * (t₂ - t₁) ≤
        verticalTrajectory γ g f₂ ω₂ ψ t₂ - verticalTrajectory γ g f₂ ω₂ ψ t₁ := by linarith
    rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm (verticalTrajectory γ g f₂ ω₂ ψ t₁)]
    exact hdiff.trans (le_abs_self _)

/-- Global surjectivity of `verticalTrajectory` onto $\mathbb{R}$ when $\gamma > 0$, $g > 0$, and
$\omega_2 \ne 0$. -/
theorem surjective_verticalTrajectory (γ g f₂ ω₂ ψ : ℝ)
    (hγ : 0 < γ) (hg : 0 < g) (_hω₂ : ω₂ ≠ 0) :
    Function.Surjective (verticalTrajectory γ g f₂ ω₂ ψ) := by
  intro y₀
  let B : ℝ := 2 * (γ * |f₂| / |ω₂|)
  have hB_nn : 0 ≤ B := by positivity
  have hosc (t : ℝ) : |(γ * f₂ / ω₂) * (Real.sin (ω₂ * t + ψ) - Real.sin ψ)| ≤ B := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hγ]
    have hs : |Real.sin (ω₂ * t + ψ) - Real.sin ψ| ≤ 2 := by
      calc |Real.sin (ω₂ * t + ψ) - Real.sin ψ|
          ≤ |Real.sin (ω₂ * t + ψ)| + |Real.sin ψ| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    calc γ * |f₂| / |ω₂| * |Real.sin (ω₂ * t + ψ) - Real.sin ψ|
        ≤ γ * |f₂| / |ω₂| * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = B := by dsimp only [B]; ring
  let t₁ : ℝ := (y₀ - B - 1) / (γ * g)
  let t₂ : ℝ := (y₀ + B + 1) / (γ * g)
  have hγg : 0 < γ * g := mul_pos hγ hg
  have ht12 : t₁ ≤ t₂ :=
    div_le_div_of_nonneg_right (by linarith) hγg.le
  have hy1 : verticalTrajectory γ g f₂ ω₂ ψ t₁ ≤ y₀ := by
    rw [verticalTrajectory_def]
    have hlin : γ * g * t₁ = y₀ - B - 1 := mul_div_cancel₀ _ hγg.ne'
    have hhigh := (abs_le.mp (hosc t₁)).2
    linarith
  have hy2 : y₀ ≤ verticalTrajectory γ g f₂ ω₂ ψ t₂ := by
    rw [verticalTrajectory_def]
    have hlin : γ * g * t₂ = y₀ + B + 1 := mul_div_cancel₀ _ hγg.ne'
    have hlow := (abs_le.mp (hosc t₂)).1
    linarith
  have hcont : ContinuousOn (verticalTrajectory γ g f₂ ω₂ ψ) (Icc t₁ t₂) := by
    unfold verticalTrajectory
    fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc ht12 hcont ⟨hy1, hy2⟩
  exact ⟨t, ht⟩

/-- Global bijectivity of `verticalTrajectory` on $\mathbb{R}$ in the invertible forcing regime
$\gamma > 0$, $g > 0$, $\omega_2 \ne 0$, $|f_2| < g$ (`main.tex:287`). -/
theorem bijective_verticalTrajectory (γ g f₂ ω₂ ψ : ℝ)
    (hγ : 0 < γ) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hf₂ : |f₂| < g) :
    Function.Bijective (verticalTrajectory γ g f₂ ω₂ ψ) :=
  ⟨(strictMono_verticalTrajectory γ g f₂ ω₂ ψ hγ hg hω₂ hf₂).injective,
    surjective_verticalTrajectory γ g f₂ ω₂ ψ hγ hg hω₂⟩

/-- Exact inverse arrival-time function $t_{\mathrm{exact}}(y)$ of `verticalTrajectory` in the
invertible regime $\gamma > 0$, $g > 0$, $\omega_2 \ne 0$, $|f_2| < g$ (`main.tex:287`). -/
noncomputable def exactInverseTime (γ g f₂ ω₂ ψ y : ℝ) : ℝ :=
  if h : 0 < γ ∧ 0 < g ∧ ω₂ ≠ 0 ∧ |f₂| < g then
    (Equiv.ofBijective (verticalTrajectory γ g f₂ ω₂ ψ)
      (bijective_verticalTrajectory γ g f₂ ω₂ ψ h.1 h.2.1 h.2.2.1 h.2.2.2)).symm y
  else y / (γ * g)

/-- Right-inverse identity $y(t_{\mathrm{exact}}(y)) = y$ in the invertible regime. -/
@[simp]
theorem verticalTrajectory_exactInverseTime (γ g f₂ ω₂ ψ y : ℝ)
    (hγ : 0 < γ) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hf₂ : |f₂| < g) :
    verticalTrajectory γ g f₂ ω₂ ψ (exactInverseTime γ g f₂ ω₂ ψ y) = y := by
  unfold exactInverseTime
  split_ifs with h
  · exact Equiv.ofBijective_apply_symm_apply _ _ y
  · exact absurd ⟨hγ, hg, hω₂, hf₂⟩ h

/-- Left-inverse identity $t_{\mathrm{exact}}(y(t)) = t$ in the invertible regime. -/
@[simp]
theorem exactInverseTime_verticalTrajectory (γ g f₂ ω₂ ψ t : ℝ)
    (hγ : 0 < γ) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hf₂ : |f₂| < g) :
    exactInverseTime γ g f₂ ω₂ ψ (verticalTrajectory γ g f₂ ω₂ ψ t) = t := by
  unfold exactInverseTime
  split_ifs with h
  · exact (Equiv.ofBijective _
      (bijective_verticalTrajectory γ g f₂ ω₂ ψ h.1 h.2.1 h.2.2.1 h.2.2.2)).symm_apply_apply t
  · exact absurd ⟨hγ, hg, hω₂, hf₂⟩ h

/-! ### 2. Kepler-Type Perturbative Inversion and True-Inverse Error Bounds -/

/-- First-order Kepler-type approximate inverse $v = u - a \sin u$ to $u = v + a \sin v$
(Eqs. (25)–(26), `main.tex:294,298`). -/
noncomputable def approxInvKepler (a u : ℝ) : ℝ := u - a * Real.sin u

/-- Unfolds `approxInvKepler` to its defining expression. -/
theorem approxInvKepler_def (a u : ℝ) :
    approxInvKepler a u = u - a * Real.sin u := rfl

/-- Residual bound for the first-order Kepler-type inverse:
$|(v + a \sin v) - u| \le a^2$ where $v = u - a \sin u$. -/
theorem abs_approxInvKepler_residual_le (a u : ℝ) :
    |(approxInvKepler a u + a * Real.sin (approxInvKepler a u)) - u| ≤ a ^ 2 := by
  rw [approxInvKepler_def]
  have hdiff : (u - a * Real.sin u + a * Real.sin (u - a * Real.sin u)) - u =
      a * (Real.sin (u - a * Real.sin u) - Real.sin u) := by ring
  rw [hdiff, abs_mul]
  have hsin : |Real.sin (u - a * Real.sin u) - Real.sin u| ≤ |a| := by
    calc |Real.sin (u - a * Real.sin u) - Real.sin u|
        ≤ |(u - a * Real.sin u) - u| := Real.abs_sin_sub_sin_le _ _
      _ = |a| * |Real.sin u| := by rw [sub_sub_cancel_left, abs_neg, abs_mul]
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u) (abs_nonneg a)
      _ = |a| := mul_one _
  calc |a| * |Real.sin (u - a * Real.sin u) - Real.sin u|
      ≤ |a| * |a| := mul_le_mul_of_nonneg_left hsin (abs_nonneg a)
    _ = a ^ 2 := by rw [← sq, sq_abs]

/-- Deviation bound against the true root (`main.tex:301`): if $u = v + a \sin v$ with $|a| < 1$,
then $|(u - a \sin u) - v| \le a^2$ (in fact $|(u - a\sin u) - v| = |a||\sin v - \sin(v + a\sin v)|
\le a^2$). -/
theorem abs_approxInvKepler_sub_exact_le (a v : ℝ) :
    |approxInvKepler a (v + a * Real.sin v) - v| ≤ a ^ 2 := by
  rw [approxInvKepler_def]
  have hdiff : v + a * Real.sin v - a * Real.sin (v + a * Real.sin v) - v =
      a * (Real.sin v - Real.sin (v + a * Real.sin v)) := by ring
  rw [hdiff, abs_mul]
  have hsin : |Real.sin v - Real.sin (v + a * Real.sin v)| ≤ |a| := by
    calc |Real.sin v - Real.sin (v + a * Real.sin v)|
        ≤ |v - (v + a * Real.sin v)| := Real.abs_sin_sub_sin_le _ _
      _ = |a| * |Real.sin v| := by
          rw [show v - (v + a * Real.sin v) = -(a * Real.sin v) by ring, abs_neg, abs_mul]
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) (abs_nonneg a)
      _ = |a| := mul_one _
  calc |a| * |Real.sin v - Real.sin (v + a * Real.sin v)|
      ≤ |a| * |a| := mul_le_mul_of_nonneg_left hsin (abs_nonneg a)
    _ = a ^ 2 := by rw [← sq, sq_abs]

/-- Equal period-averaged slope motivation (`main.tex:302`): both $v \mapsto v + a \sin v$ and
`approxInvKepler a` ($u \mapsto u - a \sin u$) have average derivative $1$ over $[0, 2\pi]$. -/
theorem avg_slope_kepler_eq_one (a : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ v in (0 : ℝ)..(2 * Real.pi), deriv (fun x ↦ x + a * Real.sin x) v) = 1 ∧
      (2 * Real.pi)⁻¹ * (∫ u in (0 : ℝ)..(2 * Real.pi), deriv (approxInvKepler a) u) = 1 := by
  have hd1 : ∀ v : ℝ, deriv (fun x ↦ x + a * Real.sin x) v = 1 + a * Real.cos v := fun v ↦ by
    have h := (hasDerivAt_id v).add ((Real.hasDerivAt_sin v).const_mul a)
    exact h.deriv
  have hd2 : ∀ u : ℝ, deriv (approxInvKepler a) u = 1 - a * Real.cos u := fun u ↦ by
    have h := (hasDerivAt_id u).sub ((Real.hasDerivAt_sin u).const_mul a)
    exact h.deriv
  have hcos : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x) = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · simp_rw [hd1]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((Real.continuous_cos.const_mul a).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos, mul_zero,
      add_zero, sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ hpi]
  · simp_rw [hd2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((Real.continuous_cos.const_mul a).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos, mul_zero,
      sub_zero, sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ hpi]

/-- First-order approximate arrival time $t_{\mathrm{approx}}(y)$ obtained by perturbative
inversion of the vertical trajectory (Eq. (27), `main.tex:308`). -/
noncomputable def approxInverseTime (γ g f₂ ω₂ ψ y : ℝ) : ℝ :=
  (y / (γ * g) + f₂ / (ω₂ * g) * Real.sin ψ) -
    (f₂ / (ω₂ * g)) * Real.sin (ω₂ * y / (γ * g) + ψ)

/-- Unfolds `approxInverseTime` to its defining expression. -/
theorem approxInverseTime_def (γ g f₂ ω₂ ψ y : ℝ) :
    approxInverseTime γ g f₂ ω₂ ψ y =
      (y / (γ * g) + f₂ / (ω₂ * g) * Real.sin ψ) -
        (f₂ / (ω₂ * g)) * Real.sin (ω₂ * y / (γ * g) + ψ) := rfl

private lemma verticalTrajectory_approxInverseTime_sub (γ g f₂ ω₂ ψ y : ℝ)
    (hγ : γ ≠ 0) (hg : g ≠ 0) (hω₂ : ω₂ ≠ 0) :
    verticalTrajectory γ g f₂ ω₂ ψ (approxInverseTime γ g f₂ ω₂ ψ y) - y =
      (γ * f₂ / ω₂) *
        (Real.sin ((ω₂ * y / (γ * g) + ψ) -
            (f₂ / g) * (Real.sin (ω₂ * y / (γ * g) + ψ) - Real.sin ψ)) -
          Real.sin (ω₂ * y / (γ * g) + ψ)) := by
  rw [verticalTrajectory_def, approxInverseTime_def]
  have h1 : γ * g * ((y / (γ * g) + f₂ / (ω₂ * g) * Real.sin ψ) -
      (f₂ / (ω₂ * g)) * Real.sin (ω₂ * y / (γ * g) + ψ)) =
      y + (γ * f₂ / ω₂) * Real.sin ψ - (γ * f₂ / ω₂) * Real.sin (ω₂ * y / (γ * g) + ψ) := by
    field_simp [hγ, hg, hω₂]
  have h2 : ω₂ * ((y / (γ * g) + f₂ / (ω₂ * g) * Real.sin ψ) -
      (f₂ / (ω₂ * g)) * Real.sin (ω₂ * y / (γ * g) + ψ)) + ψ =
      (ω₂ * y / (γ * g) + ψ) - (f₂ / g) * (Real.sin (ω₂ * y / (γ * g) + ψ) - Real.sin ψ) := by
    field_simp [hγ, hg, hω₂]; ring
  rw [h1, h2]; ring

/-- Sharp phase-dependent residual bound for `approxInverseTime`:
$|y(t_{\mathrm{approx}}(y)) - y| \le \frac{|\gamma| f_2^2}{|\omega_2| |g|}
|\sin(\frac{\omega_2 y}{\gamma g} + \psi) - \sin\psi|$. -/
theorem abs_verticalTrajectory_approxInverseTime_sub_le_sin (γ g f₂ ω₂ ψ y : ℝ)
    (hγ : γ ≠ 0) (hg : g ≠ 0) (hω₂ : ω₂ ≠ 0) :
    |verticalTrajectory γ g f₂ ω₂ ψ (approxInverseTime γ g f₂ ω₂ ψ y) - y| ≤
      |γ| * f₂ ^ 2 / (|ω₂| * |g|) *
        |Real.sin (ω₂ * y / (γ * g) + ψ) - Real.sin ψ| := by
  rw [verticalTrajectory_approxInverseTime_sub γ g f₂ ω₂ ψ y hγ hg hω₂, abs_mul, abs_div, abs_mul]
  set u := ω₂ * y / (γ * g) + ψ
  have hsin : |Real.sin (u - (f₂ / g) * (Real.sin u - Real.sin ψ)) - Real.sin u| ≤
      (|f₂| / |g|) * |Real.sin u - Real.sin ψ| := by
    calc |Real.sin (u - (f₂ / g) * (Real.sin u - Real.sin ψ)) - Real.sin u|
        ≤ |(u - (f₂ / g) * (Real.sin u - Real.sin ψ)) - u| := Real.abs_sin_sub_sin_le _ _
      _ = (|f₂| / |g|) * |Real.sin u - Real.sin ψ| := by
          rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_div]
  calc |γ| * |f₂| / |ω₂| *
          |Real.sin (u - (f₂ / g) * (Real.sin u - Real.sin ψ)) - Real.sin u|
      ≤ |γ| * |f₂| / |ω₂| * ((|f₂| / |g|) * |Real.sin u - Real.sin ψ|) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = |γ| * f₂ ^ 2 / (|ω₂| * |g|) * |Real.sin u - Real.sin ψ| := by
        rw [← sq_abs f₂]; ring

/-- Uniform quadratic residual bound for `approxInverseTime`:
$|y(t_{\mathrm{approx}}(y)) - y| \le \frac{2 |\gamma| f_2^2}{|\omega_2| |g|}$. -/
theorem abs_verticalTrajectory_approxInverseTime_sub_le (γ g f₂ ω₂ ψ y : ℝ)
    (hγ : γ ≠ 0) (hg : g ≠ 0) (hω₂ : ω₂ ≠ 0) :
    |verticalTrajectory γ g f₂ ω₂ ψ (approxInverseTime γ g f₂ ω₂ ψ y) - y| ≤
      2 * |γ| * f₂ ^ 2 / (|ω₂| * |g|) := by
  have hsin2 : |Real.sin (ω₂ * y / (γ * g) + ψ) - Real.sin ψ| ≤ 2 := by
    calc |Real.sin (ω₂ * y / (γ * g) + ψ) - Real.sin ψ|
        ≤ |Real.sin (ω₂ * y / (γ * g) + ψ)| + |Real.sin ψ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  calc |verticalTrajectory γ g f₂ ω₂ ψ (approxInverseTime γ g f₂ ω₂ ψ y) - y|
      ≤ |γ| * f₂ ^ 2 / (|ω₂| * |g|) *
          |Real.sin (ω₂ * y / (γ * g) + ψ) - Real.sin ψ| :=
        abs_verticalTrajectory_approxInverseTime_sub_le_sin γ g f₂ ω₂ ψ y hγ hg hω₂
    _ ≤ |γ| * f₂ ^ 2 / (|ω₂| * |g|) * 2 :=
        mul_le_mul_of_nonneg_left hsin2 (by positivity)
    _ = 2 * |γ| * f₂ ^ 2 / (|ω₂| * |g|) := by ring

/-- Quadratic deviation bound between `approxInverseTime` and the true arrival time
`exactInverseTime` (`main.tex:301`):
$|t_{\mathrm{approx}}(y) - t_{\mathrm{exact}}(y)| \le \frac{2 f_2^2}{|\omega_2| g (g - |f_2|)}$
for $\gamma > 0$, $g > 0$, $\omega_2 \ne 0$, and $|f_2| < g$. -/
theorem abs_approxInverseTime_sub_exactInverseTime_le (γ g f₂ ω₂ ψ y : ℝ)
    (hγ : 0 < γ) (hg : 0 < g) (hω₂ : ω₂ ≠ 0) (hf₂ : |f₂| < g) :
    |approxInverseTime γ g f₂ ω₂ ψ y - exactInverseTime γ g f₂ ω₂ ψ y| ≤
      2 * f₂ ^ 2 / (|ω₂| * g * (g - |f₂|)) := by
  have hcoerc := mul_abs_sub_le_abs_verticalTrajectory_sub γ g f₂ ω₂ ψ
    (approxInverseTime γ g f₂ ω₂ ψ y) (exactInverseTime γ g f₂ ω₂ ψ y) hγ hω₂
  rw [verticalTrajectory_exactInverseTime γ g f₂ ω₂ ψ y hγ hg hω₂ hf₂] at hcoerc
  have hres := abs_verticalTrajectory_approxInverseTime_sub_le γ g f₂ ω₂ ψ y hγ.ne' hg.ne' hω₂
  rw [abs_of_pos hγ, abs_of_pos hg] at hres
  have hpos_gap : 0 < g - |f₂| := sub_pos.mpr hf₂
  have hpos_coef : 0 < γ * (g - |f₂|) := mul_pos hγ hpos_gap
  rw [le_div_iff₀ (mul_pos (mul_pos (abs_pos.mpr hω₂) hg) hpos_gap)]
  have hcomb : γ * (g - |f₂|) *
      |approxInverseTime γ g f₂ ω₂ ψ y - exactInverseTime γ g f₂ ω₂ ψ y| ≤
      2 * γ * f₂ ^ 2 / (|ω₂| * g) := hcoerc.trans hres
  rw [le_div_iff₀ (mul_pos (abs_pos.mpr hω₂) hg)] at hcomb
  have hγ_cancel : γ *
      (|approxInverseTime γ g f₂ ω₂ ψ y - exactInverseTime γ g f₂ ω₂ ψ y| *
        (|ω₂| * g * (g - |f₂|))) ≤ γ * (2 * f₂ ^ 2) := by
    calc γ * (|approxInverseTime γ g f₂ ω₂ ψ y - exactInverseTime γ g f₂ ω₂ ψ y| *
            (|ω₂| * g * (g - |f₂|)))
        = γ * (g - |f₂|) *
            |approxInverseTime γ g f₂ ω₂ ψ y - exactInverseTime γ g f₂ ω₂ ψ y| *
            (|ω₂| * g) := by ring
      _ ≤ 2 * γ * f₂ ^ 2 := hcomb
      _ = γ * (2 * f₂ ^ 2) := by ring
  exact le_of_mul_le_mul_left hγ_cancel hγ

/-! ### 3. 2D Single-Trajectory Spatial Brownian Realization (Eqs. (28)–(30)) -/

/-- Horizontal position
$x_{\varphi,\psi}(y)(\omega_s) = \frac{\gamma f_1}{\omega_1}(\cos\varphi -
\cos(\omega_1 t(y) + \varphi)) + \sqrt{2 D'}\,W_y(\omega_s)$
of a single ball parameterized by fall height $y \ge 0$ and spatial Wiener process $W(y)$
(Eqs. (28)–(29), `main.tex:314–321`). -/
noncomputable def singleBallProcess2D {Ω : Type*} (D' γ f₁ ω₁ φ : ℝ) (tOfY : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (y : ℝ≥0) (ω_s : Ω) : ℝ :=
  (γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY y + φ)) + Real.sqrt (2 * D') * W y ω_s

theorem singleBallProcess2D_def {Ω : Type*} (D' γ f₁ ω₁ φ : ℝ) (tOfY : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (y : ℝ≥0) (ω_s : Ω) :
    singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y ω_s =
      (γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY y + φ)) +
        Real.sqrt (2 * D') * W y ω_s := rfl

/-- Mean $\langle x_{\varphi,\psi}(y) \rangle =
\frac{\gamma f_1}{\omega_1}(\cos\varphi - \cos(\omega_1 t(y) + \varphi))$ of the 2D trajectory
(Eq. (29a), `main.tex:320`, with the integral sign of Eq. (22) matching Appendix B Eq. (B.1)). -/
theorem integral_singleBallProcess2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (D' γ f₁ ω₁ φ : ℝ) (tOfY : ℝ → ℝ) (y : ℝ≥0) :
    P[singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y] =
      (γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY y + φ)) := by
  let m : ℝ := (γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY y + φ))
  have hint : Integrable (fun ω_s ↦ Real.sqrt (2 * D') * W y ω_s) P :=
    (hW.integrable_eval y).const_mul (Real.sqrt (2 * D'))
  have h1 : P[singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y] =
      P[fun _ : Ω ↦ m] + P[fun ω_s ↦ Real.sqrt (2 * D') * W y ω_s] :=
    integral_add (integrable_const m) hint
  rw [h1, integral_const, probReal_univ, one_smul, integral_const_mul, hW.integral_eval y,
    mul_zero, add_zero]

/-- Two-height covariance $\mathrm{Cov}(x_{\varphi,\psi}(y), x_{\varphi,\psi}(y')) =
2 D' \min(y, y')$ of the 2D spatial Brownian trajectory for $D' \ge 0$ (Eq. (29b),
`main.tex:321`). -/
theorem covariance_singleBallProcess2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {D' : ℝ} (hD' : 0 ≤ D') (γ f₁ ω₁ φ : ℝ) (tOfY : ℝ → ℝ) (y y' : ℝ≥0) :
    cov[singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y,
      singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y'; P] =
      2 * D' * min (y : ℝ) (y' : ℝ) := by
  let m : ℝ≥0 → ℝ := fun u ↦ (γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY u + φ))
  have hy : Integrable (fun ω_s ↦ Real.sqrt (2 * D') * W y ω_s) P :=
    (hW.integrable_eval y).const_mul (Real.sqrt (2 * D'))
  have hy' : Integrable (fun ω_s ↦ Real.sqrt (2 * D') * W y' ω_s) P :=
    (hW.integrable_eval y').const_mul (Real.sqrt (2 * D'))
  change cov[fun ω_s ↦ m y + Real.sqrt (2 * D') * W y ω_s,
    fun ω_s ↦ m y' + Real.sqrt (2 * D') * W y' ω_s; P] = _
  rw [covariance_const_add_left hy, covariance_const_add_right hy',
    covariance_const_mul_left, covariance_const_mul_right, hW.covariance_eval y y']
  have hsq : Real.sqrt (2 * D') * Real.sqrt (2 * D') = 2 * D' :=
    Real.mul_self_sqrt (by positivity)
  rw [← mul_assoc, hsq, NNReal.coe_min]

/-- Conditional single-trajectory characteristic function
$\widetilde{p}_{\varphi,\psi}(k, y) = e^{i k \langle x_{\varphi,\psi}(y) \rangle} e^{-D' k^2 y}$
for $D' \ge 0$ (`main.tex:325`). -/
theorem charFun_map_singleBallProcess2D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {D' : ℝ} (hD' : 0 ≤ D') (γ f₁ ω₁ φ : ℝ) (tOfY : ℝ → ℝ) (y : ℝ≥0) (k : ℝ) :
    charFun (P.map (singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y)) k =
      Complex.exp (Complex.I * (k : ℂ) *
        ((γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY y + φ)) : ℂ)) *
        Complex.exp (-(D' : ℂ) * (k : ℂ) ^ 2 * (y : ℂ)) := by
  let a : ℝ := (γ * f₁ / ω₁) * (Real.cos φ - Real.cos (ω₁ * tOfY y + φ))
  let b : ℝ := Real.sqrt (2 * D')
  have hcomp : singleBallProcess2D D' γ f₁ ω₁ φ tOfY W y = (fun x : ℝ ↦ a + b * x) ∘ W y := rfl
  have hlin_ae : AEMeasurable (fun x : ℝ ↦ a + b * x) (P.map (W y)) :=
    (by fun_prop : Measurable fun x : ℝ ↦ a + b * x).aemeasurable
  have hmap_comp : P.map ((fun x : ℝ ↦ a + b * x) ∘ W y) =
      (P.map (W y)).map (fun x : ℝ ↦ a + b * x) :=
    (AEMeasurable.map_map_of_aemeasurable hlin_ae (hW.aemeasurable y)).symm
  rw [hcomp, hmap_comp, (hW.hasLaw_eval y).map_eq,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
    charFun_gaussianReal]
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  dsimp only [b, a]
  rw [Real.sq_sqrt (by positivity), ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-! ### 4. First-Order Phase Expansion, Phase Correlation Measure, and Double Integral -/

/-- First-order expansion in $\beta_2$ of the horizontal phase displacement
$\beta_1 (\cos\varphi - \cos(\omega_1 t_{\mathrm{approx}}(y) + \varphi))$ (Appendix B, Eq.
(B.1)). -/
noncomputable def phaseShiftFirstOrder (σ₁ σ₂ β₁ β₂ φ ψ y : ℝ) : ℝ :=
  β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)) +
    σ₁ * β₁ * β₂ * Real.sin (φ + σ₁ * y) * (Real.sin ψ - Real.sin (ψ + σ₂ * y))

/-- Unfolds `phaseShiftFirstOrder` to its defining expression. -/
theorem phaseShiftFirstOrder_def (σ₁ σ₂ β₁ β₂ φ ψ y : ℝ) :
    phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y =
      β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)) +
        σ₁ * β₁ * β₂ * Real.sin (φ + σ₁ * y) * (Real.sin ψ - Real.sin (ψ + σ₂ * y)) := rfl

private lemma abs_cos_add_sub_cos_add_sin_mul_le (α h : ℝ) :
    |Real.cos (α + h) - Real.cos α + h * Real.sin α| ≤ h ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.cos t - Real.cos α + (t - α) * Real.sin α
  have hd : ∀ x ∈ segment ℝ α (α + h), HasDerivWithinAt g (-Real.sin x + Real.sin α)
      (segment ℝ α (α + h)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t - Real.cos α) (-Real.sin x) x :=
      (Real.hasDerivAt_cos x).sub_const (Real.cos α)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - α) * Real.sin α) (1 * Real.sin α) x :=
      ((hasDerivAt_id x).sub_const α).mul_const (Real.sin α)
    convert (h1.add h2).hasDerivWithinAt using 1
    ring
  have hbound : ∀ x ∈ segment ℝ α (α + h), ‖-Real.sin x + Real.sin α‖ ≤ |h| := by
    intro x hx
    rw [Real.norm_eq_abs, show -Real.sin x + Real.sin α = -(Real.sin x - Real.sin α) by ring,
      abs_neg]
    obtain ⟨a, b, _, hb, hab, rfl⟩ := hx
    have hsub : a • α + b • (α + h) - α = b * h := by
      rw [smul_eq_mul, smul_eq_mul]; linear_combination α * hab
    have hle : |a • α + b • (α + h) - α| ≤ |h| := by
      rw [hsub, abs_mul, abs_of_nonneg hb]; nlinarith [abs_nonneg h]
    exact (Real.abs_sin_sub_sin_le _ α).trans hle
  have hmvt := (convex_segment α (α + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (left_mem_segment ℝ α (α + h)) (right_mem_segment ℝ α (α + h))
  have hg0 : g α = 0 := by simp [g]
  have hg1 : g (α + h) = Real.cos (α + h) - Real.cos α + h * Real.sin α := by
    simp [g, add_sub_cancel_left]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  calc |Real.cos (α + h) - Real.cos α + h * Real.sin α| ≤ |h| * |h| := hmvt
    _ = h ^ 2 := by rw [← sq, sq_abs]

/-- Second-order remainder bound for the first-order horizontal phase expansion. -/
theorem abs_phaseShift_sub_phaseShiftFirstOrder_le (γ g f₁ f₂ ω₁ ω₂ φ ψ y : ℝ)
    (hγ : γ ≠ 0) (hg : g ≠ 0) (hω₂ : ω₂ ≠ 0) :
    let σ₁ := ω₁ / (γ * g)
    let σ₂ := ω₂ / (γ * g)
    let β₁ := γ * f₁ / ω₁
    let β₂ := γ * f₂ / ω₂
    |β₁ * (Real.cos φ - Real.cos (ω₁ * approxInverseTime γ g f₂ ω₂ ψ y + φ)) -
        phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y| ≤
      |β₁| * σ₁ ^ 2 * β₂ ^ 2 * (Real.sin ψ - Real.sin (ψ + σ₂ * y)) ^ 2 := by
  dsimp only
  set σ₁ := ω₁ / (γ * g)
  set σ₂ := ω₂ / (γ * g)
  set β₁ := γ * f₁ / ω₁
  set β₂ := γ * f₂ / ω₂
  set α := φ + σ₁ * y
  set Δ := σ₁ * β₂ * (Real.sin ψ - Real.sin (ψ + σ₂ * y))
  have harg : ω₁ * approxInverseTime γ g f₂ ω₂ ψ y + φ = α + Δ := by
    rw [approxInverseTime_def,
      show ω₂ * y / (γ * g) + ψ = ψ + σ₂ * y by dsimp only [σ₂]; ring]
    dsimp only [α, Δ, σ₁, σ₂, β₂]
    field_simp [hγ, hg, hω₂]; ring
  rw [harg, phaseShiftFirstOrder_def]
  have hdiff : β₁ * (Real.cos φ - Real.cos (α + Δ)) -
      (β₁ * (Real.cos φ - Real.cos α) + σ₁ * β₁ * β₂ * Real.sin α *
        (Real.sin ψ - Real.sin (ψ + σ₂ * y))) =
      -β₁ * (Real.cos (α + Δ) - Real.cos α + Δ * Real.sin α) := by
    dsimp only [Δ]; ring
  rw [hdiff, abs_mul, abs_neg]
  calc |β₁| * |Real.cos (α + Δ) - Real.cos α + Δ * Real.sin α|
      ≤ |β₁| * Δ ^ 2 :=
        mul_le_mul_of_nonneg_left (abs_cos_add_sub_cos_add_sin_mul_le α Δ) (abs_nonneg β₁)
    _ = |β₁| * σ₁ ^ 2 * β₂ ^ 2 * (Real.sin ψ - Real.sin (ψ + σ₂ * y)) ^ 2 := by
        dsimp only [Δ]; ring

/-- Uniform $O(\beta_2^2)$ remainder bound for the first-order horizontal phase expansion. -/
theorem abs_phaseShift_sub_phaseShiftFirstOrder_le_const (γ g f₁ f₂ ω₁ ω₂ φ ψ y : ℝ)
    (hγ : γ ≠ 0) (hg : g ≠ 0) (hω₂ : ω₂ ≠ 0) :
    let σ₁ := ω₁ / (γ * g)
    let σ₂ := ω₂ / (γ * g)
    let β₁ := γ * f₁ / ω₁
    let β₂ := γ * f₂ / ω₂
    |β₁ * (Real.cos φ - Real.cos (ω₁ * approxInverseTime γ g f₂ ω₂ ψ y + φ)) -
        phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y| ≤
      4 * |β₁| * σ₁ ^ 2 * β₂ ^ 2 := by
  dsimp only
  set σ₁ := ω₁ / (γ * g)
  set σ₂ := ω₂ / (γ * g)
  set β₁ := γ * f₁ / ω₁
  set β₂ := γ * f₂ / ω₂
  have hsin2 : (Real.sin ψ - Real.sin (ψ + σ₂ * y)) ^ 2 ≤ 4 := by
    have habs : |Real.sin ψ - Real.sin (ψ + σ₂ * y)| ≤ 2 := by
      calc |Real.sin ψ - Real.sin (ψ + σ₂ * y)|
          ≤ |Real.sin ψ| + |Real.sin (ψ + σ₂ * y)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        _ = 2 := by norm_num
    nlinarith [abs_nonneg (Real.sin ψ - Real.sin (ψ + σ₂ * y)),
      sq_abs (Real.sin ψ - Real.sin (ψ + σ₂ * y))]
  calc |β₁ * (Real.cos φ - Real.cos (ω₁ * approxInverseTime γ g f₂ ω₂ ψ y + φ)) -
          phaseShiftFirstOrder σ₁ σ₂ β₁ β₂ φ ψ y|
      ≤ |β₁| * σ₁ ^ 2 * β₂ ^ 2 * (Real.sin ψ - Real.sin (ψ + σ₂ * y)) ^ 2 :=
        abs_phaseShift_sub_phaseShiftFirstOrder_le γ g f₁ f₂ ω₁ ω₂ φ ψ y hγ hg hω₂
    _ ≤ |β₁| * σ₁ ^ 2 * β₂ ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hsin2 (by positivity)
    _ = 4 * |β₁| * σ₁ ^ 2 * β₂ ^ 2 := by ring

/-- First-harmonic phase-correlation kernel
$G_0 + G_1 e^{-i(\varphi - \psi)} + G_{-1} e^{i(\varphi - \psi)}$. -/
noncomputable def phaseKernel2D (G₀ G₁ Gneg1 : ℂ) (φ ψ : ℝ) : ℂ :=
  G₀ + G₁ * Complex.exp (-Complex.I * (φ - ψ)) + Gneg1 * Complex.exp (Complex.I * (φ - ψ))

/-- Unfolds `phaseKernel2D` to its defining expression. -/
theorem phaseKernel2D_def (G₀ G₁ Gneg1 : ℂ) (φ ψ : ℝ) :
    phaseKernel2D G₀ G₁ Gneg1 φ ψ =
      G₀ + G₁ * Complex.exp (-Complex.I * (φ - ψ)) +
        Gneg1 * Complex.exp (Complex.I * (φ - ψ)) := rfl

private lemma cexp_ofReal_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Normalized real 2D phase correlation density
$\rho_{\Gamma,\delta}(\varphi, \psi) = (2\pi)^{-2}(1 + 2\Gamma \cos(\varphi - \psi - \delta))$
on $(-\pi, \pi]^2$ (`main.tex:272–273, 331`). -/
noncomputable def phaseDensity2D (Γ δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * (1 + 2 * Γ * Real.cos (p.1 - p.2 - δ))

theorem phaseDensity2D_def (Γ δ : ℝ) (p : ℝ × ℝ) :
    phaseDensity2D Γ δ p = ((2 * Real.pi) ^ 2)⁻¹ * (1 + 2 * Γ * Real.cos (p.1 - p.2 - δ)) := rfl

/-- Hermitian Fourier parameterization equivalence: for $G_0 = (2\pi)^{-2}$,
$G_1 = G_0 \Gamma e^{i\delta}$, and $G_{-1} = G_0 \Gamma e^{-i\delta}$, `phaseKernel2D` equals the
real density `phaseDensity2D Γ δ (φ, ψ)`. -/
theorem phaseKernel2D_eq_phaseDensity2D (Γ δ φ ψ : ℝ) :
    let G₀ : ℂ := (((2 * Real.pi) ^ 2)⁻¹ : ℝ)
    phaseKernel2D G₀ (G₀ * (Γ : ℂ) * Complex.exp (Complex.I * δ))
      (G₀ * (Γ : ℂ) * Complex.exp (-Complex.I * δ)) φ ψ =
      (phaseDensity2D Γ δ (φ, ψ) : ℂ) := by
  dsimp only
  rw [phaseKernel2D_def, phaseDensity2D_def]
  have he1 : Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (-Complex.I * ((φ : ℂ) - (ψ : ℂ))) =
      Complex.exp (((-(φ - ψ - δ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (-Complex.I * (δ : ℂ)) * Complex.exp (Complex.I * ((φ : ℂ) - (ψ : ℂ))) =
      Complex.exp (((φ - ψ - δ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul1 : (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * (Γ : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) *
      Complex.exp (-Complex.I * ((φ : ℂ) - (ψ : ℂ))) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * (Γ : ℂ) *
        (Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (-Complex.I * ((φ : ℂ) - (ψ : ℂ)))) := by
    ring
  have hmul2 : (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * (Γ : ℂ) * Complex.exp (-Complex.I * (δ : ℂ)) *
      Complex.exp (Complex.I * ((φ : ℂ) - (ψ : ℂ))) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * (Γ : ℂ) *
        (Complex.exp (-Complex.I * (δ : ℂ)) * Complex.exp (Complex.I * ((φ : ℂ) - (ψ : ℂ)))) := by
    ring
  rw [hmul1, hmul2, he1, he2, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Non-negativity of `phaseDensity2D Γ δ` whenever $|\Gamma| \le 1 / 2$. -/
theorem phaseDensity2D_nonneg {Γ : ℝ} (hΓ : |Γ| ≤ 1 / 2) (δ : ℝ) (p : ℝ × ℝ) :
    0 ≤ phaseDensity2D Γ δ p := by
  rw [phaseDensity2D_def]
  refine mul_nonneg (by positivity) ?_
  have habs : |2 * Γ * Real.cos (p.1 - p.2 - δ)| ≤ 1 := by
    rw [abs_mul, abs_mul, Nat.abs_ofNat]
    calc 2 * |Γ| * |Real.cos (p.1 - p.2 - δ)|
        ≤ 2 * |Γ| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg zero_le_two (abs_nonneg Γ))
      _ ≤ 2 * (1 / 2) := by linarith
      _ = 1 := by norm_num
  linarith [(abs_le.mp habs).1]

/-- Uniform $\varphi$- and $\psi$-marginal identities
$\int_{-\pi}^\pi \rho(\varphi, \psi)\,\mathrm{d}\varphi =
\int_{-\pi}^\pi \rho(\varphi, \psi)\,\mathrm{d}\psi = (2\pi)^{-1}$ (`main.tex:272`). -/
theorem phaseDensity2D_marginals (Γ δ φ₀ ψ₀ : ℝ) :
    (∫ φ in (-Real.pi)..Real.pi, phaseDensity2D Γ δ (φ, ψ₀)) = (2 * Real.pi)⁻¹ ∧
      (∫ ψ in (-Real.pi)..Real.pi, phaseDensity2D Γ δ (φ₀, ψ)) = (2 * Real.pi)⁻¹ := by
  have hcos_shift (c : ℝ) : (∫ θ in (-Real.pi)..Real.pi, Real.cos (θ - c)) = 0 := by
    have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin (t - c)) (Real.cos (θ - c)) θ := fun θ _ ↦ by
      simpa using ((hasDerivAt_id θ).sub_const c).sin
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    have h2pi : Real.pi - c = (-Real.pi - c) + 2 * Real.pi := by ring
    rw [h2pi, Real.sin_add_two_pi, sub_self]
  have hcos_neg_shift (c : ℝ) : (∫ θ in (-Real.pi)..Real.pi, Real.cos (c - θ)) = 0 := by
    have heq : (fun θ : ℝ ↦ Real.cos (c - θ)) = fun θ : ℝ ↦ Real.cos (θ - c) := by
      ext θ; rw [← Real.cos_neg, neg_sub]
    rw [heq, hcos_shift]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  constructor
  · simp_rw [phaseDensity2D_def, sub_sub]
    have hint1 : IntervalIntegrable
        (fun θ : ℝ ↦ 2 * Γ * Real.cos (θ - (ψ₀ + δ))) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        2 * Γ * Real.cos (θ - (ψ₀ + δ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hint1,
      intervalIntegral.integral_const_mul, hcos_shift, mul_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [hpi]
  · have harg : ∀ ψ : ℝ, φ₀ - ψ - δ = (φ₀ - δ) - ψ := fun ψ ↦ by ring
    simp_rw [phaseDensity2D_def, harg]
    have hint2 : IntervalIntegrable
        (fun θ : ℝ ↦ 2 * Γ * Real.cos (φ₀ - δ - θ)) volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        2 * Γ * Real.cos (φ₀ - δ - θ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const_mul, hcos_neg_shift, mul_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [hpi]

/-- Joint phase probability measure on $(-\pi, \pi]^2 \subseteq \mathbb{R} \times \mathbb{R}$ with
Lebesgue density `phaseDensity2D Γ δ`. -/
noncomputable def phaseMeasure2D (Γ δ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi)).withDensity
    fun p ↦ ENNReal.ofReal (phaseDensity2D Γ δ p)

theorem phaseMeasure2D_def (Γ δ : ℝ) :
    phaseMeasure2D Γ δ =
      (volume.restrict (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi)).withDensity
        fun p ↦ ENNReal.ofReal (phaseDensity2D Γ δ p) := rfl

/-- For $|\Gamma| \le 1 / 2$, `phaseMeasure2D Γ δ` is a genuine probability measure on
$\mathbb{R} \times \mathbb{R}$ (non-vacuous e.g. at $\Gamma = 1 / 4$). -/
theorem isProbabilityMeasure_phaseMeasure2D {Γ : ℝ} (hΓ : |Γ| ≤ 1 / 2) (δ : ℝ) :
    IsProbabilityMeasure (phaseMeasure2D Γ δ) where
  measure_univ := by
    let S : Set ℝ := Ioc (-Real.pi) Real.pi
    let μS : Measure (ℝ × ℝ) := volume.restrict (S ×ˢ S)
    have hμS_prod : μS = (volume.restrict S).prod (volume.restrict S) := by
      dsimp only [μS]
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hfin_SS : (volume : Measure (ℝ × ℝ)) (S ×ˢ S) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    have hm_dens : Measurable (phaseDensity2D Γ δ) := by
      unfold phaseDensity2D; fun_prop
    have hint : Integrable (phaseDensity2D Γ δ) μS := by
      have hconst : Integrable (fun _ : ℝ × ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ * (2 : ℝ)) μS :=
        integrableOn_const (hs := hfin_SS)
      refine hconst.mono' hm_dens.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseDensity2D_nonneg hΓ δ p), phaseDensity2D_def]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have habs : 2 * Γ * Real.cos (p.1 - p.2 - δ) ≤ 1 := by
        have h1 : |2 * Γ * Real.cos (p.1 - p.2 - δ)| ≤ 1 := by
          rw [abs_mul, abs_mul, Nat.abs_ofNat]
          calc 2 * |Γ| * |Real.cos (p.1 - p.2 - δ)|
              ≤ 2 * |Γ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                  (mul_nonneg zero_le_two (abs_nonneg Γ))
            _ ≤ 2 * (1 / 2) := by linarith
            _ = 1 := by norm_num
        exact (abs_le.mp h1).2
      linarith
    have hint_val : (∫ p, phaseDensity2D Γ δ p ∂μS) = 1 := by
      rw [hμS_prod, MeasureTheory.integral_prod _ (by rwa [← hμS_prod])]
      have hinner : ∀ φ : ℝ, (∫ ψ in S, phaseDensity2D Γ δ (φ, ψ)) = (2 * Real.pi)⁻¹ := fun φ ↦ by
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        exact (phaseDensity2D_marginals Γ δ φ 0).2
      simp_rw [hinner]
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
        mul_inv_cancel₀ Real.two_pi_pos.ne']
    rw [phaseMeasure2D_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun p ↦ phaseDensity2D_nonneg hΓ δ p),
      hint_val, ENNReal.ofReal_one]

private lemma integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * θ) = 0 := by
  have hmC : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t) / (Complex.I * (m : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t))
        (Complex.exp (Complex.I * (m : ℂ) * θ) * (Complex.I * (m : ℂ))) θ := h1.cexp
    simpa [mul_div_cancel_right₀ _ hmC] using h2.div_const (Complex.I * (m : ℂ))
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * θ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hpi : Complex.exp (Complex.I * (m : ℂ) * Real.pi) =
      Complex.exp (Complex.I * (m : ℂ) * (-Real.pi : ℝ)) := by
    have h1 : Complex.I * (m : ℂ) * (Real.pi : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) =
        ((-((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.sin_int_mul_pi m]
    push_cast; ring
  rw [hpi]; simp

private lemma sin_sub_sin_add_ofReal (ψ s : ℝ) :
    ((Real.sin ψ - Real.sin (ψ + s) : ℝ) : ℂ) =
      -(Real.sin (s / 2) : ℂ) *
        (Complex.exp (Complex.I * (s / 2 : ℝ)) * Complex.exp (Complex.I * ψ) +
          Complex.exp (-Complex.I * (s / 2 : ℝ)) * Complex.exp (-Complex.I * ψ)) := by
  have hreal : Real.sin ψ - Real.sin (ψ + s) =
      -2 * Real.sin (s / 2) * Real.cos (s / 2 + ψ) := by
    calc Real.sin ψ - Real.sin (ψ + s)
        = Real.sin ((s / 2 + ψ) - s / 2) - Real.sin ((s / 2 + ψ) + s / 2) := by
            congr 1
            · congr 1; ring
            · congr 1; ring
      _ = -2 * Real.sin (s / 2) * Real.cos (s / 2 + ψ) := by
          rw [Real.sin_sub (s / 2 + ψ) (s / 2), Real.sin_add (s / 2 + ψ) (s / 2)]; ring
  have hexp : Complex.exp (Complex.I * (s / 2 : ℝ)) * Complex.exp (Complex.I * ψ) +
      Complex.exp (-Complex.I * (s / 2 : ℝ)) * Complex.exp (-Complex.I * ψ) =
      2 * (Real.cos (s / 2 + ψ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have ha : Complex.I * (s / 2 : ℝ) + Complex.I * ψ = ((s / 2 + ψ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : -Complex.I * (s / 2 : ℝ) + -Complex.I * ψ =
        ((-(s / 2 + ψ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hreal, hexp]; push_cast; ring

/-- Orthogonality of higher Fourier harmonics (`main.tex:398–401`): every harmonic
$e^{-i l (\varphi - \psi)}$ of order $|l| \ge 2$ integrates to zero against the first-order phase
perturbation over $\psi \in [-\pi, \pi]$, explaining why only $\tilde{G}_0, \tilde{G}_{\pm 1}$
contribute to first order in $f_2$. -/
theorem integral_higherHarmonic_psi_eq_zero {l : ℤ} (hl0 : l ≠ 0) (hl1 : l ≠ 1) (hlm1 : l ≠ -1)
    (σ₁ σ₂ β₁ β₂ k φ y : ℝ) :
    ∫ ψ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (l : ℂ) * ((φ : ℂ) - (ψ : ℂ))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) = 0 := by
  set C : ℂ := Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y))
  set c0 : ℂ := Complex.exp (-Complex.I * (l : ℂ) * φ)
  set c1 : ℂ := -c0 * C * (Real.sin (σ₂ * y / 2) : ℂ) * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ))
  set cm1 : ℂ := -c0 * C * (Real.sin (σ₂ * y / 2) : ℂ) *
      Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ))
  have hdecomp : ∀ ψ : ℝ,
      Complex.exp (-Complex.I * (l : ℂ) * ((φ : ℂ) - (ψ : ℂ))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) =
      c0 * Complex.exp (Complex.I * (l : ℂ) * ψ) +
        c1 * Complex.exp (Complex.I * ((l + 1 : ℤ) : ℂ) * ψ) +
        cm1 * Complex.exp (Complex.I * ((l - 1 : ℤ) : ℂ) * ψ) := by
    intro ψ
    have hfac : (1 : ℂ) + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
        (Real.sin ψ - Real.sin (ψ + σ₂ * y))) =
        1 + C * ((Real.sin ψ - Real.sin (ψ + σ₂ * y) : ℝ) : ℂ) := by
      dsimp only [C]; push_cast; ring
    have hl_split : Complex.exp (-Complex.I * (l : ℂ) * ((φ : ℂ) - (ψ : ℂ))) =
        c0 * Complex.exp (Complex.I * (l : ℂ) * ψ) := by
      dsimp only [c0]; rw [← Complex.exp_add]; congr 1; ring
    have hlp1 : Complex.exp (Complex.I * (l : ℂ) * ψ) * Complex.exp (Complex.I * ψ) =
        Complex.exp (Complex.I * ((l + 1 : ℤ) : ℂ) * ψ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hlm1' : Complex.exp (Complex.I * (l : ℂ) * ψ) * Complex.exp (-Complex.I * ψ) =
        Complex.exp (Complex.I * ((l - 1 : ℤ) : ℂ) * ψ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfac, sin_sub_sin_add_ofReal ψ (σ₂ * y), hl_split]
    dsimp only [c1, cm1]
    rw [← hlp1, ← hlm1']
    ring
  simp_rw [hdecomp]
  have hi0 : IntervalIntegrable (fun ψ : ℝ ↦ c0 * Complex.exp (Complex.I * (l : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      c0 * Complex.exp (Complex.I * (l : ℂ) * ψ)).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun ψ : ℝ ↦ c1 * Complex.exp (Complex.I * ((l + 1 : ℤ) : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      c1 * Complex.exp (Complex.I * ((l + 1 : ℤ) : ℂ) * ψ)).intervalIntegrable _ _
  have him1 : IntervalIntegrable
      (fun ψ : ℝ ↦ cm1 * Complex.exp (Complex.I * ((l - 1 : ℤ) : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      cm1 * Complex.exp (Complex.I * ((l - 1 : ℤ) : ℂ) * ψ)).intervalIntegrable _ _
  have hne_p1 : l + 1 ≠ 0 := fun h ↦ hlm1 (by omega)
  have hne_m1 : l - 1 ≠ 0 := fun h ↦ hl1 (by omega)
  rw [intervalIntegral.integral_add (hi0.add hi1) him1,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero hl0,
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero hne_p1,
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero hne_m1]
  simp

/-- Exact inner $\psi$-integral over $[-\pi, \pi]$ for the first-order 2D phase kernel
(Appendix B, Eq. (B.2)). -/
theorem integral_phaseKernel2D_psi (G₀ G₁ Gneg1 : ℂ) (σ₁ σ₂ β₁ β₂ k φ y : ℝ) :
    ∫ ψ in (-Real.pi)..Real.pi,
      phaseKernel2D G₀ G₁ Gneg1 φ ψ *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) =
      (2 * Real.pi : ℂ) *
        (G₀ - Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
            Real.sin (σ₂ * y / 2)) *
          (Gneg1 * Complex.exp (Complex.I * ((φ + σ₂ / 2 * y : ℝ))) +
            G₁ * Complex.exp (-Complex.I * ((φ + σ₂ / 2 * y : ℝ))))) := by
  set C : ℂ := Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y))
  set a0 : ℂ := G₀ - C * (Real.sin (σ₂ * y / 2) : ℂ) *
      (Gneg1 * Complex.exp (Complex.I * ((φ + σ₂ / 2 * y : ℝ))) +
        G₁ * Complex.exp (-Complex.I * ((φ + σ₂ / 2 * y : ℝ))))
  set a1 : ℂ := G₁ * Complex.exp (-Complex.I * φ) -
      C * (Real.sin (σ₂ * y / 2) : ℂ) * G₀ * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ))
  set am1 : ℂ := Gneg1 * Complex.exp (Complex.I * φ) -
      C * (Real.sin (σ₂ * y / 2) : ℂ) * G₀ * Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ))
  set a2 : ℂ := -C * (Real.sin (σ₂ * y / 2) : ℂ) * G₁ *
      Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ))
  set am2 : ℂ := -C * (Real.sin (σ₂ * y / 2) : ℂ) * Gneg1 *
      Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ))
  have hdecomp : ∀ ψ : ℝ,
      phaseKernel2D G₀ G₁ Gneg1 φ ψ *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) =
      a0 + a1 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ψ) +
        am1 * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ψ) +
        a2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * ψ) +
        am2 * Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * ψ) := by
    intro ψ
    rw [phaseKernel2D_def]
    have hfac : (1 : ℂ) + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
        (Real.sin ψ - Real.sin (ψ + σ₂ * y))) =
        1 + C * ((Real.sin ψ - Real.sin (ψ + σ₂ * y) : ℝ) : ℂ) := by
      dsimp only [C]; push_cast; ring
    rw [hfac, sin_sub_sin_add_ofReal ψ (σ₂ * y)]
    have he1 : Complex.exp (-Complex.I * ((φ : ℂ) - (ψ : ℂ))) =
        Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * ψ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hem1 : Complex.exp (Complex.I * ((φ : ℂ) - (ψ : ℂ))) =
        Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * ψ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (Complex.I * ψ) * Complex.exp (Complex.I * ψ) =
        Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * ψ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hem2 : Complex.exp (-Complex.I * ψ) * Complex.exp (-Complex.I * ψ) =
        Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * ψ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he0a : Complex.exp (Complex.I * ψ) * Complex.exp (-Complex.I * ψ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (ψ : ℂ) + -Complex.I * ψ = 0 by ring,
        Complex.exp_zero]
    have hphi_plus : Complex.exp (Complex.I * ((φ + σ₂ / 2 * y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hphi_minus : Complex.exp (-Complex.I * ((φ + σ₂ / 2 * y : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * φ) * Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm1a : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ψ) = Complex.exp (Complex.I * ψ) := by
      push_cast; ring_nf
    have hm1b : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ψ) = Complex.exp (-Complex.I * ψ) := by
      push_cast; ring_nf
    rw [he1, hem1]
    dsimp only [a0, a1, am1, a2, am2]
    rw [hphi_plus, hphi_minus, hm1a, hm1b]
    calc (G₀ + G₁ * (Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * ψ)) +
            Gneg1 * (Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * ψ))) *
          (1 + C * (-(Real.sin (σ₂ * y / 2) : ℂ) *
            (Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ)) * Complex.exp (Complex.I * ψ) +
              Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ)) * Complex.exp (-Complex.I * ψ))))
        = (G₀ - C * (Real.sin (σ₂ * y / 2) : ℂ) *
            (Gneg1 * (Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ))) +
              G₁ * (Complex.exp (-Complex.I * φ) * Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ)))) *
            (Complex.exp (Complex.I * ψ) * Complex.exp (-Complex.I * ψ))) +
          (G₁ * Complex.exp (-Complex.I * φ) -
            C * (Real.sin (σ₂ * y / 2) : ℂ) * G₀ * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ))) *
            Complex.exp (Complex.I * ψ) +
          (Gneg1 * Complex.exp (Complex.I * φ) -
            C * (Real.sin (σ₂ * y / 2) : ℂ) * G₀ * Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ))) *
            Complex.exp (-Complex.I * ψ) +
          (-C * (Real.sin (σ₂ * y / 2) : ℂ) * G₁ *
            Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * (σ₂ * y / 2 : ℝ))) *
            (Complex.exp (Complex.I * ψ) * Complex.exp (Complex.I * ψ)) +
          (-C * (Real.sin (σ₂ * y / 2) : ℂ) * Gneg1 *
            Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * (σ₂ * y / 2 : ℝ))) *
            (Complex.exp (-Complex.I * ψ) * Complex.exp (-Complex.I * ψ)) := by ring
      _ = _ := by rw [he0a, mul_one, he2, hem2]
  simp_rw [hdecomp]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ a0) volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun ψ : ℝ ↦ a1 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      a1 * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ψ)).intervalIntegrable _ _
  have him1 : IntervalIntegrable (fun ψ : ℝ ↦ am1 * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      am1 * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ψ)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ψ : ℝ ↦ a2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      a2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * ψ)).intervalIntegrable _ _
  have him2 : IntervalIntegrable (fun ψ : ℝ ↦ am2 * Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * ψ))
      volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun ψ : ℝ ↦
      am2 * Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * ψ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1 |>.add him1 |>.add hi2) him2,
    intervalIntegral.integral_add (hi0.add hi1 |>.add him1) hi2,
    intervalIntegral.integral_add (hi0.add hi1) him1,
    intervalIntegral.integral_add hi0 hi1]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero (by decide : (1 : ℤ) ≠ 0),
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero (by decide : (-1 : ℤ) ≠ 0),
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero (by decide : (2 : ℤ) ≠ 0),
    integral_cexp_int_mul_neg_pi_to_pi_of_ne_zero (by decide : (-2 : ℤ) ≠ 0),
    mul_zero, add_zero, sub_neg_eq_add]
  rw [Complex.real_smul]
  dsimp only [a0, C]
  push_cast; ring

private lemma integral_jacobiAnger_neg_two_neg_pi_to_pi (x : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (2 : ℂ) * θ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos θ) =
      -2 * (Real.pi : ℂ) * (Real.besselJ 2 x : ℂ) := by
  have hneg := intervalIntegral.integral_comp_neg
    (fun θ : ℝ ↦ Complex.exp (Complex.I * (2 : ℂ) * θ) *
      Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)) (a := -Real.pi) (b := Real.pi)
  rw [neg_neg] at hneg
  have hcongr : (∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (2 : ℂ) * θ) * Complex.exp (Complex.I * (x : ℂ) * Real.cos θ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (2 : ℂ) * ((-θ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * Real.cos (-θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_neg]; congr 2; push_cast; ring
  rw [hcongr, hneg]
  have hja := Real.integral_jacobiAnger_neg_pi_to_pi 2 x
  have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have h2C : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
  rw [h2, h2C] at hja
  rw [hja, Complex.I_sq]; ring

/-- General first-order double Fourier–Bessel integral over $[-\pi, \pi]^2$ for arbitrary
Fourier coefficients $(G_0, G_1, G_{-1})$ of the phase correlation kernel (Appendix B, Eq.
(B.3)). -/
theorem integral_phaseKernel2D_firstOrder_general (G₀ G₁ Gneg1 : ℂ) (σ₁ σ₂ β₁ β₂ k y : ℝ) :
    let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
    ∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
      phaseKernel2D G₀ G₁ Gneg1 φ ψ *
        Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) =
      (2 * Real.pi : ℂ) ^ 2 *
        (G₀ * (Real.besselJ 0 (k * v) : ℂ) +
          (1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
            ((Gneg1 * Complex.exp (-Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ)) -
                G₁ * Complex.exp (Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ))) *
              (Real.besselJ 0 (k * v) : ℂ) +
            (G₁ * Complex.exp (-Complex.I * (σ₂ / 2 * y : ℝ)) -
                Gneg1 * Complex.exp (Complex.I * (σ₂ / 2 * y : ℝ))) *
              (Real.besselJ 2 (k * v) : ℂ))) := by
  dsimp only
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  set F : ℝ → ℂ := fun φ ↦
    Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
      ((2 * Real.pi : ℂ) *
        (G₀ - Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
            Real.sin (σ₂ * y / 2)) *
          (Gneg1 * Complex.exp (Complex.I * ((φ + σ₂ / 2 * y : ℝ))) +
            G₁ * Complex.exp (-Complex.I * ((φ + σ₂ / 2 * y : ℝ))))))
  have hinner : (∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
      phaseKernel2D G₀ G₁ Gneg1 φ ψ *
        Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y))))) =
      ∫ φ in (-Real.pi)..Real.pi, F φ := by
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hassoc : (fun ψ : ℝ ↦
        phaseKernel2D G₀ G₁ Gneg1 φ ψ *
          Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
          (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
            (Real.sin ψ - Real.sin (ψ + σ₂ * y))))) =
        fun ψ : ℝ ↦
          Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
            (phaseKernel2D G₀ G₁ Gneg1 φ ψ *
              (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
                (Real.sin ψ - Real.sin (ψ + σ₂ * y))))) := by
      ext ψ; ring
    rw [hassoc, intervalIntegral.integral_const_mul, integral_phaseKernel2D_psi]
  rw [hinner]
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro φ
    dsimp only [F]
    have hc1 : Real.cos (φ + 2 * Real.pi) = Real.cos φ := Real.cos_add_two_pi φ
    have hc2 : Real.cos (φ + 2 * Real.pi + σ₁ * y) = Real.cos (φ + σ₁ * y) := by
      rw [show φ + 2 * Real.pi + σ₁ * y = (φ + σ₁ * y) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hs1 : Real.sin (φ + 2 * Real.pi + σ₁ * y) = Real.sin (φ + σ₁ * y) := by
      rw [show φ + 2 * Real.pi + σ₁ * y = (φ + σ₁ * y) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    have he1 : Complex.exp (Complex.I * ((φ + 2 * Real.pi + σ₂ / 2 * y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((φ + σ₂ / 2 * y : ℝ) : ℂ)) := by
      have harg : Complex.I * ((φ + 2 * Real.pi + σ₂ / 2 * y : ℝ) : ℂ) =
          Complex.I * ((φ + σ₂ / 2 * y : ℝ) : ℂ) + (1 : ℕ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have he2 : Complex.exp (-Complex.I * ((φ + 2 * Real.pi + σ₂ / 2 * y : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((φ + σ₂ / 2 * y : ℝ) : ℂ)) := by
      have harg : -Complex.I * ((φ + 2 * Real.pi + σ₂ / 2 * y : ℝ) : ℂ) +
          (1 : ℕ) * (2 * Real.pi * Complex.I) =
          -Complex.I * ((φ + σ₂ / 2 * y : ℝ) : ℂ) := by
        push_cast; ring
      rw [← harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [hc1, hc2, hs1, he1, he2]
  set s : ℝ := -σ₁ * y / 2 + Real.pi / 2
  have hshift : (∫ φ in (-Real.pi)..Real.pi, F φ) = ∫ θ in (-Real.pi)..Real.pi, F (θ + s) := by
    have h1 := intervalIntegral.integral_comp_add_right F s (a := -Real.pi) (b := Real.pi)
    have h2 := hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi + s)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show -Real.pi + s + 2 * Real.pi = Real.pi + s by ring] at h2
    exact h2.trans h1.symm
  rw [hshift]
  set B0 : ℂ := (2 * Real.pi : ℂ) *
      (G₀ + (1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
        (Gneg1 * Complex.exp (-Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ)) -
          G₁ * Complex.exp (Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ))))
  set B2 : ℂ := (2 * Real.pi : ℂ) *
      ((1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
        Gneg1 * Complex.exp (Complex.I * (σ₂ / 2 * y : ℝ)))
  set Bm2 : ℂ := (2 * Real.pi : ℂ) *
      (-(1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
        G₁ * Complex.exp (-Complex.I * (σ₂ / 2 * y : ℝ)))
  have hF_decomp : ∀ θ : ℝ, F (θ + s) =
      B0 * (Complex.exp (Complex.I * ((0 : ℕ) : ℂ) * θ) *
          Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ)) +
        B2 * (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * θ) *
          Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ)) +
        Bm2 * (Complex.exp (-Complex.I * (2 : ℂ) * θ) *
          Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ)) := by
    intro θ
    dsimp only [F]
    have hcos_diff : Real.cos (θ + s) - Real.cos (θ + s + σ₁ * y) =
        2 * Real.sin (σ₁ * y / 2) * Real.cos θ := by
      calc Real.cos (θ + s) - Real.cos (θ + s + σ₁ * y)
          = Real.cos ((θ + Real.pi / 2) - σ₁ * y / 2) -
              Real.cos ((θ + Real.pi / 2) + σ₁ * y / 2) := by
                congr 1
                · congr 1; dsimp only [s]; ring
                · congr 1; dsimp only [s]; ring
        _ = 2 * Real.sin (σ₁ * y / 2) * Real.cos θ := by
            rw [Real.cos_sub (θ + Real.pi / 2) (σ₁ * y / 2),
              Real.cos_add (θ + Real.pi / 2) (σ₁ * y / 2),
              Real.sin_add_pi_div_two]; ring
    have hkv : Complex.I * ((k : ℂ) * (β₁ : ℂ) *
        ((Real.cos (θ + s) : ℂ) - (Real.cos (θ + s + σ₁ * y) : ℂ))) =
        Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ := by
      have hcast : ((Real.cos (θ + s) : ℂ) - (Real.cos (θ + s + σ₁ * y) : ℂ)) =
          ((2 * Real.sin (σ₁ * y / 2) * Real.cos θ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, hcos_diff]
      rw [hcast]; dsimp only [v]; push_cast; ring
    have hsin_shift : ((Real.sin (θ + s + σ₁ * y) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) * Complex.exp (Complex.I * θ) +
          Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) * Complex.exp (-Complex.I * θ)) := by
      have harg : θ + s + σ₁ * y = (θ + σ₁ * y / 2) + Real.pi / 2 := by dsimp only [s]; ring
      rw [harg, Real.sin_add_pi_div_two]
      have hexp1 : Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) * Complex.exp (Complex.I * θ) =
          Complex.exp (((θ + σ₁ * y / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) * Complex.exp (-Complex.I * θ) =
          Complex.exp (((-(θ + σ₁ * y / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp1, hexp2, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hI_pi2 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
      rw [cexp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hI_neg_pi2 : Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
      rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, cexp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hexp_plus : Complex.exp (Complex.I * ((θ + s + σ₂ / 2 * y : ℝ) : ℂ)) =
        Complex.I * Complex.exp (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) *
          Complex.exp (Complex.I * θ) := by
      have harg : Complex.I * ((θ + s + σ₂ / 2 * y : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) * Complex.I) +
            (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ) + Complex.I * θ) := by
        dsimp only [s]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, hI_pi2]; ring
    have hexp_minus : Complex.exp (-Complex.I * ((θ + s + σ₂ / 2 * y : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) *
          Complex.exp (-Complex.I * θ) := by
      have harg : -Complex.I * ((θ + s + σ₂ / 2 * y : ℝ) : ℂ) =
          ((-Real.pi / 2 : ℝ) * Complex.I) +
            (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ) + -Complex.I * θ) := by
        dsimp only [s]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, hI_neg_pi2]; ring
    have hp1 : Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) *
        Complex.exp (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) =
        Complex.exp (Complex.I * (σ₂ / 2 * y : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hp2 : Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) *
        Complex.exp (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) =
        Complex.exp (Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hp3 : Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) *
        Complex.exp (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) =
        Complex.exp (-Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hp4 : Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) *
        Complex.exp (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) =
        Complex.exp (-Complex.I * (σ₂ / 2 * y : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he_pos2 : Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ) =
        Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he_neg2 : Complex.exp (-Complex.I * θ) * Complex.exp (-Complex.I * θ) =
        Complex.exp (-Complex.I * (2 : ℂ) * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he_zero : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * θ = 0 by ring,
        Complex.exp_zero]
    rw [hkv, hsin_shift, hexp_plus, hexp_minus]
    have h0 : Complex.exp (Complex.I * ((0 : ℕ) : ℂ) * θ) = 1 := by simp
    rw [h0, one_mul]
    set E := Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ)
    rw [← he_pos2, ← he_neg2]
    dsimp only [B0, B2, Bm2]
    calc E * ((2 * Real.pi : ℂ) *
          (G₀ - Complex.I * (σ₁ * β₁ * β₂ * k *
            ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) *
                Complex.exp (Complex.I * θ) +
              Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) * Complex.exp (-Complex.I * θ))) *
            Real.sin (σ₂ * y / 2)) *
            (Gneg1 * (Complex.I * Complex.exp (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) *
                Complex.exp (Complex.I * θ)) +
              G₁ * (-Complex.I * Complex.exp (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)) *
                Complex.exp (-Complex.I * θ)))))
        = (2 * Real.pi : ℂ) *
            (G₀ + (1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
              (Gneg1 * (Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) *
                  Complex.exp (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ))) -
                G₁ * (Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) *
                  Complex.exp (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)))) *
              (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ))) * E +
            (2 * Real.pi : ℂ) *
              ((1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
                Gneg1 * (Complex.exp (Complex.I * (σ₁ * y / 2 : ℝ)) *
                  Complex.exp (-Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)))) *
              (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ) * E) +
            (2 * Real.pi : ℂ) *
              (-(1 / 2 : ℂ) * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2)) *
                G₁ * (Complex.exp (-Complex.I * (σ₁ * y / 2 : ℝ)) *
                  Complex.exp (Complex.I * ((σ₁ - σ₂) * y / 2 : ℝ)))) *
              (Complex.exp (-Complex.I * θ) * Complex.exp (-Complex.I * θ) * E) := by
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = _ := by rw [hp1, hp2, hp3, hp4, he_zero, mul_one]
  simp_rw [hF_decomp]
  have hi0 : IntervalIntegrable (fun θ : ℝ ↦
      B0 * (Complex.exp (Complex.I * ((0 : ℕ) : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      B0 * (Complex.exp (Complex.I * ((0 : ℕ) : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦
      B2 * (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      B2 * (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ))).intervalIntegrable _ _
  have him2 : IntervalIntegrable (fun θ : ℝ ↦
      Bm2 * (Complex.exp (-Complex.I * (2 : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ))) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Bm2 * (Complex.exp (-Complex.I * (2 : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * v : ℝ) : ℂ) * Real.cos θ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi2) him2,
    intervalIntegral.integral_add hi0 hi2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    Real.integral_jacobiAnger_neg_pi_to_pi 0 (k * v),
    Real.integral_jacobiAnger_neg_pi_to_pi 2 (k * v),
    integral_jacobiAnger_neg_two_neg_pi_to_pi (k * v)]
  have h0cast : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h0cast, h2cast, pow_zero, Complex.I_sq]
  dsimp only [B0, B2, Bm2]; ring

/-- Exact double Fourier–Bessel integral for Hermitian first-harmonic phase correlations
$G_1 = h e^{i\delta}$, $G_{-1} = h e^{-i\delta}$ with $\Gamma = h / G_0$ (Appendix B, Eq. (B.3)
and Section 4.4, Eq. (31)). -/
theorem integral_phaseKernel2D_firstOrder (G₀ : ℂ) (h δ Γ σ₁ σ₂ β₁ β₂ k y : ℝ)
    (hG₀ : G₀ ≠ 0) (hΓ : (Γ : ℂ) = (h : ℂ) / G₀) :
    let G₁ := (h : ℂ) * Complex.exp (Complex.I * δ)
    let Gneg1 := (h : ℂ) * Complex.exp (-Complex.I * δ)
    let v := 2 * β₁ * Real.sin (σ₁ * y / 2)
    ∫ φ in (-Real.pi)..Real.pi, ∫ ψ in (-Real.pi)..Real.pi,
      phaseKernel2D G₀ G₁ Gneg1 φ ψ *
        Complex.exp (Complex.I * (k * β₁ * (Real.cos φ - Real.cos (φ + σ₁ * y)))) *
        (1 + Complex.I * (σ₁ * β₁ * β₂ * k * Real.sin (φ + σ₁ * y) *
          (Real.sin ψ - Real.sin (ψ + σ₂ * y)))) =
      (2 * Real.pi : ℂ) ^ 2 * G₀ *
        ((Real.besselJ 0 (k * v) : ℂ) -
          Complex.I * (k * σ₁ * β₁ * β₂ * Real.sin (σ₂ * y / 2) * Γ) *
            ((Real.besselJ 0 (k * v) : ℂ) * Real.sin ((δ + (σ₁ - σ₂ / 2) * y : ℝ)) -
              (Real.besselJ 2 (k * v) : ℂ) * Real.sin ((δ - σ₂ / 2 * y : ℝ)))) := by
  dsimp only
  set G₁ := (h : ℂ) * Complex.exp (Complex.I * δ)
  set Gneg1 := (h : ℂ) * Complex.exp (-Complex.I * δ)
  set v := 2 * β₁ * Real.sin (σ₁ * y / 2)
  rw [integral_phaseKernel2D_firstOrder_general G₀ G₁ Gneg1 σ₁ σ₂ β₁ β₂ k y]
  have hh : (h : ℂ) = G₀ * (Γ : ℂ) := by rw [hΓ, mul_div_cancel₀ _ hG₀]
  have hterm0 : Gneg1 * Complex.exp (-Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ)) -
      G₁ * Complex.exp (Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ)) =
      -2 * Complex.I * (h : ℂ) * (Real.sin ((δ + (σ₁ - σ₂ / 2) * y : ℝ)) : ℂ) := by
    dsimp only [G₁, Gneg1]
    rw [mul_assoc (h : ℂ), mul_assoc (h : ℂ), ← Complex.exp_add, ← Complex.exp_add]
    have ha : -Complex.I * (δ : ℂ) + -Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ) =
        ((-(δ + (σ₁ - σ₂ / 2) * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : Complex.I * (δ : ℂ) + Complex.I * ((σ₁ - σ₂ / 2) * y : ℝ) =
        ((δ + (σ₁ - σ₂ / 2) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hterm2 : G₁ * Complex.exp (-Complex.I * (σ₂ / 2 * y : ℝ)) -
      Gneg1 * Complex.exp (Complex.I * (σ₂ / 2 * y : ℝ)) =
      2 * Complex.I * (h : ℂ) * (Real.sin ((δ - σ₂ / 2 * y : ℝ)) : ℂ) := by
    dsimp only [G₁, Gneg1]
    rw [mul_assoc (h : ℂ), mul_assoc (h : ℂ), ← Complex.exp_add, ← Complex.exp_add]
    have ha : Complex.I * (δ : ℂ) + -Complex.I * (σ₂ / 2 * y : ℝ) =
        ((δ - σ₂ / 2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : -Complex.I * (δ : ℂ) + Complex.I * (σ₂ / 2 * y : ℝ) =
        ((-(δ - σ₂ / 2 * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hterm0, hterm2, hh]; ring

end Papers.arxiv_2404_19478
