module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Md Sayeed Anwar, Martin
   Moriamé, Dibakar Ghosh, Timoteo Carletti, "A strategy to control synchronized dynamics in
   swarmalator systems", arXiv:2411.19605 (v1), https://arxiv.org/abs/2411.19605v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One-Dimensional Swarmalator Model and Rainbow Order Parameters

This module formalizes the one-dimensional periodic swarmalator model and its global rainbow
order parameter reformulation from Section 2 of Sar, Anwar, Moriamé, Ghosh, and
Carletti (`arXiv:2411.19605v1`).

## Main declarations

- `Papers.arxiv_2411_19605.positionVel`: the spatial velocity field $\dot{x}_i$
  (`\eqref{sw_position_xeq}`).
- `Papers.arxiv_2411_19605.phaseVel`: the internal phase velocity field $\dot{\theta}_i$
  (`\eqref{sw_phase_eq}`).
- `Papers.arxiv_2411_19605.globalMeanFieldPlus`,
  `Papers.arxiv_2411_19605.globalMeanFieldMinus`: complex global order parameters
  $W_{\pm} = N^{-1}\sum_{j=1}^N e^{\mathrm{i}(x_j \pm \theta_j)}$ (`\eqref{op}`).
- `Papers.arxiv_2411_19605.globalOrderParamPlus`,
  `Papers.arxiv_2411_19605.globalOrderParamMinus`,
  `Papers.arxiv_2411_19605.globalOrderPhasePlus`,
  `Papers.arxiv_2411_19605.globalOrderPhaseMinus`: magnitudes $S_{\pm} = \lvert W_{\pm}\rvert$
  and arguments $\psi_{\pm} = \arg(W_{\pm})$.
- `Papers.arxiv_2411_19605.positionVel_eq_orderParam`: exact rewrite of $\dot{x}_i$ in terms
  of $(S_{\pm}, \psi_{\pm})$ (`\eqref{sw_position_xeq2}`).
- `Papers.arxiv_2411_19605.phaseVel_eq_orderParam`: exact rewrite of $\dot{\theta}_i$ in terms
  of $(S_{\pm}, \psi_{\pm})$ (`\eqref{sw_phase_eq2}`).
- `Papers.arxiv_2411_19605.globalOrderParam_sync_eq_one`,
  `Papers.arxiv_2411_19605.globalOrderParam_phaseWave_example`,
  `Papers.arxiv_2411_19605.globalOrderParam_async_example`: exact order-parameter values on
  synchronized, phase-wave, and asynchronous configurations.

## Source correspondence

- `\eqref{sw_position_xeq}` (`CarlettiEtAl.tex:92-97`) → `positionVel`
- `\eqref{sw_phase_eq}` (`CarlettiEtAl.tex:98-103`) → `phaseVel`
- `\eqref{op}` (`CarlettiEtAl.tex:105-109`) → `globalMeanFieldPlus`, `globalMeanFieldMinus`,
  `globalMeanFieldPlus_eq_polar`, `globalMeanFieldMinus_eq_polar`
- `\eqref{sw_position_xeq2}` (`CarlettiEtAl.tex:111-113`) → `positionVel_eq_orderParam`
- `\eqref{sw_phase_eq2}` (`CarlettiEtAl.tex:114-116`) → `phaseVel_eq_orderParam`
- Collective states (`CarlettiEtAl.tex:117`) → `globalOrderParam_sync_eq_one`,
  `globalOrderParam_phaseWave_example`, `globalOrderParam_async_example`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19605

open scoped BigOperators

section Definitions

variable (N : ℕ)

/-- Canonical configuration space $\mathbb{R}^N$ for $N$ spatial coordinates or $N$ phase angles
on the periodic ring $\mathbb{S}^1 \simeq \mathbb{R} / 2\pi\mathbb{Z}$. -/
abbrev ConfigSpace := EuclideanSpace ℝ (Fin N)

/-- Spatial velocity field of the $i$-th swarmalator in the 1D ring model:
$$\dot{x}_i = u_i + \frac{J}{N}\sum_{j=1}^N \sin(x_j - x_i)\cos(\theta_j - \theta_i).$$ -/
noncomputable def positionVel (u : ConfigSpace N) (J : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) : ℝ :=
  u i + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i)

theorem positionVel_def (u : ConfigSpace N) (J : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    positionVel N u J x θ i =
      u i + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
  dsimp [positionVel]

/-- Internal phase velocity field of the $i$-th swarmalator in the 1D ring model:
$$\dot{\theta}_i = \omega_i + \frac{K}{N}\sum_{j=1}^N \sin(\theta_j - \theta_i)\cos(x_j - x_i).$$ -/
noncomputable def phaseVel (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) : ℝ :=
  ω i + (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i)

theorem phaseVel_def (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N) (i : Fin N) :
    phaseVel N ω K x θ i =
      ω i + (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i) := by
  dsimp [phaseVel]

/-- The positive global rainbow complex order parameter
$W_+ = N^{-1} \sum_{j=1}^N e^{\mathrm{i}(x_j + \theta_j)}$. -/
noncomputable def globalMeanFieldPlus (x θ : ConfigSpace N) : ℂ :=
  Dynamics.kuramotoMeanField N (fun j ↦ x j + θ j)

theorem globalMeanFieldPlus_def (x θ : ConfigSpace N) :
    globalMeanFieldPlus N x θ =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * ((x j + θ j : ℝ) : ℂ)) := by
  dsimp [globalMeanFieldPlus]
  exact Dynamics.kuramotoMeanField_def N _

/-- The negative global rainbow complex order parameter
$W_- = N^{-1} \sum_{j=1}^N e^{\mathrm{i}(x_j - \theta_j)}$. -/
noncomputable def globalMeanFieldMinus (x θ : ConfigSpace N) : ℂ :=
  Dynamics.kuramotoMeanField N (fun j ↦ x j - θ j)

theorem globalMeanFieldMinus_def (x θ : ConfigSpace N) :
    globalMeanFieldMinus N x θ =
      ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, Complex.exp (Complex.I * ((x j - θ j : ℝ) : ℂ)) := by
  dsimp [globalMeanFieldMinus]
  exact Dynamics.kuramotoMeanField_def N _

/-- The positive global order parameter magnitude $S_+ = \lvert W_+ \rvert \in [0, 1]$. -/
noncomputable def globalOrderParamPlus (x θ : ConfigSpace N) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun j ↦ x j + θ j)

theorem globalOrderParamPlus_def (x θ : ConfigSpace N) :
    globalOrderParamPlus N x θ = ‖globalMeanFieldPlus N x θ‖ := by
  dsimp [globalOrderParamPlus, globalMeanFieldPlus]
  exact Dynamics.kuramotoOrderParam_def N _

/-- The negative global order parameter magnitude $S_- = \lvert W_- \rvert \in [0, 1]$. -/
noncomputable def globalOrderParamMinus (x θ : ConfigSpace N) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun j ↦ x j - θ j)

theorem globalOrderParamMinus_def (x θ : ConfigSpace N) :
    globalOrderParamMinus N x θ = ‖globalMeanFieldMinus N x θ‖ := by
  dsimp [globalOrderParamMinus, globalMeanFieldMinus]
  exact Dynamics.kuramotoOrderParam_def N _

/-- The collective phase angle $\psi_+ = \arg(W_+)$ of $W_+ = S_+ e^{\mathrm{i}\psi_+}$. -/
noncomputable def globalOrderPhasePlus (x θ : ConfigSpace N) : ℝ :=
  Complex.arg (globalMeanFieldPlus N x θ)

theorem globalOrderPhasePlus_def (x θ : ConfigSpace N) :
    globalOrderPhasePlus N x θ = Complex.arg (globalMeanFieldPlus N x θ) := by
  dsimp [globalOrderPhasePlus]

/-- The collective phase angle $\psi_- = \arg(W_-)$ of $W_- = S_- e^{\mathrm{i}\psi_-}$. -/
noncomputable def globalOrderPhaseMinus (x θ : ConfigSpace N) : ℝ :=
  Complex.arg (globalMeanFieldMinus N x θ)

theorem globalOrderPhaseMinus_def (x θ : ConfigSpace N) :
    globalOrderPhaseMinus N x θ = Complex.arg (globalMeanFieldMinus N x θ) := by
  dsimp [globalOrderPhaseMinus]

end Definitions

section OrderParameters

variable (N : ℕ)

/-- Polar decomposition $W_+ = S_+ e^{\mathrm{i}\psi_+}$ valid for all configurations, including
$S_+ = 0$. -/
theorem globalMeanFieldPlus_eq_polar (x θ : ConfigSpace N) :
    globalMeanFieldPlus N x θ =
      (globalOrderParamPlus N x θ : ℂ) *
        Complex.exp (Complex.I * (globalOrderPhasePlus N x θ : ℂ)) := by
  rw [globalOrderParamPlus_def, globalOrderPhasePlus_def, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Polar decomposition $W_- = S_- e^{\mathrm{i}\psi_-}$ valid for all configurations, including
$S_- = 0$. -/
theorem globalMeanFieldMinus_eq_polar (x θ : ConfigSpace N) :
    globalMeanFieldMinus N x θ =
      (globalOrderParamMinus N x θ : ℂ) *
        Complex.exp (Complex.I * (globalOrderPhaseMinus N x θ : ℂ)) := by
  rw [globalOrderParamMinus_def, globalOrderPhaseMinus_def, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Nonnegativity of $S_+$. -/
theorem globalOrderParamPlus_nonneg (x θ : ConfigSpace N) :
    0 ≤ globalOrderParamPlus N x θ :=
  Dynamics.kuramotoOrderParam_nonneg N _

/-- Upper bound $S_+ \le 1$. -/
theorem globalOrderParamPlus_le_one (x θ : ConfigSpace N) :
    globalOrderParamPlus N x θ ≤ 1 :=
  Dynamics.kuramotoOrderParam_le_one N _

/-- Nonnegativity of $S_-$. -/
theorem globalOrderParamMinus_nonneg (x θ : ConfigSpace N) :
    0 ≤ globalOrderParamMinus N x θ :=
  Dynamics.kuramotoOrderParam_nonneg N _

/-- Upper bound $S_- \le 1$. -/
theorem globalOrderParamMinus_le_one (x θ : ConfigSpace N) :
    globalOrderParamMinus N x θ ≤ 1 :=
  Dynamics.kuramotoOrderParam_le_one N _

private lemma norm_mul_sin_arg_sub (z : ℂ) (α : ℝ) :
    ‖z‖ * Real.sin (Complex.arg z - α) =
      (z * Complex.exp (-Complex.I * (α : ℂ))).im := by
  have hz : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    rw [mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  conv_rhs => rw [hz]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : Complex.I * (Complex.arg z : ℂ) + -Complex.I * (α : ℂ) =
      ((Complex.arg z - α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im]
  ring

private lemma sum_sin_sub_eq_im_meanField (ϕ : Fin N → ℝ) (α : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (ϕ j - α) =
      (Dynamics.kuramotoMeanField N ϕ * Complex.exp (-Complex.I * (α : ℂ))).im := by
  have hprod :
      Dynamics.kuramotoMeanField N ϕ * Complex.exp (-Complex.I * (α : ℂ)) =
        (N : ℝ)⁻¹ • ∑ j : Fin N, Complex.exp (((ϕ j - α : ℝ) : ℂ) * Complex.I) := by
    rw [Dynamics.kuramotoMeanField_def, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, Complex.smul_im, smul_eq_mul, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.exp_ofReal_mul_I_im]

private lemma globalOrderParamPlus_mul_sin (x θ : ConfigSpace N) (α : ℝ) :
    globalOrderParamPlus N x θ * Real.sin (globalOrderPhasePlus N x θ - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x j + θ j) - α) := by
  rw [globalOrderParamPlus_def, globalOrderPhasePlus_def, norm_mul_sin_arg_sub,
    globalMeanFieldPlus, sum_sin_sub_eq_im_meanField]

private lemma globalOrderParamMinus_mul_sin (x θ : ConfigSpace N) (α : ℝ) :
    globalOrderParamMinus N x θ * Real.sin (globalOrderPhaseMinus N x θ - α) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x j - θ j) - α) := by
  rw [globalOrderParamMinus_def, globalOrderPhaseMinus_def, norm_mul_sin_arg_sub,
    globalMeanFieldMinus, sum_sin_sub_eq_im_meanField]

private lemma sin_mul_cos_eq_half_sin_sum_add_sin_diff (dx dθ : ℝ) :
    Real.sin dx * Real.cos dθ =
      (1 / 2 : ℝ) * (Real.sin (dx + dθ) + Real.sin (dx - dθ)) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma sin_mul_cos_eq_half_sin_sum_sub_sin_diff (dx dθ : ℝ) :
    Real.sin dθ * Real.cos dx =
      (1 / 2 : ℝ) * (Real.sin (dx + dθ) - Real.sin (dx - dθ)) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Order-parameter reformulation of the spatial velocity field (`\eqref{sw_position_xeq2}`):
$$\dot{x}_i = u_i + \frac{J}{2}\Big(S_+ \sin(\psi_+ - (x_i + \theta_i))
  + S_- \sin(\psi_- - (x_i - \theta_i))\Big).$$ -/
theorem positionVel_eq_orderParam (u : ConfigSpace N) (J : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    positionVel N u J x θ i =
      u i + (J / 2) *
        (globalOrderParamPlus N x θ *
            Real.sin (globalOrderPhasePlus N x θ - (x i + θ i)) +
          globalOrderParamMinus N x θ *
            Real.sin (globalOrderPhaseMinus N x θ - (x i - θ i))) := by
  rw [positionVel_def, globalOrderParamPlus_mul_sin, globalOrderParamMinus_mul_sin,
    ← mul_add, ← Finset.sum_add_distrib]
  have hsum :
      ∑ j : Fin N, (Real.sin ((x j + θ j) - (x i + θ i)) + Real.sin ((x j - θ j) - (x i - θ i))) =
        2 * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
    have h2 : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
    rw [h1, h2, sin_mul_cos_eq_half_sin_sum_add_sin_diff]
    ring
  rw [hsum]
  ring

/-- Order-parameter reformulation of the internal phase velocity field (`\eqref{sw_phase_eq2}`):
$$\dot{\theta}_i = \omega_i + \frac{K}{2}\Big(S_+ \sin(\psi_+ - (x_i + \theta_i))
  - S_- \sin(\psi_- - (x_i - \theta_i))\Big).$$ -/
theorem phaseVel_eq_orderParam (ω : ConfigSpace N) (K : ℝ) (x θ : ConfigSpace N)
    (i : Fin N) :
    phaseVel N ω K x θ i =
      ω i + (K / 2) *
        (globalOrderParamPlus N x θ *
            Real.sin (globalOrderPhasePlus N x θ - (x i + θ i)) -
          globalOrderParamMinus N x θ *
            Real.sin (globalOrderPhaseMinus N x θ - (x i - θ i))) := by
  rw [phaseVel_def, globalOrderParamPlus_mul_sin, globalOrderParamMinus_mul_sin,
    ← mul_sub, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ j : Fin N, (Real.sin ((x j + θ j) - (x i + θ i)) - Real.sin ((x j - θ j) - (x i - θ i))) =
        2 * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
    have h2 : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
    rw [h1, h2, sin_mul_cos_eq_half_sin_sum_sub_sin_diff]
    ring
  rw [hsum]
  ring

end OrderParameters

section CollectiveStates

/-- In a synchronized configuration where all $N > 0$ swarmalators share position $x_0$ and phase
$\theta_0$, both global order parameters attain equal maximal value $S_+ = S_- = 1$. -/
theorem globalOrderParam_sync_eq_one {N : ℕ} (hN : 0 < N) (x₀ θ₀ : ℝ) :
    globalOrderParamPlus N (WithLp.toLp 2 (fun _ : Fin N ↦ x₀))
        (WithLp.toLp 2 (fun _ : Fin N ↦ θ₀)) = 1 ∧
      globalOrderParamMinus N (WithLp.toLp 2 (fun _ : Fin N ↦ x₀))
        (WithLp.toLp 2 (fun _ : Fin N ↦ θ₀)) = 1 := by
  constructor
  · exact Dynamics.kuramotoOrderParam_const hN (x₀ + θ₀)
  · exact Dynamics.kuramotoOrderParam_const hN (x₀ - θ₀)

/-- In a phase-wave configuration where $x_j + \theta_j$ is locked while $x_j - \theta_j$ takes
antiphase values $0$ and $\pi$ ($N = 2$), one order parameter equals $1$ while the other vanishes:
$S_+ = 1$ and $S_- = 0$. -/
theorem globalOrderParam_phaseWave_example :
    let x : ConfigSpace 2 := WithLp.toLp 2 ![0, Real.pi / 2]
    let θ : ConfigSpace 2 := WithLp.toLp 2 ![0, -(Real.pi / 2)]
    globalOrderParamPlus 2 x θ = 1 ∧ globalOrderParamMinus 2 x θ = 0 := by
  intro x θ
  have hplus_fun : (fun j : Fin 2 ↦ x j + θ j) = fun _ ↦ 0 := by
    ext j
    fin_cases j <;> simp [x, θ]
  have hminus_fun : (fun j : Fin 2 ↦ x j - θ j) = ![0, Real.pi] := by
    ext j
    fin_cases j
    · simp [x, θ]
    · simp [x, θ]
  constructor
  · rw [globalOrderParamPlus, hplus_fun]
    exact Dynamics.kuramotoOrderParam_const (by norm_num) 0
  · rw [globalOrderParamMinus, hminus_fun]
    exact Dynamics.kuramotoOrderParam_two_zero_pi

/-- In an asynchronous balanced configuration ($N = 4$ with $(x_j, \theta_j) \in
\{(0, 0), (\pi, 0), (0, \pi), (\pi, \pi)\}$), both global order parameters vanish:
$S_+ = S_- = 0$. -/
theorem globalOrderParam_async_example :
    let x : ConfigSpace 4 := WithLp.toLp 2 ![0, Real.pi, 0, Real.pi]
    let θ : ConfigSpace 4 := WithLp.toLp 2 ![0, 0, Real.pi, Real.pi]
    globalOrderParamPlus 4 x θ = 0 ∧ globalOrderParamMinus 4 x θ = 0 := by
  intro x θ
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have htwo_pi : Complex.exp (Complex.I * ((Real.pi : ℂ) + (Real.pi : ℂ))) = 1 := by
    rw [mul_add, Complex.exp_add, hpi]
    norm_num
  have hneg_pi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, hpi]
    norm_num
  constructor
  · simp only [globalOrderParamPlus, Dynamics.kuramotoOrderParam_def,
      Dynamics.kuramotoMeanField_def, Fin.sum_univ_four]
    simp [x, θ, hpi, htwo_pi]
  · simp only [globalOrderParamMinus, Dynamics.kuramotoOrderParam_def,
      Dynamics.kuramotoMeanField_def, Fin.sum_univ_four]
    simp [x, θ, hpi, hneg_pi]

end CollectiveStates

end Papers.arxiv_2411_19605
