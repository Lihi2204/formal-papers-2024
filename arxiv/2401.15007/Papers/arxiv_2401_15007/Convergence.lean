module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Lou, Shigeng Sun, Jorge Nocedal,
   "Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design",
   arXiv:2401.15007v2, https://arxiv.org/abs/2401.15007v2, DOI: https://doi.org/10.1137/24m1632279.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15007.NoiseEstimation
public import Papers.arxiv_2401_15007.Stationarity
public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.LiminfLimsup

import Papers.arxiv_2401_15007.AcousticHorn
import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.ENNReal.Real

/-!
# Global Convergence Analysis of Gradient Projection with Relaxed Line Search

Formalization under standard Lean axioms of the global convergence theory for the noisy gradient
projection algorithm with relaxed Armijo backtracking (`GP-LS`) from Yuchen Lou, Shigeng Sun, and
Jorge Nocedal, *Design Guidelines for Noise-Tolerant Optimization with Applications in Robust
Design* (`arXiv:2401.15007v2`):

1. **Threshold $\gamma^2$, stationarity scaling, and neighborhood radius $\bar{\epsilon}$**:
   `gammaSq`, `stationaryScale`, `stationaryRadius`, positivity and upper bounds under
   $\alpha_0 > 0$, $c > 0$, $\alpha_0 + 2c < 1$, exact step-coefficient identity, monotonicity in
   the noise-to-signal ratio, and zero-noise vanishing.
2. **Noisy smooth descent, finite backtracking termination, and sharp step-size bounds**:
   vector-level and oracle-level descent inequalities along projected steps, guaranteed finite
   termination of relaxed Armijo backtracking whenever $\epsilon_b < \epsilon_A$, explicit
   step-size floor for $c < 1$, sharp $\min(1, \rho / (\alpha_0 L))$ step-size lower bound in the
   signal-dominated regime, noiseless unit-step acceptance when $\alpha_0 L \le 1$, per-iteration
   objective reduction bounds, and a concrete `EuclideanSpace ℝ (Fin 6)` counterexample for the
   unclamped $\rho / (\alpha_0 L)$ intermediate lower bound when $\alpha_0 L < \rho$.
3. **Global convergence to an $O(\epsilon_b + \epsilon_A + \epsilon_g^2)$ stationary neighborhood**:
   general convergence for sample-inconsistent `GP-LS` trajectories (`fTildeSeq`, `gTildeSeq`) and
   specialization to `gpLSIter` for all $L > 0$ (both $\alpha_0 L \le 1$ and $\alpha_0 L > 1$),
   expressed simultaneously via `Filter.Frequently`, `Filter.IsCoboundedUnder` with real
   `Filter.liminf`, and `ℝ≥0∞`-valued `Filter.liminf`, together with exact zero-noise stationarity
   convergence `gpLS_noiseless_tendsto_stationary_zero`.
4. **Bounded hyperrectangle and forward finite-difference corollaries, unbounded-domain
   counterexample, and 6D non-vacuity witness**: automatic `BddBelow` deduction on compact
   `Convex.euclideanBox bL bU`, end-to-end convergence with `forwardFDGrad`, a
   `EuclideanSpace ℝ (Fin 6)` counterexample showing pointwise finiteness $f(x) > -\infty$ without
   boundedness below does not suffice on unbounded closed convex sets, and a joint 6D acoustic
   design-box non-vacuity witness with genuine objective and forward-difference gradient noise.

## Main declarations

- **Thresholds and stationary radius**: `Papers.arxiv_2401_15007.gammaSq`,
  `Papers.arxiv_2401_15007.stationaryScale`, `Papers.arxiv_2401_15007.stationaryRadius`,
  `Papers.arxiv_2401_15007.stationaryRadius_eq_paper_formula`,
  `Papers.arxiv_2401_15007.gammaSq_pos`, `Papers.arxiv_2401_15007.gammaSq_lt`,
  `Papers.arxiv_2401_15007.stationaryScale_pos`,
  `Papers.arxiv_2401_15007.case1_step_coeff_eq_half`,
  `Papers.arxiv_2401_15007.stationaryRadius_pos`,
  `Papers.arxiv_2401_15007.stationaryRadius_zero_noise`.
- **Noisy smooth descent and backtracking analysis**:
  `Papers.arxiv_2401_15007.f_add_smul_projStep_le`,
  `Papers.arxiv_2401_15007.f_add_smul_noisySearchDir_le`,
  `Papers.arxiv_2401_15007.fTilde_add_smul_noisySearchDir_le`,
  `Papers.arxiv_2401_15007.exists_gpLS_backtrack`,
  `Papers.arxiv_2401_15007.satisfiesRelaxedArmijo_gpLSStepSize`,
  `Papers.arxiv_2401_15007.gpLSStepSize_ge_of_lt_one`,
  `Papers.arxiv_2401_15007.f_add_smul_noisySearchDir_le_of_case1`,
  `Papers.arxiv_2401_15007.satisfiesRelaxedArmijo_of_case1`,
  `Papers.arxiv_2401_15007.min_one_le_gpLSStepSize_of_case1`,
  `Papers.arxiv_2401_15007.min_one_le_gpLSStepSize_of_noiseSignalRatio_le`,
  `Papers.arxiv_2401_15007.exists_case1_gpLSStepSize_lt_div`.
- **Global convergence of `GP-LS`**:
  `Papers.arxiv_2401_15007.gpLS_inconsistent_frequently_stationary_lt`,
  `Papers.arxiv_2401_15007.gpLS_inconsistent_liminf_stationary_le`,
  `Papers.arxiv_2401_15007.gpLS_frequently_stationary_lt`,
  `Papers.arxiv_2401_15007.gpLS_liminf_stationary_le`,
  `Papers.arxiv_2401_15007.gpLS_liminf_ennreal_stationary_le`,
  `Papers.arxiv_2401_15007.gpLS_noiseless_tendsto_stationary_zero`.
- **Euclidean-box corollaries, counterexample, and 6D witness**:
  `Papers.arxiv_2401_15007.gpLS_euclideanBox_liminf_stationary_le`,
  `Papers.arxiv_2401_15007.gpLS_euclideanBox_forwardFD_liminf_stationary_le`,
  `Papers.arxiv_2401_15007.exists_unbounded_counterexample_pointwise_finite`,
  `Papers.arxiv_2401_15007.acousticDesignBox_nonvacuity_witness`.

## Source correspondence

Anchored to `siam_arxiv.tex` (`arXiv:2401.15007v2`):
- Section 6, Assumptions 6.1–6.4 and finite-difference gradient remark: hypotheses of
  `gpLS_liminf_stationary_le`, `gpLS_euclideanBox_liminf_stationary_le`, and
  `gpLS_euclideanBox_forwardFD_liminf_stationary_le`.
- Section 6, Theorem 6.6 and Equations `(6.15)`–`(6.32)`: `gammaSq`, `stationaryScale`,
  `stationaryRadius`, `f_add_smul_projStep_le`, `fTilde_add_smul_noisySearchDir_le`,
  `exists_gpLS_backtrack`, `min_one_le_gpLSStepSize_of_case1`,
  `gpLS_inconsistent_liminf_stationary_le`, and `gpLS_liminf_stationary_le` (see `README.md` for
  formalization notes on uniform lower boundedness in Assumption 6.1 and the unit-step cap in
  `(6.26)`).
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2401_15007

/-! ### 1. Threshold $\gamma^2$, Stationarity Scaling, and Neighborhood Radius $\bar{\epsilon}$ -/

section ThresholdAndRadius

/-- Squared noise-to-signal threshold
$\gamma^2 = \frac{(1 - 2c - \alpha_0)(1 - \alpha_0)}{(1 - 2c - \alpha_0)(3\alpha_0 + 1) + 2}$
separating the signal-dominated and noise-dominated regimes in `GP-LS`. -/
noncomputable def gammaSq (α₀ c : ℝ) : ℝ :=
  (1 - 2 * c - α₀) * (1 - α₀) / ((1 - 2 * c - α₀) * (3 * α₀ + 1) + 2)

/-- Definitional unfolding of `gammaSq`. -/
theorem gammaSq_def :
    gammaSq = fun α₀ c ↦ (1 - 2 * c - α₀) * (1 - α₀) / ((1 - 2 * c - α₀) * (3 * α₀ + 1) + 2) := by
  rfl

/-- Pointwise evaluation of `gammaSq`. -/
@[simp, grind =] theorem gammaSq_apply (α₀ c : ℝ) :
    gammaSq α₀ c = (1 - 2 * c - α₀) * (1 - α₀) / ((1 - 2 * c - α₀) * (3 * α₀ + 1) + 2) := by rfl

/-- Positive scaling factor
$\frac{1}{2} - \frac{\alpha_0}{2} - \left(\frac{3\alpha_0}{2} + \frac{1}{2}\right)\gamma^2$
relating $-\tilde{p}_k^T \tilde{g}_k$ to $-p_k^T g_k$ in the signal-dominated regime. -/
noncomputable def stationaryScale (α₀ c : ℝ) : ℝ :=
  1 / 2 - α₀ / 2 - (3 * α₀ / 2 + 1 / 2) * gammaSq α₀ c

/-- Definitional unfolding of `stationaryScale`. -/
theorem stationaryScale_def :
    stationaryScale = fun α₀ c ↦ 1 / 2 - α₀ / 2 - (3 * α₀ / 2 + 1 / 2) * gammaSq α₀ c := by rfl

/-- Pointwise evaluation of `stationaryScale`. -/
@[simp, grind =] theorem stationaryScale_apply (α₀ c : ℝ) :
    stationaryScale α₀ c = 1 / 2 - α₀ / 2 - (3 * α₀ / 2 + 1 / 2) * gammaSq α₀ c := by rfl

/-- Asymptotic stationarity neighborhood radius
$\bar{\epsilon} = \frac{\epsilon_g^2}{\gamma^2} +
\frac{2\alpha_0 L}{c \rho\,\mathrm{stationaryScale}(\alpha_0, c)}(\epsilon_A + \epsilon_b)$
for `GP-LS` under bounded objective and gradient noise. -/
noncomputable def stationaryRadius (α₀ c ρ L εb εg εA : ℝ) : ℝ :=
  εg ^ 2 / gammaSq α₀ c + 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb)

/-- Definitional unfolding of `stationaryRadius`. -/
theorem stationaryRadius_def :
    stationaryRadius = fun α₀ c ρ L εb εg εA ↦
      εg ^ 2 / gammaSq α₀ c + 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb) := by rfl

/-- Pointwise evaluation of `stationaryRadius`. -/
@[simp, grind =] theorem stationaryRadius_apply (α₀ c ρ L εb εg εA : ℝ) :
    stationaryRadius α₀ c ρ L εb εg εA =
      εg ^ 2 / gammaSq α₀ c + 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb) := by rfl

/-- Expanded formula for `stationaryRadius` with `stationaryScale` written out explicitly. -/
theorem stationaryRadius_eq_paper_formula (α₀ c ρ L εb εg εA : ℝ) :
    stationaryRadius α₀ c ρ L εb εg εA =
      εg ^ 2 / gammaSq α₀ c +
        2 * α₀ * L /
          (c * ρ * (1 / 2 - α₀ / 2 - (3 * α₀ / 2 + 1 / 2) * gammaSq α₀ c)) * (εA + εb) := by
  rw [stationaryRadius_apply, stationaryScale_apply]

private lemma gammaSq_denom_pos {α₀ c : ℝ} (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) :
    0 < (1 - 2 * c - α₀) * (3 * α₀ + 1) + 2 := by
  have hu : 0 < 1 - 2 * c - α₀ := by linarith
  have hv : 0 < 3 * α₀ + 1 := by linarith
  positivity

/-- Strict positivity of `gammaSq α₀ c` whenever `0 < α₀`, `0 < c`, and `α₀ + 2 * c < 1`. -/
theorem gammaSq_pos {α₀ c : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1) :
    0 < gammaSq α₀ c := by
  rw [gammaSq_apply]
  exact div_pos (mul_pos (by linarith) (by linarith)) (gammaSq_denom_pos hα₀ hstep)

/-- Closed-form identity for `1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c`. -/
theorem one_sub_alpha0_sub_mul_gammaSq_eq {α₀ c : ℝ} (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) :
    1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c =
      2 * (1 - α₀) / ((1 - 2 * c - α₀) * (3 * α₀ + 1) + 2) := by
  set D : ℝ := (1 - 2 * c - α₀) * (3 * α₀ + 1) + 2
  have hD : D ≠ 0 := (gammaSq_denom_pos hα₀ hstep).ne'
  rw [gammaSq_apply, show (1 - 2 * c - α₀) * (3 * α₀ + 1) + 2 = D from rfl]
  refine mul_right_cancel₀ hD ?_
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
  dsimp only [D]; ring

/-- Upper bound `gammaSq α₀ c < (1 - α₀) / (3 * α₀ + 1)` under `0 < α₀`, `0 < c`, and
`α₀ + 2 * c < 1`. -/
theorem gammaSq_lt {α₀ c : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1) :
    gammaSq α₀ c < (1 - α₀) / (3 * α₀ + 1) := by
  rw [lt_div_iff₀ (by linarith : 0 < 3 * α₀ + 1)]
  have hpos : 0 < 1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c := by
    rw [one_sub_alpha0_sub_mul_gammaSq_eq hα₀ hstep]
    exact div_pos (by linarith) (gammaSq_denom_pos hα₀ hstep)
  linarith

/-- Strict positivity of `stationaryScale α₀ c` whenever `0 < α₀`, `0 < c`, and
`α₀ + 2 * c < 1`. -/
theorem stationaryScale_pos {α₀ c : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1) :
    0 < stationaryScale α₀ c := by
  have hlt := (lt_div_iff₀ (by linarith : 0 < 3 * α₀ + 1)).mp (gammaSq_lt hα₀ hc hstep)
  rw [stationaryScale_apply]; linarith

/-- Exact algebraic identity
`-c - gammaSq α₀ c / (1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c) - α₀ / 2 + 1 = 1 / 2` calibrating the
threshold `gammaSq α₀ c`. -/
theorem case1_step_coeff_eq_half {α₀ c : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1) :
    -c - gammaSq α₀ c / (1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c) - α₀ / 2 + 1 = 1 / 2 := by
  set D : ℝ := (1 - 2 * c - α₀) * (3 * α₀ + 1) + 2
  have hden_pos : 0 < 2 * (1 - α₀) / D :=
    div_pos (by linarith) (gammaSq_denom_pos hα₀ hstep)
  have hquot : gammaSq α₀ c / (1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c) = (1 - 2 * c - α₀) / 2 := by
    rw [one_sub_alpha0_sub_mul_gammaSq_eq hα₀ hstep, gammaSq_apply,
      show (1 - 2 * c - α₀) * (3 * α₀ + 1) + 2 = D from rfl, div_eq_iff hden_pos.ne']
    ring
  rw [hquot]; ring

/-- Monotonicity of the step-length coefficient over `γkSq ≤ gammaSq α₀ c`: the denominator
`1 - α₀ - (3 * α₀ + 1) * γkSq` stays strictly positive and the step-length factor is at least
`1 / 2`. -/
theorem half_le_case1_step_coeff_of_le_gammaSq {α₀ c γkSq : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c)
    (hstep : α₀ + 2 * c < 1) (hγ : γkSq ≤ gammaSq α₀ c) :
    0 < 1 - α₀ - (3 * α₀ + 1) * γkSq ∧
      1 / 2 ≤ -c - γkSq / (1 - α₀ - (3 * α₀ + 1) * γkSq) - α₀ / 2 + 1 := by
  have hscale := stationaryScale_pos hα₀ hc hstep
  rw [stationaryScale_apply] at hscale
  have hd_gamma : 0 < 1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c := by linarith
  have hd_k : 0 < 1 - α₀ - (3 * α₀ + 1) * γkSq := by nlinarith
  refine ⟨hd_k, ?_⟩
  rw [← case1_step_coeff_eq_half hα₀ hc hstep]
  have hquot : γkSq / (1 - α₀ - (3 * α₀ + 1) * γkSq) ≤
      gammaSq α₀ c / (1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c) := by
    rw [div_le_div_iff₀ hd_k hd_gamma]; nlinarith [show 0 < 1 - α₀ by linarith]
  linarith

/-- Strict positivity of `stationaryRadius` whenever `0 < ρ`, `0 < L`, `0 ≤ εg`, `0 < εb`, and
`εb < εA`. -/
theorem stationaryRadius_pos {α₀ c ρ L εb εg εA : ℝ} (hα₀ : 0 < α₀) (hc : 0 < c)
    (hstep : α₀ + 2 * c < 1) (hρ : 0 < ρ) (hL : 0 < L) (hεg : 0 ≤ εg) (hεb : 0 < εb)
    (hεA : εb < εA) : 0 < stationaryRadius α₀ c ρ L εb εg εA := by
  rw [stationaryRadius_apply]
  have hγ := gammaSq_pos hα₀ hc hstep
  have hs := stationaryScale_pos hα₀ hc hstep
  have hterm1 : 0 ≤ εg ^ 2 / gammaSq α₀ c := div_nonneg (pow_nonneg hεg 2) hγ.le
  have hterm2 : 0 < 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb) := by
    have hsum : 0 < εA + εb := by linarith
    positivity
  linarith

/-- In the noiseless limit `εb = 0`, `εg = 0`, `εA = 0`, `stationaryRadius` vanishes. -/
theorem stationaryRadius_zero_noise (α₀ c ρ L : ℝ) :
    stationaryRadius α₀ c ρ L 0 0 0 = 0 := by
  rw [stationaryRadius_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, mul_zero]

/-- Monotonicity of `stationaryRadius` with respect to the noise bounds `(εb, εg, εA)`. -/
theorem stationaryRadius_mono_noise {α₀ c ρ L εb₁ εb₂ εg₁ εg₂ εA₁ εA₂ : ℝ} (hα₀ : 0 < α₀)
    (hc : 0 < c) (hstep : α₀ + 2 * c < 1) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hεb : εb₁ ≤ εb₂) (hεg0 : 0 ≤ εg₁) (hεg : εg₁ ≤ εg₂) (hεA : εA₁ ≤ εA₂) :
    stationaryRadius α₀ c ρ L εb₁ εg₁ εA₁ ≤ stationaryRadius α₀ c ρ L εb₂ εg₂ εA₂ := by
  rw [stationaryRadius_apply, stationaryRadius_apply]
  have hγ := gammaSq_pos hα₀ hc hstep
  have hs := stationaryScale_pos hα₀ hc hstep
  have h1 : εg₁ ^ 2 / gammaSq α₀ c ≤ εg₂ ^ 2 / gammaSq α₀ c :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hεg0 hεg 2) hγ.le
  have h2 : 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA₁ + εb₁) ≤
      2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA₂ + εb₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end ThresholdAndRadius

/-! ### 2. Noisy Smooth Descent, Backtracking Termination, and Sharp Case-1 Step-Size Bound -/

section SmoothDescentAndBacktracking

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Smooth descent inequality along an arbitrary projected step `projStep Ω α₀ gVec x` for
`0 < β ≤ 1`, valid for both state-dependent and sample-inconsistent gradients. -/
theorem f_add_smul_projStep_le {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f : Euc → ℝ} {L β : ℝ} (α₀ : ℝ) {x : Euc} (hx : x ∈ Ω) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (gVec : Euc) :
    f (x + β • projStep Ω α₀ gVec x) ≤
      f x + ((α₀ / 2 - 1) * β + α₀ * L / 2 * β ^ 2) * (-⟪projStep Ω α₀ gVec x, gVec⟫_ℝ) +
        β / 2 * ‖∇ f x - gVec‖ ^ 2 := by
  set pTilde := projStep Ω α₀ gVec x
  rcases lt_or_ge L 0 with hL_neg | hL_nonneg
  · have hp_mem : Optimization.metricProj Ω (x - α₀ • gVec) ∈ Ω :=
      Optimization.metricProj_mem ⟨x, hx⟩ hclosed hconv _
    have hnorm_zero : ‖Optimization.metricProj Ω (x - α₀ • gVec) - x‖ = 0 := by
      have hle := hlip (Optimization.metricProj Ω (x - α₀ • gVec)) hp_mem x hx
      nlinarith [norm_nonneg (∇ f (Optimization.metricProj Ω (x - α₀ • gVec)) - ∇ f x),
        norm_nonneg (Optimization.metricProj Ω (x - α₀ • gVec) - x)]
    have hp_zero : pTilde = 0 := by
      rw [show pTilde = Optimization.metricProj Ω (x - α₀ • gVec) - x from
        projStep_def Ω α₀ gVec x]
      exact norm_eq_zero.mp hnorm_zero
    rw [hp_zero, smul_zero, add_zero, inner_zero_left, neg_zero, mul_zero, add_zero]
    linarith [show 0 ≤ β / 2 * ‖∇ f x - gVec‖ ^ 2 by positivity]
  · have hseg : ∀ t ∈ Icc 0 β, x + t • pTilde ∈ Ω := fun t ht ↦
      add_smul_projStep_mem hclosed hconv ht.1 (ht.2.trans hβ1) α₀ gVec hx
    have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment hβ0.le hseg hdiff hlip
    have hp_sq : ‖pTilde‖ ^ 2 ≤ α₀ * (-⟪pTilde, gVec⟫_ℝ) := by
      linarith [norm_projStep_sq_le hclosed hconv hx α₀ gVec]
    have hquad : (L / 2) * β ^ 2 * ‖pTilde‖ ^ 2 ≤ (α₀ * L / 2) * β ^ 2 * (-⟪pTilde, gVec⟫_ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hp_sq (by positivity : 0 ≤ (L / 2) * β ^ 2)]
    have hsplit : ⟪∇ f x, pTilde⟫_ℝ = -(-⟪pTilde, gVec⟫_ℝ) + ⟪∇ f x - gVec, pTilde⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm gVec pTilde]; ring
    have hcs_amgm : ⟪∇ f x - gVec, pTilde⟫_ℝ ≤
        (α₀ / 2) * (-⟪pTilde, gVec⟫_ℝ) + (1 / 2) * ‖∇ f x - gVec‖ ^ 2 := by
      nlinarith [real_inner_le_norm (∇ f x - gVec) pTilde,
        sq_nonneg (‖pTilde‖ - ‖∇ f x - gVec‖), hp_sq]
    rw [hsplit] at hdesc
    nlinarith [mul_le_mul_of_nonneg_left hcs_amgm hβ0.le]

/-- Smooth descent inequality along `noisySearchDir Ω α₀ gTilde x` in terms of
`-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ` and `‖gradNoise f gTilde x‖`. -/
theorem f_add_smul_noisySearchDir_le {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f : Euc → ℝ} {gTilde : Euc → Euc} {L β : ℝ} (α₀ : ℝ) {x : Euc} (hx : x ∈ Ω)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) :
    f (x + β • noisySearchDir Ω α₀ gTilde x) ≤
      f x + ((α₀ / 2 - 1) * β + α₀ * L / 2 * β ^ 2) *
        (-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ) + β / 2 * ‖gradNoise f gTilde x‖ ^ 2 := by
  simpa only [noisySearchDir_eq_projStep, gradNoise_eq_sub] using
    f_add_smul_projStep_le hclosed hconv α₀ hx hβ0 hβ1 hdiff hlip (gTilde x)

/-- Relaxed noisy descent inequality along `noisySearchDir Ω α₀ gTilde x` under bounded function
evaluation error `|fTilde z - f z| ≤ εb` on `Ω`. -/
theorem fTilde_add_smul_noisySearchDir_le {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L β εb : ℝ} (α₀ : ℝ) {x : Euc} (hx : x ∈ Ω)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) :
    fTilde (x + β • noisySearchDir Ω α₀ gTilde x) ≤
      fTilde x + ((α₀ / 2 - 1) * β + α₀ * L / 2 * β ^ 2) *
        (-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ) +
        β / 2 * ‖gradNoise f gTilde x‖ ^ 2 + 2 * εb := by
  have hx_step : x + β • noisySearchDir Ω α₀ gTilde x ∈ Ω := by
    rw [noisySearchDir_eq_projStep]
    exact add_smul_projStep_mem hclosed hconv hβ0.le hβ1 α₀ (gTilde x) hx
  have hf_bound := f_add_smul_noisySearchDir_le hclosed hconv α₀ hx hβ0 hβ1 hdiff hlip
    (gTilde := gTilde)
  linarith [(abs_le.mp (herr_f x hx)).1,
    (abs_le.mp (herr_f (x + β • noisySearchDir Ω α₀ gTilde x) hx_step)).2]

/-- Guaranteed finite backtracking termination for `GP-LS`: whenever `0 < ρ < 1` and `εb < εA`,
the relaxed Armijo condition is satisfied at `ρ ^ j` for some `j : ℕ`. -/
theorem exists_gpLS_backtrack {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : Euc → ℝ} (gTilde : Euc → Euc) {L ρ : ℝ} (c α₀ : ℝ) {εb εA : ℝ} {x : Euc}
    (hx : x ∈ Ω) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεA : εb < εA) :
    ∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j) := by
  set pTilde := noisySearchDir Ω α₀ gTilde x
  set S : ℝ := -⟪pTilde, gTilde x⟫_ℝ
  set A : ℝ := (α₀ / 2 - 1 + c) * S + (1 / 2) * ‖gradNoise f gTilde x‖ ^ 2
  set B : ℝ := (α₀ * L / 2) * S
  have hpow0 : Tendsto (fun j : ℕ ↦ ρ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have hquad0 : Tendsto (fun j : ℕ ↦ A * ρ ^ j + B * (ρ ^ j) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      (hpow0.const_mul A).add ((hpow0.pow 2).const_mul B)
  obtain ⟨j, hj⟩ := (hquad0.eventually (gt_mem_nhds (show 0 < 2 * (εA - εb) by linarith))).exists
  refine ⟨j, ?_⟩
  rw [satisfiesRelaxedArmijo_iff]
  have hdesc := fTilde_add_smul_noisySearchDir_le hclosed hconv α₀ hx (pow_pos hρ0 j)
    (pow_le_one₀ hρ0.le hρ1.le) hdiff hlip herr_f (gTilde := gTilde)
  have hcomm : ⟪gTilde x, pTilde⟫_ℝ = -S := by dsimp only [S]; rw [real_inner_comm, neg_neg]
  rw [hcomm]
  have hlin : ((α₀ / 2 - 1) * ρ ^ j + α₀ * L / 2 * (ρ ^ j) ^ 2) * S +
      ρ ^ j / 2 * ‖gradNoise f gTilde x‖ ^ 2 - c * ρ ^ j * (-S) =
      A * ρ ^ j + B * (ρ ^ j) ^ 2 := by dsimp only [A, B]; ring
  linarith

/-- Every accepted step size `gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x` satisfies
`SatisfiesRelaxedArmijo` whenever `0 < ρ < 1` and `εb < εA`. -/
theorem satisfiesRelaxedArmijo_gpLSStepSize {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f fTilde : Euc → ℝ} (gTilde : Euc → Euc) {L ρ : ℝ} (c α₀ : ℝ)
    {εb εA : ℝ} {x : Euc} (hx : x ∈ Ω) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεA : εb < εA) :
    SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x)
      (gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x) :=
  gpLSStepSize_spec (exists_gpLS_backtrack hclosed hconv gTilde c α₀ hx hρ0 hρ1 hdiff hlip
    herr_f hεA)

/-- Quantitative step-size floor when `c < 1` and `εb < εA`: since
`-(1 - c) * β * (-⟪pTilde, gTilde x⟫_ℝ) ≤ 0` for `c < 1`, relaxed Armijo holds on `(0, B]` for an
explicit `B > 0` in all noise regimes. -/
theorem gpLSStepSize_ge_of_lt_one {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : Euc → ℝ} (gTilde : Euc → Euc) {L α₀ ρ c εb εA : ℝ} {x : Euc} (hx : x ∈ Ω)
    (hL : 0 < L) (hα₀ : 0 < α₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc1 : c < 1)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεA : εb < εA) :
    let pTilde := noisySearchDir Ω α₀ gTilde x
    let B := min 1 (2 * (εA - εb) /
      (‖gradNoise f gTilde x‖ * ‖pTilde‖ + (L / 2) * ‖pTilde‖ ^ 2 + 1))
    (∃ j : ℕ, SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) pTilde (ρ ^ j)) ∧
      min 1 (ρ * B) ≤ gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x := by
  intro pTilde B
  have hden_pos : 0 < ‖gradNoise f gTilde x‖ * ‖pTilde‖ + (L / 2) * ‖pTilde‖ ^ 2 + 1 := by
    positivity
  have hB_pos : 0 < B := lt_min zero_lt_one (div_pos (by linarith) hden_pos)
  refine gpLSStepSize_ge_min_of_forall_le hρ0 hρ1 hB_pos fun β hβ0 hβB ↦ ?_
  have hβ1 : β ≤ 1 := hβB.trans (min_le_left _ _)
  have hseg : ∀ t ∈ Icc 0 β, x + t • pTilde ∈ Ω := fun t ht ↦ by
    rw [show pTilde = projStep Ω α₀ (gTilde x) x from noisySearchDir_eq_projStep Ω α₀ gTilde x]
    exact add_smul_projStep_mem hclosed hconv ht.1 (ht.2.trans hβ1) α₀ (gTilde x) hx
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment hβ0.le hseg hdiff hlip
  have hx_step : x + β • pTilde ∈ Ω := hseg β ⟨hβ0.le, le_rfl⟩
  have hsplit : ⟪∇ f x, pTilde⟫_ℝ = ⟪gTilde x, pTilde⟫_ℝ + ⟪gradNoise f gTilde x, pTilde⟫_ℝ := by
    rw [gradNoise_eq_sub, inner_sub_left]; ring
  have hcs := real_inner_le_norm (gradNoise f gTilde x) pTilde
  have hlin_drop : 0 ≤ (1 - c) * β * (-⟪pTilde, gTilde x⟫_ℝ) :=
    mul_nonneg (mul_nonneg (sub_pos.mpr hc1).le hβ0.le)
      (neg_inner_noisySearchDir_nonneg hclosed hconv hα₀ hx gTilde)
  have hsq_le : (L / 2) * β ^ 2 * ‖pTilde‖ ^ 2 ≤ (L / 2) * β * ‖pTilde‖ ^ 2 := by
    have hβ_sq : β ^ 2 ≤ β := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_sq (by positivity))
      (sq_nonneg ‖pTilde‖)
  have hβ_mul : β * (‖gradNoise f gTilde x‖ * ‖pTilde‖ + (L / 2) * ‖pTilde‖ ^ 2) ≤
      2 * (εA - εb) := by
    have hle_div : β ≤ 2 * (εA - εb) /
        (‖gradNoise f gTilde x‖ * ‖pTilde‖ + (L / 2) * ‖pTilde‖ ^ 2 + 1) :=
      hβB.trans (min_le_right _ _)
    have hm := (le_div_iff₀ hden_pos).mp hle_div
    nlinarith
  change SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) pTilde β
  rw [satisfiesRelaxedArmijo_iff]
  have hlin_eq : β * ⟪gTilde x, pTilde⟫_ℝ - c * β * ⟪gTilde x, pTilde⟫_ℝ =
      -((1 - c) * β * (-⟪pTilde, gTilde x⟫_ℝ)) := by
    rw [real_inner_comm pTilde (gTilde x)]; ring
  rw [hsplit, mul_add] at hdesc
  have hcs_β := mul_le_mul_of_nonneg_left hcs hβ0.le
  have hcomb : β * ⟪gradNoise f gTilde x, pTilde⟫_ℝ + L / 2 * β ^ 2 * ‖pTilde‖ ^ 2 ≤
      2 * (εA - εb) := by
    calc β * ⟪gradNoise f gTilde x, pTilde⟫_ℝ + L / 2 * β ^ 2 * ‖pTilde‖ ^ 2
        ≤ β * (‖gradNoise f gTilde x‖ * ‖pTilde‖) + L / 2 * β * ‖pTilde‖ ^ 2 :=
          add_le_add hcs_β hsq_le
      _ = β * (‖gradNoise f gTilde x‖ * ‖pTilde‖ + (L / 2) * ‖pTilde‖ ^ 2) := by ring
      _ ≤ 2 * (εA - εb) := hβ_mul
  linarith [(abs_le.mp (herr_f x hx)).1, (abs_le.mp (herr_f (x + β • pTilde) hx_step)).2,
    hdesc, hlin_eq, hlin_drop, hcomb]

/-- Pointwise locality of `gpLSBacktracks` with respect to `gTilde`: replacing `gTilde` by
`fun _ ↦ gTilde x` leaves the backtracking count at `x` unchanged. -/
theorem gpLSBacktracks_const_grad (Ω : Set Euc) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSBacktracks Ω fTilde (fun _ ↦ gTilde x) ρ c α₀ εA x =
      gpLSBacktracks Ω fTilde gTilde ρ c α₀ εA x := by
  have hdir : noisySearchDir Ω α₀ (fun _ ↦ gTilde x) x = noisySearchDir Ω α₀ gTilde x := by
    rw [noisySearchDir_const, noisySearchDir_eq_projStep]
  have hpred : (fun j : ℕ ↦ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ (fun _ ↦ gTilde x) x) (ρ ^ j)) =
      (fun j : ℕ ↦ SatisfiesRelaxedArmijo fTilde c εA x (gTilde x)
      (noisySearchDir Ω α₀ gTilde x) (ρ ^ j)) := by rw [hdir]
  rw [gpLSBacktracks_def, gpLSBacktracks_def]
  exact congrArg (fun P : ℕ → Prop ↦
    @dite ℕ (∃ j, P j) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)) hpred

/-- Pointwise locality of `gpLSStepSize` with respect to `gTilde`. -/
theorem gpLSStepSize_const_grad (Ω : Set Euc) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSStepSize Ω fTilde (fun _ ↦ gTilde x) ρ c α₀ εA x =
      gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x := by
  rw [gpLSStepSize_def, gpLSStepSize_def, gpLSBacktracks_const_grad]

/-- Pointwise locality of `gpLSStep` with respect to `gTilde`: a single `GP-LS` step at `x`
depends on `gTilde` solely through `gTilde x`. -/
theorem gpLSStep_const_grad (Ω : Set Euc) (fTilde : Euc → ℝ) (gTilde : Euc → Euc)
    (ρ c α₀ εA : ℝ) (x : Euc) :
    gpLSStep Ω fTilde (fun _ ↦ gTilde x) ρ c α₀ εA x =
      gpLSStep Ω fTilde gTilde ρ c α₀ εA x := by
  rw [gpLSStep_def, gpLSStep_def, gpLSStepSize_const_grad, noisySearchDir_const,
    noisySearchDir_eq_projStep]

/-- Lower bound on `-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ` in terms of `stationaryScale α₀ c`
in the signal-dominated regime. -/
theorem neg_inner_noisySearchDir_ge_stationaryScale_of_case1 {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f : Euc → ℝ} {gTilde : Euc → Euc} {α₀ c : ℝ} {x : Euc} (hx : x ∈ Ω)
    (hα₀ : 0 < α₀)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)) :
    stationaryScale α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) ≤
      -⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ := by
  have hlb := neg_inner_noisySearchDir_ge_sub_norm_sq hclosed hconv hx hα₀ f gTilde
  rw [stationaryScale_apply]
  nlinarith [show 0 < 3 * α₀ / 2 + 1 / 2 by linarith]

/-- Noiseless sufficient decrease along `noisySearchDir` in the signal-dominated regime for every
`0 < β ≤ 1` with `β ≤ 1 / (α₀ * L)`. -/
theorem f_add_smul_noisySearchDir_le_of_case1 {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ c β : ℝ} {x : Euc}
    (hx : x ∈ Ω) (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβL : β ≤ 1 / (α₀ * L)) :
    f (x + β • noisySearchDir Ω α₀ gTilde x) ≤
      f x + c * β * ⟪gTilde x, noisySearchDir Ω α₀ gTilde x⟫_ℝ := by
  set pTilde := noisySearchDir Ω α₀ gTilde x
  set S := -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ
  set Stilde := -⟪pTilde, gTilde x⟫_ℝ
  have hdesc := f_add_smul_noisySearchDir_le hclosed hconv α₀ hx hβ0 hβ1 hdiff hlip
    (gTilde := gTilde)
  have hscale_pos := stationaryScale_pos hα₀ hc hstep
  have hStilde_ge := neg_inner_noisySearchDir_ge_stationaryScale_of_case1 hclosed hconv hx hα₀
    hcase1
  have hStilde_nn := neg_inner_noisySearchDir_nonneg hclosed hconv hα₀ hx gTilde
  have hhalf := case1_step_coeff_eq_half hα₀ hc hstep
  rw [show 1 - α₀ - (3 * α₀ + 1) * gammaSq α₀ c = 2 * stationaryScale α₀ c by
    rw [stationaryScale_apply]; ring] at hhalf
  have hquot_eq : gammaSq α₀ c / (2 * stationaryScale α₀ c) = 1 / 2 - c - α₀ / 2 := by linarith
  have hnoise_le : (1 / 2) * ‖gradNoise f gTilde x‖ ^ 2 ≤ (1 / 2 - c - α₀ / 2) * Stilde := by
    have h1 : gammaSq α₀ c * S ≤ (gammaSq α₀ c / stationaryScale α₀ c) * Stilde := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hscale_pos]
      nlinarith [gammaSq_pos hα₀ hc hstep]
    have h2 : (1 / 2) * (gammaSq α₀ c / stationaryScale α₀ c) =
        gammaSq α₀ c / (2 * stationaryScale α₀ c) := by field_simp [hscale_pos.ne']
    nlinarith [hcase1, h1, h2, hquot_eq]
  have hαL_le : (α₀ * L) * β ≤ 1 := (le_div_iff₀' (mul_pos hα₀ hL)).mp hβL
  have hquad_coeff : ((α₀ / 2 - 1) * β + α₀ * L / 2 * β ^ 2) +
      β * (1 / 2 - c - α₀ / 2) ≤ -c * β := by nlinarith
  have hcomm : ⟪gTilde x, pTilde⟫_ℝ = -Stilde := by
    dsimp only [Stilde]; rw [real_inner_comm, neg_neg]
  rw [hcomm]
  nlinarith [mul_le_mul_of_nonneg_left hnoise_le hβ0.le,
    mul_le_mul_of_nonneg_right hquad_coeff hStilde_nn]

/-- Relaxed Armijo satisfaction along `noisySearchDir` in the signal-dominated regime for every
`0 < β ≤ 1` with `β ≤ 1 / (α₀ * L)` whenever `εb ≤ εA`. -/
theorem satisfiesRelaxedArmijo_of_case1 {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ c εb εA β : ℝ} {x : Euc} (hx : x ∈ Ω)
    (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεbA : εb ≤ εA)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hβL : β ≤ 1 / (α₀ * L)) :
    SatisfiesRelaxedArmijo fTilde c εA x (gTilde x) (noisySearchDir Ω α₀ gTilde x) β := by
  rw [satisfiesRelaxedArmijo_iff]
  have hx_step : x + β • noisySearchDir Ω α₀ gTilde x ∈ Ω := by
    rw [noisySearchDir_eq_projStep]
    exact add_smul_projStep_mem hclosed hconv hβ0.le hβ1 α₀ (gTilde x) hx
  have hf_le := f_add_smul_noisySearchDir_le_of_case1 hclosed hconv hx hL hα₀ hc hstep hdiff hlip
    hcase1 hβ0 hβ1 hβL
  linarith [(abs_le.mp (herr_f x hx)).1,
    (abs_le.mp (herr_f (x + β • noisySearchDir Ω α₀ gTilde x) hx_step)).2]

/-- When `α₀ * L ≤ 1` in the signal-dominated regime, the initial trial step `β = 1` satisfies
`SatisfiesRelaxedArmijo` and `gpLSStepSize` equals `1`. -/
theorem gpLSStepSize_eq_one_of_case1_of_mul_le_one {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ c εb εA : ℝ} (ρ : ℝ)
    {x : Euc} (hx : x ∈ Ω) (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1)
    (hαL : α₀ * L ≤ 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεbA : εb ≤ εA)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)) :
    gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x = 1 := by
  have hone_le : 1 ≤ 1 / (α₀ * L) := (le_div_iff₀ (mul_pos hα₀ hL)).mpr (by linarith)
  have h0 := satisfiesRelaxedArmijo_of_case1 hclosed hconv hx hL hα₀ hc hstep hdiff hlip herr_f
    hεbA hcase1 zero_lt_one le_rfl hone_le
  rw [gpLSStepSize_def, gpLSBacktracks_eq_zero_of_one h0, pow_zero]

/-- Sharp step-size lower bound in the signal-dominated regime: whenever
`‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)`, `0 < ρ < 1`, and
`εb ≤ εA`, the accepted step size satisfies `min 1 (ρ / (α₀ * L)) ≤ gpLSStepSize`. -/
theorem min_one_le_gpLSStepSize_of_case1 {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ ρ c εb εA : ℝ} {x : Euc} (hx : x ∈ Ω)
    (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεbA : εb ≤ εA)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)) :
    min 1 (ρ / (α₀ * L)) ≤ gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x := by
  rcases le_or_gt (α₀ * L) 1 with hαL | hαL
  · rw [gpLSStepSize_eq_one_of_case1_of_mul_le_one hclosed hconv ρ hx hL hα₀ hc hstep hαL hdiff
      hlip herr_f hεbA hcase1]
    exact min_le_left 1 (ρ / (α₀ * L))
  · have hB_pos : 0 < 1 / (α₀ * L) := div_pos zero_lt_one (mul_pos hα₀ hL)
    have hB_lt_one : 1 / (α₀ * L) < 1 := (div_lt_one (mul_pos hα₀ hL)).mpr hαL
    have hge := (gpLSStepSize_ge_min_of_forall_le hρ0 hρ1 hB_pos fun β hβ0 hβB ↦
      satisfiesRelaxedArmijo_of_case1 hclosed hconv hx hL hα₀ hc hstep hdiff hlip herr_f hεbA
        hcase1 hβ0 (hβB.trans hB_lt_one.le) hβB).2
    rwa [mul_one_div] at hge

/-- Sharp step-size lower bound in the signal-dominated regime formulated via
`¬ IsFirstOrderStationary Ω f x` and `noiseSignalRatio Ω α₀ f gTilde x ^ 2 ≤ gammaSq α₀ c`. -/
theorem min_one_le_gpLSStepSize_of_noiseSignalRatio_le {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ ρ c εb εA : ℝ}
    {x : Euc} (hx : x ∈ Ω) (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεbA : εb ≤ εA)
    (hstat : ¬ IsFirstOrderStationary Ω f x)
    (hratio : noiseSignalRatio Ω α₀ f gTilde x ^ 2 ≤ gammaSq α₀ c) :
    min 1 (ρ / (α₀ * L)) ≤ gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x := by
  have hS_pos : 0 < -⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ :=
    (neg_inner_searchDir_grad_pos_iff_not_stationary hclosed hconv hα₀ f hx (hdiff x hx)).mpr hstat
  have hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) := by
    rw [← noiseSignalRatio_sq hclosed hconv hx hα₀ gTilde (hdiff x hx) hstat]
    exact mul_le_mul_of_nonneg_right hratio hS_pos.le
  exact min_one_le_gpLSStepSize_of_case1 hclosed hconv hx hL hα₀ hc hstep hρ0 hρ1 hdiff hlip
    herr_f hεbA hcase1

private lemma f_gpLSStep_le_of_case1_of_mul_le_one {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ c εb εA : ℝ} (ρ : ℝ)
    {x : Euc} (hx : x ∈ Ω) (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hstep : α₀ + 2 * c < 1)
    (hαL : α₀ * L ≤ 1) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεbA : εb ≤ εA)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)) :
    f (gpLSStep Ω fTilde gTilde ρ c α₀ εA x) ≤
      f x - c * stationaryScale α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) := by
  have hβ_eq := gpLSStepSize_eq_one_of_case1_of_mul_le_one hclosed hconv ρ hx hL hα₀ hc hstep hαL
    hdiff hlip herr_f hεbA hcase1
  have hone_le : 1 ≤ 1 / (α₀ * L) := (le_div_iff₀ (mul_pos hα₀ hL)).mpr (by linarith)
  have hf_one := f_add_smul_noisySearchDir_le_of_case1 hclosed hconv hx hL hα₀ hc hstep hdiff hlip
    hcase1 zero_lt_one le_rfl hone_le
  have hStilde := neg_inner_noisySearchDir_ge_stationaryScale_of_case1 hclosed hconv hx hα₀ hcase1
  rw [gpLSStep_def, hβ_eq]
  rw [real_inner_comm] at hf_one
  nlinarith

private lemma f_gpLSStep_le_of_case1_of_div_le_one {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f fTilde : Euc → ℝ} {gTilde : Euc → Euc} {L α₀ ρ c εb εA : ℝ}
    {x : Euc} (hx : x ∈ Ω) (hL : 0 < L) (hα₀ : 0 < α₀) (hc : 0 < c) (hc1 : c < 1)
    (hstep : α₀ + 2 * c < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hdiv1 : ρ / (α₀ * L) ≤ 1)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ Ω, ∀ z ∈ Ω, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (herr_f : ∀ z ∈ Ω, |fTilde z - f z| ≤ εb) (hεA : εb < εA)
    (hcase1 : ‖gradNoise f gTilde x‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)) :
    f (gpLSStep Ω fTilde gTilde ρ c α₀ εA x) ≤
      f x - c * ρ / (α₀ * L) * stationaryScale α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) +
        2 * εA + 2 * εb := by
  set βk := gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x
  have harm := gpLSStepSize_spec
    (gpLSStepSize_ge_of_lt_one hclosed hconv gTilde hx hL hα₀ hρ0 hρ1 hc1 hdiff hlip herr_f hεA).1
  rw [satisfiesRelaxedArmijo_iff, ← gpLSStep_def] at harm
  have hx_next : gpLSStep Ω fTilde gTilde ρ c α₀ εA x ∈ Ω :=
    gpLSStep_mem hclosed hconv hρ0 hρ1.le hx
  have hβ_ge : ρ / (α₀ * L) ≤ βk := by
    have hmin := min_one_le_gpLSStepSize_of_case1 hclosed hconv hx hL hα₀ hc hstep hρ0 hρ1
      hdiff hlip herr_f hεA.le hcase1
    rwa [min_eq_right hdiv1] at hmin
  have hStilde_ge :=
    neg_inner_noisySearchDir_ge_stationaryScale_of_case1 hclosed hconv hx hα₀ hcase1
  have hS_nn := neg_inner_searchDir_grad_nonneg hclosed hconv hα₀ hx f
  have hscale_pos := stationaryScale_pos hα₀ hc hstep
  have hprod1 : (ρ / (α₀ * L)) * (stationaryScale α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ)) ≤
      βk * (-⟪noisySearchDir Ω α₀ gTilde x, gTilde x⟫_ℝ) :=
    mul_le_mul hβ_ge hStilde_ge (mul_nonneg hscale_pos.le hS_nn)
      (gpLSStepSize_pos Ω fTilde gTilde hρ0 c α₀ εA x).le
  rw [real_inner_comm] at harm
  have hmul_c := mul_le_mul_of_nonneg_left hprod1 hc.le
  have heq : c * ((ρ / (α₀ * L)) * (stationaryScale α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ))) =
      c * ρ / (α₀ * L) * stationaryScale α₀ c * (-⟪searchDir Ω α₀ f x, ∇ f x⟫_ℝ) := by ring
  linarith [(abs_le.mp (herr_f x hx)).2, (abs_le.mp (herr_f _ hx_next)).1]

private lemma hasGradientAt_const_mul_norm_sub_sq {m : ℕ} (a : ℝ)
    (xStar x : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin m) ↦ a * ‖y - xStar‖ ^ 2)
      ((2 * a) • (x - xStar)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ y - xStar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x :=
    (hasFDerivAt_id x).sub_const xStar
  convert (hsub.norm_sq).const_mul a using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_left]
  ring

private lemma gradient_const_mul_norm_sub_sq {m : ℕ} (a : ℝ)
    (xStar x : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin m) ↦ a * ‖y - xStar‖ ^ 2) x = (2 * a) • (x - xStar) :=
  (hasGradientAt_const_mul_norm_sub_sq a xStar x).gradient

/-- **Concrete `EuclideanSpace ℝ (Fin 6)` counterexample to the unclamped `ρ / (α₀ * L)` step-size
bound**: on `Convex.euclideanBox (fun _ ↦ 0) (fun _ ↦ 2)` with
`f x = (1 / 20) * ‖x - (fun _ ↦ 1)‖ ^ 2`, `L = 1 / 10`, `fTilde = f`, `gTilde = ∇ f`, `α₀ = 1 / 4`,
`c = 1 / 4`, `ρ = 1 / 2`, `εb = 1 / 1000`, `εA = 2 / 1000`, and `x₀ = 0`, all convergence
hypotheses and the signal-dominated condition hold, yet
`gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x₀ = 1 < 20 = ρ / (α₀ * L)`. -/
theorem exists_case1_gpLSStepSize_lt_div :
    let xStar : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 6)) :=
      Convex.euclideanBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ (2 : ℝ))
    let f : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ (1 / 20 : ℝ) * ‖x - xStar‖ ^ 2
    let fTilde : EuclideanSpace ℝ (Fin 6) → ℝ := f
    let gTilde : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) := ∇ f
    let L : ℝ := 1 / 10
    let ρ : ℝ := 1 / 2
    let c : ℝ := 1 / 4
    let α₀ : ℝ := 1 / 4
    let εb : ℝ := 1 / 1000
    let εg : ℝ := 1 / 100
    let εA : ℝ := 2 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 6) := 0
    IsClosed Ω ∧ Convex ℝ Ω ∧ BddBelow (f '' Ω) ∧ x₀ ∈ Ω ∧
      0 < L ∧ (∀ x ∈ Ω, DifferentiableAt ℝ f x) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) ∧
      0 < εb ∧ (∀ x ∈ Ω, |fTilde x - f x| ≤ εb) ∧
      0 < εg ∧ (∀ x ∈ Ω, ‖gTilde x - ∇ f x‖ ≤ εg) ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < α₀ ∧ α₀ + 2 * c < 1 ∧ εb < εA ∧
      ¬ IsFirstOrderStationary Ω f x₀ ∧
      noiseSignalRatio Ω α₀ f gTilde x₀ ^ 2 ≤ gammaSq α₀ c ∧
      gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x₀ = 1 ∧
      gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x₀ < ρ / (α₀ * L) := by
  intro xStar Ω f fTilde gTilde L ρ c α₀ εb εg εA x₀
  have hclosed : IsClosed Ω := (Convex.isPolytope_euclideanBox _ _).isCompact.isClosed
  have hconv : Convex ℝ Ω := (Convex.isPolytope_euclideanBox _ _).convex
  have hbdd : BddBelow (f '' Ω) := ⟨0, by rintro _ ⟨x, _, rfl⟩; dsimp only [f]; positivity⟩
  have hx₀ : x₀ ∈ Ω := by
    rw [Convex.mem_euclideanBox_iff]; intro i; simp only [x₀, PiLp.zero_apply]; norm_num
  have hgrad : ∀ x, ∇ f x = (1 / 10 : ℝ) • (x - xStar) := fun x ↦ by
    have h := gradient_const_mul_norm_sub_sq (1 / 20 : ℝ) xStar x; norm_num at h; exact h
  have hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x := fun x _ ↦
    (hasGradientAt_const_mul_norm_sub_sq (1 / 20 : ℝ) xStar x).differentiableAt
  have hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := fun x _ y _ ↦ by
    rw [hgrad x, hgrad y, ← smul_sub, show (x - xStar) - (y - xStar) = x - y by abel,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10)]
  have hnot_stat : ¬ IsFirstOrderStationary Ω f x₀ := by
    rw [isFirstOrderStationary_iff]
    rintro ⟨_, _, hvi⟩
    have hxStar_mem : xStar ∈ Ω := by
      rw [Convex.mem_euclideanBox_iff]; intro i; simp only [xStar]; norm_num
    have h0 := hvi xStar hxStar_mem
    rw [hgrad x₀, show x₀ - xStar = -xStar by dsimp only [x₀]; abel,
      show xStar - x₀ = xStar by dsimp only [x₀]; abel, smul_neg, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at h0
    have hsum : ∑ i : Fin 6, xStar i ^ 2 = 6 := by
      simp only [xStar, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum] at h0; linarith
  have hcase1 :
      ‖gradNoise f gTilde x₀‖ ^ 2 ≤ gammaSq α₀ c * (-⟪searchDir Ω α₀ f x₀, ∇ f x₀⟫_ℝ) := by
    have hγ := gammaSq_pos (by norm_num : (0 : ℝ) < α₀) (by norm_num : (0 : ℝ) < c) (by norm_num)
    have hS := neg_inner_searchDir_grad_nonneg hclosed hconv (by norm_num : (0 : ℝ) < α₀) hx₀ f
    have hz : ‖gradNoise f gTilde x₀‖ ^ 2 = 0 := by
      dsimp only [gTilde]; rw [gradNoise_eq_sub, sub_self, norm_zero, sq, mul_zero]
    rw [hz]; positivity
  have hstep_eq : gpLSStepSize Ω fTilde gTilde ρ c α₀ εA x₀ = 1 :=
    gpLSStepSize_eq_one_of_case1_of_mul_le_one (εb := εb) hclosed hconv ρ hx₀ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdiff hlip
      (fun _ _ ↦ by dsimp only [fTilde, εb]; rw [sub_self, abs_zero]; norm_num)
      (by norm_num) hcase1
  have hratio : noiseSignalRatio Ω α₀ f gTilde x₀ ^ 2 ≤ gammaSq α₀ c := by
    dsimp only [gTilde]; rw [noiseSignalRatio_grad, sq, mul_zero]
    exact (gammaSq_pos (by norm_num) (by norm_num) (by norm_num)).le
  refine ⟨hclosed, hconv, hbdd, hx₀, by norm_num, hdiff, hlip, by norm_num,
    fun _ _ ↦ by dsimp only [fTilde, εb]; rw [sub_self, abs_zero]; norm_num,
    by norm_num, fun _ _ ↦ by dsimp only [gTilde, εg]; rw [sub_self, norm_zero]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hnot_stat, hratio, hstep_eq, ?_⟩
  rw [hstep_eq]; norm_num [ρ, α₀, L]

end SmoothDescentAndBacktracking

/-! ### 3. Global Convergence of Sample-Inconsistent and Standard `GP-LS` -/

section GlobalConvergence

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

private lemma false_of_bddBelow_of_forall_ge_sub {Ω : Set Euc} {f : Euc → ℝ}
    (hbdd : BddBelow (f '' Ω)) {xSeq : ℕ → Euc} (hxk : ∀ k, xSeq k ∈ Ω)
    (K : ℕ) {δ : ℝ} (hδ : 0 < δ) (hdec : ∀ k ≥ K, f (xSeq (k + 1)) ≤ f (xSeq k) - δ) :
    False := by
  obtain ⟨B, hB⟩ := hbdd
  have hiter_le : ∀ m : ℕ, f (xSeq (K + m)) ≤ f (xSeq K) - (m : ℝ) * δ := fun m ↦ by
    induction m with
    | zero => simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero, le_rfl]
    | succ m ih =>
      have hstep := hdec (K + m) (Nat.le_add_right K m)
      rw [← Nat.add_assoc]; push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((f (xSeq K) - B) / δ)
  have hlow : B ≤ f (xSeq (K + m)) := hB ⟨xSeq (K + m), hxk (K + m), rfl⟩
  have hgt : f (xSeq K) - B < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  linarith [hiter_le m]

private lemma gpLSStep_mem_seq {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {fTildeSeq : ℕ → Euc → ℝ} {gTildeSeq : ℕ → Euc} {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) {xSeq : ℕ → Euc} (hx₀ : xSeq 0 ∈ Ω)
    (hiter : ∀ k, xSeq (k + 1) =
      gpLSStep Ω (fTildeSeq k) (fun _ ↦ gTildeSeq k) ρ c α₀ εA (xSeq k)) :
    ∀ k, xSeq k ∈ Ω := fun k ↦ by
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [hiter k]; exact gpLSStep_mem hclosed hconv hρ0 hρ1 ih

/-- **Frequent $\bar{\epsilon}$-stationarity for sample-inconsistent `GP-LS` trajectories**: for
any sequence `xSeq` generated at step `k` by relaxed Armijo backtracking on `fTildeSeq k` along
`projStep Ω α₀ (gTildeSeq k) (xSeq k)` with uniform noise bounds `εb`, `εg`, every threshold
`ε₁ > stationaryRadius α₀ c ρ L εb εg εA` is strictly undercut infinitely often. -/
theorem gpLS_inconsistent_frequently_stationary_lt {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f : Euc → ℝ} (hbdd : BddBelow (f '' Ω))
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {fTildeSeq : ℕ → Euc → ℝ} {εb : ℝ} (hεb : 0 < εb)
    (herr_f : ∀ k, ∀ x ∈ Ω, |fTildeSeq k x - f x| ≤ εb)
    {gTildeSeq : ℕ → Euc} {εg : ℝ} (hεg : 0 < εg) {xSeq : ℕ → Euc}
    (herr_g : ∀ k, ‖gTildeSeq k - ∇ f (xSeq k)‖ ≤ εg)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA) (hx₀ : xSeq 0 ∈ Ω)
    (hiter : ∀ k, xSeq (k + 1) =
      gpLSStep Ω (fTildeSeq k) (fun _ ↦ gTildeSeq k) ρ c α₀ εA (xSeq k))
    {ε₁ : ℝ} (hε₁ : stationaryRadius α₀ c ρ L εb εg εA < ε₁) :
    ∃ᶠ k in atTop, |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ| < ε₁ := by
  have hxk : ∀ k, xSeq k ∈ Ω := gpLSStep_mem_seq hclosed hconv hρ0 hρ1.le hx₀ hiter
  have hγ := gammaSq_pos hα₀ hc0 hstep
  have hscale := stationaryScale_pos hα₀ hc0 hstep
  have hε₁_pos : 0 < ε₁ := (stationaryRadius_pos hα₀ hc0 hstep hρ0 hL hεg.le hεb hεA).trans hε₁
  by_contra hnot
  rw [Filter.not_frequently] at hnot; push Not at hnot
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hnot
  have hcase1_ge : ∀ k ≥ K,
      ‖gradNoise f (fun _ ↦ gTildeSeq k) (xSeq k)‖ ^ 2 ≤
        gammaSq α₀ c * (-⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ) := fun k hk ↦ by
    have hSk : ε₁ ≤ -⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ := by
      simpa only [abs_inner_searchDir_grad_eq_neg hclosed hconv hα₀ (hxk k) f] using hK k hk
    have hterm2_pos : 0 < 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb) := by
      have hsum : 0 < εA + εb := by linarith
      positivity
    have hdiv_lt : εg ^ 2 / gammaSq α₀ c < -⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ := by
      rw [stationaryRadius_apply] at hε₁; linarith
    have hεg_sq : εg ^ 2 < gammaSq α₀ c * (-⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ) := by
      linarith [(div_lt_iff₀ hγ).mp hdiv_lt]
    have hgn : ‖gradNoise f (fun _ ↦ gTildeSeq k) (xSeq k)‖ ^ 2 ≤ εg ^ 2 := by
      rw [norm_gradNoise_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (herr_g k) 2
    exact hgn.trans hεg_sq.le
  rcases le_or_gt (α₀ * L) 1 with hαL | hαL
  · set δ : ℝ := c * stationaryScale α₀ c * ε₁
    refine false_of_bddBelow_of_forall_ge_sub hbdd hxk K (by positivity : 0 < δ) fun k hk ↦ ?_
    have hSk : ε₁ ≤ -⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ := by
      simpa only [abs_inner_searchDir_grad_eq_neg hclosed hconv hα₀ (hxk k) f] using hK k hk
    have hstep_le := f_gpLSStep_le_of_case1_of_mul_le_one hclosed hconv ρ (hxk k) hL hα₀ hc0
      hstep hαL hdiff hlip (herr_f k) hεA.le (hcase1_ge k hk)
    rw [hiter k]
    linarith [mul_le_mul_of_nonneg_left hSk (mul_pos hc0 hscale).le]
  · have hdiv1 : ρ / (α₀ * L) ≤ 1 :=
      (div_le_one (mul_pos hα₀ hL)).mpr (hρ1.le.trans hαL.le)
    set M : ℝ := c * ρ / (α₀ * L) * stationaryScale α₀ c
    have hM_pos : 0 < M := by positivity
    set δ : ℝ := M * ε₁ - (2 * εA + 2 * εb)
    have hδ : 0 < δ := by
      have hrad_gt : 2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb) < ε₁ := by
        rw [stationaryRadius_apply] at hε₁
        linarith [div_pos (sq_pos_of_pos hεg) hγ]
      have hmul := mul_lt_mul_of_pos_left hrad_gt hM_pos
      have hcancel : M * (2 * α₀ * L / (c * ρ * stationaryScale α₀ c) * (εA + εb)) =
          2 * εA + 2 * εb := by
        dsimp only [M]
        have hαL_ne : α₀ * L ≠ 0 := (mul_pos hα₀ hL).ne'
        have hden_ne : c * ρ * stationaryScale α₀ c ≠ 0 := by positivity
        field_simp [hαL_ne, hden_ne]
      linarith
    refine false_of_bddBelow_of_forall_ge_sub hbdd hxk K hδ fun k hk ↦ ?_
    have hSk : ε₁ ≤ -⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ := by
      simpa only [abs_inner_searchDir_grad_eq_neg hclosed hconv hα₀ (hxk k) f] using hK k hk
    have hstep_le := f_gpLSStep_le_of_case1_of_div_le_one hclosed hconv (hxk k) hL hα₀ hc0 hc1
      hstep hρ0 hρ1 hdiv1 hdiff hlip (herr_f k) hεA (hcase1_ge k hk)
    rw [hiter k]
    have hmul := mul_le_mul_of_nonneg_left hSk hM_pos.le
    dsimp only [δ, M] at hmul ⊢; linarith

private lemma cobounded_and_liminf_le_of_forall_gt_frequently_lt {u : ℕ → ℝ} {R : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hfreq : ∀ ε₁ > R, ∃ᶠ k in atTop, u k < ε₁) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop u ∧ Filter.liminf u atTop ≤ R := by
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop u :=
    Filter.IsCoboundedUnder.of_frequently_le
      ((hfreq (R + 1) (by linarith)).mono fun _ hk ↦ hk.le)
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    Filter.isBoundedUnder_of ⟨0, fun k ↦ hu_nn k⟩
  refine ⟨hcobdd, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  exact Filter.liminf_le_of_frequently_le
    ((hfreq (R + δ) (by linarith)).mono fun _ hk ↦ hk.le) hbdd_ge

private lemma liminf_ennreal_le_of_forall_gt_frequently_lt {u : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hfreq : ∀ ε₁ > R, ∃ᶠ k in atTop, u k < ε₁) :
    Filter.liminf (fun k ↦ ENNReal.ofReal (u k)) atTop ≤ ENNReal.ofReal R := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases eq_or_ne δ ⊤ with rfl | hδ_top
  · exact le_top
  · have hδ_real_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
    have hf := (hfreq (R + δ.toReal) (by linarith)).mono fun _ hk ↦
      ENNReal.ofReal_le_ofReal hk.le
    have hle := Filter.liminf_le_of_frequently_le' hf
    rwa [ENNReal.ofReal_add hR hδ_real_pos.le, ENNReal.ofReal_toReal hδ_top] at hle

/-- **Global `liminf` convergence for sample-inconsistent `GP-LS` trajectories**: both
`Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop` and `Filter.liminf ... ≤ stationaryRadius` hold for
all `L > 0`. -/
theorem gpLS_inconsistent_liminf_stationary_le {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f : Euc → ℝ} (hbdd : BddBelow (f '' Ω))
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {fTildeSeq : ℕ → Euc → ℝ} {εb : ℝ} (hεb : 0 < εb)
    (herr_f : ∀ k, ∀ x ∈ Ω, |fTildeSeq k x - f x| ≤ εb)
    {gTildeSeq : ℕ → Euc} {εg : ℝ} (hεg : 0 < εg) {xSeq : ℕ → Euc}
    (herr_g : ∀ k, ‖gTildeSeq k - ∇ f (xSeq k)‖ ≤ εg)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA) (hx₀ : xSeq 0 ∈ Ω)
    (hiter : ∀ k, xSeq (k + 1) =
      gpLSStep Ω (fTildeSeq k) (fun _ ↦ gTildeSeq k) ρ c α₀ εA (xSeq k)) :
    let statSeq : ℕ → ℝ := fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop statSeq ∧
      Filter.liminf statSeq Filter.atTop ≤ stationaryRadius α₀ c ρ L εb εg εA :=
  cobounded_and_liminf_le_of_forall_gt_frequently_lt (fun _ ↦ abs_nonneg _) fun _ hε₁ ↦
    gpLS_inconsistent_frequently_stationary_lt hclosed hconv hbdd hL hdiff hlip hεb herr_f hεg
      herr_g hρ0 hρ1 hc0 hc1 hα₀ hstep hεA hx₀ hiter hε₁

/-- **Frequent $\bar{\epsilon}$-stationarity of `GP-LS` (`gpLSIter`)**: for every threshold
`ε₁ > stationaryRadius α₀ c ρ L εb εg εA`, the iterates `gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀`
satisfy `|⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ| < ε₁` infinitely often. -/
theorem gpLS_frequently_stationary_lt {Ω : Set Euc} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : Euc → ℝ} (hbdd : BddBelow (f '' Ω))
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {εb : ℝ} (hεb : 0 < εb) (herr_f : ∀ x ∈ Ω, |fTilde x - f x| ≤ εb)
    {gTilde : Euc → Euc} {εg : ℝ} (hεg : 0 < εg) (herr_g : ∀ x ∈ Ω, ‖gTilde x - ∇ f x‖ ≤ εg)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA)
    {x₀ : Euc} (hx₀ : x₀ ∈ Ω) {ε₁ : ℝ} (hε₁ : stationaryRadius α₀ c ρ L εb εg εA < ε₁) :
    let xSeq := gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀
    ∃ᶠ k in atTop, |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ| < ε₁ := by
  intro xSeq
  refine gpLS_inconsistent_frequently_stationary_lt hclosed hconv hbdd hL hdiff hlip hεb
    (fun _ x hx ↦ herr_f x hx) hεg
    (fun k ↦ herr_g (xSeq k) (gpLSIter_mem hclosed hconv hρ0 hρ1.le hx₀ k))
    hρ0 hρ1 hc0 hc1 hα₀ hstep hεA (by simpa only [xSeq, gpLSIter_zero] using hx₀)
    (fun k ↦ by dsimp only [xSeq]; rw [gpLSIter_succ, gpLSStep_const_grad]) hε₁

/-- **Main global convergence theorem for `GP-LS`**: on any closed convex feasible set `Ω` on
which `f` is bounded below, differentiable with `L`-Lipschitz gradient (`0 < L`), and accessed
through noisy objective and gradient evaluations bounded by `εb` and `εg`, if `0 < ρ < 1`,
`0 < c < 1`, `0 < α₀`, `α₀ + 2 * c < 1`, and `εb < εA`, then the stationarity sequence
`|⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|` of `gpLSIter` is cobounded from above (frequently
bounded) and its `liminf` is at most `stationaryRadius α₀ c ρ L εb εg εA`. -/
theorem gpLS_liminf_stationary_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : BddBelow (f '' Ω))
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {εb : ℝ} (hεb : 0 < εb) (herr_f : ∀ x ∈ Ω, |fTilde x - f x| ≤ εb)
    {gTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {εg : ℝ} (hεg : 0 < εg) (herr_g : ∀ x ∈ Ω, ‖gTilde x - ∇ f x‖ ≤ εg)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    let xSeq := gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀
    let statSeq : ℕ → ℝ := fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop statSeq ∧
      Filter.liminf statSeq Filter.atTop ≤ stationaryRadius α₀ c ρ L εb εg εA := by
  intro xSeq statSeq
  exact cobounded_and_liminf_le_of_forall_gt_frequently_lt (fun _ ↦ abs_nonneg _) fun _ hε₁ ↦
    gpLS_frequently_stationary_lt hclosed hconv hbdd hL hdiff hlip hεb herr_f hεg herr_g
      hρ0 hρ1 hc0 hc1 hα₀ hstep hεA hx₀ hε₁

/-- **Extended-nonnegative-real `liminf` global convergence for `GP-LS` (`gpLSIter`)**: formulated
in the complete lattice `ℝ≥0∞` where `Filter.liminf` requires no coboundedness side-condition. -/
theorem gpLS_liminf_ennreal_stationary_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : BddBelow (f '' Ω))
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {εb : ℝ} (hεb : 0 < εb) (herr_f : ∀ x ∈ Ω, |fTilde x - f x| ≤ εb)
    {gTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {εg : ℝ} (hεg : 0 < εg) (herr_g : ∀ x ∈ Ω, ‖gTilde x - ∇ f x‖ ≤ εg)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    let xSeq := gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀
    let statSeq : ℕ → ℝ := fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    Filter.liminf (fun k ↦ ENNReal.ofReal (statSeq k)) Filter.atTop ≤
      ENNReal.ofReal (stationaryRadius α₀ c ρ L εb εg εA) := by
  intro xSeq statSeq
  exact liminf_ennreal_le_of_forall_gt_frequently_lt
    (stationaryRadius_pos hα₀ hc0 hstep hρ0 hL hεg.le hεb hεA).le fun _ hε₁ ↦
      gpLS_frequently_stationary_lt hclosed hconv hbdd hL hdiff hlip hεb herr_f hεg herr_g
        hρ0 hρ1 hc0 hc1 hα₀ hstep hεA hx₀ hε₁

/-- **Exact zero-noise convergence recovery**: when objective and gradient evaluations are exact
(`fTilde = f`, `gTilde = ∇ f`) and `εA = 0`, `GP-LS` achieves full convergence
`|⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ| → 0` as `k → ∞` (matching
`stationaryRadius α₀ c ρ L 0 0 0 = 0`). -/
theorem gpLS_noiseless_tendsto_stationary_zero {Ω : Set Euc} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {f : Euc → ℝ} (hbdd : BddBelow (f '' Ω))
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {ρ c α₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hα₀ : 0 < α₀)
    (hstep : α₀ + 2 * c < 1) {x₀ : Euc} (hx₀ : x₀ ∈ Ω) :
    let xSeq := gpLSIter Ω f (∇ f) ρ c α₀ 0 x₀
    Tendsto (fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|) atTop (𝓝 0) := by
  intro xSeq
  set statSeq : ℕ → ℝ := fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
  have hxk : ∀ k, xSeq k ∈ Ω := gpLSIter_mem hclosed hconv hρ0 hρ1.le hx₀
  set κ : ℝ := c * min 1 (ρ / (α₀ * L)) * stationaryScale α₀ c
  have hκ_pos : 0 < κ := by
    have hs := stationaryScale_pos hα₀ hc0 hstep
    have hm : 0 < min 1 (ρ / (α₀ * L)) := lt_min zero_lt_one (div_pos hρ0 (mul_pos hα₀ hL))
    positivity
  have hstep_dec : ∀ k, f (xSeq (k + 1)) ≤ f (xSeq k) - κ * statSeq k := fun k ↦ by
    have hcase1 : ‖gradNoise f (∇ f) (xSeq k)‖ ^ 2 ≤
        gammaSq α₀ c * (-⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ) := by
      rw [gradNoise_eq_sub, sub_self, norm_zero, sq, mul_zero]
      exact mul_nonneg (gammaSq_pos hα₀ hc0 hstep).le
        (neg_inner_searchDir_grad_nonneg hclosed hconv hα₀ (hxk k) f)
    have hβ_ge : min 1 (ρ / (α₀ * L)) ≤ gpLSStepSize Ω f (∇ f) ρ c α₀ 0 (xSeq k) :=
      min_one_le_gpLSStepSize_of_case1 hclosed hconv (hxk k) hL hα₀ hc0 hstep hρ0 hρ1
        hdiff hlip (fun _ _ ↦ by rw [sub_self, abs_zero]) le_rfl hcase1
    have hβ0 : 0 < min 1 (ρ / (α₀ * L)) := lt_min zero_lt_one (div_pos hρ0 (mul_pos hα₀ hL))
    have harm_hold : ∀ β, 0 < β → β ≤ min 1 (1 / (α₀ * L)) →
        SatisfiesRelaxedArmijo f c 0 (xSeq k) (∇ f (xSeq k))
          (noisySearchDir Ω α₀ (∇ f) (xSeq k)) β := fun β h1 h2 ↦
      satisfiesRelaxedArmijo_of_case1 hclosed hconv (hxk k) hL hα₀ hc0 hstep hdiff hlip
        (fun _ _ ↦ by rw [sub_self, abs_zero]) le_rfl hcase1 h1
        (h2.trans (min_le_left _ _)) (h2.trans (min_le_right _ _))
    have hex := (gpLSStepSize_ge_min_of_forall_le hρ0 hρ1
      (lt_min zero_lt_one (div_pos zero_lt_one (mul_pos hα₀ hL))) harm_hold).1
    have harm := gpLSStepSize_spec hex
    rw [satisfiesRelaxedArmijo_iff, mul_zero, add_zero, noisySearchDir_grad,
      real_inner_comm] at harm
    have hstat_eq : statSeq k = -⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ :=
      abs_inner_searchDir_grad_eq_neg hclosed hconv hα₀ (hxk k) f
    have hscale_le : stationaryScale α₀ c ≤ 1 := by
      rw [stationaryScale_apply]; nlinarith [gammaSq_pos hα₀ hc0 hstep]
    have hprod : min 1 (ρ / (α₀ * L)) * stationaryScale α₀ c * statSeq k ≤
        gpLSStepSize Ω f (∇ f) ρ c α₀ 0 (xSeq k) * statSeq k := by
      have hm1 : min 1 (ρ / (α₀ * L)) * stationaryScale α₀ c ≤ min 1 (ρ / (α₀ * L)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale_le hβ0.le
      exact mul_le_mul_of_nonneg_right (hm1.trans hβ_ge) (abs_nonneg _)
    have hc_prod := mul_le_mul_of_nonneg_left hprod hc0.le
    have hnext : xSeq (k + 1) =
        xSeq k + gpLSStepSize Ω f (∇ f) ρ c α₀ 0 (xSeq k) • searchDir Ω α₀ f (xSeq k) := by
      dsimp only [xSeq]; rw [gpLSIter_succ, gpLSStep_def, noisySearchDir_grad]
    have hκ_eq : c * (min 1 (ρ / (α₀ * L)) * stationaryScale α₀ c * statSeq k) =
        κ * statSeq k := by dsimp only [κ]; ring
    have harm_stat : c * gpLSStepSize Ω f (∇ f) ρ c α₀ 0 (xSeq k) *
        ⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ =
        -(c * (gpLSStepSize Ω f (∇ f) ρ c α₀ 0 (xSeq k) * statSeq k)) := by
      rw [hstat_eq]; ring
    rw [hnext]; linarith [harm, harm_stat, hc_prod, hκ_eq]
  have hsum_le : ∀ N : ℕ, κ * ∑ k ∈ Finset.range N, statSeq k ≤ f (xSeq 0) - f (xSeq N) := by
    intro N; induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_self, le_rfl]
    | succ N ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep_dec N]
  obtain ⟨B, hB⟩ := hbdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot_ev; push Not at hnot_ev
  obtain ⟨M, hM⟩ := exists_nat_gt ((f (xSeq 0) - B) / (κ * ε))
  have build_indices : ∀ m : ℕ, ∃ j : ℕ, m ≤ j ∧
      (m : ℝ) * ε ≤ ∑ k ∈ Finset.range (j + 1), statSeq k := fun m ↦ by
    induction m with
    | zero =>
      exact ⟨0, le_rfl, by
        simp only [Nat.cast_zero, zero_mul, zero_add, Finset.range_one, Finset.sum_singleton]
        exact abs_nonneg _⟩
    | succ m ih =>
      obtain ⟨j, hj_ge, hj_sum⟩ := ih
      obtain ⟨r, hr_ge, hr_dist⟩ := hnot_ev (j + 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hr_dist
      change ε ≤ statSeq r at hr_dist
      refine ⟨r, by omega, ?_⟩
      have hmem : r ∈ Finset.range (r + 1) \ Finset.range (j + 1) := by
        simp only [Finset.mem_sdiff, Finset.mem_range]; omega
      have hextra : ε ≤ ∑ k ∈ Finset.range (r + 1) \ Finset.range (j + 1), statSeq k :=
        hr_dist.trans (Finset.single_le_sum (f := statSeq) (fun _ _ ↦ abs_nonneg _) hmem)
      have hsplit := (Finset.sum_sdiff (Finset.range_mono (by omega : j + 1 ≤ r + 1))
        (f := statSeq)).symm
      push_cast; linarith
  obtain ⟨J, _, hJ_sum⟩ := build_indices M
  have hlow : B ≤ f (xSeq (J + 1)) := hB ⟨xSeq (J + 1), hxk (J + 1), rfl⟩
  have hgt : f (xSeq 0) - B < (M : ℝ) * (κ * ε) := (div_lt_iff₀ (mul_pos hκ_pos hε)).mp hM
  nlinarith [hsum_le (J + 1), mul_le_mul_of_nonneg_left hJ_sum hκ_pos.le]

end GlobalConvergence

/-! ### 4. Bounded Euclidean-Box & Forward-FD Corollaries, Counterexample, and 6D Witness -/

section CorollariesAndWitnesses

/-- **Bounded Euclidean-box convergence corollary**: on `Convex.euclideanBox bL bU`, closedness,
convexity, and `BddBelow` hold automatically from polytopality, compactness, and differentiability
on the box. -/
theorem gpLS_euclideanBox_liminf_stationary_le {n : ℕ} {bL bU : Fin n → ℝ}
    {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hL : 0 < L) (hdiff : ∀ x ∈ Convex.euclideanBox bL bU, DifferentiableAt ℝ f x)
    (hlip : ∀ x ∈ Convex.euclideanBox bL bU, ∀ y ∈ Convex.euclideanBox bL bU,
      ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {εb : ℝ} (hεb : 0 < εb) (herr_f : ∀ x ∈ Convex.euclideanBox bL bU, |fTilde x - f x| ≤ εb)
    {gTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {εg : ℝ} (hεg : 0 < εg) (herr_g : ∀ x ∈ Convex.euclideanBox bL bU, ‖gTilde x - ∇ f x‖ ≤ εg)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Convex.euclideanBox bL bU) :
    let xSeq := gpLSIter (Convex.euclideanBox bL bU) fTilde gTilde ρ c α₀ εA x₀
    let statSeq : ℕ → ℝ :=
      fun k ↦ |⟪searchDir (Convex.euclideanBox bL bU) α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop statSeq ∧
      Filter.liminf statSeq Filter.atTop ≤ stationaryRadius α₀ c ρ L εb εg εA := by
  have hpoly := Convex.isPolytope_euclideanBox bL bU
  have hcont : ContinuousOn f (Convex.euclideanBox bL bU) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hbdd : BddBelow (f '' Convex.euclideanBox bL bU) :=
    (hpoly.isCompact.image_of_continuousOn hcont).bddBelow
  exact gpLS_liminf_stationary_le hpoly.isCompact.isClosed hpoly.convex hbdd hL
    hdiff hlip hεb herr_f hεg herr_g hρ0 hρ1 hc0 hc1 hα₀ hstep hεA hx₀

/-- **End-to-end bounded Euclidean-box convergence with noisy forward finite-difference gradients**:
for `1 ≤ n`, global `L`-Lipschitz gradient of `f`, and global function error bound `εb`, `GP-LS`
driven by `forwardFDGrad fTilde h` (`0 < h`) on `Convex.euclideanBox bL bU` converges to the
stationary neighborhood of radius
`stationaryRadius α₀ c ρ L εb (√n * ((L / 2) * h + 2 * εb / h)) εA`. -/
theorem gpLS_euclideanBox_forwardFD_liminf_stationary_le {n : ℕ} (hn : 1 ≤ n)
    {bL bU : Fin n → ℝ} {f fTilde : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hL : 0 < L) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    {εb : ℝ} (hεb : 0 < εb) (herr_f : ∀ z, |fTilde z - f z| ≤ εb) {h : ℝ} (hh : 0 < h)
    {ρ c α₀ εA : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hα₀ : 0 < α₀) (hstep : α₀ + 2 * c < 1) (hεA : εb < εA)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Convex.euclideanBox bL bU) :
    (let xSeq := gpLSIter (Convex.euclideanBox bL bU) fTilde (forwardFDGrad fTilde h) ρ c α₀ εA x₀
    let statSeq : ℕ → ℝ :=
      fun k ↦ |⟪searchDir (Convex.euclideanBox bL bU) α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop statSeq ∧
      Filter.liminf statSeq Filter.atTop ≤
        stationaryRadius α₀ c ρ L εb (Real.sqrt (n : ℝ) * ((L / 2) * h + 2 * εb / h)) εA) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hεg_pos : 0 < Real.sqrt (n : ℝ) * ((L / 2) * h + 2 * εb / h) :=
    mul_pos (Real.sqrt_pos.mpr hn_pos) (by positivity)
  exact gpLS_euclideanBox_liminf_stationary_le hL (fun x _ ↦ hdiff x)
    (fun x _ y _ ↦ hlip x y) hεb (fun x _ ↦ herr_f x) hεg_pos
    (fun _ _ ↦ norm_forwardFDGrad_sub_gradient_le_univ hh hdiff hlip herr_f)
    hρ0 hρ1 hc0 hc1 hα₀ hstep hεA hx₀

/-- **Concrete `EuclideanSpace ℝ (Fin 6)` counterexample when `BddBelow (f '' Ω)` is omitted**:
on the nonempty closed convex orthant `Ω = {x | ∀ i, 0 ≤ x i}` with real-valued linear objective
`f x = -x 0` (satisfying pointwise `(f x : EReal) > ⊥`), `fTilde = f`, `gTilde = ∇ f`, `L = 1`,
`εb = 1 / 1000`, `εg = 1 / 100`, `εA = 2 / 1000`, `ρ = 1 / 2`, `c = 1 / 4`, `α₀ = 1 / 4`, and
`x₀ = 0`, all literal conditions without boundedness below hold, yet `statSeq k = 1 / 4` for all
`k` while `stationaryRadius α₀ c ρ L εb εg εA = 403 / 10000 < 1 / 4`, so `Filter.liminf` strictly
exceeds `stationaryRadius` in both `ℝ` and `ℝ≥0∞`. -/
theorem exists_unbounded_counterexample_pointwise_finite :
    let Ω : Set (EuclideanSpace ℝ (Fin 6)) := {x | ∀ i, 0 ≤ x i}
    let f : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ -x 0
    let fTilde : EuclideanSpace ℝ (Fin 6) → ℝ := f
    let gTilde : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) := ∇ f
    let L : ℝ := 1
    let εb : ℝ := 1 / 1000
    let εg : ℝ := 1 / 100
    let εA : ℝ := 2 / 1000
    let ρ : ℝ := 1 / 2
    let c : ℝ := 1 / 4
    let α₀ : ℝ := 1 / 4
    let x₀ : EuclideanSpace ℝ (Fin 6) := 0
    let xSeq := gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀
    let statSeq : ℕ → ℝ := fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ (∀ x ∈ Ω, (⊥ : EReal) < (f x : EReal)) ∧
      ¬ BddBelow (f '' Ω) ∧ x₀ ∈ Ω ∧
      0 < L ∧ (∀ x ∈ Ω, DifferentiableAt ℝ f x) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) ∧
      0 < εb ∧ (∀ x ∈ Ω, |fTilde x - f x| ≤ εb) ∧
      0 < εg ∧ (∀ x ∈ Ω, ‖gTilde x - ∇ f x‖ ≤ εg) ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < α₀ ∧ α₀ + 2 * c < 1 ∧ εb < εA ∧
      (∀ k, statSeq k = 1 / 4) ∧
      stationaryRadius α₀ c ρ L εb εg εA < 1 / 4 ∧
      stationaryRadius α₀ c ρ L εb εg εA < Filter.liminf statSeq Filter.atTop ∧
      ENNReal.ofReal (stationaryRadius α₀ c ρ L εb εg εA) <
        Filter.liminf (fun k ↦ ENNReal.ofReal (statSeq k)) Filter.atTop := by
  intro Ω f fTilde gTilde L εb εg εA ρ c α₀ x₀ xSeq statSeq
  let e₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
  have hx₀ : x₀ ∈ Ω := fun _ ↦ le_rfl
  have hclosed : IsClosed Ω := by
    have heq : Ω = ⋂ i : Fin 6, (fun x : EuclideanSpace ℝ (Fin 6) ↦ x i) ⁻¹' Set.Ici 0 := by
      ext x; simp only [Ω, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hconv : Convex ℝ Ω := fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hgrad_at : ∀ x : EuclideanSpace ℝ (Fin 6), HasGradientAt f (-e₀) x := fun x ↦ by
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) e₀ =
        EuclideanSpace.proj (𝕜 := ℝ) 0 := by
      ext v; simp [e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hasGradientAt_iff_hasFDerivAt, map_neg, hdual]
    exact (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.neg
  have hgrad : ∀ x, ∇ f x = -e₀ := fun x ↦ (hgrad_at x).gradient
  have hnot_bdd : ¬ BddBelow (f '' Ω) := by
    rintro ⟨B, hB⟩
    set t : ℝ := max 0 (1 - B)
    have ht_mem : t • e₀ ∈ Ω := fun i ↦ by
      simp only [e₀, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      split_ifs <;> positivity
    have hle : B ≤ f (t • e₀) := hB ⟨t • e₀, ht_mem, rfl⟩
    have hval : f (t • e₀) = -t := by
      simp only [f, e₀, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    linarith [hle, hval, le_max_right 0 (1 - B)]
  have hstat_eq : ∀ k, statSeq k = 1 / 4 := fun k ↦ by
    have hxk : xSeq k ∈ Ω := gpLSIter_mem hclosed hconv (by norm_num) (by norm_num) hx₀ k
    have hstep_mem : xSeq k - α₀ • ∇ f (xSeq k) ∈ Ω := fun i ↦ by
      rw [hgrad (xSeq k), smul_neg, sub_neg_eq_add]
      simp only [e₀, α₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      have hxi := hxk i
      split_ifs <;> linarith
    have hp : searchDir Ω α₀ f (xSeq k) = α₀ • e₀ := by
      rw [searchDir_def, Optimization.metricProj_eq_self hstep_mem, hgrad (xSeq k), smul_neg,
        sub_neg_eq_add]
      abel
    dsimp only [statSeq]
    rw [hp, hgrad (xSeq k), real_inner_smul_left, inner_neg_right,
      EuclideanSpace.inner_single_left]
    simp only [e₀, α₀, PiLp.single_apply, ite_true]
    norm_num
  have hrad_lt : stationaryRadius α₀ c ρ L εb εg εA < 1 / 4 := by
    rw [stationaryRadius_apply, stationaryScale_apply, gammaSq_apply]
    norm_num [α₀, c, ρ, L, εb, εg, εA]
  have hliminf_real : stationaryRadius α₀ c ρ L εb εg εA < Filter.liminf statSeq atTop := by
    rw [funext hstat_eq, Filter.liminf_const]; exact hrad_lt
  have hliminf_enn : ENNReal.ofReal (stationaryRadius α₀ c ρ L εb εg εA) <
      Filter.liminf (fun k ↦ ENNReal.ofReal (statSeq k)) atTop := by
    rw [show (fun k ↦ ENNReal.ofReal (statSeq k)) = fun _ : ℕ ↦ ENNReal.ofReal (1 / 4) from
      funext fun k ↦ by rw [hstat_eq k], Filter.liminf_const]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hrad_lt
  refine ⟨⟨x₀, hx₀⟩, hclosed, hconv, fun x _ ↦ EReal.bot_lt_coe (f x), hnot_bdd, hx₀,
    by norm_num, fun x _ ↦ (hgrad_at x).differentiableAt,
    fun x _ y _ ↦ by rw [hgrad x, hgrad y, sub_self, norm_zero]; positivity,
    by norm_num, fun _ _ ↦ by dsimp only [fTilde, εb]; rw [sub_self, abs_zero]; norm_num,
    by norm_num, fun _ _ ↦ by dsimp only [gTilde, εg]; rw [sub_self, norm_zero]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hstat_eq, hrad_lt, hliminf_real, hliminf_enn⟩

/-- **Joint 6D acoustic design-box non-vacuity witness**: on the 6-parameter bound-constrained
box `Ω = Convex.euclideanBox (fun _ ↦ 0) (fun _ ↦ 2)` in `EuclideanSpace ℝ (Fin 6)` with smooth
quadratic objective `f b = (1 / 2) * ‖b - (fun _ ↦ 1)‖ ^ 2`, genuinely noisy evaluation
`fTilde b = f b + (1 / 2000) * Real.sin (b 0)` (`fTilde ≠ f`), noisy forward finite-difference
gradient `gTilde = forwardFDGrad fTilde (1 / 100)` (`gTilde ≠ ∇ f`), and practical algorithm
parameters `ρ = 1 / 2`, `c = 1 / 10000`, `α₀ = 1 / 4`, `εb = 1 / 1000`, `εA = 2 / 1000`, and
non-stationary initial design `x₀ = 0`, all hypotheses of `gpLS_liminf_stationary_le` hold
simultaneously together with its coboundedness and `liminf` conclusion. -/
theorem acousticDesignBox_nonvacuity_witness :
    let bStar : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 6)) :=
      Convex.euclideanBox (fun _ ↦ (0 : ℝ)) (fun _ ↦ (2 : ℝ))
    let f : EuclideanSpace ℝ (Fin 6) → ℝ := fun b ↦ (1 / 2 : ℝ) * ‖b - bStar‖ ^ 2
    let fTilde : EuclideanSpace ℝ (Fin 6) → ℝ := fun b ↦ f b + (1 / 2000 : ℝ) * Real.sin (b 0)
    let h : ℝ := 1 / 100
    let gTilde : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) := forwardFDGrad fTilde h
    let L : ℝ := 1
    let εb : ℝ := 1 / 1000
    let εg : ℝ := Real.sqrt (6 : ℝ) * ((L / 2) * h + 2 * εb / h)
    let ρ : ℝ := 1 / 2
    let c : ℝ := 1 / 10000
    let α₀ : ℝ := 1 / 4
    let εA : ℝ := 2 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 6) := 0
    let xSeq := gpLSIter Ω fTilde gTilde ρ c α₀ εA x₀
    let statSeq : ℕ → ℝ := fun k ↦ |⟪searchDir Ω α₀ f (xSeq k), ∇ f (xSeq k)⟫_ℝ|
    IsClosed Ω ∧ Convex ℝ Ω ∧ BddBelow (f '' Ω) ∧ x₀ ∈ Ω ∧
      0 < L ∧ (∀ b ∈ Ω, DifferentiableAt ℝ f b) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) ∧
      0 < εb ∧ (∀ b ∈ Ω, |fTilde b - f b| ≤ εb) ∧
      0 < εg ∧ (∀ b ∈ Ω, ‖gTilde b - ∇ f b‖ ≤ εg) ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < α₀ ∧ α₀ + 2 * c < 1 ∧ εb < εA ∧
      fTilde ≠ f ∧ gTilde ≠ ∇ f ∧ ¬ IsFirstOrderStationary Ω f x₀ ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop statSeq ∧
      Filter.liminf statSeq Filter.atTop ≤ stationaryRadius α₀ c ρ L εb εg εA := by
  intro bStar Ω f fTilde h gTilde L εb εg ρ c α₀ εA x₀ xSeq statSeq
  have hclosed : IsClosed Ω := (Convex.isPolytope_euclideanBox _ _).isCompact.isClosed
  have hconv : Convex ℝ Ω := (Convex.isPolytope_euclideanBox _ _).convex
  have hbdd : BddBelow (f '' Ω) := ⟨0, by rintro _ ⟨b, _, rfl⟩; dsimp only [f]; positivity⟩
  have hx₀ : x₀ ∈ Ω := by
    rw [Convex.mem_euclideanBox_iff]; intro i; simp only [x₀, PiLp.zero_apply]; norm_num
  have hgrad : ∀ b, ∇ f b = b - bStar := fun b ↦ by
    simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using
      gradient_const_mul_norm_sub_sq (1 / 2 : ℝ) bStar b
  have hdiff_all : Differentiable ℝ f := fun b ↦
    (hasGradientAt_const_mul_norm_sub_sq (1 / 2 : ℝ) bStar b).differentiableAt
  have hlip_all : ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    rw [hgrad x, hgrad y, show (x - bStar) - (y - bStar) = x - y by abel]
    dsimp only [L]; rw [one_mul]
  have herr_f_all : ∀ b, |fTilde b - f b| ≤ εb := fun b ↦ by
    have hsub : fTilde b - f b = (1 / 2000 : ℝ) * Real.sin (b 0) := by dsimp only [fTilde]; ring
    rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2000)]
    linarith [Real.abs_sin_le_one (b 0), show εb = 1 / 1000 from rfl]
  have hεg_pos : 0 < εg := by
    dsimp only [εg, L, h, εb]; exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have herr_g : ∀ b ∈ Ω, ‖gTilde b - ∇ f b‖ ≤ εg := fun b _ ↦ by
    simpa only [gTilde, εg, Nat.cast_ofNat] using
      norm_forwardFDGrad_sub_gradient_le_univ (by norm_num : (0 : ℝ) < h) hdiff_all hlip_all
        herr_f_all (x := b)
  have hf_ne : fTilde ≠ f := by
    intro hEq
    let b₁ : EuclideanSpace ℝ (Fin 6) := (Real.pi / 2) • EuclideanSpace.single 0 1
    have hval := congr_fun hEq b₁
    have hb₁_0 : b₁ 0 = Real.pi / 2 := by
      simp only [b₁, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    dsimp only [fTilde] at hval; rw [hb₁_0, Real.sin_pi_div_two] at hval; linarith
  have hg_ne : gTilde ≠ ∇ f := by
    intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) (congr_fun hEq x₀)
    let e₀ : EuclideanSpace ℝ (Fin 6) := EuclideanSpace.single 0 1
    have hgrad0 : (∇ f x₀) 0 = -1 := by rw [hgrad x₀]; simp [x₀, bStar]
    have hf_diff : f (x₀ + h • e₀) - f x₀ = -h + (1 / 2 : ℝ) * h ^ 2 := by
      dsimp only [f]
      have hexp := norm_add_sq_real (x₀ - bStar) (h • e₀)
      rw [show (x₀ + h • e₀) - bStar = (x₀ - bStar) + h • e₀ by abel, hexp]
      have hinner : ⟪x₀ - bStar, h • e₀⟫_ℝ = -h := by
        rw [real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_single_left]
        simp [x₀, bStar]
      have hnorm_e : ‖h • e₀‖ ^ 2 = h ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ h),
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 6)).norm_eq_one 0, mul_one]
      rw [hinner, hnorm_e]; ring
    have hsin_pos : 0 < Real.sin h := by
      have hgt := Real.sin_gt_sub_cube (by norm_num [h] : (0 : ℝ) < h)
      have hpos_cube : 0 < h - h ^ 3 / 6 := by norm_num [h]
      linarith
    have hg0 : gTilde x₀ 0 = -1 + (1 / 2 : ℝ) * h + (1 / 2000 : ℝ) * Real.sin h / h := by
      dsimp only [gTilde]; rw [forwardFDGrad_apply]
      have hx0_0 : x₀ 0 = 0 := rfl
      have hstep_0 : (x₀ + h • e₀) 0 = h := by
        simp only [x₀, e₀, zero_add, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
          mul_one]
      change ((f (x₀ + h • e₀) + (1 / 2000 : ℝ) * Real.sin ((x₀ + h • e₀) 0)) -
          (f x₀ + (1 / 2000 : ℝ) * Real.sin (x₀ 0))) / h = _
      rw [hx0_0, hstep_0, Real.sin_zero, mul_zero, add_zero]
      have hnum : f (x₀ + h • e₀) + (1 / 2000 : ℝ) * Real.sin h - f x₀ =
          (f (x₀ + h • e₀) - f x₀) + (1 / 2000 : ℝ) * Real.sin h := by ring
      rw [hnum, hf_diff]
      have hh_ne : h ≠ 0 := by norm_num [h]
      field_simp [hh_ne]
    rw [hg0, hgrad0] at h0
    have hpos_div : 0 < (1 / 2000 : ℝ) * Real.sin h / h := div_pos (by positivity) (by norm_num [h])
    linarith [show (1 / 2 : ℝ) * h = 1 / 200 by norm_num [h]]
  have hnot_stat : ¬ IsFirstOrderStationary Ω f x₀ := by
    rw [isFirstOrderStationary_iff]
    rintro ⟨_, _, hvi⟩
    have hbStar_mem : bStar ∈ Ω := by
      rw [Convex.mem_euclideanBox_iff]; intro i; simp only [bStar]; norm_num
    have h0 := hvi bStar hbStar_mem
    rw [hgrad x₀, show x₀ - bStar = -bStar by dsimp only [x₀]; abel,
      show bStar - x₀ = bStar by dsimp only [x₀]; abel, inner_neg_left,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at h0
    have hsum : ∑ i : Fin 6, bStar i ^ 2 = 6 := by
      simp only [bStar, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum] at h0; linarith
  have hconv_thm := gpLS_liminf_stationary_le hclosed hconv hbdd (by norm_num : (0 : ℝ) < L)
    (fun b _ ↦ hdiff_all b) (fun x _ y _ ↦ hlip_all x y) (by norm_num : (0 : ℝ) < εb)
    (fun b _ ↦ herr_f_all b) hεg_pos herr_g (ρ := ρ) (c := c) (α₀ := α₀) (εA := εA)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hx₀
  exact ⟨hclosed, hconv, hbdd, hx₀, by norm_num, fun b _ ↦ hdiff_all b,
    fun x _ y _ ↦ hlip_all x y, by norm_num, fun b _ ↦ herr_f_all b, hεg_pos, herr_g,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hf_ne, hg_ne, hnot_stat, hconv_thm.1, hconv_thm.2⟩

end CorollariesAndWitnesses

end Papers.arxiv_2401_15007
