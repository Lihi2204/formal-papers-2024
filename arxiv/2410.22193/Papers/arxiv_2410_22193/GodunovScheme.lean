/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Mario di Bernardo,
   Lucia Russo, Constantinos Siettos, "GoRINNs: Godunov-Riemann Informed Neural Networks for
   Learning Hyperbolic Conservation Laws", arXiv:2410.22193v3, https://arxiv.org/abs/2410.22193v3,
   DOI: https://doi.org/10.1016/j.jcp.2025.114002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter

/-!
# High-Resolution Godunov-Type Finite-Volume Schemes for GoRINNs

Formalizes the high-resolution Godunov-type finite-volume numerical scheme underlying
Godunov-Riemann Informed Neural Networks (GoRINNs), built directly on the 1D finite-volume
infrastructure in `PaperLib.NumericalAnalysis.FiniteVolume` and canonical real modules:

1. **Wave speeds, fluctuations, and the conservative fluctuation condition**
   (`\label{eq:HRupdate1}`, `\label{eq:sumFlux}`): `speedNeg`, `speedPos`, `fluctNeg`, `fluctPos`,
   fluctuation recombination `fluctNeg_add_fluctPos`, and `fluctNeg_add_fluctPos_of_eigen` proving
   that any eigen-decomposition of a Rankine–Hugoniot linearized matrix satisfies the conservative
   fluctuation identity.
2. **Flux limiters, wave angles, and high-resolution corrections** (`\label{eq:HRupdate2}`,
   `\label{algFVG}`): `vanLeerLimiter`, `minmodLimiter`, `superbeeLimiter`, Euclidean wave-angle
   ratio `waveAngle`, limited waves `limitedWave`, and high-resolution second-order correction
   `hrCorrection` with CFL nonnegativity (`hrCorrection_cfl_coeff_nonneg`).
3. **High-resolution Godunov update and exact discrete conservation** (`\label{eq:HRupdate}`):
   `godunovHRStep`, `godunovInterfaceFlux`, equivalence with `conservativeUpdate`
   (`godunovHRStep_eq_conservativeUpdate`), and exact telescoping conservation over integer cell
   intervals (`sum_Icc_godunovHRStep`).
4. **Ghost-cell boundary extensions, periodic mass conservation, and source splitting**
   (`\label{sb:imp}`, `\label{algFVG}`): `periodicGhostExtend`, `outflowGhostExtend`,
   `sum_periodic_godunovHRStep_eq`, `godunovHRStep_const`, `splitGodunovStep`, and a concrete
   2-cell periodic non-vacuity witness with genuine wave-speed splitting and nonzero corrections.

## Main declarations

- `Papers.«arxiv-2410.22193».speedNeg`, `Papers.«arxiv-2410.22193».speedPos`,
  `Papers.«arxiv-2410.22193».speedNeg_add_speedPos`, `Papers.«arxiv-2410.22193».abs_speed_eq`,
  `Papers.«arxiv-2410.22193».abs_speed_eq_of_nonpos`,
  `Papers.«arxiv-2410.22193».abs_speed_eq_of_nonneg`,
  `Papers.«arxiv-2410.22193».fluctNeg`, `Papers.«arxiv-2410.22193».fluctPos`,
  `Papers.«arxiv-2410.22193».fluctNeg_add_fluctPos`,
  `Papers.«arxiv-2410.22193».fluctNeg_add_fluctPos_of_eigen`,
  `Papers.«arxiv-2410.22193».vanLeerLimiter`, `Papers.«arxiv-2410.22193».minmodLimiter`,
  `Papers.«arxiv-2410.22193».superbeeLimiter`, `Papers.«arxiv-2410.22193».waveAngle`,
  `Papers.«arxiv-2410.22193».limitedWave`, `Papers.«arxiv-2410.22193».hrCorrection`,
  `Papers.«arxiv-2410.22193».hrCorrection_cfl_coeff_nonneg`,
  `Papers.«arxiv-2410.22193».godunovHRStep`, `Papers.«arxiv-2410.22193».godunovInterfaceFlux`,
  `Papers.«arxiv-2410.22193».godunovHRStep_eq_conservativeUpdate`,
  `Papers.«arxiv-2410.22193».sum_Icc_godunovHRStep`,
  `Papers.«arxiv-2410.22193».periodicGhostExtend`, `Papers.«arxiv-2410.22193».outflowGhostExtend`,
  `Papers.«arxiv-2410.22193».sum_periodic_godunovHRStep_eq`,
  `Papers.«arxiv-2410.22193».godunovHRStep_const`, `Papers.«arxiv-2410.22193».splitGodunovStep`.

## Source correspondence

- `template2.tex` (`arXiv:2410.22193`):
  - `\label{sb:FP_god}` (High-resolution Godunov-type methods):
    `\label{eq:HRupdate1}`, `\label{eq:sumFlux}`, `\label{eq:HRupdate}`, `\label{eq:HRupdate2}`.
  - `\label{algFVG}` (Algorithm 1): flux-limiter wave-angle loop (`waveAngle`, `limitedWave`)
    and operator-splitting source integration (`splitGodunovStep`); lines 235
    (`\label{eq:FVGupdate}`) and 247 (`\label{eq:Opt1}`) print `\mathbf{Q}^n_{i-2}` twice in
    place of `\mathbf{Q}^n_{i-2}, \mathbf{Q}^n_{i-1}` (written accurately on lines 262, 282, and
    `\label{algOptLM}` line 369).
  - `\label{sb:imp}` (Implementation and boundary conditions): periodic and zero-order
    extrapolation outflow ghost cells (`periodicGhostExtend`, `outflowGhostExtend`).
-/

@[expose] public section

namespace Papers.arxiv_2410_22193

open NumericalAnalysis.FiniteVolume
open scoped Matrix

/-! ### 1. Wave Speeds, Fluctuations, and Conservative Fluctuation Condition -/

section WaveSpeeds

/-- Negative part $s^- = \min(s, 0)$ of a characteristic wave speed $s \in \mathbb{R}$. -/
def speedNeg (s : ℝ) : ℝ := min s 0

/-- Positive part $s^+ = \max(s, 0)$ of a characteristic wave speed $s \in \mathbb{R}$. -/
def speedPos (s : ℝ) : ℝ := max s 0

theorem speedNeg_def (s : ℝ) : speedNeg s = min s 0 := rfl

theorem speedPos_def (s : ℝ) : speedPos s = max s 0 := rfl

@[simp, grind =]
theorem speedNeg_zero : speedNeg 0 = 0 := by simp [speedNeg]

@[simp, grind =]
theorem speedPos_zero : speedPos 0 = 0 := by simp [speedPos]

/-- Nonpositivity of the negative wave speed part: $s^- \le 0$. -/
theorem speedNeg_nonpos (s : ℝ) : speedNeg s ≤ 0 := min_le_right s 0

/-- Nonnegativity of the positive wave speed part: $0 \le s^+$. -/
theorem speedPos_nonneg (s : ℝ) : 0 ≤ speedPos s := le_max_right s 0

/-- Upper bound by the wave speed: $s^- \le s$. -/
theorem speedNeg_le_self (s : ℝ) : speedNeg s ≤ s := min_le_left s 0

/-- Lower bound by the wave speed: $s \le s^+$. -/
theorem self_le_speedPos (s : ℝ) : s ≤ speedPos s := le_max_left s 0

/-- On nonpositive speeds $s \le 0$, $s^- = s$. -/
theorem speedNeg_of_nonpos {s : ℝ} (hs : s ≤ 0) : speedNeg s = s := min_eq_left hs

/-- On nonnegative speeds $0 \le s$, $s^- = 0$. -/
theorem speedNeg_of_nonneg {s : ℝ} (hs : 0 ≤ s) : speedNeg s = 0 := min_eq_right hs

/-- On nonnegative speeds $0 \le s$, $s^+ = s$. -/
theorem speedPos_of_nonneg {s : ℝ} (hs : 0 ≤ s) : speedPos s = s := max_eq_left hs

/-- On nonpositive speeds $s \le 0$, $s^+ = 0$. -/
theorem speedPos_of_nonpos {s : ℝ} (hs : s ≤ 0) : speedPos s = 0 := max_eq_right hs

/-- Signed wave-speed decomposition: $s^- + s^+ = s$. -/
@[simp, grind =]
theorem speedNeg_add_speedPos (s : ℝ) : speedNeg s + speedPos s = s := by
  simp [speedNeg_def, speedPos_def]

/-- Absolute wave-speed identity: $s^+ - s^- = |s|$. -/
@[simp, grind =]
theorem abs_speed_eq (s : ℝ) : speedPos s - speedNeg s = |s| := by
  rcases le_total s 0 with hs | hs
  · rw [speedPos_of_nonpos hs, speedNeg_of_nonpos hs, zero_sub, abs_of_nonpos hs]
  · rw [speedPos_of_nonneg hs, speedNeg_of_nonneg hs, sub_zero, abs_of_nonneg hs]

/-- Absolute value of `speedNeg s` equals $|s|$ when $s \le 0$. -/
theorem abs_speed_eq_of_nonpos {s : ℝ} (hs : s ≤ 0) : |speedNeg s| = |s| := by
  rw [speedNeg_of_nonpos hs]

/-- Absolute value of `speedPos s` equals $|s|$ when $0 \le s$. -/
theorem abs_speed_eq_of_nonneg {s : ℝ} (hs : 0 ≤ s) : |speedPos s| = |s| := by
  rw [speedPos_of_nonneg hs]

/-- Sum of absolute positive and negative parts equals $|s|$: $|s^+| + |s^-| = |s|$. -/
@[simp, grind =]
theorem abs_speedPos_add_abs_speedNeg (s : ℝ) : |speedPos s| + |speedNeg s| = |s| := by
  rw [abs_of_nonneg (speedPos_nonneg s), abs_of_nonpos (speedNeg_nonpos s), ← sub_eq_add_neg,
    abs_speed_eq]

end WaveSpeeds

section Fluctuations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Left-going fluctuation $\mathcal{A}^- \Delta Q = \sum_{p=1}^{M_w} (s^p)^- W^p$ across an
interface with wave speeds `s` and propagating waves `W`. -/
def fluctNeg {Mw : ℕ} (s : Fin Mw → ℝ) (W : Fin Mw → E) : E :=
  ∑ p, speedNeg (s p) • W p

/-- Right-going fluctuation $\mathcal{A}^+ \Delta Q = \sum_{p=1}^{M_w} (s^p)^+ W^p$ across an
interface with wave speeds `s` and propagating waves `W`. -/
def fluctPos {Mw : ℕ} (s : Fin Mw → ℝ) (W : Fin Mw → E) : E :=
  ∑ p, speedPos (s p) • W p

theorem fluctNeg_def {Mw : ℕ} (s : Fin Mw → ℝ) (W : Fin Mw → E) :
    fluctNeg s W = ∑ p, speedNeg (s p) • W p := rfl

theorem fluctPos_def {Mw : ℕ} (s : Fin Mw → ℝ) (W : Fin Mw → E) :
    fluctPos s W = ∑ p, speedPos (s p) • W p := rfl

/-- Fluctuation recombination identity:
$\mathcal{A}^- \Delta Q + \mathcal{A}^+ \Delta Q = \sum_{p=1}^{M_w} s^p W^p$. -/
theorem fluctNeg_add_fluctPos {Mw : ℕ} (s : Fin Mw → ℝ) (W : Fin Mw → E) :
    fluctNeg s W + fluctPos s W = ∑ p, s p • W p := by
  rw [fluctNeg_def, fluctPos_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← add_smul, speedNeg_add_speedPos]

@[simp, grind =]
theorem fluctNeg_zero_waves {Mw : ℕ} (s : Fin Mw → ℝ) :
    fluctNeg s (0 : Fin Mw → E) = 0 := by
  simp [fluctNeg]

@[simp, grind =]
theorem fluctPos_zero_waves {Mw : ℕ} (s : Fin Mw → ℝ) :
    fluctPos s (0 : Fin Mw → E) = 0 := by
  simp [fluctPos]

@[simp, grind =]
theorem fluctNeg_zero_speeds {Mw : ℕ} (W : Fin Mw → E) :
    fluctNeg (0 : Fin Mw → ℝ) W = 0 := by
  simp [fluctNeg]

@[simp, grind =]
theorem fluctPos_zero_speeds {Mw : ℕ} (W : Fin Mw → E) :
    fluctPos (0 : Fin Mw → ℝ) W = 0 := by
  simp [fluctPos]

/-- Vanishing of `fluctNeg` when all characteristic speeds are nonnegative. -/
theorem fluctNeg_of_nonneg {Mw : ℕ} {s : Fin Mw → ℝ} (hs : ∀ p, 0 ≤ s p) (W : Fin Mw → E) :
    fluctNeg s W = 0 := by
  rw [fluctNeg_def]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [speedNeg_of_nonneg (hs p), zero_smul]

/-- Vanishing of `fluctPos` when all characteristic speeds are nonpositive. -/
theorem fluctPos_of_nonpos {Mw : ℕ} {s : Fin Mw → ℝ} (hs : ∀ p, s p ≤ 0) (W : Fin Mw → E) :
    fluctPos s W = 0 := by
  rw [fluctPos_def]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [speedPos_of_nonpos (hs p), zero_smul]

end Fluctuations

/-- Any eigen-decomposition $A W^p = s^p W^p$ resolving the state jump $\sum_p W^p = q_r - q_l$
for a matrix $A \in \mathbb{R}^{D \times D}$ satisfying the Rankine–Hugoniot condition
$A (q_r - q_l) = f_r - f_l$ yields conservative fluctuations:
$\mathcal{A}^- \Delta Q + \mathcal{A}^+ \Delta Q = f_r - f_l$. -/
theorem fluctNeg_add_fluctPos_of_eigen {D Mw : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (s : Fin Mw → ℝ) (W : Fin Mw → Fin D → ℝ) (ql qr fl fr : Fin D → ℝ)
    (heig : ∀ p, A *ᵥ W p = s p • W p) (hsum : ∑ p, W p = qr - ql)
    (hRH : A *ᵥ (qr - ql) = fr - fl) :
    fluctNeg s W + fluctPos s W = fr - fl := by
  rw [fluctNeg_add_fluctPos]
  have hmul : ∑ p, s p • W p = A *ᵥ (∑ p, W p) := by
    calc ∑ p, s p • W p = ∑ p, A *ᵥ W p := Finset.sum_congr rfl fun p _ ↦ (heig p).symm
      _ = A *ᵥ (∑ p, W p) := by
        ext d
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
  rw [hmul, hsum, hRH]

/-! ### 2. Flux Limiters, Wave Angles, and High-Resolution Corrections -/

section FluxLimiters

/-- Van Leer flux limiter $\phi_{\mathrm{VL}}(\theta) = \frac{\theta + |\theta|}{1 + |\theta|}$. -/
noncomputable def vanLeerLimiter (θ : ℝ) : ℝ :=
  (θ + |θ|) / (1 + |θ|)

theorem vanLeerLimiter_def (θ : ℝ) : vanLeerLimiter θ = (θ + |θ|) / (1 + |θ|) := rfl

/-- Vanishing of the van Leer limiter for nonpositive wave ratios $\theta \le 0$. -/
theorem vanLeer_eq_zero_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : vanLeerLimiter θ = 0 := by
  rw [vanLeerLimiter_def, abs_of_nonpos hθ, add_neg_cancel, zero_div]

@[simp, grind =]
theorem vanLeer_zero : vanLeerLimiter 0 = 0 :=
  vanLeer_eq_zero_of_nonpos le_rfl

@[simp, grind =]
theorem vanLeer_one : vanLeerLimiter 1 = 1 := by
  rw [vanLeerLimiter_def, abs_one]
  norm_num

/-- Nonnegativity of the van Leer limiter for all $\theta \in \mathbb{R}$. -/
theorem vanLeer_nonneg (θ : ℝ) : 0 ≤ vanLeerLimiter θ := by
  rcases le_total θ 0 with hθ | hθ
  · rw [vanLeer_eq_zero_of_nonpos hθ]
  · rw [vanLeerLimiter_def]
    exact div_nonneg (add_nonneg hθ (abs_nonneg θ)) (by positivity)

/-- Strict TVD upper bound $\phi_{\mathrm{VL}}(\theta) < 2$ for all $\theta \in \mathbb{R}$. -/
theorem vanLeer_lt_two (θ : ℝ) : vanLeerLimiter θ < 2 := by
  rw [vanLeerLimiter_def, div_lt_iff₀ (by positivity)]
  linarith [le_abs_self θ, abs_nonneg θ]

/-- Linear TVD upper bound $\phi_{\mathrm{VL}}(\theta) \le 2\theta$ for $\theta \ge 0$. -/
theorem vanLeer_le_two_mul {θ : ℝ} (hθ : 0 ≤ θ) : vanLeerLimiter θ ≤ 2 * θ := by
  rw [vanLeerLimiter_def, abs_of_nonneg hθ, div_le_iff₀ (by linarith)]
  nlinarith

/-- Minmod flux limiter $\phi_{\mathrm{mm}}(\theta) = \mathrm{minmod}(1, \theta)$. -/
noncomputable def minmodLimiter (θ : ℝ) : ℝ :=
  minmod 1 θ

theorem minmodLimiter_def (θ : ℝ) : minmodLimiter θ = minmod 1 θ := rfl

@[simp, grind =]
theorem minmodLimiter_one : minmodLimiter 1 = 1 := by
  rw [minmodLimiter_def, minmod_self]

@[simp, grind =]
theorem minmodLimiter_zero : minmodLimiter 0 = 0 := by
  rw [minmodLimiter_def, minmod_zero_right]

/-- Nonnegativity of the minmod flux limiter for all $\theta \in \mathbb{R}$. -/
theorem minmodLimiter_nonneg (θ : ℝ) : 0 ≤ minmodLimiter θ := by
  rw [minmodLimiter_def]
  exact minmod_nonneg_of_nonneg zero_le_one

/-- Upper bound $\phi_{\mathrm{mm}}(\theta) \le 1$ for all $\theta \in \mathbb{R}$. -/
theorem minmodLimiter_le_one (θ : ℝ) : minmodLimiter θ ≤ 1 := by
  rw [minmodLimiter_def]
  exact minmod_le_left_of_nonneg zero_le_one

/-- Vanishing of the minmod flux limiter for nonpositive wave ratios $\theta \le 0$. -/
theorem minmodLimiter_eq_zero_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : minmodLimiter θ = 0 := by
  rw [minmodLimiter_def]
  exact minmod_eq_zero_of_mul_nonpos (by linarith)

/-- Linear TVD upper bound $\phi_{\mathrm{mm}}(\theta) \le \theta$ for $\theta \ge 0$. -/
theorem minmodLimiter_le_self {θ : ℝ} (hθ : 0 ≤ θ) : minmodLimiter θ ≤ θ := by
  rw [minmodLimiter_def, minmod_comm]
  exact minmod_le_left_of_nonneg hθ

/-- Superbee flux limiter
$\phi_{\mathrm{sb}}(\theta) = \max\bigl(0, \max(\min(1, 2\theta), \min(2, \theta))\bigr)$. -/
def superbeeLimiter (θ : ℝ) : ℝ :=
  max 0 (max (min 1 (2 * θ)) (min 2 θ))

theorem superbeeLimiter_def (θ : ℝ) :
    superbeeLimiter θ = max 0 (max (min 1 (2 * θ)) (min 2 θ)) := rfl

@[simp, grind =]
theorem superbeeLimiter_one : superbeeLimiter 1 = 1 := by
  rw [superbeeLimiter_def]
  norm_num

@[simp, grind =]
theorem superbeeLimiter_zero : superbeeLimiter 0 = 0 := by
  rw [superbeeLimiter_def]
  norm_num

/-- Nonnegativity of the superbee flux limiter for all $\theta \in \mathbb{R}$. -/
theorem superbeeLimiter_nonneg (θ : ℝ) : 0 ≤ superbeeLimiter θ :=
  le_max_left _ _

/-- Upper bound $\phi_{\mathrm{sb}}(\theta) \le 2$ for all $\theta \in \mathbb{R}$. -/
theorem superbeeLimiter_le_two (θ : ℝ) : superbeeLimiter θ ≤ 2 := by
  rw [superbeeLimiter_def]
  exact max_le (by norm_num) (max_le ((min_le_left _ _).trans (by norm_num)) (min_le_left _ _))

/-- Vanishing of the superbee flux limiter for nonpositive wave ratios $\theta \le 0$. -/
theorem superbeeLimiter_eq_zero_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : superbeeLimiter θ = 0 := by
  rw [superbeeLimiter_def]
  exact max_eq_left (max_le ((min_le_right _ _).trans (by linarith)) ((min_le_right _ _).trans hθ))

/-- Linear TVD upper bound $\phi_{\mathrm{sb}}(\theta) \le 2\theta$ for $\theta \ge 0$. -/
theorem superbeeLimiter_le_two_mul {θ : ℝ} (hθ : 0 ≤ θ) : superbeeLimiter θ ≤ 2 * θ := by
  rw [superbeeLimiter_def]
  exact max_le (by linarith) (max_le (min_le_right _ _) ((min_le_right _ _).trans (by linarith)))

end FluxLimiters

section WaveAnglesAndCorrection

/-- Euclidean wave-angle ratio
$\theta = \frac{\langle W_{\mathrm{adj}}, W \rangle}{\langle W, W \rangle}$ between an adjacent
interface wave `Wadj` and the local interface wave `W` (totalized to `0` when the denominator
vanishes). -/
noncomputable def waveAngle {D : ℕ} (Wadj W : Fin D → ℝ) : ℝ :=
  (∑ d, Wadj d * W d) / (∑ d, W d * W d)

theorem waveAngle_def {D : ℕ} (Wadj W : Fin D → ℝ) :
    waveAngle Wadj W = (∑ d, Wadj d * W d) / (∑ d, W d * W d) := rfl

@[simp, grind =]
theorem waveAngle_zero_left {D : ℕ} (W : Fin D → ℝ) : waveAngle 0 W = 0 := by
  simp [waveAngle_def]

@[simp, grind =]
theorem waveAngle_zero_right {D : ℕ} (Wadj : Fin D → ℝ) : waveAngle Wadj 0 = 0 := by
  simp [waveAngle_def]

/-- Totalization guard: `waveAngle` evaluates to `0` whenever the squared norm
$\sum_d W_d^2$ vanishes. -/
theorem waveAngle_zero_denom {D : ℕ} (Wadj W : Fin D → ℝ) (hW : ∑ d, W d * W d = 0) :
    waveAngle Wadj W = 0 := by
  rw [waveAngle_def, hW, div_zero]

/-- Self-ratio consistency: for any nonzero wave $W \neq 0$, `waveAngle W W = 1`. -/
theorem waveAngle_self_eq_one {D : ℕ} {W : Fin D → ℝ} (hW : W ≠ 0) : waveAngle W W = 1 := by
  have hne : ∑ d : Fin D, W d * W d ≠ 0 := by
    intro hzero
    apply hW
    ext d
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (W k)).mp hzero
      d (Finset.mem_univ d)
    exact mul_self_eq_zero.mp hterm
  rw [waveAngle_def, div_self hne]

/-- Flux-limited wave $\tilde{W} = \phi(\theta)\,W$ with
$\theta = \mathrm{waveAngle}(W_{\mathrm{adj}}, W)$. -/
noncomputable def limitedWave {D : ℕ} (ϕ : ℝ → ℝ) (Wadj W : Fin D → ℝ) : Fin D → ℝ :=
  ϕ (waveAngle Wadj W) • W

theorem limitedWave_def {D : ℕ} (ϕ : ℝ → ℝ) (Wadj W : Fin D → ℝ) :
    limitedWave ϕ Wadj W = ϕ (waveAngle Wadj W) • W := rfl

@[simp, grind =]
theorem limitedWave_zero {D : ℕ} (ϕ : ℝ → ℝ) (Wadj : Fin D → ℝ) :
    limitedWave ϕ Wadj 0 = 0 := by
  simp [limitedWave_def]

/-- Any normalized limiter ($\phi(1) = 1$) leaves identical waves unchanged:
`limitedWave ϕ W W = W`. -/
theorem limitedWave_self {D : ℕ} {ϕ : ℝ → ℝ} (hϕ : ϕ 1 = 1) (W : Fin D → ℝ) :
    limitedWave ϕ W W = W := by
  by_cases hW : W = 0
  · subst hW; simp
  · rw [limitedWave_def, waveAngle_self_eq_one hW, hϕ, one_smul]

/-- High-resolution second-order correction flux at an interface:
$\bar{\mathbf{F}} = \frac{1}{2}\sum_{p=1}^{M_w}
|s^p|\left(1 - \frac{\Delta t}{\Delta x}|s^p|\right)\tilde{W}^p$. -/
noncomputable def hrCorrection {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) {Mw : ℕ} (s : Fin Mw → ℝ) (Wtilde : Fin Mw → E) : E :=
  (1 / 2 : ℝ) • ∑ p, (|s p| * (1 - (dt / dx) * |s p|)) • Wtilde p

theorem hrCorrection_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) {Mw : ℕ} (s : Fin Mw → ℝ) (Wtilde : Fin Mw → E) :
    hrCorrection dt dx s Wtilde =
      (1 / 2 : ℝ) • ∑ p, (|s p| * (1 - (dt / dx) * |s p|)) • Wtilde p := rfl

@[simp, grind =]
theorem hrCorrection_zero_waves {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) {Mw : ℕ} (s : Fin Mw → ℝ) :
    hrCorrection dt dx s (0 : Fin Mw → E) = 0 := by
  simp [hrCorrection_def]

@[simp, grind =]
theorem hrCorrection_zero_speeds {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) {Mw : ℕ} (Wtilde : Fin Mw → E) :
    hrCorrection dt dx (0 : Fin Mw → ℝ) Wtilde = 0 := by
  simp [hrCorrection_def]

/-- Under the local Courant bound $(\Delta t / \Delta x)|s| \le 1$, the high-resolution diffusion
weight $|s|(1 - (\Delta t / \Delta x)|s|)$ is nonnegative. -/
theorem hrCorrection_cfl_coeff_nonneg {dt dx s : ℝ} (hcfl : (dt / dx) * |s| ≤ 1) :
    0 ≤ |s| * (1 - (dt / dx) * |s|) :=
  mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hcfl)

/-- Under `SatisfiesCFLCondition dt dx maxWaveSpeed ν` with $|s| \le \mathrm{maxWaveSpeed}$,
the high-resolution weight $|s|(1 - (\Delta t / \Delta x)|s|)$ is nonnegative. -/
theorem hrCorrection_cfl_coeff_nonneg_of_cfl {dt dx maxWaveSpeed ν s : ℝ}
    (hCFL : SatisfiesCFLCondition dt dx maxWaveSpeed ν) (hs : |s| ≤ maxWaveSpeed) :
    0 ≤ |s| * (1 - (dt / dx) * |s|) := by
  have hdt_dx : 0 ≤ dt / dx := div_nonneg hCFL.dt_pos.le hCFL.dx_pos.le
  have hcfl : (dt / dx) * |s| ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs hdt_dx).trans hCFL.div_mul_le_one
  exact hrCorrection_cfl_coeff_nonneg hcfl

end WaveAnglesAndCorrection

/-! ### 3. High-Resolution Godunov Update and Exact Conservation Theorem -/

section InterfaceFlux

variable {E : Type*} [AddCommGroup E]

/-- Equivalent numerical flux across interface $j + 1/2$:
$F_{j+1/2} = f(Q_j) + \mathcal{A}^-\Delta Q_{j+1/2} + \bar{F}_{j+1/2}$. -/
def godunovInterfaceFlux (fQ_L fluctNegI corrI : E) : E :=
  fQ_L + fluctNegI + corrI

theorem godunovInterfaceFlux_def (fQ_L fluctNegI corrI : E) :
    godunovInterfaceFlux fQ_L fluctNegI corrI = fQ_L + fluctNegI + corrI := rfl

@[simp, grind =]
theorem godunovInterfaceFlux_zero :
    godunovInterfaceFlux (0 : E) 0 0 = 0 := by
  simp [godunovInterfaceFlux_def]

end InterfaceFlux

section Conservation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- High-resolution Godunov-type cell update:
$Q_i^{*,n+1} = Q_i^n - \frac{\Delta t}{\Delta x}
(\mathcal{A}^+\Delta Q_{i-1/2} + \mathcal{A}^-\Delta Q_{i+1/2})
- \frac{\Delta t}{\Delta x}(\bar{F}_{i+1/2} - \bar{F}_{i-1/2})$. -/
noncomputable def godunovHRStep (dt dx : ℝ) (fluctPosL fluctNegR corrL corrR Q_i : E) : E :=
  Q_i - (dt / dx) • (fluctPosL + fluctNegR) - (dt / dx) • (corrR - corrL)

theorem godunovHRStep_def (dt dx : ℝ) (fluctPosL fluctNegR corrL corrR Q_i : E) :
    godunovHRStep dt dx fluctPosL fluctNegR corrL corrR Q_i =
      Q_i - (dt / dx) • (fluctPosL + fluctNegR) - (dt / dx) • (corrR - corrL) := rfl

@[simp, grind =]
theorem godunovHRStep_zero_dt (dx : ℝ) (fluctPosL fluctNegR corrL corrR Q_i : E) :
    godunovHRStep 0 dx fluctPosL fluctNegR corrL corrR Q_i = Q_i := by
  simp [godunovHRStep_def]

/-- Constant-state preservation: vanishing fluctuations and corrections leave any cell state
unchanged. -/
@[simp, grind =]
theorem godunovHRStep_const (dt dx : ℝ) (c : E) :
    godunovHRStep dt dx 0 0 0 0 c = c := by
  simp [godunovHRStep_def]

/-- Constant-state preservation for a constant spatial profile with vanishing waves at both
adjacent interfaces. -/
theorem godunovHRStep_const_profile (dt dx : ℝ) {Mw : ℕ} (sL sR : Fin Mw → ℝ) (c : E) :
    godunovHRStep dt dx (fluctPos sL 0) (fluctNeg sR 0)
      (hrCorrection dt dx sL 0) (hrCorrection dt dx sR 0) c = c := by
  simp

/-- **Main Conservation Theorem**: whenever the conservative fluctuation condition
$\mathcal{A}^-\Delta Q_{j+1/2} + \mathcal{A}^+\Delta Q_{j+1/2} = f(Q_{j+1}) - f(Q_j)$ holds at
every interface $j \in \mathbb{Z}$, the high-resolution Godunov-type update coincides identically
with `conservativeUpdate` for the interface flux `godunovInterfaceFlux`. -/
theorem godunovHRStep_eq_conservativeUpdate (dt dx : ℝ) (f : E → E)
    (Q fluctPos fluctNeg corr : ℤ → E)
    (hsum : ∀ j : ℤ, fluctNeg j + fluctPos j = f (Q (j + 1)) - f (Q j)) (i : ℤ) :
    godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i) (Q i) =
      conservativeUpdate dt dx Q (fun j ↦ godunovInterfaceFlux (f (Q j)) (fluctNeg j) (corr j))
        i := by
  have hleft : f (Q i) = f (Q (i - 1)) + (fluctNeg (i - 1) + fluctPos (i - 1)) := by
    have h := hsum (i - 1)
    rw [sub_add_cancel] at h
    exact eq_add_of_sub_eq' h.symm
  have hflux :
      godunovInterfaceFlux (f (Q i)) (fluctNeg i) (corr i) -
          godunovInterfaceFlux (f (Q (i - 1))) (fluctNeg (i - 1)) (corr (i - 1)) =
        (fluctPos (i - 1) + fluctNeg i) + (corr i - corr (i - 1)) := by
    rw [godunovInterfaceFlux_def, godunovInterfaceFlux_def, hleft]
    abel
  have hsmul :
      (dt / dx) • (fluctPos (i - 1) + fluctNeg i + (corr i - corr (i - 1))) =
        (dt / dx) • (fluctPos (i - 1) + fluctNeg i) + (dt / dx) • (corr i - corr (i - 1)) :=
    smul_add _ _ _
  rw [godunovHRStep_def, conservativeUpdate_def, hflux, hsmul]
  abel

/-- **Telescoping Conservation Theorem**: over $i \in \{1, \ldots, N\}$ ($1 \le N$), the
high-resolution Godunov-type update satisfies exact discrete flux balance
$\sum_{i=1}^N Q_i^{*,n+1} = \sum_{i=1}^N Q_i^n - \frac{\Delta t}{\Delta x}(F_{N+1/2} - F_{1/2})$. -/
theorem sum_Icc_godunovHRStep (dt dx : ℝ) (f : E → E)
    (Q fluctPos fluctNeg corr : ℤ → E) {N : ℕ} (hN : 1 ≤ N)
    (hsum : ∀ j : ℤ, fluctNeg j + fluctPos j = f (Q (j + 1)) - f (Q j)) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i) (Q i) =
      (∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), Q i) -
        (dt / dx) •
          (godunovInterfaceFlux (f (Q N)) (fluctNeg N) (corr N) -
            godunovInterfaceFlux (f (Q 0)) (fluctNeg 0) (corr 0)) := by
  let F : ℤ → E := fun j ↦ godunovInterfaceFlux (f (Q j)) (fluctNeg j) (corr j)
  have hcon :
      ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i) (Q i) =
        ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), conservativeUpdate dt dx Q F i :=
    Finset.sum_congr rfl fun i _ ↦
      godunovHRStep_eq_conservativeUpdate dt dx f Q fluctPos fluctNeg corr hsum i
  rw [hcon, sum_Icc_conservativeUpdate dt dx Q F (by omega : (1 : ℤ) ≤ N)]
  norm_num [F]

end Conservation

/-! ### 4. Ghost-Cell Boundary Extensions, Periodic Conservation, and Splitting -/

section GhostCells

variable {E : Type*}

/-- Periodic ghost-cell extension of a finite-volume array `Q : Fin N → E` ($2 \le N$) to
$\mathbb{Z}$, mapping 1-indexed cell $j \in \{1, \ldots, N\}$ to `Q ⟨j - 1, _⟩` via
`((j - 1) mod N)`. -/
def periodicGhostExtend {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) (j : ℤ) : E :=
  have h0 : 0 ≤ (j - 1) % (N : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : (j - 1) % (N : ℤ) < N := Int.emod_lt_of_pos _ (by omega)
  Q ⟨((j - 1) % (N : ℤ)).toNat, by omega⟩

theorem periodicGhostExtend_def {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) (j : ℤ) :
    periodicGhostExtend hN Q j = Q ⟨((j - 1) % (N : ℤ)).toNat, by
      have h0 : 0 ≤ (j - 1) % (N : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : (j - 1) % (N : ℤ) < N := Int.emod_lt_of_pos _ (by omega)
      omega⟩ := rfl

private lemma periodicGhostExtend_idx_add_nat (N : ℕ) (j : ℤ) :
    (j + (N : ℤ) - 1) % (N : ℤ) = (j - 1) % (N : ℤ) := by
  rw [show j + (N : ℤ) - 1 = (j - 1) + (N : ℤ) by omega, Int.add_emod_right]

/-- Exact $N$-periodicity of `periodicGhostExtend`. -/
@[simp, grind =]
theorem periodicGhostExtend_add_nat {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) (j : ℤ) :
    periodicGhostExtend hN Q (j + N) = periodicGhostExtend hN Q j := by
  simp only [periodicGhostExtend_def]
  congr 1
  ext
  simp [periodicGhostExtend_idx_add_nat N j]

/-- Exact backward $N$-periodicity of `periodicGhostExtend`. -/
@[simp, grind =]
theorem periodicGhostExtend_sub_nat {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) (j : ℤ) :
    periodicGhostExtend hN Q (j - N) = periodicGhostExtend hN Q j := by
  simpa [sub_add_cancel] using (periodicGhostExtend_add_nat hN Q (j - N)).symm

/-- Interior 1-indexed correspondence: for $1 \le k \le N$, `periodicGhostExtend hN Q k` equals
`Q ⟨k - 1, _⟩`. -/
theorem periodicGhostExtend_mem {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    periodicGhostExtend hN Q k = Q ⟨k - 1, by omega⟩ := by
  simp only [periodicGhostExtend_def]
  congr 1
  ext
  dsimp only
  have hmod : ((k : ℤ) - 1) % (N : ℤ) = (k : ℤ) - 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  omega

/-- Left periodic ghost cell $-1$ matches interior cell $N - 1$. -/
theorem periodicGhostExtend_neg_one {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) :
    periodicGhostExtend hN Q (-1) = Q ⟨N - 2, by omega⟩ := by
  have h := periodicGhostExtend_add_nat hN Q (-1)
  rw [show (-1 : ℤ) + (N : ℤ) = ((N - 1 : ℕ) : ℤ) by omega] at h
  rw [← h, periodicGhostExtend_mem hN Q (by omega) (by omega)]
  congr 1

/-- Left periodic ghost cell $0$ matches interior cell $N$. -/
theorem periodicGhostExtend_zero {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) :
    periodicGhostExtend hN Q 0 = Q ⟨N - 1, by omega⟩ := by
  have h := periodicGhostExtend_add_nat hN Q 0
  rw [zero_add] at h
  rw [← h, periodicGhostExtend_mem hN Q (by omega) le_rfl]

/-- Right periodic ghost cell $N + 1$ matches interior cell $1$. -/
theorem periodicGhostExtend_succ_nat {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) :
    periodicGhostExtend hN Q ((N : ℤ) + 1) = Q ⟨0, by omega⟩ := by
  rw [add_comm, periodicGhostExtend_add_nat]
  exact periodicGhostExtend_mem hN Q (k := 1) le_rfl (by omega)

/-- Right periodic ghost cell $N + 2$ matches interior cell $2$. -/
theorem periodicGhostExtend_add_two_nat {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) :
    periodicGhostExtend hN Q ((N : ℤ) + 2) = Q ⟨1, by omega⟩ := by
  rw [add_comm, periodicGhostExtend_add_nat]
  exact periodicGhostExtend_mem hN Q (k := 2) (by norm_num) hN

/-- Outflow (zero-order extrapolation) ghost-cell extension of `Q : Fin N → E` ($1 \le N$) to
$\mathbb{Z}$, clamping $j \le 1$ to `Q ⟨0, _⟩` and $j \ge N$ to `Q ⟨N - 1, _⟩`. -/
def outflowGhostExtend {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) (j : ℤ) : E :=
  if _ : j ≤ 1 then Q ⟨0, by omega⟩
  else if _ : (N : ℤ) ≤ j then Q ⟨N - 1, by omega⟩
  else Q ⟨(j - 1).toNat, by omega⟩

theorem outflowGhostExtend_def {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) (j : ℤ) :
    outflowGhostExtend hN Q j =
      if _ : j ≤ 1 then Q ⟨0, by omega⟩
      else if _ : (N : ℤ) ≤ j then Q ⟨N - 1, by omega⟩
      else Q ⟨(j - 1).toNat, by omega⟩ := rfl

/-- Left boundary extrapolation: `outflowGhostExtend hN Q j = Q ⟨0, _⟩` for $j \le 1$. -/
theorem outflowGhostExtend_of_le_one {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) {j : ℤ} (hj : j ≤ 1) :
    outflowGhostExtend hN Q j = Q ⟨0, by omega⟩ := by
  simp [outflowGhostExtend_def, hj]

/-- Right boundary extrapolation: `outflowGhostExtend hN Q j = Q ⟨N - 1, _⟩` for $j \ge N$. -/
theorem outflowGhostExtend_of_ge {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) {j : ℤ}
    (hj : (N : ℤ) ≤ j) :
    outflowGhostExtend hN Q j = Q ⟨N - 1, by omega⟩ := by
  rw [outflowGhostExtend_def]
  split_ifs with h1
  · have hN1 : N = 1 := by omega
    subst hN1
    rfl
  · rfl

/-- Interior 1-indexed correspondence: for $1 \le k \le N$, `outflowGhostExtend hN Q k` equals
`Q ⟨k - 1, _⟩`. -/
theorem outflowGhostExtend_mem {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    outflowGhostExtend hN Q k = Q ⟨k - 1, by omega⟩ := by
  rw [outflowGhostExtend_def]
  split_ifs with h1 h2
  · have hk : k = 1 := by omega
    subst hk
    rfl
  · have hk : k = N := by omega
    subst hk
    rfl
  · congr 1
    ext
    dsimp only
    omega

/-- Left outflow ghost cell $-1$ equals interior cell $1$ (`Q ⟨0, _⟩`). -/
theorem outflowGhostExtend_neg_one {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) :
    outflowGhostExtend hN Q (-1) = Q ⟨0, by omega⟩ :=
  outflowGhostExtend_of_le_one hN Q (by omega)

/-- Left outflow ghost cell $0$ equals interior cell $1$ (`Q ⟨0, _⟩`). -/
theorem outflowGhostExtend_zero {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) :
    outflowGhostExtend hN Q 0 = Q ⟨0, by omega⟩ :=
  outflowGhostExtend_of_le_one hN Q (by omega)

/-- Right outflow ghost cell $N + 1$ equals interior cell $N$ (`Q ⟨N - 1, _⟩`). -/
theorem outflowGhostExtend_succ_nat {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) :
    outflowGhostExtend hN Q ((N : ℤ) + 1) = Q ⟨N - 1, by omega⟩ :=
  outflowGhostExtend_of_ge hN Q (by omega)

/-- Right outflow ghost cell $N + 2$ equals interior cell $N$ (`Q ⟨N - 1, _⟩`). -/
theorem outflowGhostExtend_add_two_nat {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) :
    outflowGhostExtend hN Q ((N : ℤ) + 2) = Q ⟨N - 1, by omega⟩ :=
  outflowGhostExtend_of_ge hN Q (by omega)

end GhostCells

section GhostCellSums

variable {E : Type*} [AddCommMonoid E]

private lemma sum_Icc_eq_sum_fin (N : ℕ) (f : ℤ → E) (Q : Fin N → E)
    (hf : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkN : k ≤ N) → f k = Q ⟨k - 1, by omega⟩) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), f i = ∑ k : Fin N, Q k := by
  refine Finset.sum_bij (fun (i : ℤ) hi ↦ ⟨(i - 1).toNat, by
      simp only [Finset.mem_Icc] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_Icc] at hi₁ hi₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  · intro k _
    refine ⟨(k.val : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext
    dsimp only
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    obtain ⟨k, hk⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, by omega⟩
    subst hk
    rw [hf k (by omega) (by omega)]
    congr 1
    ext
    dsimp only
    omega

/-- Summing `periodicGhostExtend hN Q` over $\{1, \ldots, N\}$ recovers
$\sum_{k \in \mathrm{Fin}\,N} Q_k$. -/
theorem sum_Icc_periodicGhostExtend {N : ℕ} (hN : 2 ≤ N) (Q : Fin N → E) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), periodicGhostExtend hN Q i = ∑ k : Fin N, Q k :=
  sum_Icc_eq_sum_fin N (periodicGhostExtend hN Q) Q fun _ hk1 hkN ↦
    periodicGhostExtend_mem hN Q hk1 hkN

/-- Summing `outflowGhostExtend hN Q` over $\{1, \ldots, N\}$ recovers
$\sum_{k \in \mathrm{Fin}\,N} Q_k$. -/
theorem sum_Icc_outflowGhostExtend {N : ℕ} (hN : 1 ≤ N) (Q : Fin N → E) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), outflowGhostExtend hN Q i = ∑ k : Fin N, Q k :=
  sum_Icc_eq_sum_fin N (outflowGhostExtend hN Q) Q fun _ hk1 hkN ↦
    outflowGhostExtend_mem hN Q hk1 hkN

end GhostCellSums

section PeriodicConservationAndSplitting

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Periodic Conservation Theorem**: for any $N$-periodic discrete state `Q`, fluctuations
`fluctPos`/`fluctNeg`, and high-resolution corrections `corr` satisfying the conservative
fluctuation balance `fluctNeg j + fluctPos j = f (Q (j + 1)) - f (Q j)` at every interface, the
high-resolution Godunov-type update conserves the total discrete mass over $i \in \{1, \ldots, N\}$.
-/
theorem sum_periodic_godunovHRStep_eq (dt dx : ℝ) (f : E → E)
    (Q fluctPos fluctNeg corr : ℤ → E) {N : ℕ} (hN : 1 ≤ N)
    (hQ : ∀ j : ℤ, Q (j + N) = Q j)
    (hneg : ∀ j : ℤ, fluctNeg (j + N) = fluctNeg j)
    (hcorr : ∀ j : ℤ, corr (j + N) = corr j)
    (hsum : ∀ j : ℤ, fluctNeg j + fluctPos j = f (Q (j + 1)) - f (Q j)) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i) (Q i) =
      ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), Q i := by
  rw [sum_Icc_godunovHRStep dt dx f Q fluctPos fluctNeg corr hN hsum]
  have hQN : Q (N : ℤ) = Q 0 := by simpa [zero_add] using hQ 0
  have hnegN : fluctNeg (N : ℤ) = fluctNeg 0 := by simpa [zero_add] using hneg 0
  have hcorrN : corr (N : ℤ) = corr 0 := by simpa [zero_add] using hcorr 0
  rw [hQN, hnegN, hcorrN, sub_self, smul_zero, sub_zero]

/-- Periodicity of the updated profile under `N`-periodic states, fluctuations, and corrections. -/
theorem godunovHRStep_periodic (dt dx : ℝ) (Q fluctPos fluctNeg corr : ℤ → E) (N : ℕ)
    (hQ : ∀ j : ℤ, Q (j + N) = Q j)
    (hpos : ∀ j : ℤ, fluctPos (j + N) = fluctPos j)
    (hneg : ∀ j : ℤ, fluctNeg (j + N) = fluctNeg j)
    (hcorr : ∀ j : ℤ, corr (j + N) = corr j) (i : ℤ) :
    godunovHRStep dt dx (fluctPos (i + N - 1)) (fluctNeg (i + N))
        (corr (i + N - 1)) (corr (i + N)) (Q (i + N)) =
      godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i) (Q i) := by
  have hshift : i + (N : ℤ) - 1 = (i - 1) + (N : ℤ) := by omega
  rw [hshift, hpos (i - 1), hneg i, hcorr (i - 1), hcorr i, hQ i]

/-- Periodic conservation directly on a finite-volume array `Q₀ : Fin N → E` ($2 \le N$) extended
via `periodicGhostExtend hN Q₀`. -/
theorem sum_periodicGhostExtend_godunovHRStep_eq (dt dx : ℝ) (f : E → E)
    {N : ℕ} (hN : 2 ≤ N) (Q₀ : Fin N → E) (fluctPos fluctNeg corr : ℤ → E)
    (hneg : ∀ j : ℤ, fluctNeg (j + N) = fluctNeg j)
    (hcorr : ∀ j : ℤ, corr (j + N) = corr j)
    (hsum : ∀ j : ℤ,
      fluctNeg j + fluctPos j =
        f (periodicGhostExtend hN Q₀ (j + 1)) - f (periodicGhostExtend hN Q₀ j)) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i)
          (periodicGhostExtend hN Q₀ i) =
      ∑ k : Fin N, Q₀ k := by
  rw [sum_periodic_godunovHRStep_eq dt dx f (periodicGhostExtend hN Q₀) fluctPos fluctNeg corr
      (by omega) (periodicGhostExtend_add_nat hN Q₀) hneg hcorr hsum,
    sum_Icc_periodicGhostExtend hN Q₀]

/-- Outflow flux balance on a finite-volume array `Q₀ : Fin N → E` ($1 \le N$) extended via
`outflowGhostExtend hN Q₀`: when boundary fluctuations and corrections vanish across the constant
extrapolated ghost interfaces $0$ and $N$, total discrete mass changes solely by the net physical
boundary flux $f(Q_{N-1}) - f(Q_0)$. -/
theorem sum_Icc_outflowGhostExtend_godunovHRStep (dt dx : ℝ) (f : E → E)
    {N : ℕ} (hN : 1 ≤ N) (Q₀ : Fin N → E) (fluctPos fluctNeg corr : ℤ → E)
    (hneg0 : fluctNeg 0 = 0) (hnegN : fluctNeg N = 0)
    (hcorr0 : corr 0 = 0) (hcorrN : corr N = 0)
    (hsum : ∀ j : ℤ,
      fluctNeg j + fluctPos j =
        f (outflowGhostExtend hN Q₀ (j + 1)) - f (outflowGhostExtend hN Q₀ j)) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        godunovHRStep dt dx (fluctPos (i - 1)) (fluctNeg i) (corr (i - 1)) (corr i)
          (outflowGhostExtend hN Q₀ i) =
      (∑ k : Fin N, Q₀ k) - (dt / dx) • (f (Q₀ ⟨N - 1, by omega⟩) - f (Q₀ ⟨0, by omega⟩)) := by
  rw [sum_Icc_godunovHRStep dt dx f (outflowGhostExtend hN Q₀) fluctPos fluctNeg corr hN hsum,
    sum_Icc_outflowGhostExtend hN Q₀, godunovInterfaceFlux_def, godunovInterfaceFlux_def,
    outflowGhostExtend_zero hN Q₀, outflowGhostExtend_mem hN Q₀ hN le_rfl,
    hneg0, hnegN, hcorr0, hcorrN, add_zero, add_zero, add_zero, add_zero]

/-- Operator-splitting Godunov step combining the homogeneous high-resolution Godunov step
`godunovHRStep` with an inhomogeneous source integration operator `odeStep : E → E`. -/
noncomputable def splitGodunovStep (odeStep : E → E) (dt dx : ℝ)
    (fluctPosL fluctNegR corrL corrR Q_i : E) : E :=
  odeStep (godunovHRStep dt dx fluctPosL fluctNegR corrL corrR Q_i)

theorem splitGodunovStep_def (odeStep : E → E) (dt dx : ℝ)
    (fluctPosL fluctNegR corrL corrR Q_i : E) :
    splitGodunovStep odeStep dt dx fluctPosL fluctNegR corrL corrR Q_i =
      odeStep (godunovHRStep dt dx fluctPosL fluctNegR corrL corrR Q_i) := rfl

/-- Reduction to the homogeneous Godunov step when the source term vanishes (`odeStep = id`). -/
@[simp, grind =]
theorem splitGodunovStep_id (dt dx : ℝ) (fluctPosL fluctNegR corrL corrR Q_i : E) :
    splitGodunovStep id dt dx fluctPosL fluctNegR corrL corrR Q_i =
      godunovHRStep dt dx fluctPosL fluctNegR corrL corrR Q_i := rfl

/-- Constant-state preservation for `splitGodunovStep` at an equilibrium state `odeStep c = c`. -/
theorem splitGodunovStep_const {odeStep : E → E} {c : E} (hode : odeStep c = c) (dt dx : ℝ) :
    splitGodunovStep odeStep dt dx 0 0 0 0 c = c := by
  rw [splitGodunovStep_def, godunovHRStep_const, hode]

end PeriodicConservationAndSplitting

/-! ### 5. Non-Vacuity Witness on a Nontrivial 2-Cell Periodic System -/

section NonVacuityWitness

/-- Non-vacuity witness on a nontrivial 2-cell periodic hyperbolic system ($N = 2$,
$E = \mathbb{R}^2$, flux $f(u) = A u$ with $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr]$, speeds $\pm 1$, CFL time step $\Delta t = 1/2$, $\Delta x = 1$, and
nonzero high-resolution corrections): verifies CFL stability, Rankine–Hugoniot eigen-decomposition,
exact total mass conservation, and nontrivial single-step cell evolution. -/
theorem witness_twoCell_periodic_conservation :
    let h2 : 2 ≤ 2 := Nat.le_refl 2
    let dt : ℝ := 1 / 2
    let dx : ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let s : Fin 2 → ℝ := fun p ↦ if p = 0 then -1 else 1
    let Q₀ : Fin 2 → (Fin 2 → ℝ) := fun k d ↦ if k = 0 ∧ d = 0 then 2 else 0
    let Q : ℤ → (Fin 2 → ℝ) := periodicGhostExtend h2 Q₀
    let W : ℤ → Fin 2 → (Fin 2 → ℝ) := fun j p d ↦
      let dq := Q (j + 1) - Q j
      if p = 0 then ((dq 0 - dq 1) / 2) * (if d = 0 then 1 else -1)
      else ((dq 0 + dq 1) / 2)
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ A *ᵥ u
    let fNeg : ℤ → (Fin 2 → ℝ) := fun j ↦ fluctNeg s (W j)
    let fPos : ℤ → (Fin 2 → ℝ) := fun j ↦ fluctPos s (W j)
    let corr : ℤ → (Fin 2 → ℝ) := fun j ↦ hrCorrection dt dx s (W j)
    let Qnext : ℤ → (Fin 2 → ℝ) := fun i ↦
      godunovHRStep dt dx (fPos (i - 1)) (fNeg i) (corr (i - 1)) (corr i) (Q i)
    SatisfiesCFLCondition dt dx 1 (1 / 2) ∧
      (∀ p, 0 ≤ |s p| * (1 - (dt / dx) * |s p|)) ∧
      (∀ j : ℤ, fNeg j + fPos j = f (Q (j + 1)) - f (Q j)) ∧
      corr 0 ≠ 0 ∧
      (∑ i ∈ Finset.Icc (1 : ℤ) 2, Qnext i = ∑ k : Fin 2, Q₀ k) ∧
      Qnext 1 0 = 3 / 2 ∧
      Qnext 2 0 = 1 / 2 ∧
      Qnext 1 ≠ Q 1 := by
  intro h2 dt dx A s Q₀ Q W f fNeg fPos corr Qnext
  have hCFL : SatisfiesCFLCondition dt dx 1 (1 / 2) := satisfiesCFLCondition_half_one_one_half
  have hcflCoeff : ∀ p, 0 ≤ |s p| * (1 - (dt / dx) * |s p|) := by
    intro p
    refine hrCorrection_cfl_coeff_nonneg_of_cfl hCFL ?_
    fin_cases p <;> simp [s]
  have heig : ∀ j p, A *ᵥ W j p = s p • W j p := by
    intro j p
    ext d
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases p <;> fin_cases d <;> simp [A, s, W]
  have hsumW : ∀ j, ∑ p : Fin 2, W j p = Q (j + 1) - Q j := by
    intro j
    ext d
    rw [Finset.sum_apply, Fin.sum_univ_two]
    fin_cases d
    · simp [W]; ring
    · simp [W]; ring
  have hsumFlux : ∀ j : ℤ, fNeg j + fPos j = f (Q (j + 1)) - f (Q j) := by
    intro j
    refine fluctNeg_add_fluctPos_of_eigen A s (W j) (Q j) (Q (j + 1))
      (f (Q j)) (f (Q (j + 1))) (heig j) (hsumW j) ?_
    ext d
    simp [f, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    ring
  have hWper : ∀ j : ℤ, W (j + (2 : ℕ)) = W j := by
    intro j
    funext p d
    dsimp only [W]
    have hj1 : j + (2 : ℕ) + 1 = j + 1 + (2 : ℕ) := by omega
    rw [hj1, show Q (j + 1 + (2 : ℕ)) = Q (j + 1) from periodicGhostExtend_add_nat h2 Q₀ (j + 1),
      show Q (j + (2 : ℕ)) = Q j from periodicGhostExtend_add_nat h2 Q₀ j]
  have hnegPer : ∀ j : ℤ, fNeg (j + (2 : ℕ)) = fNeg j := fun j ↦ by
    dsimp only [fNeg]
    rw [hWper j]
  have hcorrPer : ∀ j : ℤ, corr (j + (2 : ℕ)) = corr j := fun j ↦ by
    dsimp only [corr]
    rw [hWper j]
  have hcons : ∑ i ∈ Finset.Icc (1 : ℤ) 2, Qnext i = ∑ k : Fin 2, Q₀ k := by
    simpa [Nat.cast_ofNat] using
      sum_periodicGhostExtend_godunovHRStep_eq dt dx f h2 Q₀ fPos fNeg corr
        hnegPer hcorrPer hsumFlux
  have hQ0 : Q 0 = fun _ ↦ 0 := by
    ext d
    dsimp only [Q]
    rw [periodicGhostExtend_zero h2 Q₀]
    simp [Q₀]
  have hQ1 : Q 1 = fun d ↦ if d = 0 then 2 else 0 := by
    ext d
    dsimp only [Q]
    have hk := periodicGhostExtend_mem h2 Q₀ (k := 1) le_rfl (by norm_num)
    norm_num at hk
    rw [hk]
    simp [Q₀]
  have hQ2 : Q 2 = fun _ ↦ 0 := by
    ext d
    dsimp only [Q]
    have hk := periodicGhostExtend_mem h2 Q₀ (k := 2) (by norm_num) le_rfl
    norm_num at hk
    rw [hk]
    simp [Q₀]
  have hQ3 : Q 3 = Q 1 := by
    dsimp only [Q]
    simpa using (periodicGhostExtend_succ_nat h2 Q₀).trans (by
      have hk := (periodicGhostExtend_mem h2 Q₀ (k := 1) le_rfl (by norm_num)).symm
      norm_num at hk
      exact hk)
  have hcorr0 : corr 0 ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero 0
    dsimp only [corr] at h0
    rw [hrCorrection_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_two] at h0
    simp only [Pi.smul_apply, smul_eq_mul, W, s, show (0 : ℤ) + 1 = 1 by norm_num,
      hQ0, hQ1, dt, dx, Pi.zero_apply] at h0
    norm_num at h0
  have hQ10 : Qnext 1 0 = 3 / 2 := by
    dsimp only [Qnext]
    rw [godunovHRStep_def, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [fPos, fNeg, corr]
    rw [fluctPos_def, fluctNeg_def, hrCorrection_def, hrCorrection_def,
      Finset.sum_apply, Finset.sum_apply, Pi.smul_apply, Pi.smul_apply,
      Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.smul_apply, smul_eq_mul, W, s, speedPos_def, speedNeg_def,
      show (1 : ℤ) - 1 = 0 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      show (1 : ℤ) + 1 = 2 by norm_num, hQ0, hQ1, hQ2, dt, dx]
    norm_num
  have hQ20 : Qnext 2 0 = 1 / 2 := by
    dsimp only [Qnext]
    rw [godunovHRStep_def, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [fPos, fNeg, corr]
    rw [fluctPos_def, fluctNeg_def, hrCorrection_def, hrCorrection_def,
      Finset.sum_apply, Finset.sum_apply, Pi.smul_apply, Pi.smul_apply,
      Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.smul_apply, smul_eq_mul, W, s, speedPos_def, speedNeg_def,
      show (2 : ℤ) - 1 = 1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
      show (2 : ℤ) + 1 = 3 by norm_num, hQ1, hQ2, hQ3, dt, dx]
    norm_num
  have hne : Qnext 1 ≠ Q 1 := by
    intro hEq
    have h0 := congrFun hEq 0
    rw [hQ10, hQ1] at h0
    norm_num at h0
  exact ⟨hCFL, hcflCoeff, hsumFlux, hcorr0, hcons, hQ10, hQ20, hne⟩

end NonVacuityWitness

end Papers.arxiv_2410_22193
