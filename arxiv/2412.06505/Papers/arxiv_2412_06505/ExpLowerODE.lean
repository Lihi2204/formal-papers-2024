module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential-Acceleration Lower-Bound ODE Profile

This module constructs and analyzes the auxiliary ODE profile $\varphi(t, x)$ and its level curves
$x_\Lambda(t)$ for the exponential-acceleration lower bound in `arXiv:2412.06505v1` (Section 4.2.1
and Appendix B.2, Lemmas `\ref{eslbl1}` and `\ref{varphietx}`). Level-curve asymptotics, the $C^2$
cutoff $g_\varepsilon$, and the composite subsolution $\Phi(t, x)$ are established in
`Papers.«arxiv-2412.06505».ExpLowerSubsol`.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».ExpLower`:

- `tildeGamma1`, `tildeGamma2`, `kappa0`, `hFun`, `phiLog`, `phi`: constants and ODE profile.
- `Y0`, `t0`, `xLevel`, `tTilde`: barrier $Y_0(t)$, level-set position $x_\Lambda(t)$, and uniform
  threshold $\tilde t$.
- `exists_tTilde_profile`, `phi_bounds`, `hasDerivAt_phi_t`, `deriv_phi_t_le`,
  `deriv_phi_x_ge_of_phi_le`, `deriv_phi_x_ge`, `tendsto_deriv_phi_xLevel_uniform`: profile
  regularity, convexity, and pointwise/derivative estimates.

## Source correspondence

- Lemma `\ref{eslbl1}` and `\eqref{eslbxtl}`: `xLevel`, `tTilde`, `phi_xLevel`,
  `existsUnique_xLevel`, `strictAntiOn_xLevel`, `Y0_lt_xLevel`, `contDiffAt_phi_x`,
  `contDiffAt_phi_t`, `hasDerivAt_phi_t`, `deriv_phi_t_pos`, `strictAntiOn_phi`,
  `convexOn_phi_Ici`, `deriv2_phi_x_nonneg`, `sub_hFun_nonneg`, `exists_tTilde_profile`.
- Lemma `\ref{varphietx}` and `\eqref{eslbephi}`--`\eqref{eslbpx0}`: `phi_bounds`,
  `deriv_phi_t_le`, `deriv_phi_x_ge_of_phi_le`, `deriv_phi_x_ge`,
  `tendsto_deriv_phi_xLevel_uniform`.

## Formalization notes

In the proof of `\eqref{eslbphix0}` in Appendix B.2 (`main-arxiv.tex`, line 3484), monotonicity of
$u \mapsto u (1 - 2 s \ln u)^\alpha$ on $(0, e^{1/(2s) - \alpha}]$ applied at
$u = \varphi^{1/(2s)}$ requires $\varphi \le e^{1 - 2 s \alpha}$ rather than
$\varphi \le e^{1/(2s) - \alpha}$ on $[t_0, \infty)$
(`exists_counterexample_deriv_phi_x_threshold_t0`). Because Lemma `\ref{eslbl1}` existentially
quantifies $\tilde t > 0$ and Lemma `\ref{varphietx}` assumes $\Lambda \in (0, 1)$ and
$x \ge x_\Lambda(t)$ (so $\varphi(t, x) < 1$), choosing `tTilde` sufficiently large independently
of $\Lambda$ ensures that `\eqref{eslbphix0}` holds on $[\tilde t, \infty) \times
[x_\Lambda(t), \infty)$ for all $\Lambda \in (0, 1)$ (`deriv_phi_x_ge`), alongside the direct
monotonicity bound on $[t_0, \infty)$ under $\varphi \le \min(e^{1 - 2 s \alpha}, e)$
(`deriv_phi_x_ge_of_phi_le`).
-/

public section

noncomputable section

open Real Filter Set Topology

namespace Papers.arxiv_2412_06505.ExpLower

/-! ### Constants and ODE Profile Definitions -/

/-- Auxiliary constant $\tilde\gamma_1 = \frac{p}{\alpha + 1} (r (\alpha + 1))^{1/(\alpha + 1)}$. -/
def tildeGamma1 (α r p : ℝ) : ℝ := (p / (α + 1)) * (r * (α + 1)) ^ (1 / (α + 1))

theorem tildeGamma1_def (α r p : ℝ) :
    tildeGamma1 α r p = (p / (α + 1)) * (r * (α + 1)) ^ (1 / (α + 1)) := by unfold tildeGamma1; rfl

/-- Positivity of `tildeGamma1` for positive parameters. -/
theorem tildeGamma1_pos {α r p : ℝ} (hα : 0 < α) (hr : 0 < r) (hp : 0 < p) :
    0 < tildeGamma1 α r p := by unfold tildeGamma1; positivity

/-- Auxiliary constant $\tilde\gamma_2 = 2 s p (2 s p + 1) e^{2 p}$. -/
def tildeGamma2 (s p : ℝ) : ℝ := 2 * s * p * (2 * s * p + 1) * Real.exp (2 * p)

theorem tildeGamma2_def (s p : ℝ) :
    tildeGamma2 s p = 2 * s * p * (2 * s * p + 1) * Real.exp (2 * p) := by unfold tildeGamma2; rfl

/-- Positivity of `tildeGamma2` for positive parameters. -/
theorem tildeGamma2_pos {s p : ℝ} (hs : 0 < s) (hp : 0 < p) : 0 < tildeGamma2 s p := by
  unfold tildeGamma2; positivity

/-- Threshold constant $\kappa_0(\alpha, r, s, p)$ governing the perturbation amplitude $\kappa$. -/
def kappa0 (α r s p : ℝ) : ℝ :=
  min ((r * (α + 1)) ^ (α / (α + 1)) / (2 ^ (α + 1) * r * p * Real.exp (2 * p)))
    (min (1 / (2 * Real.exp (2 * p) * (r * (α + 1)) ^ (1 / (α + 1))))
      (min (1 / (4 * tildeGamma1 α r p * Real.exp (2 * p)))
        (s * (r * (α + 1)) ^ (α / (α + 1)) / (2 ^ α * r * tildeGamma2 s p))))

theorem kappa0_def (α r s p : ℝ) :
    kappa0 α r s p = min ((r * (α + 1)) ^ (α / (α + 1)) / (2 ^ (α + 1) * r * p * Real.exp (2 * p)))
      (min (1 / (2 * Real.exp (2 * p) * (r * (α + 1)) ^ (1 / (α + 1))))
        (min (1 / (4 * tildeGamma1 α r p * Real.exp (2 * p)))
          (s * (r * (α + 1)) ^ (α / (α + 1)) / (2 ^ α * r * tildeGamma2 s p)))) := by
  unfold kappa0; rfl

/-- Positivity of `kappa0` for positive parameters. -/
theorem kappa0_pos {α r s p : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) :
    0 < kappa0 α r s p := by
  have hg1 := tildeGamma1_pos hα hr hp
  have hg2 := tildeGamma2_pos hs hp
  unfold kappa0
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

private lemma kappa_le_one {α r s p κ : ℝ} (hκ : κ ≤ kappa0 α r s p) :
    κ ≤ (r * (α + 1)) ^ (α / (α + 1)) / (2 ^ (α + 1) * r * p * Real.exp (2 * p)) :=
  hκ.trans (min_le_left _ _)

private lemma kappa_le_two {α r s p κ : ℝ} (hκ : κ ≤ kappa0 α r s p) :
    κ ≤ 1 / (2 * Real.exp (2 * p) * (r * (α + 1)) ^ (1 / (α + 1))) :=
  hκ.trans ((min_le_right _ _).trans (min_le_left _ _))

private lemma kappa_le_three {α r s p κ : ℝ} (hκ : κ ≤ kappa0 α r s p) :
    κ ≤ 1 / (4 * tildeGamma1 α r p * Real.exp (2 * p)) :=
  hκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))

private lemma kappa_le_four {α r s p κ : ℝ} (hκ : κ ≤ kappa0 α r s p) :
    κ ≤ s * (r * (α + 1)) ^ (α / (α + 1)) / (2 ^ α * r * tildeGamma2 s p) :=
  hκ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Perturbation term $h(t, x) = \kappa t^{\alpha / (\alpha + 1)}
e^{p (r (\alpha + 1) t)^{1 / (\alpha + 1)}} / x^{2 s p}$. -/
def hFun (α r s p κ t x : ℝ) : ℝ :=
  κ * t ^ (α / (α + 1)) * Real.exp (p * (r * (α + 1) * t) ^ (1 / (α + 1))) / x ^ (2 * s * p)

theorem hFun_def (α r s p κ t x : ℝ) : hFun α r s p κ t x =
    κ * t ^ (α / (α + 1)) * Real.exp (p * (r * (α + 1) * t) ^ (1 / (α + 1))) / x ^ (2 * s * p) := by
  unfold hFun; rfl

/-- Positivity of `hFun` for positive time and space arguments. -/
theorem hFun_pos {α r s p κ t x : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hx : 0 < x) :
    0 < hFun α r s p κ t x := by unfold hFun; positivity

/-- Logarithmic phase $\varphi_{\mathrm{log}}(t, x) = (1 + 2 s \ln x)^{\alpha + 1} -
r (\alpha + 1) (t - h(t, x))$. -/
def phiLog (α r s p κ t x : ℝ) : ℝ :=
  (1 + 2 * s * Real.log x) ^ (α + 1) - r * (α + 1) * (t - hFun α r s p κ t x)

theorem phiLog_def (α r s p κ t x : ℝ) : phiLog α r s p κ t x =
    (1 + 2 * s * Real.log x) ^ (α + 1) - r * (α + 1) * (t - hFun α r s p κ t x) := by
  unfold phiLog; rfl

/-- Subsolution ODE profile
$\varphi(t, x) = \exp(1 - \varphi_{\mathrm{log}}(t, x)^{1/(\alpha+1)})$. -/
def phi (α r s p κ t x : ℝ) : ℝ := Real.exp (1 - (phiLog α r s p κ t x) ^ (1 / (α + 1)))

theorem phi_def (α r s p κ t x : ℝ) :
    phi α r s p κ t x = Real.exp (1 - (phiLog α r s p κ t x) ^ (1 / (α + 1))) := by unfold phi; rfl

/-- The profile `phi` is strictly positive everywhere. -/
theorem phi_pos (α r s p κ t x : ℝ) : 0 < phi α r s p κ t x := by unfold phi; exact Real.exp_pos _

/-- Lower barrier $Y_0(t) = e^{-1/s} e^{\frac{1}{2s} (r (\alpha + 1) t)^{1/(\alpha + 1)}}$. -/
def Y0 (α r s t : ℝ) : ℝ :=
  Real.exp (-1 / s) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))

theorem Y0_def (α r s t : ℝ) : Y0 α r s t =
    Real.exp (-1 / s) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
  unfold Y0; rfl

/-- Positivity of `Y0`. -/
theorem Y0_pos (α r s t : ℝ) : 0 < Y0 α r s t := by unfold Y0; positivity

/-- Continuity of $t \mapsto Y_0(t)$ for $\alpha > 0$. -/
theorem continuous_Y0 {α : ℝ} (r s : ℝ) (hα : 0 < α) : Continuous (Y0 α r s) := by
  unfold Y0
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (by positivity))))

/-- Initial time threshold $t_0 = 2^{\alpha + 1} / (r (\alpha + 1))$. -/
def t0 (α r : ℝ) : ℝ := 2 ^ (α + 1) / (r * (α + 1))

theorem t0_def (α r : ℝ) : t0 α r = 2 ^ (α + 1) / (r * (α + 1)) := by unfold t0; rfl

/-- Positivity of `t0` for $\alpha, r > 0$. -/
theorem t0_pos {α r : ℝ} (hα : 0 < α) (hr : 0 < r) : 0 < t0 α r := by unfold t0; positivity

/-- Position $x_\Lambda(t)$ of the level set $\varphi(t, x_\Lambda(t)) = \Lambda$ on
$[Y_0(t), \infty)$. -/
def xLevel (α r s p κ Λ t : ℝ) : ℝ :=
  sInf {x : ℝ | Y0 α r s t ≤ x ∧ (1 - Real.log Λ) ^ (α + 1) ≤ phiLog α r s p κ t x}

theorem xLevel_def (α r s p κ Λ t : ℝ) : xLevel α r s p κ Λ t =
    sInf {x : ℝ | Y0 α r s t ≤ x ∧ (1 - Real.log Λ) ^ (α + 1) ≤ phiLog α r s p κ t x} := by
  unfold xLevel; rfl

/-- Uniform time threshold $\tilde t > t_0$ above which $\varphi(t, x)$ is strictly increasing in
$t$, strictly decreasing and convex in $x$, and satisfies the spatial derivative lower bound on
$[x_\Lambda(t), \infty)$ for all $\Lambda \in (0, 1)$. -/
def tTilde (α r s p : ℝ) : ℝ :=
  max (2 * t0 α r) (max ((α / p) ^ (α + 1) / (r * (α + 1)))
    ((1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2))) ^ (α + 1) / (r * (α + 1))))

theorem tTilde_def (α r s p : ℝ) : tTilde α r s p = max (2 * t0 α r)
    (max ((α / p) ^ (α + 1) / (r * (α + 1)))
      ((1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2))) ^ (α + 1) / (r * (α + 1)))) := by
  unfold tTilde; rfl

/-- The uniform threshold `tTilde` strictly exceeds `t0`. -/
theorem t0_lt_tTilde {α r : ℝ} (s p : ℝ) (hα : 0 < α) (hr : 0 < r) :
    t0 α r < tTilde α r s p := by
  unfold tTilde; exact (lt_two_mul_self (t0_pos hα hr)).trans_le (le_max_left _ _)

/-- The uniform threshold `tTilde` is at least `t0`. -/
theorem t0_le_tTilde {α r : ℝ} (s p : ℝ) (hα : 0 < α) (hr : 0 < r) :
    t0 α r ≤ tTilde α r s p := (t0_lt_tTilde s p hα hr).le

/-- Positivity of `tTilde` for $\alpha, r > 0$. -/
theorem tTilde_pos {α r : ℝ} (s p : ℝ) (hα : 0 < α) (hr : 0 < r) :
    0 < tTilde α r s p := (t0_pos hα hr).trans (t0_lt_tTilde s p hα hr)

/-! ### Phase Monotonicity, Level Sets, and Regularity of $\varphi$ -/

private def aScale (α r t : ℝ) : ℝ := (r * (α + 1) * t) ^ (1 / (α + 1))

private lemma two_le_aScale {α r t : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : t0 α r ≤ t) :
    2 ≤ aScale α r t := by
  unfold aScale
  have hr1 : 0 < r * (α + 1) := by positivity
  have h1 : 2 ^ (α + 1) ≤ r * (α + 1) * t := by
    rw [t0, div_le_iff₀ hr1] at ht; linarith
  calc (2 : ℝ) = (2 ^ (α + 1)) ^ (1 / (α + 1)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ (r * (α + 1) * t) ^ (1 / (α + 1)) := by gcongr

private lemma one_add_max_le_aScale {α r s p t : ℝ} (hα : 0 < α) (hr : 0 < r)
    (ht : tTilde α r s p ≤ t) :
    1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2)) ≤ aScale α r t := by
  have ht2 : (1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2))) ^ (α + 1) / (r * (α + 1)) ≤ t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hrα : 0 < r * (α + 1) := by positivity
  rw [div_le_iff₀ hrα] at ht2
  have h_nn : 0 ≤ 1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2)) := by
    have : (4 : ℝ) ≤ max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  calc 1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2))
      = ((1 + max (4 * s * α) (max 4 (64 * s ^ 2 * α ^ 2))) ^ (α + 1)) ^ (1 / (α + 1)) := by
        rw [← Real.rpow_mul h_nn, mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ (r * (α + 1) * t) ^ (1 / (α + 1)) := by gcongr; linarith

private lemma aScale_rpow_alpha_add_one {α r t : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 ≤ t) :
    (aScale α r t) ^ (α + 1) = r * (α + 1) * t := by
  unfold aScale
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]

private lemma aScale_rpow_alpha {α r t : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 ≤ t) :
    (aScale α r t) ^ α = (r * (α + 1)) ^ (α / (α + 1)) * t ^ (α / (α + 1)) := by
  unfold aScale
  rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div, Real.mul_rpow (by positivity) ht]

private lemma log_Y0 {α r s t : ℝ} :
    Real.log (Y0 α r s t) = -1 / s + (1 / (2 * s)) * aScale α r t := by
  rw [Y0, ← Real.exp_add, Real.log_exp, aScale]

private lemma one_add_two_s_log_Y0 {α r s t : ℝ} (hs : 0 < s) :
    1 + 2 * s * Real.log (Y0 α r s t) = aScale α r t - 1 := by
  rw [log_Y0]; field_simp [hs.ne']; ring

private lemma one_le_Y0_proof {α r s t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (ht : t0 α r ≤ t) : 0 ≤ Real.log (Y0 α r s t) := by
  rw [show Real.log (Y0 α r s t) = (aScale α r t - 2) / (2 * s) by
    rw [log_Y0]; field_simp [hs.ne']; ring]
  exact div_nonneg (by linarith [two_le_aScale hα hr ht]) (by positivity)

/-- For $t \ge t_0$, the lower barrier $Y_0(t)$ is at least $1$. -/
theorem one_le_Y0 {α r s t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (ht : t0 α r ≤ t) :
    1 ≤ Y0 α r s t := by
  simpa [Real.exp_log (Y0_pos α r s t)] using Real.exp_le_exp.mpr (one_le_Y0_proof hα hr hs ht)

private lemma one_le_one_add_two_s_log {α r s t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (ht : t0 α r ≤ t) (hx : Y0 α r s t ≤ x) : 1 ≤ 1 + 2 * s * Real.log x := by
  nlinarith [Real.log_le_log (Y0_pos α r s t) hx, two_le_aScale hα hr ht,
    one_add_two_s_log_Y0 (α := α) (r := r) (t := t) hs]

private lemma one_add_two_s_log_pos {α r s t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (ht : t0 α r ≤ t) (hx : Y0 α r s t ≤ x) : 0 < 1 + 2 * s * Real.log x :=
  zero_lt_one.trans_le (one_le_one_add_two_s_log hα hr hs ht hx)

private lemma exp_div_Y0_rpow {α r s p t : ℝ} (hs : 0 < s) :
    Real.exp (p * aScale α r t) / (Y0 α r s t) ^ (2 * s * p) = Real.exp (2 * p) := by
  rw [Real.rpow_def_of_pos (Y0_pos α r s t), log_Y0, show (-1 / s + 1 / (2 * s) * aScale α r t) *
    (2 * s * p) = -2 * p + p * aScale α r t by field_simp [hs.ne'], ← Real.exp_sub]
  congr 1; ring

private lemma exp_div_x_rpow_le {α r s p t x : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hx : Y0 α r s t ≤ x) : Real.exp (p * aScale α r t) / x ^ (2 * s * p) ≤ Real.exp (2 * p) := by
  have hY0 := Y0_pos α r s t
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (Real.rpow_le_rpow hY0.le hx (by positivity))).trans_eq (exp_div_Y0_rpow hs)

private lemma hFun_le_of_Y0_le {α r s p κ t x : ℝ} (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ)
    (ht : 0 ≤ t) (hx : Y0 α r s t ≤ x) :
    hFun α r s p κ t x ≤ κ * Real.exp (2 * p) * t ^ (α / (α + 1)) := by
  rw [hFun, mul_div_assoc, ← aScale]
  linarith [mul_le_mul_of_nonneg_left (exp_div_x_rpow_le hs hp hx)
    (by positivity : 0 ≤ κ * t ^ (α / (α + 1)))]

/-- For $t \ge t_0$ and $x \ge Y_0(t)$, the perturbed time $t - h(t, x)$ is strictly positive. -/
theorem sub_hFun_pos {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) (hx : Y0 α r s t ≤ x) :
    0 < t - hFun α r s p κ t x := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  have hh := hFun_le_of_Y0_le (α := α) (r := r) hs hp hκ0 ht_pos.le hx
  have hκ2 := kappa_le_two hκ
  have hκ_prod : κ * Real.exp (2 * p) ≤ 1 / (2 * (r * (α + 1)) ^ (1 / (α + 1))) := by
    rw [le_div_iff₀ (by positivity)] at hκ2 ⊢; linarith
  have hA := two_le_aScale hα hr ht
  have hA_split : aScale α r t = (r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) :=
    Real.mul_rpow (by positivity) ht_pos.le
  have ht_rpow : 1 / (2 * (r * (α + 1)) ^ (1 / (α + 1))) ≤ t ^ (1 / (α + 1)) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hA_split]
  have ht_sum : t ^ (1 / (α + 1)) * t ^ (α / (α + 1)) = t := by
    rw [← Real.rpow_add ht_pos, show 1 / (α + 1) + α / (α + 1) = 1 by field_simp; ring,
      Real.rpow_one]
  have hh_lt : hFun α r s p κ t x ≤ t / 4 :=
    hh.trans ((mul_le_mul_of_nonneg_right (hκ_prod.trans ht_rpow) (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, ht_sum]))
  linarith

/-- Nonnegativity of $t - h(t, x)$ for $t \ge t_0$ and $x \ge Y_0(t)$. -/
theorem sub_hFun_nonneg {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) (hx : Y0 α r s t ≤ x) :
    0 ≤ t - hFun α r s p κ t x :=
  (sub_hFun_pos hα hr hs hp hκ0 hκ ht hx).le

private lemma hasDerivAt_hFun_x {α r s p κ t x : ℝ} (hx : 0 < x) :
    HasDerivAt (hFun α r s p κ t) (-2 * s * p * hFun α r s p κ t x / x) x := by
  let C := κ * t ^ (α / (α + 1)) * Real.exp (p * (r * (α + 1) * t) ^ (1 / (α + 1)))
  have hrp : HasDerivAt (fun y : ℝ ↦ y ^ (2 * s * p)) (2 * s * p * x ^ (2 * s * p - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (p := 2 * s * p) (Or.inl hx.ne')
  have hpos : x ^ (2 * s * p) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  refine ((hasDerivAt_const x C).fun_div hrp hpos).congr_deriv ?_
  have hx1 : x ^ (2 * s * p) = x ^ (2 * s * p - 1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  simp only [hFun, C]; field_simp [hpos, hx.ne']; rw [hx1]; ring

private lemma deriv_hFun_x {α r s p κ t x : ℝ} (hx : 0 < x) :
    deriv (hFun α r s p κ t) x = -2 * s * p * hFun α r s p κ t x / x :=
  (hasDerivAt_hFun_x hx).deriv

private lemma hasDerivAt_deriv_hFun_x {α r s p κ t x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (hFun α r s p κ t))
      (2 * s * p * (2 * s * p + 1) * hFun α r s p κ t x / x ^ 2) x := by
  have hev : deriv (hFun α r s p κ t) =ᶠ[𝓝 x] fun y ↦ (-2 * s * p * hFun α r s p κ t y) / y := by
    filter_upwards [lt_mem_nhds hx] with y hy using deriv_hFun_x hy
  refine ((((hasDerivAt_hFun_x hx).const_mul (-2 * s * p)).fun_div (hasDerivAt_id x)
    hx.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [id_eq]; field_simp [hx.ne']; ring

private lemma deriv2_hFun_x_le {α r s p κ t x : ℝ} (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ)
    (ht : 0 ≤ t) (hx : Y0 α r s t ≤ x) :
    deriv (deriv (hFun α r s p κ t)) x ≤ tildeGamma2 s p * κ * t ^ (α / (α + 1)) / x ^ 2 := by
  rw [(hasDerivAt_deriv_hFun_x ((Y0_pos α r s t).trans_le hx)).deriv]
  calc 2 * s * p * (2 * s * p + 1) * hFun α r s p κ t x / x ^ 2
      ≤ 2 * s * p * (2 * s * p + 1) * (κ * Real.exp (2 * p) * t ^ (α / (α + 1))) / x ^ 2 := by
        gcongr; exact hFun_le_of_Y0_le hs hp hκ0 ht hx
    _ = tildeGamma2 s p * κ * t ^ (α / (α + 1)) / x ^ 2 := by rw [tildeGamma2]; ring

private def qSlope (α r s p κ t x : ℝ) : ℝ :=
  2 * s * (1 + 2 * s * Real.log x) ^ α / x + r * deriv (hFun α r s p κ t) x

private lemma hasDerivAt_one_add_two_s_log {s x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ 1 + 2 * s * Real.log y) (2 * s / x) x := by
  simpa [div_eq_mul_inv] using ((Real.hasDerivAt_log hx.ne').const_mul (2 * s)).const_add 1

private lemma hasDerivAt_phiLog_x {α r s p κ t x : ℝ} (hx : 0 < x)
    (hu : 0 < 1 + 2 * s * Real.log x) :
    HasDerivAt (phiLog α r s p κ t) ((α + 1) * qSlope α r s p κ t x) x := by
  have h1 : HasDerivAt (fun y ↦ (1 + 2 * s * Real.log y) ^ (α + 1))
      (2 * s / x * (α + 1) * (1 + 2 * s * Real.log x) ^ α) x := by
    simpa [add_sub_cancel_right] using
      (hasDerivAt_one_add_two_s_log (s := s) hx).rpow_const (p := α + 1) (Or.inl hu.ne')
  refine (h1.fun_sub (((hasDerivAt_hFun_x hx).const_sub t).const_mul (r * (α + 1)))).congr_deriv ?_
  rw [qSlope, deriv_hFun_x hx]; ring

private lemma qSlope_pos {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) (hx : Y0 α r s t ≤ x) :
    0 < qSlope α r s p κ t x := by
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hx
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  rw [qSlope, deriv_hFun_x hx_pos, show 2 * s * (1 + 2 * s * Real.log x) ^ α / x +
    r * (-2 * s * p * hFun α r s p κ t x / x) =
    (2 * s / x) * ((1 + 2 * s * Real.log x) ^ α - r * p * hFun α r s p κ t x) by ring]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  have hA2 := two_le_aScale hα hr ht
  have hu_ge : aScale α r t / 2 ≤ 1 + 2 * s * Real.log x := by
    nlinarith [Real.log_le_log (Y0_pos α r s t) hx,
      one_add_two_s_log_Y0 (α := α) (r := r) (t := t) hs]
  have h_lhs : ((r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α) * t ^ (α / (α + 1)) ≤
      (1 + 2 * s * Real.log x) ^ α := by
    calc ((r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α) * t ^ (α / (α + 1))
        = (aScale α r t / 2) ^ α := by
          rw [Real.div_rpow (by linarith) (by positivity), aScale_rpow_alpha hα hr ht_pos.le]; ring
      _ ≤ (1 + 2 * s * Real.log x) ^ α := Real.rpow_le_rpow (by linarith) hu_ge hα.le
  have hh := hFun_le_of_Y0_le (α := α) (r := r) hs hp hκ0 ht_pos.le hx
  have hκ1 := kappa_le_one hκ
  have hrp_lt : r * p * (κ * Real.exp (2 * p)) < (r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α := by
    rw [le_div_iff₀ (by positivity)] at hκ1; rw [lt_div_iff₀ (by positivity)]
    rw [Real.rpow_add_one (by norm_num) α] at hκ1
    linarith [show 0 < (r * (α + 1)) ^ (α / (α + 1)) by positivity]
  calc r * p * hFun α r s p κ t x
      ≤ (r * p * (κ * Real.exp (2 * p))) * t ^ (α / (α + 1)) := by
        linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r * p)]
    _ < ((r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α) * t ^ (α / (α + 1)) :=
        mul_lt_mul_of_pos_right hrp_lt (Real.rpow_pos_of_pos ht_pos _)
    _ ≤ (1 + 2 * s * Real.log x) ^ α := h_lhs

/-- For $t \ge t_0$, the logarithmic phase $\varphi_{\mathrm{log}}(t, \cdot)$ is strictly
increasing on $[Y_0(t), \infty)$. -/
theorem strictMonoOn_phiLog {α r s p κ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) :
    StrictMonoOn (phiLog α r s p κ t) (Set.Ici (Y0 α r s t)) := by
  have hd : ∀ x ∈ Set.Ici (Y0 α r s t),
      HasDerivAt (phiLog α r s p κ t) ((α + 1) * qSlope α r s p κ t x) x := fun x hx ↦
    hasDerivAt_phiLog_x ((Y0_pos α r s t).trans_le hx) (one_add_two_s_log_pos hα hr hs ht hx)
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [(hd x (interior_subset hx)).deriv]
  exact mul_pos (by linarith) (qSlope_pos hα hr hs hp hκ0 hκ ht (interior_subset hx))

private lemma phiLog_Y0_neg {α r s p κ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) :
    phiLog α r s p κ t (Y0 α r s t) < 0 := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  have hA2 := two_le_aScale hα hr ht
  have hA_pos : 0 < aScale α r t := by linarith
  let u := (aScale α r t)⁻¹
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hu_pos : 0 < u := inv_pos.mpr hA_pos
  have h_rpow_lt : (1 - u) ^ (α + 1) < 1 - u := by
    rw [Real.rpow_add_one h1u_pos.ne']; nlinarith [Real.rpow_lt_one h1u_pos.le (by linarith) hα]
  have h_sub : (aScale α r t - 1) ^ (α + 1) - r * (α + 1) * t < -(aScale α r t) ^ α := by
    have hprod : aScale α r t * (1 - u) = aScale α r t - 1 := by
      simp only [u]; field_simp [hA_pos.ne']
    have hmul : (aScale α r t - 1) ^ (α + 1) = (aScale α r t) ^ (α + 1) * (1 - u) ^ (α + 1) := by
      rw [← hprod, Real.mul_rpow hA_pos.le h1u_pos.le]
    have hA_pow := aScale_rpow_alpha_add_one hα hr ht_pos.le
    have hA_step : (aScale α r t) ^ (α + 1) * u = (aScale α r t) ^ α := by
      simp only [u]; rw [Real.rpow_add_one hA_pos.ne']; field_simp [hA_pos.ne']
    nlinarith [Real.rpow_pos_of_pos hA_pos (α + 1)]
  have hh_eq : hFun α r s p κ t (Y0 α r s t) = κ * Real.exp (2 * p) * t ^ (α / (α + 1)) := by
    rw [hFun, mul_div_assoc, ← aScale, exp_div_Y0_rpow hs]; ring
  have hκ2 := kappa_le_two hκ
  have h_rhs : r * (α + 1) * (κ * Real.exp (2 * p)) ≤ (r * (α + 1)) ^ (α / (α + 1)) / 2 := by
    rw [le_div_iff₀ (by positivity)] at hκ2
    have hr_split : (r * (α + 1)) ^ (α / (α + 1)) * (r * (α + 1)) ^ (1 / (α + 1)) =
        r * (α + 1) := by
      rw [← Real.rpow_add (by positivity),
        show α / (α + 1) + 1 / (α + 1) = 1 by field_simp, Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hκ2 (by positivity : 0 ≤ (r * (α + 1)) ^ (α / (α + 1)))
    have heq : (r * (α + 1)) ^ (α / (α + 1)) *
        (κ * (2 * Real.exp (2 * p) * (r * (α + 1)) ^ (1 / (α + 1)))) =
        2 * (r * (α + 1) * (κ * Real.exp (2 * p))) := by
      rw [show (r * (α + 1)) ^ (α / (α + 1)) * (κ * (2 * Real.exp (2 * p) *
        (r * (α + 1)) ^ (1 / (α + 1)))) = ((r * (α + 1)) ^ (α / (α + 1)) *
        (r * (α + 1)) ^ (1 / (α + 1))) * (2 * κ * Real.exp (2 * p)) by ring, hr_split]; ring
    linarith
  have h2 : (r * (α + 1) * (κ * Real.exp (2 * p))) * t ^ (α / (α + 1)) ≤
      ((aScale α r t) ^ α) / 2 := by
    rw [aScale_rpow_alpha hα hr ht_pos.le, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h_rhs (by positivity)
  have hpos_a : 0 < (aScale α r t) ^ α := by positivity
  rw [phiLog, one_add_two_s_log_Y0 hs, hh_eq]; linarith

private lemma exists_root_phiLog {α r s p κ t L : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) (hL : 0 ≤ L) :
    ∃ x₀ > Y0 α r s t, phiLog α r s p κ t x₀ = L := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  let x_hi := Real.exp (((L + r * (α + 1) * t) ^ (1 / (α + 1)) - 1) / (2 * s))
  have hB_pos : 0 < L + r * (α + 1) * t := by positivity
  have hA_le : aScale α r t ≤ (L + r * (α + 1) * t) ^ (1 / (α + 1)) := by
    unfold aScale; gcongr; linarith
  have hx_hi_gt : Y0 α r s t < x_hi := by
    rw [← Real.exp_log (Y0_pos α r s t), log_Y0]
    refine Real.exp_lt_exp.mpr ?_
    rw [show -1 / s + 1 / (2 * s) * aScale α r t = (aScale α r t - 2) / (2 * s) by
      field_simp [hs.ne']; ring, div_lt_div_iff_of_pos_right (by positivity)]
    linarith [two_le_aScale hα hr ht]
  have hlog_hi : 1 + 2 * s * Real.log x_hi = (L + r * (α + 1) * t) ^ (1 / (α + 1)) := by
    simp only [x_hi, Real.log_exp]; field_simp [hs.ne']; ring
  have hphi_hi : L < phiLog α r s p κ t x_hi := by
    rw [phiLog, hlog_hi, ← Real.rpow_mul hB_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    have := mul_pos (mul_pos hr (by linarith : 0 < α + 1))
      (hFun_pos (α := α) (r := r) (s := s) (p := p) hκ0 ht_pos ((Y0_pos α r s t).trans hx_hi_gt))
    linarith
  have hphi_lo : phiLog α r s p κ t (Y0 α r s t) < L :=
    (phiLog_Y0_neg hα hr hs hκ ht).trans_le hL
  have hcont : ContinuousOn (phiLog α r s p κ t) (Set.Icc (Y0 α r s t) x_hi) := fun x hx ↦
    (hasDerivAt_phiLog_x ((Y0_pos α r s t).trans_le hx.1)
      (one_add_two_s_log_pos hα hr hs ht hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hx_hi_gt.le hcont ⟨hphi_lo.le, hphi_hi.le⟩
  exact ⟨x₀, lt_of_le_of_ne hx₀_mem.1 fun h ↦ hphi_lo.ne (h ▸ hx₀_eq), hx₀_eq⟩

private lemma one_sub_log_nonneg {Λ : ℝ} (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) :
    0 ≤ 1 - Real.log Λ := by
  have h : Real.log Λ ≤ 1 := (Real.log_le_log hΛ.1 hΛ.2).trans_eq (Real.log_exp 1)
  linarith

private lemma xLevel_set_eq_Ici {α r s p κ Λ t x₀ : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx₀_gt : Y0 α r s t < x₀)
    (hx₀_eq : phiLog α r s p κ t x₀ = (1 - Real.log Λ) ^ (α + 1)) :
    {x : ℝ | Y0 α r s t ≤ x ∧ (1 - Real.log Λ) ^ (α + 1) ≤ phiLog α r s p κ t x} =
      Set.Ici x₀ := by
  have hmono := strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← hx₀_eq]
  exact ⟨fun ⟨hxY, hle⟩ ↦ (hmono.le_iff_le hx₀_gt.le hxY).mp hle,
    fun hx ↦ ⟨hx₀_gt.le.trans hx, hmono.monotoneOn hx₀_gt.le (hx₀_gt.le.trans hx) hx⟩⟩

/-- For $\Lambda \in (0, e]$ and $t \ge t_0$, the level position $x_\Lambda(t)$ strictly exceeds
$Y_0(t)$. -/
theorem Y0_lt_xLevel {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) (ht : t0 α r ≤ t) :
    Y0 α r s t < xLevel α r s p κ Λ t := by
  obtain ⟨x₀, hx₀_gt, hx₀_eq⟩ := exists_root_phiLog hα hr hs hκ0 hκ ht
    (Real.rpow_nonneg (one_sub_log_nonneg hΛ) (α + 1))
  rwa [xLevel, xLevel_set_eq_Ici hα hr hs hp hκ0 hκ ht hx₀_gt hx₀_eq, csInf_Ici]

/-- For $\Lambda \in (0, e]$ and $t \ge t_0$, the level position $x_\Lambda(t)$ strictly exceeds
$1$. -/
theorem one_lt_xLevel {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) (ht : t0 α r ≤ t) :
    1 < xLevel α r s p κ Λ t :=
  (one_le_Y0 hα hr hs ht).trans_lt (Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛ ht)

/-- Value of $\varphi_{\mathrm{log}}$ at the level position $x_\Lambda(t)$. -/
theorem phiLog_xLevel {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) (ht : t0 α r ≤ t) :
    phiLog α r s p κ t (xLevel α r s p κ Λ t) = (1 - Real.log Λ) ^ (α + 1) := by
  obtain ⟨x₀, hx₀_gt, hx₀_eq⟩ := exists_root_phiLog hα hr hs hκ0 hκ ht
    (Real.rpow_nonneg (one_sub_log_nonneg hΛ) (α + 1))
  rw [xLevel, xLevel_set_eq_Ici hα hr hs hp hκ0 hκ ht hx₀_gt hx₀_eq, csInf_Ici, hx₀_eq]

/-- Defining level-set identity $\varphi(t, x_\Lambda(t)) = \Lambda$ for $\Lambda \in (0, e]$ and
$t \ge t_0$. -/
theorem phi_xLevel {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) (ht : t0 α r ≤ t) :
    phi α r s p κ t (xLevel α r s p κ Λ t) = Λ := by
  rw [phi, phiLog_xLevel hα hr hs hp hκ0 hκ hΛ ht, ← Real.rpow_mul (one_sub_log_nonneg hΛ),
    mul_one_div_cancel (by linarith), Real.rpow_one, sub_sub_cancel, Real.exp_log hΛ.1]

/-- Strict antitonicity of $\Lambda \mapsto x_\Lambda(t)$ on $(0, e]$ for $t \ge t_0$. -/
theorem strictAntiOn_xLevel {α r s p κ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) :
    StrictAntiOn (fun Λ ↦ xLevel α r s p κ Λ t) (Set.Ioc 0 (Real.exp 1)) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt
  have hmono := strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht
  rw [← hmono.lt_iff_lt (Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛ₂ ht).le
      (Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛ₁ ht).le,
    phiLog_xLevel hα hr hs hp hκ0 hκ hΛ₂ ht, phiLog_xLevel hα hr hs hp hκ0 hκ hΛ₁ ht]
  have hlog := Real.log_lt_log hΛ₁.1 hlt
  exact Real.rpow_lt_rpow (one_sub_log_nonneg hΛ₂) (by linarith) (by linarith)

/-- For $0 < \Lambda < e$ and $t \ge t_0$, $x_e(t) < x_\Lambda(t)$. -/
theorem xLevel_exp_one_lt_xLevel {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 (Real.exp 1))
    (ht : t0 α r ≤ t) :
    xLevel α r s p κ (Real.exp 1) t < xLevel α r s p κ Λ t :=
  strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht ⟨hΛ.1, hΛ.2.le⟩ ⟨Real.exp_pos 1, le_rfl⟩ hΛ.2

/-- Nonnegativity of $\varphi_{\mathrm{log}}(t, x)$ for $x \ge x_e(t)$ and $t \ge t_0$. -/
theorem phiLog_nonneg_of_ge_xLevel_exp_one {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t ≤ x) :
    0 ≤ phiLog α r s p κ t x := by
  have hxe := (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).le
  have h0 : phiLog α r s p κ t (xLevel α r s p κ (Real.exp 1) t) = 0 := by
    rw [phiLog_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht, Real.log_exp, sub_self,
      Real.zero_rpow (by linarith)]
  exact h0 ▸ (strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht).monotoneOn hxe (hxe.trans hx) hx

/-- Strict positivity of $\varphi_{\mathrm{log}}(t, x)$ for $x > x_e(t)$ and $t \ge t_0$. -/
theorem phiLog_pos_of_gt_xLevel_exp_one {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) :
    0 < phiLog α r s p κ t x := by
  have hxe := (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).le
  have h0 : phiLog α r s p κ t (xLevel α r s p κ (Real.exp 1) t) = 0 := by
    rw [phiLog_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht, Real.log_exp, sub_self,
      Real.zero_rpow (by linarith)]
  exact h0 ▸ strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht hxe (hxe.trans hx.le) hx

/-- Strict positivity of $\varphi_{\mathrm{log}}(t, x)$ for $\Lambda \in (0, e)$, $t \ge t_0$, and
$x \ge x_\Lambda(t)$. -/
theorem phiLog_pos_of_ge_xLevel {α r s p κ Λ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 (Real.exp 1))
    (ht : t0 α r ≤ t) (hx : xLevel α r s p κ Λ t ≤ x) :
    0 < phiLog α r s p κ t x :=
  phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht
    ((xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛ ht).trans_le hx)

/-- Strict antitonicity of $x \mapsto \varphi(t, x)$ on $[x_e(t), \infty)$ for $t \ge t_0$. -/
theorem strictAntiOn_phi {α r s p κ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t) :
    StrictAntiOn (phi α r s p κ t) (Set.Ici (xLevel α r s p κ (Real.exp 1) t)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hxe := (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).le
  have hL := strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht (hxe.trans hx₁) (hxe.trans hx₂) hlt
  have hL₁ := phiLog_nonneg_of_ge_xLevel_exp_one hα hr hs hp hκ0 hκ ht hx₁
  have hpow := Real.rpow_lt_rpow hL₁ hL (by positivity : 0 < 1 / (α + 1))
  rw [phi, phi]; exact Real.exp_lt_exp.mpr (by linarith)

/-- Uniqueness characterization of $x_\Lambda(t)$ on $[x_e(t), \infty)$ for $\Lambda \in (0, e]$
and $t \ge t_0$. -/
theorem eq_xLevel_iff {α r s p κ Λ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) (ht : t0 α r ≤ t) :
    (xLevel α r s p κ (Real.exp 1) t ≤ x ∧ phi α r s p κ t x = Λ) ↔
      x = xLevel α r s p κ Λ t := by
  have hxΛ_ge : xLevel α r s p κ (Real.exp 1) t ≤ xLevel α r s p κ Λ t :=
    (strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht).antitoneOn hΛ ⟨Real.exp_pos 1, le_rfl⟩ hΛ.2
  exact ⟨fun ⟨hx, hphi⟩ ↦ (strictAntiOn_phi hα hr hs hp hκ0 hκ ht).injOn hx hxΛ_ge
      (hphi.trans (phi_xLevel hα hr hs hp hκ0 hκ hΛ ht).symm),
    fun h ↦ h ▸ ⟨hxΛ_ge, phi_xLevel hα hr hs hp hκ0 hκ hΛ ht⟩⟩

/-- Existence and uniqueness of the level position on $[x_e(t), \infty)$ where $\varphi(t, x) =
\Lambda$. -/
theorem existsUnique_xLevel {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioc 0 (Real.exp 1)) (ht : t0 α r ≤ t) :
    ∃! x, xLevel α r s p κ (Real.exp 1) t ≤ x ∧ phi α r s p κ t x = Λ :=
  ⟨xLevel α r s p κ Λ t, (eq_xLevel_iff hα hr hs hp hκ0 hκ hΛ ht).mpr rfl,
    fun _ hy ↦ (eq_xLevel_iff hα hr hs hp hκ0 hκ hΛ ht).mp hy⟩

private lemma one_sub_log_phi {α r s p κ t x : ℝ} :
    1 - Real.log (phi α r s p κ t x) = (phiLog α r s p κ t x) ^ (1 / (α + 1)) := by
  rw [phi, Real.log_exp]; ring

private lemma one_sub_log_phi_pos {α r s p κ t x : ℝ} (hL : 0 < phiLog α r s p κ t x) :
    0 < 1 - Real.log (phi α r s p κ t x) := by
  rw [one_sub_log_phi]; positivity

private lemma hasDerivAt_hFun_t {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun τ ↦ hFun α r s p κ τ x)
      (κ * Real.exp (p * aScale α r t) / x ^ (2 * s * p) *
        (tildeGamma1 α r p + (α / (α + 1)) * t ^ (-1 / (α + 1)))) t := by
  let c := p * (r * (α + 1)) ^ (1 / (α + 1))
  have hev : (fun τ ↦ hFun α r s p κ τ x) =ᶠ[𝓝 t]
      fun τ ↦ (κ / x ^ (2 * s * p)) * (τ ^ (α / (α + 1)) * Real.exp (c * τ ^ (1 / (α + 1)))) := by
    filter_upwards [lt_mem_nhds ht] with τ hτ
    rw [hFun, Real.mul_rpow (mul_pos hr (by linarith : 0 < α + 1)).le hτ.le]
    simp only [c, mul_assoc]; ring
  have hd1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (α / (α + 1)))
      ((α / (α + 1)) * t ^ (α / (α + 1) - 1)) t := by
    simpa using Real.hasDerivAt_rpow_const (p := α / (α + 1)) (Or.inl ht.ne')
  have hd1_in : HasDerivAt (fun τ : ℝ ↦ τ ^ (1 / (α + 1)))
      ((1 / (α + 1)) * t ^ (1 / (α + 1) - 1)) t := by
    simpa using Real.hasDerivAt_rpow_const (p := 1 / (α + 1)) (Or.inl ht.ne')
  have hmul := (hd1.fun_mul (hd1_in.const_mul c).exp).const_mul (κ / x ^ (2 * s * p))
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp_a : c * t ^ (1 / (α + 1)) = p * aScale α r t := by
    simp only [c, aScale, Real.mul_rpow (mul_pos hr (by linarith : 0 < α + 1)).le ht.le]; ring
  have ht_exp2 : t ^ (α / (α + 1)) * t ^ (1 / (α + 1) - 1) = 1 := by
    rw [← Real.rpow_add ht, show α / (α + 1) + (1 / (α + 1) - 1) = 0 by field_simp; ring,
      Real.rpow_zero]
  rw [hexp_a, show α / (α + 1) - 1 = -1 / (α + 1) by field_simp; ring]
  have hc_gamma : c * (1 / (α + 1)) = tildeGamma1 α r p := by simp only [c, tildeGamma1]; ring
  calc κ / x ^ (2 * s * p) * (α / (α + 1) * t ^ (-1 / (α + 1)) * Real.exp (p * aScale α r t) +
          t ^ (α / (α + 1)) * (Real.exp (p * aScale α r t) *
            (c * (1 / (α + 1) * t ^ (1 / (α + 1) - 1)))))
      = κ / x ^ (2 * s * p) * Real.exp (p * aScale α r t) * (α / (α + 1) * t ^ (-1 / (α + 1)) +
          (c * (1 / (α + 1))) * (t ^ (α / (α + 1)) * t ^ (1 / (α + 1) - 1))) := by ring
    _ = κ * Real.exp (p * aScale α r t) / x ^ (2 * s * p) *
          (tildeGamma1 α r p + α / (α + 1) * t ^ (-1 / (α + 1))) := by rw [ht_exp2, hc_gamma]; ring

/-- Continuity of $\tau \mapsto \varphi_{\mathrm{log}}(\tau, x)$ at any $t > 0$. -/
theorem continuousAt_phiLog_t {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 < t) :
    ContinuousAt (fun τ ↦ phiLog α r s p κ τ x) t :=
  ((((hasDerivAt_id t).fun_sub (hasDerivAt_hFun_t hα hr ht)).const_mul (r * (α + 1))).const_sub
    ((1 + 2 * s * Real.log x) ^ (α + 1))).continuousAt

/-- Time derivative of $\varphi(\cdot, x)$ at any $(t, x)$ with $t > 0$ and
$\varphi_{\mathrm{log}}(t, x) > 0$. -/
theorem hasDerivAt_phi_t {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 < t)
    (hL : 0 < phiLog α r s p κ t x) :
    HasDerivAt (fun τ ↦ phi α r s p κ τ x)
      ((r * phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
        (1 - deriv (fun τ ↦ hFun α r s p κ τ x) t)) t := by
  have hd_h := hasDerivAt_hFun_t (s := s) (p := p) (κ := κ) (x := x) hα hr ht
  have hd_sub : HasDerivAt (fun τ ↦ r * (α + 1) * (τ - hFun α r s p κ τ x))
      (r * (α + 1) * (1 - deriv (fun τ ↦ hFun α r s p κ τ x) t)) t := by
    simpa [hd_h.deriv] using ((hasDerivAt_id t).fun_sub hd_h).const_mul (r * (α + 1))
  have hd_log : HasDerivAt (fun τ ↦ phiLog α r s p κ τ x)
      (-(r * (α + 1) * (1 - deriv (fun τ ↦ hFun α r s p κ τ x) t))) t :=
    hd_sub.const_sub ((1 + 2 * s * Real.log x) ^ (α + 1))
  refine ((hd_log.rpow_const (p := 1 / (α + 1)) (Or.inl hL.ne')).const_sub (1 : ℝ)).exp.congr_deriv
    ?_
  have hw_pos := one_sub_log_phi_pos hL
  have hα1 : α + 1 ≠ 0 := by linarith
  have hpow_eq : (phiLog α r s p κ t x) ^ (1 / (α + 1) - 1) =
      ((1 - Real.log (phi α r s p κ t x)) ^ α)⁻¹ := by
    rw [one_sub_log_phi, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]; congr 1; field_simp; ring
  change Real.exp (1 - phiLog α r s p κ t x ^ (1 / (α + 1))) * _ = _
  rw [← phi_def, hpow_eq]; field_simp [hw_pos.ne', hα1]

/-- Regularity $C^1$ in $t$ of $\varphi(\cdot, x)$ at any $(t, x)$ with $t > 0$ and
$\varphi_{\mathrm{log}}(t, x) > 0$. -/
theorem contDiffAt_phi_t {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (ht : 0 < t)
    (hL : 0 < phiLog α r s p κ t x) :
    ContDiffAt ℝ 1 (fun τ ↦ phi α r s p κ τ x) t := by
  have hrα : 0 < r * (α + 1) := by positivity
  have hc_h : ContDiffAt ℝ 1 (fun τ ↦ hFun α r s p κ τ x) t := by
    simp only [hFun, div_eq_mul_inv]
    refine (ContDiffAt.mul (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne ht.ne')) ?_).mul
      contDiffAt_const
    exact Real.contDiff_exp.contDiffAt.comp t
      (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne
        (mul_pos hrα ht).ne'))
  have hc_log : ContDiffAt ℝ 1 (fun τ ↦ phiLog α r s p κ τ x) t :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.sub hc_h))
  exact Real.contDiff_exp.contDiffAt.comp t
    (contDiffAt_const.sub (hc_log.rpow_const_of_ne hL.ne'))

private lemma deriv_hFun_t_le_half {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : tTilde α r s p ≤ t)
    (hx : Y0 α r s t ≤ x) : deriv (fun τ ↦ hFun α r s p κ τ x) t ≤ 1 / 2 := by
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht
  rw [(hasDerivAt_hFun_t hα hr ht_pos).deriv]
  have ht1 : (α / p) ^ (α + 1) / (r * (α + 1)) ≤ t :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hrα : 0 < r * (α + 1) := by positivity
  have hA_ge : α / p ≤ aScale α r t := by
    rw [div_le_iff₀ hrα] at ht1
    calc α / p = ((α / p) ^ (α + 1)) ^ (1 / (α + 1)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
      _ ≤ (r * (α + 1) * t) ^ (1 / (α + 1)) := by gcongr; linarith
  have h_term : (α / (α + 1)) * t ^ (-1 / (α + 1)) ≤ tildeGamma1 α r p := by
    have hA_split : aScale α r t = (r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) :=
      Real.mul_rpow hrα.le ht_pos.le
    rw [show -1 / (α + 1) = -(1 / (α + 1)) by ring, Real.rpow_neg ht_pos.le, tildeGamma1,
      mul_inv_le_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
    rw [div_le_iff₀ hp] at hA_ge
    linarith [div_le_div_of_nonneg_right (show α ≤ p * aScale α r t by linarith)
      (by linarith : 0 ≤ α + 1), show p * aScale α r t / (α + 1) =
        p / (α + 1) * (r * (α + 1)) ^ (1 / (α + 1)) * t ^ (1 / (α + 1)) by rw [hA_split]; ring]
  have hexp := exp_div_x_rpow_le (α := α) (r := r) (t := t) hs hp hx
  have hκ3 := kappa_le_three hκ
  have hg1 := tildeGamma1_pos hα hr hp
  have h_prod : κ * Real.exp (2 * p) * (2 * tildeGamma1 α r p) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hκ3; linarith
  calc κ * Real.exp (p * aScale α r t) / x ^ (2 * s * p) *
        (tildeGamma1 α r p + α / (α + 1) * t ^ (-1 / (α + 1)))
      = κ * (Real.exp (p * aScale α r t) / x ^ (2 * s * p)) *
          (tildeGamma1 α r p + α / (α + 1) * t ^ (-1 / (α + 1))) := by ring
    _ ≤ κ * Real.exp (2 * p) * (tildeGamma1 α r p + tildeGamma1 α r p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp hκ0.le) (add_le_add le_rfl h_term)
          (add_pos hg1 (by positivity)).le (by positivity)
    _ ≤ 1 / 2 := by linarith

/-- Strict positivity of $\partial_t \varphi(t, x)$ for $t \ge \tilde t$ and $x > x_e(t)$. -/
theorem deriv_phi_t_pos {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) :
    0 < deriv (fun τ ↦ phi α r s p κ τ x) t := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hx
  have hxY := ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht0).trans hx).le
  rw [(hasDerivAt_phi_t hα hr ht_pos hL).deriv]
  have hw := one_sub_log_phi_pos hL
  have hphi := phi_pos α r s p κ t x
  exact mul_pos (by positivity) (by linarith [deriv_hFun_t_le_half hα hr hs hp hκ0 hκ ht hxY])

/-- Strict monotonicity of $t \mapsto \varphi(t, x)$ on $[\tilde t, \infty)$ wherever
$x > x_e(t_2)$. -/
theorem phi_lt_phi_of_lt_t {α r s p κ t₁ t₂ x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht₁ : tTilde α r s p ≤ t₁)
    (hlt : t₁ < t₂) (hx : xLevel α r s p κ (Real.exp 1) t₂ < x) :
    phi α r s p κ t₁ x < phi α r s p κ t₂ x := by
  have ht₂0 : t0 α r ≤ t₂ := (t0_le_tTilde s p hα hr).trans (ht₁.trans hlt.le)
  have hxY₂ := (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht₂0).trans hx
  have hY_mono : ∀ τ ∈ Set.Icc t₁ t₂, Y0 α r s τ ≤ x := fun τ hτ ↦ by
    have : 0 ≤ r * (α + 1) * τ := by
      have := (tTilde_pos s p hα hr).trans_le (ht₁.trans hτ.1); positivity
    exact (by unfold Y0; gcongr; exact hτ.2 : Y0 α r s τ ≤ Y0 α r s t₂).trans hxY₂.le
  have hd_log : ∀ τ ∈ Set.Icc t₁ t₂, HasDerivAt (fun s_t ↦ phiLog α r s p κ s_t x)
      (-(r * (α + 1) * (1 - deriv (fun s_t ↦ hFun α r s p κ s_t x) τ))) τ := fun τ hτ ↦ by
    have hd_h := hasDerivAt_hFun_t (s := s) (p := p) (κ := κ) (x := x) hα hr
      ((tTilde_pos s p hα hr).trans_le (ht₁.trans hτ.1))
    have hd_sub : HasDerivAt (fun s_t ↦ r * (α + 1) * (s_t - hFun α r s p κ s_t x))
        (r * (α + 1) * (1 - deriv (fun s_t ↦ hFun α r s p κ s_t x) τ)) τ := by
      simpa [hd_h.deriv] using ((hasDerivAt_id τ).fun_sub hd_h).const_mul (r * (α + 1))
    exact hd_sub.const_sub ((1 + 2 * s * Real.log x) ^ (α + 1))
  have hanti : StrictAntiOn (fun τ ↦ phiLog α r s p κ τ x) (Set.Icc t₁ t₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun τ hτ ↦ (hd_log τ hτ).continuousAt.continuousWithinAt) fun τ hτ ↦ ?_
    have hτ' := interior_subset hτ
    rw [(hd_log τ hτ').deriv]
    nlinarith [deriv_hFun_t_le_half hα hr hs hp hκ0 hκ (ht₁.trans hτ'.1) (hY_mono τ hτ'),
      mul_pos hr (by linarith : 0 < α + 1)]
  have hL₂ := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht₂0 hx
  have hpow := Real.rpow_lt_rpow hL₂.le (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt)
    (by positivity : 0 < 1 / (α + 1))
  rw [phi, phi]; exact Real.exp_lt_exp.mpr (by linarith)

/-- Regularity $C^2$ in $x$ of $\varphi(t, \cdot)$ at any $x > x_e(t)$ for $t \ge t_0$. -/
theorem contDiffAt_phi_x {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) :
    ContDiffAt ℝ 2 (phi α r s p κ t) x := by
  have hxY := ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).trans hx).le
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hxY
  have hu_pos := one_add_two_s_log_pos hα hr hs ht hxY
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht hx
  have hc_h : ContDiffAt ℝ 2 (hFun α r s p κ t) x :=
    contDiffAt_const.div (contDiffAt_id.rpow_const_of_ne hx_pos.ne')
      (Real.rpow_pos_of_pos hx_pos _).ne'
  have hc_u : ContDiffAt ℝ 2 (fun y ↦ 1 + 2 * s * Real.log y) x :=
    contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_log.mpr hx_pos.ne'))
  exact Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.sub
    (((hc_u.rpow_const_of_ne hu_pos.ne').sub
      (contDiffAt_const.mul (contDiffAt_const.sub hc_h))).rpow_const_of_ne hL.ne'))

private lemma hasDerivAt_phi_x {α r s p κ t x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hu : 0 < 1 + 2 * s * Real.log x) (hL : 0 < phiLog α r s p κ t x) :
    HasDerivAt (phi α r s p κ t)
      (-(phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
        qSlope α r s p κ t x) x := by
  refine (((hasDerivAt_phiLog_x hx hu).rpow_const (p := 1 / (α + 1)) (Or.inl hL.ne')).const_sub
    (1 : ℝ)).exp.congr_deriv ?_
  have hw_pos := one_sub_log_phi_pos hL
  have hα1 : α + 1 ≠ 0 := by linarith
  have hpow_eq : (phiLog α r s p κ t x) ^ (1 / (α + 1) - 1) =
      ((1 - Real.log (phi α r s p κ t x)) ^ α)⁻¹ := by
    rw [one_sub_log_phi, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]; congr 1; field_simp; ring
  change Real.exp (1 - phiLog α r s p κ t x ^ (1 / (α + 1))) * _ = _
  rw [← phi_def, hpow_eq]; field_simp [hw_pos.ne', hα1]

/-- Spatial derivative of $\varphi(t, \cdot)$ is strictly negative for $t \ge t_0$ and
$x > x_e(t)$. -/
theorem deriv_phi_x_neg {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) : deriv (phi α r s p κ t) x < 0 := by
  have hxY := ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).trans hx).le
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht hx
  rw [(hasDerivAt_phi_x hα ((Y0_pos α r s t).trans_le hxY)
    (one_add_two_s_log_pos hα hr hs ht hxY) hL).deriv]
  have hw_pos := one_sub_log_phi_pos hL
  have hfac : 0 < phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α := by
    have := phi_pos α r s p κ t x; positivity
  nlinarith [qSlope_pos hα hr hs hp hκ0 hκ ht hxY]

private lemma hasDerivAt_qSlope_x {α r s p κ t x : ℝ} (hx : 0 < x)
    (hu : 0 < 1 + 2 * s * Real.log x) :
    HasDerivAt (qSlope α r s p κ t)
      (-(2 * s * (1 + 2 * s * Real.log x) ^ α / x ^ 2) *
        (1 - 2 * s * α / (1 + 2 * s * Real.log x)) +
        r * deriv (deriv (hFun α r s p κ t)) x) x := by
  have hd1 := (((hasDerivAt_one_add_two_s_log (s := s) hx).rpow_const (p := α)
    (Or.inl hu.ne')).const_mul (2 * s)).fun_div (hasDerivAt_id x) hx.ne'
  refine (hd1.fun_add ((hasDerivAt_deriv_hFun_x hx).const_mul r)).congr_deriv ?_
  rw [(hasDerivAt_deriv_hFun_x hx).deriv]
  have hu_pow : (1 + 2 * s * Real.log x) ^ α =
      (1 + 2 * s * Real.log x) ^ (α - 1) * (1 + 2 * s * Real.log x) := by
    rw [← Real.rpow_add_one hu.ne', sub_add_cancel]
  simp only [id_eq]; field_simp [hx.ne', hu.ne']; rw [hu_pow]; ring

private lemma deriv_qSlope_nonpos {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : tTilde α r s p ≤ t)
    (hx : Y0 α r s t ≤ x) :
    deriv (qSlope α r s p κ t) x ≤ 0 := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hx
  have hu_pos := one_add_two_s_log_pos hα hr hs ht0 hx
  rw [(hasDerivAt_qSlope_x hx_pos hu_pos).deriv]
  have hA_ge := (add_le_add_right (le_max_left _ _) 1).trans (one_add_max_le_aScale hα hr ht)
  have hu_ge4 : 4 * s * α ≤ 1 + 2 * s * Real.log x := by
    nlinarith [Real.log_le_log (Y0_pos α r s t) hx,
      one_add_two_s_log_Y0 (α := α) (r := r) (t := t) hs]
  have h_half : 1 / 2 ≤ 1 - 2 * s * α / (1 + 2 * s * Real.log x) := by
    have : 2 * s * α / (1 + 2 * s * Real.log x) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith
    linarith
  have hA2 := two_le_aScale hα hr ht0
  have hu_geA : aScale α r t / 2 ≤ 1 + 2 * s * Real.log x := by
    nlinarith [Real.log_le_log (Y0_pos α r s t) hx,
      one_add_two_s_log_Y0 (α := α) (r := r) (t := t) hs]
  have h_pow : (r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α * t ^ (α / (α + 1)) ≤
      (1 + 2 * s * Real.log x) ^ α := by
    calc (r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α * t ^ (α / (α + 1))
        = (aScale α r t / 2) ^ α := by
          rw [Real.div_rpow (by linarith) (by positivity), aScale_rpow_alpha hα hr ht_pos.le]; ring
      _ ≤ (1 + 2 * s * Real.log x) ^ α := Real.rpow_le_rpow (by linarith) hu_geA hα.le
  have hh2 := deriv2_hFun_x_le (α := α) (r := r) hs hp hκ0 ht_pos.le hx
  have hκ4 := kappa_le_four hκ
  have hg2 := tildeGamma2_pos hs hp
  have hr_κ4 : r * (tildeGamma2 s p * κ) ≤ s * (r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α := by
    rw [le_div_iff₀ (by positivity)] at hκ4 ⊢; linarith
  have h_main : r * deriv (deriv (hFun α r s p κ t)) x ≤ (2 * s * (1 + 2 * s * Real.log x) ^ α /
      x ^ 2) * (1 - 2 * s * α / (1 + 2 * s * Real.log x)) := by
    calc r * deriv (deriv (hFun α r s p κ t)) x
        ≤ r * (tildeGamma2 s p * κ * t ^ (α / (α + 1)) / x ^ 2) := by gcongr
      _ = (r * (tildeGamma2 s p * κ)) * t ^ (α / (α + 1)) / x ^ 2 := by ring
      _ ≤ (s * (r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α) * t ^ (α / (α + 1)) / x ^ 2 := by gcongr
      _ = (2 * s * ((r * (α + 1)) ^ (α / (α + 1)) / 2 ^ α * t ^ (α / (α + 1))) / x ^ 2) *
            (1 / 2) := by ring
      _ ≤ (2 * s * (1 + 2 * s * Real.log x) ^ α / x ^ 2) *
            (1 - 2 * s * α / (1 + 2 * s * Real.log x)) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_pow (by positivity))
            (by positivity)) h_half (by norm_num) (by positivity)
  linarith

/-- Nonnegativity of $\partial_{xx} \varphi(t, x)$ for $t \ge \tilde t$ and $x > x_e(t)$. -/
theorem deriv2_phi_x_nonneg {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) :
    0 ≤ deriv (deriv (phi α r s p κ t)) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hxY : Y0 α r s t ≤ x :=
    ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht0).trans hx).le
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hxY
  have hu_pos := one_add_two_s_log_pos hα hr hs ht0 hxY
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hx
  let w : ℝ → ℝ := fun y ↦ (phiLog α r s p κ t y) ^ (1 / (α + 1))
  let w' : ℝ → ℝ := fun y ↦ qSlope α r s p κ t y / (w y) ^ α
  have hw_pos : 0 < w x := by positivity
  have hw_pow_pos : 0 < (w x) ^ α := by positivity
  have hd_w : HasDerivAt w (w' x) x := by
    refine ((hasDerivAt_phiLog_x hx_pos hu_pos).rpow_const (p := 1 / (α + 1))
      (Or.inl hL.ne')).congr_deriv ?_
    have hpow_eq : (phiLog α r s p κ t x) ^ (1 / (α + 1) - 1) = ((w x) ^ α)⁻¹ := by
      simp only [w]; rw [← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]; congr 1; field_simp; ring
    simp only [w']; rw [hpow_eq]; field_simp [hw_pow_pos.ne']
  have hd_q := hasDerivAt_qSlope_x (α := α) (r := r) (p := p) (κ := κ) (t := t) hx_pos hu_pos
  have hd_w' := hd_q.fun_div (hd_w.rpow_const (p := α) (Or.inl hw_pos.ne')) hw_pow_pos.ne'
  have hev_dphi : deriv (phi α r s p κ t) =ᶠ[𝓝 x] fun y ↦ -(phi α r s p κ t y) * w' y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hyY := ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht0).trans hy).le
    have hyL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hy
    rw [(hasDerivAt_phi_x hα ((Y0_pos α r s t).trans_le hyY)
      (one_add_two_s_log_pos hα hr hs ht0 hyY) hyL).deriv, one_sub_log_phi]
    simp only [w, w']; ring
  have hd_neg_phi : HasDerivAt (fun y ↦ -(phi α r s p κ t y)) (phi α r s p κ t x * w' x) x := by
    refine (hasDerivAt_phi_x hα hx_pos hu_pos hL).fun_neg.congr_deriv ?_
    rw [one_sub_log_phi]; simp only [w, w']; ring
  rw [((hd_neg_phi.fun_mul hd_w').congr_of_eventuallyEq hev_dphi).deriv, ← hd_q.deriv]
  have hw_alg : qSlope α r s p κ t x * (w' x * α * (w x) ^ (α - 1)) =
      α * (w' x) ^ 2 * ((w x) ^ α) ^ 2 / w x := by
    have hq_eq : qSlope α r s p κ t x = w' x * (w x) ^ α := by
      simp only [w']; field_simp [hw_pow_pos.ne']
    have hpow_split : (w x) ^ α * (w x) ^ (α - 1) = ((w x) ^ α) ^ 2 / w x := by
      rw [sq, ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos, ← Real.rpow_sub_one hw_pos.ne']
      congr 1; ring
    rw [hq_eq, show w' x * w x ^ α * (w' x * α * w x ^ (α - 1)) =
      α * (w' x) ^ 2 * (w x ^ α * w x ^ (α - 1)) by ring, hpow_split]; ring
  have hw''_le : (deriv (qSlope α r s p κ t) x * (w x) ^ α -
      qSlope α r s p κ t x * (w' x * α * (w x) ^ (α - 1))) / ((w x) ^ α) ^ 2 ≤ 0 := by
    rw [hw_alg]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 := mul_nonpos_of_nonpos_of_nonneg (deriv_qSlope_nonpos hα hr hs hp hκ0 hκ ht hxY)
      hw_pow_pos.le
    have h2 : 0 ≤ α * (w' x) ^ 2 * ((w x) ^ α) ^ 2 / w x := by positivity
    linarith
  have hphi_pos := phi_pos α r s p κ t x
  have hterm1 : 0 ≤ phi α r s p κ t x * w' x * w' x :=
    mul_assoc (phi α r s p κ t x) (w' x) (w' x) ▸ mul_nonneg hphi_pos.le (mul_self_nonneg _)
  linarith [mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hphi_pos.le) hw''_le]

/-- Convexity of $x \mapsto \varphi(t, x)$ on $(x_e(t), \infty)$ for $t \ge \tilde t$. -/
theorem convexOn_phi_Ioi {α r s p κ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : tTilde α r s p ≤ t) :
    ConvexOn ℝ (Set.Ioi (xLevel α r s p κ (Real.exp 1) t)) (phi α r s p κ t) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hc2 : ContDiffOn ℝ 2 (phi α r s p κ t) (Set.Ioi (xLevel α r s p κ (Real.exp 1) t)) :=
    fun x hx ↦ (contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hx).contDiffWithinAt
  refine convexOn_of_deriv2_nonneg' (convex_Ioi _) (hc2.differentiableOn (by norm_num))
    ((hc2.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn (by norm_num)) ?_
  intro x hx
  exact deriv2_phi_x_nonneg hα hr hs hp hκ0 hκ ht hx

/-- Convexity of $x \mapsto \varphi(t, x)$ on $[x_\Lambda(t), \infty)$ for $\Lambda \in (0, e)$
and $t \ge \tilde t$. -/
theorem convexOn_phi_Ici {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 (Real.exp 1))
    (ht : tTilde α r s p ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α r s p κ Λ t)) (phi α r s p κ t) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hsub : Set.Ici (xLevel α r s p κ Λ t) ⊆ Set.Ioi (xLevel α r s p κ (Real.exp 1) t) :=
    fun _ hx ↦ (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛ ht0).trans_le hx
  exact (convexOn_phi_Ioi hα hr hs hp hκ0 hκ ht).subset hsub (convex_Ici _)

/-- Uniform existence summary for $\varphi$ and $x_\Lambda(t)$ across $\Lambda \in (0, e)$ on
$[\tilde t, \infty)$. -/
theorem exists_tTilde_profile {α r s p κ : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) :
    ∃ t_tilde ≥ t0 α r, ∀ t ≥ t_tilde, ∀ Λ ∈ Set.Ioo 0 (Real.exp 1),
      phi α r s p κ t (xLevel α r s p κ Λ t) = Λ ∧
      Y0 α r s t < xLevel α r s p κ Λ t ∧
      StrictAntiOn (phi α r s p κ t) (Set.Ici (xLevel α r s p κ Λ t)) ∧
      ConvexOn ℝ (Set.Ici (xLevel α r s p κ Λ t)) (phi α r s p κ t) ∧
      ∀ x ≥ xLevel α r s p κ Λ t,
        0 < phiLog α r s p κ t x ∧
        ContDiffAt ℝ 2 (phi α r s p κ t) x ∧
        ContDiffAt ℝ 1 (fun τ ↦ phi α r s p κ τ x) t ∧
        0 < deriv (fun τ ↦ phi α r s p κ τ x) t ∧
        0 ≤ t - hFun α r s p κ t x := by
  refine ⟨tTilde α r s p, t0_le_tTilde s p hα hr, fun t ht Λ hΛ ↦ ?_⟩
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hΛ' : Λ ∈ Set.Ioc 0 (Real.exp 1) := ⟨hΛ.1, hΛ.2.le⟩
  have hsub : Set.Ici (xLevel α r s p κ Λ t) ⊆ Set.Ici (xLevel α r s p κ (Real.exp 1) t) :=
    fun _ hx ↦ (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛ ht0).le.trans hx
  refine ⟨phi_xLevel hα hr hs hp hκ0 hκ hΛ' ht0, Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛ' ht0,
    (strictAntiOn_phi hα hr hs hp hκ0 hκ ht0).mono hsub,
    convexOn_phi_Ici hα hr hs hp hκ0 hκ hΛ ht, fun x hx ↦ ?_⟩
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛ ht0).trans_le hx
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hxe
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht
  have hxY : Y0 α r s t ≤ x := (Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛ' ht0).le.trans hx
  exact ⟨hL, contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hxe, contDiffAt_phi_t hα hr ht_pos hL,
    deriv_phi_t_pos hα hr hs hp hκ0 hκ ht hxe, sub_hFun_nonneg hα hr hs hp hκ0 hκ ht0 hxY⟩

/-! ### Pointwise, Derivative, and Asymptotic Estimates on $\varphi$ and $x_\Lambda(t)$ -/

private lemma add_rpow_le_rpow_add {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) :
    a ^ q + b ^ q ≤ (a + b) ^ q := by
  have hab : 0 < a + b := by linarith
  have h1 := (Real.div_rpow ha.le hab.le q) ▸ Real.rpow_le_self_of_le_one (by positivity)
    (div_le_one_of_le₀ (by linarith) hab.le) hq
  have h2 := (Real.div_rpow hb.le hab.le q) ▸ Real.rpow_le_self_of_le_one (by positivity)
    (div_le_one_of_le₀ (by linarith) hab.le) hq
  refine (div_le_one (by positivity)).mp ?_
  rw [add_div]; linarith [add_div a b (a + b), div_self hab.ne']

private lemma rpow_inv_add_le {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) :
    (a + b) ^ (1 / q) ≤ a ^ (1 / q) + b ^ (1 / q) := by
  have hq0 : q ≠ 0 := by linarith
  have hu : (a ^ (1 / q)) ^ q = a := by
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hq0, Real.rpow_one]
  have hv : (b ^ (1 / q)) ^ q = b := by
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel hq0, Real.rpow_one]
  have hsum : a + b ≤ (a ^ (1 / q) + b ^ (1 / q)) ^ q :=
    (by rw [hu, hv] : a + b = (a ^ (1 / q)) ^ q + (b ^ (1 / q)) ^ q).trans_le
      (add_rpow_le_rpow_add (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _) hq)
  have h1 := Real.rpow_le_rpow (by positivity) hsum (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0, Real.rpow_one] at h1

/-- Pointwise algebraic lower and upper bounds on $\varphi(t, x)$ for $t \ge t_0$ and
$x \ge x_e(t)$. -/
theorem phi_bounds {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t ≤ x) :
    1 / x ^ (2 * s) ≤ phi α r s p κ t x ∧
      phi α r s p κ t x ≤ Real.exp ((r * (α + 1) * t) ^ (1 / (α + 1))) / x ^ (2 * s) := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  have hxY := (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).le.trans hx
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hxY
  have hu_pos := one_add_two_s_log_pos hα hr hs ht hxY
  have hL := phiLog_nonneg_of_ge_xLevel_exp_one hα hr hs hp hκ0 hκ ht hx
  have hx_inv : 1 / x ^ (2 * s) = Real.exp (-2 * s * Real.log x) := by
    rw [one_div, ← Real.rpow_neg hx_pos.le, Real.rpow_def_of_pos hx_pos]; congr 1; ring
  constructor
  · have hL_le : phiLog α r s p κ t x ≤ (1 + 2 * s * Real.log x) ^ (α + 1) := by
      rw [phiLog]; linarith [mul_nonneg (mul_pos hr (by linarith : 0 < α + 1)).le
        (sub_hFun_nonneg hα hr hs hp hκ0 hκ ht hxY)]
    have hpow := (Real.rpow_le_rpow hL hL_le (by positivity : 0 ≤ 1 / (α + 1))).trans_eq
      (by rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one])
    rw [hx_inv, phi]; exact Real.exp_le_exp.mpr (by linarith)
  · have h_up : 1 + 2 * s * Real.log x - aScale α r t ≤
        (phiLog α r s p κ t x) ^ (1 / (α + 1)) := by
      rcases le_or_gt (1 + 2 * s * Real.log x) (aScale α r t) with hle | hgt
      · linarith [Real.rpow_nonneg hL (1 / (α + 1))]
      · let a := (1 + 2 * s * Real.log x) ^ (α + 1) - r * (α + 1) * t
        let b := r * (α + 1) * t
        have ha_pos : 0 < a := by
          simp only [a, ← aScale_rpow_alpha_add_one hα hr ht_pos.le]
          exact sub_pos.mpr (Real.rpow_lt_rpow (by linarith [two_le_aScale hα hr ht]) hgt
            (by linarith))
        have h_add := rpow_inv_add_le ha_pos (by positivity : 0 < b) (by linarith : 1 ≤ α + 1)
        have hab : (a + b) ^ (1 / (α + 1)) = 1 + 2 * s * Real.log x := by
          simp only [a, b, sub_add_cancel]
          rw [← Real.rpow_mul hu_pos.le, mul_one_div_cancel (by linarith), Real.rpow_one]
        have ha_le : a ≤ phiLog α r s p κ t x := by
          simp only [a, phiLog]
          linarith [mul_pos (mul_pos hr (by linarith : 0 < α + 1))
            (hFun_pos (α := α) (r := r) (s := s) (p := p) hκ0 ht_pos hx_pos)]
        rw [hab] at h_add
        linarith [Real.rpow_le_rpow ha_pos.le ha_le (by positivity : 0 ≤ 1 / (α + 1)),
          show b ^ (1 / (α + 1)) = aScale α r t from rfl]
    rw [div_eq_mul_inv, ← one_div, hx_inv, ← Real.exp_add, ← aScale, phi]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Time-derivative upper bound $\partial_t \varphi \le \frac{r \varphi}{(1 - \ln \varphi)^\alpha}
(1 - \tilde\gamma_1 \kappa \varphi^p)$ for $t \ge t_0$ and $x > x_e(t)$. -/
theorem deriv_phi_t_le {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) :
    deriv (fun τ ↦ phi α r s p κ τ x) t ≤
      (r * phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
        (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p) := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  have hxY := ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).trans hx).le
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hxY
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht hx
  rw [(hasDerivAt_phi_t hα hr ht_pos hL).deriv, (hasDerivAt_hFun_t hα hr ht_pos).deriv]
  have hphi_p : (phi α r s p κ t x) ^ p ≤ Real.exp (p * aScale α r t) / x ^ (2 * s * p) :=
    (Real.rpow_le_rpow (phi_pos _ _ _ _ _ _ _).le (phi_bounds hα hr hs hp hκ0 hκ ht hx.le).2
      hp.le).trans_eq (by rw [Real.div_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
        ← Real.rpow_mul hx_pos.le, ← aScale, mul_comm (aScale α r t) p])
  have hg1 := tildeGamma1_pos hα hr hp
  have h_dh : tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p ≤
      κ * Real.exp (p * aScale α r t) / x ^ (2 * s * p) *
        (tildeGamma1 α r p + α / (α + 1) * t ^ (-1 / (α + 1))) := by
    calc tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p
        ≤ tildeGamma1 α r p * κ * (Real.exp (p * aScale α r t) / x ^ (2 * s * p)) := by gcongr
      _ = (κ * Real.exp (p * aScale α r t) / x ^ (2 * s * p)) * tildeGamma1 α r p := by ring
      _ ≤ (κ * Real.exp (p * aScale α r t) / x ^ (2 * s * p)) *
            (tildeGamma1 α r p + α / (α + 1) * t ^ (-1 / (α + 1))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hw := one_sub_log_phi_pos hL
  exact mul_le_mul_of_nonneg_left (by linarith)
    (by have := phi_pos α r s p κ t x; positivity)

private def gSlopeAux (α s z : ℝ) : ℝ := α * Real.log z + (1 - z) / (2 * s)

private lemma hasDerivAt_gSlopeAux {α s z : ℝ} (hz : 0 < z) :
    HasDerivAt (gSlopeAux α s) (α / z - 1 / (2 * s)) z := by
  have h1 : HasDerivAt (fun y ↦ α * Real.log y) (α / z) z := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hz.ne').const_mul α
  have h2 : HasDerivAt (fun y ↦ (1 - y) / (2 * s)) (-(1 / (2 * s))) z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).const_sub 1).div_const (2 * s)
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma antitoneOn_gSlopeAux {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    AntitoneOn (gSlopeAux α s) (Set.Ici (2 * s * α)) := by
  have hd : ∀ z ∈ Set.Ici (2 * s * α), HasDerivAt (gSlopeAux α s) (α / z - 1 / (2 * s)) z :=
    fun z hz ↦ hasDerivAt_gSlopeAux ((mul_pos (by positivity) hα).trans_le hz)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  have hz' : 2 * s * α ≤ z := interior_subset hz
  have hz_pos : 0 < z := (mul_pos (by positivity) hα).trans_le hz'
  rw [(hd z hz').deriv, sub_nonpos, div_le_div_iff₀ hz_pos (by positivity)]
  linarith

private lemma strictMonoOn_gSlopeAux {α s : ℝ} (hs : 0 < s) :
    StrictMonoOn (gSlopeAux α s) (Set.Ioc 0 (2 * s * α)) := by
  by_cases hα : 0 < α
  · have hd : ∀ z ∈ Set.Ioc 0 (2 * s * α), HasDerivAt (gSlopeAux α s) (α / z - 1 / (2 * s)) z :=
      fun z hz ↦ hasDerivAt_gSlopeAux hz.1
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
    have hz_in : z ∈ Set.Ioo 0 (2 * s * α) := by simpa [interior_Ioc] using hz
    rw [(hd z ⟨hz_in.1, hz_in.2.le⟩).deriv, sub_pos, div_lt_div_iff₀ (by positivity) hz_in.1]
    linarith [hz_in.2]
  · intro x hx _ hy hlt
    have : 2 * s * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hα)
    linarith [hx.1, hy.2]

private lemma exp_gSlopeAux_W {α s x : ℝ} (hs : 0 < s) (hx : 0 < x)
    (hu : 0 < 1 + 2 * s * Real.log x) :
    Real.exp (gSlopeAux α s (1 + 2 * s * Real.log x)) = (1 + 2 * s * Real.log x) ^ α / x := by
  rw [gSlopeAux, Real.exp_add, mul_comm α, ← Real.rpow_def_of_pos hu,
    show (1 - (1 + 2 * s * Real.log x)) / (2 * s) = -Real.log x by field_simp [hs.ne']; ring,
    Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

private lemma exp_gSlopeAux_w {α s φ : ℝ} (hφ : 0 < φ) (hw : 0 < 1 - Real.log φ) :
    Real.exp (gSlopeAux α s (1 - Real.log φ)) = φ ^ (1 / (2 * s)) * (1 - Real.log φ) ^ α := by
  rw [gSlopeAux, Real.exp_add, mul_comm α, ← Real.rpow_def_of_pos hw,
    show (1 - (1 - Real.log φ)) / (2 * s) = Real.log φ * (1 / (2 * s)) by ring,
    ← Real.rpow_def_of_pos hφ, mul_comm]

private lemma deriv_phi_x_ge_of_gSlopeAux_le {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x)
    (hg : gSlopeAux α s (1 + 2 * s * Real.log x) ≤
      gSlopeAux α s (1 - Real.log (phi α r s p κ t x))) :
    -2 * s * (phi α r s p κ t x) ^ (1 + 1 / (2 * s)) ≤ deriv (phi α r s p κ t) x := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  have hxY : Y0 α r s t ≤ x :=
    ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).trans hx).le
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hxY
  have hu_pos := one_add_two_s_log_pos hα hr hs ht hxY
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht hx
  have hw_pos := one_sub_log_phi_pos hL
  have hφ_pos := phi_pos α r s p κ t x
  rw [(hasDerivAt_phi_x hα hx_pos hu_pos hL).deriv, qSlope, deriv_hFun_x hx_pos]
  have hexp_le : (1 + 2 * s * Real.log x) ^ α / x ≤
      (phi α r s p κ t x) ^ (1 / (2 * s)) * (1 - Real.log (phi α r s p κ t x)) ^ α := by
    rw [← exp_gSlopeAux_W hs hx_pos hu_pos, ← exp_gSlopeAux_w hφ_pos hw_pos]
    exact Real.exp_le_exp.mpr hg
  have hh_pos := hFun_pos (α := α) (r := r) (s := s) (p := p) hκ0 ht_pos hx_pos
  have hdh_neg : r * (-2 * s * p * hFun α r s p κ t x / x) ≤ 0 := by
    have : 0 ≤ r * (2 * s * p * hFun α r s p κ t x / x) := by positivity
    linarith [show r * (-2 * s * p * hFun α r s p κ t x / x) =
      -(r * (2 * s * p * hFun α r s p κ t x / x)) by ring]
  have hq_le : 2 * s * (1 + 2 * s * Real.log x) ^ α / x +
      r * (-2 * s * p * hFun α r s p κ t x / x) ≤ 2 * s * ((phi α r s p κ t x) ^ (1 / (2 * s)) *
        (1 - Real.log (phi α r s p κ t x)) ^ α) := by
    linarith [mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * s),
      show 2 * s * ((1 + 2 * s * Real.log x) ^ α / x) =
        2 * s * (1 + 2 * s * Real.log x) ^ α / x by ring]
  have hmul := mul_le_mul_of_nonneg_left hq_le
    (by positivity : 0 ≤ phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α)
  have hw_ne : (1 - Real.log (phi α r s p κ t x)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hw_pos _).ne'
  have h_rhs : (phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
      (2 * s * ((phi α r s p κ t x) ^ (1 / (2 * s)) * (1 - Real.log (phi α r s p κ t x)) ^ α)) =
      2 * s * (phi α r s p κ t x) ^ (1 + 1 / (2 * s)) := by
    rw [show (phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
        (2 * s * ((phi α r s p κ t x) ^ (1 / (2 * s)) * (1 - Real.log (phi α r s p κ t x)) ^ α)) =
        2 * s * (phi α r s p κ t x * (phi α r s p κ t x) ^ (1 / (2 * s))) *
          ((1 - Real.log (phi α r s p κ t x)) ^ α / (1 - Real.log (phi α r s p κ t x)) ^ α) by ring,
      ← Real.rpow_one_add' hφ_pos.le (by positivity), div_self hw_ne]; ring
  linarith

/-- Spatial-derivative lower bound $\partial_x \varphi \ge -2 s \varphi^{1 + 1/(2s)}$ on
$[t_0, \infty)$ under the monotonicity threshold $\varphi(t, x) \le \min(e^{1 - 2 s \alpha}, e)$. -/
theorem deriv_phi_x_ge_of_phi_le {α r s p κ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x)
    (hφ : phi α r s p κ t x ≤ min (Real.exp (1 - 2 * s * α)) (Real.exp 1)) :
    -2 * s * (phi α r s p κ t x) ^ (1 + 1 / (2 * s)) ≤ deriv (phi α r s p κ t) x := by
  refine deriv_phi_x_ge_of_gSlopeAux_le hα hr hs hp hκ0 hκ ht hx ?_
  have hw_ge : 2 * s * α ≤ 1 - Real.log (phi α r s p κ t x) := by
    linarith [(Real.log_le_log (phi_pos α r s p κ t x)
      (hφ.trans (min_le_left _ _))).trans_eq (Real.log_exp _)]
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le
    ((Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht).le.trans hx.le)
  have hw_le_W : 1 - Real.log (phi α r s p κ t x) ≤ 1 + 2 * s * Real.log x := by
    have hlog_inv : Real.log (1 / x ^ (2 * s)) = -2 * s * Real.log x := by
      rw [one_div, Real.log_inv, Real.log_rpow hx_pos]; ring
    linarith [Real.log_le_log (by positivity) (phi_bounds hα hr hs hp hκ0 hκ ht hx.le).1]
  exact antitoneOn_gSlopeAux hα hs hw_ge (hw_ge.trans hw_le_W) hw_le_W

/-- Spatial-derivative lower bound $\partial_x \varphi \ge -2 s \varphi^{1 + 1/(2s)}$ for all
$t \ge \tilde t$, $\Lambda \in (0, 1)$, and $x \ge x_\Lambda(t)$. -/
theorem deriv_phi_x_ge {α r s p κ Λ t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 1) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ Λ t ≤ x) :
    -2 * s * (phi α r s p κ t x) ^ (1 + 1 / (2 * s)) ≤ deriv (phi α r s p κ t) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hΛe : Λ ∈ Set.Ioo 0 (Real.exp 1) := ⟨hΛ.1, hΛ.2.trans (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛe ht0).trans_le hx
  rcases le_or_gt (phi α r s p κ t x) (Real.exp (1 - 2 * s * α)) with hle | hgt
  · exact deriv_phi_x_ge_of_phi_le hα hr hs hp hκ0 hκ ht0 hxe
      (le_min hle (hle.trans (Real.exp_le_exp.mpr (by nlinarith))))
  · refine deriv_phi_x_ge_of_gSlopeAux_le hα hr hs hp hκ0 hκ ht0 hxe ?_
    have hφ_lt1 : phi α r s p κ t x < 1 := by
      refine (le_of_le_of_eq ((strictAntiOn_phi hα hr hs hp hκ0 hκ ht0).antitoneOn
        (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛe ht0).le hxe.le hx)
        (phi_xLevel hα hr hs hp hκ0 hκ ⟨hΛe.1, hΛe.2.le⟩ ht0)).trans_lt hΛ.2
    have hw_gt1 : 1 < 1 - Real.log (phi α r s p κ t x) := by
      linarith [Real.log_neg (phi_pos α r s p κ t x) hφ_lt1]
    have hw_lt : 1 - Real.log (phi α r s p κ t x) < 2 * s * α := by
      linarith [(Real.log_exp (1 - 2 * s * α)) ▸ Real.log_lt_log (Real.exp_pos _) hgt]
    have hg_w_pos : 0 < gSlopeAux α s (1 - Real.log (phi α r s p κ t x)) := by
      have hg1 : gSlopeAux α s 1 = 0 := by simp [gSlopeAux]
      exact hg1 ▸ strictMonoOn_gSlopeAux hs ⟨zero_lt_one, by linarith⟩ ⟨by linarith, hw_lt.le⟩
        hw_gt1
    have hA_ge := (add_le_add_right (le_max_right _ _) 1).trans (one_add_max_le_aScale hα hr ht)
    have hxY := (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht0).le.trans hxe.le
    let W := 1 + 2 * s * Real.log x
    have hW_max : max 4 (64 * s ^ 2 * α ^ 2) ≤ W := by
      nlinarith [Real.log_le_log (Y0_pos α r s t) hxY,
        one_add_two_s_log_Y0 (α := α) (r := r) (t := t) hs]
    have hW4 : 4 ≤ W := (le_max_left _ _).trans hW_max
    have hW64 : (8 * s * α) ^ 2 ≤ W := by
      linarith [(le_max_right 4 (64 * s ^ 2 * α ^ 2)).trans hW_max]
    have hsqrt_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith)
    have hlog_W : Real.log W ≤ 2 * Real.sqrt W := by
      have hsq : Real.log W = 2 * Real.log (Real.sqrt W) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hsqrt_ge : 8 * s * α ≤ Real.sqrt W :=
      (Real.sqrt_sq (by positivity : 0 ≤ 8 * s * α)).symm.trans_le (Real.sqrt_le_sqrt hW64)
    have hmul_W : 4 * s * α * Real.sqrt W ≤ W / 2 := by
      linarith [mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le, Real.mul_self_sqrt (by linarith :
        0 ≤ W)]
    have hg_W_neg : gSlopeAux α s W < 0 := by
      rw [gSlopeAux, show α * Real.log W + (1 - W) / (2 * s) =
        (2 * s * α * Real.log W + 1 - W) / (2 * s) by field_simp [hs.ne']; ring]
      exact div_neg_of_neg_of_pos
        (by linarith [mul_le_mul_of_nonneg_left hlog_W (by positivity : 0 ≤ 2 * s * α)])
        (by positivity)
    exact hg_W_neg.le.trans hg_w_pos.le

/-- On $(t_0, \infty)$ with $s > 1 / 2$, the un-enlarged threshold
$\varphi \le \min(e^{1/(2s) - \alpha}, e)$ does not suffice for
$\partial_x \varphi \ge -2 s \varphi^{1 + 1/(2s)}$. -/
theorem exists_counterexample_deriv_phi_x_threshold_t0 :
    ∃ (α r s p κ t Λ : ℝ), 0 < α ∧ 0 < r ∧ 1 / 2 < s ∧ 0 < p ∧ p < 1 ∧ 0 < κ ∧
      κ ≤ kappa0 α r s p ∧ t0 α r < t ∧ Λ ∈ Set.Ioo 0 1 ∧
      phi α r s p κ t (xLevel α r s p κ Λ t) ≤ min (Real.exp (1 / (2 * s) - α)) (Real.exp 1) ∧
      deriv (phi α r s p κ t) (xLevel α r s p κ Λ t) <
        -2 * s * (phi α r s p κ t (xLevel α r s p κ Λ t)) ^ (1 + 1 / (2 * s)) := by
  let Λ : ℝ := Real.exp (-3 / 4)
  have ht0_lt : t0 1 1 < 5 / 2 := by rw [t0]; norm_num
  have hΛ_Ioo : Λ ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hΛ_Ioc : Λ ∈ Set.Ioc 0 (Real.exp 1) := ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by norm_num)⟩
  have hg_diff : gSlopeAux 1 2 (7 / 4) < gSlopeAux 1 2 (5 / 2) :=
    strictMonoOn_gSlopeAux (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  let δ := Real.exp (gSlopeAux 1 2 (5 / 2)) - Real.exp (gSlopeAux 1 2 (7 / 4))
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.exp_lt_exp.mpr hg_diff)
  let M := ((1 : ℝ) * (1 / 8) + 1) * Real.exp (2 * (1 / 8 : ℝ)) * (5 / 2 : ℝ) ^ ((1 : ℝ) / (1 + 1))
  have hM_pos : 0 < M := by positivity
  let κ := min (kappa0 1 1 2 (1 / 8)) (min (δ / (2 * M)) (1 / (2 * M)))
  have hκ0 : 0 < κ := lt_min (kappa0_pos one_pos one_pos (by norm_num) (by norm_num))
    (lt_min (by positivity) (by positivity))
  have hκ : κ ≤ kappa0 1 1 2 (1 / 8) := min_le_left _ _
  refine ⟨1, 1, 2, 1 / 8, κ, 5 / 2, Λ, one_pos, one_pos, by norm_num, by norm_num, by norm_num,
    hκ0, hκ, ht0_lt, hΛ_Ioo, ?_, ?_⟩
  · rw [phi_xLevel one_pos one_pos (by norm_num) (by norm_num) hκ0 hκ hΛ_Ioc ht0_lt.le]
    exact le_min (by norm_num [Λ]) hΛ_Ioc.2
  · let x := xLevel 1 1 2 (1 / 8) κ Λ (5 / 2)
    have hx_eq : phi 1 1 2 (1 / 8) κ (5 / 2) x = Λ :=
      phi_xLevel one_pos one_pos (by norm_num) (by norm_num) hκ0 hκ hΛ_Ioc ht0_lt.le
    have hxe : xLevel 1 1 2 (1 / 8) κ (Real.exp 1) (5 / 2) < x :=
      xLevel_exp_one_lt_xLevel one_pos one_pos (by norm_num) (by norm_num) hκ0 hκ
        ⟨hΛ_Ioo.1, hΛ_Ioo.2.trans (Real.one_lt_exp_iff.mpr zero_lt_one)⟩ ht0_lt.le
    have hxY : Y0 1 1 2 (5 / 2) ≤ x :=
      (Y0_lt_xLevel one_pos one_pos (by norm_num) (by norm_num) hκ0 hκ hΛ_Ioc ht0_lt.le).le
    have hx_pos : 0 < x := (Y0_pos 1 1 2 (5 / 2)).trans_le hxY
    have hu_pos := one_add_two_s_log_pos one_pos one_pos (by norm_num) ht0_lt.le hxY
    have hL := phiLog_pos_of_gt_xLevel_exp_one one_pos one_pos (by norm_num) (by norm_num) hκ0 hκ
      ht0_lt.le hxe
    let W := 1 + 2 * (2 : ℝ) * Real.log x
    have hW_sq : W ^ 2 = (7 / 4) ^ 2 + 2 * (5 / 2 - hFun 1 1 2 (1 / 8) κ (5 / 2) x) := by
      have hL_val := phiLog_xLevel one_pos one_pos (by norm_num) (by norm_num) hκ0 hκ hΛ_Ioc
        ht0_lt.le
      have h1log : 1 - Real.log Λ = 7 / 4 := by simp only [Λ, Real.log_exp]; norm_num
      rw [h1log, phiLog, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
        Real.rpow_natCast] at hL_val
      dsimp only [W]; linarith
    have hh_pos := hFun_pos (α := 1) (r := 1) (s := 2) (p := 1 / 8) hκ0
      (by norm_num : (0 : ℝ) < 5 / 2) hx_pos
    have hh_b := hFun_le_of_Y0_le (α := 1) (r := 1) (s := 2) (p := 1 / 8) (by norm_num)
      (by norm_num) hκ0 (by norm_num : (0 : ℝ) ≤ 5 / 2) hxY
    have hM_ge : Real.exp (2 * (1 / 8 : ℝ)) * (5 / 2 : ℝ) ^ ((1 : ℝ) / (1 + 1)) ≤ M := by
      simp only [M]
      nlinarith [mul_pos (Real.exp_pos (2 * (1 / 8 : ℝ)))
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2) ((1 : ℝ) / (1 + 1)))]
    have hκ_b2 : κ ≤ 1 / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have hh_half : hFun 1 1 2 (1 / 8) κ (5 / 2) x ≤ 1 / 2 := by
      have h1 : κ * M ≤ 1 / 2 := by rw [le_div_iff₀ (by positivity)] at hκ_b2; linarith
      nlinarith [mul_le_mul_of_nonneg_left hM_ge hκ0.le]
    have hW_lo : 5 / 2 < W := by nlinarith [sq_nonneg (W - 5 / 2)]
    have hW_hi : W < 4 := by nlinarith [show W ^ 2 < 4 ^ 2 by linarith]
    have hg_W : gSlopeAux 1 2 (5 / 2) < gSlopeAux 1 2 W :=
      strictMonoOn_gSlopeAux (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨hu_pos, by linarith⟩ hW_lo
    have hG_W : Real.exp (gSlopeAux 1 2 (7 / 4)) + δ < W ^ (1 : ℝ) / x := by
      rw [← exp_gSlopeAux_W (by norm_num) hx_pos hu_pos]
      have h_exp := Real.exp_lt_exp.mpr hg_W
      dsimp only [W, δ] at h_exp ⊢; linarith
    have hrp_le : 1 * (1 / 8 : ℝ) * hFun 1 1 2 (1 / 8) κ (5 / 2) x ≤ δ / 2 := by
      have hκ_b1 : κ ≤ δ / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : κ * M ≤ δ / 2 := by rw [le_div_iff₀ (by positivity)] at hκ_b1; linarith
      have h2 : (1 / 8 : ℝ) * (Real.exp (2 * (1 / 8 : ℝ)) *
          (5 / 2 : ℝ) ^ ((1 : ℝ) / (1 + 1))) ≤ M := by
        simp only [M]
        nlinarith [mul_pos (Real.exp_pos (2 * (1 / 8 : ℝ)))
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2) ((1 : ℝ) / (1 + 1)))]
      linarith [mul_le_mul_of_nonneg_left hh_b (by norm_num : (0 : ℝ) ≤ 1 / 8),
        mul_le_mul_of_nonneg_left h2 hκ0.le]
    have hx_ge1 : 1 ≤ x := (one_le_Y0 one_pos one_pos (by norm_num) ht0_lt.le).trans hxY
    have hq_gt : 2 * 2 * (Λ ^ (1 / (2 * (2 : ℝ))) * (1 - Real.log Λ) ^ (1 : ℝ)) <
        qSlope 1 1 2 (1 / 8) κ (5 / 2) x := by
      have h1log : 1 - Real.log Λ = 7 / 4 := by simp only [Λ, Real.log_exp]; norm_num
      have hG_w := exp_gSlopeAux_w (α := 1) (s := 2) hΛ_Ioo.1
        (by rw [h1log]; norm_num : 0 < 1 - Real.log Λ)
      rw [h1log] at hG_w ⊢
      rw [← hG_w, qSlope, deriv_hFun_x hx_pos,
        show 2 * 2 * W ^ (1 : ℝ) / x + 1 * (-2 * 2 * (1 / 8) * hFun 1 1 2 (1 / 8) κ (5 / 2) x / x) =
          2 * 2 * (W ^ (1 : ℝ) / x - 1 * (1 / 8) * hFun 1 1 2 (1 / 8) κ (5 / 2) x / x) by ring]
      exact mul_lt_mul_of_pos_left
        (by linarith [div_le_self (by positivity :
          0 ≤ 1 * (1 / 8 : ℝ) * hFun 1 1 2 (1 / 8) κ (5 / 2) x) hx_ge1]) (by norm_num)
    rw [(hasDerivAt_phi_x one_pos hx_pos hu_pos hL).deriv, hx_eq]
    have hw_pos : 0 < 1 - Real.log Λ := by simp only [Λ, Real.log_exp]; norm_num
    have hmul := mul_lt_mul_of_pos_left hq_gt
      (by have := hΛ_Ioo.1; positivity : 0 < Λ / (1 - Real.log Λ) ^ (1 : ℝ))
    have hw_ne : (1 - Real.log Λ) ^ (1 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hw_pos _).ne'
    have h_rhs : (Λ / (1 - Real.log Λ) ^ (1 : ℝ)) *
        (2 * 2 * (Λ ^ (1 / (2 * (2 : ℝ))) * (1 - Real.log Λ) ^ (1 : ℝ))) =
        2 * 2 * Λ ^ (1 + 1 / (2 * (2 : ℝ))) := by
      rw [show (Λ / (1 - Real.log Λ) ^ (1 : ℝ)) *
        (2 * 2 * (Λ ^ (1 / (2 * (2 : ℝ))) * (1 - Real.log Λ) ^ (1 : ℝ))) =
        4 * (Λ * Λ ^ (1 / (2 * (2 : ℝ)))) *
          ((1 - Real.log Λ) ^ (1 : ℝ) / (1 - Real.log Λ) ^ (1 : ℝ)) by ring,
        ← Real.rpow_one_add' hΛ_Ioo.1.le (by norm_num), div_self hw_ne]; ring
    linarith

/-- Uniform decay $\lim_{t \to \infty} \partial_x \varphi(t, x_\Lambda(t)) = 0$ over
$\Lambda \in (0, 1)$. -/
theorem tendsto_deriv_phi_xLevel_uniform {α r s p κ : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) :
    ∀ η > 0, ∃ T ≥ tTilde α r s p, ∀ t ≥ T, ∀ Λ ∈ Set.Ioo 0 1,
      |deriv (phi α r s p κ t) (xLevel α r s p κ Λ t)| < η := by
  intro η hη
  have ha_top : Tendsto (aScale α r) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  have h_decay : Tendsto (fun t ↦ 2 * s * Real.exp (1 / s) *
      ((aScale α r t) ^ α * Real.exp (-(1 / (2 * s)) * aScale α r t))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α (1 / (2 * s))
      (by positivity)).comp ha_top).const_mul (2 * s * Real.exp (1 / s))
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp h_decay) η hη
  refine ⟨max (tTilde α r s p) T₀, le_max_left _ _, fun t ht Λ hΛ ↦ ?_⟩
  have ht_til : tTilde α r s p ≤ t := (le_max_left _ _).trans ht
  have ht0 := (t0_le_tTilde s p hα hr).trans ht_til
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht_til
  have hΛe : Λ ∈ Set.Ioo 0 (Real.exp 1) := ⟨hΛ.1, hΛ.2.trans (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hΛc : Λ ∈ Set.Ioc 0 (Real.exp 1) := ⟨hΛ.1, hΛe.2.le⟩
  let x := xLevel α r s p κ Λ t
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ hΛe ht0
  have hxY : Y0 α r s t ≤ x := (Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛc ht0).le
  have hx_pos : 0 < x := (Y0_pos α r s t).trans_le hxY
  have hu_pos := one_add_two_s_log_pos hα hr hs ht0 hxY
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hxe
  rw [abs_of_neg (deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 hxe),
    (hasDerivAt_phi_x hα hx_pos hu_pos hL).deriv, phi_xLevel hα hr hs hp hκ0 hκ hΛc ht0, neg_mul,
    neg_neg]
  have h1log_gt1 : 1 < 1 - Real.log Λ := by linarith [Real.log_neg hΛ.1 hΛ.2]
  have h1log_pos : 0 < 1 - Real.log Λ := zero_lt_one.trans h1log_gt1
  have hΛ_fac : Λ / (1 - Real.log Λ) ^ α ≤ 1 :=
    (div_le_one (by positivity)).mpr (hΛ.2.le.trans (Real.one_le_rpow h1log_gt1.le hα.le))
  have hq_pos := qSlope_pos hα hr hs hp hκ0 hκ ht0 hxY
  have hh_pos := hFun_pos (α := α) (r := r) (s := s) (p := p) hκ0 ht_pos hx_pos
  have hq_le : qSlope α r s p κ t x ≤ 2 * s * ((1 + 2 * s * Real.log x) ^ α / x) := by
    rw [qSlope, deriv_hFun_x hx_pos]
    have hnonneg : 0 ≤ r * (2 * s * p * hFun α r s p κ t x / x) := by positivity
    linarith [show 2 * s * (1 + 2 * s * Real.log x) ^ α / x =
      2 * s * ((1 + 2 * s * Real.log x) ^ α / x) by ring,
      show r * (-2 * s * p * hFun α r s p κ t x / x) =
      -(r * (2 * s * p * hFun α r s p κ t x / x)) by ring]
  have hA_ge := (add_le_add_right (le_max_left _ _) 1).trans (one_add_max_le_aScale hα hr ht_til)
  have hY_ge2 : 2 * s * α ≤ 1 + 2 * s * Real.log (Y0 α r s t) := by
    rw [one_add_two_s_log_Y0 hs]; linarith [mul_pos (by positivity : 0 < 2 * s) hα]
  have hu_ge_Y : 1 + 2 * s * Real.log (Y0 α r s t) ≤ 1 + 2 * s * Real.log x := by
    nlinarith [Real.log_le_log (Y0_pos α r s t) hxY]
  have hW_le_Y : (1 + 2 * s * Real.log x) ^ α / x ≤
      (aScale α r t) ^ α * Real.exp (1 / s) * Real.exp (-(1 / (2 * s)) * aScale α r t) := by
    have hexp_le : (1 + 2 * s * Real.log x) ^ α / x ≤
        (1 + 2 * s * Real.log (Y0 α r s t)) ^ α / Y0 α r s t := by
      rw [← exp_gSlopeAux_W hs hx_pos hu_pos,
        ← exp_gSlopeAux_W hs (Y0_pos α r s t) (one_add_two_s_log_pos hα hr hs ht0 le_rfl)]
      exact Real.exp_le_exp.mpr (antitoneOn_gSlopeAux hα hs hY_ge2 (hY_ge2.trans hu_ge_Y) hu_ge_Y)
    refine hexp_le.trans ?_
    rw [one_add_two_s_log_Y0 hs, Y0, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg,
      show -(-1 / s + 1 / (2 * s) * (r * (α + 1) * t) ^ (1 / (α + 1))) =
        1 / s + -(1 / (2 * s)) * aScale α r t by rw [aScale]; ring, Real.exp_add, ← mul_assoc]
    gcongr
    · exact sub_nonneg.mpr (by linarith [two_le_aScale hα hr ht0])
    · linarith
  have h_bound : Λ / (1 - Real.log Λ) ^ α * qSlope α r s p κ t x ≤ 2 * s * Real.exp (1 / s) *
      ((aScale α r t) ^ α * Real.exp (-(1 / (2 * s)) * aScale α r t)) := by
    calc Λ / (1 - Real.log Λ) ^ α * qSlope α r s p κ t x
        ≤ 1 * (2 * s * ((1 + 2 * s * Real.log x) ^ α / x)) :=
          mul_le_mul hΛ_fac hq_le hq_pos.le zero_le_one
      _ ≤ 1 * (2 * s * ((aScale α r t) ^ α * Real.exp (1 / s) *
            Real.exp (-(1 / (2 * s)) * aScale α r t))) := by gcongr
      _ = 2 * s * Real.exp (1 / s) *
            ((aScale α r t) ^ α * Real.exp (-(1 / (2 * s)) * aScale α r t)) := by ring
  have hT_dist := hT₀ t ((le_max_right _ _).trans ht)
  have h_decay_pos : 0 ≤ 2 * s * Real.exp (1 / s) *
      ((aScale α r t) ^ α * Real.exp (-(1 / (2 * s)) * aScale α r t)) :=
    mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg
      (by linarith [two_le_aScale hα hr ht0]) _) (Real.exp_pos _).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_decay_pos] at hT_dist
  exact h_bound.trans_lt hT_dist

end Papers.arxiv_2412_06505.ExpLower

end
