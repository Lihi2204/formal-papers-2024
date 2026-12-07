module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Valdeira, João Xavier, Cláudia
   Soares, Yuejie Chi, "Communication-efficient Vertical Federated Learning via Compressed Error
   Feedback", arXiv:2406.14420 (v3), https://arxiv.org/abs/2406.14420. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2406_14420.Lemmas

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Polyak-Łojasiewicz Linear Convergence and Source Stepsize Counterexample

Linear convergence of Vertical Federated Learning with Compressed Error Feedback
(`arXiv:2406.14420v3`) under the Polyak-Łojasiewicz inequality, together with a genuine-carrier
counterexample to the unamended client-and-Jacobian-independent stepsize condition and its sharp
quadratic and closed-form repairs, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.14420».pl_le_smooth_of_exists_gt`,
  `Papers.«arxiv-2406.14420».pl_le_smooth_of_grad_ne_zero`,
  `Papers.«arxiv-2406.14420».one_sub_mul_mem_Ioo_of_pl`: comparison $\mu \le L$ between the
  Polyak-Łojasiewicz constant and the gradient Lipschitz constant, and contraction factor
  membership $1 - \eta \mu \in (0, 1)$ for $\eta \in (0, 1 / L)$.
* `Papers.«arxiv-2406.14420».thetaPL`, `Papers.«arxiv-2406.14420».betaPL`,
  `Papers.«arxiv-2406.14420».psi2PL`, `Papers.«arxiv-2406.14420».psi3PL`,
  `Papers.«arxiv-2406.14420».weightSetPL`, `Papers.«arxiv-2406.14420».plLyapunovWeight`,
  `Papers.«arxiv-2406.14420».optEpsPL`, `Papers.«arxiv-2406.14420».betaStarPL`: Lyapunov rate
  coefficients, feasible weight interval $\mathcal{W}'_\varepsilon$, optimal weight choice, and
  piecewise balancing parameter $\varepsilon^\star$.
* `Papers.«arxiv-2406.14420».lyapunov_recursive_bound`,
  `Papers.«arxiv-2406.14420».lyapunov_unrolled_bound`: one-step Lyapunov contraction and unrolled
  geometric series bound with variance-neighborhood simplification.
* `Papers.«arxiv-2406.14420».efvfl_pl_convergence_of_eps`,
  `Papers.«arxiv-2406.14420».efvfl_pl_convergence`,
  `Papers.«arxiv-2406.14420».efvfl_pl_stepsize_nonempty`,
  `Papers.«arxiv-2406.14420».efvfl_private_pl_convergence`: repaired Polyak-Łojasiewicz linear
  convergence theorems under the exact $\varepsilon$-quadratic stepsize condition and under the
  closed-form $\varepsilon^\star$ stepsize bound for both public-label and private-label updates,
  plus non-vacuity of the admissible stepsize interval.
* `Papers.«arxiv-2406.14420».not_efvfl_pl_unamended`: genuine-carrier VFL counterexample
  refuting the unamended stepsize condition $\eta^2 L^2 (1 - \mu / L) + \eta \mu \le \alpha^2$
  across all positive Lyapunov weights $c > 0$.

## Source correspondence

* `convergence_guarantees.tex:128-165` (`\label{ass:pl}`, `\label{eq:pl}`, `\label{eq:lyapunov}`,
  `\label{thm:pl}`): `pl_le_smooth_of_exists_gt`, `pl_le_smooth_of_grad_ne_zero`,
  `one_sub_mul_mem_Ioo_of_pl`, `efvfl_pl_convergence`, `efvfl_private_pl_convergence`,
  `not_efvfl_pl_unamended`.
* `pl_proof.tex:3-204` (`\label{sec:efvfl_thm_proof_pl}`, `\label{eq:recursive_lyapunov_bound}`,
  `\label{eq:pl_bound}`, `\label{eq:pre_stepsize_bound}`, `\label{eq:stepsize_bound}`):
  `thetaPL`, `betaPL`, `psi2PL`, `psi3PL`, `weightSetPL`, `mem_weightSetPL_iff_psi_nonpos`,
  `weightSetPL_nonempty_iff`, `plLyapunovWeight`, `optEpsPL`, `sq_le_thetaPL_optEpsPL`,
  `betaStarPL`, `lyapunov_recursive_bound`, `lyapunov_unrolled_bound`,
  `efvfl_pl_convergence_of_eps`, `efvfl_pl_stepsize_nonempty`.

## Stepsize counterexample and repair

In `convergence_guarantees.tex:150-158` (`\label{thm:pl}`) and `pl_proof.tex:134-166`
(`\label{eq:pre_stepsize_bound}`, `\label{eq:stepsize_bound}`) of `arXiv:2406.14420v3`, the proof
correctly derives (`pl_proof.tex:106-115`) that nonemptiness of the feasible Lyapunov weight set
$\mathcal{W}'_\varepsilon$ is equivalent to the exact quadratic stepsize inequality
$\eta^2 L^2 (\beta_\varepsilon(\alpha) K H^4 - \mu / L) + \eta L (\theta_\varepsilon(\alpha) +
\mu / L) \le \theta_\varepsilon(\alpha)$, where $\beta_\varepsilon(\alpha) = (1 - \alpha)
(1 + \varepsilon^{-1})$ and $\theta_\varepsilon(\alpha) = 1 - (1 - \alpha)(1 + \varepsilon)$. At
`pl_proof.tex:134-140`, however, the lower bound $\beta_\varepsilon(\alpha) K H^4 \ge 1$ is
substituted in the reversed direction (and the nonnegative term $\eta L \theta_\varepsilon(\alpha)$
is omitted) to deduce sufficiency of $\eta^2 L^2 (1 - \mu / L) + \eta \mu \le \alpha^2$, which is
independent of $K$ and $H$. Theorem `not_efvfl_pl_unamended` constructs a concrete two-client
split-network VFL instance satisfying every standing assumption of `arXiv:2406.14420v3` ($K = 2$,
$N = 1$, $B = 1$, $\sigma = 0$, server identity $h_{0,n}(x_0) = x_0$, $L = 2$, $\mu = 1$,
$H = 21$, $\alpha = 16 / 25$, $\eta = 1 / 4$) for which $\eta^2 L^2 (1 - \mu / L) + \eta \mu =
3 / 8 < 256 / 625 = \alpha^2$, yet $V_1 > (1 - \eta \mu) V_0$ for every $c > 0$. Retaining the
exact direction of `pl_proof.tex:106-115` and the paper's $\varepsilon^\star$ choice yields the
sharp repairs `efvfl_pl_convergence_of_eps` and `efvfl_pl_convergence`.
-/

public section

namespace Papers.arxiv_2406_14420

open Filter MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace ENNReal

/-! ### Smoothness and Polyak-Łojasiewicz parameter comparison -/

section SmoothPLComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If $f : E \to \mathbb{R}$ has an $L$-Lipschitz gradient ($L > 0$), satisfies the
Polyak-Łojasiewicz inequality with constant $\mu$ and optimal value $f^\star$, and is not
identically equal to $f^\star$ (there exists $x$ with $f^\star < f(x)$), then $\mu \le L$. -/
theorem pl_le_smooth_of_exists_gt {L μ fStar : ℝ} {f : E → ℝ} {grad_f : E → E}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hex : ∃ x : E, fStar < f x) :
    μ ≤ L := by
  rcases hex with ⟨x, hx⟩
  have hL_ne : L ≠ 0 := hL.ne'
  let y : E := x - L⁻¹ • grad_f x
  have hdesc := hf.apply_le_add_inner_add_div_norm_sq x y
  have hdiff : y - x = -(L⁻¹ • grad_f x) := by dsimp only [y]; abel
  have hinner : ⟪grad_f x, y - x⟫ = -L⁻¹ * ‖grad_f x‖ ^ 2 := by
    rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm : L / 2 * ‖y - x‖ ^ 2 = (2 * L)⁻¹ * ‖grad_f x‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hL_ne]
  have hcomb : -L⁻¹ * ‖grad_f x‖ ^ 2 + (2 * L)⁻¹ * ‖grad_f x‖ ^ 2 =
      -(2 * L)⁻¹ * ‖grad_f x‖ ^ 2 := by
    field_simp [hL_ne]
    ring
  have hlow : fStar ≤ f y := hpl.le_apply y
  have hgrad_le : ‖grad_f x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
    have hstep : fStar ≤ f x - (2 * L)⁻¹ * ‖grad_f x‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * L)
    have hcancel : 2 * L * (f x - (2 * L)⁻¹ * ‖grad_f x‖ ^ 2) =
        2 * L * f x - ‖grad_f x‖ ^ 2 := by field_simp [hL_ne]
    linarith
  have hpl_x : 2 * μ * (f x - fStar) ≤ ‖grad_f x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
  have hpos : 0 < f x - fStar := sub_pos.mpr hx
  nlinarith

/-- Variant of `pl_le_smooth_of_exists_gt`: if $f$ has an $L$-Lipschitz gradient ($L > 0$),
satisfies the Polyak-Łojasiewicz inequality with constant $\mu$, and admits any point with
nonzero gradient, then $\mu \le L$. -/
theorem pl_le_smooth_of_grad_ne_zero {L μ fStar : ℝ} {f : E → ℝ} {grad_f : E → E}
    (hL : 0 < L) (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hex : ∃ x : E, grad_f x ≠ 0) :
    μ ≤ L := by
  rcases hex with ⟨x, hx⟩
  refine pl_le_smooth_of_exists_gt hL hf hpl ⟨x, ?_⟩
  by_contra hle
  push Not at hle
  exact hx (hf.grad_eq_zero_of_isMin fun z _ ↦ le_trans hle (hpl.le_apply z))

/-- Whenever $0 < \mu \le L$ with $0 < L$ and $\eta \in (0, 1 / L)$, the one-step linear
contraction factor $1 - \eta \mu$ lies strictly in $(0, 1)$. -/
theorem one_sub_mul_mem_Ioo_of_pl {L μ η : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hη : η ∈ Set.Ioo 0 (1 / L)) :
    1 - η * μ ∈ Set.Ioo 0 1 := by
  rcases hη with ⟨hη_pos, hη_lt⟩
  have hηL : η * L < 1 := (lt_div_iff₀ hL).mp hη_lt
  have hημ_le : η * μ ≤ η * L := mul_le_mul_of_nonneg_left hμL hη_pos.le
  exact ⟨by linarith, by nlinarith⟩

end SmoothPLComparison

/-! ### Lyapunov rate coefficients, feasible weight set, and balancing parameter -/

/-- Contraction slack parameter $\theta_\varepsilon(\alpha) = 1 - (1 - \alpha)(1 + \varepsilon)$
governing the distortion decay rate under Young's inequality parameter $\varepsilon$. -/
def thetaPL (α ε : ℝ) : ℝ :=
  1 - (1 - α) * (1 + ε)

theorem thetaPL_def : thetaPL = fun α ε ↦ 1 - (1 - α) * (1 + ε) := by rfl

@[simp, grind =]
theorem thetaPL_apply (α ε : ℝ) : thetaPL α ε = 1 - (1 - α) * (1 + ε) := by rfl

/-- Distortion amplification factor $\beta_\varepsilon(\alpha) = (1 - \alpha)(1 + \varepsilon^{-1})$
multiplying the squared step norm in the recursive EF21 distortion bound. -/
noncomputable def betaPL (α ε : ℝ) : ℝ :=
  (1 - α) * (1 + ε⁻¹)

theorem betaPL_def : betaPL = fun α ε ↦ (1 - α) * (1 + ε⁻¹) := by rfl

@[simp, grind =]
theorem betaPL_apply (α ε : ℝ) : betaPL α ε = (1 - α) * (1 + ε⁻¹) := by rfl

/-- Coefficient $\psi_2(c) = c (1 - \alpha)(1 + \varepsilon^{-1}) \eta^2 H_{\mathrm{bound}}^2 -
\frac{\eta}{2}(1 - \eta L)$ multiplying $\mathbb{E}\|\bm{g}^t\|^2$ in the one-step Lyapunov
expansion. -/
noncomputable def psi2PL (α ε η H_bound L c : ℝ) : ℝ :=
  c * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L)

theorem psi2PL_def :
    psi2PL = fun α ε η H_bound L c ↦
      c * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L) := by rfl

@[simp, grind =]
theorem psi2PL_apply (α ε η H_bound L c : ℝ) :
    psi2PL α ε η H_bound L c =
      c * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L) := by rfl

/-- Coefficient $\psi_3(c) = \frac{\eta M_{\mathrm{off}} H_{\mathrm{bound}}^2 L^2}{2} +
c (1 - \alpha)(1 + \varepsilon) - c (1 - \eta \mu)$ multiplying $\mathbb{E} D^{(t)}$ in the
one-step Lyapunov expansion. -/
noncomputable def psi3PL (α ε η μ M_off H_bound L c : ℝ) : ℝ :=
  η * M_off * H_bound ^ 2 * L ^ 2 / 2 + c * (1 - α) * (1 + ε) - c * (1 - η * μ)

theorem psi3PL_def :
    psi3PL = fun α ε η μ M_off H_bound L c ↦
      η * M_off * H_bound ^ 2 * L ^ 2 / 2 + c * (1 - α) * (1 + ε) - c * (1 - η * μ) := by rfl

@[simp, grind =]
theorem psi3PL_apply (α ε η μ M_off H_bound L c : ℝ) :
    psi3PL α ε η μ M_off H_bound L c =
      η * M_off * H_bound ^ 2 * L ^ 2 / 2 + c * (1 - α) * (1 + ε) - c * (1 - η * μ) := by rfl

/-- Interval $\mathcal{W}'_\varepsilon$ of admissible Lyapunov distortion weights $c$ satisfying
both $\psi_3(c) \le 0$ and $\psi_2(c) \le 0$ when $\alpha < 1$ and
$\eta \mu < \theta_\varepsilon(\alpha)$. -/
noncomputable def weightSetPL (α ε η μ M_off H_bound L : ℝ) : Set ℝ :=
  {c : ℝ |
    η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ)) ≤ c ∧
      c ≤ (1 - η * L) / (2 * η * betaPL α ε * H_bound ^ 2)}

theorem weightSetPL_def (α ε η μ M_off H_bound L : ℝ) :
    weightSetPL α ε η μ M_off H_bound L =
      {c : ℝ |
        η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ)) ≤ c ∧
          c ≤ (1 - η * L) / (2 * η * betaPL α ε * H_bound ^ 2)} := by rfl

@[simp, grind =]
theorem mem_weightSetPL_iff {α ε η μ M_off H_bound L c : ℝ} :
    c ∈ weightSetPL α ε η μ M_off H_bound L ↔
      η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ)) ≤ c ∧
        c ≤ (1 - η * L) / (2 * η * betaPL α ε * H_bound ^ 2) := by rfl

/-- When $\alpha < 1$, $\varepsilon > 0$, $\eta > 0$, $H_{\mathrm{bound}} > 0$, and
$\eta \mu < \theta_\varepsilon(\alpha)$, membership in `weightSetPL` is equivalent to
$\psi_2(c) \le 0 \wedge \psi_3(c) \le 0$. -/
theorem mem_weightSetPL_iff_psi_nonpos {α ε η μ M_off H_bound L c : ℝ}
    (hα : α < 1) (hε : 0 < ε) (hη : 0 < η) (hHb : 0 < H_bound)
    (hθ : η * μ < thetaPL α ε) :
    c ∈ weightSetPL α ε η μ M_off H_bound L ↔
      psi2PL α ε η H_bound L c ≤ 0 ∧ psi3PL α ε η μ M_off H_bound L c ≤ 0 := by
  have hden1 : 0 < 2 * (thetaPL α ε - η * μ) := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hβ : 0 < betaPL α ε := by rw [betaPL_apply]; positivity
  have hden2 : 0 < 2 * η * betaPL α ε * H_bound ^ 2 := by positivity
  rw [mem_weightSetPL_iff, div_le_iff₀ hden1, le_div_iff₀ hden2]
  have hpsi3 : psi3PL α ε η μ M_off H_bound L c =
      η * M_off * H_bound ^ 2 * L ^ 2 / 2 - c * (thetaPL α ε - η * μ) := by
    simp only [psi3PL_apply, thetaPL_apply]; ring
  have hpsi2 : 2 * η * psi2PL α ε η H_bound L c =
      η ^ 2 * (c * (2 * η * betaPL α ε * H_bound ^ 2) - (1 - η * L)) := by
    simp only [psi2PL_apply, betaPL_apply]; ring
  constructor
  · rintro ⟨hlow, hupp⟩
    refine ⟨?_, by rw [hpsi3]; linarith⟩
    have hrhs : η ^ 2 * (c * (2 * η * betaPL α ε * H_bound ^ 2) - (1 - η * L)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg η) (by linarith)
    nlinarith
  · rintro ⟨h2, h3⟩
    refine ⟨by rw [hpsi3] at h3; linarith, ?_⟩
    have hprod : 2 * η * psi2PL α ε η H_bound L c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    have hsq_pos : 0 < η ^ 2 := sq_pos_of_pos hη
    nlinarith

/-- Equivalence between nonemptiness of `weightSetPL` (for $\alpha < 1$, $\varepsilon > 0$,
$\eta > 0$, $L > 0$, $H_{\mathrm{bound}} > 0$, and $\eta \mu < \theta_\varepsilon(\alpha)$) and the
exact quadratic stepsize inequality. -/
theorem weightSetPL_nonempty_iff {α ε η μ M_off H_bound L : ℝ}
    (hα : α < 1) (hε : 0 < ε) (hη : 0 < η) (hL : 0 < L) (hHb : 0 < H_bound)
    (hθ : η * μ < thetaPL α ε) :
    (weightSetPL α ε η μ M_off H_bound L).Nonempty ↔
      η ^ 2 * L ^ 2 * (betaPL α ε * M_off * H_bound ^ 4 - μ / L) +
        η * L * (thetaPL α ε + μ / L) ≤ thetaPL α ε := by
  have hden1 : 0 < 2 * (thetaPL α ε - η * μ) := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hβ : 0 < betaPL α ε := by rw [betaPL_apply]; positivity
  have hden2 : 0 < 2 * η * betaPL α ε * H_bound ^ 2 := by positivity
  have hinter : (weightSetPL α ε η μ M_off H_bound L).Nonempty ↔
      η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ)) ≤
        (1 - η * L) / (2 * η * betaPL α ε * H_bound ^ 2) :=
    ⟨fun ⟨_, hc1, hc2⟩ ↦ hc1.trans hc2, fun hle ↦ ⟨_, le_rfl, hle⟩⟩
  rw [hinter, div_le_div_iff₀ hden1 hden2]
  have hid :
      (1 - η * L) * (2 * (thetaPL α ε - η * μ)) -
          η * M_off * H_bound ^ 2 * L ^ 2 * (2 * η * betaPL α ε * H_bound ^ 2) =
        2 * (thetaPL α ε -
          (η ^ 2 * L ^ 2 * (betaPL α ε * M_off * H_bound ^ 4 - μ / L) +
            η * L * (thetaPL α ε + μ / L))) := by
    field_simp [hL.ne']; ring
  constructor <;> intro h <;> linarith

/-- Optimal lower-endpoint Lyapunov distortion weight
$c = \frac{\eta M_{\mathrm{off}} H_{\mathrm{bound}}^2 L^2}{2 (\theta_\varepsilon(\alpha) -
\eta \mu)}$ minimizing the asymptotic stochastic variance neighborhood. -/
noncomputable def plLyapunovWeight (α ε η μ M_off H_bound L : ℝ) : ℝ :=
  η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ))

theorem plLyapunovWeight_def :
    plLyapunovWeight = fun α ε η μ M_off H_bound L ↦
      η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ)) := by rfl

@[simp, grind =]
theorem plLyapunovWeight_apply (α ε η μ M_off H_bound L : ℝ) :
    plLyapunovWeight α ε η μ M_off H_bound L =
      η * M_off * H_bound ^ 2 * L ^ 2 / (2 * (thetaPL α ε - η * μ)) := by rfl

/-- Piecewise Young's-inequality parameter $\varepsilon^\star(\alpha)$ equal to $\alpha$ on
$(0, 1/2]$, $1 - \alpha$ on $(1/2, 1)$, and $1$ at $\alpha = 1$. -/
noncomputable def optEpsPL (α : ℝ) : ℝ :=
  if α ≤ 1 / 2 then α else if α < 1 then 1 - α else 1

theorem optEpsPL_def :
    optEpsPL = fun α ↦ if α ≤ 1 / 2 then α else if α < 1 then 1 - α else 1 := by rfl

@[simp, grind =]
theorem optEpsPL_apply (α : ℝ) :
    optEpsPL α = if α ≤ 1 / 2 then α else if α < 1 then 1 - α else 1 := by rfl

/-- Strict positivity of `optEpsPL α` for all $\alpha \in (0, 1]$. -/
theorem optEpsPL_pos {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : 0 < optEpsPL α := by
  rcases hα with ⟨h0, _⟩
  rw [optEpsPL_apply]
  split_ifs <;> linarith

/-- Lower bound $\alpha^2 \le \theta_{\varepsilon^\star(\alpha)}(\alpha)$ across the entire
contraction range $\alpha \in (0, 1]$. -/
theorem sq_le_thetaPL_optEpsPL {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    α ^ 2 ≤ thetaPL α (optEpsPL α) := by
  rcases hα with ⟨h0, h1⟩
  rw [thetaPL_apply, optEpsPL_apply]
  split_ifs with hhalf hlt
  · nlinarith
  · have hdiff : 1 - (1 - α) * (1 + (1 - α)) - α ^ 2 = (2 * α - 1) * (1 - α) := by ring
    nlinarith
  · have hα1 : α = 1 := le_antisymm h1 (not_lt.mp hlt)
    subst hα1; norm_num

/-- Closed-form distortion amplification factor $\beta^\star(\alpha) =
\beta_{\varepsilon^\star(\alpha)}(\alpha)$, equal to $(1 - \alpha^2)/\alpha$ on $(0, 1/2]$,
$2 - \alpha$ on $(1/2, 1)$, and $0$ at $\alpha = 1$. -/
noncomputable def betaStarPL (α : ℝ) : ℝ :=
  betaPL α (optEpsPL α)

theorem betaStarPL_def : betaStarPL = fun α ↦ betaPL α (optEpsPL α) := by rfl

@[simp, grind =]
theorem betaStarPL_apply (α : ℝ) : betaStarPL α = betaPL α (optEpsPL α) := by rfl

/-- Nonnegativity of `betaStarPL α` for $\alpha \in (0, 1]$. -/
theorem betaStarPL_nonneg {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : 0 ≤ betaStarPL α := by
  have hε : 0 < optEpsPL α := optEpsPL_pos hα
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  rw [betaStarPL_apply, betaPL_apply]
  positivity

/-- Explicit formula $\beta^\star(\alpha) = (1 - \alpha^2)/\alpha$ for $\alpha \in (0, 1/2]$. -/
theorem betaStarPL_of_le_half {α : ℝ} (h0 : 0 < α) (hhalf : α ≤ 1 / 2) :
    betaStarPL α = (1 - α ^ 2) / α := by
  rw [betaStarPL_apply, betaPL_apply, optEpsPL_apply, ite_eq_left_iff.mpr fun h ↦ absurd hhalf h]
  field_simp [h0.ne']; ring

/-- Explicit formula $\beta^\star(\alpha) = 2 - \alpha$ for $\alpha \in (1/2, 1)$. -/
theorem betaStarPL_of_gt_half_lt_one {α : ℝ} (hhalf : 1 / 2 < α) (hlt : α < 1) :
    betaStarPL α = 2 - α := by
  have hnhalf : ¬ α ≤ 1 / 2 := not_le.mpr hhalf
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [betaStarPL_apply, betaPL_apply, optEpsPL_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnhalf,
    ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  field_simp [h1α]; ring

/-- Vanishing of `betaStarPL` in the uncompressed regime $\alpha = 1$. -/
@[grind =]
theorem betaStarPL_one : betaStarPL 1 = 0 := by simp

/-! ### One-step Lyapunov contraction and unrolled geometric bounds -/

section LyapunovBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}

private lemma geom_recursion_unroll {u : ℕ → ℝ} {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hδ : 0 ≤ δ) {T : ℕ} (hstep : ∀ t < T, u (t + 1) ≤ q * u t + δ) :
    u T ≤ q ^ T * u 0 + δ * (∑ t ∈ Finset.range T, q ^ t) ∧
      u T ≤ q ^ T * u 0 + δ / (1 - q) := by
  have hsum : u T ≤ q ^ T * u 0 + δ * ∑ t ∈ Finset.range T, q ^ t := by
    induction T with
    | zero => simp
    | succ T ih =>
      have hprev := ih fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
      have hcur := hstep T (Nat.lt_succ_self T)
      have hmul := mul_le_mul_of_nonneg_left hprev hq0
      rw [Finset.sum_range_succ']
      have hqsum : q * ∑ t ∈ Finset.range T, q ^ t = ∑ x ∈ Finset.range T, q ^ (x + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (pow_succ' q x).symm
      have halg : q * (q ^ T * u 0 + δ * ∑ t ∈ Finset.range T, q ^ t) + δ =
          q ^ (T + 1) * u 0 + δ * ((∑ x ∈ Finset.range T, q ^ (x + 1)) + q ^ 0) := by
        calc
          q * (q ^ T * u 0 + δ * ∑ t ∈ Finset.range T, q ^ t) + δ
            = q ^ (T + 1) * u 0 + δ * (q * ∑ t ∈ Finset.range T, q ^ t) + δ := by
                rw [pow_succ']; ring
          _ = q ^ (T + 1) * u 0 + δ * ((∑ x ∈ Finset.range T, q ^ (x + 1)) + q ^ 0) := by
                rw [hqsum, pow_zero]; ring
      linarith
  refine ⟨hsum, hsum.trans ?_⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom_id : (1 - q) * (∑ t ∈ Finset.range T, q ^ t) = 1 - q ^ T := by
    linarith [geom_sum_mul q T]
  have hpow_nonneg : 0 ≤ q ^ T := pow_nonneg hq0 T
  have hgeom_le : (∑ t ∈ Finset.range T, q ^ t) ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ h1q, mul_comm]; linarith
  have hδ_le : δ * (∑ t ∈ Finset.range T, q ^ t) ≤ δ * (1 / (1 - q)) :=
    mul_le_mul_of_nonneg_left hgeom_le hδ
  rw [mul_one_div] at hδ_le
  linarith

/-- One-step recursive Polyak-Łojasiewicz Lyapunov contraction parametric in the surrogate update
field `gFull` and offset multiplier `M_off`: whenever $\psi_2(c) \le 0$ and $\psi_3(c) \le 0$ for
$c \ge 0$, $\eta \ge 0$, $\varepsilon > 0$, and $\alpha \le 1$,
$V_{t+1} \le (1 - \eta \mu) V_t +
(L + 2 c H_{\mathrm{bound}}^2 (1 - \alpha)(1 + \varepsilon^{-1})) \frac{\eta^2 \sigma^2}{2 B}$. -/
theorem lyapunov_recursive_bound {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L μ fStar H_bound M_off α ε η c σ : ℝ} {B : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hα : α ≤ 1) (hε : 0 < ε) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hpsi2 : psi2PL α ε η H_bound L c ≤ 0) (hpsi3 : psi3PL α ε η μ M_off H_bound L c ≤ 0)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hoffset : ∀ x G,
      ‖gFull x G - grad_f x‖ ^ 2 ≤ M_off * H_bound ^ 2 * L ^ 2 * totalDistortion H x G) {t : ℕ}
    (hx_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflParam H x₀ η initComp gTilde stepComp s))
    (hG_sm : ∀ s ≤ t, StronglyMeasurable[mΩ] (efvflSurrogate H x₀ η initComp gTilde stepComp s))
    (hxt_mem : MemLp (efvflParam H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hGt_mem : MemLp (efvflSurrogate H x₀ η initComp gTilde stepComp t) 2 ℙ)
    (hgFull_sm : StronglyMeasurable[efvflSigma H x₀ η initComp gTilde stepComp t]
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hgFull_mem : MemLp (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
      (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) 2 ℙ)
    (hunb : IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hvar : HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ k : Fin (K + 1), Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    lyapunovVal ℙ f fStar c H
        (efvflParam H x₀ η initComp gTilde stepComp (t + 1))
        (efvflSurrogate H x₀ η initComp gTilde stepComp (t + 1)) ≤
      (1 - η * μ) * lyapunovVal ℙ f fStar c H
            (efvflParam H x₀ η initComp gTilde stepComp t)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t) +
        (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * (η ^ 2 * σ ^ 2 / (2 * (B : ℝ))) := by
  let xt := efvflParam H x₀ η initComp gTilde stepComp t
  let Gt := efvflSurrogate H x₀ η initComp gTilde stepComp t
  have hdesc := expected_smoothness_descent_step hf hH hη x₀ initComp gTilde stepComp gFull
    hoffset hx_sm hG_sm hxt_mem hGt_mem hgFull_sm hgFull_mem hunb hvar
  have hdist := recursive_distortion_bound hα hH x₀ initComp gTilde stepComp gFull
    hx_sm hG_sm hxt_mem hGt_mem hgFull_sm hgFull_mem hunb hvar hStep_meas hStep_comp hε
  have hcdist := mul_le_mul_of_nonneg_left hdist hc
  rcases integrable_obj_and_memLp_grad_of_smooth hf (hx_sm t le_rfl) hxt_mem with
    ⟨hf_int, _, hgrad_sq_int⟩
  change Integrable (fun ω ↦ f (xt ω)) ℙ at hf_int
  change Integrable (fun ω ↦ ‖grad_f (xt ω)‖ ^ 2) ℙ at hgrad_sq_int
  have hsub_int : Integrable (fun ω ↦ f (xt ω) - fStar) ℙ := hf_int.sub (integrable_const fStar)
  have hpl_int : 2 * μ * ((∫ ω, f (xt ω) ∂ℙ) - fStar) ≤ ∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ := by
    calc 2 * μ * ((∫ ω, f (xt ω) ∂ℙ) - fStar)
        = 2 * μ * ∫ ω, (f (xt ω) - fStar) ∂ℙ := by
            rw [integral_sub hf_int (integrable_const fStar), integral_const]; simp
      _ = ∫ ω, 2 * μ * (f (xt ω) - fStar) ∂ℙ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ :=
          integral_mono_ae (hsub_int.const_mul (2 * μ)) hgrad_sq_int
            (ae_of_all _ fun ω ↦ hpl.two_mul_sub_le_norm_sq (xt ω))
  have hpl_scaled : (η / 2) * (2 * μ * ((∫ ω, f (xt ω) ∂ℙ) - fStar)) ≤
      (η / 2) * (∫ ω, ‖grad_f (xt ω)‖ ^ 2 ∂ℙ) :=
    mul_le_mul_of_nonneg_left hpl_int (by linarith)
  have hΩ1_nonneg : 0 ≤ ∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ :=
    integral_nonneg fun ω ↦ totalDistortion_nonneg H (xt ω) (Gt ω)
  have hΩ2_nonneg : 0 ≤ ∫ ω, ‖gFull (xt ω) (Gt ω)‖ ^ 2 ∂ℙ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hpsi3_term := mul_nonpos_of_nonpos_of_nonneg hpsi3 hΩ1_nonneg
  have hpsi2_term := mul_nonpos_of_nonpos_of_nonneg hpsi2 hΩ2_nonneg
  simp only [lyapunovVal_apply]
  simp only [psi2PL_apply] at hpsi2_term
  simp only [psi3PL_apply] at hpsi3_term
  have halg :
      (∫ ω, f (xt ω) ∂ℙ) - fStar - η * μ * ((∫ ω, f (xt ω) ∂ℙ) - fStar) -
          (η / 2) * (1 - η * L) * (∫ ω, ‖gFull (xt ω) (Gt ω)‖ ^ 2 ∂ℙ) +
          (η * M_off * H_bound ^ 2 * L ^ 2 / 2) * (∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ) +
          η ^ 2 * L * σ ^ 2 / (2 * (B : ℝ)) +
          c * ((1 - α) * (1 + ε) * (∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ) +
            (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 *
              ((∫ ω, ‖gFull (xt ω) (Gt ω)‖ ^ 2 ∂ℙ) + σ ^ 2 / (B : ℝ))) =
        (1 - η * μ) * ((∫ ω, f (xt ω) ∂ℙ) - fStar +
            c * (∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ)) +
          (η * M_off * H_bound ^ 2 * L ^ 2 / 2 + c * (1 - α) * (1 + ε) - c * (1 - η * μ)) *
            (∫ ω, totalDistortion H (xt ω) (Gt ω) ∂ℙ) +
          (c * (1 - α) * (1 + ε⁻¹) * η ^ 2 * H_bound ^ 2 - (η / 2) * (1 - η * L)) *
            (∫ ω, ‖gFull (xt ω) (Gt ω)‖ ^ 2 ∂ℙ) +
          (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * (η ^ 2 * σ ^ 2 / (2 * (B : ℝ))) := by
    ring
  linarith

/-- Unrolled geometric Polyak-Łojasiewicz Lyapunov bound across $T$ steps together with its
variance-neighborhood simplification: whenever $\eta > 0$, $\eta \mu \le 1$, $c \ge 0$,
$\varepsilon > 0$, $\alpha \le 1$, $\psi_2(c) \le 0$, and $\psi_3(c) \le 0$, both
$V_T \le (1 - \eta \mu)^T V_0 +
(L + 2 c H_{\mathrm{bound}}^2 (1 - \alpha)(1 + \varepsilon^{-1})) \frac{\eta \sigma^2}{2 B \mu}$
and $V_T \le (1 - \eta \mu)^T V_0 + \frac{\sigma^2}{2 B \mu}$ hold. -/
theorem lyapunov_unrolled_bound {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L μ fStar H_bound M_off α ε η c σ : ℝ} {B : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hα : α ≤ 1) (hε : 0 < ε) (hη : 0 < η) (hημ : η * μ ≤ 1) (hc : 0 ≤ c)
    (hpsi2 : psi2PL α ε η H_bound L c ≤ 0) (hpsi3 : psi3PL α ε η μ M_off H_bound L c ≤ 0)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gFull : ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (hoffset : ∀ x G,
      ‖gFull x G - grad_f x‖ ^ 2 ≤ M_off * H_bound ^ 2 * L ^ 2 * totalDistortion H x G)
    (hgFull_reg : ∀ {x : Ω → ParamSpace K d} {G : Ω → JointEmbed K N E} {𝒢 : MeasurableSpace Ω},
      StronglyMeasurable[𝒢] x → StronglyMeasurable[𝒢] G →
      StronglyMeasurable[mΩ] x → MemLp x 2 ℙ → StronglyMeasurable[mΩ] G → MemLp G 2 ℙ →
      StronglyMeasurable[𝒢] (fun ω ↦ gFull (x ω) (G ω)) ∧ MemLp (fun ω ↦ gFull (x ω) (G ω)) 2 ℙ)
    (hInit_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ α) {T : ℕ}
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ gFull (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k : Fin (K + 1), Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    (lyapunovVal ℙ f fStar c H
        (efvflParam H x₀ η initComp gTilde stepComp T)
        (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
      (1 - η * μ) ^ T * lyapunovVal ℙ f fStar c H
            (efvflParam H x₀ η initComp gTilde stepComp 0)
            (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
        (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * (η * σ ^ 2 / (2 * (B : ℝ) * μ))) ∧
      (lyapunovVal ℙ f fStar c H
        (efvflParam H x₀ η initComp gTilde stepComp T)
        (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
      (1 - η * μ) ^ T * lyapunovVal ℙ f fStar c H
            (efvflParam H x₀ η initComp gTilde stepComp 0)
            (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
        σ ^ 2 / (2 * (B : ℝ) * μ)) := by
  have htraj := efvflTraj_stronglyMeasurable_and_memLp hH x₀ η initComp gTilde stepComp
    hInit_meas hInit hStep_unb hStep_meas hStep_comp
  let V : ℕ → ℝ := fun t ↦ lyapunovVal ℙ f fStar c H
    (efvflParam H x₀ η initComp gTilde stepComp t)
    (efvflSurrogate H x₀ η initComp gTilde stepComp t)
  let δ : ℝ := (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * (η ^ 2 * σ ^ 2 / (2 * (B : ℝ)))
  have hL_nonneg : 0 ≤ L := hf.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  have hδ_nonneg : 0 ≤ δ := by dsimp only [δ]; positivity
  have hμ_pos : 0 < μ := hpl.pos
  have hq0 : 0 ≤ 1 - η * μ := sub_nonneg.mpr hημ
  have hq1 : 1 - η * μ < 1 := by linarith [mul_pos hη hμ_pos]
  have hstep : ∀ t < T, V (t + 1) ≤ (1 - η * μ) * V t + δ := by
    intro t ht; have hle : t ≤ T := Nat.le_of_lt ht
    rcases htraj t hle with ⟨hxt_sm, hxt_mem, hGt_sm, hGt_mem⟩
    rcases hgFull_reg
      (stronglyMeasurable_efvflParam_sigma H x₀ η initComp gTilde stepComp le_rfl)
      (stronglyMeasurable_efvflSurrogate_sigma H x₀ η initComp gTilde stepComp le_rfl)
      hxt_sm hxt_mem hGt_sm hGt_mem with ⟨hgFull_sm, hgFull_mem⟩
    exact lyapunov_recursive_bound hf hpl hH hα hε hη.le hc hpsi2 hpsi3 x₀ initComp gTilde stepComp
      gFull hoffset (fun s hs ↦ (htraj s (hs.trans hle)).1)
      (fun s hs ↦ (htraj s (hs.trans hle)).2.2.1) hxt_mem hGt_mem hgFull_sm hgFull_mem
      (hStep_unb t ht) (hStep_var t ht) (hStep_meas t ht) (hStep_comp t ht)
  have hunroll := (geom_recursion_unroll hq0 hq1 hδ_nonneg hstep).2
  have hδ_div : δ / (1 - (1 - η * μ)) =
      (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * (η * σ ^ 2 / (2 * (B : ℝ) * μ)) := by
    dsimp only [δ]; rw [show 1 - (1 - η * μ) = η * μ by ring]; field_simp [hη.ne', hμ_pos.ne']
  rw [hδ_div] at hunroll
  refine ⟨hunroll, hunroll.trans ?_⟩
  have hid : η * ((L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * η - 1) =
      2 * psi2PL α ε η H_bound L c := by simp only [psi2PL_apply]; ring
  have hfactor : (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * η ≤ 1 := by nlinarith
  have hvar_nonneg : 0 ≤ σ ^ 2 / (2 * (B : ℝ) * μ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hfactor hvar_nonneg
  have heq : (L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * (η * σ ^ 2 / (2 * (B : ℝ) * μ)) =
      ((L + 2 * c * H_bound ^ 2 * (1 - α) * (1 + ε⁻¹)) * η) * (σ ^ 2 / (2 * (B : ℝ) * μ)) := by
    ring
  linarith

end LyapunovBounds

/-! ### Repaired Polyak-Łojasiewicz linear convergence theorems -/

section RepairedPLConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {K N : ℕ} {d E : Fin (K + 1) → ℕ}

private lemma pl_weight_feasible {α ε η μ M_off H_bound L : ℝ}
    (hL : 0 < L) (hM : 0 < M_off) (hHb : 0 < H_bound)
    (hα : α ∈ Set.Ioc 0 1) (hε : 0 < ε) (hη : 0 < η) (hθ : η * μ < thetaPL α ε)
    (hquad : η ^ 2 * L ^ 2 * (betaPL α ε * M_off * H_bound ^ 4 - μ / L) +
      η * L * (thetaPL α ε + μ / L) ≤ thetaPL α ε) :
    0 < plLyapunovWeight α ε η μ M_off H_bound L ∧ η * μ ≤ 1 ∧
      psi2PL α ε η H_bound L (plLyapunovWeight α ε η μ M_off H_bound L) ≤ 0 ∧
      psi3PL α ε η μ M_off H_bound L (plLyapunovWeight α ε η μ M_off H_bound L) ≤ 0 := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hθ_le_one : thetaPL α ε ≤ 1 := by
    rw [thetaPL_apply]; linarith [show 0 ≤ (1 - α) * (1 + ε) by positivity]
  have hημ : η * μ ≤ 1 := (hθ.trans_le hθ_le_one).le
  have hdiff_pos : 0 < thetaPL α ε - η * μ := sub_pos.mpr hθ
  have hc_pos : 0 < plLyapunovWeight α ε η μ M_off H_bound L := by
    rw [plLyapunovWeight_apply]; positivity
  have hden_ne : thetaPL α ε - η * μ ≠ 0 := hdiff_pos.ne'
  have hpsi3 : psi3PL α ε η μ M_off H_bound L (plLyapunovWeight α ε η μ M_off H_bound L) = 0 := by
    rw [psi3PL_apply, plLyapunovWeight_apply, thetaPL_apply]
    have hden_ne' : 1 - (1 - α) * (1 + ε) - η * μ ≠ 0 := by simpa [thetaPL_apply] using hden_ne
    field_simp [hden_ne']; ring
  have hquad_rearr :
      η ^ 2 * L ^ 2 * betaPL α ε * M_off * H_bound ^ 4 ≤ (1 - η * L) * (thetaPL α ε - η * μ) := by
    have hid : (1 - η * L) * (thetaPL α ε - η * μ) -
          η ^ 2 * L ^ 2 * betaPL α ε * M_off * H_bound ^ 4 =
        thetaPL α ε - (η ^ 2 * L ^ 2 * (betaPL α ε * M_off * H_bound ^ 4 - μ / L) +
          η * L * (thetaPL α ε + μ / L)) := by field_simp [hL.ne']; ring
    linarith
  have hpsi2 : psi2PL α ε η H_bound L (plLyapunovWeight α ε η μ M_off H_bound L) ≤ 0 := by
    have hmul_id : 2 * (thetaPL α ε - η * μ) *
          psi2PL α ε η H_bound L (plLyapunovWeight α ε η μ M_off H_bound L) =
        η * (η ^ 2 * L ^ 2 * betaPL α ε * M_off * H_bound ^ 4 -
          (1 - η * L) * (thetaPL α ε - η * μ)) := by
      rw [psi2PL_apply, plLyapunovWeight_apply, betaPL_apply]; field_simp [hden_ne]
    have hrhs_nonpos := mul_nonpos_of_nonneg_of_nonpos hη.le
      (show η ^ 2 * L ^ 2 * betaPL α ε * M_off * H_bound ^ 4 -
        (1 - η * L) * (thetaPL α ε - η * μ) ≤ 0 by linarith)
    nlinarith
  exact ⟨hc_pos, hημ, hpsi2, hpsi3.le⟩

private lemma optEpsPL_quad_of_repaired_stepsize {α η μ M_off H_bound L : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M_off) (hα : α ∈ Set.Ioc 0 1) (hημ : η * μ < α ^ 2)
    (hstep : η ^ 2 * L ^ 2 * (betaStarPL α * M_off * H_bound ^ 4 - μ / L) +
      η * (μ + α ^ 2 * L) ≤ α ^ 2) :
    η * μ < thetaPL α (optEpsPL α) ∧
      η ^ 2 * L ^ 2 * (betaPL α (optEpsPL α) * M_off * H_bound ^ 4 - μ / L) +
        η * L * (thetaPL α (optEpsPL α) + μ / L) ≤ thetaPL α (optEpsPL α) := by
  have hθ_ge : α ^ 2 ≤ thetaPL α (optEpsPL α) := sq_le_thetaPL_optEpsPL hα
  have hθ_gt : η * μ < thetaPL α (optEpsPL α) := hημ.trans_le hθ_ge
  have hβ_nonneg : 0 ≤ betaStarPL α := betaStarPL_nonneg hα
  have hB_nonneg : 0 ≤ η ^ 2 * L ^ 2 * betaStarPL α * M_off * H_bound ^ 4 := by positivity
  have hid1 : (1 - η * L) * (α ^ 2 - η * μ) - η ^ 2 * L ^ 2 * betaStarPL α * M_off * H_bound ^ 4 =
      α ^ 2 - (η ^ 2 * L ^ 2 * (betaStarPL α * M_off * H_bound ^ 4 - μ / L) +
        η * (μ + α ^ 2 * L)) := by field_simp [hL.ne']; ring
  have hprod_ge : η ^ 2 * L ^ 2 * betaStarPL α * M_off * H_bound ^ 4 ≤
      (1 - η * L) * (α ^ 2 - η * μ) := by linarith
  have hdiff_pos : 0 < α ^ 2 - η * μ := sub_pos.mpr hημ
  have h1ηL : 0 ≤ 1 - η * L := by nlinarith
  have hmono := mul_le_mul_of_nonneg_left
    (show α ^ 2 - η * μ ≤ thetaPL α (optEpsPL α) - η * μ by linarith) h1ηL
  have hid2 : (1 - η * L) * (thetaPL α (optEpsPL α) - η * μ) -
        η ^ 2 * L ^ 2 * betaPL α (optEpsPL α) * M_off * H_bound ^ 4 =
      thetaPL α (optEpsPL α) -
        (η ^ 2 * L ^ 2 * (betaPL α (optEpsPL α) * M_off * H_bound ^ 4 - μ / L) +
          η * L * (thetaPL α (optEpsPL α) + μ / L)) := by field_simp [hL.ne']; ring
  rw [betaStarPL_apply] at hprod_ge
  exact ⟨hθ_gt, by linarith⟩

/-- Repaired Polyak-Łojasiewicz linear convergence for public-label EF-VFL under the exact
$\varepsilon$-parameterized quadratic stepsize condition: for $1 \le K$, $L > 0$,
$\alpha \in (0, 1]$, $\varepsilon > 0$, $\eta > 0$, $\eta \mu < \theta_\varepsilon(\alpha)$, and
$\eta^2 L^2 (\beta_\varepsilon(\alpha) K H_{\mathrm{bound}}^4 - \mu / L) + \eta L
(\theta_\varepsilon(\alpha) + \mu / L) \le \theta_\varepsilon(\alpha)$, the explicit positive
Lyapunov weight `plLyapunovWeight α ε η μ (K : ℝ) H_bound L` satisfies
$V_T \le (1 - \eta \mu)^T V_0 + \frac{\sigma^2}{2 B \mu}$. -/
theorem efvfl_pl_convergence_of_eps {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L μ fStar H_bound α ε η σ : ℝ} {B : ℕ}
    (hK : 1 ≤ K) (hL : 0 < L) (hα : α ∈ Set.Ioc 0 1) (hε : 0 < ε)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hη : 0 < η) (hθ : η * μ < thetaPL α ε)
    (hquad : η ^ 2 * L ^ 2 * (betaPL α ε * (K : ℝ) * H_bound ^ 4 - μ / L) +
      η * L * (thetaPL α ε + μ / L) ≤ thetaPL α ε)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ α) {T : ℕ}
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k : Fin (K + 1), Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    0 < plLyapunovWeight α ε η μ (K : ℝ) H_bound L ∧
      lyapunovVal ℙ f fStar (plLyapunovWeight α ε η μ (K : ℝ) H_bound L) H
          (efvflParam H x₀ η initComp gTilde stepComp T)
          (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
        (1 - η * μ) ^ T * lyapunovVal ℙ f fStar (plLyapunovWeight α ε η μ (K : ℝ) H_bound L) H
              (efvflParam H x₀ η initComp gTilde stepComp 0)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
          σ ^ 2 / (2 * (B : ℝ) * μ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  rcases pl_weight_feasible hL hK_pos (hH 0).pos hα hε hη hθ hquad with ⟨hc_pos, hημ, hpsi2, hpsi3⟩
  refine ⟨hc_pos, (lyapunov_unrolled_bound hf hpl hH hα.2 hε hη hημ hc_pos.le hpsi2 hpsi3
    x₀ initComp gTilde stepComp (surrogateGrad H DH grad_Φ) (fun x G ↦ ?_)
    (fun hx_g hG_g hx_m hx_lp hG_m hG_lp ↦
      ⟨stronglyMeasurable_surrogateGrad_comp hΦ hH hx_g hG_g,
        memLp_surrogateGrad_comp hΦ hH hx_m hx_lp hG_m hG_lp⟩)
    hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp).2⟩
  rw [grad_eq_exactGrad_of_comp hf hΦ hH hf_eq x]
  exact surrogate_offset_bound hΦ hH x G

/-- Repaired closed-form Polyak-Łojasiewicz linear convergence for public-label EF-VFL: under
$1 \le K$, $L > 0$, $\alpha \in (0, 1]$, $\eta > 0$, $\eta \mu < \alpha^2$, and the repaired
stepsize bound $\eta^2 L^2 (\beta^\star(\alpha) K H_{\mathrm{bound}}^4 - \mu / L) +
\eta (\mu + \alpha^2 L) \le \alpha^2$, the explicit positive weight
`plLyapunovWeight α (optEpsPL α) η μ (K : ℝ) H_bound L` yields linear convergence
$V_T \le (1 - \eta \mu)^T V_0 + \frac{\sigma^2}{2 B \mu}$. -/
theorem efvfl_pl_convergence {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L μ fStar H_bound α η σ : ℝ} {B : ℕ} (hK : 1 ≤ K) (hL : 0 < L) (hα : α ∈ Set.Ioc 0 1)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hη : 0 < η) (hημ : η * μ < α ^ 2)
    (hstep : η ^ 2 * L ^ 2 * (betaStarPL α * (K : ℝ) * H_bound ^ 4 - μ / L) +
      η * (μ + α ^ 2 * L) ≤ α ^ 2)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ α) {T : ℕ}
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k : Fin (K + 1), Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    0 < plLyapunovWeight α (optEpsPL α) η μ (K : ℝ) H_bound L ∧
      lyapunovVal ℙ f fStar (plLyapunovWeight α (optEpsPL α) η μ (K : ℝ) H_bound L) H
          (efvflParam H x₀ η initComp gTilde stepComp T)
          (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
        (1 - η * μ) ^ T *
            lyapunovVal ℙ f fStar (plLyapunovWeight α (optEpsPL α) η μ (K : ℝ) H_bound L) H
              (efvflParam H x₀ η initComp gTilde stepComp 0)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
          σ ^ 2 / (2 * (B : ℝ) * μ) := by
  rcases optEpsPL_quad_of_repaired_stepsize hL (Nat.cast_nonneg K) hα hημ hstep with ⟨hθ, hquad⟩
  exact efvfl_pl_convergence_of_eps hK hL hα (optEpsPL_pos hα) hf hΦ hH hf_eq hpl hη hθ hquad
    x₀ initComp gTilde stepComp hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp

/-- Non-vacuity of the repaired Polyak-Łojasiewicz stepsize regime: for every $K \in \mathbb{N}$,
$L > 0$, $\mu > 0$, $H_{\mathrm{bound}} \in \mathbb{R}$, and $\alpha \in (0, 1]$, there exists an
open interval $(0, \eta_{\max})$ with $\eta_{\max} > 0$ on which every stepsize $\eta$ satisfies all
stepsize hypotheses of `efvfl_pl_convergence`. -/
theorem efvfl_pl_stepsize_nonempty (K : ℕ) {L μ H_bound α : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hα : α ∈ Set.Ioc 0 1) :
    ∃ η_max > 0, ∀ η ∈ Set.Ioo 0 η_max,
      η * μ < α ^ 2 ∧
        η ^ 2 * L ^ 2 * (betaStarPL α * (K : ℝ) * H_bound ^ 4 - μ / L) +
          η * (μ + α ^ 2 * L) ≤ α ^ 2 := by
  have hα_sq : 0 < α ^ 2 := sq_pos_of_pos hα.1
  let A : ℝ := max 0 (L ^ 2 * (betaStarPL α * (K : ℝ) * H_bound ^ 4 - μ / L))
  let B₁ : ℝ := μ + α ^ 2 * L
  have hA_nonneg : 0 ≤ A := le_max_left _ _
  have hA1_pos : 0 < 2 * (A + 1) := by linarith
  have hB1_pos : 0 < 2 * B₁ := by dsimp only [B₁]; positivity
  have hμ2_pos : 0 < 2 * μ := by positivity
  let η_max : ℝ :=
    min 1 (min (α ^ 2 / (2 * μ)) (min (α ^ 2 / (2 * B₁)) (α ^ 2 / (2 * (A + 1)))))
  refine ⟨η_max, lt_min zero_lt_one (lt_min (div_pos hα_sq hμ2_pos)
    (lt_min (div_pos hα_sq hB1_pos) (div_pos hα_sq hA1_pos))), fun η ⟨hη0, hη_lt⟩ ↦ ?_⟩
  have hη1 : η < 1 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_r1 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hη_μ : η < α ^ 2 / (2 * μ) := lt_of_lt_of_le hη_r1 (min_le_left _ _)
  have hη_r2 := lt_of_lt_of_le hη_r1 (min_le_right _ _)
  have hη_B1 : η < α ^ 2 / (2 * B₁) := lt_of_lt_of_le hη_r2 (min_le_left _ _)
  have hη_A1 : η < α ^ 2 / (2 * (A + 1)) := lt_of_lt_of_le hη_r2 (min_le_right _ _)
  have h1 : η * μ < α ^ 2 := by linarith [(lt_div_iff₀ hμ2_pos).mp hη_μ]
  have hterm1 : η ^ 2 * L ^ 2 * (betaStarPL α * (K : ℝ) * H_bound ^ 4 - μ / L) ≤ α ^ 2 / 2 := by
    have hqA : L ^ 2 * (betaStarPL α * (K : ℝ) * H_bound ^ 4 - μ / L) ≤ A := le_max_right _ _
    have hle1 : η ^ 2 * (L ^ 2 * (betaStarPL α * (K : ℝ) * H_bound ^ 4 - μ / L)) ≤ η ^ 2 * A :=
      mul_le_mul_of_nonneg_left hqA (sq_nonneg η)
    have hη_sq : η ^ 2 ≤ η := by nlinarith
    have hle2 : η ^ 2 * A ≤ η * (A + 1) := by
      linarith [mul_le_mul_of_nonneg_right hη_sq hA_nonneg]
    linarith [(lt_div_iff₀ hA1_pos).mp hη_A1]
  have hterm2 : η * B₁ ≤ α ^ 2 / 2 := by linarith [(lt_div_iff₀ hB1_pos).mp hη_B1]
  exact ⟨h1, by dsimp only [B₁] at hterm2; linarith⟩

/-- Repaired closed-form Polyak-Łojasiewicz linear convergence for private-label EF-VFL
(`privateSurrogateGrad`), replacing the offset factor $K$ by $K + 1$ and valid for all
$K \in \mathbb{N}$. -/
theorem efvfl_private_pl_convergence {ℙ : Measure[mΩ] Ω} [IsProbabilityMeasure ℙ]
    {f : ParamSpace K d → ℝ} {grad_f : ParamSpace K d → ParamSpace K d}
    {Φ : JointEmbed K N E → ℝ} {grad_Φ : JointEmbed K N E → JointEmbed K N E}
    {H : ∀ k : Fin (K + 1), ParamBlock (d k) → BlockEmbed N (E k)}
    {DH : ∀ k : Fin (K + 1), ParamBlock (d k) → (ParamBlock (d k) →L[ℝ] BlockEmbed N (E k))}
    {L μ fStar H_bound α η σ : ℝ} {B : ℕ} (hL : 0 < L) (hα : α ∈ Set.Ioc 0 1)
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hΦ : TauCeti.HasLipschitzGrad L Φ grad_Φ)
    (hH : ∀ k : Fin (K + 1), HasBoundedTensorDeriv (H k) (DH k) H_bound)
    (hf_eq : f = fun z ↦ Φ (jointMap H z)) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad_f)
    (hη : 0 < η) (hημ : η * μ < α ^ 2)
    (hstep : η ^ 2 * L ^ 2 * (betaStarPL α * ((K + 1 : ℕ) : ℝ) * H_bound ^ 4 - μ / L) +
      η * (μ + α ^ 2 * L) ≤ α ^ 2)
    (x₀ : ParamSpace K d)
    (initComp : ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (gTilde : ℕ → Ω → ParamSpace K d → JointEmbed K N E → ParamSpace K d)
    (stepComp : ℕ → ∀ k : Fin (K + 1), Ω → BlockEmbed N (E k) → BlockEmbed N (E k))
    (hInit_meas : ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k))))
    (hInit : ∀ k : Fin (K + 1), Optimization.IsContractiveCompressor (initComp k) ℙ α) {T : ℕ}
    (hStep_unb : ∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)))
    (hStep_var : ∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
      (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
      (fun ω ↦ privateSurrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
        (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B)
    (hStep_meas : ∀ t < T, ∀ k : Fin (K + 1), StronglyMeasurable[mΩ] (fun ω ↦
      stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
        efvflSurrogate H x₀ η initComp gTilde stepComp t ω k)))
    (hStep_comp : ∀ t < T, ∀ k : Fin (K + 1), Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) :
    0 < plLyapunovWeight α (optEpsPL α) η μ ((K + 1 : ℕ) : ℝ) H_bound L ∧
      lyapunovVal ℙ f fStar
          (plLyapunovWeight α (optEpsPL α) η μ ((K + 1 : ℕ) : ℝ) H_bound L) H
          (efvflParam H x₀ η initComp gTilde stepComp T)
          (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
        (1 - η * μ) ^ T *
            lyapunovVal ℙ f fStar
              (plLyapunovWeight α (optEpsPL α) η μ ((K + 1 : ℕ) : ℝ) H_bound L) H
              (efvflParam H x₀ η initComp gTilde stepComp 0)
              (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
          σ ^ 2 / (2 * (B : ℝ) * μ) := by
  have hM_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  rcases optEpsPL_quad_of_repaired_stepsize hL hM_pos.le hα hημ hstep with ⟨hθ, hquad⟩
  rcases pl_weight_feasible hL hM_pos (hH 0).pos hα (optEpsPL_pos hα) hη hθ hquad with
    ⟨hc_pos, hημ_one, hpsi2, hpsi3⟩
  refine ⟨hc_pos, (lyapunov_unrolled_bound hf hpl hH hα.2 (optEpsPL_pos hα) hη hημ_one hc_pos.le
    hpsi2 hpsi3 x₀ initComp gTilde stepComp (privateSurrogateGrad H DH grad_Φ) (fun x G ↦ ?_)
    (fun hx_g hG_g hx_m hx_lp hG_m hG_lp ↦
      ⟨stronglyMeasurable_privateSurrogateGrad_comp hΦ hH hx_g hG_g,
        memLp_privateSurrogateGrad_comp hΦ hH hx_m hx_lp hG_m hG_lp⟩)
    hInit_meas hInit hStep_unb hStep_var hStep_meas hStep_comp).2⟩
  rw [grad_eq_exactGrad_of_comp hf hΦ hH hf_eq x]
  exact private_surrogate_offset_bound hΦ hH x G

end RepairedPLConvergence

/-! ### Genuine-carrier counterexample to the unamended Polyak-Łojasiewicz stepsize bound -/

section SourceCounterexample

private abbrev ceD : Fin 3 → ℕ := fun _ ↦ 1
private abbrev ceEClient : Fin 2 → ℕ := fun _ ↦ 2
private abbrev ceE : Fin 3 → ℕ := Fin.cons (α := fun _ ↦ ℕ) (ceD 0) ceEClient

private abbrev idx00 : Fin (ceE 0) := (0 : Fin 1)
private abbrev idx10 : Fin (ceE 1) := (0 : Fin 2)
private abbrev idx11 : Fin (ceE 1) := (1 : Fin 2)
private abbrev idx20 : Fin (ceE 2) := (0 : Fin 2)
private abbrev idx21 : Fin (ceE 2) := (1 : Fin 2)

@[simp]
private lemma fin_cons_two {α : Fin 3 → Sort*} (x₀ : α 0) (f : ∀ j : Fin 2, α j.succ) :
    Fin.cons x₀ f 2 = f 1 := Fin.cons_succ x₀ f 1

private def ceClientMap (j : Fin 2) (_ : Fin 1) (x : ParamBlock 1) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun m : Fin 2 ↦ if m = 0 then x 0 else if j = 0 then 20 * x 0 else 0

private abbrev ceSampleMaps :
    ∀ k : Fin 3, Fin 1 → ParamBlock (ceD k) → EuclideanSpace ℝ (Fin (ceE k)) :=
  withServerId (d := ceD) ceClientMap

@[simp]
private lemma ceSampleMaps_one (x : ParamBlock 1) :
    withServerId (d := ceD) ceClientMap 1 0 x = ceClientMap 0 0 x :=
  congr_fun₂ (withServerId_succ (d := ceD) ceClientMap 0) 0 x

@[simp]
private lemma ceSampleMaps_two (x : ParamBlock 1) :
    withServerId (d := ceD) ceClientMap 2 0 x = ceClientMap 1 0 x :=
  congr_fun₂ (withServerId_succ (d := ceD) ceClientMap 1) 0 x

private abbrev ceBlockMaps : ∀ k : Fin 3, ParamBlock (ceD k) → BlockEmbed 1 (ceE k) :=
  blockMap ceSampleMaps

private lemma ceBlockMaps_zero_val (x : ParamBlock 1) :
    (ceBlockMaps 0 x : BlockEmbed 1 1) = WithLp.toLp 2 fun _ ↦ x 0 := by
  let lhs : BlockEmbed 1 1 := ceBlockMaps 0 x
  change lhs = WithLp.toLp 2 fun _ ↦ x 0
  ext ⟨i, m⟩; rw [Subsingleton.elim i 0, Subsingleton.elim m 0]
  change ceBlockMaps 0 x (0, idx00) = x 0; simp

private lemma ceBlockMaps_one_val (x : ParamBlock 1) :
    (ceBlockMaps 1 x : BlockEmbed 1 2) =
      WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then x 0 else 20 * x 0 := by
  ext ⟨i, m⟩; rw [Subsingleton.elim i 0]; fin_cases m <;> simp [ceClientMap]

private lemma ceBlockMaps_two_val (x : ParamBlock 1) :
    (ceBlockMaps 2 x : BlockEmbed 1 2) =
      WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then x 0 else 0 := by
  ext ⟨i, m⟩; rw [Subsingleton.elim i 0]; fin_cases m <;> simp [ceClientMap]

private noncomputable def ceBlockVec0 : BlockEmbed 1 1 :=
  WithLp.toLp 2 fun _ : Fin 1 × Fin 1 ↦ (1 : ℝ)

private noncomputable def ceBlockVecClient (j : Fin 2) : BlockEmbed 1 2 :=
  WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else if j = 0 then 20 else 0

private noncomputable def ceBlockVec : ∀ k : Fin 3, BlockEmbed 1 (ceE k) :=
  Fin.cons (α := fun k ↦ BlockEmbed 1 (ceE k)) ceBlockVec0 ceBlockVecClient

private noncomputable def ceDerivCLM (k : Fin 3) :
    ParamBlock (ceD k) →L[ℝ] BlockEmbed 1 (ceE k) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight (ceBlockVec k)

private noncomputable def ceDH (k : Fin 3) (_x : ParamBlock (ceD k)) :
    ParamBlock (ceD k) →L[ℝ] BlockEmbed 1 (ceE k) := ceDerivCLM k

private lemma ceBlockMaps_eq_ceDerivCLM :
    ∀ (k : Fin 3) (x : ParamBlock (ceD k)), ceBlockMaps k x = ceDerivCLM k x := by
  refine Fin.cases ?_ (fun j x ↦ ?_)
  · intro x
    let lhs : BlockEmbed 1 1 := ceBlockMaps 0 x
    let rhs : BlockEmbed 1 1 := x 0 • ceBlockVec0
    change lhs = rhs
    have hlhs : lhs = WithLp.toLp 2 fun _ ↦ x 0 := ceBlockMaps_zero_val x
    rw [hlhs]; dsimp only [rhs]; ext ⟨i, m⟩; simp [ceBlockVec0]
  · fin_cases j
    · change (ceBlockMaps 1 x : BlockEmbed 1 2) = x 0 • ceBlockVecClient 0
      rw [ceBlockMaps_one_val]; ext ⟨i, m⟩; fin_cases m <;> simp [ceBlockVecClient]; ring
    · change (ceBlockMaps 2 x : BlockEmbed 1 2) = x 0 • ceBlockVecClient 1
      rw [ceBlockMaps_two_val]; ext ⟨i, m⟩; fin_cases m <;> simp [ceBlockVecClient]

private lemma ceHasBoundedTensorDeriv :
    ∀ k : Fin 3, HasBoundedTensorDeriv (ceBlockMaps k) (ceDH k) 21 := by
  intro k; rw [hasBoundedTensorDeriv_iff]
  refine ⟨by norm_num, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [show ceBlockMaps k = ⇑(ceDerivCLM k) from funext (ceBlockMaps_eq_ceDerivCLM k)]
    exact (ceDerivCLM k).hasFDerivAt
  · have hsq : tensorFrobNorm (ceDerivCLM k) ^ 2 ≤ 21 ^ 2 := by
      rw [tensorFrobNorm_sq_eq_sum_norm_sq, Fin.sum_univ_one]
      have h1 : ceDerivCLM k (EuclideanSpace.single 0 1) = ceBlockVec k := by
        simp [ceDerivCLM, EuclideanSpace.single]
      rw [h1]; clear h1
      fin_cases k
      · change ‖ceBlockVec0‖ ^ 2 ≤ 21 ^ 2
        rw [EuclideanSpace.real_norm_sq_eq]; simp [ceBlockVec0]
      · change ‖ceBlockVecClient 0‖ ^ 2 ≤ 21 ^ 2
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one,
          Fin.sum_univ_two]
        simp [ceBlockVecClient]; norm_num
      · change ‖ceBlockVecClient 1‖ ^ 2 ≤ 21 ^ 2
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one,
          Fin.sum_univ_two]
        simp [ceBlockVecClient]
    have hnn : 0 ≤ tensorFrobNorm (ceDerivCLM k) := tensorFrobNorm_nonneg (ceDerivCLM k)
    change tensorFrobNorm (ceDerivCLM k) ≤ 21; nlinarith

private noncomputable def cePhiLoss (_ : Fin 1) (z : SampleEmbed 2 ceE) : ℝ :=
  (1 / 2 : ℝ) * ((z 0 idx00) ^ 2 + (z 1 idx10) ^ 2 + (z 2 idx20) ^ 2 + z 1 idx11 * z 2 idx21)

private noncomputable abbrev ceObj : ParamSpace 2 ceD → ℝ := vflObj cePhiLoss ceSampleMaps
private noncomputable abbrev ceFusion : JointEmbed 2 1 ceE → ℝ := fusionObj cePhiLoss

private lemma ceObj_apply_eq (x : ParamSpace 2 ceD) : ceObj x = ‖x‖ ^ 2 / 2 := by
  have hnorm : ‖x‖ ^ 2 = (x 0 0) ^ 2 + (x 1 0) ^ 2 + (x 2 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one]
  rw [hnorm]
  simp only [vflObj_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, cePhiLoss,
    sampleMap_apply]
  have h00 : ceSampleMaps 0 0 (x 0) idx00 = x 0 0 := by simp
  have h10 : ceSampleMaps 1 0 (x 1) idx10 = x 1 0 := by simp [ceClientMap]
  have h20 : ceSampleMaps 2 0 (x 2) idx20 = x 2 0 := by simp [ceClientMap]
  have h21 : ceSampleMaps 2 0 (x 2) idx21 = 0 := by simp [ceClientMap]
  rw [h00, h10, h20, h21]; ring

private lemma ceObj_eq_half_norm_sq : ceObj = fun x : ParamSpace 2 ceD ↦ ‖x‖ ^ 2 / 2 :=
  funext ceObj_apply_eq

private lemma ceObj_hasLipschitzGrad : TauCeti.HasLipschitzGrad 2 ceObj id := by
  have h1 : TauCeti.HasLipschitzGrad 1 ceObj id := by
    rw [ceObj_eq_half_norm_sq]; exact TauCeti.hasLipschitzGrad_half_norm_sq
  exact h1.mono (by norm_num)

private lemma ceObj_isPL : TauCeti.IsPolyakLojasiewicz 1 0 ceObj id := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  rw [ceObj_apply_eq]; exact ⟨by positivity, by simp only [id_eq]; linarith⟩

private lemma ceObj_min_zero : IsMinOn ceObj Set.univ 0 ∧ ceObj 0 = 0 := by
  refine ⟨fun x _ ↦ ?_, by rw [ceObj_apply_eq]; simp⟩
  change ceObj 0 ≤ ceObj x
  rw [ceObj_apply_eq, ceObj_apply_eq]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]; positivity

private noncomputable def ceGradFusion (Z : JointEmbed 2 1 ceE) : JointEmbed 2 1 ceE :=
  WithLp.toLp 2 <| Fin.cons
    (WithLp.toLp 2 fun _ : Fin 1 × Fin 1 ↦ Z 0 (0, idx00))
    (fun j : Fin 2 ↦ WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦
      if j = 0 then if p.2 = 0 then Z 1 (0, idx10) else (1 / 2 : ℝ) * Z 2 (0, idx21)
      else if p.2 = 0 then Z 2 (0, idx20) else (1 / 2 : ℝ) * Z 1 (0, idx11))

private noncomputable def ceJointCoord (k : Fin 3) (p : Fin 1 × Fin (ceE k)) :
    JointEmbed 2 1 ceE →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 × Fin (ceE k) ↦ ℝ) p).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 3 ↦ BlockEmbed 1 (ceE j)) k)

private lemma ceFusion_hasLipschitzGrad : TauCeti.HasLipschitzGrad 2 ceFusion ceGradFusion := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun Z ↦ ?_, fun Z W ↦ ?_⟩
  · let c00 := ceJointCoord 0 (0, idx00)
    let c10 := ceJointCoord 1 (0, idx10)
    let c11 := ceJointCoord 1 (0, idx11)
    let c20 := ceJointCoord 2 (0, idx20)
    let c21 := ceJointCoord 2 (0, idx21)
    have hZ_eq : ceFusion = fun U : JointEmbed 2 1 ceE ↦
        (1 / 2 : ℝ) * ((c00 U) ^ 2 + (c10 U) ^ 2 + (c20 U) ^ 2 + c11 U * c21 U) := by
      funext U; simp [fusionObj_apply, cePhiLoss, c00, c10, c11, c20, c21, ceJointCoord]
    rw [hZ_eq]
    have hd := ((((c00.hasFDerivAt (x := Z)).pow 2).add ((c10.hasFDerivAt (x := Z)).pow 2)).add
      ((c20.hasFDerivAt (x := Z)).pow 2) |>.add
      ((c11.hasFDerivAt (x := Z)).mul (c21.hasFDerivAt (x := Z)))).const_mul (1 / 2 : ℝ)
    convert hd using 1
    ext V; rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    let g0 : BlockEmbed 1 1 := ceGradFusion Z 0
    let g1 : BlockEmbed 1 2 := ceGradFusion Z 1
    let g2 : BlockEmbed 1 2 := ceGradFusion Z 2
    let v0 : BlockEmbed 1 1 := V 0
    let v1 : BlockEmbed 1 2 := V 1
    let v2 : BlockEmbed 1 2 := V 2
    have hv0 : V 0 (0, idx00) = v0 (0, 0) := rfl
    have hv10 : V 1 (0, idx10) = v1 (0, 0) := rfl
    have hv11 : V 1 (0, idx11) = v1 (0, 1) := rfl
    have hv20 : V 2 (0, idx20) = v2 (0, 0) := rfl
    have hv21 : V 2 (0, idx21) = v2 (0, 1) := rfl
    change ⟪g0, v0⟫ + ⟪g1, v1⟫ + ⟪g2, v2⟫ = _
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [g0, g1, g2, ceGradFusion, c00, c10, c11, c20, c21, ceJointCoord,
      hv0, hv10, hv11, hv20, hv21]
    ring
  · have hsq : ‖ceGradFusion Z - ceGradFusion W‖ ^ 2 ≤ (2 * ‖Z - W‖) ^ 2 := by
      have hlhs : ‖ceGradFusion Z - ceGradFusion W‖ ^ 2 =
          (Z 0 (0, idx00) - W 0 (0, idx00)) ^ 2 +
            ((Z 1 (0, idx10) - W 1 (0, idx10)) ^ 2 +
              ((1 / 2 : ℝ) * (Z 2 (0, idx21) - W 2 (0, idx21))) ^ 2) +
            ((Z 2 (0, idx20) - W 2 (0, idx20)) ^ 2 +
              ((1 / 2 : ℝ) * (Z 1 (0, idx11) - W 1 (0, idx11))) ^ 2) := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        change (∑ p : Fin 1 × Fin 1, (ceGradFusion Z 0 p - ceGradFusion W 0 p) ^ 2) +
            (∑ p : Fin 1 × Fin 2, (ceGradFusion Z 1 p - ceGradFusion W 1 p) ^ 2) +
            (∑ p : Fin 1 × Fin 2, (ceGradFusion Z 2 p - ceGradFusion W 2 p) ^ 2) = _
        simp [ceGradFusion, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      have hrhs : ‖Z - W‖ ^ 2 =
          (Z 0 (0, idx00) - W 0 (0, idx00)) ^ 2 +
            ((Z 1 (0, idx10) - W 1 (0, idx10)) ^ 2 + (Z 1 (0, idx11) - W 1 (0, idx11)) ^ 2) +
            ((Z 2 (0, idx20) - W 2 (0, idx20)) ^ 2 + (Z 2 (0, idx21) - W 2 (0, idx21)) ^ 2) := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        change (∑ p : Fin 1 × Fin 1, (Z 0 p - W 0 p) ^ 2) +
            (∑ p : Fin 1 × Fin 2, (Z 1 p - W 1 p) ^ 2) +
            (∑ p : Fin 1 × Fin 2, (Z 2 p - W 2 p) ^ 2) = _
        simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]; rfl
      rw [hlhs, mul_pow 2 ‖Z - W‖, hrhs]
      nlinarith [sq_nonneg (Z 0 (0, idx00) - W 0 (0, idx00)),
        sq_nonneg (Z 1 (0, idx10) - W 1 (0, idx10)), sq_nonneg (Z 1 (0, idx11) - W 1 (0, idx11)),
        sq_nonneg (Z 2 (0, idx20) - W 2 (0, idx20)), sq_nonneg (Z 2 (0, idx21) - W 2 (0, idx21))]
    nlinarith [norm_nonneg (ceGradFusion Z - ceGradFusion W), norm_nonneg (Z - W)]

private noncomputable def ceRotComp (u : BlockEmbed 1 2) : BlockEmbed 1 2 :=
  WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦
    if p.2 = 0 then (16 * u (0, 0) - 12 * u (0, 1)) / 25 else (12 * u (0, 0) + 16 * u (0, 1)) / 25

private lemma ceRotComp_norm_sub_sq (u : BlockEmbed 1 2) :
    ‖ceRotComp u - u‖ ^ 2 = (1 - 16 / 25 : ℝ) * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [ceRotComp, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

private lemma ceRotComp_continuous : Continuous ceRotComp := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 × Fin 2 ↦ ℝ)).symm
  refine e.continuous.comp (continuous_pi fun p ↦ ?_)
  have hc0 : Continuous fun u : BlockEmbed 1 2 ↦ u (0, 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 × Fin 2 ↦ ℝ) (0, 0)).continuous
  have hc1 : Continuous fun u : BlockEmbed 1 2 ↦ u (0, 1) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 × Fin 2 ↦ ℝ) (0, 1)).continuous
  split_ifs <;> fun_prop

private noncomputable def ceDetComp : ∀ k : Fin 3, BlockEmbed 1 (ceE k) → BlockEmbed 1 (ceE k) :=
  Fin.cons (fun u ↦ (2 / 5 : ℝ) • u) (fun _ ↦ ceRotComp)

private lemma ceDetComp_contractive :
    ∀ k : Fin 3, Optimization.IsDetContractiveCompressor (ceDetComp k) (16 / 25 : ℝ) := by
  refine Fin.cases ?_ (fun _ ↦ ?_)
  · rw [Optimization.isDetContractiveCompressor_iff]; intro u
    change ‖(2 / 5 : ℝ) • u - u‖ ^ 2 ≤ (1 - 16 / 25 : ℝ) * ‖u‖ ^ 2
    have hsub : (2 / 5 : ℝ) • u - u = (-3 / 5 : ℝ) • u := by
      calc (2 / 5 : ℝ) • u - u = (2 / 5 : ℝ) • u - (1 : ℝ) • u := by rw [one_smul]
        _ = (-3 / 5 : ℝ) • u := by rw [← sub_smul]; norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs]; norm_num; linarith
  · rw [Optimization.isDetContractiveCompressor_iff]; exact fun u ↦ (ceRotComp_norm_sub_sq u).le

private lemma ceDetComp_continuous : ∀ k : Fin 3, Continuous (ceDetComp k) :=
  Fin.cases (continuous_id.const_smul (2 / 5 : ℝ)) (fun _ ↦ ceRotComp_continuous)

private noncomputable def ceInitComp (k : Fin 3) (_ : Unit) (u : BlockEmbed 1 (ceE k)) :
    BlockEmbed 1 (ceE k) := ceDetComp k u
private noncomputable def ceStepComp (_t : ℕ) (k : Fin 3) (_ : Unit) (u : BlockEmbed 1 (ceE k)) :
    BlockEmbed 1 (ceE k) := ceDetComp k u
private noncomputable def ceGTilde (_t : ℕ) (_ : Unit)
    (x : ParamSpace 2 ceD) (G : JointEmbed 2 1 ceE) : ParamSpace 2 ceD :=
  surrogateGrad ceBlockMaps ceDH ceGradFusion x G
private noncomputable def ceX0 : ParamSpace 2 ceD :=
  WithLp.toLp 2 fun k : Fin 3 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if k = 2 then (1 : ℝ) else 0

private lemma unit_measurableSpace_le (𝒢 : MeasurableSpace Unit) :
    𝒢 ≤ PUnit.instMeasurableSpace := fun _ _ ↦ trivial

private lemma integral_dirac_unit (g : Unit → ℝ) : ∫ ω, g ω ∂(Measure.dirac ()) = g () := by
  rw [show g = fun _ ↦ g () from funext fun ⟨⟩ ↦ rfl, integral_const]; simp

/-- Genuine-carrier counterexample to the unamended Polyak-Łojasiewicz convergence theorem of
`arXiv:2406.14420v3`: even on a canonical two-client split-network VFL objective with server
identity representation $h_{0,n}(x_0) = x_0$, global minimum $f^\star = \min_x f(x) = 0$,
$L = 2 > \mu = 1 > 0$, $H_{\mathrm{bound}} = 21$, $\alpha = 16 / 25 \in (0, 1]$, full-batch
deterministic updates ($\sigma = 0$, $B = 1$), and stepsize $\eta = 1 / 4 \in (0, 1 / L)$ strictly
satisfying the unamended inequality $\eta^2 L^2 (1 - \mu / L) + \eta \mu \le \alpha^2$, there is
no positive Lyapunov weight $c > 0$ for which
$V_T \le (1 - \eta \mu)^T V_0 + \frac{\sigma^2}{2 B \mu}$ holds at $T = 1$. -/
theorem not_efvfl_pl_unamended :
    ¬ (∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℙ : Measure[mΩ] Ω) [IsProbabilityMeasure ℙ]
        (K N B : ℕ) (d : Fin (K + 1) → ℕ) (E_client : Fin K → ℕ)
        (φ : Fin N → SampleEmbed K (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) → ℝ)
        (h_client : ∀ j : Fin K,
          Fin N → ParamBlock (d j.succ) → EuclideanSpace ℝ (Fin (E_client j)))
        (grad_f : ParamSpace K d → ParamSpace K d)
        (grad_Φ : JointEmbed K N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) →
          JointEmbed K N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client))
        (DH : ∀ k : Fin (K + 1), ParamBlock (d k) →
          (ParamBlock (d k) →L[ℝ] BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k)))
        (L μ fStar H_bound α η σ : ℝ) (x₀ : ParamSpace K d)
        (initComp : ∀ k : Fin (K + 1),
          Ω → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k) →
            BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k))
        (gTilde : ℕ → Ω → ParamSpace K d →
          JointEmbed K N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client) → ParamSpace K d)
        (stepComp : ℕ → ∀ k : Fin (K + 1),
          Ω → BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k) →
            BlockEmbed N (Fin.cons (α := fun _ ↦ ℕ) (d 0) E_client k)) (T : ℕ),
        let h := withServerId h_client; let H := blockMap h
        let f := vflObj φ h; let Φ := fusionObj φ
        1 ≤ K → 1 ≤ N → 1 ≤ B → 0 < L → μ ≤ L → 1 ≤ H_bound → α ∈ Set.Ioc 0 1 →
        0 < η → η < 1 / L → η ^ 2 * L ^ 2 * (1 - μ / L) + η * μ ≤ α ^ 2 →
        IsMinOn f Set.univ 0 → f 0 = fStar →
        TauCeti.HasLipschitzGrad L f grad_f → TauCeti.HasLipschitzGrad L Φ grad_Φ →
        (∀ k, HasBoundedTensorDeriv (H k) (DH k) H_bound) →
        TauCeti.IsPolyakLojasiewicz μ fStar f grad_f →
        (∀ k, StronglyMeasurable[mΩ] (fun ω ↦ initComp k ω (H k (x₀ k)))) →
        (∀ k, Optimization.IsContractiveCompressor (initComp k) ℙ α) →
        (∀ t < T, IsUnbiasedUpdate ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
          (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
          (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))) →
        (∀ t < T, HasBoundedUpdateVar ℙ (efvflSigma H x₀ η initComp gTilde stepComp t)
          (fun ω ↦ gTilde t ω (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω))
          (fun ω ↦ surrogateGrad H DH grad_Φ (efvflParam H x₀ η initComp gTilde stepComp t ω)
            (efvflSurrogate H x₀ η initComp gTilde stepComp t ω)) σ B) →
        (∀ t < T, ∀ k, StronglyMeasurable[mΩ] (fun ω ↦
          stepComp t k ω (H k (efvflParam H x₀ η initComp gTilde stepComp (t + 1) ω k) -
            efvflSurrogate H x₀ η initComp gTilde stepComp t ω k))) →
        (∀ t < T, ∀ k, Optimization.IsCondContractiveCompressor
          (efvflPostStepSigma H x₀ η initComp gTilde stepComp t) ℙ (stepComp t k) α) →
        ∃ c > 0, lyapunovVal ℙ f fStar c H
              (efvflParam H x₀ η initComp gTilde stepComp T)
              (efvflSurrogate H x₀ η initComp gTilde stepComp T) ≤
            (1 - η * μ) ^ T * lyapunovVal ℙ f fStar c H
                  (efvflParam H x₀ η initComp gTilde stepComp 0)
                  (efvflSurrogate H x₀ η initComp gTilde stepComp 0) +
              σ ^ 2 / (2 * (B : ℝ) * μ)) := by
  intro hclaim; let ℙ : Measure Unit := Measure.dirac ()
  rcases ceObj_min_zero with ⟨hmin, hf0⟩
  have hInit_meas : ∀ k : Fin 3,
      StronglyMeasurable (fun ω : Unit ↦ ceInitComp k ω (ceBlockMaps k (ceX0 k))) :=
    fun _ ↦ stronglyMeasurable_const
  have hInit_comp : ∀ k : Fin 3,
      Optimization.IsContractiveCompressor (ceInitComp k) ℙ (16 / 25 : ℝ) :=
    fun k ↦ (ceDetComp_contractive k).isContractiveCompressor ℙ
  have hStep_unb : ∀ t < 1, IsUnbiasedUpdate ℙ
      (efvflSigma ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t)
      (fun ω ↦ ceGTilde t ω
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω))
      (fun ω ↦ surrogateGrad ceBlockMaps ceDH ceGradFusion
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)) := by
    intro t _; let v0 := surrogateGrad ceBlockMaps ceDH ceGradFusion
      (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ())
      (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ())
    rw [isUnbiasedUpdate_iff]
    rw [show (fun ω : Unit ↦ ceGTilde t ω
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)) =
        fun _ ↦ v0 from funext fun ⟨⟩ ↦ rfl,
      show (fun ω : Unit ↦ surrogateGrad ceBlockMaps ceDH ceGradFusion
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)) =
        fun _ ↦ v0 from funext fun ⟨⟩ ↦ rfl]
    refine ⟨stronglyMeasurable_const, memLp_const v0, ?_⟩
    rw [condExp_const (μ := ℙ) (unit_measurableSpace_le _) v0]
  have hStep_var : ∀ t < 1, HasBoundedUpdateVar ℙ
      (efvflSigma ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t)
      (fun ω ↦ ceGTilde t ω
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω))
      (fun ω ↦ surrogateGrad ceBlockMaps ceDH ceGradFusion
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω))
      0 1 := by
    intro t _; rw [hasBoundedUpdateVar_iff]; refine ⟨le_rfl, le_rfl, ?_⟩
    have hzero : (fun ω : Unit ↦
        ‖ceGTilde t ω
            (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
            (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω) -
          surrogateGrad ceBlockMaps ceDH ceGradFusion
            (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)
            (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω)‖ ^
          2) = fun _ ↦ (0 : ℝ) := by ext ⟨⟩; simp [ceGTilde]
    rw [hzero, condExp_const (μ := ℙ) (unit_measurableSpace_le _) (0 : ℝ)]
    exact ae_of_all _ fun _ ↦ by norm_num
  have hStep_meas : ∀ t < 1, ∀ k : Fin 3, StronglyMeasurable (fun ω : Unit ↦
      ceStepComp t k ω (ceBlockMaps k
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp (t + 1) ω k) -
        efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω k)) := by
    intro t _ k
    rw [show (fun ω : Unit ↦ ceStepComp t k ω (ceBlockMaps k
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp (t + 1) ω k) -
        efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t ω k)) =
      fun _ ↦ ceDetComp k (ceBlockMaps k
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp (t + 1) () k) -
        efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t () k)
      from funext fun ⟨⟩ ↦ rfl]
    exact stronglyMeasurable_const
  have hStep_comp : ∀ t < 1, ∀ k : Fin 3, Optimization.IsCondContractiveCompressor
      (efvflPostStepSigma ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t)
      ℙ (ceStepComp t k) (16 / 25 : ℝ) := by
    intro t _ k
    let 𝒢' := efvflPostStepSigma ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp t
    refine Optimization.isCondContractiveCompressor_of_det (unit_measurableSpace_le 𝒢') ?_
      fun _ u ↦ (ceDetComp_contractive k).apply u
    rw [show Function.uncurry (ceStepComp t k) = ceDetComp k ∘ Prod.snd by ext ⟨_, u⟩; rfl]
    exact (ceDetComp_continuous k).stronglyMeasurable.comp_measurable
      (@measurable_snd Unit (BlockEmbed 1 (ceE k)) 𝒢' inferInstance)
  rcases hclaim Unit ℙ 2 1 1 ceD ceEClient cePhiLoss ceClientMap id ceGradFusion ceDH
    2 1 0 21 (16 / 25) (1 / 4) 0 ceX0 ceInitComp ceGTilde ceStepComp 1
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    hmin hf0 ceObj_hasLipschitzGrad ceFusion_hasLipschitzGrad ceHasBoundedTensorDeriv
    ceObj_isPL hInit_meas hInit_comp hStep_unb hStep_var hStep_meas hStep_comp with
    ⟨c, hc_pos, hV_le⟩
  let G0 := efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 0 ()
  let x1 := efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 1 ()
  let G1 := efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 1 ()
  have hV0 : lyapunovVal ℙ ceObj 0 c ceBlockMaps
      (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 0)
      (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 0) =
      ceObj ceX0 + c * totalDistortion ceBlockMaps ceX0 G0 := by
    rw [lyapunovVal_apply, integral_dirac_unit, integral_dirac_unit, efvflParam_zero]; ring
  have hV1 : lyapunovVal ℙ ceObj 0 c ceBlockMaps
      (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 1)
      (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 1) =
      ceObj x1 + c * totalDistortion ceBlockMaps x1 G1 := by
    rw [lyapunovVal_apply, integral_dirac_unit, integral_dirac_unit]; ring
  have hG0_apply (k : Fin 3) : G0 k = ceDetComp k (ceBlockMaps k (ceX0 k)) := by
    dsimp only [G0]; rw [efvflSurrogate_zero_apply]; rfl
  have hG0_0 : G0 0 (0, idx00) = 0 := by
    rw [hG0_apply 0]; let u0 : BlockEmbed 1 1 := ceBlockMaps 0 (ceX0 0)
    change ((2 / 5 : ℝ) • u0) (0, 0) = 0
    have hu0 : u0 = WithLp.toLp 2 fun _ ↦ ceX0 0 0 := ceBlockMaps_zero_val (ceX0 0)
    rw [hu0]; simp [ceX0]
  have hG0_10 : G0 1 (0, idx10) = 0 := by
    rw [hG0_apply 1]; change ceRotComp (ceBlockMaps 1 (ceX0 1)) (0, 0) = 0
    rw [ceBlockMaps_one_val]; simp [ceRotComp, ceX0]
  have hG0_11 : G0 1 (0, idx11) = 0 := by
    rw [hG0_apply 1]; change ceRotComp (ceBlockMaps 1 (ceX0 1)) (0, 1) = 0
    rw [ceBlockMaps_one_val]; simp [ceRotComp, ceX0]
  have hG0_20 : G0 2 (0, idx20) = 16 / 25 := by
    rw [hG0_apply 2]; change ceRotComp (ceBlockMaps 2 (ceX0 2)) (0, 0) = 16 / 25
    rw [ceBlockMaps_two_val]; simp [ceRotComp, ceX0]
  have hG0_21 : G0 2 (0, idx21) = 12 / 25 := by
    rw [hG0_apply 2]; change ceRotComp (ceBlockMaps 2 (ceX0 2)) (0, 1) = 12 / 25
    rw [ceBlockMaps_two_val]; simp [ceRotComp, ceX0]
  have hf_x0 : ceObj ceX0 = 1 / 2 := by
    rw [ceObj_apply_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [ceX0]
  have hD0 : totalDistortion ceBlockMaps ceX0 G0 = 9 / 25 := by
    rw [totalDistortion_apply, Fin.sum_univ_three]
    simp only [blockDistortion_apply, EuclideanSpace.real_norm_sq_eq]
    change (∑ p : Fin 1 × Fin 1, (G0 0 p - ceBlockMaps 0 (ceX0 0) p) ^ 2) +
        (∑ p : Fin 1 × Fin 2, (G0 1 p - ceBlockMaps 1 (ceX0 1) p) ^ 2) +
        (∑ p : Fin 1 × Fin 2, (G0 2 p - ceBlockMaps 2 (ceX0 2) p) ^ 2) = 9 / 25
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    change (G0 0 (0, idx00) - ceBlockMaps 0 (ceX0 0) (0, idx00)) ^ 2 +
        ((G0 1 (0, idx10) - ceBlockMaps 1 (ceX0 1) (0, idx10)) ^ 2 +
          (G0 1 (0, idx11) - ceBlockMaps 1 (ceX0 1) (0, idx11)) ^ 2) +
        ((G0 2 (0, idx20) - ceBlockMaps 2 (ceX0 2) (0, idx20)) ^ 2 +
          (G0 2 (0, idx21) - ceBlockMaps 2 (ceX0 2) (0, idx21)) ^ 2) = 9 / 25
    rw [hG0_0, hG0_10, hG0_11, hG0_20, hG0_21]; simp [ceClientMap, ceX0]; norm_num
  have hx1_1 : x1 1 0 = -6 / 5 := by
    have hstep : x1 1 0 = ceX0 1 0 - (1 / 4 : ℝ) *
        surrogateGrad ceBlockMaps ceDH ceGradFusion ceX0 G0 1 0 := by simp [x1, G0, ceGTilde]
    rw [hstep, surrogateGrad_apply_coord, Fin.sum_univ_one]
    have hdh1 : (ceDH 1 (ceX0 1) (EuclideanSpace.single 0 1) : BlockEmbed 1 2) =
        ceBlockVecClient 0 := by
      change (ceDerivCLM 1 (EuclideanSpace.single 0 1) : BlockEmbed 1 2) = ceBlockVecClient 0
      simp [ceDerivCLM, EuclideanSpace.single]; rfl
    change ceX0 1 0 - (1 / 4 : ℝ) *
        ∑ j : Fin 2, ceGradFusion (surrogateInput ceBlockMaps G0 ceX0 1) 1 (0, j) *
          (ceDH 1 (ceX0 1) (EuclideanSpace.single 0 1) : BlockEmbed 1 2) (0, j) = -6 / 5
    rw [hdh1, Fin.sum_univ_two]
    simp [ceGradFusion, ceClientMap, hG0_21, ceBlockVecClient, ceX0]; norm_num
  have hf_x1 : 18 / 25 ≤ ceObj x1 := by
    rw [ceObj_apply_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_one]; rw [hx1_1]; nlinarith [sq_nonneg (x1 0 0), sq_nonneg (x1 2 0)]
  have hD1 : 27 / 100 < totalDistortion ceBlockMaps x1 G1 := by
    have hge : blockDistortion ceBlockMaps x1 G1 1 ≤ totalDistortion ceBlockMaps x1 G1 := by
      rw [totalDistortion_apply]
      exact Finset.single_le_sum (fun k _ ↦ blockDistortion_nonneg ceBlockMaps x1 G1 k)
        (Finset.mem_univ 1)
    have hG0_1_zero : (G0 1 : BlockEmbed 1 2) = 0 := by
      ext ⟨i, j⟩; rw [Subsingleton.elim i 0]; fin_cases j
      · exact hG0_10
      · exact hG0_11
    let u1 : BlockEmbed 1 2 := ceBlockMaps 1 (x1 1)
    let g1 : BlockEmbed 1 2 := G1 1
    have hblk1 : blockDistortion ceBlockMaps x1 G1 1 = (9 / 25 : ℝ) * ‖u1‖ ^ 2 := by
      rw [blockDistortion_apply]
      have hg1 : g1 = ceRotComp u1 := by
        have hsucc : G1 1 = ef21Update (G0 1) (ceBlockMaps 1 (x1 1)) (ceStepComp 0 1 ()) := by
          dsimp only [G1, G0, x1]; rw [efvflSurrogate_succ_apply]
        change G1 1 = ceRotComp u1
        rw [hsucc, ef21Update_apply, hG0_1_zero, zero_add, sub_zero]; rfl
      change ‖g1 - u1‖ ^ 2 = (9 / 25 : ℝ) * ‖u1‖ ^ 2
      rw [hg1, ceRotComp_norm_sub_sq]; ring
    have hHx1_sq : ‖u1‖ ^ 2 = (-6 / 5 : ℝ) ^ 2 + (20 * (-6 / 5 : ℝ)) ^ 2 := by
      dsimp only [u1]; rw [ceBlockMaps_one_val, EuclideanSpace.real_norm_sq_eq]
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, hx1_1]
    linarith
  change lyapunovVal ℙ ceObj 0 c ceBlockMaps
      (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 1)
      (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 1) ≤
    (1 - (1 / 4 : ℝ) * 1) ^ 1 *
      lyapunovVal ℙ ceObj 0 c ceBlockMaps
        (efvflParam ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 0)
        (efvflSurrogate ceBlockMaps ceX0 (1 / 4 : ℝ) ceInitComp ceGTilde ceStepComp 0) +
      0 ^ 2 / (2 * ((1 : ℕ) : ℝ) * 1) at hV_le
  rw [hV0, hV1, hf_x0, hD0] at hV_le
  nlinarith

end SourceCounterexample

end Papers.arxiv_2406_14420
