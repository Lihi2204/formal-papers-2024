module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06369.ZeroSideTauberian

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Small-$s$ and Large-$s$ Laplace Expansions of the Andrade Relaxation Modulus

Formalizes Sections 4.1 and 4.2 (`\label{Section: Asymptotic}`, lines 682–835) of
González-Santander, Spada, Mainardi, and Apelblat (`arXiv:2408.06369v1`), covering the full
Laplace-domain expansions of the Andrade relaxation modulus $\tilde{G}_\alpha(s)$ and their
Abelian-Tauberian time-domain consequences:

1. **Small-$s$ expansions and large-time asymptotics of $G_\alpha(t)$ (Section 4.1)**:
   First- and second-order small-$s$ expansions of `andradeRelaxationLaplace`, derivation of
   $G_\alpha(t) \sim \mu \alpha (1 - \alpha) (t / \tau)^{\alpha - 2}$ (and
   $\frac{2}{9} \mu (t / \tau)^{-5/3}$ for $\alpha = 1/3$) for nonnegative integrable eventually
   antitone relaxation moduli, and the repaired second-order Gamma identity and discrepancy witness
   for `\label{G_a(t)_t->inf_general}`.
2. **Large-$s$ expansions and small-time asymptotics of $G_\alpha(t)$ (Section 4.2)**:
   Reciprocal-power rewriting and limit identities, first- and four-term large-$s$ expansions of
   `andradeRelaxationLaplace`, repaired zero-side Tauberian deduction of
   $G_\alpha(t) - \mu(1 - (t/\tau)^\alpha) = o(t^\alpha)$ from $\mathcal{L}[G_\alpha] =
   \tilde{G}_\alpha$ as $s \to +\infty$, Abelian matching with the small-time Volterra and
   power-sum expansions, and the repaired second-order Gamma denominator $\Gamma(2\alpha + 1)$
   versus `\label{G_a(t)_t->0_general}`.

## Main declarations

- `isBigO_andradeRelaxationLaplace_sub_first_full_nhdsGT`,
  `isBigO_andradeRelaxationLaplace_sub_first_nhdsGT`,
  `isLittleO_andradeRelaxationLaplace_sub_first_nhdsGT`,
  `isEquivalent_sub_andradeRelaxationLaplace_nhdsGT`,
  `isEquivalent_atTop_of_realLaplaceTransform_eq_andradeRelaxationLaplace`,
  `isEquivalent_atTop_one_third_of_realLaplaceTransform_eq`,
  `isBigO_andradeRelaxationLaplace_sub_second_nhdsGT`,
  `andradeSecondLargeTimeCoeff_eq`, `andradeSecondLargeTimeCoeff_ne_printed`: Section 4.1 small-$s$
  expansions and large-time asymptotics.
- `andradeRelaxationLaplace_eq_div_rpow_neg`, `tendsto_one_add_rpow_neg_div`,
  `isEquivalent_andradeDenom_atTop`,
  `isEquivalent_andradeRelaxationLaplace_div_one_add_atTop`,
  `isBigO_andradeRelaxationLaplace_sub_first_atTop`,
  `isLittleO_andradeRelaxationLaplace_sub_first_atTop`,
  `tendsto_zero_and_isLittleO_of_realLaplaceTransform_eq_andradeRelaxationLaplace`,
  `isBigO_andradeRelaxationLaplace_sub_second_atTop`,
  `isLittleO_andradeRelaxationLaplace_sub_three_term_atTop`,
  `isLittleO_realLaplaceTransform_of_andrade_small_time_second`,
  `andradeSecondSmallTimeCoeff_ne_printed`: Section 4.2 large-$s$ expansions and small-time
  asymptotics.

## Source correspondence

In `ANDRADE_ARXIV.tex` (`\label{Section: Asymptotic}`,
lines 682–835):
- `\label{G_a(s)}`, `\label{geom_series}`, `\label{Asympt_x->0}`, `\label{G(s)_s->0_(a)}`,
  `\label{G(s)_s->0_(b)}`, `\label{G_a(t)_asymp_(1)}`, `\label{G_a(t)_asymp}`,
  `\label{G_a(t)_t->inf_general}`, `\label{Asymp_G_t->inf}` (lines 682–748):
  `isBigO_one_div_one_add_sub_nhdsGT`, `one_div_one_add_sub_cubic_eq`,
  `isBigO_andradeRelaxationLaplace_sub_first_full_nhdsGT`,
  `isBigO_andradeRelaxationLaplace_sub_first_nhdsGT`,
  `isLittleO_andradeRelaxationLaplace_sub_first_nhdsGT`,
  `isEquivalent_sub_andradeRelaxationLaplace_nhdsGT`,
  `neg_gamma_add_one_div_gamma_sub_one`,
  `isEquivalent_atTop_of_realLaplaceTransform_eq_andradeRelaxationLaplace`,
  `isEquivalent_atTop_one_third_of_realLaplaceTransform_eq`,
  `isBigO_andradeRelaxationLaplace_sub_second_nhdsGT`,
  `isLittleO_andradeRelaxationLaplace_sub_second_nhdsGT`,
  `andradeSecondLargeTimeCoeff_eq`, `andradeSecondLargeTimeCoeff_ne_printed`
- `\label{G_a(t)_2}`, `\label{limit_formula}`, `\label{Asymp_formula}`, `\label{G(s)_s->inf_(b)}`,
  `\label{geom_1/z}`, `\label{G(s)_s->inf_(c)}`, `\label{G_a(t)_inv}`, `\label{G_a(t)_t->0}`,
  `\label{G_a(t)_t->0_general}`, `\label{Asymp_G_t->0}` (lines 760–835):
  `andradeRelaxationLaplace_eq_div_rpow_neg`, `one_add_rpow_neg_div_eq`,
  `tendsto_one_add_rpow_neg_div`, `isEquivalent_andradeDenom_atTop`,
  `isEquivalent_andradeRelaxationLaplace_div_one_add_atTop`,
  `isBigO_one_div_one_add_inv_sub_atTop`, `isEquivalent_one_div_one_add_inv_atTop`,
  `isBigO_andradeRelaxationLaplace_sub_first_atTop`,
  `isLittleO_andradeRelaxationLaplace_sub_first_atTop`,
  `isLittleO_andradeRelaxationLaplace_one_third_sub_first_atTop`,
  `tendsto_zero_and_isLittleO_of_realLaplaceTransform_eq_andradeRelaxationLaplace`,
  `isLittleO_realLaplaceTransform_of_andrade_small_time_first`,
  `isLittleO_realLaplaceTransform_of_satisfiesAndradeVolterraKernel`,
  `isBigO_andradeRelaxationLaplace_sub_second_atTop`,
  `isLittleO_andradeRelaxationLaplace_sub_three_term_atTop`,
  `isLittleO_realLaplaceTransform_of_andrade_small_time_second`,
  `andradeSecondSmallTimeCoeff_ne_printed`, `andradeSecondSmallTimeCoeff_one_third_ne_printed`
-/

@[expose] public section

namespace Papers.arxiv_2408_06369

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Section 4.1: Small-$s$ Expansions of $\tilde{G}_\alpha(s)$ and Large-Time Asymptotics -/

/-- First-order geometric-series remainder at $0^+$:
$\frac{1}{1 + x} - (1 - x) = O(x^2)$ as $x \to 0^+$. -/
theorem isBigO_one_div_one_add_sub_nhdsGT :
    (fun x : ℝ ↦ 1 / (1 + x) - (1 - x)) =O[𝓝[>] 0] fun x ↦ x ^ 2 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have h1x : 1 ≤ 1 + x := by linarith
  have hid : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by
    field_simp [(by linarith : 1 + x ≠ 0)]; ring
  rw [hid, one_mul, Real.norm_of_nonneg (div_nonneg (sq_nonneg x) (by linarith)),
    Real.norm_of_nonneg (sq_nonneg x)]
  exact div_le_self (sq_nonneg x) h1x

/-- Exact cubic remainder identity $\frac{1}{1 + x} - (1 - x + x^2) = -\frac{x^3}{1 + x}$ for
$1 + x \ne 0$. -/
theorem one_div_one_add_sub_cubic_eq {x : ℝ} (hx : 1 + x ≠ 0) :
    1 / (1 + x) - (1 - x + x ^ 2) = -x ^ 3 / (1 + x) := by
  field_simp [hx]; ring

/-- Small-$s$ expansion of `andradeRelaxationLaplace` retaining both $-s \tau$ and
$-\Gamma(\alpha + 1)(s \tau)^{1 - \alpha}$: for $\tau > 0$ and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) - \mu \tau\bigl(1 - s \tau - \Gamma(\alpha + 1)(s \tau)^{1 - \alpha}\bigr) =
O\bigl((s \tau)^{2 - 2\alpha}\bigr)$ as $s \to 0^+$. -/
theorem isBigO_andradeRelaxationLaplace_sub_first_full_nhdsGT (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - s * τ - Real.Gamma (α + 1) * (s * τ) ^ (1 - α))) =O[𝓝[>] 0]
      fun s ↦ (s * τ) ^ (2 - 2 * α) := by
  let γ : ℝ := Real.Gamma (α + 1)
  have hγ : 0 < γ := Real.Gamma_pos_of_pos (by linarith)
  refine IsBigO.of_bound (|μ * τ| * (1 + γ) ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hτ)] with s hs
  have hs0 : 0 < s := hs.1
  let u : ℝ := s * τ
  have hu0 : 0 < u := mul_pos hs0 hτ
  have hu1 : u ≤ 1 := by
    dsimp only [u]
    have := mul_le_mul_of_nonneg_right hs.2.le hτ.le
    rwa [inv_mul_cancel₀ hτ.ne'] at this
  let x : ℝ := u + γ * u ^ (1 - α)
  have hx0 : 0 < x := by positivity
  have hu_le : u ≤ u ^ (1 - α) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (show 1 - α ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hx_le : x ≤ (1 + γ) * u ^ (1 - α) := by dsimp only [x]; nlinarith
  have hid : andradeRelaxationLaplace μ τ α s - μ * τ * (1 - u - γ * u ^ (1 - α)) =
      (μ * τ) * (x ^ 2 / (1 + x)) := by
    rw [andradeRelaxationLaplace_def]
    change μ * τ / (x + 1) - μ * τ * (1 - u - γ * u ^ (1 - α)) = (μ * τ) * (x ^ 2 / (1 + x))
    have h1x : x + 1 ≠ 0 := by linarith
    have h1x' : 1 + x ≠ 0 := by linarith
    dsimp only [x]; field_simp [h1x, h1x']; ring
  change ‖andradeRelaxationLaplace μ τ α s - μ * τ * (1 - u - γ * u ^ (1 - α))‖ ≤
    |μ * τ| * (1 + γ) ^ 2 * ‖u ^ (2 - 2 * α)‖
  rw [hid, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (sq_pos_of_pos hx0) (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
  have hsq : x ^ 2 / (1 + x) ≤ (1 + γ) ^ 2 * u ^ (2 - 2 * α) := by
    calc x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
      _ ≤ ((1 + γ) * u ^ (1 - α)) ^ 2 := pow_le_pow_left₀ hx0.le hx_le 2
      _ = (1 + γ) ^ 2 * (u ^ (1 - α)) ^ (2 : ℝ) := by rw [mul_pow]; norm_cast
      _ = (1 + γ) ^ 2 * u ^ (2 - 2 * α) := by
          rw [← Real.rpow_mul hu0.le, show (1 - α) * 2 = 2 - 2 * α by ring]
  exact mul_assoc |μ * τ| ((1 + γ) ^ 2) (u ^ (2 - 2 * α)) ▸
    mul_le_mul_of_nonneg_left hsq (abs_nonneg _)

/-- Leading first-order small-$s$ Big-$O$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$
and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) - \mu \tau\bigl(1 - \Gamma(\alpha + 1)(s \tau)^{1 - \alpha}\bigr) =
O\bigl((s \tau)^{\min(1, 2 - 2\alpha)}\bigr)$ as $s \to 0^+$. -/
theorem isBigO_andradeRelaxationLaplace_sub_first_nhdsGT (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - Real.Gamma (α + 1) * (s * τ) ^ (1 - α))) =O[𝓝[>] 0]
      fun s ↦ (s * τ) ^ min (1 : ℝ) (2 - 2 * α) := by
  have hfull := isBigO_andradeRelaxationLaplace_sub_first_full_nhdsGT μ hτ hα0 hα1
  have h1 : (fun s : ℝ ↦ (s * τ) ^ (2 - 2 * α)) =O[𝓝[>] 0]
      fun s ↦ (s * τ) ^ min (1 : ℝ) (2 - 2 * α) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hτ)] with s hs
    have hu0 : 0 < s * τ := mul_pos hs.1 hτ
    have hu1 : s * τ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hs.2.le hτ.le
      rwa [inv_mul_cancel₀ hτ.ne'] at this
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (min_le_right _ _)
  have h2 : (fun s : ℝ ↦ -(μ * τ) * (s * τ)) =O[𝓝[>] 0]
      fun s ↦ (s * τ) ^ min (1 : ℝ) (2 - 2 * α) := by
    refine IsBigO.of_bound |μ * τ| ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hτ)] with s hs
    have hu0 : 0 < s * τ := mul_pos hs.1 hτ
    have hu1 : s * τ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hs.2.le hτ.le
      rwa [inv_mul_cancel₀ hτ.ne'] at this
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hu0,
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    have hp1 : s * τ ≤ (s * τ) ^ min (1 : ℝ) (2 - 2 * α) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (min_le_left (1 : ℝ) (2 - 2 * α))
      rwa [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  refine ((hfull.trans h1).add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with s; ring

/-- Leading first-order small-$s$ little-$o$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$
and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) - \mu \tau\bigl(1 - \Gamma(\alpha + 1)(s \tau)^{1 - \alpha}\bigr) =
o(s^{1 - \alpha})$ as $s \to 0^+$. -/
theorem isLittleO_andradeRelaxationLaplace_sub_first_nhdsGT (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - Real.Gamma (α + 1) * (s * τ) ^ (1 - α))) =o[𝓝[>] 0]
      fun s ↦ s ^ (1 - α) := by
  let p : ℝ := min 1 (2 - 2 * α)
  have hp_gt : 1 - α < p := lt_min (by linarith) (by linarith)
  refine (isBigO_andradeRelaxationLaplace_sub_first_nhdsGT μ hτ hα0 hα1).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) h0
    exact absurd h0 (Real.rpow_pos_of_pos hs (1 - α)).ne')]
  have hlim : Tendsto (fun s : ℝ ↦ τ ^ p * s ^ (p - (1 - α))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ (p - (1 - α))) 0 :=
      Real.continuousAt_rpow_const 0 (p - (1 - α)) (Or.inr (sub_pos.mpr hp_gt).le)
    simpa only [Real.zero_rpow (sub_pos.mpr hp_gt).ne', mul_zero] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul (τ ^ p)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  change τ ^ p * s ^ (p - (1 - α)) = (s * τ) ^ p / s ^ (1 - α)
  rw [Real.mul_rpow hs.le hτ.le, mul_comm (s ^ p), mul_div_assoc, ← Real.rpow_sub hs]

/-- Asymptotic equivalence of the subtracted small-$s$ relaxation modulus: for $\mu \ne 0$,
$\tau > 0$, and $\alpha \in (0, 1)$,
$\mu \tau - \tilde{G}_\alpha(s) \sim \mu \tau \Gamma(\alpha + 1)(s \tau)^{1 - \alpha}$ as
$s \to 0^+$. -/
theorem isEquivalent_sub_andradeRelaxationLaplace_nhdsGT {μ τ α : ℝ}
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ μ * τ - andradeRelaxationLaplace μ τ α s) ~[𝓝[>] 0]
      fun s ↦ μ * τ * Real.Gamma (α + 1) * (s * τ) ^ (1 - α) := by
  have ho := isLittleO_neg_left.mpr
    (isLittleO_andradeRelaxationLaplace_sub_first_nhdsGT μ hτ hα0 hα1)
  have hc_ne : μ * τ * Real.Gamma (α + 1) * τ ^ (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hμ hτ.ne')
      (Real.Gamma_pos_of_pos (by linarith)).ne') (Real.rpow_pos_of_pos hτ _).ne'
  rw [IsEquivalent]
  refine (ho.const_mul_right hc_ne).congr' ?_ ?_
  · filter_upwards with s; dsimp only [Pi.sub_apply]; ring
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.mul_rpow hs.le hτ.le]; ring

/-- Gamma recurrence simplification $-\frac{\Gamma(\alpha + 1)}{\Gamma(\alpha - 1)} =
\alpha (1 - \alpha)$ for $\alpha \in (0, 1)$. -/
theorem neg_gamma_add_one_div_gamma_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -Real.Gamma (α + 1) / Real.Gamma (α - 1) = α * (1 - α) := by
  have h1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
  have h2 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one (sub_ne_zero.mpr hα1.ne)
  have hΓ_sub_ne : Real.Gamma (α - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h2; exact (Real.Gamma_pos_of_pos hα0).ne' h2
  rw [h1, h2]
  field_simp [hΓ_sub_ne]; ring

/-- Unconditional large-time power-law decay of the Andrade relaxation modulus: if $\mu > 0$,
$\tau > 0$, $\alpha \in (0, 1)$, and $G : \mathbb{R} \to \mathbb{R}$ is integrable on $(0, \infty)$,
nonnegative on $(0, \infty)$, antitone on $[T_0, \infty)$, and has Laplace transform
$\mathcal{L}_{\mathbb{R}}\{G\}(s) = \tilde{G}_\alpha(s)$ for all $s > 0$, then
$\int_0^\infty G(t)\,\mathrm{d}t = \mu \tau$ and
$G(t) \sim \mu \alpha (1 - \alpha) (t / \tau)^{\alpha - 2}$ as $t \to +\infty$. -/
theorem isEquivalent_atTop_of_realLaplaceTransform_eq_andradeRelaxationLaplace
    {μ τ α T₀ : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1)
    (hGi : IntegrableOn G (Ioi 0)) (hG0 : ∀ t > 0, 0 ≤ G t) (hanti : AntitoneOn G (Ici T₀))
    (hLG : ∀ s > 0, LaplaceTransform.realLaplaceTransform G s = andradeRelaxationLaplace μ τ α s) :
    (∫ t in Ioi 0, G t = μ * τ) ∧
      (G ~[atTop] fun t ↦ μ * α * (1 - α) * (t / τ) ^ (α - 2)) := by
  let d : ℝ := 1 - α
  let c : ℝ := -(μ * τ * Real.Gamma (α + 1) * τ ^ (1 - α))
  have hc_neg : c < 0 := by
    dsimp only [c]
    have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    linarith [show 0 < μ * τ * Real.Gamma (α + 1) * τ ^ (1 - α) by positivity]
  have hlap : (fun s ↦ LaplaceTransform.realLaplaceTransform G s - (μ * τ + c * s ^ d)) =o[𝓝[>] 0]
      fun s ↦ s ^ d := by
    refine (isLittleO_andradeRelaxationLaplace_sub_first_nhdsGT μ hτ hα0 hα1).congr' ?_
      EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [hLG s hs, Real.mul_rpow hs.le hτ.le]
    dsimp only [c, d]; ring
  obtain ⟨hmass, heq⟩ := integral_and_isEquivalent_of_realLaplaceTransform_sub_rpow_of_antitone
    (sub_pos.mpr hα1) (show d < 1 by linarith) hc_neg hGi hG0 hanti hlap
  refine ⟨hmass, heq.trans (EventuallyEq.isEquivalent ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hτ_pow : τ * τ ^ (1 - α) = τ ^ (2 - α) := by
    rw [← Real.rpow_one_add' hτ.le (by linarith), show 1 + (1 - α) = 2 - α by ring]
  have htτ : τ ^ (2 - α) * t ^ (α - 2) = (t / τ) ^ (α - 2) := by
    rw [Real.div_rpow ht.le hτ.le, show 2 - α = -(α - 2) by ring, Real.rpow_neg hτ.le,
      div_eq_mul_inv, mul_comm]
  have hγ := neg_gamma_add_one_div_gamma_sub_one hα0 hα1
  have h_eq : (c / Real.Gamma (-d)) * t ^ (-(d + 1)) =
      μ * (-Real.Gamma (α + 1) / Real.Gamma (α - 1)) * (τ ^ (2 - α) * t ^ (α - 2)) := by
    dsimp only [c, d]
    rw [show -(1 - α) = α - 1 by ring, show -(1 - α + 1) = α - 2 by ring, ← hτ_pow]
    ring
  rw [h_eq, hγ, htτ]; ring

/-- Specialization of the large-time Andrade asymptotic law to $\alpha = 1/3$:
$G(t) \sim \frac{2}{9} \mu (t / \tau)^{-5/3}$ as $t \to +\infty$. -/
theorem isEquivalent_atTop_one_third_of_realLaplaceTransform_eq
    {μ τ T₀ : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (hGi : IntegrableOn G (Ioi 0)) (hG0 : ∀ t > 0, 0 ≤ G t) (hanti : AntitoneOn G (Ici T₀))
    (hLG : ∀ s > 0,
      LaplaceTransform.realLaplaceTransform G s = andradeRelaxationLaplace μ τ (1 / 3) s) :
    G ~[atTop] fun t ↦ (2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) := by
  refine (isEquivalent_atTop_of_realLaplaceTransform_eq_andradeRelaxationLaplace hμ hτ
    (by norm_num) (by norm_num) hGi hG0 hanti hLG).2.trans
    (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
  rw [show (1 / 3 : ℝ) - 2 = -(5 / 3 : ℝ) by norm_num]; ring

/-- Second-order 4-term small-$s$ Big-$O$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$
and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) - \mu \tau\bigl(1 - \Gamma(\alpha + 1)(s \tau)^{1 - \alpha} - s \tau +
\Gamma(\alpha + 1)^2 (s \tau)^{2 - 2\alpha}\bigr) =
O\bigl((s \tau)^{\min(2 - \alpha, 3 - 3\alpha)}\bigr)$ as $s \to 0^+$. -/
theorem isBigO_andradeRelaxationLaplace_sub_second_nhdsGT (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - Real.Gamma (α + 1) * (s * τ) ^ (1 - α) - s * τ +
        Real.Gamma (α + 1) ^ 2 * (s * τ) ^ (2 - 2 * α))) =O[𝓝[>] 0]
      fun s ↦ (s * τ) ^ min (2 - α) (3 - 3 * α) := by
  let γ : ℝ := Real.Gamma (α + 1)
  have hγ : 0 < γ := Real.Gamma_pos_of_pos (by linarith)
  let p : ℝ := min (2 - α) (3 - 3 * α)
  refine IsBigO.of_bound (|μ * τ| * (2 * γ + 1 + (1 + γ) ^ 3)) ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hτ)] with s hs
  have hu0 : 0 < s * τ := mul_pos hs.1 hτ
  have hu1 : s * τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hs.2.le hτ.le
    rwa [inv_mul_cancel₀ hτ.ne'] at this
  let u : ℝ := s * τ
  let x : ℝ := u + γ * u ^ (1 - α)
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hu_le : u ≤ u ^ (1 - α) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (show 1 - α ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hx_le : x ≤ (1 + γ) * u ^ (1 - α) := by dsimp only [x]; nlinarith
  have hpow2 : (u ^ (1 - α)) ^ 2 = u ^ (2 - 2 * α) := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hu0.le]
    congr 1; ring
  have hpow1 : u * u ^ (1 - α) = u ^ (2 - α) := by
    rw [← Real.rpow_one_add' hu0.le (by linarith), show 1 + (1 - α) = 2 - α by ring]
  have hid : andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - γ * u ^ (1 - α) - u + γ ^ 2 * u ^ (2 - 2 * α)) =
      (μ * τ) * (2 * γ * u ^ (2 - α) + u ^ 2 - x ^ 3 / (1 + x)) := by
    rw [andradeRelaxationLaplace_def]
    change μ * τ / (x + 1) - μ * τ * (1 - γ * u ^ (1 - α) - u + γ ^ 2 * u ^ (2 - 2 * α)) = _
    have hcub := one_div_one_add_sub_cubic_eq (x := x) (by linarith)
    have hx_sq : x ^ 2 = u ^ 2 + 2 * γ * u ^ (2 - α) + γ ^ 2 * u ^ (2 - 2 * α) := by
      calc x ^ 2 = u ^ 2 + 2 * γ * (u * u ^ (1 - α)) + γ ^ 2 * (u ^ (1 - α)) ^ 2 := by
            dsimp only [x]; ring
        _ = u ^ 2 + 2 * γ * u ^ (2 - α) + γ ^ 2 * u ^ (2 - 2 * α) := by rw [hpow1, hpow2]
    have hdiv_eq : μ * τ / (x + 1) = (μ * τ) * (1 / (1 + x)) := by
      rw [add_comm x 1, mul_one_div]
    rw [hdiv_eq]
    have h1 : 1 / (1 + x) = 1 - x + x ^ 2 - x ^ 3 / (1 + x) := by
      rw [neg_div] at hcub; linarith
    rw [h1, hx_sq]
    dsimp only [x]; ring
  have h_u2α : u ^ (2 - α) ≤ u ^ p :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (min_le_left _ _)
  have h_u2 : u ^ 2 ≤ u ^ p := by
    rw [← Real.rpow_natCast u 2, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 ((min_le_left _ _).trans (by linarith))
  have h_x3 : x ^ 3 / (1 + x) ≤ (1 + γ) ^ 3 * u ^ p := by
    calc x ^ 3 / (1 + x) ≤ x ^ 3 := div_le_self (pow_nonneg hx0.le 3) (by linarith)
      _ ≤ ((1 + γ) * u ^ (1 - α)) ^ 3 := pow_le_pow_left₀ hx0.le hx_le 3
      _ = (1 + γ) ^ 3 * u ^ (3 - 3 * α) := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ (1 - α)) 3, Nat.cast_ofNat,
            ← Real.rpow_mul hu0.le, show (1 - α) * 3 = 3 - 3 * α by ring]
      _ ≤ (1 + γ) ^ 3 * u ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (min_le_right _ _))
            (by positivity)
  change ‖andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - γ * u ^ (1 - α) - u + γ ^ 2 * u ^ (2 - 2 * α))‖ ≤
    |μ * τ| * (2 * γ + 1 + (1 + γ) ^ 3) * ‖u ^ p‖
  rw [hid, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le p)]
  have habs_inner : |2 * γ * u ^ (2 - α) + u ^ 2 - x ^ 3 / (1 + x)| ≤
      (2 * γ + 1 + (1 + γ) ^ 3) * u ^ p := by
    have hnn1 : 0 ≤ 2 * γ * u ^ (2 - α) + u ^ 2 := by positivity
    have hnn2 : 0 ≤ x ^ 3 / (1 + x) := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  exact mul_assoc |μ * τ| (2 * γ + 1 + (1 + γ) ^ 3) (u ^ p) ▸
    mul_le_mul_of_nonneg_left habs_inner (abs_nonneg _)

/-- Second-order 4-term small-$s$ little-$o$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$
and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) - \mu \tau\bigl(1 - \Gamma(\alpha + 1)(s \tau)^{1 - \alpha} - s \tau +
\Gamma(\alpha + 1)^2 (s \tau)^{2 - 2\alpha}\bigr) = o(s^{2 - 2\alpha})$ as $s \to 0^+$. -/
theorem isLittleO_andradeRelaxationLaplace_sub_second_nhdsGT (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * τ * (1 - Real.Gamma (α + 1) * (s * τ) ^ (1 - α) - s * τ +
        Real.Gamma (α + 1) ^ 2 * (s * τ) ^ (2 - 2 * α))) =o[𝓝[>] 0]
      fun s ↦ s ^ (2 - 2 * α) := by
  let p : ℝ := min (2 - α) (3 - 3 * α)
  have hp_gt : 2 - 2 * α < p := lt_min (by linarith) (by linarith)
  refine (isBigO_andradeRelaxationLaplace_sub_second_nhdsGT μ hτ hα0 hα1).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) h0
    exact absurd h0 (Real.rpow_pos_of_pos hs (2 - 2 * α)).ne')]
  have hlim : Tendsto (fun s : ℝ ↦ τ ^ p * s ^ (p - (2 - 2 * α))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ (p - (2 - 2 * α))) 0 :=
      Real.continuousAt_rpow_const 0 (p - (2 - 2 * α)) (Or.inr (sub_pos.mpr hp_gt).le)
    simpa only [Real.zero_rpow (sub_pos.mpr hp_gt).ne', mul_zero] using
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul (τ ^ p)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  change τ ^ p * s ^ (p - (2 - 2 * α)) = (s * τ) ^ p / s ^ (2 - 2 * α)
  rw [Real.mul_rpow hs.le hτ.le, mul_comm (s ^ p), mul_div_assoc, ← Real.rpow_sub hs]

/-- Repaired second-order large-time Gamma identity for $\alpha \in (0, 1) \setminus \{1/2\}$:
$\mu \frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha - 2)} =
-2 \mu (1 - \alpha) \frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha - 1)}$. -/
theorem andradeSecondLargeTimeCoeff_eq (μ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hα_half : α ≠ 1 / 2) :
    μ * Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α - 2) =
      -2 * μ * (1 - α) * Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α - 1) := by
  have h2α2_ne : 2 * α - 2 ≠ 0 := by linarith
  have h2α1_ne : 2 * α - 1 ≠ 0 := fun h ↦ hα_half (by linarith)
  have hrec : Real.Gamma (2 * α - 1) = (2 * α - 2) * Real.Gamma (2 * α - 2) := by
    simpa only [show 2 * α - 2 + 1 = 2 * α - 1 by ring] using Real.Gamma_add_one h2α2_ne
  have hrec2 : Real.Gamma (2 * α) = (2 * α - 1) * Real.Gamma (2 * α - 1) := by
    simpa only [show 2 * α - 1 + 1 = 2 * α by ring] using Real.Gamma_add_one h2α1_ne
  have hΓ2α_pos : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ1_ne : Real.Gamma (2 * α - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hrec2; exact hΓ2α_pos.ne' hrec2
  have hΓ2_ne : Real.Gamma (2 * α - 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hrec; exact hΓ1_ne hrec
  rw [hrec, div_eq_div_iff hΓ2_ne (mul_ne_zero h2α2_ne hΓ2_ne)]
  ring

/-- Discrepancy witness for `\label{G_a(t)_t->inf_general}`: for $\mu \ne 0$ and
$\alpha \in (0, 1) \setminus \{1/2\}$ (such as $\alpha = 1/3$), the second-order coefficient
$\mu \frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha - 2)}$ differs from the printed expression
$-2 \mu \alpha \frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha - 1)}$. -/
theorem andradeSecondLargeTimeCoeff_ne_printed {μ α : ℝ}
    (hμ : μ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hα_half : α ≠ 1 / 2) :
    μ * Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α - 2) ≠
      -2 * μ * α * Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α - 1) := by
  rw [andradeSecondLargeTimeCoeff_eq μ hα0 hα1 hα_half]
  intro heq
  have h2α1_ne : 2 * α - 1 ≠ 0 := fun h ↦ hα_half (by linarith)
  have hrec2 : Real.Gamma (2 * α) = (2 * α - 1) * Real.Gamma (2 * α - 1) := by
    simpa only [show 2 * α - 1 + 1 = 2 * α by ring] using Real.Gamma_add_one h2α1_ne
  have hΓ1_ne : Real.Gamma (2 * α - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hrec2; exact (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * α)).ne' hrec2
  have hγ_ne : Real.Gamma (1 + α) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnum := (div_left_inj₀ hΓ1_ne).mp heq
  have hlin : -2 * μ * (1 - α) = -2 * μ * α := mul_right_cancel₀ hγ_ne hnum
  have h1mα : 1 - α = α := mul_left_cancel₀ (mul_ne_zero (by norm_num) hμ) hlin
  exact hα_half (by linarith)

/-! ### 2. Section 4.2: Large-$s$ Expansions of $\tilde{G}_\alpha(s)$ and Small-Time Asymptotics -/

/-- Reciprocal-power rewriting of `andradeRelaxationLaplace` for $\tau > 0$ and $s > 0$:
$\tilde{G}_\alpha(s) = \frac{\mu}{s}
\frac{1}{1 + \Gamma(\alpha + 1)(s \tau)^{-\alpha} + (s \tau)^{-1}}$. -/
theorem andradeRelaxationLaplace_eq_div_rpow_neg (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) (α : ℝ)
    {s : ℝ} (hs : 0 < s) :
    andradeRelaxationLaplace μ τ α s =
      (μ / s) * (1 / (1 + Real.Gamma (α + 1) * (s * τ) ^ (-α) + (s * τ) ^ (-1 : ℝ))) := by
  rw [andradeRelaxationLaplace_def]
  let y : ℝ := s * τ
  have hy : 0 < y := mul_pos hs hτ
  have hy_pow : y ^ (1 - α) = y * y ^ (-α) := by
    rw [show 1 - α = 1 + -α by ring, Real.rpow_add hy, Real.rpow_one]
  have hy_inv : y * y ^ (-1 : ℝ) = 1 := by
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hy.ne']
  change μ * τ / (y + Real.Gamma (α + 1) * y ^ (1 - α) + 1) =
    (μ / s) * (1 / (1 + Real.Gamma (α + 1) * y ^ (-α) + y ^ (-1 : ℝ)))
  have hnum : μ * τ = (μ / s) * y := by dsimp only [y]; field_simp [hs.ne']
  have hden : y + Real.Gamma (α + 1) * y ^ (1 - α) + 1 =
      (1 + Real.Gamma (α + 1) * y ^ (-α) + y ^ (-1 : ℝ)) * y := by
    rw [hy_pow]; linear_combination -hy_inv
  rw [hnum, hden, mul_div_mul_right _ _ hy.ne', div_eq_mul_one_div]

/-- Algebraic rescaling identity
$\frac{1 + A y^{-a} + y^{-1}}{1 + A y^{-a}} = \frac{y + A y^{1 - a} + 1}{y + A y^{1 - a}}$
for $y > 0$. -/
theorem one_add_rpow_neg_div_eq (A a : ℝ) {y : ℝ} (hy : 0 < y) :
    (1 + A * y ^ (-a) + y ^ (-1 : ℝ)) / (1 + A * y ^ (-a)) =
      (y + A * y ^ (1 - a) + 1) / (y + A * y ^ (1 - a)) := by
  have hy_pow : y ^ (1 - a) = y ^ (-a) * y := by
    rw [show 1 - a = -a + 1 by ring, Real.rpow_add hy, Real.rpow_one]
  have hy_inv : y ^ (-1 : ℝ) * y = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hy.ne']
  have h1 : y + A * y ^ (1 - a) + 1 = (1 + A * y ^ (-a) + y ^ (-1 : ℝ)) * y := by
    rw [hy_pow]; linear_combination -hy_inv
  have h2 : y + A * y ^ (1 - a) = (1 + A * y ^ (-a)) * y := by rw [hy_pow]; ring
  rw [h1, h2, mul_div_mul_right _ _ hy.ne']

/-- Large-$y$ limit $\lim_{y \to +\infty} \frac{1 + A y^{-a} + y^{-1}}{1 + A y^{-a}} = 1$ for
$a > 0$ and $A \in \mathbb{R}$. -/
theorem tendsto_one_add_rpow_neg_div (A : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ (1 + A * y ^ (-a) + y ^ (-1 : ℝ)) / (1 + A * y ^ (-a)))
      atTop (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ ↦ 1 + A * y ^ (-a)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_rpow_neg_atTop ha).const_mul A)
  have h2 : Tendsto (fun y : ℝ ↦ 1 + A * y ^ (-a) + y ^ (-1 : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using h1.add (tendsto_rpow_neg_atTop zero_lt_one)
  have hq := h2.div h1 one_ne_zero
  rwa [div_one] at hq

/-- Large-$s$ denominator asymptotic equivalence for $\tau > 0$ and $\alpha > 0$:
$1 + \Gamma(\alpha + 1)(s \tau)^{-\alpha} + (s \tau)^{-1} \sim
1 + \Gamma(\alpha + 1)(s \tau)^{-\alpha}$ as $s \to +\infty$. -/
theorem isEquivalent_andradeDenom_atTop {τ α : ℝ} (hτ : 0 < τ) (hα : 0 < α) :
    (fun s : ℝ ↦ 1 + Real.Gamma (α + 1) * (s * τ) ^ (-α) + (s * τ) ^ (-1 : ℝ)) ~[atTop]
      fun s ↦ 1 + Real.Gamma (α + 1) * (s * τ) ^ (-α) :=
  isEquivalent_of_tendsto_one
    ((tendsto_one_add_rpow_neg_div (Real.Gamma (α + 1)) hα).comp (tendsto_id.atTop_mul_const hτ))

/-- Leading rational-power large-$s$ equivalence of `andradeRelaxationLaplace`: for $\tau > 0$ and
$\alpha > 0$,
$\tilde{G}_\alpha(s) \sim \frac{\mu}{s} \frac{1}{1 + \Gamma(\alpha + 1)(s \tau)^{-\alpha}}$ as
$s \to +\infty$. -/
theorem isEquivalent_andradeRelaxationLaplace_div_one_add_atTop (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) :
    andradeRelaxationLaplace μ τ α ~[atTop]
      fun s ↦ (μ / s) * (1 / (1 + Real.Gamma (α + 1) * (s * τ) ^ (-α))) := by
  have h_eq : andradeRelaxationLaplace μ τ α =ᶠ[atTop]
      fun s ↦ (μ / s) * (1 / (1 + Real.Gamma (α + 1) * (s * τ) ^ (-α) + (s * τ) ^ (-1 : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact andradeRelaxationLaplace_eq_div_rpow_neg μ hτ α hs
  have h_inv := (isEquivalent_andradeDenom_atTop hτ hα).inv
  refine h_eq.isEquivalent.trans ?_
  exact ((IsEquivalent.refl (u := fun s : ℝ ↦ μ / s)).mul h_inv).congr_left
    (Eventually.of_forall fun _ ↦ by simp [one_div]) |>.congr_right
    (Eventually.of_forall fun _ ↦ by simp [one_div])

/-- Reciprocal geometric-series Big-$O$ bound as $z \to +\infty$:
$\frac{1}{1 + 1 / z} - \bigl(1 - \frac{1}{z}\bigr) = O(z^{-2})$. -/
theorem isBigO_one_div_one_add_inv_sub_atTop :
    (fun z : ℝ ↦ 1 / (1 + 1 / z) - (1 - 1 / z)) =O[atTop] fun z ↦ z ^ (-2 : ℝ) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hid : 1 / (1 + 1 / z) - (1 - 1 / z) = 1 / (z * (z + 1)) := by
    field_simp [hz0.ne', (by linarith : z + 1 ≠ 0), (by positivity : 1 + 1 / z ≠ 0)]; ring
  have hz_pow : z ^ (-2 : ℝ) = 1 / z ^ 2 := by
    rw [Real.rpow_neg hz0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [hid, hz_pow, one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hz0) (by nlinarith)

/-- Reciprocal geometric-series asymptotic equivalence $\frac{1}{1 + 1 / z} \sim 1 - \frac{1}{z}$
as $z \to +\infty$. -/
theorem isEquivalent_one_div_one_add_inv_atTop :
    (fun z : ℝ ↦ 1 / (1 + 1 / z)) ~[atTop] fun z ↦ 1 - 1 / z := by
  refine isEquivalent_of_tendsto_one ?_
  have h1 : Tendsto (fun z : ℝ ↦ (1 : ℝ) + 1 / z) atTop (𝓝 1) := by
    simpa only [one_div, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h2 : Tendsto (fun z : ℝ ↦ (1 : ℝ) - 1 / z) atTop (𝓝 1) := by
    simpa only [one_div, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hq := (h1.inv₀ one_ne_zero).div h2 one_ne_zero
  simpa only [inv_one, div_one, one_div] using hq

/-- First-order 2-term large-$s$ Big-$O$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$
and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) -
\mu\bigl(\frac{1}{s} - \frac{\Gamma(\alpha + 1)}{\tau^\alpha s^{\alpha + 1}}\bigr) =
O\bigl(s^{-\min(2, 2\alpha + 1)}\bigr)$ as $s \to +\infty$. -/
theorem isBigO_andradeRelaxationLaplace_sub_first_atTop (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)))) =O[atTop]
      fun s ↦ s ^ (-min (2 : ℝ) (2 * α + 1)) := by
  let γ : ℝ := Real.Gamma (α + 1)
  have hγ : 0 < γ := Real.Gamma_pos_of_pos (by linarith)
  let p : ℝ := min 2 (2 * α + 1)
  let C : ℝ := |μ| * (τ ^ (-1 : ℝ) + (γ + 1) ^ 2 * τ ^ (-2 * α))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 1 τ⁻¹)] with s hs
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  let y : ℝ := s * τ
  have hy1 : 1 ≤ y := by
    dsimp only [y]
    have := mul_le_mul_of_nonneg_right ((le_max_right 1 τ⁻¹).trans hs) hτ.le
    rwa [inv_mul_cancel₀ hτ.ne'] at this
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  let x : ℝ := γ * y ^ (-α) + y ^ (-1 : ℝ)
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hy_le : y ^ (-1 : ℝ) ≤ y ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hx_le : x ≤ (γ + 1) * y ^ (-α) := by dsimp only [x]; linarith
  have h_term : γ / (τ ^ α * s ^ (α + 1)) = (1 / s) * (γ * y ^ (-α)) := by
    dsimp only [y]
    rw [Real.mul_rpow hs0.le hτ.le, Real.rpow_neg hs0.le, Real.rpow_neg hτ.le,
      show s ^ (α + 1) = s * s ^ α by rw [Real.rpow_add_one hs0.ne', mul_comm]]
    field_simp [hs0.ne', (Real.rpow_pos_of_pos hτ α).ne', (Real.rpow_pos_of_pos hs0 α).ne']
  have hid : andradeRelaxationLaplace μ τ α s - μ * (1 / s - γ / (τ ^ α * s ^ (α + 1))) =
      (μ / s) * (-y ^ (-1 : ℝ) + x ^ 2 / (1 + x)) := by
    rw [andradeRelaxationLaplace_eq_div_rpow_neg μ hτ α hs0, h_term]
    change (μ / s) * (1 / (1 + γ * y ^ (-α) + y ^ (-1 : ℝ))) -
      μ * (1 / s - 1 / s * (γ * y ^ (-α))) = _
    rw [show 1 + γ * y ^ (-α) + y ^ (-1 : ℝ) = 1 + x by dsimp only [x]; ring]
    have h1 : 1 / (1 + x) = 1 - x + x ^ 2 / (1 + x) := by
      field_simp [(by linarith : 1 + x ≠ 0)]; ring
    rw [h1]; dsimp only [x]; ring
  have hs_y1 : (1 / s) * y ^ (-1 : ℝ) ≤ τ ^ (-1 : ℝ) * s ^ (-p) := by
    dsimp only [y]
    rw [Real.mul_rpow hs0.le hτ.le, show (1 / s) * (s ^ (-1 : ℝ) * τ ^ (-1 : ℝ)) =
      τ ^ (-1 : ℝ) * s ^ (-2 : ℝ) by
        rw [one_div, ← Real.rpow_neg_one s, mul_comm (τ ^ (-1 : ℝ)), ← mul_assoc,
          ← Real.rpow_add hs0, show (-1 : ℝ) + -1 = -2 by norm_num, mul_comm]]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs1 (neg_le_neg (min_le_left _ _))) (by positivity)
  have hs_x2 : (1 / s) * (x ^ 2 / (1 + x)) ≤ (γ + 1) ^ 2 * τ ^ (-2 * α) * s ^ (-p) := by
    have hx2 : x ^ 2 / (1 + x) ≤ (γ + 1) ^ 2 * y ^ (-2 * α) := by
      calc x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
        _ ≤ ((γ + 1) * y ^ (-α)) ^ 2 := pow_le_pow_left₀ hx0.le hx_le 2
        _ = (γ + 1) ^ 2 * y ^ (-2 * α) := by
            rw [mul_pow, ← Real.rpow_natCast (y ^ (-α)) 2, Nat.cast_ofNat, ← Real.rpow_mul hy0.le,
              show -α * 2 = -2 * α by ring]
    have hy_expand : (1 / s) * ((γ + 1) ^ 2 * y ^ (-2 * α)) =
        (γ + 1) ^ 2 * τ ^ (-2 * α) * s ^ (-(2 * α + 1)) := by
      dsimp only [y]
      rw [Real.mul_rpow hs0.le hτ.le, one_div, ← Real.rpow_neg_one s]
      calc s ^ (-1 : ℝ) * ((γ + 1) ^ 2 * (s ^ (-2 * α) * τ ^ (-2 * α))) =
            (γ + 1) ^ 2 * τ ^ (-2 * α) * (s ^ (-1 : ℝ) * s ^ (-2 * α)) := by ring
        _ = (γ + 1) ^ 2 * τ ^ (-2 * α) * s ^ (-(2 * α + 1)) := by
            rw [← Real.rpow_add hs0, show (-1 : ℝ) + -2 * α = -(2 * α + 1) by ring]
    calc (1 / s) * (x ^ 2 / (1 + x))
        ≤ (1 / s) * ((γ + 1) ^ 2 * y ^ (-2 * α)) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = (γ + 1) ^ 2 * τ ^ (-2 * α) * s ^ (-(2 * α + 1)) := hy_expand
      _ ≤ (γ + 1) ^ 2 * τ ^ (-2 * α) * s ^ (-p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hs1 (neg_le_neg (min_le_right _ _))) (by positivity)
  change ‖andradeRelaxationLaplace μ τ α s - μ * (1 / s - γ / (τ ^ α * s ^ (α + 1)))‖ ≤
    C * ‖s ^ (-p)‖
  rw [hid, show (μ / s) * (-y ^ (-1 : ℝ) + x ^ 2 / (1 + x)) =
      μ * (-(1 / s * y ^ (-1 : ℝ)) + 1 / s * (x ^ 2 / (1 + x))) by ring,
    Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le (-p))]
  have habs : |-(1 / s * y ^ (-1 : ℝ)) + 1 / s * (x ^ 2 / (1 + x))| ≤
      (τ ^ (-1 : ℝ) + (γ + 1) ^ 2 * τ ^ (-2 * α)) * s ^ (-p) := by
    have hnn1 : 0 ≤ 1 / s * y ^ (-1 : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 / s * (x ^ 2 / (1 + x)) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  dsimp only [C]
  exact mul_assoc |μ| (τ ^ (-1 : ℝ) + (γ + 1) ^ 2 * τ ^ (-2 * α)) (s ^ (-p)) ▸
    mul_le_mul_of_nonneg_left habs (abs_nonneg μ)

/-- First-order 2-term large-$s$ little-$o$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$
and $\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) -
\mu\bigl(\frac{1}{s} - \frac{\Gamma(\alpha + 1)}{\tau^\alpha s^{\alpha + 1}}\bigr) =
o\bigl(s^{-(\alpha + 1)}\bigr)$ as $s \to +\infty$. -/
theorem isLittleO_andradeRelaxationLaplace_sub_first_atTop (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)))) =o[atTop]
      fun s ↦ s ^ (-(α + 1)) := by
  let p : ℝ := min 2 (2 * α + 1)
  have hp_gt : α + 1 < p := lt_min (by linarith) (by linarith)
  refine (isBigO_andradeRelaxationLaplace_sub_first_atTop μ hτ hα0 hα1).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs h0
    exact absurd h0 (Real.rpow_pos_of_pos hs _).ne')]
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hp_gt)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [← Real.rpow_sub hs, show -(p - (α + 1)) = -p - -(α + 1) by ring]

/-- Specialization of the large-$s$ expansion of `andradeRelaxationLaplace` to $\alpha = 1/3$:
$\tilde{G}_{1/3}(s) - \mu\bigl(\frac{1}{s} - \frac{\Gamma(4/3)}{\tau^{1/3} s^{4/3}}\bigr) =
o(s^{-4/3})$ as $s \to +\infty$. -/
theorem isLittleO_andradeRelaxationLaplace_one_third_sub_first_atTop (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (fun s ↦ andradeRelaxationLaplace μ τ (1 / 3) s -
      μ * (1 / s - Real.Gamma (4 / 3) / (τ ^ (1 / 3 : ℝ) * s ^ (4 / 3 : ℝ)))) =o[atTop]
      fun s ↦ s ^ (-(4 / 3 : ℝ)) := by
  have h := isLittleO_andradeRelaxationLaplace_sub_first_atTop μ hτ (α := 1 / 3)
    (by norm_num) (by norm_num)
  simpa only [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] using h

/-- Section 4.2 repaired zero-side Tauberian deduction (`\label{G_a(t)_inv}`,
`\label{G_a(t)_t->0}`): if $\mu, \tau > 0$, $\alpha \in (0, 1)$, $G$ is nonnegative and
integrable on $(0, a]$ ($a > 0$), antitone on $(0, a)$, exponentially integrable on $(0, \infty)$ at
$s_0$, and $\mathcal{L}_{\mathbb{R}}\{G\}(s) = \tilde{G}_\alpha(s)$ for all sufficiently large
$s \ge s_1$, then $\lim_{t \to 0^+} G(t) = \mu$ and
$G(t) - \mu\bigl(1 - (t / \tau)^\alpha\bigr) = o(t^\alpha)$ as $t \to 0^+$. -/
theorem tendsto_zero_and_isLittleO_of_realLaplaceTransform_eq_andradeRelaxationLaplace
    {μ τ α a s₀ s₁ : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1)
    (ha : 0 < a) (hG0 : ∀ t ∈ Ioc (0 : ℝ) a, 0 ≤ G t) (hanti : AntitoneOn G (Ioo 0 a))
    (hG_int : IntegrableOn G (Ioc 0 a))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G t) (Ioi 0))
    (hLG : ∀ s ≥ s₁, LaplaceTransform.realLaplaceTransform G s =
      andradeRelaxationLaplace μ τ α s) :
    Tendsto G (𝓝[>] 0) (𝓝 μ) ∧
      (fun t ↦ G t - μ * (1 - (t / τ) ^ α)) =o[𝓝[>] 0] fun t ↦ t ^ α := by
  let c₁ : ℝ := μ * Real.Gamma (α + 1) / τ ^ α
  have hc₁ : 0 < c₁ := by
    have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hlap : (fun s : ℝ ↦ LaplaceTransform.realLaplaceTransform G s -
      (μ / s - c₁ * s ^ (-(α + 1)))) =o[atTop] fun s ↦ s ^ (-(α + 1)) := by
    refine (isLittleO_andradeRelaxationLaplace_sub_first_atTop μ hτ hα0 hα1).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop s₁, eventually_gt_atTop (0 : ℝ)] with s hs1 hs0
    rw [hLG s hs1, show μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1))) =
      μ / s - c₁ * s ^ (-(α + 1)) by
        dsimp only [c₁]
        rw [Real.rpow_neg hs0.le]
        field_simp [hs0.ne', (Real.rpow_pos_of_pos hτ α).ne',
          (Real.rpow_pos_of_pos hs0 (α + 1)).ne']]
  obtain ⟨hlim, heq⟩ :=
    tendsto_and_isEquivalent_sub_nhdsGT_of_realLaplaceTransform_atTop_of_antitone
      ha (by linarith : 1 < α + 1) hμ hc₁ hG0 hanti hG_int hint hlap
  refine ⟨hlim, ?_⟩
  have heq_clean : (fun t ↦ μ - G t) ~[𝓝[>] 0] fun t ↦ μ * (t / τ) ^ α := by
    refine heq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hγ_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    dsimp only [c₁]
    rw [add_sub_cancel_right, Real.div_rpow ht.le hτ.le]
    field_simp [hγ_ne, (Real.rpow_pos_of_pos hτ α).ne']
  have ho_sub : (fun t ↦ (μ - G t) - μ * (t / τ) ^ α) =o[𝓝[>] 0] fun t ↦ μ * (t / τ) ^ α :=
    heq_clean.isLittleO
  have ho_neg : (fun t ↦ G t - μ * (1 - (t / τ) ^ α)) =o[𝓝[>] 0] fun t ↦ μ * (t / τ) ^ α := by
    refine ho_sub.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards with t; ring
  refine ho_neg.trans_isBigO (IsBigO.of_bound (μ / τ ^ α) ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.div_rpow ht.le hτ.le,
    Real.norm_of_nonneg (mul_nonneg hμ.le (div_nonneg (Real.rpow_nonneg ht.le α)
      (Real.rpow_nonneg hτ.le α))),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le α)]
  have : μ * (t ^ α / τ ^ α) = μ / τ ^ α * t ^ α := by ring
  exact this.le

/-- Abelian verification of the first-order small-time Andrade expansion: if $\tau > 0$,
$\alpha > 0$, $\mathrm{e}^{-s_0 t} G(t)$ is integrable on $(0, \infty)$, and
$G(t) - \mu\bigl(1 - (t / \tau)^\alpha\bigr) = o(t^\alpha)$ as $t \to 0^+$, then
$\mathcal{L}_{\mathbb{R}}\{G\}(s) - \mu\bigl(\frac{1}{s} -
\frac{\Gamma(\alpha + 1)}{\tau^\alpha s^{\alpha + 1}}\bigr) = o(s^{-(\alpha + 1)})$ as
$s \to +\infty$. -/
theorem isLittleO_realLaplaceTransform_of_andrade_small_time_first {μ τ α s₀ : ℝ} {G : ℝ → ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α)
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G t) (Ioi 0))
    (hG : (fun t ↦ G t - μ * (1 - (t / τ) ^ α)) =o[𝓝[>] 0] fun t ↦ t ^ α) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform G s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)))) =o[atTop]
      fun s ↦ s ^ (-(α + 1)) := by
  let a : Fin 2 → ℝ := ![μ, -μ / τ ^ α]
  let b : Fin 2 → ℝ := ![0, α]
  have hb : ∀ k, -1 < b k := fun k ↦ by fin_cases k <;> dsimp [b] <;> linarith
  have hG' : (fun t ↦ G t - ∑ k : Fin 2, a k * t ^ b k) =o[𝓝[>] 0] fun t ↦ t ^ α := by
    refine hG.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.rpow_zero, Real.div_rpow ht.le hτ.le]
    ring
  refine (isLittleO_realLaplaceTransform_sub_sum_rpow hb (by linarith) hint hG').congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    Real.Gamma_one, Real.rpow_one]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hτ α).ne',
    (Real.rpow_pos_of_pos hs (α + 1)).ne']; ring

/-- Direct corollary for any continuous solution of `SatisfiesAndradeVolterraKernel` with
exponentially integrable tail: its unilateral Laplace transform automatically satisfies the
first-order large-$s$ expansion via `tendsto_volterra_first_order_error`. -/
theorem isLittleO_realLaplaceTransform_of_satisfiesAndradeVolterraKernel
    {μ τ α T s₀ : ℝ} {G : ℝ → ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hα : α ∈ Ioo 0 1) (hT : 0 < T)
    (hvol : SatisfiesAndradeVolterraKernel μ τ α G) (hcont : ContinuousOn G (Icc 0 T))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G t) (Ioi 0)) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform G s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)))) =o[atTop]
      fun s ↦ s ^ (-(α + 1)) := by
  have herr := tendsto_volterra_first_order_error hμ hτ hα hT hvol hcont
  have ho_div : (fun t ↦ G t - μ * (1 - (t / τ) ^ α)) =o[𝓝[>] 0] fun t ↦ (t / τ) ^ α :=
    (isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) α).ne')).mpr herr
  have ho : (fun t ↦ G t - μ * (1 - (t / τ) ^ α)) =o[𝓝[>] 0] fun t ↦ t ^ α := by
    refine ho_div.trans_isBigO (IsBigO.of_bound (τ ^ (-α)) ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.div_rpow ht.le hτ.le, Real.rpow_neg hτ.le, div_eq_mul_inv, mul_comm,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hτ.le α))
        (Real.rpow_nonneg ht.le α)),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le α)]
  exact isLittleO_realLaplaceTransform_of_andrade_small_time_first hτ hα.1 hint ho

/-- Exact 4-term large-$s$ Big-$O$ expansion of `andradeRelaxationLaplace`: for $\tau > 0$ and
$\alpha \in (0, 1)$,
$\tilde{G}_\alpha(s) - \mu\bigl(\frac{1}{s} - \frac{\Gamma(\alpha + 1)}{\tau^\alpha s^{\alpha + 1}}
+ \frac{\Gamma(\alpha + 1)^2}{\tau^{2\alpha} s^{2\alpha + 1}} - \frac{1}{\tau s^2}\bigr) =
O\bigl(s^{-\min(3\alpha + 1, \alpha + 2)}\bigr)$ as $s \to +\infty$. -/
theorem isBigO_andradeRelaxationLaplace_sub_second_atTop (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)) +
        Real.Gamma (α + 1) ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)) - 1 / (τ * s ^ 2))) =O[atTop]
      fun s ↦ s ^ (-min (3 * α + 1) (α + 2)) := by
  let γ : ℝ := Real.Gamma (α + 1)
  have hγ : 0 < γ := Real.Gamma_pos_of_pos (by linarith)
  let p : ℝ := min (3 * α + 1) (α + 2)
  let C : ℝ := |μ| * ((2 * γ + 1) * τ ^ (-(α + 1)) + (γ + 1) ^ 3 * τ ^ (-3 * α))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 1 τ⁻¹)] with s hs
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  let y : ℝ := s * τ
  have hy1 : 1 ≤ y := by
    dsimp only [y]
    have := mul_le_mul_of_nonneg_right ((le_max_right 1 τ⁻¹).trans hs) hτ.le
    rwa [inv_mul_cancel₀ hτ.ne'] at this
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  let x : ℝ := γ * y ^ (-α) + y ^ (-1 : ℝ)
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hy_le : y ^ (-1 : ℝ) ≤ y ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hx_le : x ≤ (γ + 1) * y ^ (-α) := by dsimp only [x]; linarith
  have ht1 : γ / (τ ^ α * s ^ (α + 1)) = (1 / s) * (γ * y ^ (-α)) := by
    dsimp only [y]
    rw [Real.mul_rpow hs0.le hτ.le, Real.rpow_neg hs0.le, Real.rpow_neg hτ.le,
      show s ^ (α + 1) = s * s ^ α by rw [Real.rpow_add_one hs0.ne', mul_comm]]
    field_simp [hs0.ne', (Real.rpow_pos_of_pos hτ α).ne', (Real.rpow_pos_of_pos hs0 α).ne']
  have ht2 : γ ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)) = (1 / s) * (γ ^ 2 * y ^ (-2 * α)) := by
    dsimp only [y]
    rw [Real.mul_rpow hs0.le hτ.le, show -2 * α = -(2 * α) by ring, Real.rpow_neg hs0.le,
      Real.rpow_neg hτ.le, show s ^ (2 * α + 1) = s * s ^ (2 * α) by
        rw [Real.rpow_add_one hs0.ne', mul_comm]]
    field_simp [hs0.ne', (Real.rpow_pos_of_pos hτ (2 * α)).ne',
      (Real.rpow_pos_of_pos hs0 (2 * α)).ne']
  have ht3 : 1 / (τ * s ^ 2) = (1 / s) * y ^ (-1 : ℝ) := by
    dsimp only [y]; rw [Real.rpow_neg_one]; field_simp [hs0.ne', hτ.ne']
  have hx_sq : x ^ 2 = γ ^ 2 * y ^ (-2 * α) + 2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ) := by
    have hp1 : (y ^ (-α)) ^ 2 = y ^ (-2 * α) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hy0.le, show -α * 2 = -2 * α by ring]
    have hp2 : y ^ (-α) * y ^ (-1 : ℝ) = y ^ (-(α + 1)) := by
      rw [← Real.rpow_add hy0, show -α + -1 = -(α + 1) by ring]
    have hp3 : (y ^ (-1 : ℝ)) ^ 2 = y ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hy0.le]; norm_num
    calc x ^ 2 = γ ^ 2 * (y ^ (-α)) ^ 2 + 2 * γ * (y ^ (-α) * y ^ (-1 : ℝ)) +
          (y ^ (-1 : ℝ)) ^ 2 := by dsimp only [x]; ring
      _ = γ ^ 2 * y ^ (-2 * α) + 2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ) := by rw [hp1, hp2, hp3]
  have hid : andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - γ / (τ ^ α * s ^ (α + 1)) +
        γ ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)) - 1 / (τ * s ^ 2)) =
      (μ / s) * (2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ) - x ^ 3 / (1 + x)) := by
    rw [andradeRelaxationLaplace_eq_div_rpow_neg μ hτ α hs0, ht1, ht2, ht3]
    change (μ / s) * (1 / (1 + γ * y ^ (-α) + y ^ (-1 : ℝ))) -
      μ * (1 / s - 1 / s * (γ * y ^ (-α)) + 1 / s * (γ ^ 2 * y ^ (-2 * α)) -
        1 / s * y ^ (-1 : ℝ)) = _
    rw [show 1 + γ * y ^ (-α) + y ^ (-1 : ℝ) = 1 + x by dsimp only [x]; ring]
    have h1 : 1 / (1 + x) = 1 - x + x ^ 2 - x ^ 3 / (1 + x) := by
      have hcub := one_div_one_add_sub_cubic_eq (x := x) (by linarith)
      rw [neg_div] at hcub; linarith
    rw [h1, hx_sq]; dsimp only [x]; ring
  have hy_2_le : y ^ (-2 : ℝ) ≤ y ^ (-(α + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hs_yα1 : (1 / s) * ((2 * γ + 1) * y ^ (-(α + 1))) ≤
      (2 * γ + 1) * τ ^ (-(α + 1)) * s ^ (-p) := by
    have hexp : (1 / s) * ((2 * γ + 1) * y ^ (-(α + 1))) =
        (2 * γ + 1) * τ ^ (-(α + 1)) * s ^ (-(α + 2)) := by
      dsimp only [y]
      rw [Real.mul_rpow hs0.le hτ.le, one_div, ← Real.rpow_neg_one s]
      calc s ^ (-1 : ℝ) * ((2 * γ + 1) * (s ^ (-(α + 1)) * τ ^ (-(α + 1)))) =
            (2 * γ + 1) * τ ^ (-(α + 1)) * (s ^ (-1 : ℝ) * s ^ (-(α + 1))) := by ring
        _ = (2 * γ + 1) * τ ^ (-(α + 1)) * s ^ (-(α + 2)) := by
            rw [← Real.rpow_add hs0, show (-1 : ℝ) + -(α + 1) = -(α + 2) by ring]
    rw [hexp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs1 (neg_le_neg (min_le_right _ _))) (by positivity)
  have hs_x3 : (1 / s) * (x ^ 3 / (1 + x)) ≤ (γ + 1) ^ 3 * τ ^ (-3 * α) * s ^ (-p) := by
    have hx3 : x ^ 3 / (1 + x) ≤ (γ + 1) ^ 3 * y ^ (-3 * α) := by
      calc x ^ 3 / (1 + x) ≤ x ^ 3 := div_le_self (pow_nonneg hx0.le 3) (by linarith)
        _ ≤ ((γ + 1) * y ^ (-α)) ^ 3 := pow_le_pow_left₀ hx0.le hx_le 3
        _ = (γ + 1) ^ 3 * y ^ (-3 * α) := by
            rw [mul_pow, ← Real.rpow_natCast (y ^ (-α)) 3, Nat.cast_ofNat, ← Real.rpow_mul hy0.le,
              show -α * 3 = -3 * α by ring]
    have hexp : (1 / s) * ((γ + 1) ^ 3 * y ^ (-3 * α)) =
        (γ + 1) ^ 3 * τ ^ (-3 * α) * s ^ (-(3 * α + 1)) := by
      dsimp only [y]
      rw [Real.mul_rpow hs0.le hτ.le, one_div, ← Real.rpow_neg_one s]
      calc s ^ (-1 : ℝ) * ((γ + 1) ^ 3 * (s ^ (-3 * α) * τ ^ (-3 * α))) =
            (γ + 1) ^ 3 * τ ^ (-3 * α) * (s ^ (-1 : ℝ) * s ^ (-3 * α)) := by ring
        _ = (γ + 1) ^ 3 * τ ^ (-3 * α) * s ^ (-(3 * α + 1)) := by
            rw [← Real.rpow_add hs0, show (-1 : ℝ) + -3 * α = -(3 * α + 1) by ring]
    calc (1 / s) * (x ^ 3 / (1 + x))
        ≤ (1 / s) * ((γ + 1) ^ 3 * y ^ (-3 * α)) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
      _ = (γ + 1) ^ 3 * τ ^ (-3 * α) * s ^ (-(3 * α + 1)) := hexp
      _ ≤ (γ + 1) ^ 3 * τ ^ (-3 * α) * s ^ (-p) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hs1 (neg_le_neg (min_le_left _ _))) (by positivity)
  change ‖andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - γ / (τ ^ α * s ^ (α + 1)) +
        γ ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)) - 1 / (τ * s ^ 2))‖ ≤ C * ‖s ^ (-p)‖
  rw [hid, show (μ / s) * (2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ) - x ^ 3 / (1 + x)) =
      μ * ((1 / s) * (2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ)) -
        (1 / s) * (x ^ 3 / (1 + x))) by ring,
    Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le (-p))]
  have h_mid : (1 / s) * (2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ)) ≤
      (2 * γ + 1) * τ ^ (-(α + 1)) * s ^ (-p) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hs_yα1
  have habs : |(1 / s) * (2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ)) -
      (1 / s) * (x ^ 3 / (1 + x))| ≤
      ((2 * γ + 1) * τ ^ (-(α + 1)) + (γ + 1) ^ 3 * τ ^ (-3 * α)) * s ^ (-p) := by
    have hnn1 : 0 ≤ (1 / s) * (2 * γ * y ^ (-(α + 1)) + y ^ (-2 : ℝ)) := by positivity
    have hnn2 : 0 ≤ (1 / s) * (x ^ 3 / (1 + x)) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  dsimp only [C]
  exact mul_assoc |μ| ((2 * γ + 1) * τ ^ (-(α + 1)) + (γ + 1) ^ 3 * τ ^ (-3 * α)) (s ^ (-p)) ▸
    mul_le_mul_of_nonneg_left habs (abs_nonneg μ)

/-- In the sub-Newtonian fractional regime $\alpha \in (0, 1/2)$ where $2\alpha + 1 < 2$, the
3-term large-$s$ expansion of `andradeRelaxationLaplace` satisfies
$\tilde{G}_\alpha(s) - \mu\bigl(\frac{1}{s} - \frac{\Gamma(\alpha + 1)}{\tau^\alpha s^{\alpha + 1}}
+ \frac{\Gamma(\alpha + 1)^2}{\tau^{2\alpha} s^{2\alpha + 1}}\bigr) =
o\bigl(s^{-(2\alpha + 1)}\bigr)$ as $s \to +\infty$. -/
theorem isLittleO_andradeRelaxationLaplace_sub_three_term_atTop (μ : ℝ) {τ α : ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)) +
        Real.Gamma (α + 1) ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)))) =o[atTop]
      fun s ↦ s ^ (-(2 * α + 1)) := by
  let p : ℝ := min (3 * α + 1) (α + 2)
  have hp_gt : 2 * α + 1 < p := lt_min (by linarith) (by linarith)
  have h1 : (fun s ↦ andradeRelaxationLaplace μ τ α s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)) +
        Real.Gamma (α + 1) ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)) - 1 / (τ * s ^ 2))) =o[atTop]
      fun s ↦ s ^ (-(2 * α + 1)) := by
    refine (isBigO_andradeRelaxationLaplace_sub_second_atTop μ hτ hα0 (by linarith)).trans_isLittleO
      ?_
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs h0
      exact absurd h0 (Real.rpow_pos_of_pos hs _).ne')]
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hp_gt)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [← Real.rpow_sub hs, show -(p - (2 * α + 1)) = -p - -(2 * α + 1) by ring]
  have h2 : (fun s : ℝ ↦ -(μ / (τ * s ^ 2))) =o[atTop] fun s ↦ s ^ (-(2 * α + 1)) := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs h0
      exact absurd h0 (Real.rpow_pos_of_pos hs _).ne')]
    have hlim : Tendsto (fun s : ℝ ↦ -(μ / τ) * s ^ (-(1 - 2 * α))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 2 * α)).const_mul (-(μ / τ))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hs2 : s ^ 2 = s ^ (2 : ℝ) := (Real.rpow_natCast s 2).symm
    have hpow_div : s ^ (2 * α + 1) / s ^ (2 : ℝ) = s ^ (-(1 - 2 * α)) := by
      rw [← Real.rpow_sub hs, show 2 * α + 1 - 2 = -(1 - 2 * α) by ring]
    rw [← hpow_div, Real.rpow_neg hs.le, div_inv_eq_mul, hs2]
    ring
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with s; ring

/-- Abelian verification of the repaired 4-term small-time Andrade expansion: if $\tau > 0$,
$\alpha > 0$, $\mathrm{e}^{-s_0 t} G(t)$ is integrable on $(0, \infty)$, and
$G(t) - \mu\bigl(1 - (t / \tau)^\alpha - t / \tau +
\frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha + 1)} (t / \tau)^{2\alpha}\bigr) =
o(t^{\max(1, 2\alpha)})$ as $t \to 0^+$, then
$\mathcal{L}_{\mathbb{R}}\{G\}(s) - \mu\bigl(\frac{1}{s} -
\frac{\Gamma(\alpha + 1)}{\tau^\alpha s^{\alpha + 1}} +
\frac{\Gamma(\alpha + 1)^2}{\tau^{2\alpha} s^{2\alpha + 1}} - \frac{1}{\tau s^2}\bigr) =
o\bigl(s^{-(\max(1, 2\alpha) + 1)}\bigr)$ as $s \to +\infty$. -/
theorem isLittleO_realLaplaceTransform_of_andrade_small_time_second {μ τ α s₀ : ℝ} {G : ℝ → ℝ}
    (hτ : 0 < τ) (hα0 : 0 < α)
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G t) (Ioi 0))
    (hG : (fun t ↦ G t - μ * (1 - (t / τ) ^ α - t / τ +
      Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α + 1) * (t / τ) ^ (2 * α))) =o[𝓝[>] 0]
      fun t ↦ t ^ max (1 : ℝ) (2 * α)) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform G s -
      μ * (1 / s - Real.Gamma (α + 1) / (τ ^ α * s ^ (α + 1)) +
        Real.Gamma (α + 1) ^ 2 / (τ ^ (2 * α) * s ^ (2 * α + 1)) - 1 / (τ * s ^ 2))) =o[atTop]
      fun s ↦ s ^ (-(max (1 : ℝ) (2 * α) + 1)) := by
  let a : Fin 4 → ℝ :=
    ![μ, -μ / τ ^ α, μ * Real.Gamma (1 + α) ^ 2 / (Real.Gamma (2 * α + 1) * τ ^ (2 * α)), -μ / τ]
  let b : Fin 4 → ℝ := ![0, α, 2 * α, 1]
  have hb : ∀ k, -1 < b k := fun k ↦ by fin_cases k <;> dsimp [b] <;> linarith
  have hB : -1 < max (1 : ℝ) (2 * α) := by linarith [le_max_left (1 : ℝ) (2 * α)]
  have hG' : (fun t ↦ G t - ∑ k : Fin 4, a k * t ^ b k) =o[𝓝[>] 0]
      fun t ↦ t ^ max (1 : ℝ) (2 * α) := by
    refine hG.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Fin.sum_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.rpow_zero, Real.rpow_one, Real.div_rpow ht.le hτ.le]
    ring
  have hΓ2α1 : Real.Gamma (2 * α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine (isLittleO_realLaplaceTransform_sub_sum_rpow hb hB hint hG').congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Fin.sum_univ_four, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_add, Real.Gamma_one, Real.rpow_one]
  have hγ2 : Real.Gamma (1 + 1) = 1 := by norm_num
  have hs2 : s ^ (1 + 1 : ℝ) = s ^ 2 := by norm_num
  rw [hγ2, hs2, add_comm 1 α]
  field_simp [hs.ne', hτ.ne', hΓ2α1, (Real.rpow_pos_of_pos hτ α).ne',
    (Real.rpow_pos_of_pos hτ (2 * α)).ne', (Real.rpow_pos_of_pos hs (α + 1)).ne',
    (Real.rpow_pos_of_pos hs (2 * α + 1)).ne']; ring

/-- Discrepancy witness for `\label{G_a(t)_t->0_general}`: for $\mu \ne 0$ and
$\alpha \in (0, 1) \setminus \{1/2\}$ with $4 \alpha^2 - 2 \alpha - 1 \ne 0$ (in particular for
every $\alpha \in (0, 1/2)$ such as $\alpha = 1/3$, where $\Gamma(2\alpha - 1) < 0$), the
repaired second-order small-time coefficient
$\mu \frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha + 1)}$ differs from the printed expression
$\mu \frac{\Gamma(1 + \alpha)^2}{\Gamma(2\alpha - 1)}$. -/
theorem andradeSecondSmallTimeCoeff_ne_printed {μ α : ℝ}
    (hμ : μ ≠ 0) (hα0 : 0 < α) (hα_half : α ≠ 1 / 2)
    (hquad : 4 * α ^ 2 - 2 * α - 1 ≠ 0) :
    μ * Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α + 1) ≠
      μ * Real.Gamma (1 + α) ^ 2 / Real.Gamma (2 * α - 1) := by
  intro heq
  have h2α1_ne : 2 * α - 1 ≠ 0 := fun h ↦ hα_half (by linarith)
  have hrec1 : Real.Gamma (2 * α) = (2 * α - 1) * Real.Gamma (2 * α - 1) := by
    simpa only [show 2 * α - 1 + 1 = 2 * α by ring] using Real.Gamma_add_one h2α1_ne
  have hrec2 : Real.Gamma (2 * α + 1) = (2 * α) * Real.Gamma (2 * α) :=
    Real.Gamma_add_one (by linarith)
  have hΓ2α_pos : 0 < Real.Gamma (2 * α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ_plus_ne : Real.Gamma (2 * α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ_minus_ne : Real.Gamma (2 * α - 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hrec1; exact hΓ2α_pos.ne' hrec1
  have hnum_ne : μ * Real.Gamma (1 + α) ^ 2 ≠ 0 :=
    mul_ne_zero hμ (pow_ne_zero 2 (Real.Gamma_pos_of_pos (by linarith)).ne')
  have hGamma_eq : Real.Gamma (2 * α - 1) = Real.Gamma (2 * α + 1) :=
    mul_left_cancel₀ hnum_ne ((div_eq_div_iff hΓ_plus_ne hΓ_minus_ne).mp heq)
  rw [hrec2, hrec1] at hGamma_eq
  have hprod : 1 = 2 * α * (2 * α - 1) := by
    apply mul_right_cancel₀ hΓ_minus_ne; linarith
  exact hquad (by linarith)

/-- Concrete specialization of `andradeSecondSmallTimeCoeff_ne_printed` at $\alpha = 1/3$:
$\mu \frac{\Gamma(4/3)^2}{\Gamma(5/3)} \ne \mu \frac{\Gamma(4/3)^2}{\Gamma(-1/3)}$ for every
$\mu \ne 0$. -/
theorem andradeSecondSmallTimeCoeff_one_third_ne_printed {μ : ℝ} (hμ : μ ≠ 0) :
    μ * Real.Gamma (1 + (1 / 3 : ℝ)) ^ 2 / Real.Gamma (2 * (1 / 3 : ℝ) + 1) ≠
      μ * Real.Gamma (1 + (1 / 3 : ℝ)) ^ 2 / Real.Gamma (2 * (1 / 3 : ℝ) - 1) :=
  andradeSecondSmallTimeCoeff_ne_printed hμ (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2408_06369
