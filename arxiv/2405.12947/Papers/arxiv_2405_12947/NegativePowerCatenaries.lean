module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.MaximalSolutions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Negative-Power Circle Catenaries and Inversion Symmetry

This module establishes the qualitative and asymptotic classification of maximal symmetric
initial-value solutions `maxPowerSol α r₀` in the negative-exponent regimes $\alpha \in (-1, 0)$
and $\alpha \le -1$, together with the inversion symmetry at $\alpha = -2$, in Lean with standard
axioms:

1. **Second-derivative identity and concavity threshold**: along `r = maxPowerSol α r₀`
   ($0 < r_0$, $r_0 \ne 1$), `mul_deriv_deriv_maxPowerSol_eq` combines the Euler--Lagrange ODE
   with the first integral `power_first_integral` to express $r''(s)$ purely in terms of $r(s)$ and
   $r_0$. This yields local strict concavity $r''(0) < 0$ whenever $r_0 > 1$ and
   $(\alpha + 1) r_0 < 1$ (`deriv_deriv_maxPowerSol_zero_neg`), and global strict concavity on
   `maxPowerDomain α r₀` whenever $r(s) > 1$ and either $\alpha \le -2$ or
   $r_0 \le 2 / (\alpha + 2)$ (`strictConcaveOn_maxPowerSol_of_le_threshold`).
2. **Saddle-equilibrium regime $\alpha \in (-1, 0)$ (Theorem `\label{t4}`)**: besides the unique
   constant circular solution $r(s) = 1 / (1 + \alpha)$ (`isPowerCatenaryODE_const_iff`), every
   non-constant maximal symmetric solution has bounded domain $(-s_1, s_1)$:
   - `theorem_t4_interior` ($0 < r_0 < 1$): strictly convex, $r(s) \to 1$ as $s \to \pm s_1$,
     $r'(s) \to +\infty$ as $s \to s_1^-$ and $r'(s) \to -\infty$ as $s \to (-s_1)^+$, and
     orthogonal intersection with `unitCircle` at both endpoints.
   - `theorem_t4_middle` ($1 < r_0 < 1 / (1 + \alpha)$): strictly decreasing on $[0, s_1)$ and
     strictly increasing on $(-s_1, 0]$, locally concave at $s = 0$ (and globally strictly concave
     when $r_0 \le 2 / (\alpha + 2)$), $r(s) \to 1$ as $s \to \pm s_1$, $r'(s) \to -\infty$ as
     $s \to s_1^-$ and $r'(s) \to +\infty$ as $s \to (-s_1)^+$, and orthogonal intersection with
     `unitCircle` at both endpoints.
   - `theorem_t4_exterior` ($1 / (1 + \alpha) < r_0$): strictly convex, finite blow-up interval
     $(-s_1, s_1)$ proved via `power_quadrature_of_deriv_pos` and integrability of
     $u^{-(2 + \alpha)}$ on $[M_0, \infty)$, with $r(s) \to +\infty$ at $\pm s_1$ and
     $r'(s) \to \pm\infty$ at $\pm s_1$.
3. **No-equilibrium regime $\alpha \le -1$ (Theorem `\label{t6}`)**: `theorem_t6_interior`
   ($0 < r_0 < 1$) and `theorem_t6_exterior` ($1 < r_0$), establishing bounded symmetric domains
   $(-s_1, s_1)$, convexity/concavity and monotonicity properties, endpoint limits at $\pm s_1$,
   and orthogonal intersection with `unitCircle`.
4. **Inversion symmetry at $\alpha = -2$ (Corollary after Theorem `\label{t6}`)**:
   `isPowerCatenaryODE_neg_two_inv`, `maxPowerDomain_neg_two_inv`, and `maxPowerSol_neg_two_inv`
   showing that circle inversion $r \mapsto r^{-1}$ preserves solutions of `IsPowerCatenaryODE (-2)`
   and identifies `maxPowerSol (-2) r₀ s` with `(maxPowerSol (-2) r₀⁻¹ s)⁻¹`.

## Main declarations

- `Papers.arxiv_2405_12947.mul_deriv_deriv_maxPowerSol_eq`,
  `Papers.arxiv_2405_12947.strictConcaveOn_maxPowerSol_of_le_threshold`,
  `Papers.arxiv_2405_12947.deriv_deriv_maxPowerSol_zero_neg`
- `Papers.arxiv_2405_12947.theorem_t4_interior`,
  `Papers.arxiv_2405_12947.theorem_t4_middle`,
  `Papers.arxiv_2405_12947.theorem_t4_exterior`
- `Papers.arxiv_2405_12947.theorem_t6_interior`,
  `Papers.arxiv_2405_12947.theorem_t6_exterior`
- `Papers.arxiv_2405_12947.isPowerCatenaryODE_neg_two_inv`,
  `Papers.arxiv_2405_12947.maxPowerDomain_neg_two_inv`,
  `Papers.arxiv_2405_12947.maxPowerSol_neg_two_inv`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*), Section `\label{s3}` (lines 426--499):
- Theorem `\label{t4}` (lines 428--446): `theorem_t4_interior`, `theorem_t4_middle`, and
  `theorem_t4_exterior`.
- Theorem `\label{t6}` (lines 470--476): `theorem_t6_interior` and `theorem_t6_exterior`.
- Inversion Corollary (lines 488--491): `isPowerCatenaryODE_neg_two_inv`,
  `maxPowerDomain_neg_two_inv`, and `maxPowerSol_neg_two_inv`.

## Formalization Notes

- **Signed derivative limits at $\pm s_1$ (Theorem `\label{t4}`, lines 429--443)**: in
  `arXiv:2405.12947v1`, Theorem `\label{t4}` writes $\lim_{s\to\pm s_1} r'(s) = \infty$ without
  distinguishing the sign at the left endpoint $-s_1$ (or at $+s_1$ in the middle regime). By even
  symmetry $r(-s) = r(s)$, $r'$ is odd ($r'(-s) = -r'(s)$), so $r'(s) \to +\infty$ as $s \to s_1^-$
  and $r'(s) \to -\infty$ as $s \to (-s_1)^+$ when $r_0 \in (0, 1) \cup (1/(1 + \alpha), \infty)$,
  whereas $r'(s) \to -\infty$ as $s \to s_1^-$ and $r'(s) \to +\infty$ as $s \to (-s_1)^+$ when
  $1 < r_0 < 1/(1 + \alpha)$.
- **Local vs. global concavity threshold (Theorem `\label{t4}`(1), line 431, and Theorem
  `\label{t6}`, line 471)**: in `arXiv:2405.12947v1`, the source states that $r$ is globally concave
  when $1 < r_0 < 1/(1 + \alpha)$ (for $\alpha \in (-1, 0)$) and whenever $r_0 > 1$ (for
  $\alpha \le -1$). From the algebraic second-derivative identity `mul_deriv_deriv_maxPowerSol_eq`,
  $r''(0) < 0$ holds locally whenever $r_0 > 1$ and $(\alpha + 1) r_0 < 1$, whereas global strict
  concavity $r''(s) < 0$ on $(-s_1, s_1)$ holds if and only if $\alpha \le -2$ or
  $r_0 \le 2 / (\alpha + 2)$ (since for $r_0 > 2 / (\alpha + 2)$, $r''(s)$ changes sign before
  $r(s)$ reaches $1$ as $|r'(s)| \to \infty$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2405_12947

/-! ### 1. Algebraic Second-Derivative Identity and Concavity Criteria -/

/-- **Algebraic second-derivative identity along maximal IVP solutions**: combining the
$\alpha$-power Euler--Lagrange equation with the conserved first integral `power_first_integral`
eliminates $r'(s)^2$ in favor of $r(s)$ and $r_0$. -/
theorem mul_deriv_deriv_maxPowerSol_eq {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    maxPowerSol α r₀ s * (maxPowerSol α r₀ s - 1) * (r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) *
        deriv (deriv (maxPowerSol α r₀)) s =
      maxPowerSol α r₀ s ^ 2 *
        (((α + 2) * maxPowerSol α r₀ s - 2) * maxPowerSol α r₀ s ^ 2 *
            |maxPowerSol α r₀ s - 1| ^ (2 * α) -
          (maxPowerSol α r₀ s - 1) * (r₀ ^ 2 * |r₀ - 1| ^ (2 * α))) := by
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1
  have hode := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).2 s hs
  have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
    (isPreconnected_maxPowerDomain α r₀) hivp hs
  linear_combination (r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) * hode +
    ((α + 2) * maxPowerSol α r₀ s - 2) * hfi

private lemma hasDerivAt_sq_mul_rpow_sub_one {α u : ℝ} (hu1 : 1 < u) :
    HasDerivAt (fun w : ℝ ↦ w ^ 2 * (w - 1) ^ (2 * α))
      (2 * u * (u - 1) ^ (2 * α - 1) * ((α + 1) * u - 1)) u := by
  have hsub_pos : 0 < u - 1 := sub_pos.mpr hu1
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * u) u := by
    simpa [sq] using ((hasDerivAt_id u).fun_mul (hasDerivAt_id u)).congr_deriv
      (by simp only [id_eq]; ring)
  have hrpow : HasDerivAt (fun w : ℝ ↦ (w - 1) ^ (2 * α))
      (2 * α * (u - 1) ^ (2 * α - 1)) u := by
    simpa using ((hasDerivAt_id u).sub_const 1).rpow_const (Or.inl hsub_pos.ne')
  refine (hsq.fun_mul hrpow).congr_deriv ?_
  rw [Real.rpow_sub_one hsub_pos.ne' (2 * α)]
  field_simp [hsub_pos.ne']
  ring

private lemma strictAntiOn_potential_of_sub_lt_one {α a b : ℝ} (ha : 1 < a)
    (hsub : ∀ u ∈ Icc a b, (α + 1) * u < 1) :
    StrictAntiOn (fun u : ℝ ↦ u ^ 2 * |u - 1| ^ (2 * α)) (Icc a b) := by
  refine (strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun u hu ↦ (hasDerivAt_sq_mul_rpow_sub_one (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_).congr fun u hu ↦ by
      dsimp only; rw [abs_of_pos (sub_pos.mpr (ha.trans_le hu.1))]
  rw [interior_Icc] at hu
  rw [(hasDerivAt_sq_mul_rpow_sub_one (ha.trans hu.1)).deriv]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos two_pos (zero_lt_one.trans (ha.trans hu.1)))
      (Real.rpow_pos_of_pos (sub_pos.mpr (ha.trans hu.1)) (2 * α - 1)))
    (sub_neg.mpr (hsub u (Ioo_subset_Icc_self hu)))

private lemma potential_le_of_mem_uIcc {α r₀ s y : ℝ}
    (hr1 : 1 < r₀) (hs : s ∈ maxPowerDomain α r₀)
    (hy : y ∈ uIcc (maxPowerSol α r₀ 0) (maxPowerSol α r₀ s)) :
    r₀ ^ 2 * |r₀ - 1| ^ (2 * α) ≤ y ^ 2 * |y - 1| ^ (2 * α) := by
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne'
  have hsub_uIcc : uIcc 0 s ⊆ maxPowerDomain α r₀ :=
    (isPreconnected_maxPowerDomain α r₀).ordConnected.uIcc_subset
      (zero_mem_maxPowerDomain hr0 hr1.ne') hs
  obtain ⟨t, ht_uIcc, hrt⟩ := intermediate_value_uIcc
    ((isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).1.continuousOn.mono
      hsub_uIcc) hy
  have htD : t ∈ maxPowerDomain α r₀ := hsub_uIcc ht_uIcc
  have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
    (isPreconnected_maxPowerDomain α r₀) hivp htD
  have hC₀_pos : 0 < r₀ ^ 2 * |r₀ - 1| ^ (2 * α) :=
    mul_pos (sq_pos_of_pos hr0) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1.ne')) _)
  have hrt_sq_pos : 0 < maxPowerSol α r₀ t ^ 2 :=
    sq_pos_of_pos (zero_lt_one.trans (one_lt_maxPowerSol hr1 htD))
  rw [← hrt]; by_contra hlt_pot; push Not at hlt_pot
  have hneg := mul_neg_of_pos_of_neg hrt_sq_pos (sub_neg.mpr hlt_pot)
  linarith [mul_nonneg (sq_nonneg (deriv (maxPowerSol α r₀) t)) hC₀_pos.le]

private lemma maxPowerSol_le_init_of_one_lt {α r₀ : ℝ}
    (hr1 : 1 < r₀) (hsub : (α + 1) * r₀ < 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    1 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s ≤ r₀ := by
  refine ⟨one_lt_maxPowerSol hr1 hs, ?_⟩
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  obtain ⟨δ, hδ, hδ_sub⟩ : ∃ δ > 0, ∀ u ∈ Icc r₀ (r₀ + δ), (α + 1) * u < 1 := by
    by_cases hα1 : α + 1 ≤ 0
    · exact ⟨1, zero_lt_one, fun u hu ↦ by have : 0 < u := hr0.trans_le hu.1; nlinarith⟩
    · push Not at hα1
      refine ⟨(1 - (α + 1) * r₀) / (2 * (α + 1)), div_pos (by linarith) (by positivity),
        fun u hu ↦ ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hu.2 hα1.le
      have hcalc : (α + 1) * (r₀ + (1 - (α + 1) * r₀) / (2 * (α + 1))) =
          ((α + 1) * r₀ + 1) / 2 := by field_simp [hα1.ne']; ring
      linarith
  have hanti := strictAntiOn_potential_of_sub_lt_one hr1 hδ_sub
  by_contra hgt; push Not at hgt
  let y : ℝ := min (maxPowerSol α r₀ s) (r₀ + δ)
  have hy_gt : r₀ < y := lt_min hgt (by linarith)
  have hpot_ge := potential_le_of_mem_uIcc hr1 hs
    (by rw [maxPowerSol_zero, uIcc_of_le hgt.le]; exact ⟨hy_gt.le, min_le_left _ _⟩)
  have hpot_lt := hanti ⟨le_rfl, by linarith⟩ ⟨hy_gt.le, min_le_right _ _⟩ hy_gt
  linarith

/-- **Local strict concavity at $s = 0$**: whenever $r_0 > 1$ and $(\alpha + 1) r_0 < 1$, the
second derivative of `maxPowerSol α r₀` at $s = 0$ is strictly negative. -/
theorem deriv_deriv_maxPowerSol_zero_neg {α r₀ : ℝ}
    (hr1 : 1 < r₀) (hsub : (α + 1) * r₀ < 1) :
    deriv (deriv (maxPowerSol α r₀)) 0 < 0 := by
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  obtain ⟨h0D, hode, hr0_eq, hdr0, _⟩ :=
    (isPowerCatenaryIVP_iff).mp (isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne')
  have heq := (isPowerCatenaryODE_iff.mp hode).2 0 h0D
  rw [hr0_eq, hdr0] at heq
  have hprod_pos : 0 < r₀ * (r₀ - 1) := mul_pos hr0 (sub_pos.mpr hr1)
  have hterm := mul_neg_of_neg_of_pos (sub_neg.mpr hsub) (sq_pos_of_pos hr0)
  by_contra hge; push Not at hge
  linarith [mul_nonneg hprod_pos.le hge]

/-- **Global strict concavity below the threshold $r_0 \le 2 / (\alpha + 2)$**: whenever
$r(s) > 1$ on `maxPowerDomain α r₀` and either $\alpha \le -2$ or $r_0 \le 2 / (\alpha + 2)$
(with $\alpha + 2 > 0$), $r''(s) < 0$ everywhere on `maxPowerDomain α r₀` and `maxPowerSol α r₀`
is strictly concave on `maxPowerDomain α r₀`. -/
theorem strictConcaveOn_maxPowerSol_of_le_threshold {α r₀ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    (hgt1 : ∀ s ∈ maxPowerDomain α r₀, 1 < maxPowerSol α r₀ s)
    (hthresh : α ≤ -2 ∨ (0 < α + 2 ∧ r₀ ≤ 2 / (α + 2))) :
    (∀ s ∈ maxPowerDomain α r₀, deriv (deriv (maxPowerSol α r₀)) s < 0) ∧
      StrictConcaveOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) := by
  have hr0_gt1 : 1 < r₀ := by
    simpa [maxPowerSol_zero] using hgt1 0 (zero_mem_maxPowerDomain hr0 hr1)
  have hsub : (α + 1) * r₀ < 1 := by
    rcases hthresh with hα | ⟨hα2, hle⟩
    · nlinarith
    · have := (le_div_iff₀' hα2).mp hle; linarith
  have hd2_neg : ∀ s ∈ maxPowerDomain α r₀, deriv (deriv (maxPowerSol α r₀)) s < 0 := by
    intro s hs
    obtain ⟨hrs_gt1, hrs_le⟩ := maxPowerSol_le_init_of_one_lt hr0_gt1 hsub hs
    have hrs_pos : 0 < maxPowerSol α r₀ s := zero_lt_one.trans hrs_gt1
    have hcoeff_le : (α + 2) * maxPowerSol α r₀ s - 2 ≤ 0 := by
      rcases hthresh with hα | ⟨hα2, hle⟩
      · nlinarith
      · have := mul_le_mul_of_nonneg_left hrs_le hα2.le
        have := (le_div_iff₀' hα2).mp hle; linarith
    have hid := mul_deriv_deriv_maxPowerSol_eq hr0 hr1 hs
    have hC₀_pos : 0 < r₀ ^ 2 * |r₀ - 1| ^ (2 * α) :=
      mul_pos (sq_pos_of_pos hr0) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1)) _)
    have hlhs_pos := mul_pos (mul_pos hrs_pos (sub_pos.mpr hrs_gt1)) hC₀_pos
    have hterm1 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hcoeff_le (sq_nonneg (maxPowerSol α r₀ s)))
      (Real.rpow_nonneg (abs_nonneg (maxPowerSol α r₀ s - 1)) (2 * α))
    have hterm2 := mul_pos (sub_pos.mpr hrs_gt1) hC₀_pos
    have hrhs_neg := mul_neg_of_pos_of_neg (sq_pos_of_pos hrs_pos) (by linarith :
      ((α + 2) * maxPowerSol α r₀ s - 2) * maxPowerSol α r₀ s ^ 2 *
          |maxPowerSol α r₀ s - 1| ^ (2 * α) -
        (maxPowerSol α r₀ s - 1) * (r₀ ^ 2 * |r₀ - 1| ^ (2 * α)) < 0)
    by_contra hge; push Not at hge
    linarith [mul_nonneg hlhs_pos.le hge]
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1
  exact ⟨hd2_neg, strictConcaveOn_of_deriv2_neg' (isPreconnected_maxPowerDomain α r₀).convex
    (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).1.continuousOn hd2_neg⟩

/-! ### 2. Differentiability, Monotonicity, and Endpoint Limit Helpers -/

private lemma differentiableAt_deriv_of_contDiffOn_two {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (hc2 : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s := by
  have hcd : ContDiffAt ℝ ((1 : ℕ) + 1) f s := hc2.contDiffAt (hI.mem_nhds hs)
  obtain ⟨f', ⟨u, hu, hfd⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hcd
  have heq : deriv f =ᶠ[𝓝 s] fun t ↦ f' t 1 := by
    filter_upwards [hu] with t ht using (hfd t ht).hasDerivAt.deriv
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s
    hf').differentiableAt one_ne_zero).congr_of_eventuallyEq heq

private lemma differentiableAt_deriv_maxPowerSol {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    DifferentiableAt ℝ (deriv (maxPowerSol α r₀)) s :=
  differentiableAt_deriv_of_contDiffOn_two (isOpen_maxPowerDomain α r₀)
    (isPowerCatenaryODE_iff.mp
      (isPowerCatenaryIVP_iff.mp (isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1)).2.1).1 hs

private lemma continuousOn_deriv_maxPowerSol {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    ContinuousOn (deriv (maxPowerSol α r₀)) (maxPowerDomain α r₀) :=
  fun _ hs ↦ (differentiableAt_deriv_maxPowerSol hr0 hr1 hs).continuousAt.continuousWithinAt

private lemma exists_gt_of_deriv_ge_on_Ici {f : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 f univ)
    {s₀ m B : ℝ} (hm : 0 < m) (hslope_ge : ∀ t ≥ s₀, m ≤ deriv f t) :
    ∃ s₂, B < f s₂ := by
  let s₂ : ℝ := s₀ + max 0 ((B - f s₀) / m) + 1
  have hs₂_gt : s₀ < s₂ := by have := le_max_left (0 : ℝ) ((B - f s₀) / m); dsimp [s₂]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hs₂_gt
    (hc2.continuousOn.mono (subset_univ _))
    fun t _ ↦ ((hc2.contDiffAt univ_mem).differentiableAt two_ne_zero).hasDerivAt
  have hmul := mul_le_mul_of_nonneg_right (hslope_ge c hc.1.le) (sub_pos.mpr hs₂_gt).le
  rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hs₂_gt.ne')] at hmul
  have hge : B - f s₀ ≤ m * max 0 ((B - f s₀) / m) := by
    have := (div_le_iff₀' hm).mp (le_max_right (0 : ℝ) ((B - f s₀) / m)); linarith
  have hprod : m * (s₂ - s₀) = m * max 0 ((B - f s₀) / m) + m := by dsimp [s₂]; ring
  exact ⟨s₂, by linarith⟩

private lemma exists_lt_of_deriv_le_on_Ici {f : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 f univ)
    {s₀ m B : ℝ} (hm : 0 < m) (hslope_le : ∀ t ≥ s₀, deriv f t ≤ -m) :
    ∃ s₂, f s₂ < B := by
  let s₂ : ℝ := s₀ + max 0 ((f s₀ - B) / m) + 1
  have hs₂_gt : s₀ < s₂ := by have := le_max_left (0 : ℝ) ((f s₀ - B) / m); dsimp [s₂]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hs₂_gt
    (hc2.continuousOn.mono (subset_univ _))
    fun t _ ↦ ((hc2.contDiffAt univ_mem).differentiableAt two_ne_zero).hasDerivAt
  have hmul := mul_le_mul_of_nonneg_right (hslope_le c hc.1.le) (sub_pos.mpr hs₂_gt).le
  rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hs₂_gt.ne')] at hmul
  have hge : f s₀ - B ≤ m * max 0 ((f s₀ - B) / m) := by
    have := (div_le_iff₀' hm).mp (le_max_right (0 : ℝ) ((f s₀ - B) / m)); linarith
  have hprod : -m * (s₂ - s₀) = -(m * max 0 ((f s₀ - B) / m)) - m := by dsimp [s₂]; ring
  exact ⟨s₂, by linarith⟩

private lemma deriv_maxPowerSol_neg {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    deriv (maxPowerSol α r₀) (-s) = -deriv (maxPowerSol α r₀) s := by
  have hc2 := (isPowerCatenaryODE_iff.mp
    (isPowerCatenaryIVP_iff.mp (isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1)).2.1).1
  have hns : -s ∈ maxPowerDomain α r₀ := (neg_mem_maxPowerDomain_iff α r₀ s).mpr hs
  have hd_neg : DifferentiableAt ℝ (maxPowerSol α r₀) (-s) :=
    (hc2.contDiffAt ((isOpen_maxPowerDomain α r₀).mem_nhds hns)).differentiableAt two_ne_zero
  have hcomp : HasDerivAt (fun t ↦ maxPowerSol α r₀ (-t)) (-deriv (maxPowerSol α r₀) (-s)) s :=
    (hd_neg.hasDerivAt.comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
  rw [show (fun t ↦ maxPowerSol α r₀ (-t)) = maxPowerSol α r₀ from
    funext (maxPowerSol_neg α r₀)] at hcomp
  linarith [hcomp.deriv]

private lemma strictConvex_and_deriv_signs_of_deriv2_pos {α r₀ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    (hd2_pos : ∀ s ∈ maxPowerDomain α r₀, 0 < deriv (deriv (maxPowerSol α r₀)) s) :
    StrictConvexOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → 0 < deriv (maxPowerSol α r₀) s) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → deriv (maxPowerSol α r₀) s < 0) := by
  obtain ⟨h0D, hode, _, hdr0, _⟩ :=
    (isPowerCatenaryIVP_iff).mp (isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1)
  have hD_conv := (isPreconnected_maxPowerDomain α r₀).convex
  have hdr_mono : StrictMonoOn (deriv (maxPowerSol α r₀)) (maxPowerDomain α r₀) :=
    strictMonoOn_of_deriv_pos hD_conv (continuousOn_deriv_maxPowerSol hr0 hr1)
      fun s hs ↦ hd2_pos s (interior_subset hs)
  exact ⟨strictConvexOn_of_deriv2_pos' hD_conv (isPowerCatenaryODE_iff.mp hode).1.continuousOn
      hd2_pos,
    fun s hs hs_pos ↦ by simpa [hdr0] using hdr_mono h0D hs hs_pos,
    fun s hs hs_neg ↦ by simpa [hdr0] using hdr_mono hs h0D hs_neg⟩

private lemma deriv_signs_of_one_lt_sub_lt_one {α r₀ : ℝ}
    (hr1 : 1 < r₀) (hsub : (α + 1) * r₀ < 1) :
    (∀ s ∈ maxPowerDomain α r₀, 0 < s → deriv (maxPowerSol α r₀) s < 0) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → 0 < deriv (maxPowerSol α r₀) s) := by
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  obtain ⟨h0D, hode, _, hdr0, _⟩ :=
    (isPowerCatenaryIVP_iff).mp (isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne')
  have hdr_cont := continuousOn_deriv_maxPowerSol (α := α) hr0 hr1.ne'
  have hd2_at_crit : ∀ t ∈ maxPowerDomain α r₀, deriv (maxPowerSol α r₀) t = 0 →
      deriv (deriv (maxPowerSol α r₀)) t < 0 := by
    intro t ht hd0
    obtain ⟨hrt_gt1, hrt_le⟩ := maxPowerSol_le_init_of_one_lt hr1 hsub ht
    have heq := (isPowerCatenaryODE_iff.mp hode).2 t ht
    rw [hd0] at heq
    have hsub_t : (α + 1) * maxPowerSol α r₀ t < 1 := by
      by_cases hα1 : α + 1 ≤ 0
      · have : 0 < maxPowerSol α r₀ t := zero_lt_one.trans hrt_gt1; nlinarith
      · push Not at hα1; linarith [mul_le_mul_of_nonneg_left hrt_le hα1.le]
    have hprod_pos := mul_pos (zero_lt_one.trans hrt_gt1) (sub_pos.mpr hrt_gt1)
    have hterm := mul_neg_of_neg_of_pos (sub_neg.mpr hsub_t)
      (sq_pos_of_pos (zero_lt_one.trans hrt_gt1))
    by_contra hge; push Not at hge
    linarith [mul_nonneg hprod_pos.le hge]
  have hd2_0 := deriv_deriv_maxPowerSol_zero_neg hr1 hsub
  have hslope0 : Tendsto (fun t ↦ t⁻¹ • deriv (maxPowerSol α r₀) t)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (maxPowerSol α r₀)) 0)) := by
    simpa [hdr0] using
      (differentiableAt_deriv_maxPowerSol hr0 hr1.ne' h0D).hasDerivAt.tendsto_slope_zero
  obtain ⟨δ, hδ, hδ_neg⟩ : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, deriv (maxPowerSol α r₀) t < 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hslope0.eventually (gt_mem_nhds hd2_0)))
    refine ⟨ε, hε, fun t ht ↦ ?_⟩
    have hq := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1.ne'
    rw [smul_eq_mul] at hq
    by_contra hge; push Not at hge
    linarith [mul_nonneg (inv_nonneg.mpr ht.1.le) hge]
  have hpos_neg : ∀ s ∈ maxPowerDomain α r₀, 0 < s → deriv (maxPowerSol α r₀) s < 0 := by
    intro s hs hs_pos
    by_contra hge; push Not at hge
    let a : ℝ := min (δ / 2) (s / 2)
    have ha_pos : 0 < a := lt_min (half_pos hδ) (half_pos hs_pos)
    have ha_lt_s : a < s := (min_le_right _ _).trans_lt (half_lt_self hs_pos)
    have hda_neg := hδ_neg a ⟨ha_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    have has_D : Icc a s ⊆ maxPowerDomain α r₀ := (Icc_subset_Icc_left ha_pos.le).trans
      ((isPreconnected_maxPowerDomain α r₀).ordConnected.out h0D hs)
    let Z : Set ℝ := Icc a s ∩ deriv (maxPowerSol α r₀) ⁻¹' {0}
    have hZ_ne : Z.Nonempty := by
      obtain ⟨t, ht_mem, hdt⟩ := intermediate_value_uIcc
        (hdr_cont.mono (by rwa [uIcc_of_le ha_lt_s.le]))
        (by rw [uIcc_of_le (hda_neg.le.trans hge)]; exact ⟨hda_neg.le, hge⟩)
      rw [uIcc_of_le ha_lt_s.le] at ht_mem; exact ⟨t, ht_mem, hdt⟩
    have hZ_closed : IsClosed Z :=
      (hdr_cont.mono has_D).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let tStar : ℝ := sInf Z
    have htStar_mem : tStar ∈ Z := hZ_closed.csInf_mem hZ_ne ⟨a, fun _ h ↦ h.1.1⟩
    have htStar_gt_a : a < tStar := lt_of_le_of_ne htStar_mem.1.1 fun heq ↦ by
      have : deriv (maxPowerSol α r₀) a = 0 := by simpa [heq] using htStar_mem.2
      linarith
    have hslope_star :
        Tendsto (fun t ↦ (t - tStar)⁻¹ •
            (deriv (maxPowerSol α r₀) t - deriv (maxPowerSol α r₀) tStar))
          (𝓝[≠] tStar) (𝓝 (deriv (deriv (maxPowerSol α r₀)) tStar)) :=
      (differentiableAt_deriv_maxPowerSol hr0 hr1.ne' (has_D htStar_mem.1)).hasDerivAt.tendsto_slope
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hslope_star.eventually
        (gt_mem_nhds (hd2_at_crit tStar (has_D htStar_mem.1) htStar_mem.2))))
    let t₁ : ℝ := max ((a + tStar) / 2) (tStar - η / 2)
    have ht₁_gt_a : a < t₁ := (by linarith : a < (a + tStar) / 2).trans_le (le_max_left _ _)
    have ht₁_lt_star : t₁ < tStar := max_lt (by linarith) (by linarith)
    have hq₁ := hball (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt_star)]
      have : tStar - η / 2 ≤ t₁ := le_max_right _ _; linarith) ht₁_lt_star.ne
    rw [smul_eq_mul, show deriv (maxPowerSol α r₀) tStar = 0 from htStar_mem.2, sub_zero] at hq₁
    have hdt₁_pos : 0 < deriv (maxPowerSol α r₀) t₁ := by
      by_contra hle₁; push Not at hle₁
      have hnonneg := mul_nonneg_of_nonpos_of_nonpos
        (inv_nonpos.mpr (sub_nonpos.mpr ht₁_lt_star.le)) hle₁
      linarith
    obtain ⟨t₂, ht₂_mem, hdt₂⟩ := intermediate_value_uIcc
      (hdr_cont.mono (by
        rw [uIcc_of_le ht₁_gt_a.le]
        exact (Icc_subset_Icc_right (ht₁_lt_star.le.trans htStar_mem.1.2)).trans has_D))
      (by rw [uIcc_of_le (hda_neg.le.trans hdt₁_pos.le)]; exact ⟨hda_neg.le, hdt₁_pos.le⟩)
    rw [uIcc_of_le ht₁_gt_a.le] at ht₂_mem
    have : tStar ≤ t₂ := csInf_le ⟨a, fun _ h ↦ h.1.1⟩
      ⟨⟨ht₂_mem.1, ht₂_mem.2.trans (ht₁_lt_star.le.trans htStar_mem.1.2)⟩, hdt₂⟩
    linarith [ht₂_mem.2]
  refine ⟨hpos_neg, fun s hs hs_neg ↦ ?_⟩
  have h1 := hpos_neg (-s) ((neg_mem_maxPowerDomain_iff α r₀ s).mpr hs) (neg_pos.mpr hs_neg)
  rw [deriv_maxPowerSol_neg hr0 hr1.ne' hs] at h1
  linarith

private lemma tendsto_nhdsWithin_Iio_sSup_of_monotoneOn {f : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hmono : MonotoneOn f (Ico 0 s₁)) (hbdd : BddAbove (f '' Ico 0 s₁)) :
    Tendsto f (𝓝[<] s₁) (𝓝 (sSup (f '' Ico 0 s₁))) := by
  set L : ℝ := sSup (f '' Ico 0 s₁)
  have hne : (f '' Ico 0 s₁).Nonempty := ⟨f 0, ⟨0, ⟨le_rfl, hs₁⟩, rfl⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
  refine ⟨s₁ - s₀, sub_pos.mpr hs₀.2, fun s hs_lt hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hdist
  have hs_mem : s ∈ Ico 0 s₁ := ⟨hs₀.1.trans (by linarith), hs_lt⟩
  have hle₁ : f s₀ ≤ f s := hmono hs₀ hs_mem (by linarith)
  have hle₂ : f s ≤ L := le_csSup hbdd ⟨s, hs_mem, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_nhdsWithin_Iio_sInf_of_antitoneOn {f : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hanti : AntitoneOn f (Ico 0 s₁)) (hbdd : BddBelow (f '' Ico 0 s₁)) :
    Tendsto f (𝓝[<] s₁) (𝓝 (sInf (f '' Ico 0 s₁))) := by
  set L : ℝ := sInf (f '' Ico 0 s₁)
  have hne : (f '' Ico 0 s₁).Nonempty := ⟨f 0, ⟨0, ⟨le_rfl, hs₁⟩, rfl⟩⟩
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hgt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
  refine ⟨s₁ - s₀, sub_pos.mpr hs₀.2, fun s hs_lt hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)] at hdist
  have hs_mem : s ∈ Ico 0 s₁ := ⟨hs₀.1.trans (by linarith), hs_lt⟩
  have hle₁ : f s ≤ f s₀ := hanti hs₀ hs_mem (by linarith)
  have hle₂ : L ≤ f s := csInf_le hbdd ⟨s, hs_mem, rfl⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_nhdsWithin_Iio_atTop_of_monotoneOn {f : ℝ → ℝ} {s₁ : ℝ}
    (hmono : MonotoneOn f (Ico 0 s₁)) (hunb : ¬ BddAbove (f '' Ico 0 s₁)) :
    Tendsto f (𝓝[<] s₁) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hgt⟩ := not_bddAbove_iff.mp hunb B
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  exact hgt.le.trans (hmono hs₀ ⟨hs₀.1.trans hs.1.le, hs.2⟩ hs.1.le)

private lemma tendsto_nhdsWithin_Ioi_neg_of_Iio {β : Type*} {g : ℝ → β} {a : ℝ} {l : Filter β}
    (h : Tendsto (fun s ↦ g (-s)) (𝓝[<] a) l) :
    Tendsto g (𝓝[>] (-a)) l := by
  rw [tendsto_def] at h ⊢; intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h U hU))
  refine eventually_nhdsWithin_iff.mpr
    (Filter.mem_of_superset (Metric.ball_mem_nhds (-a) hδ) fun t ht hgt ↦ ?_)
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hnt_lt : -t < a := by linarith [show -a < t from hgt]
  have hmem := hball (by rw [Real.dist_eq, show -t - a = -(t - -a) by ring, abs_neg]; exact ht)
    hnt_lt
  simpa using hmem

private lemma tendsto_deriv_Ioi_neg_of_Iio_atTop {α r₀ s₁ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hs₁ : 0 < s₁)
    (hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁)
    (h : Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] s₁) atTop) :
    Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-s₁)) atBot := by
  have hneg : Tendsto (fun s ↦ -deriv (maxPowerSol α r₀) s) (𝓝[>] (-s₁)) atTop := by
    refine tendsto_nhdsWithin_Ioi_neg_of_Iio (h.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hs₁] with s hs
    have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
    rw [deriv_maxPowerSol_neg hr0 hr1 hsD, neg_neg]
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hneg

private lemma tendsto_deriv_Ioi_neg_of_Iio_atBot {α r₀ s₁ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hs₁ : 0 < s₁)
    (hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁)
    (h : Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] s₁) atBot) :
    Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-s₁)) atTop := by
  have hneg : Tendsto (fun s ↦ -deriv (maxPowerSol α r₀) s) (𝓝[>] (-s₁)) atBot := by
    refine tendsto_nhdsWithin_Ioi_neg_of_Iio (h.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hs₁] with s hs
    have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
    rw [deriv_maxPowerSol_neg hr0 hr1 hsD, neg_neg]
  simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp hneg

private lemma continuousOn_potential_Icc {α a b : ℝ} (hab : a ≤ b) (h1 : (1 : ℝ) ∉ Icc a b) :
    ContinuousOn (fun u : ℝ ↦ u ^ 2 * |u - 1| ^ (2 * α)) (Icc a b) := by
  refine (continuousOn_id.pow 2).mul ?_
  rcases lt_or_gt_of_ne (fun h : a = 1 ↦ h1 ⟨h.le, h ▸ hab⟩) with hlt1 | hgt1
  · have hb1 : b < 1 := by by_contra hge; push Not at hge; exact h1 ⟨hlt1.le, hge⟩
    have heq : EqOn (fun u : ℝ ↦ |u - 1| ^ (2 * α))
        (fun u : ℝ ↦ (1 - u) ^ (2 * α)) (Icc a b) := fun u hu ↦ by
      dsimp only; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hu.2.trans_lt hb1))]
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_const.sub continuousOn_id).rpow_const
      fun u hu ↦ Or.inl (sub_pos.mpr (hu.2.trans_lt hb1)).ne'
  · have heq : EqOn (fun u : ℝ ↦ |u - 1| ^ (2 * α))
        (fun u : ℝ ↦ (u - 1) ^ (2 * α)) (Icc a b) := fun u hu ↦ by
      dsimp only; rw [abs_of_pos (sub_pos.mpr (hgt1.trans_le hu.1))]
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_id.sub continuousOn_const).rpow_const
      fun u hu ↦ Or.inl (sub_pos.mpr (hgt1.trans_le hu.1)).ne'

private lemma compact_exit_bounded_phase_contra {α r₀ : ℝ} (a b M : ℝ)
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hng : ¬ IsGlobalPowerIVP α r₀)
    (ha : 0 < a) (h1_not : (1 : ℝ) ∉ Icc a b)
    (hbound : ∀ s ∈ Ioo 0 (maxPowerHalfSpan α r₀),
      maxPowerSol α r₀ s ∈ Icc a b ∧ deriv (maxPowerSol α r₀) s ^ 2 ≤ M) :
    False := by
  obtain ⟨hs₁_pos, _, hexit⟩ := eventually_not_mem_compact_maxPowerSol hr0 hr1 hng
  set s₁ : ℝ := maxPowerHalfSpan α r₀
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-(√M + 1)) (√M + 1)
  have hK_sub : K ⊆ phaseDomain := fun ⟨_, _⟩ ⟨hu, _⟩ ↦
    mem_phaseDomain_iff.mpr ⟨ha.trans_le hu.1, fun hu1 ↦ h1_not (hu1 ▸ hu)⟩
  have hev_out := hexit K (isCompact_Icc.prod isCompact_Icc) hK_sub
  have hev_in : ∀ᶠ s in 𝓝[<] s₁, (maxPowerSol α r₀ s, deriv (maxPowerSol α r₀) s) ∈ K := by
    filter_upwards [Ioo_mem_nhdsLT hs₁_pos] with s hs
    obtain ⟨hr_mem, hds_sq⟩ := hbound s hs
    have hsqrt := Real.sqrt_le_sqrt hds_sq; rw [Real.sqrt_sq_eq_abs] at hsqrt
    exact ⟨hr_mem, abs_le.mp (by linarith)⟩
  exact (nhdsLT_neBot_of_exists_lt ⟨0, hs₁_pos⟩).ne
    (Filter.empty_mem_iff_bot.mp (hev_out.and hev_in |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2))

private lemma not_mem_Icc_Ico_halfSpan {α r₀ a b : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hng : ¬ IsGlobalPowerIVP α r₀)
    (ha : 0 < a) (hab : a ≤ b) (h1_not : (1 : ℝ) ∉ Icc a b)
    (hmem : ∀ s ∈ Ico 0 (maxPowerHalfSpan α r₀), maxPowerSol α r₀ s ∈ Icc a b) :
    False := by
  obtain ⟨hs₁_pos, _⟩ := maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP hr0 hr1 hng
  set s₁ : ℝ := maxPowerHalfSpan α r₀
  have hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁ := maxPowerDomain_eq_Ioo hng
  set C₀ : ℝ := r₀ ^ 2 * |r₀ - 1| ^ (2 * α)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (sq_pos_of_pos hr0) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1)) _)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (continuousOn_potential_Icc (α := α) hab h1_not)
  refine compact_exit_bounded_phase_contra a b (max b 0 ^ 2 * max B 0 / C₀)
    hr0 hr1 hng ha h1_not fun s hs ↦ ?_
  have hsol_mem := hmem s ⟨hs.1.le, hs.2⟩
  have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
  have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
    (isPreconnected_maxPowerDomain α r₀) (isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1) hsD
  have hpot_le_B := hB ⟨maxPowerSol α r₀ s, hsol_mem, rfl⟩
  have hrs_sq_le : maxPowerSol α r₀ s ^ 2 ≤ max b 0 ^ 2 := by
    have : 0 ≤ maxPowerSol α r₀ s := (ha.trans_le hsol_mem.1).le
    have : maxPowerSol α r₀ s ≤ max b 0 := hsol_mem.2.trans (le_max_left b 0)
    nlinarith [le_max_right b 0]
  refine ⟨hsol_mem, ?_⟩
  rw [le_div_iff₀ hC₀_pos, hfi]
  have : maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) - C₀ ≤ max B 0 := by
    linarith [le_max_left B 0]
  nlinarith [le_max_right B 0, sq_nonneg (max b 0)]

private lemma tendsto_deriv_sq_atTop_of_tendsto_one {α r₀ s₁ : ℝ}
    (hα : α < 0) (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hs₁ : 0 < s₁)
    (hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁)
    (hlim1 : Tendsto (maxPowerSol α r₀) (𝓝[<] s₁) (𝓝 1)) :
    Tendsto (fun s ↦ deriv (maxPowerSol α r₀) s ^ 2) (𝓝[<] s₁) atTop := by
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1
  have habs_gt0 : Tendsto (fun s ↦ |maxPowerSol α r₀ s - 1|) (𝓝[<] s₁) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun s ↦ maxPowerSol α r₀ s - 1) (𝓝[<] s₁) (𝓝 (1 - 1)) :=
        hlim1.sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa [Function.comp_def] using continuous_abs.continuousAt.tendsto.comp hsub
    · filter_upwards [Ioo_mem_nhdsLT hs₁] with s hs
      have hsD : s ∈ maxPowerDomain α r₀ := by rw [hdom]; exact ⟨by linarith [hs.1], hs.2⟩
      exact abs_pos.mpr (sub_ne_zero.mpr ((isPowerCatenaryIVP_iff.mp hivp).2.2.2.2 s hsD).2)
  have hrpow_atTop : Tendsto (fun s ↦ |maxPowerSol α r₀ s - 1| ^ (2 * α)) (𝓝[<] s₁) atTop := by
    have heq : (fun s ↦ |maxPowerSol α r₀ s - 1| ^ (2 * α)) =
        fun s ↦ (|maxPowerSol α r₀ s - 1|⁻¹) ^ (-(2 * α)) := by
      ext s; rw [Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), neg_neg]
    rw [heq]; exact (tendsto_rpow_atTop (by linarith)).comp (tendsto_inv_nhdsGT_zero.comp habs_gt0)
  set C₀ : ℝ := r₀ ^ 2 * |r₀ - 1| ^ (2 * α)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (sq_pos_of_pos hr0) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1)) _)
  have hev_dom : ∀ᶠ s in 𝓝[<] s₁, s ∈ maxPowerDomain α r₀ := by
    filter_upwards [Ioo_mem_nhdsLT hs₁] with s hs; exact hdom ▸ ⟨by linarith [hs.1], hs.2⟩
  rw [Filter.tendsto_atTop]; intro B
  let M : ℝ := 4 * (4 * max B 0 * C₀ + C₀) + 1
  filter_upwards [hlim1.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hev_dom, hrpow_atTop.eventually (eventually_ge_atTop M)] with s hs_half hs_dom hM
  have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
    (isPreconnected_maxPowerDomain α r₀) hivp hs_dom
  change deriv (maxPowerSol α r₀) s ^ 2 * C₀ =
    maxPowerSol α r₀ s ^ 2 *
      (maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) - C₀) at hfi
  have hrs_sq : 1 / 4 ≤ maxPowerSol α r₀ s ^ 2 := by nlinarith
  have h1 : (1 / 4 : ℝ) * M ≤ maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) :=
    mul_le_mul hrs_sq hM (by dsimp [M]; positivity) (by positivity)
  have hsub_ge : 4 * max B 0 * C₀ ≤
      maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) - C₀ := by
    dsimp [M] at h1; linarith
  have h2 : max B 0 * C₀ ≤
      maxPowerSol α r₀ s ^ 2 *
        (maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) - C₀) := by
    have : 0 ≤ 4 * max B 0 * C₀ := by positivity
    nlinarith [mul_le_mul hrs_sq hsub_ge this (by positivity)]
  have h3 : B * C₀ ≤ deriv (maxPowerSol α r₀) s ^ 2 * C₀ := by
    have : B * C₀ ≤ max B 0 * C₀ := mul_le_mul_of_nonneg_right (le_max_left B 0) hC₀_pos.le
    linarith
  exact (mul_le_mul_iff_of_pos_right hC₀_pos).mp h3

private lemma tendsto_deriv_atTop_of_sq_atTop {f : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hpos : ∀ s ∈ Ioo 0 s₁, 0 < deriv f s)
    (hsq : Tendsto (fun s ↦ deriv f s ^ 2) (𝓝[<] s₁) atTop) :
    Tendsto (deriv f) (𝓝[<] s₁) atTop := by
  rw [Filter.tendsto_atTop] at hsq ⊢; intro B
  filter_upwards [Ioo_mem_nhdsLT hs₁, hsq (max B 0 ^ 2 + 1)] with s hs hM
  have hds := hpos s hs; by_contra hlt; push Not at hlt
  have : deriv f s ≤ max B 0 := hlt.le.trans (le_max_left B 0); nlinarith

private lemma tendsto_deriv_atBot_of_sq_atTop {f : ℝ → ℝ} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hneg : ∀ s ∈ Ioo 0 s₁, deriv f s < 0)
    (hsq : Tendsto (fun s ↦ deriv f s ^ 2) (𝓝[<] s₁) atTop) :
    Tendsto (deriv f) (𝓝[<] s₁) atBot := by
  rw [Filter.tendsto_atBot]; rw [Filter.tendsto_atTop] at hsq; intro B
  filter_upwards [Ioo_mem_nhdsLT hs₁, hsq (max (-B) 0 ^ 2 + 1)] with s hs hM
  have hds := hneg s hs; by_contra hgt; push Not at hgt
  have : -deriv f s ≤ max (-B) 0 := (by linarith : -deriv f s ≤ -B).trans (le_max_left (-B) 0)
  nlinarith

private lemma unitCircle_orthogonal_endpoints_of_limits {α r₀ s₁ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hs₁ : 0 < s₁)
    (hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁)
    (hlim1 : Tendsto (maxPowerSol α r₀) (𝓝[<] s₁) (𝓝 1))
    (hsq : Tendsto (fun s ↦ deriv (maxPowerSol α r₀) s ^ 2) (𝓝[<] s₁) atTop) :
    Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] s₁)
        (𝓝 (MinimalSurface.polarCoords 1 s₁)) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-s₁))
        (𝓝 (MinimalSurface.polarCoords 1 (-s₁))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] s₁) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-s₁)) (𝓝 0) := by
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1
  have hc2 := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).1
  have hlim1_neg : Tendsto (maxPowerSol α r₀) (𝓝[>] (-s₁)) (𝓝 1) :=
    tendsto_nhdsWithin_Ioi_neg_of_Iio (by simpa [maxPowerSol_neg] using hlim1)
  have hsq_neg : Tendsto (fun s ↦ deriv (maxPowerSol α r₀) s ^ 2) (𝓝[>] (-s₁)) atTop := by
    refine tendsto_nhdsWithin_Ioi_neg_of_Iio (hsq.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hs₁] with s hs
    rw [deriv_maxPowerSol_neg hr0 hr1 (hdom ▸ ⟨by linarith [hs.1], hs.2⟩), neg_sq]
  have hcurve_lim : ∀ {a : ℝ} {l : Filter ℝ}, Tendsto (fun s : ℝ ↦ s) l (𝓝 a) →
      Tendsto (maxPowerSol α r₀) l (𝓝 1) →
      Tendsto (nonparamCurve (maxPowerSol α r₀)) l (𝓝 (MinimalSurface.polarCoords 1 a)) := by
    intro a l hid hr_l
    have hdecomp : nonparamCurve (maxPowerSol α r₀) =
        fun s ↦ (maxPowerSol α r₀ s * Real.cos s) • EuclideanSpace.single 0 (1 : ℝ) +
          (maxPowerSol α r₀ s * Real.sin s) • EuclideanSpace.single 1 (1 : ℝ) := by
      ext s i; fin_cases i <;> simp
    have hpt : MinimalSurface.polarCoords 1 a =
        (1 * Real.cos a) • EuclideanSpace.single 0 (1 : ℝ) +
          (1 * Real.sin a) • EuclideanSpace.single 1 (1 : ℝ) := by ext i; fin_cases i <;> simp
    rw [hdecomp, hpt]
    exact ((hr_l.mul (Real.continuous_cos.continuousAt.tendsto.comp hid)).smul_const _).add
      ((hr_l.mul (Real.continuous_sin.continuousAt.tendsto.comp hid)).smul_const _)
  have hinner_lim : ∀ {l : Filter ℝ}, (∀ᶠ s in l, s ∈ Ioo (-s₁) s₁) →
      Tendsto (maxPowerSol α r₀) l (𝓝 1) →
      Tendsto (fun s ↦ deriv (maxPowerSol α r₀) s ^ 2) l atTop →
      Tendsto (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
        (nonparamCurve (maxPowerSol α r₀) s)) l (𝓝 0) := by
    intro l hev hr_l hsq_l
    have hcongr : (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
        (nonparamCurve (maxPowerSol α r₀) s)) =ᶠ[l]
        fun s ↦ -(maxPowerSol α r₀ s ^ 2) /
          √(maxPowerSol α r₀ s ^ 2 + deriv (maxPowerSol α r₀) s ^ 2) := by
      filter_upwards [hev] with s hs
      exact inner_polarUnitNormal_nonparamCurve
        ((hc2.contDiffAt ((isOpen_maxPowerDomain α r₀).mem_nhds (hdom ▸ hs))).differentiableAt
          two_ne_zero)
    rw [tendsto_congr' hcongr]
    have hsum_atTop : Tendsto (fun s ↦ maxPowerSol α r₀ s ^ 2 + deriv (maxPowerSol α r₀) s ^ 2)
        l atTop := by
      rw [Filter.tendsto_atTop] at hsq_l ⊢
      intro B; filter_upwards [hsq_l B] with s hs; linarith [sq_nonneg (maxPowerSol α r₀ s)]
    have hnum_lim : Tendsto (fun s ↦ -(maxPowerSol α r₀ s ^ 2)) l (𝓝 (-1)) := by
      simpa using (hr_l.pow 2).neg
    exact hnum_lim.div_atTop (Real.tendsto_sqrt_atTop.comp hsum_atTop)
  refine ⟨hcurve_lim (tendsto_id.mono_left nhdsWithin_le_nhds) hlim1,
    hcurve_lim (tendsto_id.mono_left nhdsWithin_le_nhds) hlim1_neg,
    hinner_lim (by filter_upwards [Ioo_mem_nhdsLT hs₁] with s hs using ⟨by linarith [hs.1], hs.2⟩)
      hlim1 hsq,
    hinner_lim (by filter_upwards [Ioo_mem_nhdsGT (neg_lt_zero.mpr hs₁)] with s hs using
      ⟨hs.1, by linarith [hs.2]⟩) hlim1_neg hsq_neg⟩

/-! ### 3. Shared Engines for Interior `(0, 1)` and Sub-Equilibrium Exterior `(1, r₀]` -/

private lemma deriv2_pos_of_interior_neg_alpha {α r₀ : ℝ}
    (hα : α < 0) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    0 < deriv (deriv (maxPowerSol α r₀)) s := by
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne
  have heq := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).2 s hs
  obtain ⟨hrs0, hrs1⟩ := maxPowerSol_mem_Ioo_zero_one hr0 hr1 hs
  have hlhs_neg : maxPowerSol α r₀ s * (maxPowerSol α r₀ s - 1) < 0 :=
    mul_neg_of_pos_of_neg hrs0 (sub_neg.mpr hrs1)
  have h1 : (α + 2) * maxPowerSol α r₀ s - 2 < 0 := by nlinarith
  have h2 : (α + 1) * maxPowerSol α r₀ s - 1 < 0 := by nlinarith
  have ha := mul_nonpos_of_nonpos_of_nonneg h1.le (sq_nonneg (deriv (maxPowerSol α r₀) s))
  have hb := mul_neg_of_neg_of_pos h2 (sq_pos_of_pos hrs0)
  by_contra hle; push Not at hle
  linarith [mul_nonneg_of_nonpos_of_nonpos hlhs_neg.le hle]

private lemma interior_convex_regime {α r₀ : ℝ}
    (hα_neg : α < 0) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    StrictConvexOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → 0 < deriv (maxPowerSol α r₀) s) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → deriv (maxPowerSol α r₀) s < 0) ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atBot ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (maxPowerHalfSpan α r₀))) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (-maxPowerHalfSpan α r₀))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) := by
  have hd2_pos : ∀ s ∈ maxPowerDomain α r₀, 0 < deriv (deriv (maxPowerSol α r₀)) s :=
    fun s hs ↦ deriv2_pos_of_interior_neg_alpha hα_neg hr0 hr1 hs
  obtain ⟨hconv, hpos_d, hneg_d⟩ := strictConvex_and_deriv_signs_of_deriv2_pos hr0 hr1.ne hd2_pos
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne
  have hc2 := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).1
  have hnot_glob : ¬ IsGlobalPowerIVP α r₀ := by
    intro hglob
    have huniv := maxPowerDomain_eq_univ hglob
    have hv₁_pos : 0 < deriv (maxPowerSol α r₀) 1 := hpos_d 1 (huniv ▸ mem_univ 1) zero_lt_one
    have hdr_mono : MonotoneOn (deriv (maxPowerSol α r₀)) univ := by
      rw [← huniv]
      exact monotoneOn_of_deriv_nonneg (isPreconnected_maxPowerDomain α r₀).convex
        (continuousOn_deriv_maxPowerSol hr0 hr1.ne)
        (fun s hs ↦ (differentiableAt_deriv_maxPowerSol hr0 hr1.ne
          (interior_subset hs)).differentiableWithinAt)
        fun s hs ↦ (hd2_pos s (interior_subset hs)).le
    obtain ⟨s₂, hs₂⟩ := exists_gt_of_deriv_ge_on_Ici (huniv ▸ hc2) (s₀ := 1) (B := 1) hv₁_pos
      fun t ht ↦ hdr_mono (mem_univ 1) (mem_univ t) ht
    linarith [(maxPowerSol_mem_Ioo_zero_one hr0 hr1 (huniv ▸ mem_univ s₂)).2]
  obtain ⟨hs₁_pos, _⟩ := maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP hr0 hr1.ne hnot_glob
  set s₁ : ℝ := maxPowerHalfSpan α r₀
  have hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁ := maxPowerDomain_eq_Ioo hnot_glob
  have hIco_D : Ico 0 s₁ ⊆ maxPowerDomain α r₀ := fun _ hs ↦ hdom ▸ ⟨by linarith [hs.1], hs.2⟩
  have hr_mono : StrictMonoOn (maxPowerSol α r₀) (Ico 0 s₁) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 s₁) (hc2.continuousOn.mono hIco_D)
      fun s hs ↦ hpos_d s (hIco_D (interior_subset hs)) (by rw [interior_Ico] at hs; exact hs.1)
  have hbdd_1 : BddAbove (maxPowerSol α r₀ '' Ico 0 s₁) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (maxPowerSol_mem_Ioo_zero_one hr0 hr1 (hIco_D hs)).2.le⟩
  set L : ℝ := sSup (maxPowerSol α r₀ '' Ico 0 s₁)
  have hL_ge : r₀ ≤ L := by
    rw [← maxPowerSol_zero α r₀]; exact le_csSup hbdd_1 ⟨0, ⟨le_rfl, hs₁_pos⟩, rfl⟩
  have hL_le1 : L ≤ 1 := csSup_le ⟨maxPowerSol α r₀ 0, ⟨0, ⟨le_rfl, hs₁_pos⟩, rfl⟩⟩
    (by rintro _ ⟨s, hs, rfl⟩; exact (maxPowerSol_mem_Ioo_zero_one hr0 hr1 (hIco_D hs)).2.le)
  have hL_eq1 : L = 1 := by
    by_contra hne1
    refine not_mem_Icc_Ico_halfSpan hr0 hr1.ne hnot_glob hr0 hL_ge
      (fun h1 ↦ not_le_of_gt (lt_of_le_of_ne hL_le1 hne1) h1.2)
      fun s hs ↦ ⟨?_, le_csSup hbdd_1 ⟨s, hs, rfl⟩⟩
    simpa [maxPowerSol_zero] using hr_mono.monotoneOn ⟨le_rfl, hs₁_pos⟩ hs hs.1
  have hlim1 : Tendsto (maxPowerSol α r₀) (𝓝[<] s₁) (𝓝 1) :=
    hL_eq1 ▸ tendsto_nhdsWithin_Iio_sSup_of_monotoneOn hs₁_pos hr_mono.monotoneOn hbdd_1
  have hsq_atTop := tendsto_deriv_sq_atTop_of_tendsto_one hα_neg hr0 hr1.ne hs₁_pos hdom hlim1
  have hdr_atTop : Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] s₁) atTop :=
    tendsto_deriv_atTop_of_sq_atTop hs₁_pos
      (fun s hs ↦ hpos_d s (hIco_D ⟨hs.1.le, hs.2⟩) hs.1) hsq_atTop
  obtain ⟨hc1, hc2_lim, hi1, hi2⟩ :=
    unitCircle_orthogonal_endpoints_of_limits hr0 hr1.ne hs₁_pos hdom hlim1 hsq_atTop
  exact ⟨hconv, hpos_d, hneg_d, hnot_glob, hs₁_pos, hdom, hlim1,
    tendsto_nhdsWithin_Ioi_neg_of_Iio (by simpa [maxPowerSol_neg] using hlim1),
    hdr_atTop, tendsto_deriv_Ioi_neg_of_Iio_atTop hr0 hr1.ne hs₁_pos hdom hdr_atTop,
    hc1, hc2_lim, hi1, hi2⟩

private lemma exterior_sub_eq_regime {α r₀ : ℝ}
    (hr1 : 1 < r₀) (hsub : (α + 1) * r₀ < 1) (hα_neg : α < 0) :
    (∀ s ∈ maxPowerDomain α r₀, 1 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s ≤ r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → deriv (maxPowerSol α r₀) s < 0) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → 0 < deriv (maxPowerSol α r₀) s) ∧
      StrictAntiOn (maxPowerSol α r₀) (Ico 0 (maxPowerHalfSpan α r₀)) ∧
      StrictMonoOn (maxPowerSol α r₀) (Ioc (-maxPowerHalfSpan α r₀) 0) ∧
      deriv (deriv (maxPowerSol α r₀)) 0 < 0 ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atBot ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (maxPowerHalfSpan α r₀))) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (-maxPowerHalfSpan α r₀))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) := by
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  have hbnds : ∀ s ∈ maxPowerDomain α r₀, 1 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s ≤ r₀ :=
    fun s hs ↦ maxPowerSol_le_init_of_one_lt hr1 hsub hs
  obtain ⟨hneg_d, hpos_d⟩ := deriv_signs_of_one_lt_sub_lt_one hr1 hsub
  have hd2_0 : deriv (deriv (maxPowerSol α r₀)) 0 < 0 :=
    deriv_deriv_maxPowerSol_zero_neg hr1 hsub
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne'
  have hc2 := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).1
  have hanti_Icc : ∀ {a b : ℝ}, 1 < a → b ≤ r₀ →
      StrictAntiOn (fun u : ℝ ↦ u ^ 2 * |u - 1| ^ (2 * α)) (Icc a b) := fun ha hb ↦
    strictAntiOn_potential_of_sub_lt_one ha fun u hu ↦ by
      by_cases hα1 : α + 1 ≤ 0
      · have : 0 < u := zero_lt_one.trans (ha.trans_le hu.1); nlinarith
      · push Not at hα1; linarith [mul_le_mul_of_nonneg_left (hu.2.trans hb) hα1.le]
  have hnot_glob : ¬ IsGlobalPowerIVP α r₀ := by
    intro hglob
    have huniv := maxPowerDomain_eq_univ hglob
    have hanti_nonneg : StrictAntiOn (maxPowerSol α r₀) (Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0) (hc2.continuousOn.mono (huniv ▸ subset_univ _))
        fun s hs ↦ hneg_d s (huniv ▸ mem_univ s) (by rw [interior_Ici] at hs; exact hs)
    have hr1_lt_r0 : maxPowerSol α r₀ 1 < r₀ := by
      simpa [maxPowerSol_zero] using hanti_nonneg (le_rfl : (0 : ℝ) ≤ 0) zero_le_one zero_lt_one
    have hr1_gt1 : 1 < maxPowerSol α r₀ 1 := one_lt_maxPowerSol hr1 (huniv ▸ mem_univ 1)
    set C₀ : ℝ := r₀ ^ 2 * |r₀ - 1| ^ (2 * α)
    have hC₀_pos : 0 < C₀ :=
      mul_pos (sq_pos_of_pos hr0) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1.ne')) _)
    have hpot_gt : C₀ < maxPowerSol α r₀ 1 ^ 2 * |maxPowerSol α r₀ 1 - 1| ^ (2 * α) :=
      hanti_Icc hr1_gt1 le_rfl ⟨le_rfl, hr1_lt_r0.le⟩ ⟨hr1_lt_r0.le, le_rfl⟩ hr1_lt_r0
    set m : ℝ := √((maxPowerSol α r₀ 1 ^ 2 * |maxPowerSol α r₀ 1 - 1| ^ (2 * α) - C₀) / C₀)
    have hm_pos : 0 < m := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hpot_gt) hC₀_pos)
    obtain ⟨s₂, hs₂⟩ := exists_lt_of_deriv_le_on_Ici (huniv ▸ hc2) (s₀ := 1) (B := 1) hm_pos
      fun s hs ↦ by
        have hs_mem : s ∈ maxPowerDomain α r₀ := huniv ▸ mem_univ s
        have hrs_gt1 : 1 < maxPowerSol α r₀ s := one_lt_maxPowerSol hr1 hs_mem
        have hrs_le_r1 : maxPowerSol α r₀ s ≤ maxPowerSol α r₀ 1 :=
          hanti_nonneg.antitoneOn zero_le_one (zero_le_one.trans hs) hs
        have hpot_ge : maxPowerSol α r₀ 1 ^ 2 * |maxPowerSol α r₀ 1 - 1| ^ (2 * α) ≤
            maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) :=
          (hanti_Icc hrs_gt1 hr1_lt_r0.le).antitoneOn
            ⟨le_rfl, hrs_le_r1⟩ ⟨hrs_le_r1, le_rfl⟩ hrs_le_r1
        have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
          (isPreconnected_maxPowerDomain α r₀) hivp hs_mem
        change deriv (maxPowerSol α r₀) s ^ 2 * C₀ =
          maxPowerSol α r₀ s ^ 2 *
            (maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) - C₀) at hfi
        have hds_neg : deriv (maxPowerSol α r₀) s < 0 := hneg_d s hs_mem (zero_lt_one.trans_le hs)
        have hsq_ge : m ^ 2 ≤ deriv (maxPowerSol α r₀) s ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hpot_gt.le) hC₀_pos.le),
            div_le_iff₀ hC₀_pos, hfi]
          have : 1 ≤ maxPowerSol α r₀ s ^ 2 := by nlinarith
          nlinarith [sub_pos.mpr hpot_gt]
        nlinarith
    linarith [one_lt_maxPowerSol hr1 (huniv ▸ mem_univ s₂)]
  obtain ⟨hs₁_pos, _⟩ := maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP hr0 hr1.ne' hnot_glob
  set s₁ : ℝ := maxPowerHalfSpan α r₀
  have hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁ := maxPowerDomain_eq_Ioo hnot_glob
  have hIco_D : Ico 0 s₁ ⊆ maxPowerDomain α r₀ := fun _ hs ↦ hdom ▸ ⟨by linarith [hs.1], hs.2⟩
  have hIoc_D : Ioc (-s₁) 0 ⊆ maxPowerDomain α r₀ := fun _ hs ↦ hdom ▸ ⟨hs.1, by linarith [hs.2]⟩
  have hr_anti : StrictAntiOn (maxPowerSol α r₀) (Ico 0 s₁) :=
    strictAntiOn_of_deriv_neg (convex_Ico 0 s₁) (hc2.continuousOn.mono hIco_D)
      fun s hs ↦ hneg_d s (hIco_D (interior_subset hs)) (by rw [interior_Ico] at hs; exact hs.1)
  have hr_mono_left : StrictMonoOn (maxPowerSol α r₀) (Ioc (-s₁) 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioc (-s₁) 0) (hc2.continuousOn.mono hIoc_D)
      fun s hs ↦ hpos_d s (hIoc_D (interior_subset hs)) (by rw [interior_Ioc] at hs; exact hs.2)
  have hbdd_1 : BddBelow (maxPowerSol α r₀ '' Ico 0 s₁) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (one_lt_maxPowerSol hr1 (hIco_D hs)).le⟩
  set L : ℝ := sInf (maxPowerSol α r₀ '' Ico 0 s₁)
  have hL_ge1 : 1 ≤ L := le_csInf ⟨maxPowerSol α r₀ 0, ⟨0, ⟨le_rfl, hs₁_pos⟩, rfl⟩⟩
    (by rintro _ ⟨s, hs, rfl⟩; exact (one_lt_maxPowerSol hr1 (hIco_D hs)).le)
  have hL_le_r0 : L ≤ r₀ := by
    rw [← maxPowerSol_zero α r₀]; exact csInf_le hbdd_1 ⟨0, ⟨le_rfl, hs₁_pos⟩, rfl⟩
  have hL_eq1 : L = 1 := by
    by_contra hne1
    have hL_gt1 : 1 < L := lt_of_le_of_ne hL_ge1 (Ne.symm hne1)
    exact not_mem_Icc_Ico_halfSpan hr0 hr1.ne' hnot_glob (zero_lt_one.trans hL_gt1) hL_le_r0
      (fun h1 ↦ not_lt_of_ge h1.1 hL_gt1)
      fun s hs ↦ ⟨csInf_le hbdd_1 ⟨s, hs, rfl⟩, (hbnds s (hIco_D hs)).2⟩
  have hlim1 : Tendsto (maxPowerSol α r₀) (𝓝[<] s₁) (𝓝 1) :=
    hL_eq1 ▸ tendsto_nhdsWithin_Iio_sInf_of_antitoneOn hs₁_pos hr_anti.antitoneOn hbdd_1
  have hsq_atTop := tendsto_deriv_sq_atTop_of_tendsto_one hα_neg hr0 hr1.ne' hs₁_pos hdom hlim1
  have hdr_atBot : Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] s₁) atBot :=
    tendsto_deriv_atBot_of_sq_atTop hs₁_pos
      (fun s hs ↦ hneg_d s (hIco_D ⟨hs.1.le, hs.2⟩) hs.1) hsq_atTop
  obtain ⟨hc1, hc2_lim, hi1, hi2⟩ :=
    unitCircle_orthogonal_endpoints_of_limits hr0 hr1.ne' hs₁_pos hdom hlim1 hsq_atTop
  exact ⟨hbnds, hneg_d, hpos_d, hr_anti, hr_mono_left, hd2_0, hnot_glob, hs₁_pos, hdom,
    hlim1, tendsto_nhdsWithin_Ioi_neg_of_Iio (by simpa [maxPowerSol_neg] using hlim1),
    hdr_atBot, tendsto_deriv_Ioi_neg_of_Iio_atBot hr0 hr1.ne' hs₁_pos hdom hdr_atBot,
    hc1, hc2_lim, hi1, hi2⟩

/-! ### 4. Classification in the Saddle Regime $\alpha \in (-1, 0)$ (Theorem `\label{t4}`) -/

/-- **Theorem `\label{t4}` (Interior case $\alpha \in (-1, 0)$, $0 < r_0 < 1$)**: `maxPowerSol α r₀`
is strictly convex on a bounded symmetric interval $(-s_1, s_1)$, satisfies $r'(s) > 0$ on
$(0, s_1)$ and $r'(s) < 0$ on $(-s_1, 0)$, converges to $1$ with $r'(s) \to \pm\infty$ at
$\pm s_1$, and intersects `unitCircle` orthogonally at both endpoints. -/
theorem theorem_t4_interior {α r₀ : ℝ}
    (_hα1 : -1 < α) (hα0 : α < 0) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    StrictConvexOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → 0 < deriv (maxPowerSol α r₀) s) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → deriv (maxPowerSol α r₀) s < 0) ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atBot ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (maxPowerHalfSpan α r₀))) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (-maxPowerHalfSpan α r₀))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) :=
  interior_convex_regime hα0 hr0 hr1

/-- **Theorem `\label{t4}` (Middle case $\alpha \in (-1, 0)$, $1 < r_0 < 1 / (1 + \alpha)$)**:
`maxPowerSol α r₀` stays in $(1, r_0]$ on a bounded symmetric interval $(-s_1, s_1)$, is strictly
decreasing on $[0, s_1)$ and strictly increasing on $(-s_1, 0]$, is locally strictly concave at
$s = 0$ (and globally strictly concave when $r_0 \le 2 / (\alpha + 2)$), converges to $1$ with
$r'(s) \to \mp\infty$ at $\pm s_1$, and intersects `unitCircle` orthogonally at both endpoints. -/
theorem theorem_t4_middle {α r₀ : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hr1 : 1 < r₀) (hr_ub : r₀ < 1 / (1 + α)) :
    (∀ s ∈ maxPowerDomain α r₀, 1 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s ≤ r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → deriv (maxPowerSol α r₀) s < 0) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → 0 < deriv (maxPowerSol α r₀) s) ∧
      StrictAntiOn (maxPowerSol α r₀) (Ico 0 (maxPowerHalfSpan α r₀)) ∧
      StrictMonoOn (maxPowerSol α r₀) (Ioc (-maxPowerHalfSpan α r₀) 0) ∧
      deriv (deriv (maxPowerSol α r₀)) 0 < 0 ∧
      (r₀ ≤ 2 / (α + 2) → StrictConcaveOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀)) ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atBot ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (maxPowerHalfSpan α r₀))) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (-maxPowerHalfSpan α r₀))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) := by
  have h1α_pos : 0 < 1 + α := by linarith
  have hsub : (α + 1) * r₀ < 1 := by
    rw [show α + 1 = 1 + α by ring]; exact (lt_div_iff₀' h1α_pos).mp hr_ub
  obtain ⟨hbnds, hneg_d, hpos_d, hanti, hmono, hd2_0, hng, hs₁, hdom,
    hl1, hl2, hd1, hd2, hc1, hc2, hi1, hi2⟩ := exterior_sub_eq_regime hr1 hsub hα0
  have hconc_imp : r₀ ≤ 2 / (α + 2) → StrictConcaveOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) :=
    fun hle ↦ (strictConcaveOn_maxPowerSol_of_le_threshold (zero_lt_one.trans hr1) hr1.ne'
      (fun s hs ↦ (hbnds s hs).1) (Or.inr ⟨by linarith, hle⟩)).2
  exact ⟨hbnds, hneg_d, hpos_d, hanti, hmono, hd2_0, hconc_imp, hng, hs₁, hdom,
    hl1, hl2, hd1, hd2, hc1, hc2, hi1, hi2⟩

private lemma potential_rpow_lower_bound {α u : ℝ} (hα : α < 0) (hu : 1 < u) :
    u ^ (2 + 2 * α) ≤ u ^ 2 * |u - 1| ^ (2 * α) := by
  have hu_pos : 0 < u := zero_lt_one.trans hu
  have habs_ge : u ^ (2 * α) ≤ |u - 1| ^ (2 * α) := by
    rw [abs_of_pos (sub_pos.mpr hu)]
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu) (by linarith) (by linarith)
  calc
    u ^ (2 + 2 * α) = u ^ (2 : ℝ) * u ^ (2 * α) := Real.rpow_add hu_pos 2 (2 * α)
    _ = u ^ 2 * u ^ (2 * α) := by norm_cast
    _ ≤ u ^ 2 * |u - 1| ^ (2 * α) := mul_le_mul_of_nonneg_left habs_ge (sq_nonneg u)

private lemma maxPowerSol_ge_init_of_gt_eq {α r₀ : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hr_lb : 1 / (1 + α) < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    r₀ ≤ maxPowerSol α r₀ s := by
  have h1α_pos : 0 < 1 + α := by linarith
  have hu₀_gt1 : 1 < 1 / (1 + α) := by rw [one_lt_div h1α_pos]; linarith
  have hr1 : 1 < r₀ := hu₀_gt1.trans hr_lb
  let u₀ : ℝ := 1 / (1 + α)
  have hmono_pot : StrictMonoOn (fun u : ℝ ↦ u ^ 2 * |u - 1| ^ (2 * α)) (Ici u₀) := by
    have heq : EqOn (fun u : ℝ ↦ u ^ 2 * |u - 1| ^ (2 * α))
        (fun u : ℝ ↦ u ^ 2 * (u - 1) ^ (2 * α)) (Ici u₀) := fun u hu ↦ by
      dsimp only; rw [abs_of_pos (sub_pos.mpr (hu₀_gt1.trans_le hu))]
    refine StrictMonoOn.congr ?_ heq.symm
    refine strictMonoOn_of_deriv_pos (convex_Ici u₀)
      (fun u hu ↦
        (hasDerivAt_sq_mul_rpow_sub_one (hu₀_gt1.trans_le hu)).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]; intro u hu
    rw [(hasDerivAt_sq_mul_rpow_sub_one (hu₀_gt1.trans hu)).deriv]
    have hsub_u : 0 < (α + 1) * u - 1 := by
      have : 1 < (1 + α) * u := (div_lt_iff₀' h1α_pos).mp hu; linarith
    exact mul_pos
      (mul_pos (mul_pos two_pos (zero_lt_one.trans (hu₀_gt1.trans hu)))
        (Real.rpow_pos_of_pos (sub_pos.mpr (hu₀_gt1.trans hu)) _)) hsub_u
  by_contra hlt; push Not at hlt
  let y : ℝ := max (maxPowerSol α r₀ s) u₀
  have hy_lt : y < r₀ := max_lt hlt hr_lb
  have hy_uIcc : y ∈ uIcc (maxPowerSol α r₀ 0) (maxPowerSol α r₀ s) := by
    rw [maxPowerSol_zero, uIcc_of_ge hlt.le]; exact ⟨le_max_left _ _, hy_lt.le⟩
  have hpot_ge := potential_le_of_mem_uIcc hr1 hs hy_uIcc
  have hpot_lt : y ^ 2 * |y - 1| ^ (2 * α) < r₀ ^ 2 * |r₀ - 1| ^ (2 * α) :=
    hmono_pot (le_max_right _ _) hr_lb.le hy_lt
  linarith

/-- **Theorem `\label{t4}` (Exterior case $\alpha \in (-1, 0)$, $1 / (1 + \alpha) < r_0$)**:
`maxPowerSol α r₀` is strictly convex on a bounded symmetric interval $(-s_1, s_1)$ (proved via
`power_quadrature_of_deriv_pos` and integrability of $u^{-(2 + \alpha)}$ on $[M_0, \infty)$), with
$r(s) \to +\infty$ at $\pm s_1$, $r'(s) \to +\infty$ as $s \to s_1^-$, and $r'(s) \to -\infty$ as
$s \to (-s_1)^+$. -/
theorem theorem_t4_exterior {α r₀ : ℝ}
    (hα1 : -1 < α) (hα0 : α < 0) (hr_lb : 1 / (1 + α) < r₀) :
    StrictConvexOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → 0 < deriv (maxPowerSol α r₀) s) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → deriv (maxPowerSol α r₀) s < 0) ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atBot := by
  have h1α_pos : 0 < 1 + α := by linarith
  have hr1 : 1 < r₀ := lt_trans (by rw [one_lt_div h1α_pos]; linarith) hr_lb
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne'
  have hc2 := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).1
  have hode := (isPowerCatenaryODE_iff.mp (isPowerCatenaryIVP_iff.mp hivp).2.1).2
  have hsub_r0 : 0 < (α + 1) * r₀ - 1 := by
    have : 1 < (1 + α) * r₀ := (div_lt_iff₀' h1α_pos).mp hr_lb; linarith
  have hd2_ge : ∀ s ∈ maxPowerDomain α r₀,
      (α + 1) * r₀ - 1 ≤ deriv (deriv (maxPowerSol α r₀)) s := by
    intro s hs
    have hrs_ge := maxPowerSol_ge_init_of_gt_eq hα1 hα0 hr_lb hs
    have hrs_gt1 : 1 < maxPowerSol α r₀ s := hr1.trans_le hrs_ge
    have hprod_pos := mul_pos (zero_lt_one.trans hrs_gt1) (sub_pos.mpr hrs_gt1)
    have hlow : maxPowerSol α r₀ s * (maxPowerSol α r₀ s - 1) * ((α + 1) * r₀ - 1) ≤
        maxPowerSol α r₀ s * (maxPowerSol α r₀ s - 1) * deriv (deriv (maxPowerSol α r₀)) s := by
      have heq := hode s hs
      have h1 : 0 ≤ (α + 2) * maxPowerSol α r₀ s - 2 := by nlinarith
      have h2 : (α + 1) * r₀ - 1 ≤ (α + 1) * maxPowerSol α r₀ s - 1 := by nlinarith
      nlinarith [sq_nonneg (deriv (maxPowerSol α r₀) s)]
    exact (mul_le_mul_iff_of_pos_left hprod_pos).mp hlow
  obtain ⟨hconv, hpos_d, hneg_d⟩ := strictConvex_and_deriv_signs_of_deriv2_pos hr0 hr1.ne'
    fun s hs ↦ hsub_r0.trans_le (hd2_ge s hs)
  set C₀ : ℝ := r₀ ^ 2 * |r₀ - 1| ^ (2 * α)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (sq_pos_of_pos hr0) (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1.ne')) _)
  have h2α_pos : 0 < 2 + 2 * α := by linarith
  let M₀ : ℝ := max (r₀ + 1) ((2 * C₀) ^ ((2 + 2 * α)⁻¹) + 1)
  have hM₀_gt_r0 : r₀ < M₀ := (by linarith : r₀ < r₀ + 1).trans_le (le_max_left _ _)
  have hM₀_gt1 : 1 < M₀ := hr1.trans hM₀_gt_r0
  have hM₀_pow : 2 * C₀ ≤ M₀ ^ (2 + 2 * α) := by
    have hM₀_ge : (2 * C₀) ^ ((2 + 2 * α)⁻¹) ≤ M₀ :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right (r₀ + 1) _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hM₀_ge h2α_pos.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h2α_pos.ne', Real.rpow_one] at hpow
  have hnot_glob : ¬ IsGlobalPowerIVP α r₀ := by
    intro hglob
    have huniv := maxPowerDomain_eq_univ hglob
    set k₀ : ℝ := r₀ * |r₀ - 1| ^ α
    have hk₀_pos : 0 < k₀ :=
      mul_pos hr0 (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hr1.ne')) α)
    have hk₀_sq : k₀ ^ 2 = C₀ := by
      dsimp [k₀, C₀]
      rw [mul_pow, ← Real.rpow_natCast (|r₀ - 1| ^ α) 2, ← Real.rpow_mul (abs_nonneg _),
        Nat.cast_ofNat, mul_comm α 2]
    have hdom_lower : ∀ u ≥ M₀, (1 / √2) * u ^ (2 + α) ≤ u * √(u ^ 2 * |u - 1| ^ (2 * α) - C₀) := by
      intro u hu
      have hu_pos : 0 < u := zero_lt_one.trans (hM₀_gt1.trans_le hu)
      have hmul_ge := potential_rpow_lower_bound hα0 (hM₀_gt1.trans_le hu)
      have hpow_ge : 2 * C₀ ≤ u ^ (2 + 2 * α) :=
        hM₀_pow.trans (Real.rpow_le_rpow (zero_lt_one.trans hM₀_gt1).le hu h2α_pos.le)
      have hsqrt_ge : (1 / √2) * u ^ (1 + α) ≤ √(u ^ 2 * |u - 1| ^ (2 * α) - C₀) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / √2) * u ^ (1 + α))]
        refine Real.sqrt_le_sqrt ?_
        have hsq_eq : ((1 / √2) * u ^ (1 + α)) ^ 2 = (1 / 2 : ℝ) * u ^ (2 + 2 * α) := by
          rw [mul_pow, one_div_pow, Real.sq_sqrt zero_le_two,
            ← Real.rpow_natCast (u ^ (1 + α)) 2, ← Real.rpow_mul hu_pos.le]; ring_nf
        linarith
      have hpow_eq : u * ((1 / √2) * u ^ (1 + α)) = (1 / √2) * u ^ (2 + α) := by
        calc
          u * ((1 / √2) * u ^ (1 + α)) = (1 / √2) * (u * u ^ (1 + α)) := by ring
          _ = (1 / √2) * (u ^ (1 : ℝ) * u ^ (1 + α)) := by rw [Real.rpow_one]
          _ = (1 / √2) * u ^ (2 + α) := by rw [← Real.rpow_add hu_pos]; ring_nf
      linarith [mul_le_mul_of_nonneg_left hsqrt_ge hu_pos.le]
    have hdom_bound : ∀ u ≥ M₀,
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - C₀)) ≤ √2 * u ^ (-(2 + α)) := by
      intro u hu
      have hu_pos : 0 < u := zero_lt_one.trans (hM₀_gt1.trans_le hu)
      calc
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - C₀)) ≤ 1 / ((1 / √2) * u ^ (2 + α)) :=
          one_div_le_one_div_of_le (by positivity) (hdom_lower u hu)
        _ = √2 * u ^ (-(2 + α)) := by
          rw [Real.rpow_neg hu_pos.le]
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne',
            (Real.rpow_pos_of_pos hu_pos (2 + α)).ne']
    let c₂ : ℝ := (α + 1) * r₀ - 1
    let S₁ : ℝ := 2 * (√((M₀ - r₀) / c₂) + 1)
    have hS₁_pos : 0 < S₁ := by positivity
    have hrS₁_ge : M₀ ≤ maxPowerSol α r₀ S₁ := by
      have hdr_lower : ∀ t ∈ Ioo 0 S₁, c₂ * t ≤ deriv (maxPowerSol α r₀) t := by
        intro t ht
        obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (maxPowerSol α r₀))
          (deriv (deriv (maxPowerSol α r₀))) ht.1
          ((continuousOn_deriv_maxPowerSol hr0 hr1.ne').mono (huniv ▸ subset_univ _))
          fun u _ ↦ (differentiableAt_deriv_maxPowerSol hr0 hr1.ne'
            (huniv ▸ mem_univ u)).hasDerivAt
        rw [(isPowerCatenaryIVP_iff.mp hivp).2.2.2.1, sub_zero, sub_zero] at hslope
        have hmul := mul_le_mul_of_nonneg_right (hd2_ge ξ (huniv ▸ mem_univ ξ)) ht.1.le
        rwa [hslope, div_mul_cancel₀ _ ht.1.ne'] at hmul
      obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (maxPowerSol α r₀)
        (deriv (maxPowerSol α r₀)) (half_lt_self hS₁_pos)
        (hc2.continuousOn.mono (huniv ▸ subset_univ _))
        fun t _ ↦ ((hc2.contDiffAt (huniv ▸ univ_mem)).differentiableAt two_ne_zero).hasDerivAt
      have hdη_ge : c₂ * (S₁ / 2) ≤ deriv (maxPowerSol α r₀) η :=
        (mul_le_mul_of_nonneg_left hη.1.le hsub_r0.le).trans
          (hdr_lower η ⟨(half_pos hS₁_pos).trans hη.1, hη.2⟩)
      rw [show S₁ - S₁ / 2 = S₁ / 2 by ring] at hslope2
      have hmul2 := mul_le_mul_of_nonneg_right hdη_ge (half_pos hS₁_pos).le
      rw [hslope2, div_mul_cancel₀ _ (half_pos hS₁_pos).ne'] at hmul2
      have hr_half_ge : r₀ ≤ maxPowerSol α r₀ (S₁ / 2) :=
        maxPowerSol_ge_init_of_gt_eq hα1 hα0 hr_lb (huniv ▸ mem_univ _)
      have hsq_half : (M₀ - r₀) / c₂ ≤ (S₁ / 2) ^ 2 := by
        have h1 : √((M₀ - r₀) / c₂) ≤ S₁ / 2 := by dsimp [S₁]; linarith
        nlinarith [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hM₀_gt_r0.le) hsub_r0.le),
          Real.sqrt_nonneg ((M₀ - r₀) / c₂)]
      have : M₀ - r₀ ≤ c₂ * (S₁ / 2) ^ 2 := (div_le_iff₀' hsub_r0).mp hsq_half
      nlinarith
    have hM₀_uIcc : M₀ ∈ uIcc (maxPowerSol α r₀ 0) (maxPowerSol α r₀ S₁) := by
      rw [maxPowerSol_zero, uIcc_of_le (hM₀_gt_r0.le.trans hrS₁_ge)]; exact ⟨hM₀_gt_r0.le, hrS₁_ge⟩
    obtain ⟨S₀, hS₀_mem, hrS₀⟩ := intermediate_value_uIcc
      (hc2.continuousOn.mono (huniv ▸ subset_univ _)) hM₀_uIcc
    rw [uIcc_of_le hS₁_pos.le] at hS₀_mem
    have hint_tail : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 + α))) (Ioi M₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (zero_lt_one.trans hM₀_gt1)
    let I_tail : ℝ := ∫ u in Ioi M₀, u ^ (-(2 + α))
    let S_big : ℝ := max S₀ (S₀ + k₀ * (√2 * I_tail) + 1)
    have hS_big_ge : S₀ ≤ S_big := le_max_left _ _
    have hquad := power_quadrature_of_deriv_pos (isOpen_maxPowerDomain α r₀)
      (isPreconnected_maxPowerDomain α r₀) hivp hS_big_ge (huniv ▸ subset_univ _)
      fun t ht ↦ hpos_d t (huniv ▸ mem_univ t) (hS₀_mem.1.trans_lt ht.1)
    rw [hrS₀] at hquad
    have hrS_big_ge : M₀ ≤ maxPowerSol α r₀ S_big := by
      rcases eq_or_lt_of_le hS_big_ge with heq | hgt
      · rw [← heq]; exact hrS₀.ge
      · have hmono_r := strictMonoOn_of_deriv_pos (convex_Icc S₀ S_big)
          (hc2.continuousOn.mono (huniv ▸ subset_univ _))
          fun t ht ↦ hpos_d t (huniv ▸ mem_univ t)
            (hS₀_mem.1.trans_lt (by rw [interior_Icc] at ht; exact ht.1))
        rw [← hrS₀]; exact (hmono_r ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt).le
    have hg_cont : ContinuousOn (fun u ↦ 1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - C₀)))
        (Icc M₀ (maxPowerSol α r₀ S_big)) :=
      continuousOn_const.div
        (continuousOn_id.mul ((continuousOn_potential_Icc (α := α) hrS_big_ge
          fun h1 ↦ not_lt_of_ge h1.1 hM₀_gt1).sub continuousOn_const).sqrt)
        fun w hw ↦ by
          have hw_pos : 0 < w := zero_lt_one.trans (hM₀_gt1.trans_le hw.1)
          exact ((by positivity : (0 : ℝ) < (1 / √2) * w ^ (2 + α)).trans_le
            (hdom_lower w hw.1)).ne'
    have hmaj_cont : ContinuousOn (fun u : ℝ ↦ √2 * u ^ (-(2 + α)))
        (Icc M₀ (maxPowerSol α r₀ S_big)) :=
      continuousOn_const.mul (continuousOn_id.rpow_const
        fun u hu ↦ Or.inl ((zero_lt_one.trans hM₀_gt1).trans_le hu.1).ne')
    have hint_le1 := intervalIntegral.integral_mono_on hrS_big_ge
      ((hg_cont.mono (by rw [uIcc_of_le hrS_big_ge])).intervalIntegrable (μ := volume))
      ((hmaj_cont.mono (by rw [uIcc_of_le hrS_big_ge])).intervalIntegrable (μ := volume))
      fun u hu ↦ hdom_bound u hu.1
    have hint_le2 : (∫ u in M₀..maxPowerSol α r₀ S_big, √2 * u ^ (-(2 + α))) ≤ √2 * I_tail := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hrS_big_ge]
      refine mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hint_tail ?_
        (Eventually.of_forall Ioc_subset_Ioi_self)) (Real.sqrt_nonneg 2)
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        Real.rpow_nonneg (zero_lt_one.trans (hM₀_gt1.trans hu)).le _
    change (∫ u in M₀..maxPowerSol α r₀ S_big,
        1 / (u * √(u ^ 2 * |u - 1| ^ (2 * α) - C₀))) = (S_big - S₀) / k₀ at hquad
    have := (div_le_iff₀' hk₀_pos).mp (by linarith : (S_big - S₀) / k₀ ≤ √2 * I_tail)
    linarith [show S₀ + k₀ * (√2 * I_tail) + 1 ≤ S_big from le_max_right _ _]
  obtain ⟨hs₁_pos, _⟩ := maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP hr0 hr1.ne' hnot_glob
  set s₁ : ℝ := maxPowerHalfSpan α r₀
  have hdom : maxPowerDomain α r₀ = Ioo (-s₁) s₁ := maxPowerDomain_eq_Ioo hnot_glob
  have hIco_D : Ico 0 s₁ ⊆ maxPowerDomain α r₀ := fun _ hs ↦ hdom ▸ ⟨by linarith [hs.1], hs.2⟩
  have hr_mono : StrictMonoOn (maxPowerSol α r₀) (Ico 0 s₁) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 s₁) (hc2.continuousOn.mono hIco_D)
      fun s hs ↦ hpos_d s (hIco_D (interior_subset hs)) (by rw [interior_Ico] at hs; exact hs.1)
  have hunb : ¬ BddAbove (maxPowerSol α r₀ '' Ico 0 s₁) := by
    rintro ⟨M, hM⟩
    have hM_ge_r0 : r₀ ≤ M := by
      rw [← maxPowerSol_zero α r₀]; exact hM ⟨0, ⟨le_rfl, hs₁_pos⟩, rfl⟩
    exact not_mem_Icc_Ico_halfSpan hr0 hr1.ne' hnot_glob hr0 hM_ge_r0
      (fun h1 ↦ not_lt_of_ge h1.1 hr1) fun s hs ↦
      ⟨maxPowerSol_ge_init_of_gt_eq hα1 hα0 hr_lb (hIco_D hs), hM ⟨s, hs, rfl⟩⟩
  have hlim_top : Tendsto (maxPowerSol α r₀) (𝓝[<] s₁) atTop :=
    tendsto_nhdsWithin_Iio_atTop_of_monotoneOn hr_mono.monotoneOn hunb
  have hdr_atTop : Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] s₁) atTop := by
    refine tendsto_deriv_atTop_of_sq_atTop hs₁_pos
      (fun s hs ↦ hpos_d s (hIco_D ⟨hs.1.le, hs.2⟩) hs.1) ?_
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [Ioo_mem_nhdsLT hs₁_pos,
      hlim_top.eventually (eventually_ge_atTop (max M₀ (max B 0)))] with s hs hR
    have hs_dom : s ∈ maxPowerDomain α r₀ := hIco_D ⟨hs.1.le, hs.2⟩
    have hfi := power_first_integral (isOpen_maxPowerDomain α r₀)
      (isPreconnected_maxPowerDomain α r₀) hivp hs_dom
    change deriv (maxPowerSol α r₀) s ^ 2 * C₀ =
      maxPowerSol α r₀ s ^ 2 *
        (maxPowerSol α r₀ s ^ 2 * |maxPowerSol α r₀ s - 1| ^ (2 * α) - C₀) at hfi
    have hmul_ge := potential_rpow_lower_bound hα0 (one_lt_maxPowerSol hr1 hs_dom)
    have hpow_ge : 2 * C₀ ≤ maxPowerSol α r₀ s ^ (2 + 2 * α) :=
      hM₀_pow.trans (Real.rpow_le_rpow (zero_lt_one.trans hM₀_gt1).le
        ((le_max_left _ _).trans hR) h2α_pos.le)
    have hR_ge_B : max B 0 ≤ maxPowerSol α r₀ s := (le_max_right _ _).trans hR
    have hrs_gt1 : 1 ≤ maxPowerSol α r₀ s := (one_lt_maxPowerSol hr1 hs_dom).le
    have hrs_sq_ge : max B 0 ≤ maxPowerSol α r₀ s ^ 2 := by nlinarith [le_max_right B 0]
    have hprod_ge : B * C₀ ≤ deriv (maxPowerSol α r₀) s ^ 2 * C₀ := by
      have : B * C₀ ≤ max B 0 * C₀ := mul_le_mul_of_nonneg_right (le_max_left B 0) hC₀_pos.le
      nlinarith [sq_nonneg (maxPowerSol α r₀ s)]
    exact (mul_le_mul_iff_of_pos_right hC₀_pos).mp hprod_ge
  exact ⟨hconv, hpos_d, hneg_d, hnot_glob, hs₁_pos, hdom,
    hlim_top, tendsto_nhdsWithin_Ioi_neg_of_Iio (by simpa [maxPowerSol_neg] using hlim_top),
    hdr_atTop, tendsto_deriv_Ioi_neg_of_Iio_atTop hr0 hr1.ne' hs₁_pos hdom hdr_atTop⟩

/-! ### 5. Classification in the No-Equilibrium Regime $\alpha \le -1$ (Theorem `\label{t6}`) -/

/-- **Theorem `\label{t6}` (Interior case $\alpha \le -1$, $0 < r_0 < 1$)**: `maxPowerSol α r₀`
is strictly convex on a bounded symmetric interval $(-s_1, s_1)$, satisfies $r'(s) > 0$ on
$(0, s_1)$ and $r'(s) < 0$ on $(-s_1, 0)$, converges to $1$ with $r'(s) \to \pm\infty$ at
$\pm s_1$, and intersects `unitCircle` orthogonally at both endpoints. -/
theorem theorem_t6_interior {α r₀ : ℝ}
    (hα : α ≤ -1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    StrictConvexOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → 0 < deriv (maxPowerSol α r₀) s) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → deriv (maxPowerSol α r₀) s < 0) ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atBot ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (maxPowerHalfSpan α r₀))) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (-maxPowerHalfSpan α r₀))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) :=
  interior_convex_regime (by linarith) hr0 hr1

/-- **Theorem `\label{t6}` (Exterior case $\alpha \le -1$, $1 < r_0$)**: `maxPowerSol α r₀`
stays in $(1, r_0]$ on a bounded symmetric interval $(-s_1, s_1)$, is strictly decreasing on
$[0, s_1)$ and strictly increasing on $(-s_1, 0]$, is locally strictly concave at $s = 0$ (and
globally strictly concave when $\alpha \le -2$ or $r_0 \le 2 / (\alpha + 2)$), converges to $1$
with $r'(s) \to \mp\infty$ at $\pm s_1$, and intersects `unitCircle` orthogonally at both
endpoints. -/
theorem theorem_t6_exterior {α r₀ : ℝ}
    (hα : α ≤ -1) (hr1 : 1 < r₀) :
    (∀ s ∈ maxPowerDomain α r₀, 1 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s ≤ r₀) ∧
      (∀ s ∈ maxPowerDomain α r₀, 0 < s → deriv (maxPowerSol α r₀) s < 0) ∧
      (∀ s ∈ maxPowerDomain α r₀, s < 0 → 0 < deriv (maxPowerSol α r₀) s) ∧
      StrictAntiOn (maxPowerSol α r₀) (Ico 0 (maxPowerHalfSpan α r₀)) ∧
      StrictMonoOn (maxPowerSol α r₀) (Ioc (-maxPowerHalfSpan α r₀) 0) ∧
      deriv (deriv (maxPowerSol α r₀)) 0 < 0 ∧
      ((α ≤ -2 ∨ (0 < α + 2 ∧ r₀ ≤ 2 / (α + 2))) →
        StrictConcaveOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀)) ∧
      ¬ IsGlobalPowerIVP α r₀ ∧
      0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (maxPowerSol α r₀) (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 1) ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀)) atBot ∧
      Tendsto (deriv (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀)) atTop ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[<] (maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (maxPowerHalfSpan α r₀))) ∧
      Tendsto (nonparamCurve (maxPowerSol α r₀)) (𝓝[>] (-maxPowerHalfSpan α r₀))
        (𝓝 (MinimalSurface.polarCoords 1 (-maxPowerHalfSpan α r₀))) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[<] (maxPowerHalfSpan α r₀)) (𝓝 0) ∧
      Tendsto
        (fun s ↦ inner ℝ (polarUnitNormal (maxPowerSol α r₀) s)
          (nonparamCurve (maxPowerSol α r₀) s))
        (𝓝[>] (-maxPowerHalfSpan α r₀)) (𝓝 0) := by
  have hsub : (α + 1) * r₀ < 1 := by
    have : 0 < r₀ := zero_lt_one.trans hr1; nlinarith
  obtain ⟨hbnds, hneg_d, hpos_d, hanti, hmono, hd2_0, hng, hs₁, hdom,
    hl1, hl2, hd1, hd2, hc1, hc2, hi1, hi2⟩ := exterior_sub_eq_regime hr1 hsub (by linarith)
  have hconc_imp : (α ≤ -2 ∨ (0 < α + 2 ∧ r₀ ≤ 2 / (α + 2))) →
      StrictConcaveOn ℝ (maxPowerDomain α r₀) (maxPowerSol α r₀) :=
    fun hth ↦ (strictConcaveOn_maxPowerSol_of_le_threshold (zero_lt_one.trans hr1) hr1.ne'
      (fun s hs ↦ (hbnds s hs).1) hth).2
  exact ⟨hbnds, hneg_d, hpos_d, hanti, hmono, hd2_0, hconc_imp, hng, hs₁, hdom,
    hl1, hl2, hd1, hd2, hc1, hc2, hi1, hi2⟩

/-! ### 6. Circle-Inversion Symmetry at $\alpha = -2$ (Corollary after Theorem `\label{t6}`) -/

private lemma hasDerivAt_inv_comp_and_deriv {I : Set ℝ} {r : ℝ → ℝ}
    (hI : IsOpen I) (hc2 : ContDiffOn ℝ 2 r I)
    (hr0 : ∀ s ∈ I, r s ≠ 0) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ (r t)⁻¹) s = -deriv r s / r s ^ 2 ∧
      deriv (deriv (fun t ↦ (r t)⁻¹)) s =
        (-r s * deriv (deriv r) s + 2 * deriv r s ^ 2) / r s ^ 3 := by
  have hdr_at : DifferentiableAt ℝ r s :=
    (hc2.contDiffAt (hI.mem_nhds hs)).differentiableAt two_ne_zero
  have hd1 : ∀ t ∈ I, deriv (fun u ↦ (r u)⁻¹) t = -deriv r t / r t ^ 2 := fun t ht ↦
    (((hc2.contDiffAt (hI.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt.inv
      (hr0 t ht)).congr_deriv (by ring) |>.deriv
  refine ⟨hd1 s hs, ?_⟩
  have hev : deriv (fun u ↦ (r u)⁻¹) =ᶠ[𝓝 s] fun u ↦ -deriv r u / r u ^ 2 :=
    Filter.eventually_of_mem (hI.mem_nhds hs) fun u hu ↦ hd1 u hu
  have hnum : HasDerivAt (fun u ↦ -deriv r u) (-deriv (deriv r) s) s :=
    (differentiableAt_deriv_of_contDiffOn_two hI hc2 hs).hasDerivAt.neg
  have hden : HasDerivAt (fun u ↦ r u ^ 2) (2 * r s * deriv r s) s := by
    simpa [sq] using (hdr_at.hasDerivAt.fun_mul hdr_at.hasDerivAt).congr_deriv (by ring)
  rw [hev.deriv_eq, (hnum.fun_div hden (pow_ne_zero 2 (hr0 s hs))).deriv]
  have hrs_ne : r s ≠ 0 := hr0 s hs
  field_simp [hrs_ne]
  ring

/-- **Inversion invariance of the $\alpha = -2$ Euler--Lagrange ODE**: if $r(s)$ solves
`IsPowerCatenaryODE (-2)` on an open set $I$ with $r(s) > 0$ and $r(s) \ne 1$, then its
unit-circle inversion $\rho(s) = r(s)^{-1}$ also solves `IsPowerCatenaryODE (-2)` on $I$. -/
theorem isPowerCatenaryODE_neg_two_inv {I : Set ℝ} {r : ℝ → ℝ}
    (hI : IsOpen I) (hode : IsPowerCatenaryODE (-2) I r)
    (hr : ∀ s ∈ I, 0 < r s ∧ r s ≠ 1) :
    IsPowerCatenaryODE (-2) I (fun s ↦ (r s)⁻¹) := by
  rw [isPowerCatenaryODE_iff] at hode ⊢
  refine ⟨hode.1.inv fun s hs ↦ (hr s hs).1.ne', fun s hs ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hasDerivAt_inv_comp_and_deriv hI hode.1 (fun t ht ↦ (hr t ht).1.ne') hs
  rw [hd1, hd2]
  have hrs_ne : r s ≠ 0 := (hr s hs).1.ne'
  have hd2_eq : r s * (r s - 1) * deriv (deriv r) s =
      -2 * deriv r s ^ 2 - (r s + 1) * r s ^ 2 := by
    have := hode.2 s hs; linear_combination this
  have hinv_sq : (r s)⁻¹ ^ 2 * r s ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hrs_ne, one_pow]
  have hinv_cub : (r s)⁻¹ ^ 3 * r s ^ 3 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hrs_ne, one_pow]
  apply mul_left_cancel₀ (pow_ne_zero 5 hrs_ne)
  calc
    r s ^ 5 * ((r s)⁻¹ * ((r s)⁻¹ - 1) *
        ((-r s * deriv (deriv r) s + 2 * deriv r s ^ 2) / r s ^ 3))
      = (r s * (r s)⁻¹) * (r s * ((r s)⁻¹ - 1)) *
          (r s ^ 3 * ((-r s * deriv (deriv r) s + 2 * deriv r s ^ 2) / r s ^ 3)) := by ring
    _ = 1 * (1 - r s) * (-r s * deriv (deriv r) s + 2 * deriv r s ^ 2) := by
          rw [mul_inv_cancel₀ hrs_ne, mul_sub, mul_inv_cancel₀ hrs_ne, mul_one,
            mul_div_cancel₀ _ (pow_ne_zero 3 hrs_ne)]
    _ = r s * (r s - 1) * deriv (deriv r) s + 2 * (1 - r s) * deriv r s ^ 2 := by ring
    _ = -2 * r s * deriv r s ^ 2 - (r s + 1) * r s ^ 2 := by rw [hd2_eq]; ring
    _ = -2 * r s * (-deriv r s / r s ^ 2 * r s ^ 2) ^ 2 -
          r s ^ 2 * ((r s)⁻¹ ^ 3 * r s ^ 3) - r s ^ 3 * ((r s)⁻¹ ^ 2 * r s ^ 2) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hrs_ne), hinv_cub, hinv_sq]; ring
    _ = r s ^ 5 * (((-2 + 2) * (r s)⁻¹ - 2) * (-deriv r s / r s ^ 2) ^ 2 +
          ((-2 + 1) * (r s)⁻¹ - 1) * (r s)⁻¹ ^ 2) := by ring

private lemma isPowerCatenaryIVP_maxPowerSol_neg_two_inv {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    IsPowerCatenaryIVP (-2) r₀⁻¹ (maxPowerDomain (-2) r₀)
      (fun s ↦ (maxPowerSol (-2) r₀ s)⁻¹) := by
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := -2) hr0 hr1
  obtain ⟨h0D, hode, hr0_eq, hdr0, hdom⟩ := (isPowerCatenaryIVP_iff).mp hivp
  have hD_open : IsOpen (maxPowerDomain (-2) r₀) := isOpen_maxPowerDomain (-2) r₀
  have hd1_0 := (hasDerivAt_inv_comp_and_deriv hD_open (isPowerCatenaryODE_iff.mp hode).1
    (fun t ht ↦ (hdom t ht).1.ne') h0D).1
  refine (isPowerCatenaryIVP_iff).mpr
    ⟨h0D, isPowerCatenaryODE_neg_two_inv hD_open hode hdom, ?_, ?_, fun s hs ↦ ?_⟩
  · simp [hr0_eq]
  · simp [hd1_0, hdr0]
  · exact ⟨inv_pos.mpr (hdom s hs).1, inv_ne_one.mpr (hdom s hs).2⟩

/-- **Inversion symmetry of maximal domains at $\alpha = -2$**: for every $r_0 > 0$ with
$r_0 \ne 1$, `maxPowerDomain (-2) r₀ = maxPowerDomain (-2) r₀⁻¹`. -/
theorem maxPowerDomain_neg_two_inv {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    maxPowerDomain (-2) r₀ = maxPowerDomain (-2) r₀⁻¹ := by
  have hsub : ∀ {a : ℝ}, 0 < a → a ≠ 1 → maxPowerDomain (-2) a ⊆ maxPowerDomain (-2) a⁻¹ := by
    intro a ha0 ha1
    exact (subset_and_eqOn_maxPowerSol_of_isPowerCatenaryIVP (inv_pos.mpr ha0)
      (inv_ne_one.mpr ha1) (isOpen_maxPowerDomain (-2) a) (isPreconnected_maxPowerDomain (-2) a)
      (isPowerCatenaryIVP_maxPowerSol_neg_two_inv ha0 ha1)).1
  refine Subset.antisymm (hsub hr0 hr1) ?_
  simpa using hsub (inv_pos.mpr hr0) (inv_ne_one.mpr hr1)

/-- **Inversion symmetry of maximal solutions at $\alpha = -2$**: for every $r_0 > 0$ with
$r_0 \ne 1$ and every $s \in \mathrm{maxPowerDomain}(-2, r_0)$,
`maxPowerSol (-2) r₀ s = (maxPowerSol (-2) r₀⁻¹ s)⁻¹`. -/
theorem maxPowerSol_neg_two_inv {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain (-2) r₀) :
    maxPowerSol (-2) r₀ s = (maxPowerSol (-2) r₀⁻¹ s)⁻¹ := by
  have heq := (subset_and_eqOn_maxPowerSol_of_isPowerCatenaryIVP (inv_pos.mpr hr0)
    (inv_ne_one.mpr hr1) (isOpen_maxPowerDomain (-2) r₀) (isPreconnected_maxPowerDomain (-2) r₀)
    (isPowerCatenaryIVP_maxPowerSol_neg_two_inv hr0 hr1)).2 hs
  dsimp at heq
  rw [← heq, inv_inv]

end Papers.arxiv_2405_12947
