module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.FixedCentersAnalysis
public import Papers.arxiv_2411_04990.SequentialGradientDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fixed-Center Causal Attention Dynamics: Parameter Regime and Circular Helpers

Establishes the analytic parameter-regime tightening for `Theorem \ref{thm:fixed_centers}` of
Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v1`, `main_arxiv.tex:721-746, 1681-1752`),
along with circular wrapping triangle inequalities and prefix vector-field correspondence lemmas.

## Main declarations

- `Papers.«arxiv-2411.04990».sixteen_div_pi_sq_lt_beta_of_three_le`: for $m \ge 2$ and $N \ge 3$,
  the separation and parameter conditions of `Theorem \ref{thm:fixed_centers}` enforce
  $16 / \pi^2 < \beta$, $\beta^{-1/2} < \pi / 4$, $\varepsilon \beta^{-1/2} < \tau_\beta^*$,
  and $\tau_\beta^* + \varepsilon \beta^{-1/2} < \pi / 2$.
- `Papers.«arxiv-2411.04990».cluster_tightening_bound`: proves
  $N h((c - 2\varepsilon) \beta^{-1/2}) < h(\tau_\beta^* / 2)$ when $16 / \pi^2 < \beta$ and
  $N \ge 0$, closing the standalone same-cluster Jacobian gap (`main_arxiv.tex:1741-1748`) for
  $\varepsilon$ near $\tau_\beta^* \sqrt{\beta}$.
- `Papers.«arxiv-2411.04990».seqGradPrefixField_fixedCenters_eq`: identifies the $p$-particle prefix
  sequential gradient field with `fixedCentersField`.
- `Papers.«arxiv-2411.04990».abs_wrapAngle_add_le`,
  `Papers.«arxiv-2411.04990».abs_wrapAngle_sub_le`,
  `Papers.«arxiv-2411.04990».wrapAngle_sub_eq_diff`: circular geodesic metric and difference
  identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

/-! ### Section 1: Parameter Regime Bounds for `m ≥ 2` and `N ≥ 3` -/

section ParameterRegimeBounds

private lemma exp_neg_ge_taylor3 {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hp2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t ↦ by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have hp3 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).div_const 6 using 1
    ring
  have hf' : ∀ t : ℝ, HasDerivAt f (-Real.exp (-t) + (1 - t + t ^ 2 / 2)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      refine ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).fun_neg).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have hp := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add
        (hp2 t)).fun_sub (hp3 t)
      exact hp.congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hf'' : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-s) + (1 - s + s ^ 2 / 2))
      (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      refine (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).fun_neg).fun_neg).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have hp := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add (hp2 t)
      exact hp.congr_deriv (by ring)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hf'_mono : MonotoneOn (fun s : ℝ ↦ -Real.exp (-s) + (1 - s + s ^ 2 / 2)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hf'' t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hf'' t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hf' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hf' t).deriv]
        simpa using hf'_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
  have h0 : f 0 ≤ f u := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at h0
  linarith [show Real.exp (-(0 : ℝ)) - (1 - 0 + 0 ^ 2 / 2 - 0 ^ 3 / 6) = 0 by simp]

private lemma exp_neg_ge_pow_eight {t B : ℝ} (ht_nn : 0 ≤ t) (htB : t ≤ B) (hB : B < 8) :
    (1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ^ 8 ≤ Real.exp (-t) := by
  have h1 : (1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ≤ Real.exp (-(B / 8)) :=
    exp_neg_ge_taylor3 (by linarith)
  have h0 : 0 ≤ 1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6 := by
    nlinarith [sq_nonneg (B / 8), show B / 8 < 1 by linarith]
  calc
    (1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ^ 8
        ≤ (Real.exp (-(B / 8))) ^ 8 := pow_le_pow_left₀ h0 h1 8
    _ = Real.exp (-B) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)

private lemma one_sub_sq_div_two_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  let f : ℝ → ℝ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2)
  have hp2 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := fun s ↦ by
    simpa using (hasDerivAt_pow 2 s).div_const 2
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun s _ ↦ (by fun_prop : Differentiable ℝ f).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs
        have hd : deriv f s = s - Real.sin s := by
          have hc := (Real.hasDerivAt_cos s).fun_sub
            ((hasDerivAt_const s (1 : ℝ)).fun_sub (hp2 s))
          exact hc.deriv.trans (by ring)
        rw [hd]
        exact sub_nonneg.mpr (Real.sin_le hs.le)
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp only [f] at h0
  linarith [Real.cos_zero]

private lemma sin_antitoneOn_pi_div_two_to_pi {a b : ℝ} (ha : Real.pi / 2 ≤ a)
    (hb : b ≤ 3 * Real.pi / 2) (hab : a ≤ b) : Real.sin b ≤ Real.sin a := by
  have h1 : Real.pi - b ≤ Real.pi - a := by linarith
  have h2 := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  simpa [Real.sin_pi_sub] using h2

private lemma sin_strictAntiOn_pi_div_two_to_pi {a b : ℝ} (ha : Real.pi / 2 ≤ a)
    (hb : b ≤ 3 * Real.pi / 2) (hab : a < b) : Real.sin b < Real.sin a := by
  have h1 : Real.pi - b < Real.pi - a := by linarith
  have h2 := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  simpa [Real.sin_pi_sub] using h2

private lemma sin_ge_sqrt_two_div_two {x : ℝ} (hx : x ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4)) :
    Real.sqrt 2 / 2 ≤ Real.sin x := by
  rcases le_or_gt x (Real.pi / 2) with hx_le | hx_gt
  · have h := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hx.1], hx_le⟩ hx.1
    rwa [Real.sin_pi_div_four] at h
  · have h := sin_antitoneOn_pi_div_two_to_pi hx_gt.le
      (by linarith [hx.2, Real.pi_pos]) hx.2
    rwa [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four] at h

private lemma cubic_sin_lb_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.sqrt 2) (hab : a ≤ b) :
    a - a ^ 3 / 6 ≤ b - b ^ 3 / 6 := by
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 6 := by
    have h1 : a ≤ Real.sqrt 2 := hab.trans hb
    have h2 : a ^ 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : b ^ 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h4 : a * b ≤ 2 := by nlinarith [sq_nonneg (a - b)]
    linarith
  have hdiff : (b - b ^ 3 / 6) - (a - a ^ 3 / 6) =
      (b - a) * (6 - (a ^ 2 + a * b + b ^ 2)) / 6 := by ring
  have hnonneg : 0 ≤ (b - a) * (6 - (a ^ 2 + a * b + b ^ 2)) / 6 := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    have : 0 ≤ 6 - (a ^ 2 + a * b + b ^ 2) := sub_nonneg.mpr hsq
    positivity
  linarith

private lemma three_mul_h_gt_of_Ioc_one_pi_div_two {β x_eps x₁ : ℝ} (_hβ_lt : β < 1.622)
    (hx_eps_lt_pi4 : x_eps < Real.pi / 4) (hx1_gt : 1 < x₁) (hx1_pi2 : x₁ ≤ Real.pi / 2)
    (hcos_x₁ : -Real.cos (Real.pi / 4 + 2 * x_eps) ≤ Real.cos x₁)
    (hpi4_ub : Real.pi / 4 < 0.7854) (hpi4_lb : (0.7853 : ℝ) < Real.pi / 4)
    (h_lower : ∀ (B S : ℝ), 0 ≤ S → B < 8 →
      1 - Real.cos x₁ ≤ B / 1.622 → S ≤ Real.sin x₁ →
      3 * ((1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ^ 8 * S) ≤
        3 * interactionH β x₁) :
    x_eps < 3 * interactionH β x₁ := by
  have hpi2_eq : Real.pi / 2 = 2 * (Real.pi / 4) := by ring
  have hsin_1 : (1 : ℝ) - 1 ^ 3 / 6 ≤ Real.sin x₁ := by
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], hx1_pi2⟩ hx1_gt.le
    exact (Real.sin_gt_sub_cube zero_lt_one).le.trans h1
  rcases le_or_gt x_eps 0.41 with hxe | hxe'
  · have hcos0 : 0 ≤ Real.cos x₁ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx1_pi2⟩
    have h1 : 1 - Real.cos x₁ ≤ 1.622 / 1.622 := by linarith only [hcos0]
    have h2 := h_lower 1.622 (5 / 6) (by norm_num) (by norm_num) h1 (by linarith only [hsin_1])
    have hnum : (0.41 : ℝ) < 3 * ((1 - 1.622 / 8 + (1.622 / 8) ^ 2 / 2 -
        (1.622 / 8) ^ 3 / 6) ^ 8 * (5 / 6)) := by norm_num
    linarith only [h2, hnum, hxe]
  · have hcos_neg_le : Real.cos (Real.pi / 4 + 2 * x_eps) ≤
        -(2 / Real.pi) * (2 * x_eps - Real.pi / 4) := by
      set w := 2 * x_eps - Real.pi / 4
      have hw_mem : w ∈ Set.Icc 0 (Real.pi / 2) :=
        ⟨by dsimp [w]; linarith only [hxe', hpi4_ub],
         by dsimp [w]; linarith only [hx_eps_lt_pi4, hpi4_lb]⟩
      have heq : Real.cos (Real.pi / 4 + 2 * x_eps) = -Real.sin w := by
        rw [show Real.pi / 4 + 2 * x_eps = w + Real.pi / 2 by dsimp [w]; ring,
          Real.cos_add_pi_div_two]
      have hsin_lb := Real.mul_le_sin hw_mem.1 hw_mem.2
      rw [heq]; linarith only [hsin_lb]
    have h2_pi : (0.636 : ℝ) ≤ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
      linarith only [hpi_ub]
    rcases le_or_gt x_eps 0.5 with hxe2 | hxe2'
    · have hw_lb : 2 * 0.41 - 0.7854 ≤ 2 * x_eps - Real.pi / 4 := by linarith only [hxe', hpi4_ub]
      have hmul := mul_le_mul h2_pi hw_lb (by norm_num) (by positivity)
      have h1 : 1 - Real.cos x₁ ≤ 1.587 / 1.622 := by linarith only [hcos_x₁, hcos_neg_le, hmul]
      have h2 := h_lower 1.587 (5 / 6) (by norm_num) (by norm_num) h1 (by linarith only [hsin_1])
      have hnum : (0.5 : ℝ) < 3 * ((1 - 1.587 / 8 + (1.587 / 8) ^ 2 / 2 -
          (1.587 / 8) ^ 3 / 6) ^ 8 * (5 / 6)) := by norm_num
      linarith only [h2, hnum, hxe2]
    · rcases le_or_gt x_eps 0.6 with hxe3 | hxe3'
      · have hw_lb : 2 * 0.5 - 0.7854 ≤ 2 * x_eps - Real.pi / 4 := by
          linarith only [hxe2', hpi4_ub]
        have hmul := mul_le_mul h2_pi hw_lb (by norm_num) (by positivity)
        have h1 : 1 - Real.cos x₁ ≤ 1.401 / 1.622 := by linarith only [hcos_x₁, hcos_neg_le, hmul]
        have h2 := h_lower 1.401 (5 / 6) (by norm_num) (by norm_num) h1 (by linarith only [hsin_1])
        have hnum : (0.6 : ℝ) < 3 * ((1 - 1.401 / 8 + (1.401 / 8) ^ 2 / 2 -
            (1.401 / 8) ^ 3 / 6) ^ 8 * (5 / 6)) := by norm_num
        linarith only [h2, hnum, hxe3]
      · rcases le_or_gt x_eps 0.7 with hxe4 | hxe4'
        · have hw_lb : 2 * 0.6 - 0.7854 ≤ 2 * x_eps - Real.pi / 4 := by
            linarith only [hxe3', hpi4_ub]
          have hmul := mul_le_mul h2_pi hw_lb (by norm_num) (by positivity)
          have h1 : 1 - Real.cos x₁ ≤ 1.195 / 1.622 := by
            linarith only [hcos_x₁, hcos_neg_le, hmul]
          have h2 := h_lower 1.195 (5 / 6) (by norm_num) (by norm_num) h1
            (by linarith only [hsin_1])
          have hnum : (0.7 : ℝ) < 3 * ((1 - 1.195 / 8 + (1.195 / 8) ^ 2 / 2 -
              (1.195 / 8) ^ 3 / 6) ^ 8 * (5 / 6)) := by norm_num
          linarith only [h2, hnum, hxe4]
        · have hw_lb : 2 * 0.7 - 0.7854 ≤ 2 * x_eps - Real.pi / 4 := by
            linarith only [hxe4', hpi4_ub]
          have hmul := mul_le_mul h2_pi hw_lb (by norm_num) (by positivity)
          have h1 : 1 - Real.cos x₁ ≤ 0.989 / 1.622 := by
            linarith only [hcos_x₁, hcos_neg_le, hmul]
          have h2 := h_lower 0.989 (5 / 6) (by norm_num) (by norm_num) h1
            (by linarith only [hsin_1])
          have hnum : Real.pi / 4 < 3 * ((1 - 0.989 / 8 + (0.989 / 8) ^ 2 / 2 -
              (0.989 / 8) ^ 3 / 6) ^ 8 * (5 / 6)) := by
            have hnum' : (0.7854 : ℝ) < 3 * ((1 - 0.989 / 8 + (0.989 / 8) ^ 2 / 2 -
                (0.989 / 8) ^ 3 / 6) ^ 8 * (5 / 6)) := by norm_num
            linarith only [hpi4_ub, hnum']
          linarith only [h2, hnum, hx_eps_lt_pi4]

private lemma three_mul_h_gt_of_gt_pi_div_two {β s x_eps x₁ : ℝ} (_hβ_pos : 0 < β)
    (_hβ_lt : β < 1.622) (hs_ge_pi4 : Real.pi / 4 ≤ s) (hx_eps_pos : 0 < x_eps)
    (_hx_eps_lt_pi4 : x_eps < Real.pi / 4) (hx1_gt_pi2 : Real.pi / 2 < x₁)
    (hx₁_hi : x₁ < Real.pi - s - 2 * x_eps) (hsin_x₁_base : Real.sqrt 2 / 2 ≤ Real.sin x₁)
    (hcos_x₁ : -Real.cos (Real.pi / 4 + 2 * x_eps) ≤ Real.cos x₁)
    (hpi4_ub : Real.pi / 4 < 0.7854) (hpi4_lb : (0.7853 : ℝ) < Real.pi / 4)
    (hs2_gt : (1.4142 : ℝ) < Real.sqrt 2)
    (h_lower : ∀ (B S : ℝ), 0 ≤ S → B < 8 →
      1 - Real.cos x₁ ≤ B / 1.622 → S ≤ Real.sin x₁ →
      3 * ((1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ^ 8 * S) ≤
        3 * interactionH β x₁) :
    x_eps < 3 * interactionH β x₁ := by
  have hpi2_eq : Real.pi / 2 = 2 * (Real.pi / 4) := by ring
  have h_xeps_pi8 : x_eps < Real.pi / 8 := by
    have h2 : 2 * x_eps < Real.pi / 4 := by
      have hpi_eq : Real.pi = 4 * (Real.pi / 4) := by ring
      linarith only [hx1_gt_pi2, hx₁_hi, hs_ge_pi4, hpi2_eq, hpi_eq]
    rw [show Real.pi / 8 = (Real.pi / 4) / 2 by ring]
    linarith only [h2]
  have hsin_anti : Real.sin (Real.pi / 4 + 2 * x_eps) ≤ Real.sin x₁ := by
    have h1 : x₁ ≤ Real.pi - (Real.pi / 4 + 2 * x_eps) := by linarith only [hx₁_hi, hs_ge_pi4]
    have h2 := sin_antitoneOn_pi_div_two_to_pi hx1_gt_pi2.le (by linarith [Real.pi_pos]) h1
    rwa [Real.sin_pi_sub] at h2
  have hcos_le_lin : Real.cos (Real.pi / 4 + 2 * x_eps) ≤ Real.pi / 4 - 2 * x_eps := by
    have heq : Real.cos (Real.pi / 4 + 2 * x_eps) = Real.sin (Real.pi / 4 - 2 * x_eps) := by
      rw [← Real.sin_pi_div_two_sub]; congr 1; ring
    rw [heq]; exact Real.sin_le (by linarith)
  have h_sin_lb_mid : ∀ {a : ℝ}, 0 < a → Real.pi / 4 + 2 * a ≤ Real.pi / 2 →
      Real.pi / 4 + 2 * a ≤ Real.pi / 4 + 2 * x_eps →
      (Real.pi / 4 + 2 * a) - (Real.pi / 4 + 2 * a) ^ 3 / 6 ≤ Real.sin x₁ := by
    intro a ha0 ha_pi hle
    have h1 : Real.sin (Real.pi / 4 + 2 * a) ≤ Real.sin (Real.pi / 4 + 2 * x_eps) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], ha_pi⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ hle
    exact (Real.sin_gt_sub_cube (by linarith [Real.pi_pos])).le.trans (h1.trans hsin_anti)
  rcases le_or_gt x_eps 0.125 with hxe1 | hxe1'
  · have hcos : Real.cos (Real.pi / 4 + 2 * x_eps) ≤ Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hs2_lt : Real.sqrt 2 < 1.4143 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h1 : 1 - Real.cos x₁ ≤ 2.77 / 1.622 := by linarith
    have h2 := h_lower 2.77 (1.4142 / 2) (by norm_num) (by norm_num) h1
      (by linarith only [hsin_x₁_base, hs2_gt])
    have hnum : (0.125 : ℝ) < 3 * ((1 - 2.77 / 8 + (2.77 / 8) ^ 2 / 2 -
        (2.77 / 8) ^ 3 / 6) ^ 8 * (1.4142 / 2)) := by norm_num
    linarith only [h2, hnum, hxe1]
  · rcases le_or_gt x_eps 0.19 with hxe2 | hxe2'
    · have hsin_v : (0.85 : ℝ) ≤ Real.sin x₁ := by
        have hs1 : (0.85 : ℝ) ≤ (1.035 : ℝ) - 1.035 ^ 3 / 6 := by norm_num
        have hs2 := h_sin_lb_mid (a := 0.125) (by norm_num)
          (by rw [hpi2_eq]; linarith only [hpi4_lb]) (by linarith only [hxe1'])
        have hcub := cubic_sin_lb_mono (a := 1.035) (b := Real.pi / 4 + 2 * 0.125)
          (by norm_num) (by linarith only [hpi4_ub, hs2_gt]) (by linarith only [hpi4_lb])
        linarith only [hs1, hs2, hcub]
      have h1 : 1 - Real.cos x₁ ≤ 2.491 / 1.622 := by
        linarith only [hcos_x₁, hcos_le_lin, hpi4_ub, hxe1']
      have h2 := h_lower 2.491 0.85 (by norm_num) (by norm_num) h1 hsin_v
      have hnum : (0.19 : ℝ) < 3 * ((1 - 2.491 / 8 + (2.491 / 8) ^ 2 / 2 -
          (2.491 / 8) ^ 3 / 6) ^ 8 * 0.85) := by norm_num
      linarith only [h2, hnum, hxe2]
    · rcases le_or_gt x_eps 0.27 with hxe3 | hxe3'
      · have hsin_v : (0.9 : ℝ) ≤ Real.sin x₁ := by
          have hs1 : (0.9 : ℝ) ≤ (1.165 : ℝ) - 1.165 ^ 3 / 6 := by norm_num
          have hs2 := h_sin_lb_mid (a := 0.19) (by norm_num)
            (by rw [hpi2_eq]; linarith only [hpi4_lb]) (by linarith only [hxe2'])
          have hcub := cubic_sin_lb_mono (a := 1.165) (b := Real.pi / 4 + 2 * 0.19)
            (by norm_num) (by linarith only [hpi4_ub, hs2_gt]) (by linarith only [hpi4_lb])
          linarith only [hs1, hs2, hcub]
        have h1 : 1 - Real.cos x₁ ≤ 2.28 / 1.622 := by
          linarith only [hcos_x₁, hcos_le_lin, hpi4_ub, hxe2']
        have h2 := h_lower 2.28 0.9 (by norm_num) (by norm_num) h1 hsin_v
        have hnum : (0.27 : ℝ) < 3 * ((1 - 2.28 / 8 + (2.28 / 8) ^ 2 / 2 -
            (2.28 / 8) ^ 3 / 6) ^ 8 * 0.9) := by norm_num
        linarith only [h2, hnum, hxe3]
      · rcases le_or_gt x_eps 0.35 with hxe4 | hxe4'
        · have hsin_v : (0.935 : ℝ) ≤ Real.sin x₁ := by
            have hs1 : (0.935 : ℝ) ≤ (1.325 : ℝ) - 1.325 ^ 3 / 6 := by norm_num
            have hs2 := h_sin_lb_mid (a := 0.27) (by norm_num)
              (by rw [hpi2_eq]; linarith only [hpi4_lb]) (by linarith only [hxe3'])
            have hcub := cubic_sin_lb_mono (a := 1.325) (b := Real.pi / 4 + 2 * 0.27)
              (by norm_num) (by linarith only [hpi4_ub, hs2_gt]) (by linarith only [hpi4_lb])
            linarith only [hs1, hs2, hcub]
          have h1 : 1 - Real.cos x₁ ≤ 2.021 / 1.622 := by
            linarith only [hcos_x₁, hcos_le_lin, hpi4_ub, hxe3']
          have h2 := h_lower 2.021 0.935 (by norm_num) (by norm_num) h1 hsin_v
          have hnum : (0.35 : ℝ) < 3 * ((1 - 2.021 / 8 + (2.021 / 8) ^ 2 / 2 -
              (2.021 / 8) ^ 3 / 6) ^ 8 * 0.935) := by norm_num
          linarith only [h2, hnum, hxe4]
        · have hsin_v : (0.938 : ℝ) ≤ Real.sin x₁ := by
            have hs2 := h_sin_lb_mid (a := 0.35) (by norm_num)
              (by rw [hpi2_eq]; linarith only [hpi4_lb]) (by linarith only [hxe4'])
            set b := Real.pi / 4 + 2 * 0.35
            have hb_lo : (1.4853 : ℝ) ≤ b := by dsimp [b]; linarith only [hpi4_lb]
            have hb_hi : b ≤ 1.4854 := by dsimp [b]; linarith only [hpi4_ub]
            have hsq_hi : b ^ 2 ≤ 1.4854 ^ 2 := by nlinarith
            have hprod : (1.4853 : ℝ) * (1 - 1.4854 ^ 2 / 6) ≤ b * (1 - b ^ 2 / 6) := by
              nlinarith
            have hnum_b : (0.938 : ℝ) ≤ (1.4853 : ℝ) * (1 - 1.4854 ^ 2 / 6) := by norm_num
            have hid_b : b - b ^ 3 / 6 = b * (1 - b ^ 2 / 6) := by ring
            linarith only [hs2, hprod, hnum_b, hid_b]
          have h1 : 1 - Real.cos x₁ ≤ 1.761 / 1.622 := by
            linarith only [hcos_x₁, hcos_le_lin, hpi4_ub, hxe4']
          have h2 := h_lower 1.761 0.938 (by norm_num) (by norm_num) h1 hsin_v
          have hnum : Real.pi / 8 < 3 * ((1 - 1.761 / 8 + (1.761 / 8) ^ 2 / 2 -
              (1.761 / 8) ^ 3 / 6) ^ 8 * 0.938) := by
            have hnum' : (0.3927 : ℝ) < 3 * ((1 - 1.761 / 8 + (1.761 / 8) ^ 2 / 2 -
                (1.761 / 8) ^ 3 / 6) ^ 8 * 0.938) := by norm_num
            have hpi8_ub : Real.pi / 8 < 0.3927 := by
              rw [show Real.pi / 8 = (Real.pi / 4) / 2 by ring]; linarith only [hpi4_ub]
            linarith only [hpi8_ub, hnum']
          linarith only [h2, hnum, h_xeps_pi8]

private lemma three_mul_h_gt_of_beta_le {β s x_eps x₁ : ℝ}
    (hβ_lb : 4 / Real.pi ^ 2 < β) (hβ_ub : β ≤ 16 / Real.pi ^ 2)
    (hs_eq : s = β ^ (-1 / 2 : ℝ)) (hs_pos : 0 < s)
    (hx_eps_pos : 0 < x_eps) (hx_sum_lt : x_eps < Real.pi / 2 - s)
    (hx₁_lo : s < x₁) (hx₁_hi : x₁ < Real.pi - s - 2 * x_eps) :
    x_eps < 3 * interactionH β x₁ := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ_lb
  have hs_ge_pi4 : Real.pi / 4 ≤ s := by
    have hsq : (Real.pi / 4) ^ 2 ≤ s ^ 2 := by
      rw [hs_eq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ_pos.le,
        inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hβ_pos.le,
        div_pow, le_inv_comm₀ (by positivity) hβ_pos]
      have heq : (Real.pi ^ 2 / 4 ^ 2)⁻¹ = 16 / Real.pi ^ 2 := by field_simp; ring
      linarith
    nlinarith [Real.pi_pos]
  have hs_lt_pi2 : s < Real.pi / 2 := by
    have hsq : s ^ 2 < (Real.pi / 2) ^ 2 := by
      rw [hs_eq, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ_pos.le,
        inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hβ_pos.le,
        inv_lt_comm₀ hβ_pos (by positivity)]
      have heq : ((Real.pi / 2) ^ 2)⁻¹ = 4 / Real.pi ^ 2 := by field_simp; ring
      linarith
    nlinarith [Real.pi_pos]
  have hx_eps_lt_pi4 : x_eps < Real.pi / 4 := by linarith
  have hx₁_mem : x₁ ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4) :=
    ⟨hs_ge_pi4.trans hx₁_lo.le, by linarith⟩
  have hsin_x₁_base : Real.sqrt 2 / 2 ≤ Real.sin x₁ := sin_ge_sqrt_two_div_two hx₁_mem
  have hcos_x₁ : -Real.cos (Real.pi / 4 + 2 * x_eps) ≤ Real.cos x₁ := by
    have hx₁_hi' : x₁ < Real.pi - (s + 2 * x_eps) := by linarith
    have h1 : Real.cos (Real.pi - (s + 2 * x_eps)) < Real.cos x₁ :=
      Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx₁_hi'
    have h2 : Real.cos (s + 2 * x_eps) ≤ Real.cos (Real.pi / 4 + 2 * x_eps) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.cos_pi_sub] at h1
    linarith
  have hβ_lt : β < 1.622 := by
    have hpi2 : (9.865 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
    exact hβ_ub.trans_lt (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_lb : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi4_ub : Real.pi / 4 < 0.7854 := by linarith
  have hpi4_lb : (0.7853 : ℝ) < Real.pi / 4 := by linarith
  have hs2_gt : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h_lower : ∀ (B S : ℝ), 0 ≤ S → B < 8 →
      1 - Real.cos x₁ ≤ B / 1.622 → S ≤ Real.sin x₁ →
      3 * ((1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ^ 8 * S) ≤
        3 * interactionH β x₁ := fun B S hS hB_lt hcos_bd hsin_bd ↦ by
    have hβt : β * (1 - Real.cos x₁) ≤ B := by
      have h1 : 0 ≤ 1 - Real.cos x₁ := sub_nonneg.mpr (Real.cos_le_one x₁)
      have h2 : β * (1 - Real.cos x₁) ≤ 1.622 * (1 - Real.cos x₁) :=
        mul_le_mul_of_nonneg_right hβ_lt.le h1
      have h3 : 1.622 * (1 - Real.cos x₁) ≤ 1.622 * (B / 1.622) :=
        mul_le_mul_of_nonneg_left hcos_bd (by norm_num)
      have h4 : 1.622 * (B / 1.622) = B := by ring
      linarith
    have hexp := exp_neg_ge_pow_eight
      (mul_nonneg hβ_pos.le (sub_nonneg.mpr (Real.cos_le_one x₁))) hβt hB_lt
    have hexp_eq : Real.exp (β * (Real.cos x₁ - 1)) = Real.exp (-(β * (1 - Real.cos x₁))) := by
      congr 1; ring
    rw [interactionH_apply, hexp_eq]
    have hpow_nn : 0 ≤ (1 - B / 8 + (B / 8) ^ 2 / 2 - (B / 8) ^ 3 / 6) ^ 8 := by positivity
    have hm := mul_le_mul hexp hsin_bd hS (Real.exp_pos _).le
    linarith
  have h_sin_mono : ∀ {a : ℝ}, 0 ≤ a → a ≤ Real.pi / 2 → a ≤ x₁ → x₁ ≤ Real.pi / 2 →
      a - a ^ 3 / 6 ≤ Real.sin x₁ := fun {a} ha0 ha_pi ha_x hx_pi ↦ by
    have h1 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], ha_pi⟩ ⟨by linarith [Real.pi_pos], hx_pi⟩ ha_x
    rcases eq_or_lt_of_le ha0 with rfl | hapos
    · simpa using h1
    · exact (Real.sin_gt_sub_cube hapos).le.trans h1
  rcases le_or_gt x₁ 1 with hx1_le | hx1_gt
  · have hcos1 : 1 - (1 : ℝ) ^ 2 / 2 ≤ Real.cos 1 := one_sub_sq_div_two_le_cos (by norm_num)
    have hcos_x1_ge : Real.cos 1 ≤ Real.cos x₁ :=
      Real.strictAntiOn_cos.antitoneOn ⟨le_trans (by positivity) hx₁_mem.1, by linarith⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hx1_le
    have h1 : 1 - Real.cos x₁ ≤ 0.811 / 1.622 := by linarith
    have h2 := h_lower 0.811 (1.4142 / 2) (by norm_num) (by norm_num) h1 (by linarith)
    have hnum : Real.pi / 4 < 3 * ((1 - 0.811 / 8 + (0.811 / 8) ^ 2 / 2 -
        (0.811 / 8) ^ 3 / 6) ^ 8 * (1.4142 / 2)) := by
      have hnum' : (0.7854 : ℝ) < 3 * ((1 - 0.811 / 8 + (0.811 / 8) ^ 2 / 2 -
          (0.811 / 8) ^ 3 / 6) ^ 8 * (1.4142 / 2)) := by norm_num
      linarith
    linarith
  · rcases le_or_gt x₁ (Real.pi / 2) with hx1_pi2 | hx1_gt_pi2
    · exact three_mul_h_gt_of_Ioc_one_pi_div_two hβ_lt hx_eps_lt_pi4 hx1_gt hx1_pi2
        hcos_x₁ hpi4_ub hpi4_lb h_lower
    · exact three_mul_h_gt_of_gt_pi_div_two hβ_pos hβ_lt hs_ge_pi4 hx_eps_pos hx_eps_lt_pi4
        hx1_gt_pi2 hx₁_hi hsin_x₁_base hcos_x₁ hpi4_ub hpi4_lb hs2_gt h_lower

/-- Under `2 ≤ m` and `N ≥ 3`, the hypotheses of `Theorem \ref{thm:fixed_centers}` force
`16 / π ^ 2 < β`, `β ^ (-1 / 2 : ℝ) < π / 4`, `ε * β ^ (-1 / 2 : ℝ) < tauStar β`, and
`tauStar β + ε * β ^ (-1 / 2 : ℝ) < π / 2`. -/
theorem sixteen_div_pi_sq_lt_beta_of_three_le {β ε c N : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (hc : 2 + 2 * ε < c) (hc_pi : c * β ^ (-1 / 2 : ℝ) < Real.pi) (hN : 3 ≤ N)
    (h_ineq_h : N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ))) :
    16 / Real.pi ^ 2 < β ∧
      β ^ (-1 / 2 : ℝ) < Real.pi / 4 ∧
      ε * β ^ (-1 / 2 : ℝ) < tauStar β ∧
      tauStar β + ε * β ^ (-1 / 2 : ℝ) < Real.pi / 2 := by
  set s := β ^ (-1 / 2 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hβ _
  have hs_sq : s ^ 2 = β⁻¹ := by
    rw [show s = β ^ (-1 / 2 : ℝ) from rfl, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hβ.le, inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hβ.le]
  have hβ_gt_4 : 4 / Real.pi ^ 2 < β := by
    have hs_lt_pi2 : s < Real.pi / 2 := by nlinarith
    have hsq : s ^ 2 < (Real.pi / 2) ^ 2 := pow_lt_pow_left₀ hs_lt_pi2 hs_pos.le (by norm_num)
    rw [hs_sq, inv_lt_comm₀ hβ (by positivity)] at hsq
    rwa [show ((Real.pi / 2) ^ 2)⁻¹ = 4 / Real.pi ^ 2 by field_simp; ring] at hsq
  have htau_lt : tauStar β < s := tauStar_lt_rpow_neg_half_of_four_div_pi_sq hβ_gt_4
  set x_eps := ε * s
  set x₁ := (c - 1 - 2 * ε) * s
  set x₂ := (c - 2 * ε) * s
  have hx_eps_pos : 0 < x_eps := mul_pos hε hs_pos
  have hx₂_gt : tauStar β < x₂ := by nlinarith
  have hx₂_lt_pi : x₂ < Real.pi := by nlinarith
  have hg₂_neg : interactionG β x₂ < 0 := interactionG_neg_of_Ioo_tauStar_pi ⟨hx₂_gt, hx₂_lt_pi⟩
  have hg_eps_pos : 0 < interactionG β x_eps := by nlinarith
  have hx_eps_lt_tau : x_eps < tauStar β := by
    by_contra hle; push Not at hle
    have hx_eps_lt_pi : x_eps < Real.pi := by nlinarith
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq, interactionG_eq_cos, cos_tauStar] at hg_eps_pos
      have hq : β * ((-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β)) ^ 2 +
          (-1 + Real.sqrt (4 * β ^ 2 + 1)) / (2 * β) - β = 0 := by
        set S := Real.sqrt (4 * β ^ 2 + 1)
        have hsq : S ^ 2 = 4 * β ^ 2 + 1 := Real.sq_sqrt (by positivity)
        field_simp [hβ.ne']
        nlinarith
      rw [hq, mul_zero] at hg_eps_pos
      exact lt_irrefl 0 hg_eps_pos
    · exact absurd hg_eps_pos (not_lt_of_gt (interactionG_neg_of_Ioo_tauStar_pi ⟨hgt,
      hx_eps_lt_pi⟩))
  have hβ_gt_16 : 16 / Real.pi ^ 2 < β := by
    by_contra hle; push Not at hle
    have hx₁_lo : s < x₁ := by nlinarith
    have hx₁_hi : x₁ < Real.pi - s - 2 * x_eps := by
      have : x₁ = c * s - s - 2 * x_eps := by dsimp [x₁, x_eps]; ring
      linarith
    have hx_sum : x_eps < Real.pi / 2 - s := by
      have : 2 * s + 2 * x_eps < c * s := by dsimp [x_eps]; nlinarith
      linarith
    have h3 := three_mul_h_gt_of_beta_le hβ_gt_4 hle rfl hs_pos hx_eps_pos hx_sum hx₁_lo hx₁_hi
    have hh_eps_lt : interactionH β x_eps < x_eps := by
      rw [interactionH_apply]
      have h1 : Real.sin x_eps < x_eps := Real.sin_lt hx_eps_pos
      have h2 : Real.exp (β * (Real.cos x_eps - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le
          (by linarith [Real.cos_le_one x_eps]))
      nlinarith [Real.sin_pos_of_mem_Ioo ⟨hx_eps_pos, by linarith [Real.pi_pos]⟩]
    have hh₁_pos : 0 < interactionH β x₁ :=
      interactionH_pos_of_mem_Ioo β x₁ ⟨by linarith, by linarith⟩
    nlinarith
  have hs_lt_pi4 : s < Real.pi / 4 := by
    have hsq : s ^ 2 < (Real.pi / 4) ^ 2 := by
      rw [hs_sq, inv_lt_comm₀ hβ (by positivity)]
      rw [div_pow]; linarith [show ((Real.pi ^ 2 / 4 ^ 2)⁻¹ : ℝ) = 16 / Real.pi ^ 2 by ring]
    nlinarith [Real.pi_pos]
  exact ⟨hβ_gt_16, hs_lt_pi4, hx_eps_lt_tau, by linarith⟩

private lemma h_step_ratio_lt_two_thirds_left {β s x : ℝ} (hβ_pos : 0 < β) (hs_pos : 0 < s)
    (hs_lt_pi4 : s < Real.pi / 4) (hβs_eq : β * s ^ 2 = 1) (hu_lt : s ^ 2 < 5 / 8)
    (hx_lo : s ≤ x) (hx_hi : x < Real.pi - s) (hx_le : x ≤ Real.pi - 2 * s)
    (hcos_sub_id : Real.cos x - Real.cos (x + s) = 2 * Real.sin (x + s / 2) * Real.sin (s / 2))
    (hsin_s2_lb : s / 2 * (1 - s ^ 2 / 24) < Real.sin (s / 2)) :
    Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin (x + s) <
      (2 / 3 : ℝ) * Real.sin x := by
  have hsin_mid : Real.sin (3 * s / 2) ≤ Real.sin (x + s / 2) := by
    rcases le_or_gt (x + s / 2) (Real.pi / 2) with hm | hm
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hs_pos], by linarith [hs_lt_pi4]⟩
        ⟨by linarith [Real.pi_pos, hx_lo], hm⟩ (by linarith [hx_lo])
    · rw [← Real.sin_pi_sub (3 * s / 2)]
      exact sin_antitoneOn_pi_div_two_to_pi hm.le
        (by linarith [hx_hi, hs_pos, Real.pi_pos]) (by linarith [hx_le])
  have hsin_3s2_lb : (3 * s / 2) * (1 - 3 * s ^ 2 / 8) < Real.sin (3 * s / 2) := by
    have h := Real.sin_gt_sub_cube (by linarith : 0 < 3 * s / 2)
    linarith [show 3 * s / 2 - (3 * s / 2) ^ 3 / 6 = (3 * s / 2) * (1 - 3 * s ^ 2 / 8) by ring]
  have hE_lb : (3 / 2 : ℝ) * (1 - 5 * s ^ 2 / 12) < β * (Real.cos x - Real.cos (x + s)) := by
    have h1 : 0 < (s / 2) * (1 - s ^ 2 / 24) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < (3 * s / 2) * (1 - 3 * s ^ 2 / 8) := mul_pos (by linarith) (by linarith)
    have hsin_mid_pos : 0 < Real.sin (x + s / 2) := by linarith [h2, hsin_3s2_lb, hsin_mid]
    have hmul : (3 * s / 2) * (1 - 3 * s ^ 2 / 8) * ((s / 2) * (1 - s ^ 2 / 24)) <
        Real.sin (x + s / 2) * Real.sin (s / 2) :=
      mul_lt_mul' (hsin_3s2_lb.le.trans hsin_mid) hsin_s2_lb h1.le hsin_mid_pos
    have hβmul := mul_lt_mul_of_pos_left hmul (by positivity : 0 < 2 * β)
    have hid1 : 2 * β * ((3 * s / 2) * (1 - 3 * s ^ 2 / 8) * ((s / 2) * (1 - s ^ 2 / 24))) =
        (3 / 2 : ℝ) * (β * s ^ 2) * ((1 - 3 * s ^ 2 / 8) * (1 - s ^ 2 / 24)) := by ring
    rw [hid1, hβs_eq, mul_one] at hβmul
    have hid2 : (1 - 3 * s ^ 2 / 8) * (1 - s ^ 2 / 24) =
        1 - 5 * s ^ 2 / 12 + s ^ 4 / 64 := by ring
    nlinarith [sq_nonneg (s ^ 2), hcos_sub_id]
  have hsin_ratio : Real.sin (x + s) ≤ 2 * Real.cos s * Real.sin x := by
    have hid : Real.sin (x + s) = Real.sin x * Real.cos s + Real.cos x * Real.sin s :=
      Real.sin_add x s
    have hsin_s_pos : 0 < Real.sin s :=
      Real.sin_pos_of_mem_Ioo ⟨hs_pos, by linarith [Real.pi_pos]⟩
    have hcot : Real.cos x * Real.sin s ≤ Real.cos s * Real.sin x := by
      rw [← sub_nonneg, show Real.cos s * Real.sin x - Real.cos x * Real.sin s =
          Real.sin (x - s) by rw [Real.sin_sub]; ring]
      exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hx_lo], by linarith [hx_hi]⟩
    linarith
  have hcos_s_ub : Real.cos s < 1 - s ^ 2 / 2 + s ^ 4 / 24 := by
    let g : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
    have hg_mono : StrictMonoOn g (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [show deriv g t = Real.sin t - (t - t ^ 3 / 6) by simp (disch := fun_prop) [g]; ring]
        exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
    have hg0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs_pos.le) hs_pos
    dsimp only [g] at hg0; linarith [show Real.cos 0 = 1 by simp]
  set u := s ^ 2
  set P := (3 / 2 : ℝ) * (1 - 5 * u / 12)
  have hP_pos : 0 < P := by dsimp [P]; linarith
  have hexp_P : 1 + P + P ^ 2 / 2 ≤ Real.exp P := by
    have h := Real.sum_le_exp_of_nonneg hP_pos.le 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [Nat.factorial] using h
  have hpoly : 3 * (1 - u / 2 + u ^ 2 / 24) < 1 + P + P ^ 2 / 2 := by
    dsimp [P]; nlinarith [sq_nonneg (u - 1 / 2)]
  have hE_exp : 3 * Real.cos s < Real.exp (β * (Real.cos x - Real.cos (x + s))) := by
    have hlt : 3 * Real.cos s < 1 + P + P ^ 2 / 2 := by nlinarith
    exact hlt.trans_le (hexp_P.trans (Real.exp_le_exp.mpr hE_lb.le))
  have hcos_s_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h_inv := (inv_lt_inv₀ (Real.exp_pos _) (mul_pos (by norm_num) hcos_s_pos)).mpr hE_exp
  rw [← Real.exp_neg] at h_inv
  have hsin_x_pos : 0 < Real.sin x :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hx_lo, hs_pos], by linarith [hx_hi, hs_pos]⟩
  calc
    Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin (x + s)
        ≤ Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * (2 * Real.cos s * Real.sin x) :=
      mul_le_mul_of_nonneg_left hsin_ratio (Real.exp_pos _).le
    _ < (3 * Real.cos s)⁻¹ * (2 * Real.cos s * Real.sin x) :=
      mul_lt_mul_of_pos_right h_inv (by positivity)
    _ = (2 / 3 : ℝ) * Real.sin x := by field_simp [hcos_s_pos.ne']

private lemma h_step_ratio_lt_two_thirds_right {β s x : ℝ} (hβ_pos : 0 < β) (hs_pos : 0 < s)
    (hs_lt_pi4 : s < Real.pi / 4) (hβs_eq : β * s ^ 2 = 1) (hu_lt : s ^ 2 < 5 / 8)
    (hx_hi : x < Real.pi - s) (hx_gt : Real.pi - 2 * s < x) (hsin_x_pos : 0 < Real.sin x)
    (hcos_sub_id : Real.cos x - Real.cos (x + s) = 2 * Real.sin (x + s / 2) * Real.sin (s / 2))
    (hsin_s2_lb : s / 2 * (1 - s ^ 2 / 24) < Real.sin (s / 2)) :
    Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin (x + s) <
      (2 / 3 : ℝ) * Real.sin x := by
  have hsin_dec : Real.sin (x + s) < Real.sin x :=
    sin_strictAntiOn_pi_div_two_to_pi (by linarith [hx_gt, hs_lt_pi4])
      (by linarith [hx_hi, Real.pi_pos]) (by linarith [hs_pos])
  have hsin_mid : Real.sin (s / 2) ≤ Real.sin (x + s / 2) := by
    have h1 : Real.pi - (x + s / 2) ∈ Set.Icc (s / 2) (3 * s / 2) :=
      ⟨by linarith [hx_hi], by linarith⟩
    have h2 := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hs_pos], by linarith [hs_lt_pi4]⟩
      ⟨by linarith [Real.pi_pos, h1.1, hs_pos], by linarith [h1.2, hs_lt_pi4]⟩ h1.1
    simpa [Real.sin_pi_sub] using h2
  have hE_lb : (1 / 2 : ℝ) * (1 - 5 / 192 : ℝ) ^ 2 < β * (Real.cos x - Real.cos (x + s)) := by
    have h1 : (s / 2) * (1 - 5 / 192 : ℝ) < Real.sin (s / 2) := by
      have : s / 2 * (1 - 5 / 192 : ℝ) < s / 2 * (1 - s ^ 2 / 24) := by nlinarith
      exact this.trans hsin_s2_lb
    have hmul : ((s / 2) * (1 - 5 / 192 : ℝ)) ^ 2 < Real.sin (x + s / 2) * Real.sin (s / 2) := by
      have hpos1 : 0 < s / 2 * (1 - 5 / 192 : ℝ) := by positivity
      nlinarith [hsin_mid]
    have hβmul := mul_lt_mul_of_pos_left hmul (by positivity : 0 < 2 * β)
    have hid1 : 2 * β * ((s / 2 * (1 - 5 / 192 : ℝ)) ^ 2) =
        (1 / 2 : ℝ) * (β * s ^ 2) * (1 - 5 / 192 : ℝ) ^ 2 := by ring
    rw [hid1, hβs_eq, mul_one] at hβmul
    rw [hcos_sub_id]
    linarith [hβmul, show β * (2 * Real.sin (x + s / 2) * Real.sin (s / 2)) =
      2 * β * (Real.sin (x + s / 2) * Real.sin (s / 2)) by ring]
  have h_half_lt : (3 / 2 : ℝ) < Real.exp (β * (Real.cos x - Real.cos (x + s))) := by
    set B : ℝ := (1 / 2 : ℝ) * (1 - 5 / 192 : ℝ) ^ 2
    have hB_pos : 0 ≤ B := by positivity
    have h_sum := Real.sum_le_exp_of_nonneg hB_pos 3
    have h_num : (3 / 2 : ℝ) < ∑ i ∈ Finset.range 3, B ^ i / (i.factorial : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      dsimp [B]; norm_num
    exact h_num.trans_le (h_sum.trans (Real.exp_le_exp.mpr hE_lb.le))
  have h_inv : Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) < 2 / 3 := by
    rw [Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h_half_lt |>.trans_eq (by norm_num)
  calc
    Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin (x + s)
        < Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin x :=
      mul_lt_mul_of_pos_left hsin_dec (Real.exp_pos _)
    _ < (2 / 3 : ℝ) * Real.sin x := mul_lt_mul_of_pos_right h_inv hsin_x_pos

private lemma h_step_ratio_lt_two_thirds {β x : ℝ} (hβ : 16 / Real.pi ^ 2 < β)
    (hx : x ∈ Set.Ico (β ^ (-1 / 2 : ℝ)) (Real.pi - β ^ (-1 / 2 : ℝ))) :
    interactionH β (x + β ^ (-1 / 2 : ℝ)) < (2 / 3 : ℝ) * interactionH β x := by
  set s := β ^ (-1 / 2 : ℝ)
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hβ_pos _
  have hs_sq : s ^ 2 = β⁻¹ := by
    rw [show s = β ^ (-1 / 2 : ℝ) from rfl, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hβ_pos.le, inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hβ_pos.le]
  have hs_lt_pi4 : s < Real.pi / 4 := by
    have hsq : s ^ 2 < (Real.pi / 4) ^ 2 := by
      rw [hs_sq, inv_lt_comm₀ hβ_pos (by positivity), div_pow]
      linarith [show ((Real.pi ^ 2 / 4 ^ 2)⁻¹ : ℝ) = 16 / Real.pi ^ 2 by ring]
    nlinarith [Real.pi_pos]
  have hβs_eq : β * s ^ 2 = 1 := by rw [hs_sq, mul_inv_cancel₀ hβ_pos.ne']
  have hsin_x_pos : 0 < Real.sin x :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos_sub_id : Real.cos x - Real.cos (x + s) =
      2 * Real.sin (x + s / 2) * Real.sin (s / 2) := by
    have h := Real.cos_sub_cos x (x + s)
    rw [show (x + (x + s)) / 2 = x + s / 2 by ring,
      show (x - (x + s)) / 2 = -(s / 2) by ring, Real.sin_neg] at h
    linarith
  have hsin_s2_lb : s / 2 * (1 - s ^ 2 / 24) < Real.sin (s / 2) := by
    have h := Real.sin_gt_sub_cube (by linarith : 0 < s / 2)
    linarith [show s / 2 - (s / 2) ^ 3 / 6 = s / 2 * (1 - s ^ 2 / 24) by ring]
  have hu_lt : s ^ 2 < 5 / 8 := by
    have h1 : s ^ 2 < (Real.pi / 4) ^ 2 := pow_lt_pow_left₀ hs_lt_pi4 hs_pos.le (by norm_num)
    have h2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith
  rw [interactionH_apply, interactionH_apply,
    show β * (Real.cos (x + s) - 1) = β * (Real.cos x - 1) - β * (Real.cos x - Real.cos (x + s)) by
      ring, sub_eq_add_neg, Real.exp_add]
  have hexp_pos : 0 < Real.exp (β * (Real.cos x - 1)) := Real.exp_pos _
  suffices h : Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin (x + s) <
      (2 / 3 : ℝ) * Real.sin x by
    calc
      Real.exp (β * (Real.cos x - 1)) * Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) *
          Real.sin (x + s)
          = Real.exp (β * (Real.cos x - 1)) *
              (Real.exp (-(β * (Real.cos x - Real.cos (x + s)))) * Real.sin (x + s)) := by ring
      _ < Real.exp (β * (Real.cos x - 1)) * ((2 / 3 : ℝ) * Real.sin x) :=
        mul_lt_mul_of_pos_left h hexp_pos
      _ = (2 / 3 : ℝ) * (Real.exp (β * (Real.cos x - 1)) * Real.sin x) := by ring
  rcases le_or_gt x (Real.pi - 2 * s) with hx_le | hx_gt
  · exact h_step_ratio_lt_two_thirds_left hβ_pos hs_pos hs_lt_pi4 hβs_eq hu_lt
      hx.1 hx.2 hx_le hcos_sub_id hsin_s2_lb
  · exact h_step_ratio_lt_two_thirds_right hβ_pos hs_pos hs_lt_pi4 hβs_eq hu_lt
      hx.2 hx_gt hsin_x_pos hcos_sub_id hsin_s2_lb

private lemma interactionH_tauStar_lt_three_halves_half {β : ℝ} (hβ : 16 / Real.pi ^ 2 < β) :
    interactionH β (tauStar β) < (3 / 2 : ℝ) * interactionH β (tauStar β / 2) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  have hβ_gt4 : 4 / Real.pi ^ 2 < β :=
    (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 16) (sq_pos_of_pos Real.pi_pos)).trans hβ
  have htau := tauStar_mem_Ioo hβ_pos
  have htau_lt_s := tauStar_lt_rpow_neg_half_of_four_div_pi_sq hβ_gt4
  have hs_lt_pi4 : β ^ (-1 / 2 : ℝ) < Real.pi / 4 := by
    have hs_pos : 0 < β ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
    have hsq : (β ^ (-1 / 2 : ℝ)) ^ 2 < (Real.pi / 4) ^ 2 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ_pos.le, inv_pow,
        ← Real.sqrt_eq_rpow, Real.sq_sqrt hβ_pos.le, inv_lt_comm₀ hβ_pos (by positivity), div_pow]
      linarith [show ((Real.pi ^ 2 / 4 ^ 2)⁻¹ : ℝ) = 16 / Real.pi ^ 2 by ring]
    nlinarith [Real.pi_pos]
  have htau_lt_pi4 : tauStar β < Real.pi / 4 := htau_lt_s.trans hs_lt_pi4
  set c₂ := Real.cos (tauStar β / 2)
  set s₂ := Real.sin (tauStar β / 2)
  have hhalf_lt_pi2 : tauStar β / 2 < Real.pi / 2 := (half_lt_self htau.1).trans htau.2
  have hhalf_lt_pi : tauStar β / 2 < Real.pi := hhalf_lt_pi2.trans (half_lt_self Real.pi_pos)
  have hs₂_pos : 0 < s₂ := Real.sin_pos_of_mem_Ioo ⟨half_pos htau.1, hhalf_lt_pi⟩
  have hc₂_pos : 0 < c₂ :=
    Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans (half_pos htau.1),
      hhalf_lt_pi2⟩
  have hcs2_eq : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq (tauStar β / 2)
  have hc₂_lt_one : c₂ < 1 := by nlinarith
  have hc₂_lb : (0.92 : ℝ) < c₂ := by
    have hhalf_lt_pi8 : tauStar β / 2 < Real.pi / 8 :=
      (div_lt_div_of_pos_right htau_lt_pi4 zero_lt_two).trans_eq (by ring)
    have h1 := Real.strictAntiOn_cos ⟨(half_pos htau.1).le, hhalf_lt_pi.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hhalf_lt_pi8
    have hcos_pi8_gt : (0.92 : ℝ) < Real.cos (Real.pi / 8) := by
      have hid := Real.cos_two_mul (Real.pi / 8)
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hid
      have hsq : (0.92 : ℝ) ^ 2 < Real.cos (Real.pi / 8) ^ 2 := by
        have hsqrt2 : Real.sqrt 2 > 1.4142 := Real.lt_sqrt_of_sq_lt (by norm_num)
        nlinarith
      have hcos_pos : 0 ≤ Real.cos (Real.pi / 8) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      nlinarith
    exact hcos_pi8_gt.trans h1
  have hcos_tau_eq : Real.cos (tauStar β) = 2 * c₂ ^ 2 - 1 := by
    simpa [c₂, show 2 * (tauStar β / 2) = tauStar β by ring] using Real.cos_two_mul (tauStar β / 2)
  have hsin_tau_eq : Real.sin (tauStar β) = 2 * s₂ * c₂ := by
    simpa [s₂, c₂, show 2 * (tauStar β / 2) =
      tauStar β by ring] using Real.sin_two_mul (tauStar β / 2)
  have hquad : β * Real.cos (tauStar β) ^ 2 + Real.cos (tauStar β) - β = 0 := by
    have hsq : Real.sqrt (β ^ 2 * 4 + 1) ^ 2 = β ^ 2 * 4 + 1 := Real.sq_sqrt (by positivity)
    rw [cos_tauStar]; field_simp [hβ_pos.ne']; nlinarith
  have hβ_sin2 : β * (Real.sin (tauStar β) ^ 2) = Real.cos (tauStar β) := by
    linear_combination -hquad + β * Real.sin_sq_add_cos_sq (tauStar β)
  have hsin2_eq : Real.sin (tauStar β) ^ 2 = 4 * (1 - c₂) * (1 + c₂) * c₂ ^ 2 := by
    rw [hsin_tau_eq]; linear_combination (4 * c₂ ^ 2) * hcs2_eq
  have hdiff_cos : c₂ - Real.cos (tauStar β) = (1 - c₂) * (1 + 2 * c₂) := by
    rw [hcos_tau_eq]; ring
  have hE_eq : β * (c₂ - Real.cos (tauStar β)) =
      (2 * c₂ ^ 2 - 1) * (1 + 2 * c₂) / (4 * (1 + c₂) * c₂ ^ 2) := by
    have hne1 : 1 - c₂ ≠ 0 := sub_ne_zero.mpr hc₂_lt_one.ne'
    have hne2 : 4 * (1 + c₂) * c₂ ^ 2 ≠ 0 := by positivity
    calc
      β * (c₂ - Real.cos (tauStar β))
          = β * ((1 - c₂) * (1 + 2 * c₂)) := by rw [hdiff_cos]
      _ = (β * Real.sin (tauStar β) ^ 2) * (1 + 2 * c₂) / (4 * (1 + c₂) * c₂ ^ 2) := by
          rw [hsin2_eq]; field_simp [hne1, hne2]
      _ = (2 * c₂ ^ 2 - 1) * (1 + 2 * c₂) / (4 * (1 + c₂) * c₂ ^ 2) := by
          rw [hβ_sin2, hcos_tau_eq]
  have hE_lb : (0.3 : ℝ) ≤ β * (c₂ - Real.cos (tauStar β)) := by
    rw [hE_eq, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (c₂ - 1)]
  have hexp_gt : (4 / 3 : ℝ) * c₂ < Real.exp (β * (c₂ - Real.cos (tauStar β))) := by
    have h_sum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 0.3) 3
    have h_poly : (4 / 3 : ℝ) * c₂ < ∑ i ∈ Finset.range 3, (0.3 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one]
      linarith [hc₂_lt_one]
    exact h_poly.trans_le (h_sum.trans (Real.exp_le_exp.mpr hE_lb))
  have h_inv : 2 * c₂ * Real.exp (-(β * (c₂ - Real.cos (tauStar β)))) < 3 / 2 := by
    have h1 := (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp_gt
    rw [← Real.exp_neg] at h1
    calc
      2 * c₂ * Real.exp (-(β * (c₂ - Real.cos (tauStar β))))
          < 2 * c₂ * ((4 / 3 : ℝ) * c₂)⁻¹ := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 3 / 2 := by field_simp [hc₂_pos.ne']; ring
  rw [interactionH_apply, interactionH_apply,
    show β * (Real.cos (tauStar β) - 1) =
      β * (c₂ - 1) - β * (c₂ - Real.cos (tauStar β)) by ring, sub_eq_add_neg, Real.exp_add,
    hsin_tau_eq]
  have h_rearrange : Real.exp (β * (c₂ - 1)) * Real.exp (-(β * (c₂ - Real.cos (tauStar β)))) *
      (2 * s₂ * c₂) =
      (2 * c₂ * Real.exp (-(β * (c₂ - Real.cos (tauStar β))))) *
        (Real.exp (β * (c₂ - 1)) * s₂) := by ring
  rw [h_rearrange]
  have h_rhs_pos : 0 < Real.exp (β * (c₂ - 1)) * s₂ := mul_pos (Real.exp_pos _) hs₂_pos
  exact mul_lt_mul_of_pos_right h_inv h_rhs_pos

/-- Causal cluster-tightening inequality: under `16 / π ^ 2 < β`, `c > 2 + 2ε`, `c β^{-1/2} < π`,
and `N h((c - 1 - 2ε) β^{-1/2}) < h(ε β^{-1/2})`, we have
`N * h((c - 2ε) β^{-1/2}) < h(tauStar β / 2)`. -/
theorem cluster_tightening_bound {β ε c N : ℝ} (hβ : 16 / Real.pi ^ 2 < β) (hε : 0 < ε)
    (hc : 2 + 2 * ε < c) (hc_pi : c * β ^ (-1 / 2 : ℝ) < Real.pi) (hN : 0 ≤ N)
    (h_xeps : ε * β ^ (-1 / 2 : ℝ) ≤ tauStar β)
    (h_ineq_h : N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ))) :
    N * interactionH β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) < interactionH β (tauStar β / 2) := by
  set s := β ^ (-1 / 2 : ℝ)
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hβ_pos _
  have hx₁_mem : (c - 1 - 2 * ε) * s ∈ Set.Ico s (Real.pi - s) :=
    ⟨by nlinarith, by
      have : (c - 1 - 2 * ε) * s = c * s - s - 2 * (ε * s) := by ring
      linarith [mul_pos hε hs_pos]⟩
  have hstep := h_step_ratio_lt_two_thirds hβ hx₁_mem
  rw [show (c - 1 - 2 * ε) * s + s = (c - 2 * ε) * s by ring] at hstep
  have hh_eps_le_tau : interactionH β (ε * s) ≤ interactionH β (tauStar β) :=
    (strictMonoOn_interactionH_Icc_tauStar β).monotoneOn ⟨by positivity, h_xeps⟩
      ⟨(tauStar_mem_Ioo hβ_pos).1.le, le_rfl⟩ h_xeps
  have htau_half := interactionH_tauStar_lt_three_halves_half hβ
  calc
    N * interactionH β ((c - 2 * ε) * s)
        ≤ N * ((2 / 3 : ℝ) * interactionH β ((c - 1 - 2 * ε) * s)) :=
      mul_le_mul_of_nonneg_left hstep.le hN
    _ = (2 / 3 : ℝ) * (N * interactionH β ((c - 1 - 2 * ε) * s)) := by ring
    _ < (2 / 3 : ℝ) * interactionH β (ε * s) := mul_lt_mul_of_pos_left h_ineq_h (by norm_num)
    _ ≤ (2 / 3 : ℝ) * interactionH β (tauStar β) :=
      mul_le_mul_of_nonneg_left hh_eps_le_tau (by norm_num)
    _ < (2 / 3 : ℝ) * ((3 / 2 : ℝ) * interactionH β (tauStar β / 2)) :=
      mul_lt_mul_of_pos_left htau_half (by norm_num)
    _ = interactionH β (tauStar β / 2) := by ring

end ParameterRegimeBounds

/-! ### Section 2: Prefix Correspondence and Circular Wrapping Identities -/

section WrapAngleAndPrefixHelpers

/-- The `p_len`-particle prefix sequential gradient field of `(fixedCentersE, fixedCentersZ)`
coincides with `fixedCentersField` at dimension `p_len`. -/
theorem seqGradPrefixField_fixedCenters_eq {m n : ℕ} {β : ℝ} (hβ : β ≠ 0) (θ a : Fin m → ℝ)
    (p_len : ℕ) (hp : p_len ≤ n) (u : Fin p_len → ℝ) (k : Fin p_len) :
    seqGradPrefixField (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i)
        p_len hp u k =
      fixedCentersField β θ a u k := by
  have hk_lt : k.val < n := k.isLt.trans_le hp
  let kn : Fin n := ⟨k.val, hk_lt⟩
  have hext_self : extendByZero (n := n) u kn = u k := extendByZero_lt u (i := kn) k.isLt
  have hZ_eq : fixedCentersZ β θ a (extendByZero u) kn = fixedCentersZ β θ a u k := by
    simp only [fixedCentersZ_apply, hext_self]
    congr 1
    refine Finset.sum_bij (i := fun j hj ↦ ⟨j.val, by
        have hj_le : j.val ≤ k.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
        exact hj_le.trans_lt k.isLt⟩)
      (hi := fun j hj ↦ by
        have hj_le : j.val ≤ k.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
        exact Finset.mem_Iic.mpr (Fin.le_def.mpr hj_le))
      (h := fun j hj ↦ ?_)
      (i_inj := fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (i_surj := fun j hj ↦ by
        have hj_le : j.val ≤ k.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
        exact ⟨⟨j.val, j.isLt.trans_le hp⟩,
          Finset.mem_Iic.mpr (Fin.le_def.mpr hj_le), Fin.ext rfl⟩)
    have hj_lt : j.val < p_len := (Fin.le_def.mp (Finset.mem_Iic.mp hj)).trans_lt k.isLt
    rw [extendByZero_lt u (i := j) hj_lt]
  have hE_eq : (fun s : ℝ ↦ fixedCentersE β θ a kn (Function.update (extendByZero u) kn s)) =
      fun s : ℝ ↦ fixedCentersE β θ a k (Function.update u k s) := by
    ext s
    simp only [fixedCentersE_apply, Function.update_self]
    congr 1; congr 1
    refine Finset.sum_bij
      (i := fun j hj ↦ ⟨j.val, (Fin.lt_def.mp (Finset.mem_Iio.mp hj)).trans k.isLt⟩)
      (hi := fun j hj ↦ by
        have hj_lt : j.val < k.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hj_lt))
      (h := fun j hj ↦ ?_)
      (i_inj := fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (i_surj := fun j hj ↦ by
        have hj_lt : j.val < k.val := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        exact ⟨⟨j.val, j.isLt.trans_le hp⟩,
          Finset.mem_Iio.mpr (Fin.lt_def.mpr hj_lt), Fin.ext rfl⟩)
    have hj_lt : j.val < p_len := (Fin.lt_def.mp (Finset.mem_Iio.mp hj)).trans k.isLt
    have hj_ne : j ≠ kn := (Finset.mem_Iio.mp hj).ne
    have h_ne_k : (⟨j.val, hj_lt⟩ : Fin p_len) ≠ k := fun h ↦
      hj_ne (Fin.ext (Fin.mk.inj h))
    rw [Function.update_of_ne hj_ne, Function.update_of_ne h_ne_k, extendByZero_lt u (i := j) hj_lt]
  rw [seqGradPrefixField_apply, seqGradField_apply,
    show extendByZero u ⟨k.val, k.isLt.trans_le hp⟩ = u k from hext_self, hZ_eq, hE_eq,
    (hasDerivAt_fixedCentersE_update hβ θ a u k (u k)).deriv, fixedCentersField_eq_sum_Iio]
  ring

/-- Magnitude of `interactionH` expressed in terms of the circular representative
`|wrapAngle u|`. -/
theorem interactionH_abs_wrapAngle_eq {β u : ℝ} :
    |interactionH β u| = interactionH β |wrapAngle u| := by
  rw [← interactionH_wrapAngle β u]
  rcases le_or_gt 0 (wrapAngle u) with h0 | h0
  · rw [abs_of_nonneg h0]
    exact abs_of_nonneg (interactionH_nonneg_of_mem_Icc β _ ⟨h0, (wrapAngle_mem_Ico u).2.le⟩)
  · have habs : |wrapAngle u| = -wrapAngle u := abs_of_neg h0
    rw [habs]
    have hnn : 0 ≤ interactionH β (-wrapAngle u) :=
      interactionH_nonneg_of_mem_Icc β _ ⟨by linarith, by linarith [(wrapAngle_mem_Ico u).1]⟩
    have hneg : interactionH β (wrapAngle u) = -interactionH β (-wrapAngle u) := by
      have h1 := interactionH_neg β (-wrapAngle u)
      rwa [neg_neg] at h1
    rw [hneg, abs_neg, abs_of_nonneg hnn]

/-- Value of `interactionG` expressed in terms of `|wrapAngle u|`. -/
theorem interactionG_abs_wrapAngle_eq {β u : ℝ} :
    interactionG β |wrapAngle u| = interactionG β u := by
  rw [← interactionG_wrapAngle β u]
  rcases le_or_gt 0 (wrapAngle u) with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0, interactionG_neg]

/-- Upper bound `|wrapAngle u| ≤ π`. -/
theorem abs_wrapAngle_le_pi (u : ℝ) : |wrapAngle u| ≤ Real.pi :=
  abs_le.mpr ⟨(wrapAngle_mem_Ico u).1, (wrapAngle_mem_Ico u).2.le⟩

/-- Symmetry of `|wrapAngle u|`: `|wrapAngle (-w)| = |wrapAngle w|`. -/
theorem abs_wrapAngle_neg (w : ℝ) : |wrapAngle (-w)| = |wrapAngle w| := by
  have h1 : Metric.sphericalDist 1 (polarSphere2D (-w)) (polarSphere2D 0) = |wrapAngle (-w)| := by
    simpa [sub_zero] using sphericalDist_polarSphere2D_eq_abs_wrapAngle (-w) 0
  have h2 : Metric.sphericalDist 1 (polarSphere2D 0) (polarSphere2D w) = |wrapAngle (-w)| := by
    simpa [zero_sub] using sphericalDist_polarSphere2D_eq_abs_wrapAngle 0 w
  have h3 : Metric.sphericalDist 1 (polarSphere2D w) (polarSphere2D 0) = |wrapAngle w| := by
    simpa [sub_zero] using sphericalDist_polarSphere2D_eq_abs_wrapAngle w 0
  rw [← h1, ← h3]
  have h0 : Metric.sphericalDist 1 (polarSphere2D (-w)) (polarSphere2D 0) =
      Metric.sphericalDist 1 (polarSphere2D 0) (polarSphere2D w) := by rw [h1, h2]
  rw [h0, Metric.sphericalDist_comm]

/-- Triangle inequality for circular angle distance `|wrapAngle (u + v)|`. -/
theorem abs_wrapAngle_add_le (u v : ℝ) :
    |wrapAngle (u + v)| ≤ |wrapAngle u| + |wrapAngle v| := by
  have htri := Metric.sphericalDist_triangle zero_le_one (polarSphere2D (u + v)) (polarSphere2D u)
    (polarSphere2D 0)
  have h1 : Metric.sphericalDist 1 (polarSphere2D (u + v)) (polarSphere2D 0) =
      |wrapAngle (u + v)| := by
    simpa [sub_zero] using sphericalDist_polarSphere2D_eq_abs_wrapAngle (u + v) 0
  have h2 : Metric.sphericalDist 1 (polarSphere2D (u + v)) (polarSphere2D u) = |wrapAngle v| := by
    simpa [add_sub_cancel_left] using sphericalDist_polarSphere2D_eq_abs_wrapAngle (u + v) u
  have h3 : Metric.sphericalDist 1 (polarSphere2D u) (polarSphere2D 0) = |wrapAngle u| := by
    simpa [sub_zero] using sphericalDist_polarSphere2D_eq_abs_wrapAngle u 0
  linarith

/-- Triangle inequality for circular angle difference `|wrapAngle (u - v)|`. -/
theorem abs_wrapAngle_sub_le (u v : ℝ) :
    |wrapAngle (u - v)| ≤ |wrapAngle u| + |wrapAngle v| := by
  simpa [sub_eq_add_neg, abs_wrapAngle_neg] using abs_wrapAngle_add_le u (-v)

/-- When `|wrapAngle x| < π / 2` and `|wrapAngle y| < π / 2`, `wrapAngle` commutes with
subtraction. -/
theorem wrapAngle_sub_eq_diff {x y : ℝ} (hx : |wrapAngle x| < Real.pi / 2)
    (hy : |wrapAngle y| < Real.pi / 2) :
    wrapAngle (x - y) = wrapAngle x - wrapAngle y := by
  set u := wrapAngle x
  set v := wrapAngle y
  have hu : u ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := abs_lt.mp hx |> fun h ↦
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hv : v ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := abs_lt.mp hy |> fun h ↦
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have huv_mem : u - v ∈ Set.Ico (-Real.pi) Real.pi :=
    ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have hshift : (x - y) - (u - v) =
      2 * Real.pi * ((⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℝ) -
        (⌊(y + Real.pi) / (2 * Real.pi)⌋ : ℝ)) := by
    dsimp [u, v]
    rw [wrapAngle_def, wrapAngle_def]
    ring
  set k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋ - ⌊(y + Real.pi) / (2 * Real.pi)⌋
  have hk_eq : (x - y + Real.pi) / (2 * Real.pi) =
      (u - v + Real.pi) / (2 * Real.pi) + (k : ℝ) := by
    push_cast [k]
    rw [show x - y = (u - v) + 2 * Real.pi * ((⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℝ) -
      (⌊(y + Real.pi) / (2 * Real.pi)⌋ : ℝ)) by linarith]
    field_simp [Real.two_pi_pos.ne']
    ring
  have hfl_zero : ⌊(u - v + Real.pi) / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
    exact ⟨div_nonneg (by linarith [huv_mem.1]) Real.two_pi_pos.le,
      (div_lt_one Real.two_pi_pos).mpr (by linarith [huv_mem.2])⟩
  have hfl : ⌊(x - y + Real.pi) / (2 * Real.pi)⌋ = k := by
    rw [hk_eq, Int.floor_add_intCast, hfl_zero, zero_add]
  rw [wrapAngle_def, hfl]
  push_cast [k]; linarith

end WrapAngleAndPrefixHelpers

end Papers.arxiv_2411_04990
