module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14182.CauchyContour

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tail Contour Integral Bounds $J_2$, $J_3$, and $J_4$ for Bell Numbers

This module formalizes the normalized modulus bounds for the horizontal and circular tail contour
integrals $J_2$, $J_3$, and $J_4$ (`bellContourJ2`, `bellContourJ3`, `bellContourJ4`) relative to
the saddle-point asymptotic form $E_n$ (`bellAsympE`) from Sections 3 and 4 of `arXiv:2408.14182`,
under standard Lean axioms.

## Main declarations

* `norm_bellContourJ2_add_J3_div_bellAsympE_le`: normalized modulus bound on $(J_2 + J_3) / E_n$
  for $0 < \varepsilon < 1 / 2$ and $5 \le W_0(n + 1)$.
* `norm_bellContourJ4_div_bellAsympE_le`, `norm_bellContourJ4_div_bellAsympE_le_of_one_third_le`:
  sharp $1 / \varepsilon$ bound on $J_4 / E_n$ for $4 \le W_0(n + 1)$ and its constant-$3$
  specialization on $1 / 3 \le \varepsilon < 1 / 2$.
* `norm_bellContourJ234_div_bellAsympE_le`,
  `norm_bellContourJ234_div_bellAsympE_le_of_one_third_le`: sharp $(1 + 1 / \varepsilon)$ bound on
  $(J_2 + J_3 + J_4) / E_n$ for $5 \le W_0(n + 1)$ and its constant-$4$ specialization on
  $1 / 3 \le \varepsilon < 1 / 2$.
* `three_halves_mul_exp_neg_div_four_lt_one_half`, `norm_bellContourJ234_div_bellAsympE_le_opt`:
  admissibility and $0.05 e^{-2 W_0(n+1)}$ tail bound at $\varepsilon = \frac{3}{2} e^{-R / 4}$.
* `not_forall_norm_bellContourJ4_div_bellAsympE_le_printed`,
  `not_forall_norm_bellContourJ234_div_bellAsympE_le_printed`: disproofs of the $\varepsilon$-free
  printed prefactors for small $\varepsilon \in (0, 1 / 2)$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - `\label{Fakt2}` (Proposition 3.2, lines 594--631):
    `norm_bellContourJ2_add_J3_div_bellAsympE_le`.
  - `\label{Fakt1}` (Proposition 3.3, lines 635--686): `norm_bellContourJ4_div_bellAsympE_le`,
    `norm_bellContourJ4_div_bellAsympE_le_of_one_third_le`,
    `not_forall_norm_bellContourJ4_div_bellAsympE_le_printed`.
  - `\label{cor:JJJ}` (Corollary 3.4, lines 687--697): `norm_bellContourJ234_div_bellAsympE_le`,
    `norm_bellContourJ234_div_bellAsympE_le_of_one_third_le`,
    `not_forall_norm_bellContourJ234_div_bellAsympE_le_printed`.
  - `\label{thm:master}` tail step (Theorem 4.1 proof, lines 727--736):
    `three_halves_mul_exp_neg_div_four_lt_one_half`, `norm_bellContourJ234_div_bellAsympE_le_opt`.

## Formalization Notes

* In the proof of Proposition 3.2 (`\label{Fakt2}`, line 628), $1 + 1 / R$ is bounded by $5 / 4$
  rather than $6 / 5$ under $R \ge 5$; using $R \ge 5$ gives
  $\sqrt{2 \pi (6 / 5)} / (\pi \cos(1 / 2)) \approx 0.9960 < 1$, so Proposition 3.2 holds as stated.
* In the proof of Proposition 3.3 (`\label{Fakt1}`, lines 654--655), passing from the denominator
  $\varepsilon (1 - \varepsilon^2 / 6) \cos(6 / (5 R))$ to $5 / 2$ omits $1 / \varepsilon$. As
  $\varepsilon \to 0^+$ for fixed $n$ with large $R = W_0(n + 1)$, $\|J_4 / E_n\|$ and
  $\|(J_2 + J_3 + J_4) / E_n\|$ approach $B_n / E_n \approx 1$ while the printed right-hand sides
  of Proposition 3.3 and Corollary 3.4 are $O(e^{-3 R / 8})$
  (`not_forall_norm_bellContourJ4_div_bellAsympE_le_printed`,
  `not_forall_norm_bellContourJ234_div_bellAsympE_le_printed`). Retaining $1 / \varepsilon$ gives
  the sharp bounds `norm_bellContourJ4_div_bellAsympE_le` and
  `norm_bellContourJ234_div_bellAsympE_le`, and still yields $0.05 e^{-2 R}$ in
  `norm_bellContourJ234_div_bellAsympE_le_opt` at $\varepsilon = \frac{3}{2} e^{-R / 4}$.
-/

public section

namespace Papers.arxiv_2408_14182

open Complex Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Private normalization and elementary analytic helpers -/

private lemma norm_div_bellAsympE (n : ℕ) (z : ℂ) :
    ‖z / (bellAsympE n : ℂ)‖ = ‖z‖ / bellAsympE n := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bellAsympE_pos n)]

private lemma factorial_div_exp_one_mul_pow_succ_div_bellAsympE (n : ℕ) :
    let R := Real.lambertW ((n : ℝ) + 1)
    ((n.factorial : ℝ) / (Real.exp 1 * R ^ (n + 1))) / bellAsympE n =
      Real.exp (-Real.exp R + 1 / 2 * R) * Real.sqrt (2 * Real.pi * (1 + 1 / R)) := by
  dsimp only
  set x : ℝ := (n : ℝ) + 1
  set R : ℝ := Real.lambertW x
  have hx_pos : 0 < x := by positivity
  have hR_pos : 0 < R := Real.lambertW_pos hx_pos
  have hmul : R * Real.exp R = x := Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hrad : Real.sqrt (2 * Real.pi * x * (R + 1)) =
      R * Real.exp (1 / 2 * R) * Real.sqrt (2 * Real.pi * (1 + 1 / R)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hexp2 : Real.exp (1 / 2 * R) ^ 2 = Real.exp R := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, hexp2, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show 1 + 1 / R = (R + 1) / R by field_simp [hR_pos.ne'], ← hmul]
    field_simp [hR_pos.ne']
  rw [bellAsympE_def]
  change ((n.factorial : ℝ) / (Real.exp 1 * R ^ (n + 1))) /
      ((n.factorial : ℝ) * Real.exp (Real.exp R - 1) /
        (R ^ n * Real.sqrt (2 * Real.pi * x * (R + 1)))) = _
  rw [hrad, Real.exp_sub, show -Real.exp R + 1 / 2 * R = 1 / 2 * R - Real.exp R by ring,
    Real.exp_sub, pow_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hR_pos.ne', (Real.exp_pos 1).ne',
    (Real.exp_pos (Real.exp R)).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (1 + 1 / R))).ne']

private lemma taylor8_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma taylor5_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  linarith [taylor8_le_exp hx, pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8]

private lemma exp_neg_le_of_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (h : b⁻¹ ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) :
    Real.exp (-x) ≤ b := by
  rw [Real.exp_neg]
  have h6 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤
      Real.exp x := by linarith [taylor8_le_exp hx, pow_nonneg hx 7, pow_nonneg hx 8]
  simpa using inv_anti₀ (inv_pos.mpr hb) (h.trans h6)

private lemma cos_sub_one_le_neg_eleven_div_twenty_four_mul_sq {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : Real.cos x - 1 ≤ -11 / 24 * x ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hg : ∀ t : ℝ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have h0 : g 0 ≤ g x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Differentiable.continuous fun t ↦ (hg t).differentiableAt).continuousOn
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hg t).deriv]; linarith [Real.sin_ge_sub_cube ht.le])
    self_mem_Ici hx0 hx0
  dsimp [g] at h0
  have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x, show x ^ 2 ≤ 1 by nlinarith]
  linarith [Real.cos_zero, hx4]

private lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  let h : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hh : ∀ t : ℝ, HasDerivAt h (Real.exp (-t) - (1 - t)) t := fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub
      (by simpa using (hasDerivAt_neg t).exp)).congr_deriv (by ring)
  have h0 : h 0 ≤ h x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Differentiable.continuous fun t ↦ (hh t).differentiableAt).continuousOn
    (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hh t).deriv]; linarith [Real.add_one_le_exp (-t)]) self_mem_Ici hx0 hx0
  dsimp [h] at h0; linarith [Real.exp_zero, show x ^ 2 ≤ x by nlinarith]

private lemma cos_le_one_half_of_mem_Icc {u : ℝ} (hu1 : Real.pi / 3 ≤ u)
    (hu2 : u ≤ 5 * Real.pi / 3) : Real.cos u ≤ 1 / 2 := by
  rcases le_total u Real.pi with hle | hge
  · simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith⟩ ⟨by linarith, hle⟩ hu1
  · simpa [Real.cos_two_pi_sub, Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith⟩
      (show Real.pi / 3 ≤ 2 * Real.pi - u by linarith)

private lemma three_mul_self_mul_exp_le {R : ℝ} (hR : 5 ≤ R) :
    3 * R * Real.exp (-2 / R * Real.exp R + 5 / 2 * R) ≤ 0.005 := by
  have hR_pos : 0 < R := by linarith
  have hsum := taylor5_le_exp hR_pos.le
  have hexp_ge : R * (7 / 2 * R + 16) / 2 ≤ Real.exp R := by
    have hR2 : 25 ≤ R ^ 2 := by nlinarith
    have hR3 : 25 * R ≤ R ^ 3 := by nlinarith
    have hR4 : 25 * R ^ 2 ≤ R ^ 4 := by nlinarith
    have hR5a : 125 * R ^ 2 ≤ R ^ 5 := by nlinarith
    linarith [show 625 * R ≤ R ^ 5 by nlinarith]
  have hexp_arg : -2 / R * Real.exp R + 7 / 2 * R ≤ -16 := by
    have hdiv : 7 / 2 * R + 16 ≤ 2 * Real.exp R / R := (le_div_iff₀ hR_pos).mpr (by linarith)
    linarith [show -2 / R * Real.exp R = -(2 * Real.exp R / R) by ring]
  calc
    3 * R * Real.exp (-2 / R * Real.exp R + 5 / 2 * R)
        ≤ 3 * Real.exp (-2 / R * Real.exp R + 7 / 2 * R) :=
          (mul_le_mul_of_nonneg_right
            (show 3 * R ≤ 3 * Real.exp R by linarith [Real.add_one_le_exp R])
            (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    _ ≤ 3 * (1 / 600 : ℝ) := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_arg).trans
          (exp_neg_le_of_le (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
    _ = 0.005 := by norm_num

/-! ### Horizontal tail contour bound $J_2 + J_3$ -/

/-- Normalized modulus bound for the horizontal contour segments $J_2 + J_3$: for every
$n \in \mathbb{N}$ and $0 < \varepsilon < 1 / 2$ with $5 \le W_0(n + 1)$,
$$\left\|\frac{J_2 + J_3}{E_n}\right\| \le
  \exp\!\left(e^{W_0(n+1)} (\cos \varepsilon - 1) -
    \frac{1}{2} W_0(n + 1) (1 - \varepsilon^2)\right).$$ -/
theorem norm_bellContourJ2_add_J3_div_bellAsympE_le {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖(bellContourJ2 n (Real.lambertW ((n : ℝ) + 1)) ε +
        bellContourJ3 n (Real.lambertW ((n : ℝ) + 1)) ε) / (bellAsympE n : ℂ)‖ ≤
      Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) * (Real.cos ε - 1) -
        1 / 2 * Real.lambertW ((n : ℝ) + 1) * (1 - ε ^ 2)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  set s : ℝ := Real.sqrt (R ^ 2 - ε ^ 2)
  have hR_pos : 0 < R := by linarith
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hdiff : 0 < R ^ 2 - ε ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff
  have hs_le_R : s ≤ R :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])).trans_eq (Real.sqrt_sq hR_pos.le)
  have hs_ge : R * (1 - ε ^ 2 / 2) ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    have hmul : R ^ 2 * ε ^ 2 ≤ R ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left hε2 (sq_nonneg R)
    have h1 : 1 ≤ R ^ 2 * (1 - ε ^ 2 / 4) := by nlinarith
    have hid : (R ^ 2 - ε ^ 2) - (R * (1 - ε ^ 2 / 2)) ^ 2 =
        ε ^ 2 * (R ^ 2 * (1 - ε ^ 2 / 4) - 1) := by ring
    nlinarith [sq_nonneg ε]
  have hcos_ge : 7 / 8 ≤ Real.cos ε := by linarith [Real.one_sub_sq_div_two_le_cos (x := ε)]
  have hcos_pos : 0 < Real.cos ε := by linarith
  have hpt : ∀ t ∈ Icc s R,
      Real.exp (Real.exp t * Real.cos ε) / Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1) ≤
        (1 / (R ^ (n + 1) * Real.exp s)) *
          (Real.exp t * Real.exp (Real.exp t * Real.cos ε)) := by
    intro t ht
    have hsq : s ^ 2 = R ^ 2 - ε ^ 2 := Real.sq_sqrt hdiff.le
    have hsqrt_ge : R ≤ Real.sqrt (t ^ 2 + ε ^ 2) :=
      (Real.sqrt_sq hR_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [ht.1, hs_pos]))
    have hdiv1 := div_le_div_of_nonneg_left (Real.exp_pos (Real.exp t * Real.cos ε)).le
      (pow_pos hR_pos (n + 1)) (pow_le_pow_left₀ hR_pos.le hsqrt_ge (n + 1))
    have hexp_ge : 1 ≤ Real.exp t / Real.exp s :=
      (one_le_div (Real.exp_pos s)).mpr (Real.exp_le_exp.mpr ht.1)
    exact (hdiv1.trans (le_mul_of_one_le_left (by positivity) hexp_ge)).trans_eq (by ring)
  let F : ℝ → ℝ := fun t ↦ Real.exp (Real.exp t * Real.cos ε) / Real.cos ε
  have hF_deriv : ∀ t ∈ uIcc s R,
      HasDerivAt F (Real.exp t * Real.exp (Real.exp t * Real.cos ε)) t := fun t _ ↦
    (((Real.hasDerivAt_exp t).mul_const (Real.cos ε)).exp.div_const
      (Real.cos ε)).congr_deriv (by field_simp [hcos_pos.ne'])
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (Real.exp t * Real.cos ε) / Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1))
      volume s R :=
    (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero (n + 1) (Real.sqrt_pos.mpr (by positivity)).ne').intervalIntegrable s R
  have hint_inner : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp t * Real.exp (Real.exp t * Real.cos ε)) volume s R :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp t * Real.exp (Real.exp t * Real.cos ε)).intervalIntegrable s R
  have hint_eval : (∫ t in s..R, Real.exp t * Real.exp (Real.exp t * Real.cos ε)) ≤
      Real.exp (Real.exp R * Real.cos ε) / Real.cos ε := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_inner]
    dsimp [F]; linarith [div_pos (Real.exp_pos (Real.exp s * Real.cos ε)) hcos_pos]
  have hint_bound :
      (∫ t in s..R, Real.exp (Real.exp t * Real.cos ε) / Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1)) ≤
        Real.exp (Real.exp R * Real.cos ε - R * (1 - ε ^ 2 / 2)) /
          (R ^ (n + 1) * Real.cos ε) := by
    have hmono := intervalIntegral.integral_mono_on hs_le_R hint_lhs
      (hint_inner.const_mul (1 / (R ^ (n + 1) * Real.exp s))) hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    calc
      (∫ t in s..R, Real.exp (Real.exp t * Real.cos ε) / Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1))
          ≤ Real.exp (-s) * (Real.exp (Real.exp R * Real.cos ε) / (R ^ (n + 1) * Real.cos ε)) :=
            (hmono.trans (mul_le_mul_of_nonneg_left hint_eval (by positivity))).trans_eq
              (by rw [Real.exp_neg]; ring)
      _ ≤ Real.exp (Real.exp R * Real.cos ε - R * (1 - ε ^ 2 / 2)) /
            (R ^ (n + 1) * Real.cos ε) :=
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs_ge))
              (by positivity)).trans_eq (by rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring)
  have hconst_le : Real.sqrt (2 * Real.pi * (1 + 1 / R)) / (Real.pi * Real.cos ε) ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1R : 1 + 1 / R ≤ 6 / 5 := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hR]
    rw [mul_pow]
    have hmul_pi := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hcos_ge)
      (sq_nonneg Real.pi)
    nlinarith [Real.pi_pos, Real.pi_gt_d2]
  have hfac_norm := factorial_div_exp_one_mul_pow_succ_div_bellAsympE n
  dsimp only at hfac_norm
  rw [norm_div_bellAsympE]
  calc
    ‖bellContourJ2 n R ε + bellContourJ3 n R ε‖ / bellAsympE n
        ≤ (((n.factorial : ℝ) / (Real.exp 1 * R ^ (n + 1))) / bellAsympE n) *
            (Real.exp (Real.exp R * Real.cos ε - R * (1 - ε ^ 2 / 2)) /
              (Real.pi * Real.cos ε)) :=
          (div_le_div_of_nonneg_right
            ((norm_bellContourJ2_add_J3_le (n := n) hε_pos (by linarith)).trans
              (mul_le_mul_of_nonneg_left hint_bound (by positivity)))
            (bellAsympE_pos n).le).trans_eq (by ring)
    _ = Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R * (1 - ε ^ 2)) *
          (Real.sqrt (2 * Real.pi * (1 + 1 / R)) / (Real.pi * Real.cos ε)) := by
          rw [hfac_norm]
          have hexp_eq : Real.exp (-Real.exp R + 1 / 2 * R) *
              Real.exp (Real.exp R * Real.cos ε - R * (1 - ε ^ 2 / 2)) =
              Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R * (1 - ε ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← hexp_eq]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hconst_le (Real.exp_pos _).le

/-! ### Circular arc tail contour bound $J_4$ -/

private noncomputable def bellJ4Integrand (R t : ℝ) : ℝ :=
  Real.exp (Real.exp (R * Real.cos t) * Real.cos (R * Real.sin t))

private lemma sin_six_div_five_gt {R : ℝ} (hR : 4 ≤ R) :
    591 / (500 * R) < Real.sin (6 / (5 * R)) ∧ 6 / (5 * R) ≤ 3 / 10 := by
  have ha1_pos : 0 < 6 / (5 * R) := by positivity
  have ha1_le : 6 / (5 * R) ≤ 3 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have ha1_sq : (6 / (5 * R)) ^ 2 ≤ 9 / 100 := by nlinarith
  refine ⟨?_, ha1_le⟩
  have heq : 591 / (500 * R) = 6 / (5 * R) * (197 / 200) := by ring
  nlinarith [Real.sin_gt_sub_cube ha1_pos, mul_le_mul_of_nonneg_left ha1_sq ha1_pos.le]

private lemma integral_bellJ4_part1_le {R ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (hR : 4 ≤ R) :
    (∫ t in Real.arcsin (ε / R)..(6 / (5 * R)), bellJ4Integrand R t) ≤
      4800 / (4393 * ε * R) * Real.exp (Real.exp R * Real.cos ε - R) := by
  set δ : ℝ := Real.arcsin (ε / R)
  set a1 : ℝ := 6 / (5 * R)
  have hR_pos : 0 < R := by linarith
  have hεR : ε < R := by linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  obtain ⟨hsin_a1_gt, ha1_le⟩ := sin_six_div_five_gt hR
  change 591 / (500 * R) < Real.sin a1 at hsin_a1_gt; change a1 ≤ 3 / 10 at ha1_le
  have hsin_δ : Real.sin δ = ε / R :=
    Real.sin_arcsin (by linarith [div_pos hε_pos hR_pos]) ((div_lt_one hR_pos).mpr hεR).le
  have hδ_pos : 0 < δ := Real.arcsin_pos.mpr (div_pos hε_pos hR_pos)
  have hδ_lt_pi2 : δ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hR_pos).mpr hεR)
  have hδ_le_a1 : δ ≤ a1 := by
    have ha1_pos : 0 < a1 := by dsimp [a1]; positivity
    by_contra hlt; push Not at hlt
    have hm := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hδ_lt_pi2.le⟩ hlt
    have hcmp : ε / R < 591 / (500 * R) :=
      (div_lt_div_iff₀ hR_pos (by positivity)).mpr (by nlinarith)
    linarith
  have hsin_ε_ge : 23 / 24 * ε ≤ Real.sin ε := by
    nlinarith [Real.sin_gt_sub_cube hε_pos, show ε ^ 2 ≤ 1 / 4 by nlinarith]
  let G : ℝ → ℝ := fun t ↦ -Real.exp (Real.exp R * Real.cos (R * Real.sin t))
  let g1 : ℝ → ℝ := fun t ↦
    Real.exp R * Real.sin (R * Real.sin t) * R * Real.cos t *
      Real.exp (Real.exp R * Real.cos (R * Real.sin t))
  have hG_deriv : ∀ t ∈ uIcc δ a1, HasDerivAt G (g1 t) t := fun t _ ↦
    ((((Real.hasDerivAt_sin t).const_mul R).cos.const_mul (Real.exp R)).exp.neg).congr_deriv
      (by dsimp [g1]; ring)
  have hpt1 : ∀ t ∈ Icc δ a1,
      bellJ4Integrand R t ≤ (4800 / (4393 * ε * R * Real.exp R)) * g1 t := by
    intro t ht
    have ht_pos : 0 < t := hδ_pos.trans_le ht.1
    have ht_le : t ≤ 3 / 10 := ht.2.trans ha1_le
    have hsin_t_ge : ε ≤ R * Real.sin t := by
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ht.1
      rw [hsin_δ] at hm
      simpa [mul_div_cancel₀ ε hR_pos.ne'] using mul_le_mul_of_nonneg_left hm hR_pos.le
    have hsin_t_le : R * Real.sin t ≤ 6 / 5 :=
      (mul_le_mul_of_nonneg_left ((Real.sin_le ht_pos.le).trans ht.2) hR_pos.le).trans_eq
        (by dsimp [a1]; field_simp [hR_pos.ne'])
    have hcos_Rsin_pos : 0 < Real.cos (R * Real.sin t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hψ_le : bellJ4Integrand R t ≤ Real.exp (Real.exp R * Real.cos (R * Real.sin t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one t])) hcos_Rsin_pos.le)
    have hsin_Rsin_ge : 23 / 24 * ε ≤ Real.sin (R * Real.sin t) :=
      hsin_ε_ge.trans (Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hsin_t_ge)
    have hcos_t_ge : 191 / 200 ≤ Real.cos t := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := t), sq_le_sq' (by linarith) ht_le]
    have hone_le : 1 ≤ (4800 / (4393 * ε * R * Real.exp R)) *
        (Real.exp R * Real.sin (R * Real.sin t) * R * Real.cos t) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      have hprod := mul_le_mul hsin_Rsin_ge hcos_t_ge (by norm_num) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hprod (mul_pos hR_pos (Real.exp_pos R)).le]
    exact (hψ_le.trans (by
      simpa using mul_le_mul_of_nonneg_right hone_le (Real.exp_pos _).le)).trans_eq
      (by dsimp [g1]; ring)
  have hg1_int : IntervalIntegrable g1 volume δ a1 :=
    (by fun_prop : Continuous g1).intervalIntegrable δ a1
  have hψ_int : IntervalIntegrable (bellJ4Integrand R) volume δ a1 :=
    (by unfold bellJ4Integrand; fun_prop : Continuous (bellJ4Integrand R)).intervalIntegrable δ a1
  have hmono := intervalIntegral.integral_mono_on hδ_le_a1 hψ_int (hg1_int.const_mul _) hpt1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hg1_int] at hmono
  have hG_sub : G a1 - G δ ≤ Real.exp (Real.exp R * Real.cos ε) := by
    dsimp [G]
    rw [show R * Real.sin δ = ε by rw [hsin_δ, mul_div_cancel₀ ε hR_pos.ne'] ]
    linarith [Real.exp_pos (Real.exp R * Real.cos (R * Real.sin a1))]
  exact (hmono.trans (mul_le_mul_of_nonneg_left hG_sub (by positivity))).trans_eq
    (by rw [Real.exp_sub]; ring)

private lemma integral_bellJ4_part2_le {R ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2)
    (hR : 4 ≤ R) :
    (∫ t in (6 / (5 * R))..(4 / R), bellJ4Integrand R t) ≤
      (7 / 5 * (1 / 126)) / (ε * R) * Real.exp (Real.exp R * Real.cos ε - R) := by
  set a1 : ℝ := 6 / (5 * R)
  set a2 : ℝ := 4 / R
  have hR_pos : 0 < R := by linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ha1_pos : 0 < a1 := by positivity
  obtain ⟨hsin_a1_gt, ha1_le⟩ := sin_six_div_five_gt hR
  change 591 / (500 * R) < Real.sin a1 at hsin_a1_gt; change a1 ≤ 3 / 10 at ha1_le
  have ha2_le_one : a2 ≤ 1 := by dsimp [a2]; rw [div_le_one hR_pos]; linarith
  have ha1_le_a2 : a1 ≤ a2 := by
    dsimp [a1, a2]; rw [div_le_div_iff₀ (by positivity) hR_pos]; linarith
  have hpt2 : ∀ t ∈ Icc a1 a2, bellJ4Integrand R t ≤ Real.exp (1 / 2 * Real.exp R) := by
    intro t ht
    have ht_pos : 0 < t := ha1_pos.trans_le ht.1
    have ht_le_one : t ≤ 1 := ht.2.trans ha2_le_one
    have hRsin_ge : Real.pi / 3 ≤ R * Real.sin t := by
      have hm := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ ht.1
      have hmul := mul_le_mul_of_nonneg_left (hsin_a1_gt.le.trans hm) hR_pos.le
      rw [show R * (591 / (500 * R)) = 591 / 500 by field_simp [hR_pos.ne'] ] at hmul
      linarith [Real.pi_lt_d2]
    have hRsin_le : R * Real.sin t ≤ 5 * Real.pi / 3 :=
      (mul_le_mul_of_nonneg_left ((Real.sin_le ht_pos.le).trans ht.2) hR_pos.le).trans
        (by rw [show R * a2 = 4 by dsimp [a2]; field_simp [hR_pos.ne'] ]; linarith)
    have hcos_le := cos_le_one_half_of_mem_Icc hRsin_ge hRsin_le
    have hexp_Rcos_le : Real.exp (R * Real.cos t) ≤ Real.exp R :=
      Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one t])
    refine Real.exp_le_exp.mpr ?_
    rcases le_or_gt (Real.cos (R * Real.sin t)) 0 with hnp | hpos
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (R * Real.cos t)).le hnp,
        Real.exp_pos R]
    · linarith [mul_le_mul hexp_Rcos_le hcos_le hpos.le (Real.exp_pos R).le]
  have hψ_int : IntervalIntegrable (bellJ4Integrand R) volume a1 a2 :=
    (by unfold bellJ4Integrand; fun_prop : Continuous (bellJ4Integrand R)).intervalIntegrable a1 a2
  have hmono := intervalIntegral.integral_mono_on ha1_le_a2 hψ_int
    (intervalIntegrable_const (μ := volume)) hpt2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : a2 - a1 ≤ 7 / (5 * ε * R) := by
    rw [show a2 - a1 = 14 / (5 * R) by dsimp [a1, a2]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexpR_ge : 8 / 3 * (R + 8) ≤ Real.exp R := by
    set y : ℝ := R - 4
    have hy : 0 ≤ y := by linarith
    have hid : (1 + R + R ^ 2 / 2 + R ^ 3 / 6 + R ^ 4 / 24) - 8 / 3 * (R + 8) =
        y ^ 4 / 24 + 5 / 6 * y ^ 3 + 13 / 2 * y ^ 2 + 21 * y + 7 / 3 := by dsimp [y]; ring
    have hy_pos : 0 ≤ y ^ 4 / 24 + 5 / 6 * y ^ 3 + 13 / 2 * y ^ 2 + 21 * y + 7 / 3 := by
      positivity
    linarith [taylor5_le_exp hR_pos.le, pow_nonneg hR_pos.le 5]
  have hcos_ε_ge : 7 / 8 ≤ Real.cos ε := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := ε), show ε ^ 2 ≤ 1 / 4 by nlinarith]
  have hexp_tail : Real.exp (Real.exp R * (1 / 2 - Real.cos ε) + R) ≤ 1 / 126 :=
    (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (show 1 / 2 - Real.cos ε ≤ -3 / 8 by linarith)
        (Real.exp_pos R).le])).trans
      (exp_neg_le_of_le (x := 8) (by norm_num) (by norm_num) (by norm_num))
  calc
    (∫ t in a1..a2, bellJ4Integrand R t)
        ≤ (7 / (5 * ε * R)) * (Real.exp (Real.exp R * Real.cos ε - R) *
            Real.exp (Real.exp R * (1 / 2 - Real.cos ε) + R)) :=
          (hmono.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)).trans_eq
            (by rw [← Real.exp_add]; congr 2; ring)
    _ ≤ (7 / 5 * (1 / 126)) / (ε * R) * Real.exp (Real.exp R * Real.cos ε - R) :=
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_tail (Real.exp_pos _).le)
            (by positivity)).trans_eq (by ring)

private lemma integral_bellJ4_part3_le {R : ℝ} (hR : 4 ≤ R) :
    (∫ t in (4 / R)..Real.pi, bellJ4Integrand R t) ≤
      Real.pi * Real.exp (Real.exp R - 2 / R * Real.exp R) := by
  set a2 : ℝ := 4 / R
  have hR_pos : 0 < R := by linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ha2_pos : 0 < a2 := by positivity
  have ha2_le_one : a2 ≤ 1 := by dsimp [a2]; rw [div_le_one hR_pos]; linarith
  have hpt3 : ∀ t ∈ Icc a2 Real.pi,
      bellJ4Integrand R t ≤ Real.exp (Real.exp R - 2 / R * Real.exp R) := by
    intro t ht
    have hcos_a2_pos : 0 < Real.cos a2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hexp_a2_gt_one : 1 ≤ Real.exp (R * Real.cos a2) :=
      Real.one_le_exp (mul_pos hR_pos hcos_a2_pos).le
    have hstep1 : Real.exp (R * Real.cos t) * Real.cos (R * Real.sin t) ≤
        Real.exp (R * Real.cos a2) := by
      rcases le_or_gt t (Real.pi / 2) with htle | htgt
      · have hexp_le : Real.exp (R * Real.cos t) ≤ Real.exp (R * Real.cos a2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.strictAntiOn_cos.antitoneOn ⟨ha2_pos.le, by linarith⟩
              ⟨ha2_pos.le.trans ht.1, by linarith⟩ ht.1) hR_pos.le)
        rcases le_or_gt (Real.cos (R * Real.sin t)) 0 with hnp | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp).trans (Real.exp_pos _).le
        · simpa using mul_le_mul hexp_le (Real.cos_le_one _) hpos.le (Real.exp_pos _).le
      · have hcos_nonpos : Real.cos t ≤ 0 := by
          simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos.antitoneOn
            ⟨by positivity, by linarith⟩ ⟨by linarith, ht.2⟩ htgt.le
        have hexp_le_one : Real.exp (R * Real.cos t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hR_pos.le hcos_nonpos)
        rcases le_or_gt (Real.cos (R * Real.sin t)) 0 with hnp | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp).trans (Real.exp_pos _).le
        · exact (mul_le_mul hexp_le_one (Real.cos_le_one _) hpos.le zero_le_one).trans
            (by linarith)
    have hcos_a2_le : Real.cos a2 ≤ 1 - a2 ^ 2 / 4 := by
      linarith [cos_sub_one_le_neg_eleven_div_twenty_four_mul_sq ha2_pos.le ha2_le_one,
        sq_nonneg a2]
    have hRcos_a2 : R * Real.cos a2 ≤ R - 4 / R :=
      (mul_le_mul_of_nonneg_left hcos_a2_le hR_pos.le).trans_eq
        (by dsimp [a2]; field_simp [hR_pos.ne'])
    have hexp_sub : Real.exp (R - 4 / R) ≤ Real.exp R - 2 / R * Real.exp R := by
      rw [show R - 4 / R = R + -a2 by dsimp [a2]; ring, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (exp_neg_le_one_sub_half ha2_pos.le ha2_le_one)
        (Real.exp_pos R).le).trans_eq (by dsimp [a2]; ring)
    exact Real.exp_le_exp.mpr (hstep1.trans ((Real.exp_le_exp.mpr hRcos_a2).trans hexp_sub))
  have hψ_int : IntervalIntegrable (bellJ4Integrand R) volume a2 Real.pi :=
    (by unfold bellJ4Integrand; fun_prop : Continuous (bellJ4Integrand R)).intervalIntegrable
      a2 Real.pi
  have hmono := intervalIntegral.integral_mono_on (by linarith : a2 ≤ Real.pi) hψ_int
    (intervalIntegrable_const (μ := volume)) hpt3
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- Sharp normalized modulus bound for the circular arc integral $J_4$ retaining the
$1 / \varepsilon$ prefactor: for every $n \in \mathbb{N}$ and $0 < \varepsilon < 1 / 2$ with
$4 \le W_0(n + 1)$,
$$\left\|\frac{J_4}{E_n}\right\| \le
  \frac{1}{\varepsilon} \exp\!\left(e^{W_0(n+1)} (\cos \varepsilon - 1) -
    \frac{1}{2} W_0(n + 1)\right) +
  3 W_0(n + 1) \exp\!\left(-\frac{2}{W_0(n+1)} e^{W_0(n+1)} + \frac{1}{2} W_0(n + 1)\right).$$ -/
theorem norm_bellContourJ4_div_bellAsympE_le {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) (hR : 4 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε / (bellAsympE n : ℂ)‖ ≤
      1 / ε * Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) * (Real.cos ε - 1) -
          1 / 2 * Real.lambertW ((n : ℝ) + 1)) +
        3 * Real.lambertW ((n : ℝ) + 1) *
          Real.exp (-2 / Real.lambertW ((n : ℝ) + 1) *
              Real.exp (Real.lambertW ((n : ℝ) + 1)) +
            1 / 2 * Real.lambertW ((n : ℝ) + 1)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  set δ : ℝ := Real.arcsin (ε / R)
  have hR_pos : 0 < R := by linarith
  have hψ_cont : Continuous (bellJ4Integrand R) := by unfold bellJ4Integrand; fun_prop
  set c : ℝ := 4800 / 4393 + 7 / 5 * (1 / 126)
  have htotal_int : (∫ t in δ..Real.pi, bellJ4Integrand R t) ≤
      c / (ε * R) * Real.exp (Real.exp R * Real.cos ε - R) +
        Real.pi * Real.exp (Real.exp R - 2 / R * Real.exp R) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable δ (4 / R)) (hψ_cont.intervalIntegrable (4 / R) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable δ (6 / (5 * R)))
      (hψ_cont.intervalIntegrable (6 / (5 * R)) (4 / R))]
    exact (add_le_add (add_le_add (integral_bellJ4_part1_le hε_pos hε_lt hR)
      (integral_bellJ4_part2_le hε_pos hε_lt hR))
      (integral_bellJ4_part3_le hR)).trans_eq (by dsimp [c]; ring)
  have h1R_le : 1 + 1 / R ≤ 5 / 4 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hR]
  have hconst12 : c * (Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi) ≤ 1 := by
    have hc_pos : 0 < c := by dsimp [c]; norm_num
    have hc_le : c ≤ 1104 / 1000 := by dsimp [c]; norm_num
    rw [mul_div_assoc', div_le_one Real.pi_pos]
    refine (sq_le_sq₀ (by positivity) Real.pi_pos.le).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul1 : c ^ 2 * (2 * Real.pi * (1 + 1 / R)) ≤ (1104 / 1000) ^ 2 * (5 / 2 * Real.pi) :=
      mul_le_mul (sq_le_sq' (by linarith) hc_le) (by nlinarith [Real.pi_pos])
        (by positivity) (by positivity)
    nlinarith [Real.pi_pos, Real.pi_gt_d2]
  have hsqrt_le_three : Real.sqrt (2 * Real.pi * (1 + 1 / R)) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_pos, Real.pi_lt_d2]⟩
  have hE_pos : 0 < bellAsympE n := bellAsympE_pos n
  have hfac_norm := factorial_div_exp_one_mul_pow_succ_div_bellAsympE n
  dsimp only at hfac_norm
  rw [norm_div_bellAsympE]
  have hstep_norm : ‖bellContourJ4 n R ε‖ / bellAsympE n ≤
      (((n.factorial : ℝ) / (Real.exp 1 * R ^ (n + 1))) / bellAsympE n) *
        (c / (ε * Real.pi) * Real.exp (Real.exp R * Real.cos ε - R) +
          R * Real.exp (Real.exp R - 2 / R * Real.exp R)) := by
    refine (div_le_div_of_nonneg_right
      ((norm_bellContourJ4_le (n := n) hε_pos (by linarith)).trans
        (mul_le_mul_of_nonneg_left htotal_int (by positivity))) hE_pos.le).trans_eq ?_
    rw [pow_succ]
    field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne', hR_pos.ne', hE_pos.ne', hε_pos.ne']
  rw [hfac_norm] at hstep_norm
  have hexp_a : Real.exp (-Real.exp R + 1 / 2 * R) * Real.exp (Real.exp R * Real.cos ε - R) =
      Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_b : Real.exp (-Real.exp R + 1 / 2 * R) *
      Real.exp (Real.exp R - 2 / R * Real.exp R) =
      Real.exp (-2 / R * Real.exp R + 1 / 2 * R) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrew : (Real.exp (-Real.exp R + 1 / 2 * R) * Real.sqrt (2 * Real.pi * (1 + 1 / R))) *
      (c / (ε * Real.pi) * Real.exp (Real.exp R * Real.cos ε - R) +
        R * Real.exp (Real.exp R - 2 / R * Real.exp R)) =
      (1 / ε * Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R)) *
        (c * (Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi)) +
      Real.sqrt (2 * Real.pi * (1 + 1 / R)) * R *
        Real.exp (-2 / R * Real.exp R + 1 / 2 * R) := by
    rw [← hexp_a, ← hexp_b]; ring
  rw [hrew] at hstep_norm
  have hb1 := mul_le_mul_of_nonneg_left hconst12
    (by positivity : 0 ≤ 1 / ε * Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R))
  have hb2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le_three hR_pos.le)
    (Real.exp_pos (-2 / R * Real.exp R + 1 / 2 * R)).le
  linarith

/-- Specialization of `norm_bellContourJ4_div_bellAsympE_le` to $1 / 3 \le \varepsilon < 1 / 2$,
recovering the constant prefactor $3$. -/
theorem norm_bellContourJ4_div_bellAsympE_le_of_one_third_le {n : ℕ} {ε : ℝ}
    (hε_ge : 1 / 3 ≤ ε) (hε_lt : ε < 1 / 2) (hR : 4 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε / (bellAsympE n : ℂ)‖ ≤
      3 * (Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) * (Real.cos ε - 1) -
            1 / 2 * Real.lambertW ((n : ℝ) + 1)) +
          Real.lambertW ((n : ℝ) + 1) *
            Real.exp (-2 / Real.lambertW ((n : ℝ) + 1) *
                Real.exp (Real.lambertW ((n : ℝ) + 1)) +
              1 / 2 * Real.lambertW ((n : ℝ) + 1))) := by
  have hinv : 1 / ε ≤ 3 := by
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 3) hε_ge
  refine (norm_bellContourJ4_div_bellAsympE_le (by linarith) hε_lt hR).trans ?_
  linarith [mul_le_mul_of_nonneg_right hinv
    (Real.exp_pos (Real.exp (Real.lambertW ((n : ℝ) + 1)) * (Real.cos ε - 1) -
      1 / 2 * Real.lambertW ((n : ℝ) + 1))).le]

/-! ### Combined tail contour bound $J_2 + J_3 + J_4$ and optimal $\varepsilon$ specialization -/

/-- Combined normalized modulus bound for the tail contour integrals $J_2 + J_3 + J_4$ retaining
the $1 + 1 / \varepsilon$ prefactor: for every $n \in \mathbb{N}$ and $0 < \varepsilon < 1 / 2$
with $5 \le W_0(n + 1)$,
$$\left\|\frac{J_2 + J_3 + J_4}{E_n}\right\| \le
  \left(1 + \frac{1}{\varepsilon}\right)
    \exp\!\left(-\frac{11}{24} \varepsilon^2 e^{W_0(n+1)} - \frac{3}{8} W_0(n + 1)\right) +
  3 W_0(n + 1) \exp\!\left(-\frac{2}{W_0(n+1)} e^{W_0(n+1)} + \frac{1}{2} W_0(n + 1)\right).$$ -/
theorem norm_bellContourJ234_div_bellAsympE_le {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 2) (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖(bellContourJ2 n (Real.lambertW ((n : ℝ) + 1)) ε +
        bellContourJ3 n (Real.lambertW ((n : ℝ) + 1)) ε +
        bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε) / (bellAsympE n : ℂ)‖ ≤
      (1 + 1 / ε) * Real.exp (-11 / 24 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) -
          3 / 8 * Real.lambertW ((n : ℝ) + 1)) +
        3 * Real.lambertW ((n : ℝ) + 1) *
          Real.exp (-2 / Real.lambertW ((n : ℝ) + 1) *
              Real.exp (Real.lambertW ((n : ℝ) + 1)) +
            1 / 2 * Real.lambertW ((n : ℝ) + 1)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  have hcos_sub := cos_sub_one_le_neg_eleven_div_twenty_four_mul_sq hε_pos.le (by linarith)
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hexp_cos : Real.exp R * (Real.cos ε - 1) ≤ -11 / 24 * ε ^ 2 * Real.exp R := by
    linarith [mul_le_mul_of_nonneg_left hcos_sub (Real.exp_pos R).le]
  have hexp1 : Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R * (1 - ε ^ 2)) ≤
      Real.exp (-11 / 24 * ε ^ 2 * Real.exp R - 3 / 8 * R) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 : Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R) ≤
      Real.exp (-11 / 24 * ε ^ 2 * Real.exp R - 3 / 8 * R) := Real.exp_le_exp.mpr (by linarith)
  have h23 := (norm_bellContourJ2_add_J3_div_bellAsympE_le hε_pos hε_lt hR).trans hexp1
  have h4 := (norm_bellContourJ4_div_bellAsympE_le hε_pos hε_lt (by linarith)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hexp2 (by positivity)) le_rfl)
  rw [add_div]; exact (norm_add_le _ _).trans (by linarith)

/-- Specialization of `norm_bellContourJ234_div_bellAsympE_le` to $1 / 3 \le \varepsilon < 1 / 2$,
recovering the constant prefactor $4$. -/
theorem norm_bellContourJ234_div_bellAsympE_le_of_one_third_le {n : ℕ} {ε : ℝ}
    (hε_ge : 1 / 3 ≤ ε) (hε_lt : ε < 1 / 2) (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖(bellContourJ2 n (Real.lambertW ((n : ℝ) + 1)) ε +
        bellContourJ3 n (Real.lambertW ((n : ℝ) + 1)) ε +
        bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε) / (bellAsympE n : ℂ)‖ ≤
      4 * Real.exp (-11 / 24 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) -
          3 / 8 * Real.lambertW ((n : ℝ) + 1)) +
        3 * Real.lambertW ((n : ℝ) + 1) *
          Real.exp (-2 / Real.lambertW ((n : ℝ) + 1) *
              Real.exp (Real.lambertW ((n : ℝ) + 1)) +
            1 / 2 * Real.lambertW ((n : ℝ) + 1)) := by
  have hinv : 1 + 1 / ε ≤ 4 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 3) hε_ge]
  refine (norm_bellContourJ234_div_bellAsympE_le (by linarith) hε_lt hR).trans ?_
  linarith [mul_le_mul_of_nonneg_right hinv
    (Real.exp_pos (-11 / 24 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) -
      3 / 8 * Real.lambertW ((n : ℝ) + 1))).le]

/-- Admissibility bound $\frac{3}{2} e^{-R / 4} < \frac{1}{2}$ for the optimal saddle-point contour
width whenever $5 \le R$. -/
theorem three_halves_mul_exp_neg_div_four_lt_one_half {R : ℝ} (hR : 5 ≤ R) :
    (3 / 2 : ℝ) * Real.exp (-R / 4) < 1 / 2 := by
  have hexp_gt : 3 < Real.exp (R / 4) := by
    linarith [taylor5_le_exp (x := (5 / 4 : ℝ)) (by norm_num),
      Real.exp_le_exp.mpr (show (5 / 4 : ℝ) ≤ R / 4 by linarith)]
  have hinv : Real.exp (-R / 4) < 1 / 3 := by
    rw [show -R / 4 = -(R / 4) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) hexp_gt
  linarith

/-- Normalized tail contour bound at the optimal saddle-point width
$\varepsilon = \frac{3}{2} e^{-W_0(n+1) / 4}$: for every $n \in \mathbb{N}$ with
$5 \le W_0(n + 1)$, $\|(J_2 + J_3 + J_4) / E_n\| \le 0.05\, e^{-2 W_0(n + 1)}$. -/
theorem norm_bellContourJ234_div_bellAsympE_le_opt {n : ℕ}
    (hR : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ‖(bellContourJ2 n (Real.lambertW ((n : ℝ) + 1))
          ((3 / 2 : ℝ) * Real.exp (-Real.lambertW ((n : ℝ) + 1) / 4)) +
        bellContourJ3 n (Real.lambertW ((n : ℝ) + 1))
          ((3 / 2 : ℝ) * Real.exp (-Real.lambertW ((n : ℝ) + 1) / 4)) +
        bellContourJ4 n (Real.lambertW ((n : ℝ) + 1))
          ((3 / 2 : ℝ) * Real.exp (-Real.lambertW ((n : ℝ) + 1) / 4))) /
      (bellAsympE n : ℂ)‖ ≤
      0.05 * Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  set ε : ℝ := (3 / 2 : ℝ) * Real.exp (-R / 4)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := three_halves_mul_exp_neg_div_four_lt_one_half hR
  have hbase := norm_bellContourJ234_div_bellAsympE_le hε_pos hε_lt hR
  have hpref : 1 + 1 / ε ≤ Real.exp (R / 4) := by
    have h2ε : 1 ≤ 1 / (2 * ε) := (one_le_div (by positivity)).mpr (by linarith)
    have h1 : 1 + 1 / ε ≤ 3 / (2 * ε) := by
      rw [one_div, show 3 / (2 * ε) = 1 / (2 * ε) + ε⁻¹ by ring]; linarith
    have h2 : 3 / (2 * ε) = Real.exp (R / 4) := by
      dsimp [ε]; rw [show -R / 4 = -(R / 4) by ring, Real.exp_neg]
      field_simp [(Real.exp_pos (R / 4)).ne']
    linarith
  have hε2_exp : ε ^ 2 * Real.exp R = 9 / 4 * Real.exp (R / 2) := by
    dsimp [ε]; rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · norm_num
    · push_cast; ring
  let f1 : ℝ → ℝ := fun u ↦ -33 / 32 * Real.exp (u / 2) + 15 / 8 * u
  have hf1_deriv : ∀ u : ℝ, HasDerivAt f1 (-33 / 64 * Real.exp (u / 2) + 15 / 8) u := fun u ↦
    ((((hasDerivAt_id' u).div_const 2).exp.const_mul (-33 / 32)).add
      ((hasDerivAt_id' u).const_mul (15 / 8))).congr_deriv (by ring)
  have hf1_anti : AntitoneOn f1 (Ici 5) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 5)
      (Differentiable.continuous fun u ↦ (hf1_deriv u).differentiableAt).continuousOn
      (fun u _ ↦ (hf1_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
        rw [interior_Ici, mem_Ioi] at hu; rw [(hf1_deriv u).deriv]
        linarith [taylor5_le_exp (x := (5 / 2 : ℝ)) (by norm_num),
          Real.exp_le_exp.mpr (show (5 / 2 : ℝ) ≤ u / 2 by linarith)]
  have hexp_f1 : Real.exp (f1 R) ≤ 0.045 :=
    (Real.exp_le_exp.mpr ((hf1_anti self_mem_Ici hR hR).trans
      (by dsimp [f1]; linarith [taylor8_le_exp (x := (5 / 2 : ℝ)) (by norm_num)]))).trans
      (exp_neg_le_of_le (x := 3.15) (by norm_num) (by norm_num) (by norm_num))
  have hterm1 : (1 + 1 / ε) * Real.exp (-11 / 24 * ε ^ 2 * Real.exp R - 3 / 8 * R) ≤
      0.045 * Real.exp (-2 * R) := by
    calc (1 + 1 / ε) * Real.exp (-11 / 24 * ε ^ 2 * Real.exp R - 3 / 8 * R)
        ≤ Real.exp (R / 4) * Real.exp (-11 / 24 * (9 / 4 * Real.exp (R / 2)) - 3 / 8 * R) := by
          rw [mul_assoc (-11 / 24), hε2_exp]
          exact mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
      _ = Real.exp (f1 R) * Real.exp (-2 * R) := by
          dsimp [f1]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ 0.045 * Real.exp (-2 * R) := mul_le_mul_of_nonneg_right hexp_f1 (Real.exp_pos _).le
  have hterm2 : 3 * R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R) ≤
      0.005 * Real.exp (-2 * R) := by
    rw [show 3 * R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R) =
      (3 * R * Real.exp (-2 / R * Real.exp R + 5 / 2 * R)) * Real.exp (-2 * R) by
      rw [mul_assoc (3 * R), ← Real.exp_add]; congr 2; ring]
    exact mul_le_mul_of_nonneg_right (three_mul_self_mul_exp_le hR) (Real.exp_pos _).le
  linarith

/-! ### Disproofs of the $\varepsilon$-independent printed prefactors as $\varepsilon \to 0^+$ -/

private lemma arctan_ge_sub_cube {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 3 ≤ Real.arctan u := by
  let k : ℝ → ℝ := fun t ↦ Real.arctan t - (t - t ^ 3 / 3)
  have hk : ∀ t : ℝ, HasDerivAt k (t ^ 4 / (1 + t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_arctan t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3))).congr_deriv
      (by field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring)
  have h0 : k 0 ≤ k u := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Differentiable.continuous fun t ↦ (hk t).differentiableAt).continuousOn
    (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hk t).deriv]; positivity) self_mem_Ici hu hu
  dsimp [k] at h0; linarith [Real.arctan_zero]

private noncomputable def bellJ1RealIntegrand (n : ℕ) (R t : ℝ) : ℝ :=
  Real.exp (Real.exp R * Real.cos t - ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2))) *
    Real.cos (Real.exp R * Real.sin t - ((n : ℝ) + 1) * Real.arctan (t / R))

private lemma continuous_bellJ1RealIntegrand (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous (bellJ1RealIntegrand n R) := by
  unfold bellJ1RealIntegrand
  have h1 : Continuous fun t : ℝ ↦ Real.exp R * Real.cos t := by fun_prop
  have h2 : Continuous fun t : ℝ ↦ Real.sqrt (R ^ 2 + t ^ 2) := by fun_prop
  have h3 : Continuous fun t : ℝ ↦ ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2)) :=
    continuous_const.mul (h2.log fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
  have h4 : Continuous fun t : ℝ ↦
      Real.exp R * Real.sin t - ((n : ℝ) + 1) * Real.arctan (t / R) := by fun_prop
  refine Continuous.mul ?_ ?_
  · exact Real.continuous_exp.comp (h1.sub h3)
  · exact Real.continuous_cos.comp h4

private lemma re_bellContourJ1_ge_of_ten_le {n : ℕ} (hR10 : 10 ≤ Real.lambertW ((n : ℝ) + 1)) :
    let R := Real.lambertW ((n : ℝ) + 1)
    (27 / 160 : ℝ) ≤ (bellContourJ1 n R (Real.exp (-R / 3))).re / bellAsympE n := by
  dsimp only
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  have hR_pos : 0 < R := by linarith
  have hmul_R : R * Real.exp R = (n : ℝ) + 1 :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  let ε1 : ℝ := Real.exp (-R / 3)
  let η : ℝ := Real.exp (-R / 2)
  have hη_le_ε1 : η ≤ ε1 := Real.exp_le_exp.mpr (by linarith)
  let B : ℝ → ℝ := fun t ↦ Real.exp R * Real.sin t - ((n : ℝ) + 1) * Real.arctan (t / R)
  have hcosB_ge : ∀ t ∈ Icc (0 : ℝ) ε1, 1 / 2 ≤ Real.cos (B t) := by
    intro t ht
    have ht3 : Real.exp R * t ^ 3 ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 3)
        (Real.exp_pos R).le).trans_eq ?_
      dsimp [ε1]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      suffices R + ↑(3 : ℕ) * (-R / 3) = 0 by rw [this, Real.exp_zero]
      push_cast; ring
    have hB_lo : -1 / 6 ≤ B t := by
      dsimp [B]; rw [← hmul_R]
      have hm1 := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube ht.1) (Real.exp_pos R).le
      have hm2 := mul_le_mul_of_nonneg_left (Real.arctan_le_self (div_nonneg ht.1 hR_pos.le))
        (mul_pos hR_pos (Real.exp_pos R)).le
      linarith [show R * Real.exp R * (t / R) = Real.exp R * t by field_simp [hR_pos.ne'] ]
    have hB_hi : B t ≤ 1 / 6 := by
      dsimp [B]; rw [← hmul_R]
      have hm1 := mul_le_mul_of_nonneg_left (Real.sin_le ht.1) (Real.exp_pos R).le
      have hm2 := mul_le_mul_of_nonneg_left (arctan_ge_sub_cube (div_nonneg ht.1 hR_pos.le))
        (mul_pos hR_pos (Real.exp_pos R)).le
      rw [show R * Real.exp R * (t / R - (t / R) ^ 3 / 3) =
        Real.exp R * t - Real.exp R * t ^ 3 / (3 * R ^ 2) by field_simp [hR_pos.ne'] ] at hm2
      linarith [(div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * R ^ 2) (by norm_num)).mpr
        (show (Real.exp R * t ^ 3) * 6 ≤ 1 * (3 * R ^ 2) by nlinarith)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := B t), show B t ^ 2 ≤ (1 / 6) ^ 2 by nlinarith]
  have hpt_η : ∀ t ∈ Icc (0 : ℝ) η,
      1 / 2 * (Real.exp (Real.exp R - 11 / 20) / R ^ (n + 1)) ≤
        bellJ1RealIntegrand n R t := by
    intro t ht
    have ht2 : Real.exp R * t ^ 2 ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2)
        (Real.exp_pos R).le).trans_eq ?_
      dsimp [η]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      suffices R + ↑(2 : ℕ) * (-R / 2) = 0 by rw [this, Real.exp_zero]
      push_cast; ring
    have hcos_t : Real.exp R - 1 / 2 ≤ Real.exp R * Real.cos t := by
      linarith [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t))
        (Real.exp_pos R).le]
    have hsqrt_le : Real.sqrt (R ^ 2 + t ^ 2) ≤ R * Real.exp (t ^ 2 / (2 * R ^ 2)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, ← Real.exp_nat_mul,
        show ↑(2 : ℕ) * (t ^ 2 / (2 * R ^ 2)) = t ^ 2 / R ^ 2 by push_cast; ring]
      have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t ^ 2 / R ^ 2)) (sq_nonneg R)
      linarith [show R ^ 2 * (t ^ 2 / R ^ 2 + 1) = R ^ 2 + t ^ 2 by field_simp [hR_pos.ne']; ring]
    have hlog1 := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    rw [Real.log_mul hR_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog1
    have hrem : ((n : ℝ) + 1) * (t ^ 2 / (2 * R ^ 2)) ≤ 1 / 20 := by
      rw [← hmul_R, show R * Real.exp R * (t ^ 2 / (2 * R ^ 2)) =
        (Real.exp R * t ^ 2) / (2 * R) by field_simp [hR_pos.ne'] ,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hlog_le : ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2)) ≤
        ((n : ℝ) + 1) * Real.log R + 1 / 20 := by
      linarith [mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have hA_ge : Real.exp (Real.exp R - 11 / 20) / R ^ (n + 1) ≤
        Real.exp (Real.exp R * Real.cos t -
          ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2))) := by
      rw [show R ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log R) by
        rw [show ((n : ℝ) + 1) * Real.log R = ((n + 1 : ℕ) : ℝ) * Real.log R by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log hR_pos], ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp [bellJ1RealIntegrand]
    linarith [mul_le_mul hA_ge (hcosB_ge t ⟨ht.1, ht.2.trans hη_le_ε1⟩)
      (by norm_num) (Real.exp_pos _).le]
  have hint_fn := continuous_bellJ1RealIntegrand n hR_pos
  rw [re_bellContourJ1_eq_integral hR_pos (by positivity : 0 ≤ ε1)]
  change (27 / 160 : ℝ) ≤ ((n.factorial : ℝ) / (Real.pi * Real.exp 1) *
    ∫ t in (0 : ℝ)..ε1, bellJ1RealIntegrand n R t) / bellAsympE n
  have htail_nonneg : 0 ≤ ∫ t in η..ε1, bellJ1RealIntegrand n R t :=
    intervalIntegral.integral_nonneg hη_le_ε1 fun t ht ↦
      mul_nonneg (Real.exp_pos _).le
        (by linarith [hcosB_ge t ⟨(Real.exp_pos _).le.trans ht.1, ht.2⟩])
  have hint_η_ge : η * (1 / 2 * (Real.exp (Real.exp R - 11 / 20) / R ^ (n + 1))) ≤
      ∫ t in (0 : ℝ)..ε1, bellJ1RealIntegrand n R t := by
    have hm := intervalIntegral.integral_mono_on (by positivity : 0 ≤ η)
      (intervalIntegrable_const (μ := volume)) (hint_fn.intervalIntegrable 0 η) hpt_η
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_fn.intervalIntegrable 0 η) (hint_fn.intervalIntegrable η ε1)]
    linarith
  have hexp_11_20 : (9 / 20 : ℝ) ≤ Real.exp (-11 / 20) := by
    have h := inv_anti₀ (Real.exp_pos (11 / 20))
      (Real.exp_bound_div_one_sub_of_interval (x := (11 / 20 : ℝ)) (by norm_num) (by norm_num))
    rw [show (-11 / 20 : ℝ) = -(11 / 20) by ring, Real.exp_neg]; norm_num at h; exact h
  have hrad_ge : 3 / 4 ≤ Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have hsq : (3 / 4 * Real.pi) ^ 2 ≤ 2 * Real.pi * (1 + 1 / R) := by
      have : 0 ≤ 1 / R := by positivity
      nlinarith [Real.pi_pos, Real.pi_lt_d2]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp
      (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm)
  have hfac_norm := factorial_div_exp_one_mul_pow_succ_div_bellAsympE n
  dsimp only at hfac_norm
  calc (27 / 160 : ℝ)
      ≤ 1 / 2 * Real.exp (-11 / 20) * (Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi) :=
        (by norm_num : (27 / 160 : ℝ) = 1 / 2 * (9 / 20) * (3 / 4)).trans_le
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp_11_20 (by norm_num)) hrad_ge
            (by norm_num) (by positivity))
    _ = (((n.factorial : ℝ) / (Real.pi * Real.exp 1) *
          (η * (1 / 2 * (Real.exp (Real.exp R - 11 / 20) / R ^ (n + 1))))) / bellAsympE n) := by
        rw [show (((n.factorial : ℝ) / (Real.pi * Real.exp 1) *
              (η * (1 / 2 * (Real.exp (Real.exp R - 11 / 20) / R ^ (n + 1))))) / bellAsympE n) =
            (((n.factorial : ℝ) / (Real.exp 1 * R ^ (n + 1))) / bellAsympE n) *
              (η * (1 / 2) * Real.exp (Real.exp R - 11 / 20) / Real.pi) by ring, hfac_norm]
        dsimp [η]
        have hexp_eq : Real.exp (-Real.exp R + 1 / 2 * R) * Real.exp (-R / 2) *
            Real.exp (Real.exp R - 11 / 20) = Real.exp (-11 / 20) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← hexp_eq]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hint_η_ge (by positivity)) (bellAsympE_pos n).le

private lemma bell_div_bellAsympE_ge_of_ten_le {n : ℕ}
    (hR10 : 10 ≤ Real.lambertW ((n : ℝ) + 1)) :
    (0.15 : ℝ) ≤ (Nat.bell n : ℝ) / bellAsympE n := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  let ε1 : ℝ := Real.exp (-R / 3)
  have hε1_pos : 0 < ε1 := by positivity
  have hε1_lt : ε1 < 1 / 2 := by
    dsimp [ε1]; rw [show -R / 3 = -(R / 3) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith [Real.add_one_le_exp (R / 3)])
  have h1ε1 : 1 + 1 / ε1 ≤ 2 * Real.exp (R / 3) := by
    dsimp [ε1]; rw [show -R / 3 = -(R / 3) by ring, Real.exp_neg, one_div, inv_inv]
    linarith [Real.one_le_exp (by linarith : 0 ≤ R / 3)]
  have hε1_sq : ε1 ^ 2 * Real.exp R = Real.exp (R / 3) := by
    dsimp [ε1]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hexp_R3 : 14 ≤ Real.exp (R / 3) := by
    linarith [taylor5_le_exp (x := (10 / 3 : ℝ)) (by norm_num),
      Real.exp_le_exp.mpr (show (10 / 3 : ℝ) ≤ R / 3 by linarith)]
  let w : ℂ := bellContourJ2 n R ε1 + bellContourJ3 n R ε1 + bellContourJ4 n R ε1
  have htail : ‖w / (bellAsympE n : ℂ)‖ ≤ 0.015 := by
    have hb := norm_bellContourJ234_div_bellAsympE_le (n := n) hε1_pos hε1_lt (by linarith)
    have ht1 : (1 + 1 / ε1) * Real.exp (-11 / 24 * ε1 ^ 2 * Real.exp R - 3 / 8 * R) ≤ 0.01 := by
      calc (1 + 1 / ε1) * Real.exp (-11 / 24 * ε1 ^ 2 * Real.exp R - 3 / 8 * R)
          ≤ 2 * Real.exp (-11 / 24 * Real.exp (R / 3) - 1 / 24 * R) := by
            rw [mul_assoc (-11 / 24), hε1_sq]
            refine (mul_le_mul_of_nonneg_right h1ε1 (Real.exp_pos _).le).trans_eq ?_
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * (1 / 200 : ℝ) := mul_le_mul_of_nonneg_left
            ((Real.exp_le_exp.mpr (by linarith)).trans
              (exp_neg_le_of_le (x := 6) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
        _ = 0.01 := by norm_num
    have ht2 : 3 * R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R) ≤ 0.005 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans
        (three_mul_self_mul_exp_le (by linarith))
    linarith
  rw [norm_div_bellAsympE] at htail
  have hre_tail : -(w.re / bellAsympE n) ≤ 0.015 := by
    have hdiv := div_le_div_of_nonneg_right
      ((neg_le_abs w.re).trans (Complex.abs_re_le_norm w)) (bellAsympE_pos n).le
    rw [neg_div] at hdiv; exact hdiv.trans htail
  have hdeform := congr_arg (fun z : ℂ ↦ z.re / bellAsympE n)
    (bell_eq_add_bellContour (n := n) hε1_pos (by linarith : ε1 < R))
  simp only [natCast_re, add_re] at hdeform
  have hJ1 : (27 / 160 : ℝ) ≤ (bellContourJ1 n R ε1).re / bellAsympE n :=
    re_bellContourJ1_ge_of_ten_le hR10
  have hw_re : w.re / bellAsympE n =
      (bellContourJ2 n R ε1).re / bellAsympE n + (bellContourJ3 n R ε1).re / bellAsympE n +
        (bellContourJ4 n R ε1).re / bellAsympE n := by simp only [w, add_re]; ring
  rw [hdeform, add_div, add_div, add_div]; linarith

private lemma exists_small_eps_J4_and_J234_gt_of_ten_le {n : ℕ}
    (hR10 : 10 ≤ Real.lambertW ((n : ℝ) + 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      0.11 ≤ ‖bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε / (bellAsympE n : ℂ)‖ ∧
      0.14 ≤ ‖(bellContourJ2 n (Real.lambertW ((n : ℝ) + 1)) ε +
          bellContourJ3 n (Real.lambertW ((n : ℝ) + 1)) ε +
          bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε) / (bellAsympE n : ℂ)‖ := by
  set R : ℝ := Real.lambertW ((n : ℝ) + 1)
  have hR_pos : 0 < R := by linarith
  let ε : ℝ := 1 / 100 * Real.exp (-1 / 2 * R)
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    dsimp [ε]; linarith [Real.exp_le_one_iff.mpr (show -1 / 2 * R ≤ 0 by linarith)]
  have hJ1 : ‖bellContourJ1 n R ε / (bellAsympE n : ℂ)‖ ≤ 0.01 := by
    have hz_eq : bellContourJ1 n R ε = ((bellContourJ1 n R ε).re : ℂ) :=
      Complex.ext rfl (im_bellContourJ1_eq_zero hR_pos hε_pos.le)
    rw [norm_div_bellAsympE, hz_eq, Complex.norm_real, Real.norm_eq_abs,
      re_bellContourJ1_eq_integral hR_pos hε_pos.le, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ) / (Real.pi * Real.exp 1))]
    change ((n.factorial : ℝ) / (Real.pi * Real.exp 1) *
      |∫ t in (0 : ℝ)..ε, bellJ1RealIntegrand n R t|) / bellAsympE n ≤ 0.01
    have hg_le : ∀ t ∈ Icc (0 : ℝ) ε,
        ‖bellJ1RealIntegrand n R t‖ ≤ Real.exp (Real.exp R) / R ^ (n + 1) := by
      intro t _; unfold bellJ1RealIntegrand
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlog_ge : Real.log R ≤ Real.log (Real.sqrt (R ^ 2 + t ^ 2)) :=
        Real.log_le_log hR_pos
          ((Real.sqrt_sq hR_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])))
      have hexp_le : Real.exp (Real.exp R * Real.cos t -
          ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2))) ≤
          Real.exp (Real.exp R) / R ^ (n + 1) := by
        rw [show R ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log R) by
          rw [show ((n : ℝ) + 1) * Real.log R = ((n + 1 : ℕ) : ℝ) * Real.log R by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hR_pos], ← Real.exp_sub]
        refine Real.exp_le_exp.mpr ?_
        have hm1 : Real.exp R * Real.cos t ≤ Real.exp R := by
          nlinarith [Real.cos_le_one t, Real.exp_pos R]
        linarith [mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      simpa using mul_le_mul hexp_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    have hm := (intervalIntegral.norm_integral_le_integral_norm hε_pos.le).trans
      (intervalIntegral.integral_mono_on hε_pos.le
        ((continuous_bellJ1RealIntegrand n hR_pos).norm.intervalIntegrable 0 ε)
        (intervalIntegrable_const (μ := volume)) hg_le)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hm
    have hfac_norm := factorial_div_exp_one_mul_pow_succ_div_bellAsympE n
    dsimp only at hfac_norm
    have hrad_le : Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      refine Real.sqrt_le_iff.mpr ⟨Real.pi_pos.le, ?_⟩
      have h1R : 1 + 1 / R ≤ 11 / 10 := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hR10]
      nlinarith [Real.pi_pos, Real.pi_gt_three]
    calc ((n.factorial : ℝ) / (Real.pi * Real.exp 1) *
          |∫ t in (0 : ℝ)..ε, bellJ1RealIntegrand n R t|) / bellAsympE n
        ≤ (((n.factorial : ℝ) / (Real.exp 1 * R ^ (n + 1))) / bellAsympE n) *
            (Real.exp (Real.exp R) * ε / Real.pi) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
            (bellAsympE_pos n).le).trans_eq (by ring)
      _ = 1 / 100 * (Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi) := by
          rw [hfac_norm]; dsimp [ε]
          have hexp_one : Real.exp (-Real.exp R + 1 / 2 * R) * Real.exp (Real.exp R) *
              Real.exp (-1 / 2 * R) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
            suffices -Real.exp R + 1 / 2 * R + Real.exp R + -1 / 2 * R = 0 by
              rw [this, Real.exp_zero]
            ring
          calc (Real.exp (-Real.exp R + 1 / 2 * R) * Real.sqrt (2 * Real.pi * (1 + 1 / R))) *
                (Real.exp (Real.exp R) * (1 / 100 * Real.exp (-1 / 2 * R)) / Real.pi)
              = (Real.exp (-Real.exp R + 1 / 2 * R) * Real.exp (Real.exp R) *
                  Real.exp (-1 / 2 * R)) *
                  (1 / 100 * (Real.sqrt (2 * Real.pi * (1 + 1 / R)) / Real.pi)) := by ring
            _ = _ := by rw [hexp_one, one_mul]
      _ ≤ 0.01 := by linarith
  have hJ23 : ‖(bellContourJ2 n R ε + bellContourJ3 n R ε) / (bellAsympE n : ℂ)‖ ≤ 0.03 := by
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have harg : Real.exp R * (Real.cos ε - 1) - 1 / 2 * R * (1 - ε ^ 2) ≤ -(15 / 4) := by
      have hm1 : Real.exp R * (Real.cos ε - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos R).le (by linarith [Real.cos_le_one ε])
      nlinarith
    exact (norm_bellContourJ2_add_J3_div_bellAsympE_le hε_pos hε_lt (by linarith)).trans
      ((Real.exp_le_exp.mpr harg).trans
        (exp_neg_le_of_le (x := 15 / 4) (by norm_num) (by norm_num) (by norm_num)))
  have hbell := bell_div_bellAsympE_ge_of_ten_le hR10
  have hnorm_bell : ‖(Nat.bell n : ℂ) / (bellAsympE n : ℂ)‖ = (Nat.bell n : ℝ) / bellAsympE n := by
    rw [norm_div_bellAsympE, Complex.norm_natCast]
  have htri234 : (Nat.bell n : ℝ) / bellAsympE n ≤
      ‖bellContourJ1 n R ε / (bellAsympE n : ℂ)‖ +
        ‖(bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) /
          (bellAsympE n : ℂ)‖ := by
    rw [← hnorm_bell, bell_eq_add_bellContour (n := n) hε_pos (by linarith : ε < R),
      show (bellContourJ1 n R ε + bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) /
        (bellAsympE n : ℂ) = bellContourJ1 n R ε / (bellAsympE n : ℂ) +
        (bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) / (bellAsympE n : ℂ)
        by ring]
    exact norm_add_le _ _
  have htri4 : ‖(bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) /
      (bellAsympE n : ℂ)‖ ≤
      ‖(bellContourJ2 n R ε + bellContourJ3 n R ε) / (bellAsympE n : ℂ)‖ +
        ‖bellContourJ4 n R ε / (bellAsympE n : ℂ)‖ := by
    rw [add_div]; exact norm_add_le _ _
  exact ⟨ε, hε_pos, hε_lt, by linarith, by linarith⟩

private lemma lambertW_600001_ge_ten : 10 ≤ Real.lambertW (((600000 : ℕ) : ℝ) + 1) := by
  rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1)]) (by norm_num)]
  have hexp10 : Real.exp 10 < (2.72 : ℝ) ^ 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul 1 10]
    exact pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le
      (by norm_num)
  exact (by linarith : (10 : ℝ) * Real.exp 10 < 10 * (2.72 : ℝ) ^ 10).le.trans (by norm_num)

/-- Disproof of the $\varepsilon$-omitted constant-$3$ prefactor in the printed circular-arc bound:
it is false that for all $n \in \mathbb{N}$ and $0 < \varepsilon < 1 / 2$ with
$4 \le W_0(n + 1)$, $\|J_4 / E_n\|$ is bounded by $3$ times the bracketed exponential sum. -/
theorem not_forall_norm_bellContourJ4_div_bellAsympE_le_printed :
    ¬ ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 → 4 ≤ Real.lambertW ((n : ℝ) + 1) →
      ‖bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε / (bellAsympE n : ℂ)‖ ≤
        3 * (Real.exp (Real.exp (Real.lambertW ((n : ℝ) + 1)) * (Real.cos ε - 1) -
              1 / 2 * Real.lambertW ((n : ℝ) + 1)) +
            Real.lambertW ((n : ℝ) + 1) *
              Real.exp (-2 / Real.lambertW ((n : ℝ) + 1) *
                  Real.exp (Real.lambertW ((n : ℝ) + 1)) +
                1 / 2 * Real.lambertW ((n : ℝ) + 1))) := by
  intro h
  set R : ℝ := Real.lambertW (((600000 : ℕ) : ℝ) + 1)
  have hR10 : 10 ≤ R := lambertW_600001_ge_ten
  obtain ⟨ε, hε_pos, hε_lt, hJ4_ge, _⟩ := exists_small_eps_J4_and_J234_gt_of_ten_le hR10
  have hspec := h 600000 ε hε_pos hε_lt (by linarith)
  change ‖bellContourJ4 600000 R ε / (bellAsympE 600000 : ℂ)‖ ≤
    3 * (Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R) +
      R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R)) at hspec
  change 0.11 ≤ ‖bellContourJ4 600000 R ε / (bellAsympE 600000 : ℂ)‖ at hJ4_ge
  have hexp1 : 3 * Real.exp (Real.exp R * (Real.cos ε - 1) - 1 / 2 * R) ≤ 0.04 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos R).le
        (show Real.cos ε - 1 ≤ 0 by linarith [Real.cos_le_one ε])])) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_left
        (exp_neg_le_of_le (x := 5) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 90) (by norm_num))
        (by norm_num)).trans (by norm_num))
  have hexp2 : 3 * R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R) ≤ 0.005 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans
      (three_mul_self_mul_exp_le (by linarith))
  linarith

/-- Disproof of the $\varepsilon$-omitted constant-$4$ prefactor in the printed combined tail
bound: it is false that for all $n \in \mathbb{N}$ and $0 < \varepsilon < 1 / 2$ with
$5 \le W_0(n + 1)$, $\|(J_2 + J_3 + J_4) / E_n\|$ is bounded by the $\varepsilon$-free printed
right-hand side. -/
theorem not_forall_norm_bellContourJ234_div_bellAsympE_le_printed :
    ¬ ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 → 5 ≤ Real.lambertW ((n : ℝ) + 1) →
      ‖(bellContourJ2 n (Real.lambertW ((n : ℝ) + 1)) ε +
          bellContourJ3 n (Real.lambertW ((n : ℝ) + 1)) ε +
          bellContourJ4 n (Real.lambertW ((n : ℝ) + 1)) ε) / (bellAsympE n : ℂ)‖ ≤
        4 * Real.exp (-11 / 24 * ε ^ 2 * Real.exp (Real.lambertW ((n : ℝ) + 1)) -
            3 / 8 * Real.lambertW ((n : ℝ) + 1)) +
          3 * Real.lambertW ((n : ℝ) + 1) *
            Real.exp (-2 / Real.lambertW ((n : ℝ) + 1) *
                Real.exp (Real.lambertW ((n : ℝ) + 1)) +
              1 / 2 * Real.lambertW ((n : ℝ) + 1)) := by
  intro h
  set R : ℝ := Real.lambertW (((600000 : ℕ) : ℝ) + 1)
  have hR10 : 10 ≤ R := lambertW_600001_ge_ten
  obtain ⟨ε, hε_pos, hε_lt, _, hJ234_ge⟩ := exists_small_eps_J4_and_J234_gt_of_ten_le hR10
  have hspec := h 600000 ε hε_pos hε_lt (by linarith)
  change ‖(bellContourJ2 600000 R ε + bellContourJ3 600000 R ε + bellContourJ4 600000 R ε) /
      (bellAsympE 600000 : ℂ)‖ ≤
    4 * Real.exp (-11 / 24 * ε ^ 2 * Real.exp R - 3 / 8 * R) +
      3 * R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R) at hspec
  change 0.14 ≤ ‖(bellContourJ2 600000 R ε + bellContourJ3 600000 R ε + bellContourJ4 600000 R ε) /
      (bellAsympE 600000 : ℂ)‖ at hJ234_ge
  have hexp1 : 4 * Real.exp (-11 / 24 * ε ^ 2 * Real.exp R - 3 / 8 * R) ≤ 0.12 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have : 0 ≤ 11 / 24 * ε ^ 2 * Real.exp R := by positivity
      linarith)) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_left
        (exp_neg_le_of_le (x := 15 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 34)
          (by norm_num)) (by norm_num)).trans (by norm_num))
  have hexp2 : 3 * R * Real.exp (-2 / R * Real.exp R + 1 / 2 * R) ≤ 0.005 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans
      (three_mul_self_mul_exp_le (by linarith))
  linarith

end Papers.arxiv_2408_14182
