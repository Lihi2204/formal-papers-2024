module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2408_02453.HyperbolicTransition

/-!
# Large-Exponent Boundary Inequalities for Reverse Riesz Projections

This module establishes the real-analytic boundary inequality at $t = 0$ required for the sharp
reverse Riesz projection estimate in the regime $p \ge 4$ and $s \ge p / (p - 1)$.

For $p \ge 4$ and $r \in [0, 1]$, we prove that
$$
  \frac{(1 + r)^p}{2^p \cos^p \frac{\pi}{2p}}
    - \left(\frac{1 + r^s}{2}\right)^{p / s}
    - r^{p / 2} \tan \frac{\pi}{2p} \le 0.
$$
For $s = p / (p - 1)$ and $r = e^{-2y}$ ($y \ge 0$), multiplying by $e^{py}$ transforms this
bound into the hyperbolic inequality
$$
  \frac{\cosh^p y}{\cos^p \frac{\pi}{2p}}
    \le \cosh^{p - 1}\left(\frac{p y}{p - 1}\right) + \tan \frac{\pi}{2p},
$$
which is proved by splitting $[0, \infty)$ at $y_0 = \pi / (4 \sqrt{p})$: above $y_0$ the
derivative is nonnegative by monotonicity of the hyperbolic quotient together with its positivity
at $y_0$, while on $[0, y_0]$ a polynomial-base minorant decreases to a nonnegative value at
$y_0$. Convexity of $x \mapsto x^{s (p - 1) / p}$ then extends the boundary inequality from
$s = p / (p - 1)$ to all $s \ge p / (p - 1)$.

## Main declarations

* `cosh_rpow_div_cos_rpow_le_cosh_rpow_add_tan`: hyperbolic form of the $t = 0$ boundary
  estimate for $p \ge 4$ and $y \ge 0$.
* `rieszBoundaryLarge_le_zero`: $t = 0$ boundary inequality at the critical exponent
  $s = p / (p - 1)$ for $p \ge 4$ and $r \in [0, 1]$.
* `rieszBoundaryLarge_le_zero_of_le`: power-mean extension of the $t = 0$ boundary
  inequality to all $s \ge p / (p - 1)$ for $p \ge 4$ and $r \in [0, 1]$.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v1`):
  * Section 6, inequality $F(y) \ge 0$ (lines 533–548, 603–713):
    `cosh_rpow_div_cos_rpow_le_cosh_rpow_add_tan`.
  * Section 6, inequality $\Phi(r) \le 0$ (lines 529–532):
    `rieszBoundaryLarge_le_zero`.
  * Section 4 (`\label{svod2}`, lines 356–360) combined with Section 6 (lines 529–532):
    `rieszBoundaryLarge_le_zero_of_le`.

## Formalization Notes

None in Section 6 (note that in Section 4, line 402, the brief remark on $r = 0$ writes
$\cos^p \frac{\pi}{2p} \ge \cos^2 \frac{\pi}{2p}$ for $p \ge 2$ where the inequality between
powers of $\cos \frac{\pi}{2p} \in (0, 1)$ reverses, although the target bound
$2 \cos^p \frac{\pi}{2p} \ge 1$ itself holds for all $p \ge 2$ and is proved directly here for
$p \ge 4$).
-/

public section

namespace Papers.arxiv_2408_02453

open Real Set
open scoped Real

private lemma pi_sq_gt_rat : (493 / 50 : ℝ) < π ^ 2 := by nlinarith [pi_gt_d4]

private lemma pi_sq_lt_rat : π ^ 2 < (987 / 100 : ℝ) := by nlinarith [pi_pos, pi_lt_d4]


/-! ### 3. Hyperbolic boundary inequality for all $y \ge 0$ -/

private lemma cosh_ratio_num_nonneg {p y : ℝ} (hp : 4 ≤ p) (hy : 0 ≤ y) :
    0 ≤ (p - 1) * (p - 2) * sinh (2 * p * y / (p - 1)) -
      p * (p - 3) * sinh (2 * y) -
      p * (p - 1) * sinh (2 * y / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hl1 : ∀ c z : ℝ, HasDerivAt (fun w : ℝ ↦ 2 * c * w / (p - 1)) (2 * c / (p - 1)) z := by
    intro c z
    convert (hasDerivAt_id' z).const_mul (2 * c / (p - 1)) using 1
    · ext w; ring
    · simp
  have hl2 : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := fun z ↦ by
    simpa using (hasDerivAt_id' z).const_mul (2 : ℝ)
  set f : ℝ → ℝ := fun t ↦ (p - 1) * (p - 2) * sinh (2 * p * t / (p - 1)) -
    p * (p - 3) * sinh (2 * t) - p * (p - 1) * sinh (2 * t / (p - 1))
  set f1 : ℝ → ℝ := fun t ↦ 2 * p * (p - 2) * cosh (2 * p * t / (p - 1)) -
    2 * p * (p - 3) * cosh (2 * t) - 2 * p * cosh (2 * t / (p - 1))
  set f2 : ℝ → ℝ := fun t ↦ 4 * p ^ 2 * (p - 2) / (p - 1) * sinh (2 * p * t / (p - 1)) -
    4 * p * (p - 3) * sinh (2 * t) - 4 * p / (p - 1) * sinh (2 * t / (p - 1))
  set f3 : ℝ → ℝ := fun t ↦ 8 / (p - 1) ^ 2 * (p ^ 3 * (p - 2) * cosh (2 * p * t / (p - 1)) -
    p * (p - 3) * (p - 1) ^ 2 * cosh (2 * t) - p * cosh (2 * t / (p - 1)))
  have h_inner_pos : ∀ t ≥ 0, 0 ≤ p ^ 3 * (p - 2) * cosh (2 * p * t / (p - 1)) -
      p * (p - 3) * (p - 1) ^ 2 * cosh (2 * t) - p * cosh (2 * t / (p - 1)) := by
    intro t ht
    have h2t : 0 ≤ 2 * t := by linarith
    have h2pt : 0 ≤ 2 * p * t / (p - 1) := by positivity
    have h2tp : 0 ≤ 2 * t / (p - 1) := by positivity
    have hcosh1 : cosh (2 * t) ≤ cosh (2 * p * t / (p - 1)) :=
      cosh_strictMonoOn.monotoneOn h2t h2pt ((le_div_iff₀ hp1).mpr (by nlinarith))
    have hcosh2 : cosh (2 * t / (p - 1)) ≤ cosh (2 * p * t / (p - 1)) :=
      cosh_strictMonoOn.monotoneOn h2tp h2pt ((div_le_div_iff_of_pos_right hp1).mpr (by nlinarith))
    have h_id : p ^ 3 * (p - 2) * cosh (2 * p * t / (p - 1)) -
        p * (p - 3) * (p - 1) ^ 2 * cosh (2 * t) - p * cosh (2 * t / (p - 1)) =
        p * (p - 3) * (p - 1) ^ 2 * (cosh (2 * p * t / (p - 1)) - cosh (2 * t)) +
          p * (cosh (2 * p * t / (p - 1)) - cosh (2 * t / (p - 1))) +
          p * (p - 2) * (3 * p - 1) * cosh (2 * p * t / (p - 1)) := by ring
    rw [h_id]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (sub_nonneg.mpr hcosh1))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hcosh2)))
      (mul_nonneg (by nlinarith) (cosh_pos _).le)
  have hl1' : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ 2 * w / (p - 1)) (2 / (p - 1)) z := fun z ↦ by
    simpa using hl1 1 z
  have hf2 : ∀ t ≥ 0, 0 ≤ f2 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := f2) (f' := f3) (fun z _ ↦
      (((hl1 p z).sinh.const_mul (4 * p ^ 2 * (p - 2) / (p - 1))).fun_sub
        ((hl2 z).sinh.const_mul (4 * p * (p - 3)))).fun_sub
          ((hl1' z).sinh.const_mul (4 * p / (p - 1))) |>.congr_deriv
            (by dsimp [f3]; field_simp; ring))
      (by simp [f2]) (fun t ht ↦ mul_nonneg (by positivity) (h_inner_pos t ht)) ht
  have hf1 : ∀ t ≥ 0, 0 ≤ f1 t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := f1) (f' := f2) (fun z _ ↦
      (((hl1 p z).cosh.const_mul (2 * p * (p - 2))).fun_sub
        ((hl2 z).cosh.const_mul (2 * p * (p - 3)))).fun_sub
          ((hl1' z).cosh.const_mul (2 * p)) |>.congr_deriv
            (by dsimp [f2]; field_simp; ring))
      (by simp only [f1, mul_zero, zero_div, cosh_zero, mul_one]; linarith) hf2 ht
  refine nonneg_of_hasDerivAt_nonneg (f := f) (f' := f1) (fun z _ ↦ ?_) (by simp [f]) hf1 hy
  exact (((hl1 p z).sinh.const_mul ((p - 1) * (p - 2))).fun_sub
    ((hl2 z).sinh.const_mul (p * (p - 3)))).fun_sub
      ((hl1' z).sinh.const_mul (p * (p - 1))) |>.congr_deriv (by dsimp [f1]; field_simp)

private lemma cosh_rpow_mul_sinh_div_mono {p y₁ y₂ : ℝ}
    (hp : 4 ≤ p) (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    cosh (p * y₁ / (p - 1)) ^ (p - 2) * sinh (p * y₁ / (p - 1)) /
        (cosh y₁ ^ (p - 1) * sinh y₁) ≤
      cosh (p * y₂ / (p - 1)) ^ (p - 2) * sinh (p * y₂ / (p - 1)) /
        (cosh y₂ ^ (p - 1) * sinh y₂) := by
  have hp1 : 0 < p - 1 := by linarith
  let q : ℝ → ℝ := fun t ↦ cosh (p * t / (p - 1)) ^ (p - 2) * sinh (p * t / (p - 1)) /
    (cosh t ^ (p - 1) * sinh t)
  let q' : ℝ → ℝ := fun t ↦
    (cosh (p * t / (p - 1)) ^ (p - 3) / (4 * (p - 1) * cosh t ^ p * sinh t ^ 2)) *
      ((p - 1) * (p - 2) * sinh (2 * p * t / (p - 1)) -
        p * (p - 3) * sinh (2 * t) - p * (p - 1) * sinh (2 * t / (p - 1)))
  refine monotoneOn_of_hasDerivAt_nonneg_Ici (f := q) (f' := q') (a := y₁)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) le_rfl hy hy
  · have ht0 : 0 < t := hy₁.trans_le ht
    have hlin : HasDerivAt (fun w : ℝ ↦ p * w / (p - 1)) (p / (p - 1)) t := by
      convert (hasDerivAt_id' t).const_mul (p / (p - 1)) using 1
      · ext w; ring
      · simp
    have hca_pow : HasDerivAt (fun w : ℝ ↦ cosh (p * w / (p - 1)) ^ (p - 2))
        ((p - 2) * cosh (p * t / (p - 1)) ^ (p - 3) *
          (sinh (p * t / (p - 1)) * (p / (p - 1)))) t := by
      refine (hlin.cosh.rpow_const (Or.inl (cosh_pos _).ne')).congr_deriv ?_
      rw [show p - 2 - 1 = p - 3 by ring]; ring
    have hnum : HasDerivAt (fun w : ℝ ↦ cosh (p * w / (p - 1)) ^ (p - 2) * sinh (p * w / (p - 1)))
        (cosh (p * t / (p - 1)) ^ (p - 3) * (p / (p - 1)) *
          ((p - 2) * sinh (p * t / (p - 1)) ^ 2 + cosh (p * t / (p - 1)) ^ 2)) t := by
      have h_eq : cosh (p * t / (p - 1)) ^ (p - 2) =
          cosh (p * t / (p - 1)) ^ (p - 3) * cosh (p * t / (p - 1)) := by
        rw [show p - 2 = (p - 3) + 1 by ring, rpow_add (cosh_pos _), rpow_one]
      refine (hca_pow.fun_mul hlin.sinh).congr_deriv ?_; rw [h_eq]; ring
    have hcy_pow : HasDerivAt (fun w : ℝ ↦ cosh w ^ (p - 1))
        ((p - 1) * cosh t ^ (p - 2) * sinh t) t := by
      refine ((hasDerivAt_cosh t).rpow_const (Or.inl (cosh_pos t).ne')).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    have hden : HasDerivAt (fun w : ℝ ↦ cosh w ^ (p - 1) * sinh w)
        (cosh t ^ (p - 2) * ((p - 1) * sinh t ^ 2 + cosh t ^ 2)) t := by
      have h_eq : cosh t ^ (p - 1) = cosh t ^ (p - 2) * cosh t := by
        rw [show p - 1 = (p - 2) + 1 by ring, rpow_add (cosh_pos t), rpow_one]
      refine (hcy_pow.fun_mul (hasDerivAt_sinh t)).congr_deriv ?_; rw [h_eq]; ring
    have hden_ne : cosh t ^ (p - 1) * sinh t ≠ 0 :=
      mul_ne_zero (rpow_pos_of_pos (cosh_pos t) _).ne' (sinh_ne_zero.mpr ht0.ne')
    refine (hnum.fun_div hden hden_ne).congr_deriv ?_
    set ca := cosh (p * t / (p - 1)); set sa := sinh (p * t / (p - 1))
    set cy := cosh t; set sy := sinh t
    have h_ca2 : ca ^ (p - 2) = ca ^ (p - 3) * ca := by
      rw [show p - 2 = (p - 3) + 1 by ring, rpow_add (cosh_pos _), rpow_one]
    have h_cy1 : cy ^ (p - 1) = cy ^ (p - 2) * cy := by
      rw [show p - 1 = (p - 2) + 1 by ring, rpow_add (cosh_pos _), rpow_one]
    have h_cyp : cy ^ p = cy ^ (p - 2) * cy ^ 2 := by
      have h_exp : p = (p - 2) + 2 := by ring
      conv_lhs => rw [h_exp, rpow_add (cosh_pos t), rpow_two]
    have h_trig : 4 * p * ((p - 2) * sa ^ 2 + ca ^ 2) * cy * sy -
        4 * (p - 1) * ((p - 1) * sy ^ 2 + cy ^ 2) * ca * sa =
        (p - 1) * (p - 2) * sinh (2 * p * t / (p - 1)) -
          p * (p - 3) * sinh (2 * t) - p * (p - 1) * sinh (2 * t / (p - 1)) := by
      have hsub : 2 * t / (p - 1) = 2 * p * t / (p - 1) - 2 * t := by field_simp; ring
      rw [hsub, sinh_sub, show 2 * p * t / (p - 1) = 2 * (p * t / (p - 1)) by ring,
        sinh_two_mul, cosh_two_mul, sinh_two_mul, cosh_two_mul]
      have h_alg : (p - 1) * (p - 2) * (2 * sa * ca) - p * (p - 3) * (2 * sy * cy) -
          p * (p - 1) * (2 * sa * ca * (cy ^ 2 + sy ^ 2) - (ca ^ 2 + sa ^ 2) * (2 * sy * cy)) -
          (4 * p * ((p - 2) * sa ^ 2 + ca ^ 2) * cy * sy -
            4 * (p - 1) * ((p - 1) * sy ^ 2 + cy ^ 2) * ca * sa) =
          (p - 1) * (p - 2) * (2 * sa * ca) * (1 - (cy ^ 2 - sy ^ 2)) -
            p * (p - 3) * (2 * sy * cy) * (1 - (ca ^ 2 - sa ^ 2)) := by ring
      rw [cosh_sq_sub_sinh_sq t, cosh_sq_sub_sinh_sq (p * t / (p - 1)), sub_self, mul_zero,
        mul_zero, sub_zero] at h_alg
      linarith
    have h_ca_ne : ca ^ (p - 3) ≠ 0 := (rpow_pos_of_pos (cosh_pos _) _).ne'
    have h_cy2_ne : cy ^ (p - 2) ≠ 0 := (rpow_pos_of_pos (cosh_pos _) _).ne'
    have h_cy1_ne : cy ^ (p - 1) ≠ 0 := (rpow_pos_of_pos (cosh_pos _) _).ne'
    have h_cyp_ne : cy ^ p ≠ 0 := (rpow_pos_of_pos (cosh_pos _) _).ne'
    have h_sy_ne : sy ≠ 0 := sinh_ne_zero.mpr ht0.ne'
    have h_cy_ne : cy ≠ 0 := (cosh_pos _).ne'
    dsimp [q']; rw [h_ca2, h_cy1, ← h_trig, show cosh t ^ p = cy ^ (p - 2) * cy ^ 2 from h_cyp]
    field_simp; ring
  · have hca : 0 < cosh (p * t / (p - 1)) := cosh_pos _
    have hcy : 0 < cosh t := cosh_pos _
    exact mul_nonneg (by positivity) (cosh_ratio_num_nonneg hp (hy₁.trans_le ht).le)

private lemma large_y_deriv_nonneg {p y : ℝ} (hp : 4 ≤ p) (hy : π / (4 * √p) ≤ y) :
    0 ≤ p * cosh (p * y / (p - 1)) ^ (p - 2) * sinh (p * y / (p - 1)) -
      p * cosh y ^ (p - 1) * sinh y / cos (π / (2 * p)) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hy0 : 0 < π / (4 * √p) := by positivity
  have hsqrt0 : 0 < √p := sqrt_pos.mpr hp0
  have hcos_pos : 0 < cos (π / (2 * p)) := cos_pi_div_two_mul_pos hp
  have h1 := inv_cos_rpow_le_cosh_rpow_mul_sinh_div hp
  have h2 := cosh_rpow_mul_sinh_div_mono hp hy0 hy
  rw [show p * (π / (4 * √p)) / (p - 1) = π * √p / (4 * (p - 1)) by
    have hsq : √p * √p = p := mul_self_sqrt hp0.le
    calc p * (π / (4 * √p)) / (p - 1) = (√p * √p) * (π / (4 * √p)) / (p - 1) := by rw [hsq]
      _ = π * √p / (4 * (p - 1)) := by field_simp [hsqrt0.ne', hp1.ne']] at h2
  have h3 := h1.trans h2
  have hden_pos : 0 < cosh y ^ (p - 1) * sinh y :=
    mul_pos (rpow_pos_of_pos (cosh_pos y) _) (sinh_pos_iff.mpr (hy0.trans_le hy))
  rw [div_le_div_iff₀ (rpow_pos_of_pos hcos_pos p) hden_pos, one_mul] at h3
  have hmul := mul_le_mul_of_nonneg_left h3 hp0.le
  rw [sub_nonneg, div_le_iff₀ (rpow_pos_of_pos hcos_pos p)]
  linarith

private lemma minorant_poly_deriv_coeff_nonpos {p t : ℝ}
    (hp : 4 ≤ p) (ht : t ∈ Icc 0 (π ^ 2 / (16 * p))) :
    p ^ 2 * t ^ 2 + (4 * p ^ 2 + p) * t - 4 * p ^ 2 + 14 * p - 4 ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have h2 : p ^ 2 * t ^ 2 ≤ π ^ 4 / 256 := by
    have hpt : 0 ≤ p * t := mul_nonneg hp0.le ht.1
    have hpt_le : p * t ≤ π ^ 2 / 16 :=
      (mul_le_mul_of_nonneg_left ht.2 hp0.le).trans_eq (by field_simp)
    calc p ^ 2 * t ^ 2 = (p * t) ^ 2 := by ring
      _ ≤ (π ^ 2 / 16) ^ 2 := pow_le_pow_left₀ hpt hpt_le 2
      _ = π ^ 4 / 256 := by ring
  have h3 : (4 * p ^ 2 + p) * t ≤ (4 * p + 1) * π ^ 2 / 16 :=
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by field_simp)
  have hpi2 : π ^ 2 < 987 / 100 := pi_sq_lt_rat
  have hpi4 : π ^ 4 < (987 / 100) ^ 2 := by nlinarith [pi_sq_lt_rat, sq_nonneg π]
  have h_quad : (4 * p + 1) * (987 / 100) / 16 + (987 / 100) ^ 2 / 256 -
      4 * p ^ 2 + 14 * p - 4 ≤ 0 := by nlinarith
  nlinarith

private lemma minorant_K_nonneg {x : ℝ} (hx : x ∈ Icc 0 (1 / 4)) :
    0 ≤ (1 - x) * log (1 + π ^ 2 * x / 32) + x * log (1 + π ^ 2 * x / 96) + x * log (1 - x) +
      (2 * x - 1) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) + 1 - cos (π * x / 2) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have hu3_mem : π ^ 2 * x / (32 * (1 - x) ^ 2) ∈ Icc 0 (1 / 7) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hpi2 : π ^ 2 < 987 / 100 := pi_sq_lt_rat
    nlinarith [hx.2]
  have hlog1 := log_one_add_ge_sub_sq (by positivity : 0 ≤ π ^ 2 * x / 32)
  have hlog2 := log_one_add_ge_sub_sq (by positivity : 0 ≤ π ^ 2 * x / 96)
  have hlog_sub := log_one_sub_ge_quartic hx
  have hlog3 := log_one_add_le_sub_sq_div (c := 1 / 7) (by norm_num) hu3_mem
  have hcos := one_sub_cos_ge_quartic (t := π * x / 2) (by positivity)
  have h3_mul : (2 * x - 1) * (π ^ 2 * x / (32 * (1 - x) ^ 2) -
      (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 2 / (2 * (1 + 1 / 7))) ≤
      (2 * x - 1) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) :=
    mul_le_mul_of_nonpos_left hlog3 (by linarith [hx.2])
  have h1m : 0 ≤ 1 - x := h1mx.le
  have h_lb : (1 - x) * (π ^ 2 * x / 32 - (π ^ 2 * x / 32) ^ 2 / 2) +
      x * (π ^ 2 * x / 96 - (π ^ 2 * x / 96) ^ 2 / 2) +
      x * (-x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 3) +
      (2 * x - 1) * (π ^ 2 * x / (32 * (1 - x) ^ 2) -
        (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 2 / (2 * (1 + 1 / 7))) +
      ((π * x / 2) ^ 2 / 2 - (π * x / 2) ^ 4 / 24) ≤
      (1 - x) * log (1 + π ^ 2 * x / 32) + x * log (1 + π ^ 2 * x / 96) + x * log (1 - x) +
      (2 * x - 1) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) + 1 - cos (π * x / 2) := by
    have ha := mul_le_mul_of_nonneg_left hlog1 h1m
    have hb := mul_le_mul_of_nonneg_left hlog2 hx.1
    have hc := mul_le_mul_of_nonneg_left hlog_sub hx.1
    linarith
  have hS1_lb : x ^ 2 * (493 / 50) * (10 - 17 * x + 10 * x ^ 2) / (96 * (1 - x) ^ 2) ≤
      x ^ 2 * π ^ 2 * (10 - 17 * x + 10 * x ^ 2) / (96 * (1 - x) ^ 2) := by
    have hpi : 493 / 50 ≤ π ^ 2 := pi_sq_gt_rat.le
    have hmul : 0 ≤ x ^ 2 * (10 - 17 * x + 10 * x ^ 2) := mul_nonneg (sq_nonneg x) (by nlinarith)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hS2_pos_lb : x ^ 2 * (493 / 50) ^ 2 * 7 * (1 - 2 * x) / (16 * 1024 * (1 - x) ^ 4) ≤
      x ^ 2 * π ^ 4 * 7 * (1 - 2 * x) / (16 * 1024 * (1 - x) ^ 4) := by
    have hpi4 : (493 / 50) ^ 2 ≤ π ^ 4 := by nlinarith [pi_sq_gt_rat]
    have h_pos_fac : 0 ≤ x ^ 2 * 7 * (1 - 2 * x) := mul_nonneg (by positivity) (by linarith [hx.2])
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hS2_neg_lb : -x ^ 2 * (987 / 100) ^ 2 * ((1 - x) / 2048 + x / 18432 + x ^ 2 / 384) ≤
      -x ^ 2 * π ^ 4 * ((1 - x) / 2048 + x / 18432 + x ^ 2 / 384) := by
    have hpi4 : π ^ 4 ≤ (987 / 100) ^ 2 := by nlinarith [pi_sq_lt_rat, sq_nonneg π]
    have hnn : 0 ≤ x ^ 2 * ((1 - x) / 2048 + x / 18432 + x ^ 2 / 384) :=
      mul_nonneg (sq_nonneg x) (by have := hx.1; positivity)
    nlinarith
  rw [show (1 - x) * (π ^ 2 * x / 32 - (π ^ 2 * x / 32) ^ 2 / 2) +
      x * (π ^ 2 * x / 96 - (π ^ 2 * x / 96) ^ 2 / 2) +
      x * (-x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 3) +
      (2 * x - 1) * (π ^ 2 * x / (32 * (1 - x) ^ 2) -
        (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 2 / (2 * (1 + 1 / 7))) +
      ((π * x / 2) ^ 2 / 2 - (π * x / 2) ^ 4 / 24) =
      x ^ 2 * (-1 - x / 2 - x ^ 2 / 3 - x ^ 3 / 3) +
      x ^ 2 * π ^ 2 * (10 - 17 * x + 10 * x ^ 2) / (96 * (1 - x) ^ 2) +
      x ^ 2 * π ^ 4 * 7 * (1 - 2 * x) / (16 * 1024 * (1 - x) ^ 4) -
      x ^ 2 * π ^ 4 * ((1 - x) / 2048 + x / 18432 + x ^ 2 / 384) by field_simp; ring] at h_lb
  have h_bern_nonneg : 0 ≤
      x ^ 2 * (-1 - x / 2 - x ^ 2 / 3 - x ^ 3 / 3) +
      x ^ 2 * (493 / 50) * (10 - 17 * x + 10 * x ^ 2) / (96 * (1 - x) ^ 2) +
      x ^ 2 * (493 / 50) ^ 2 * 7 * (1 - 2 * x) / (16 * 1024 * (1 - x) ^ 4) -
      x ^ 2 * (987 / 100) ^ 2 * ((1 - x) / 2048 + x / 18432 + x ^ 2 / 384) := by
    rw [show x ^ 2 * (-1 - x / 2 - x ^ 2 / 3 - x ^ 3 / 3) +
      x ^ 2 * (493 / 50) * (10 - 17 * x + 10 * x ^ 2) / (96 * (1 - x) ^ 2) +
      x ^ 2 * (493 / 50) ^ 2 * 7 * (1 - 2 * x) / (16 * 1024 * (1 - x) ^ 4) -
      x ^ 2 * (987 / 100) ^ 2 * ((1 - x) / 2048 + x / 18432 + x ^ 2 / 384) =
      (x ^ 2 / (1 - x) ^ 4) *
        ((517403 / 1500 : ℝ) * (1 / 4 - x) ^ 7 + (8985731 / 5000 : ℝ) * x * (1 / 4 - x) ^ 6 +
          (24336283 / 6000 : ℝ) * x ^ 2 * (1 / 4 - x) ^ 5 +
          (318501457 / 60000 : ℝ) * x ^ 3 * (1 / 4 - x) ^ 4 +
          (1446056807 / 320000 : ℝ) * x ^ 4 * (1 / 4 - x) ^ 3 +
          (816577127 / 320000 : ℝ) * x ^ 5 * (1 / 4 - x) ^ 2 +
          (5576539 / 6400 : ℝ) * x ^ 6 * (1 / 4 - x) + (21376571 / 160000 : ℝ) * x ^ 7)
      by field_simp; ring]
    have hu : 0 ≤ 1 / 4 - x := sub_nonneg.mpr hx.2; have hx_nn : 0 ≤ x := hx.1; positivity
  linarith

private lemma minorant_decreasing {p y : ℝ} (hp : 4 ≤ p) (hy : y ∈ Icc 0 (π / (4 * √p))) :
    p ^ 2 * y / (p - 1) * (1 + p ^ 2 * y ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 2) -
      p * cosh y ^ (p - 1) * sinh y / cos (π / (2 * p)) ^ p ≤ 0 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hcos_pos : 0 < cos (π / (2 * p)) := cos_pi_div_two_mul_pos hp
  set t : ℝ := y ^ 2
  have ht0 : 0 < t := sq_pos_of_pos hy0
  have ht_ub : t ≤ π ^ 2 / (16 * p) := by
    have : y ^ 2 ≤ (π / (4 * √p)) ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
    rw [div_pow, mul_pow, sq_sqrt hp0.le] at this
    linarith
  let g : ℝ → ℝ := fun u ↦ (p - 1) * log (1 + u / 2) + log (1 + u / 6) -
    (p - 2) * log (1 + p ^ 2 * u / (2 * (p - 1) ^ 2))
  let g' : ℝ → ℝ := fun u ↦ 2 * (p ^ 2 * u ^ 2 + (4 * p ^ 2 + p) * u - 4 * p ^ 2 + 14 * p - 4) /
    ((u + 2) * (u + 6) * (p ^ 2 * u + 2 * (p - 1) ^ 2))
  have hg_anti : AntitoneOn g (Icc 0 (π ^ 2 / (16 * p))) := by
    refine antitoneOn_of_hasDerivAt_nonpos_Icc (f := g) (f' := g') (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu0 : 0 ≤ u := hu.1
      have hd1 : HasDerivAt (fun w : ℝ ↦ log (1 + w / 2)) (1 / (u + 2)) u := by
        have hlin : HasDerivAt (fun w : ℝ ↦ 1 + w / 2) (1 / 2) u := by
          convert (hasDerivAt_id' u).div_const 2 |>.const_add (1 : ℝ) using 1
        exact (hlin.log (by positivity : (1 + u / 2) ≠ 0)).congr_deriv (by field_simp; ring)
      have hd2 : HasDerivAt (fun w : ℝ ↦ log (1 + w / 6)) (1 / (u + 6)) u := by
        have hlin : HasDerivAt (fun w : ℝ ↦ 1 + w / 6) (1 / 6) u := by
          convert (hasDerivAt_id' u).div_const 6 |>.const_add (1 : ℝ) using 1
        exact (hlin.log (by positivity : (1 + u / 6) ≠ 0)).congr_deriv (by field_simp; ring)
      have hd3 : HasDerivAt (fun w : ℝ ↦ log (1 + p ^ 2 * w / (2 * (p - 1) ^ 2)))
          (p ^ 2 / (p ^ 2 * u + 2 * (p - 1) ^ 2)) u := by
        have hlin : HasDerivAt (fun w : ℝ ↦ 1 + p ^ 2 * w / (2 * (p - 1) ^ 2))
            (p ^ 2 / (2 * (p - 1) ^ 2)) u := by
          convert ((hasDerivAt_id' u).const_mul (p ^ 2 / (2 * (p - 1) ^ 2))).const_add (1 : ℝ)
            using 1
          · ext w; ring
          · simp
        exact (hlin.log (by positivity : (1 + p ^ 2 * u / (2 * (p - 1) ^ 2)) ≠ 0)).congr_deriv
          (by field_simp; ring)
      exact (((hd1.const_mul (p - 1)).fun_add hd2).fun_sub (hd3.const_mul (p - 2))).congr_deriv
        (by dsimp [g']; field_simp; ring)
    · have hu0 : 0 ≤ u := hu.1
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (minorant_poly_deriv_coeff_nonpos hp hu))
        (by positivity)
  have hg_ge : g (π ^ 2 / (16 * p)) ≤ g t :=
    hg_anti ⟨ht0.le, ht_ub⟩ ⟨by positivity, le_rfl⟩ ht_ub
  have hK : 0 ≤ (1 - 1 / p) * log (1 + π ^ 2 * (1 / p) / 32) +
      (1 / p) * log (1 + π ^ 2 * (1 / p) / 96) + (1 / p) * log (1 - 1 / p) +
      (2 * (1 / p) - 1) * log (1 + π ^ 2 * (1 / p) / (32 * (1 - 1 / p) ^ 2)) +
      1 - cos (π * (1 / p) / 2) :=
    minorant_K_nonneg ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp⟩
  have hK_rw : (1 - 1 / p) * log (1 + π ^ 2 * (1 / p) / 32) +
      (1 / p) * log (1 + π ^ 2 * (1 / p) / 96) + (1 / p) * log (1 - 1 / p) +
      (2 * (1 / p) - 1) * log (1 + π ^ 2 * (1 / p) / (32 * (1 - 1 / p) ^ 2)) =
      (g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p := by
    have h1mx : 1 - 1 / p = (p - 1) / p := by field_simp
    have h_u3 : π ^ 2 * (1 / p) / (32 * (1 - 1 / p) ^ 2) =
        p ^ 2 * (π ^ 2 / (16 * p)) / (2 * (p - 1) ^ 2) := by
      rw [h1mx]; field_simp; ring
    have h_log_sub : log (1 - 1 / p) = -log (p / (p - 1)) := by
      rw [h1mx, ← log_inv, inv_div]
    rw [h_u3, h_log_sub]
    simp only [g]
    have h_u1 : (π ^ 2 / (16 * p)) / 2 = π ^ 2 * (1 / p) / 32 := by ring
    have h_u2 : (π ^ 2 / (16 * p)) / 6 = π ^ 2 * (1 / p) / 96 := by ring
    rw [h_u1, h_u2]; field_simp; ring
  have hcos_le : cos (π / (2 * p)) ≤ exp ((g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p) := by
    have h_lin : 0 ≤ 1 - cos (π / (2 * p)) + (g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p := by
      rw [show π / (2 * p) = π * (1 / p) / 2 by ring]; linarith
    calc cos (π / (2 * p)) ≤ 1 + (g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p := by linarith
      _ ≤ exp ((g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p) := by
        linarith [add_one_le_exp ((g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p)]
  have h_log_Ap : log (p / (p - 1) * cos (π / (2 * p)) ^ p) ≤ g t := by
    have h1 : log (cos (π / (2 * p))) ≤ (g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p :=
      (log_le_iff_le_exp hcos_pos).mpr hcos_le
    rw [log_mul (by positivity) (rpow_pos_of_pos hcos_pos p).ne', log_rpow hcos_pos]
    have hmul : p * log (cos (π / (2 * p))) ≤ g (π ^ 2 / (16 * p)) - log (p / (p - 1)) := by
      calc p * log (cos (π / (2 * p))) ≤ p * ((g (π ^ 2 / (16 * p)) - log (p / (p - 1))) / p) :=
            mul_le_mul_of_nonneg_left h1 hp0.le
        _ = g (π ^ 2 / (16 * p)) - log (p / (p - 1)) := by field_simp
    linarith
  have h_rpow_ineq : p / (p - 1) * cos (π / (2 * p)) ^ p ≤
      (1 + t / 2) ^ (p - 1) * (1 + t / 6) / (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2) := by
    have h_exp : exp (g t) =
        (1 + t / 2) ^ (p - 1) * (1 + t / 6) / (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2) := by
      simp only [g]
      rw [exp_sub, exp_add, rpow_def_of_pos (by positivity : 0 < 1 + t / 2),
        rpow_def_of_pos (by positivity : 0 < 1 + p ^ 2 * t / (2 * (p - 1) ^ 2)),
        exp_log (by positivity), mul_comm (p - 1), mul_comm (p - 2)]
    rw [← h_exp]; exact (log_le_iff_le_exp (by positivity)).mp h_log_Ap
  have h_main : p / (p - 1) * y * (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2) *
      cos (π / (2 * p)) ^ p ≤ cosh y ^ (p - 1) * sinh y := by
    have h_step1 : p / (p - 1) * cos (π / (2 * p)) ^ p *
        (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2) ≤ (1 + t / 2) ^ (p - 1) * (1 + t / 6) := by
      rwa [← le_div_iff₀ (rpow_pos_of_pos (by positivity) _)]
    have hcosh_lb : (1 + t / 2) ^ (p - 1) ≤ cosh y ^ (p - 1) :=
      rpow_le_rpow (by positivity) (one_add_sq_div_two_le_cosh hy.1) (by linarith)
    have hsinh_lb : y * (1 + t / 6) ≤ sinh y := by
      rw [show y * (1 + t / 6) = y + y ^ 3 / 6 by simp only [t]; ring]
      exact add_cube_div_six_le_sinh hy.1
    calc p / (p - 1) * y * (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2) *
          cos (π / (2 * p)) ^ p = y * (p / (p - 1) * cos (π / (2 * p)) ^ p *
            (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2)) := by ring
      _ ≤ y * ((1 + t / 2) ^ (p - 1) * (1 + t / 6)) := mul_le_mul_of_nonneg_left h_step1 hy0.le
      _ = (1 + t / 2) ^ (p - 1) * (y * (1 + t / 6)) := by ring
      _ ≤ cosh y ^ (p - 1) * sinh y :=
        mul_le_mul hcosh_lb hsinh_lb (by positivity) (rpow_pos_of_pos (cosh_pos y) _).le
  have h_final : p ^ 2 * y / (p - 1) * (1 + p ^ 2 * y ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 2) ≤
      p * cosh y ^ (p - 1) * sinh y / cos (π / (2 * p)) ^ p := by
    rw [le_div_iff₀ (rpow_pos_of_pos hcos_pos p)]
    calc p ^ 2 * y / (p - 1) * (1 + p ^ 2 * y ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 2) *
          cos (π / (2 * p)) ^ p =
          p * (p / (p - 1) * y * (1 + p ^ 2 * t / (2 * (p - 1) ^ 2)) ^ (p - 2) *
            cos (π / (2 * p)) ^ p) := by simp only [t]; ring
      _ ≤ p * (cosh y ^ (p - 1) * sinh y) := mul_le_mul_of_nonneg_left h_main hp0.le
      _ = p * cosh y ^ (p - 1) * sinh y := by ring
  linarith

private lemma endpoint_poly_ge {x : ℝ} (hx : x ∈ Ioo 0 (1 / 4 : ℝ) ∨ x = 1 / 4) :
    exp (π ^ 2 / 32) * (1 + x / 4 + x ^ 2 / 4) ≤
      (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ (1 / x - 1) := by
  have hx_mem : x ∈ Icc 0 (1 / 4) := by
    rcases hx with h | rfl
    · exact ⟨h.1.le, h.2.le⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hx0 : 0 < x := by
    rcases hx with h | rfl
    · exact h.1
    · norm_num
  have h1mx : 0 < 1 - x := by linarith [hx_mem.2]
  have hu_mem : π ^ 2 * x / (32 * (1 - x) ^ 2) ∈ Icc 0 (1 / 7) := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hpi2 : π ^ 2 < 987 / 100 := pi_sq_lt_rat
    nlinarith [hx_mem.2]
  have hlog_u := log_one_add_ge_cubic_div (c := 1 / 7) (by norm_num) hu_mem
  have hv_mem : x / 4 + x ^ 2 / 4 ∈ Icc 0 (5 / 64) := ⟨by positivity, by nlinarith [hx_mem.2]⟩
  have hlog_v := log_one_add_le_sub_sq_div (c := 5 / 64) (by norm_num) hv_mem
  have h_lb : (1 - x) * (π ^ 2 * x / (32 * (1 - x) ^ 2) -
      (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 2 / 2 +
      (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 3 / (3 * (1 + 1 / 7))) -
      π ^ 2 * x / 32 - x * ((x / 4 + x ^ 2 / 4) -
        (x / 4 + x ^ 2 / 4) ^ 2 / (2 * (1 + 5 / 64))) ≤
      (1 - x) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) - π ^ 2 * x / 32 -
      x * log (1 + (x / 4 + x ^ 2 / 4)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_u h1mx.le
    have h2 := mul_le_mul_of_nonneg_left hlog_v hx0.le
    linarith
  have h_split : (1 - x) * (π ^ 2 * x / (32 * (1 - x) ^ 2) -
      (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 2 / 2 +
      (π ^ 2 * x / (32 * (1 - x) ^ 2)) ^ 3 / (3 * (1 + 1 / 7))) -
      π ^ 2 * x / 32 - x * ((x / 4 + x ^ 2 / 4) -
        (x / 4 + x ^ 2 / 4) ^ 2 / (2 * (1 + 5 / 64))) =
      x ^ 2 * (π ^ 2 / (32 * (1 - x)) - π ^ 4 / (2048 * (1 - x) ^ 3) +
        7 * π ^ 6 * x / (24 * 32768 * (1 - x) ^ 5) -
        (1 / 4 + x / 4) + 32 / 69 * x * (1 / 4 + x / 4) ^ 2) := by
    field_simp; ring
  have hpi2_lb : 493 / 50 ≤ π ^ 2 := pi_sq_gt_rat.le
  have hpi4_ub : π ^ 4 ≤ (987 / 100) ^ 2 := by nlinarith [pi_sq_lt_rat, sq_nonneg π]
  have hpi6_lb : (493 / 50) ^ 3 ≤ π ^ 6 := by
    have : (493 / 50 : ℝ) ^ 2 ≤ π ^ 4 := by nlinarith [pi_sq_gt_rat]
    nlinarith [pi_sq_gt_rat]
  have h_rat_lb : x ^ 2 * ((493 / 50) / (32 * (1 - x)) - (987 / 100) ^ 2 / (2048 * (1 - x) ^ 3) +
      7 * (493 / 50) ^ 3 * x / (24 * 32768 * (1 - x) ^ 5) -
      (1 / 4 + x / 4) + 32 / 69 * x * (1 / 4 + x / 4) ^ 2) ≤
      x ^ 2 * (π ^ 2 / (32 * (1 - x)) - π ^ 4 / (2048 * (1 - x) ^ 3) +
        7 * π ^ 6 * x / (24 * 32768 * (1 - x) ^ 5) -
        (1 / 4 + x / 4) + 32 / 69 * x * (1 / 4 + x / 4) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    have h_a : (493 / 50) / (32 * (1 - x)) ≤ π ^ 2 / (32 * (1 - x)) :=
      div_le_div_of_nonneg_right hpi2_lb (by positivity)
    have h_b : π ^ 4 / (2048 * (1 - x) ^ 3) ≤ (987 / 100) ^ 2 / (2048 * (1 - x) ^ 3) :=
      div_le_div_of_nonneg_right hpi4_ub (by positivity)
    have h_c : 7 * (493 / 50) ^ 3 * x / (24 * 32768 * (1 - x) ^ 5) ≤
        7 * π ^ 6 * x / (24 * 32768 * (1 - x) ^ 5) :=
      div_le_div_of_nonneg_right (by nlinarith [hx0]) (by positivity)
    linarith
  have h_bern_nn : 0 ≤
      x ^ 2 * ((493 / 50) / (32 * (1 - x)) - (987 / 100) ^ 2 / (2048 * (1 - x) ^ 3) +
        7 * (493 / 50) ^ 3 * x / (24 * 32768 * (1 - x) ^ 5) -
        (1 / 4 + x / 4) + 32 / 69 * x * (1 / 4 + x / 4) ^ 2) := by
    rw [show x ^ 2 * ((493 / 50) / (32 * (1 - x)) - (987 / 100) ^ 2 / (2048 * (1 - x) ^ 3) +
        7 * (493 / 50) ^ 3 * x / (24 * 32768 * (1 - x) ^ 5) -
        (1 / 4 + x / 4) + 32 / 69 * x * (1 / 4 + x / 4) ^ 2) =
      (x ^ 2 / (1 - x) ^ 5) *
        ((432462 / 625 : ℝ) * (1 / 4 - x) ^ 8 +
          (179381426759 / 46000000 : ℝ) * x * (1 / 4 - x) ^ 7 +
          (451920022913 / 46000000 : ℝ) * x ^ 2 * (1 / 4 - x) ^ 6 +
          (2010765624217 / 138000000 : ℝ) * x ^ 3 * (1 / 4 - x) ^ 5 +
          (385701933539 / 27600000 : ℝ) * x ^ 4 * (1 / 4 - x) ^ 4 +
          (244745626259 / 27600000 : ℝ) * x ^ 5 * (1 / 4 - x) ^ 3 +
          (166415471939 / 46000000 : ℝ) * x ^ 6 * (1 / 4 - x) ^ 2 +
          (119018314739 / 138000000 : ℝ) * x ^ 7 * (1 / 4 - x) +
          (12648588677 / 138000000 : ℝ) * x ^ 8) by field_simp; ring]
    have hu : 0 ≤ 1 / 4 - x := sub_nonneg.mpr hx_mem.2; positivity
  have h_div : log (1 + (x / 4 + x ^ 2 / 4)) ≤
      (1 / x - 1) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) - π ^ 2 / 32 := by
    have h_pos : 0 ≤ (1 - x) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) - π ^ 2 * x / 32 -
        x * log (1 + (x / 4 + x ^ 2 / 4)) := by linarith
    have h_mul := mul_le_mul_of_nonneg_left h_pos (one_div_pos.mpr hx0).le
    rw [show (1 / x) * ((1 - x) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) - π ^ 2 * x / 32 -
        x * log (1 + (x / 4 + x ^ 2 / 4))) =
      ((1 / x - 1) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)) - π ^ 2 / 32) -
        log (1 + (x / 4 + x ^ 2 / 4)) by field_simp] at h_mul
    linarith
  have h_exp := exp_le_exp.mpr (by linarith :
    π ^ 2 / 32 + log (1 + (x / 4 + x ^ 2 / 4)) ≤
      (1 / x - 1) * log (1 + π ^ 2 * x / (32 * (1 - x) ^ 2)))
  rw [exp_add, exp_log (by positivity), mul_comm (1 / x - 1),
    ← rpow_def_of_pos (by positivity)] at h_exp
  linarith

private lemma endpoint_cos_bound {x : ℝ} (hx : x ∈ Icc 0 (1 / 4)) :
    0 ≤ x * log (1 + 7 * x / 5 + x ^ 2 / 4 + 9 * x ^ 3 / 10) + log (cos (π * x / 2)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  let w : ℝ → ℝ := fun z ↦ 7 * z / 5 + z ^ 2 / 4 + 9 * z ^ 3 / 10
  let Q : ℝ → ℝ := fun z ↦ 7 * z / 5 - 73 * z ^ 2 / 100 + 29 * z ^ 3 / 20 - 17 * z ^ 4 / 10
  have hQ_le : Q x ≤ log (1 + w x) := by
    rw [← sub_nonneg]
    refine nonneg_of_hasDerivAt_nonneg_Icc (f := fun z ↦ log (1 + w z) - Q z)
      (f' := fun z ↦ ((7 / 5 + z / 2 + 27 * z ^ 2 / 10) -
        (7 / 5 - 73 * z / 50 + 87 * z ^ 2 / 20 - 34 * z ^ 3 / 5) * (1 + w z)) / (1 + w z))
      (fun z hz ↦ ?_) (by simp [w, Q]) (fun z hz ↦ ?_) hx
    · have hw_pos : 0 < 1 + w z := by have := hz.1; dsimp [w]; positivity
      have hw' : HasDerivAt w (7 / 5 + z / 2 + 27 * z ^ 2 / 10) z := by
        dsimp [w]
        convert (((hasDerivAt_id' z).const_mul (7 / 5)).fun_add
          ((hasDerivAt_pow 2 z).div_const 4)).fun_add
          ((hasDerivAt_pow 3 z).const_mul (9 / 10)) using 1
        · ext u; ring
        · ring
      have hlog : HasDerivAt (fun u : ℝ ↦ log (1 + w u))
          ((7 / 5 + z / 2 + 27 * z ^ 2 / 10) / (1 + w z)) z :=
        ((hw'.const_add (1 : ℝ)).log hw_pos.ne').congr_deriv (by ring)
      have hQ' : HasDerivAt Q (7 / 5 - 73 * z / 50 + 87 * z ^ 2 / 20 - 34 * z ^ 3 / 5) z := by
        dsimp [Q]
        convert ((((hasDerivAt_id' z).const_mul (7 / 5)).fun_sub
          ((hasDerivAt_pow 2 z).const_mul (73 / 100))).fun_add
          ((hasDerivAt_pow 3 z).const_mul (29 / 20))).fun_sub
          ((hasDerivAt_pow 4 z).const_mul (17 / 10)) using 1
        · ext u; ring
        · ring
      exact (hlog.fun_sub hQ').congr_deriv (by field_simp)
    · have hw_pos : 0 < 1 + w z := by have := hz.1; dsimp [w]; positivity
      refine div_nonneg ?_ hw_pos.le
      have h_bern :
          (7 / 5 + z / 2 + 27 * z ^ 2 / 10) -
            (7 / 5 - 73 * z / 50 + 87 * z ^ 2 / 20 - 34 * z ^ 3 / 5) *
              (1 + (7 * z / 5 + z ^ 2 / 4 + 9 * z ^ 3 / 10)) =
          (1408 / 125 : ℝ) * z ^ 2 * (1 / 4 - z) ^ 4 +
            (4152 / 125 : ℝ) * z ^ 3 * (1 / 4 - z) ^ 3 +
            (23501 / 125 : ℝ) * z ^ 4 * (1 / 4 - z) ^ 2 +
            (78141 / 250 : ℝ) * z ^ 5 * (1 / 4 - z) + (38157 / 250 : ℝ) * z ^ 6 := by ring
      dsimp [w]; rw [h_bern]
      have hz0 : 0 ≤ z := hz.1; have hzu : 0 ≤ 1 / 4 - z := sub_nonneg.mpr hz.2; positivity
  have hlc := log_cos_ge_quartic (θ := π * x / 2) ⟨by positivity, by nlinarith [pi_lt_d4, hx.2]⟩
  have h_comb : x * Q x + (-(π * x / 2) ^ 2 / 2 - (π * x / 2) ^ 4 / 10) ≤
      x * log (1 + w x) + log (cos (π * x / 2)) :=
    add_le_add (mul_le_mul_of_nonneg_left hQ_le hx.1) hlc
  have hpi2 : π ^ 2 < 987 / 100 := pi_sq_lt_rat
  have hpi4 : π ^ 4 < (987 / 100) ^ 2 := by nlinarith [pi_sq_lt_rat, sq_nonneg π]
  have h_rat : x ^ 2 * ((7 / 5 - (987 / 100) / 8) - 73 / 100 * x +
      (29 / 20 - (987 / 100) ^ 2 / 160) * x ^ 2 - 17 / 10 * x ^ 3) ≤
      x * Q x + (-(π * x / 2) ^ 2 / 2 - (π * x / 2) ^ 4 / 10) := by
    have h_eq : x * Q x + (-(π * x / 2) ^ 2 / 2 - (π * x / 2) ^ 4 / 10) =
        x ^ 2 * ((7 / 5 - π ^ 2 / 8) - 73 / 100 * x +
          (29 / 20 - π ^ 4 / 160) * x ^ 2 - 17 / 10 * x ^ 3) := by dsimp [Q]; ring
    rw [h_eq]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x); nlinarith [sq_nonneg x]
  have h_bern2 :
      x ^ 2 * ((7 / 5 - (987 / 100) / 8) - 73 / 100 * x +
        (29 / 20 - (987 / 100) ^ 2 / 160) * x ^ 2 - 17 / 10 * x ^ 3) =
      x ^ 2 * ((266 / 25 : ℝ) * (1 / 4 - x) ^ 3 + (506 / 25 : ℝ) * x * (1 / 4 - x) ^ 2 +
        (4769831 / 400000 : ℝ) * x ^ 2 * (1 / 4 - x) + (249831 / 400000 : ℝ) * x ^ 3) := by ring
  have h_nn : 0 ≤ x ^ 2 * ((266 / 25 : ℝ) * (1 / 4 - x) ^ 3 +
      (506 / 25 : ℝ) * x * (1 / 4 - x) ^ 2 + (4769831 / 400000 : ℝ) * x ^ 2 * (1 / 4 - x) +
      (249831 / 400000 : ℝ) * x ^ 3) := by
    have hu : 0 ≤ 1 / 4 - x := sub_nonneg.mpr hx.2; have hx0' : 0 ≤ x := hx.1; positivity
  rw [show 1 + 7 * x / 5 + x ^ 2 / 4 + 9 * x ^ 3 / 10 = 1 + w x by dsimp [w]; ring]; linarith

private lemma minorant_endpoint_nonneg {p : ℝ} (hp : 4 ≤ p) :
    cosh (π / (4 * √p)) ^ p / cos (π / (2 * p)) ^ p ≤
      (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) ^ (p - 1) + tan (π / (2 * p)) := by
  set x : ℝ := 1 / p
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hp
  have hcos_pos : 0 < cos (π / (2 * p)) := cos_pi_div_two_mul_pos hp
  have h_cosh_ub : cosh (π / (4 * √p)) ^ p ≤ exp (π ^ 2 / 32) := by
    have hpow := rpow_le_rpow (cosh_pos _).le
      (cosh_le_exp_sq_div_two (x := π / (4 * √p)) (by positivity)) hp0.le
    rwa [← exp_mul, show (π / (4 * √p)) ^ 2 / 2 * p = π ^ 2 / 32 by
      rw [div_pow, mul_pow, sq_sqrt hp0.le]; field_simp; ring] at hpow
  have h_poly : exp (π ^ 2 / 32) * (1 + 1 / (4 * p) + 1 / (4 * p ^ 2)) ≤
      (1 + π ^ 2 * p / (32 * (p - 1) ^ 2)) ^ (p - 1) := by
    have hx_case : x ∈ Ioo 0 (1 / 4 : ℝ) ∨ x = 1 / 4 := by
      rcases eq_or_lt_of_le hx4 with h | h <;> [exact Or.inr h; exact Or.inl ⟨hx0, h⟩]
    have h_ep := endpoint_poly_ge hx_case
    have h1mx : 1 - x = (p - 1) / p := by rw [show x = 1 / p from rfl]; field_simp
    rwa [show π ^ 2 * x / (32 * (1 - x) ^ 2) = π ^ 2 * p / (32 * (p - 1) ^ 2) by
        rw [h1mx, show x = 1 / p from rfl]; field_simp,
      show 1 / x - 1 = p - 1 by rw [show x = 1 / p from rfl]; field_simp,
      show 1 + x / 4 + x ^ 2 / 4 = 1 + 1 / (4 * p) + 1 / (4 * p ^ 2) by
        rw [show x = 1 / p from rfl]; field_simp] at h_ep
  have h_exp_neg_lb : (1 - (987 / 100 : ℝ) / 32 + ((987 / 100 : ℝ) / 32) ^ 2 / 2 -
      ((987 / 100 : ℝ) / 32) ^ 3 / 6) ≤ exp (-(π ^ 2 / 32)) := by
    have h1 : exp (-((987 / 100 : ℝ) / 32)) ≤ exp (-(π ^ 2 / 32)) :=
      exp_le_exp.mpr (by linarith [pi_sq_lt_rat])
    exact (exp_neg_ge_cubic (t := (987 / 100 : ℝ) / 32) (by norm_num)).trans h1
  have h_c1 : (23 / 20 : ℝ) ≤ exp (-(π ^ 2 / 32)) * (π / 2) :=
    (by norm_num : (23 / 20 : ℝ) ≤ (1 - (987 / 100 : ℝ) / 32 + ((987 / 100 : ℝ) / 32) ^ 2 / 2 -
        ((987 / 100 : ℝ) / 32) ^ 3 / 6) * (31415 / 20000)).trans
      (mul_le_mul h_exp_neg_lb (by linarith [pi_gt_d4]) (by norm_num) (by positivity))
  have h_c2 : (9 / 10 : ℝ) ≤ exp (-(π ^ 2 / 32)) * (π ^ 3 / 24) := by
    have h_pi : (31415 / 10000 : ℝ) ^ 3 / 24 ≤ π ^ 3 / 24 := by
      have : (31415 / 10000 : ℝ) ^ 3 ≤ π ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num1; linarith [pi_gt_d4]) 3
      linarith
    exact (by norm_num : (9 / 10 : ℝ) ≤ (1 - (987 / 100 : ℝ) / 32 +
        ((987 / 100 : ℝ) / 32) ^ 2 / 2 - ((987 / 100 : ℝ) / 32) ^ 3 / 6) *
        ((31415 / 10000 : ℝ) ^ 3 / 24)).trans
      (mul_le_mul h_exp_neg_lb h_pi (by positivity) (by positivity))
  have h_tan : (23 / 20 : ℝ) * x + (9 / 10 : ℝ) * x ^ 3 ≤
      exp (-(π ^ 2 / 32)) * tan (π / (2 * p)) := by
    have h_tan_ge := tan_ge_add_cube_div_three (θ := π / (2 * p))
      ⟨by positivity, by rw [div_le_one (by positivity)]; nlinarith [pi_lt_four]⟩
    rw [show π / (2 * p) + (π / (2 * p)) ^ 3 / 3 = (π / 2) * x + (π ^ 3 / 24) * x ^ 3 by
      rw [show x = 1 / p from rfl]; field_simp; ring] at h_tan_ge
    calc (23 / 20 : ℝ) * x + (9 / 10 : ℝ) * x ^ 3 ≤
          (exp (-(π ^ 2 / 32)) * (π / 2)) * x + (exp (-(π ^ 2 / 32)) * (π ^ 3 / 24)) * x ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_right h_c1 hx0.le)
          (mul_le_mul_of_nonneg_right h_c2 (pow_nonneg hx0.le 3))
      _ = exp (-(π ^ 2 / 32)) * ((π / 2) * x + (π ^ 3 / 24) * x ^ 3) := by ring
      _ ≤ exp (-(π ^ 2 / 32)) * tan (π / (2 * p)) :=
        mul_le_mul_of_nonneg_left h_tan_ge (exp_pos _).le
  have h_cos_inv : 1 / cos (π / (2 * p)) ^ p ≤
      1 + 7 / (5 * p) + 1 / (4 * p ^ 2) + 9 / (10 * p ^ 3) := by
    have hcb := endpoint_cos_bound ⟨hx0.le, hx4⟩
    rw [show 1 + 7 * x / 5 + x ^ 2 / 4 + 9 * x ^ 3 / 10 =
        1 + 7 / (5 * p) + 1 / (4 * p ^ 2) + 9 / (10 * p ^ 3) by
        rw [show x = 1 / p from rfl]; field_simp,
      show π * x / 2 = π / (2 * p) by rw [show x = 1 / p from rfl]; ring] at hcb
    have h_mul := mul_le_mul_of_nonneg_left hcb hp0.le
    have h_px : p * x = 1 := by rw [show x = 1 / p from rfl]; field_simp
    have h_neg_log : -log (cos (π / (2 * p)) ^ p) ≤
        log (1 + 7 / (5 * p) + 1 / (4 * p ^ 2) + 9 / (10 * p ^ 3)) := by
      rw [log_rpow hcos_pos]
      calc -(p * log (cos (π / (2 * p)))) ≤ p * (x * log (1 + 7 / (5 * p) + 1 / (4 * p ^ 2) +
            9 / (10 * p ^ 3))) := by linarith
        _ = log (1 + 7 / (5 * p) + 1 / (4 * p ^ 2) + 9 / (10 * p ^ 3)) := by
          rw [← mul_assoc, h_px, one_mul]
    rw [← log_inv, ← one_div] at h_neg_log
    exact (log_le_log_iff (one_div_pos.mpr (rpow_pos_of_pos hcos_pos p)) (by positivity)).mp
      h_neg_log
  have h_sum_ineq : 1 + 7 / (5 * p) + 1 / (4 * p ^ 2) + 9 / (10 * p ^ 3) ≤
      (1 + 1 / (4 * p) + 1 / (4 * p ^ 2)) + exp (-(π ^ 2 / 32)) * tan (π / (2 * p)) := by
    have h_gap : 7 / (5 * p) ≤ 1 / (4 * p) + (23 / 20 : ℝ) * x := by
      rw [show x = 1 / p from rfl]; field_simp; norm_num
    rw [show (9 / 10 : ℝ) * x ^ 3 = 9 / (10 * p ^ 3) by
      rw [show x = 1 / p from rfl]; field_simp] at h_tan
    linarith
  have h_mul_exp := mul_le_mul_of_nonneg_left (h_cos_inv.trans h_sum_ineq)
    (exp_pos (π ^ 2 / 32)).le
  rw [mul_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h_mul_exp
  have h_lhs_div : cosh (π / (4 * √p)) ^ p / cos (π / (2 * p)) ^ p ≤
      exp (π ^ 2 / 32) * (1 / cos (π / (2 * p)) ^ p) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h_cosh_ub (rpow_pos_of_pos hcos_pos p).le
  exact h_lhs_div.trans (h_mul_exp.trans (by linarith [h_poly]))

/-- For $p \ge 4$ and $y \ge 0$,
$$
  \frac{\cosh^p y}{\cos^p \frac{\pi}{2p}}
    \le \cosh^{p - 1}\left(\frac{p y}{p - 1}\right) + \tan \frac{\pi}{2p}.
$$ -/
theorem cosh_rpow_div_cos_rpow_le_cosh_rpow_add_tan {p y : ℝ}
    (hp : 4 ≤ p) (hy : 0 ≤ y) :
    Real.cosh y ^ p / Real.cos (Real.pi / (2 * p)) ^ p ≤
      Real.cosh (p * y / (p - 1)) ^ (p - 1) + Real.tan (Real.pi / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hcos_pos : 0 < cos (π / (2 * p)) := cos_pi_div_two_mul_pos hp
  set y₀ : ℝ := π / (4 * √p)
  have hy₀_pos : 0 < y₀ := by positivity
  let F : ℝ → ℝ := fun t ↦ cosh (p * t / (p - 1)) ^ (p - 1) + tan (π / (2 * p)) -
    cosh t ^ p / cos (π / (2 * p)) ^ p
  let F' : ℝ → ℝ := fun t ↦ p * cosh (p * t / (p - 1)) ^ (p - 2) * sinh (p * t / (p - 1)) -
    p * cosh t ^ (p - 1) * sinh t / cos (π / (2 * p)) ^ p
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hlin : HasDerivAt (fun w : ℝ ↦ p * w / (p - 1)) (p / (p - 1)) t := by
      convert (hasDerivAt_id' t).const_mul (p / (p - 1)) using 1
      · ext w; ring
      · simp
    have hd1 : HasDerivAt (fun w : ℝ ↦ cosh (p * w / (p - 1)) ^ (p - 1))
        (p * cosh (p * t / (p - 1)) ^ (p - 2) * sinh (p * t / (p - 1))) t := by
      refine (hlin.cosh.rpow_const (p := p - 1) (Or.inl (cosh_pos _).ne')).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; field_simp
    have hd2 : HasDerivAt (fun w : ℝ ↦ cosh w ^ p / cos (π / (2 * p)) ^ p)
        (p * cosh t ^ (p - 1) * sinh t / cos (π / (2 * p)) ^ p) t := by
      convert ((hasDerivAt_cosh t).rpow_const (p := p)
        (Or.inl (cosh_pos t).ne')).div_const (cos (π / (2 * p)) ^ p) using 1; ring
    exact (hd1.add_const (tan (π / (2 * p)))).fun_sub hd2
  let f : ℝ → ℝ := fun t ↦ (1 + p ^ 2 * t ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 1) +
    tan (π / (2 * p)) - cosh t ^ p / cos (π / (2 * p)) ^ p
  let f' : ℝ → ℝ := fun t ↦
    p ^ 2 * t / (p - 1) * (1 + p ^ 2 * t ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 2) -
      p * cosh t ^ (p - 1) * sinh t / cos (π / (2 * p)) ^ p
  have hf_deriv : ∀ t ∈ Icc 0 y₀, HasDerivAt f (f' t) t := by
    intro t ht
    have hbase : HasDerivAt (fun w : ℝ ↦ 1 + p ^ 2 * w ^ 2 / (2 * (p - 1) ^ 2))
        (p ^ 2 * t / (p - 1) ^ 2) t := by
      have hsq : HasDerivAt (fun w : ℝ ↦ p ^ 2 * w ^ 2 / (2 * (p - 1) ^ 2))
          (p ^ 2 * t / (p - 1) ^ 2) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (p ^ 2 / (2 * (p - 1) ^ 2))) using 1
        · ext w; ring
        · field_simp; ring
      exact hsq.const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun w : ℝ ↦ (1 + p ^ 2 * w ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 1))
        (p ^ 2 * t / (p - 1) * (1 + p ^ 2 * t ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 2)) t := by
      have h_base_pos : 0 < 1 + p ^ 2 * t ^ 2 / (2 * (p - 1) ^ 2) := by
        have ht0 : 0 ≤ t := ht.1; positivity
      refine (hbase.rpow_const (p := p - 1) (Or.inl h_base_pos.ne')).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; field_simp
    have hd2 : HasDerivAt (fun w : ℝ ↦ cosh w ^ p / cos (π / (2 * p)) ^ p)
        (p * cosh t ^ (p - 1) * sinh t / cos (π / (2 * p)) ^ p) t := by
      convert ((hasDerivAt_cosh t).rpow_const (p := p)
        (Or.inl (cosh_pos t).ne')).div_const (cos (π / (2 * p)) ^ p) using 1; ring
    exact (hd1.add_const (tan (π / (2 * p)))).fun_sub hd2
  have hf_y₀ : 0 ≤ f y₀ := by
    have h_ep := minorant_endpoint_nonneg hp
    have h_sq : y₀ ^ 2 = π ^ 2 / (16 * p) := by
      change (π / (4 * √p)) ^ 2 = π ^ 2 / (16 * p); rw [div_pow, mul_pow, sq_sqrt hp0.le]; ring
    dsimp [f]
    rw [show 1 + p ^ 2 * y₀ ^ 2 / (2 * (p - 1) ^ 2) =
        1 + π ^ 2 * p / (32 * (p - 1) ^ 2) by rw [h_sq]; field_simp; ring]
    linarith
  have hf_nonneg : ∀ t ∈ Icc 0 y₀, 0 ≤ f t := fun t ht ↦
    hf_y₀.trans ((antitoneOn_of_hasDerivAt_nonpos_Icc hf_deriv
      fun u hu ↦ minorant_decreasing hp hu) ht ⟨hy₀_pos.le, le_rfl⟩ ht.2)
  have hF_le_interval : ∀ t ∈ Icc 0 y₀, 0 ≤ F t := by
    intro t ht; have ht0 : 0 ≤ t := ht.1
    have h_cosh_ge : (1 + p ^ 2 * t ^ 2 / (2 * (p - 1) ^ 2)) ^ (p - 1) ≤
        cosh (p * t / (p - 1)) ^ (p - 1) := by
      refine rpow_le_rpow (by positivity) ?_ (by linarith)
      have hc := one_add_sq_div_two_le_cosh (x := p * t / (p - 1)) (by positivity)
      rwa [show (p * t / (p - 1)) ^ 2 / 2 = p ^ 2 * t ^ 2 / (2 * (p - 1) ^ 2) by field_simp] at hc
    have hft := hf_nonneg t ht; dsimp [f] at hft; dsimp [F]; linarith
  have hF_nonneg : 0 ≤ F y := by
    rcases le_or_gt y y₀ with hy_le | hy_gt
    · exact hF_le_interval y ⟨hy, hy_le⟩
    · exact (hF_le_interval y₀ ⟨hy₀_pos.le, le_rfl⟩).trans
        ((monotoneOn_of_hasDerivAt_nonneg_Ici (fun t _ ↦ hF_deriv t)
          fun t ht ↦ large_y_deriv_nonneg hp ht) (mem_Ici.mpr le_rfl) hy_gt.le hy_gt.le)
  dsimp [F] at hF_nonneg; linarith

/-! ### 4. Boundary inequality in $r \in [0, 1]$ and power-mean extension -/

/-- For $p \ge 4$ and $r \in [0, 1]$,
$$
  \frac{(1 + r)^p}{2^p \cos^p \frac{\pi}{2p}}
    - \left(\frac{1 + r^{p / (p - 1)}}{2}\right)^{p - 1}
    - r^{p / 2} \tan \frac{\pi}{2p} \le 0.
$$ -/
theorem rieszBoundaryLarge_le_zero {p r : ℝ}
    (hp : 4 ≤ p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r) ^ p / ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
      ((1 + r ^ (p / (p - 1))) / 2) ^ (p - 1) -
      r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hcos_pos : 0 < cos (π / (2 * p)) := cos_pi_div_two_mul_pos hp
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have h_p_log_cos : -(log 2) ≤ p * log (cos (π / (2 * p))) := by
      have hlc := log_cos_ge_quartic (θ := π / (2 * p))
        ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith [pi_lt_d4]⟩
      have h_ub : (π / (2 * p)) ^ 2 / 2 + (π / (2 * p)) ^ 4 / 10 ≤
          π ^ 2 / (8 * p ^ 2) + π ^ 4 / (160 * p ^ 4) := by ring_nf; rfl
      have h_mul : p * (π ^ 2 / (8 * p ^ 2) + π ^ 4 / (160 * p ^ 4)) ≤
          (987 / 100) / (8 * 4) + (987 / 100) ^ 2 / (160 * 64) := by
        have hp3 : 64 ≤ p ^ 3 := by nlinarith
        rw [mul_add, show p * (π ^ 2 / (8 * p ^ 2)) = π ^ 2 / (8 * p) by field_simp,
          show p * (π ^ 4 / (160 * p ^ 4)) = π ^ 4 / (160 * p ^ 3) by field_simp]
        have hpi4 : π ^ 4 ≤ (987 / 100) ^ 2 := by nlinarith [pi_sq_lt_rat, sq_nonneg π]
        exact add_le_add (div_le_div₀ (by positivity) pi_sq_lt_rat.le (by positivity) (by linarith))
          (div_le_div₀ (by positivity) hpi4 (by positivity) (by linarith))
      have h_num2 : (987 / 100 : ℝ) / (8 * 4) + (987 / 100) ^ 2 / (160 * 64) < 0.693 := by norm_num
      have h_p_lc := mul_le_mul_of_nonneg_left hlc hp0.le
      have h_p_ub := mul_le_mul_of_nonneg_left h_ub hp0.le
      linarith [log_two_gt_d9]
    have h_cos_pow : (1 / 2 : ℝ) ≤ cos (π / (2 * p)) ^ p := by
      rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hcos_pos p),
        log_div one_ne_zero two_ne_zero, log_one, zero_sub, log_rpow hcos_pos]
      exact h_p_log_cos
    have h_div_le : 1 / ((2 : ℝ) ^ p * cos (π / (2 * p)) ^ p) ≤ (1 / 2 : ℝ) ^ (p - 1) := by
      have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
        have h_exp : p = 1 + (p - 1) := by ring
        conv_lhs => rw [h_exp, rpow_add two_pos, rpow_one]
      have h_mul : 1 ≤ (2 : ℝ) * cos (π / (2 * p)) ^ p := by linarith
      have h_den : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p * cos (π / (2 * p)) ^ p :=
        calc (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 1) * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ (p - 1) * ((2 : ℝ) * cos (π / (2 * p)) ^ p) :=
              mul_le_mul_of_nonneg_left h_mul (rpow_nonneg two_pos.le (p - 1))
          _ = (2 : ℝ) ^ p * cos (π / (2 * p)) ^ p := by rw [h2p]; ring
      rw [div_rpow zero_le_one two_pos.le, one_rpow,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    simp only [add_zero, one_rpow, zero_rpow (by positivity : p / (p - 1) ≠ 0),
      zero_rpow (by positivity : p / 2 ≠ 0), zero_mul, sub_zero]
    linarith
  · set y : ℝ := -log r / 2
    have hy : 0 ≤ y := by change 0 ≤ -log r / 2; linarith [log_nonpos hr0 hr1]
    have h_exp_negy : exp (-y) = r ^ (1 / 2 : ℝ) := by
      rw [rpow_def_of_pos hr_pos, show log r * (1 / 2 : ℝ) = -y by simp only [y]; ring]
    have h_cosh_y : cosh y = (1 + r) / (2 * r ^ (1 / 2 : ℝ)) := by
      rw [cosh_eq, show y = -(-y) by ring, neg_neg,
        show exp y = r ^ (-(1 / 2 : ℝ)) by
          rw [rpow_def_of_pos hr_pos, show log r * -(1 / 2 : ℝ) = y by simp only [y]; ring],
        h_exp_negy, rpow_neg hr0]
      have hr2_pos : 0 < r ^ (1 / 2 : ℝ) := rpow_pos_of_pos hr_pos _
      field_simp
      rw [← rpow_natCast, ← rpow_mul hr0, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, rpow_one]
    have h_cosh_py : cosh (p * y / (p - 1)) =
        (1 + r ^ (p / (p - 1))) / (2 * r ^ (p / (2 * (p - 1)))) := by
      rw [cosh_eq,
        show exp (p * y / (p - 1)) = r ^ (-(p / (2 * (p - 1)))) by
          rw [rpow_def_of_pos hr_pos]; congr 1; simp only [y]; field_simp,
        show exp (-(p * y / (p - 1))) = r ^ (p / (2 * (p - 1))) by
          rw [rpow_def_of_pos hr_pos]; congr 1; simp only [y]; field_simp,
        rpow_neg hr0]
      have h_den_pos : 0 < r ^ (p / (2 * (p - 1))) := rpow_pos_of_pos hr_pos _
      field_simp
      rw [← rpow_natCast, ← rpow_mul hr0]; congr 1; push_cast; field_simp
    have h_mul := mul_le_mul_of_nonneg_left (cosh_rpow_div_cos_rpow_le_cosh_rpow_add_tan hp hy)
      (rpow_pos_of_pos hr_pos (p / 2)).le
    have h_lhs : r ^ (p / 2) * (cosh y ^ p / cos (π / (2 * p)) ^ p) =
        (1 + r) ^ p / ((2 : ℝ) ^ p * cos (π / (2 * p)) ^ p) := by
      rw [h_cosh_y, div_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (rpow_pos_of_pos hr_pos _).le,
        ← rpow_mul hr0, show (1 / 2 : ℝ) * p = p / 2 by ring]
      have hrp2_ne : r ^ (p / 2) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'; field_simp
    have h_rhs : r ^ (p / 2) * (cosh (p * y / (p - 1)) ^ (p - 1) + tan (π / (2 * p))) =
        ((1 + r ^ (p / (p - 1))) / 2) ^ (p - 1) + r ^ (p / 2) * tan (π / (2 * p)) := by
      rw [mul_add, h_cosh_py, div_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (rpow_pos_of_pos hr_pos _).le,
        ← rpow_mul hr0, show p / (2 * (p - 1)) * (p - 1) = p / 2 by field_simp,
        div_rpow (by positivity) (by positivity)]
      have hrp2_ne : r ^ (p / 2) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'; field_simp
    rw [h_lhs, h_rhs] at h_mul; linarith

/-- For $p \ge 4$, $s \ge p / (p - 1)$, and $r \in [0, 1]$,
$$
  \frac{(1 + r)^p}{2^p \cos^p \frac{\pi}{2p}}
    - \left(\frac{1 + r^s}{2}\right)^{p / s}
    - r^{p / 2} \tan \frac{\pi}{2p} \le 0.
$$ -/
theorem rieszBoundaryLarge_le_zero_of_le {p s r : ℝ}
    (hp : 4 ≤ p) (hs : p / (p - 1) ≤ s) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r) ^ p / ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
      ((1 + r ^ s) / 2) ^ (p / s) - r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (div_pos hp0 hp1) hs
  have hbase := rieszBoundaryLarge_le_zero hp hr0 hr1
  have h_mean : ((1 + r ^ (p / (p - 1))) / 2) ^ (p - 1) ≤ ((1 + r ^ s) / 2) ^ (p / s) := by
    set q : ℝ := s * (p - 1) / p
    have hq : 1 ≤ q := by
      change 1 ≤ s * (p - 1) / p; rw [le_div_iff₀ hp0, one_mul]; exact (div_le_iff₀ hp1).mp hs
    have hj : ((1 + r ^ (p / (p - 1))) / 2) ^ q ≤ (1 + (r ^ (p / (p - 1))) ^ q) / 2 := by
      have h := (convexOn_rpow hq).2 (mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
        (mem_Ici.mpr (rpow_nonneg hr0 (p / (p - 1))))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • r ^ (p / (p - 1)) =
          (1 + r ^ (p / (p - 1))) / 2 by simp only [smul_eq_mul]; ring,
        show (1 / 2 : ℝ) • ((1 : ℝ) ^ q) + (1 / 2 : ℝ) • (r ^ (p / (p - 1))) ^ q =
          (1 + (r ^ (p / (p - 1))) ^ q) / 2 by simp only [smul_eq_mul, one_rpow]; ring] at h
      exact h
    rw [show (r ^ (p / (p - 1))) ^ q = r ^ s by
      rw [← rpow_mul hr0]; congr 1; change p / (p - 1) * (s * (p - 1) / p) = s; field_simp] at hj
    have h_outer := rpow_le_rpow (by positivity) hj (div_nonneg hp0.le hs0.le)
    rwa [← rpow_mul (by positivity), show q * (p / s) = p - 1 by
      change (s * (p - 1) / p) * (p / s) = p - 1; field_simp] at h_outer
  linarith

end Papers.arxiv_2408_02453
